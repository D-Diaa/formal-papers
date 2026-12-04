module

public import PaperLib.Geometry.Lie.EquivariantTangent
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Algebra.ProperAction.Orbit

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.Topology.Algebra.ProperAction.TransverseSlice
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Immersed Orbits, Embedded Orbits, and the Quotient Manifold Theorem

This module establishes the smooth manifold geometry of orbits and orbit quotients for smooth,
free, proper actions of finite-dimensional real Lie groups:

1. **Immersed and embedded orbits**:
   - `MulAction.isImmersion_smul_const_of_stabilizer_eq_bot`,
     `MulAction.isImmersion_smul_const_of_free`,
     `MulAction.exists_immersedManifold_orbit_of_free`:
     for a smooth action on a Hausdorff manifold with trivial stabilizer (or free action), the
     orbit map `g ↦ g • x` is a `C^∞` immersion and induces a `C^∞` immersed submanifold structure
     on `MulAction.orbit G x` diffeomorphic to `G`.
   - `MulAction.isSmoothEmbedding_smul_const_of_stabilizer_eq_bot` and
     `MulAction.isSmoothEmbedding_smul_const_of_free_proper`: when the action is also proper, the
     orbit map `g ↦ g • x` is a `C^∞` smooth embedding (`Manifold.IsSmoothEmbedding I I' ∞`).
   - `MulAction.isEmbeddedSubmanifold_orbit_of_stabilizer_eq_bot` and
     `MulAction.isEmbeddedSubmanifold_orbit_of_free_proper`: every orbit `MulAction.orbit G x` is
     a `(Module.finrank ℝ E)`-dimensional `C^∞` embedded submanifold of `M`.
   - `MulAction.exists_diffeomorph_orbit_of_free_proper`: `MulAction.orbit G x` (with its
     subspace topology) carries an induced `C^∞` manifold structure for which `Subtype.val` is a
     smooth embedding and `g ↦ ⟨g • x, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩⟩` is a `C^∞`
     diffeomorphism `G ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ MulAction.orbit G x`.
2. **Topology of orbit quotients**:
   - `MulAction.isOpenMap_orbitRelQuotientMk`: the orbit projection is an open map.
   - `MulAction.t2Space_orbitRelQuotient_of_properSMul`: for a proper action, the orbit quotient
     is Hausdorff (`T2Space`).
   - `MulAction.secondCountableTopology_orbitRelQuotient`: for a continuous action on a
     second-countable space, the orbit quotient is second-countable.
3. **Quotient manifold theorem**:
   - `MulAction.exists_quotientManifold_of_finrank` and `MulAction.exists_quotientManifold`: for a
     smooth, free, proper Lie group action, the orbit space `MulAction.orbitRel.Quotient G M`
     admits a smooth `ChartedSpace` structure making it a `C^∞` manifold of dimension
     `Module.finrank ℝ E' - Module.finrank ℝ E` for which the orbit projection is a `C^∞`
     submersion.
   - `MulAction.quotientManifoldDiffeomorph` and `MulAction.quotientManifold_unique_diffeomorph`:
     any two smooth manifold structures on `MulAction.orbitRel.Quotient G M` making the orbit
     projection a `C^∞` submersion are diffeomorphic via the identity map.

## Main declarations

- `MulAction.isImmersion_smul_const_of_stabilizer_eq_bot`,
  `MulAction.isImmersion_smul_const_of_free`, `MulAction.exists_immersedManifold_orbit_of_free`
- `MulAction.isSmoothEmbedding_smul_const_of_stabilizer_eq_bot`,
  `MulAction.isSmoothEmbedding_smul_const_of_free_proper`
- `MulAction.isEmbeddedSubmanifold_orbit_of_stabilizer_eq_bot`,
  `MulAction.isEmbeddedSubmanifold_orbit_of_free_proper`
- `MulAction.exists_diffeomorph_orbit_of_free_proper`
- `MulAction.isOpenMap_orbitRelQuotientMk`,
  `MulAction.t2Space_orbitRelQuotient_of_properSMul`,
  `MulAction.secondCountableTopology_orbitRelQuotient`
- `MulAction.exists_quotientManifold_of_finrank`, `MulAction.exists_quotientManifold`
- `MulAction.quotientManifoldDiffeomorph`, `MulAction.quotientManifold_unique_diffeomorph`
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

namespace MulAction

/-! ### 1. Immersed and embedded orbits -/

section ImmersedOrbit

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [T2Space M]

omit [I.Boundaryless] in
private theorem injective_mfderiv_smul_const_one {x : M} (hx : stabilizer G x = ⊥) :
    Function.Injective (mfderiv I I' (fun g : G ↦ g • x) 1) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : DiscreteTopology (stabilizer G x) := by
    have : Subsingleton (stabilizer G x) := by
      rw [hx]
      infer_instance
    exact Subsingleton.discreteTopology
  have hiso : (TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
    (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := I) (I' := I')
      (G := G) (M := M) (x := x)).mp inferInstance
  have hinj := (TauCeti.orbitInfinitesimalLinearMap_injective_iff_isotropy_eq_bot I I'
    (G := G) x).mpr hiso
  intro u v huv
  have h1 : (1 : G) • x = x := one_smul G x
  have hu : TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x u =
      mfderiv I I' (fun g : G ↦ g • x) 1 u := by
    rw [TauCeti.orbitInfinitesimalLinearMap_apply, TauCeti.fundamentalVectorField_apply]
  have hv : TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x v =
      mfderiv I I' (fun g : G ↦ g • x) 1 v := by
    rw [TauCeti.orbitInfinitesimalLinearMap_apply, TauCeti.fundamentalVectorField_apply]
  exact hinj (hu.trans (huv.trans hv.symm))

omit [I.Boundaryless] in
private theorem injective_mfderiv_smul_const {x : M} (hx : stabilizer G x = ⊥) (g : G) :
    Function.Injective (mfderiv I I' (fun h : G ↦ h • x) g) := by
  have hinj1 : Function.Injective (mfderiv I I' (fun h : G ↦ h • x) 1) :=
    injective_mfderiv_smul_const_one hx
  let L_G : G ≃ₘ^∞⟮I, I⟯ G := Diffeomorph.smul I I ∞ g
  let L_M : M ≃ₘ^∞⟮I', I'⟯ M := Diffeomorph.smul I I' ∞ g
  have hcomp : (fun h : G ↦ h • x) ∘ L_G = L_M ∘ (fun h : G ↦ h • x) := by
    ext h
    simp [L_G, L_M, Diffeomorph.smul_apply, mul_smul]
  have hL_G1 : L_G 1 = g := by simp [L_G, Diffeomorph.smul_apply]
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : mfderiv I I' ((fun h : G ↦ h • x) ∘ L_G) 1 =
      (mfderiv I I' (fun h : G ↦ h • x) g).comp (mfderiv I I L_G 1) := by
    rw [← hL_G1]
    exact L_G.mfderiv_comp_diffeomorph hn0 (fun h : G ↦ h • x) 1
  have h2 : mfderiv I I' (L_M ∘ (fun h : G ↦ h • x)) 1 =
      (mfderiv I' I' L_M ((1 : G) • x)).comp (mfderiv I I' (fun h : G ↦ h • x) 1) :=
    L_M.mfderiv_diffeomorph_comp hn0 (fun h : G ↦ h • x) 1
  rw [hcomp] at h1
  have hm_eq := h1.symm.trans h2
  have hL : Function.Injective (mfderiv I' I' L_M ((1 : G) • x)) :=
    (L_M.isInvertible_mfderiv hn0).injective
  have hR : Function.Surjective (mfderiv I I L_G 1) :=
    (L_G.isInvertible_mfderiv hn0).surjective
  have hcomp_inj : Function.Injective
      ((mfderiv I I' (fun h : G ↦ h • x) g).comp (mfderiv I I L_G 1)) := by
    rw [hm_eq]
    intro a b hab
    exact hinj1 (hL hab)
  intro u v huv
  obtain ⟨u', rfl⟩ := hR u
  obtain ⟨v', rfl⟩ := hR v
  exact congrArg _ (hcomp_inj huv)

/-- **Smooth immersion of an orbit map with trivial stabilizer.** If `x : M` has trivial
stabilizer under a smooth Lie group action on a Hausdorff manifold, then `g ↦ g • x` is a `C^∞`
immersion. -/
theorem isImmersion_smul_const_of_stabilizer_eq_bot {x : M} (hx : stabilizer G x = ⊥) :
    Manifold.IsImmersion I I' ∞ (fun g : G ↦ g • x) := by
  have hφ : ContMDiff I I' ∞ (fun g : G ↦ g • x) :=
    (contMDiff_smul (I := I) (I' := I')).comp (contMDiff_id.prodMk contMDiff_const)
  exact hφ.isImmersion_of_injective_mfderiv (by simp) (injective_mfderiv_smul_const hx)

/-- **Smooth immersion of a free orbit map.** For a smooth free Lie group action on a Hausdorff
manifold, every orbit map `g ↦ g • x` is a `C^∞` immersion. -/
theorem isImmersion_smul_const_of_free
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    Manifold.IsImmersion I I' ∞ (fun g : G ↦ g • x) :=
  isImmersion_smul_const_of_stabilizer_eq_bot
    ((Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ hfree g x (mem_stabilizer_iff.mp hg))

/-- **Immersed submanifold structure on an orbit.** For a smooth free Lie group action on a
Hausdorff manifold, every orbit `MulAction.orbit G x` admits a topology and smooth manifold
structure modeled on `I` making it diffeomorphic to `G` via
`g ↦ ⟨g • x, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩⟩` and making `Subtype.val : orbit G x → M`
a `C^∞` immersion. -/
theorem exists_immersedManifold_orbit_of_free
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    ∃ (τ : TopologicalSpace (orbit G x)),
      let _ := τ
      ∃ (C : ChartedSpace H (orbit G x)),
        let _ := C
        IsManifold I ∞ (orbit G x) ∧
          Manifold.IsImmersion I I' ∞ (Subtype.val : orbit G x → M) ∧
          ∃ Φ : G ≃ₘ^∞⟮I, I⟯ orbit G x,
            ∀ g : G, Φ g = ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩ := by
  classical
  have hinj : Function.Injective (fun g : G ↦ g • x) := fun g₁ g₂ hg ↦ by
    dsimp only at hg
    have h1 : (g₂⁻¹ * g₁) • x = x := by rw [mul_smul, hg, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree (g₂⁻¹ * g₁) x h1)).symm
  let e₀ : G ≃ orbit G x :=
    { toFun := fun g ↦ ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩
      invFun := fun y ↦ Classical.choose (mem_orbit_iff.mp y.2)
      left_inv := fun g ↦
        hinj (Classical.choose_spec (mem_orbit_iff.mp (mem_orbit_iff.mpr ⟨g, rfl⟩)))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (mem_orbit_iff.mp y.2)) }
  let e : orbit G x ≃ G := e₀.symm
  let τ : TopologicalSpace (orbit G x) := TopologicalSpace.induced e inferInstance
  let _ := τ
  let eH : orbit G x ≃ₜ G := e.toHomeomorphOfIsInducing (Topology.IsInducing.induced e)
  let C : ChartedSpace H (orbit G x) := eH.pullbackChartedSpace (H := H)
  let _ := C
  have hman : IsManifold I ∞ (orbit G x) := eH.pullback_isManifold I ∞
  let Φ : G ≃ₘ^∞⟮I, I⟯ orbit G x := (eH.pullbackDiffeomorph I ∞).symm
  have hΦ : ∀ g : G, Φ g = ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩ := fun g ↦ by
    simp [Φ, eH, e, e₀]
  have himm_orbit : Manifold.IsImmersion I I' ∞ (fun g : G ↦ g • x) :=
    isImmersion_smul_const_of_free hfree x
  have hΦ_symm : ∀ y : orbit G x, Φ.symm y = eH y := fun y ↦ by
    change (eH.pullbackDiffeomorph I ∞) y = eH y
    exact congrFun (Homeomorph.coe_pullbackDiffeomorph I ∞ eH) y
  have hcomp : (Subtype.val : orbit G x → M) = (fun g : G ↦ g • x) ∘ Φ.symm := by
    ext y
    change (y : M) = (Φ.symm y) • x
    rw [hΦ_symm]
    simpa [eH, e, e₀] using (congrArg Subtype.val (e₀.apply_symm_apply y)).symm
  have himm : Manifold.IsImmersion I I' ∞ (Subtype.val : orbit G x → M) := by
    rw [hcomp]
    exact TauCeti.isImmersion_comp_diffeomorph Φ.symm himm_orbit
  exact ⟨τ, C, hman, himm, Φ, hΦ⟩

end ImmersedOrbit

section SliceHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

private theorem exists_smooth_sliceChart_of_isSmoothEmbedding
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → M} (hf : Topology.IsEmbedding f) (g : G)
    (h : Manifold.IsImmersionAtOfComplement F I I' ∞ f g) :
    ∃ e : OpenPartialHomeomorph M (E × F),
      f g ∈ e.source ∧
      TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set F)) (Set.range f) ∧
      ContMDiffOn I' 𝓘(ℝ, E × F) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E × F) I' ∞ e.symm e.target := by
  let Ψ : OpenPartialHomeomorph M (E × F) :=
    h.codChart.transHomeomorph (I'.toHomeomorph.trans h.equiv.toHomeomorph.symm)
  have hΨ_apply (p : M) : Ψ p = h.equiv.symm ((h.codChart.extend I') p) := by
    simp only [Ψ, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.trans_apply, ContinuousLinearEquiv.coe_symm_toHomeomorph,
      ModelWithCorners.toHomeomorph_apply, OpenPartialHomeomorph.extend_coe]
  have hΨ_symm_apply (w : E × F) : Ψ.symm w = (h.codChart.extend I').symm (h.equiv w) := by
    simp only [Ψ, OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
      Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
      ContinuousLinearEquiv.coe_toHomeomorph, ModelWithCorners.toHomeomorph_symm_apply,
      OpenPartialHomeomorph.extend_coe_symm]
  have hextend (k : G) : (h.domChart.extend I) k = I (h.domChart k) := by
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  have key (k : G) (hk : k ∈ h.domChart.source) : Ψ (f k) = ((h.domChart.extend I) k, 0) := by
    have hk' : k ∈ (h.domChart.extend I).source := by rwa [h.domChart.extend_source]
    have hwritten := h.writtenInCharts ((h.domChart.extend I).map_source hk')
    simp only [Function.comp_apply, (h.domChart.extend I).left_inv hk'] at hwritten
    rw [hΨ_apply, hwritten, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨W, hW, hWf⟩ := hf.isInducing.isOpen_iff.1 h.domChart.open_source
  have hmemW (k : G) : f k ∈ W ↔ k ∈ h.domChart.source := by rw [← hWf]; exact Iff.rfl
  have hU : IsOpen (I.symm ⁻¹' h.domChart.target) :=
    h.domChart.open_target.preimage I.continuous_symm
  let V : Set M :=
    (Ψ.source ∩ Ψ ⁻¹' ((I.symm ⁻¹' h.domChart.target) ×ˢ (Set.univ : Set F))) ∩ W
  have hVopen : IsOpen V := (Ψ.isOpen_inter_preimage (hU.prod isOpen_univ)).inter hW
  have hg_src : g ∈ h.domChart.source := h.mem_domChart_source
  have hfg_src : f g ∈ Ψ.source := h.mem_codChart_source
  have hfgV : f g ∈ V := by
    refine ⟨⟨hfg_src, ?_⟩, (hmemW g).2 hg_src⟩
    rw [mem_preimage, key g hg_src]
    exact ⟨by rw [mem_preimage, hextend, I.left_inv]; exact h.domChart.map_source hg_src,
      mem_univ _⟩
  have hΨ_smooth : ContMDiffOn I' 𝓘(ℝ, E × F) ∞ Ψ Ψ.source := by
    have hfun : (Ψ : M → E × F) = fun p ↦ h.equiv.symm ((h.codChart.extend I') p) :=
      funext hΨ_apply
    rw [hfun, OpenPartialHomeomorph.transHomeomorph_source]
    exact h.equiv.symm.contDiff.contMDiff.comp_contMDiffOn
      (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)
  have hΨ_symm_smooth : ContMDiffOn 𝓘(ℝ, E × F) I' ∞ Ψ.symm Ψ.target := by
    have hfun : (Ψ.symm : E × F → M) = fun w ↦ (h.codChart.extend I').symm (h.equiv w) :=
      funext hΨ_symm_apply
    rw [hfun]
    refine (contMDiffOn_extend_symm h.codChart_mem_maximalAtlas).comp
      h.equiv.contDiff.contMDiff.contMDiffOn fun w hw ↦ ?_
    change w ∈ Ψ.target at hw
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage, Homeomorph.symm_trans_apply,
      Homeomorph.symm_symm, ContinuousLinearEquiv.coe_toHomeomorph,
      ModelWithCorners.toHomeomorph_symm_apply] at hw
    exact ⟨I'.symm (h.equiv w), hw, I'.right_inv (I'.range_eq_univ ▸ mem_univ _)⟩
  let e := Ψ.restrOpen V hVopen
  refine ⟨e, ⟨hfg_src, hfgV⟩, TauCeti.isSliceChart_iff.2 fun p hp ↦ ?_,
    hΨ_smooth.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left), ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source] at hp
    simp only [e, OpenPartialHomeomorph.coe_restrOpen]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k ∈ h.domChart.source := (hmemW k).1 hp.2.2
      rw [key k hk]
      exact ⟨mem_univ _, rfl⟩
    · intro hps
      have hmem : (Ψ p).1 ∈ (h.domChart.extend I).target := by
        rw [h.domChart.extend_target]
        exact ⟨hp.2.1.2.1, I.range_eq_univ ▸ mem_univ _⟩
      have hks : (h.domChart.extend I).symm (Ψ p).1 ∈ h.domChart.source := by
        rw [← h.domChart.extend_source (I := I)]
        exact (h.domChart.extend I).map_target hmem
      have hfp : Ψ (f ((h.domChart.extend I).symm (Ψ p).1)) = Ψ p := by
        rw [key _ hks, (h.domChart.extend I).right_inv hmem, ← (hps.2 : (Ψ p).2 = 0)]
      exact ⟨_, Ψ.injOn (h.source_subset_preimage_source hks) hp.1 hfp⟩
  · refine hΨ_symm_smooth.mono fun w hw ↦ ?_
    change w ∈ e.toPartialEquiv.target at hw
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    exact hw.1

end SliceHelper

section EmbeddedOrbit

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

/-- **Smooth embedding of a free proper orbit map.** If `x : M` has trivial stabilizer under a
smooth, proper Lie group action, then `g ↦ g • x` is a `C^∞` smooth embedding. -/
theorem isSmoothEmbedding_smul_const_of_stabilizer_eq_bot {x : M} (hx : stabilizer G x = ⊥) :
    Manifold.IsSmoothEmbedding I I' ∞ (fun g : G ↦ g • x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G) (X := M)
  have himm : Manifold.IsImmersion I I' ∞ (fun g : G ↦ g • x) :=
    isImmersion_smul_const_of_stabilizer_eq_bot hx
  have hcl : Topology.IsClosedEmbedding (fun g : G ↦ g • x) :=
    ProperSMul.isClosedEmbedding_smul_const hx
  exact himm.isSmoothEmbedding_of_isProperMap hcl.injective (ProperSMul.isProperMap_smul_const x)

/-- **Smooth embedding of a free proper orbit map.** For a smooth, free, proper Lie group action
of `G` on `M`, every orbit map `g ↦ g • x` is a `C^∞` smooth embedding. -/
theorem isSmoothEmbedding_smul_const_of_free_proper
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    Manifold.IsSmoothEmbedding I I' ∞ (fun g : G ↦ g • x) :=
  isSmoothEmbedding_smul_const_of_stabilizer_eq_bot
    ((Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ hfree g x (mem_stabilizer_iff.mp hg))

end EmbeddedOrbit

section EmbeddedOrbitExplicit

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ProperSMul G M]

/-- **Embedded submanifold structure on an orbit with trivial stabilizer.** Under a smooth proper
Lie group action, any orbit of a point with trivial stabilizer is a `(Module.finrank ℝ E)`-
dimensional `C^∞` embedded submanifold of `M`. -/
theorem isEmbeddedSubmanifold_orbit_of_stabilizer_eq_bot (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M]
    {x : M} (hx : stabilizer G x = ⊥) :
    Manifold.IsEmbeddedSubmanifold I' ∞ (Module.finrank ℝ E) (MulAction.orbit G x) := by
  have hemb := isSmoothEmbedding_smul_const_of_stabilizer_eq_bot (I := I) (I' := I') hx
  have hrange : Set.range (fun g : G ↦ g • x) = MulAction.orbit G x := by
    ext y
    simp [mem_orbit_iff]
  let F := hemb.isImmersion.complement
  have himm := hemb.isImmersion.isImmersionOfComplement_complement
  have h₀ := himm (1 : G)
  have : FiniteDimensional ℝ (E × F) :=
    h₀.equiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ F :=
    Module.Finite.of_surjective (LinearMap.snd ℝ E F) Prod.snd_surjective
  have hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ E' := by
    rw [← Module.finrank_prod, h₀.equiv.toLinearEquiv.finrank_eq]
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts rfl hdim fun y hy ↦ ?_
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hy
  rw [← hrange]
  exact exists_smooth_sliceChart_of_isSmoothEmbedding hemb.isEmbedding g (himm g)

/-- **Embedded submanifold structure on every orbit of a free proper action.** For a smooth, free,
proper Lie group action of `G` on `M`, every orbit `MulAction.orbit G x` is a
`(Module.finrank ℝ E)`-dimensional `C^∞` embedded submanifold of `M`. -/
theorem isEmbeddedSubmanifold_orbit_of_free_proper (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M]
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    Manifold.IsEmbeddedSubmanifold I' ∞ (Module.finrank ℝ E) (MulAction.orbit G x) :=
  isEmbeddedSubmanifold_orbit_of_stabilizer_eq_bot I
    ((Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ hfree g x (mem_stabilizer_iff.mp hg))

end EmbeddedOrbitExplicit

section OrbitDiffeomorph

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

/-- **Induced smooth manifold structure and diffeomorphism on an orbit.** For a smooth, free,
proper Lie group action of `G` on `M`, every orbit `MulAction.orbit G x` (with its subspace
topology) carries an induced `C^∞` manifold structure modeled on `Fin (Module.finrank ℝ E) → ℝ`
such that `Subtype.val : orbit G x → M` is a `C^∞` smooth embedding and
`g ↦ ⟨g • x, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩⟩` is a `C^∞` diffeomorphism. -/
theorem exists_diffeomorph_orbit_of_free_proper
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    ∃ C : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) (orbit G x),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ (orbit G x) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I' ∞
          (Subtype.val : orbit G x → M) ∧
        ∃ Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ orbit G x,
          ∀ g : G, Φ g = ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩ := by
  classical
  have hZ := (Manifold.isEmbeddedSubmanifold_def I' ∞ (Module.finrank ℝ E)
    (MulAction.orbit G x)).1 (isEmbeddedSubmanifold_orbit_of_free_proper (I' := I') I hfree x)
  have hemb := isSmoothEmbedding_smul_const_of_free_proper (I := I) (I' := I') hfree x
  choose e hcover hslice hs hi using fun y : orbit G x ↦ hZ.2 y y.2
  let C : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) (orbit G x) :=
    TauCeti.linearSliceChartedSpace e hslice hcover
  let _ := C
  have hman : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ (orbit G x) :=
    TauCeti.isManifold_linearSliceChartedSpace e hslice
      (fun y z hz ↦ (hs y).contMDiffAt ((e y).open_source.mem_nhds hz))
      (fun y z hz ↦ (hi y).contMDiffAt ((e y).open_target.mem_nhds hz)) hcover
  have hval_smooth : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I' ∞
      (Subtype.val : orbit G x → M) :=
    TauCeti.contMDiff_subtypeVal_linearSliceChartedSpace e hslice
      (fun y z hz ↦ (hi y).contMDiffAt ((e y).open_target.mem_nhds hz)) hcover
  have hrange : Set.range (fun g : G ↦ g • x) = orbit G x := by
    ext y
    simp [mem_orbit_iff]
  let φ : G ≃ₜ orbit G x :=
    (hemb.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)
  have hφ_apply (g : G) : φ g = ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩ := rfl
  have hφ_smooth : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ φ := by
    intro g
    let y : orbit G x := φ g
    rw [contMDiffAt_iff_target]
    refine ⟨φ.continuous.continuousAt, ?_⟩
    have hysrc : (y : M) ∈ (e y).source := hcover y
    have hcomp_smooth : ContMDiffAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
        (fun k : G ↦ (e y (k • x)).1) g := by
      have hk_smooth : ContMDiffAt I I' ∞ (fun k : G ↦ k • x) g := hemb.contMDiff g
      have he_smooth : ContMDiffAt I'
          𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ) ×
            (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ)) ∞ (e y) (g • x) :=
        (hs y).contMDiffAt ((e y).open_source.mem_nhds hysrc)
      exact contDiff_fst.contMDiff.contMDiffAt.comp g (he_smooth.comp g hk_smooth)
    refine hcomp_smooth.congr_of_eventuallyEq ?_
    filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds
      ((TauCeti.linearSliceChart e hslice y).open_source.mem_nhds (by
        rw [TauCeti.linearSliceChart_source]
        exact hysrc))] with k hk
    change (extChartAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) (φ g)) (φ k) = (e y (k • x)).1
    rw [extChartAt_coe, TauCeti.linearSliceChartedSpace_chartAt, modelWithCornersSelf_coe,
      Function.id_comp, TauCeti.linearSliceChart_apply]
    rfl
  have hval_eq : (fun g : G ↦ g • x) ∘ φ.symm = (Subtype.val : orbit G x → M) := by
    ext y
    change (φ (φ.symm y) : M) = y
    rw [φ.apply_symm_apply]
  have hφ_symm_smooth : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I ∞ φ.symm :=
    hemb.contMDiff_iff_comp.mpr (hval_eq ▸ hval_smooth)
  let Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ orbit G x :=
    { toEquiv := φ.toEquiv
      contMDiff_toFun := hφ_smooth
      contMDiff_invFun := hφ_symm_smooth }
  have hval_imm : Manifold.IsImmersion 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I' ∞
      (Subtype.val : orbit G x → M) := by
    refine hval_smooth.isImmersion_of_injective_mfderiv (by simp) fun y ↦ ?_
    have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hcomp_val : (Subtype.val : orbit G x → M) = (fun g : G ↦ g • x) ∘ Φ.symm :=
      hval_eq.symm
    rw [hcomp_val, mfderiv_comp y ((hemb.contMDiff (Φ.symm y)).mdifferentiableAt hn0)
      (Φ.symm.mdifferentiable hn0 y)]
    have h1 := hemb.isImmersion.mfderiv_injective hn0 (Φ.symm y)
    have h2 : Function.Injective (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I Φ.symm y) := by
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe hn0]
      exact (Φ.symm.mfderivToContinuousLinearEquiv hn0 y).injective
    exact h1.comp h2
  exact ⟨C, hman, ⟨hval_imm, IsEmbedding.subtypeVal⟩, Φ, hφ_apply⟩

end OrbitDiffeomorph

/-! ### 2. Topology of orbit quotients -/

section QuotientTopology

/-- The canonical orbit projection `Quotient.mk (MulAction.orbitRel G M)` is an open map whenever
`G` acts by homeomorphisms (`[ContinuousConstSMul G M]`). -/
theorem isOpenMap_orbitRelQuotientMk (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [ContinuousConstSMul G M] :
    IsOpenMap (Quotient.mk (orbitRel G M)) :=
  (isOpenQuotientMap_quotientMk (Γ := G) (T := M)).isOpenMap

/-- For a proper group action (`[ProperSMul G M]`), the orbit quotient
`MulAction.orbitRel.Quotient G M` is Hausdorff (`T2Space`). -/
theorem t2Space_orbitRelQuotient_of_properSMul (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace G] [TopologicalSpace M] [ProperSMul G M] :
    T2Space (orbitRel.Quotient G M) :=
  inferInstance

/-- For a continuous group action on a second-countable topological space, the orbit quotient
`MulAction.orbitRel.Quotient G M` is second-countable (`SecondCountableTopology`). -/
theorem secondCountableTopology_orbitRelQuotient (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] [ContinuousConstSMul G M] [SecondCountableTopology M] :
    SecondCountableTopology (orbitRel.Quotient G M) :=
  ContinuousConstSMul.secondCountableTopology

end QuotientTopology

/-! ### 3. The Quotient Manifold Theorem -/

section QuotientManifoldSlice

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

private theorem exists_slice_chart_at
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x₀ : M) :
    ∃ (U : Set (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ))
      (σ : (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) → M)
      (e : OpenPartialHomeomorph (orbitRel.Quotient G M)
        (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ)),
      IsOpen U ∧
      (0 : Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) ∈ U ∧
      σ 0 = x₀ ∧
      ContMDiffOn 𝓘(ℝ, Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) I' ∞ σ U ∧
      e.source = (fun v ↦ Quotient.mk (orbitRel G M) (σ v)) '' U ∧
      e.target = U ∧
      (∀ v ∈ U, e (Quotient.mk (orbitRel G M) (σ v)) = v) ∧
      (∀ v ∈ U, e.symm v = Quotient.mk (orbitRel G M) (σ v)) ∧
      (∀ (g : G), ∀ v ∈ U,
        IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ))
          I' ∞ (fun p : G × (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) ↦
            p.1 • σ p.2) (g, v)) := by
  classical
  let d := Module.finrank ℝ E' - Module.finrank ℝ E
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G) (X := M)
  have hstab : ∀ y : M, stabilizer G y = ⊥ := fun y ↦
    (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ hfree g y (mem_stabilizer_iff.mp hg)
  let D₀ : E →L[ℝ] TangentSpace I' x₀ := mfderiv I I' (fun g : G ↦ g • x₀) 1
  have hinj0 : Function.Injective D₀ := injective_mfderiv_smul_const_one (hstab x₀)
  let D₀' : E →L[ℝ] E' := D₀
  let L : Submodule ℝ E' := LinearMap.range D₀'.toLinearMap
  have hL_dim : Module.finrank ℝ L = Module.finrank ℝ E :=
    (LinearEquiv.ofInjective D₀'.toLinearMap hinj0).symm.finrank_eq
  obtain ⟨S, hcompl⟩ := L.exists_isCompl
  have hS_dim : Module.finrank ℝ S = d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hL_dim] at hadd
    omega
  let eS : S ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hS_dim, Module.finrank_fin_fun])
  let ι : (Fin d → ℝ) →L[ℝ] E' := S.subtypeL.comp eS.symm.toContinuousLinearMap
  have hinj_ι : Function.Injective ι := Subtype.val_injective.comp eS.symm.injective
  let Φ₀ : E × (Fin d → ℝ) →L[ℝ] E' :=
    D₀'.comp (ContinuousLinearMap.fst ℝ E (Fin d → ℝ)) +
      ι.comp (ContinuousLinearMap.snd ℝ E (Fin d → ℝ))
  have hΦ₀_ker : Φ₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨u, v⟩ huv
    have huv' : D₀' u + ι v = 0 := huv
    have hD_neg : D₀' u = -ι v := eq_neg_of_add_eq_zero_left huv'
    have hD_mem : D₀' u ∈ L := ⟨u, rfl⟩
    have hS_mem : D₀' u ∈ S := hD_neg ▸ S.neg_mem (eS.symm v).2
    have hD_zero : D₀' u = 0 := (Submodule.disjoint_def.1 hcompl.disjoint) (D₀' u) hD_mem hS_mem
    have hu : u = 0 := hinj0 (hD_zero.trans (map_zero D₀').symm)
    have hιv : ι v = 0 := by rw [hD_zero, zero_add] at huv'; exact huv'
    have hv : v = 0 := hinj_ι (hιv.trans (map_zero ι).symm)
    exact Prod.ext hu hv
  have hΦ₀_range : Φ₀.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have hw : w ∈ L ⊔ S := by rw [hcompl.codisjoint.eq_top]; trivial
    obtain ⟨l, hl, s, hs, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨u, rfl⟩ := hl
    refine ⟨(u, eS ⟨s, hs⟩), ?_⟩
    simp [Φ₀, ι]
  have : CompleteSpace (E × (Fin d → ℝ)) := FiniteDimensional.completeSpace ℝ _
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ _
  let L₀ : (E × (Fin d → ℝ)) ≃L[ℝ] E' :=
    ContinuousLinearEquiv.ofBijective Φ₀ hΦ₀_ker hΦ₀_range
  let φ₀ := extChartAt I' x₀
  let T₀ : Set (Fin d → ℝ) := (fun v : Fin d → ℝ ↦ φ₀ x₀ + ι v) ⁻¹' φ₀.target
  let σ : (Fin d → ℝ) → M := fun v ↦ φ₀.symm (φ₀ x₀ + ι v)
  have hT₀_open : IsOpen T₀ :=
    (isOpen_extChartAt_target x₀).preimage (continuous_const.add ι.continuous)
  have h0T₀ : (0 : Fin d → ℝ) ∈ T₀ := by
    simp only [T₀, mem_preimage, map_zero, add_zero]
    exact mem_extChartAt_target x₀
  have hσ0 : σ 0 = x₀ := by
    simp only [σ, map_zero, add_zero]
    exact extChartAt_to_inv x₀
  have hσ_smooth : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I' ∞ σ T₀ :=
    (contMDiffOn_extChartAt_symm x₀).comp
      ((contDiff_const.add ι.contDiff).contMDiff.contMDiffOn) (fun _ hv ↦ hv)
  have hσ_cont : ContinuousAt σ 0 :=
    hσ_smooth.continuousOn.continuousAt (hT₀_open.mem_nhds h0T₀)
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hmfderiv_σ : mfderiv 𝓘(ℝ, Fin d → ℝ) I' σ 0 = ι := by
    have hev : φ₀ ∘ σ =ᶠ[𝓝 (0 : Fin d → ℝ)] fun v ↦ φ₀ x₀ + ι v := by
      filter_upwards [hT₀_open.mem_nhds h0T₀] with v hv
      exact φ₀.right_inv hv
    have hφ₀_diff : MDifferentiableAt I' 𝓘(ℝ, E') φ₀ (σ 0) := by
      rw [hσ0]
      exact (contMDiffAt_extChartAt (I := I') (x := x₀) (n := ∞)).mdifferentiableAt hn0
    have hσ_diff : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I' σ 0 :=
      (hσ_smooth.contMDiffAt (hT₀_open.mem_nhds h0T₀)).mdifferentiableAt hn0
    have hcomp := mfderiv_comp (0 : Fin d → ℝ) hφ₀_diff hσ_diff
    have hφ_mf : mfderiv I' 𝓘(ℝ, E') φ₀ (σ 0) = ContinuousLinearMap.id ℝ E' := by
      rw [hσ0]
      exact mfderiv_extChartAt_self
    have hlin : HasMFDerivAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E') (fun v ↦ φ₀ x₀ + ι v) 0 ι :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (ι.hasFDerivAt.const_add (φ₀ x₀))
    have h1 : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E') (φ₀ ∘ σ) 0 = ι :=
      (hlin.congr_of_eventuallyEq_abuse hev).mfderiv
    ext v
    have h2 := congrFun (congrArg DFunLike.coe hcomp) v
    have h3 := congrFun (congrArg DFunLike.coe h1) v
    have h4 := congrFun (congrArg DFunLike.coe hφ_mf) (mfderiv 𝓘(ℝ, Fin d → ℝ) I' σ 0 v)
    exact h4.symm.trans (h2.symm.trans h3)
  let F : G × (Fin d → ℝ) → M := fun p ↦ p.1 • σ p.2
  have hF_smooth : ContMDiffOn (I.prod 𝓘(ℝ, Fin d → ℝ)) I' ∞ F (Set.univ ×ˢ T₀) :=
    (contMDiff_smul (I := I) (I' := I')).comp_contMDiffOn
      (contMDiff_fst.contMDiffOn.prodMk
        (hσ_smooth.comp contMDiff_snd.contMDiffOn fun _ (hp : _ ∈ Set.univ ×ˢ T₀) ↦ hp.2))
  have hF10 : F ((1 : G), (0 : Fin d → ℝ)) = x₀ := by simp [F, hσ0]
  have hF_mdiff : MDifferentiableAt (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) :=
    (hF_smooth.contMDiffAt
      ((isOpen_univ.prod hT₀_open).mem_nhds ⟨mem_univ _, h0T₀⟩)).mdifferentiableAt hn0
  have hL₀_eq : ((L₀.toContinuousLinearMap : (E × (Fin d → ℝ)) →L[ℝ] E') :
      TangentSpace (I.prod 𝓘(ℝ, Fin d → ℝ)) ((1 : G), (0 : Fin d → ℝ)) →L[ℝ]
        TangentSpace I' (F ((1 : G), (0 : Fin d → ℝ)))) =
      mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    let u0 : TangentSpace (I.prod 𝓘(ℝ, Fin d → ℝ)) ((1 : G), (0 : Fin d → ℝ)) :=
      (u, (0 : Fin d → ℝ))
    let v0 : TangentSpace (I.prod 𝓘(ℝ, Fin d → ℝ)) ((1 : G), (0 : Fin d → ℝ)) :=
      ((0 : E), v)
    have hα : MDifferentiableAt I (I.prod 𝓘(ℝ, Fin d → ℝ))
        (fun g : G ↦ (g, (0 : Fin d → ℝ))) 1 :=
      (contMDiff_id.prodMk contMDiff_const).mdifferentiableAt hn0
    have hβ : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) (I.prod 𝓘(ℝ, Fin d → ℝ))
        (fun w : Fin d → ℝ ↦ ((1 : G), w)) 0 :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt hn0
    have hα_deriv : mfderiv I (I.prod 𝓘(ℝ, Fin d → ℝ))
        (fun g : G ↦ (g, (0 : Fin d → ℝ))) 1 u = u0 := by
      have h := mfderiv_prodMk (mdifferentiableAt_id (I := I) (x := (1 : G)))
        (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, Fin d → ℝ))
          (c := (0 : Fin d → ℝ)) (x := (1 : G)))
      have hu := congrFun (congrArg DFunLike.coe h) u
      rw [mfderiv_id, mfderiv_const] at hu
      exact hu
    have hβ_deriv : mfderiv 𝓘(ℝ, Fin d → ℝ) (I.prod 𝓘(ℝ, Fin d → ℝ))
        (fun w : Fin d → ℝ ↦ ((1 : G), w)) 0 v = v0 := by
      have h := mfderiv_prodMk (mdifferentiableAt_const (I := 𝓘(ℝ, Fin d → ℝ))
          (I' := I) (c := (1 : G)) (x := (0 : Fin d → ℝ)))
        (mdifferentiableAt_id (I := 𝓘(ℝ, Fin d → ℝ)) (x := (0 : Fin d → ℝ)))
      have hv := congrFun (congrArg DFunLike.coe h) v
      rw [mfderiv_const, mfderiv_id] at hv
      exact hv
    have hFα : F ∘ (fun g : G ↦ (g, (0 : Fin d → ℝ))) = fun g : G ↦ g • x₀ := by
      ext g; simp [F, hσ0]
    have hFβ : F ∘ (fun w : Fin d → ℝ ↦ ((1 : G), w)) = σ := by
      ext w; simp [F]
    have h1 : mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) u0 = D₀' u := by
      have hc := mfderiv_comp (1 : G) hF_mdiff hα
      have hcu : mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ))
          (mfderiv I (I.prod 𝓘(ℝ, Fin d → ℝ)) (fun g : G ↦ (g, (0 : Fin d → ℝ))) 1 u) =
          mfderiv I I' (F ∘ fun g : G ↦ (g, (0 : Fin d → ℝ))) 1 u :=
        congrFun (congrArg DFunLike.coe hc.symm) u
      rw [hα_deriv] at hcu
      exact hcu.trans (by rw [hFα]; rfl)
    have h2 : mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) v0 = ι v := by
      have hc := mfderiv_comp (0 : Fin d → ℝ) hF_mdiff hβ
      have hcv : mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ))
          (mfderiv 𝓘(ℝ, Fin d → ℝ) (I.prod 𝓘(ℝ, Fin d → ℝ))
            (fun w : Fin d → ℝ ↦ ((1 : G), w)) 0 v) =
          mfderiv 𝓘(ℝ, Fin d → ℝ) I' (F ∘ fun w : Fin d → ℝ ↦ ((1 : G), w)) 0 v :=
        congrFun (congrArg DFunLike.coe hc.symm) v
      rw [hβ_deriv] at hcv
      exact hcv.trans (by rw [hFβ, hmfderiv_σ]; rfl)
    have hmap : mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) (u0 + v0) =
        mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) u0 +
          mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) v0 :=
      map_add _ u0 v0
    have huv_eq :
        ((u, v) : TangentSpace (I.prod 𝓘(ℝ, Fin d → ℝ)) ((1 : G), (0 : Fin d → ℝ))) =
          u0 + v0 :=
      Prod.ext (add_zero u).symm (zero_add v).symm
    have hL₀_apply : L₀.toContinuousLinearMap (u, v) = D₀' u + ι v := rfl
    change L₀.toContinuousLinearMap (u, v) =
      mfderiv (I.prod 𝓘(ℝ, Fin d → ℝ)) I' F ((1 : G), (0 : Fin d → ℝ)) (u, v)
    rw [hL₀_apply, huv_eq, hmap, h1, h2]
    rfl
  have hloc₀ : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, Fin d → ℝ)) I' ∞ F (1, 0) :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hF_smooth (isOpen_univ.prod hT₀_open)
      ⟨mem_univ _, h0T₀⟩ BoundarylessManifold.isInteriorPoint (by simp) hL₀_eq
  obtain ⟨N₁, hN₁, hinj₁⟩ := hloc₀.exists_mem_nhds_injOn
  let N : Set (G × (Fin d → ℝ)) :=
    (N₁ ∩ {p | IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, Fin d → ℝ)) I' ∞ F p}) ∩ (Set.univ ×ˢ T₀)
  have hN : N ∈ 𝓝 ((1 : G), (0 : Fin d → ℝ)) :=
    Filter.inter_mem (Filter.inter_mem hN₁ hloc₀.eventually)
      ((isOpen_univ.prod hT₀_open).mem_nhds ⟨mem_univ _, h0T₀⟩)
  obtain ⟨V₁, hV₁, U₁, hU₁, hVU₁⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨U₂, hU₂, hinj₂⟩ := ProperSMul.exists_mem_nhds_injOn_smul_slice hσ_cont
    (by rw [hσ0]; exact hstab x₀) hN (hinj₁.mono (inter_subset_left.trans inter_subset_left))
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  have hUT₀ : U ⊆ T₀ := fun v hv ↦
    ((hVU₁ (Set.mk_mem_prod (mem_of_mem_nhds hV₁) (hU_sub hv).1)).2).2
  have hinj_U : InjOn F (Set.univ ×ˢ U) :=
    hinj₂.mono (Set.prod_mono Subset.rfl fun _ hv ↦ (hU_sub hv).2)
  have hloc_all : ∀ (g : G), ∀ v ∈ U,
      IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, Fin d → ℝ)) I' ∞ F (g, v) := by
    intro g v hv
    have h1v : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, Fin d → ℝ)) I' ∞ F (1, v) :=
      (hVU₁ ⟨mem_of_mem_nhds hV₁, (hU_sub hv).1⟩).1.2
    let L_G : (G × (Fin d → ℝ)) ≃ₘ^∞⟮I.prod 𝓘(ℝ, Fin d → ℝ), I.prod 𝓘(ℝ, Fin d → ℝ)⟯
        (G × (Fin d → ℝ)) :=
      (Diffeomorph.smul I I ∞ g).prodCongr (Diffeomorph.refl 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) ∞)
    let L_M : M ≃ₘ^∞⟮I', I'⟯ M := Diffeomorph.smul I I' ∞ g
    have hcomp : L_M ∘ F ∘ L_G.symm = F := by
      ext ⟨k, w⟩
      simp [L_M, L_G, F, mul_smul]
    have hL_G_symm : L_G.symm (g, v) = (1, v) := by
      simp [L_G]
    have hloc_g := ((L_G.symm.isLocalDiffeomorph (g, v)).comp (hg := hL_G_symm ▸ h1v)).comp
      (hg := L_M.isLocalDiffeomorph (F (L_G.symm (g, v))))
    simpa only [hcomp] using hloc_g
  have hF_open : ∀ W ⊆ U, IsOpen W → IsOpen (F '' (Set.univ ×ˢ W)) := by
    intro W hWU hW
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨⟨g, v⟩, ⟨-, hvW⟩, rfl⟩
    have hloc := hloc_all g v (hWU hvW)
    let Φ := hloc.localInverse
    have hA_open : IsOpen (Φ.source ∩ Φ ⁻¹' (Set.univ ×ˢ W)) :=
      Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source
        (isOpen_univ.prod hW)
    refine mem_nhds_iff.mpr ⟨Φ.source ∩ Φ ⁻¹' (Set.univ ×ˢ W), ?_, hA_open, ?_⟩
    · rintro z ⟨hz_src, hz_pre⟩
      refine ⟨Φ z, hz_pre, ?_⟩
      exact hloc.localInverse_right_inv hz_src
    · refine ⟨hloc.localInverse_mem_source, ?_⟩
      rw [mem_preimage, hloc.localInverse_left_inv hloc.localInverse_mem_target]
      exact ⟨mem_univ _, hvW⟩
  let proj := Quotient.mk (orbitRel G M)
  let φ : U → orbitRel.Quotient G M := fun v ↦ proj (σ v.1)
  have hφ_cont : Continuous φ :=
    continuous_quotient_mk'.comp
      (hσ_smooth.continuousOn.comp_continuous continuous_subtype_val fun v ↦ hUT₀ v.2)
  have hφ_inj : Function.Injective φ := by
    have hinj_q := (injOn_smul_univ_prod_iff.mp hinj_U).2
    intro v₁ v₂ hv
    exact Subtype.ext (hinj_q v₁.2 v₂.2 hv)
  have hφ_open : IsOpenMap φ := by
    intro W_U hW_U
    let W : Set (Fin d → ℝ) := Subtype.val '' W_U
    have hW_open : IsOpen W := hU_open.isOpenEmbedding_subtypeVal.isOpenMap W_U hW_U
    have hWU : W ⊆ U := by
      rintro w ⟨v, -, rfl⟩
      exact v.2
    have himg : φ '' W_U = proj '' (F '' (Set.univ ×ˢ W)) := by
      ext q
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨σ v.1, ⟨(1, v.1), ⟨mem_univ _, ⟨v, hv, rfl⟩⟩, by simp [F]⟩, rfl⟩
      · rintro ⟨_, ⟨⟨g, w⟩, ⟨-, v, hv, rfl⟩, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        exact (Quotient.sound ⟨g, rfl⟩ : proj (g • σ v.1) = proj (σ v.1)).symm
    rw [himg]
    exact isOpenMap_orbitRelQuotientMk G M _ (hF_open W hWU hW_open)
  have hφ_oe : Topology.IsOpenEmbedding φ :=
    .of_continuous_injective_isOpenMap hφ_cont hφ_inj hφ_open
  have : Nonempty U := ⟨⟨0, h0U⟩⟩
  let c₁ := (hφ_oe.toOpenPartialHomeomorph φ).symm
  let c₂ := hU_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let e : OpenPartialHomeomorph (orbitRel.Quotient G M) (Fin d → ℝ) := c₁.trans c₂
  have he_src : e.source = (fun v ↦ proj (σ v)) '' U := by
    rw [OpenPartialHomeomorph.trans_source]
    ext q
    simp only [c₁, c₂, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      mem_range, Subtype.exists]
    simp [φ]
  have he_tgt : e.target = U := by
    rw [OpenPartialHomeomorph.trans_target]
    simp only [c₁, c₂, OpenPartialHomeomorph.symm_target,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have he_apply : ∀ v ∈ U, e (proj (σ v)) = v := fun v hv ↦ by
    have hc₁ : c₁ (φ ⟨v, hv⟩) = ⟨v, hv⟩ := hφ_oe.toOpenPartialHomeomorph_left_inv
    change c₂ (c₁ (φ ⟨v, hv⟩)) = v
    rw [hc₁]
    exact rfl
  have he_symm : ∀ v ∈ U, e.symm v = proj (σ v) := fun v hv ↦ by
    have hv_range : v ∈ Set.range (Subtype.val : U → Fin d → ℝ) := ⟨⟨v, hv⟩, rfl⟩
    have hc₂ : c₂.symm v = ⟨v, hv⟩ := by
      have hr : Subtype.val (c₂.symm v) = v :=
        hU_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv
          (f := (Subtype.val : U → Fin d → ℝ)) hv_range
      exact Subtype.ext hr
    change c₁.symm (c₂.symm v) = proj (σ v)
    rw [hc₂]
    exact rfl
  exact ⟨U, σ, e, hU_open, h0U, hσ0, hσ_smooth.mono hUT₀, he_src, he_tgt,
    he_apply, he_symm, hloc_all⟩

end QuotientManifoldSlice

section QuotientManifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ProperSMul G M]

/-- **Quotient Manifold Theorem (explicit dimension).** Suppose a finite-dimensional real Lie
group `G` acts smoothly, freely, and properly on a smooth manifold `M`. Then the orbit space
`MulAction.orbitRel.Quotient G M` admits a smooth manifold structure modeled on
`Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ` for which the canonical projection
`Quotient.mk (MulAction.orbitRel G M)` is a smooth submersion. -/
theorem exists_quotientManifold_of_finrank
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M]
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) :
    ∃ C : ChartedSpace (Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ)
        (orbitRel.Quotient G M),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) ∞
          (orbitRel.Quotient G M) ∧
        Manifold.IsSubmersion I'
          𝓘(ℝ, Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ) ∞
          (Quotient.mk (orbitRel G M)) := by
  classical
  let d := Module.finrank ℝ E' - Module.finrank ℝ E
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty (orbitRel.Quotient G M) := ⟨fun q ↦ hM.false q.out⟩
    let C : ChartedSpace (Fin d → ℝ) (orbitRel.Quotient G M) :=
      ChartedSpace.empty (Fin d → ℝ) (orbitRel.Quotient G M)
    let _ := C
    have hman : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (orbitRel.Quotient G M) :=
      isManifold_of_contDiffOn _ _ _ fun _ _ he _ ↦ (Set.mem_empty_iff_false _).mp he |>.elim
    have hcont : ContMDiff I' 𝓘(ℝ, Fin d → ℝ) ∞ (Quotient.mk (orbitRel G M)) :=
      fun x ↦ isEmptyElim x
    have hsub : Manifold.IsSubmersion I' 𝓘(ℝ, Fin d → ℝ) ∞ (Quotient.mk (orbitRel G M)) :=
      (hcont.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
        fun x ↦ isEmptyElim x).isSubmersion
    exact ⟨C, hman, hsub⟩
  let proj := Quotient.mk (orbitRel G M)
  choose U σ e hU_open h0U hσ0 hσ_smooth he_src he_tgt he_apply he_symm hloc_all using
    fun q : orbitRel.Quotient G M ↦ exists_slice_chart_at (I := I) (I' := I') hfree q.out
  let C : ChartedSpace (Fin d → ℝ) (orbitRel.Quotient G M) :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := fun q ↦ by
        rw [he_src q]
        exact ⟨0, h0U q, by dsimp; rw [hσ0 q]; exact Quotient.out_eq q⟩
      chart_mem_atlas := fun q ↦ Set.mem_range_self q }
  let _ := C
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hman : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (orbitRel.Quotient G M) := by
    refine isManifold_of_contDiffOn 𝓘(ℝ, Fin d → ℝ) ∞ (orbitRel.Quotient G M) ?_
    rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id, Function.comp_id, Function.id_comp]
    intro v hv
    have hv₁ : v ∈ U q₁ := by
      have hv' : v ∈ (e q₁).target := hv.1
      rwa [he_tgt q₁] at hv'
    have hv₂_src : (e q₁).symm v ∈ (e q₂).source := hv.2
    rw [he_symm q₁ v hv₁, he_src q₂] at hv₂_src
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := hv₂_src
    obtain ⟨g₂, hg₂⟩ := Quotient.exact hv₂_eq.symm
    have hloc₂ := hloc_all q₂ g₂ v₂ hv₂
    let Φ := hloc₂.localInverse
    have hσ₁_at : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I' ∞ (σ q₁) v :=
      (hσ_smooth q₁).contMDiffAt ((hU_open q₁).mem_nhds hv₁)
    have hsrc : σ q₁ v ∈ Φ.source := by
      change σ q₁ v ∈ hloc₂.localInverse.source
      rw [← hg₂]
      exact hloc₂.localInverse_mem_source
    have hΦ_at : ContMDiffAt I' (I.prod 𝓘(ℝ, Fin d → ℝ)) ∞ Φ (σ q₁ v) :=
      Φ.contMDiffOn_toFun.contMDiffAt (hloc₂.localInverse_open_source.mem_nhds hsrc)
    have hsnd_at : ContMDiffAt (I.prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin d → ℝ) ∞
        (Prod.snd : G × (Fin d → ℝ) → Fin d → ℝ) (Φ (σ q₁ v)) :=
      contMDiff_snd.contMDiffAt
    have hcoord_smooth : ContDiffAt ℝ ∞ (fun w ↦ (Φ (σ q₁ w)).2) v :=
      contMDiffAt_iff_contDiffAt.mp (hsnd_at.comp v (hΦ_at.comp v hσ₁_at))
    have hΦv_snd : (Φ (σ q₁ v)).2 ∈ U q₂ := by
      have hleft : hloc₂.localInverse (g₂ • σ q₂ v₂) = (g₂, v₂) :=
        hloc₂.localInverse_left_inv hloc₂.localInverse_mem_target
      change (hloc₂.localInverse (σ q₁ v)).2 ∈ U q₂
      rw [← hg₂, hleft]
      exact hv₂
    have hw_nhds : (U q₁ ∩ (σ q₁ ⁻¹' Φ.source ∩
        (fun w ↦ (Φ (σ q₁ w)).2) ⁻¹' U q₂)) ∈ 𝓝 v :=
      Filter.inter_mem ((hU_open q₁).mem_nhds hv₁)
        (Filter.inter_mem
          (hσ₁_at.continuousAt.preimage_mem_nhds (hloc₂.localInverse_open_source.mem_nhds hsrc))
          ((hsnd_at.comp v (hΦ_at.comp v hσ₁_at)).continuousAt.preimage_mem_nhds
            ((hU_open q₂).mem_nhds hΦv_snd)))
    have hev : (e q₁).symm.trans (e q₂) =ᶠ[𝓝 v] fun w ↦ (Φ (σ q₁ w)).2 := by
      filter_upwards [hw_nhds] with w ⟨hw₁, hw_src, hw₂⟩
      have hright : (Φ (σ q₁ w)).1 • σ q₂ ((Φ (σ q₁ w)).2) = σ q₁ w :=
        hloc₂.localInverse_right_inv hw_src
      have hq_eq : proj (σ q₁ w) = proj (σ q₂ (Φ (σ q₁ w)).2) :=
        Quotient.sound ⟨(Φ (σ q₁ w)).1, hright⟩
      change (e q₂) ((e q₁).symm w) = (Φ (σ q₁ w)).2
      dsimp only [proj] at hq_eq
      rw [he_symm q₁ w hw₁, hq_eq, he_apply q₂ _ hw₂]
    exact (hcoord_smooth.congr_of_eventuallyEq hev).contDiffWithinAt
  have hproj_smooth : ContMDiff I' 𝓘(ℝ, Fin d → ℝ) ∞ proj := by
    intro x
    let q := proj x
    have hqx : proj (σ q 0) = q := by rw [hσ0 q]; exact Quotient.out_eq q
    obtain ⟨g, hg⟩ := Quotient.exact hqx.symm
    have hloc := hloc_all q g 0 (h0U q)
    let Φ := hloc.localInverse
    have hx_src : x ∈ Φ.source := by
      change x ∈ hloc.localInverse.source
      rw [← hg]
      exact hloc.localInverse_mem_source
    have hΦ_at : ContMDiffAt I' (I.prod 𝓘(ℝ, Fin d → ℝ)) ∞ Φ x :=
      Φ.contMDiffOn_toFun.contMDiffAt (hloc.localInverse_open_source.mem_nhds hx_src)
    have hΦx_snd : (Φ x).2 ∈ U q := by
      have hleft : hloc.localInverse (g • σ q 0) = (g, 0) :=
        hloc.localInverse_left_inv hloc.localInverse_mem_target
      change (hloc.localInverse x).2 ∈ U q
      rw [← hg, hleft]
      exact h0U q
    have hsnd_at : ContMDiffAt (I.prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin d → ℝ) ∞
        (Prod.snd : G × (Fin d → ℝ) → Fin d → ℝ) (Φ x) :=
      contMDiff_snd.contMDiffAt
    have hy_nhds : (Φ.source ∩ (fun y ↦ (Φ y).2) ⁻¹' U q) ∈ 𝓝 x :=
      Filter.inter_mem (hloc.localInverse_open_source.mem_nhds hx_src)
        ((hsnd_at.comp x hΦ_at).continuousAt.preimage_mem_nhds ((hU_open q).mem_nhds hΦx_snd))
    rw [contMDiffAt_iff_target]
    refine ⟨continuous_quotient_mk'.continuousAt, ?_⟩
    have hcoord : ContMDiffAt I' 𝓘(ℝ, Fin d → ℝ) ∞ (fun y ↦ (Φ y).2) x :=
      hsnd_at.comp x hΦ_at
    refine hcoord.congr_of_eventuallyEq ?_
    filter_upwards [hy_nhds] with y ⟨hy_src, hy₂⟩
    have hright : (Φ y).1 • σ q ((Φ y).2) = y := hloc.localInverse_right_inv hy_src
    have hq_eq : proj y = proj (σ q (Φ y).2) := Quotient.sound ⟨(Φ y).1, hright⟩
    change extChartAt 𝓘(ℝ, Fin d → ℝ) q (proj y) = (Φ y).2
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
    change e q (proj y) = (Φ y).2
    dsimp only [proj] at hq_eq ⊢
    rw [hq_eq, he_apply q _ hy₂]
  have hproj_surj : ∀ x : M, Function.Surjective (mfderiv I' 𝓘(ℝ, Fin d → ℝ) proj x) := by
    intro x
    let q := proj x
    have hqx : proj (σ q 0) = q := by rw [hσ0 q]; exact Quotient.out_eq q
    obtain ⟨g, hg⟩ := Quotient.exact hqx.symm
    let s : orbitRel.Quotient G M → M := fun y ↦ g • σ q (e q y)
    have he_q0 : e q q = 0 := by
      have hq_eq : e q q = e q (proj (σ q 0)) := congrArg (e q) hqx.symm
      rw [hq_eq]
      exact he_apply q 0 (h0U q)
    have he_at : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (e q) q :=
      contMDiffAt_extChartAt (I := 𝓘(ℝ, Fin d → ℝ)) (x := q) (n := ∞)
    have hσ_at : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I' ∞ (σ q) (e q q) := by
      rw [he_q0]
      exact (hσ_smooth q).contMDiffAt ((hU_open q).mem_nhds (h0U q))
    have hg_smul : ContMDiff I' I' ∞ (fun z : M ↦ g • z) :=
      (contMDiff_smul (I := I) (I' := I')).comp (contMDiff_const.prodMk contMDiff_id)
    have hs_at : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I' ∞ s q :=
      (hg_smul (σ q (e q q))).comp q (hσ_at.comp q he_at)
    have hs_eq : s q = x := by simp [s, he_q0, hg]
    have hprojs_ev : proj ∘ s =ᶠ[𝓝 q] id := by
      filter_upwards [(e q).open_source.mem_nhds (C.mem_chart_source q)] with y hy
      have hey : e q y ∈ U q := by
        rw [← he_tgt q]
        exact (e q).map_source hy
      change proj (g • σ q (e q y)) = y
      have horb : proj (g • σ q (e q y)) = proj (σ q (e q y)) := Quotient.sound ⟨g, rfl⟩
      rw [horb]
      dsimp only [proj]
      rw [← he_symm q (e q y) hey, (e q).left_inv hy]
    have hdiff_s : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I' s q := hs_at.mdifferentiableAt hn0
    have hdiff_proj : MDifferentiableAt I' 𝓘(ℝ, Fin d → ℝ) proj (s q) := by
      rw [hs_eq]
      exact (hproj_smooth x).mdifferentiableAt hn0
    have hc := mfderiv_comp q hdiff_proj hdiff_s
    have h_id :=
      ((hasMFDerivAt_id (I := 𝓘(ℝ, Fin d → ℝ)) q).congr_of_eventuallyEq_abuse hprojs_ev).mfderiv
    intro w
    refine ⟨mfderiv 𝓘(ℝ, Fin d → ℝ) I' s q w, ?_⟩
    have hc_eq : (mfderiv I' 𝓘(ℝ, Fin d → ℝ) proj (s q))
        ((mfderiv 𝓘(ℝ, Fin d → ℝ) I' s q) w) = w :=
      congrFun (congrArg DFunLike.coe (hc.symm.trans h_id)) w
    rwa [← hs_eq]
  have hsub : Manifold.IsSubmersion I' 𝓘(ℝ, Fin d → ℝ) ∞ proj :=
    (hproj_smooth.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
      hproj_surj).isSubmersion
  exact ⟨C, hman, hsub⟩

/-- **Quotient Manifold Theorem.** For a smooth, free, proper action of a finite-dimensional real
Lie group `G` on a smooth manifold `M`, the orbit space `MulAction.orbitRel.Quotient G M` admits
a smooth manifold structure of dimension `d` (with `d + Module.finrank ℝ E = Module.finrank ℝ E'`
whenever `M` is nonempty) for which `Quotient.mk (MulAction.orbitRel G M)` is a smooth
submersion. -/
theorem exists_quotientManifold
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M]
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) :
    ∃ (d : ℕ) (C : ChartedSpace (Fin d → ℝ) (orbitRel.Quotient G M)),
      (Nonempty M → d + Module.finrank ℝ E = Module.finrank ℝ E') ∧
      let _ := C
      IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (orbitRel.Quotient G M) ∧
        Manifold.IsSubmersion I' 𝓘(ℝ, Fin d → ℝ) ∞ (Quotient.mk (orbitRel G M)) := by
  obtain ⟨C, hman, hsub⟩ := exists_quotientManifold_of_finrank (I' := I') I hfree
  refine ⟨Module.finrank ℝ E' - Module.finrank ℝ E, C, ?_, hman, hsub⟩
  rintro ⟨x⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G) (X := M)
  have hx : stabilizer G x = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ hfree g x (mem_stabilizer_iff.mp hg)
  have hinj : Function.Injective (mfderiv I I' (fun g : G ↦ g • x) 1) :=
    injective_mfderiv_smul_const_one hx
  exact Nat.sub_add_cancel (LinearMap.finrank_le_finrank_of_injective hinj)

end QuotientManifold

section QuotientManifoldUniqueness

private theorem contMDiff_of_submersions
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀) [I₀.Boundaryless]
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {Q₁ : Type*} [TopologicalSpace Q₁] [C₁ : ChartedSpace H₁ Q₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    {Q₂ : Type*} [TopologicalSpace Q₂] [C₂ : ChartedSpace H₂ Q₂]
    {π₁ : M₀ → Q₁} {π₂ : M₀ → Q₂} {φ : Q₁ → Q₂}
    (hsurj : Function.Surjective π₁)
    (hcomm : ∀ x : M₀, φ (π₁ x) = π₂ x)
    (hsub₁ : Manifold.IsSubmersion I₀ I₁ ∞ π₁)
    (hsub₂ : Manifold.IsSubmersion I₀ I₂ ∞ π₂) :
    ContMDiff I₁ I₂ ∞ φ := by
  intro q
  obtain ⟨x, rfl⟩ := hsurj q
  obtain ⟨U, hU, hxU, s, _, hs_smooth, hs_sec⟩ :=
    (hsub₁.isSubmersionAt x).exists_contMDiffOn_section
  have hcomp : ContMDiffAt I₁ I₂ ∞ (π₂ ∘ s) (π₁ x) :=
    (hsub₂.contMDiff.comp_contMDiffOn hs_smooth).contMDiffAt (hU.mem_nhds hxU)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  change φ y = π₂ (s y)
  conv_lhs => rw [← hs_sec y hy, hcomm (s y)]

variable {G : Type*} [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-- **Uniqueness of smooth structure on the orbit quotient (canonical diffeomorphism).**
If `C₁` and `C₂` are two `ChartedSpace` structures on `MulAction.orbitRel.Quotient G M` for
both of which the canonical projection `Quotient.mk (MulAction.orbitRel G M)` is a `C^∞`
submersion, then the identity map is a `C^∞` diffeomorphism between the two resulting
manifolds. -/
def quotientManifoldDiffeomorph
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    (C₁ : ChartedSpace H₁ (orbitRel.Quotient G M))
    (C₂ : ChartedSpace H₂ (orbitRel.Quotient G M))
    (hsub₁ : let _ := C₁; Manifold.IsSubmersion I' I₁ ∞ (Quotient.mk (orbitRel G M)))
    (hsub₂ : let _ := C₂; Manifold.IsSubmersion I' I₂ ∞ (Quotient.mk (orbitRel G M))) :
    @Diffeomorph ℝ _ E₁ _ _ E₂ _ _ H₁ _ H₂ _ I₁ I₂
      (orbitRel.Quotient G M) _ C₁ (orbitRel.Quotient G M) _ C₂ ∞ where
  toEquiv := Equiv.refl (orbitRel.Quotient G M)
  contMDiff_toFun :=
    contMDiff_of_submersions I' I₁ (C₁ := C₁) I₂ (C₂ := C₂)
      Quotient.mk_surjective (fun _ ↦ rfl) hsub₁ hsub₂
  contMDiff_invFun :=
    contMDiff_of_submersions I' I₂ (C₁ := C₂) I₁ (C₂ := C₁)
      Quotient.mk_surjective (fun _ ↦ rfl) hsub₂ hsub₁

/-- Evaluating `MulAction.quotientManifoldDiffeomorph` returns the point itself. -/
@[simp]
theorem quotientManifoldDiffeomorph_apply
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    (C₁ : ChartedSpace H₁ (orbitRel.Quotient G M))
    (C₂ : ChartedSpace H₂ (orbitRel.Quotient G M))
    (hsub₁ : let _ := C₁; Manifold.IsSubmersion I' I₁ ∞ (Quotient.mk (orbitRel G M)))
    (hsub₂ : let _ := C₂; Manifold.IsSubmersion I' I₂ ∞ (Quotient.mk (orbitRel G M)))
    (q : orbitRel.Quotient G M) :
    quotientManifoldDiffeomorph I₁ I₂ C₁ C₂ hsub₁ hsub₂ q = q := by
  simp only [quotientManifoldDiffeomorph]
  rfl

/-- Evaluating the inverse of `MulAction.quotientManifoldDiffeomorph` returns the point itself. -/
@[simp]
theorem quotientManifoldDiffeomorph_symm_apply
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    (C₁ : ChartedSpace H₁ (orbitRel.Quotient G M))
    (C₂ : ChartedSpace H₂ (orbitRel.Quotient G M))
    (hsub₁ : let _ := C₁; Manifold.IsSubmersion I' I₁ ∞ (Quotient.mk (orbitRel G M)))
    (hsub₂ : let _ := C₂; Manifold.IsSubmersion I' I₂ ∞ (Quotient.mk (orbitRel G M)))
    (q : orbitRel.Quotient G M) :
    (quotientManifoldDiffeomorph I₁ I₂ C₁ C₂ hsub₁ hsub₂).symm q = q := by
  simp only [quotientManifoldDiffeomorph]
  rfl

/-- **Uniqueness of smooth structure on the orbit quotient.** Any two smooth manifold structures
on `MulAction.orbitRel.Quotient G M` making the orbit projection a `C^∞` submersion are
diffeomorphic via the identity map. -/
theorem quotientManifold_unique_diffeomorph
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    (C₁ : ChartedSpace H₁ (orbitRel.Quotient G M))
    (C₂ : ChartedSpace H₂ (orbitRel.Quotient G M))
    (hsub₁ : let _ := C₁; Manifold.IsSubmersion I' I₁ ∞ (Quotient.mk (orbitRel G M)))
    (hsub₂ : let _ := C₂; Manifold.IsSubmersion I' I₂ ∞ (Quotient.mk (orbitRel G M))) :
    ∃ Φ : @Diffeomorph ℝ _ E₁ _ _ E₂ _ _ H₁ _ H₂ _ I₁ I₂
        (orbitRel.Quotient G M) _ C₁ (orbitRel.Quotient G M) _ C₂ ∞,
      ∀ q : orbitRel.Quotient G M, Φ q = q :=
  ⟨quotientManifoldDiffeomorph I₁ I₂ C₁ C₂ hsub₁ hsub₂,
    quotientManifoldDiffeomorph_apply I₁ I₂ C₁ C₂ hsub₁ hsub₂⟩

end QuotientManifoldUniqueness

end MulAction
