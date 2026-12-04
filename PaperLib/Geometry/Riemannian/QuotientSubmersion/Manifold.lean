/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Submersion.Basic

import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Topology.Algebra.ProperAction.TransverseSlice

/-!
# Quotient Manifolds for Free Proper Lie Group Actions

Let $G$ be a finite-dimensional real Lie group acting smoothly, freely, and properly on a
finite-dimensional smooth Hausdorff manifold $M$ without boundary. Under standard Lean axioms,
this module establishes the quotient manifold theorem along the orbit projection
$\pi \colon M \to M / G$:

1. **Infinitesimal freeness and dimension count**:
   `TauCeti.Manifold.isotropy_eq_bot_of_isCancelSMul`,
   `TauCeti.Manifold.injective_eval_fundamental_of_isCancelSMul`,
   `TauCeti.Manifold.finrank_orbitTangent_eq`, and `TauCeti.Manifold.finrank_le_of_isCancelSMul`.
2. **Smooth quotient manifold theorem**:
   - `TauCeti.Manifold.QuotientModel`, `TauCeti.Manifold.freeProperQuotientChartedSpace`, and
     `TauCeti.Manifold.isManifold_freeProperQuotient`: smooth manifold structure on the orbit space
     `MulAction.orbitRel.Quotient G M` modeled on `Fin (dim E' - dim E) → ℝ`, glued from transverse
     slices.
   - `TauCeti.Manifold.t2Space_freeProperQuotient`: Hausdorffness of `M / G`.
   - `TauCeti.Manifold.contMDiff_quotientMk_freeProper`,
     `TauCeti.Manifold.isSubmersion_quotientMk_freeProper`,
     `TauCeti.Manifold.ker_mfderiv_quotientMk_freeProper`, and
     `TauCeti.Manifold.maximalAtlas_freeProperQuotient_eq_of_isSubmersion`: smoothness, submersion
     property, vertical kernel identification, and maximal-atlas uniqueness of $\pi$.
   - `TauCeti.Manifold.contMDiffAt_comp_quotientMk_freeProper_iff`,
     `TauCeti.Manifold.contMDiff_comp_quotientMk_freeProper_iff`,
     `TauCeti.Manifold.contMDiff_quotientLift_of_invariant`, and
     `TauCeti.Manifold.mdifferentiableAt_quotientLift_of_invariant`: universal property for smooth
     maps and invariant map descent.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Real Topology

namespace TauCeti.Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Model Space and Infinitesimal Freeness -/

/-- The local coordinate model space `Fin (dim E' - dim E) → ℝ` of the quotient manifold `M / G`
for a free proper action of a `dim E`-dimensional Lie group `G` on a `dim E'`-dimensional manifold
`M`. -/
abbrev QuotientModel (E E' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] : Type :=
  Fin (Module.finrank ℝ E' - Module.finrank ℝ E) → ℝ

section InfinitesimalFreeness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- A free smooth action of a finite-dimensional real Lie group has trivial infinitesimal isotropy
algebra at every point. -/
theorem isotropy_eq_bot_of_isCancelSMul [IsCancelSMul G M] (x : M) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Subsingleton (MulAction.stabilizer G x) := by
    rw [IsCancelSMul.stabilizer_eq_bot]
    infer_instance
  exact (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot
    (I := I) (I' := I')).1 inferInstance

/-- For a free smooth action, the infinitesimal action evaluation `ξ ↦ ξ_M(x)` is injective at
every point. -/
theorem injective_eval_fundamental_of_isCancelSMul [IsCancelSMul G M] (x : M) :
    Injective ((InfinitesimalAction.fundamental I G I' M).eval x) :=
  (InfinitesimalAction.isotropy_eq_bot_iff _ _).1 (isotropy_eq_bot_of_isCancelSMul (I := I) x)

/-- At every point of a free smooth Lie group action, the orbit tangent space has dimension equal to
the dimension of the acting Lie group. -/
theorem finrank_orbitTangent_eq [IsCancelSMul G M] (x : M) :
    Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) =
      Module.finrank ℝ E := by
  rw [InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ _
    (isotropy_eq_bot_of_isCancelSMul (I := I) x)]
  rfl

end InfinitesimalFreeness

/-- If a finite-dimensional Lie group acts smoothly and freely on a nonempty finite-dimensional
manifold, then the group dimension is at most the manifold dimension. -/
theorem finrank_le_of_isCancelSMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
    [MulAction G M] [ContMDiffSMul I I' ∞ G M] [IsCancelSMul G M] [Nonempty M] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [← finrank_orbitTangent_eq (I := I) (G := G) (I' := I') x]
  exact Submodule.finrank_le ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)

/-! ### 2. The Quotient Manifold Theorem -/

section QuotientManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]

omit [I'.Boundaryless] [T2Space M] [ProperSMul G M] [IsCancelSMul G M] in
private noncomputable def sliceComplement (x : M) : Submodule ℝ E' :=
  let horb : Submodule ℝ E' := (InfinitesimalAction.fundamental I G I' M).orbitTangent x
  (Submodule.exists_isCompl horb).choose

omit [I'.Boundaryless] [T2Space M] [ProperSMul G M] [IsCancelSMul G M] in
private lemma isCompl_sliceComplement (x : M) :
    IsCompl (α := Submodule ℝ E')
      ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)
      (sliceComplement I G I' x) :=
  let horb : Submodule ℝ E' := (InfinitesimalAction.fundamental I G I' M).orbitTangent x
  (Submodule.exists_isCompl horb).choose_spec

omit [ProperSMul G M] in
private lemma finrank_sliceComplement (x : M) :
    Module.finrank ℝ (sliceComplement I G I' x) =
      Module.finrank ℝ (QuotientModel E E') := by
  have horb := finrank_orbitTangent_eq (I := I) (G := G) (I' := I') x
  have hcomp := Submodule.finrank_add_eq_of_isCompl (isCompl_sliceComplement I G I' x)
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
    have : Nonempty M := ⟨x⟩
    exact finrank_le_of_isCancelSMul I G I' M
  change Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) +
      Module.finrank ℝ (sliceComplement I G I' x) = Module.finrank ℝ E' at hcomp
  rw [horb] at hcomp
  rw [Module.finrank_fin_fun]
  omega

omit [ProperSMul G M] in
private noncomputable def sliceModelEquiv (x : M) :
    QuotientModel E E' ≃L[ℝ] sliceComplement I G I' x :=
  (LinearEquiv.ofFinrankEq (QuotientModel E E') (sliceComplement I G I' x)
    (finrank_sliceComplement I G I' x).symm).toContinuousLinearEquiv

omit [ProperSMul G M] in
private noncomputable def sliceParam (x : M) (u : QuotientModel E E') : M :=
  (extChartAt I' x).symm (extChartAt I' x x + (sliceModelEquiv I G I' x u : E'))

omit [ProperSMul G M] in
private lemma sliceParam_zero (x : M) : sliceParam I G I' x 0 = x := by
  simp [sliceParam]

omit [ProperSMul G M] in
private lemma sliceParam_contMDiffAt_zero (x : M) :
    ContMDiffAt 𝓘(ℝ, QuotientModel E E') I' ∞ (sliceParam I G I' x) 0 := by
  let τ : QuotientModel E E' → E' := fun u ↦
    extChartAt I' x x + (sliceModelEquiv I G I' x u : E')
  have hτ : ContMDiff 𝓘(ℝ, QuotientModel E E') 𝓘(ℝ, E') ∞ τ :=
    (contDiff_const.add ((sliceComplement I G I' x).subtypeL.comp
      (sliceModelEquiv I G I' x).toContinuousLinearMap).contDiff).contMDiff
  have h0 : τ 0 ∈ (extChartAt I' x).target := by
    simp [τ]
  exact ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds h0)).comp 0 (hτ 0)

omit [ProperSMul G M] in
private lemma isLocalDiffeomorphAt_sliceSweep (x : M) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, QuotientModel E E')) I' ∞
      (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2) (1, 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hloc := isLocalDiffeomorphAt_smul_extChartAt_symm (I := I) (I' := I') (G := G)
    (isotropy_eq_bot_of_isCancelSMul (I := I) x) (isCompl_sliceComplement I G I' x)
  let Φ : (G × QuotientModel E E') ≃ₘ^∞⟮I.prod 𝓘(ℝ, QuotientModel E E'),
      I.prod 𝓘(ℝ, sliceComplement I G I' x)⟯ (G × sliceComplement I G I' x) :=
    { toEquiv := (Equiv.refl G).prodCongr (sliceModelEquiv I G I' x).toLinearEquiv.toEquiv
      contMDiff_toFun :=
        contMDiff_fst.prodMk ((sliceModelEquiv I G I' x).contDiff.contMDiff.comp contMDiff_snd)
      contMDiff_invFun :=
        contMDiff_fst.prodMk
          ((sliceModelEquiv I G I' x).symm.contDiff.contMDiff.comp contMDiff_snd) }
  have hcomp : (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2) =
      (fun p : G × sliceComplement I G I' x ↦
        p.1 • (extChartAt I' x).symm (extChartAt I' x x + p.2)) ∘ Φ := by
    ext ⟨g, u⟩
    rfl
  rw [hcomp]
  have hΦ0 : Φ (1, 0) = (1, 0) := Prod.ext rfl (sliceModelEquiv I G I' x).map_zero
  exact (Φ.isLocalDiffeomorph (1, 0)).comp (hg := hΦ0 ▸ hloc)

private lemma exists_sliceOpen (x : M) :
    ∃ U : TopologicalSpace.Opens (QuotientModel E E'),
      (0 : QuotientModel E E') ∈ U ∧
      ContMDiffOn 𝓘(ℝ, QuotientModel E E') I' ∞ (sliceParam I G I' x) U ∧
      InjOn (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2) (univ ×ˢ U) ∧
      ∀ u ∈ U, ∀ g : G,
        IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, QuotientModel E E')) I' ∞
          (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2) (g, u) := by
  have hloc := isLocalDiffeomorphAt_sliceSweep I G I' x
  obtain ⟨N, hN, hinjN⟩ := hloc.exists_mem_nhds_injOn
  obtain ⟨U₁, hU₁, hinjU₁⟩ := ProperSMul.exists_mem_nhds_injOn_smul_slice
    (sliceParam_contMDiffAt_zero I G I' x).continuousAt
    (by rw [sliceParam_zero]; exact IsCancelSMul.stabilizer_eq_bot x) hN hinjN
  have hforall := hloc.eventually_forall_smul_slice
  let τ : QuotientModel E E' → E' := fun u ↦
    extChartAt I' x x + (sliceModelEquiv I G I' x u : E')
  have hτ : ContMDiff 𝓘(ℝ, QuotientModel E E') 𝓘(ℝ, E') ∞ τ :=
    (contDiff_const.add ((sliceComplement I G I' x).subtypeL.comp
      (sliceModelEquiv I G I' x).toContinuousLinearMap).contDiff).contMDiff
  have htarget : τ ⁻¹' (extChartAt I' x).target ∈ 𝓝 (0 : QuotientModel E E') :=
    ((isOpen_extChartAt_target x).preimage hτ.continuous).mem_nhds
      (by simp [τ])
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0⟩ :=
    (_root_.mem_nhds_iff).mp (inter_mem hU₁ (inter_mem hforall htarget))
  refine ⟨⟨U₀, hU₀_open⟩, h0, ?_, ?_, fun u hu g ↦ (hU₀_sub hu).2.1 g⟩
  · exact (contMDiffOn_extChartAt_symm (n := ∞) x).comp hτ.contMDiffOn
      fun u hu ↦ (hU₀_sub hu).2.2
  · exact hinjU₁.mono (Set.prod_mono_right fun u hu ↦ (hU₀_sub hu).1)

private noncomputable def sliceOpens (x : M) :
    TopologicalSpace.Opens (QuotientModel E E') :=
  (exists_sliceOpen I G I' x).choose

private lemma zero_mem_sliceOpens (x : M) :
    (0 : QuotientModel E E') ∈ sliceOpens I G I' x :=
  (exists_sliceOpen I G I' x).choose_spec.1

private lemma sliceParam_contMDiffOn (x : M) :
    ContMDiffOn 𝓘(ℝ, QuotientModel E E') I' ∞ (sliceParam I G I' x)
      (sliceOpens I G I' x) :=
  (exists_sliceOpen I G I' x).choose_spec.2.1

private lemma sliceSweep_injOn (x : M) :
    InjOn (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2)
      (univ ×ˢ (sliceOpens I G I' x : Set (QuotientModel E E'))) :=
  (exists_sliceOpen I G I' x).choose_spec.2.2.1

private lemma isLocalDiffeomorphAt_sliceSweep_of_mem (x : M)
    {u : QuotientModel E E'} (hu : u ∈ sliceOpens I G I' x) (g : G) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, QuotientModel E E')) I' ∞
      (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2) (g, u) :=
  (exists_sliceOpen I G I' x).choose_spec.2.2.2 u hu g

private noncomputable def sliceChartMap (x : M) :
    sliceOpens I G I' x → MulAction.orbitRel.Quotient G M :=
  fun u ↦ Quotient.mk (MulAction.orbitRel G M) (sliceParam I G I' x u.1)

private lemma isOpenEmbedding_sliceChartMap (x : M) :
    IsOpenEmbedding (sliceChartMap I G I' x) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · have hcont : ContinuousOn (sliceParam I G I' x) (sliceOpens I G I' x) :=
      (sliceParam_contMDiffOn I G I' x).continuousOn
    exact MulAction.isOpenQuotientMap_quotientMk.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp hcont)
  · intro u v huv
    have hinj := (MulAction.injOn_smul_univ_prod_iff.1
      (sliceSweep_injOn I G I' x)).2
    exact Subtype.ext (hinj u.2 v.2 huv)
  · intro W hW
    have hq := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)).isQuotientMap
    rw [← hq.isOpen_preimage]
    have hW' : IsOpen (Subtype.val '' W) :=
      (sliceOpens I G I' x).isOpenEmbedding'.isOpenMap _ hW
    have hpre : (Quotient.mk (MulAction.orbitRel G M) : M → MulAction.orbitRel.Quotient G M) ⁻¹'
        (sliceChartMap I G I' x '' W) =
        (fun p : G × QuotientModel E E' ↦ p.1 • sliceParam I G I' x p.2) ''
          (univ ×ˢ (Subtype.val '' W)) := by
      ext y
      constructor
      · rintro ⟨u, huW, hu⟩
        obtain ⟨g, hg⟩ := Quotient.exact hu
        dsimp only [sliceChartMap] at hg
        exact ⟨(g⁻¹, u.1), ⟨mem_univ _, ⟨u, huW, rfl⟩⟩, by dsimp; rw [← hg, inv_smul_smul]⟩
      · rintro ⟨⟨g, u⟩, ⟨-, u', hu'W, rfl⟩, rfl⟩
        exact ⟨u', hu'W, Eq.symm (Quotient.sound (s := MulAction.orbitRel G M) ⟨g, rfl⟩)⟩
    change IsOpen (Quotient.mk (MulAction.orbitRel G M) ⁻¹' (sliceChartMap I G I' x '' W))
    rw [hpre, isOpen_iff_mem_nhds]
    rintro y ⟨⟨g, u⟩, ⟨-, v, hvW, hvu⟩, rfl⟩
    dsimp only at hvu
    subst hvu
    have hloc := isLocalDiffeomorphAt_sliceSweep_of_mem I G I' x v.2 g
    set Ψ := hloc.localInverse
    have hΨ_src : g • sliceParam I G I' x v.1 ∈ Ψ.source := by
      simpa [Ψ] using hloc.localInverse_mem_source
    have hΨ_at : Ψ (g • sliceParam I G I' x v.1) = (g, v.1) := by
      simpa [Ψ] using hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hcont : ContinuousAt Ψ (g • sliceParam I G I' x v.1) :=
      (hloc.contMDiffAt_localInverse).continuousAt
    have hpre_open : Ψ.source ∩ Ψ ⁻¹' (univ ×ˢ (Subtype.val '' W)) ∈
        𝓝 (g • sliceParam I G I' x v.1) :=
      inter_mem (Ψ.open_source.mem_nhds hΨ_src)
        (hcont.preimage_mem_nhds (((isOpen_univ.prod hW').mem_nhds
          (by rw [hΨ_at]; exact ⟨mem_univ _, ⟨v, hvW, rfl⟩⟩))))
    refine Filter.mem_of_superset hpre_open ?_
    rintro z ⟨hz_src, hz_mem⟩
    refine ⟨Ψ z, hz_mem, ?_⟩
    exact hloc.localInverse_right_inv hz_src

private lemma sliceChartMap_cover :
    ∀ q : MulAction.orbitRel.Quotient G M,
      ∃ (x : M) (u : sliceOpens I G I' x),
        sliceChartMap I G I' x u = q := by
  intro q
  refine ⟨q.out, ⟨0, zero_mem_sliceOpens I G I' q.out⟩, ?_⟩
  simp [sliceChartMap, sliceParam_zero, Quotient.out_eq]

private lemma sliceChartMap_deck :
    ∀ (x y : M) (u : sliceOpens I G I' x) (v : sliceOpens I G I' y),
      sliceChartMap I G I' x u = sliceChartMap I G I' y v →
      ∃ T : sliceOpens I G I' x → sliceOpens I G I' y,
        ContMDiffAt 𝓘(ℝ, QuotientModel E E') 𝓘(ℝ, QuotientModel E E') ∞ T u ∧
        sliceChartMap I G I' y ∘ T =ᶠ[𝓝 u] sliceChartMap I G I' x := by
  intro x y u v huv
  obtain ⟨g₀, hg₀⟩ := Quotient.exact huv
  dsimp only [sliceChartMap] at hg₀
  have hinv_eq : g₀⁻¹ • sliceParam I G I' x u.1 = sliceParam I G I' y v.1 := by
    rw [← hg₀, inv_smul_smul]
  have hloc := isLocalDiffeomorphAt_sliceSweep_of_mem I G I' y v.2 1
  set Ψ := hloc.localInverse
  have hΨ_at : Ψ (sliceParam I G I' y v.1) = (1, v.1) := by
    simpa [Ψ, one_smul] using hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hΨ_cont : ContMDiffAt I' (I.prod 𝓘(ℝ, QuotientModel E E')) ∞ Ψ
      (g₀⁻¹ • sliceParam I G I' x u.1) := by
    rw [hinv_eq]
    simpa [Ψ, one_smul] using hloc.contMDiffAt_localInverse
  let S : QuotientModel E E' → QuotientModel E E' :=
    fun w ↦ (Ψ (g₀⁻¹ • sliceParam I G I' x w)).2
  have hSx : ContMDiffAt 𝓘(ℝ, QuotientModel E E') I' ∞
      (fun w ↦ g₀⁻¹ • sliceParam I G I' x w) u.1 :=
    (contMDiffAt_const (I := 𝓘(ℝ, QuotientModel E E')) (I' := I)).smul
      ((sliceParam_contMDiffOn I G I' x).contMDiffAt
        ((sliceOpens I G I' x).isOpen.mem_nhds u.2))
  have hS : ContMDiffAt 𝓘(ℝ, QuotientModel E E') 𝓘(ℝ, QuotientModel E E') ∞ S u.1 :=
    contMDiffAt_snd.comp u.1 (hΨ_cont.comp u.1 hSx)
  have hSu : S u.1 = v.1 := by
    simp [S, hinv_eq, hΨ_at]
  let V₀ := (sliceOpens I G I' y : Set (QuotientModel E E'))
  have hmem_V₀ : ∀ᶠ w in 𝓝 u.1, S w ∈ V₀ :=
    hS.continuousAt.preimage_mem_nhds
      (hSu ▸ (sliceOpens I G I' y).isOpen.mem_nhds v.2)
  have hright : ∀ᶠ w in 𝓝 u.1,
      (Ψ (g₀⁻¹ • sliceParam I G I' x w)).1 • sliceParam I G I' y (S w) =
        g₀⁻¹ • sliceParam I G I' x w := by
    have hmem_src : ∀ᶠ w in 𝓝 u.1, g₀⁻¹ • sliceParam I G I' x w ∈ Ψ.source :=
      hSx.continuousAt.preimage_mem_nhds
        (by
          rw [hinv_eq]
          simpa [Ψ, one_smul] using Ψ.open_source.mem_nhds hloc.localInverse_mem_source)
    filter_upwards [hmem_src] with w hw
    exact hloc.localInverse_right_inv hw
  classical
  let T : sliceOpens I G I' x → sliceOpens I G I' y :=
    fun w ↦ if hw : S w.1 ∈ V₀ then ⟨S w.1, hw⟩ else v
  have hTeq : (fun w : sliceOpens I G I' x ↦ (T w).1) =ᶠ[𝓝 u] S ∘ Subtype.val := by
    have hmem : ∀ᶠ w : sliceOpens I G I' x in 𝓝 u, S w.1 ∈ V₀ :=
      continuous_subtype_val.continuousAt.tendsto.eventually hmem_V₀
    filter_upwards [hmem] with w hw
    simp [T, hw]
  have hT_smooth : ContMDiffAt 𝓘(ℝ, QuotientModel E E') 𝓘(ℝ, QuotientModel E E') ∞ T u := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (hS.comp u (contMDiff_subtype_val u)).congr_of_eventuallyEq hTeq
  refine ⟨T, hT_smooth, ?_⟩
  have hmem : ∀ᶠ w : sliceOpens I G I' x in 𝓝 u,
      S w.1 ∈ V₀ ∧
        (Ψ (g₀⁻¹ • sliceParam I G I' x w.1)).1 • sliceParam I G I' y (S w.1) =
          g₀⁻¹ • sliceParam I G I' x w.1 :=
    continuous_subtype_val.continuousAt.tendsto.eventually (hmem_V₀.and hright)
  filter_upwards [hmem] with w ⟨hwV, hweq⟩
  simp only [Function.comp_apply, sliceChartMap, T, hwV, ↓reduceDIte]
  let g₁ := (Ψ (g₀⁻¹ • sliceParam I G I' x w.1)).1
  exact Quotient.sound ⟨g₁⁻¹ * g₀⁻¹, by
    dsimp
    rw [mul_smul, ← hweq, inv_smul_smul]⟩

private lemma isLocalDiffeomorphAt_sliceSweep_opens (x : M) (u : sliceOpens I G I' x)
    (g : G) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, QuotientModel E E')) I' ∞
      (fun p : G × sliceOpens I G I' x ↦ p.1 • sliceParam I G I' x p.2.1) (g, u) := by
  classical
  have hloc := isLocalDiffeomorphAt_sliceSweep_of_mem I G I' x u.2 g
  let h0 : sliceOpens I G I' x := ⟨0, zero_mem_sliceOpens I G I' x⟩
  let ψ : PartialDiffeomorph (I.prod 𝓘(ℝ, QuotientModel E E'))
      (I.prod 𝓘(ℝ, QuotientModel E E'))
      (G × sliceOpens I G I' x) (G × QuotientModel E E') ∞ :=
    { toFun := Prod.map id Subtype.val
      invFun := fun p ↦ (p.1, if hp : p.2 ∈ sliceOpens I G I' x then ⟨p.2, hp⟩ else h0)
      source := univ
      target := univ ×ˢ (sliceOpens I G I' x : Set (QuotientModel E E'))
      map_source' := by rintro ⟨a, v⟩ _; exact ⟨mem_univ _, v.2⟩
      map_target' := by rintro ⟨a, v⟩ _; exact mem_univ _
      left_inv' := by
        rintro ⟨a, v⟩ _
        refine Prod.ext rfl (Subtype.ext ?_)
        dsimp
        split_ifs with hv
        · rfl
        · exact False.elim (hv v.2)
      right_inv' := by
        rintro ⟨a, v⟩ ⟨_, hv⟩
        refine Prod.ext rfl ?_
        dsimp
        split_ifs with h
        · rfl
        · exact False.elim (h hv)
      open_source := isOpen_univ
      open_target := isOpen_univ.prod (sliceOpens I G I' x).isOpen
      contMDiffOn_toFun :=
        (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      contMDiffOn_invFun := by
        rintro ⟨a, v⟩ ⟨_, hv⟩
        have hinv_fst : ContMDiffAt (I.prod 𝓘(ℝ, QuotientModel E E')) I ∞
            Prod.fst (a, v) := contMDiffAt_fst
        have hinv_snd : ContMDiffAt (I.prod 𝓘(ℝ, QuotientModel E E'))
            𝓘(ℝ, QuotientModel E E') ∞
            (fun p : G × QuotientModel E E' ↦
              if hp : p.2 ∈ sliceOpens I G I' x then ⟨p.2, hp⟩ else h0) (a, v) := by
          rw [← ContMDiffAt.subtypeVal_comp_iff]
          refine contMDiffAt_snd.congr_of_eventuallyEq ?_
          filter_upwards [(continuous_snd.continuousAt.preimage_mem_nhds
            ((sliceOpens I G I' x).isOpen.mem_nhds hv))] with p hp
          dsimp
          split_ifs with h
          · rfl
          · exact False.elim (h hp)
        exact (hinv_fst.prodMk hinv_snd).contMDiffWithinAt }
  have hsub : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, QuotientModel E E'))
      (I.prod 𝓘(ℝ, QuotientModel E E')) ∞ (Prod.map id Subtype.val) (g, u) :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := ψ) (mem_univ _) fun _ _ ↦ rfl
  exact hsub.comp (hg := hloc)

section Defs

variable (M)

/-- The canonical smooth charted space structure on the orbit space `M / G` of a free, smooth,
proper Lie group action, glued from transverse local slices. -/
@[instance_reducible]
noncomputable def freeProperQuotientChartedSpace :
    ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding
    (φ := sliceChartMap I G I')
    (isOpenEmbedding_sliceChartMap I G I')
    (sliceChartMap_cover I G I')

/-- **The quotient manifold theorem for free proper Lie group actions**: the orbit space `M / G`
with its slice atlas is a smooth (`C^∞`) manifold modeled on `Fin (dim E' - dim E) → ℝ`. -/
theorem isManifold_freeProperQuotient :
    let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
      freeProperQuotientChartedSpace I G I' M
    IsManifold (𝓘(ℝ, QuotientModel E E')) ∞ (MulAction.orbitRel.Quotient G M) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding
    (φ := sliceChartMap I G I')
    (isOpenEmbedding_sliceChartMap I G I')
    (sliceChartMap_cover I G I')
    (sliceChartMap_deck I G I')

omit [T2Space M] [IsCancelSMul G M] in
/-- The orbit space of a proper action is Hausdorff (`T2Space`). -/
theorem t2Space_freeProperQuotient :
    T2Space (MulAction.orbitRel.Quotient G M) :=
  t2Space_quotient_mulAction_of_properSMul

/-- The orbit projection `π : M → M / G` is smooth (`C^∞`) for the quotient manifold structure. -/
theorem contMDiff_quotientMk_freeProper :
    let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
      freeProperQuotientChartedSpace I G I' M
    ContMDiff I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)) := by
  intro inst x
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := inst
  have := isManifold_freeProperQuotient I G I' M
  let h0 : sliceOpens I G I' x := ⟨0, zero_mem_sliceOpens I G I' x⟩
  have hφ := TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding
    (φ := sliceChartMap I G I')
    (isOpenEmbedding_sliceChartMap I G I')
    (sliceChartMap_cover I G I')
    (sliceChartMap_deck I G I') x h0
  let Φ : G × sliceOpens I G I' x → M :=
    fun p ↦ p.1 • sliceParam I G I' x p.2.1
  have hΦ := isLocalDiffeomorphAt_sliceSweep_opens I G I' x h0 1
  have hcomp : Quotient.mk (MulAction.orbitRel G M) ∘ Φ =
      sliceChartMap I G I' x ∘ Prod.snd := by
    ext ⟨g, u⟩
    exact Quotient.sound ⟨g, rfl⟩
  have hcomp_smooth : ContMDiffAt (I.prod 𝓘(ℝ, QuotientModel E E'))
      (𝓘(ℝ, QuotientModel E E')) ∞ (Quotient.mk (MulAction.orbitRel G M) ∘ Φ) (1, h0) := by
    rw [hcomp]
    exact hφ.comp (1, h0) contMDiffAt_snd
  have hΦx : Φ (1, h0) = x := by
    simp [Φ, h0, sliceParam_zero]
  have hev0 := hΦ.localInverse_eventuallyEq_right
  change (Φ ∘ hΦ.localInverse) =ᶠ[𝓝 (Φ (1, h0))] id at hev0
  have heq0 : Quotient.mk (MulAction.orbitRel G M) =ᶠ[𝓝 (Φ (1, h0))]
      (Quotient.mk (MulAction.orbitRel G M) ∘ Φ) ∘ hΦ.localInverse := by
    filter_upwards [hev0] with y hy
    exact congrArg (Quotient.mk (MulAction.orbitRel G M)) hy.symm
  have hres : ContMDiffAt I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)) (Φ (1, h0)) :=
    (hcomp_smooth.comp_of_eq hΦ.contMDiffAt_localInverse
      (hΦ.localInverse_left_inv hΦ.localInverse_mem_target)).congr_of_eventuallyEq heq0
  rwa [← hΦx]

/-- The orbit projection `π : M → M / G` is a smooth (`C^∞`) submersion for the quotient manifold
structure. -/
theorem isSubmersion_quotientMk_freeProper :
    let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
      freeProperQuotientChartedSpace I G I' M
    Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)) := by
  intro inst
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := inst
  have := isManifold_freeProperQuotient I G I' M
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  refine Manifold.IsSubmersionOfComplement.isSubmersion
    ((contMDiff_quotientMk_freeProper I G I' M).isSubmersionOfComplement_of_surjective_mfderiv
      (by simp) fun x ↦ ?_)
  let h0 : sliceOpens I G I' x := ⟨0, zero_mem_sliceOpens I G I' x⟩
  let σ : sliceOpens I G I' x → M := sliceParam I G I' x ∘ Subtype.val
  have hσ_diff : MDifferentiableAt 𝓘(ℝ, QuotientModel E E') I' σ h0 :=
    (((sliceParam_contMDiffOn I G I' x).contMDiffAt
      ((sliceOpens I G I' x).isOpen.mem_nhds h0.2)).comp h0
        (contMDiff_subtype_val h0)).mdifferentiableAt (by simp)
  have hπ_diff : MDifferentiableAt I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (σ h0) :=
    (contMDiff_quotientMk_freeProper I G I' M (σ h0)).mdifferentiableAt (by simp)
  have hφ_loc := TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding
    (φ := sliceChartMap I G I')
    (isOpenEmbedding_sliceChartMap I G I')
    (sliceChartMap_cover I G I')
    (sliceChartMap_deck I G I') x h0
  have hφ_surj : Surjective (mfderiv 𝓘(ℝ, QuotientModel E E') (𝓘(ℝ, QuotientModel E E'))
      (sliceChartMap I G I' x) h0) :=
    (hφ_loc.isInvertible_mfderiv (by simp)).surjective
  have hcomp : sliceChartMap I G I' x = Quotient.mk (MulAction.orbitRel G M) ∘ σ := rfl
  have hσx : σ h0 = x := by
    simp [σ, h0, sliceParam_zero]
  rw [hcomp, mfderiv_comp h0 hπ_diff hσ_diff, hσx] at hφ_surj
  exact Surjective.of_comp hφ_surj

end Defs

omit [ProperSMul G M] in
/-- For any `C^∞` manifold structure on `M / G` making the orbit projection `π` a `C^∞`
submersion, the kernel of `dπ_x` equals the orbit tangent space `𝔤 · x`. -/
theorem ker_mfderiv_eq_orbitTangent_of_isSubmersion
    [c : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (x : M) :
    (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x).ker =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  have : Nonempty M := ⟨x⟩
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ E' :=
    finrank_le_of_isCancelSMul I G I' M
  let D := mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x
  have hsurj : Surjective D := hsub.surjective_mfderiv (by simp) x
  have hrank : Module.finrank ℝ D.ker = Module.finrank ℝ E := by
    have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
    change Module.finrank ℝ (QuotientModel E E') + Module.finrank ℝ D.ker =
      Module.finrank ℝ E' at h
    rw [Module.finrank_fin_fun] at h
    omega
  have horb_le : (InfinitesimalAction.fundamental I G I' M).orbitTangent x ≤ D.ker := by
    rintro v hv
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]
    have hconst : Quotient.mk (MulAction.orbitRel G M) ∘ (fun g : G ↦ g • x) =
        fun _ ↦ Quotient.mk (MulAction.orbitRel G M) x :=
      funext fun g ↦ Quotient.sound ⟨g, rfl⟩
    have hdiff_orb : MDifferentiableAt I I' (fun g : G ↦ g • x) 1 :=
      ContMDiffSMul.mdifferentiableAt_smul_const x 1
    have hdiff_π : MDifferentiableAt I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x :=
      (hsub.contMDiff.mdifferentiableAt (by simp))
    have hdiff_π1 : MDifferentiableAt I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) ((fun g : G ↦ g • x) 1) := by
      simpa only [one_smul] using hdiff_π
    have hchain := mfderiv_comp (1 : G) hdiff_π1 hdiff_orb
    rw [hconst, mfderiv_const] at hchain
    have hval := DFunLike.congr_fun hchain ξ
    simp only [zero_apply] at hval
    have haux : ∀ {y : M} (hy : y = x) (w : E'),
        (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) y w :
          QuotientModel E E') =
          (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x w :
            QuotientModel E E') := by
      rintro y rfl w
      rfl
    have h1 : (fun g : G ↦ g • x) 1 = x := one_smul G x
    let v0 : E' := mfderiv I I' (fun g : G ↦ g • x) 1 ξ
    have hval' : (0 : QuotientModel E E') =
        (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M))
          ((fun g : G ↦ g • x) 1) (v0 : TangentSpace I' ((fun g : G ↦ g • x) 1)) :
          QuotientModel E E') := hval
    rw [haux h1 v0] at hval'
    exact hval'.symm
  refine (Submodule.eq_of_le_of_finrank_eq horb_le ?_).symm
  rw [hrank, finrank_orbitTangent_eq (I := I) (G := G) (I' := I') x]

/-- The kernel of the differential of the orbit projection `π : M → M / G` at `x` is the orbit
tangent space `𝔤 · x`. -/
theorem ker_mfderiv_quotientMk_freeProper (x : M) :
    let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
      freeProperQuotientChartedSpace I G I' M
    (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x).ker =
      (InfinitesimalAction.fundamental I G I' M).orbitTangent x :=
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
    freeProperQuotientChartedSpace I G I' M
  have := isManifold_freeProperQuotient I G I' M
  ker_mfderiv_eq_orbitTangent_of_isSubmersion I G I'
    (isSubmersion_quotientMk_freeProper I G I' M) x

/-- **Uniqueness of the quotient smooth structure**: any `C^∞` manifold structure on `M / G`
modeled on `QuotientModel E E'` making the orbit projection `π` a `C^∞` submersion has the same
maximal atlas as `freeProperQuotientChartedSpace`. -/
theorem maximalAtlas_freeProperQuotient_eq_of_isSubmersion
    {c : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)}
    (hc : let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := c
      IsManifold (𝓘(ℝ, QuotientModel E E')) ∞ (MulAction.orbitRel.Quotient G M))
    (hsub : let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := c
      Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
        (Quotient.mk (MulAction.orbitRel G M))) :
    (let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
        freeProperQuotientChartedSpace I G I' M;
      IsManifold.maximalAtlas (𝓘(ℝ, QuotientModel E E')) ∞ (MulAction.orbitRel.Quotient G M)) =
    (let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := c;
      IsManifold.maximalAtlas (𝓘(ℝ, QuotientModel E E')) ∞ (MulAction.orbitRel.Quotient G M)) := by
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := c
  refine TauCeti.maximalAtlas_chartedSpaceOfIsOpenEmbedding_eq
    (φ := sliceChartMap I G I')
    (isOpenEmbedding_sliceChartMap I G I')
    (sliceChartMap_cover I G I') hc fun x u ↦ ?_
  let σ : sliceOpens I G I' x → M := sliceParam I G I' x ∘ Subtype.val
  have hσ_smooth : ContMDiff 𝓘(ℝ, QuotientModel E E') I' ∞ σ := fun v ↦
    ((sliceParam_contMDiffOn I G I' x).contMDiffAt
      ((sliceOpens I G I' x).isOpen.mem_nhds v.2)).comp v (contMDiff_subtype_val v)
  have hφ_smooth : ContMDiff 𝓘(ℝ, QuotientModel E E') (𝓘(ℝ, QuotientModel E E')) ∞
      (sliceChartMap I G I' x) :=
    hsub.contMDiff.comp hσ_smooth
  have hinj : Injective (mfderiv 𝓘(ℝ, QuotientModel E E') (𝓘(ℝ, QuotientModel E E'))
      (sliceChartMap I G I' x) u) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hcomp : sliceChartMap I G I' x =
        Quotient.mk (MulAction.orbitRel G M) ∘ σ := rfl
    rw [hcomp, mfderiv_comp u (hsub.contMDiff.mdifferentiableAt (by simp))
      ((hσ_smooth u).mdifferentiableAt (by simp))] at hw
    have hw_ker : mfderiv 𝓘(ℝ, QuotientModel E E') I' σ u w ∈
        (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (Quotient.mk (MulAction.orbitRel G M)) (σ u)).ker := hw
    rw [ker_mfderiv_eq_orbitTangent_of_isSubmersion I G I' hsub] at hw_ker
    obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hw_ker
    have hloc := isLocalDiffeomorphAt_sliceSweep_opens I G I' x u 1
    have hder := TauCeti.mfderiv_smul_slice_apply (I := I) (I' := I')
      (J := 𝓘(ℝ, QuotientModel E E')) ((hσ_smooth u).mdifferentiableAt (by simp)) (-ξ) w
    have hzero : mfderiv (I.prod 𝓘(ℝ, QuotientModel E E')) I'
        (fun p : G × sliceOpens I G I' x ↦ p.1 • σ p.2) (1, u) (-ξ, w) = 0 := by
      rw [hder]
      have hneg : fundamentalVectorField I' (-ξ) (σ u) = -fundamentalVectorField I' ξ (σ u) := by
        simpa [InfinitesimalAction.fundamental_apply] using
          ((InfinitesimalAction.fundamental I G I' M).eval (σ u)).map_neg ξ
      rw [hneg]
      have hξ' : fundamentalVectorField I' ξ (σ u) = mfderiv 𝓘(ℝ, QuotientModel E E') I' σ u w := by
        simpa [InfinitesimalAction.fundamental_apply] using hξ
      rw [hξ', neg_add_cancel]
      rfl
    have hloc_inj := (hloc.isInvertible_mfderiv (by simp)).injective
    have hp := hloc_inj (hzero.trans (map_zero _).symm)
    exact congrArg Prod.snd hp
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hφ_smooth.contMDiffOn isOpen_univ
    (mem_univ u) BoundarylessManifold.isInteriorPoint (by simp) hinj rfl

section UniversalProperty

variable {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ F'' H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]

/-- Pointwise universal property of the quotient manifold: for `m ≤ ∞`, a map `f : M / G → N`
is `C^m` at `π x` if and only if `f ∘ π` is `C^m` at `x`. -/
theorem contMDiffAt_comp_quotientMk_freeProper_iff {m : ℕ∞ω} (hm : m ≤ ∞)
    {f : MulAction.orbitRel.Quotient G M → N} (x : M) :
    (let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
        freeProperQuotientChartedSpace I G I' M;
      ContMDiffAt (𝓘(ℝ, QuotientModel E E')) K m f (Quotient.mk (MulAction.orbitRel G M) x)) ↔
      ContMDiffAt I' K m (f ∘ Quotient.mk (MulAction.orbitRel G M)) x := by
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
    freeProperQuotientChartedSpace I G I' M
  have := isManifold_freeProperQuotient I G I' M
  refine ⟨fun hf ↦ hf.comp x ((contMDiff_quotientMk_freeProper I G I' M x).of_le hm), fun hfx ↦ ?_⟩
  obtain ⟨U, hU, hqx, s, hsx, hs, hπs⟩ :=
    ((isSubmersion_quotientMk_freeProper I G I' M).isSubmersionAt x).exists_contMDiffOn_section
  have hcomp : f =ᶠ[𝓝 (Quotient.mk (MulAction.orbitRel G M) x)]
      (f ∘ Quotient.mk (MulAction.orbitRel G M)) ∘ s := by
    filter_upwards [hU.mem_nhds hqx] with q hq
    simp [hπs q hq]
  refine ((hfx.comp_of_eq ((hs.contMDiffAt (hU.mem_nhds hqx)).of_le hm)
    hsx)).congr_of_eventuallyEq hcomp

/-- Global universal property of the quotient manifold: for `m ≤ ∞`, a map `f : M / G → N` is
`C^m` if and only if `f ∘ π` is `C^m`. -/
theorem contMDiff_comp_quotientMk_freeProper_iff {m : ℕ∞ω} (hm : m ≤ ∞)
    {f : MulAction.orbitRel.Quotient G M → N} :
    (let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
        freeProperQuotientChartedSpace I G I' M;
      ContMDiff (𝓘(ℝ, QuotientModel E E')) K m f) ↔
      ContMDiff I' K m (f ∘ Quotient.mk (MulAction.orbitRel G M)) := by
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
    freeProperQuotientChartedSpace I G I' M
  refine ⟨fun hf x ↦ (contMDiffAt_comp_quotientMk_freeProper_iff I G I' hm x).1 (hf _),
    fun hf q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact (contMDiffAt_comp_quotientMk_freeProper_iff I G I' hm x).2 (hf x)

/-- A `G`-invariant `C^m` map `f : M → N` (`m ≤ ∞`) descends to a `C^m` map on the quotient
manifold `M / G`. -/
theorem contMDiff_quotientLift_of_invariant {m : ℕ∞ω} (hm : m ≤ ∞) {f : M → N}
    (hf_inv : ∀ (a : G) (x : M), f (a • x) = f x) (hf : ContMDiff I' K m f) :
    let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
      freeProperQuotientChartedSpace I G I' M
    ContMDiff (𝓘(ℝ, QuotientModel E E')) K m
      (Quotient.lift f fun x y (h : (MulAction.orbitRel G M) x y) ↦ by
        obtain ⟨a, ha⟩ := h
        dsimp only at ha
        rw [← ha, hf_inv]) := by
  intro inst
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := inst
  rw [contMDiff_comp_quotientMk_freeProper_iff I G I' hm]
  simpa [Function.comp_def] using hf

/-- Pointwise differentiability descent: a `G`-invariant map `f : M → N` that is manifold
differentiable at `x` descends to a map differentiable at `π x`. -/
theorem mdifferentiableAt_quotientLift_of_invariant {f : M → N}
    (hf_inv : ∀ (a : G) (x : M), f (a • x) = f x) {x : M}
    (hf : MDifferentiableAt I' K f x) :
    let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) :=
      freeProperQuotientChartedSpace I G I' M
    MDifferentiableAt (𝓘(ℝ, QuotientModel E E')) K
      (Quotient.lift f fun a b (h : (MulAction.orbitRel G M) a b) ↦ by
        obtain ⟨g, hg⟩ := h
        dsimp only at hg
        rw [← hg, hf_inv])
      (Quotient.mk (MulAction.orbitRel G M) x) := by
  intro inst
  let _ : ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M) := inst
  have := isManifold_freeProperQuotient I G I' M
  obtain ⟨U, hU, hqx, s, hsx, hs, hπs⟩ :=
    ((isSubmersion_quotientMk_freeProper I G I' M).isSubmersionAt x).exists_contMDiffOn_section
  have hcomp : Quotient.lift f (fun a b (h : (MulAction.orbitRel G M) a b) ↦ by
      obtain ⟨g, hg⟩ := h
      dsimp only at hg
      rw [← hg, hf_inv]) =ᶠ[𝓝 (Quotient.mk (MulAction.orbitRel G M) x)] f ∘ s := by
    filter_upwards [hU.mem_nhds hqx] with q hq
    rw [Function.comp_apply]
    conv_lhs => rw [← hπs q hq]
    rfl
  exact (hf.comp_of_eq (Quotient.mk (MulAction.orbitRel G M) x)
    ((hs.contMDiffAt (hU.mem_nhds hqx)).mdifferentiableAt (by simp))
    hsx).congr_of_eventuallyEq hcomp

end UniversalProperty

end QuotientManifold

end TauCeti.Manifold

