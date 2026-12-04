/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Continuous.ModerateGrowth
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Casselman–Wallach Smooth Fréchet Representations of Moderate Growth

This module develops Lie smooth vectors (`PaperLib.ContRepresentation.IsLieSmoothVector`) and
Casselman–Wallach smooth Fréchet representations of moderate growth
(`PaperLib.ContRepresentation.IsCasselmanWallach`) for Lie groups over group scales and locally
convex spaces, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ContRepresentation.IsLieSmoothVector`: smoothness (`ContMDiff I 𝓘(ℝ, _) ∞`) of every
  local Banach completion orbit map `g ↦ ι_q (π g v)` into `RestrictScalars ℝ 𝕜 q.LocalCompletion`.
* `PaperLib.ContRepresentation.lieSmoothVectorsSubmodule`,
  `PaperLib.ContRepresentation.lieSmoothVectorsSubrep`: the `𝕜`-linear subspace of Lie smooth
  vectors and the induced smooth-vector subrepresentation when multiplication on `G` is smooth.
* `PaperLib.ContRepresentation.IsCasselmanWallach`: predicate structure bundling `IsFrechetSpace`,
  `IsJointlyContinuous`, `IsModerateGrowth`, and Lie smoothness of every vector.
* `PaperLib.ContRepresentation.expCharRep`, `PaperLib.ContRepresentation.circleWindingRep`:
  exponential character representations of `Multiplicative ℝ` on `ℝ` and winding character
  representations of `Circle` on `ℂ`.

## Main results

* `PaperLib.ContRepresentation.isLieSmoothVector_iff_contMDiffAt_one`,
  `PaperLib.ContRepresentation.isLieSmoothVector_iff_withSeminorms`,
  `PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace`,
  `PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_real`,
  `PaperLib.ContRepresentation.isLieSmoothVector_iff_normedSpace_complex`: identity-neighborhood,
  generating-seminorm-family, and real/complex Banach space characterizations of Lie smooth vectors.
* `PaperLib.ContRepresentation.isLieSmoothVector_subrepresentation_iff`,
  `PaperLib.ContRepresentation.IsLieSmoothVector.map`,
  `PaperLib.ContRepresentation.Equiv.isLieSmoothVector_iff`,
  `PaperLib.ContRepresentation.IsLieSmoothVector.restrict`,
  `PaperLib.ContRepresentation.isLieSmoothVector_trivial`: functoriality and invariance of Lie
  smooth vectors.
* `PaperLib.ContRepresentation.isCasselmanWallach_trivial`,
  `PaperLib.ContRepresentation.IsCasselmanWallach.mono_scale`,
  `PaperLib.ContRepresentation.IsCasselmanWallach.restrict`,
  `PaperLib.ContRepresentation.IsCasselmanWallach.subrepresentation_of_isClosed`,
  `PaperLib.ContRepresentation.Equiv.isCasselmanWallach_iff`: structural permanence of
  Casselman–Wallach representations.
* `PaperLib.ContRepresentation.isCasselmanWallach_expCharRep`,
  `PaperLib.ContRepresentation.not_isCasselmanWallach_expCharRep_polyAbsScale`,
  `PaperLib.ContRepresentation.expCharRep_one_nontrivial`,
  `PaperLib.ContRepresentation.isUnitary_circleWindingRep`,
  `PaperLib.ContRepresentation.isCasselmanWallach_circleWindingRep`,
  `PaperLib.ContRepresentation.circleWindingRep_one_exp_pi_div_two`: non-degenerate concrete
  witnesses and sharp separation between exponential and polynomial scales.

## References

* [F. Trèves, *Topological vector spaces, distributions and kernels*][treves1967] (1967), Academic
  Press, New York–London, MR225131.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, MR1920389.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11.
* W. Casselman, *Canonical extensions of Harish-Chandra modules to representations of G*, Canadian
  Journal of Mathematics 41 (1989).

## Tags

continuous representation, Lie smooth vector, Casselman–Wallach, Fréchet space, moderate growth
-/

public section

open Filter Manifold Metric Set Topology
open scoped BigOperators ContDiff InnerProductSpace NNReal
open _root_.ContRepresentation
open scoped _root_.ContRepresentation

namespace PaperLib.ContRepresentation

section SmoothVectorHelpers

/-- Real-restriction `NormedSpace` instance matching `NormedAddCommGroup.toSeminormedAddCommGroup`
for `ModelWithCorners` elaboration on `RestrictScalars`. -/
noncomputable scoped instance instNormedSpaceRestrictScalars
    {𝕜₀ 𝕜 E : Type*} [NormedField 𝕜₀] [NormedField 𝕜] [NormedAlgebra 𝕜₀ 𝕜]
    [I : NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    @NormedSpace 𝕜₀ (RestrictScalars 𝕜₀ 𝕜 E) _
      (@NormedAddCommGroup.toSeminormedAddCommGroup (RestrictScalars 𝕜₀ 𝕜 E)
        (@instNormedAddCommGroupRestrictScalars 𝕜₀ 𝕜 E I)) :=
  RestrictScalars.normedSpace 𝕜₀ 𝕜 E

open scoped PaperLib.ContRepresentation

private noncomputable def restrictScalarsCLM {𝕜 A B : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (T : A →L[𝕜] B) : RestrictScalars ℝ 𝕜 A →L[ℝ] RestrictScalars ℝ 𝕜 B where
  toFun a := (RestrictScalars.addEquiv ℝ 𝕜 B).symm (T (RestrictScalars.addEquiv ℝ 𝕜 A a))
  map_add' _ _ := by simp only [map_add]
  map_smul' r a := by
    change (RestrictScalars.addEquiv ℝ 𝕜 B).symm
      (T (algebraMap ℝ 𝕜 r • RestrictScalars.addEquiv ℝ 𝕜 A a)) = _
    rw [map_smul]
    rfl
  cont := T.continuous

private lemma restrictScalarsCLM_apply_symm {𝕜 A B : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (T : A →L[𝕜] B) (a : A) :
    restrictScalarsCLM T ((RestrictScalars.addEquiv ℝ 𝕜 A).symm a) =
      (RestrictScalars.addEquiv ℝ 𝕜 B).symm (T a) := by
  change (RestrictScalars.addEquiv ℝ 𝕜 B).symm
    (T ((RestrictScalars.addEquiv ℝ 𝕜 A) ((RestrictScalars.addEquiv ℝ 𝕜 A).symm a))) = _
  rw [AddEquiv.apply_symm_apply]

private def restrictScalarsCLE (𝕜 V : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] :
    RestrictScalars ℝ 𝕜 V ≃L[ℝ] V where
  toFun := RestrictScalars.addEquiv ℝ 𝕜 V
  invFun := (RestrictScalars.addEquiv ℝ 𝕜 V).symm
  left_inv := (RestrictScalars.addEquiv ℝ 𝕜 V).left_inv
  right_inv := (RestrictScalars.addEquiv ℝ 𝕜 V).right_inv
  map_add' := map_add _
  map_smul' r x := by
    change algebraMap ℝ 𝕜 r • (RestrictScalars.addEquiv ℝ 𝕜 V x) =
      r • (RestrictScalars.addEquiv ℝ 𝕜 V x)
    exact algebraMap_smul 𝕜 r _
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma closed_submodule_tangentCone_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Submodule ℝ F} (hS : IsClosed (S : Set F))
    {t : Set F} {x : F} (hx : x ∈ S) (ht : t ⊆ (S : Set F)) :
    tangentConeAt ℝ t x ⊆ (S : Set F) := by
  intro y hy
  rcases exists_fun_of_mem_tangentConeAt hy with ⟨_, l, _, c, d, _, hds, hcd⟩
  refine hS.mem_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
  have hd : d n ∈ S := by
    have hsum : x + d n ∈ S := ht hn
    simpa only [add_sub_cancel_left] using S.sub_mem hsum hx
  exact S.smul_mem (c n) hd

private lemma taylor_series_mem_of_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Submodule ℝ F} (hS : IsClosed (S : Set F))
    {v : Set E} (hv_unique : UniqueDiffOn ℝ v) {g : E → S}
    {k : ℕ} {p : E → FormalMultilinearSeries ℝ E F}
    (hp_v : HasFTaylorSeriesUpToOn k (fun y ↦ (g y : F)) p v) :
    ∀ (m : ℕ), (m : ℕ∞ω) ≤ k → ∀ y ∈ v, ∀ w : Fin m → E, p y m w ∈ S := by
  intro m hm
  induction m with
  | zero =>
    intro y hy w
    have h0 : p y 0 w = (g y : F) := by
      rw [← hp_v.zero_eq y hy, ContinuousMultilinearMap.curry0_apply, Subsingleton.elim w 0]
    rw [h0]
    exact (g y).property
  | succ m ih =>
    intro y hy w
    have hm_le : (m : ℕ∞ω) ≤ k := le_trans (by exact_mod_cast Nat.le_succ m) hm
    have hm_lt : (m : ℕ∞ω) < k := by
      have hlt : m < k := by exact_mod_cast hm
      exact_mod_cast hlt
    let S_m : Submodule ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) :=
      { carrier := {L | ∀ w', L w' ∈ S}
        zero_mem' := fun _ ↦ S.zero_mem
        add_mem' := fun h1 h2 w' ↦ S.add_mem (h1 w') (h2 w')
        smul_mem' := fun c _ h1 w' ↦ S.smul_mem c (h1 w') }
    have hS_m_closed :
        IsClosed (S_m : Set (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)) := by
      have heq : (S_m : Set (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)) =
          ⋂ w' : Fin m → E,
            (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F ↦ L w') ⁻¹' (S : Set F) := by
        ext L
        simp [S_m]
      rw [heq]
      exact isClosed_iInter fun w' ↦
        hS.preimage (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F w').continuous
    have hfderiv := hp_v.fderivWithin m hm_lt y hy
    have himg : (fun z' ↦ p z' m) '' v ⊆ (S_m : Set _) := by
      rintro _ ⟨z', hz', rfl⟩
      exact ih hm_le z' hz'
    have hcone_sub : tangentConeAt ℝ ((fun z' ↦ p z' m) '' v) (p y m) ⊆ (S_m : Set _) :=
      closed_submodule_tangentCone_subset hS_m_closed (ih hm_le y hy) himg
    let L : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F := (p y (m + 1)).curryLeft
    have hspan : (Submodule.span ℝ (tangentConeAt ℝ v y) : Set E) ⊆
        (S_m.comap L.toLinearMap : Set E) :=
      Submodule.span_le.mpr fun d hd ↦ hcone_sub (hfderiv.mapsTo_tangent_cone hd)
    have hclosed_pre : IsClosed ((S_m.comap L.toLinearMap : Submodule ℝ E) : Set E) :=
      hS_m_closed.preimage L.continuous
    have htop : S_m.comap L.toLinearMap = ⊤ := by
      rw [← SetLike.coe_set_eq, Submodule.top_coe, ← hclosed_pre.closure_eq]
      exact Dense.closure_eq ((hv_unique y hy).dense_tangentConeAt.mono hspan)
    have hLmem : L (w 0) ∈ S_m := by
      have : w 0 ∈ S_m.comap L.toLinearMap := htop ▸ Submodule.mem_top
      exact this
    rw [(Fin.cons_self_tail w).symm]
    exact hLmem (Fin.tail w)

private lemma contDiffWithinAt_codRestrict_submodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {s : Set E} (hs : UniqueDiffOn ℝ s)
    {z : E} (hz : z ∈ s) {g : E → S}
    (hg : ContDiffWithinAt ℝ ∞ (fun y ↦ (g y : F)) s z) :
    ContDiffWithinAt ℝ ∞ g s z := by
  classical
  rw [contDiffWithinAt_infty] at hg ⊢
  intro k
  -- Step 1: Restrict a local Taylor series on `s` to an open neighborhood `v = s ∩ t` around `z`.
  obtain ⟨u, hu, p, Hp⟩ := contDiffWithinAt_nat.mp (hg k)
  rw [insert_eq_of_mem hz] at hu
  obtain ⟨t, ht_open, hzt, hts_u⟩ := mem_nhdsWithin.mp hu
  let v : Set E := s ∩ t
  have hp_v : HasFTaylorSeriesUpToOn k (fun y ↦ (g y : F)) p v :=
    Hp.mono (by simpa only [v, inter_comm] using hts_u)
  -- Step 2: Prove all Taylor coefficients up to order `k` land in `S`, then cod-restrict `p`.
  have hmem_series := taylor_series_mem_of_isClosed hS (hs.inter ht_open) hp_v
  let pS : E → FormalMultilinearSeries ℝ E S := fun y m ↦
    if hm : (m : ℕ∞ω) ≤ k ∧ y ∈ v then
      (p y m).codRestrict S (hmem_series m hm.1 y hm.2)
    else 0
  have hpS_eq : ∀ (m : ℕ), (m : ℕ∞ω) ≤ k → ∀ y ∈ v,
      S.subtypeL.compContinuousMultilinearMap (pS y m) = p y m := by
    intro m hm y hy
    ext w
    change (pS y m w : F) = p y m w
    rw [show pS y m = (p y m).codRestrict S (hmem_series m hm y hy) from dite_eq_left ⟨hm, hy⟩]
    rfl
  -- Step 3: Transport Taylor approximation and continuity from `F` to `S` via `S.subtypeₗᵢ`.
  have hpS : HasFTaylorSeriesUpToOn k g pS v := by
    refine ⟨fun y hy ↦ Subtype.ext ?_, fun m hm y hy ↦ ?_, fun m hm ↦ ?_⟩
    · have h0 : (0 : ℕ∞ω) ≤ k := by simp only [zero_le]
      rw [ContinuousMultilinearMap.curry0_apply]
      change (pS y 0 0 : F) = (g y : F)
      rw [show pS y 0 = (p y 0).codRestrict S (hmem_series 0 h0 y hy) from
        dite_eq_left ⟨h0, hy⟩, ← hp_v.zero_eq y hy]
      rfl
    · have hm_le : (m : ℕ∞ω) ≤ k := hm.le
      have hm1_le : ((m + 1 : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast hm
      have hfderiv := hp_v.fderivWithin m hm y hy
      rw [hasFDerivWithinAt_iff_tendsto] at hfderiv ⊢
      refine hfderiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub :
          S.subtypeL.compContinuousMultilinearMap
            (pS z m - pS y m - (pS y (m + 1)).curryLeft (z - y)) =
          p z m - p y m - (p y (m + 1)).curryLeft (z - y) := by
        ext w
        change ((pS z m w : F) - (pS y m w : F) - ((pS y (m + 1)) (Fin.cons (z - y) w) : F)) =
          p z m w - p y m w - (p y (m + 1)) (Fin.cons (z - y) w)
        have hz_eq : (pS z m w : F) = p z m w := congrArg (fun M ↦ M w) (hpS_eq m hm_le z hz)
        have hy_eq : (pS y m w : F) = p y m w := congrArg (fun M ↦ M w) (hpS_eq m hm_le y hy)
        have hy1_eq : ((pS y (m + 1)) (Fin.cons (z - y) w) : F) =
            (p y (m + 1)) (Fin.cons (z - y) w) :=
          congrArg (fun M ↦ M (Fin.cons (z - y) w)) (hpS_eq (m + 1) hm1_le y hy)
        rw [hz_eq, hy_eq, hy1_eq]
      rw [← hsub, ← S.subtypeₗᵢ_toContinuousLinearMap,
        S.subtypeₗᵢ.norm_compContinuousMultilinearMap]
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have hpost : (fun y : v ↦ S.subtypeL.compContinuousMultilinearMap (pS y m)) =
          fun y : v ↦ p y m := by
        ext y w
        exact congrArg (fun M ↦ M w) (hpS_eq m hm y y.property)
      have hcont : Continuous (fun y : v ↦ p y m) :=
        continuousOn_iff_continuous_domRestrict.mp (hp_v.cont m hm)
      rw [← hpost] at hcont
      rw [continuous_iff_continuousAt]
      intro y
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have ht := (hcont.continuousAt (x := y)).tendsto
      rw [tendsto_iff_norm_sub_tendsto_zero] at ht
      refine ht.congr fun z ↦ ?_
      have hdiff : S.subtypeL.compContinuousMultilinearMap (pS z m) -
          S.subtypeL.compContinuousMultilinearMap (pS y m) =
          S.subtypeL.compContinuousMultilinearMap (pS z m - pS y m) := by
        ext w; rfl
      rw [hdiff, ← S.subtypeₗᵢ_toContinuousLinearMap, S.subtypeₗᵢ.norm_compContinuousMultilinearMap]
      rfl
  refine contDiffWithinAt_nat.mpr ⟨v, ?_, pS, hpS⟩
  rw [insert_eq_of_mem hz]
  exact inter_mem_nhdsWithin s (ht_open.mem_nhds hzt)

private lemma contMDiffAt_of_linearIsometry_comp {G E H A B : Type*}
    [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (ι : A →ₗᵢ[ℝ] B) {f : G → A} {g₀ : G}
    (hf : ContMDiffAt I 𝓘(ℝ, B) ∞ (fun g ↦ ι (f g)) g₀) :
    ContMDiffAt I 𝓘(ℝ, A) ∞ f g₀ := by
  let S : Submodule ℝ B := LinearMap.range ι.toLinearMap
  have hS_closed : IsClosed (S : Set B) :=
    ι.isometry.isUniformInducing.isComplete_range.isClosed
  let e : A ≃ₗᵢ[ℝ] S :=
    { toLinearEquiv := LinearEquiv.ofInjective ι.toLinearMap ι.injective
      norm_map' := fun a ↦ ι.norm_map a }
  have hf_cont : ContinuousAt f g₀ := by
    have hcont : ContinuousAt (fun g ↦ (e (f g) : B)) g₀ := hf.continuousAt
    have he_cont : ContinuousAt (fun g ↦ e (f g)) g₀ :=
      IsInducing.subtypeVal.continuousAt_iff.mpr hcont
    exact (e.symm.continuous.continuousAt.comp he_cont).congr (Eventually.of_forall fun g ↦ by simp)
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hf_cont, ?_⟩
  have hchart : ContDiffWithinAt ℝ ∞ (fun y : E ↦ ((e ∘ f ∘ (extChartAt I g₀).symm) y : B))
      (range I) (extChartAt I g₀ g₀) := hf.2
  have hcod := contDiffWithinAt_codRestrict_submodule hS_closed I.uniqueDiffOn
    (mem_range_self _) hchart
  simpa [Function.comp_def] using
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp_contDiffWithinAt
      (extChartAt I g₀ g₀) hcod

end SmoothVectorHelpers

/-! ### 1. Lie smooth vectors -/

section SmoothVectors

open scoped PaperLib.ContRepresentation

/-- A vector `v : V` is a **Lie smooth vector** (`C^∞` vector) for `π : ContRepresentation 𝕜 G V`
relative to `I : ModelWithCorners ℝ E H` on `G` if for every continuous seminorm `q` on `V`, the
orbit map into the real-restricted Banach completion `RestrictScalars ℝ 𝕜 q.LocalCompletion` is
`ContMDiff I 𝓘(ℝ, _) ∞`. -/
def IsLieSmoothVector {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (v : V) : Prop :=
  ∀ q : Seminorm 𝕜 V, Continuous q →
    ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 q.LocalCompletion) ∞
      fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π g v))

/-- Equivalence characterization of `PaperLib.ContRepresentation.IsLieSmoothVector`. -/
theorem isLieSmoothVector_iff {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (v : V) :
    IsLieSmoothVector I π v ↔
      ∀ q : Seminorm 𝕜 V, Continuous q →
        ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 q.LocalCompletion) ∞
          fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
            (q.toLocalCompletion (π g v)) :=
  Iff.rfl

/-- Smoothness of the local-completion orbit map for a Lie smooth vector along any continuous
seminorm `q`. -/
theorem IsLieSmoothVector.contMDiff {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {v : V} (hv : IsLieSmoothVector I π v)
    {q : Seminorm 𝕜 V} (hq : Continuous q) :
    ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 q.LocalCompletion) ∞
      fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π g v)) :=
  hv q hq

/-- On a smooth Lie group `[LieGroup I ∞ G]`, a vector `v` is Lie smooth iff every local
completion orbit map is `C^∞` at the identity `1 : G`. -/
theorem isLieSmoothVector_iff_contMDiffAt_one {𝕜 G V E H : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [LieGroup I ∞ G]
    (π : ContRepresentation 𝕜 G V) (v : V) :
    IsLieSmoothVector I π v ↔
      ∀ q : Seminorm 𝕜 V, Continuous q →
        ContMDiffAt I 𝓘(ℝ, RestrictScalars ℝ 𝕜 q.LocalCompletion) ∞
          (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
            (q.toLocalCompletion (π g v))) 1 := by
  constructor
  · intro h q hq
    exact (h.contMDiff hq).contMDiffAt
  · intro h q hq g₀
    let r : Seminorm 𝕜 V := q.comp (π g₀).toLinearMap
    have hr : Continuous r := hq.comp (π g₀).continuous
    let L : r.LocalCompletion →L[𝕜] q.LocalCompletion :=
      r.localCompletionLift (q.toLocalCompletion.comp (π g₀).toLinearMap) 1 fun x ↦ by
        simp [r, Seminorm.norm_toLocalCompletion]
    let Lℝ : RestrictScalars ℝ 𝕜 r.LocalCompletion →L[ℝ]
        RestrictScalars ℝ 𝕜 q.LocalCompletion := restrictScalarsCLM L
    have hleft : ContMDiffAt I I ∞ (fun g : G ↦ g₀⁻¹ * g) g₀ :=
      (contMDiff_const.mul contMDiff_id).contMDiffAt
    have hcomp_one := Lℝ.contDiff.contMDiff.contMDiffAt.comp (1 : G) (h r hr)
    rw [← inv_mul_cancel g₀] at hcomp_one
    have hcomp := hcomp_one.comp g₀ hleft
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun g ↦ ?_)
    change (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm _ = Lℝ _
    rw [show Lℝ _ = (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
      (L (r.toLocalCompletion (π (g₀⁻¹ * g) v))) from restrictScalarsCLM_apply_symm L _]
    rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
    simp [← mul_apply_eq_comp, ← map_mul]

private lemma contMDiff_finsetSup_localCompletion {𝕜 G V E H ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (p : SeminormFamily 𝕜 V ι) (π : ContRepresentation 𝕜 G V) (v : V) (s : Finset ι)
    (hs : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 (p i).LocalCompletion) ∞
      fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 (p i).LocalCompletion).symm
        ((p i).toLocalCompletion (π g v))) :
    ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 (s.sup p).LocalCompletion) ∞
      fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 (s.sup p).LocalCompletion).symm
        ((s.sup p).toLocalCompletion (π g v)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | _
  · -- Case 1: Empty supremum induces the zero seminorm, so its local completion is subsingleton.
    intro g₀
    have : Subsingleton
        (RestrictScalars ℝ 𝕜 (Finset.sup (∅ : Finset ι) p).LocalCompletion) := by
      refine ⟨fun x y ↦ ?_⟩
      have hnorm_zero : ∀ z : RestrictScalars ℝ 𝕜 (Finset.sup (∅ : Finset ι) p).LocalCompletion,
          ‖z‖ = 0 := fun z ↦ by
        refine (Finset.sup (∅ : Finset ι) p).localCompletionInduction z ?_ fun a ↦ ?_
        · exact isClosed_eq continuous_norm continuous_const
        · change ‖(Finset.sup ∅ p).toLocalCompletion a‖ = 0
          rw [Seminorm.norm_toLocalCompletion]
          simp [Seminorm.bot_eq_zero]
      rw [← sub_eq_zero, ← norm_eq_zero]
      linarith [norm_sub_le x y, hnorm_zero x, hnorm_zero y, norm_nonneg (x - y)]
    exact contMDiffAt_of_subsingleton
  · -- Case 2: Embed the supremum completion isometrically into `∀ i : s, (p i.1).LocalCompletion`.
    let F := ∀ i : s, RestrictScalars ℝ 𝕜 (p i.1).LocalCompletion
    let φ : RestrictScalars ℝ 𝕜 (s.sup p).LocalCompletion →ₗ[ℝ] F :=
      { toFun := fun x i ↦
          (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm
            (Seminorm.localLinkingOfLe (Finset.le_sup i.2)
              (RestrictScalars.addEquiv ℝ 𝕜 (s.sup p).LocalCompletion x))
        map_add' := fun x y ↦ by
          ext i
          change (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm _ =
            (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm _ +
            (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm _
          simp
        map_smul' := fun r x ↦ by
          ext i
          change (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm
            (Seminorm.localLinkingOfLe (Finset.le_sup i.2)
              (algebraMap ℝ 𝕜 r • RestrictScalars.addEquiv ℝ 𝕜 (s.sup p).LocalCompletion x)) =
            _
          rw [map_smul]
          rfl }
    have hnorm : ∀ x, ‖φ x‖ = ‖x‖ := by
      intro x
      refine (s.sup p).localCompletionInduction x ?_ fun a ↦ ?_
      · have hcont : Continuous φ :=
          continuous_pi fun i ↦ (Seminorm.localLinkingOfLe (Finset.le_sup i.2)).continuous
        exact isClosed_eq (continuous_norm.comp hcont) continuous_norm
      · change ‖fun i : s ↦ (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm
          (Seminorm.localLinkingOfLe (Finset.le_sup i.2) ((s.sup p).toLocalCompletion a))‖ =
          ‖(s.sup p).toLocalCompletion a‖
        simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
          Seminorm.norm_toLocalCompletion]
        rw [Pi.norm_def]
        have heq : Finset.univ.sup (fun i : s ↦
            ‖(RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm
              ((p i.1).toLocalCompletion a)‖₊) =
            Finset.univ.sup (fun i : s ↦ (⟨p i.1 a, apply_nonneg _ _⟩ : ℝ≥0)) := by
          refine Finset.sup_congr rfl fun i _ ↦ ?_
          ext
          exact (p i.1).norm_toLocalCompletion a
        rw [heq]
        have hsup_eq : (s.sup p) a =
            (((Finset.univ.sup fun i : s ↦
              (⟨p i.1 a, apply_nonneg _ _⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
          rw [Seminorm.finset_sup_apply]
          exact congrArg NNReal.toReal (Finset.sup_attach (s := s)
            (f := fun i ↦ (⟨p i a, apply_nonneg _ _⟩ : ℝ≥0))).symm
        exact hsup_eq.symm
    let ι_s : RestrictScalars ℝ 𝕜 (s.sup p).LocalCompletion →ₗᵢ[ℝ] F := ⟨φ, hnorm⟩
    have hF_smooth : ContMDiff I 𝓘(ℝ, F) ∞ (fun g : G ↦
        ι_s ((RestrictScalars.addEquiv ℝ 𝕜 (s.sup p).LocalCompletion).symm
          ((s.sup p).toLocalCompletion (π g v)))) := by
      have heq : (fun g : G ↦
          ι_s ((RestrictScalars.addEquiv ℝ 𝕜 (s.sup p).LocalCompletion).symm
            ((s.sup p).toLocalCompletion (π g v)))) =
          fun g (i : s) ↦ (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm
            ((p i.1).toLocalCompletion (π g v)) := by
        ext g i
        change (RestrictScalars.addEquiv ℝ 𝕜 (p i.1).LocalCompletion).symm _ = _
        congr 1
        rw [AddEquiv.apply_symm_apply, Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      rw [heq]
      exact contMDiff_pi_module_iff.mpr fun i ↦ hs i.1 i.2
    intro g₀
    have : CompleteSpace (RestrictScalars ℝ 𝕜 (s.sup p).LocalCompletion) :=
      inferInstanceAs (CompleteSpace (s.sup p).LocalCompletion)
    exact contMDiffAt_of_linearIsometry_comp I ι_s (hF_smooth g₀)

/-- Characterization of `IsLieSmoothVector` on a generating seminorm family `WithSeminorms p`. -/
theorem isLieSmoothVector_iff_withSeminorms {𝕜 G V E H ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    {p : SeminormFamily 𝕜 V ι} (hp : WithSeminorms p)
    (π : ContRepresentation 𝕜 G V) (v : V) :
    IsLieSmoothVector I π v ↔
      ∀ i : ι, ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 (p i).LocalCompletion) ∞
        fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 (p i).LocalCompletion).symm
          ((p i).toLocalCompletion (π g v)) := by
  constructor
  · intro h i
    exact h.contMDiff (hp.continuous_seminorm i)
  · intro h q hq
    obtain ⟨s, c, _, hqc⟩ := Seminorm.bound_of_continuous hp q hq
    let L_q : (s.sup p).LocalCompletion →L[𝕜] q.LocalCompletion := Seminorm.localLinking hqc
    let L_qℝ : RestrictScalars ℝ 𝕜 (s.sup p).LocalCompletion →L[ℝ]
        RestrictScalars ℝ 𝕜 q.LocalCompletion := restrictScalarsCLM L_q
    have hsup_smooth := contMDiff_finsetSup_localCompletion I p π v s fun i _ ↦ h i
    intro g₀
    have hcomp := L_qℝ.contDiff.contMDiff.contMDiffAt.comp g₀ (hsup_smooth g₀)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun g ↦ ?_)
    change (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm _ = L_qℝ _
    rw [show L_qℝ _ = (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
      (L_q ((s.sup p).toLocalCompletion (π g v))) from restrictScalarsCLM_apply_symm L_q _]
    rw [Seminorm.localLinking_apply_toLocalCompletion]

/-- Characterization of `IsLieSmoothVector` on a complete normed space `V`. -/
theorem isLieSmoothVector_iff_normedSpace {𝕜 G V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (v : V) :
    IsLieSmoothVector I π v ↔
      ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 V) ∞
        fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 V).symm (π g v) := by
  constructor
  · intro h g₀
    let q := normSeminorm 𝕜 V
    let φ : RestrictScalars ℝ 𝕜 V →ₗ[ℝ] RestrictScalars ℝ 𝕜 q.LocalCompletion :=
      { toFun := fun x ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
          (q.toLocalCompletion (RestrictScalars.addEquiv ℝ 𝕜 V x))
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by
          change (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
            (q.toLocalCompletion (algebraMap ℝ 𝕜 r • RestrictScalars.addEquiv ℝ 𝕜 V x)) = _
          rw [map_smul]
          rfl }
    let ι : RestrictScalars ℝ 𝕜 V →ₗᵢ[ℝ] RestrictScalars ℝ 𝕜 q.LocalCompletion :=
      ⟨φ, fun x ↦ by
        change ‖q.toLocalCompletion (RestrictScalars.addEquiv ℝ 𝕜 V x)‖ = ‖x‖
        rw [q.norm_toLocalCompletion]
        rfl⟩
    have : CompleteSpace (RestrictScalars ℝ 𝕜 V) := inferInstanceAs (CompleteSpace V)
    exact contMDiffAt_of_linearIsometry_comp I ι ((h.contMDiff continuous_norm) g₀)
  · intro hv q hq g₀
    obtain ⟨C, _, hC⟩ := Seminorm.bound_of_continuous_normedSpace q hq
    let T : V →L[𝕜] q.LocalCompletion :=
      LinearMap.mkContinuous q.toLocalCompletion C fun x ↦ by
        simpa only [Seminorm.norm_toLocalCompletion] using hC x
    let Tℝ : RestrictScalars ℝ 𝕜 V →L[ℝ] RestrictScalars ℝ 𝕜 q.LocalCompletion :=
      restrictScalarsCLM T
    have hcomp := Tℝ.contDiff.contMDiff.contMDiffAt.comp g₀ (hv g₀)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun g ↦ ?_)
    change (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm _ = Tℝ _
    rw [show Tℝ _ = (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm (T (π g v)) from
      restrictScalarsCLM_apply_symm T _]
    rfl

private lemma isLieSmoothVector_iff_normedSpace_of_scalarTower {𝕜 G V E H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (v : V) :
    IsLieSmoothVector I π v ↔ ContMDiff I 𝓘(ℝ, V) ∞ (fun g : G ↦ π g v) := by
  rw [isLieSmoothVector_iff_normedSpace I π v]
  let e : RestrictScalars ℝ 𝕜 V ≃L[ℝ] V := restrictScalarsCLE 𝕜 V
  constructor
  · intro h g₀
    refine (e.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp g₀
      (h g₀)).congr_of_eventuallyEq (Eventually.of_forall fun g ↦ ?_)
    exact ((RestrictScalars.addEquiv ℝ 𝕜 V).apply_symm_apply (π g v)).symm
  · intro h g₀
    refine (e.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp g₀
      (h g₀)).congr_of_eventuallyEq (Eventually.of_forall fun g ↦ ?_)
    rfl

/-- Characterization of `IsLieSmoothVector` on a real Banach space `V`. -/
theorem isLieSmoothVector_iff_normedSpace_real {G V E H : Type*} [Monoid G]
    [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation ℝ G V) (v : V) :
    IsLieSmoothVector I π v ↔ ContMDiff I 𝓘(ℝ, V) ∞ (fun g : G ↦ π g v) :=
  isLieSmoothVector_iff_normedSpace_of_scalarTower I π v

/-- Characterization of `IsLieSmoothVector` on a complex Banach space `V`. -/
theorem isLieSmoothVector_iff_normedSpace_complex {G V E H : Type*} [Monoid G]
    [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation ℂ G V) (v : V) :
    IsLieSmoothVector I π v ↔ ContMDiff I 𝓘(ℝ, V) ∞ (fun g : G ↦ π g v) :=
  isLieSmoothVector_iff_normedSpace_of_scalarTower I π v

/-- The `𝕜`-submodule of Lie smooth vectors of `π` relative to `I`. -/
def lieSmoothVectorsSubmodule {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) : Submodule 𝕜 V where
  carrier := {v | IsLieSmoothVector I π v}
  zero_mem' q _ := by
    have h0 : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π g 0))) = fun _ ↦ 0 := by
      ext g; simp
    rw [h0]
    exact contMDiff_const
  add_mem' {u v} hu hv q hq := by
    have heq : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π g (u + v)))) =
        fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
          (q.toLocalCompletion (π g u)) +
          (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
            (q.toLocalCompletion (π g v)) := by
      ext g; simp
    rw [heq]
    exact (hu.contMDiff hq).add (hv.contMDiff hq)
  smul_mem' c {v} hv q hq := by
    let S_c : q.LocalCompletion →L[𝕜] q.LocalCompletion := c • ContinuousLinearMap.id 𝕜 _
    let S_cℝ : RestrictScalars ℝ 𝕜 q.LocalCompletion →L[ℝ]
        RestrictScalars ℝ 𝕜 q.LocalCompletion := restrictScalarsCLM S_c
    have heq : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π g (c • v)))) =
        fun g : G ↦ S_cℝ ((RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
          (q.toLocalCompletion (π g v))) := by
      ext g
      simp only [S_cℝ, restrictScalarsCLM_apply_symm, S_c, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
    rw [heq]
    exact S_cℝ.contDiff.contMDiff.comp (hv.contMDiff hq)

/-- Membership in `lieSmoothVectorsSubmodule` is equivalent to `IsLieSmoothVector`. -/
@[simp, grind =]
theorem mem_lieSmoothVectorsSubmodule {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) {v : V} :
    v ∈ lieSmoothVectorsSubmodule I π ↔ IsLieSmoothVector I π v :=
  Iff.rfl

/-- Right-multiplication invariance of `lieSmoothVectorsSubmodule` when multiplication on `G` is
smooth. -/
theorem apply_mem_lieSmoothVectorsSubmodule {𝕜 G V E H : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [ContMDiffMul I ∞ G]
    (π : ContRepresentation 𝕜 G V) {v : V} (hv : v ∈ lieSmoothVectorsSubmodule I π) (g₀ : G) :
    π g₀ v ∈ lieSmoothVectorsSubmodule I π := by
  intro q hq
  have hmul : ContMDiff I I ∞ (fun g : G ↦ g * g₀) := contMDiff_id.mul contMDiff_const
  have heq : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
      (q.toLocalCompletion (π g (π g₀ v)))) =
      fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π (g * g₀) v)) := by
    ext g; simp [← mul_apply_eq_comp, ← map_mul]
  rw [heq]
  exact ((mem_lieSmoothVectorsSubmodule I π).mp hv |>.contMDiff hq).comp hmul

/-- The subrepresentation of `π` on `lieSmoothVectorsSubmodule I π`. -/
def lieSmoothVectorsSubrep {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [ContMDiffMul I ∞ G]
    (π : ContRepresentation 𝕜 G V) :
    ContRepresentation 𝕜 G (lieSmoothVectorsSubmodule I π) :=
  π.subrepresentation (lieSmoothVectorsSubmodule I π)
    fun g _ hv ↦ apply_mem_lieSmoothVectorsSubmodule I π hv g

/-- Action of `lieSmoothVectorsSubrep` coerced to `V`. -/
@[simp, grind =]
theorem coe_lieSmoothVectorsSubrep_apply {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [ContMDiffMul I ∞ G]
    (π : ContRepresentation 𝕜 G V) (g : G) (v : lieSmoothVectorsSubmodule I π) :
    ((lieSmoothVectorsSubrep I π g v : lieSmoothVectorsSubmodule I π) : V) = π g (v : V) :=
  coe_subrepresentation_apply g v

private noncomputable def submoduleLocalCompletionIsometry {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (W : Submodule 𝕜 V) (q : Seminorm 𝕜 V) :
    RestrictScalars ℝ 𝕜 (q.comp W.subtype).LocalCompletion →ₗᵢ[ℝ]
      RestrictScalars ℝ 𝕜 q.LocalCompletion :=
  let pq : Seminorm 𝕜 W := q.comp W.subtype
  let L : pq.LocalCompletion →L[𝕜] q.LocalCompletion :=
    pq.localCompletionLift (q.toLocalCompletion.comp W.subtype) 1 fun x ↦ by
      simp [pq, Seminorm.norm_toLocalCompletion]
  { toLinearMap := (restrictScalarsCLM L).toLinearMap
    norm_map' := fun y ↦ by
      refine pq.localCompletionInduction y ?_ fun x ↦ ?_
      · exact isClosed_eq (continuous_norm.comp (restrictScalarsCLM L).continuous) continuous_norm
      · change ‖restrictScalarsCLM L ((RestrictScalars.addEquiv ℝ 𝕜 pq.LocalCompletion).symm
            (pq.toLocalCompletion x))‖ =
          ‖(RestrictScalars.addEquiv ℝ 𝕜 pq.LocalCompletion).symm (pq.toLocalCompletion x)‖
        rw [restrictScalarsCLM_apply_symm]
        change ‖L (pq.toLocalCompletion x)‖ = ‖pq.toLocalCompletion x‖
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
        change ‖q.toLocalCompletion (x : V)‖ = ‖pq.toLocalCompletion x‖
        rw [q.norm_toLocalCompletion, pq.norm_toLocalCompletion]
        rfl }

private lemma submoduleLocalCompletionIsometry_apply_toLocalCompletion {𝕜 V : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (W : Submodule 𝕜 V) (q : Seminorm 𝕜 V) (x : W) :
    submoduleLocalCompletionIsometry W q
        ((RestrictScalars.addEquiv ℝ 𝕜 (q.comp W.subtype).LocalCompletion).symm
          ((q.comp W.subtype).toLocalCompletion x)) =
      (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm (q.toLocalCompletion (x : V)) := by
  change restrictScalarsCLM _ _ = _
  rw [restrictScalarsCLM_apply_symm, Seminorm.localCompletionLift_apply_toLocalCompletion]
  rfl

/-- Smooth vectors in an invariant submodule of a `PolynormableSpace` agree with ambient smooth
vectors. -/
theorem isLieSmoothVector_subrepresentation_iff {𝕜 G V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [PolynormableSpace 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (W : Submodule 𝕜 V) (hW : ∀ g, ∀ w ∈ W, π g w ∈ W)
    (w : W) :
    IsLieSmoothVector I (π.subrepresentation W hW) w ↔ IsLieSmoothVector I π (w : V) := by
  let p0 : SeminormFamily 𝕜 V {q : Seminorm 𝕜 V // Continuous q} := fun q ↦ q.1
  have hp0 : WithSeminorms p0 := PolynormableSpace.withSeminorms 𝕜 V
  have hpW : WithSeminorms (p0.comp W.subtype) := W.subtype.withSeminorms_induced hp0
  rw [isLieSmoothVector_iff_withSeminorms I hpW (π.subrepresentation W hW) w]
  constructor
  · intro hw q hq
    let ι := submoduleLocalCompletionIsometry W q
    have heq : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
        (q.toLocalCompletion (π g (w : V)))) =
        fun g : G ↦ ι ((RestrictScalars.addEquiv ℝ 𝕜 (q.comp W.subtype).LocalCompletion).symm
          ((q.comp W.subtype).toLocalCompletion ((π.subrepresentation W hW) g w))) := by
      ext g
      rw [submoduleLocalCompletionIsometry_apply_toLocalCompletion, coe_subrepresentation_apply]
    rw [heq]
    exact ι.toContinuousLinearMap.contDiff.contMDiff.comp (hw ⟨q, hq⟩)
  · intro hw q g₀
    let ι := submoduleLocalCompletionIsometry W q.1
    have hcomp : ContMDiff I 𝓘(ℝ, RestrictScalars ℝ 𝕜 q.1.LocalCompletion) ∞
        fun g : G ↦ ι ((RestrictScalars.addEquiv ℝ 𝕜 (q.1.comp W.subtype).LocalCompletion).symm
          ((q.1.comp W.subtype).toLocalCompletion ((π.subrepresentation W hW) g w))) := by
      have heq : (fun g : G ↦
          ι ((RestrictScalars.addEquiv ℝ 𝕜 (q.1.comp W.subtype).LocalCompletion).symm
            ((q.1.comp W.subtype).toLocalCompletion ((π.subrepresentation W hW) g w)))) =
          fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.1.LocalCompletion).symm
            (q.1.toLocalCompletion (π g (w : V))) := by
        ext g
        rw [submoduleLocalCompletionIsometry_apply_toLocalCompletion, coe_subrepresentation_apply]
      rw [heq]
      exact hw.contMDiff q.2
    have : CompleteSpace (RestrictScalars ℝ 𝕜 (q.1.comp W.subtype).LocalCompletion) :=
      inferInstanceAs (CompleteSpace (q.1.comp W.subtype).LocalCompletion)
    exact contMDiffAt_of_linearIsometry_comp I ι (hcomp g₀)

/-- Continuous intertwining maps carry Lie smooth vectors to Lie smooth vectors. -/
theorem IsLieSmoothVector.map {𝕜 G V W E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module 𝕜 W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
    (T : π →ⁱL ρ) {v : V} (hv : IsLieSmoothVector I π v) :
    IsLieSmoothVector I ρ (T v) := by
  intro q hq
  let r : Seminorm 𝕜 V := q.comp T.toContinuousLinearMap.toLinearMap
  have hr : Continuous r := hq.comp T.toContinuousLinearMap.continuous
  let L : r.LocalCompletion →L[𝕜] q.LocalCompletion :=
    r.localCompletionLift (q.toLocalCompletion.comp T.toContinuousLinearMap.toLinearMap) 1
      fun x ↦ by simp [r, Seminorm.norm_toLocalCompletion]
  let Lℝ : RestrictScalars ℝ 𝕜 r.LocalCompletion →L[ℝ]
      RestrictScalars ℝ 𝕜 q.LocalCompletion := restrictScalarsCLM L
  have heq : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
      (q.toLocalCompletion (ρ g (T v)))) =
      fun g : G ↦ Lℝ ((RestrictScalars.addEquiv ℝ 𝕜 r.LocalCompletion).symm
        (r.toLocalCompletion (π g v))) := by
    ext g
    rw [show Lℝ _ = (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
      (L (r.toLocalCompletion (π g v))) from restrictScalarsCLM_apply_symm L _]
    rw [Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply]
    congr 2
    exact (T.isIntertwining g v).symm
  rw [heq]
  exact Lℝ.contDiff.contMDiff.comp (hv.contMDiff hr)

/-- Lie smoothness of a vector is invariant under continuous linear representation equivalences. -/
theorem Equiv.isLieSmoothVector_iff {𝕜 G V W E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module 𝕜 W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} (e : π.Equiv ρ) (v : V) :
    IsLieSmoothVector I π v ↔ IsLieSmoothVector I ρ (e v) :=
  ⟨fun hv ↦ hv.map I e.toContIntertwiningMap, fun hev ↦ by
    simpa using hev.map I e.symm.toContIntertwiningMap⟩

/-- Pulling back a representation along a smooth group homomorphism preserves Lie smooth vectors. -/
theorem IsLieSmoothVector.restrict {𝕜 H₀ G V E₀ H₀' E H : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid H₀] [TopologicalSpace H₀] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀']
    (I₀ : ModelWithCorners ℝ E₀ H₀') [ChartedSpace H₀' H₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} (φ : H₀ →* G) (hφ : ContMDiff I₀ I ∞ φ)
    {v : V} (hv : IsLieSmoothVector I π v) :
    IsLieSmoothVector I₀ (π.restrict φ) v := fun q hq ↦ (hv q hq).comp hφ

/-- Every vector is Lie smooth for the trivial representation. -/
theorem isLieSmoothVector_trivial {𝕜 G V E H : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] (v : V) :
    IsLieSmoothVector I (_root_.ContRepresentation.trivial 𝕜 G V) v := by
  intro q _
  have hconst : (fun g : G ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm
      (q.toLocalCompletion ((_root_.ContRepresentation.trivial 𝕜 G V) g v))) =
      fun _ ↦ (RestrictScalars.addEquiv ℝ 𝕜 q.LocalCompletion).symm (q.toLocalCompletion v) := by
    ext _; simp
  rw [hconst]
  exact contMDiff_const

end SmoothVectors

/-! ### 2. Casselman–Wallach representations -/

section CasselmanWallach

open scoped PaperLib.ContRepresentation

/-- A continuous representation `π : ContRepresentation 𝕜 G V` is **Casselman–Wallach**
(a smooth Fréchet representation of moderate growth) relative to `I` and scale `σ : G → ℝ` if
`V` is a Fréchet space, `π` is strongly continuous, `π` has moderate growth w.r.t. `σ`, and every
vector in `V` is Lie smooth. -/
structure IsCasselmanWallach {𝕜 G V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (σ : G → ℝ) : Prop where
  /-- The underlying representation space is Fréchet. -/
  isFrechet : IsFrechetSpace 𝕜 V
  /-- The representation action `(g, v) ↦ π g v` is jointly continuous. -/
  isJointlyContinuous : π.IsJointlyContinuous
  /-- The representation has moderate growth with respect to `σ`. -/
  isModerateGrowth : π.IsModerateGrowth σ
  /-- Every vector in `V` is Lie smooth (`C^∞`). -/
  isLieSmoothVector : ∀ v : V, IsLieSmoothVector I π v

/-- Equivalence characterization of `PaperLib.ContRepresentation.IsCasselmanWallach`. -/
theorem isCasselmanWallach_iff {𝕜 G V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    (π : ContRepresentation 𝕜 G V) (σ : G → ℝ) :
    IsCasselmanWallach I π σ ↔
      IsFrechetSpace 𝕜 V ∧ π.IsJointlyContinuous ∧ π.IsModerateGrowth σ ∧
        ∀ v : V, IsLieSmoothVector I π v :=
  ⟨fun h ↦ ⟨h.isFrechet, h.isJointlyContinuous, h.isModerateGrowth, h.isLieSmoothVector⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- The trivial representation on any Fréchet space is Casselman–Wallach for every scale `σ`. -/
theorem isCasselmanWallach_trivial {𝕜 G V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G] (σ : G → ℝ)
    (hV : IsFrechetSpace 𝕜 V) :
    IsCasselmanWallach I (_root_.ContRepresentation.trivial 𝕜 G V) σ where
  isFrechet := hV
  isJointlyContinuous := isJointlyContinuous_trivial
  isModerateGrowth := isModerateGrowth_trivial σ
  isLieSmoothVector := isLieSmoothVector_trivial I

/-- Passing to a polynomially larger scale preserves `IsCasselmanWallach`. -/
theorem IsCasselmanWallach.mono_scale {𝕜 G V E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {σ₁ σ₂ : G → ℝ}
    (hπ : IsCasselmanWallach I π σ₁) (h1 : ∀ g : G, 0 ≤ σ₁ g)
    {C₀ : ℝ} {k : ℕ} (hC₀ : 0 < C₀) (hle : ∀ g : G, σ₁ g ≤ C₀ * (σ₂ g) ^ k) :
    IsCasselmanWallach I π σ₂ where
  isFrechet := hπ.isFrechet
  isJointlyContinuous := hπ.isJointlyContinuous
  isModerateGrowth := hπ.isModerateGrowth.mono_scale h1 hC₀ hle
  isLieSmoothVector := hπ.isLieSmoothVector

/-- Restricting a Casselman–Wallach representation along a smooth group homomorphism preserves
`IsCasselmanWallach` with the pulled-back scale. -/
theorem IsCasselmanWallach.restrict {𝕜 H₀ G V E₀ H₀' E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid H₀] [TopologicalSpace H₀] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀']
    (I₀ : ModelWithCorners ℝ E₀ H₀') [ChartedSpace H₀' H₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {σ : G → ℝ}
    (hπ : IsCasselmanWallach I π σ) (φ : H₀ →* G) (hφ : ContMDiff I₀ I ∞ φ) :
    IsCasselmanWallach I₀ (π.restrict φ) (σ ∘ φ) where
  isFrechet := hπ.isFrechet
  isJointlyContinuous := hπ.isJointlyContinuous.restrict ⟨φ, hφ.continuous⟩
  isModerateGrowth := hπ.isModerateGrowth.restrict φ
  isLieSmoothVector v := (hπ.isLieSmoothVector v).restrict I₀ I φ hφ

/-- A closed invariant submodule of a Casselman–Wallach representation is again
Casselman–Wallach. -/
theorem IsCasselmanWallach.subrepresentation_of_isClosed {𝕜 G V E H : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {σ : G → ℝ} (hπ : IsCasselmanWallach I π σ)
    (W : Submodule 𝕜 V) (hW_closed : IsClosed (W : Set V))
    (hW : ∀ g, ∀ w ∈ W, π g w ∈ W) :
    IsCasselmanWallach I (π.subrepresentation W hW) σ where
  isFrechet := @IsFrechetSpace.submodule_of_isClosed _ _ _ _ _ _ hπ.isFrechet W hW_closed
  isJointlyContinuous := hπ.isJointlyContinuous.subrepresentation W hW
  isModerateGrowth :=
    have := hπ.isFrechet.polynormableSpace
    hπ.isModerateGrowth.subrepresentation W hW
  isLieSmoothVector w :=
    have := hπ.isFrechet.polynormableSpace
    (isLieSmoothVector_subrepresentation_iff I π W hW w).mpr (hπ.isLieSmoothVector w)

private lemma isFrechetSpace_of_continuousLinearEquiv {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [UniformSpace V] [Module 𝕜 V]
    [AddCommGroup W] [UniformSpace W] [IsUniformAddGroup W] [Module 𝕜 W]
    (e : V ≃L[𝕜] W) (hV : IsFrechetSpace 𝕜 V) : IsFrechetSpace 𝕜 W := by
  have := hV.polynormableSpace
  have := hV.isUniformAddGroup
  have := hV.firstCountableTopology
  have := hV.t2Space
  have := hV.completeSpace
  have hpoly : PolynormableSpace 𝕜 W := e.symm.PolynormableSpace
  have hfc : FirstCountableTopology W := e.symm.toHomeomorph.isInducing.firstCountableTopology
  have ht2 : T2Space W := e.symm.toHomeomorph.isEmbedding.t2Space
  have hu : IsUniformEmbedding e.symm := e.symm.isUniformEmbedding
  have hcomp : CompleteSpace W := by
    rw [completeSpace_iff_isComplete_range hu.isUniformInducing,
      e.symm.surjective.range_eq]
    exact completeSpace_iff_isComplete_univ.mp inferInstance
  exact ⟨hpoly, inferInstance, hfc, ht2, hcomp⟩

/-- The Casselman–Wallach property is invariant under continuous linear representation equivalences
between uniform additive groups. -/
theorem Equiv.isCasselmanWallach_iff {𝕜 G V W E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module 𝕜 V]
    [AddCommGroup W] [UniformSpace W] [IsUniformAddGroup W] [Module 𝕜 W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} (e : π.Equiv ρ) (σ : G → ℝ) :
    IsCasselmanWallach I π σ ↔ IsCasselmanWallach I ρ σ := by
  constructor
  · intro hπ
    exact
      { isFrechet := isFrechetSpace_of_continuousLinearEquiv e.toContinuousLinearEquiv hπ.isFrechet
        isJointlyContinuous := e.isJointlyContinuous_iff.mp hπ.isJointlyContinuous
        isModerateGrowth := (e.isModerateGrowth_iff σ).mp hπ.isModerateGrowth
        isLieSmoothVector := fun w ↦ by
          have hw := (Equiv.isLieSmoothVector_iff I e (e.symm w)).mp
            (hπ.isLieSmoothVector (e.symm w))
          simpa using hw }
  · intro hρ
    exact
      { isFrechet :=
          isFrechetSpace_of_continuousLinearEquiv e.symm.toContinuousLinearEquiv hρ.isFrechet
        isJointlyContinuous := e.isJointlyContinuous_iff.mpr hρ.isJointlyContinuous
        isModerateGrowth := (e.isModerateGrowth_iff σ).mpr hρ.isModerateGrowth
        isLieSmoothVector := fun v ↦
          (Equiv.isLieSmoothVector_iff I e v).mpr (hρ.isLieSmoothVector (e v)) }

end CasselmanWallach

/-! ### 3. Concrete non-degenerate examples and sharp scale separation -/

section Witnesses

/-- The exponential character representation of `Multiplicative ℝ` on `ℝ` with rate `a : ℝ`,
acting by `g ↦ (x ↦ exp (a * Multiplicative.toAdd g) * x)`. -/
noncomputable def expCharRep (a : ℝ) : ContRepresentation ℝ (Multiplicative ℝ) ℝ where
  toMonoidHom :=
    { toFun := fun g ↦ Real.exp (a * Multiplicative.toAdd g) • ContinuousLinearMap.id ℝ ℝ
      map_one' := by
        ext
        simp
      map_mul' := fun g h ↦ by
        ext
        simp [mul_add, Real.exp_add, mul_comm] }

/-- Action formula for `expCharRep`. -/
@[simp, grind =]
theorem expCharRep_apply (a : ℝ) (g : Multiplicative ℝ) (x : ℝ) :
    expCharRep a g x = Real.exp (a * Multiplicative.toAdd g) * x := by
  rfl

/-- For every rate `a : ℝ`, `expCharRep a` is a Casselman–Wallach representation of
`Multiplicative ℝ` with respect to `expAbsScale`. -/
theorem isCasselmanWallach_expCharRep (a : ℝ) :
    IsCasselmanWallach 𝓘(ℝ, ℝ) (expCharRep a) expAbsScale where
  isFrechet := IsFrechetSpace.of_normed
  isJointlyContinuous := by
    rw [isJointlyContinuous_iff]
    have h1 : Continuous fun p : Multiplicative ℝ × ℝ ↦ Multiplicative.toAdd p.1 := continuous_fst
    exact (Real.continuous_exp.comp (continuous_const.mul h1)).mul continuous_snd
  isModerateGrowth := by
    rw [isModerateGrowth_iff_normedSpace (expCharRep a)
      (fun g ↦ isGroupScale_expAbsScale.one_le g)]
    refine ⟨1, ⌈|a|⌉₊, one_pos, fun g x ↦ ?_⟩
    rw [expCharRep_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul,
      expAbsScale_def, ← Real.exp_nat_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg x)
    calc a * Multiplicative.toAdd g
        ≤ |a * Multiplicative.toAdd g| := le_abs_self _
      _ = |a| * |Multiplicative.toAdd g| := abs_mul a _
      _ ≤ (⌈|a|⌉₊ : ℝ) * |Multiplicative.toAdd g| :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil |a|) (abs_nonneg _)
  isLieSmoothVector x := by
    rw [isLieSmoothVector_iff_normedSpace_real]
    have hcont : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (a * t) * x) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    exact hcont.contMDiff

/-- For every nonzero rate `a ≠ 0`, `expCharRep a` fails to be Casselman–Wallach for the
polynomial scale `polyAbsScale`. -/
theorem not_isCasselmanWallach_expCharRep_polyAbsScale {a : ℝ} (ha : a ≠ 0) :
    ¬ IsCasselmanWallach 𝓘(ℝ, ℝ) (expCharRep a) polyAbsScale := by
  intro hcw
  have hmg := (isModerateGrowth_iff_normedSpace (expCharRep a)
    (fun g ↦ isGroupScale_polyAbsScale.one_le g)).mp hcw.isModerateGrowth
  obtain ⟨C, N, hC, hbound⟩ := hmg
  apply not_exists_expAbsScale_le_polyAbsScale
  let K : ℝ := max (|a|⁻¹) 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C * K ^ N, N, by positivity, fun g ↦ ?_⟩
  let x : ℝ := Multiplicative.toAdd g
  let y : ℝ := |x| / a
  have hy_mul : a * y = |x| := mul_div_cancel₀ |x| ha
  have hy_abs : |y| = |a|⁻¹ * |x| := by
    rw [show y = |x| / a from rfl, abs_div, abs_abs, div_eq_inv_mul]
  have hstep := hbound (Multiplicative.ofAdd y) 1
  simp only [expCharRep_apply, toAdd_ofAdd, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hy_mul, norm_one, polyAbsScale_apply, hy_abs] at hstep
  rw [expAbsScale_def, polyAbsScale_def]
  have h1 : 1 + |a|⁻¹ * |x| ≤ K * (1 + |x|) := by
    have hK1 : (1 : ℝ) ≤ K := le_max_right _ _
    have hK2 : |a|⁻¹ ≤ K := le_max_left _ _
    nlinarith [abs_nonneg x]
  have hpow : (1 + |a|⁻¹ * |x|) ^ N ≤ (K * (1 + |x|)) ^ N :=
    pow_le_pow_left₀ (by positivity) h1 N
  rw [mul_pow] at hpow
  calc Real.exp |x|
      ≤ C * (1 + |a|⁻¹ * |x|) ^ N := hstep
    _ ≤ C * (K ^ N * (1 + |x|) ^ N) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = C * K ^ N * (1 + |x|) ^ N := by ring

/-- Non-triviality witness for `expCharRep 1`. -/
theorem expCharRep_one_nontrivial :
    expCharRep 1 (Multiplicative.ofAdd 1) 1 ≠ 1 := by
  simp only [expCharRep_apply, toAdd_ofAdd, mul_one]
  exact ne_of_gt (lt_trans one_lt_two (by linarith [Real.add_one_lt_exp (one_ne_zero)]))

/-- The `n`-th winding unitary character representation of `Circle` on `ℂ`, acting by
`g ↦ (z ↦ (g : ℂ) ^ n * z)`. -/
noncomputable def circleWindingRep (n : ℤ) : ContRepresentation ℂ Circle ℂ where
  toMonoidHom :=
    { toFun := fun g ↦ ((g : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        ext
        simp
      map_mul' := fun g h ↦ by
        ext
        simp [mul_zpow, mul_comm] }

/-- Action formula for `circleWindingRep`. -/
@[simp, grind =]
theorem circleWindingRep_apply (n : ℤ) (g : Circle) (z : ℂ) :
    circleWindingRep n g z = (g : ℂ) ^ n * z := by
  rfl

/-- Every winding character `circleWindingRep n` is unitary on `ℂ`. -/
theorem isUnitary_circleWindingRep (n : ℤ) : (circleWindingRep n).IsUnitary := by
  rw [isUnitary_iff_norm_map]
  intro g z
  simp [circleWindingRep_apply, norm_zpow]

/-- Every winding character `circleWindingRep n` is a Casselman–Wallach representation of `Circle`
with respect to `trivialScale Circle`. -/
theorem isCasselmanWallach_circleWindingRep (n : ℤ) :
    IsCasselmanWallach 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (circleWindingRep n)
      (trivialScale Circle) where
  isFrechet := IsFrechetSpace.of_normed
  isJointlyContinuous := by
    rw [isJointlyContinuous_iff]
    have hpow : Continuous fun g : Circle ↦ ((g ^ n : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_zpow n)
    have heq : (fun p : Circle × ℂ ↦ (circleWindingRep n) p.1 p.2) =
        fun p : Circle × ℂ ↦ ((p.1 ^ n : Circle) : ℂ) * p.2 := by
      ext p; simp [circleWindingRep_apply]
    rw [heq]
    exact (hpow.comp continuous_fst).mul continuous_snd
  isModerateGrowth := (isUnitary_circleWindingRep n).isModerateGrowth (trivialScale Circle)
  isLieSmoothVector z := by
    rw [isLieSmoothVector_iff_normedSpace_complex]
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hpow : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun g : Circle ↦ g ^ n) :=
      TauCeti.contMDiff_zpow n
    have hcoe : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℂ) ∞
        (fun g : Circle ↦ (g : ℂ)) :=
      contMDiff_coe_sphere
    have hmul_z : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ ↦ w * z) :=
      (contDiff_id.mul contDiff_const).contMDiff
    have hmul : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℂ) ∞
        (fun g : Circle ↦ ((g ^ n : Circle) : ℂ) * z) :=
      hmul_z.comp (hcoe.comp hpow)
    refine hmul.congr fun g ↦ ?_
    simp [circleWindingRep_apply]

/-- Non-triviality witness for `circleWindingRep 1` at `Circle.exp (π / 2)`. -/
theorem circleWindingRep_one_exp_pi_div_two :
    circleWindingRep 1 (Circle.exp (Real.pi / 2)) 1 = Complex.I ∧
      circleWindingRep 1 (Circle.exp (Real.pi / 2)) 1 ≠ 1 := by
  have hval : circleWindingRep 1 (Circle.exp (Real.pi / 2)) 1 = Complex.I := by
    simp [circleWindingRep_apply, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h
  have him := congrArg Complex.im h
  simp at him

end Witnesses

end PaperLib.ContRepresentation
