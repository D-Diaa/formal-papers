module

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Algebra.Projectivization

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Furstenberg's Lemma and Precompactness of Projective Stabilizers

This module develops Borel probability measures on `ℙ 𝕜 V` (`RCLike 𝕜`, finite-dimensional normed
space `V`), non-degeneracy, almost-everywhere convergence of linear projections, Furstenberg's
lemma, projective stabilizer subgroups `glStabilizer` and `pglStabilizer`, sequential
unit-norm precompactness of non-degenerate measure stabilizers, and `[Nontrivial]` positive and
negative witnesses on `ℙ ℝ (Fin 2 → ℝ)`.

## Main declarations

* `Submodule.isClosed_projectivization`: every finite-dimensional submodule projectivizes to a
  closed subset of `ℙ K V`.
* `Projectivization.IsNonDegenerate`, `Projectivization.isNonDegenerate_def`,
  `Projectivization.isNonDegenerate_iff`, `Projectivization.nontrivial_of_isProbabilityMeasure`:
  non-degenerate Borel measures on `ℙ K V` assigning zero mass to every proper projective
  subspace.
* `Projectivization.tendsto_linearProjection_of_tendsto`,
  `Projectivization.tendsto_smul_of_tendsto_smul`,
  `Projectivization.tendsto_integral_map_linearProjection`: almost-everywhere convergence and weak
  convergence of projective pushforwards along converging linear endomorphisms.
* `Projectivization.isUnit_of_tendsto_smul_map_eq`,
  `Projectivization.exists_generalLinearGroup_eq_of_tendsto_smul_map_eq`: **Furstenberg's lemma**:
  any nonzero limit of projective-measure-preserving rescaled automorphisms is invertible.
* `Projectivization.glStabilizer`, `Projectivization.pglStabilizer`,
  `Projectivization.exists_subseq_tendsto_mem_glStabilizer_of_isNonDegenerate`,
  `Projectivization.exists_rep_norm_eq_one_subseq_tendsto_mem_pglStabilizer`: stabilizer subgroups
  and sequential compactness of unit-norm stabilizers of non-degenerate probability measures.
* `Projectivization.exists_isProbabilityMeasure_isNonDegenerate_real_finTwo`,
  `Projectivization.exists_dirac_stabilizer_tendsto_nonUnit_real_finTwo`: `[Nontrivial]`
  positive and negative witnesses on `ℙ ℝ (Fin 2 → ℝ)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Closedness of Projective Subspaces and Non-Degeneracy -/

/-- Every finite-dimensional submodule `W ≤ V` over a complete nontrivially normed field
projectivizes to a closed subset of `ℙ K V`. -/
theorem _root_.Submodule.isClosed_projectivization {K V : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V] [Module K V] [ContinuousSMul K V] (W : Submodule K V) [FiniteDimensional K W] :
    IsClosed (W.projectivization : Set (ℙ K V)) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have hpre : mk' K ⁻¹' (W.projectivization : Set (ℙ K V)) =
      (Subtype.val : {v : V // v ≠ 0} → V) ⁻¹' (W : Set V) := by
    ext v
    simp [mk'_eq_mk]
  rw [hpre]
  exact W.isClosed_of_finiteDimensional.preimage continuous_subtype_val

section NonDegenerate

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [MeasurableSpace (ℙ K V)]

/-- A measure `ν` on `ℙ K V` is *non-degenerate* if it assigns zero mass to the projectivization
of every proper `K`-submodule `W ≠ ⊤` of `V`. -/
def IsNonDegenerate (ν : Measure (ℙ K V)) : Prop :=
  ∀ W : Submodule K V, W ≠ ⊤ → ν (W.projectivization : Set (ℙ K V)) = 0

/-- Explicit unfolding of `Projectivization.IsNonDegenerate`. -/
theorem isNonDegenerate_def (ν : Measure (ℙ K V)) :
    IsNonDegenerate ν = ∀ W : Submodule K V, W ≠ ⊤ → ν (W.projectivization : Set (ℙ K V)) = 0 :=
  rfl

/-- Characterization of `IsNonDegenerate ν` by vanishing on proper projective subspaces. -/
@[simp, grind =]
theorem isNonDegenerate_iff {ν : Measure (ℙ K V)} :
    IsNonDegenerate ν ↔ ∀ W : Submodule K V, W ≠ ⊤ → ν (W.projectivization : Set (ℙ K V)) = 0 :=
  Iff.rfl

/-- Any probability measure on `ℙ K V` forces `V` to be nontrivial (since `ℙ K V` is nonempty). -/
theorem nontrivial_of_isProbabilityMeasure (ν : Measure (ℙ K V)) [IsProbabilityMeasure ν] :
    Nontrivial V := by
  obtain ⟨p⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  exact ⟨⟨p.rep, 0, p.rep_ne_zero⟩⟩

/-- For a non-degenerate measure `ν` and a nonzero linear endomorphism `T : V →ₗ[K] V`,
almost every point of `ℙ K V` lies in `linearProjectionDomain T`. -/
private lemma ae_mem_linearProjectionDomain {ν : Measure (ℙ K V)} (hν : IsNonDegenerate ν)
    {T : V →ₗ[K] V} (hT : T ≠ 0) :
    ∀ᵐ p ∂ν, p ∈ linearProjectionDomain T := by
  rw [ae_iff]
  have hker : LinearMap.ker T ≠ ⊤ := fun htop ↦ hT <| LinearMap.ext fun v ↦
    LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hcompl : {a : ℙ K V | a ∉ linearProjectionDomain T} =
      ((LinearMap.ker T).projectivization : Set (ℙ K V)) := by
    ext p
    induction p using ind with | h v hv =>
    simp [mk_mem_linearProjectionDomain_iff, LinearMap.mem_ker]
  rw [hcompl]
  exact hν (LinearMap.ker T) hker

end NonDegenerate

/-! ### Projective Action Convergence and Weak Convergence -/

section Convergence

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private lemma linearProjection_smul_eq_generalLinearGroup_smul [Nontrivial V]
    {c : 𝕜} (hc : c ≠ 0) (g : LinearMap.GeneralLinearGroup 𝕜 V)
    (T : V →L[𝕜] V) (hT : T.toLinearMap = c • (g : V →ₗ[𝕜] V)) (p : ℙ 𝕜 V) :
    linearProjection T.toLinearMap p = g • p := by
  induction p using ind with | h v hv =>
  have hgv : g • v ≠ 0 := (smul_ne_zero_iff_ne g).mpr hv
  have hTv : T.toLinearMap v ≠ 0 := by
    rw [hT, LinearMap.smul_apply]
    exact smul_ne_zero hc hgv
  rw [linearProjection_mk T.toLinearMap hv hTv, smul_mk]
  exact (mk_eq_mk_iff' 𝕜 _ _ hTv hgv).mpr ⟨c, by rw [hT, LinearMap.smul_apply]; rfl⟩

/-- If continuous linear maps `T n : V →L[𝕜] V` converge to `B : V →L[𝕜] V`, then
`linearProjection (T n) p` converges to `linearProjection B p` at every point `p` outside
`(ker B).projectivization`. -/
theorem tendsto_linearProjection_of_tendsto [Nontrivial V] {T : ℕ → V →L[𝕜] V} {B : V →L[𝕜] V}
    (hlim : Tendsto T atTop (𝓝 B)) {p : ℙ 𝕜 V}
    (hp : p ∉ ((LinearMap.ker B.toLinearMap).projectivization : Set (ℙ 𝕜 V))) :
    Tendsto (fun n ↦ linearProjection (T n).toLinearMap p) atTop
      (𝓝 (linearProjection B.toLinearMap p)) := by
  classical
  induction p using ind with | h v hv =>
  have hBv : B v ≠ 0 := fun h0 ↦ hp ((Submodule.mk_mem_projectivization_iff _ hv).mpr h0)
  have hTv_lim : Tendsto (fun n ↦ T n v) atTop (𝓝 (B v)) :=
    (ContinuousLinearMap.apply 𝕜 V v).continuous.tendsto B |>.comp hlim
  have hTv_ne : ∀ᶠ n in atTop, T n v ≠ 0 :=
    hTv_lim.eventually (isOpen_compl_singleton.mem_nhds hBv)
  let seq : ℕ → {w : V // w ≠ 0} := fun n ↦
    if h : T n v = 0 then ⟨B v, hBv⟩ else ⟨T n v, h⟩
  have hseq_lim : Tendsto seq atTop (𝓝 ⟨B v, hBv⟩) := by
    rw [tendsto_subtype_rng]
    refine hTv_lim.congr' ?_
    filter_upwards [hTv_ne] with n hn
    simp [seq, hn]
  have hmk_lim : Tendsto (fun n ↦ mk' 𝕜 (seq n)) atTop (𝓝 (mk' 𝕜 ⟨B v, hBv⟩)) :=
    (continuous_mk'.tendsto _).comp hseq_lim
  rw [linearProjection_mk B.toLinearMap hv hBv]
  change Tendsto (fun n ↦ linearProjection (T n).toLinearMap (mk 𝕜 v hv)) atTop
    (𝓝 (mk' 𝕜 ⟨B v, hBv⟩))
  refine hmk_lim.congr' ?_
  filter_upwards [hTv_ne] with n hn
  rw [linearProjection_mk (T n).toLinearMap hv hn]
  simp [seq, hn, mk'_eq_mk]

/-- If rescaled automorphisms `c n • (g n : V →ₗ[𝕜] V)` (`c n ≠ 0`) converge to `B : V →L[𝕜] V`,
then `g n • p` converges to `linearProjection B p` for every point `p` outside
`(ker B).projectivization`. -/
theorem tendsto_smul_of_tendsto_smul [FiniteDimensional 𝕜 V] [Nontrivial V] {c : ℕ → 𝕜}
    (hc : ∀ n, c n ≠ 0) {g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V} {B : V →L[𝕜] V}
    (hlim : Tendsto (fun n ↦ c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap) atTop (𝓝 B))
    {p : ℙ 𝕜 V} (hp : p ∉ ((LinearMap.ker B.toLinearMap).projectivization : Set (ℙ 𝕜 V))) :
    Tendsto (fun n ↦ g n • p) atTop (𝓝 (linearProjection B.toLinearMap p)) := by
  have hproj := tendsto_linearProjection_of_tendsto hlim hp
  refine hproj.congr fun n ↦ ?_
  exact linearProjection_smul_eq_generalLinearGroup_smul (hc n) (g n)
    (c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap) rfl p

private lemma continuousOn_linearProjection [Nontrivial V] (T : V →L[𝕜] V) :
    ContinuousOn (linearProjection T.toLinearMap) (linearProjectionDomain T.toLinearMap) := by
  let U : Set (ℙ 𝕜 V) := linearProjectionDomain T.toLinearMap
  have hq : IsQuotientMap (U.restrictPreimage (mk' 𝕜)) :=
    (isOpenQuotientMap_mk'.restrictPreimage U).isQuotientMap
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have hcomp : ((U.domRestrict (linearProjection T.toLinearMap)) ∘ (U.restrictPreimage (mk' 𝕜))) =
      fun v : mk' 𝕜 ⁻¹' U ↦ mk 𝕜 (T v.1.1) (by
        have hvU : mk 𝕜 v.1.1 v.1.2 ∈ U := v.2
        exact (mk_mem_linearProjectionDomain_iff T.toLinearMap v.1.2).mp hvU) := by
    ext v
    have hvU : mk 𝕜 v.1.1 v.1.2 ∈ U := v.2
    have hTv : T.toLinearMap v.1.1 ≠ 0 :=
      (mk_mem_linearProjectionDomain_iff T.toLinearMap v.1.2).mp hvU
    change linearProjection T.toLinearMap (mk' 𝕜 v.1) = mk 𝕜 (T v.1.1) hTv
    rw [mk'_eq_mk, linearProjection_mk T.toLinearMap v.1.2 hTv]
    rfl
  rw [hcomp]
  exact continuous_mk (T.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _

private lemma aemeasurable_linearProjection [Nontrivial V]
    [MeasurableSpace (ℙ 𝕜 V)] [BorelSpace (ℙ 𝕜 V)] {ν : Measure (ℙ 𝕜 V)}
    (hν : IsNonDegenerate ν) {T : V →L[𝕜] V} (hT : T ≠ 0) :
    AEMeasurable (linearProjection T.toLinearMap) ν := by
  classical
  let U : Set (ℙ 𝕜 V) := linearProjectionDomain T.toLinearMap
  have hU_open : IsOpen U := isOpen_linearProjectionDomain T.continuous
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (ℙ 𝕜 V))
  let g : ℙ 𝕜 V → ℙ 𝕜 V := U.piecewise (linearProjection T.toLinearMap) (fun _ ↦ p₀)
  have hg_meas : Measurable g :=
    (continuousOn_linearProjection T).measurable_piecewise continuousOn_const hU_open.measurableSet
  have hT_lin : T.toLinearMap ≠ 0 := fun h ↦ hT (ContinuousLinearMap.coe_inj.mp h)
  have hae : linearProjection T.toLinearMap =ᵐ[ν] g := by
    filter_upwards [ae_mem_linearProjectionDomain hν hT_lin] with p hp
    exact (Set.piecewise_eq_of_mem _ _ _ hp).symm
  exact hg_meas.aemeasurable.congr hae.symm

/-- **Furstenberg dominated convergence**: if `ν` is a non-degenerate Borel probability measure on
`ℙ 𝕜 V` and `h n → B ≠ 0` in `V →L[𝕜] V`, then the pushforward measures
`(linearProjection (h n))_* ν` converge weakly on `C(ℙ 𝕜 V, ℝ)` to `(linearProjection B)_* ν`. -/
theorem tendsto_integral_map_linearProjection [FiniteDimensional 𝕜 V] [Nontrivial V]
    [MeasurableSpace (ℙ 𝕜 V)] [BorelSpace (ℙ 𝕜 V)] {ν : Measure (ℙ 𝕜 V)} [IsProbabilityMeasure ν]
    (hν : IsNonDegenerate ν) {h : ℕ → V →L[𝕜] V} {B : V →L[𝕜] V} (hB : B ≠ 0)
    (hlim : Tendsto h atTop (𝓝 B)) (f : C(ℙ 𝕜 V, ℝ)) :
    Tendsto (fun n ↦ ∫ p, f p ∂(Measure.map (linearProjection (h n).toLinearMap) ν)) atTop
      (𝓝 (∫ p, f p ∂(Measure.map (linearProjection B.toLinearMap) ν))) := by
  have hB_lin : B.toLinearMap ≠ 0 := fun h0 ↦ hB (ContinuousLinearMap.coe_inj.mp h0)
  have hne : ∀ᶠ n in atTop, h n ≠ 0 :=
    hlim.eventually (isOpen_compl_singleton.mem_nhds hB)
  have hae_meas : ∀ᶠ n in atTop, AEMeasurable (linearProjection (h n).toLinearMap) ν :=
    hne.mono fun n hn ↦ aemeasurable_linearProjection hν hn
  have hB_meas : AEMeasurable (linearProjection B.toLinearMap) ν :=
    aemeasurable_linearProjection hν hB
  have hint_eq_n :
      (fun n ↦ ∫ p, f p ∂(Measure.map (linearProjection (h n).toLinearMap) ν)) =ᶠ[atTop]
        fun n ↦ ∫ p, f (linearProjection (h n).toLinearMap p) ∂ν :=
    hae_meas.mono fun n hn ↦
      integral_map hn f.continuous.measurable.aestronglyMeasurable
  have hint_eq_B : ∫ p, f p ∂(Measure.map (linearProjection B.toLinearMap) ν) =
      ∫ p, f (linearProjection B.toLinearMap p) ∂ν :=
    integral_map hB_meas f.continuous.measurable.aestronglyMeasurable
  rw [hint_eq_B]
  refine Tendsto.congr' (EventuallyEq.symm hint_eq_n) ?_
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
    (integrable_const C) ?_
  · exact hae_meas.mono fun n hn ↦
      f.continuous.measurable.comp_aemeasurable hn |>.aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun p ↦ hC _ (Set.mem_univ _)
  · filter_upwards [ae_mem_linearProjectionDomain hν hB_lin] with p hp
    have hp' : p ∉ ((LinearMap.ker B.toLinearMap).projectivization : Set (ℙ 𝕜 V)) := by
      intro hmem
      have : p ∉ linearProjectionDomain B.toLinearMap := by
        induction p using ind with | h v hv =>
        simp only [mk_mem_linearProjectionDomain_iff, ne_eq, not_not]
        exact (Submodule.mk_mem_projectivization_iff _ hv).mp hmem
      exact this hp
    exact (f.continuous.tendsto _).comp (tendsto_linearProjection_of_tendsto hlim hp')

end Convergence

/-! ### Furstenberg's Lemma -/

section Furstenberg

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [MeasurableSpace (ℙ 𝕜 V)] [BorelSpace (ℙ 𝕜 V)]

private lemma measure_closed_disjoint_range_eq_zero {ν : Measure (ℙ 𝕜 V)} [IsProbabilityMeasure ν]
    (hν : IsNonDegenerate ν) {g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V}
    (hg : ∀ n, Measure.map (fun p ↦ g n • p) ν = ν) {c : ℕ → 𝕜} (hc : ∀ n, c n ≠ 0)
    {B : V →L[𝕜] V} (hB : B ≠ 0)
    (hlim : Tendsto (fun n ↦ c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap) atTop (𝓝 B))
    {F : Set (ℙ 𝕜 V)} (hF : IsClosed F)
    (hdisj : Disjoint F ((LinearMap.range B.toLinearMap).projectivization : Set (ℙ 𝕜 V))) :
    ν F = 0 := by
  have : Nontrivial V := nontrivial_of_isProbabilityMeasure ν
  let I : Set (ℙ 𝕜 V) := ((LinearMap.range B.toLinearMap).projectivization : Set (ℙ 𝕜 V))
  have hI_closed : IsClosed I := Submodule.isClosed_projectivization _
  obtain ⟨f, hfI, hfF, hf01⟩ := exists_continuous_zero_one_of_isClosed hI_closed hF hdisj.symm
  have hB_lin : B.toLinearMap ≠ 0 := fun h0 ↦ hB (ContinuousLinearMap.coe_inj.mp h0)
  have hfB_ae : (fun p ↦ f (linearProjection B.toLinearMap p)) =ᵐ[ν] 0 := by
    filter_upwards [ae_mem_linearProjectionDomain hν hB_lin] with p hp
    have hp_mem : linearProjection B.toLinearMap p ∈ I := by
      have himg : linearProjection B.toLinearMap p ∈
          linearProjection B.toLinearMap '' linearProjectionDomain B.toLinearMap :=
        ⟨p, hp, rfl⟩
      rwa [image_linearProjection_linearProjectionDomain] at himg
    exact hfI hp_mem
  have hintB : ∫ p, f p ∂(Measure.map (linearProjection B.toLinearMap) ν) = 0 := by
    rw [integral_map (aemeasurable_linearProjection hν hB)
      f.continuous.measurable.aestronglyMeasurable]
    exact integral_eq_zero_of_ae hfB_ae
  have hint_n : ∀ n, ∫ p, f p ∂(Measure.map (linearProjection
      (c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap).toLinearMap) ν) = ∫ p, f p ∂ν := fun n ↦ by
    have hfun : (linearProjection
        (c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap).toLinearMap) = fun p ↦ g n • p :=
      funext fun p ↦ linearProjection_smul_eq_generalLinearGroup_smul (hc n) (g n)
        (c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap) rfl p
    rw [hfun, hg n]
  have hweak := tendsto_integral_map_linearProjection hν hB hlim f
  simp_rw [hint_n, hintB] at hweak
  have hint_f : ∫ p, f p ∂ν = 0 := tendsto_nhds_unique tendsto_const_nhds hweak
  have hf_int : Integrable f ν := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hle : ν.real F ≤ ∫ p, f p ∂ν := by
    calc ν.real F = ∫ _ in F, (1 : ℝ) ∂ν := by simp
      _ = ∫ p in F, f p ∂ν := setIntegral_congr_fun hF.measurableSet fun x hx ↦ (hfF hx).symm
      _ ≤ ∫ p, f p ∂ν := setIntegral_le_integral hf_int (Eventually.of_forall fun x ↦ (hf01 x).1)
  have hreal0 : ν.real F = 0 := le_antisymm (hle.trans_eq hint_f) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top ν F)).mp hreal0

/-- **Furstenberg's lemma**: if a sequence of automorphisms `g n ∈ GL_𝕜(V)` preserves a
non-degenerate Borel probability measure `ν` on `ℙ 𝕜 V`, and rescalings `c n • g n` (`c n ≠ 0`)
converge in `V →L[𝕜] V` to a nonzero operator `B ≠ 0`, then `B` is invertible (`IsUnit B`). -/
theorem isUnit_of_tendsto_smul_map_eq {ν : Measure (ℙ 𝕜 V)} [IsProbabilityMeasure ν]
    (hν : IsNonDegenerate ν) {g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V}
    (hg : ∀ n, Measure.map (fun p ↦ g n • p) ν = ν) {c : ℕ → 𝕜} (hc : ∀ n, c n ≠ 0)
    {B : V →L[𝕜] V} (hB : B ≠ 0)
    (hlim : Tendsto (fun n ↦ c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap) atTop (𝓝 B)) :
    IsUnit B.toLinearMap := by
  have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  have : SecondCountableTopology (ℙ 𝕜 V) := inferInstance
  rw [LinearMap.isUnit_iff_range_eq_top]
  by_contra hrange_ne_top
  let I : Set (ℙ 𝕜 V) := ((LinearMap.range B.toLinearMap).projectivization : Set (ℙ 𝕜 V))
  have hI_closed : IsClosed I := Submodule.isClosed_projectivization _
  have hνI : ν I = 0 := hν (LinearMap.range B.toLinearMap) hrange_ne_top
  let S : Set (Set (ℙ 𝕜 V)) :=
    {U ∈ TopologicalSpace.countableBasis (ℙ 𝕜 V) | closure U ⊆ Iᶜ}
  have hS_count : S.Countable :=
    (TopologicalSpace.countable_countableBasis (ℙ 𝕜 V)).mono fun _ hU ↦ hU.1
  have hI_compl_eq : Iᶜ = ⋃ U ∈ S, closure U := by
    refine subset_antisymm ?_ (iUnion₂_subset fun _ hU ↦ hU.2)
    intro x hx
    obtain ⟨t, ⟨ht_nhds, ht_closed⟩, ht_sub⟩ :=
      (closed_nhds_basis x).mem_iff.mp (hI_closed.isOpen_compl.mem_nhds hx)
    obtain ⟨U, ⟨hU_basis, hxU⟩, hUt⟩ :=
      (TopologicalSpace.isBasis_countableBasis (ℙ 𝕜 V)).nhds_hasBasis.mem_iff.mp ht_nhds
    refine mem_biUnion ⟨hU_basis, ?_⟩ (subset_closure hxU)
    exact (ht_closed.closure_subset_iff.mpr hUt).trans ht_sub
  have hνI_compl : ν Iᶜ = 0 := by
    rw [hI_compl_eq, measure_biUnion_null_iff hS_count]
    intro U hU
    exact measure_closed_disjoint_range_eq_zero hν hg hc hB hlim isClosed_closure
      (Set.subset_compl_iff_disjoint_right.mp hU.2)
  have hsum := prob_add_prob_compl (μ := ν) hI_closed.measurableSet
  rw [hνI, hνI_compl, zero_add] at hsum
  exact zero_ne_one hsum

/-- Equivalent formulation of Furstenberg's lemma producing `e : LinearMap.GeneralLinearGroup 𝕜 V`
with `(e : V →ₗ[𝕜] V) = B.toLinearMap`. -/
theorem exists_generalLinearGroup_eq_of_tendsto_smul_map_eq {ν : Measure (ℙ 𝕜 V)}
    [IsProbabilityMeasure ν] (hν : IsNonDegenerate ν) {g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V}
    (hg : ∀ n, Measure.map (fun p ↦ g n • p) ν = ν) {c : ℕ → 𝕜} (hc : ∀ n, c n ≠ 0)
    {B : V →L[𝕜] V} (hB : B ≠ 0)
    (hlim : Tendsto (fun n ↦ c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap) atTop (𝓝 B)) :
    ∃ e : LinearMap.GeneralLinearGroup 𝕜 V, (e : V →ₗ[𝕜] V) = B.toLinearMap := by
  obtain ⟨e, he⟩ := isUnit_of_tendsto_smul_map_eq hν hg hc hB hlim
  exact ⟨e, he⟩

end Furstenberg

/-! ### Stabilizer Subgroups and Precompactness -/

section StabilizerCont

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

private lemma continuous_generalLinearGroup_smul (g : LinearMap.GeneralLinearGroup 𝕜 V) :
    Continuous (fun p : ℙ 𝕜 V ↦ g • p) := by
  have hfun : (fun p : ℙ 𝕜 V ↦ g • p) =
      map g.toLinearEquiv.toLinearMap g.toLinearEquiv.injective :=
    funext (generalLinearGroup_smul_def g)
  rw [hfun]
  exact continuous_map g.toLinearEquiv.injective
    (LinearMap.continuous_of_finiteDimensional g.toLinearEquiv.toLinearMap)

private lemma continuous_projGenLinGroup_smul (γ : LinearMap.ProjGenLinGroup 𝕜 V) :
    Continuous (fun p : ℙ 𝕜 V ↦ γ • p) := by
  induction γ using LinearMap.ProjGenLinGroup.induction_on with | hmk g =>
  simpa only [projGenLinGroup_mk_smul] using continuous_generalLinearGroup_smul g

end StabilizerCont

section Stabilizer

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [MeasurableSpace (ℙ 𝕜 V)] [BorelSpace (ℙ 𝕜 V)]

/-- The stabilizer subgroup in `GL_𝕜(V)` of a Borel measure `ν` on `ℙ 𝕜 V`. -/
def glStabilizer (ν : Measure (ℙ 𝕜 V)) : Subgroup (LinearMap.GeneralLinearGroup 𝕜 V) where
  carrier := {g | Measure.map (fun p ↦ g • p) ν = ν}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hcomp : (fun p : ℙ 𝕜 V ↦ (g * h) • p) = (fun p ↦ g • p) ∘ (fun p ↦ h • p) :=
      funext fun p ↦ mul_smul g h p
    rw [Set.mem_ofPred_eq, hcomp,
      ← Measure.map_map (continuous_generalLinearGroup_smul g).measurable
        (continuous_generalLinearGroup_smul h).measurable, hh, hg]
  inv_mem' {g} hg := by
    have hcomp : (fun p : ℙ 𝕜 V ↦ g⁻¹ • p) ∘ (fun p ↦ g • p) = id :=
      funext fun p ↦ inv_smul_smul g p
    rw [Set.mem_ofPred_eq]
    calc Measure.map (fun p ↦ g⁻¹ • p) ν
        = Measure.map (fun p ↦ g⁻¹ • p) (Measure.map (fun p ↦ g • p) ν) := by rw [hg]
      _ = Measure.map ((fun p ↦ g⁻¹ • p) ∘ (fun p ↦ g • p)) ν :=
          Measure.map_map (continuous_generalLinearGroup_smul g⁻¹).measurable
            (continuous_generalLinearGroup_smul g).measurable
      _ = ν := by rw [hcomp, Measure.map_id]

/-- Explicit unfolding of `Projectivization.glStabilizer`. -/
theorem glStabilizer_def (ν : Measure (ℙ 𝕜 V)) :
    (glStabilizer ν : Set (LinearMap.GeneralLinearGroup 𝕜 V)) =
      {g | Measure.map (fun p ↦ g • p) ν = ν} :=
  rfl

/-- Membership in `glStabilizer ν` means preserving `ν` under pushforward. -/
@[simp, grind =]
theorem mem_glStabilizer_iff {ν : Measure (ℙ 𝕜 V)} {g : LinearMap.GeneralLinearGroup 𝕜 V} :
    g ∈ glStabilizer ν ↔ Measure.map (fun p ↦ g • p) ν = ν :=
  Iff.rfl

/-- The stabilizer subgroup in `PGL_𝕜(V)` of a Borel measure `ν` on `ℙ 𝕜 V`. -/
def pglStabilizer (ν : Measure (ℙ 𝕜 V)) : Subgroup (LinearMap.ProjGenLinGroup 𝕜 V) where
  carrier := {γ | Measure.map (fun p ↦ γ • p) ν = ν}
  one_mem' := by simp
  mul_mem' {γ₁ γ₂} hγ₁ hγ₂ := by
    have hcomp : (fun p : ℙ 𝕜 V ↦ (γ₁ * γ₂) • p) = (fun p ↦ γ₁ • p) ∘ (fun p ↦ γ₂ • p) :=
      funext fun p ↦ mul_smul γ₁ γ₂ p
    rw [Set.mem_ofPred_eq, hcomp,
      ← Measure.map_map (continuous_projGenLinGroup_smul γ₁).measurable
        (continuous_projGenLinGroup_smul γ₂).measurable, hγ₂, hγ₁]
  inv_mem' {γ} hγ := by
    have hcomp : (fun p : ℙ 𝕜 V ↦ γ⁻¹ • p) ∘ (fun p ↦ γ • p) = id :=
      funext fun p ↦ inv_smul_smul γ p
    rw [Set.mem_ofPred_eq]
    calc Measure.map (fun p ↦ γ⁻¹ • p) ν
        = Measure.map (fun p ↦ γ⁻¹ • p) (Measure.map (fun p ↦ γ • p) ν) := by rw [hγ]
      _ = Measure.map ((fun p ↦ γ⁻¹ • p) ∘ (fun p ↦ γ • p)) ν :=
          Measure.map_map (continuous_projGenLinGroup_smul γ⁻¹).measurable
            (continuous_projGenLinGroup_smul γ).measurable
      _ = ν := by rw [hcomp, Measure.map_id]

/-- Explicit unfolding of `Projectivization.pglStabilizer`. -/
theorem pglStabilizer_def (ν : Measure (ℙ 𝕜 V)) :
    (pglStabilizer ν : Set (LinearMap.ProjGenLinGroup 𝕜 V)) =
      {γ | Measure.map (fun p ↦ γ • p) ν = ν} :=
  rfl

/-- Membership in `pglStabilizer ν` means preserving `ν` under pushforward. -/
@[simp, grind =]
theorem mem_pglStabilizer_iff {ν : Measure (ℙ 𝕜 V)} {γ : LinearMap.ProjGenLinGroup 𝕜 V} :
    γ ∈ pglStabilizer ν ↔ Measure.map (fun p ↦ γ • p) ν = ν :=
  Iff.rfl

/-- An element `LinearMap.ProjGenLinGroup.mk 𝕜 V g` belongs to `pglStabilizer ν` iff `g` belongs
to `glStabilizer ν`. -/
@[grind =]
theorem mk_mem_pglStabilizer_iff {ν : Measure (ℙ 𝕜 V)} {g : LinearMap.GeneralLinearGroup 𝕜 V} :
    LinearMap.ProjGenLinGroup.mk 𝕜 V g ∈ pglStabilizer ν ↔ g ∈ glStabilizer ν := by
  simp only [mem_pglStabilizer_iff, mem_glStabilizer_iff, projGenLinGroup_mk_smul]

omit [MeasurableSpace (ℙ 𝕜 V)] [BorelSpace (ℙ 𝕜 V)] in
private lemma clm_ne_zero_of_generalLinearGroup [Nontrivial V]
    (g : LinearMap.GeneralLinearGroup 𝕜 V) :
    (g : V →ₗ[𝕜] V).toContinuousLinearMap ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro h0
  have hgv : (g : V →ₗ[𝕜] V) v = 0 := by
    change ((g : V →ₗ[𝕜] V).toContinuousLinearMap) v = 0
    rw [h0]
    rfl
  exact (smul_ne_zero_iff_ne g).mpr hv hgv

/-- **Unit-Norm Sequential Precompactness of `glStabilizer`**: for any non-degenerate Borel
probability measure `ν` on `ℙ 𝕜 V` and any sequence `g n ∈ glStabilizer ν`, normalizing by
`‖(g n : V →ₗ[𝕜] V).toContinuousLinearMap‖⁻¹` admits a subsequence converging in `V →L[𝕜] V` to an
element `e ∈ glStabilizer ν` of operator norm `1`. -/
theorem exists_subseq_tendsto_mem_glStabilizer_of_isNonDegenerate {ν : Measure (ℙ 𝕜 V)}
    [IsProbabilityMeasure ν] (hν : IsNonDegenerate ν)
    {g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V} (hg : ∀ n, g n ∈ glStabilizer ν) :
    ∃ (e : LinearMap.GeneralLinearGroup 𝕜 V) (φ : ℕ → ℕ), StrictMono φ ∧ e ∈ glStabilizer ν ∧
      ‖(e : V →ₗ[𝕜] V).toContinuousLinearMap‖ = 1 ∧
      Tendsto (fun k ↦
        ((‖(g (φ k) : V →ₗ[𝕜] V).toContinuousLinearMap‖⁻¹ : ℝ) : 𝕜) •
          (g (φ k) : V →ₗ[𝕜] V).toContinuousLinearMap)
        atTop (𝓝 (e : V →ₗ[𝕜] V).toContinuousLinearMap) := by
  have : Nontrivial V := nontrivial_of_isProbabilityMeasure ν
  have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  have : ProperSpace (V →L[𝕜] V) := FiniteDimensional.proper_rclike 𝕜 (V →L[𝕜] V)
  let c : ℕ → 𝕜 := fun n ↦ ((‖(g n : V →ₗ[𝕜] V).toContinuousLinearMap‖⁻¹ : ℝ) : 𝕜)
  let u : ℕ → V →L[𝕜] V := fun n ↦ c n • (g n : V →ₗ[𝕜] V).toContinuousLinearMap
  have hc_ne : ∀ n, c n ≠ 0 := fun n ↦ by
    have hnorm : 0 < ‖(g n : V →ₗ[𝕜] V).toContinuousLinearMap‖ :=
      norm_pos_iff.mpr (clm_ne_zero_of_generalLinearGroup (g n))
    simp [c, hnorm.ne']
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : V →L[𝕜] V) 1 := fun n ↦ by
    have hnorm : 0 < ‖(g n : V →ₗ[𝕜] V).toContinuousLinearMap‖ :=
      norm_pos_iff.mpr (clm_ne_zero_of_generalLinearGroup (g n))
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp only [c, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnorm)]
    exact inv_mul_cancel₀ hnorm.ne'
  obtain ⟨B, hB_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : V →L[𝕜] V) 1).tendsto_subseq hu_sphere
  have hB_norm : ‖B‖ = 1 := mem_sphere_zero_iff_norm.mp hB_mem
  have hB_ne : B ≠ 0 := norm_ne_zero_iff.mp (hB_norm.symm ▸ one_ne_zero)
  have hgφ : ∀ k, Measure.map (fun p ↦ g (φ k) • p) ν = ν :=
    fun k ↦ (mem_glStabilizer_iff).mp (hg (φ k))
  obtain ⟨e, he⟩ := exists_generalLinearGroup_eq_of_tendsto_smul_map_eq hν hgφ (fun k ↦ hc_ne (φ k))
    hB_ne hφ_lim
  have he_clm : (e : V →ₗ[𝕜] V).toContinuousLinearMap = B :=
    (LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap _ _).mpr he
  refine ⟨e, φ, hφ_mono, ?_, by rw [he_clm, hB_norm], by rwa [he_clm]⟩
  rw [mem_glStabilizer_iff]
  have : SecondCountableTopology (ℙ 𝕜 V) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (ℙ 𝕜 V) := inferInstance
  have : IsFiniteMeasure (Measure.map (fun p ↦ e • p) ν) :=
    Measure.isFiniteMeasure_map ν (fun p ↦ e • p)
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have he_map : Measure.map (fun p ↦ e • p) ν =
      Measure.map (linearProjection B.toLinearMap) ν := by
    congr 1
    ext p
    exact (linearProjection_smul_eq_generalLinearGroup_smul (𝕜 := 𝕜) one_ne_zero e B
      (by rw [one_smul, he]) p).symm
  have hk_int : ∀ k,
      ∫ p, f.toContinuousMap p ∂(Measure.map (linearProjection (u (φ k)).toLinearMap) ν) =
        ∫ p, f.toContinuousMap p ∂ν := fun k ↦ by
    have hfun : (linearProjection (u (φ k)).toLinearMap) = fun p ↦ g (φ k) • p :=
      funext fun p ↦ linearProjection_smul_eq_generalLinearGroup_smul (hc_ne (φ k)) (g (φ k))
        (u (φ k)) rfl p
    rw [hfun, hgφ k]
  have hweak := tendsto_integral_map_linearProjection hν hB_ne hφ_lim f.toContinuousMap
  have hweak' : Tendsto (fun _ : ℕ ↦ ∫ p, f.toContinuousMap p ∂ν) atTop
      (𝓝 (∫ p, f.toContinuousMap p ∂(Measure.map (linearProjection B.toLinearMap) ν))) :=
    hweak.congr hk_int
  rw [he_map]
  exact (tendsto_nhds_unique tendsto_const_nhds hweak').symm

/-- **Sequential Compactness of `pglStabilizer`**: every sequence `γ n ∈ pglStabilizer ν` for a
non-degenerate Borel probability measure `ν` admits unit-norm representatives
`g n : GL_𝕜(V)` (`mk 𝕜 V (g n) = γ n`, `‖g n‖ = 1`) and a subsequence converging to some
`e ∈ glStabilizer ν` (in particular `[e] ∈ pglStabilizer ν`) with `‖e‖ = 1`. -/
theorem exists_rep_norm_eq_one_subseq_tendsto_mem_pglStabilizer {ν : Measure (ℙ 𝕜 V)}
    [IsProbabilityMeasure ν] (hν : IsNonDegenerate ν)
    {γ : ℕ → LinearMap.ProjGenLinGroup 𝕜 V} (hγ : ∀ n, γ n ∈ pglStabilizer ν) :
    ∃ (g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V) (e : LinearMap.GeneralLinearGroup 𝕜 V)
      (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, LinearMap.ProjGenLinGroup.mk 𝕜 V (g n) = γ n) ∧
      (∀ n, ‖(g n : V →ₗ[𝕜] V).toContinuousLinearMap‖ = 1) ∧
      e ∈ glStabilizer ν ∧
      ‖(e : V →ₗ[𝕜] V).toContinuousLinearMap‖ = 1 ∧
      Tendsto (fun k ↦ (g (φ k) : V →ₗ[𝕜] V).toContinuousLinearMap) atTop
        (𝓝 (e : V →ₗ[𝕜] V).toContinuousLinearMap) := by
  have : Nontrivial V := nontrivial_of_isProbabilityMeasure ν
  choose g₀ hg₀ using fun n ↦ LinearMap.ProjGenLinGroup.mk_surjective (γ n)
  let r : ℕ → ℝ := fun n ↦ ‖(g₀ n : V →ₗ[𝕜] V).toContinuousLinearMap‖
  have hr_pos : ∀ n, 0 < r n := fun n ↦ norm_pos_iff.mpr (clm_ne_zero_of_generalLinearGroup (g₀ n))
  let u : ℕ → 𝕜ˣ := fun n ↦ Units.mk0 (((r n)⁻¹ : ℝ) : 𝕜) (by simp [(hr_pos n).ne'])
  let g : ℕ → LinearMap.GeneralLinearGroup 𝕜 V :=
    fun n ↦ LinearMap.GeneralLinearGroup.scalar 𝕜 V (u n) * g₀ n
  have hg_mk : ∀ n, LinearMap.ProjGenLinGroup.mk 𝕜 V (g n) = γ n := fun n ↦ by
    simp [g, map_mul, LinearMap.ProjGenLinGroup.mk_scalar, hg₀ n]
  have hg_stab : ∀ n, g n ∈ glStabilizer ν := fun n ↦
    mk_mem_pglStabilizer_iff.mp ((hg_mk n).symm ▸ hγ n)
  have hg_norm : ∀ n, ‖(g n : V →ₗ[𝕜] V).toContinuousLinearMap‖ = 1 := fun n ↦ by
    have hclm : (g n : V →ₗ[𝕜] V).toContinuousLinearMap =
        ((u n : 𝕜) • (g₀ n : V →ₗ[𝕜] V).toContinuousLinearMap) := by
      ext v
      simp [g, LinearMap.GeneralLinearGroup.val_scalar]
    rw [hclm, norm_smul]
    simp only [u, Units.val_mk0, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hr_pos n))]
    exact inv_mul_cancel₀ (hr_pos n).ne'
  obtain ⟨e, φ, hφ_mono, he_stab, he_norm, hlim⟩ :=
    exists_subseq_tendsto_mem_glStabilizer_of_isNonDegenerate hν hg_stab
  refine ⟨g, e, φ, hφ_mono, hg_mk, hg_norm, he_stab, he_norm, ?_⟩
  simpa [hg_norm] using hlim

end Stabilizer

/-! ### `[Nontrivial]` Positive and Negative Witnesses on `ℙ ℝ (Fin 2 → ℝ)` -/

section Witnesses

private lemma finTwo_vec_one_ne_zero (t : ℝ) : (![1, t] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

private lemma finTwo_vec_zero_one_ne_zero : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  norm_num at h1

/-- Positive witness: `ℙ ℝ (Fin 2 → ℝ)` admits a non-degenerate Borel probability measure
(pushforward of Lebesgue measure on `[0, 1]` along `t ↦ [1 : t]`). -/
theorem exists_isProbabilityMeasure_isNonDegenerate_real_finTwo :
    ∃ (m : MeasurableSpace (ℙ ℝ (Fin 2 → ℝ))),
      @BorelSpace (ℙ ℝ (Fin 2 → ℝ)) _ m ∧
      ∃ ν : @Measure (ℙ ℝ (Fin 2 → ℝ)) m,
        @IsProbabilityMeasure (ℙ ℝ (Fin 2 → ℝ)) m ν ∧
        @IsNonDegenerate ℝ (Fin 2 → ℝ) _ _ _ m ν := by
  let _ : MeasurableSpace (ℙ ℝ (Fin 2 → ℝ)) := borel (ℙ ℝ (Fin 2 → ℝ))
  have _ : BorelSpace (ℙ ℝ (Fin 2 → ℝ)) := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, ?_⟩
  let ι : ℝ → ℙ ℝ (Fin 2 → ℝ) := fun t ↦ mk ℝ ![1, t] (finTwo_vec_one_ne_zero t)
  have hι_cont : Continuous ι := by
    refine continuous_mk ?_ finTwo_vec_one_ne_zero
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀]
  have hmap_prob : IsProbabilityMeasure (Measure.map ι μ₀) :=
    (Measure.isProbabilityMeasure_map_iff hι_cont.measurable.aemeasurable).mpr hμ₀_prob
  refine ⟨Measure.map ι μ₀, hmap_prob, ?_⟩
  intro W hW
  have hW_closed : IsClosed (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ))) :=
    Submodule.isClosed_projectivization W
  rw [Measure.map_apply hι_cont.measurable hW_closed.measurableSet]
  have hsub : (ι ⁻¹' (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ)))).Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    have h1 : ![1, t₁] ∈ W :=
      (Submodule.mk_mem_projectivization_iff W (finTwo_vec_one_ne_zero t₁)).mp ht₁
    have h2 : ![1, t₂] ∈ W :=
      (Submodule.mk_mem_projectivization_iff W (finTwo_vec_one_ne_zero t₂)).mp ht₂
    have he₁ : (![0, 1] : Fin 2 → ℝ) ∈ W := by
      have hdiff : ((t₁ - t₂)⁻¹ : ℝ) • (![1, t₁] - ![1, t₂]) = ![0, 1] := by
        ext i
        fin_cases i <;> simp [sub_ne_zero.mpr hne]
      exact hdiff ▸ W.smul_mem _ (W.sub_mem h1 h2)
    have he₀ : (![1, 0] : Fin 2 → ℝ) ∈ W := by
      have hlin : ![1, t₁] - t₁ • ![0, 1] = ![1, 0] := by
        ext i
        fin_cases i <;> simp
      exact hlin ▸ W.sub_mem h1 (W.smul_mem t₁ he₁)
    apply hW
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hv]
    exact W.add_mem (W.smul_mem _ he₀) (W.smul_mem _ he₁)
  have hvol0 : volume (ι ⁻¹' (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ)))) = 0 := by
    rcases hsub.eq_empty_or_singleton with h | ⟨t, h⟩ <;> simp [h]
  have hμ₀_le : μ₀ (ι ⁻¹' (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ)))) ≤
      volume (ι ⁻¹' (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ)))) := by
    rw [Measure.restrict_apply₀']
    · exact measure_mono Set.inter_subset_left
    · exact nullMeasurableSet_Icc
  exact le_antisymm (hμ₀_le.trans_eq hvol0) bot_le

/-- Negative / sharpness witness: a Dirac measure `δ_{[1:0]}` on `ℙ ℝ (Fin 2 → ℝ)` fails
`IsNonDegenerate`, and `diag(n + 1, 1)` stabilizes `δ_{[1:0]}` while its unit-norm normalization
converges to the non-invertible rank-1 projection `diag(1, 0)`. -/
theorem exists_dirac_stabilizer_tendsto_nonUnit_real_finTwo :
    ∃ (m : MeasurableSpace (ℙ ℝ (Fin 2 → ℝ))) (hb : @BorelSpace (ℙ ℝ (Fin 2 → ℝ)) _ m)
      (ν : @Measure (ℙ ℝ (Fin 2 → ℝ)) m)
      (g : ℕ → LinearMap.GeneralLinearGroup ℝ (Fin 2 → ℝ))
      (c : ℕ → ℝ) (B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)),
      @IsProbabilityMeasure (ℙ ℝ (Fin 2 → ℝ)) m ν ∧
      ¬ @IsNonDegenerate ℝ (Fin 2 → ℝ) _ _ _ m ν ∧
      (∀ n, g n ∈ @glStabilizer ℝ (Fin 2 → ℝ) _ _ _ _ m hb ν) ∧
      (∀ n, c n ≠ 0) ∧ B ≠ 0 ∧
      Tendsto (fun n ↦ c n • (g n : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap)
        atTop (𝓝 B) ∧
      ¬ IsUnit B.toLinearMap := by
  let _ : MeasurableSpace (ℙ ℝ (Fin 2 → ℝ)) := borel (ℙ ℝ (Fin 2 → ℝ))
  have _ : BorelSpace (ℙ ℝ (Fin 2 → ℝ)) := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, ?_⟩
  let p₀ : ℙ ℝ (Fin 2 → ℝ) := mk ℝ ![1, 0] (finTwo_vec_one_ne_zero 0)
  let ν : Measure (ℙ ℝ (Fin 2 → ℝ)) := Measure.dirac p₀
  let gFun : ℕ → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := fun n ↦
    { toFun := fun v ↦ ![(n + 1 : ℝ) * v 0, v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring
      invFun := fun v ↦ ![(n + 1 : ℝ)⁻¹ * v 0, v 1]
      left_inv := fun v ↦ by
        have hn : (n + 1 : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i <;> simp [hn]
      right_inv := fun v ↦ by
        have hn : (n + 1 : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i <;> simp [hn] }
  let g : ℕ → LinearMap.GeneralLinearGroup ℝ (Fin 2 → ℝ) :=
    fun n ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv (gFun n)
  let c : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let B₀ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  let B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := B₀.toContinuousLinearMap
  refine ⟨ν, g, c, B, Measure.dirac.isProbabilityMeasure, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnd
    let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![(1 : ℝ), 0]}
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have hmem : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ W := htop ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      have h1 := congrFun hr 1
      simp at h1
    have hp₀W : p₀ ∈ (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ))) :=
      (Submodule.mk_mem_projectivization_iff W (finTwo_vec_one_ne_zero 0)).mpr
        (Submodule.mem_span_singleton_self _)
    have h0 := hnd W hW_ne
    rw [Measure.dirac_apply' _ (Submodule.isClosed_projectivization W).measurableSet,
      Set.indicator_of_mem hp₀W] at h0
    simp at h0
  · intro n
    rw [mem_glStabilizer_iff,
      Measure.map_dirac' (continuous_generalLinearGroup_smul (g n)).measurable]
    congr 1
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [show p₀ = mk ℝ ![1, 0] (finTwo_vec_one_ne_zero 0) from rfl, smul_mk]
    refine (mk_eq_mk_iff' ℝ _ _ _ (finTwo_vec_one_ne_zero 0)).mpr ⟨(n + 1 : ℝ), ?_⟩
    ext i
    fin_cases i <;> simp [g, gFun]
  · intro n
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    exact inv_ne_zero hn
  · intro hB0
    have h1 : B ![1, 0] = 0 := by rw [hB0]; rfl
    have h0 := congrFun h1 0
    simp [B, B₀] at h0
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖c n • (g n : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap - B‖ ≤
        (n + 1 : ℝ)⁻¹ := fun n ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hdiff : (c n • (g n : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap - B) v =
          ![0, (n + 1 : ℝ)⁻¹ * v 1] := by
        ext i
        fin_cases i
        · simp [c, g, gFun, B, B₀, hn]
        · simp [c, g, gFun, B, B₀]
      rw [hdiff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, norm_zero]
        positivity
      · simpa [norm_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n + 1)] using
          mul_le_mul_of_nonneg_left (norm_le_pi_norm v 1) (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · rw [LinearMap.isUnit_iff_ker_eq_bot]
    intro hbot
    have hmem : (![(0 : ℝ), 1] : Fin 2 → ℝ) ∈ LinearMap.ker B.toLinearMap := by
      ext i
      fin_cases i <;> simp [B, B₀]
    rw [hbot, Submodule.mem_bot] at hmem
    exact finTwo_vec_zero_one_ne_zero hmem

end Witnesses

end Projectivization
