module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import PaperLib.Optimization.VariationalAnalysis.StrictProtoDiff

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Painlevé–Kuratowski Distance Laws, Strict Differentiability, and Multifunction Closures

Foundational variational-analysis machinery underlying $\Psi$-semismoothness:

1. **Extended-real distance & sequential Painlevé–Kuratowski laws**: `Metric.infEDist`
   `liminf`/`limsup` characterizations (`mem_pkLimsup_iff_liminf_infEDist_eq_zero`,
   `mem_pkLiminf_iff_limsup_infEDist_eq_zero`) and general countably-generated sequential
   characterizations (`mem_pkLimsup_iff_exists_seq`, `mem_pkLiminf_iff_forall_seq`) for
   `VariationalAnalysis.pkLimsup` and `VariationalAnalysis.pkLiminf`.
2. **Strict differentiability via Bouligand Jacobians**: `bouligandJacobian_eq_pkLimsup`,
   `hasStrictFDerivAt_iff_bouligandJacobian_eq_singleton`,
   `hasStrictFDerivAt_iff_tendsto_fderiv_diffSet`,
   `strictDiff_iff_singleton_bouligandJacobian_at`, `strictDiff_iff_tendsto_fderiv_diffSet_at`,
   `strictDiff_iff_singleton_bouligandJacobian`, and `strictDiff_iff_tendsto_fderiv_diffSet`.
3. **Multifunction closures, local boundedness, and upper semicontinuity**: `mapClosure`,
   `mapClosure_eq_pkLimsup`, `subset_mapClosure`, `mapClosure_mono`, `mapClosure_mapClosure`,
   `isClosed_mapClosure`, `mem_mapClosure_iff_exists_seq`, `IsLocallyBoundedMapAt`,
   `localBoundModulus`, `isLocallyBoundedMapAt_iff_localBoundModulus_ne_top`,
   `limsup_localBoundModulus_le`, `isLocallyBoundedMapAt_mapClosure`, `mapConvClosure`,
   `mapClosure_subset_mapConvClosure`, `subset_mapConvClosure`, `convex_mapConvClosure`,
   `effectiveDomain_mapConvClosure_eq`, `isLocallyBoundedMapAt_mapConvClosure`,
   `isCompact_mapClosure`, `isCompact_mapConvClosure`, `usc_mapClosure`, and `usc_mapConvClosure`.

## Main declarations
- `VariationalAnalysis.mem_pkLimsup_iff_liminf_infEDist_eq_zero`,
  `VariationalAnalysis.mem_pkLiminf_iff_limsup_infEDist_eq_zero`,
  `VariationalAnalysis.mem_pkLimsup_iff_exists_seq`,
  `VariationalAnalysis.mem_pkLiminf_iff_forall_seq`.
- `VariationalAnalysis.bouligandJacobian_eq_pkLimsup`,
  `VariationalAnalysis.hasStrictFDerivAt_iff_bouligandJacobian_eq_singleton`,
  `VariationalAnalysis.hasStrictFDerivAt_iff_tendsto_fderiv_diffSet`,
  `VariationalAnalysis.strictDiff_iff_singleton_bouligandJacobian_at`,
  `VariationalAnalysis.strictDiff_iff_tendsto_fderiv_diffSet_at`,
  `VariationalAnalysis.strictDiff_iff_singleton_bouligandJacobian`,
  `VariationalAnalysis.strictDiff_iff_tendsto_fderiv_diffSet`.
- `VariationalAnalysis.mapClosure`, `VariationalAnalysis.IsLocallyBoundedMapAt`,
  `VariationalAnalysis.localBoundModulus`, `VariationalAnalysis.mapConvClosure`,
  `VariationalAnalysis.isCompact_mapClosure`, `VariationalAnalysis.isCompact_mapConvClosure`,
  `VariationalAnalysis.usc_mapClosure`, `VariationalAnalysis.usc_mapConvClosure`.
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap
open scoped Topology ENNReal NNReal Pointwise

namespace VariationalAnalysis

section PainleveKuratowskiMetric

private lemma infEDist_lt_of_nhds {X : Type*} [PseudoEMetricSpace X] {x : X} {U : Set X}
    (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ {S : Set X}, Metric.infEDist x S < r → (S ∩ U).Nonempty := by
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun {S} hlt ↦ ?_⟩
  obtain ⟨y, hyS, hyr⟩ := Metric.infEDist_lt_iff.1 hlt
  exact ⟨y, hyS, hball (Metric.mem_eball.2 (edist_comm x y ▸ hyr))⟩

private lemma infEDist_lt_of_eball {α X : Type*} [PseudoEMetricSpace X]
    {C : α → Set X} {t : α} {x : X} {r : ℝ≥0∞}
    (h : (C t ∩ Metric.eball x r).Nonempty) : Metric.infEDist x (C t) < r := by
  obtain ⟨y, hyC, hyB⟩ := h
  exact (Metric.infEDist_le_edist_of_mem hyC).trans_lt (edist_comm y x ▸ Metric.mem_eball.1 hyB)

/-- Extended-real distance `liminf` characterization of `pkLimsup` in pseudo-emetric spaces. -/
theorem mem_pkLimsup_iff_liminf_infEDist_eq_zero {α X : Type*} [PseudoEMetricSpace X]
    (S : α → Set X) (ℱ : Filter α) (x : X) :
    x ∈ pkLimsup S ℱ ↔ Filter.liminf (fun t ↦ Metric.infEDist x (S t)) ℱ = 0 := by
  rw [Filter.liminf_eq]
  refine ⟨fun hx ↦ le_antisymm (sSup_le fun a ha ↦ ?_) zero_le, fun h U hU ↦ ?_⟩
  · by_contra ha0
    obtain ⟨t, hat, htr⟩ := ((ha : ∀ᶠ t in ℱ, a ≤ Metric.infEDist x (S t)).and_frequently
      ((hx (Metric.eball x a) (Metric.eball_mem_nhds x (pos_of_gt (not_le.1 ha0)))).mono
        fun _ h ↦ infEDist_lt_of_eball (by simpa [inter_comm] using h))).exists
    exact htr.not_ge hat
  · obtain ⟨r, hr, hsub⟩ := infEDist_lt_of_nhds hU
    have hfreq : ∃ᶠ t in ℱ, Metric.infEDist x (S t) < r := by
      by_contra hnot
      have ha : ∀ᶠ t in ℱ, r ≤ Metric.infEDist x (S t) := by
        simpa only [not_frequently, not_lt] using hnot
      exact hr.not_ge ((le_sSup (s := {a : ℝ≥0∞ | ∀ᶠ t in ℱ, a ≤ Metric.infEDist x (S t)})
        ha).trans_eq h)
    exact hfreq.mono fun _ h ↦ by simpa [inter_comm] using hsub h

/-- Extended-real distance `limsup` characterization of `pkLiminf` in pseudo-emetric spaces. -/
theorem mem_pkLiminf_iff_limsup_infEDist_eq_zero {α X : Type*} [PseudoEMetricSpace X]
    (S : α → Set X) (ℱ : Filter α) (x : X) :
    x ∈ pkLiminf S ℱ ↔ Filter.limsup (fun t ↦ Metric.infEDist x (S t)) ℱ = 0 := by
  rw [Filter.limsup_eq]
  refine ⟨fun hx ↦ le_antisymm ?_ zero_le, fun h U hU ↦ ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    exact sInf_le ((hx (Metric.eball x ε) (Metric.eball_mem_nhds x (ENNReal.coe_pos.2 hε))).mono
      fun _ h ↦ (infEDist_lt_of_eball (by simpa [inter_comm] using h)).le)
  · obtain ⟨r, hr, hsub⟩ := infEDist_lt_of_nhds hU
    obtain ⟨b, hb, hbr⟩ := sInf_lt_iff.1 (h.symm ▸ hr : sInf _ < r)
    exact hb.mono fun _ ht ↦ by simpa [inter_comm] using hsub (ht.trans_lt hbr)

/-- Sequential characterization of `pkLimsup S ℱ` along a countably generated filter. -/
theorem mem_pkLimsup_iff_exists_seq {α X : Type*} [TopologicalSpace X]
    (ℱ : Filter α) [ℱ.IsCountablyGenerated] [FirstCountableTopology X]
    (S : α → Set X) (x : X) :
    x ∈ pkLimsup S ℱ ↔
      ∃ (u : ℕ → α) (y : ℕ → X), Tendsto u atTop ℱ ∧ (∀ k, y k ∈ S (u k)) ∧
        Tendsto y atTop (𝓝 x) := by
  constructor
  · intro hx
    obtain ⟨U, hU_b, hU_a⟩ := (𝓝 x).exists_antitone_basis
    obtain ⟨A, hA_b, hA_a⟩ := ℱ.exists_antitone_basis
    have hex : ∀ k : ℕ, ∃ t ∈ A k, (U k ∩ S t).Nonempty := fun k ↦
      ((hx (U k) (hU_b.mem_iff.2 ⟨k, trivial, Subset.rfl⟩)).and_eventually
        (hA_b.mem_iff.2 ⟨k, trivial, Subset.rfl⟩)).exists.elim fun t ⟨h1, h2⟩ ↦ ⟨t, h2, h1⟩
    choose t htA htC using hex; choose y hyU hyS using htC
    exact ⟨t, y, hA_b.tendsto_right_iff.2 fun k _ ↦ eventually_atTop.2
        ⟨k, fun m hm ↦ hA_a hm (htA m)⟩, hyS,
      hU_b.tendsto_right_iff.2 fun k _ ↦ eventually_atTop.2 ⟨k, fun m hm ↦ hU_a hm (hyU m)⟩⟩
  · rintro ⟨u, y, hu, hyS, hyx⟩ U hU; rw [frequently_iff]; intro B hB
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hu.eventually hB)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (hyx.eventually hU)
    exact ⟨u (max K₁ K₂), hK₁ _ (le_max_left _ _), ⟨y (max K₁ K₂), hK₂ _ (le_max_right _ _),
      hyS _⟩⟩

/-- Sequential characterization of `pkLiminf S ℱ` along a countably generated filter. -/
theorem mem_pkLiminf_iff_forall_seq {α X : Type*} [TopologicalSpace X]
    (ℱ : Filter α) [ℱ.IsCountablyGenerated] [FirstCountableTopology X]
    (S : α → Set X) (x : X) :
    x ∈ pkLiminf S ℱ ↔
      ∀ u : ℕ → α, Tendsto u atTop ℱ →
        ∃ y : ℕ → X, (∀ᶠ k in atTop, y k ∈ S (u k)) ∧ Tendsto y atTop (𝓝 x) := by
  classical
  constructor
  · intro hx t ht
    obtain ⟨U, hU_b, hU_a⟩ := (𝓝 x).exists_antitone_basis
    choose N₀ hN₀ using fun m : ℕ ↦
      eventually_atTop.1 (ht.eventually (hx (U m) (hU_b.mem_iff.2 ⟨m, trivial, Subset.rfl⟩)))
    let N : ℕ → ℕ := Nat.rec (N₀ 0) fun m prev ↦ max (prev + 1) (N₀ (m + 1))
    have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
      (Nat.lt_succ_self (N m)).trans_le (le_max_left _ _)
    have hN_spec : ∀ m k, N m ≤ k → (U m ∩ S (t k)).Nonempty := fun m k hk ↦ by
      cases m with
      | zero => exact hN₀ 0 k hk
      | succ m => exact hN₀ (m + 1) k ((le_max_right _ _).trans hk)
    let mOf (k : ℕ) : ℕ := sSup {m : ℕ | N m ≤ k}
    have hm_bdd (k : ℕ) : BddAbove {m : ℕ | N m ≤ k} :=
      ⟨k, fun m hm ↦ (hN_strict.id_le m).trans hm⟩
    have hm_spec : ∀ k ≥ N 0, N (mOf k) ≤ k := fun k hk ↦ Nat.sSup_mem ⟨0, hk⟩ (hm_bdd k)
    let y : ℕ → X := fun k ↦ by
      classical
      exact if hk : N 0 ≤ k then Classical.choose (hN_spec (mOf k) k (hm_spec k hk)) else x
    refine ⟨y, eventually_atTop.2 ⟨N 0, fun k hk ↦ ?_⟩,
      hU_b.tendsto_right_iff.2 fun M _ ↦ eventually_atTop.2 ⟨N M, fun k hk ↦ ?_⟩⟩
    · simp only [y, dite_eq_left hk]
      exact (Classical.choose_spec (hN_spec (mOf k) k (hm_spec k hk))).2
    · have hk0 : N 0 ≤ k := (hN_strict.monotone (Nat.zero_le M)).trans hk
      simp only [y, dite_eq_left hk0]
      exact hU_a (le_csSup (hm_bdd k) hk)
        (Classical.choose_spec (hN_spec (mOf k) k (hm_spec k hk0))).1
  · intro hseq; by_contra hnot
    simp only [mem_pkLiminf_iff, not_forall, Filter.not_eventually] at hnot
    obtain ⟨U, hU, hfreq⟩ := hnot
    let l' : Filter α := ℱ ⊓ 𝓟 {t | ¬ (U ∩ S t).Nonempty}
    have hl'_ne : l'.NeBot := Filter.frequently_iff_neBot.1 hfreq
    obtain ⟨t, ht⟩ := exists_seq_tendsto l'
    obtain ⟨y, hyC, hyx⟩ := hseq t (ht.mono_right inf_le_left)
    obtain ⟨k, hkn, hyCk, hyUk⟩ :=
      ((tendsto_principal.1 (ht.mono_right inf_le_right)).and (hyC.and (hyx.eventually hU))).exists
    exact hkn ⟨y k, hyUk, hyCk⟩

end PainleveKuratowskiMetric

section StrictDiffBouligand

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] in
private lemma exists_lipschitzOnWith_of_locallyLipschitzOn {Ω : Set E} (hΩ : IsOpen Ω) {F : E → F'}
    (hF : LocallyLipschitzOn Ω F) {x : E} (hx : x ∈ Ω) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U := by
  obtain ⟨K, t, ht, hlip⟩ := hF hx; exact ⟨K, t, hΩ.nhdsWithin_eq hx ▸ ht, hlip⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F'] in
private lemma tendsto_fderiv_diffSet_of_hasStrictFDerivAt {F : E → F'} {A : E →L[ℝ] F'} {x : E}
    (hF : HasStrictFDerivAt F A x) :
    Tendsto (fderiv ℝ F) (𝓝[{z | DifferentiableAt ℝ F z}] x) (𝓝 A) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hF.isLittleO.bound (half_pos hε))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz hzd
  rw [dist_eq_norm]
  refine ((hzd.hasFDerivAt.sub A.hasFDerivAt).le_of_lip' (half_pos hε).le ?_).trans_lt
    (half_lt_self hε)
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  have hmx : (y, z) ∈ Metric.ball (x, x) r := Metric.mem_ball.2 <|
    Prod.dist_eq.trans_lt (max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz))
  simpa [show (F y - A y) - (F z - A z) = F y - F z - A (y - z) by rw [map_sub]; abel]
    using hball hmx

private lemma exists_ball_clarkeJacobian_sub_le {F : E → F'} {K : ℝ≥0} {U : Set E} {x : E}
    {L : E →L[ℝ] F'} (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hCJ : clarkeJacobian F x = {L}) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), Metric.ball x r ⊆ interior U ∧
      ∀ q ∈ Metric.ball x r, ∀ M ∈ clarkeJacobian F q, ‖M - L‖ ≤ ε := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
  by_contra hno; push Not at hno
  choose q hq_ball M hM_cj hM_gt using fun n : ℕ ↦
    hno (min (r₀ / 2) ((n : ℝ) + 1)⁻¹) (lt_min (half_pos hr₀) (by positivity))
      ((Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le))).trans hr₀_sub)
  have hq_lim : Tendsto q atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (Metric.mem_ball.1 (hq_ball n)).le.trans (min_le_right _ _))
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hM_bound : ∀ n, M n ∈ Metric.closedBall (0 : E →L[ℝ] F') (K : ℝ) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_mem_clarkeJacobian (Filter.mem_of_superset (isOpen_interior.mem_nhds
      (hr₀_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr₀.le))
        (hq_ball n)))) interior_subset) hF (hM_cj n)
  obtain ⟨M₀, -, φ, hφ, hM_lim⟩ :=
    (isCompact_closedBall (0 : E →L[ℝ] F') (K : ℝ)).isSeqCompact hM_bound
  have hM₀_mem : M₀ ∈ clarkeJacobian F x := mem_clarkeJacobian_of_tendsto hU hF
    (hq_lim.comp hφ.tendsto_atTop) (fun k ↦ hM_cj (φ k)) hM_lim
  rw [hCJ, mem_singleton_iff] at hM₀_mem; subst hM₀_mem
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hM_lim).eventually
    (Iio_mem_nhds hε)).exists
  exact (hM_gt (φ k)).not_ge hk.le

private lemma hasStrictFDerivAt_of_bouligandJacobian_eq_singleton {F : E → F'} {A : E →L[ℝ] F'}
    {x : E} (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U)
    (hbou : bouligandJacobian F x = {A}) : HasStrictFDerivAt F A x := by
  obtain ⟨K, U, hU, hlip⟩ := hF
  have hcj : clarkeJacobian F x = {A} := by rw [clarkeJacobian_def, hbou, convexHull_singleton]
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨r, hr, hr_sub, hM_bound⟩ := exists_ball_clarkeJacobian_sub_le hU hlip hcj hε
  have hball_U : Metric.ball x r ⊆ U := hr_sub.trans interior_subset
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x hr) (Metric.ball_mem_nhds x hr)]
    with p ⟨hp1, hp2⟩
  set y := p.1; set z := p.2; set w := F y - F z - A (y - z)
  change ‖w‖ ≤ ε * ‖y - z‖
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact mul_nonneg hε.le (norm_nonneg _)
  have hzy : z ≠ y := fun hzy ↦ hw (by simp [w, hzy])
  obtain ⟨ξ, hξnorm, hξw⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.2 hw)
  have hg_loc : ∀ q ∈ segment ℝ z y, IsLocallyLipschitzAt (ξ ∘ F) q := fun q hq ↦
    ⟨((‖ξ‖₊ * K : ℝ≥0) : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Metric.ball x r, Metric.isOpen_ball.mem_nhds ((convex_ball x r).segment_subset hp2 hp1 hq),
        ξ.lipschitzWith.lipschitzOnWith.comp (hlip.mono hball_U) (mapsTo_univ F _)⟩⟩
  obtain ⟨u, hu_open, ζ, hζ, hmv⟩ := exists_mem_openSegment_clarkeSubdiff_eq hzy hg_loc
  have hu_b : u ∈ Metric.ball x r :=
    (convex_ball x r).segment_subset hp2 hp1 (openSegment_subset_segment ℝ z y hu_open)
  rw [clarkeSubdiff_comp_eq_of_hasStrictFDerivAt (Metric.isOpen_ball.mem_nhds hu_b)
    (hlip.mono hball_U) (ξ.hasStrictFDerivAt (x := F u))] at hζ
  obtain ⟨M, hM, rfl⟩ := hζ
  have hw_eq : ‖w‖ = ξ ((M - A) (y - z)) := by
    have h1 : ‖w‖ = (ξ ∘ F) y - (ξ ∘ F) z - ξ (A (y - z)) := by
      rw [show ‖w‖ = ξ w from by simpa using hξw.symm]; dsimp [w]; simp only [map_sub]
    rw [h1, hmv]; simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]; abel
  rw [hw_eq]
  calc ξ ((M - A) (y - z)) ≤ ‖ξ ((M - A) (y - z))‖ := Real.le_norm_self _
    _ ≤ ‖ξ‖ * ‖(M - A) (y - z)‖ := ξ.le_opNorm _
    _ = ‖(M - A) (y - z)‖ := by rw [hξnorm, one_mul]
    _ ≤ ‖M - A‖ * ‖y - z‖ := (M - A).le_opNorm _
    _ ≤ ε * ‖y - z‖ := mul_le_mul_of_nonneg_right (hM_bound u hu_b M hM) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F'] in
/-- Painlevé–Kuratowski representation of `bouligandJacobian`. -/
theorem bouligandJacobian_eq_pkLimsup [FirstCountableTopology E]
    (F : E → F') (x : E) :
    bouligandJacobian F x =
      pkLimsup (fun z ↦ {fderiv ℝ F z}) (𝓝[{z | DifferentiableAt ℝ F z}] x) := by
  ext M; rw [mem_bouligandJacobian_iff, mem_pkLimsup_nhdsWithin_iff_exists_seq]
  exact ⟨fun ⟨u, hux, hud, huf⟩ ↦ ⟨u, fun k ↦ fderiv ℝ F (u k), hud, hux, fun _ ↦ rfl, huf⟩,
    fun ⟨u, y, hud, hux, hyf, hyM⟩ ↦ ⟨u, hux, hud, hyM.congr fun k ↦ mem_singleton_iff.1 (hyf k)⟩⟩

/-- Pointwise equivalence between `HasStrictFDerivAt F A x` and `bouligandJacobian F x = {A}`
under local Lipschitz continuity. -/
theorem hasStrictFDerivAt_iff_bouligandJacobian_eq_singleton {F : E → F'} {A : E →L[ℝ] F'}
    {x : E} (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U) :
    HasStrictFDerivAt F A x ↔ bouligandJacobian F x = {A} :=
  ⟨fun h ↦ h.bouligandJacobian_eq_singleton, hasStrictFDerivAt_of_bouligandJacobian_eq_singleton hF⟩

/-- Pointwise equivalence between `HasStrictFDerivAt F A x` and continuity of `fderiv ℝ F` along
`{z | DifferentiableAt ℝ F z}` under local Lipschitz continuity. -/
theorem hasStrictFDerivAt_iff_tendsto_fderiv_diffSet {F : E → F'} {A : E →L[ℝ] F'} {x : E}
    (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U) :
    HasStrictFDerivAt F A x ↔ Tendsto (fderiv ℝ F) (𝓝[{z | DifferentiableAt ℝ F z}] x) (𝓝 A) := by
  refine ⟨tendsto_fderiv_diffSet_of_hasStrictFDerivAt, fun ht ↦ ?_⟩
  refine hasStrictFDerivAt_of_bouligandJacobian_eq_singleton hF ?_
  obtain ⟨_, U, hU, hlip⟩ := hF
  obtain ⟨B, hB⟩ := nonempty_bouligandJacobian hU hlip
  have hsub : ∀ M ∈ bouligandJacobian F x, M = A := fun M ⟨u, hux, hud, huf⟩ ↦
    tendsto_nhds_unique huf (ht.comp (tendsto_nhdsWithin_iff.2 ⟨hux, .of_forall hud⟩))
  ext M; simp only [mem_singleton_iff]
  exact ⟨hsub M, fun hM ↦ hM ▸ (hsub B hB ▸ hB)⟩

/-- Strict differentiability at `x` under local Lipschitz continuity holds iff
`bouligandJacobian F x` is a singleton. -/
theorem strictDiff_iff_singleton_bouligandJacobian_at {F : E → F'} {x : E}
    (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U) :
    (∃ A : E →L[ℝ] F', HasStrictFDerivAt F A x) ↔
      ∃ A : E →L[ℝ] F', bouligandJacobian F x = {A} :=
  exists_congr fun _ ↦ hasStrictFDerivAt_iff_bouligandJacobian_eq_singleton hF

/-- Strict differentiability at `x` under local Lipschitz continuity holds iff `fderiv ℝ F` admits
a limit along `{z | DifferentiableAt ℝ F z}`. -/
theorem strictDiff_iff_tendsto_fderiv_diffSet_at {F : E → F'} {x : E}
    (hF : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K F U) :
    (∃ A : E →L[ℝ] F', HasStrictFDerivAt F A x) ↔
      ∃ A : E →L[ℝ] F', Tendsto (fderiv ℝ F) (𝓝[{z | DifferentiableAt ℝ F z}] x) (𝓝 A) :=
  exists_congr fun _ ↦ hasStrictFDerivAt_iff_tendsto_fderiv_diffSet hF

/-- For open `Ω : Set E` and `F : E → F'` locally Lipschitz on `Ω`, `F` is strictly Fréchet
differentiable at `x ∈ Ω` iff `bouligandJacobian F x` is a singleton. -/
theorem strictDiff_iff_singleton_bouligandJacobian {Ω : Set E} (hΩ : IsOpen Ω) {F : E → F'}
    (hF : LocallyLipschitzOn Ω F) {x : E} (hx : x ∈ Ω) :
    (∃ A : E →L[ℝ] F', HasStrictFDerivAt F A x) ↔
      ∃ A : E →L[ℝ] F', bouligandJacobian F x = {A} :=
  strictDiff_iff_singleton_bouligandJacobian_at
    (exists_lipschitzOnWith_of_locallyLipschitzOn hΩ hF hx)

/-- For open `Ω : Set E` and `F : E → F'` locally Lipschitz on `Ω`, `F` is strictly Fréchet
differentiable at `x ∈ Ω` iff `fderiv ℝ F` converges along
`𝓝[{z | DifferentiableAt ℝ F z}] x`. -/
theorem strictDiff_iff_tendsto_fderiv_diffSet {Ω : Set E} (hΩ : IsOpen Ω) {F : E → F'}
    (hF : LocallyLipschitzOn Ω F) {x : E} (hx : x ∈ Ω) :
    (∃ A : E →L[ℝ] F', HasStrictFDerivAt F A x) ↔
      ∃ A : E →L[ℝ] F', Tendsto (fderiv ℝ F) (𝓝[{z | DifferentiableAt ℝ F z}] x) (𝓝 A) :=
  strictDiff_iff_tendsto_fderiv_diffSet_at
    (exists_lipschitzOnWith_of_locallyLipschitzOn hΩ hF hx)

end StrictDiffBouligand

section MultifunctionClosures

section MapClosure
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Topological graph closure of a multifunction `Ψ : X → Set Y` evaluated at `x : X`. -/
def mapClosure (Ψ : X → Set Y) (x : X) : Set Y :=
  {y | (x, y) ∈ closure {p : X × Y | p.2 ∈ Ψ p.1}}

/-- Definitional unfolding of `mapClosure`. -/
theorem mapClosure_def (Ψ : X → Set Y) (x : X) :
    mapClosure Ψ x = {y | (x, y) ∈ closure {p : X × Y | p.2 ∈ Ψ p.1}} := rfl

/-- Membership characterization of `mapClosure`. -/
@[simp, grind =] theorem mem_mapClosure_iff {Ψ : X → Set Y} {x : X} {y : Y} :
    y ∈ mapClosure Ψ x ↔ (x, y) ∈ closure {p : X × Y | p.2 ∈ Ψ p.1} := Iff.rfl

/-- `mapClosure Ψ x = pkLimsup Ψ (𝓝 x)`. -/
theorem mapClosure_eq_pkLimsup (Ψ : X → Set Y) (x : X) :
    mapClosure Ψ x = pkLimsup Ψ (𝓝 x) := by
  ext y; rw [mem_mapClosure_iff, mem_closure_iff_nhds, mem_pkLimsup_iff]
  constructor
  · intro h V hV; rw [frequently_iff]; intro U hU
    obtain ⟨⟨u, v⟩, huv_mem, huv_graph⟩ := h (U ×ˢ V) (prod_mem_nhds hU hV)
    exact ⟨u, huv_mem.1, ⟨v, huv_mem.2, huv_graph⟩⟩
  · intro h W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨u, ⟨v, hvV, hvΨ⟩, huU⟩ := ((h V hV).and_eventually hU).exists
    exact ⟨(u, v), hUV ⟨huU, hvV⟩, hvΨ⟩

/-- `Ψ x ⊆ mapClosure Ψ x`. -/
theorem subset_mapClosure (Ψ : X → Set Y) (x : X) : Ψ x ⊆ mapClosure Ψ x :=
  fun _ hy ↦ subset_closure hy

/-- Monotonicity of `mapClosure`. -/
theorem mapClosure_mono {Ψ₁ Ψ₂ : X → Set Y} (h : ∀ x, Ψ₁ x ⊆ Ψ₂ x) (x : X) :
    mapClosure Ψ₁ x ⊆ mapClosure Ψ₂ x :=
  fun _ hy ↦ closure_mono (fun p hp ↦ h p.1 hp) hy

/-- Idempotence of `mapClosure`: `mapClosure (mapClosure Ψ) x = mapClosure Ψ x`. -/
theorem mapClosure_mapClosure (Ψ : X → Set Y) (x : X) :
    mapClosure (mapClosure Ψ) x = mapClosure Ψ x := by
  have hgraph : {p : X × Y | p.2 ∈ mapClosure Ψ p.1} = closure {p : X × Y | p.2 ∈ Ψ p.1} := rfl
  ext y; rw [mem_mapClosure_iff, hgraph, closure_closure]; rfl

/-- Every fiber `mapClosure Ψ x` is closed in `Y`. -/
theorem isClosed_mapClosure (Ψ : X → Set Y) (x : X) : IsClosed (mapClosure Ψ x) := by
  rw [mapClosure_eq_pkLimsup]; exact isClosed_pkLimsup Ψ (𝓝 x)

/-- Sequential characterization of `mapClosure` on first-countable spaces. -/
theorem mem_mapClosure_iff_exists_seq [FirstCountableTopology X] [FirstCountableTopology Y]
    {Ψ : X → Set Y} {x : X} {y : Y} :
    y ∈ mapClosure Ψ x ↔
      ∃ (u : ℕ → X) (v : ℕ → Y), Tendsto u atTop (𝓝 x) ∧ (∀ k, v k ∈ Ψ (u k)) ∧
        Tendsto v atTop (𝓝 y) := by
  rw [mapClosure_eq_pkLimsup]; exact mem_pkLimsup_iff_exists_seq (𝓝 x) Ψ y

end MapClosure

section LocallyBounded
variable {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]

/-- Pointwise local boundedness of `Ψ : E → Set F` at `x : E`. -/
def IsLocallyBoundedMapAt (Ψ : E → Set F) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ u ∈ U, ∀ y ∈ Ψ u, ‖y‖ ≤ M

/-- Definitional unfolding of `IsLocallyBoundedMapAt`. -/
theorem isLocallyBoundedMapAt_def (Ψ : E → Set F) (x : E) :
    IsLocallyBoundedMapAt Ψ x ↔ ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ u ∈ U, ∀ y ∈ Ψ u, ‖y‖ ≤ M := Iff.rfl

/-- Logical characterization of `IsLocallyBoundedMapAt`. -/
@[simp, grind =] theorem isLocallyBoundedMapAt_iff {Ψ : E → Set F} {x : E} :
    IsLocallyBoundedMapAt Ψ x ↔ ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ u ∈ U, ∀ y ∈ Ψ u, ‖y‖ ≤ M := Iff.rfl

/-- Extended-real local boundedness modulus of `Ψ : E → Set F` at `x : E`. -/
noncomputable def localBoundModulus (Ψ : E → Set F) (x : E) : ℝ≥0∞ :=
  sInf {M : ℝ≥0∞ | ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ y ∈ Ψ u, ‖y‖ₑ ≤ M}

/-- Definitional unfolding of `localBoundModulus`. -/
theorem localBoundModulus_def (Ψ : E → Set F) (x : E) :
    localBoundModulus Ψ x = sInf {M : ℝ≥0∞ | ∃ U ∈ 𝓝 x, ∀ u ∈ U, ∀ y ∈ Ψ u, ‖y‖ₑ ≤ M} := rfl

/-- `IsLocallyBoundedMapAt Ψ x ↔ localBoundModulus Ψ x ≠ ⊤`. -/
theorem isLocallyBoundedMapAt_iff_localBoundModulus_ne_top (Ψ : E → Set F) (x : E) :
    IsLocallyBoundedMapAt Ψ x ↔ localBoundModulus Ψ x ≠ ⊤ := by
  rw [isLocallyBoundedMapAt_iff, localBoundModulus_def, ← lt_top_iff_ne_top, sInf_lt_iff]
  constructor
  · rintro ⟨U, hU, M, hM⟩
    refine ⟨ENNReal.ofReal M, ⟨U, hU, fun u hu y hy ↦ ?_⟩, ENNReal.ofReal_lt_top⟩
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM u hu y hy)
  · rintro ⟨M, ⟨U, hU, hM⟩, hMtop⟩
    refine ⟨U, hU, M.toReal, fun u hu y hy ↦ ?_⟩
    have h1 := hM u hu y hy; rw [← ofReal_norm] at h1
    exact ENNReal.ofReal_le_iff_le_toReal hMtop.ne |>.1 h1

/-- Upper semicontinuity of `localBoundModulus Ψ`. -/
theorem limsup_localBoundModulus_le (Ψ : E → Set F) (x : E) :
    Filter.limsup (localBoundModulus Ψ) (𝓝 x) ≤ localBoundModulus Ψ x := by
  rw [localBoundModulus_def]
  refine le_sInf fun M ⟨U, hU, hM⟩ ↦ Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le (𝓝 x) (x := 0) fun _ ↦ zero_le) ?_
  filter_upwards [interior_mem_nhds.2 hU] with u hu
  exact sInf_le
    ⟨interior U, isOpen_interior.mem_nhds hu, fun v hv y hy ↦ hM v (interior_subset hv) y hy⟩

/-- Local boundedness is preserved under `mapClosure`. -/
theorem isLocallyBoundedMapAt_mapClosure {Ψ : E → Set F} {x : E}
    (hΨ : IsLocallyBoundedMapAt Ψ x) : IsLocallyBoundedMapAt (mapClosure Ψ) x := by
  obtain ⟨U, hU, M, hM⟩ := hΨ
  refine ⟨interior U, interior_mem_nhds.2 hU, M, fun u hu y hy ↦ ?_⟩
  have hclosed : IsClosed {p : E × F | ‖p.2‖ ≤ M} :=
    isClosed_le continuous_snd.norm continuous_const
  have hsub : {p : E × F | p.2 ∈ Ψ p.1} ∩ (interior U ×ˢ univ) ⊆ {p : E × F | ‖p.2‖ ≤ M} :=
    fun ⟨u', y'⟩ ⟨hy', hu', _⟩ ↦ hM u' (interior_subset hu') y' hy'
  exact hclosed.closure_subset_iff.2 hsub
    ((isOpen_interior.prod isOpen_univ).closure_inter ⟨hy, hu, trivial⟩)

end LocallyBounded

section MapConvClosure
variable {E F : Type*} [TopologicalSpace E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]

/-- Convex closure `conv(cl Ψ)(x) = convexHull ℝ (mapClosure Ψ x)`. -/
def mapConvClosure (Ψ : E → Set F) (x : E) : Set F :=
  convexHull ℝ (mapClosure Ψ x)

/-- Definitional unfolding of `mapConvClosure`. -/
theorem mapConvClosure_def (Ψ : E → Set F) (x : E) :
    mapConvClosure Ψ x = convexHull ℝ (mapClosure Ψ x) := rfl

/-- Membership characterization of `mapConvClosure`. -/
@[simp, grind =] theorem mem_mapConvClosure_iff {Ψ : E → Set F} {x : E} {y : F} :
    y ∈ mapConvClosure Ψ x ↔ y ∈ convexHull ℝ (mapClosure Ψ x) := Iff.rfl

/-- `mapClosure Ψ x ⊆ mapConvClosure Ψ x`. -/
theorem mapClosure_subset_mapConvClosure (Ψ : E → Set F) (x : E) :
    mapClosure Ψ x ⊆ mapConvClosure Ψ x := subset_convexHull ℝ _

/-- `Ψ x ⊆ mapConvClosure Ψ x`. -/
theorem subset_mapConvClosure (Ψ : E → Set F) (x : E) :
    Ψ x ⊆ mapConvClosure Ψ x :=
  (subset_mapClosure Ψ x).trans (mapClosure_subset_mapConvClosure Ψ x)

/-- Every fiber `mapConvClosure Ψ x` is convex. -/
theorem convex_mapConvClosure (Ψ : E → Set F) (x : E) :
    Convex ℝ (mapConvClosure Ψ x) := convex_convexHull ℝ _

/-- `SetValuedMap.dom (mapConvClosure Ψ) = SetValuedMap.dom (mapClosure Ψ)`. -/
theorem effectiveDomain_mapConvClosure_eq (Ψ : E → Set F) :
    SetValuedMap.dom (mapConvClosure Ψ) = SetValuedMap.dom (mapClosure Ψ) := by
  ext x; simp [SetValuedMap.mem_dom_iff, mapConvClosure_def, convexHull_nonempty_iff]

end MapConvClosure

section FiniteDimMultifunction
variable {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local boundedness is preserved under `mapConvClosure`. -/
theorem isLocallyBoundedMapAt_mapConvClosure {Ψ : E → Set F} {x : E}
    (hΨ : IsLocallyBoundedMapAt Ψ x) : IsLocallyBoundedMapAt (mapConvClosure Ψ) x := by
  obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedMapAt_mapClosure hΨ
  refine ⟨U, hU, max M 0, fun u hu y hy ↦ ?_⟩
  have hsub : mapClosure Ψ u ⊆ Metric.closedBall (0 : F) (max M 0) := fun z hz ↦
    Metric.mem_closedBall.2 <| (dist_zero_right z).trans_le ((hM u hu z hz).trans (le_max_left _ _))
  simpa [Metric.mem_closedBall, dist_zero_right] using
    convexHull_min hsub (convex_closedBall (0 : F) (max M 0)) hy

variable [FiniteDimensional ℝ F]

/-- In finite dimensions, local boundedness of `Ψ` at `x` implies compactness of
`mapClosure Ψ x`. -/
theorem isCompact_mapClosure {Ψ : E → Set F} {x : E} (hΨ : IsLocallyBoundedMapAt Ψ x) :
    IsCompact (mapClosure Ψ x) := by
  obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedMapAt_mapClosure hΨ
  exact (isCompact_closedBall (0 : F) M).of_isClosed_subset (isClosed_mapClosure Ψ x) fun y hy ↦
    Metric.mem_closedBall.2 <| (dist_zero_right y).trans_le (hM x (mem_of_mem_nhds hU) y hy)

/-- In finite dimensions, local boundedness of `Ψ` at `x` implies compactness of
`mapConvClosure Ψ x`. -/
theorem isCompact_mapConvClosure {Ψ : E → Set F} {x : E} (hΨ : IsLocallyBoundedMapAt Ψ x) :
    IsCompact (mapConvClosure Ψ x) :=
  (isCompact_mapClosure hΨ).convexHull

/-- Upper semicontinuity of `mapClosure` at `x` in finite dimensions. -/
theorem usc_mapClosure {Ψ : E → Set F} {x : E} (hΨ : IsLocallyBoundedMapAt Ψ x)
    {V : Set F} (hV : IsOpen V) (hsub : mapClosure Ψ x ⊆ V) :
    {u | mapClosure Ψ u ⊆ V} ∈ 𝓝 x := by
  obtain ⟨U₀, hU₀, M, hM⟩ := isLocallyBoundedMapAt_mapClosure hΨ
  obtain ⟨W₁, W₂, hW₁_open, _, hxW₁, hKW₂, hprod⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) ((isCompact_closedBall (0 : F) M).diff hV)
    (isClosed_closure (s := {p : E × F | p.2 ∈ Ψ p.1})).isOpen_compl
    fun p ⟨hx', _, hyV⟩ hy_cl ↦
      hyV (hsub (show p.2 ∈ mapClosure Ψ x by
        rw [mem_mapClosure_iff, ← mem_singleton_iff.1 hx']; exact hy_cl))
  refine Filter.mem_of_superset (Filter.inter_mem hU₀ (hW₁_open.mem_nhds (hxW₁ rfl))) ?_
  rintro u ⟨huU₀, huW₁⟩ y hy
  by_contra hyV
  exact hprod ⟨huW₁, hKW₂ ⟨Metric.mem_closedBall.2 <|
    (dist_zero_right y).trans_le (hM u huU₀ y hy), hyV⟩⟩ hy

/-- Upper semicontinuity of `mapConvClosure` at `x` in finite dimensions. -/
theorem usc_mapConvClosure {Ψ : E → Set F} {x : E} (hΨ : IsLocallyBoundedMapAt Ψ x)
    {V : Set F} (hV : IsOpen V) (hsub : mapConvClosure Ψ x ⊆ V) :
    {u | mapConvClosure Ψ u ⊆ V} ∈ 𝓝 x := by
  classical
  by_cases hne : (mapConvClosure Ψ x).Nonempty
  · have hex : ∀ z ∈ mapConvClosure Ψ x, ∃ r > (0 : ℝ), Metric.ball z (2 * r) ⊆ V := fun z hz ↦ by
      obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hV z (hsub hz)
      exact ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀ R two_ne_zero] using hball⟩
    choose rf hrf hballf using hex
    obtain ⟨t, ht_sub, ht_cov⟩ := (isCompact_mapConvClosure hΨ).elim_nhds_subcover
      (fun z ↦ if hz : z ∈ mapConvClosure Ψ x then Metric.ball z (rf z hz) else ∅)
      fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact Metric.ball_mem_nhds z (hrf z hz)
    have ht_ne : t.Nonempty := by
      obtain ⟨z, hz⟩ := hne; obtain ⟨w, hwt, _⟩ := mem_iUnion₂.1 (ht_cov hz); exact ⟨w, hwt⟩
    set δ : ℝ :=
      t.attach.inf' (Finset.attach_nonempty_iff.2 ht_ne) fun p ↦ rf p.1 (ht_sub p.1 p.2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun p _ ↦ hrf p.1 (ht_sub p.1 p.2)
    have hV'_sub : mapConvClosure Ψ x + Metric.ball (0 : F) δ ⊆ V := by
      rintro _ ⟨z, hz, b, hb, rfl⟩
      obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (ht_cov hz)
      have hw : w ∈ mapConvClosure Ψ x := ht_sub w hwt
      simp only [hw, ↓reduceDIte] at hzw
      have hδ_le : δ ≤ rf w hw :=
        Finset.inf'_le (f := fun p : t ↦ rf p.1 (ht_sub p.1 p.2)) (Finset.mem_attach t ⟨w, hwt⟩)
      rw [Metric.mem_ball, dist_zero_right] at hb
      refine hballf w hw (Metric.mem_ball.2 ?_)
      calc dist (z + b) w ≤ dist (z + b) z + dist z w := dist_triangle _ _ _
        _ = ‖b‖ + dist z w := by rw [dist_self_add_left]
        _ < δ + rf w hw := add_lt_add hb (Metric.mem_ball.1 hzw)
        _ ≤ 2 * rf w hw := by linarith
    filter_upwards [usc_mapClosure hΨ Metric.isOpen_ball.add_left fun z hz ↦
      ⟨z, mapClosure_subset_mapConvClosure Ψ x hz, 0, Metric.mem_ball_self hδ, add_zero z⟩]
      with u hu
    exact (convexHull_min hu ((convex_mapConvClosure Ψ x).add (convex_ball 0 δ))).trans hV'_sub
  · rw [not_nonempty_iff_eq_empty] at hne
    have hcl_empty : mapClosure Ψ x = ∅ :=
      eq_empty_of_subset_empty ((mapClosure_subset_mapConvClosure Ψ x).trans_eq hne)
    filter_upwards [usc_mapClosure hΨ isOpen_empty hcl_empty.subset] with u hu
    simp [mapConvClosure_def, eq_empty_of_subset_empty hu]

end FiniteDimMultifunction

end MultifunctionClosures

end VariationalAnalysis
