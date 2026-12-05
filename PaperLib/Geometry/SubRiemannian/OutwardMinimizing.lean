module

public import PaperLib.Geometry.SubRiemannian.HorizontalCompactness

import PaperLib.Geometry.SubRiemannian.HorizontalIsoperimetry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Outward Minimizing Sets, Upper Density Estimates, and Half-Space Contraction in `ℍ¹`

Outward minimizing sets, upper perimeter density bounds on Carnot--Carathéodory balls, general
sub-Riemannian horizontal calibration lower and saturation bounds, and perimeter contraction under
intersection with arbitrary Euclidean half-spaces in the first Heisenberg group `ℍ¹`:

1. **Outward minimizing sets & upper density estimates**: `IsOutwardMinimizing`, intersection
   characterization `isOutwardMinimizing_iff_inter_le`, `L¹` stability
   `isOutwardMinimizing_of_tendsto_L1`, positive/negative witnesses (`isOutwardMinimizing_empty`,
   `isOutwardMinimizing_self`, `not_isOutwardMinimizing_ccAnnulus`), and the homogeneous upper
   perimeter density bound `horizPerim_ccBall_le_of_isOutwardMinimizing` and
   `exists_upper_density_const_of_isOutwardMinimizing`.
2. **General horizontal calibration**: smooth cylindrical cutoffs, the global calibration lower
   bound `lintegral_horizDiv_le_horizPerim`, and saturated equality
   `horizPerim_eq_lintegral_horizDiv`.
3. **Half-space perimeter contraction**: `horizPerim_inter_halfSpace_le` and
   `horizPerim_inter_closedHalfSpace_le` for all Euclidean half-spaces `{a x + b y + c z < d}` and
   `{a x + b y + c z ≤ d}`.

## Main declarations

- `Heisenberg.IsOutwardMinimizing`, `Heisenberg.isOutwardMinimizing_def`,
  `Heisenberg.isOutwardMinimizing_iff`, `Heisenberg.isOutwardMinimizing_empty`,
  `Heisenberg.isOutwardMinimizing_self`, `Heisenberg.isOutwardMinimizing_iff_inter_le`,
  `Heisenberg.isOutwardMinimizing_of_tendsto_L1`, `Heisenberg.not_isOutwardMinimizing_ccAnnulus`.
- `Heisenberg.isCaccioppoliSet_ccBall`,
  `Heisenberg.horizPerim_ccBall_le_of_isOutwardMinimizing`,
  `Heisenberg.exists_upper_density_const_of_isOutwardMinimizing`.
- `Heisenberg.lintegral_horizDiv_le_horizPerim`, `Heisenberg.horizPerim_eq_lintegral_horizDiv`.
- `Heisenberg.horizPerim_inter_halfSpace_le`, `Heisenberg.horizPerim_inter_closedHalfSpace_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real symmDiff

noncomputable section

namespace Heisenberg

/-! ### 1. Outward Minimizing Sets and Upper Density Estimates -/

section OutwardMinimizing

/-- An `ℍ`-Caccioppoli set `E ⊆ Ω` is outward minimizing in `Ω` if `P_ℍ(E) ≤ P_ℍ(F)` for every
`ℍ`-Caccioppoli set `F` with `E ⊆ F ⊆ Ω`. -/
def IsOutwardMinimizing (E Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  IsCaccioppoliSet E ∧ E ⊆ Ω ∧
    ∀ F : Set (ℝ × ℝ × ℝ), IsCaccioppoliSet F → E ⊆ F → F ⊆ Ω →
      horizPerim E univ ≤ horizPerim F univ

lemma isOutwardMinimizing_def (E Ω : Set (ℝ × ℝ × ℝ)) :
    IsOutwardMinimizing E Ω =
      (IsCaccioppoliSet E ∧ E ⊆ Ω ∧
        ∀ F : Set (ℝ × ℝ × ℝ), IsCaccioppoliSet F → E ⊆ F → F ⊆ Ω →
          horizPerim E univ ≤ horizPerim F univ) := rfl

lemma isOutwardMinimizing_iff (E Ω : Set (ℝ × ℝ × ℝ)) :
    IsOutwardMinimizing E Ω ↔
      IsCaccioppoliSet E ∧ E ⊆ Ω ∧
        ∀ F : Set (ℝ × ℝ × ℝ), IsCaccioppoliSet F → E ⊆ F → F ⊆ Ω →
          horizPerim E univ ≤ horizPerim F univ := Iff.rfl

/-- Positive non-vacuity witness: the empty set is outward minimizing in every `Ω`. -/
@[simp]
theorem isOutwardMinimizing_empty (Ω : Set (ℝ × ℝ × ℝ)) : IsOutwardMinimizing ∅ Ω :=
  ⟨⟨MeasurableSet.empty.nullMeasurableSet, by simp, by simp⟩, empty_subset Ω,
    fun _ _ _ _ ↦ by simp⟩

/-- Every `ℍ`-Caccioppoli set `Ω` is outward minimizing inside itself. -/
theorem isOutwardMinimizing_self {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsCaccioppoliSet Ω) :
    IsOutwardMinimizing Ω Ω :=
  ⟨hΩ, Subset.rfl, fun _ _ h1 h2 ↦ by rw [Subset.antisymm h1 h2]⟩

/-- An `ℍ`-Caccioppoli set `E ⊆ Ω` is outward minimizing in `Ω` if and only if
`P_ℍ(E ∩ G) ≤ P_ℍ(G)` for every `ℍ`-Caccioppoli set `G ⊆ Ω`. -/
theorem isOutwardMinimizing_iff_inter_le {E Ω : Set (ℝ × ℝ × ℝ)}
    (hE : IsCaccioppoliSet E) (hEΩ : E ⊆ Ω) :
    IsOutwardMinimizing E Ω ↔
      ∀ G : Set (ℝ × ℝ × ℝ), IsCaccioppoliSet G → G ⊆ Ω →
        horizPerim (E ∩ G) univ ≤ horizPerim G univ := by
  refine ⟨fun hOM G hG hGΩ ↦ ?_, fun hInter ↦ ⟨hE, hEΩ, fun F hF hEF hFΩ ↦ ?_⟩⟩
  · have hEG_cacc : IsCaccioppoliSet (E ∪ G) := by
      refine ⟨hE.1.union hG.1,
        (measure_union_le E G).trans_lt (ENNReal.add_lt_top.mpr ⟨hE.2.1, hG.2.1⟩), ?_⟩
      exact (horizPerim_union_le isOpen_univ (by rw [Measure.restrict_univ]; exact hE.1)
        (by rw [Measure.restrict_univ]; exact hG.1)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hE.2.2, hG.2.2⟩)
    have hle_union : horizPerim E univ ≤ horizPerim (E ∪ G) univ :=
      hOM.2.2 (E ∪ G) hEG_cacc subset_union_left (union_subset hEΩ hGΩ)
    have hsubmod := horizPerim_inter_add_union_le isOpen_univ
      (by rw [Measure.restrict_univ]; exact hE.1) (by rw [Measure.restrict_univ]; exact hG.1)
    have hsum : horizPerim (E ∩ G) univ + horizPerim E univ ≤
        horizPerim G univ + horizPerim E univ := by
      calc horizPerim (E ∩ G) univ + horizPerim E univ
          ≤ horizPerim (E ∩ G) univ + horizPerim (E ∪ G) univ := add_le_add_right hle_union _
        _ ≤ horizPerim E univ + horizPerim G univ := hsubmod
        _ = horizPerim G univ + horizPerim E univ := add_comm _ _
    exact (ENNReal.add_le_add_iff_right hE.2.2.ne).mp hsum
  · simpa [inter_eq_left.mpr hEF] using hInter F hF hFΩ

/-- Stability of outward minimality under `L¹(Ω)` convergence: if `(E_n)` are outward minimizing
in `Ω` and `|(E_n ∆ F) ∩ Ω| → 0`, then any `ℍ`-Caccioppoli limit `F ⊆ Ω` is outward minimizing
in `Ω`. -/
theorem isOutwardMinimizing_of_tendsto_L1 {E : ℕ → Set (ℝ × ℝ × ℝ)} {F Ω : Set (ℝ × ℝ × ℝ)}
    (hE : ∀ n, IsOutwardMinimizing (E n) Ω) (hF : IsCaccioppoliSet F) (hFΩ : F ⊆ Ω)
    (htend : Tendsto (fun n ↦ volume ((E n ∆ F) ∩ Ω)) atTop (𝓝 0)) :
    IsOutwardMinimizing F Ω := by
  refine (isOutwardMinimizing_iff_inter_le hF hFΩ).mpr fun G hG hGΩ ↦ ?_
  have hloc : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → K ⊆ univ →
      Tendsto (fun n ↦ volume (((E n ∩ G) ∆ (F ∩ G)) ∩ K)) atTop (𝓝 0) := fun K _ _ ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ bot_le) (fun n ↦ measure_mono fun p hp ↦ ?_)
    have hsd : p ∈ E n ∆ F ∧ p ∈ G := by
      rcases hp.1 with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨Or.inl ⟨h1, fun hF' ↦ h3 ⟨hF', h2⟩⟩, h2⟩
      · exact ⟨Or.inr ⟨h1, fun hE' ↦ h3 ⟨hE', h2⟩⟩, h2⟩
    exact ⟨hsd.1, hGΩ hsd.2⟩
  have hlsc := horizPerim_le_liminf (fun n ↦ (hE n).1.1.inter hG.1) (hF.1.inter hG.1) hloc
  refine hlsc.trans ((liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)).trans_eq
    (liminf_const _))
  exact (isOutwardMinimizing_iff_inter_le (hE n).1 (hE n).2.1).mp (hE n) G hG hGΩ

/-- Every open Carnot--Carathéodory ball `ccBall p r` is an `ℍ`-Caccioppoli set. -/
theorem isCaccioppoliSet_ccBall (p : ℝ × ℝ × ℝ) (r : ℝ) : IsCaccioppoliSet (ccBall p r) := by
  refine ⟨(isOpen_ccBall p r).measurableSet.nullMeasurableSet, ?_, horizPerim_ccBall_lt_top p r⟩
  rcases le_or_gt 0 r with hr | hr
  · rw [volume_ccBall p hr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_ccBall_unit_ne_top.lt_top
  · have hemp : ccBall p r = ∅ := by
      ext q; simp [not_lt.mpr (hr.le.trans (ccDist_nonneg p q))]
    rw [hemp, measure_empty]; exact ENNReal.zero_lt_top

/-- **Quantitative upper perimeter density bound for outward-minimizing sets**: if `E` is outward
minimizing in `ℝ × ℝ × ℝ`, then for every center `p` and radius `r ≥ 0`,
`P_ℍ(E; B_CC(p, r)) ≤ 4 r³ * |B_CC(0, 1)|`. -/
theorem horizPerim_ccBall_le_of_isOutwardMinimizing {E : Set (ℝ × ℝ × ℝ)}
    (hE : IsOutwardMinimizing E univ) (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    horizPerim E (ccBall p r) ≤ ENNReal.ofReal (4 * r ^ 3) * volume (ccBall 0 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hemp : ccBall p 0 = ∅ := by ext q; simp [ccDist_nonneg]
    rw [hemp, horizPerim_def, horizVar_def]
    refine le_trans (iSup₂_le fun φ hφ ↦ ?_) bot_le
    have hφ0 : φ = 0 := funext fun q ↦ by
      by_contra hne; exact (hφ.2.2.1 (subset_tsupport φ hne)).elim
    have hdiv0 : horizDiv φ = 0 := funext fun q ↦ by
      rw [hφ0, horizDiv_def, derivX_def, derivY_def]; simp
    simp [hdiv0]
  · have hE_inter_le : horizPerim (E ∩ ccBall p r) univ ≤ horizPerim (ccBall p r) univ :=
      (isOutwardMinimizing_iff_inter_le hE.1 hE.2.1).mp hE (ccBall p r)
        (isCaccioppoliSet_ccBall p r) (subset_univ _)
    have hEq_open : horizPerim E (ccBall p r) = horizPerim (E ∩ ccBall p r) (ccBall p r) := by
      refine horizPerim_congr_ae (isOpen_ccBall p r).measurableSet ?_
      have hemp : (E ∆ (E ∩ ccBall p r)) ∩ ccBall p r = ∅ := by
        ext q; simp only [mem_inter_iff, Set.mem_symmDiff, mem_empty_iff_false, iff_false]; tauto
      rw [hemp, measure_empty]
    rw [hEq_open]
    exact ((horizPerim_mono_open (subset_univ _)).trans hE_inter_le).trans
      (horizPerim_ccBall_le p hr)

/-- **Upper perimeter density estimate for outward-minimizing sets**: there exists a universal
constant `θ > 0` such that for every outward-minimizing set `E` in `ℝ × ℝ × ℝ`, every center `p`,
and every radius `r > 0`, `P_ℍ(E; B_CC(p, r)) ≤ ENNReal.ofReal (θ * r ^ 3)`. -/
theorem exists_upper_density_const_of_isOutwardMinimizing :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {E : Set (ℝ × ℝ × ℝ)}, IsOutwardMinimizing E univ →
      ∀ (p : ℝ × ℝ × ℝ) {r : ℝ}, 0 < r →
        horizPerim E (ccBall p r) ≤ ENNReal.ofReal (θ * r ^ 3) := by
  refine ⟨4 * (volume (ccBall 0 1)).toReal,
    mul_pos four_pos (ENNReal.toReal_pos volume_ccBall_unit_pos.ne' volume_ccBall_unit_ne_top),
    fun {E} hE p {r} hr ↦ ?_⟩
  refine (horizPerim_ccBall_le_of_isOutwardMinimizing hE p hr.le).trans_eq ?_
  calc ENNReal.ofReal (4 * r ^ 3) * volume (ccBall 0 1)
      = ENNReal.ofReal (4 * r ^ 3) * ENNReal.ofReal (volume (ccBall 0 1)).toReal := by
        rw [ENNReal.ofReal_toReal volume_ccBall_unit_ne_top]
    _ = ENNReal.ofReal (4 * r ^ 3 * (volume (ccBall 0 1)).toReal) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (4 * (volume (ccBall 0 1)).toReal * r ^ 3) := by congr 1; ring

private lemma tsupport_mul_pair_subset_left (f : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ × ℝ → ℝ × ℝ) :
    tsupport (fun p ↦ (f p * (φ p).1, f p * (φ p).2)) ⊆ tsupport f :=
  closure_minimal (fun _ hp ↦ subset_tsupport f fun hf0 ↦ hp (by simp [hf0])) isClosed_closure

private lemma hasCompactSupport_mul_pair {f : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun p ↦ (f p * (φ p).1, f p * (φ p).2)) :=
  HasCompactSupport.of_support_subset_isCompact hf fun p hp ↦
    subset_tsupport f fun hf0 ↦ hp (by simp [hf0])

private lemma hasCompactSupport_mul_pair_right {f : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (fun p ↦ (f p * (φ p).1, f p * (φ p).2)) :=
  HasCompactSupport.of_support_subset_isCompact hφ fun p hp ↦
    subset_tsupport φ fun hφ0 ↦ hp (by simp [hφ0])

private lemma horizPerim_ccBall_eq_of_gt {r s : ℝ} (hrs : r < s) :
    horizPerim (ccBall 0 r) (ccBall 0 s) = horizPerim (ccBall 0 r) univ := by
  have hB : NullMeasurableSet (ccBall 0 r) volume :=
    (isOpen_ccBall 0 r).measurableSet.nullMeasurableSet
  refine le_antisymm (horizPerim_mono_open (subset_univ _)) ?_
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_supp, hψ_sub⟩ :=
    (isCompact_ccClosedBall 0 r).exists_contDiff_cutoff_eventuallyEq_one (isOpen_ccBall 0 s)
      fun q hq ↦ mem_ccBall.mpr ((mem_ccClosedBall.mp hq).trans_lt hrs)
  rw [horizPerim_eq_iSup hB]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  let φ' : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (ψ p * (φ p).1, ψ p * (φ p).2)
  have htest : IsHorizTestField (ccBall 0 s) φ' := by
    refine ⟨(hψ1.mul hφ.1.fst).prodMk (hψ1.mul hφ.1.snd), hasCompactSupport_mul_pair hψ_supp,
      (tsupport_mul_pair_subset_left ψ φ).trans hψ_sub, fun p ↦ ?_⟩
    have hp01 := hψ_rng ⟨p, rfl⟩
    have hsmul : φ' p = ψ p • φ p := rfl
    rw [hsmul, horizNorm_smul, abs_of_nonneg hp01.1]
    exact (mul_le_of_le_one_left (horizNorm_nonneg _) hp01.2).trans (hφ.2.2.2 p)
  have hdiv_eq : EqOn (horizDiv φ') (horizDiv φ) (ccBall 0 r) := fun p hp ↦ by
    have hmem : p ∈ ccClosedBall 0 r := mem_ccClosedBall.mpr (le_of_lt (mem_ccBall.mp hp))
    have hev1 : (fun q ↦ (φ' q).1) =ᶠ[𝓝 p] fun q ↦ (φ q).1 :=
      (hψ_one p hmem).mono fun q hq ↦ by simp [φ', hq]
    have hev2 : (fun q ↦ (φ' q).2) =ᶠ[𝓝 p] fun q ↦ (φ q).2 :=
      (hψ_one p hmem).mono fun q hq ↦ by simp [φ', hq]
    rw [horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivY_def, derivY_def,
      hev1.fderiv_eq, hev2.fderiv_eq]
  rw [← setIntegral_congr_fun (isOpen_ccBall 0 r).measurableSet hdiv_eq]
  exact ofReal_setIntegral_le_horizPerim hB htest

private lemma horizPerim_ccBall_eq_compl_of_lt {s r : ℝ} (hsr : s < r) :
    horizPerim (ccBall 0 r) (ccClosedBall 0 s)ᶜ = horizPerim (ccBall 0 r) univ := by
  have hB : NullMeasurableSet (ccBall 0 r) volume :=
    (isOpen_ccBall 0 r).measurableSet.nullMeasurableSet
  refine le_antisymm (horizPerim_mono_open (subset_univ _)) ?_
  have hsm : s < (s + r) / 2 := by linarith
  have hmr : (s + r) / 2 < r := by linarith
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_supp, hψ_sub⟩ :=
    (isCompact_ccClosedBall 0 s).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_ccBall 0 ((s + r) / 2))
      fun q hq ↦ mem_ccBall.mpr ((mem_ccClosedBall.mp hq).trans_lt hsm)
  rw [horizPerim_eq_iSup hB]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  let φ₁ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (ψ p * (φ p).1, ψ p * (φ p).2)
  let φ₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ ((1 - ψ p) * (φ p).1, (1 - ψ p) * (φ p).2)
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := (hψ1.mul hφ.1.fst).prodMk (hψ1.mul hφ.1.snd)
  have hφ₁_supp : HasCompactSupport φ₁ := hasCompactSupport_mul_pair hψ_supp
  have hφ₁_ts : tsupport φ₁ ⊆ ccBall 0 r :=
    (tsupport_mul_pair_subset_left ψ φ).trans (hψ_sub.trans fun q hq ↦
      mem_ccBall.mpr ((mem_ccBall.mp hq).trans hmr))
  have hφ₂_cd : ContDiff ℝ 1 φ₂ :=
    ((contDiff_const.sub hψ1).mul hφ.1.fst).prodMk ((contDiff_const.sub hψ1).mul hφ.1.snd)
  have hφ₂_test : IsHorizTestField (ccClosedBall 0 s)ᶜ φ₂ := by
    refine ⟨hφ₂_cd, hasCompactSupport_mul_pair_right hφ.2.1, fun p hp ↦ ?_, fun p ↦ ?_⟩
    · by_contra hnot
      obtain ⟨q, hq1, hq2⟩ := (mem_closure_iff_nhds.mp hp) _ (hψ_one p (not_not.mp hnot))
      exact hq2 (by simp [φ₂, show ψ q = 1 from hq1])
    · have hp01 := hψ_rng ⟨p, rfl⟩
      rw [show φ₂ p = (1 - ψ p) • φ p from rfl, horizNorm_smul,
        abs_of_nonneg (sub_nonneg.mpr hp01.2)]
      exact (mul_le_of_le_one_left (horizNorm_nonneg _) (by linarith [hp01.1])).trans (hφ.2.2.2 p)
  have hφ₁_int0 : ∫ p in ccBall 0 r, horizDiv φ₁ p ∂volume = 0 := by
    have heq : (ccBall 0 r).indicator (horizDiv φ₁) = horizDiv φ₁ := by
      ext p; by_cases hp : p ∈ ccBall 0 r
      · simp [hp]
      · rw [indicator_of_notMem hp]
        by_contra hne
        exact hp (hφ₁_ts (tsupport_horizDiv_subset (subset_closure (Ne.symm hne))))
    rw [← integral_indicator (isOpen_ccBall 0 r).measurableSet, heq]
    exact integral_horizDiv_eq_zero hφ₁_cd hφ₁_supp
  have hdiv_add : ∀ p, horizDiv φ p = horizDiv φ₁ p + horizDiv φ₂ p := fun p ↦ by
    rw [show φ = fun q ↦ φ₁ q + φ₂ q from funext fun q ↦ by ext <;> simp [φ₁, φ₂] <;> ring]
    exact horizDiv_add (hφ₁_cd.differentiable one_ne_zero p) (hφ₂_cd.differentiable one_ne_zero p)
  have hint1 : IntegrableOn (horizDiv φ₁) (ccBall 0 r) volume :=
    ((continuous_horizDiv_of_contDiff hφ₁_cd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ₁_supp
        (subset_closure.trans tsupport_horizDiv_subset))).integrableOn
  rw [setIntegral_congr_fun (isOpen_ccBall 0 r).measurableSet fun p _ ↦ hdiv_add p,
    integral_add hint1 hφ₂_test.integrable_horizDiv.integrableOn, hφ₁_int0, zero_add]
  exact ofReal_setIntegral_le_horizPerim hB hφ₂_test

/-- Negative non-vacuity witness: a Carnot--Carathéodory annulus `B_CC(0, 2) \ B_CC(0, 1)` is an
`ℍ`-Caccioppoli set that is not outward minimizing in `ℝ × ℝ × ℝ`. -/
theorem not_isOutwardMinimizing_ccAnnulus :
    IsCaccioppoliSet (ccBall 0 2 \ ccBall 0 1) ∧
      ¬ IsOutwardMinimizing (ccBall 0 2 \ ccBall 0 1) univ := by
  have hB1 : IsCaccioppoliSet (ccBall 0 1) := isCaccioppoliSet_ccBall 0 1
  have hB2 : IsCaccioppoliSet (ccBall 0 2) := isCaccioppoliSet_ccBall 0 2
  refine ⟨⟨hB2.1.diff hB1.1, (measure_mono sdiff_subset).trans_lt hB2.2.1,
    (horizPerim_sdiff_le isOpen_univ hB2.1 hB1.1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hB2.2.2, hB1.2.2⟩)⟩, fun hOM ↦ ?_⟩
  have hU₁ : IsOpen (ccBall 0 (3 / 2)) := isOpen_ccBall 0 (3 / 2)
  have hU₂ : IsOpen (ccClosedBall 0 (3 / 2))ᶜ := by
    rw [← closure_ccBall 0 (by norm_num)]; exact isClosed_closure.isOpen_compl
  have hdisj : Disjoint (ccBall 0 (3 / 2)) (ccClosedBall 0 (3 / 2))ᶜ :=
    Set.disjoint_left.mpr fun q hq1 hq2 ↦ hq2 (mem_ccClosedBall.mpr (le_of_lt (mem_ccBall.mp hq1)))
  have hP_U₁ : horizPerim (ccBall 0 2 \ ccBall 0 1) (ccBall 0 (3 / 2)) =
      horizPerim (ccBall 0 1) (ccBall 0 (3 / 2)) := by
    rw [← horizPerim_compl hB1.1 (ccBall 0 (3 / 2))]
    refine horizPerim_congr_ae hU₁.measurableSet ?_
    rw [show ((ccBall 0 2 \ ccBall 0 1) ∆ (ccBall 0 1)ᶜ) ∩ ccBall 0 (3 / 2) = ∅ by
      ext q; simp only [mem_inter_iff, Set.mem_symmDiff, Set.mem_sdiff, mem_compl_iff, mem_ccBall,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩, hq⟩
      · exact h2 h1
      · exact h2 ⟨hq.trans (by norm_num), h1⟩, measure_empty]
  have hP_U₂ : horizPerim (ccBall 0 2 \ ccBall 0 1) (ccClosedBall 0 (3 / 2))ᶜ =
      horizPerim (ccBall 0 2) (ccClosedBall 0 (3 / 2))ᶜ := by
    refine horizPerim_congr_ae hU₂.measurableSet ?_
    rw [show ((ccBall 0 2 \ ccBall 0 1) ∆ ccBall 0 2) ∩ (ccClosedBall 0 (3 / 2))ᶜ = ∅ by
      ext q; simp only [mem_inter_iff, Set.mem_symmDiff, Set.mem_sdiff, mem_compl_iff,
        mem_ccClosedBall, mem_ccBall, mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨h2, _⟩, h2'⟩ | ⟨h2, hnot⟩, hq⟩
      · exact h2' h2
      · exact hnot ⟨h2, fun h1 ↦ hq (h1.le.trans (by norm_num))⟩, measure_empty]
  have hP_B1_pos : 0 < horizPerim (ccBall 0 1) univ := by
    by_contra h0
    rcases volume_eq_zero_or_compl_eq_zero_of_horizPerim_eq_zero hB1.1
      (le_antisymm (le_of_not_gt h0) bot_le) with hv | hvc
    · exact volume_ccBall_unit_pos.ne' hv
    · have hadd : volume (ccBall 0 1) + volume (ccBall 0 1)ᶜ = ⊤ := by
        rw [← measure_union disjoint_compl_right (isOpen_ccBall 0 1).measurableSet.compl,
          union_compl_self, Measure.volume_eq_prod, Measure.volume_eq_prod, ← univ_prod_univ,
          ← univ_prod_univ, Measure.prod_prod, Measure.prod_prod, Real.volume_univ,
          ENNReal.top_mul_top, ENNReal.top_mul_top]
      exact ENNReal.top_ne_zero
        (((ENNReal.add_eq_top.mp hadd).resolve_left volume_ccBall_unit_ne_top).symm.trans hvc)
  have hsum_le : horizPerim (ccBall 0 1) univ + horizPerim (ccBall 0 2) univ ≤
      horizPerim (ccBall 0 2 \ ccBall 0 1) univ := by
    rw [← horizPerim_ccBall_eq_of_gt (by norm_num : (1 : ℝ) < 3 / 2),
      ← horizPerim_ccBall_eq_compl_of_lt (by norm_num : (3 / 2 : ℝ) < 2),
      ← hP_U₁, ← hP_U₂, ← horizPerim_union_of_disjoint _ hU₁ hU₂ hdisj]
    exact horizPerim_mono_open (subset_univ _)
  have hle : horizPerim (ccBall 0 1) univ + horizPerim (ccBall 0 2) univ ≤
      0 + horizPerim (ccBall 0 2) univ := by
    rw [zero_add]; exact hsum_le.trans (hOM.2.2 (ccBall 0 2) hB2 sdiff_subset (subset_univ _))
  exact not_le_of_gt hP_B1_pos ((ENNReal.add_le_add_iff_right hB2.2.2.ne).mp hle)

end OutwardMinimizing

/-! ### 2. Smooth Cylindrical Cutoffs and General Horizontal Calibration -/

section GeneralCalibration

private def calibRad (ε : ℝ) : ℝ := ε ^ (-(1 / 4 : ℝ))

private def calibCutIn (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - ε ^ 4) / (ε ^ 2 - ε ^ 4))

private def outerCylCutoff (R : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  1 - Real.smoothTransition (((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 - R ^ 4) / (3 * R ^ 4))

private def calibCutoff (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  calibCutIn ε p * outerCylCutoff (calibRad ε) p

private lemma calibRad_gt_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 16) : 2 < calibRad ε := by
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [calibRad, Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le, ← h16]
  exact Real.rpow_lt_rpow (by norm_num) (by rw [lt_inv_comm₀ (by norm_num) hε0]; linarith)
    (by norm_num)

private lemma contDiff_outerCylCutoff (R : ℝ) : ContDiff ℝ 1 (outerCylCutoff R) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop))

private lemma contDiff_calibCutoff (ε : ℝ) : ContDiff ℝ 1 (calibCutoff ε) :=
  ((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)).mul
    (contDiff_outerCylCutoff (calibRad ε))

private lemma outerCylCutoff_mem_Icc (R : ℝ) (p : ℝ × ℝ × ℝ) :
    outerCylCutoff R p ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

private lemma calibCutoff_mem_Icc (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    calibCutoff ε p ∈ Icc (0 : ℝ) 1 := by
  have hA : 0 ≤ calibCutIn ε p ∧ calibCutIn ε p ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hB := outerCylCutoff_mem_Icc (calibRad ε) p
  exact ⟨mul_nonneg hA.1 hB.1, (mul_le_of_le_one_right hA.1 hB.2).trans hA.2⟩

private lemma eps_sq_sub_pow_four_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 16) :
    0 < ε ^ 2 - ε ^ 4 := by
  have h2 := mul_lt_mul_of_pos_left (show ε ^ 2 < 1 by nlinarith) (sq_pos_of_pos hε0)
  linarith

private lemma calibCutoff_eq_zero_of_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 16)
    {p : ℝ × ℝ × ℝ} (hr : p.1 ^ 2 + p.2.1 ^ 2 ≤ ε ^ 4) : calibCutoff ε p = 0 := by
  have h0 : calibCutIn ε p = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (eps_sq_sub_pow_four_pos hε0 hε1).le)
  simp [calibCutoff, h0]

private lemma outerCylCutoff_eq_zero_of_ge {R : ℝ} (hR : 0 < R)
    {p : ℝ × ℝ × ℝ} (hu : 4 * R ^ 4 ≤ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2) :
    outerCylCutoff R p = 0 := by
  have h1 : Real.smoothTransition (((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 - R ^ 4) / (3 * R ^ 4)) =
      1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  simp [outerCylCutoff, h1]

private lemma outerCylCutoff_eq_one_of_mem {R : ℝ} (hR : 0 < R) {p : ℝ × ℝ × ℝ}
    (hu : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 ≤ R ^ 4) : outerCylCutoff R p = 1 := by
  have h0 : Real.smoothTransition (((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 - R ^ 4) / (3 * R ^ 4)) =
      0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity))
  simp [outerCylCutoff, h0]

private lemma hasCompactSupport_outerCylCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (outerCylCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -(2 * R)) (b := 2 * R)).prod
      ((isCompact_Icc (a := -(2 * R)) (b := 2 * R)).prod
        (isCompact_Icc (a := -(2 * R ^ 2)) (b := 2 * R ^ 2)))) fun p hp ↦ ?_
  have hu : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 < 4 * R ^ 4 := by
    by_contra hge; push Not at hge; exact hp (outerCylCutoff_eq_zero_of_ge hR hge)
  have hr2 : p.1 ^ 2 + p.2.1 ^ 2 ≤ (2 * R) ^ 2 := by
    nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2 - 2 * R ^ 2), sq_nonneg p.2.2, sq_nonneg R]
  exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.1]) (by positivity)),
    abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by positivity)),
    abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]) (by positivity))⟩

private lemma horizGrad_comp_radialSq {g : ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ × ℝ) :
    horizGrad (fun q : ℝ × ℝ × ℝ ↦ g (q.1 ^ 2 + q.2.1 ^ 2)) p =
      (2 * deriv g (p.1 ^ 2 + p.2.1 ^ 2)) • (p.1, p.2.1) := by
  have hquad : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) p := by fun_prop
  have hfd := ((hg (p.1 ^ 2 + p.2.1 ^ 2)).hasDerivAt.hasFDerivAt.comp p hquad.hasFDerivAt).fderiv
  have h1 := ((hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
  have h2 := ((hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
  have hsum := (h1.add h2).fderiv
  change fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ g (q.1 ^ 2 + q.2.1 ^ 2)) p = _ at hfd
  change fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) p = _ at hsum
  rw [horizGrad_def, derivX_def, derivY_def, hfd, hsum]; ext <;> simp [vecX_def, vecY_def] <;> ring

private lemma deriv_one_sub_smoothTransition_affine (a b u : ℝ) :
    deriv (fun t : ℝ ↦ 1 - Real.smoothTransition ((t - a) / b)) u =
      -deriv Real.smoothTransition ((u - a) / b) / b := by
  have hst := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have ha : HasDerivAt (fun t : ℝ ↦ (t - a) / b) (1 / b) u := by
    simpa using ((hasDerivAt_id u).sub_const a).div_const b
  have hc := ((hst ((u - a) / b)).hasDerivAt.comp u ha).const_sub 1
  change deriv (fun t : ℝ ↦ 1 - Real.smoothTransition ((t - a) / b)) u = _
  rw [show (fun t : ℝ ↦ 1 - Real.smoothTransition ((t - a) / b)) =
    fun x ↦ 1 - (Real.smoothTransition ∘ fun t ↦ (t - a) / b) x from rfl, hc.deriv]; ring

private lemma horizGrad_outerCylCutoff_bound {M : ℝ}
    (hM : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ M) {R : ℝ} (hR : 0 < R) (p : ℝ × ℝ × ℝ) :
    horizNorm (horizGrad (outerCylCutoff R) p) ≤ 7 * M / R := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let u : ℝ × ℝ × ℝ → ℝ := fun q ↦ (q.1 ^ 2 + q.2.1 ^ 2) ^ 2 + q.2.2 ^ 2
  let gR : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition ((t - R ^ 4) / (3 * R ^ 4))
  have hgR : Differentiable ℝ gR := differentiable_const _ |>.sub
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp (by fun_prop))
  have hu_fd : HasFDerivAt u
      ((4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
        (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (2 * p.2.2) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    have h1 := (hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have h2 := (hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h12 := (hasDerivAt_pow 2 (p.1 ^ 2 + p.2.1 ^ 2)).hasFDerivAt.comp p (h1.add h2)
    have h3 := (hasDerivAt_pow 2 p.2.2).hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    refine (h12.add h3).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hgrad : horizGrad (outerCylCutoff R) p = (deriv gR (u p)) •
      (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - p.2.1 * p.2.2,
        4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + p.1 * p.2.2) := by
    have hfd := ((hgR (u p)).hasDerivAt.hasFDerivAt.comp p hu_fd).fderiv
    change fderiv ℝ (outerCylCutoff R) p = _ at hfd
    rw [horizGrad_def, derivX_def, derivY_def, hfd]; ext <;> simp [vecX_def, vecY_def] <;> ring
  rw [hgrad, horizNorm_smul, show deriv gR (u p) =
    -deriv Real.smoothTransition ((u p - R ^ 4) / (3 * R ^ 4)) / (3 * R ^ 4) from
    deriv_one_sub_smoothTransition_affine (R ^ 4) (3 * R ^ 4) (u p),
    abs_div, abs_neg, abs_of_pos (by positivity : 0 < 3 * R ^ 4)]
  by_cases hu : u p ≤ 4 * R ^ 4
  · have hr2 : p.1 ^ 2 + p.2.1 ^ 2 ≤ 2 * R ^ 2 := by
      dsimp [u] at hu
      nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2 - 2 * R ^ 2), sq_nonneg p.2.2, sq_nonneg R]
    have hrt : √(p.1 ^ 2 + p.2.1 ^ 2) ≤ 2 * R := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hza : |p.2.2| ≤ 2 * R ^ 2 :=
      abs_le_of_sq_le_sq (by dsimp [u] at hu; nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)])
        (by positivity)
    have hvec : horizNorm (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - p.2.1 * p.2.2,
        4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + p.1 * p.2.2) ≤ 20 * R ^ 3 := by
      have hid : (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - p.2.1 * p.2.2) ^ 2 +
          (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + p.1 * p.2.2) ^ 2 =
          (p.1 ^ 2 + p.2.1 ^ 2) * (16 * (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2) := by ring
      rw [horizNorm_def, hid, Real.sqrt_mul (by positivity)]
      have hsq2 : √(16 * (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2) ≤ 10 * R ^ 2 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 10 * R ^ 2)]
        have hz2 : p.2.2 ^ 2 ≤ 4 * R ^ 4 := by
          dsimp [u] at hu; nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)])
      exact (mul_le_mul hrt hsq2 (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    have hd_le : |deriv Real.smoothTransition ((u p - R ^ 4) / (3 * R ^ 4))| ≤ M := by
      simpa [Real.norm_eq_abs] using hM _
    have h1 : |deriv Real.smoothTransition ((u p - R ^ 4) / (3 * R ^ 4))| / (3 * R ^ 4) *
        horizNorm (4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - p.2.1 * p.2.2,
          4 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + p.1 * p.2.2) ≤
        M / (3 * R ^ 4) * (20 * R ^ 3) :=
      mul_le_mul (div_le_div_of_nonneg_right hd_le (by positivity)) hvec
        (horizNorm_nonneg _) (by positivity)
    have h2 : M / (3 * R ^ 4) * (20 * R ^ 3) = (20 / 3) * (M / R) := by field_simp [hR.ne']
    have h3 : (20 / 3) * (M / R) ≤ 7 * M / R := by
      rw [show 7 * M / R = 7 * (M / R) by ring]
      nlinarith [div_nonneg hM0 hR.le]
    exact (h1.trans_eq h2).trans h3
  · push Not at hu
    rw [Real.smoothTransition.deriv_of_one_lt (by rw [one_lt_div (by positivity)]; linarith)]
    simp only [abs_zero, zero_div, zero_mul]; positivity

private lemma continuous_vecX : Continuous vecX := by
  rw [show vecX = fun q : ℝ × ℝ × ℝ ↦ (1, 0, -q.2.1 / 2) from funext vecX_def]; fun_prop

private lemma continuous_vecY : Continuous vecY := by
  rw [show vecY = fun q : ℝ × ℝ × ℝ ↦ (0, 1, q.1 / 2) from funext vecY_def]; fun_prop

private lemma integrable_horizNorm_horizGrad_of_compactSupport {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    Integrable (fun p ↦ horizNorm (horizGrad g p)) volume := by
  have hcont : Continuous (fun p ↦ horizNorm (horizGrad g p)) :=
    continuous_horizNorm.comp
      (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_vecX).prodMk
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_vecY))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_)
  by_contra hnot
  have hev : g =ᶠ[𝓝 p] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  exact hp (by change horizNorm (horizGrad g p) = 0
               rw [horizGrad_def, derivX_def, derivY_def, hev.fderiv_eq]; simp [horizNorm_def])

private lemma tendsto_outerCylErr_zero {G : Set (ℝ × ℝ × ℝ)} (hG_fin : volume G < ⊤)
    {R : ℕ → ℝ} (hR_pos : ∀ n, 0 < R n) (hR_tend : Tendsto R atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∫ p in G, horizNorm (horizGrad (outerCylCutoff (R n)) p) ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hinvR : Tendsto (fun n : ℕ ↦ (7 * M / R n) * (volume G).toReal) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 7 * M)).div_atTop hR_tend).mul_const (volume G).toReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinvR
    (fun _ ↦ integral_nonneg fun _ ↦ horizNorm_nonneg _) fun n ↦ ?_
  have hmono := integral_mono
    (integrable_horizNorm_horizGrad_of_compactSupport (contDiff_outerCylCutoff (R n))
      (hasCompactSupport_outerCylCutoff (hR_pos n))).integrableOn
    (integrableOn_const hG_fin.ne) (horizGrad_outerCylCutoff_bound hM (hR_pos n))
  exact hmono.trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm])

private lemma calibRad_seq_eq (n : ℕ) :
    calibRad (1 / ((n : ℝ) + 17)) = ((n : ℝ) + 17) ^ (1 / 4 : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 17 := by positivity
  rw [calibRad, one_div, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv]

private lemma tendsto_calibErr_zero {G : Set (ℝ × ℝ × ℝ)} (hG_fin : volume G < ⊤) :
    Tendsto (fun n : ℕ ↦
      ∫ p in G, horizNorm (horizGrad (calibCutoff (1 / ((n : ℝ) + 17))) p) ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 17)
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε1 : ∀ n, ε n < 1 / 16 := fun n ↦
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hR_pos : ∀ n, 0 < calibRad (ε n) := fun n ↦ by linarith [calibRad_gt_two (hε0 n) (hε1 n)]
  have hR_tend : Tendsto (fun n : ℕ ↦ calibRad (ε n)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
      fun n ↦ (calibRad_seq_eq n).symm
  have hεR_tend : Tendsto (fun n : ℕ ↦ 64 * M * ε n * calibRad (ε n) ^ 2) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ 64 * M * ((n : ℝ) + 17) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (64 * M)
    refine hbase.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 17 := by positivity
    dsimp only [ε]
    rw [calibRad_seq_eq n, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hpos.le,
      show (1 : ℝ) / ((n : ℝ) + 17) = ((n : ℝ) + 17) ^ (-1 : ℝ) by
        rw [one_div, Real.rpow_neg_one],
      mul_assoc (64 * M), ← Real.rpow_add hpos]
    congr 2; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hεR_tend.add (tendsto_outerCylErr_zero hG_fin hR_pos hR_tend))
    (fun _ ↦ integral_nonneg fun _ ↦ horizNorm_nonneg _) fun n ↦ ?_
  let S₁ : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ^ 2 + p.2.1 ^ 2 ≤ (ε n) ^ 2 ∧ p.2.2 ^ 2 ≤ 4 * calibRad (ε n) ^ 4}
  have hS₁_meas : MeasurableSet S₁ :=
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2)
      continuous_const).measurableSet.inter
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2)
      continuous_const).measurableSet
  have hS₁_sub : S₁ ⊆ Icc (-ε n) (ε n) ×ˢ (Icc (-ε n) (ε n) ×ˢ
      Icc (-(2 * calibRad (ε n) ^ 2)) (2 * calibRad (ε n) ^ 2)) := fun p hp ↦
    ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.1, hp.1]) (hε0 n).le),
     abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1, hp.1]) (hε0 n).le),
     abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [hp.2]) (by positivity))⟩
  have hvol_S₁ : volume S₁ ≤ ENNReal.ofReal (16 * (ε n) ^ 2 * calibRad (ε n) ^ 2) := by
    refine (measure_mono hS₁_sub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [hε0 n]),
      ← ENNReal.ofReal_mul (by linarith [hε0 n])]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hf1 : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ if p ∈ S₁ then 4 * M / ε n else 0) G volume :=
    ((integrableOn_const (C := 4 * M / ε n) hG_fin.ne).indicator hS₁_meas).congr
      (Eventually.of_forall fun p ↦ by by_cases hp : p ∈ S₁ <;> simp [hp])
  have hf_out : IntegrableOn
      (fun p ↦ horizNorm (horizGrad (outerCylCutoff (calibRad (ε n))) p)) G volume :=
    (integrable_horizNorm_horizGrad_of_compactSupport (contDiff_outerCylCutoff (calibRad (ε n)))
      (hasCompactSupport_outerCylCutoff (hR_pos n))).integrableOn
  have hpt : ∀ p, horizNorm (horizGrad (calibCutoff (ε n)) p) ≤
      (if p ∈ S₁ then 4 * M / ε n else 0) +
        horizNorm (horizGrad (outerCylCutoff (calibRad (ε n))) p) := fun p ↦ by
    have hd1 : DifferentiableAt ℝ (calibCutIn (ε n)) p :=
      ((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable one_ne_zero p
    have hd_out := (contDiff_outerCylCutoff (calibRad (ε n))).differentiable one_ne_zero p
    have hgrad : horizGrad (calibCutoff (ε n)) p =
        outerCylCutoff (calibRad (ε n)) p • horizGrad (calibCutIn (ε n)) p +
        calibCutIn (ε n) p • horizGrad (outerCylCutoff (calibRad (ε n))) p := by
      have hfd := (hd1.hasFDerivAt.mul hd_out.hasFDerivAt).fderiv
      rw [show calibCutIn (ε n) * outerCylCutoff (calibRad (ε n)) = calibCutoff (ε n)
        from rfl] at hfd
      rw [horizGrad_def, derivX_def, derivY_def, hfd]
      ext <;> simp [horizGrad_def, derivX_def, derivY_def] <;> ring
    rw [hgrad]; refine (horizNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [horizNorm_smul, abs_of_nonneg (outerCylCutoff_mem_Icc (calibRad (ε n)) p).1]
      have hden := eps_sq_sub_pow_four_pos (hε0 n) (hε1 n)
      have hst := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      let g₁ : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4))
      have hg₁ : Differentiable ℝ g₁ := hst.comp (by fun_prop)
      have hdg₁ : deriv g₁ (p.1 ^ 2 + p.2.1 ^ 2) =
          deriv Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) /
            ((ε n) ^ 2 - (ε n) ^ 4)) / ((ε n) ^ 2 - (ε n) ^ 4) := by
        have ha : HasDerivAt (fun t : ℝ ↦ (t - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4))
            (1 / ((ε n) ^ 2 - (ε n) ^ 4)) (p.1 ^ 2 + p.2.1 ^ 2) := by
          simpa using ((hasDerivAt_id (p.1 ^ 2 + p.2.1 ^ 2)).sub_const ((ε n) ^ 4)).div_const
            ((ε n) ^ 2 - (ε n) ^ 4)
        have hc := (hst _).hasDerivAt.comp (p.1 ^ 2 + p.2.1 ^ 2) ha
        rw [show g₁ = Real.smoothTransition ∘ fun t ↦ (t - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4)
          from rfl, hc.deriv]; ring
      have hgr1 : horizNorm (horizGrad (calibCutIn (ε n)) p) =
          2 * |deriv Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) /
            ((ε n) ^ 2 - (ε n) ^ 4))| / ((ε n) ^ 2 - (ε n) ^ 4) * √(p.1 ^ 2 + p.2.1 ^ 2) := by
        change horizNorm (horizGrad (fun q : ℝ × ℝ × ℝ ↦ g₁ (q.1 ^ 2 + q.2.1 ^ 2)) p) = _
        rw [horizGrad_comp_radialSq hg₁ p, horizNorm_smul, hdg₁, horizNorm_def, abs_mul, abs_div,
          abs_of_pos two_pos, abs_of_pos hden]; ring
      by_cases hz : 4 * calibRad (ε n) ^ 4 < p.2.2 ^ 2
      · rw [outerCylCutoff_eq_zero_of_ge (hR_pos n)
          (by linarith [sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)]), zero_mul]
        have hεn0 := hε0 n; split_ifs <;> positivity
      · push Not at hz
        by_cases hr : p.1 ^ 2 + p.2.1 ^ 2 ≤ (ε n) ^ 2
        · have hpS : p ∈ S₁ := ⟨hr, hz⟩; simp only [hpS, ↓reduceIte]; rw [hgr1]
          have hrt : √(p.1 ^ 2 + p.2.1 ^ 2) ≤ ε n :=
            (Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq (hε0 n).le)
          let τ := (p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4)
          have hdle : |deriv Real.smoothTransition τ| ≤ M := by
            simpa [Real.norm_eq_abs] using hM τ
          have hden_ge : (1 / 2) * (ε n) ^ 2 ≤ (ε n) ^ 2 - (ε n) ^ 4 := by
            nlinarith [sq_nonneg (ε n), mul_le_mul_of_nonneg_left
              (show (ε n) ^ 2 ≤ 1 / 2 by nlinarith [hε0 n, hε1 n]) (sq_nonneg (ε n))]
          have h1 : outerCylCutoff (calibRad (ε n)) p *
              (2 * |deriv Real.smoothTransition τ| /
                ((ε n) ^ 2 - (ε n) ^ 4) * √(p.1 ^ 2 + p.2.1 ^ 2)) ≤
              1 * (2 * M / ((1 / 2) * (ε n) ^ 2) * ε n) :=
            mul_le_mul (outerCylCutoff_mem_Icc _ _).2 (mul_le_mul (div_le_div₀ (by positivity)
              (by linarith) (by positivity) hden_ge) hrt (Real.sqrt_nonneg _) (by positivity))
              (by positivity) zero_le_one
          exact h1.trans_eq (by field_simp [(hε0 n).ne']; ring)
        · have hpS : p ∉ S₁ := fun h ↦ hr h.1; simp only [hpS, ↓reduceIte]; push Not at hr
          rw [hgr1, Real.smoothTransition.deriv_of_one_lt (by rw [one_lt_div hden]; linarith)]; simp
    · rw [horizNorm_smul, calibCutIn, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (horizNorm_nonneg _) (Real.smoothTransition.le_one _)
  have hmono := (integral_mono
    (integrable_horizNorm_horizGrad_of_compactSupport (contDiff_calibCutoff (ε n))
      ((hasCompactSupport_outerCylCutoff (hR_pos n)).mul_left)).integrableOn
    (hf1.add hf_out) hpt).trans_eq (integral_add hf1 hf_out)
  have hI1 : ∫ p in G, (if p ∈ S₁ then 4 * M / ε n else 0) ∂volume ≤
      64 * M * ε n * calibRad (ε n) ^ 2 := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ if p ∈ S₁ then 4 * M / ε n else 0) =
        S₁.indicator (fun _ ↦ 4 * M / ε n) := by ext p; by_cases hp : p ∈ S₁ <;> simp [hp]
    rw [heq, integral_indicator hS₁_meas, setIntegral_const, smul_eq_mul, Measure.real]
    have hvol_le : (volume.restrict G S₁).toReal ≤ 16 * (ε n) ^ 2 * calibRad (ε n) ^ 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((by rw [Measure.restrict_apply hS₁_meas]; exact measure_mono inter_subset_left
          : volume.restrict G S₁ ≤ volume S₁).trans hvol_S₁)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hεn0 := hε0 n
    calc (volume.restrict G S₁).toReal * (4 * M / ε n)
        ≤ (16 * (ε n) ^ 2 * calibRad (ε n) ^ 2) * (4 * M / ε n) :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = 64 * M * ε n * calibRad (ε n) ^ 2 := by field_simp [hεn0.ne']; ring
  linarith

/-- **General horizontal calibration lower bound**: if `U : ℝ³ → ℝ²` is `C¹` away from the vertical
axis `{x = y = 0}` with `|U| ≤ 1` and `div_ℍ U ≥ 0`, then for every null-measurable set `G` of
finite volume, `∫⁻_G ENNReal.ofReal (div_ℍ U) ≤ P_ℍ(G)`. -/
theorem lintegral_horizDiv_le_horizPerim {U : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hU_cd : ContDiffOn ℝ 1 U {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hU_norm : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizNorm (U p) ≤ 1)
    (hU_div : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → 0 ≤ horizDiv U p)
    {G : Set (ℝ × ℝ × ℝ)} (hG_meas : NullMeasurableSet G volume) (hG_vol : volume G < ⊤) :
    ∫⁻ p in G, ENNReal.ofReal (horizDiv U p) ∂volume ≤ horizPerim G univ := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 17)
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε1 : ∀ n, ε n < 1 / 16 := fun n ↦
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hR_pos : ∀ n, 0 < calibRad (ε n) := fun n ↦ by linarith [calibRad_gt_two (hε0 n) (hε1 n)]
  have hR_tend : Tendsto (fun n : ℕ ↦ calibRad (ε n)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
      fun n ↦ (calibRad_seq_eq n).symm
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 16)).congr
      fun n ↦ by dsimp [ε]; push_cast; ring_nf
  have hev_zero : ∀ n (p : ℝ × ℝ × ℝ), p.1 ^ 2 + p.2.1 ^ 2 = 0 →
      ∀ᶠ q in 𝓝 p, calibCutoff (ε n) q = 0 := fun n p hp ↦ by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2)
      continuous_const).mem_nhds (show p.1 ^ 2 + p.2.1 ^ 2 < (ε n) ^ 4 by
        rw [hp]; exact pow_pos (hε0 n) 4)] with q hq
    exact calibCutoff_eq_zero_of_lt (hε0 n) (hε1 n) hq.le
  have hcont_mul : ∀ n, Continuous (fun p ↦ calibCutoff (ε n) p * horizDiv U p) := fun n ↦
    continuous_iff_continuousAt.mpr fun p ↦ by
      by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
      · have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 ≠ 0} :=
          isOpen_ne_fun (by fun_prop) continuous_const
        exact (contDiff_calibCutoff (ε n)).continuous.continuousAt.mul <|
          ((((contDiff_fst.comp_contDiffOn hU_cd).continuousOn_fderiv_of_isOpen hopen
            le_rfl).continuousAt (hopen.mem_nhds hp)).clm_apply continuous_vecX.continuousAt).add
          ((((contDiff_snd.comp_contDiffOn hU_cd).continuousOn_fderiv_of_isOpen hopen
            le_rfl).continuousAt (hopen.mem_nhds hp)).clm_apply continuous_vecY.continuousAt)
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          ((hev_zero n p (not_ne_iff.mp hp)).mono fun q hq ↦ by simp [hq])
  have hstep : ∀ n, ∫⁻ p in G, ENNReal.ofReal (calibCutoff (ε n) p * horizDiv U p) ∂volume ≤
      horizPerim G univ + ENNReal.ofReal
        (∫ p in G, horizNorm (horizGrad (calibCutoff (ε n)) p) ∂volume) := fun n ↦ by
    have htest : IsHorizTestField univ (fun p ↦ calibCutoff (ε n) p • U p) :=
      ⟨contDiff_iff_contDiffAt.mpr fun p ↦ by
        by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
        · exact (contDiff_calibCutoff (ε n)).contDiffAt.smul
            (hU_cd.contDiffAt ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hp))
        · exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
            ((hev_zero n p (not_ne_iff.mp hp)).mono fun q hq ↦ by simp [hq]),
       ((hasCompactSupport_outerCylCutoff (hR_pos n)).mul_left).smul_right,
       subset_univ _, fun p ↦ by
        rw [horizNorm_smul]
        by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
        · have hcc := calibCutoff_mem_Icc (ε n) p; rw [abs_of_nonneg hcc.1]
          exact (mul_le_mul hcc.2 (hU_norm p hp) (horizNorm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        · simp [calibCutoff_eq_zero_of_lt (hε0 n) (hε1 n)
            (by rw [not_ne_iff.mp hp]; exact (pow_pos (hε0 n) 4).le)]⟩
    have hmain_int : IntegrableOn (fun p ↦ calibCutoff (ε n) p * horizDiv U p) G volume :=
      ((hcont_mul n).integrable_of_hasCompactSupport
        ((hasCompactSupport_outerCylCutoff (hR_pos n)).mul_left.mul_right)).integrableOn
    have hmain_nn : 0 ≤ᵐ[volume.restrict G] (fun p ↦ calibCutoff (ε n) p * horizDiv U p) :=
      Eventually.of_forall fun p ↦ by
        by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
        · exact mul_nonneg (calibCutoff_mem_Icc (ε n) p).1 (hU_div p hp)
        · simp [calibCutoff_eq_zero_of_lt (hε0 n) (hε1 n)
            (by rw [not_ne_iff.mp hp]; exact (pow_pos (hε0 n) 4).le)]
    have herr_int : IntegrableOn (fun p ↦ horizNorm (horizGrad (calibCutoff (ε n)) p)) G volume :=
      (integrable_horizNorm_horizGrad_of_compactSupport (contDiff_calibCutoff (ε n))
        ((hasCompactSupport_outerCylCutoff (hR_pos n)).mul_left)).integrableOn
    have hpt : ∀ p, calibCutoff (ε n) p * horizDiv U p ≤
        horizDiv (fun q ↦ calibCutoff (ε n) q • U q) p +
          horizNorm (horizGrad (calibCutoff (ε n)) p) := fun p ↦ by
      by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
      · rw [horizDiv_smul ((contDiff_calibCutoff (ε n)).differentiable one_ne_zero p)
          ((hU_cd.contDiffAt ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds
            hp)).differentiableAt one_ne_zero)]
        have hcs' : |derivX (calibCutoff (ε n)) p * (U p).1 +
            derivY (calibCutoff (ε n)) p * (U p).2| ≤
            horizNorm (horizGrad (calibCutoff (ε n)) p) := by
          simpa [horizGrad_def] using (abs_inner_le_horizNorm (horizGrad (calibCutoff (ε n)) p)
            (U p)).trans (mul_le_of_le_one_right (horizNorm_nonneg _) (hU_norm p hp))
        linarith [(abs_le.mp hcs').1]
      · have h0 := hev_zero n p (not_ne_iff.mp hp)
        have hev1 : (fun q ↦ (calibCutoff (ε n) q • U q).1) =ᶠ[𝓝 p] 0 :=
          h0.mono fun q hq ↦ by simp [hq]
        have hev2 : (fun q ↦ (calibCutoff (ε n) q • U q).2) =ᶠ[𝓝 p] 0 :=
          h0.mono fun q hq ↦ by simp [hq]
        have hdiv0 : horizDiv (fun q ↦ calibCutoff (ε n) q • U q) p = 0 := by
          rw [horizDiv_def, derivX_def, derivY_def, hev1.fderiv_eq, hev2.fderiv_eq]; simp
        rw [h0.self_of_nhds, zero_mul, hdiv0, zero_add]
        exact horizNorm_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hmain_int hmain_nn]
    have hle_int := (integral_mono hmain_int (htest.integrable_horizDiv.integrableOn.add herr_int)
      hpt).trans_eq (integral_add htest.integrable_horizDiv.integrableOn herr_int)
    exact (ENNReal.ofReal_le_ofReal hle_int).trans <|
      ENNReal.ofReal_add_le.trans (add_le_add_left
        (ofReal_setIntegral_le_horizPerim hG_meas htest) _)
  have hz0 : volume {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 = 0} = 0 := by
    have heq : {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 = 0} =
        ({0} : Set ℝ) ×ˢ (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) := by
      ext ⟨x, y, z⟩; simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
      exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
        by nlinarith [sq_nonneg x, sq_nonneg y]⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae_ne : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by
    rw [ae_iff]; simpa only [not_ne_iff] using hz0
  have hpt_lim : ∀ᵐ p ∂volume.restrict G,
      ENNReal.ofReal (horizDiv U p) ≤
        atTop.liminf (fun n ↦ ENNReal.ofReal (calibCutoff (ε n) p * horizDiv U p)) := by
    filter_upwards [ae_restrict_of_ae hae_ne] with p hp
    have hrpos : 0 < √(p.1 ^ 2 + p.2.1 ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hp))
    have hev : ∀ᶠ n in atTop,
        ENNReal.ofReal (calibCutoff (ε n) p * horizDiv U p) = ENNReal.ofReal (horizDiv U p) := by
      filter_upwards [hε_tend.eventually (gt_mem_nhds hrpos),
        hR_tend.eventually_ge_atTop (√(p.1 ^ 2 + p.2.1 ^ 2) + |p.2.2| + 1)] with n hn1 hn2
      have h1 : (ε n) ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 := by
        have := pow_le_pow_left₀ (hε0 n).le hn1.le 2; rwa [Real.sq_sqrt (by positivity)] at this
      have hu : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 ≤ calibRad (ε n) ^ 4 := by
        set s := √(p.1 ^ 2 + p.2.1 ^ 2)
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have ha0 : 0 ≤ |p.2.2| := abs_nonneg _
        have hs2 : s ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := Real.sq_sqrt (by positivity)
        have hp4 := pow_le_pow_left₀ (by positivity : 0 ≤ s + |p.2.2| + 1) hn2 4
        have hza : |p.2.2| ^ 2 = p.2.2 ^ 2 := sq_abs p.2.2
        have hsub4 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 ≤ (s + |p.2.2| + 1) ^ 4 := by
          rw [← hs2, ← hza]
          have hexp : (s + |p.2.2| + 1) ^ 4 = (s ^ 2) ^ 2 + |p.2.2| ^ 2 +
              (4 * s ^ 3 * (|p.2.2| + 1) + 6 * s ^ 2 * (|p.2.2| + 1) ^ 2 +
                4 * s * (|p.2.2| + 1) ^ 3 + |p.2.2| ^ 4 + 4 * |p.2.2| ^ 3 +
                5 * |p.2.2| ^ 2 + 4 * |p.2.2| + 1) := by ring
          rw [hexp]; linarith [ (by positivity : 0 ≤ 4 * s ^ 3 * (|p.2.2| + 1) +
            6 * s ^ 2 * (|p.2.2| + 1) ^ 2 + 4 * s * (|p.2.2| + 1) ^ 3 + |p.2.2| ^ 4 +
            4 * |p.2.2| ^ 3 + 5 * |p.2.2| ^ 2 + 4 * |p.2.2| + 1)]
        exact hsub4.trans hp4
      have hc1 : calibCutIn (ε n) p = 1 := Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (eps_sq_sub_pow_four_pos (hε0 n) (hε1 n))]; linarith)
      rw [calibCutoff, hc1, outerCylCutoff_eq_one_of_mem (hR_pos n) hu, one_mul, one_mul]
    exact le_of_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq.symm
  have hrhs_tend : Tendsto (fun n ↦ horizPerim G univ + ENNReal.ofReal
      (∫ p in G, horizNorm (horizGrad (calibCutoff (ε n)) p) ∂volume))
      atTop (𝓝 (horizPerim G univ)) := by
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_calibErr_zero hG_vol)
    rw [ENNReal.ofReal_zero] at hc
    simpa only [ε, add_zero, Function.comp_def] using
      (tendsto_const_nhds (x := horizPerim G univ)).add hc
  calc ∫⁻ p in G, ENNReal.ofReal (horizDiv U p) ∂volume
      ≤ ∫⁻ p in G, atTop.liminf (fun n ↦ ENNReal.ofReal (calibCutoff (ε n) p * horizDiv U p))
          ∂volume := lintegral_mono_ae hpt_lim
    _ ≤ atTop.liminf (fun n ↦ ∫⁻ p in G,
          ENNReal.ofReal (calibCutoff (ε n) p * horizDiv U p) ∂volume) :=
        lintegral_liminf_le' fun n ↦ (hcont_mul n).measurable.ennreal_ofReal.aemeasurable
    _ ≤ atTop.liminf (fun n ↦ horizPerim G univ + ENNReal.ofReal
          (∫ p in G, horizNorm (horizGrad (calibCutoff (ε n)) p) ∂volume)) :=
        liminf_le_liminf (Eventually.of_forall hstep)
    _ = horizPerim G univ := hrhs_tend.liminf_eq

/-- **Saturated horizontal calibration equality**: if `U` satisfies the horizontal calibration
hypotheses on `G` and every compactly supported horizontal test field `φ` satisfies
`ENNReal.ofReal (∫_G div_ℍ φ) ≤ ∫⁻_G ENNReal.ofReal (div_ℍ U)`, then
`P_ℍ(G) = ∫⁻_G ENNReal.ofReal (div_ℍ U)`. -/
theorem horizPerim_eq_lintegral_horizDiv {U : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hU_cd : ContDiffOn ℝ 1 U {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hU_norm : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizNorm (U p) ≤ 1)
    (hU_div : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → 0 ≤ horizDiv U p)
    {G : Set (ℝ × ℝ × ℝ)} (hG_meas : NullMeasurableSet G volume) (hG_vol : volume G < ⊤)
    (hsat : ∀ φ, IsHorizTestField univ φ →
      ENNReal.ofReal (∫ p in G, horizDiv φ p ∂volume) ≤
        ∫⁻ p in G, ENNReal.ofReal (horizDiv U p) ∂volume) :
    horizPerim G univ = ∫⁻ p in G, ENNReal.ofReal (horizDiv U p) ∂volume := by
  refine le_antisymm ?_ (lintegral_horizDiv_le_horizPerim hU_cd hU_norm hU_div hG_meas hG_vol)
  rw [horizPerim_eq_iSup hG_meas]
  exact iSup₂_le hsat

end GeneralCalibration

/-! ### 3. Half-Space Perimeter Contraction -/

section HalfSpaceContraction

private lemma outerCylCutoff_eq_one_on_tsupport {φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hφ : HasCompactSupport φ) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ p, φ p ≠ 0 → outerCylCutoff R p = 1 := by
  obtain ⟨B, hB⟩ := hφ.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  refine ⟨2 * |B| + 1, by positivity, fun R hR p hp ↦ ?_⟩
  have hmem : p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) B := hB (subset_tsupport φ hp)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h1 : p.1 ^ 2 ≤ |B| ^ 2 := by
    rw [← sq_abs p.1]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ (le_max_left _ _).trans hmem).trans (le_abs_self B)) 2
  have h2 : p.2.1 ^ 2 ≤ |B| ^ 2 := by
    rw [← sq_abs p.2.1]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans hmem).trans
        (le_abs_self B)) 2
  have h3 : p.2.2 ^ 2 ≤ |B| ^ 2 := by
    rw [← sq_abs p.2.2]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans hmem).trans
        (le_abs_self B)) 2
  have hp4 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |B| + 1) hR 4
  exact outerCylCutoff_eq_one_of_mem (lt_of_lt_of_le (by positivity) hR)
    (by nlinarith [abs_nonneg B, sq_nonneg |B|, sq_nonneg (p.1 ^ 2 + p.2.1 ^ 2)])

private lemma horizNorm_convex_combo_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u v : ℝ × ℝ}
    (hu : horizNorm u ≤ 1) (hv : horizNorm v ≤ 1) :
    horizNorm (t • u + (1 - t) • v) ≤ 1 := by
  refine (horizNorm_add_le _ _).trans ?_
  rw [horizNorm_smul, horizNorm_smul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [ht.1, ht.2, horizNorm_nonneg u, horizNorm_nonneg v]

private lemma horizPerim_inter_lt_le_of_field {E : Set (ℝ × ℝ × ℝ)}
    (hE_meas : NullMeasurableSet E volume) (hE_vol : volume E < ⊤)
    {coord : ℝ × ℝ × ℝ → ℝ} (hcoord : ContDiff ℝ 1 coord) (C : ℝ)
    (hfield : ∀ (φ : ℝ × ℝ × ℝ → ℝ × ℝ), IsHorizTestField univ φ →
      ∀ (R : ℝ), 0 < R → (∀ p, φ p ≠ 0 → outerCylCutoff R p = 1) →
      ∀ (ε : ℝ), 0 < ε →
        let η : ℝ × ℝ × ℝ → ℝ := fun p ↦ 1 - Real.smoothTransition ((coord p + ε) / ε)
        ∃ ν : ℝ × ℝ × ℝ → ℝ × ℝ,
          ContDiff ℝ 1 ν ∧ (∀ p, horizNorm (ν p) ≤ 1) ∧ (∀ p, horizDiv ν p = 0) ∧
          ∀ p, -(C * ε) ≤
            derivX η p * ((φ p).1 - outerCylCutoff R p * (ν p).1) +
            derivY η p * ((φ p).2 - outerCylCutoff R p * (ν p).2)) :
    horizPerim (E ∩ {p : ℝ × ℝ × ℝ | coord p < 0}) univ ≤ horizPerim E univ := by
  have hH_open : IsOpen {p : ℝ × ℝ × ℝ | coord p < 0} :=
    isOpen_lt hcoord.continuous continuous_const
  rw [horizPerim_eq_iSup (hE_meas.inter hH_open.measurableSet.nullMeasurableSet)]
  refine iSup₂_le fun φ hφ ↦ ?_
  obtain ⟨R₀, hR₀_pos, hR₀_eq⟩ := outerCylCutoff_eq_one_on_tsupport hφ.2.1
  have hstep_R : ∀ R ≥ R₀,
      ENNReal.ofReal (∫ p in E ∩ {p : ℝ × ℝ × ℝ | coord p < 0}, horizDiv φ p ∂volume) ≤
        horizPerim E univ + ENNReal.ofReal
          (∫ p in E, horizNorm (horizGrad (outerCylCutoff R) p) ∂volume) := fun R hR ↦ by
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    have hχ_cd := contDiff_outerCylCutoff R
    have hχ_supp := hasCompactSupport_outerCylCutoff hR_pos
    have herr_int : IntegrableOn (fun p ↦ horizNorm (horizGrad (outerCylCutoff R) p)) E volume :=
      (integrable_horizNorm_horizGrad_of_compactSupport hχ_cd hχ_supp).integrableOn
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let η : ℕ → ℝ × ℝ × ℝ → ℝ := fun n p ↦ 1 - Real.smoothTransition ((coord p + ε n) / ε n)
    have hη_Icc : ∀ n p, η n p ∈ Icc (0 : ℝ) 1 := fun n p ↦
      ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
        sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
    have hη_cd : ∀ n, ContDiff ℝ 1 (η n) := fun n ↦
      contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp
        ((hcoord.add contDiff_const).div_const _))
    have hη_lim : Tendsto (fun n ↦ ∫ p in E, η n p * horizDiv φ p ∂volume) atTop
        (𝓝 (∫ p in E ∩ {p : ℝ × ℝ × ℝ | coord p < 0}, horizDiv φ p ∂volume)) := by
      rw [← setIntegral_indicator hH_open.measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun p ↦ |horizDiv φ p|)
        (fun n ↦ ((hη_cd n).continuous.mul hφ.continuous_horizDiv).aestronglyMeasurable)
        hφ.integrable_horizDiv.abs.integrableOn
        (fun n ↦ Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_Icc n p).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hη_Icc n p).2)
        (Eventually.of_forall fun p ↦ ?_)
      by_cases hp : coord p < 0
      · rw [indicator_of_mem hp]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (neg_pos.mpr hp))] with n hn
        have h1 : η n p = 1 := by
          dsimp [η]; rw [Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by dsimp [ε]; linarith) (by dsimp [ε]; positivity)),
            sub_zero]
        rw [h1, one_mul]
      · rw [indicator_of_notMem hp]; push Not at hp
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        have h0 : η n p = 0 := by
          dsimp [η]; rw [Real.smoothTransition.one_of_one_le
            (by rw [le_div_iff₀ (by dsimp [ε]; positivity)]; linarith), sub_self]
        dsimp only; rw [h0, zero_mul]
    have hstep_n : ∀ n, ENNReal.ofReal (∫ p in E, η n p * horizDiv φ p ∂volume) ≤
        horizPerim E univ + ENNReal.ofReal
          ((∫ p in E, horizNorm (horizGrad (outerCylCutoff R) p) ∂volume) +
            C * ε n * (volume E).toReal) := fun n ↦ by
      have hε : 0 < ε n := by dsimp [ε]; positivity
      obtain ⟨ν, hν_cd, hν_norm, hν_div, htrans⟩ := hfield φ hφ R hR_pos (hR₀_eq R hR) (ε n) hε
      let Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦
        η n p • φ p + (1 - η n p) • (outerCylCutoff R p • ν p)
      have hΦ_test : IsHorizTestField univ Φ :=
        ⟨((hη_cd n).smul hφ.1).add ((contDiff_const.sub (hη_cd n)).smul (hχ_cd.smul hν_cd)),
          HasCompactSupport.of_support_subset_isCompact (hφ.2.1.union hχ_supp) fun p hp ↦ by
            by_contra hnot; rw [mem_union, not_or] at hnot
            exact hp (by simp [Φ, image_eq_zero_of_notMem_tsupport hnot.1,
              image_eq_zero_of_notMem_tsupport hnot.2]),
          subset_univ _, fun p ↦ horizNorm_convex_combo_le (hη_Icc n p) (hφ.2.2.2 p) (by
            rw [horizNorm_smul, abs_of_nonneg (outerCylCutoff_mem_Icc R p).1]
            exact (mul_le_mul (outerCylCutoff_mem_Icc R p).2 (hν_norm p) (horizNorm_nonneg _)
              zero_le_one).trans_eq (one_mul 1))⟩
      have hpt : ∀ p, η n p * horizDiv φ p ≤
          horizDiv Φ p + horizNorm (horizGrad (outerCylCutoff R) p) + C * ε n := fun p ↦ by
        have hdη := (hη_cd n).differentiable one_ne_zero p
        have hdφ := hφ.1.differentiable one_ne_zero p
        have hdχ := hχ_cd.differentiable one_ne_zero p
        have hdν := hν_cd.differentiable one_ne_zero p
        have hadd := horizDiv_add (φ := fun q ↦ η n q • φ q)
          (ψ := fun q ↦ (1 - η n q) • (outerCylCutoff R q • ν q))
          (hdη.smul hdφ) ((differentiableAt_const (1 : ℝ)).sub hdη |>.smul (hdχ.smul hdν))
        have h1 := horizDiv_smul hdη hdφ
        have h2 := horizDiv_smul (g := fun q ↦ 1 - η n q)
          (φ := fun q ↦ outerCylCutoff R q • ν q)
          ((differentiableAt_const (1 : ℝ)).sub hdη) (hdχ.smul hdν)
        have h3 := horizDiv_smul hdχ hdν; rw [hν_div p, mul_zero, add_zero] at h3
        have h4 : derivX (fun q ↦ 1 - η n q) p = -derivX (η n) p := by
          rw [derivX_def, derivX_def, show (fun q ↦ 1 - η n q) = (fun _ ↦ 1) - η n from rfl,
            ((differentiableAt_const (1 : ℝ)).hasFDerivAt.sub hdη.hasFDerivAt).fderiv]; simp
        have h5 : derivY (fun q ↦ 1 - η n q) p = -derivY (η n) p := by
          rw [derivY_def, derivY_def, show (fun q ↦ 1 - η n q) = (fun _ ↦ 1) - η n from rfl,
            ((differentiableAt_const (1 : ℝ)).hasFDerivAt.sub hdη.hasFDerivAt).fderiv]; simp
        have hdiv : horizDiv Φ p = η n p * horizDiv φ p +
            (derivX (η n) p * ((φ p).1 - outerCylCutoff R p * (ν p).1) +
              derivY (η n) p * ((φ p).2 - outerCylCutoff R p * (ν p).2)) +
            (1 - η n p) * (derivX (outerCylCutoff R) p * (ν p).1 +
              derivY (outerCylCutoff R) p * (ν p).2) := by
          change horizDiv (fun q ↦ η n q • φ q + (1 - η n q) • (outerCylCutoff R q • ν q)) p = _
          rw [hadd, h1, h2, h3, h4, h5]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have hneg : -(derivX (outerCylCutoff R) p * (ν p).1 +
            derivY (outerCylCutoff R) p * (ν p).2) ≤
            horizNorm (horizGrad (outerCylCutoff R) p) := by
          simpa [horizGrad_def] using (neg_le_abs _).trans
            ((abs_inner_le_horizNorm (horizGrad (outerCylCutoff R) p) (ν p)).trans
              (mul_le_of_le_one_right (horizNorm_nonneg _) (hν_norm p)))
        have herr : -(1 - η n p) * (derivX (outerCylCutoff R) p * (ν p).1 +
            derivY (outerCylCutoff R) p * (ν p).2) ≤
            horizNorm (horizGrad (outerCylCutoff R) p) := by
          nlinarith [sub_nonneg.mpr (hη_Icc n p).2, sub_le_self 1 (hη_Icc n p).1,
            horizNorm_nonneg (horizGrad (outerCylCutoff R) p)]
        linarith [htrans p]
      have hmain_int : IntegrableOn (fun p ↦ η n p * horizDiv φ p) E volume :=
        (((hη_cd n).continuous.mul hφ.continuous_horizDiv).integrable_of_hasCompactSupport
          hφ.hasCompactSupport_horizDiv.mul_left).integrableOn
      have hconst_int : IntegrableOn (fun _ : ℝ × ℝ × ℝ ↦ C * ε n) E volume :=
        integrableOn_const hE_vol.ne
      have hle_int : ∫ p in E, η n p * horizDiv φ p ∂volume ≤
          (∫ p in E, horizDiv Φ p ∂volume) +
            ((∫ p in E, horizNorm (horizGrad (outerCylCutoff R) p) ∂volume) +
              C * ε n * (volume E).toReal) := by
        have hI : ∫ p in E, (C * ε n) ∂volume = C * ε n * (volume E).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        have hsum := (integral_add (hΦ_test.integrable_horizDiv.integrableOn.add herr_int)
          hconst_int).trans (congrArg (· + _) (integral_add
            hΦ_test.integrable_horizDiv.integrableOn herr_int))
        have hmono := (integral_mono hmain_int
          ((hΦ_test.integrable_horizDiv.integrableOn.add herr_int).add hconst_int)
          hpt).trans_eq hsum
        linarith
      exact (ENNReal.ofReal_le_ofReal hle_int).trans <|
        ENNReal.ofReal_add_le.trans
          (add_le_add_left (ofReal_setIntegral_le_horizPerim hE_meas hΦ_test) _)
    have hrhs_n : Tendsto (fun n ↦ horizPerim E univ + ENNReal.ofReal
        ((∫ p in E, horizNorm (horizGrad (outerCylCutoff R) p) ∂volume) +
          C * ε n * (volume E).toReal))
        atTop (𝓝 (horizPerim E univ + ENNReal.ofReal
          (∫ p in E, horizNorm (horizGrad (outerCylCutoff R) p) ∂volume))) := by
      have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hadd := (tendsto_const_nhds (x :=
        ∫ p in E, horizNorm (horizGrad (outerCylCutoff R) p) ∂volume)).add
        (by simpa using (ht.const_mul C).mul_const (volume E).toReal)
      rw [add_zero] at hadd
      exact tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd)
    exact le_of_tendsto_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hη_lim)
      hrhs_n (Eventually.of_forall hstep_n)
  let Rseq : ℕ → ℝ := fun n ↦ R₀ + n
  have hrhs_tend : Tendsto (fun n ↦ horizPerim E univ + ENNReal.ofReal
      (∫ p in E, horizNorm (horizGrad (outerCylCutoff (Rseq n)) p) ∂volume))
      atTop (𝓝 (horizPerim E univ)) := by
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_outerCylErr_zero hE_vol (fun n ↦ by positivity)
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
    rw [ENNReal.ofReal_zero] at hc
    simpa [add_zero] using (tendsto_const_nhds (x := horizPerim E univ)).add hc
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦
    hstep_R (Rseq n) (by dsimp [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma horizPerim_inter_xNeg_le {E : Set (ℝ × ℝ × ℝ)}
    (hE_meas : NullMeasurableSet E volume) (hE_vol : volume E < ⊤) :
    horizPerim (E ∩ {p : ℝ × ℝ × ℝ | p.1 < 0}) univ ≤ horizPerim E univ := by
  refine horizPerim_inter_lt_le_of_field hE_meas hE_vol contDiff_fst 0
    fun φ hφ R _ hR_eq ε hε ↦ ⟨fun _ ↦ (1, 0), contDiff_const,
      fun _ ↦ by simp [horizNorm_def], fun p ↦ by rw [horizDiv_def, derivX_def, derivY_def]; simp,
      fun p ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition ((t + ε) / ε)
  have hg : Differentiable ℝ g := differentiable_const _ |>.sub
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp (by fun_prop))
  have hfdη : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ g q.1) p =
      (deriv g p.1) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) := by
    have hcomp := (hg p.1).hasDerivAt.hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    rw [show g ∘ Prod.fst = fun q : ℝ × ℝ × ℝ ↦ g q.1 from rfl] at hcomp; rw [hcomp.fderiv]
    exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
  have hdy : derivY (fun q : ℝ × ℝ × ℝ ↦ g q.1) p = 0 := by rw [derivY_def, hfdη]; simp [vecY_def]
  have hdx_le : derivX (fun q : ℝ × ℝ × ℝ ↦ g q.1) p ≤ 0 := by
    rw [derivX_def, hfdη]; simp only [smul_apply, ContinuousLinearMap.coe_fst', vecX_def,
      smul_eq_mul, mul_one]
    rw [show deriv g p.1 = -deriv Real.smoothTransition ((p.1 + ε) / ε) / ε by
      simpa [g, sub_neg_eq_add] using deriv_one_sub_smoothTransition_affine (-ε) ε p.1]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.smoothTransition.monotone.deriv_nonneg) hε.le
  have hφ1_le : (φ p).1 ≤ outerCylCutoff R p := by
    by_cases h0 : φ p = 0
    · rw [h0]; exact (outerCylCutoff_mem_Icc R p).1
    · rw [hR_eq p h0]
      have habs : |(φ p).1| ≤ horizNorm (φ p) := by
        rw [horizNorm_def, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (φ p).2])
      exact (le_abs_self _).trans (habs.trans (hφ.2.2.2 p))
  change -(0 * ε) ≤ derivX (fun q : ℝ × ℝ × ℝ ↦ g q.1) p * ((φ p).1 - outerCylCutoff R p * 1) +
    derivY (fun q : ℝ × ℝ × ℝ ↦ g q.1) p * ((φ p).2 - outerCylCutoff R p * 0)
  rw [hdy]; simp only [zero_mul, neg_zero, add_zero, mul_one]
  exact mul_nonneg_of_nonpos_of_nonpos hdx_le (sub_nonpos.mpr hφ1_le)

private lemma horizPerim_inter_zNeg_le {E : Set (ℝ × ℝ × ℝ)}
    (hE_meas : NullMeasurableSet E volume) (hE_vol : volume E < ⊤) :
    horizPerim (E ∩ {p : ℝ × ℝ × ℝ | p.2.2 < 0}) univ ≤ horizPerim E univ := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine horizPerim_inter_lt_le_of_field hE_meas hE_vol (contDiff_snd.comp contDiff_snd) (M / 2)
    fun φ hφ R _ hR_eq ε hε ↦ ?_
  let δ : ℝ := ε ^ 2
  have hδ : 0 < δ := sq_pos_of_pos hε
  let rad : ℝ × ℝ × ℝ → ℝ := fun p ↦ √(p.1 ^ 2 + p.2.1 ^ 2 + δ ^ 2)
  let ν : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2.1 / rad p, p.1 / rad p)
  have hrad_pos : ∀ p, 0 < rad p := fun p ↦ Real.sqrt_pos.mpr (by positivity)
  have hrad_cd : ContDiff ℝ 1 rad :=
    contDiff_iff_contDiffAt.mpr fun p ↦ (Real.contDiffAt_sqrt (by positivity)).comp p (by fun_prop)
  refine ⟨ν, ((contDiff_fst.comp contDiff_snd).neg.div hrad_cd fun p ↦ (hrad_pos p).ne').prodMk
      (contDiff_fst.div hrad_cd fun p ↦ (hrad_pos p).ne'),
    fun p ↦ by
      rw [horizNorm_def]; refine Real.sqrt_le_one.mpr ?_; dsimp [ν]
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos (hrad_pos p)),
        Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg δ],
    fun p ↦ by
      have h1raw := (hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
      have h2raw := (hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      have hquad : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) _ p := h1raw.add h2raw
      have hinv_raw := ((Real.hasDerivAt_sqrt
        (by positivity : p.1 ^ 2 + p.2.1 ^ 2 + δ ^ 2 ≠ 0)).inv
          (hrad_pos p).ne').hasFDerivAt.comp p (hquad.add_const (δ ^ 2))
      have hinv_s : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ (rad q)⁻¹) _ p := hinv_raw
      have hy_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ -q.2.1) _ p :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)).neg
      have hx_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) _ p :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)
      have hν1 := (hy_fd.mul hinv_s).fderiv; have hν2 := (hx_fd.mul hinv_s).fderiv
      rw [show ((fun q : ℝ × ℝ × ℝ ↦ -q.2.1) * fun q ↦ (rad q)⁻¹) = fun q ↦ (ν q).1 from
        funext fun q ↦ by simp [ν, div_eq_mul_inv]] at hν1
      rw [show ((fun q : ℝ × ℝ × ℝ ↦ q.1) * fun q ↦ (rad q)⁻¹) = fun q ↦ (ν q).2 from
        funext fun q ↦ by simp [ν, div_eq_mul_inv]] at hν2
      rw [horizDiv_def, derivX_def, derivY_def, hν1, hν2]
      simp [vecX_def, vecY_def, smul_eq_mul]; ring,
    fun p ↦ ?_⟩
  let gz : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition ((t + ε) / ε)
  have hgz : Differentiable ℝ gz := differentiable_const _ |>.sub
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp (by fun_prop))
  have hfdη : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ gz q.2.2) p =
      (deriv gz p.2.2) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
    have hcomp := (hgz p.2.2).hasDerivAt.hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [show gz ∘ ⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) = fun q : ℝ × ℝ × ℝ ↦ gz q.2.2 from rfl] at hcomp
    rw [hcomp.fderiv]; exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
  set dη := deriv gz p.2.2
  have hdη_eq : dη = -deriv Real.smoothTransition ((p.2.2 + ε) / ε) / ε := by
    simpa [dη, gz, sub_neg_eq_add] using deriv_one_sub_smoothTransition_affine (-ε) ε p.2.2
  have hdη_le : dη ≤ 0 := by
    rw [hdη_eq]; exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.smoothTransition.monotone.deriv_nonneg) hε.le
  have hdη_ge : -(M / ε) ≤ dη := by
    rw [hdη_eq, neg_div]
    linarith [div_le_div_of_nonneg_right
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM ((p.2.2 + ε) / ε))) hε.le]
  have hdot_le : (-p.2.1 / 2) * ((φ p).1 - outerCylCutoff R p * (ν p).1) +
      (p.1 / 2) * ((φ p).2 - outerCylCutoff R p * (ν p).2) ≤ δ / 2 := by
    have hν_dot : (-p.2.1 / 2) * (ν p).1 + (p.1 / 2) * (ν p).2 =
        (p.1 ^ 2 + p.2.1 ^ 2) / (2 * rad p) := by dsimp [ν]; field_simp [(hrad_pos p).ne']; ring
    by_cases h0 : φ p = 0
    · rw [h0]; simp only [Prod.fst_zero, Prod.snd_zero, zero_sub]
      have heq0 : (-p.2.1 / 2) * -(outerCylCutoff R p * (ν p).1) +
          (p.1 / 2) * -(outerCylCutoff R p * (ν p).2) =
          -outerCylCutoff R p * ((p.1 ^ 2 + p.2.1 ^ 2) / (2 * rad p)) := by
        linear_combination -outerCylCutoff R p * hν_dot
      have hnn := mul_nonneg (outerCylCutoff_mem_Icc R p).1
        (div_nonneg (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2) (by positivity : 0 ≤ 2 * rad p))
      linarith
    · rw [hR_eq p h0, one_mul, one_mul]
      have hcs : (-p.2.1 / 2) * (φ p).1 + (p.1 / 2) * (φ p).2 ≤ √(p.1 ^ 2 + p.2.1 ^ 2) / 2 := by
        have h1 := (le_abs_self _).trans ((abs_inner_le_horizNorm (-p.2.1 / 2, p.1 / 2)
          (φ p)).trans (mul_le_of_le_one_right (horizNorm_nonneg _) (hφ.2.2.2 p)))
        have h2 : horizNorm (-p.2.1 / 2, p.1 / 2) = √(p.1 ^ 2 + p.2.1 ^ 2) / 2 := by
          rw [horizNorm_def,
            show (-p.2.1 / 2) ^ 2 + (p.1 / 2) ^ 2 = (p.1 ^ 2 + p.2.1 ^ 2) / 4 by ring,
            Real.sqrt_div (by positivity), show √(4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
        rwa [h2] at h1
      have hgap : √(p.1 ^ 2 + p.2.1 ^ 2) - (p.1 ^ 2 + p.2.1 ^ 2) / rad p ≤ δ := by
        set s := √(p.1 ^ 2 + p.2.1 ^ 2)
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hs2 : s ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := Real.sq_sqrt (by positivity)
        have hrad_le : rad p ≤ s + δ := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ s + δ)]
          exact Real.sqrt_le_sqrt (by nlinarith [hs2])
        have hs_le_rad : s ≤ rad p := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        exact le_of_mul_le_mul_right
          (by rw [sub_mul, div_mul_cancel₀ _ (hrad_pos p).ne', ← hs2]; nlinarith) (hrad_pos p)
      have heq : (-p.2.1 / 2) * ((φ p).1 - (ν p).1) + (p.1 / 2) * ((φ p).2 - (ν p).2) =
          ((-p.2.1 / 2) * (φ p).1 + (p.1 / 2) * (φ p).2) - ((p.1 ^ 2 + p.2.1 ^ 2) / rad p) / 2 := by
        linear_combination -hν_dot
      linarith
  change -(M / 2 * ε) ≤
    derivX (fun q : ℝ × ℝ × ℝ ↦ gz q.2.2) p * ((φ p).1 - outerCylCutoff R p * (ν p).1) +
    derivY (fun q : ℝ × ℝ × ℝ ↦ gz q.2.2) p * ((φ p).2 - outerCylCutoff R p * (ν p).2)
  rw [derivX_def, derivY_def, hfdη]; simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', vecX_def, vecY_def, smul_eq_mul]
  have h1 := mul_le_mul_of_nonpos_left hdot_le hdη_le
  have h3 := mul_le_mul_of_nonneg_right hdη_ge (by positivity : 0 ≤ δ / 2)
  have h4 : -(M / ε) * (δ / 2) = -(M / 2 * ε) := by dsimp [δ]; field_simp [hε.ne']
  linarith

private def symmRefl (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, -p.2.1, -p.2.2)

private lemma horizPerim_image_symmRefl_univ (E : Set (ℝ × ℝ × ℝ)) :
    horizPerim (symmRefl '' E) univ = horizPerim E univ := by
  have hinv : ∀ p, symmRefl (symmRefl p) = p := fun p ↦ by simp [symmRefl]
  have hcdS : ContDiff ℝ 1 symmRefl := by unfold symmRefl; fun_prop
  let eR : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    ⟨⟨symmRefl, symmRefl, hinv, hinv⟩, hcdS.continuous.measurable, hcdS.continuous.measurable⟩
  have hmp : MeasurePreserving eR volume volume := by
    change MeasurePreserving symmRefl volume volume
    rw [show symmRefl = fun p : ℝ × ℝ × ℝ ↦ (id p.1, (-p.2.1, -p.2.2)) from rfl,
      Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod
      ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume))
  have hstep : ∀ S : Set (ℝ × ℝ × ℝ), horizPerim (symmRefl '' S) univ ≤ horizPerim S univ :=
    fun S ↦ by
      rw [horizPerim_def, horizVar_le_iff]; intro φ hφ
      let ψ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ ((φ (symmRefl p)).1, -(φ (symmRefl p)).2)
      have hψ_test : IsHorizTestField univ ψ :=
        ⟨(contDiff_fst.comp (hφ.1.comp hcdS)).prodMk (contDiff_snd.comp (hφ.1.comp hcdS)).neg,
          HasCompactSupport.of_support_subset_isCompact (hφ.2.1.image hcdS.continuous) fun p hp ↦
            ⟨symmRefl p, subset_tsupport φ fun h0 ↦ hp (by simp [ψ, h0]), hinv p⟩,
          subset_univ _, fun p ↦ by
            rw [show horizNorm (ψ p) = horizNorm (φ (symmRefl p)) by simp [ψ, horizNorm_def]]
            exact hφ.2.2.2 (symmRefl p)⟩
      have hdiv_eq : ∀ p, horizDiv ψ p = horizDiv φ (symmRefl p) := fun p ↦ by
        let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            (((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
              (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        have hL : (L : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) = symmRefl := by
          ext ⟨x, y, z⟩ <;> simp [L, symmRefl]
        have hLX : L (vecX p) = vecX (symmRefl p) := by ext <;> simp [L, vecX_def, symmRefl]; ring
        have hLY : L (vecY p) = -vecY (symmRefl p) := by ext <;> simp [L, vecY_def, symmRefl]
        have hdL : HasFDerivAt symmRefl L p := hL ▸ L.hasFDerivAt
        have hc1 := (((contDiff_fst.comp hφ.1).differentiable one_ne_zero
          (symmRefl p)).hasFDerivAt.comp p hdL).fderiv
        have hc2 := (((contDiff_snd.comp hφ.1).differentiable one_ne_zero
          (symmRefl p)).hasFDerivAt.comp p hdL).neg.fderiv
        rw [show ((Prod.fst ∘ φ) ∘ symmRefl) = fun q ↦ (ψ q).1 from rfl] at hc1
        rw [show (-(Prod.snd ∘ φ) ∘ symmRefl) = fun q ↦ (ψ q).2 from rfl] at hc2
        rw [horizDiv_def, horizDiv_def, derivX_def, derivY_def, derivX_def, derivY_def, hc1, hc2]
        simp only [ContinuousLinearMap.comp_apply, neg_apply, hLX, hLY, map_neg, neg_neg]; rfl
      have hint_eq : ∫ p, (symmRefl '' S).indicator (fun _ ↦ (1 : ℝ)) p * horizDiv φ p ∂volume =
          ∫ p, S.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv ψ p ∂volume := by
        have heq : (fun p ↦ S.indicator (fun _ ↦ (1 : ℝ)) p * horizDiv ψ p) =
            fun p ↦ (fun q ↦ (symmRefl '' S).indicator (fun _ ↦ (1 : ℝ)) q * horizDiv φ q)
              (eR p) := by
          ext p; dsimp [eR]; rw [hdiv_eq p]
          have hmem : symmRefl p ∈ symmRefl '' S ↔ p ∈ S :=
            (Function.Involutive.injective hinv).mem_set_image
          by_cases hp : p ∈ S
          · rw [indicator_of_mem hp, indicator_of_mem (hmem.mpr hp)]
          · rw [indicator_of_notMem hp, indicator_of_notMem (mt hmem.mp hp)]
        rw [heq]; exact (hmp.integral_comp' _).symm
      rw [hint_eq, horizPerim_def]; exact ofReal_integral_le_horizVar hψ_test
  refine le_antisymm (hstep E) ?_
  have hinvE : symmRefl '' (symmRefl '' E) = E := by rw [Set.image_image]; simp [hinv]
  simpa only [hinvE] using hstep (symmRefl '' E)

private lemma horizPerim_inter_halfSpace_of_equiv {E H H₀ : Set (ℝ × ℝ × ℝ)}
    (hE_meas : NullMeasurableSet E volume) (hE_vol : volume E < ⊤)
    (e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)) (he_mp : MeasurePreserving e volume volume)
    (he_perim : ∀ S, horizPerim (e '' S) univ = horizPerim S univ)
    (he_half : ∀ p, p ∈ H ↔ e p ∈ H₀)
    (hbase : ∀ S, NullMeasurableSet S volume → volume S < ⊤ →
      horizPerim (S ∩ H₀) univ ≤ horizPerim S univ) :
    horizPerim (E ∩ H) univ ≤ horizPerim E univ := by
  have himg_H : e '' (E ∩ H) = (e '' E) ∩ H₀ := by
    rw [image_inter e.injective]; congr 1; ext q
    refine ⟨by rintro ⟨p, hp, rfl⟩; exact (he_half p).mp hp, fun hq ↦
      ⟨e.symm q, (he_half (e.symm q)).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply q⟩⟩
  have hmeas_img : NullMeasurableSet (e '' E) volume := by
    rw [e.image_eq_preimage_symm]; exact hE_meas.preimage (he_mp.symm e).quasiMeasurePreserving
  have hvol_img : volume (e '' E) < ⊤ := by
    rw [e.image_eq_preimage_symm, (he_mp.symm e).measure_preimage_emb e.symm.measurableEmbedding]
    exact hE_vol
  rw [← he_perim (E ∩ H), himg_H, ← he_perim E]
  exact hbase (e '' E) hmeas_img hvol_img

/-- **Half-space perimeter contraction** (open half-spaces): intersecting a finite-volume
null-measurable set `E ⊆ ℝ³` with any Euclidean open half-space
`{p | a * p.1 + b * p.2.1 + c * p.2.2 < d}` does not increase its horizontal perimeter. -/
theorem horizPerim_inter_halfSpace_le {E : Set (ℝ × ℝ × ℝ)}
    (hE_meas : NullMeasurableSet E volume) (hE_vol : volume E < ⊤) (a b c d : ℝ) :
    horizPerim (E ∩ {p : ℝ × ℝ × ℝ | a * p.1 + b * p.2.1 + c * p.2.2 < d}) univ ≤
      horizPerim E univ := by
  let eLeft : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := fun g ↦
    ⟨⟨symmLeftMul g, symmLeftMul (symmInv g), symmLeftMul_inv_cancel g, symmLeftMul_cancel_inv g⟩,
      (contDiff_symmLeftMul (n := 0) g).continuous.measurable,
      (contDiff_symmLeftMul (n := 0) (symmInv g)).continuous.measurable⟩
  by_cases hc : c = 0
  · subst hc
    by_cases hab : a ^ 2 + b ^ 2 = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst ha; subst hb
      by_cases hd : 0 < d
      · rw [show {p : ℝ × ℝ × ℝ | 0 * p.1 + 0 * p.2.1 + 0 * p.2.2 < d} = univ by ext p; simp [hd],
          inter_univ]
      · rw [show {p : ℝ × ℝ × ℝ | 0 * p.1 + 0 * p.2.1 + 0 * p.2.2 < d} = ∅ by ext p; simp [hd],
          inter_empty, horizPerim_empty]; exact bot_le
    · set r := √(a ^ 2 + b ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab))
      have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have hratio : a / r ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr]
        have ha_le : |a| ≤ r := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
        exact ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp ha_le).2]⟩
      let θ : ℝ := if 0 ≤ -b then Real.arccos (a / r) else -Real.arccos (a / r)
      have hcos : Real.cos θ = a / r := by
        dsimp [θ]; split_ifs
        · exact Real.cos_arccos hratio.1 hratio.2
        · rw [Real.cos_neg, Real.cos_arccos hratio.1 hratio.2]
      have hsin : Real.sin θ = -b / r := by
        have hs : Real.sin (Real.arccos (a / r)) = |b| / r := by
          rw [Real.sin_arccos,
            show 1 - (a / r) ^ 2 = (b / r) ^ 2 by field_simp [hr.ne']; linarith [hr2],
            Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
        dsimp [θ]; split_ifs with hb
        · rw [hs, abs_of_nonpos (by linarith)]
        · push Not at hb; rw [Real.sin_neg, hs, abs_of_pos (by linarith), neg_div]
      have hcRot : ∀ α, Continuous (symmRot α) := fun α ↦ by
        rw [show symmRot α = fun p ↦ (Real.cos α * p.1 - Real.sin α * p.2.1,
          Real.sin α * p.1 + Real.cos α * p.2.1, p.2.2) from funext (symmRot_def α)]; fun_prop
      let eT : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
        (⟨⟨symmRot θ, symmRot (-θ), fun _ ↦ by simp, fun _ ↦ by simp⟩,
          (hcRot θ).measurable, (hcRot (-θ)).measurable⟩ : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)).trans
          (eLeft (-d / r, 0, 0))
      refine horizPerim_inter_halfSpace_of_equiv hE_meas hE_vol eT
        ((measurePreserving_symmLeftMul (-d / r, 0, 0)).comp (measurePreserving_symmRot θ))
        (fun S ↦ by
          have hcomp : eT '' S = symmLeftMul (-d / r, 0, 0) '' (symmRot θ '' S) := by
            change ((symmLeftMul (-d / r, 0, 0)) ∘ (symmRot θ)) '' S = _; exact image_comp _ _ S
          have huniv : symmRot θ '' (univ : Set (ℝ × ℝ × ℝ)) = univ :=
            eq_univ_of_forall fun q ↦ ⟨symmRot (-θ) q, trivial, by simp⟩
          calc horizPerim (eT '' S) univ
              = horizPerim (symmRot θ '' S) univ := by rw [hcomp, horizPerim_image_symmLeftMul_univ]
            _ = horizPerim (symmRot θ '' S) (symmRot θ '' univ) := by rw [huniv]
            _ = horizPerim S univ := horizPerim_image_symmRot θ S univ)
        (fun p ↦ by
          have h1 : (eT p).1 = (a * p.1 + b * p.2.1 - d) / r := by
            change (symmLeftMul (-d / r, 0, 0) (symmRot θ p)).1 = _
            rw [symmLeftMul_def, symmMul_fst, symmRot_fst, hcos, hsin]; ring
          change a * p.1 + b * p.2.1 + 0 * p.2.2 < d ↔ (eT p).1 < 0
          rw [h1, div_lt_iff₀ hr, zero_mul]; constructor <;> intro h <;> linarith)
        (fun _ hm hv ↦ horizPerim_inter_xNeg_le hm hv)
  · let g₀ : ℝ × ℝ × ℝ := (2 * (b / c), -2 * (a / c), -(d / c))
    have hL_z : ∀ p : ℝ × ℝ × ℝ,
        (symmLeftMul g₀ p).2.2 = (a * p.1 + b * p.2.1 + c * p.2.2 - d) / c := fun p ↦ by
      rw [symmLeftMul_def, symmMul_snd_snd]; dsimp [g₀]; field_simp [hc]; ring
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hcdR : Continuous symmRefl := by unfold symmRefl; fun_prop
      have hmpR : MeasurePreserving symmRefl volume volume := by
        rw [show symmRefl = fun p : ℝ × ℝ × ℝ ↦ (id p.1, (-p.2.1, -p.2.2)) from rfl,
          Measure.volume_eq_prod, Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).prod
          ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume))
      let eS : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := (eLeft g₀).trans
        ⟨⟨symmRefl, symmRefl, fun p ↦ by simp [symmRefl], fun p ↦ by simp [symmRefl]⟩,
          hcdR.measurable, hcdR.measurable⟩
      refine horizPerim_inter_halfSpace_of_equiv hE_meas hE_vol eS
        (hmpR.comp (measurePreserving_symmLeftMul g₀))
        (fun S ↦ by
          have hcomp : eS '' S = symmRefl '' (symmLeftMul g₀ '' S) := by
            change (symmRefl ∘ symmLeftMul g₀) '' S = _; exact image_comp _ _ S
          rw [hcomp, horizPerim_image_symmRefl_univ, horizPerim_image_symmLeftMul_univ])
        (fun p ↦ by
          change a * p.1 + b * p.2.1 + c * p.2.2 < d ↔ -(symmLeftMul g₀ p).2.2 < 0
          rw [hL_z p, neg_lt_zero]
          constructor <;> intro h
          · exact div_pos_of_neg_of_neg (sub_neg.mpr h) hc_neg
          · have h1 := mul_neg_of_pos_of_neg h hc_neg; rw [div_mul_cancel₀ _ hc] at h1; linarith)
        (fun _ hm hv ↦ horizPerim_inter_zNeg_le hm hv)
    · refine horizPerim_inter_halfSpace_of_equiv hE_meas hE_vol (eLeft g₀)
        (measurePreserving_symmLeftMul g₀) (horizPerim_image_symmLeftMul_univ g₀)
        (fun p ↦ by
          change a * p.1 + b * p.2.1 + c * p.2.2 < d ↔ (symmLeftMul g₀ p).2.2 < 0
          rw [hL_z p, div_lt_iff₀ hc_pos, zero_mul, sub_lt_zero])
        (fun _ hm hv ↦ horizPerim_inter_zNeg_le hm hv)

/-- **Half-space perimeter contraction** (closed half-spaces): intersecting a finite-volume
null-measurable set `E ⊆ ℝ³` with any Euclidean closed half-space
`{p | a * p.1 + b * p.2.1 + c * p.2.2 ≤ d}` does not increase its horizontal perimeter. -/
theorem horizPerim_inter_closedHalfSpace_le {E : Set (ℝ × ℝ × ℝ)}
    (hE_meas : NullMeasurableSet E volume) (hE_vol : volume E < ⊤) (a b c d : ℝ) :
    horizPerim (E ∩ {p : ℝ × ℝ × ℝ | a * p.1 + b * p.2.1 + c * p.2.2 ≤ d}) univ ≤
      horizPerim E univ := by
  let H : ℕ → Set (ℝ × ℝ × ℝ) := fun n ↦
    E ∩ {p : ℝ × ℝ × ℝ | a * p.1 + b * p.2.1 + c * p.2.2 < d + 1 / ((n : ℝ) + 1)}
  let F : Set (ℝ × ℝ × ℝ) := E ∩ {p : ℝ × ℝ × ℝ | a * p.1 + b * p.2.1 + c * p.2.2 ≤ d}
  have hH_meas : ∀ n, NullMeasurableSet (H n) volume := fun n ↦
    hE_meas.inter (isOpen_lt (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
  have hF_meas : NullMeasurableSet F volume :=
    hE_meas.inter (isClosed_le (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
  have hF_eq : F = ⋂ n : ℕ, H n := by
    ext p; simp only [F, H, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨hpE, hle⟩ n ↦ ⟨hpE, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩,
      fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [show a * p.1 + b * p.2.1 + c * p.2.2 < d + 1 / ((n : ℝ) + 1) from (h n).2]
  have hH_anti : Antitone H := fun m n hmn p ⟨hpE, hlt⟩ ↦
    ⟨hpE, by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      change a * p.1 + b * p.2.1 + c * p.2.2 < d + 1 / ((m : ℝ) + 1)
      linarith [show a * p.1 + b * p.2.1 + c * p.2.2 < d + 1 / ((n : ℝ) + 1) from hlt]⟩
  have hsd_tend : Tendsto (fun n ↦ volume (H n ∆ F)) atTop (𝓝 0) := by
    have hdiff : ∀ n, H n ∆ F = H n \ F := fun n ↦ by
      have hsub : F ⊆ H n := by rw [hF_eq]; exact iInter_subset H n
      rw [symmDiff_def, sdiff_eq_empty.mpr hsub, union_empty]
    simp_rw [hdiff]
    have ht := MeasureTheory.tendsto_measure_iInter_atTop (fun n ↦ (hH_meas n).diff hF_meas)
      (fun _ _ hmn ↦ sdiff_subset_sdiff_left (hH_anti hmn))
      ⟨0, ((measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt hE_vol).ne⟩
    have hempty : (⋂ n, H n \ F) = ∅ := by
      ext p; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      exact fun h ↦ (h 0).2 (hF_eq.symm ▸ mem_iInter.mpr fun n ↦ (h n).1)
    rwa [hempty, measure_empty] at ht
  refine (horizPerim_le_liminf hH_meas hF_meas fun K _ _ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsd_tend (fun _ ↦ bot_le)
      (fun _ ↦ measure_mono inter_subset_left)).trans
    ((liminf_le_liminf (Eventually.of_forall fun n : ℕ ↦
      horizPerim_inter_halfSpace_le hE_meas hE_vol a b c (d + 1 / ((n : ℝ) + 1)))).trans_eq
      (liminf_const _))

end HalfSpaceContraction

end Heisenberg

end
