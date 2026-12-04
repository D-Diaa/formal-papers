module

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Instances.Real

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite Topological Entropy of $C^1$ Maps and Continuous-to-Discrete Pressure Bridge

This module establishes two core prerequisites for the continuous-time variational principle:
1. Every $C^1$ map `f : M → M` on a finite-dimensional smooth manifold has finite topological
   entropy `coverEntropy f Λ < ⊤` on any compact forward-invariant subset `Λ ⊆ M`.
2. For any continuous flow `g : ℝ → M → M` preserving a compact nonempty subset `Λ ⊆ M`, any
   potential `ϕ` continuous on `Λ`, and finite time-`1` topological entropy
   `coverEntropy (g 1) Λ < ⊤`, the continuous-time Bowen topological pressure
   `flowTopologicalPressure g Λ ϕ` equals the real value of the discrete Bowen–Walters topological
   pressure `(topologicalPressure f Φ Set.univ).toReal` of the restricted time-`1` map `f` and
   integrated potential `Φ(x) = ∫ t in 0..1, ϕ(g^t(x))` on `↥Λ`.

## Main declarations
- `Dynamics.coverEntropy_lt_top_of_contMDiff_one`
- `Dynamics.coverEntropy_restrict_eq`
- `Dynamics.flowTopologicalPressure_eq_toReal_topologicalPressure`
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function MeasureTheory Set UniformSpace
open scoped ContDiff Manifold NNReal SetRel Topology Uniformity

namespace Dynamics

/-! ### Part 1: Finite Topological Entropy of $C^1$ Maps on Compact Invariant Subsets -/

section FiniteEntropyC1

/-- Grid pigeonhole bound in `Fin d → ℝ`: any finite set `s` contained in `[-R, R]^d` whose
distinct points have pairwise `dist ≥ η > 0` has cardinality at most `(⌊2 R / η⌋₊ + 1)^d`. -/
private lemma card_le_box_grid {d : ℕ} {R η : ℝ} (hη : 0 < η)
    {s : Finset (Fin d → ℝ)} (hs_box : ∀ x ∈ s, ∀ i : Fin d, |x i| ≤ R)
    (hs_sep : (s : Set (Fin d → ℝ)).Pairwise fun x y ↦ η ≤ dist x y) :
    s.card ≤ (Nat.floor (2 * R / η) + 1) ^ d := by
  let M : ℕ := Nat.floor (2 * R / η) + 1
  let cell : (Fin d → ℝ) → (Fin d → Fin M) := fun x i ↦
    ⟨min (Nat.floor ((x i + R) / η)) (M - 1), by omega⟩
  have hcell_val : ∀ x ∈ s, ∀ i : Fin d,
      (cell x i : ℕ) = Nat.floor ((x i + R) / η) := fun x hx i ↦ by
    have hle : (x i + R) / η ≤ 2 * R / η := by
      have hxR : x i ≤ R := (abs_le.mp (hs_box x hx i)).2
      exact div_le_div_of_nonneg_right (by linarith) hη.le
    have hfl : Nat.floor ((x i + R) / η) ≤ Nat.floor (2 * R / η) := Nat.floor_mono hle
    dsimp [cell, M]
    exact min_eq_left (by omega)
  have hinj : Set.InjOn cell (s : Set (Fin d → ℝ)) := fun x hx y hy hxy ↦ by
    by_contra hne
    have hge : η ≤ dist x y := hs_sep hx hy hne
    have hlt : dist x y < η := by
      rw [dist_pi_lt_iff hη]
      intro i
      have hsame : Nat.floor ((x i + R) / η) = Nat.floor ((y i + R) / η) := by
        have hci := congrArg (fun f : Fin d → Fin M ↦ (f i : ℕ)) hxy
        rwa [hcell_val x hx i, hcell_val y hy i] at hci
      have hxnn : 0 ≤ (x i + R) / η :=
        div_nonneg (by linarith [(abs_le.mp (hs_box x hx i)).1]) hη.le
      have hynn : 0 ≤ (y i + R) / η :=
        div_nonneg (by linarith [(abs_le.mp (hs_box y hy i)).1]) hη.le
      have hx1 := Nat.floor_le hxnn
      have hx2 := Nat.lt_floor_add_one ((x i + R) / η)
      have hy1 := Nat.floor_le hynn
      have hy2 := Nat.lt_floor_add_one ((y i + R) / η)
      rw [hsame] at hx1 hx2
      have hdiff : |(x i + R) / η - (y i + R) / η| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hdiv : (x i + R) / η - (y i + R) / η = (x i - y i) / η := by ring
      rw [hdiv, abs_div, abs_of_pos hη, div_lt_one hη] at hdiff
      simpa [Real.dist_eq] using hdiff
    exact hge.not_gt hlt
  calc s.card
      = (s.image cell).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin d → Fin M) := Finset.card_le_univ _
    _ = M ^ d := by simp

/-- Every `C^1` map `f : M → M` on a finite-dimensional smooth manifold has finite topological
entropy on any compact forward-invariant subset `Λ ⊆ M`. -/
theorem coverEntropy_lt_top_of_contMDiff_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f)
    {Λ : Set M} (hΛ : IsCompact Λ) (hmaps : MapsTo f Λ Λ) :
    coverEntropy f Λ < ⊤ := by
  classical
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ_ne
  · simp
  have hf_cont : Continuous f := hf.continuous
  -- Step 1: Cover `Λ` by finitely many compact chart balls `K_i ⊆ e_i.source`.
  have hchart_ball : ∀ x : M, ∃ r > 0,
      Metric.closedBall (chartAt E x x) r ⊆ (chartAt E x).target := fun x ↦ by
    have hmem : chartAt E x x ∈ (chartAt E x).target :=
      (chartAt E x).map_source (mem_chart_source E x)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt E x).open_target _ hmem
    exact ⟨r / 2, half_pos hr,
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose rad hrad_pos hrad_sub using hchart_ball
  let U : M → Set M := fun x ↦
    (chartAt E x).source ∩ (chartAt E x) ⁻¹' Metric.ball (chartAt E x x) (rad x)
  have hU_open : ∀ x : M, IsOpen (U x) := fun x ↦
    (chartAt E x).continuousOn.isOpen_inter_preimage (chartAt E x).open_source Metric.isOpen_ball
  have hU_mem : ∀ x : M, x ∈ U x := fun x ↦
    ⟨mem_chart_source E x, Metric.mem_ball_self (hrad_pos x)⟩
  obtain ⟨pts, _, hpts_fin, hpts_cov⟩ := hΛ.elim_finite_subcover_image
    (fun x _ ↦ hU_open x) (fun x hx ↦ mem_biUnion hx (hU_mem x))
  let Fpts : Finset M := hpts_fin.toFinset
  have hFpts_ne : Fpts.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΛ_ne
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hpts_cov hx₀)
    exact ⟨y, hpts_fin.mem_toFinset.mpr hy⟩
  let m : ℕ := Fpts.card
  have hm_pos : 0 < m := hFpts_ne.card_pos
  let enum : Fin m ≃ Fpts := (Fintype.equivFinOfCardEq (Fintype.card_coe Fpts)).symm
  let e : Fin m → OpenPartialHomeomorph M E := fun i ↦ chartAt E (enum i).1
  let Bbar : Fin m → Set E := fun i ↦ Metric.closedBall (e i (enum i).1) (rad (enum i).1)
  let K : Fin m → Set M := fun i ↦ (e i).symm '' Bbar i
  have hBbar_comp : ∀ i : Fin m, IsCompact (Bbar i) := fun i ↦ isCompact_closedBall _ _
  have hBbar_sub : ∀ i : Fin m, Bbar i ⊆ (e i).target := fun i ↦ hrad_sub (enum i).1
  have hK_sub_source : ∀ i : Fin m, K i ⊆ (e i).source := fun i ↦ by
    rintro _ ⟨z, hz, rfl⟩
    exact (e i).map_target (hBbar_sub i hz)
  have hK_comp : ∀ i : Fin m, IsCompact (K i) := fun i ↦
    (hBbar_comp i).image_of_continuousOn ((e i).continuousOn_symm.mono (hBbar_sub i))
  have hK_cov : ∀ x ∈ Λ, ∃ i : Fin m, x ∈ K i := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hpts_cov hx)
    let i : Fin m := enum.symm ⟨y, hpts_fin.mem_toFinset.mpr hy⟩
    refine ⟨i, e i x, ?_, (e i).left_inv ?_⟩
    · have hiy : (enum i).1 = y := by simp [i]
      have hball : e i x ∈ Metric.ball (e i (enum i).1) (rad (enum i).1) := by
        simpa [e, hiy] using hxy.2
      exact Metric.ball_subset_closedBall hball
    · have hiy : (enum i).1 = y := by simp [i]
      simpa [e, hiy] using hxy.1
  -- Step 2: Uniform Lipschitz constant `L ≥ 2` for all chart transitions `e j ∘ f ∘ (e i).symm`
  -- on the compact sets `C i j = e i '' (K i ∩ Λ ∩ f ⁻¹' (K j))`.
  let S : Fin m → Fin m → Set M := fun i j ↦ (K i ∩ Λ) ∩ f ⁻¹' (K j)
  let C : Fin m → Fin m → Set E := fun i j ↦ e i '' S i j
  have hS_comp : ∀ i j : Fin m, IsCompact (S i j) := fun i j ↦
    ((hK_comp i).inter hΛ).inter_right ((hK_comp j).isClosed.preimage hf_cont)
  have hC_comp : ∀ i j : Fin m, IsCompact (C i j) := fun i j ↦
    (hS_comp i j).image_of_continuousOn
      ((e i).continuousOn.mono fun x hx ↦ hK_sub_source i hx.1.1)
  have hlip_pair : ∀ i j : Fin m, ∃ Lij : ℝ≥0,
      LipschitzOnWith Lij (e j ∘ f ∘ (e i).symm) (C i j) := fun i j ↦ by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hC_comp i j) fun z hz ↦ ?_
    obtain ⟨y, hyS, rfl⟩ := hz
    have hy_src : y ∈ (e i).source := hK_sub_source i hyS.1.1
    have hfy_src : f y ∈ (e j).source := hK_sub_source j hyS.2
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (e j) (f y) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ((⊤ : ℕ∞) : ℕ∞ω)) (x := (enum j).1)).contMDiffAt
        ((e j).open_source.mem_nhds hfy_src)).of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (e i).symm (e i y) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ((⊤ : ℕ∞) : ℕ∞ω))
        (x := (enum i).1)).contMDiffAt
        ((e i).open_target.mem_nhds ((e i).map_source hy_src))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hinv : (e i).symm (e i y) = y := (e i).left_inv hy_src
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (e j ∘ f ∘ (e i).symm) (e i y) := by
      have hf2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (f ∘ (e i).symm) (e i y) := by
        simpa [hinv] using (hf ((e i).symm (e i y))).comp (e i y) h2
      have h1' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (e j) ((f ∘ (e i).symm) (e i y)) := by
        simpa [Function.comp_apply, hinv] using h1
      exact h1'.comp (e i y) hf2
    have hcd : ContDiffAt ℝ 1 (e j ∘ f ∘ (e i).symm) (e i y) :=
      contMDiffAt_iff_contDiffAt.mp hcomp
    obtain ⟨Kloc, t, ht, hKloc⟩ := hcd.exists_lipschitzOnWith
    exact ⟨Kloc, t, nhdsWithin_le_nhds ht, hKloc⟩
  choose Lpair hLpair using hlip_pair
  let Lnn : ℝ≥0 := max 2 (Finset.univ.sup fun p : Fin m × Fin m ↦ Lpair p.1 p.2)
  let L : ℝ := (Lnn : ℝ)
  have hL_ge : (2 : ℝ) ≤ L := by exact_mod_cast le_max_left (2 : ℝ≥0) _
  have hL_pos : 0 < L := by linarith
  have hL_lip : ∀ i j : Fin m, LipschitzOnWith Lnn (e j ∘ f ∘ (e i).symm) (C i j) :=
    fun i j ↦ (hLpair i j).weaken
      ((Finset.le_sup (f := fun p : Fin m × Fin m ↦ Lpair p.1 p.2)
        (Finset.mem_univ (i, j))).trans (le_max_right _ _))
  -- Step 3: Equivalence of norms `E ≃L[ℝ] (Fin d → ℝ)` and uniform box radius `R` for all `Bbar i`.
  let d : ℕ := Module.finrank ℝ E
  let φE : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨c_norm, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z : E, ‖z‖ ≤ c * ‖φE z‖ := by
    let c0 : ℝ := max ‖(φE.symm : (Fin d → ℝ) →L[ℝ] E)‖ 1
    refine ⟨c0, by positivity, fun z ↦ ?_⟩
    calc ‖z‖ = ‖(φE.symm : (Fin d → ℝ) →L[ℝ] E) (φE z)‖ := by simp
      _ ≤ ‖(φE.symm : (Fin d → ℝ) →L[ℝ] E)‖ * ‖φE z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ c0 * ‖φE z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hBbar_bdd : ∀ i : Fin m, ∃ Ri : ℝ, 0 ≤ Ri ∧ ∀ z ∈ Bbar i, ∀ a : Fin d, |φE z a| ≤ Ri :=
    fun i ↦ by
      obtain ⟨Ri, hRi⟩ := (isBounded_iff_forall_norm_le.mp
        ((hBbar_comp i).image φE.continuous).isBounded)
      refine ⟨max Ri 0, le_max_right _ _, fun z hz a ↦ ?_⟩
      exact (norm_le_pi_norm (φE z) a).trans
        ((hRi (φE z) (mem_image_of_mem φE hz)).trans (le_max_left _ _))
  choose Rvec hRvec_nn hRvec using hBbar_bdd
  let R : ℝ := Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ Rvec
  have hR_nn : 0 ≤ R := (hRvec_nn ⟨0, hm_pos⟩).trans (Finset.le_sup' Rvec (Finset.mem_univ _))
  have hR_box : ∀ i : Fin m, ∀ z ∈ Bbar i, ∀ a : Fin d, |φE z a| ≤ R := fun i z hz a ↦
    (hRvec i z hz a).trans (Finset.le_sup' Rvec (Finset.mem_univ i))
  -- Step 4: Bound `coverEntropy f Λ` using `coverEntropy_eq_sSup_metricSep`.
  let base : ℝ≥0 := ⟨(m : ℝ) * L ^ d, by positivity⟩
  suffices hle_ent : coverEntropy f Λ ≤ ENNReal.log (base : ℝ≥0∞) by
    exact hle_ent.trans_lt (ENNReal.log_lt_top_iff.mpr ENNReal.coe_lt_top)
  rw [coverEntropy_eq_sSup_metricSep, sSup_image]
  refine iSup₂_le fun ε hε ↦ ?_
  -- Uniform continuity of `(e i).symm` on `Bbar i` gives a scale `ρ > 0`.
  have huc_i : ∀ i : Fin m, ∃ ρi > 0,
      ∀ z₁ ∈ Bbar i, ∀ z₂ ∈ Bbar i, dist z₁ z₂ < ρi → dist ((e i).symm z₁) ((e i).symm z₂) < ε :=
    fun i ↦ Metric.uniformContinuousOn_iff.mp
      ((hBbar_comp i).uniformContinuousOn_of_continuous
        ((e i).continuousOn_symm.mono (hBbar_sub i))) ε hε
  choose ρvec hρvec_pos hρvec using huc_i
  let ρ : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ ρvec
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρvec_pos i
  have hρ_uc : ∀ i : Fin m, ∀ x ∈ K i, ∀ y ∈ K i,
      dist (e i x) (e i y) < ρ → dist x y < ε := fun i x hx y hy hdist ↦ by
    rcases hx with ⟨zx, hzx, rfl⟩
    rcases hy with ⟨zy, hzy, rfl⟩
    have hzx' : e i ((e i).symm zx) = zx := (e i).right_inv (hBbar_sub i hzx)
    have hzy' : e i ((e i).symm zy) = zy := (e i).right_inv (hBbar_sub i hzy)
    rw [hzx', hzy'] at hdist
    exact hρvec i zx hzx zy hzy (hdist.trans_le (Finset.inf'_le ρvec (Finset.mem_univ i)))
  -- Constant factor `C₀` depending on `R, c_norm, ρ, d` (independent of `n`).
  let A : ℝ := 2 * R * c_norm / ρ + 1
  have hA_ge : (1 : ℝ) ≤ A := by
    have hnn : 0 ≤ 2 * R * c_norm / ρ := by positivity
    linarith
  let C0_nn : ℝ≥0 := ⟨A ^ d, by positivity⟩
  have hcard_bound : ∀ n : ℕ, (metricSepMaxcard f Λ n ε : ℝ≥0∞) ≤
      (C0_nn : ℝ≥0∞) * (base : ℝ≥0∞) ^ n := fun n ↦ by
    rcases eq_zero_or_pos n with rfl | hn_pos
    · have hle_enat : metricSepMaxcard f Λ 0 ε ≤ 1 := by
        rw [metricSepMaxcard_def]
        refine iSup₂_le fun s hs ↦ ?_
        exact_mod_cast card_le_one_of_isMetricSeparated_zero hs
      have hC0_ge1 : (1 : ℝ≥0∞) ≤ (C0_nn : ℝ≥0∞) := by
        exact_mod_cast (one_le_pow₀ hA_ge : (1 : ℝ) ≤ A ^ d)
      rw [pow_zero, mul_one]
      exact (ENat.toENNReal_mono hle_enat).trans (by simpa using hC0_ge1)
    · let B_nat : ℕ := Nat.floor ((C0_nn : ℝ) * (base : ℝ) ^ n)
      suffices hcard_le_B : ∀ (s : Finset M), IsMetricSeparated f Λ n ε s → s.card ≤ B_nat by
        have hle_enat : metricSepMaxcard f Λ n ε ≤ (B_nat : ℕ∞) := by
          rw [metricSepMaxcard_def]
          exact iSup₂_le fun s hs ↦ Nat.cast_le.mpr (hcard_le_B s hs)
        have hB_le : (B_nat : ℝ≥0) ≤ C0_nn * base ^ n := by
          exact_mod_cast Nat.floor_le (by positivity : 0 ≤ (C0_nn : ℝ) * (base : ℝ) ^ n)
        exact (ENat.toENNReal_mono hle_enat).trans (by simpa using ENNReal.coe_le_coe.mpr hB_le)
      intro s hs
      -- Assign an itinerary `itin x : Fin n → Fin m` to every `x ∈ s`.
      have hitin_ex : ∀ x : M, ∀ k : Fin n,
          ∃ i : Fin m, x ∈ Λ → f^[k.1] x ∈ K i := fun x k ↦ by
        by_cases hx : x ∈ Λ
        · obtain ⟨i, hi⟩ := hK_cov (f^[k.1] x) (hmaps.iterate k.1 hx)
          exact ⟨i, fun _ ↦ hi⟩
        · exact ⟨⟨0, hm_pos⟩, fun h ↦ False.elim (hx h)⟩
      let itin : M → (Fin n → Fin m) := fun x k ↦ (hitin_ex x k).choose
      have hitin_mem : ∀ x ∈ s, ∀ k : Fin n, f^[k.1] x ∈ K (itin x k) :=
        fun x hx k ↦ (hitin_ex x k).choose_spec (hs.1 hx)
      let η : ℝ := ρ / (c_norm * L ^ n)
      have hη_pos : 0 < η := div_pos hρ_pos (mul_pos hc_pos (pow_pos hL_pos n))
      have hfiber_card : ∀ w : Fin n → Fin m,
          (s.filter fun x ↦ itin x = w).card ≤ (Nat.floor (2 * R / η) + 1) ^ d := fun w ↦ by
        let sw : Finset M := s.filter fun x ↦ itin x = w
        let i0 : Fin m := w ⟨0, hn_pos⟩
        let gmap : M → (Fin d → ℝ) := fun x ↦ φE (e i0 x)
        have hstep_dist : ∀ x ∈ sw, ∀ y ∈ sw, ∀ k : ℕ, (hk : k < n) →
            dist (e (w ⟨k, hk⟩) (f^[k] x)) (e (w ⟨k, hk⟩) (f^[k] y)) ≤
              L ^ k * dist (e i0 x) (e i0 y) := by
          intro x hx y hy k
          induction k with
          | zero => intro _; simp [i0]
          | succ k ih =>
            intro hk
            have hk' : k < n := Nat.lt_of_succ_lt hk
            have hx_s : x ∈ s := (Finset.mem_filter.mp hx).1
            have hy_s : y ∈ s := (Finset.mem_filter.mp hy).1
            have hx_w : itin x = w := (Finset.mem_filter.mp hx).2
            have hy_w : itin y = w := (Finset.mem_filter.mp hy).2
            have hxk : f^[k] x ∈ K (w ⟨k, hk'⟩) := by
              rw [← hx_w]; exact hitin_mem x hx_s ⟨k, hk'⟩
            have hyk : f^[k] y ∈ K (w ⟨k, hk'⟩) := by
              rw [← hy_w]; exact hitin_mem y hy_s ⟨k, hk'⟩
            have hxk1 : f (f^[k] x) ∈ K (w ⟨k + 1, hk⟩) := by
              rw [← Function.iterate_succ_apply' f k x, ← hx_w]; exact hitin_mem x hx_s ⟨k + 1, hk⟩
            have hyk1 : f (f^[k] y) ∈ K (w ⟨k + 1, hk⟩) := by
              rw [← Function.iterate_succ_apply' f k y, ← hy_w]; exact hitin_mem y hy_s ⟨k + 1, hk⟩
            have hxS : f^[k] x ∈ S (w ⟨k, hk'⟩) (w ⟨k + 1, hk⟩) :=
              ⟨⟨hxk, hmaps.iterate k (hs.1 hx_s)⟩, hxk1⟩
            have hyS : f^[k] y ∈ S (w ⟨k, hk'⟩) (w ⟨k + 1, hk⟩) :=
              ⟨⟨hyk, hmaps.iterate k (hs.1 hy_s)⟩, hyk1⟩
            have hxC : e (w ⟨k, hk'⟩) (f^[k] x) ∈ C (w ⟨k, hk'⟩) (w ⟨k + 1, hk⟩) :=
              mem_image_of_mem _ hxS
            have hyC : e (w ⟨k, hk'⟩) (f^[k] y) ∈ C (w ⟨k, hk'⟩) (w ⟨k + 1, hk⟩) :=
              mem_image_of_mem _ hyS
            have hinvx : (e (w ⟨k, hk'⟩)).symm (e (w ⟨k, hk'⟩) (f^[k] x)) = f^[k] x :=
              (e (w ⟨k, hk'⟩)).left_inv (hK_sub_source _ hxk)
            have hinvy : (e (w ⟨k, hk'⟩)).symm (e (w ⟨k, hk'⟩) (f^[k] y)) = f^[k] y :=
              (e (w ⟨k, hk'⟩)).left_inv (hK_sub_source _ hyk)
            have hlip := (hL_lip (w ⟨k, hk'⟩) (w ⟨k + 1, hk⟩)).dist_le_mul _ hxC _ hyC
            simp only [Function.comp_apply, hinvx, hinvy, ← Function.iterate_succ_apply'] at hlip
            calc dist (e (w ⟨k + 1, hk⟩) (f^[k + 1] x)) (e (w ⟨k + 1, hk⟩) (f^[k + 1] y))
                ≤ L * dist (e (w ⟨k, hk'⟩) (f^[k] x)) (e (w ⟨k, hk'⟩) (f^[k] y)) := hlip
              _ ≤ L * (L ^ k * dist (e i0 x) (e i0 y)) :=
                  mul_le_mul_of_nonneg_left (ih hk') hL_pos.le
              _ = L ^ (k + 1) * dist (e i0 x) (e i0 y) := by rw [pow_succ', mul_assoc]
        have hsep_img : ∀ x ∈ sw, ∀ y ∈ sw, x ≠ y → η ≤ dist (gmap x) (gmap y) := by
          intro x hx y hy hne
          by_contra hlt
          push Not at hlt
          have hx_s : x ∈ s := (Finset.mem_filter.mp hx).1
          have hy_s : y ∈ s := (Finset.mem_filter.mp hy).1
          have hx_w : itin x = w := (Finset.mem_filter.mp hx).2
          have hy_w : itin y = w := (Finset.mem_filter.mp hy).2
          obtain ⟨k, hk, hge⟩ := hs.2 hx_s hy_s hne
          have hdist0 : dist (e i0 x) (e i0 y) < ρ / L ^ n := by
            have hnorm : dist (e i0 x) (e i0 y) ≤ c_norm * dist (gmap x) (gmap y) := by
              simpa [gmap, dist_eq_norm, map_sub] using hc_le (e i0 x - e i0 y)
            calc dist (e i0 x) (e i0 y)
                ≤ c_norm * dist (gmap x) (gmap y) := hnorm
              _ < c_norm * η := mul_lt_mul_of_pos_left hlt hc_pos
              _ = ρ / L ^ n := by dsimp [η]; field_simp [hc_pos.ne', (pow_pos hL_pos n).ne']
          have hdistk : dist (e (w ⟨k, hk⟩) (f^[k] x)) (e (w ⟨k, hk⟩) (f^[k] y)) < ρ := by
            calc dist (e (w ⟨k, hk⟩) (f^[k] x)) (e (w ⟨k, hk⟩) (f^[k] y))
                ≤ L ^ k * dist (e i0 x) (e i0 y) := hstep_dist x hx y hy k hk
              _ ≤ L ^ n * dist (e i0 x) (e i0 y) :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ (by linarith) hk.le) dist_nonneg
              _ < L ^ n * (ρ / L ^ n) := mul_lt_mul_of_pos_left hdist0 (pow_pos hL_pos n)
              _ = ρ := mul_div_cancel₀ ρ (pow_pos hL_pos n).ne'
          have hxk : f^[k] x ∈ K (w ⟨k, hk⟩) := by
            rw [← hx_w]; exact hitin_mem x hx_s ⟨k, hk⟩
          have hyk : f^[k] y ∈ K (w ⟨k, hk⟩) := by
            rw [← hy_w]; exact hitin_mem y hy_s ⟨k, hk⟩
          exact hge.not_gt (hρ_uc (w ⟨k, hk⟩) (f^[k] x) hxk (f^[k] y) hyk hdistk)
        have hinj : Set.InjOn gmap (sw : Set M) := fun x hx y hy hxy ↦ by
          by_contra hne
          have hge := hsep_img x hx y hy hne
          rw [hxy, dist_self] at hge
          exact hge.not_gt hη_pos
        have hbox : ∀ v ∈ sw.image gmap, ∀ a : Fin d, |v a| ≤ R := by
          intro v hv a
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          have hx_s : x ∈ s := (Finset.mem_filter.mp hx).1
          have hx_w : itin x = w := (Finset.mem_filter.mp hx).2
          have hxK : x ∈ K i0 := by
            have := hitin_mem x hx_s ⟨0, hn_pos⟩
            simpa [hx_w, i0] using this
          rcases hxK with ⟨zx, hzx, hzx_eq⟩
          have heq : e i0 x = zx := by rw [← hzx_eq]; exact (e i0).right_inv (hBbar_sub i0 hzx)
          rw [show gmap x = φE zx by simp [gmap, heq]]
          exact hR_box i0 zx hzx a
        have hpair : ((sw.image gmap : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)).Pairwise
            fun u v ↦ η ≤ dist u v := by
          intro u hu v hv huv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
          exact hsep_img x hx y hy (fun hxy ↦ huv (congrArg gmap hxy))
        calc sw.card
            = (sw.image gmap).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Nat.floor (2 * R / η) + 1) ^ d := card_le_box_grid hη_pos hbox hpair
      have hcard_sum : s.card ≤ m ^ n * (Nat.floor (2 * R / η) + 1) ^ d := by
        calc s.card
            = ∑ w : Fin n → Fin m, (s.filter fun x ↦ itin x = w).card :=
              Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
          _ ≤ ∑ _w : Fin n → Fin m, (Nat.floor (2 * R / η) + 1) ^ d :=
              Finset.sum_le_sum fun w _ ↦ hfiber_card w
          _ = m ^ n * (Nat.floor (2 * R / η) + 1) ^ d := by
              simp [m]
      have hfl_le : ((Nat.floor (2 * R / η) + 1 : ℕ) : ℝ) ≤ A * L ^ n := by
        have h1 : (Nat.floor (2 * R / η) : ℝ) ≤ 2 * R / η :=
          Nat.floor_le (div_nonneg (by positivity) hη_pos.le)
        have h2 : 2 * R / η = (2 * R * c_norm / ρ) * L ^ n := by
          dsimp [η]; field_simp [hρ_pos.ne', hc_pos.ne', (pow_pos hL_pos n).ne']
        have hLn : (1 : ℝ) ≤ L ^ n := one_le_pow₀ (by linarith)
        push_cast
        dsimp [A]
        nlinarith
      have hreal_bound : (s.card : ℝ) ≤ (C0_nn : ℝ) * (base : ℝ) ^ n := by
        calc (s.card : ℝ)
            ≤ (m : ℝ) ^ n * ((Nat.floor (2 * R / η) + 1 : ℕ) : ℝ) ^ d := by
              exact_mod_cast hcard_sum
          _ ≤ (m : ℝ) ^ n * (A * L ^ n) ^ d := by
              gcongr
          _ = A ^ d * ((m : ℝ) * L ^ d) ^ n := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]; ring
          _ = (C0_nn : ℝ) * (base : ℝ) ^ n := rfl
      exact (Nat.le_floor_iff (by positivity)).mpr hreal_bound
  exact (expGrowthSup_le_of_eventually_le ENNReal.coe_ne_top
    (Eventually.of_forall hcard_bound)).trans_eq expGrowthSup_pow

end FiniteEntropyC1

/-! ### Part 2: Subtype Entropy Equality and Continuous-to-Discrete Flow Pressure Bridge -/

section FlowPressureBridge

/-- The topological entropy of a map `T` on an invariant set `Λ` coincides with the topological
entropy of its restriction `MapsTo.restrict T Λ Λ hmaps` on `Set.univ : Set ↥Λ`. -/
theorem coverEntropy_restrict_eq {M : Type*} [PseudoMetricSpace M]
    {T : M → M} {Λ : Set M} (hmaps : MapsTo T Λ Λ) :
    coverEntropy (hmaps.restrict T Λ Λ) (Set.univ : Set ↥Λ) = coverEntropy T Λ := by
  classical
  let f : ↥Λ → ↥Λ := hmaps.restrict T Λ Λ
  have hiter : ∀ k : ℕ, ∀ x : ↥Λ, (f^[k] x).1 = T^[k] x.1 := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; simp [Function.iterate_succ_apply', f, ih x]
  have hsep_eq : ∀ (n : ℕ) (ε : ℝ),
      metricSepMaxcard f Set.univ n ε = metricSepMaxcard T Λ n ε := fun n ε ↦ by
    apply le_antisymm
    · rw [metricSepMaxcard_def]
      refine iSup₂_le fun s hs ↦ ?_
      have himg_sep : IsMetricSeparated T Λ n ε ((s.image Subtype.val : Finset M) : Set M) := by
        rw [isMetricSeparated_iff]
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          exact y.2
        · intro x hx y hy hxy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          obtain ⟨k, hk, hge⟩ := (isMetricSeparated_iff.mp hs).2 ha hb
            (fun hab ↦ hxy (congrArg Subtype.val hab))
          exact ⟨k, hk, by simpa [Subtype.dist_eq, hiter] using hge⟩
      have hcard : (s.image Subtype.val).card = s.card :=
        Finset.card_image_of_injective s Subtype.val_injective
      rw [← hcard]
      exact le_iSup₂ (f := fun (t : Finset M) (_ : IsMetricSeparated T Λ n ε t) ↦ (t.card : ℕ∞))
        (s.image Subtype.val) himg_sep
    · rw [metricSepMaxcard_def]
      refine iSup₂_le fun s hs ↦ ?_
      have hs_sub : (s : Set M) ⊆ Λ := (isMetricSeparated_iff.mp hs).1
      have hs_pair : (s : Set M).Pairwise fun x y ↦ ∃ k < n, ε ≤ dist (T^[k] x) (T^[k] y) :=
        (isMetricSeparated_iff.mp hs).2
      let lift : {x : M // x ∈ s} → ↥Λ := fun x ↦ ⟨x.1, hs_sub x.2⟩
      have hlift_inj : Function.Injective lift := fun x y h ↦
        Subtype.ext (congrArg (Subtype.val : ↥Λ → M) h)
      let t : Finset ↥Λ := s.attach.image lift
      have ht_sep : IsMetricSeparated f Set.univ n ε (t : Set ↥Λ) := by
        rw [isMetricSeparated_iff]
        refine ⟨Set.subset_univ _, fun a ha b hb hab ↦ ?_⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hxy : x.1 ≠ y.1 := fun h ↦ hab (Subtype.ext h)
        obtain ⟨k, hk, hge⟩ := hs_pair x.2 y.2 hxy
        exact ⟨k, hk, by simpa [Subtype.dist_eq, hiter, lift] using hge⟩
      have hcard : t.card = s.card := by
        dsimp [t]
        rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_attach]
      rw [← hcard]
      exact le_iSup₂ (f := fun (u : Finset ↥Λ) (_ : IsMetricSeparated f Set.univ n ε u) ↦
        (u.card : ℕ∞)) t ht_sep
  change coverEntropy f Set.univ = coverEntropy T Λ
  rw [coverEntropy_eq_sSup_metricSep, coverEntropy_eq_sSup_metricSep]
  simp_rw [hsep_eq]

/-- Restricted continuous flow on an invariant subset `Λ`. -/
private def restrictFlow {M : Type*} [TopologicalSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ) : Flow ℝ ↥Λ where
  toFun t x := ⟨g t x.1, hinv t x.2⟩
  cont' := Continuous.subtype_mk
    (g.continuous continuous_fst (continuous_subtype_val.comp continuous_snd)) _
  map_add' t s x := Subtype.ext (g.map_add t s x.1)
  map_zero' x := Subtype.ext (g.map_zero_apply x.1)

private lemma flowBirkhoffIntegral_nat_eq_birkhoffSum {M : Type*} [TopologicalSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ)
    {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ) (n : ℕ) (x : ↥Λ) :
    flowBirkhoffIntegral g ϕ (n : ℝ) x.1 =
      birkhoffSum ((hinv 1).restrict (g 1) Λ Λ)
        (fun y : ↥Λ ↦ flowBirkhoffIntegral g ϕ 1 y.1) n x := by
  let gΛ : Flow ℝ ↥Λ := restrictFlow g hinv
  let f : ↥Λ → ↥Λ := (hinv 1).restrict (g 1) Λ Λ
  have hϕΛ_cont : Continuous (fun y : ↥Λ ↦ ϕ y.1) := hϕ.domRestrict
  have horb : IsOrbitContinuous gΛ (fun y : ↥Λ ↦ ϕ y.1) := hϕΛ_cont.isOrbitContinuous gΛ
  have hiter : ∀ k : ℕ, f^[k] x = gΛ (k : ℝ) x := fun k ↦ by
    induction k with
    | zero => exact Subtype.ext (by simp [gΛ, restrictFlow])
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_comm]
      exact Subtype.ext (by simpa [f, gΛ, restrictFlow] using (g.map_add 1 (k : ℝ) x.1).symm)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ← ih]
    change flowBirkhoffIntegral gΛ (fun y : ↥Λ ↦ ϕ y.1) ((n + 1 : ℕ) : ℝ) x =
      flowBirkhoffIntegral gΛ (fun y : ↥Λ ↦ ϕ y.1) (n : ℝ) x +
        flowBirkhoffIntegral gΛ (fun y : ↥Λ ↦ ϕ y.1) 1 (f^[n] x)
    rw [hiter n, Nat.cast_succ]
    exact flowBirkhoffIntegral_add (fun s t y ↦ gΛ.map_add s t y) horb (n : ℝ) 1 x

private lemma continuous_timeOneIntegral {M : Type*} [MetricSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ)
    {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ) :
    Continuous (fun y : ↥Λ ↦ flowBirkhoffIntegral g ϕ 1 y.1) := by
  let gΛ : Flow ℝ ↥Λ := restrictFlow g hinv
  have : CompactSpace ↥Λ := isCompact_iff_compactSpace.mp hΛ
  have hjoint : Continuous (fun p : ℝ × ↥Λ ↦ ϕ (gΛ p.1 p.2).1) :=
    hϕ.domRestrict.comp (gΛ.continuous continuous_fst continuous_snd)
  have huc : UniformContinuousOn (fun p : ℝ × ↥Λ ↦ ϕ (gΛ p.1 p.2).1)
      ((Icc (0 : ℝ) 1) ×ˢ (Set.univ : Set ↥Λ)) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hjoint.continuousOn
  have horb : IsOrbitContinuous gΛ (fun y : ↥Λ ↦ ϕ y.1) :=
    hϕ.domRestrict.isOrbitContinuous gΛ
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdiff : flowBirkhoffIntegral g ϕ 1 y.1 - flowBirkhoffIntegral g ϕ 1 x.1 =
      ∫ t in (0 : ℝ)..1, (ϕ (gΛ t y).1 - ϕ (gΛ t x).1) := by
    rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def]
    exact (intervalIntegral.integral_sub
      (horb.intervalIntegrable y 0 1) (horb.intervalIntegrable x 0 1)).symm
  rw [Real.dist_eq, hdiff]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖ϕ (gΛ t y).1 - ϕ (gΛ t x).1‖ ≤ ε / 2 := fun t ht ↦ by
    have htIcc : t ∈ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
    have hpdist : dist (t, y) (t, x) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hy
    have hlt := hδ_uc (t, y) ⟨htIcc, Set.mem_univ _⟩ (t, x) ⟨htIcc, Set.mem_univ _⟩ hpdist
    simpa [Real.dist_eq, Real.norm_eq_abs] using hlt.le
  calc |∫ t in (0 : ℝ)..1, (ϕ (gΛ t y).1 - ϕ (gΛ t x).1)|
      = ‖∫ t in (0 : ℝ)..1, (ϕ (gΛ t y).1 - ϕ (gΛ t x).1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ (ε / 2) * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma bddAbove_flowPartitionSum {M : Type*} [MetricSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ)
    {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ) (T : ℝ) (hT : 0 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove ((flowFinitePartitionSum g ϕ T) ''
      {E : Finset M | (E : Set M) ⊆ Λ ∧ IsFlowSeparated g T δ E}) := by
  classical
  obtain ⟨F, _, hFfin, _, hFspan⟩ :=
    exists_finite_isFlowSeparated_and_isFlowSpanning_of_isCompact g hΛ T (half_pos hδ)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hΛ.image_of_continuousOn hϕ).isBounded
  let B0 : ℝ := max B 0
  have hB0 : ∀ x ∈ Λ, |ϕ x| ≤ B0 := fun x hx ↦ by
    have h := hB (ϕ x) (mem_image_of_mem ϕ hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  refine ⟨(hFfin.toFinset.card : ℝ) * Real.exp (T * B0), ?_⟩
  rintro _ ⟨E, ⟨hEsub, hEsep⟩, rfl⟩
  have hcard : E.card ≤ hFfin.toFinset.card := by
    have hex : ∀ x : M, x ∈ E → ∃ w ∈ hFfin.toFinset, x ∈ flowBowenBall g T w (δ / 2) :=
      fun x hx ↦ by
        obtain ⟨w, hw, hwx⟩ := mem_iUnion₂.mp (hFspan (hEsub hx))
        exact ⟨w, hFfin.mem_toFinset.mpr hw, hwx⟩
    let pick : M → M := fun x ↦ if hx : x ∈ E then (hex x hx).choose else x
    have hpick_eq : ∀ x (hx : x ∈ E), pick x = (hex x hx).choose :=
      fun x hx ↦ by simp [pick, hx]
    refine Finset.card_le_card_of_injOn pick
      (fun x hx ↦ by
        rw [Finset.mem_coe] at hx ⊢
        rw [hpick_eq x hx]; exact (hex x hx).choose_spec.1)
      (fun x hx y hy hxy ↦ ?_)
    rw [Finset.mem_coe] at hx hy
    by_contra hne
    have hbx : flowBowenDist g T (pick x) x < δ / 2 := by
      rw [hpick_eq x hx]; exact (hex x hx).choose_spec.2
    have hby : flowBowenDist g T (pick x) y < δ / 2 := by
      rw [hxy, hpick_eq y hy]; exact (hex y hy).choose_spec.2
    rw [flowBowenDist_comm] at hbx
    linarith [flowBowenDist_triangle g T x (pick x) y, hEsep hx hy hne]
  have hterm : ∀ v ∈ E, Real.exp (flowBirkhoffIntegral g ϕ T v) ≤ Real.exp (T * B0) :=
    fun v hv ↦ Real.exp_le_exp.mpr <| by
      have hint_le : |flowBirkhoffIntegral g ϕ T v| ≤ B0 * |T - 0| := by
        rw [flowBirkhoffIntegral_def, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
        simpa [Real.norm_eq_abs] using hB0 (g t v) (hinv t (hEsub hv))
      have hT0 : |T - 0| = T := by rw [sub_zero, abs_of_nonneg hT]
      rw [hT0] at hint_le
      linarith [(le_abs_self _).trans hint_le]
  calc flowFinitePartitionSum g ϕ T E
      = ∑ v ∈ E, Real.exp (flowBirkhoffIntegral g ϕ T v) := flowFinitePartitionSum_def ..
    _ ≤ ∑ _v ∈ E, Real.exp (T * B0) := Finset.sum_le_sum hterm
    _ = (E.card : ℝ) * Real.exp (T * B0) := by simp
    _ ≤ (hFfin.toFinset.card : ℝ) * Real.exp (T * B0) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)

private lemma flowPartitionSup_sandwich_nat {M : Type*} [MetricSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ)
    {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ) {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ x ∈ Λ, |ϕ x| ≤ B)
    {T : ℝ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-B) * flowPartitionSup g Λ ϕ (Nat.floor T : ℝ) δ ≤ flowPartitionSup g Λ ϕ T δ ∧
      flowPartitionSup g Λ ϕ T δ ≤
        Real.exp B * flowPartitionSup g Λ ϕ ((Nat.floor T + 1 : ℕ) : ℝ) δ := by
  let gΛ : Flow ℝ ↥Λ := restrictFlow g hinv
  have horb : IsOrbitContinuous gΛ (fun y : ↥Λ ↦ ϕ y.1) := hϕ.domRestrict.isOrbitContinuous gΛ
  have hdiff_bound : ∀ (S₁ S₂ : ℝ) (v : M), v ∈ Λ → S₁ ≤ S₂ → S₂ - S₁ ≤ 1 →
      |flowBirkhoffIntegral g ϕ S₂ v - flowBirkhoffIntegral g ϕ S₁ v| ≤ B :=
    fun S₁ S₂ v hv hle hgap ↦ by
      have hsub : flowBirkhoffIntegral g ϕ S₂ v - flowBirkhoffIntegral g ϕ S₁ v =
          ∫ t in S₁..S₂, ϕ (g t v) := by
        rw [flowBirkhoffIntegral_def, flowBirkhoffIntegral_def]
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (horb.intervalIntegrable ⟨v, hv⟩ 0 S₁) (horb.intervalIntegrable ⟨v, hv⟩ S₁ S₂)
        change (∫ t in (0 : ℝ)..S₁, ϕ (g t v)) + (∫ t in S₁..S₂, ϕ (g t v)) =
          ∫ t in (0 : ℝ)..S₂, ϕ (g t v) at h1
        linarith
      rw [hsub, ← Real.norm_eq_abs]
      calc ‖∫ t in S₁..S₂, ϕ (g t v)‖
          ≤ B * |S₂ - S₁| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            simpa [Real.norm_eq_abs] using hB (g t v) (hinv t hv)
        _ = B * (S₂ - S₁) := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left hgap hB_nn
        _ = B := mul_one B
  have hstep : ∀ {S₁ S₂ : ℝ}, 0 ≤ S₁ → S₁ ≤ S₂ → S₂ - S₁ ≤ 1 →
      Real.exp (-B) * flowPartitionSup g Λ ϕ S₁ δ ≤ flowPartitionSup g Λ ϕ S₂ δ ∧
      flowPartitionSup g Λ ϕ S₁ δ ≤ Real.exp B * flowPartitionSup g Λ ϕ S₂ δ := by
    intro S₁ S₂ hS₁ hle hgap
    have hS₂ : 0 ≤ S₂ := hS₁.trans hle
    have hbdd₂ := bddAbove_flowPartitionSum g hΛ hinv hϕ S₂ hS₂ hδ
    have hne₁ : ((flowFinitePartitionSum g ϕ S₁) ''
        {E : Finset M | (E : Set M) ⊆ Λ ∧ IsFlowSeparated g S₁ δ E}).Nonempty :=
      ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
    have hle_exp : flowPartitionSup g Λ ϕ S₁ δ ≤ Real.exp B * flowPartitionSup g Λ ϕ S₂ δ := by
      rw [flowPartitionSup_def]
      refine csSup_le hne₁ ?_
      rintro _ ⟨E, ⟨hEsub, hEsep⟩, rfl⟩
      have hEsep₂ : IsFlowSeparated g S₂ δ E := fun x hx y hy hxy ↦
        (hEsep hx hy hxy).trans (flowBowenDist_mono g hle x y)
      have hsum : flowFinitePartitionSum g ϕ S₁ E ≤
          Real.exp B * flowFinitePartitionSum g ϕ S₂ E := by
        rw [flowFinitePartitionSum_def, flowFinitePartitionSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hd := abs_le.mp (hdiff_bound S₁ S₂ v (hEsub hv) hle hgap)
        linarith
      exact hsum.trans (mul_le_mul_of_nonneg_left
        (le_csSup hbdd₂ ⟨E, ⟨hEsub, hEsep₂⟩, rfl⟩) (Real.exp_nonneg B))
    refine ⟨?_, hle_exp⟩
    calc Real.exp (-B) * flowPartitionSup g Λ ϕ S₁ δ
        ≤ Real.exp (-B) * (Real.exp B * flowPartitionSup g Λ ϕ S₂ δ) :=
          mul_le_mul_of_nonneg_left hle_exp (Real.exp_nonneg _)
      _ = flowPartitionSup g Λ ϕ S₂ δ := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hn_le : (Nat.floor T : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hT_lt : T < ((Nat.floor T + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one T
  exact ⟨(hstep (Nat.cast_nonneg _) hn_le (by push_cast at hT_lt; linarith)).1,
    (hstep (by linarith) hT_lt.le (by push_cast; linarith)).2⟩

private lemma flowPressureAt_eq_expGrowthSup_nat {M : Type*} [MetricSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hΛ_ne : Λ.Nonempty)
    (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ) {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ)
    {δ : ℝ} (hδ : 0 < δ)
    (hfin : expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (flowPartitionSup g Λ ϕ (n : ℝ) δ)) < ⊤) :
    flowPressureAt g Λ ϕ δ =
      (expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (flowPartitionSup g Λ ϕ (n : ℝ) δ))).toReal := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp (hΛ.image_of_continuousOn hϕ).isBounded
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ Λ, |ϕ x| ≤ B := fun x hx ↦ by
    have h := hB₀ (ϕ x) (mem_image_of_mem ϕ hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (flowPartitionSup g Λ ϕ (n : ℝ) δ)
  have hpos_T : ∀ T : ℝ, 0 ≤ T → 0 < flowPartitionSup g Λ ϕ T δ := fun T hT ↦
    flowPartitionSup_pos hΛ_ne ϕ T δ (bddAbove_flowPartitionSum g hΛ hinv hϕ T hT hδ)
  have hlb_T : ∀ T : ℝ, 0 ≤ T → Real.exp (-T * B) ≤ flowPartitionSup g Λ ϕ T δ := fun T hT ↦ by
    obtain ⟨v₀, hv₀⟩ := hΛ_ne
    have hbdd := bddAbove_flowPartitionSum g hΛ hinv hϕ T hT hδ
    have hmem : ({v₀} : Finset M) ∈ {E : Finset M | (E : Set M) ⊆ Λ ∧ IsFlowSeparated g T δ E} :=
      ⟨by simpa using hv₀, by simp⟩
    have hle := le_csSup hbdd ⟨{v₀}, hmem, rfl⟩
    rw [flowFinitePartitionSum_singleton] at hle
    refine (Real.exp_le_exp.mpr ?_).trans hle
    have habs : |flowBirkhoffIntegral g ϕ T v₀| ≤ B * T := by
      rw [flowBirkhoffIntegral_def, ← Real.norm_eq_abs]
      calc ‖∫ t in (0 : ℝ)..T, ϕ (g t v₀)‖
          ≤ B * |T - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
            simpa [Real.norm_eq_abs] using hB (g t v₀) (hinv t hv₀)
        _ = B * T := by rw [sub_zero, abs_of_nonneg hT]
    linarith [(abs_le.mp habs).1]
  have hu_ne_bot : expGrowthSup u ≠ ⊥ := by
    have hlb_u : ((-B : ℝ) : EReal) ≤ expGrowthSup u := by
      rw [← expGrowthSup_exp (a := ((-B : ℝ) : EReal))]
      refine expGrowthSup_monotone fun n ↦ ?_
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
      exact ENNReal.ofReal_le_ofReal
        (by simpa [neg_mul, mul_comm] using hlb_T n (Nat.cast_nonneg n))
    exact ne_of_gt ((EReal.bot_lt_coe (-B)).trans_le hlb_u)
  set α : ℝ := (expGrowthSup u).toReal
  have hα_coe : (α : EReal) = expGrowthSup u := EReal.coe_toReal hfin.ne hu_ne_bot
  -- Key tail upper bound: for every `β > α`, `log N(T, δ) / T ≤ β` for all large `T`.
  have htail_le : ∀ β : ℝ, α < β →
      ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
        Real.log (flowPartitionSup g Λ ϕ T δ) / T ≤ β := fun β hβ ↦ by
    let γ : ℝ := (α + β) / 2
    have hαγ : expGrowthSup u < (γ : EReal) := by
      rw [← hα_coe, EReal.coe_lt_coe_iff]; dsimp [γ]; linarith
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (eventually_le_exp hαγ)
    let T₁ : ℝ := max (max (M₀ : ℝ) 1) ((B + |γ|) / (β - γ) + 1)
    have hT₁_ge1 : 1 ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨T₁, hT₁_ge1, fun T hT ↦ ?_⟩
    have hT1 : 1 ≤ T := hT₁_ge1.trans hT
    have hT_pos : 0 < T := by linarith
    have hfl_ge : M₀ ≤ Nat.floor T :=
      (Nat.le_floor_iff (by linarith)).mpr (((le_max_left _ _).trans (le_max_left _ _)).trans hT)
    have hnm_le : u (Nat.floor T + 1) ≤ EReal.exp ((γ : EReal) * ((Nat.floor T + 1 : ℕ) : EReal)) :=
      hM₀ (Nat.floor T + 1) (by omega)
    have hN_le : flowPartitionSup g Λ ϕ ((Nat.floor T + 1 : ℕ) : ℝ) δ ≤
        Real.exp (γ * ((Nat.floor T + 1 : ℕ) : ℝ)) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hnm_le
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hnm_le
    have hNT_le : flowPartitionSup g Λ ϕ T δ ≤
        Real.exp (B + γ * ((Nat.floor T + 1 : ℕ) : ℝ)) := by
      rw [Real.exp_add]
      exact (flowPartitionSup_sandwich_nat g hΛ hinv hϕ hB_nn hB hT1 hδ).2.trans
        (mul_le_mul_of_nonneg_left hN_le (Real.exp_nonneg B))
    have hlog_le : Real.log (flowPartitionSup g Λ ϕ T δ) ≤
        B + γ * ((Nat.floor T + 1 : ℕ) : ℝ) := by
      calc Real.log (flowPartitionSup g Λ ϕ T δ)
          ≤ Real.log (Real.exp (B + γ * ((Nat.floor T + 1 : ℕ) : ℝ))) :=
            Real.log_le_log (hpos_T T (by linarith)) hNT_le
        _ = B + γ * ((Nat.floor T + 1 : ℕ) : ℝ) := Real.log_exp _
    have hgap_fl : ((Nat.floor T + 1 : ℕ) : ℝ) - T ∈ Ioc (0 : ℝ) 1 := by
      have h1 : (Nat.floor T : ℝ) ≤ T := Nat.floor_le (by linarith)
      have h2 : T < (Nat.floor T : ℝ) + 1 := Nat.lt_floor_add_one T
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hγ_diff : γ * (((Nat.floor T + 1 : ℕ) : ℝ) - T) ≤ |γ| := by
      calc γ * (((Nat.floor T + 1 : ℕ) : ℝ) - T)
          ≤ |γ| * (((Nat.floor T + 1 : ℕ) : ℝ) - T) :=
            mul_le_mul_of_nonneg_right (le_abs_self γ) hgap_fl.1.le
        _ ≤ |γ| * 1 := mul_le_mul_of_nonneg_left hgap_fl.2 (abs_nonneg γ)
        _ = |γ| := mul_one _
    have hBγT : B + |γ| ≤ (β - γ) * T := by
      have hβγ : 0 < β - γ := by dsimp [γ]; linarith
      have hT_big : (B + |γ|) / (β - γ) ≤ T :=
        ((by linarith : (B + |γ|) / (β - γ) ≤ (B + |γ|) / (β - γ) + 1).trans
          (le_max_right _ _)).trans hT
      have := (div_le_iff₀ hβγ).mp hT_big
      linarith
    exact (div_le_iff₀ hT_pos).mpr (by linarith)
  -- Boundedness of `T ↦ log N(T, δ) / T` on `Ici T₀` for every `T₀ > 0`.
  have hbdd_Ici : ∀ T₀ : ℝ, 0 < T₀ →
      BddAbove ((fun T : ℝ ↦ Real.log (flowPartitionSup g Λ ϕ T δ) / T) '' Ici T₀) := by
    intro T₀ hT₀
    obtain ⟨T₁, _, hT₁⟩ := htail_le (α + 1) (by linarith)
    let M₁ : ℕ := Nat.ceil T₁
    have hT₁_le_M₁ : T₁ ≤ (M₁ : ℝ) := Nat.le_ceil T₁
    refine ⟨max (α + 1) ((Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B) / T₀), ?_⟩
    rintro _ ⟨T, hT_ge, rfl⟩
    by_cases hTT₁ : T₁ ≤ T
    · exact (hT₁ T hTT₁).trans (le_max_left _ _)
    · push Not at hTT₁
      have hT_pos : 0 < T := hT₀.trans_le hT_ge
      have hTM₁ : T ≤ (M₁ : ℝ) := hTT₁.le.trans hT₁_le_M₁
      have hN_le_M₁ : flowPartitionSup g Λ ϕ T δ ≤
          Real.exp ((M₁ : ℝ) * B) * flowPartitionSup g Λ ϕ (M₁ : ℝ) δ := by
        rw [flowPartitionSup_def]
        have hne : ((flowFinitePartitionSum g ϕ T) ''
            {E : Finset M | (E : Set M) ⊆ Λ ∧ IsFlowSeparated g T δ E}).Nonempty :=
          ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
        have hbddM₁ := bddAbove_flowPartitionSum g hΛ hinv hϕ M₁ (Nat.cast_nonneg M₁) hδ
        refine csSup_le hne ?_
        rintro _ ⟨E, ⟨hEsub, hEsep⟩, rfl⟩
        have hEsep' : IsFlowSeparated g M₁ δ E := fun x hx y hy hxy ↦
          (hEsep hx hy hxy).trans (flowBowenDist_mono g hTM₁ x y)
        have hsum : flowFinitePartitionSum g ϕ T E ≤
            Real.exp ((M₁ : ℝ) * B) * flowFinitePartitionSum g ϕ M₁ E := by
          rw [flowFinitePartitionSum_def, flowFinitePartitionSum_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          let gΛ : Flow ℝ ↥Λ := restrictFlow g hinv
          have horb := hϕ.domRestrict.isOrbitContinuous gΛ
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (horb.intervalIntegrable ⟨v, hEsub hv⟩ 0 T)
            (horb.intervalIntegrable ⟨v, hEsub hv⟩ T M₁)
          change flowBirkhoffIntegral g ϕ T v + ∫ t in T..(M₁ : ℝ), ϕ (g t v) =
            flowBirkhoffIntegral g ϕ M₁ v at hadj
          have hrem : |∫ t in T..(M₁ : ℝ), ϕ (g t v)| ≤ (M₁ : ℝ) * B := by
            rw [← Real.norm_eq_abs]
            calc ‖∫ t in T..(M₁ : ℝ), ϕ (g t v)‖
                ≤ B * |(M₁ : ℝ) - T| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
                    simpa [Real.norm_eq_abs] using hB (g t v) (hinv t (hEsub hv))
              _ = B * ((M₁ : ℝ) - T) := by rw [abs_of_nonneg (sub_nonneg.mpr hTM₁)]
              _ ≤ B * (M₁ : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hB_nn
              _ = (M₁ : ℝ) * B := mul_comm _ _
          linarith [(abs_le.mp hrem).1]
        exact hsum.trans (mul_le_mul_of_nonneg_left
          (le_csSup hbddM₁ ⟨E, ⟨hEsub, hEsep'⟩, rfl⟩) (Real.exp_nonneg _))
      have hlog : Real.log (flowPartitionSup g Λ ϕ T δ) ≤
          Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B := by
        calc Real.log (flowPartitionSup g Λ ϕ T δ)
            ≤ Real.log (Real.exp ((M₁ : ℝ) * B) * flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) :=
              Real.log_le_log (hpos_T T hT_pos.le) hN_le_M₁
          _ = (M₁ : ℝ) * B + Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) := by
              rw [Real.log_mul (Real.exp_ne_zero _) (hpos_T M₁ (Nat.cast_nonneg M₁)).ne',
                Real.log_exp]
          _ = Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B := add_comm _ _
      have hnum_nn : 0 ≤ Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B := by
        have h1 : -(M₁ : ℝ) * B ≤ Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) := by
          calc -(M₁ : ℝ) * B = Real.log (Real.exp (-(M₁ : ℝ) * B)) := (Real.log_exp _).symm
            _ ≤ Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) :=
                Real.log_le_log (Real.exp_pos _) (hlb_T M₁ (Nat.cast_nonneg M₁))
        linarith
      calc Real.log (flowPartitionSup g Λ ϕ T δ) / T
          ≤ (Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B) / T :=
            div_le_div_of_nonneg_right hlog hT_pos.le
        _ ≤ (Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B) / T₀ :=
            div_le_div_of_nonneg_left hnum_nn hT₀ hT_ge
        _ ≤ max (α + 1) ((Real.log (flowPartitionSup g Λ ϕ (M₁ : ℝ) δ) + (M₁ : ℝ) * B) / T₀) :=
            le_max_right _ _
  -- Show `flowPressureAt g Λ ϕ δ = α` by antisymmetry.
  have houter_lb : ∀ T₀ : ℝ, 0 < T₀ →
      α ≤ sSup ((fun T : ℝ ↦ Real.log (flowPartitionSup g Λ ϕ T δ) / T) '' Ici T₀) := by
    intro T₀ hT₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : ((α - ε : ℝ) : EReal) < expGrowthSup u := by
      rw [← hα_coe, EReal.coe_lt_coe_iff]; linarith
    have hfreq := frequently_exp_le hlt
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n, hn_ge, hn_exp⟩ := hfreq (max (Nat.ceil T₀) 1)
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_of_max_le_right hn_ge))
    have hn_T₀ : T₀ ≤ (n : ℝ) :=
      (Nat.le_ceil T₀).trans (by exact_mod_cast le_of_max_le_left hn_ge)
    have hN_ge : Real.exp ((α - ε) * (n : ℝ)) ≤ flowPartitionSup g Λ ϕ (n : ℝ) δ := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hn_exp
      exact (ENNReal.ofReal_le_ofReal_iff (flowPartitionSup_nonneg ..)).mp hn_exp
    have hlog_ge : α - ε ≤ Real.log (flowPartitionSup g Λ ϕ (n : ℝ) δ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc (α - ε) * (n : ℝ)
          = Real.log (Real.exp ((α - ε) * (n : ℝ))) := (Real.log_exp _).symm
        _ ≤ Real.log (flowPartitionSup g Λ ϕ (n : ℝ) δ) :=
            Real.log_le_log (Real.exp_pos _) hN_ge
    have hsup := le_csSup (hbdd_Ici T₀ hT₀) ⟨(n : ℝ), hn_T₀, rfl⟩
    linarith
  have houter_bdd : BddBelow ((fun T₀ : ℝ ↦
      sSup ((fun T : ℝ ↦ Real.log (flowPartitionSup g Λ ϕ T δ) / T) '' Ici T₀)) '' Ioi 0) := by
    refine ⟨α, ?_⟩
    rintro _ ⟨T₀, hT₀, rfl⟩
    exact houter_lb T₀ hT₀
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T₁, hT₁_ge1, hT₁⟩ := htail_le (α + ε) (by linarith)
    have hT₁_pos : 0 < T₁ := by linarith
    rw [flowPressureAt_def]
    refine (csInf_le houter_bdd ⟨T₁, hT₁_pos, rfl⟩).trans ?_
    refine csSup_le ⟨_, ⟨T₁, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨T, hT, rfl⟩
    exact hT₁ T hT
  · rw [flowPressureAt_def]
    refine le_csInf ⟨_, ⟨1, one_pos, rfl⟩⟩ ?_
    rintro _ ⟨T₀, hT₀, rfl⟩
    exact houter_lb T₀ hT₀

/-- **Continuous-to-Discrete Flow Pressure Bridge**: for a continuous flow `g` on a metric space
`M` preserving a compact nonempty subset `Λ`, a potential `ϕ` continuous on `Λ`, and finite
time-`1` topological entropy `coverEntropy (g 1) Λ < ⊤`, the continuous-time Bowen topological
pressure `flowTopologicalPressure g Λ ϕ` equals `(topologicalPressure f Φ Set.univ).toReal`,
where `f` is the restricted time-`1` map on `↥Λ` and `Φ(x) = ∫ t in 0..1, ϕ(g^t(x))`. -/
theorem flowTopologicalPressure_eq_toReal_topologicalPressure {M : Type*} [MetricSpace M]
    (g : Flow ℝ M) {Λ : Set M} (hΛ : IsCompact Λ) (hΛ_ne : Λ.Nonempty)
    (hinv : ∀ t : ℝ, MapsTo (g t) Λ Λ) {ϕ : M → ℝ} (hϕ : ContinuousOn ϕ Λ)
    (hent : coverEntropy (g 1) Λ < ⊤) :
    flowTopologicalPressure g Λ ϕ =
      (topologicalPressure ((hinv 1).restrict (g 1) Λ Λ)
        (fun x : ↥Λ ↦ flowBirkhoffIntegral g ϕ 1 x.1) (Set.univ : Set ↥Λ)).toReal := by
  classical
  let f : ↥Λ → ↥Λ := (hinv 1).restrict (g 1) Λ Λ
  let Φ : ↥Λ → ℝ := fun x ↦ flowBirkhoffIntegral g ϕ 1 x.1
  have : CompactSpace ↥Λ := isCompact_iff_compactSpace.mp hΛ
  have : Nonempty ↥Λ := hΛ_ne.to_subtype
  have hΦ_cont : Continuous Φ := continuous_timeOneIntegral g hΛ hinv hϕ
  obtain ⟨MΦ, hMΦ⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image hΦ_cont).isBounded
  have hMΦ' : ∀ x ∈ (Set.univ : Set ↥Λ), |Φ x| ≤ MΦ := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using hMΦ (Φ x) (mem_image_of_mem Φ (Set.mem_univ x))
  have hent_f : coverEntropy f (Set.univ : Set ↥Λ) < ⊤ := by
    rwa [coverEntropy_restrict_eq (hinv 1)]
  have hP_ne_bot : topologicalPressure f Φ (Set.univ : Set ↥Λ) ≠ ⊥ :=
    topologicalPressure_ne_bot_of_mapsTo Set.univ_nonempty (mapsTo_univ f _) hMΦ'
  have hP_ne_top : topologicalPressure f Φ (Set.univ : Set ↥Λ) ≠ ⊤ :=
    topologicalPressure_ne_top_of_coverEntropy_lt_top (mapsTo_univ f _) hent_f hMΦ'
  have hiter_f : ∀ k : ℕ, ∀ x : ↥Λ, (f^[k] x).1 = g (k : ℝ) x.1 := fun k ↦ by
    induction k with
    | zero => intro x; simp [g.map_zero_apply]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_comm, g.map_add]
      exact congrArg (g 1) (ih x)
  -- Uniform continuity of `(s, x) ↦ g s x` on `[0, 1] × ↥Λ` bridges discrete and flow metrics.
  let gΛ : Flow ℝ ↥Λ := restrictFlow g hinv
  have hgΛ_cont : Continuous (fun p : ℝ × ↥Λ ↦ gΛ p.1 p.2) :=
    gΛ.continuous continuous_fst continuous_snd
  have huc_flow : UniformContinuousOn (fun p : ℝ × ↥Λ ↦ gΛ p.1 p.2)
      ((Icc (0 : ℝ) 1) ×ˢ (Set.univ : Set ↥Λ)) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hgΛ_cont.continuousOn
  have hex_eta : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v : ↥Λ, dist u v < η → dist (g s u.1) (g s v.1) < δ :=
    fun δ hδ ↦ by
      obtain ⟨η₁, hη₁, hη₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_flow δ hδ
      refine ⟨min η₁ δ, lt_min hη₁ hδ, min_le_right _ _, fun s hs u v huv ↦ ?_⟩
      have hpdist : dist (s, u) (s, v) < η₁ := by
        simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
          huv.trans_le (min_le_left _ _)
      exact hη₁_uc (s, u) ⟨hs, Set.mem_univ _⟩ (s, v) ⟨hs, Set.mem_univ _⟩ hpdist
  -- Compare `netPartitionSum f Φ univ (metricEntourage r) n` and `flowPartitionSup g Λ ϕ n δ`.
  have hnet_le_flow : ∀ {δ : ℝ}, 0 < δ → ∀ n : ℕ, 1 ≤ n →
      netPartitionSum f Φ (Set.univ : Set ↥Λ) (metricEntourage δ) n ≤
        ENNReal.ofReal (flowPartitionSup g Λ ϕ (n : ℝ) δ) := by
    intro δ hδ n hn
    rw [netPartitionSum_def]
    refine iSup₂_le fun s hs ↦ ?_
    let E : Finset M := s.image Subtype.val
    have hE_sub : (E : Set M) ⊆ Λ := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact y.2
    have hE_sep : IsFlowSeparated g (n : ℝ) δ E := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hab : a ≠ b := fun h ↦ hxy (congrArg Subtype.val h)
      have hnot : ¬ ∀ k < n, dist (f^[k] a) (f^[k] b) < δ := fun hall ↦ by
        have hrefl : (metricEntourage (X := ↥Λ) δ).IsRefl := ⟨fun _ ↦ by simp [hδ]⟩
        have hma : a ∈ (dynEntourage f (metricEntourage δ) n).inv.ball a :=
          SetRel.rfl (dynEntourage f (metricEntourage δ) n)
        have hmb : a ∈ (dynEntourage f (metricEntourage δ) n).inv.ball b := by
          simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
          exact fun k hk ↦ by rw [dist_comm]; exact hall k hk
        exact Set.disjoint_left.mp (hs.2 ha hb hab) hma hmb
      push Not at hnot
      obtain ⟨k, hk, hge⟩ := hnot
      have hk_mem : (k : ℝ) ∈ Icc (0 : ℝ) (max (n : ℝ) 0) :=
        ⟨Nat.cast_nonneg k, (Nat.cast_le.mpr hk.le).trans (le_max_left _ _)⟩
      calc δ ≤ dist (f^[k] a) (f^[k] b) := hge
        _ = dist (g (k : ℝ) a.1) (g (k : ℝ) b.1) := by simp [Subtype.dist_eq, hiter_f]
        _ ≤ flowBowenDist g (n : ℝ) a.1 b.1 := dist_le_flowBowenDist g hk_mem a.1 b.1
    have hsum_eq : ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n x)) =
        ENNReal.ofReal (flowFinitePartitionSum g ϕ (n : ℝ) E) := by
      rw [flowFinitePartitionSum_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _,
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [flowBirkhoffIntegral_nat_eq_birkhoffSum g hinv hϕ n x]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal <|
      le_csSup (bddAbove_flowPartitionSum g hΛ hinv hϕ n (Nat.cast_nonneg n) hδ)
        ⟨E, ⟨hE_sub, hE_sep⟩, rfl⟩
  have hflow_le_net : ∀ {δ η : ℝ}, 0 < δ → 0 < η →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ u v : ↥Λ, dist u v < η → dist (g s u.1) (g s v.1) < δ) →
      ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (flowPartitionSup g Λ ϕ (n : ℝ) δ) ≤
          netPartitionSum f Φ (Set.univ : Set ↥Λ) (metricEntourage (η / 2)) n := by
    intro δ η hδ hη hη_uc n hn
    rw [flowPartitionSup_def]
    have hne : ((flowFinitePartitionSum g ϕ (n : ℝ)) ''
        {E : Finset M | (E : Set M) ⊆ Λ ∧ IsFlowSeparated g (n : ℝ) δ E}).Nonempty :=
      ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
    have hnet_ne_top :
        netPartitionSum f Φ (Set.univ : Set ↥Λ) (metricEntourage (η / 2)) n ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnet_le_flow (half_pos hη) n hn)
    rw [ENNReal.ofReal_le_iff_le_toReal hnet_ne_top]
    refine csSup_le hne ?_
    rintro _ ⟨E, ⟨hEsub, hEsep⟩, rfl⟩
    let liftE : {x : M // x ∈ E} → ↥Λ := fun x ↦ ⟨x.1, hEsub x.2⟩
    let s : Finset ↥Λ := E.attach.image liftE
    have hs_net : IsDynNetIn f (Set.univ : Set ↥Λ) (metricEntourage (η / 2)) n (s : Set ↥Λ) := by
      refine ⟨Set.subset_univ _, fun a ha b hb hab ↦ Set.disjoint_left.mpr fun z hza hzb ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hxy : x.1 ≠ y.1 := fun h ↦ hab (Subtype.ext h)
      simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_metricEntourage_iff]
        at hza hzb
      have hdist_k : ∀ k < n, dist (f^[k] (liftE x)) (f^[k] (liftE y)) < η :=
        fun k hk ↦ by
          have h1 := hza k hk
          have h2 := hzb k hk
          rw [dist_comm] at h2
          linarith [dist_triangle (f^[k] (liftE x)) (f^[k] z) (f^[k] (liftE y))]
      have hflow_lt : flowBowenDist g (n : ℝ) x.1 y.1 < δ := by
        have hneIcc : (Icc (0 : ℝ) (n : ℝ)).Nonempty := nonempty_Icc.mpr (Nat.cast_nonneg n)
        have hcw : ContinuousOn (fun t : ℝ ↦ dist (g t x.1) (g t y.1)) (Icc 0 (n : ℝ)) :=
          ((g.continuous continuous_id continuous_const).dist
            (g.continuous continuous_id continuous_const)).continuousOn
        obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hneIcc hcw
        have hsSup : flowBowenDist g (n : ℝ) x.1 y.1 = dist (g t₀ x.1) (g t₀ y.1) := by
          rw [flowBowenDist_eq_sSup_Icc g (Nat.cast_nonneg n)]
          refine le_antisymm (csSup_le (hneIcc.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht))
            (le_csSup ((isCompact_Icc.image_of_continuousOn hcw).bddAbove) ⟨t₀, ht₀, rfl⟩)
        rw [hsSup]
        by_cases ht_eq : t₀ = (n : ℝ)
        · subst ht_eq
          have hk_lt : n - 1 < n := by omega
          have h1 : (n : ℝ) = 1 + ((n - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hn, Nat.cast_one]; ring
          rw [h1, g.map_add, g.map_add, ← hiter_f (n - 1) (liftE x),
            ← hiter_f (n - 1) (liftE y)]
          exact hη_uc 1 ⟨zero_le_one, le_rfl⟩ _ _ (hdist_k (n - 1) hk_lt)
        · have ht_lt : t₀ < (n : ℝ) := lt_of_le_of_ne ht₀.2 ht_eq
          let k : ℕ := Nat.floor t₀
          have hk_lt : k < n := by exact_mod_cast (Nat.floor_le ht₀.1).trans_lt ht_lt
          let s₀ : ℝ := t₀ - (k : ℝ)
          have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr (Nat.floor_le ht₀.1),
              by dsimp [s₀, k]; linarith [Nat.lt_floor_add_one t₀]⟩
          have hsplit : t₀ = s₀ + (k : ℝ) := by dsimp [s₀]; ring
          rw [hsplit, g.map_add, g.map_add, ← hiter_f k (liftE x),
            ← hiter_f k (liftE y)]
          exact hη_uc s₀ hs₀ _ _ (hdist_k k hk_lt)
      exact (hEsep x.2 y.2 hxy).not_gt hflow_lt
    have hsum_le : ENNReal.ofReal (flowFinitePartitionSum g ϕ (n : ℝ) E) ≤
        netPartitionSum f Φ (Set.univ : Set ↥Λ) (metricEntourage (η / 2)) n := by
      have hliftE_inj : Function.Injective liftE := fun x y h ↦
        Subtype.ext (congrArg (Subtype.val : ↥Λ → M) h)
      have hsum_eq : ENNReal.ofReal (flowFinitePartitionSum g ϕ (n : ℝ) E) =
          ∑ y ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum f Φ n y)) := by
        rw [flowFinitePartitionSum_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
        dsimp [s]
        rw [Finset.sum_image (fun x _ y _ h ↦ hliftE_inj h),
          ← Finset.sum_attach E
            (fun v ↦ ENNReal.ofReal (Real.exp (flowBirkhoffIntegral g ϕ (n : ℝ) v)))]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [flowBirkhoffIntegral_nat_eq_birkhoffSum g hinv hϕ n (liftE x)]
      rw [hsum_eq]
      exact le_netPartitionSum_of_isDynNetIn hs_net
    exact (ENNReal.ofReal_le_iff_le_toReal hnet_ne_top).mp hsum_le
  -- For every `δ > 0`, deduce `flowPressureAt g Λ ϕ δ` is sandwiched by `netPressureEntourage`.
  have hpress_bounds : ∀ δ : ℝ, 0 < δ →
      (netPressureEntourage f Φ (Set.univ : Set ↥Λ) (metricEntourage δ) ≤
        (flowPressureAt g Λ ϕ δ : EReal)) ∧
      ((flowPressureAt g Λ ϕ δ : EReal) ≤ topologicalPressure f Φ (Set.univ : Set ↥Λ)) := by
    intro δ hδ
    obtain ⟨η, hη, _, hη_uc⟩ := hex_eta δ hδ
    let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (flowPartitionSup g Λ ϕ (n : ℝ) δ)
    have h1 : netPressureEntourage f Φ (Set.univ : Set ↥Λ) (metricEntourage δ) ≤
        expGrowthSup u := by
      rw [netPressureEntourage_def]
      exact expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono fun n hn ↦
        hnet_le_flow hδ n hn)
    have h2 : expGrowthSup u ≤
        netPressureEntourage f Φ (Set.univ : Set ↥Λ) (metricEntourage (η / 2)) := by
      rw [netPressureEntourage_def]
      exact expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono fun n hn ↦
        hflow_le_net hδ hη hη_uc n hn)
    have hnet_mem : metricEntourage (X := ↥Λ) (η / 2) ∈ 𝓤 ↥Λ :=
      Metric.mem_uniformity_dist.mpr ⟨η / 2, half_pos hη, fun {_ _} h ↦ h⟩
    have h2_top : expGrowthSup u ≤ topologicalPressure f Φ (Set.univ : Set ↥Λ) :=
      h2.trans (netPressureEntourage_le_topologicalPressure f Φ (Set.univ : Set ↥Λ) hnet_mem)
    have hfin : expGrowthSup u < ⊤ := h2_top.trans_lt (lt_top_iff_ne_top.mpr hP_ne_top)
    have hne_bot : expGrowthSup u ≠ ⊥ := by
      obtain ⟨x₀⟩ := ‹Nonempty ↥Λ›
      have hlb : ((-MΦ : ℝ) : EReal) ≤ expGrowthSup u := by
        refine (coe_le_netPressureInfEntourage_of_orbit_le (metricEntourage δ)
          (Set.mem_univ x₀) fun n ↦ ?_).trans
          ((netPressureInfEntourage_le_netPressureEntourage ..).trans h1)
        calc (n : ℝ) * (-MΦ) = ∑ _k ∈ Finset.range n, (-MΦ) := by simp
          _ ≤ ∑ k ∈ Finset.range n, Φ (f^[k] x₀) :=
            Finset.sum_le_sum fun k _ ↦ (abs_le.mp (hMΦ' _ (Set.mem_univ _))).1
      exact ne_of_gt ((EReal.bot_lt_coe (-MΦ)).trans_le hlb)
    have heq := flowPressureAt_eq_expGrowthSup_nat g hΛ hΛ_ne hinv hϕ hδ hfin
    have hcoe : (flowPressureAt g Λ ϕ δ : EReal) = expGrowthSup u := by
      rw [heq, EReal.coe_toReal hfin.ne hne_bot]
    exact ⟨hcoe ▸ h1, hcoe ▸ h2_top⟩
  -- Conclude `flowTopologicalPressure g Λ ϕ = (topologicalPressure f Φ Set.univ).toReal`.
  set P : ℝ := (topologicalPressure f Φ (Set.univ : Set ↥Λ)).toReal
  have hP_coe : (P : EReal) = topologicalPressure f Φ (Set.univ : Set ↥Λ) :=
    EReal.coe_toReal hP_ne_top hP_ne_bot
  have hbdd_top : BddAbove ((flowPressureAt g Λ ϕ) '' Ioi 0) := by
    refine ⟨P, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((hpress_bounds δ hδ).2.trans_eq hP_coe.symm)
  apply le_antisymm
  · rw [flowTopologicalPressure_def]
    refine csSup_le ⟨_, ⟨1, one_pos, rfl⟩⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((hpress_bounds δ hδ).2.trans_eq hP_coe.symm)
  · rw [← EReal.coe_le_coe_iff, hP_coe, topologicalPressure_def]
    refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.mp hU
    have hsub : metricEntourage (X := ↥Λ) δ ⊆ U := fun p hp ↦ hδU hp
    calc netPressureEntourage f Φ (Set.univ : Set ↥Λ) U
        ≤ netPressureEntourage f Φ (Set.univ : Set ↥Λ) (metricEntourage δ) :=
          netPressureEntourage_antitone f Φ Set.univ hsub
      _ ≤ (flowPressureAt g Λ ϕ δ : EReal) := (hpress_bounds δ hδ).1
      _ ≤ (flowTopologicalPressure g Λ ϕ : EReal) :=
          EReal.coe_le_coe_iff.mpr (by
            rw [flowTopologicalPressure_def]
            exact le_csSup hbdd_top ⟨δ, hδ, rfl⟩)

end FlowPressureBridge

end Dynamics
