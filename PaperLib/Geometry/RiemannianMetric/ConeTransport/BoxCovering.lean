module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.ChartBox

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Open-Set Coordinate-Box Covering and 1D Coordinate Slicing

Reusable Layer 3 Riemannian-volume box-covering and slicing infrastructure for smooth realization:

1. **`Manifold.exists_fin_boxes_subset_isOpen`**: covers all but `ε₀` of the Riemannian volume of
   any finite-volume open subset `W ⊆ I.interior M` by finitely many pairwise disjoint chart
   coordinate boxes on each of which `TauCeti.chartVolumeDensity` oscillates by at most a factor
   `1 + η`.
2. **`MeasureTheory.coordBox_slice_coordZero`**: slices any coordinate box `closedCoordBox b c w`
   along coordinate `0` into `k` pairwise disjoint coordinate sub-boxes whose `b.addHaar` measures
   equal `(1 - δ_gap) * p i` times the measure of the parent box.

## Main declarations

- `Manifold.exists_fin_boxes_subset_isOpen`
- `MeasureTheory.coordBox_slice_coordZero`
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

/-! ### 1. Open-Set Coordinate-Box Covering -/

namespace Manifold

section BoxCovering

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma regular_riemannianVolume :
    Measure.Regular (TauCeti.riemannianVolume I M) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hcp (x : M) : ∃ K, IsCompact K ∧ K ∈ 𝓝 x := exists_compact_mem_nhds x
  obtain ⟨t, ht, hcov⟩ :=
    LindelofSpace.elim_nhds_subcover (fun x ↦ (hcp x).choose) (fun x ↦ (hcp x).choose_spec.2)
  have hsig : IsSigmaCompact (univ : Set M) := by
    rw [← hcov, biUnion_eq_iUnion]
    have : Countable t := ht
    exact isSigmaCompact_iUnion (fun x : t ↦ (hcp x).choose)
      fun x : t ↦ (hcp x).choose_spec.1.isSigmaCompact
  have : SigmaCompactSpace M := isSigmaCompact_univ_iff.1 hsig
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : T3Space M := inferInstance
  have : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

private lemma exists_fin_boxes_in_chart (α : M) {W₀ : Set M} (hW₀ : IsOpen W₀)
    (hW₀_src : W₀ ⊆ (chartAt H α).source) (hW₀_int : W₀ ⊆ I.interior M)
    (hW₀_fin : TauCeti.riemannianVolume I M W₀ < ⊤) {η ε₀ : ℝ}
    (hη : 0 < η) (hε₀ : 0 < ε₀) :
    let b₀ := Module.finBasis ℝ E
    ∃ (N : ℕ) (c : Fin N → E) (w : Fin N → (Fin (Module.finrank ℝ E) → ℝ))
      (ρ₀ : Fin N → ℝ),
      (∀ i j, 0 < w i j) ∧
      (∀ i, closedCoordBox b₀ (c i) (w i) ⊆ interior (extChartAt I α).target) ∧
      (∀ i, (extChartAt I α).symm '' closedCoordBox b₀ (c i) (w i) ⊆ W₀) ∧
      Pairwise (Disjoint on fun i ↦ (extChartAt I α).symm '' closedCoordBox b₀ (c i) (w i)) ∧
      (∀ i, 0 < ρ₀ i ∧ ∀ x ∈ (extChartAt I α).symm '' closedCoordBox b₀ (c i) (w i),
        ρ₀ i ≤ TauCeti.chartVolumeDensity (I := I) α x ∧
          TauCeti.chartVolumeDensity (I := I) α x ≤ (1 + η) * ρ₀ i) ∧
      TauCeti.riemannianVolume I M
        (W₀ \ ⋃ i, (extChartAt I α).symm '' closedCoordBox b₀ (c i) (w i)) <
        ENNReal.ofReal ε₀ := by
  classical
  intro b₀
  let d := Module.finrank ℝ E
  let m := TauCeti.riemannianVolume I M
  have : Measure.Regular m := regular_riemannianVolume
  obtain ⟨C₀, hC₀_sub, hC₀_cp, hC₀_lt⟩ :=
    hW₀.measurableSet.exists_isCompact_sdiff_lt hW₀_fin.ne
      (ENNReal.ofReal_pos.2 (half_pos hε₀)).ne'
  by_cases hC₀_emp : C₀ = ∅
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    simp only [iUnion_of_empty, Set.sdiff_empty]
    rw [hC₀_emp, Set.sdiff_empty] at hC₀_lt
    exact hC₀_lt.trans (ENNReal.ofReal_lt_ofReal_iff hε₀ |>.2 (half_lt_self hε₀))
  · let e := extChartAt I α
    have he_src : W₀ ⊆ e.source := by rwa [extChartAt_source]
    let Ω : Set (Fin d → ℝ) := b₀.equivFunL '' (e '' W₀)
    let C : Set (Fin d → ℝ) := b₀.equivFunL '' (e '' C₀)
    let φ : (Fin d → ℝ) → M := fun t ↦ e.symm (b₀.equivFunL.symm t)
    have hΩ_open : IsOpen Ω := by
      have h1 : e '' W₀ = interior e.target ∩ e.symm ⁻¹' W₀ := by
        ext p; constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_t : e.target ∈ 𝓝 (e x) :=
            TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
              (k := (1 : ℕ∞ω)) one_ne_zero α (he_src hx) (hW₀_int hx)
          exact ⟨mem_interior_iff_mem_nhds.2 hx_t,
            show e.symm (e x) ∈ W₀ by rwa [e.left_inv (he_src hx)]⟩
        · rintro ⟨hp1, hp2⟩
          exact ⟨e.symm p, hp2, e.right_inv (interior_subset hp1)⟩
      have h2 : IsOpen (e '' W₀) := by
        rw [h1]
        exact ((continuousOn_extChartAt_symm α).mono interior_subset).isOpen_inter_preimage
          isOpen_interior hW₀
      exact b₀.equivFunL.toHomeomorph.isOpen_image.2 h2
    have hC_cp : IsCompact C :=
      (hC₀_cp.image_of_continuousOn
        ((continuousOn_extChartAt α).mono (hC₀_sub.trans he_src))).image
        b₀.equivFunL.continuous
    have hC_sub : C ⊆ Ω := image_mono (image_mono hC₀_sub)
    have hC_ne : C.Nonempty := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hC₀_emp
      exact ⟨b₀.equivFunL (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩⟩
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have hρ_cont : ContinuousOn (fun t ↦ TauCeti.chartVolumeDensity (I := I) α (φ t)) Ω := by
      have hφ_cont : ContinuousOn φ Ω := by
        have h1 : MapsTo b₀.equivFunL.symm Ω e.target := by
          rintro t ⟨q, ⟨x, hx, rfl⟩, rfl⟩
          rw [b₀.equivFunL.symm_apply_apply]; exact e.map_source (he_src hx)
        exact (continuousOn_extChartAt_symm α).comp b₀.equivFunL.symm.continuous.continuousOn h1
      have hφ_base : MapsTo φ Ω (trivializationAt E (TangentSpace I) α).baseSet := by
        rintro t ⟨q, ⟨x, hx, rfl⟩, rfl⟩
        simpa [φ, b₀.equivFunL.symm_apply_apply, e.left_inv (he_src hx)] using hW₀_src hx
      exact (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.comp
        hφ_cont hφ_base
    have hρ_pos : ∀ t ∈ Ω, 0 < TauCeti.chartVolumeDensity (I := I) α (φ t) := by
      rintro t ⟨q, ⟨x, hx, rfl⟩, rfl⟩
      dsimp [φ]; rw [b₀.equivFunL.symm_apply_apply, e.left_inv (he_src hx)]
      exact TauCeti.chartVolumeDensity_pos (I := I) α
        (by rw [TangentBundle.trivializationAt_baseSet]; exact hW₀_src hx)
    let η' : ℝ := min (η / 3) 1
    have hη' : 0 < η' := lt_min (by positivity) one_pos
    have hη'_sq : (1 + η') ^ 2 ≤ 1 + η := by
      have h1 : η' ≤ η / 3 := min_le_left _ _
      have h2 : η' ≤ 1 := min_le_right _ _
      nlinarith
    have hloc (t : C) : ∃ r : ℝ, 0 < r ∧ closedBall (t : Fin d → ℝ) (2 * r) ⊆ Ω ∧
        ∀ y ∈ closedBall (t : Fin d → ℝ) (2 * r),
          (1 + η')⁻¹ * TauCeti.chartVolumeDensity (I := I) α (φ t) ≤
            TauCeti.chartVolumeDensity (I := I) α (φ y) ∧
          TauCeti.chartVolumeDensity (I := I) α (φ y) ≤
            (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ t) := by
      have htΩ : (t : Fin d → ℝ) ∈ Ω := hC_sub t.2
      have hρt : 0 < TauCeti.chartVolumeDensity (I := I) α (φ t) := hρ_pos t htΩ
      let lb := (1 + η')⁻¹ * TauCeti.chartVolumeDensity (I := I) α (φ t)
      let ub := (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ t)
      have hIcc : Icc lb ub ∈ 𝓝 (TauCeti.chartVolumeDensity (I := I) α (φ t)) :=
        Icc_mem_nhds
          (by dsimp [lb]; nlinarith [inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + η')])
          (by dsimp [ub]; nlinarith)
      have hnhds : (fun y ↦ TauCeti.chartVolumeDensity (I := I) α (φ y)) ⁻¹' Icc lb ub ∈
          𝓝 (t : Fin d → ℝ) :=
        ((hρ_cont.continuousWithinAt htΩ).continuousAt (hΩ_open.mem_nhds htΩ)).preimage_mem_nhds
          hIcc
      obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (Filter.inter_mem (hΩ_open.mem_nhds htΩ) hnhds)
      refine ⟨R / 2, half_pos hR, fun y hy ↦ (hRsub (by simpa [mul_div_cancel₀] using hy)).1,
        fun y hy ↦ (hRsub (by simpa [mul_div_cancel₀] using hy)).2⟩
    choose r_t hr_t hball_Ω hball_ρ using hloc
    obtain ⟨S_cov, hS_cov⟩ := hC_cp.elim_finite_subcover
      (fun t : C ↦ ball (t : Fin d → ℝ) (r_t t)) (fun _ ↦ isOpen_ball)
      (fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (hr_t ⟨t, ht⟩)⟩)
    have hS_ne : S_cov.Nonempty := by
      obtain ⟨t₀, ht₀⟩ := hC_ne
      have := hS_cov ht₀
      simp only [mem_iUnion, exists_prop] at this
      exact ⟨this.choose, this.choose_spec.1⟩
    let h : ℝ := S_cov.inf' hS_ne r_t
    have hh : 0 < h := (Finset.lt_inf'_iff hS_ne).2 fun t _ ↦ hr_t t
    obtain ⟨R₀, hR₀_pos, hC_ball⟩ :
        ∃ R₀ : ℝ, 0 < R₀ ∧ C ⊆ closedBall 0 R₀ := by
      obtain ⟨R₁, hR₁⟩ := hC_cp.isBounded.subset_closedBall 0
      exact ⟨max R₁ 1, by positivity,
        hR₁.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    obtain ⟨N_grid, hN_grid⟩ := exists_nat_gt (R₀ / h + 1)
    let I_int : Finset ℤ := Finset.Icc (-(N_grid : ℤ)) (N_grid : ℤ)
    let K_all : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ I_int
    let boxCenter (k : Fin d → ℤ) : Fin d → ℝ := fun j ↦ ((k j : ℝ) + 1 / 2) * h
    let boxSet (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
      Set.pi univ fun j ↦ Icc ((k j : ℝ) * h) (((k j : ℝ) + 1) * h)
    let G : Finset (Fin d → ℤ) := K_all.filter fun k ↦ (C ∩ boxSet k).Nonempty
    have hC_cov_G : C ⊆ ⋃ k ∈ G, boxSet k := fun z hz ↦ by
      let k : Fin d → ℤ := fun j ↦ ⌊z j / h⌋
      have hk_mem : k ∈ K_all := Fintype.mem_piFinset.2 fun j ↦ by
        have hzj : |z j| ≤ R₀ :=
          (norm_le_pi_norm z j).trans (mem_closedBall_zero_iff.1 (hC_ball hz))
        have hdiv : -(N_grid : ℝ) < z j / h ∧ z j / h < (N_grid : ℝ) := by
          have h1 : z j / h ≤ R₀ / h := div_le_div_of_nonneg_right (abs_le.1 hzj).2 hh.le
          have h2 : -(R₀ / h) ≤ z j / h := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.1 hzj).1 hh.le
          constructor <;> linarith
        refine Finset.mem_Icc.2 ⟨?_, ?_⟩
        · exact Int.le_floor.2 (by exact_mod_cast hdiv.1.le)
        · exact Int.floor_le_iff.2 (by push_cast; linarith)
      have hz_box : z ∈ boxSet k := fun j _ ↦ by
        have h1 := Int.floor_le (z j / h)
        have h2 := Int.lt_floor_add_one (z j / h)
        rw [le_div_iff₀ hh] at h1; rw [div_lt_iff₀ hh] at h2
        exact ⟨h1, by linarith⟩
      exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk_mem, ⟨z, hz, hz_box⟩⟩, hz_box⟩
    have hbox_in_cov (k : Fin d → ℤ) (hk : k ∈ G) :
        ∃ t ∈ S_cov, boxSet k ⊆ closedBall (t : Fin d → ℝ) (2 * r_t t) := by
      obtain ⟨z, hzC, hz_box⟩ := (Finset.mem_filter.1 hk).2
      have hcov := hS_cov hzC
      simp only [mem_iUnion, exists_prop] at hcov
      obtain ⟨t, htS, hzt⟩ := hcov
      refine ⟨t, htS, fun y hy ↦ ?_⟩
      have hyz : ‖y - z‖ ≤ h := (pi_norm_le_iff_of_nonneg hh.le).2 fun j ↦ by
        have hyj := hy j (mem_univ j)
        have hzj := hz_box j (mem_univ j)
        dsimp only [boxSet, mem_univ, mem_Icc] at hyj hzj
        rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
        constructor <;> linarith [hyj.1, hyj.2, hzj.1, hzj.2]
      have hht : h ≤ r_t t := Finset.inf'_le _ htS
      rw [mem_closedBall, dist_eq_norm]
      calc ‖y - t‖ = ‖(y - z) + (z - t)‖ := by abel_nf
        _ ≤ ‖y - z‖ + ‖z - t‖ := norm_add_le _ _
        _ ≤ h + r_t t := add_le_add hyz (mem_ball_iff_norm.1 hzt).le
        _ ≤ 2 * r_t t := by linarith
    choose cov_t hcov_t hbox_ball using hbox_in_cov
    let M_ρ : ℝ := S_cov.sup' hS_ne fun t ↦
      (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ t)
    have hM_ρ : 0 ≤ M_ρ := by
      obtain ⟨t₀, ht₀⟩ := hS_ne
      exact (mul_nonneg (by linarith)
        (TauCeti.chartVolumeDensity_nonneg (I := I) α (φ t₀))).trans
        (Finset.le_sup' (s := S_cov)
          (fun t ↦ (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ t)) ht₀)
    have htend : Tendsto (fun τ : ℝ ↦ (G.card : ℝ) * M_ρ * (h ^ d - (h - 2 * τ) ^ d))
        (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun τ : ℝ ↦ (G.card : ℝ) * M_ρ * (h ^ d - (h - 2 * τ) ^ d) :=
        continuous_const.mul (continuous_const.sub ((continuous_const.sub
          (continuous_const.mul continuous_id)).pow d))
      simpa using hc.tendsto 0
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨δ_τ, hδ_τ, hδ_sub⟩ :=
      Metric.eventually_nhds_iff.1 (htend (ε₀ / 2) (half_pos hε₀))
    let τ : ℝ := min (h / 4) (δ_τ / 2)
    have hτ0 : 0 < τ := lt_min (by positivity) (half_pos hδ_τ)
    have hτh : τ < h / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hτ_err : (G.card : ℝ) * M_ρ * (h ^ d - (h - 2 * τ) ^ d) < ε₀ / 2 := by
      have h1 := hδ_sub (show dist τ 0 < δ_τ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
        exact (min_le_right _ _).trans_lt (by linarith))
      have hnn : 0 ≤ (G.card : ℝ) * M_ρ * (h ^ d - (h - 2 * τ) ^ d) := by
        have hpow : (h - 2 * τ) ^ d ≤ h ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_ρ) (sub_nonneg.2 hpow)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
      exact h1
    let N := G.card
    let eG : Fin N ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    let c : Fin N → E := fun i ↦ b₀.equivFunL.symm (boxCenter (eG i).1)
    let w : Fin N → (Fin d → ℝ) := fun _ _ ↦ h / 2 - τ
    let ρ₀ : Fin N → ℝ := fun i ↦
      (1 + η')⁻¹ * TauCeti.chartVolumeDensity (I := I) α (φ (cov_t (eG i).1 (eG i).2))
    have hw_pos (i : Fin N) (j : Fin d) : 0 < w i j := by dsimp [w]; linarith
    have hbox_eq (k : Fin d → ℤ) (δ' : ℝ) (hδ' : 0 ≤ δ') :
        b₀.equivFunL.symm '' (Set.pi univ fun j ↦ Icc (k j * h + δ') ((k j + 1) * h - δ')) =
          closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - δ') := by
      ext p; constructor
      · rintro ⟨t, ht, rfl⟩ j
        have h1 : b₀.equivFun (b₀.equivFunL.symm t - b₀.equivFunL.symm (boxCenter k)) j =
            t j - boxCenter k j := by
          rw [← map_sub]; exact congrArg (· j) (b₀.equivFunL.apply_symm_apply _)
        rw [h1, abs_le]; have htj := ht j (mem_univ j)
        dsimp [boxCenter]; constructor <;> linarith [htj.1, htj.2]
      · intro hp; refine ⟨b₀.equivFunL p, fun j _ ↦ ?_, b₀.equivFunL.symm_apply_apply p⟩
        have h1 : b₀.equivFun (p - b₀.equivFunL.symm (boxCenter k)) j =
            b₀.equivFunL p j - boxCenter k j := by
          rw [map_sub, Pi.sub_apply]; congr 1
          exact congrArg (· j) (b₀.equivFunL.apply_symm_apply (boxCenter k))
        have hpj := abs_le.1 (hp j); rw [h1] at hpj
        dsimp [boxCenter] at hpj; constructor <;> linarith [hpj.1, hpj.2]
    have hbox_sub_Ω (k : Fin d → ℤ) (hk : k ∈ G) : boxSet k ⊆ Ω :=
      (hbox_ball k hk).trans (hball_Ω (cov_t k hk))
    have hbox_in_target (k : Fin d → ℤ) (hk : k ∈ G) :
        b₀.equivFunL.symm '' boxSet k ⊆ interior e.target := by
      have himg_open : IsOpen (b₀.equivFunL.symm '' Ω) :=
        b₀.equivFunL.symm.toHomeomorph.isOpen_image.2 hΩ_open
      have himg_sub : b₀.equivFunL.symm '' Ω ⊆ e.target := by
        rintro p ⟨t, ⟨q, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        rw [b₀.equivFunL.symm_apply_apply]; exact e.map_source (he_src hx)
      exact (image_mono (hbox_sub_Ω k hk)).trans (interior_maximal himg_sub himg_open)
    have hinner_sub_box (k : Fin d → ℤ) :
        closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ) ⊆
          b₀.equivFunL.symm '' boxSet k := by
      rw [← hbox_eq k τ hτ0.le]
      refine image_mono fun t ht j hj ↦ ?_
      have htj := ht j hj; exact ⟨by linarith [htj.1], by linarith [htj.2]⟩
    refine ⟨N, c, w, ρ₀, hw_pos,
      fun i ↦ (hinner_sub_box _).trans (hbox_in_target _ (eG i).2),
      fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
    · rintro x ⟨p, hp, rfl⟩
      have hp' := hinner_sub_box (eG i).1 hp
      obtain ⟨t, ht_box, rfl⟩ := hp'
      have htΩ : t ∈ Ω := hbox_sub_Ω _ (eG i).2 ht_box
      obtain ⟨q, ⟨z, hz, rfl⟩, hqt⟩ := htΩ
      have h1 : b₀.equivFunL.symm t = e z := by
        rw [← hqt]; exact b₀.equivFunL.symm_apply_apply _
      rwa [h1, e.left_inv (he_src hz)]
    · refine Set.disjoint_left.2 fun x hxi hxj ↦ hij ?_
      obtain ⟨pi, hpi, rfl⟩ := hxi
      obtain ⟨pj, hpj, hpje⟩ := hxj
      have hpi_t : pi ∈ e.target := interior_subset
        ((hinner_sub_box (eG i).1).trans (hbox_in_target _ (eG i).2) hpi)
      have hpj_t : pj ∈ e.target := interior_subset
        ((hinner_sub_box (eG j).1).trans (hbox_in_target _ (eG j).2) hpj)
      have hpeq : pj = pi := by
        have := congrArg e hpje
        rwa [e.right_inv hpj_t, e.right_inv hpi_t] at this
      rw [hpeq] at hpj
      rw [← hbox_eq (eG i).1 τ hτ0.le] at hpi
      rw [← hbox_eq (eG j).1 τ hτ0.le] at hpj
      obtain ⟨ti, hti, hti_eq⟩ := hpi
      obtain ⟨tj, htj, htj_eq⟩ := hpj
      have hteq : ti = tj := b₀.equivFunL.symm.injective (hti_eq.trans htj_eq.symm)
      have hkeq : (eG i).1 = (eG j).1 := by
        ext r
        have h1 := hti r (mem_univ r); have h2 := htj r (mem_univ r); rw [← hteq] at h2
        have hlt1 : ((eG i).1 r : ℝ) * h < ((eG j).1 r : ℝ) * h + h := by linarith [h1.1, h2.2]
        have hlt2 : ((eG j).1 r : ℝ) * h < ((eG i).1 r : ℝ) * h + h := by linarith [h2.1, h1.2]
        have hi_lt : ((eG i).1 r : ℝ) < ((eG j).1 r : ℝ) + 1 := by nlinarith
        have hj_lt : ((eG j).1 r : ℝ) < ((eG i).1 r : ℝ) + 1 := by nlinarith
        have hi_z : (eG i).1 r < (eG j).1 r + 1 := by exact_mod_cast hi_lt
        have hj_z : (eG j).1 r < (eG i).1 r + 1 := by exact_mod_cast hj_lt
        omega
      exact eG.injective (Subtype.ext hkeq)
    · have htΩ : (cov_t (eG i).1 (eG i).2 : Fin d → ℝ) ∈ Ω :=
        hC_sub (cov_t (eG i).1 (eG i).2).2
      refine ⟨mul_pos (inv_pos.2 (by linarith)) (hρ_pos _ htΩ), fun x hx ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := hx
      have hp' := hinner_sub_box (eG i).1 hp
      obtain ⟨t, ht_box, rfl⟩ := hp'
      have htb := hbox_ball _ (eG i).2 ht_box
      have hbd := hball_ρ (cov_t (eG i).1 (eG i).2) t htb
      refine ⟨hbd.1, hbd.2.trans ?_⟩
      calc (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ (cov_t (eG i).1 (eG i).2))
          = (1 + η') ^ 2 * ρ₀ i := by
            dsimp [ρ₀]; field_simp [(by linarith : 1 + η' ≠ 0)]
        _ ≤ (1 + η) * ρ₀ i :=
            mul_le_mul_of_nonneg_right hη'_sq (mul_nonneg (inv_nonneg.2 (by linarith))
              (TauCeti.chartVolumeDensity_nonneg _ _))
    · let outerBox (k : Fin d → ℤ) : Set M := e.symm '' (b₀.equivFunL.symm '' boxSet k)
      let innerBox (i : Fin N) : Set M :=
        e.symm '' closedCoordBox b₀ (c i) (w i)
      have hC₀_sub_outer : C₀ ⊆ ⋃ k ∈ G, outerBox k := fun x hx ↦ by
        have hxW : x ∈ W₀ := hC₀_sub hx
        have hbx : b₀.equivFunL (e x) ∈ C := ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨k, hkG, hkb⟩ := mem_iUnion₂.1 (hC_cov_G hbx)
        refine mem_iUnion₂.2
          ⟨k, hkG, b₀.equivFunL.symm (b₀.equivFunL (e x)), ⟨_, hkb, rfl⟩, ?_⟩
        rw [b₀.equivFunL.symm_apply_apply, e.left_inv (he_src hxW)]
      have hdiff_sub : W₀ \ ⋃ i, innerBox i ⊆
          (W₀ \ C₀) ∪ ⋃ k ∈ G, e.symm '' (b₀.equivFunL.symm '' boxSet k \
            closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ)) := by
        intro x ⟨hxW, hx_not⟩
        by_cases hxC : x ∈ C₀
        · right
          obtain ⟨k, hkG, p, hp_box, rfl⟩ := mem_iUnion₂.1 (hC₀_sub_outer hxC)
          refine mem_iUnion₂.2 ⟨k, hkG, p, ⟨hp_box, fun hp_in ↦ hx_not ?_⟩, rfl⟩
          exact mem_iUnion.2 ⟨eG.symm ⟨k, hkG⟩, ⟨p, by simpa [c, w] using hp_in, rfl⟩⟩
        · exact Or.inl ⟨hxW, hxC⟩
      have hbox_diff_meas (k : Fin d → ℤ) (hk : k ∈ G) :
          m (e.symm '' (b₀.equivFunL.symm '' boxSet k \
            closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ))) ≤
            ENNReal.ofReal (M_ρ * (h ^ d - (h - 2 * τ) ^ d)) := by
        let D_E : Set E := b₀.equivFunL.symm '' boxSet k \
          closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ)
        have hD_tgt : D_E ⊆ e.target := Set.sdiff_subset.trans
          ((hbox_in_target k hk).trans interior_subset)
        have hD_src : e.symm '' D_E ⊆ (chartAt H α).source := by
          rw [← extChartAt_source (I := I)]
          rintro _ ⟨p, hp, rfl⟩; exact e.map_target (hD_tgt hp)
        have h1 : b₀.equivFunL.symm '' boxSet k =
            closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2) := by
          simpa only [add_zero, sub_zero] using hbox_eq k 0 le_rfl
        have hD_meas_E : MeasurableSet D_E := by
          dsimp [D_E]; rw [h1]
          exact (isCompact_closedCoordBox _ _ _).measurableSet.diff
            (isCompact_closedCoordBox _ _ _).measurableSet
        have hD_meas_M : MeasurableSet (e.symm '' D_E) := by
          let K₁ := closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2)
          let K₂ := closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ)
          have hK₁_tgt : K₁ ⊆ e.target := by
            dsimp [K₁]; rw [← h1]; exact (hbox_in_target k hk).trans interior_subset
          have hK₂_tgt : K₂ ⊆ e.target :=
            (closedCoordBox_mono b₀ _ fun _ ↦ by linarith).trans hK₁_tgt
          have himg : e.symm '' D_E = e.symm '' K₁ \ e.symm '' K₂ := by
            dsimp [D_E]; rw [h1]
            ext x; constructor
            · rintro ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
              refine ⟨⟨p, hp₁, rfl⟩, fun ⟨q, hq₂, hqe⟩ ↦ hp₂ ?_⟩
              have heq : q = p := by
                have := congrArg e hqe
                rwa [e.right_inv (hK₂_tgt hq₂), e.right_inv (hK₁_tgt hp₁)] at this
              rwa [← heq]
            · rintro ⟨⟨p, hp₁, rfl⟩, hnot⟩
              exact ⟨p, ⟨hp₁, fun hp₂ ↦ hnot ⟨p, hp₂, rfl⟩⟩, rfl⟩
          rw [himg]
          have hc₁ : IsCompact (e.symm '' K₁) :=
            (isCompact_closedCoordBox _ _ _).image_of_continuousOn
              ((continuousOn_extChartAt_symm α).mono hK₁_tgt)
          have hc₂ : IsCompact (e.symm '' K₂) :=
            (isCompact_closedCoordBox _ _ _).image_of_continuousOn
              ((continuousOn_extChartAt_symm α).mono hK₂_tgt)
          exact hc₁.measurableSet.diff hc₂.measurableSet
        have h_eq_set : e '' (e.symm '' D_E) = D_E := by
          ext p; constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [e.right_inv (hD_tgt hq)]
          · intro hp; exact ⟨e.symm p, ⟨p, hp, rfl⟩, e.right_inv (hD_tgt hp)⟩
        have h_int : m (e.symm '' D_E) =
            ∫⁻ y in D_E, ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α (e.symm y))
              ∂b₀.addHaar := by
          have hset := TauCeti.setLIntegral_riemannianVolume_of_subset (I := I) hD_src hD_meas_M
            (fun _ ↦ 1)
          rw [setLIntegral_one] at hset
          simp only [mul_one] at hset
          dsimp only [e] at h_eq_set
          rw [h_eq_set] at hset; exact hset
        have h_le_M : ∫⁻ y in D_E, ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := I) α (e.symm y)) ∂b₀.addHaar ≤
            ENNReal.ofReal M_ρ * b₀.addHaar D_E := by
          calc ∫⁻ y in D_E, ENNReal.ofReal
                (TauCeti.chartVolumeDensity (I := I) α (e.symm y)) ∂b₀.addHaar
              ≤ ∫⁻ _ in D_E, ENNReal.ofReal M_ρ ∂b₀.addHaar := by
                refine setLIntegral_mono' hD_meas_E fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
                have hy_box : y ∈ b₀.equivFunL.symm '' boxSet k := hy.1
                obtain ⟨t, ht_box, rfl⟩ := hy_box
                have htb := hbox_ball k hk ht_box
                have hbd := (hball_ρ (cov_t k hk) t htb).2
                have hle : (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ (cov_t k hk)) ≤
                    M_ρ :=
                  Finset.le_sup' (s := S_cov)
                    (fun t : C ↦ (1 + η') * TauCeti.chartVolumeDensity (I := I) α (φ t))
                    (hcov_t k hk)
                exact hbd.trans hle
            _ = ENNReal.ofReal M_ρ * b₀.addHaar D_E := by rw [setLIntegral_const, mul_comm]
        have h_haar : b₀.addHaar D_E = ENNReal.ofReal (h ^ d - (h - 2 * τ) ^ d) := by
          have hsub :
              closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ) ⊆
              closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2) :=
            closedCoordBox_mono b₀ _ fun _ ↦ by linarith
          have hfin : b₀.addHaar (closedCoordBox b₀
              (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ)) ≠ ⊤ :=
            ((isCompact_closedCoordBox _ _ _).measure_lt_top).ne
          dsimp [D_E]; rw [h1, measure_sdiff hsub
            (isCompact_closedCoordBox _ _ _).nullMeasurableSet hfin,
            addHaar_closedCoordBox, addHaar_closedCoordBox]
          have hp1 : ∏ _ : Fin d, ENNReal.ofReal (2 * (h / 2)) = ENNReal.ofReal (h ^ d) := by
            simp only [show 2 * (h / 2) = h by ring, Finset.prod_const, Finset.card_fin,
              ← ENNReal.ofReal_pow hh.le]
          have hp2 : ∏ _ : Fin d, ENNReal.ofReal (2 * (h / 2 - τ)) =
              ENNReal.ofReal ((h - 2 * τ) ^ d) := by
            simp only [show 2 * (h / 2 - τ) = h - 2 * τ by ring, Finset.prod_const,
              Finset.card_fin, ← ENNReal.ofReal_pow (by linarith : 0 ≤ h - 2 * τ)]
          rw [hp1, hp2, ENNReal.ofReal_sub _ (pow_nonneg (by linarith) d)]
        rw [h_int]; refine h_le_M.trans_eq ?_
        rw [h_haar, ← ENNReal.ofReal_mul hM_ρ]
      calc m (W₀ \ ⋃ i, innerBox i)
          ≤ m ((W₀ \ C₀) ∪ ⋃ k ∈ G, e.symm '' (b₀.equivFunL.symm '' boxSet k \
              closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ))) :=
            measure_mono hdiff_sub
        _ ≤ m (W₀ \ C₀) + m (⋃ k ∈ G, e.symm '' (b₀.equivFunL.symm '' boxSet k \
              closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ))) :=
            measure_union_le _ _
        _ ≤ m (W₀ \ C₀) + ∑ k ∈ G, m (e.symm '' (b₀.equivFunL.symm '' boxSet k \
              closedCoordBox b₀ (b₀.equivFunL.symm (boxCenter k)) (fun _ ↦ h / 2 - τ))) :=
            add_le_add le_rfl (measure_biUnion_finset_le _ _)
        _ ≤ m (W₀ \ C₀) + ∑ _k ∈ G, ENNReal.ofReal (M_ρ * (h ^ d - (h - 2 * τ) ^ d)) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ hbox_diff_meas k hk)
        _ = m (W₀ \ C₀) +
              ENNReal.ofReal ((G.card : ℝ) * M_ρ * (h ^ d - (h - 2 * τ) ^ d)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
        _ < ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) :=
            ENNReal.add_lt_add hC₀_lt
              (ENNReal.ofReal_lt_ofReal_iff (half_pos hε₀) |>.2 hτ_err)
        _ = ENNReal.ofReal ε₀ := by
            rw [← ENNReal.ofReal_add (half_pos hε₀).le (half_pos hε₀).le, add_halves]

private lemma exists_fin_boxes_on_list (l : List M) :
    ∀ {W' K' : Set M}, IsOpen W' → W' ⊆ I.interior M →
      TauCeti.riemannianVolume I M W' < ⊤ →
      IsCompact K' → K' ⊆ W' → K' ⊆ ⋃ α ∈ l, (chartAt H α).source →
      ∀ {η ε₁ : ℝ}, 0 < η → 0 < ε₁ →
      let b₀ := Module.finBasis ℝ E
      ∃ (N : ℕ) (α : Fin N → M) (c : Fin N → E)
        (w : Fin N → (Fin (Module.finrank ℝ E) → ℝ)) (ρ₀ : Fin N → ℝ),
        (∀ i j, 0 < w i j) ∧
        (∀ i, closedCoordBox b₀ (c i) (w i) ⊆ interior (extChartAt I (α i)).target) ∧
        (∀ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i) ⊆ W') ∧
        Pairwise (Disjoint on fun i ↦
          (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i)) ∧
        (∀ i, 0 < ρ₀ i ∧
          ∀ x ∈ (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i),
          ρ₀ i ≤ TauCeti.chartVolumeDensity (I := I) (α i) x ∧
            TauCeti.chartVolumeDensity (I := I) (α i) x ≤ (1 + η) * ρ₀ i) ∧
        TauCeti.riemannianVolume I M
          (K' \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i)) <
          ENNReal.ofReal ε₁ := by
  induction l with
  | nil =>
    intro W' K' _ _ _ _ _ hK'_cov η ε₁ _ hε₁ b₀
    have hK'_emp : K' = ∅ := Set.eq_empty_of_subset (by simpa using hK'_cov) rfl
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, ?_⟩
    simp [hK'_emp, ENNReal.ofReal_pos.2 hε₁]
  | cons α ls ih =>
    intro W' K' hW' hW'_int hW'_fin hK'_cp hK'_sub hK'_cov η ε₁ hη hε₁ b₀
    let W₀ : Set M := W' ∩ (chartAt H α).source
    have hW₀_open : IsOpen W₀ := hW'.inter (chartAt H α).open_source
    have hW₀_fin : TauCeti.riemannianVolume I M W₀ < ⊤ :=
      (measure_mono inter_subset_left).trans_lt hW'_fin
    obtain ⟨N₁, c₁, w₁, ρ₁, hw₁, ht₁, hsub₁, hdisj₁, hosc₁, herr₁⟩ :=
      exists_fin_boxes_in_chart α hW₀_open inter_subset_right
        (inter_subset_left.trans hW'_int) hW₀_fin hη (half_pos hε₁)
    let U₁ : Set M :=
      ⋃ i : Fin N₁, (extChartAt I α).symm '' closedCoordBox b₀ (c₁ i) (w₁ i)
    have hU₁_cp : IsCompact U₁ := isCompact_iUnion fun i ↦ by
      refine (isCompact_closedCoordBox b₀ (c₁ i) (w₁ i)).image_of_continuousOn ?_
      exact (continuousOn_extChartAt_symm α).mono ((ht₁ i).trans interior_subset)
    let W'' : Set M := W' \ U₁
    let K'' : Set M := K' \ (chartAt H α).source
    have hW''_open : IsOpen W'' := hW'.sdiff hU₁_cp.isClosed
    have hW''_int : W'' ⊆ I.interior M := sdiff_subset.trans hW'_int
    have hW''_fin : TauCeti.riemannianVolume I M W'' < ⊤ :=
      (measure_mono sdiff_subset).trans_lt hW'_fin
    have hK''_cp : IsCompact K'' := hK'_cp.diff (chartAt H α).open_source
    have hK''_sub : K'' ⊆ W'' := fun x ⟨hxK, hxnsrc⟩ ↦ ⟨hK'_sub hxK, fun hxU ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
      exact hxnsrc (hsub₁ i hxi).2⟩
    have hK''_cov : K'' ⊆ ⋃ β ∈ ls, (chartAt H β).source := fun x ⟨hxK, hxnsrc⟩ ↦ by
      have hx := hK'_cov hxK
      simp only [List.mem_cons, mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨β, rfl | hβ, hxβ⟩
      · exact absurd hxβ hxnsrc
      · exact ⟨β, hβ, hxβ⟩
    obtain ⟨N₂, α₂, c₂, w₂, ρ₂, hw₂, ht₂, hsub₂,
        hdisj₂, hosc₂, herr₂⟩ :=
      ih hW''_open hW''_int hW''_fin hK''_cp hK''_sub
        hK''_cov hη (half_pos hε₁)
    let eSum : Fin (N₁ + N₂) ≃ Fin N₁ ⊕ Fin N₂ := finSumFinEquiv.symm
    let α' : Fin (N₁ + N₂) → M := Sum.elim (fun _ ↦ α) α₂ ∘ eSum
    let c' : Fin (N₁ + N₂) → E := Sum.elim c₁ c₂ ∘ eSum
    let w' : Fin (N₁ + N₂) → (Fin (Module.finrank ℝ E) → ℝ) :=
      Sum.elim w₁ w₂ ∘ eSum
    let ρ' : Fin (N₁ + N₂) → ℝ := Sum.elim ρ₁ ρ₂ ∘ eSum
    have hbox_eq (i : Fin (N₁ + N₂)) :
        (extChartAt I (α' i)).symm '' closedCoordBox b₀ (c' i) (w' i) =
          match eSum i with
          | .inl j => (extChartAt I α).symm '' closedCoordBox b₀ (c₁ j) (w₁ j)
          | .inr j => (extChartAt I (α₂ j)).symm '' closedCoordBox b₀ (c₂ j) (w₂ j) := by
      cases h : eSum i with
      | inl j => simp [α', c', w', h]
      | inr j => simp [α', c', w', h]
    refine ⟨N₁ + N₂, α', c', w', ρ', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; cases h : eSum i <;> simp [w', h, hw₁, hw₂]
    · intro i
      cases h : eSum i with
      | inl j => simpa [α', c', w', h] using ht₁ j
      | inr j => simpa [α', c', w', h] using ht₂ j
    · intro i; rw [hbox_eq i]; cases eSum i with
      | inl j => exact (hsub₁ j).trans inter_subset_left
      | inr j => exact (hsub₂ j).trans sdiff_subset
    · intro i₁ i₂ hne
      have hne' : eSum i₁ ≠ eSum i₂ := fun h ↦ hne (eSum.injective h)
      dsimp [Function.onFun]
      change Disjoint ((extChartAt I (α' i₁)).symm '' closedCoordBox b₀ (c' i₁) (w' i₁))
        ((extChartAt I (α' i₂)).symm '' closedCoordBox b₀ (c' i₂) (w' i₂))
      rw [hbox_eq i₁, hbox_eq i₂]
      cases h₁ : eSum i₁ with
      | inl j₁ => cases h₂ : eSum i₂ with
        | inl j₂ =>
          have hj : j₁ ≠ j₂ := fun h ↦ hne' (h₁.trans (h ▸ h₂.symm))
          exact hdisj₁ hj
        | inr j₂ =>
          refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
          exact (hsub₂ j₂ hx₂).2 (mem_iUnion.2 ⟨j₁, hx₁⟩)
      | inr j₁ => cases h₂ : eSum i₂ with
        | inl j₂ =>
          refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
          exact (hsub₂ j₁ hx₁).2 (mem_iUnion.2 ⟨j₂, hx₂⟩)
        | inr j₂ =>
          have hj : j₁ ≠ j₂ := fun h ↦ hne' (h₁.trans (h ▸ h₂.symm))
          exact hdisj₂ hj
    · intro i
      cases h : eSum i with
      | inl j => simpa [α', ρ', c', w', h] using hosc₁ j
      | inr j => simpa [α', ρ', c', w', h] using hosc₂ j
    · have hcov_sub :
          K' \ ⋃ i, (extChartAt I (α' i)).symm '' closedCoordBox b₀ (c' i) (w' i) ⊆
          (W₀ \ U₁) ∪ (K'' \ ⋃ j,
            (extChartAt I (α₂ j)).symm '' closedCoordBox b₀ (c₂ j) (w₂ j)) := by
        intro x ⟨hxK, hx_not⟩
        by_cases hxsrc : x ∈ (chartAt H α).source
        · left; refine ⟨⟨hK'_sub hxK, hxsrc⟩, fun hxU ↦ hx_not ?_⟩
          obtain ⟨j, hxj⟩ := mem_iUnion.1 hxU
          refine mem_iUnion.2 ⟨eSum.symm (.inl j), ?_⟩
          have he := hbox_eq (eSum.symm (.inl j))
          simp only [Equiv.apply_symm_apply] at he
          rwa [he]
        · right; refine ⟨⟨hxK, hxsrc⟩, fun hxU ↦ hx_not ?_⟩
          obtain ⟨j, hxj⟩ := mem_iUnion.1 hxU
          refine mem_iUnion.2 ⟨eSum.symm (.inr j), ?_⟩
          have he := hbox_eq (eSum.symm (.inr j))
          simp only [Equiv.apply_symm_apply] at he
          rwa [he]
      calc TauCeti.riemannianVolume I M
              (K' \ ⋃ i, (extChartAt I (α' i)).symm '' closedCoordBox b₀ (c' i) (w' i))
          ≤ TauCeti.riemannianVolume I M ((W₀ \ U₁) ∪ (K'' \ ⋃ j,
              (extChartAt I (α₂ j)).symm '' closedCoordBox b₀ (c₂ j) (w₂ j))) :=
            measure_mono hcov_sub
        _ ≤ TauCeti.riemannianVolume I M (W₀ \ U₁) + TauCeti.riemannianVolume I M
              (K'' \ ⋃ j,
                (extChartAt I (α₂ j)).symm '' closedCoordBox b₀ (c₂ j) (w₂ j)) :=
            measure_union_le _ _
        _ < ENNReal.ofReal (ε₁ / 2) + ENNReal.ofReal (ε₁ / 2) :=
            ENNReal.add_lt_add herr₁ herr₂
        _ = ENNReal.ofReal ε₁ := by
            rw [← ENNReal.ofReal_add (half_pos hε₁).le (half_pos hε₁).le, add_halves]

/-- **Open-set coordinate-box covering**: for any finite-volume open subset `W ⊆ I.interior M`
and tolerances `η, ε₀ > 0`, there exist finitely many pairwise disjoint coordinate boxes inside
`W` (each in some chart `(chartAt H (α i))` with `chartVolumeDensity` oscillating by at most
`1 + η`) leaving at most `ENNReal.ofReal ε₀` of `W` uncovered. -/
theorem exists_fin_boxes_subset_isOpen {W : Set M} (hW : IsOpen W)
    (hW_int : W ⊆ I.interior M) (hW_fin : TauCeti.riemannianVolume I M W < ⊤)
    {η ε₀ : ℝ} (hη : 0 < η) (hε₀ : 0 < ε₀) :
    let b₀ := Module.finBasis ℝ E
    ∃ (N : ℕ) (α : Fin N → M) (c : Fin N → E)
      (w : Fin N → (Fin (Module.finrank ℝ E) → ℝ)) (ρ₀ : Fin N → ℝ),
      (∀ i j, 0 < w i j) ∧
      (∀ i, closedCoordBox b₀ (c i) (w i) ⊆ interior (extChartAt I (α i)).target) ∧
      (∀ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i) ⊆ W) ∧
      Pairwise (Disjoint on fun i ↦
        (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i)) ∧
      (∀ i, 0 < ρ₀ i ∧
        ∀ x ∈ (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i),
        ρ₀ i ≤ TauCeti.chartVolumeDensity (I := I) (α i) x ∧
          TauCeti.chartVolumeDensity (I := I) (α i) x ≤ (1 + η) * ρ₀ i) ∧
      TauCeti.riemannianVolume I M
        (W \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i)) <
        ENNReal.ofReal ε₀ := by
  intro b₀
  let m := TauCeti.riemannianVolume I M
  have : Measure.Regular m := regular_riemannianVolume
  obtain ⟨K, hK_sub, hK_cp, hK_lt⟩ := hW.measurableSet.exists_isCompact_sdiff_lt hW_fin.ne
    (ENNReal.ofReal_pos.2 (half_pos hε₀)).ne'
  obtain ⟨s, hs_cov⟩ := hK_cp.elim_finite_subcover (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩)
  have hK_cov : K ⊆ ⋃ α ∈ s.toList, (chartAt H α).source := fun x hx ↦ by
    have h1 := hs_cov hx; simp only [mem_iUnion, exists_prop] at h1 ⊢
    obtain ⟨α, hα, hxα⟩ := h1; exact ⟨α, Finset.mem_toList.2 hα, hxα⟩
  obtain ⟨N, α, c, w, ρ₀, hw, ht, hsub, hdisj, hosc, herr⟩ :=
    exists_fin_boxes_on_list s.toList hW hW_int hW_fin hK_cp hK_sub hK_cov hη (half_pos hε₀)
  refine ⟨N, α, c, w, ρ₀, hw, ht, hsub, hdisj, hosc, ?_⟩
  have hdiff_sub : W \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i) ⊆
      (W \ K) ∪ (K \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i)) := by
    intro x ⟨hxW, hxU⟩
    by_cases hxK : x ∈ K
    · exact Or.inr ⟨hxK, hxU⟩
    · exact Or.inl ⟨hxW, hxK⟩
  calc m (W \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i))
      ≤ m ((W \ K) ∪
          (K \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i))) :=
        measure_mono hdiff_sub
    _ ≤ m (W \ K) +
          m (K \ ⋃ i, (extChartAt I (α i)).symm '' closedCoordBox b₀ (c i) (w i)) :=
        measure_union_le _ _
    _ < ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) := ENNReal.add_lt_add hK_lt herr
    _ = ENNReal.ofReal ε₀ := by
        rw [← ENNReal.ofReal_add (half_pos hε₀).le (half_pos hε₀).le, add_halves]

end BoxCovering

end Manifold

/-! ### 2. 1D Coordinate Slicing of Coordinate Boxes -/

namespace MeasureTheory

section BoxSlicing

/-- Slices a coordinate box `closedCoordBox b c w` (`0 < d`, `0 < w j`) along coordinate `0` into
`k` pairwise disjoint sub-boxes of prescribed positive proportions `p i` (`∑ i, p i = 1`) and
shrink factor `1 - δ_gap` (`0 < δ_gap < 1`). -/
theorem coordBox_slice_coordZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) ℝ E) (c : E) (w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    {k : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    {δ_gap : ℝ} (hδ0 : 0 < δ_gap) (hδ1 : δ_gap < 1) :
    ∃ (c' : Fin k → E) (w' : Fin k → (Fin d → ℝ)),
      (∀ i j, 0 < w' i j) ∧
      (∀ i, closedCoordBox b (c' i) (w' i) ⊆ closedCoordBox b c w) ∧
      Pairwise (Disjoint on fun i ↦ closedCoordBox b (c' i) (w' i)) ∧
      (∀ i, (∏ j, w' i j) = (1 - δ_gap) * p i * ∏ j, w j) ∧
      (∀ i, b.addHaar (closedCoordBox b (c' i) (w' i)) =
        ENNReal.ofReal ((1 - δ_gap) * p i) * b.addHaar (closedCoordBox b c w)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let P : Fin k → ℝ := fun i ↦ ∑ m : Fin k, if m < i then p m else 0
  have hP_nonneg (i : Fin k) : 0 ≤ P i :=
    Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact (hp m).le; exact le_rfl]
  have hP_step {i j : Fin k} (hij : i < j) : P i + p i ≤ P j := by
    have hsub : P i + p i = ∑ m : Fin k, if m ≤ i then p m else 0 := by
      dsimp [P]
      have hsplit : ∀ m : Fin k,
          (if m ≤ i then p m else 0) = (if m < i then p m else 0) + (if m = i then p m else 0) :=
        fun m ↦ by
          rcases lt_trichotomy m i with h1 | rfl | h2
          · simp [h1, h1.le, h1.ne]
          · simp
          · simp [h2.not_gt, h2.not_ge, h2.ne']
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsub]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (h1.trans_lt hij))
    · exact (hp m).le
    · exact le_rfl
  have hP_end (i : Fin k) : P i + p i ≤ 1 := by
    rw [← hp_sum]
    have hsub : P i + p i = ∑ m : Fin k, if m ≤ i then p m else 0 := by
      dsimp [P]
      have hsplit : ∀ m : Fin k,
          (if m ≤ i then p m else 0) = (if m < i then p m else 0) + (if m = i then p m else 0) :=
        fun m ↦ by
          rcases lt_trichotomy m i with h1 | rfl | h2
          · simp [h1, h1.le, h1.ne]
          · simp
          · simp [h2.not_gt, h2.not_ge, h2.ne']
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsub]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact (hp m).le]
  let off : Fin k → ℝ := fun i ↦ (-1 + 2 * P i + p i) * w i₀
  let c' : Fin k → E := fun i ↦ c + off i • b i₀
  let w' : Fin k → (Fin d → ℝ) := fun i j ↦
    if j = i₀ then (1 - δ_gap) * p i * w i₀ else w j
  have hw'_pos (i : Fin k) (j : Fin d) : 0 < w' i j := by
    dsimp [w']; split_ifs
    · exact mul_pos (mul_pos (sub_pos.2 hδ1) (hp i)) (hw i₀)
    · exact hw j
  have hcoord0 (i : Fin k) (q : E) :
      b.equivFun (q - c) i₀ = b.equivFun (q - c' i) i₀ + off i := by
    rw [show q - c = (q - c' i) + off i • b i₀ by dsimp [c']; abel, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self]
    simp
  refine ⟨c', w', hw'_pos, fun i q hq j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hj : j = i₀
    · subst hj
      have h1 := abs_le.1 (hq i₀)
      simp only [w', ↓reduceIte] at h1
      rw [hcoord0 i q, abs_le]
      have hPi0 : 0 ≤ P i := hP_nonneg i
      have hPi1 : P i + p i ≤ 1 := hP_end i
      have hgap : 0 ≤ δ_gap * p i := mul_nonneg hδ0.le (hp i).le
      have hlo : -w i₀ ≤ (-1 + 2 * P i + δ_gap * p i) * w i₀ := by
        calc -w i₀ = (-1) * w i₀ := by ring
          _ ≤ (-1 + 2 * P i + δ_gap * p i) * w i₀ :=
            mul_le_mul_of_nonneg_right (by linarith) (hw i₀).le
      have hhi : (-1 + 2 * P i + 2 * p i - δ_gap * p i) * w i₀ ≤ w i₀ := by
        calc (-1 + 2 * P i + 2 * p i - δ_gap * p i) * w i₀ ≤ 1 * w i₀ :=
            mul_le_mul_of_nonneg_right (by linarith) (hw i₀).le
          _ = w i₀ := one_mul _
      change -w i₀ ≤ b.equivFun (q - c' i) i₀ + off i ∧
        b.equivFun (q - c' i) i₀ + off i ≤ w i₀
      constructor <;> [linarith [h1.1, show -((1 - δ_gap) * p i * w i₀) + off i =
        (-1 + 2 * P i + δ_gap * p i) * w i₀ by dsimp [off]; ring];
        linarith [h1.2, show (1 - δ_gap) * p i * w i₀ + off i =
          (-1 + 2 * P i + 2 * p i - δ_gap * p i) * w i₀ by dsimp [off]; ring]]
    · have heq : b.equivFun (q - c) j = b.equivFun (q - c' i) j := by
        rw [show q - c = (q - c' i) + off i • b i₀ by dsimp [c']; abel, map_add, map_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self,
          ite_eq_right (fun h ↦ hj h.symm), mul_zero, add_zero]
      rw [heq]; simpa [w', hj] using hq j
  · refine Set.disjoint_left.2 fun q hqi hqj ↦ ?_
    have he1 : (b.repr (q - c' i)) i₀ = b.equivFun (q - c' i) i₀ := rfl
    have he2 : (b.repr (q - c' j)) i₀ = b.equivFun (q - c' j) i₀ := rfl
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi1 := (abs_le.1 (hqi i₀)).2
      have hj1 := (abs_le.1 (hqj i₀)).1
      simp only [w', ↓reduceIte] at hi1 hj1
      have hlt_pt : b.equivFun (q - c) i₀ < (-1 + 2 * P j) * w i₀ := by
        rw [hcoord0 i q]
        have h1 : b.equivFun (q - c' i) i₀ + off i ≤
            (-1 + 2 * (P i + p i) - δ_gap * p i) * w i₀ := by
          dsimp [off]; linarith [he1]
        have h2 : (-1 + 2 * (P i + p i) - δ_gap * p i) * w i₀ < (-1 + 2 * P j) * w i₀ :=
          mul_lt_mul_of_pos_right (by linarith [hP_step hlt, mul_pos hδ0 (hp i)]) (hw i₀)
        exact h1.trans_lt h2
      have hgt_pt : (-1 + 2 * P j) * w i₀ < b.equivFun (q - c) i₀ := by
        rw [hcoord0 j q]
        have h1 : (-1 + 2 * P j + δ_gap * p j) * w i₀ ≤
            b.equivFun (q - c' j) i₀ + off j := by
          dsimp [off]; linarith [he2]
        have h2 : (-1 + 2 * P j) * w i₀ < (-1 + 2 * P j + δ_gap * p j) * w i₀ :=
          mul_lt_mul_of_pos_right (by linarith [mul_pos hδ0 (hp j)]) (hw i₀)
        exact h2.trans_le h1
      linarith
    · have hi1 := (abs_le.1 (hqi i₀)).1
      have hj1 := (abs_le.1 (hqj i₀)).2
      simp only [w', ↓reduceIte] at hi1 hj1
      have hlt_pt : b.equivFun (q - c) i₀ < (-1 + 2 * P i) * w i₀ := by
        rw [hcoord0 j q]
        have h1 : b.equivFun (q - c' j) i₀ + off j ≤
            (-1 + 2 * (P j + p j) - δ_gap * p j) * w i₀ := by
          dsimp [off]; linarith [he2]
        have h2 : (-1 + 2 * (P j + p j) - δ_gap * p j) * w i₀ < (-1 + 2 * P i) * w i₀ :=
          mul_lt_mul_of_pos_right (by linarith [hP_step hgt, mul_pos hδ0 (hp j)]) (hw i₀)
        exact h1.trans_lt h2
      have hgt_pt : (-1 + 2 * P i) * w i₀ < b.equivFun (q - c) i₀ := by
        rw [hcoord0 i q]
        have h1 : (-1 + 2 * P i + δ_gap * p i) * w i₀ ≤
            b.equivFun (q - c' i) i₀ + off i := by
          dsimp [off]; linarith [he1]
        have h2 : (-1 + 2 * P i) * w i₀ < (-1 + 2 * P i + δ_gap * p i) * w i₀ :=
          mul_lt_mul_of_pos_right (by linarith [mul_pos hδ0 (hp i)]) (hw i₀)
        exact h2.trans_le h1
      linarith
  · rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ w' i j) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i₀)]
    have her : ∏ j ∈ Finset.univ.erase i₀, w' i j = ∏ j ∈ Finset.univ.erase i₀, w j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [w', (Finset.mem_erase.1 hj).1]
    rw [her]; simp only [w', ↓reduceIte]; ring
  · rw [addHaar_closedCoordBox, addHaar_closedCoordBox]
    have h1 : ∏ j : Fin d, ENNReal.ofReal (2 * w' i j) =
        ENNReal.ofReal (∏ j : Fin d, (2 * w' i j)) :=
      (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by linarith [hw'_pos i j]).symm
    have h2 : ∏ j : Fin d, ENNReal.ofReal (2 * w j) =
        ENNReal.ofReal (∏ j : Fin d, (2 * w j)) :=
      (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by linarith [hw j]).symm
    have hprod1 : ∏ j : Fin d, (2 * w' i j) = (2 : ℝ) ^ d * ∏ j : Fin d, w' i j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hprod2 : ∏ j : Fin d, (2 * w j) = (2 : ℝ) ^ d * ∏ j : Fin d, w j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hrel : ∏ j : Fin d, (2 * w' i j) = ((1 - δ_gap) * p i) * ∏ j : Fin d, (2 * w j) := by
      rw [hprod1, hprod2]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ w' i j) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i₀)]
      have her : ∏ j ∈ Finset.univ.erase i₀, w' i j = ∏ j ∈ Finset.univ.erase i₀, w j :=
        Finset.prod_congr rfl fun j hj ↦ by simp [w', (Finset.mem_erase.1 hj).1]
      rw [her]; simp only [w', ↓reduceIte]; ring
    rw [h1, h2, hrel, ENNReal.ofReal_mul (mul_nonneg (sub_pos.2 hδ1).le (hp i).le)]

end BoxSlicing

end MeasureTheory
