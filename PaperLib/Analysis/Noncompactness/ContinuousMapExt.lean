module

public import PaperLib.Analysis.Noncompactness.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# Hausdorff Measure of Noncompactness in Spaces of Continuous Maps

This module establishes the Banaś–Goebel theorem characterizing the Hausdorff measure of
noncompactness `χ(V)` in spaces of continuous maps `C(X, E)` over a compact Hausdorff space `X`
into a real seminormed space `E`:

* `Metric.hausdorffNoncompactness_image_eval_le`: `1`-Lipschitz evaluation bound
  `χ(V(t)) ≤ χ(V)` for every `t : X` and bounded `V : Set C(X, Y)`.
* `Metric.continuous_hausdorffNoncompactness_image_eval`: continuity of
  `t ↦ χ(V(t))` on `X` when `V` is bounded and equicontinuous.
* `Metric.hausdorffNoncompactness_eq_iSup_eval`: Banaś–Goebel formula
  `χ(V) = ⨆ t : X, χ(V(t))` for bounded equicontinuous families `V : Set C(X, E)`.
* `Metric.hausdorffNoncompactness_iUnion_eval_eq_iSup`: cross-section union identity
  `χ(⋃ t : X, V(t)) = ⨆ t : X, χ(V(t))` for bounded equicontinuous families `V : Set C(X, Y)`.
* `Metric.hausdorffNoncompactness_eq_sSup_Icc`: specialization to `C([0, ρ], E)` for `0 ≤ ρ`.
* Non-degenerate separation witnesses on `C([0, 1], ℝ)` demonstrating `χ(V) = 0` for a bounded
  equicontinuous linear family and `χ(W) = 1 > 0 = ⨆ t, χ(W(t))` for the closed unit ball `W`
  (showing that equicontinuity cannot be omitted).

## Main declarations

* `Metric.hausdorffNoncompactness_image_eval_le`
* `Metric.continuous_hausdorffNoncompactness_image_eval`
* `Metric.hausdorffNoncompactness_eq_iSup_eval`
* `Metric.hausdorffNoncompactness_iUnion_eval_eq_iSup`
* `Metric.hausdorffNoncompactness_eq_hausdorffNoncompactness_iUnion_eval`
* `Metric.hausdorffNoncompactness_eq_sSup_Icc`
* `Metric.hausdorffNoncompactness_linearFamily_Icc_zero_one`
* `Metric.hausdorffNoncompactness_unitBall_Icc_zero_one`
* `Metric.iSup_hausdorffNoncompactness_eval_unitBall_Icc_zero_one`
* `Metric.not_equicontinuous_unitBall_Icc_zero_one`
-/

public section

namespace Metric

open Set Filter Topology Bornology
open scoped NNReal

section PrivateHelpers

private lemma lipschitzWith_eval {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] (t : X) :
    LipschitzWith 1 (fun f : C(X, Y) ↦ f t) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul] using
      (ContinuousMap.dist_apply_le_dist (f := f) (g := g) t)

private lemma isBounded_image_eval {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV : IsBounded V) (t : X) :
    IsBounded ((fun f : C(X, Y) ↦ f t) '' V) :=
  (lipschitzWith_eval t).isBounded_image hV

private lemma isBounded_iUnion_eval {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV : IsBounded V) :
    IsBounded (⋃ t : X, (fun f : C(X, Y) ↦ f t) '' V) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨f₀, _⟩
  · simp
  · rcases isEmpty_or_nonempty X with _ | ⟨⟨t₀⟩⟩
    · simp
    · obtain ⟨R, hR⟩ := hV.subset_closedBall f₀
      obtain ⟨R₀, hR₀⟩ := (isCompact_range f₀.continuous).isBounded.subset_closedBall (f₀ t₀)
      rw [isBounded_iff_subset_closedBall (f₀ t₀)]
      refine ⟨R + R₀, fun y hy ↦ ?_⟩
      simp only [mem_iUnion, mem_image] at hy
      obtain ⟨t, f, hf, rfl⟩ := hy
      rw [mem_closedBall]
      calc dist (f t) (f₀ t₀)
          ≤ dist (f t) (f₀ t) + dist (f₀ t) (f₀ t₀) := dist_triangle _ _ _
        _ ≤ dist f f₀ + R₀ :=
          add_le_add (ContinuousMap.dist_apply_le_dist (f := f) (g := f₀) t)
            (mem_closedBall.mp (hR₀ (mem_range_self t)))
        _ ≤ R + R₀ := by linarith [mem_closedBall.mp (hR hf)]

private lemma exists_finset_open_cover_of_equicontinuous {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] {V : Set C(X, Y)}
    (hV_eq : Equicontinuous fun f : V ↦ (f.1 : X → Y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → X) (U : Fin n → Set X),
      (∀ i, IsOpen (U i)) ∧ (univ : Set X) ⊆ ⋃ i, U i ∧
      ∀ i, ∀ t ∈ U i, ∀ f ∈ V, dist (f t) (f (x i)) < δ := by
  have hev : ∀ x₀ : X, ∀ᶠ t in 𝓝 x₀, ∀ f : V, dist (f.1 t) (f.1 x₀) < δ := fun x₀ ↦
    (Metric.equicontinuousAt_iff_right.mp (hV_eq x₀) δ hδ).mono fun t ht f ↦ by
      rw [dist_comm]; exact ht f
  choose W hW_sub hW_open hx₀_mem using fun x₀ : X ↦ _root_.eventually_nhds_iff.mp (hev x₀)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun x₀ _ ↦ mem_iUnion.mpr ⟨x₀, hx₀_mem x₀⟩)
  let e := s.equivFin.symm
  refine ⟨s.card, fun i ↦ (e i).1, fun i ↦ W (e i).1, fun i ↦ hW_open (e i).1, ?_, ?_⟩
  · intro t _
    have ht := hs (mem_univ t)
    simp only [mem_iUnion, exists_prop] at ht
    obtain ⟨x₀, hx₀s, htW⟩ := ht
    refine mem_iUnion.mpr ⟨s.equivFin ⟨x₀, hx₀s⟩, ?_⟩
    simpa [e] using htW
  · intro i t ht f hf
    exact hW_sub (e i).1 t ht ⟨f, hf⟩

private lemma hausdorffNoncompactness_image_eval_le_add {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV_bdd : IsBounded V)
    {t₁ t₂ : X} {η : ℝ} (hη : 0 < η) (hdist : ∀ f ∈ V, dist (f t₁) (f t₂) < η) :
    hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t₁) '' V) ≤
      hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t₂) '' V) + η := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr₂ : hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t₂) '' V) < r - η := by linarith
  obtain ⟨S, hS_fin, hS_net⟩ :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt (isBounded_image_eval hV_bdd t₂) hr₂
  have hr_pos : 0 < r := by
    linarith [hausdorffNoncompactness_nonneg ((fun f : C(X, Y) ↦ f t₂) '' V)]
  refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hr_pos ⟨S, hS_fin, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨s, hs, hfs⟩ := hS_net (f t₂) ⟨f, hf, rfl⟩
  exact ⟨s, hs, (dist_triangle (f t₁) (f t₂) s).trans_lt (by linarith [hdist f hf])⟩

end PrivateHelpers

section MainTheorems

/-- Evaluating a bounded set of continuous maps `V ⊆ C(X, Y)` at any point `t : X` does not
increase the Hausdorff measure of noncompactness: `χ(V(t)) ≤ χ(V)`. -/
theorem hausdorffNoncompactness_image_eval_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV : IsBounded V) (t : X) :
    hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t) '' V) ≤ hausdorffNoncompactness V :=
  (hausdorffNoncompactness_image_le_of_lipschitz (lipschitzWith_eval t) hV).trans_eq (by simp)

private lemma bddAbove_range_hausdorffNoncompactness_eval {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV : IsBounded V) :
    BddAbove (range fun t : X ↦ hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t) '' V)) :=
  ⟨hausdorffNoncompactness V, by
    rintro _ ⟨t, rfl⟩
    exact hausdorffNoncompactness_image_eval_le hV t⟩

/-- For a bounded equicontinuous family `V ⊆ C(X, Y)` on a compact space `X`, the section-wise
Hausdorff measure of noncompactness `t ↦ χ(V(t))` is continuous on `X`. -/
theorem continuous_hausdorffNoncompactness_image_eval {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV_bdd : IsBounded V)
    (hV_eq : Equicontinuous fun f : V ↦ (f.1 : X → Y)) :
    Continuous (fun t : X ↦ hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t) '' V)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (hV_eq t₀) (ε / 2) (half_pos hε)] with t ht
  have h1 := hausdorffNoncompactness_image_eval_le_add hV_bdd (half_pos hε)
    (fun f hf ↦ ht ⟨f, hf⟩)
  have h2 := hausdorffNoncompactness_image_eval_le_add hV_bdd (half_pos hε)
    (fun f hf ↦ by rw [dist_comm]; exact ht ⟨f, hf⟩)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Banaś–Goebel theorem in `C(X, E)`**: for any nonempty compact Hausdorff space `X`, real
seminormed space `E`, and bounded equicontinuous family `V ⊆ C(X, E)`, the Hausdorff measure of
noncompactness of `V` equals the supremum of the Hausdorff measures of noncompactness of its
pointwise evaluations `V(t) = {f(t) : f ∈ V}`. -/
theorem hausdorffNoncompactness_eq_iSup_eval {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set C(X, E)} (hV_bdd : IsBounded V)
    (hV_eq : Equicontinuous fun f : V ↦ (f.1 : X → E)) :
    hausdorffNoncompactness V =
      ⨆ t : X, hausdorffNoncompactness ((fun f : C(X, E) ↦ f t) '' V) := by
  set M := ⨆ t : X, hausdorffNoncompactness ((fun f : C(X, E) ↦ f t) '' V)
  have hM_bdd : BddAbove (range fun t : X ↦
      hausdorffNoncompactness ((fun f : C(X, E) ↦ f t) '' V)) :=
    bddAbove_range_hausdorffNoncompactness_eval hV_bdd
  have hM_nonneg : 0 ≤ M :=
    le_ciSup_of_le hM_bdd (Classical.arbitrary X) (hausdorffNoncompactness_nonneg _)
  refine le_antisymm ?_ (ciSup_le fun t ↦ hausdorffNoncompactness_image_eval_le hV_bdd t)
  rcases V.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · rw [hausdorffNoncompactness_empty]
    exact hM_nonneg
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    set δ := (r - M) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hr_pos : 0 < r := by linarith
    obtain ⟨n, x, U, hU_open, hU_cov, hU_osc⟩ :=
      exists_finset_open_cover_of_equicontinuous hV_eq hδ
    obtain ⟨φ, hφ_supp, hφ_sum, hφ_mem, _⟩ :=
      exists_continuous_sum_one_of_isOpen_isCompact hU_open isCompact_univ hU_cov
    have hnet_exists : ∀ i : Fin n,
        ∃ S : Set E, S.Finite ∧ IsEpsNet (M + δ) ((fun f : C(X, E) ↦ f (x i)) '' V) S := by
      intro i
      have hi_lt : hausdorffNoncompactness ((fun f : C(X, E) ↦ f (x i)) '' V) < M + δ :=
        (le_ciSup hM_bdd (x i)).trans_lt (by linarith)
      exact hasFiniteEpsNet_of_hausdorffNoncompactness_lt (isBounded_image_eval hV_bdd (x i)) hi_lt
    choose S hS_fin hS_net using hnet_exists
    let S_fin : Fin n → Finset E := fun i ↦ (hS_fin i).toFinset
    let Φ : Finset (Fin n → E) := Fintype.piFinset S_fin
    let interp : (Fin n → E) → C(X, E) := fun σ ↦
      ⟨fun t ↦ ∑ i : Fin n, φ i t • σ i, by fun_prop⟩
    refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hr_pos
      ⟨interp '' (Φ : Set (Fin n → E)), Φ.finite_toSet.image interp, ?_⟩
    intro f hf
    have hσ_exists : ∀ i : Fin n, ∃ y ∈ S i, dist (f (x i)) y < M + δ := fun i ↦
      hS_net i (f (x i)) ⟨f, hf, rfl⟩
    choose σ hσ_mem hσ_dist using hσ_exists
    have hσ_Φ : σ ∈ (Φ : Set (Fin n → E)) := by
      simp only [Finset.mem_coe, Φ, Fintype.mem_piFinset, S_fin, Finite.mem_toFinset]
      exact hσ_mem
    refine ⟨interp σ, mem_image_of_mem interp hσ_Φ, ?_⟩
    have hdist_le : dist f (interp σ) ≤ M + 2 * δ := by
      refine (ContinuousMap.dist_le (by linarith)).mpr fun t ↦ ?_
      rw [dist_eq_norm]
      have hsum1 : ∑ i : Fin n, φ i t = 1 := by
        simpa only [Finset.sum_apply, Pi.one_apply] using hφ_sum (mem_univ t)
      have hdecomp : f t - interp σ t = ∑ i : Fin n, φ i t • (f t - σ i) := by
        have h1 : f t = ∑ i : Fin n, φ i t • f t := by
          rw [← Finset.sum_smul, hsum1, one_smul]
        calc f t - interp σ t
            = (∑ i : Fin n, φ i t • f t) - ∑ i : Fin n, φ i t • σ i := by
              dsimp only [interp, ContinuousMap.coe_mk]
              rw [← h1]
          _ = ∑ i : Fin n, (φ i t • f t - φ i t • σ i) := by rw [Finset.sum_sub_distrib]
          _ = ∑ i : Fin n, φ i t • (f t - σ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_sub]
      rw [hdecomp]
      have hterm : ∀ i ∈ Finset.univ, ‖φ i t • (f t - σ i)‖ ≤ φ i t * (M + 2 * δ) := by
        intro i _
        have hφ_nonneg : 0 ≤ φ i t := (hφ_mem i t).1
        rcases eq_or_ne (φ i t) 0 with h0 | hne
        · simp [h0]
        · have htU : t ∈ U i := hφ_supp i (subset_tsupport (φ i) hne)
          have hft_xi : dist (f t) (f (x i)) < δ := hU_osc i t htU f hf
          have hft_σ : ‖f t - σ i‖ ≤ M + 2 * δ := by
            rw [← dist_eq_norm]
            exact ((dist_triangle (f t) (f (x i)) (σ i)).trans_lt
              (by linarith [hσ_dist i])).le
          rw [norm_smul, Real.norm_of_nonneg hφ_nonneg]
          exact mul_le_mul_of_nonneg_left hft_σ hφ_nonneg
      calc ‖∑ i : Fin n, φ i t • (f t - σ i)‖
          ≤ ∑ i : Fin n, ‖φ i t • (f t - σ i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, φ i t * (M + 2 * δ) := Finset.sum_le_sum hterm
        _ = (∑ i : Fin n, φ i t) * (M + 2 * δ) := (Finset.sum_mul _ _ _).symm
        _ = M + 2 * δ := by rw [hsum1, one_mul]
    exact hdist_le.trans_lt (by dsimp [δ]; linarith)

/-- For any nonempty compact space `X`, pseudometric space `Y`, and bounded equicontinuous
family `V ⊆ C(X, Y)`, the Hausdorff measure of noncompactness of the union of all cross-sections
`⋃ t : X, V(t)` equals `⨆ t : X, χ(V(t))`. -/
theorem hausdorffNoncompactness_iUnion_eval_eq_iSup {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [PseudoMetricSpace Y] {V : Set C(X, Y)} (hV_bdd : IsBounded V)
    (hV_eq : Equicontinuous fun f : V ↦ (f.1 : X → Y)) :
    hausdorffNoncompactness (⋃ t : X, (fun f : C(X, Y) ↦ f t) '' V) =
      ⨆ t : X, hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t) '' V) := by
  set M := ⨆ t : X, hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t) '' V)
  have hM_bdd : BddAbove (range fun t : X ↦
      hausdorffNoncompactness ((fun f : C(X, Y) ↦ f t) '' V)) :=
    bddAbove_range_hausdorffNoncompactness_eval hV_bdd
  have hUnion_bdd : IsBounded (⋃ t : X, (fun f : C(X, Y) ↦ f t) '' V) :=
    isBounded_iUnion_eval hV_bdd
  refine le_antisymm ?_ (ciSup_le fun t ↦
    hausdorffNoncompactness_mono
      (subset_iUnion (fun t : X ↦ (fun f : C(X, Y) ↦ f t) '' V) t) hUnion_bdd)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  set δ := (r - M) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hr_pos : 0 < r := by
    have hM_nonneg : 0 ≤ M :=
      le_ciSup_of_le hM_bdd (Classical.arbitrary X) (hausdorffNoncompactness_nonneg _)
    linarith
  obtain ⟨n, x, U, _, hU_cov, hU_osc⟩ :=
    exists_finset_open_cover_of_equicontinuous hV_eq hδ
  have hnet_exists : ∀ i : Fin n,
      ∃ S : Set Y, S.Finite ∧ IsEpsNet (M + δ) ((fun f : C(X, Y) ↦ f (x i)) '' V) S := by
    intro i
    have hi_lt : hausdorffNoncompactness ((fun f : C(X, Y) ↦ f (x i)) '' V) < M + δ :=
      (le_ciSup hM_bdd (x i)).trans_lt (by linarith)
    exact hasFiniteEpsNet_of_hausdorffNoncompactness_lt (isBounded_image_eval hV_bdd (x i)) hi_lt
  choose S hS_fin hS_net using hnet_exists
  refine hausdorffNoncompactness_le_of_hasFiniteEpsNet hr_pos
    ⟨⋃ i : Fin n, S i, finite_iUnion hS_fin, ?_⟩
  intro y hy
  simp only [mem_iUnion, mem_image] at hy
  obtain ⟨t, f, hf, rfl⟩ := hy
  obtain ⟨i, htU⟩ := mem_iUnion.mp (hU_cov (mem_univ t))
  obtain ⟨s, hs, hfs⟩ := hS_net i (f (x i)) ⟨f, hf, rfl⟩
  refine ⟨s, mem_iUnion.mpr ⟨i, hs⟩, ?_⟩
  calc dist (f t) s
      ≤ dist (f t) (f (x i)) + dist (f (x i)) s := dist_triangle _ _ _
    _ < δ + (M + δ) := add_lt_add (hU_osc i t htU f hf) hfs
    _ = r := by dsimp [δ]; linarith

/-- Under the hypotheses of Banaś–Goebel's theorem, `χ(V)` coincides with the Hausdorff measure
of noncompactness of the union `⋃ t : X, V(t)` of all cross-sections. -/
theorem hausdorffNoncompactness_eq_hausdorffNoncompactness_iUnion_eval {X E : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {V : Set C(X, E)} (hV_bdd : IsBounded V)
    (hV_eq : Equicontinuous fun f : V ↦ (f.1 : X → E)) :
    hausdorffNoncompactness V =
      hausdorffNoncompactness (⋃ t : X, (fun f : C(X, E) ↦ f t) '' V) :=
  (hausdorffNoncompactness_eq_iSup_eval hV_bdd hV_eq).trans
    (hausdorffNoncompactness_iUnion_eval_eq_iSup hV_bdd hV_eq).symm

/-- **Banaś–Goebel formula on `C([0, ρ], E)`**: for `0 ≤ ρ` and any bounded equicontinuous family
`V ⊆ C([0, ρ], E)`, `χ(V)` equals both `sup_{t ∈ [0, ρ]} χ(V(t))` and
`χ(⋃_{t ∈ [0, ρ]} V(t))`. -/
theorem hausdorffNoncompactness_eq_sSup_Icc {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ} (hρ : 0 ≤ ρ) {V : Set C(Icc (0 : ℝ) ρ, E)}
    (hV_bdd : IsBounded V)
    (hV_eq : Equicontinuous fun f : V ↦ (f.1 : Icc (0 : ℝ) ρ → E)) :
    hausdorffNoncompactness V =
      sSup ((fun t : Icc (0 : ℝ) ρ ↦
        hausdorffNoncompactness ((fun f : C(Icc (0 : ℝ) ρ, E) ↦ f t) '' V)) '' univ) ∧
    hausdorffNoncompactness V =
      hausdorffNoncompactness
        (⋃ t : Icc (0 : ℝ) ρ, (fun f : C(Icc (0 : ℝ) ρ, E) ↦ f t) '' V) := by
  have : Nonempty (Icc (0 : ℝ) ρ) := ⟨⟨0, left_mem_Icc.mpr hρ⟩⟩
  refine ⟨?_, hausdorffNoncompactness_eq_hausdorffNoncompactness_iUnion_eval hV_bdd hV_eq⟩
  rw [image_univ]
  exact hausdorffNoncompactness_eq_iSup_eval hV_bdd hV_eq

end MainTheorems

section Witnesses

private noncomputable def oscCosMap (n : ℕ) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun t := Real.cos ((2 : ℝ) ^ n * Real.pi * (t : ℝ))
  continuous_toFun := Real.continuous_cos.comp
    (continuous_const.mul continuous_subtype_val)

private lemma oscCosMap_mem_unitBall (n : ℕ) (t : Icc (0 : ℝ) 1) :
    ‖oscCosMap n t‖ ≤ 1 := by
  simpa [oscCosMap, Real.norm_eq_abs] using Real.abs_cos_le_one _

private lemma dist_oscCosMap_ge_two {n m : ℕ} (hnm : n ≠ m) :
    2 ≤ dist (oscCosMap n) (oscCosMap m) := by
  wlog hlt : n < m generalizing n m
  · rw [dist_comm]
    exact this hnm.symm (lt_of_le_of_ne (not_lt.mp hlt) hnm.symm)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  let t₀ : Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / (2 : ℝ) ^ n,
    div_nonneg zero_le_one hpow_pos.le, div_le_one_of_le₀ hpow_ge_one hpow_pos.le⟩
  have hfn : oscCosMap n t₀ = -1 := by
    have harg : (2 : ℝ) ^ n * Real.pi * (t₀ : ℝ) = Real.pi := by
      dsimp [t₀]
      field_simp [hpow_pos.ne']
    simp [oscCosMap, harg, Real.cos_pi]
  have hfm : oscCosMap m t₀ = 1 := by
    have hsub : m = (m - n - 1) + 1 + n := by omega
    have harg : (2 : ℝ) ^ m * Real.pi * (t₀ : ℝ) =
        ((2 ^ (m - n - 1) : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [t₀]
      conv_lhs => rw [hsub, pow_add, pow_add, pow_one]
      push_cast
      field_simp [hpow_pos.ne']
    rw [oscCosMap, ContinuousMap.coe_mk, harg]
    exact Real.cos_nat_mul_two_pi _
  calc (2 : ℝ) = dist (-1 : ℝ) 1 := by norm_num [Real.dist_eq]
    _ = dist (oscCosMap n t₀) (oscCosMap m t₀) := by rw [hfn, hfm]
    _ ≤ dist (oscCosMap n) (oscCosMap m) :=
      ContinuousMap.dist_apply_le_dist (f := oscCosMap n) (g := oscCosMap m) t₀

/-- Non-degenerate compact-family witness on `C([0, 1], ℝ)`: the bounded equicontinuous family
`V = {t ↦ a * t : a ∈ [-1, 1]}` has Hausdorff measure of noncompactness `0`. -/
theorem hausdorffNoncompactness_linearFamily_Icc_zero_one :
    hausdorffNoncompactness
      {f : C(Icc (0 : ℝ) 1, ℝ) | ∃ a ∈ Icc (-1 : ℝ) 1, ∀ t, f t = a * (t : ℝ)} = 0 := by
  set V : Set C(Icc (0 : ℝ) 1, ℝ) :=
    {f | ∃ a ∈ Icc (-1 : ℝ) 1, ∀ t, f t = a * (t : ℝ)}
  have hV_bdd : IsBounded V := by
    rw [isBounded_iff_subset_closedBall (0 : C(Icc (0 : ℝ) 1, ℝ))]
    refine ⟨1, fun f hf ↦ ?_⟩
    obtain ⟨a, ⟨ha1, ha2⟩, hfa⟩ := hf
    rw [mem_closedBall]
    refine (ContinuousMap.dist_le zero_le_one).mpr fun t ↦ ?_
    simp only [ContinuousMap.zero_apply, dist_zero_right, Real.norm_eq_abs, hfa t, abs_mul]
    have habs_a : |a| ≤ 1 := abs_le.mpr ⟨ha1, ha2⟩
    have habs_t : |(t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩
    nlinarith [abs_nonneg a, abs_nonneg (t : ℝ)]
  have hV_eq : Equicontinuous fun f : V ↦ (f.1 : Icc (0 : ℝ) 1 → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun t s f ↦ ?_
    obtain ⟨a, ⟨ha1, ha2⟩, hfa⟩ := f.2
    simp only [id_eq, Real.dist_eq, hfa t, hfa s, ← mul_sub, abs_mul]
    have habs_a : |a| ≤ 1 := abs_le.mpr ⟨ha1, ha2⟩
    exact mul_le_of_le_one_left (abs_nonneg _) habs_a
  have hI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  rw [hausdorffNoncompactness_eq_iSup_eval hV_bdd hV_eq]
  have heval_zero : ∀ t : Icc (0 : ℝ) 1,
      hausdorffNoncompactness ((fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) '' V) = 0 := by
    intro t
    refine le_antisymm ?_ (hausdorffNoncompactness_nonneg _)
    have hsub : ((fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) '' V) ⊆ closedBall (0 : ℝ) 1 := by
      rintro _ ⟨f, ⟨a, ⟨ha1, ha2⟩, hfa⟩, rfl⟩
      dsimp only
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, hfa t, abs_mul]
      have habs_a : |a| ≤ 1 := abs_le.mpr ⟨ha1, ha2⟩
      have habs_t : |(t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩
      nlinarith [abs_nonneg a, abs_nonneg (t : ℝ)]
    exact (hausdorffNoncompactness_mono hsub isBounded_closedBall).trans_eq
      hausdorffNoncompactness_closedBall_real_eq_zero
  simp [heval_zero]

/-- Sharpness witness on `C([0, 1], ℝ)`: the closed unit ball
`W = {f : C([0, 1], ℝ) | ∀ t, ‖f t‖ ≤ 1}` satisfies `χ(W) = 1`. -/
theorem hausdorffNoncompactness_unitBall_Icc_zero_one :
    hausdorffNoncompactness {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, ‖f t‖ ≤ 1} = 1 := by
  set W : Set C(Icc (0 : ℝ) 1, ℝ) := {f | ∀ t, ‖f t‖ ≤ 1}
  have hW_eq_ball : W = closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) 1 := by
    ext f
    simp only [W, mem_ofPred_eq, mem_closedBall, dist_zero_right]
    refine ⟨fun h ↦ (ContinuousMap.norm_le _ zero_le_one).mpr h, fun h t ↦ ?_⟩
    exact (ContinuousMap.norm_coe_le_norm f t).trans h
  rw [hW_eq_ball]
  refine le_antisymm (hausdorffNoncompactness_closedBall_le (0 : C(Icc (0 : ℝ) 1, ℝ)) zero_le_one)
    ?_
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  by_contra! hnot
  have hr_pos : 0 < r := by
    obtain ⟨S, _, hS⟩ := hasFiniteEpsNet_of_hausdorffNoncompactness_lt isBounded_closedBall hnot
    obtain ⟨s, _, hs⟩ := hS (0 : C(Icc (0 : ℝ) 1, ℝ)) (mem_closedBall_self zero_le_one)
    linarith [dist_nonneg (x := (0 : C(Icc (0 : ℝ) 1, ℝ))) (y := s)]
  obtain ⟨S, hS_fin, hS_net⟩ :=
    hasFiniteEpsNet_of_hausdorffNoncompactness_lt isBounded_closedBall hnot
  have hmem : ∀ n : ℕ, oscCosMap n ∈ closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) 1 := fun n ↦ by
    rw [← hW_eq_ball]
    exact oscCosMap_mem_unitBall n
  have hchoose : ∀ n : ℕ, ∃ s ∈ S, dist (oscCosMap n) s < r := fun n ↦
    hS_net (oscCosMap n) (hmem n)
  choose g hgS hgd using hchoose
  have hS_fin_type : Finite S := hS_fin.to_subtype
  let g' : ℕ → S := fun n ↦ ⟨g n, hgS n⟩
  obtain ⟨n, m, hnm, hgnm⟩ := Finite.exists_ne_map_eq_of_infinite g'
  have hgnm_val : g n = g m := congr_arg Subtype.val hgnm
  have h2 : (2 : ℝ) < 2 := by
    calc (2 : ℝ) ≤ dist (oscCosMap n) (oscCosMap m) := dist_oscCosMap_ge_two hnm
      _ ≤ dist (oscCosMap n) (g n) + dist (g n) (oscCosMap m) := dist_triangle _ _ _
      _ = dist (oscCosMap n) (g n) + dist (oscCosMap m) (g m) := by
        rw [hgnm_val, dist_comm (g m) (oscCosMap m)]
      _ < r + r := add_lt_add (hgd n) (hgd m)
      _ < 2 := by linarith
  linarith

/-- Every pointwise evaluation of the closed unit ball `W` in `C([0, 1], ℝ)` has Hausdorff
measure of noncompactness `0`, so `⨆ t, χ(W(t)) = 0 < 1 = χ(W)`. -/
theorem iSup_hausdorffNoncompactness_eval_unitBall_Icc_zero_one :
    (⨆ t : Icc (0 : ℝ) 1,
      hausdorffNoncompactness
        ((fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) ''
          {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, ‖f t‖ ≤ 1})) = 0 := by
  set W : Set C(Icc (0 : ℝ) 1, ℝ) := {f | ∀ t, ‖f t‖ ≤ 1}
  have heval_zero : ∀ t : Icc (0 : ℝ) 1,
      hausdorffNoncompactness ((fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) '' W) = 0 := by
    intro t
    refine le_antisymm ?_ (hausdorffNoncompactness_nonneg _)
    have hsub : ((fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f t) '' W) ⊆ closedBall (0 : ℝ) 1 := by
      rintro _ ⟨f, hf, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact hf t
    exact (hausdorffNoncompactness_mono hsub isBounded_closedBall).trans_eq
      hausdorffNoncompactness_closedBall_real_eq_zero
  simp [heval_zero]

/-- Equicontinuity cannot be omitted from `Metric.hausdorffNoncompactness_eq_iSup_eval`: the
closed unit ball `W` in `C([0, 1], ℝ)` is not equicontinuous. -/
theorem not_equicontinuous_unitBall_Icc_zero_one :
    ¬ Equicontinuous
      fun f : {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ t, ‖f t‖ ≤ 1} ↦ (f.1 : Icc (0 : ℝ) 1 → ℝ) := by
  intro heq
  set W : Set C(Icc (0 : ℝ) 1, ℝ) := {f | ∀ t, ‖f t‖ ≤ 1}
  have hW_bdd : IsBounded W := by
    rw [isBounded_iff_subset_closedBall (0 : C(Icc (0 : ℝ) 1, ℝ))]
    refine ⟨1, fun f hf ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_le _ zero_le_one).mpr hf
  have hI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have h := hausdorffNoncompactness_eq_iSup_eval hW_bdd heq
  rw [hausdorffNoncompactness_unitBall_Icc_zero_one,
    iSup_hausdorffNoncompactness_eval_unitBall_Icc_zero_one] at h
  exact one_ne_zero h

end Witnesses

end Metric
