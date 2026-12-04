module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Orthogonal Projection Nets and Monotone Exhaustions on Hilbert Spaces

This module develops the strong-operator-topology convergence theory for families of orthogonal
projections onto pairwise orthogonal closed subspaces and monotone increasing sequences of closed
subspaces of a Hilbert space.

## Main declarations

- `Submodule.hasOrthogonalProjection_biSup_finset`, `Submodule.sum_starProjection_eq_biSup`,
  `Submodule.norm_sum_starProjection_le`, `Submodule.isSelfAdjoint_sum_starProjection`: finite sums
  of pairwise orthogonal projections equal the orthogonal projection onto their finite supremum,
  are contractive, and are self-adjoint.
- `Submodule.hasSum_starProjection_apply_topologicalClosure`: unconditional strong convergence of a
  pairwise orthogonal projection family to the projection onto the closure of its span supremum.
- `Submodule.hasSum_starProjection_apply_iff_dense`,
  `Submodule.tendsto_sum_starProjection_sot_iff_dense`,
  `Submodule.tendsto_sum_starProjection_sot_iff_topologicalClosure_eq_top`,
  `Submodule.tendsto_sum_starProjection_sot_iff_orthogonal_eq_bot`: equivalence between strong
  operator convergence of the finite-sum projection net to the identity and density of the direct
  sum of the subspaces.
- `Submodule.countable_of_pairwise_isOrtho_ne_bot`: any pairwise orthogonal family of nonzero
  subspaces in a separable inner product space has a countable index set.
- `Submodule.tendsto_starProjection_sot_of_monotone_dense`: strong operator convergence of
  projections onto a monotone directed family of subspaces with dense union.
- `Submodule.orthogonalIncrement`, `Submodule.instHasOrthogonalProjectionOrthogonalIncrement`,
  `Submodule.pairwise_isOrtho_orthogonalIncrement`, `Submodule.biSup_range_orthogonalIncrement`,
  `Submodule.sum_starProjection_orthogonalIncrement`, `Submodule.iSup_orthogonalIncrement`:
  decomposition of an increasing sequence of closed subspaces into pairwise orthogonal increments.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace Submodule

section PairwiseOrthogonal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem starProjection_congr {U V : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  rfl

private theorem sum_starProjection_mem_biSup {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (s : Finset ι) (x : E) :
    (∑ i ∈ s, (H i).starProjection x) ∈ ⨆ i ∈ s, H i :=
  Submodule.sum_mem _ fun i hi ↦ le_biSup H hi ((H i).starProjection_apply_mem x)

private theorem sub_sum_starProjection_mem_orthogonal_biSup {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) (s : Finset ι)
    (x : E) :
    x - ∑ i ∈ s, (H i).starProjection x ∈ (⨆ i ∈ s, H i)ᗮ := by
  classical
  have hle : ∀ j ∈ s, x - ∑ i ∈ s, (H i).starProjection x ∈ (H j)ᗮ := by
    intro j hj
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hsplit :
        x - ∑ i ∈ s, (H i).starProjection x =
          (x - (H j).starProjection x) - ∑ i ∈ s.erase j, (H i).starProjection x := by
      rw [← Finset.add_sum_erase s (fun i ↦ (H i).starProjection x) hj, sub_add_eq_sub_sub]
    rw [hsplit, inner_sub_right,
      (Submodule.mem_orthogonal _ _).mp ((H j).sub_starProjection_mem_orthogonal x) w hw,
      zero_sub, neg_eq_zero, inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    exact (hH hne).inner_eq hw ((H i).starProjection_apply_mem x)
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hmem : w ∈ LinearMap.ker (innerₛₗ 𝕜 (x - ∑ i ∈ s, (H i).starProjection x)) := by
    have hsub : (⨆ j ∈ s, H j) ≤
        LinearMap.ker (innerₛₗ 𝕜 (x - ∑ i ∈ s, (H i).starProjection x)) := by
      refine iSup₂_le fun j hj v hv ↦ ?_
      rw [LinearMap.mem_ker, innerₛₗ_apply_apply]
      have h0 := (Submodule.mem_orthogonal _ _).mp (hle j hj) v hv
      rw [← inner_conj_symm, h0, map_zero]
    exact hsub hw
  rw [LinearMap.mem_ker, innerₛₗ_apply_apply] at hmem
  rw [← inner_conj_symm, hmem, map_zero]

/-- The finite supremum of pairwise orthogonal subspaces admitting orthogonal projections admits an
orthogonal projection. -/
theorem hasOrthogonalProjection_biSup_finset {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) (s : Finset ι) :
    (⨆ i ∈ s, H i).HasOrthogonalProjection :=
  ⟨fun x ↦ ⟨∑ i ∈ s, (H i).starProjection x,
    sum_starProjection_mem_biSup s x,
    sub_sum_starProjection_mem_orthogonal_biSup hH s x⟩⟩

/-- For pairwise orthogonal subspaces admitting orthogonal projections, the finite sum of their
orthogonal projections equals the orthogonal projection onto their finite supremum. -/
theorem sum_starProjection_eq_biSup {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) (s : Finset ι)
    [(⨆ i ∈ s, H i).HasOrthogonalProjection] :
    ∑ i ∈ s, (H i).starProjection = (⨆ i ∈ s, H i).starProjection := by
  ext x
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact (eq_starProjection_of_mem_orthogonal (sum_starProjection_mem_biSup s x)
    (sub_sum_starProjection_mem_orthogonal_biSup hH s x)).symm

/-- Any finite sum of orthogonal projections onto pairwise orthogonal subspaces has operator norm
at most `1`. -/
theorem norm_sum_starProjection_le {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) (s : Finset ι) :
    ‖∑ i ∈ s, (H i).starProjection‖ ≤ 1 := by
  have : (⨆ i ∈ s, H i).HasOrthogonalProjection := hasOrthogonalProjection_biSup_finset hH s
  rw [sum_starProjection_eq_biSup hH s]
  exact (⨆ i ∈ s, H i).starProjection_norm_le

/-- Any finite sum of orthogonal projections onto pairwise orthogonal subspaces of a Hilbert space
is self-adjoint. -/
theorem isSelfAdjoint_sum_starProjection [CompleteSpace E] {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) (s : Finset ι) :
    IsSelfAdjoint (∑ i ∈ s, (H i).starProjection) := by
  have : (⨆ i ∈ s, H i).HasOrthogonalProjection := hasOrthogonalProjection_biSup_finset hH s
  rw [sum_starProjection_eq_biSup hH s]
  exact isSelfAdjoint_starProjection _

/-- For any pairwise orthogonal family of closed subspaces of a Hilbert space, the orthogonal
projections of any vector `x` sum unconditionally to its orthogonal projection onto the closure of
their span supremum. -/
theorem hasSum_starProjection_apply_topologicalClosure [CompleteSpace E] {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) (x : E) :
    HasSum (fun i ↦ (H i).starProjection x)
      ((⨆ i, H i).topologicalClosure.starProjection x) := by
  let U : Finset ι → Submodule 𝕜 E := fun s ↦ ⨆ i ∈ s, H i
  have : ∀ s, (U s).HasOrthogonalProjection := hasOrthogonalProjection_biSup_finset hH
  have hU_mono : Monotone U := fun s t hst ↦ iSup₂_le fun i hi ↦ le_biSup H (hst hi)
  have hU_iSup : (⨆ s : Finset ι, U s) = ⨆ i, H i := by
    refine le_antisymm (iSup_le fun s ↦ iSup₂_le fun i _ ↦ le_iSup H i) ?_
    refine iSup_le fun i ↦ le_trans ?_ (le_iSup U {i})
    exact le_biSup H (Finset.mem_singleton_self i)
  have : (⨆ i, H i).topologicalClosure.HasOrthogonalProjection := by
    have : CompleteSpace (⨆ i, H i).topologicalClosure :=
      (⨆ i, H i).isClosed_topologicalClosure.completeSpace_coe
    infer_instance
  have : (⨆ s, U s).topologicalClosure.HasOrthogonalProjection := by
    rw [hU_iSup]
    infer_instance
  have htend := Submodule.starProjection_tendsto_closure_iSup U hU_mono x
  have hlim :
      (⨆ s, U s).topologicalClosure.starProjection x =
        (⨆ i, H i).topologicalClosure.starProjection x :=
    congrArg (fun f : E →L[𝕜] E ↦ f x) (starProjection_congr (congrArg topologicalClosure hU_iSup))
  rw [hlim] at htend
  rw [HasSum]
  refine htend.congr fun s ↦ ?_
  have hsum := congrArg (fun f : E →L[𝕜] E ↦ f x) (sum_starProjection_eq_biSup hH s)
  simpa [U] using hsum.symm

/-- The orthogonal projections of every vector `x` onto pairwise orthogonal closed subspaces of a
Hilbert space sum unconditionally to `x` if and only if the span supremum of the subspaces is dense
in `E`. -/
theorem hasSum_starProjection_apply_iff_dense [CompleteSpace E] {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) :
    (∀ x : E, HasSum (fun i ↦ (H i).starProjection x) x) ↔
      Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E) := by
  have : (⨆ i, H i).topologicalClosure.HasOrthogonalProjection := by
    have : CompleteSpace (⨆ i, H i).topologicalClosure :=
      (⨆ i, H i).isClosed_topologicalClosure.completeSpace_coe
    infer_instance
  constructor
  · intro hsum
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true, ← Submodule.topologicalClosure_coe, SetLike.mem_coe]
    have heq : (⨆ i, H i).topologicalClosure.starProjection x = x :=
      (hasSum_starProjection_apply_topologicalClosure hH x).unique (hsum x)
    exact Submodule.starProjection_eq_self_iff.mp heq
  · intro hdense x
    have htop : (⨆ i, H i).topologicalClosure = ⊤ := by
      ext y
      simp [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hdense.closure_eq]
    have hproj : (⨆ i, H i).topologicalClosure.starProjection x = x := by
      rw [Submodule.starProjection_eq_self_iff, htop]
      trivial
    simpa [hproj] using hasSum_starProjection_apply_topologicalClosure hH x

/-- The net of finite sums of pairwise orthogonal projections converges to the identity in the
strong operator topology (`PointwiseConvergenceCLM`) if and only if the span supremum of the
subspaces is dense in `E`. -/
theorem tendsto_sum_starProjection_sot_iff_dense [CompleteSpace E] {H : ι → Submodule 𝕜 E}
    [∀ i, (H i).HasOrthogonalProjection] (hH : Pairwise fun i j ↦ H i ⟂ H j) :
    Tendsto
      (fun s : Finset ι ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (ContinuousLinearMap.id 𝕜 E))) ↔
      Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto,
    ← hasSum_starProjection_apply_iff_dense hH]
  refine forall_congr' fun x ↦ ?_
  change Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, (H i).starProjection) x) atTop (𝓝 x) ↔
    HasSum (fun i ↦ (H i).starProjection x) x
  simp only [HasSum, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- The net of finite sums of pairwise orthogonal projections converges to the identity in the
strong operator topology if and only if the closure of the span supremum is the whole space. -/
theorem tendsto_sum_starProjection_sot_iff_topologicalClosure_eq_top [CompleteSpace E]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hH : Pairwise fun i j ↦ H i ⟂ H j) :
    Tendsto
      (fun s : Finset ι ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (ContinuousLinearMap.id 𝕜 E))) ↔
      (⨆ i, H i).topologicalClosure = ⊤ := by
  rw [tendsto_sum_starProjection_sot_iff_dense hH, dense_iff_closure_eq,
    ← Submodule.topologicalClosure_coe]
  constructor
  · intro h
    ext x
    simp [← SetLike.mem_coe, h]
  · intro h
    rw [h]
    rfl

/-- The net of finite sums of pairwise orthogonal projections converges to the identity in the
strong operator topology if and only if the orthogonal complement of the span supremum is
trivial. -/
theorem tendsto_sum_starProjection_sot_iff_orthogonal_eq_bot [CompleteSpace E]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection]
    (hH : Pairwise fun i j ↦ H i ⟂ H j) :
    Tendsto
      (fun s : Finset ι ↦
        ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
          (∑ i ∈ s, (H i).starProjection))
      atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (ContinuousLinearMap.id 𝕜 E))) ↔
      (⨆ i, H i)ᗮ = ⊥ := by
  rw [tendsto_sum_starProjection_sot_iff_topologicalClosure_eq_top hH,
    Submodule.topologicalClosure_eq_top_iff]

/-- Any pairwise orthogonal family of nonzero subspaces of a separable inner product space has a
countable index set. -/
theorem countable_of_pairwise_isOrtho_ne_bot [TopologicalSpace.SeparableSpace E]
    {H : ι → Submodule 𝕜 E} (hH : Pairwise fun i j ↦ H i ⟂ H j) (hne : ∀ i, H i ≠ ⊥) :
    Countable ι := by
  have hu_ex : ∀ i : ι, ∃ u : E, u ∈ H i ∧ ‖u‖ = 1 := by
    intro i
    obtain ⟨v, hvH, hv0⟩ : ∃ v ∈ H i, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hne i (eq_bot_iff.mpr fun v hv ↦ by simp [h v hv])
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, (H i).smul_mem _ hvH, ?_⟩
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
  choose u huH hu_norm using hu_ex
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hd_ex : ∀ i : ι, ∃ d : D, dist (u i) d < 1 / 2 := by
    intro i
    have hopen : IsOpen (Metric.ball (u i) (1 / 2)) := Metric.isOpen_ball
    have hne_ball : (Metric.ball (u i) (1 / 2)).Nonempty :=
      ⟨u i, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨x, hx_ball, hx_D⟩ := hD_dense.inter_open_nonempty _ hopen hne_ball
    exact ⟨⟨x, hx_D⟩, by simpa [Metric.mem_ball, dist_comm] using hx_ball⟩
  choose d hd using hd_ex
  have hd_inj : Function.Injective d := by
    intro i j hij
    by_contra hne_ij
    have hinner : ⟪u i, u j⟫_𝕜 = 0 := (hH hne_ij).inner_eq (huH i) (huH j)
    have hsq : ‖u i - u j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hinner, map_zero, hu_norm i, hu_norm j]
      norm_num
    have hdist_lt : dist (u i) (u j) < 1 := by
      calc dist (u i) (u j) ≤ dist (u i) (d i) + dist (d i : E) (u j) := dist_triangle _ _ _
        _ = dist (u i) (d i) + dist (u j) (d j) := by rw [hij, dist_comm (d j : E) (u j)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd i) (hd j)
        _ = 1 := by norm_num
    rw [dist_eq_norm] at hdist_lt
    have hsq_lt : ‖u i - u j‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u i - u j)]
    linarith
  have : Countable D := hD_count.to_subtype
  exact hd_inj.countable

end PairwiseOrthogonal

section MonotoneExhaustion

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a monotone family of subspaces admitting orthogonal projections whose span supremum is
dense, the orthogonal projections converge to the identity in the strong operator topology. -/
theorem tendsto_starProjection_sot_of_monotone_dense {ι : Type*} [Preorder ι]
    {H : ι → Submodule 𝕜 E} [∀ i, (H i).HasOrthogonalProjection] (hmono : Monotone H)
    (hdense : Dense ((⨆ i, H i : Submodule 𝕜 E) : Set E)) :
    Tendsto
      (fun i ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (H i).starProjection)
      atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) E E
        (ContinuousLinearMap.id 𝕜 E))) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro x
  have htop : ⊤ ≤ (⨆ i, H i).topologicalClosure := by
    intro y _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hdense.closure_eq]
    exact Set.mem_univ y
  change Tendsto (fun i ↦ (H i).starProjection x) atTop (𝓝 x)
  exact Submodule.starProjection_tendsto_self H hmono x htop

/-- The orthogonal increment sequence associated with a sequence of subspaces
`H : ℕ → Submodule 𝕜 E`: `orthogonalIncrement H 0 = H 0` and
`orthogonalIncrement H (n + 1) = H (n + 1) ⊓ (H n)ᗮ`. -/
@[expose] def orthogonalIncrement (H : ℕ → Submodule 𝕜 E) : ℕ → Submodule 𝕜 E
  | 0 => H 0
  | n + 1 => H (n + 1) ⊓ (H n)ᗮ

@[simp]
theorem orthogonalIncrement_zero (H : ℕ → Submodule 𝕜 E) :
    orthogonalIncrement H 0 = H 0 := rfl

@[simp]
theorem orthogonalIncrement_succ (H : ℕ → Submodule 𝕜 E) (n : ℕ) :
    orthogonalIncrement H (n + 1) = H (n + 1) ⊓ (H n)ᗮ := rfl

/-- Each orthogonal increment is contained in the corresponding term of the sequence. -/
theorem orthogonalIncrement_le (H : ℕ → Submodule 𝕜 E) :
    ∀ n, orthogonalIncrement H n ≤ H n
  | 0 => le_rfl
  | _ + 1 => inf_le_left

/-- On a Hilbert space, each orthogonal increment of a sequence of subspaces with orthogonal
projections also admits an orthogonal projection. -/
instance instHasOrthogonalProjectionOrthogonalIncrement [CompleteSpace E] {H : ℕ → Submodule 𝕜 E}
    [∀ n, (H n).HasOrthogonalProjection] (n : ℕ) :
    (orthogonalIncrement H n).HasOrthogonalProjection := by
  cases n with
  | zero =>
      rw [orthogonalIncrement_zero]
      infer_instance
  | succ n =>
      rw [orthogonalIncrement_succ]
      have hclosed : IsClosed ((H (n + 1) ⊓ (H n)ᗮ : Submodule 𝕜 E) : Set E) := by
        have h1 : IsClosed ((H (n + 1) : Submodule 𝕜 E) : Set E) := by
          rw [← (H (n + 1)).orthogonal_orthogonal]
          exact (H (n + 1))ᗮ.isClosed_orthogonal
        exact h1.inter (H n).isClosed_orthogonal
      have : CompleteSpace (H (n + 1) ⊓ (H n)ᗮ : Submodule 𝕜 E) := hclosed.completeSpace_coe
      exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal increments of a monotone sequence of subspaces are pairwise orthogonal. -/
theorem pairwise_isOrtho_orthogonalIncrement {H : ℕ → Submodule 𝕜 E} (hmono : Monotone H) :
    Pairwise fun i j ↦ orthogonalIncrement H i ⟂ orthogonalIncrement H j := by
  have hlt : ∀ {i j : ℕ}, i < j → orthogonalIncrement H i ⟂ orthogonalIncrement H j := by
    intro i j hij
    cases j with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ k =>
        have hik : i ≤ k := Nat.lt_succ_iff.mp hij
        have h1 : orthogonalIncrement H i ≤ H k :=
          (orthogonalIncrement_le H i).trans (hmono hik)
        have h2 : orthogonalIncrement H (k + 1) ≤ (H k)ᗮ := inf_le_right
        exact (Submodule.isOrtho_orthogonal_right (U := H k)).mono h1 h2
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- For a monotone sequence of subspaces admitting orthogonal projections, the supremum of the
first `n + 1` orthogonal increments recovers `H n`. -/
theorem biSup_range_orthogonalIncrement {H : ℕ → Submodule 𝕜 E} (hmono : Monotone H)
    [∀ n, (H n).HasOrthogonalProjection] (n : ℕ) :
    (⨆ m ∈ Finset.range (n + 1), orthogonalIncrement H m) = H n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.range_add_one]
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, ih]
      refine le_antisymm (sup_le inf_le_left (hmono (Nat.le_succ n))) fun x hx ↦ ?_
      have hx_proj : (H n).starProjection x ∈ H n := (H n).starProjection_apply_mem x
      have hx_sub : x - (H n).starProjection x ∈ H (n + 1) ⊓ (H n)ᗮ :=
        ⟨(H (n + 1)).sub_mem hx (hmono (Nat.le_succ n) hx_proj),
          (H n).sub_starProjection_mem_orthogonal x⟩
      have hdecomp : x = (x - (H n).starProjection x) + (H n).starProjection x := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup hx_sub hx_proj

/-- On a Hilbert space, the orthogonal projection onto `H n` decomposes as the sum of the
projections onto the first `n + 1` orthogonal increments. -/
theorem sum_starProjection_orthogonalIncrement [CompleteSpace E] {H : ℕ → Submodule 𝕜 E}
    (hmono : Monotone H) [∀ n, (H n).HasOrthogonalProjection] (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (orthogonalIncrement H m).starProjection =
      (H n).starProjection := by
  have hbi : (⨆ m ∈ Finset.range (n + 1), orthogonalIncrement H m) = H n :=
    biSup_range_orthogonalIncrement hmono n
  have : (⨆ m ∈ Finset.range (n + 1), orthogonalIncrement H m).HasOrthogonalProjection :=
    hasOrthogonalProjection_biSup_finset (pairwise_isOrtho_orthogonalIncrement hmono) _
  rw [sum_starProjection_eq_biSup (pairwise_isOrtho_orthogonalIncrement hmono)]
  exact starProjection_congr hbi

/-- The supremum of all orthogonal increments equals the supremum of the monotone sequence. -/
theorem iSup_orthogonalIncrement {H : ℕ → Submodule 𝕜 E} (hmono : Monotone H)
    [∀ n, (H n).HasOrthogonalProjection] :
    (⨆ m, orthogonalIncrement H m) = ⨆ n, H n := by
  refine le_antisymm (iSup_le fun m ↦ (orthogonalIncrement_le H m).trans (le_iSup H m)) ?_
  refine iSup_le fun n ↦ ?_
  rw [← biSup_range_orthogonalIncrement hmono n]
  exact iSup₂_le fun m _ ↦ le_iSup (orthogonalIncrement H) m

end MonotoneExhaustion

end Submodule
