module

public import PaperLib.Analysis.FrameRetrieval.Basic

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Topological Openness of Finite-Dimensional Frame Retrieval Loci

Euclidean topological openness of finite-dimensional matrix recovery, real sign retrieval,
complex/real phase retrieval, and real-embedded conjugate phase retrieval.

## Main declarations

- `InnerProductSpace.isOpen_setOf_doesMatrixRecovery`
- `InnerProductSpace.isOpen_setOf_doesSignRetrieval`
- `InnerProductSpace.isOpen_setOf_doesPhaseRetrieval`
- `InnerProductSpace.isOpen_setOf_doesConjugatePhaseRetrieval`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix
open PaperLib.InnerProductSpace

namespace InnerProductSpace

/-- The set of complex finite families `Ψ : I → EuclideanSpace ℂ X` that do matrix recovery is
open. -/
theorem isOpen_setOf_doesMatrixRecovery {X I : Type*} [Fintype X] [Finite I] :
    IsOpen {Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ} := by
  classical
  rw [show {Ψ : I → EuclideanSpace ℂ X | DoesMatrixRecovery Ψ} =
      ⋃ f : (X × X) ↪ I, {Ψ | ((outerProdMatrix Ψ).submatrix id f).det ≠ 0} by
    ext Ψ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, doesMatrixRecovery_iff_exists_det_ne_zero]]
  exact isOpen_iUnion fun f ↦ isOpen_ne_fun (Continuous.matrix_det (continuous_pi fun p ↦
    continuous_pi fun q ↦ by
      change Continuous fun Ψ : I → EuclideanSpace ℂ X ↦ Ψ (f q) p.1 * star (Ψ (f q) p.2)
      fun_prop)) continuous_const

/-- The set of real finite families `φ : I → EuclideanSpace ℝ X` that do sign retrieval is open. -/
theorem isOpen_setOf_doesSignRetrieval {X I : Type*} [Fintype X] [Finite I] :
    IsOpen {φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ} := by
  let _ := Fintype.ofFinite I
  classical
  rw [show {φ : I → EuclideanSpace ℝ X | DoesSignRetrieval φ} = ⋂ S : Finset I,
      (⋃ f : X ↪ S, {φ | (spanFinsetSubmatrix S f φ).det ≠ 0}) ∪
      (⋃ f : X ↪ (Sᶜ : Finset I), {φ | (spanFinsetSubmatrix Sᶜ f φ).det ≠ 0}) by
    ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion]
    rw [doesSignRetrieval_iff_hasComplementProperty, hasComplementProperty_iff_finset]
    simp only [span_finset_eq_top_iff]]
  have hopen (T : Finset I) :
      IsOpen (⋃ f : X ↪ T, {φ | (spanFinsetSubmatrix T f φ).det ≠ 0}) := isOpen_iUnion fun f ↦
    isOpen_ne_fun (Continuous.matrix_det (continuous_pi fun x ↦ continuous_pi fun y ↦ by
      change Continuous fun φ : I → EuclideanSpace ℝ X ↦ φ (f y).1 x; fun_prop)) continuous_const
  exact isOpen_iInter_of_finite fun S ↦ (hopen S).union (hopen Sᶜ)

private lemma im_inner_eq_zero_of_isMin_phase {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {f g : E} (hmin : ∀ α : 𝕜, ‖α‖ = 1 → ‖f - g‖ ≤ ‖f - α • g‖) :
    RCLike.im ⟪f, g⟫_𝕜 = 0 := by
  let z : 𝕜 := ⟪f, g⟫_𝕜; by_cases hz : z = 0; · simp [z, hz]
  let α : 𝕜 := star z / ((‖z‖ : ℝ) : 𝕜)
  have hα : ‖α‖ = 1 := by simp [α, norm_div, norm_ne_zero_iff.mpr hz]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin α hα) 2
  rw [norm_sub_sq (𝕜 := 𝕜) f g, norm_sub_sq (𝕜 := 𝕜) f (α • g), inner_smul_right, norm_smul,
    hα, one_mul] at hsq
  have hmul : α * z = (‖z‖ : 𝕜) := by
    simp only [α, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq]
    exact mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hre : ‖z‖ ≤ RCLike.re z := by
    have h1 : RCLike.re (α * z) ≤ RCLike.re z := by linarith
    simpa [hmul] using h1
  have hsq2 : RCLike.re z ^ 2 + RCLike.im z ^ 2 = RCLike.re z ^ 2 := by
    rw [sq, sq, ← RCLike.norm_sq_eq_def, ← sq, le_antisymm (RCLike.re_le_norm z) hre]
  exact sq_eq_zero_iff.mp (by linarith)

private lemma rclike_re_neg_one_add_div_one_sub_eq_zero {𝕜 : Type*} [RCLike 𝕜] {α : 𝕜}
    (hα : ‖α‖ = 1) (hα1 : α ≠ 1) : RCLike.re (-(1 + α) / (1 - α)) = 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  have h1s : 1 - star α ≠ 0 := fun h0 ↦ h1α (by simpa using congrArg star h0)
  rw [show -(1 + α) / (1 - α) = (-(1 + α) * (1 - star α)) / ((‖1 - α‖ ^ 2 : ℝ) : 𝕜) by
    rw [← show (1 - α) * (1 - star α) = ((‖1 - α‖ ^ 2 : ℝ) : 𝕜) by
      rw [show 1 - star α = star (1 - α) by simp, RCLike.star_def, RCLike.mul_conj,
        ← RCLike.ofReal_pow]]; field_simp [h1α, h1s],
    div_eq_mul_inv, ← RCLike.ofReal_inv, mul_comm, RCLike.re_ofReal_mul,
    show RCLike.re (-(1 + α) * (1 - star α)) = 0 by
      rw [show -(1 + α) * (1 - star α) = (star α - α) - (1 - α * star α) by ring,
        show α * star α = 1 by rw [RCLike.star_def, RCLike.mul_conj, hα]; simp,
        sub_self, sub_zero, map_sub, RCLike.star_def, RCLike.conj_re, sub_self], mul_zero]

private lemma tendsto_atTop_of_not_bounded_subseq {α : Type*} (u : α → ℝ) (s : ℕ → α)
    (h : ¬ ∃ R : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (s (φ k)) ≤ R) :
    Filter.Tendsto (fun n ↦ u (s n)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro R; by_contra hnot; push Not at hnot
  choose next hge hlt using hnot
  exact h ⟨R, Nat.rec (next 0) (fun _ p ↦ next (p + 1)), strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hge _), fun k ↦ by
      cases k with | zero => exact (hlt 0).le | succ k => exact (hlt _).le⟩

private lemma pr_failure_normalized_pair {𝕜 E I : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {Ψ : I → E} (hfail : ¬ DoesPhaseRetrieval 𝕜 Ψ) :
    ∃ f g : E, (∀ i, ‖⟪Ψ i, f⟫_𝕜‖ = ‖⟪Ψ i, g⟫_𝕜‖) ∧ ‖f - g‖ = 1 ∧
      ∀ α : 𝕜, ‖α‖ = 1 → 1 ≤ ‖f - α • g‖ := by
  rw [doesPhaseRetrieval_iff] at hfail; push Not at hfail; obtain ⟨f₀, g₀, hmod₀, hne₀⟩ := hfail
  obtain ⟨α, hαS, hmin⟩ := (isCompact_sphere (0 : 𝕜) 1).exists_isMinOn ⟨1, by simp⟩
    ((continuous_const.sub (continuous_id.smul continuous_const) :
      Continuous fun α : 𝕜 ↦ f₀ - α • g₀).norm.continuousOn)
  have hα : ‖α‖ = 1 := by simpa using hαS
  have hr : 0 < ‖f₀ - α • g₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne₀ α hα))
  let c : 𝕜 := ((‖f₀ - α • g₀‖⁻¹ : ℝ) : 𝕜)
  refine ⟨c • f₀, c • (α • g₀), fun i ↦ ?_, ?_, fun β hβ ↦ ?_⟩
  · have h1 : ‖⟪Ψ i, f₀⟫_𝕜‖ = ‖⟪Ψ i, α • g₀⟫_𝕜‖ := by
      simpa [inner_smul_right, norm_mul, hα] using hmod₀ i
    simp [inner_smul_right, norm_mul, h1]
  · rw [← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  · rw [smul_comm β c (α • g₀), ← smul_sub, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, one_le_div hr]
    simpa [smul_smul] using hmin (by simp [norm_mul, hβ, hα] : β * α ∈ Metric.sphere (0 : 𝕜) 1)

/-- The set of finite families `Ψ : I → EuclideanSpace 𝕜 X` that do phase retrieval over `𝕜` is
open. -/
theorem isOpen_setOf_doesPhaseRetrieval {𝕜 X I : Type*} [RCLike 𝕜] [Fintype X] [Finite I] :
    IsOpen {Ψ : I → EuclideanSpace 𝕜 X | DoesPhaseRetrieval 𝕜 Ψ} := by
  classical
  let E := EuclideanSpace 𝕜 X; rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro Ψ_seq Ψ₀ hseq hlim; by_contra hPR
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hPR
  choose f g hmod hdiff hmin using fun n : ℕ ↦ pr_failure_normalized_pair (hseq n)
  by_cases hbdd : ∃ R : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ‖f (φ k)‖ ≤ R
  · obtain ⟨R, φ, hφ, hR⟩ := hbdd
    have hg_le (k : ℕ) : ‖g (φ k)‖ ≤ R + 1 := by
      have := norm_sub_le (f (φ k)) (f (φ k) - g (φ k))
      rw [sub_sub_cancel, hdiff (φ k)] at this; linarith [hR k]
    have hcomp : IsCompact (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) (R + 1)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨⟨f₀, g₀⟩, -, ψ, hψ, hfg⟩ := hcomp.tendsto_subseq (x := fun k ↦ (f (φ k), g (φ k)))
      fun k ↦ ⟨mem_closedBall_zero_iff.mpr (hR k), mem_closedBall_zero_iff.mpr (hg_le k)⟩
    have hlf := (continuous_fst.tendsto _).comp hfg; have hlg := (continuous_snd.tendsto _).comp hfg
    have hΨ := hlim.comp (hφ.comp hψ).tendsto_atTop
    obtain ⟨α, hα, hα_eq⟩ := doesPhaseRetrieval_iff.mp hPR f₀ g₀ fun i ↦ tendsto_nhds_unique
      (((continuous_apply i).continuousAt.tendsto.comp hΨ).inner hlf).norm
      ((((continuous_apply i).continuousAt.tendsto.comp hΨ).inner hlg).norm.congr fun k ↦
        (hmod (φ (ψ k)) i).symm)
    have hge1 : 1 ≤ ‖f₀ - α • g₀‖ := ge_of_tendsto ((hlf.sub (tendsto_const_nhds.smul hlg)).norm)
      (Filter.Eventually.of_forall fun k ↦ hmin (φ (ψ k)) α hα)
    rw [hα_eq, sub_self, norm_zero] at hge1; linarith
  · have htend := tendsto_atTop_of_not_bounded_subseq (‖·‖) f hbdd
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop 0))
    let h_seq : ℕ → E := fun n ↦ ((‖f n‖⁻¹ : ℝ) : 𝕜) • f n; let w_seq : ℕ → E := fun n ↦ f n - g n
    have hsph : IsCompact (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) :=
      (isCompact_sphere _ _).prod (isCompact_sphere _ _)
    obtain ⟨⟨h₀, w₀⟩, hhw₀, ψ, hψ, hhw⟩ := hsph.tendsto_subseq
      (x := fun k ↦ (h_seq (N + k), w_seq (N + k))) fun k ↦ ⟨mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (hN (N + k) (Nat.le_add_right N k)).ne']),
        mem_sphere_zero_iff_norm.mpr (hdiff (N + k))⟩
    have hadd : Filter.Tendsto (fun k ↦ N + ψ k) Filter.atTop Filter.atTop := by
      simpa only [add_comm, Function.comp_def] using
        (Filter.tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have hlh := (continuous_fst.tendsto _).comp hhw; have hlw := (continuous_snd.tendsto _).comp hhw
    have hΨ := hlim.comp hadd
    have him_hw : RCLike.im ⟪h₀, w₀⟫_𝕜 = 0 := tendsto_nhds_unique
      (RCLike.continuous_im.continuousAt.tendsto.comp (hlh.inner hlw))
      (tendsto_const_nhds.congr fun k ↦ by
        have him_fg := im_inner_eq_zero_of_isMin_phase fun α hα ↦ by
          rw [hdiff (N + ψ k)]; exact hmin (N + ψ k) α hα
        simp [h_seq, inner_smul_left, show RCLike.im ⟪f (N + ψ k), w_seq (N + ψ k)⟫_𝕜 = 0 by
          rw [show ⟪f (N + ψ k), w_seq (N + ψ k)⟫_𝕜 =
            ((‖f (N + ψ k)‖ ^ 2 : ℝ) : 𝕜) - ⟪f (N + ψ k), g (N + ψ k)⟫_𝕜 by
              simp only [w_seq, inner_sub_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow],
            map_sub, RCLike.ofReal_im, zero_sub, him_fg, neg_zero]])
    have hre_inner (i : I) : RCLike.re (⟪Ψ₀ i, h₀⟫_𝕜 * star ⟪Ψ₀ i, w₀⟫_𝕜) = 0 := by
      have hid (n : ℕ) : 2 * RCLike.re (⟪Ψ_seq n i, h_seq n⟫_𝕜 * star ⟪Ψ_seq n i, w_seq n⟫_𝕜) =
          ‖⟪Ψ_seq n i, w_seq n⟫_𝕜‖ ^ 2 / ‖f n‖ := by
        have hfg2 : ‖⟪Ψ_seq n i, f n⟫_𝕜‖ ^ 2 =
            ‖⟪Ψ_seq n i, f n⟫_𝕜 - ⟪Ψ_seq n i, w_seq n⟫_𝕜‖ ^ 2 := by
          rw [← inner_sub_right, show f n - w_seq n = g n by simp [w_seq], hmod n i]
        rw [← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', RCLike.normSq_sub,
          RCLike.normSq_eq_def', RCLike.normSq_eq_def'] at hfg2
        rw [show ⟪Ψ_seq n i, h_seq n⟫_𝕜 = ((‖f n‖⁻¹ : ℝ) : 𝕜) * ⟪Ψ_seq n i, f n⟫_𝕜 by
          simp [h_seq, inner_smul_right], mul_assoc, RCLike.re_ofReal_mul, ← mul_assoc,
          mul_comm 2 _, mul_assoc, show 2 * RCLike.re (⟪Ψ_seq n i, f n⟫_𝕜 *
            star ⟪Ψ_seq n i, w_seq n⟫_𝕜) = ‖⟪Ψ_seq n i, w_seq n⟫_𝕜‖ ^ 2 by
            change 2 * RCLike.re (⟪Ψ_seq n i, f n⟫_𝕜 * conj ⟪Ψ_seq n i, w_seq n⟫_𝕜) = _; linarith,
          div_eq_inv_mul, mul_comm]
      linarith [tendsto_nhds_unique ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (RCLike.continuous_re.continuousAt.tendsto.comp ((Filter.Tendsto.inner (𝕜 := 𝕜)
          ((continuous_apply i).continuousAt.tendsto.comp hΨ) hlh).mul
          (continuous_star.continuousAt.tendsto.comp (Filter.Tendsto.inner (𝕜 := 𝕜)
            ((continuous_apply i).continuousAt.tendsto.comp hΨ) hlw)))))
        ((((Filter.Tendsto.inner (𝕜 := 𝕜) ((continuous_apply i).continuousAt.tendsto.comp hΨ)
          hlw).norm.pow 2).div_atTop (htend.comp hadd)).congr fun k ↦ (hid (N + ψ k)).symm)]
    obtain ⟨α, hα, hα_eq⟩ := doesPhaseRetrieval_iff.mp hPR (h₀ + w₀) (h₀ - w₀) fun i ↦
      (sq_eq_sq₀ (norm_nonneg _)
      (norm_nonneg _)).mp <| by
      rw [inner_add_right, inner_sub_right, ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
        RCLike.normSq_add, RCLike.normSq_sub,
        show RCLike.re (⟪Ψ₀ i, h₀⟫_𝕜 * conj ⟪Ψ₀ i, w₀⟫_𝕜) = 0 from hre_inner i]; ring
    by_cases hα1 : α = 1
    · subst hα1; rw [one_smul] at hα_eq
      have hw0 : w₀ = 0 := (smul_eq_zero.mp ((show (h₀ + w₀) - (h₀ - w₀) = (2 : 𝕜) • w₀ by
        rw [two_smul]; abel).symm.trans (by rw [hα_eq, sub_self]))).resolve_left two_ne_zero
      have hw0_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp (Set.mem_prod.mp hhw₀).2
      rw [hw0, norm_zero] at hw0_norm; exact one_ne_zero hw0_norm.symm
    · let c : 𝕜 := -(1 + α) / (1 - α)
      have hlin : (1 - α) • h₀ = -(1 + α) • w₀ := by
        calc (1 - α) • h₀ = (h₀ + w₀) - α • h₀ - w₀ := by rw [sub_smul, one_smul]; abel
          _ = α • (h₀ - w₀) - α • h₀ - w₀ := by rw [hα_eq]
          _ = -(1 + α) • w₀ := by rw [smul_sub, neg_smul, add_smul, one_smul]; abel
      have hh₀ : h₀ = c • w₀ := by
        rw [← inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hα1)) h₀, hlin, smul_smul]
        congr 1; simp [c]; ring
      have hcre : RCLike.re c = 0 := rclike_re_neg_one_add_div_one_sub_eq_zero hα hα1
      have hcim : RCLike.im c = 0 := by
        have hhw : ⟪h₀, w₀⟫_𝕜 = star c := by
          rw [hh₀, inner_smul_left, inner_self_eq_norm_sq_to_K,
            mem_sphere_zero_iff_norm.mp (Set.mem_prod.mp hhw₀).2]; simp [RCLike.star_def]
        rw [hhw, RCLike.star_def, RCLike.conj_im] at him_hw; simpa using him_hw
      have hc0 : c = 0 := RCLike.ext (by simp [hcre]) (by simp [hcim])
      have hh₀_norm : ‖h₀‖ = 1 := mem_sphere_zero_iff_norm.mp (Set.mem_prod.mp hhw₀).1
      rw [hh₀, hc0, zero_smul, norm_zero] at hh₀_norm; exact one_ne_zero hh₀_norm.symm

section ConjugateOpenness

variable {X : Type*}

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_inner_toEuclideanLin_le_norm_sq_mul_sqrt_sum [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) (v : EuclideanSpace ℝ X) :
    |⟪v, Matrix.toEuclideanLin M v⟫_ℝ| ≤ ‖v‖ ^ 2 * √(∑ i : X, ∑ j : X, M i j ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have hle : |⟪v, Matrix.toEuclideanLin M v⟫_ℝ| ≤ ‖v‖ ^ 2 * ‖M‖ := by
    rw [← frobenius_inner_outerProduct_right]
    refine (abs_real_inner_le_norm (outerProduct v v) M).trans_eq ?_
    congr 1; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, show ∑ i : X, ∑ j : X,
      ‖outerProduct v v i j‖ ^ (2 : ℝ) = (‖v‖ ^ 2) ^ 2 by
        simp only [outerProduct_apply, star_trivial, Real.rpow_two, norm_mul, Real.norm_eq_abs,
          sq_abs, mul_pow]
        rw [show ∑ i : X, ∑ j : X, v i ^ 2 * v j ^ 2 = (∑ i : X, v i ^ 2) * (∑ j : X, v j ^ 2) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm,
          ← EuclideanSpace.real_norm_sq_eq]; ring, Real.sqrt_sq (sq_nonneg _)]
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at hle; simpa using hle

private lemma isHermitian_eq_sum_outerProduct [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (hM : M.IsHermitian) : M = ∑ j : X, hM.eigenvalues j •
      outerProduct (hM.eigenvectorBasis j) (hM.eigenvectorBasis j) := by
  apply Matrix.toEuclideanLin.injective; apply hM.eigenvectorBasis.toBasis.ext; intro k
  rw [OrthonormalBasis.coe_toBasis, map_sum]
  have hlhs : Matrix.toEuclideanLin M (hM.eigenvectorBasis k) =
      hM.eigenvalues k • hM.eigenvectorBasis k := PiLp.ext fun i ↦ by
    simpa [Matrix.toLpLin_apply] using congrFun (hM.mulVec_eigenvectorBasis k) i
  have hrhs : (∑ j : X, Matrix.toEuclideanLin (hM.eigenvalues j •
      outerProduct (hM.eigenvectorBasis j) (hM.eigenvectorBasis j))) (hM.eigenvectorBasis k) =
      hM.eigenvalues k • hM.eigenvectorBasis k := by
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_outerProduct_apply]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hM.eigenvectorBasis.inner_eq_zero hjk])
      (by simp)]; simp
  exact hlhs.trans hrhs.symm

private lemma card_signed_eigenvalues_le_two [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (hM : M.IsHermitian) (ε : ℝ) (hε : |ε| = 1) (M_seq : ℕ → Matrix X X ℝ)
    (hclose : ∀ δ > 0, ∃ n : ℕ, ∑ i : X, ∑ j : X, (M_seq n i j - M i j) ^ 2 < δ ^ 2)
    (a b : ℕ → EuclideanSpace ℝ X) (hle0 : ∀ n v, ⟪a n, v⟫_ℝ = 0 → ⟪b n, v⟫_ℝ = 0 →
      ε * ⟪v, Matrix.toEuclideanLin (M_seq n) v⟫_ℝ ≤ 0) :
    (Finset.univ.filter fun j : X ↦ 0 < ε * hM.eigenvalues j).card ≤ 2 := by
  by_contra hgt; push Not at hgt; let S := Finset.univ.filter fun j : X ↦ 0 < ε * hM.eigenvalues j
  obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun j ↦ ε * hM.eigenvalues j)
    (Finset.card_pos.mp (by dsimp [S]; omega))
  let m₀ := ε * hM.eigenvalues j₀; have hm₀ : 0 < m₀ := (Finset.mem_filter.mp hj₀).2
  let V := Submodule.span ℝ (Set.range fun j : S ↦ hM.eigenvectorBasis j.1)
  have hV_dim : Module.finrank ℝ V = S.card := by
    have hc := linearIndependent_iff_card_eq_finrank_span.mp (hM.eigenvectorBasis.orthonormal
      |>.linearIndependent.comp (Subtype.val : S → X) Subtype.val_injective)
    dsimp only [Set.finrank] at hc
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (hM.eigenvectorBasis ∘
      (Subtype.val : S → X)))) = S.card
    rw [← hc, Fintype.card_coe]
  have hV_pos : ∀ v ∈ V, m₀ * ‖v‖ ^ 2 ≤ ε * ⟪v, Matrix.toEuclideanLin M v⟫_ℝ := fun v hv ↦ by
    have hv_orth (j : X) (hjS : j ∉ S) : ⟪hM.eigenvectorBasis j, v⟫_ℝ = 0 :=
      Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ by
        rw [← hk]; exact hM.eigenvectorBasis.inner_eq_zero (fun hjk ↦ hjS (hjk ▸ k.2)))
        (by simp) (fun _ _ _ _ hx hy ↦ by simp [inner_add_right, hx, hy])
        (fun c _ _ hx ↦ by simp [inner_smul_right, hx]) hv
    rw [show m₀ * ‖v‖ ^ 2 = ∑ j ∈ S, m₀ * ⟪hM.eigenvectorBasis j, v⟫_ℝ ^ 2 by
      rw [← hM.eigenvectorBasis.sum_sq_inner_right v, Finset.mul_sum]
      exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
        simp [hv_orth j hjS]).symm, show ε * ⟪v, Matrix.toEuclideanLin M v⟫_ℝ =
      ∑ j ∈ S, (ε * hM.eigenvalues j) * ⟪hM.eigenvectorBasis j, v⟫_ℝ ^ 2 by
        conv_lhs =>
          rw [isHermitian_eq_sum_outerProduct M hM, map_sum, LinearMap.sum_apply, inner_sum]
        simp only [map_smul, LinearMap.smul_apply, toEuclideanLin_outerProduct_apply,
          inner_smul_right, real_inner_comm v (hM.eigenvectorBasis _), sq, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
          simp [real_inner_comm (hM.eigenvectorBasis j) v |>.symm ▸ hv_orth j hjS]]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hmin j hj) (sq_nonneg _)
  obtain ⟨n, hk_sq⟩ := hclose m₀ hm₀
  let U : Submodule ℝ (EuclideanSpace ℝ X) := Submodule.span ℝ ({a n, b n} : Set _)
  have hinf : V ⊓ Uᗮ ≠ ⊥ := fun hbot ↦ by
    have hS_gt : 2 < S.card := hgt
    have hU : Module.finrank ℝ U ≤ 2 := (finrank_span_le_card ({a n, b n} : Set _)).trans (by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp))
    have := Submodule.finrank_add_finrank_orthogonal U
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V Uᗮ
    rw [hbot, finrank_bot, add_zero] at hadd; have := Submodule.finrank_le (V ⊔ Uᗮ); omega
  obtain ⟨v, ⟨hvV, hvU⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  linarith [hV_pos v hvV, (abs_lt.mp (show |ε * ⟪v, Matrix.toEuclideanLin (M_seq n) v⟫_ℝ -
    ε * ⟪v, Matrix.toEuclideanLin M v⟫_ℝ| < m₀ * ‖v‖ ^ 2 by
      rw [← mul_sub, abs_mul, hε, one_mul, show ⟪v, Matrix.toEuclideanLin (M_seq n) v⟫_ℝ -
        ⟪v, Matrix.toEuclideanLin M v⟫_ℝ = ⟪v, Matrix.toEuclideanLin (M_seq n - M) v⟫_ℝ by
        simp [map_sub, inner_sub_right], mul_comm m₀]
      exact (abs_inner_toEuclideanLin_le_norm_sq_mul_sqrt_sum (M_seq n - M) v).trans_lt
        (mul_lt_mul_of_pos_left (by simpa [Matrix.sub_apply] using (Real.sqrt_lt' hm₀).mpr hk_sq)
          (sq_pos_of_pos (norm_pos_iff.mpr hv0))))).1,
    hle0 n v ((Submodule.mem_orthogonal U v).mp hvU (a n) (Submodule.subset_span (by simp)))
      ((Submodule.mem_orthogonal U v).mp hvU (b n) (Submodule.subset_span (by simp)))]

private lemma isHermitian_outerProduct_sub_decomp [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (hM : M.IsHermitian)
    (hpos : (Finset.univ.filter fun j : X ↦ 0 < hM.eigenvalues j).card ≤ 2)
    (hneg : (Finset.univ.filter fun j : X ↦ hM.eigenvalues j < 0).card ≤ 2) :
    ∃ a b c d : EuclideanSpace ℝ X,
      M = outerProduct a a + outerProduct b b - (outerProduct c c + outerProduct d d) := by
  let pack (S : Finset X) (w : X → ℝ) (hS : S.card ≤ 2) (hw : ∀ j ∈ S, 0 ≤ w j) :
      ∃ u v : EuclideanSpace ℝ X, ∑ j ∈ S, w j • outerProduct (hM.eigenvectorBasis j)
        (hM.eigenvectorBasis j) = outerProduct u u + outerProduct v v := by
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h | h | h
    · obtain rfl := Finset.card_eq_zero.mp h; exact ⟨0, 0, by simp⟩
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h; exact ⟨√(w j) • hM.eigenvectorBasis j, 0, by
        simp [smul_smul, Real.mul_self_sqrt (hw j (Finset.mem_singleton_self j))]⟩
    · obtain ⟨j₁, j₂, hj, rfl⟩ := Finset.card_eq_two.mp h
      exact ⟨√(w j₁) • hM.eigenvectorBasis j₁, √(w j₂) • hM.eigenvectorBasis j₂, by
        rw [Finset.sum_pair hj]; simp [smul_smul, Real.mul_self_sqrt (hw j₁ (by simp)),
          Real.mul_self_sqrt (hw j₂ (by simp))]⟩
  obtain ⟨a, b, hab⟩ := pack (Finset.univ.filter fun j : X ↦ 0 < hM.eigenvalues j) hM.eigenvalues
    hpos fun j hj ↦ (Finset.mem_filter.mp hj).2.le
  obtain ⟨c, d, hcd⟩ := pack (Finset.univ.filter fun j : X ↦ hM.eigenvalues j < 0)
    (fun j ↦ -hM.eigenvalues j) hneg fun j hj ↦ neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le
  refine ⟨a, b, c, d, ?_⟩; rw [isHermitian_eq_sum_outerProduct M hM, ← hab, ← hcd,
    show (∑ j : X, hM.eigenvalues j • outerProduct (hM.eigenvectorBasis j)
      (hM.eigenvectorBasis j)) = ∑ j ∈ (Finset.univ.filter fun j : X ↦ 0 < hM.eigenvalues j) ∪
      (Finset.univ.filter fun j : X ↦ hM.eigenvalues j < 0), hM.eigenvalues j •
      outerProduct (hM.eigenvectorBasis j) (hM.eigenvectorBasis j) by
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [show hM.eigenvalues j = 0 by simp only [Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or] at hj; linarith],
    Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by linarith),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul, neg_neg]

private lemma real_quad_form_eq_sum [Fintype X] [DecidableEq X]
    (u : EuclideanSpace ℝ X) (B : Matrix X X ℝ) :
    ⟪u, Matrix.toEuclideanLin B u⟫_ℝ = ∑ x : X, ∑ y : X, u x * B x y * u y := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun
    _ _ ↦ by ring

private lemma cpr_failure_normalized_matrix {I : Type*} [Fintype X] [DecidableEq X]
    {φ : I → EuclideanSpace ℝ X}
    (hfail : ¬ DoesConjugatePhaseRetrieval (fun i ↦ ofRealVec (φ i))) :
    ∃ a b c d : EuclideanSpace ℝ X,
      let M := outerProduct a a + outerProduct b b - (outerProduct c c + outerProduct d d)
      (∑ i : X, ∑ j : X, M i j ^ 2) = 1 ∧ Mᵀ = M ∧
        ∀ i, ⟪φ i, Matrix.toEuclideanLin M (φ i)⟫_ℝ = 0 := by
  rw [doesConjugatePhaseRetrieval_ofRealVec_iff_outerProduct] at hfail; push Not at hfail
  obtain ⟨a₀, b₀, c₀, d₀, hquad, hne⟩ := hfail
  let M₀ := outerProduct a₀ a₀ + outerProduct b₀ b₀ - (outerProduct c₀ c₀ + outerProduct d₀ d₀)
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x₀ y₀ : X, M₀ x₀ y₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact (sub_ne_zero.mpr hne) (Matrix.ext h0)
  have hfsq : 0 < ∑ i : X, ∑ j : X, M₀ i j ^ 2 := Finset.sum_pos'
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ _,
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨y₀, Finset.mem_univ _, sq_pos_of_ne_zero hxy⟩⟩
  let r : ℝ := √(∑ i : X, ∑ j : X, M₀ i j ^ 2); have hr : 0 ≤ r := Real.sqrt_nonneg _
  let s : ℝ := (Real.sqrt r)⁻¹; let M : Matrix X X ℝ := r⁻¹ • M₀
  have hM_eq : outerProduct (s • a₀) (s • a₀) + outerProduct (s • b₀) (s • b₀) -
      (outerProduct (s • c₀) (s • c₀) + outerProduct (s • d₀) (s • d₀)) = M := by
    simp only [outerProduct_smul_left, outerProduct_smul_right, star_trivial, smul_smul, s,
      ← mul_inv, Real.mul_self_sqrt hr, M, M₀, smul_sub, smul_add]
  refine ⟨s • a₀, s • b₀, s • c₀, s • d₀, ?_, ?_, fun i ↦ ?_⟩
  · rw [hM_eq]; simp only [M, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      show (r⁻¹) ^ 2 = (∑ i : X, ∑ j : X, M₀ i j ^ 2)⁻¹ by rw [inv_pow, Real.sq_sqrt hfsq.le]]
    exact inv_mul_cancel₀ hfsq.ne'
  · rw [hM_eq]; simp [M, M₀, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  · rw [hM_eq]; simp [M, map_smul, inner_smul_right,
      show ⟪φ i, Matrix.toEuclideanLin M₀ (φ i)⟫_ℝ = 0 by
        simp only [M₀, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
          toEuclideanLin_outerProduct_apply, inner_sub_right, inner_add_right,
          inner_smul_right, real_inner_comm (φ i)]; linarith [hquad i]]

private lemma cpr_card_signed_le_two [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (hM : M.IsHermitian) (ε : ℝ) (hε : |ε| = 1) (ψ : ℕ → ℕ) (M_seq : ℕ → Matrix X X ℝ)
    (hclose : ∀ δ > 0, ∃ k : ℕ, ∑ i : X, ∑ j : X, (M_seq (ψ k) i j - M i j) ^ 2 < δ ^ 2)
    (u₁ u₂ v₁ v₂ : ℕ → EuclideanSpace ℝ X)
    (hsgn : ∀ n, (ε = 1 ∧ M_seq n = outerProduct (u₁ n) (u₁ n) + outerProduct (u₂ n) (u₂ n) -
      (outerProduct (v₁ n) (v₁ n) + outerProduct (v₂ n) (v₂ n))) ∨
      (ε = -1 ∧ M_seq n = outerProduct (v₁ n) (v₁ n) + outerProduct (v₂ n) (v₂ n) -
      (outerProduct (u₁ n) (u₁ n) + outerProduct (u₂ n) (u₂ n)))) :
    (Finset.univ.filter fun j : X ↦ 0 < ε * hM.eigenvalues j).card ≤ 2 := by
  refine card_signed_eigenvalues_le_two M hM ε hε (fun k ↦ M_seq (ψ k)) hclose
    (fun k ↦ u₁ (ψ k)) (fun k ↦ u₂ (ψ k)) fun k v h1 h2 ↦ ?_
  rcases hsgn (ψ k) with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> simp only [hm, one_mul, neg_one_mul, map_sub,
    map_add, LinearMap.sub_apply, LinearMap.add_apply, toEuclideanLin_outerProduct_apply,
    inner_sub_right, inner_add_right, inner_smul_right, h1, h2, zero_mul, add_zero, zero_sub,
    sub_zero] <;> rw [real_inner_comm v (v₁ (ψ k)), real_inner_comm v (v₂ (ψ k))] <;>
    nlinarith [sq_nonneg ⟪v₁ (ψ k), v⟫_ℝ, sq_nonneg ⟪v₂ (ψ k), v⟫_ℝ]

/-- The set of real finite families `φ : I → EuclideanSpace ℝ X` whose complex embeddings
`fun i ↦ ofRealVec (φ i)` do conjugate phase retrieval is open. -/
theorem isOpen_setOf_doesConjugatePhaseRetrieval {I : Type*} [Fintype X] [Finite I] : IsOpen
    {φ : I → EuclideanSpace ℝ X | DoesConjugatePhaseRetrieval (fun i ↦ ofRealVec (φ i))} := by
  classical
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]; intro φ_seq φ₀ hseq hlim; by_contra hcpr
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hcpr
  choose a b c d hM_spec using fun n : ℕ ↦ cpr_failure_normalized_matrix (hseq n)
  let M_seq : ℕ → Matrix X X ℝ := fun n ↦ outerProduct (a n) (a n) + outerProduct (b n) (b n) -
    (outerProduct (c n) (c n) + outerProduct (d n) (d n))
  have hsymm : IsClosed {A : X × X → ℝ | ∀ x y : X, A (y, x) = A (x, y)} := by
    rw [show {A : X × X → ℝ | ∀ x y : X, A (y, x) = A (x, y)} =
      ⋂ x : X, ⋂ y : X, {A | A (y, x) = A (x, y)} by ext A; simp]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (y, x)) (continuous_apply (x, y))
  have hcp : IsCompact ((Set.univ.pi fun _ : X × X ↦ Set.Icc (-1 : ℝ) 1) ∩
      {A : X × X → ℝ | (∑ i : X, ∑ j : X, A (i, j) ^ 2 = 1) ∧ ∀ x y, A (y, x) = A (x, y)}) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ((isClosed_eq (continuous_finset_sum'
      Finset.univ fun i _ ↦ continuous_finset_sum' Finset.univ fun j _ ↦
        (continuous_apply (i, j)).pow 2) continuous_const).inter hsymm)
  have hseq_mem (n : ℕ) : (fun p : X × X ↦ M_seq n p.1 p.2) ∈
      (Set.univ.pi fun _ : X × X ↦ Set.Icc (-1 : ℝ) 1) ∩
        {A : X × X → ℝ | (∑ i : X, ∑ j : X, A (i, j) ^ 2 = 1) ∧ ∀ x y, A (y, x) = A (x, y)} := by
    refine ⟨fun p _ ↦ abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr ?_), (hM_spec n).1,
      fun x y ↦ congrFun (congrFun (hM_spec n).2.1 x) y⟩
    have hle : M_seq n p.1 p.2 ^ 2 ≤ ∑ i : X, ∑ j : X, M_seq n i j ^ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ p.1))
    rw [(hM_spec n).1] at hle; simpa [sq] using hle
  obtain ⟨A₀, ⟨_, hA₀_fsq, hA₀_symm⟩, ψ, hψ, hlim_A⟩ := hcp.tendsto_subseq hseq_mem
  let M : Matrix X X ℝ := Matrix.of fun x y ↦ A₀ (x, y)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext x y; exact hA₀_symm x y
  have hclose : ∀ δ > 0, ∃ k : ℕ, ∑ i : X, ∑ j : X, (M_seq (ψ k) i j - M i j) ^ 2 < δ ^ 2 :=
    fun δ hδ ↦ by
    have hcont_sq : Continuous (fun A : X × X → ℝ ↦ ∑ i : X, ∑ j : X, (A (i, j) - M i j) ^ 2) :=
      continuous_finset_sum' Finset.univ fun i _ ↦ continuous_finset_sum' Finset.univ fun j _ ↦
        ((continuous_apply (i, j)).sub continuous_const).pow 2
    have hlim_sq : Filter.Tendsto
        (fun k ↦ ∑ i : X, ∑ j : X, (M_seq (ψ k) i j - M i j) ^ 2) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, show (∑ i : X, ∑ j : X, (A₀ (i, j) - M i j) ^ 2) = 0 by simp [M]]
        using hcont_sq.continuousAt.tendsto.comp hlim_A
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim_sq) (δ ^ 2) (sq_pos_of_pos hδ)
    have hhk := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hhk; exact ⟨k, hhk⟩
  have hpos_le : (Finset.univ.filter fun j : X ↦ 0 < hM_herm.eigenvalues j).card ≤ 2 := by
    simpa using cpr_card_signed_le_two M hM_herm 1 (by simp) ψ M_seq hclose a b c d
      fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have hneg_le : (Finset.univ.filter fun j : X ↦ hM_herm.eigenvalues j < 0).card ≤ 2 := by
    simpa [neg_one_mul, neg_pos] using cpr_card_signed_le_two M hM_herm (-1) (by simp) ψ M_seq
      hclose c d a b fun _ ↦ Or.inr ⟨rfl, rfl⟩
  obtain ⟨a₀, b₀, c₀, d₀, hM_decomp⟩ :=
    isHermitian_outerProduct_sub_decomp M hM_herm hpos_le hneg_le
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    linarith [hA₀_fsq, show ∑ i : X, ∑ j : X, A₀ (i, j) ^ 2 = 0 from Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ by simpa [M] using congrFun (congrFun h0 i) j]
  refine (fun heq ↦ hM_ne (by rw [hM_decomp, heq, sub_self]))
    ((doesConjugatePhaseRetrieval_ofRealVec_iff_outerProduct φ₀).mp hcpr a₀ b₀ c₀ d₀ fun i ↦ ?_)
  have hq : ⟪φ₀ i, Matrix.toEuclideanLin M (φ₀ i)⟫_ℝ = 0 := by
    have hcont : Continuous (fun p : (X × X → ℝ) × EuclideanSpace ℝ X ↦
        ∑ x : X, ∑ y : X, p.2 x * p.1 (x, y) * p.2 y) :=
      continuous_finset_sum' Finset.univ fun x _ ↦ continuous_finset_sum' Finset.univ fun y _ ↦
        (((PiLp.continuous_apply 2 _ x).comp continuous_snd).mul
          ((continuous_apply (x, y)).comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 _ y).comp continuous_snd)
    have h1 := hcont.continuousAt.tendsto.comp (hlim_A.prodMk_nhds
      ((continuous_apply i).continuousAt.tendsto.comp (hlim.comp hψ.tendsto_atTop)))
    rw [real_quad_form_eq_sum]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k ↦
      ((real_quad_form_eq_sum (φ_seq (ψ k) i) (M_seq (ψ k))).symm.trans
        ((hM_spec (ψ k)).2.2 i)).symm)
  simp only [hM_decomp, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    toEuclideanLin_outerProduct_apply, inner_sub_right, inner_add_right, inner_smul_right,
    real_inner_comm (φ₀ i)] at hq; linarith

end ConjugateOpenness

end InnerProductSpace
