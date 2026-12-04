module

public import PaperLib.Dynamics.DiscreteStability.CyclicSmallGain
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Finite-Step Small-Gain Control Lyapunov Functions on `PiLp 2` Networks

Constructive small-gain Lyapunov aggregation for interconnected discrete-time systems on
`PiLp 2` product spaces: combining Rüffer's diagonal scaling `σ_i ∈ K_∞` with local continuous
finite-step Lyapunov-like candidates `W_i` satisfying `W_i(x_i(M)) ≤ max_j γ_{ij}(W_j(ξ_j))`
under `IsCyclicSmallGain γ` produces an explicit global finite-step control Lyapunov function
`V(ξ) = max_i σ_i⁻¹(W_i(ξ_i))` and asymptotic stabilization
(Geiselhart et al. 2015, Theorem IV.1).

## Main declarations

- `Dynamics.isFiniteStepControlLyapunov_of_smallGain`
- `Dynamics.isFiniteStepStabilizing_of_smallGain`
-/

namespace Dynamics

/-- **Global finite-step CLF from cyclic small-gain** (Geiselhart et al. 2015, Theorem IV.1):
given local continuous functions `W i` with $\mathcal{K}_\infty$ radial bounds, an admissible
length-`M` block feedback `q`, and gains `γ` satisfying `IsCyclicSmallGain γ` and the `M`-step
small-gain inequality `W i (x_i(M)) ≤ max_j γ i j (W j (ξ_j))` on the constraint set, Rüffer's
scaling `σ` yields an explicit finite-step control Lyapunov function
`V ξ := max_i σ_i⁻¹(W_i(ξ_i))`. -/
public theorem isFiniteStepControlLyapunov_of_smallGain {ι : Type*} [Fintype ι] [Nonempty ι]
    {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    {g : PiLp 2 E → PiLp 2 F → PiLp 2 E}
    {𝕏 : ∀ i, Set (E i)} {𝕌 : ∀ i, Set (F i)}
    {M : ℕ} (hM : 0 < M) {q : PiLp 2 E → Fin M → PiLp 2 F}
    {W : ∀ i, E i → ℝ} {γ : ι → ι → ℝ → ℝ}
    (hq : IsFiniteStepFeedbackAdmissible g {ξ | ∀ i, ξ.ofLp i ∈ 𝕏 i}
      {μ | ∀ i, μ.ofLp i ∈ 𝕌 i} M hM q)
    (hW_cont : ∀ i, Continuous (W i))
    (hW_bounds : ∀ i, ∃ α_lo α_hi : ℝ → ℝ, ODE.IsClassKInf α_lo ∧ ODE.IsClassKInf α_hi ∧
      ∀ ξᵢ : E i, α_lo ‖ξᵢ‖ ≤ W i ξᵢ ∧ W i ξᵢ ≤ α_hi ‖ξᵢ‖)
    (hγ : IsCyclicSmallGain γ)
    (hW_est : ∀ ξ : PiLp 2 E, (∀ i, ξ.ofLp i ∈ 𝕏 i) →
      ∀ i, W i ((blockFeedbackState g M hM q ξ M).ofLp i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ γ i j (W j (ξ.ofLp j)))) :
    ∃ σ : ι → ℝ → ℝ, (∀ i, ODE.IsClassKInf (σ i)) ∧
      let V : PiLp 2 E → ℝ := fun ξ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ODE.classKInfInv (σ i) (W i (ξ.ofLp i)))
      IsFiniteStepControlLyapunov g {ξ | ∀ i, ξ.ofLp i ∈ 𝕏 i}
        {μ | ∀ i, μ.ofLp i ∈ 𝕌 i} M hM V q := by
  classical
  obtain ⟨σ, α_sg, hσ_KInf, hα_sg_KInf, hα_sg_lt, hsg_le⟩ :=
    exists_scaling_of_isCyclicSmallGain hγ
  have hγ_ent : ∀ i j : ι, IsClassKInfOrZero (γ i j) := (isCyclicSmallGain_iff.mp hγ).1
  let α_lo : ι → ℝ → ℝ := fun i ↦ (hW_bounds i).choose
  let α_hi : ι → ℝ → ℝ := fun i ↦ (hW_bounds i).choose_spec.choose
  have hα_lo : ∀ i, ODE.IsClassKInf (α_lo i) := fun i ↦
    (hW_bounds i).choose_spec.choose_spec.1
  have hα_hi : ∀ i, ODE.IsClassKInf (α_hi i) := fun i ↦
    (hW_bounds i).choose_spec.choose_spec.2.1
  have hW_sand : ∀ i (ξᵢ : E i), α_lo i ‖ξᵢ‖ ≤ W i ξᵢ ∧ W i ξᵢ ≤ α_hi i ‖ξᵢ‖ := fun i ↦
    (hW_bounds i).choose_spec.choose_spec.2.2
  have hW_nn : ∀ i (ξᵢ : E i), 0 ≤ W i ξᵢ := fun i ξᵢ ↦
    ((hα_lo i).isClassK.nonneg (norm_nonneg ξᵢ)).trans (hW_sand i ξᵢ).1
  let V : PiLp 2 E → ℝ := fun ξ ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ODE.classKInfInv (σ i) (W i (ξ.ofLp i)))
  have hV_cont : Continuous V := by
    have hcomp_cont : ∀ i, Continuous (fun ξ : PiLp 2 E ↦
        ODE.classKInfInv (σ i) (W i (ξ.ofLp i))) := fun i ↦
      (ODE.isClassKInf_classKInfInv (hσ_KInf i)).isClassK.continuousOn.comp_continuous
        ((hW_cont i).comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 E)))
        fun ξ ↦ hW_nn i (ξ.ofLp i)
    have hsup_cont : ∀ S : Finset ι, ∀ hS : S.Nonempty,
        Continuous (fun ξ : PiLp 2 E ↦
          S.sup' hS (fun i ↦ ODE.classKInfInv (σ i) (W i (ξ.ofLp i)))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | insert a S ha ih =>
          rcases Finset.eq_empty_or_nonempty S with rfl | hne
          · simpa using hcomp_cont a
          · have heq : (fun ξ : PiLp 2 E ↦
                (insert a S).sup' hS (fun i ↦ ODE.classKInfInv (σ i) (W i (ξ.ofLp i)))) =
                fun ξ ↦ Max.max (ODE.classKInfInv (σ a) (W a (ξ.ofLp a)))
                  (S.sup' hne (fun i ↦ ODE.classKInfInv (σ i) (W i (ξ.ofLp i)))) := by
              ext ξ; exact Finset.sup'_insert hne _
            rw [heq]
            exact (hcomp_cont a).sup (ih hne)
    exact hsup_cont Finset.univ Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let α_lo_V : ℝ → ℝ := fun s ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ODE.classKInfInv (σ i) (α_lo i (s / Real.sqrt (Fintype.card ι))))
  let α_hi_V : ℝ → ℝ := fun s ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ODE.classKInfInv (σ i) (α_hi i s))
  have hα_lo_V : ODE.IsClassKInf α_lo_V := by
    have hterm : ∀ i, ODE.IsClassKInf
        (fun s ↦ ODE.classKInfInv (σ i) (α_lo i (s / Real.sqrt (Fintype.card ι)))) := fun i ↦ by
      have hdiv : ODE.IsClassKInf (fun s ↦ (1 / Real.sqrt (Fintype.card ι)) * s) :=
        ODE.isClassKInf_mul_left (one_div_pos.mpr hcard_pos)
      have heq : (fun s ↦ ODE.classKInfInv (σ i) (α_lo i (s / Real.sqrt (Fintype.card ι)))) =
          (ODE.classKInfInv (σ i) ∘ α_lo i) ∘ (fun s ↦ (1 / Real.sqrt (Fintype.card ι)) * s) := by
        ext s; simp [div_eq_inv_mul]
      rw [heq]
      exact ((ODE.isClassKInf_classKInfInv (hσ_KInf i)).comp (hα_lo i)).comp hdiv
    have hinf : ∀ S : Finset ι, ∀ hS : S.Nonempty,
        ODE.IsClassKInf (fun s ↦ S.inf' hS
          (fun i ↦ ODE.classKInfInv (σ i) (α_lo i (s / Real.sqrt (Fintype.card ι))))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | insert a S ha ih =>
          rcases Finset.eq_empty_or_nonempty S with rfl | hne
          · simpa using hterm a
          · have heq : (fun s ↦ (insert a S).inf' hS
                (fun i ↦ ODE.classKInfInv (σ i) (α_lo i (s / Real.sqrt (Fintype.card ι))))) =
                fun s ↦ min (ODE.classKInfInv (σ a) (α_lo a (s / Real.sqrt (Fintype.card ι))))
                  (S.inf' hne (fun i ↦
                    ODE.classKInfInv (σ i) (α_lo i (s / Real.sqrt (Fintype.card ι))))) := by
              ext s; exact Finset.inf'_insert hne _
            rw [heq]
            exact (hterm a).min (ih hne)
    exact hinf Finset.univ Finset.univ_nonempty
  have hα_hi_V : ODE.IsClassKInf α_hi_V := by
    have hterm : ∀ i, ODE.IsClassKInf (fun s ↦ ODE.classKInfInv (σ i) (α_hi i s)) := fun i ↦
      (ODE.isClassKInf_classKInfInv (hσ_KInf i)).comp (hα_hi i)
    have hsup : ∀ S : Finset ι, ∀ hS : S.Nonempty,
        ODE.IsClassKInf (fun s ↦ S.sup' hS (fun i ↦ ODE.classKInfInv (σ i) (α_hi i s))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact absurd hS Finset.not_nonempty_empty
      | insert a S ha ih =>
          rcases Finset.eq_empty_or_nonempty S with rfl | hne
          · simpa using hterm a
          · have heq : (fun s ↦ (insert a S).sup' hS
                (fun i ↦ ODE.classKInfInv (σ i) (α_hi i s))) =
                fun s ↦ Max.max (ODE.classKInfInv (σ a) (α_hi a s))
                  (S.sup' hne (fun i ↦ ODE.classKInfInv (σ i) (α_hi i s))) := by
              ext s; exact Finset.sup'_insert hne _
            rw [heq]
            exact (hterm a).max (ih hne)
    exact hsup Finset.univ Finset.univ_nonempty
  have hV_bounds : ∀ ξ : PiLp 2 E, α_lo_V ‖ξ‖ ≤ V ξ ∧ V ξ ≤ α_hi_V ‖ξ‖ := by
    intro ξ
    refine ⟨?_, ?_⟩
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖ξ.ofLp i‖)
      have hsq : ‖ξ‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖ξ.ofLp i₀‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 E ξ]
        have hsum : ∑ i : ι, ‖ξ.ofLp i‖ ^ 2 ≤ ∑ _ : ι, ‖ξ.ofLp i₀‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : ‖ξ.ofLp i‖ ≤ ‖ξ.ofLp i₀‖ := by
            rw [← hi₀]
            exact Finset.le_sup' (fun j ↦ ‖ξ.ofLp j‖) (Finset.mem_univ i)
          exact sq_le_sq' (by linarith [norm_nonneg (ξ.ofLp i), norm_nonneg (ξ.ofLp i₀)]) hle
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum
      have hdiv_le : ‖ξ‖ / Real.sqrt (Fintype.card ι) ≤ ‖ξ.ofLp i₀‖ := by
        rw [div_le_iff₀ hcard_pos]
        have hrhs : 0 ≤ ‖ξ.ofLp i₀‖ * Real.sqrt (Fintype.card ι) :=
          mul_nonneg (norm_nonneg _) hcard_pos.le
        rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_sq hrhs, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
        exact Real.sqrt_le_sqrt hsq
      have h1 : α_lo_V ‖ξ‖ ≤
          ODE.classKInfInv (σ i₀) (α_lo i₀ (‖ξ‖ / Real.sqrt (Fintype.card ι))) :=
        Finset.inf'_le _ (Finset.mem_univ i₀)
      have h2 : α_lo i₀ (‖ξ‖ / Real.sqrt (Fintype.card ι)) ≤ α_lo i₀ ‖ξ.ofLp i₀‖ :=
        (hα_lo i₀).isClassK.monotoneOn (div_nonneg (norm_nonneg _) hcard_pos.le)
          (norm_nonneg _) hdiv_le
      have h3 : ODE.classKInfInv (σ i₀) (α_lo i₀ ‖ξ.ofLp i₀‖) ≤
          ODE.classKInfInv (σ i₀) (W i₀ (ξ.ofLp i₀)) :=
        (ODE.isClassKInf_classKInfInv (hσ_KInf i₀)).isClassK.monotoneOn
          ((hα_lo i₀).isClassK.nonneg (norm_nonneg _)) (hW_nn i₀ _) (hW_sand i₀ _).1
      have h4 : ODE.classKInfInv (σ i₀) (W i₀ (ξ.ofLp i₀)) ≤ V ξ :=
        Finset.le_sup' (fun i ↦ ODE.classKInfInv (σ i) (W i (ξ.ofLp i))) (Finset.mem_univ i₀)
      exact h1.trans (((ODE.isClassKInf_classKInfInv (hσ_KInf i₀)).isClassK.monotoneOn
        ((hα_lo i₀).isClassK.nonneg (div_nonneg (norm_nonneg _) hcard_pos.le))
        ((hα_lo i₀).isClassK.nonneg (norm_nonneg _)) h2).trans (h3.trans h4))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hnorm : ‖ξ.ofLp i‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
      have h1 : W i (ξ.ofLp i) ≤ α_hi i ‖ξ‖ :=
        (hW_sand i _).2.trans ((hα_hi i).isClassK.monotoneOn (norm_nonneg _) (norm_nonneg _) hnorm)
      have h2 : ODE.classKInfInv (σ i) (W i (ξ.ofLp i)) ≤
          ODE.classKInfInv (σ i) (α_hi i ‖ξ‖) :=
        (ODE.isClassKInf_classKInfInv (hσ_KInf i)).isClassK.monotoneOn
          (hW_nn i _) ((hα_hi i).isClassK.nonneg (norm_nonneg _)) h1
      exact h2.trans (Finset.le_sup' (fun j ↦ ODE.classKInfInv (σ j) (α_hi j ‖ξ‖))
        (Finset.mem_univ i))
  have hV_decay : ∀ ξ ∈ {ξ : PiLp 2 E | ∀ i, ξ.ofLp i ∈ 𝕏 i},
      V (blockFeedbackState g M hM q ξ M) ≤ α_sg (V ξ) := by
    intro ξ hξ
    have hV_nn : 0 ≤ V ξ := ((hα_lo_V).isClassK.nonneg (norm_nonneg _)).trans (hV_bounds ξ).1
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h_next_nn : 0 ≤ W i ((blockFeedbackState g M hM q ξ M).ofLp i) := hW_nn i _
    have h_sup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ γ i j (W j (ξ.ofLp j))) := by
      let j₀ := Classical.arbitrary ι
      exact ((hγ_ent i j₀).nonneg (hW_nn j₀ _)).trans
        (Finset.le_sup' (fun j ↦ γ i j (W j (ξ.ofLp j))) (Finset.mem_univ j₀))
    have h1 : ODE.classKInfInv (σ i) (W i ((blockFeedbackState g M hM q ξ M).ofLp i)) ≤
        ODE.classKInfInv (σ i) (Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ γ i j (W j (ξ.ofLp j)))) :=
      (ODE.isClassKInf_classKInfInv (hσ_KInf i)).isClassK.monotoneOn h_next_nn h_sup_nn
        (hW_est ξ hξ i)
    obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ γ i j (W j (ξ.ofLp j)))
    rw [hj₀] at h1
    have hWj_le : W j₀ (ξ.ofLp j₀) ≤ σ j₀ (V ξ) := by
      have hle_V : ODE.classKInfInv (σ j₀) (W j₀ (ξ.ofLp j₀)) ≤ V ξ :=
        Finset.le_sup' (fun k ↦ ODE.classKInfInv (σ k) (W k (ξ.ofLp k))) (Finset.mem_univ j₀)
      have hmono := (hσ_KInf j₀).isClassK.monotoneOn
        (ODE.classKInfInv_nonneg (hσ_KInf j₀) _) hV_nn hle_V
      rwa [ODE.apply_classKInfInv (hσ_KInf j₀) (hW_nn j₀ _)] at hmono
    have hγ_mono : γ i j₀ (W j₀ (ξ.ofLp j₀)) ≤ γ i j₀ (σ j₀ (V ξ)) :=
      (hγ_ent i j₀).monotoneOn (hW_nn j₀ _) ((hσ_KInf j₀).isClassK.nonneg hV_nn) hWj_le
    have h2 : ODE.classKInfInv (σ i) (γ i j₀ (W j₀ (ξ.ofLp j₀))) ≤
        ODE.classKInfInv (σ i) (γ i j₀ (σ j₀ (V ξ))) :=
      (ODE.isClassKInf_classKInfInv (hσ_KInf i)).isClassK.monotoneOn
        ((hγ_ent i j₀).nonneg (hW_nn j₀ _))
        ((hγ_ent i j₀).nonneg ((hσ_KInf j₀).isClassK.nonneg hV_nn)) hγ_mono
    exact (h1.trans h2).trans (hsg_le i j₀ (V ξ) hV_nn)
  refine ⟨σ, hσ_KInf, ?_⟩
  rw [isFiniteStepControlLyapunov_def]
  exact ⟨hV_cont, hq, α_lo_V, α_hi_V, α_sg, hα_lo_V, hα_hi_V, hα_sg_KInf.isClassK,
    hα_sg_lt, hV_bounds, hV_decay⟩

/-- **Asymptotic stabilization from cyclic small-gain**: under the hypotheses of
`isFiniteStepControlLyapunov_of_smallGain`, the block feedback law `q` asymptotically
stabilizes the interconnected system on `{ξ | ∀ i, ξ.ofLp i ∈ 𝕏 i}`. -/
public theorem isFiniteStepStabilizing_of_smallGain {ι : Type*} [Fintype ι] [Nonempty ι]
    {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    {g : PiLp 2 E → PiLp 2 F → PiLp 2 E}
    {𝕏 : ∀ i, Set (E i)} {𝕌 : ∀ i, Set (F i)}
    {M : ℕ} (hM : 0 < M) {q : PiLp 2 E → Fin M → PiLp 2 F}
    {W : ∀ i, E i → ℝ} {γ : ι → ι → ℝ → ℝ}
    (hq : IsFiniteStepFeedbackAdmissible g {ξ | ∀ i, ξ.ofLp i ∈ 𝕏 i}
      {μ | ∀ i, μ.ofLp i ∈ 𝕌 i} M hM q)
    (hW_cont : ∀ i, Continuous (W i))
    (hW_bounds : ∀ i, ∃ α_lo α_hi : ℝ → ℝ, ODE.IsClassKInf α_lo ∧ ODE.IsClassKInf α_hi ∧
      ∀ ξᵢ : E i, α_lo ‖ξᵢ‖ ≤ W i ξᵢ ∧ W i ξᵢ ≤ α_hi ‖ξᵢ‖)
    (hγ : IsCyclicSmallGain γ)
    (hW_est : ∀ ξ : PiLp 2 E, (∀ i, ξ.ofLp i ∈ 𝕏 i) →
      ∀ i, W i ((blockFeedbackState g M hM q ξ M).ofLp i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ γ i j (W j (ξ.ofLp j)))) :
    IsFiniteStepStabilizing g {ξ | ∀ i, ξ.ofLp i ∈ 𝕏 i} M hM q := by
  obtain ⟨_, _, hCLF⟩ := isFiniteStepControlLyapunov_of_smallGain hM hq hW_cont hW_bounds hγ hW_est
  exact isFiniteStepStabilizing_of_isFiniteStepControlLyapunov hCLF

end Dynamics
