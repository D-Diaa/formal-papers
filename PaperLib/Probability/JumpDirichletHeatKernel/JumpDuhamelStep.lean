module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDuhamelPrep

/-!
# Duhamel Telescoping Step and Compact-Restriction Estimates

Helper lemmas for the $L^2$ Duhamel telescoping step comparing Dirichlet semigroups on nested
open domains `U ⊆ D`, together with compact-thickening, Lipschitz majorant, and Riemann-sum
partitioning estimates built on `JumpDuhamelPrep`.

## Main results

* `ProbabilityTheory.exists_thickening_subset_of_isOpen`: compact sets in open sets admit a
  positive thickening contained in the open set.
* `ProbabilityTheory.integral_jump_le_lipschitz`: jump-kernel integral bound over disjoint
  compacts via compactly supported Lipschitz majorants.
* `ProbabilityTheory.integral_diff_thickening_le`: quantitative error bound comparing heat-kernel
  integrals via thickenings of disjoint compact sets.
* `ProbabilityTheory.duhamel_telescope_sum`: discrete $L^2$ Duhamel telescoping lower bound for
  nested Dirichlet semigroups on `U ⊆ D` restricted to disjoint compacts `K₁ ⊆ U` and `K₂ ⊆ D`.
* `ProbabilityTheory.setIntegral_Icc_eq_sum_Ioc`, `ProbabilityTheory.sum_range_mul_eq`: interval
  and finite-sum partitioning helpers.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section DuhamelExit

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma exists_thickening_subset_of_isOpen
    {K O : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ r₀ > 0, {y | Metric.infDist y K ≤ r₀} ⊆ O := by
  by_cases hOc : Oᶜ.Nonempty
  · obtain ⟨z₀, hz₀K, hmin⟩ := hK.exists_isMinOn hKne
      (Metric.continuous_infDist_pt Oᶜ).continuousOn
    have hpos : 0 < Metric.infDist z₀ Oᶜ := by
      by_contra hle
      rw [not_lt] at hle
      have hz0 : Metric.infDist z₀ Oᶜ = 0 := le_antisymm hle Metric.infDist_nonneg
      have hzOc : z₀ ∈ Oᶜ := (hO.isClosed_compl.mem_iff_infDist_zero hOc).mpr hz0
      exact hzOc (hKO hz₀K)
    refine ⟨Metric.infDist z₀ Oᶜ / 2, half_pos hpos, fun y hy ↦ ?_⟩
    by_contra hyO
    obtain ⟨z, hzK, hdist⟩ := hK.exists_infDist_eq_dist hKne y
    have h1 : Metric.infDist z₀ Oᶜ ≤ Metric.infDist z Oᶜ := (isMinOn_iff.mp hmin) z hzK
    have h2 : Metric.infDist z Oᶜ ≤ dist z y := Metric.infDist_le_dist_of_mem hyO
    have h3 : dist z y ≤ Metric.infDist z₀ Oᶜ / 2 := by
      rw [dist_comm, ← hdist]; exact hy
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hOc
    exact ⟨1, zero_lt_one, hOc ▸ subset_univ _⟩

private lemma exists_restrictCompactL2
    {K D : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D)
    (u : ↥(dirichletL2Submodule d D)) :
    ∃ uK : ↥(dirichletL2Submodule d D),
      (uK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        K.indicator (fun x ↦ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  have hmem := (Lp.memLp u.1).indicator hK.isClosed.measurableSet.nullMeasurableSet
  refine ⟨⟨hmem.toLp (K.indicator (fun x ↦ (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)), ?_⟩,
    hmem.coeFn_toLp⟩
  rw [mem_dirichletL2Submodule_iff]
  filter_upwards [hmem.coeFn_toLp] with x hx hxD
  rw [hx, Set.indicator_of_notMem (fun hxK ↦ hxD (hKD hxK))]

private lemma inner_le_sub_of_ae_mul
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (a b c wK w : ↥(dirichletL2Submodule d D))
    (hpt_ae : (fun x ↦ (a.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ≤ᵐ[volume]
      fun x ↦ ((b.1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
        (c.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ⟪a, wK⟫ ≤ ⟪b, w⟫ - ⟪c, w⟫ := by
  have hint_lhs : Integrable (fun x ↦ (a.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
    (Lp.memLp a.1).integrable_mul (Lp.memLp wK.1)
  have hint_rhs : Integrable (fun x ↦ ((b.1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
      (c.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
      (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
    ((Lp.memLp b.1).sub (Lp.memLp c.1)).integrable_mul (Lp.memLp w.1)
  have hsub_eq : ⟪b, w⟫ - ⟪c, w⟫ = ⟪b.1 - c.1, w.1⟫ := by
    rw [← inner_sub_left]
    rfl
  have ha_eq : ⟪a, wK⟫ = ⟪a.1, wK.1⟫ := rfl
  rw [ha_eq, hsub_eq, dirichletL2_inner_eq, dirichletL2_inner_eq]
  have hdiff_eq : (fun x ↦ ((b.1 - c.1 : Lp ℝ 2 volume) :
      EuclideanSpace ℝ (Fin d) → ℝ) x * (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
      fun x ↦ ((b.1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
        (c.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    filter_upwards [Lp.coeFn_sub b.1 c.1] with x hx
    rw [hx, Pi.sub_apply]
  rw [integral_congr_ae hdiff_eq]
  exact integral_mono_ae hint_lhs hint_rhs hpt_ae

private lemma inner_restrict_le_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hdisj : Disjoint U K₂)
    (u : ↥(dirichletL2Submodule d U)) (w : ↥(dirichletL2Submodule d D))
    (hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hw_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (w.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (uK wK : ↥(dirichletL2Submodule d D))
    (huK_ae : (uK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      K₁.indicator (fun x ↦ ((embedL2Submodule hUD u).1 : EuclideanSpace ℝ (Fin d) → ℝ) x))
    (hwK_ae : (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      K₂.indicator (fun x ↦ (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) x))
    {h : ℝ} (hh : 0 < h) :
    ⟪(dirichletSemigroup hadm hD).op h uK, wK⟫ ≤
      ⟪(dirichletSemigroup hadm hD).op h (embedL2Submodule hUD u), w⟫ -
        ⟪embedL2Submodule hUD ((dirichletSemigroup hadm hU).op h u), w⟫ := by
  have huK_le : ((uK.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ≤ᵐ[volume]
      ((embedL2Submodule hUD u).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [huK_ae, hu_nn] with x hxk hxu
    rw [hxk]
    by_cases hxK : x ∈ K₁
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK]; exact hxu
  have hPh_uK_le := dirichletSemigroup_mono hadm hD hh.le huK_le
  have hmono_UD := dirichletSemigroup_mono_domain hadm hU hD hUD hh.le
    (f₁ := u) (f₂ := embedL2Submodule hUD u) hu_nn
    (ae_of_all _ fun _ ↦ le_rfl)
  refine inner_le_sub_of_ae_mul
    ((dirichletSemigroup hadm hD).op h uK)
    ((dirichletSemigroup hadm hD).op h (embedL2Submodule hUD u))
    (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op h u)) wK w ?_
  filter_upwards [hPh_uK_le, hmono_UD, hwK_ae,
    (mem_dirichletL2Submodule_iff d U).mp ((dirichletSemigroup hadm hU).op h u).2,
    hw_nn] with x h1 h2 h6 h7 h8
  by_cases hxK : x ∈ K₂
  · have h0 : (((dirichletSemigroup hadm hU).op h u).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      h7 (hdisj.notMem_of_mem_right hxK)
    have hwk : (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (w.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [h6, Set.indicator_of_mem hxK]
    have h0e : ((embedL2Submodule hUD ((dirichletSemigroup hadm hU).op h u)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := h0
    rw [h0e, sub_zero, hwk]
    exact mul_le_mul_of_nonneg_right h1 h8
  · have hwk0 : (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      rw [h6, Set.indicator_of_notMem hxK]
    have h2e : (((dirichletSemigroup hadm hU).op h u).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        (((dirichletSemigroup hadm hD).op h (embedL2Submodule hUD u)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x := h2
    have hsub0 : 0 ≤ (((dirichletSemigroup hadm hD).op h (embedL2Submodule hUD u)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x -
        ((embedL2Submodule hUD ((dirichletSemigroup hadm hU).op h u)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x := sub_nonneg.mpr h2e
    have hrhs := mul_nonneg hsub0 h8
    calc (((dirichletSemigroup hadm hD).op h uK).1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
        = (((dirichletSemigroup hadm hD).op h uK).1 : EuclideanSpace ℝ (Fin d) → ℝ) x * 0 := by
          rw [hwk0]
      _ = 0 := mul_zero _
      _ ≤ _ := hrhs

private lemma inner_restrictCompact_eq_integral (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₂D : K₂ ⊆ D)
    (uK wK : ↥(dirichletL2Submodule d D))
    {u_rep w_rep : EuclideanSpace ℝ (Fin d) → ℝ}
    (huK_ae : (uK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] K₁.indicator u_rep)
    (hwK_ae : (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] K₂.indicator w_rep)
    {h : ℝ} (hh : 0 < h) :
    ⟪(dirichletSemigroup hadm hD).op h uK, wK⟫ =
      ∫ z in K₁, u_rep z * ∫ w' in K₂, pDCan hadm D h z w' * w_rep w' := by
  rw [(dirichletSemigroup hadm hD).symm hh.le uK wK]
  have hco : ⟪uK, (dirichletSemigroup hadm hD).op h wK⟫ =
      ⟪uK.1, ((dirichletSemigroup hadm hD).op h wK).1⟫ := rfl
  rw [hco, dirichletL2_inner_eq]
  have hae_Ph := dirichletSemigroupRep_ae_eq hadm hD hh wK
  have hae_out : (fun z ↦ (uK.1 : EuclideanSpace ℝ (Fin d) → ℝ) z *
      (((dirichletSemigroup hadm hD).op h wK).1 : EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[volume]
      K₁.indicator (fun z ↦ u_rep z *
        ∫ w' in K₂, pDCan hadm D h z w' * w_rep w') := by
    filter_upwards [huK_ae, hae_Ph] with z hzk hzph
    rw [hzk]
    by_cases hzK₁ : z ∈ K₁
    · rw [Set.indicator_of_mem hzK₁, Set.indicator_of_mem hzK₁]
      rw [← hzph, ← integral_pDCan_mul_eq_rep hadm hD hh z wK]
      congr 1
      have hae_in : (fun w' ↦ pDCan hadm D h z w' *
          (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) w') =ᵐ[volume]
          K₂.indicator (fun w' ↦ pDCan hadm D h z w' * w_rep w') := by
        filter_upwards [hwK_ae] with w' hwk
        rw [hwk]
        by_cases hwK₂ : w' ∈ K₂
        · simp only [Set.indicator_of_mem hwK₂]
        · simp [hwK₂]
      rw [setIntegral_congr_ae hD.measurableSet (hae_in.mono fun w' hw _ ↦ hw),
        setIntegral_indicator hK₂.isClosed.measurableSet,
        Set.inter_eq_right.mpr hK₂D]
    · simp [hzK₁]
  rw [integral_congr_ae hae_out, integral_indicator hK₁.isClosed.measurableSet]

private lemma inner_duhamel_step_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (f : ↥(dirichletL2Submodule d U)) (g : ↥(dirichletL2Submodule d D))
    {s τ h : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hh : 0 ≤ h) :
    ⟪(dirichletSemigroup hadm hD).op h
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f)),
      (dirichletSemigroup hadm hD).op τ g⟫ -
    ⟪embedL2Submodule hUD
        ((dirichletSemigroup hadm hU).op h ((dirichletSemigroup hadm hU).op s f)),
      (dirichletSemigroup hadm hD).op τ g⟫ =
    ⟪(dirichletSemigroup hadm hD).op (τ + h)
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f)), g⟫ -
    ⟪(dirichletSemigroup hadm hD).op τ
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (s + h) f)), g⟫ := by
  have h1 : ⟪(dirichletSemigroup hadm hD).op h
      (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f)),
      (dirichletSemigroup hadm hD).op τ g⟫ =
      ⟪(dirichletSemigroup hadm hD).op (τ + h)
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f)), g⟫ :=
    ((dirichletSemigroup hadm hD).symm hτ
      ((dirichletSemigroup hadm hD).op h
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f))) g).symm.trans
      (congrArg (fun x ↦ ⟪x, g⟫)
        ((dirichletSemigroup hadm hD).op_add_apply hτ hh
          (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f))).symm)
  have h2 : ⟪embedL2Submodule hUD
      ((dirichletSemigroup hadm hU).op h ((dirichletSemigroup hadm hU).op s f)),
      (dirichletSemigroup hadm hD).op τ g⟫ =
      ⟪(dirichletSemigroup hadm hD).op τ
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (s + h) f)), g⟫ := by
    have hop : (dirichletSemigroup hadm hU).op h ((dirichletSemigroup hadm hU).op s f) =
        (dirichletSemigroup hadm hU).op (s + h) f :=
      ((dirichletSemigroup hadm hU).op_add_apply hh hs f).symm.trans
        (congrArg (fun r ↦ (dirichletSemigroup hadm hU).op r f) (add_comm h s))
    exact ((dirichletSemigroup hadm hD).symm hτ
      (embedL2Submodule hUD
        ((dirichletSemigroup hadm hU).op h ((dirichletSemigroup hadm hU).op s f))) g).symm.trans
      (congrArg (fun x ↦ ⟪(dirichletSemigroup hadm hD).op τ (embedL2Submodule hUD x), g⟫) hop)
  exact congrArg₂ (· - ·) h1 h2

private lemma inner_pDCan_sub_inner_lower (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁U : K₁ ⊆ U) (hK₂D : K₂ ⊆ D)
    (hdisj : Disjoint U K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {s τ h : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hh : 0 < h) :
    ∫ z in K₁, dirichletSemigroupRep hadm hU s f z *
        ∫ w in K₂, pDCan hadm D h z w * dirichletSemigroupRep hadm hD τ g w ≤
      ⟪(dirichletSemigroup hadm hD).op (τ + h)
          (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f)), g⟫ -
        ⟪(dirichletSemigroup hadm hD).op τ
          (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (s + h) f)), g⟫ := by
  have hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm hU).op s f).1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    dirichletSemigroup_nonneg hadm hU hs.le hf_nn
  have hw_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm hD).op τ g).1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    dirichletSemigroup_nonneg hadm hD hτ.le hg_nn
  obtain ⟨uK, huK_ae⟩ := exists_restrictCompactL2 hK₁ (hK₁U.trans hUD)
    (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op s f))
  obtain ⟨wK, hwK_ae⟩ := exists_restrictCompactL2 hK₂ hK₂D
    ((dirichletSemigroup hadm hD).op τ g)
  have hinner_le := inner_restrict_le_sub hadm hU hD hUD hdisj
    ((dirichletSemigroup hadm hU).op s f) ((dirichletSemigroup hadm hD).op τ g)
    hu_nn hw_nn uK wK huK_ae hwK_ae hh
  have huK_rep : (uK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      K₁.indicator (dirichletSemigroupRep hadm hU s f) := by
    filter_upwards [huK_ae, dirichletSemigroupRep_ae_eq hadm hU hs f] with z hzk hzu
    rw [hzk]
    by_cases hz : z ∈ K₁
    · simp only [Set.indicator_of_mem hz]; exact hzu.symm
    · simp [hz]
  have hwK_rep : (wK.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      K₂.indicator (dirichletSemigroupRep hadm hD τ g) := by
    filter_upwards [hwK_ae, dirichletSemigroupRep_ae_eq hadm hD hτ g] with w' hwk hww
    rw [hwk]
    by_cases hw' : w' ∈ K₂
    · simp only [Set.indicator_of_mem hw']; exact hww.symm
    · simp [hw']
  have hinner_eq := inner_restrictCompact_eq_integral hadm hD hK₁ hK₂ hK₂D uK wK
    huK_rep hwK_rep hh
  have hstep := inner_duhamel_step_eq hadm hU hD hUD f g hs.le hτ.le hh.le
  exact (hinner_eq.symm.trans_le hinner_le).trans_eq hstep

private lemma isCompact_thickening
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    {r : ℝ} (_hr : 0 ≤ r) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | Metric.infDist y K ≤ r} := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) | Metric.infDist y K ≤ r} :=
    isClosed_le (Metric.continuous_infDist_pt K) continuous_const
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  have hbdd : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin d) | Metric.infDist y K ≤ r} := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := r + R₀)).subset fun y hy ↦ ?_
    obtain ⟨z, hzK, hz_eq⟩ := hK.exists_infDist_eq_dist hKne y
    rw [Metric.mem_closedBall]
    calc dist y 0 ≤ dist y z + dist z 0 := dist_triangle y z 0
      _ = Metric.infDist y K + dist z 0 := by rw [hz_eq]
      _ ≤ r + R₀ := add_le_add hy (Metric.mem_closedBall.mp (hR₀ hzK))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma integrableOn_pCan_prod (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_lt : volume A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm h q.1 q.2) (A ×ˢ B) (volume.prod volume) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  have hm : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm h q.1 q.2) ((volume.restrict A).prod (volume.restrict B)) :=
    (measurable_pCan_uncurry hadm h).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  have hp_int : ∀ x, Integrable (fun y ↦ pCan hadm h x y) volume := fun x ↦ by
    rw [← integrableOn_univ]
    exact (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh x).1
  have hp_le : ∀ x, ∫ y, pCan hadm h x y ≤ 1 := fun x ↦ by
    have hs := (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh x).2
    simpa [survivalProb_apply, pCan_def, setIntegral_univ] using hs
  refine ⟨ae_of_all _ fun x ↦ (hp_int x).integrableOn, ?_⟩
  refine (integrableOn_const hA_lt (C := 1)).mono' ?_ ?_
  · have hpm : Measurable (fun x ↦ ∫ y in B, ‖pCan hadm h x y‖) := by
      have h1 := (measurable_pCan_uncurry hadm h).norm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict B)
      exact h1.measurable
    exact hpm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hA] with x _
    have hnn : 0 ≤ ∫ y in B, ‖pCan hadm h x y‖ :=
      setIntegral_nonneg hB (fun _ _ ↦ norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have heq : ∫ y in B, ‖pCan hadm h x y‖ = ∫ y in B, pCan hadm h x y := by
      refine setIntegral_congr_ae hB (ae_of_all _ fun y _ ↦ ?_)
      exact Real.norm_of_nonneg (pCan_nonneg_prep hadm h x y)
    rw [heq]
    calc ∫ y in B, pCan hadm h x y
        ≤ ∫ y, pCan hadm h x y :=
          setIntegral_le_integral (hp_int x) (ae_of_all _ fun y ↦ pCan_nonneg_prep hadm h x y)
      _ ≤ 1 := hp_le x

private lemma integral_pCan_swap_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_lt : volume A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    ∫ x in A, ∫ y in B, pCan hadm h x y = ∫ y in B, ∫ x in A, pCan hadm h y x := by
  have hint := integrableOn_pCan_prod hadm hA hB hA_lt hh
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  calc ∫ x in A, ∫ y in B, pCan hadm h x y
      = ∫ y in B, ∫ x in A, pCan hadm h x y := integral_integral_swap hint
    _ = ∫ y in B, ∫ x in A, pCan hadm h y x := by
        refine setIntegral_congr_ae hB (ae_of_all _ fun y _ ↦ ?_)
        refine setIntegral_congr_ae hA (ae_of_all _ fun x _ ↦ ?_)
        simpa [pCan_def] using pDCan_symm hadm Set.univ h x y

lemma integral_jump_le_lipschitz (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hdisjK : Disjoint K₁ K₂)
    {u_fn w_fn φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {C₁ C₂ : ℝ≥0} (hφ₁_supp : HasCompactSupport φ₁) (hφ₂_supp : HasCompactSupport φ₂)
    (hφ₁_lip : LipschitzWith C₁ φ₁) (hφ₂_lip : LipschitzWith C₂ φ₂)
    (hdisj : Disjoint (tsupport φ₁) (tsupport φ₂))
    (hφ₁_nn : ∀ x, 0 ≤ φ₁ x) (hφ₂_nn : ∀ y, 0 ≤ φ₂ y)
    (hu_nn : ∀ z ∈ K₁, 0 ≤ u_fn z) (hw_nn : ∀ w ∈ K₂, 0 ≤ w_fn w)
    (hu_le : ∀ z ∈ K₁, u_fn z ≤ φ₁ z) (hw_le : ∀ w ∈ K₂, w_fn w ≤ φ₂ w)
    (hu_cont : ContinuousOn u_fn K₁) (hw_cont : ContinuousOn w_fn K₂) :
    ∫ z in K₁, u_fn z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w ≤
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn : ∀ z w, 0 ≤ stableLikeJumpKernel β α ψ κ z w := fun z w ↦
    stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff z w
  obtain ⟨_, _, M_J, hMJ_nn, _, hJ_bd⟩ := exists_bounded_jumpKernel_of_compact_disjoint
    hadm hφ₁_supp hφ₂_supp hdisj
  obtain ⟨_, _, M_JK, hMJK_nn, _, hJK_bd⟩ := exists_bounded_jumpKernel_of_compact_disjoint
    hadm hK₁ hK₂ hdisjK
  obtain ⟨B₁₀, hB₁₀⟩ := hφ₁_supp.isCompact.exists_bound_of_continuousOn
    hφ₁_lip.continuous.continuousOn
  obtain ⟨B₂₀, hB₂₀⟩ := hφ₂_supp.isCompact.exists_bound_of_continuousOn
    hφ₂_lip.continuous.continuousOn
  let B₁ : ℝ := max B₁₀ 0
  let B₂ : ℝ := max B₂₀ 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  have hB₁ : ∀ x, φ₁ x ≤ B₁ := fun x ↦ by
    by_cases hx : x ∈ tsupport φ₁
    · exact (le_abs_self _).trans ((hB₁₀ x hx).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx]; exact hB₁_nn
  have hB₂ : ∀ y, φ₂ y ≤ B₂ := fun y ↦ by
    by_cases hy : y ∈ tsupport φ₂
    · exact (le_abs_self _).trans ((hB₂₀ y hy).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hy]; exact hB₂_nn
  let S_prod := tsupport φ₁ ×ˢ tsupport φ₂
  have hS_comp : IsCompact S_prod := hφ₁_supp.prod hφ₂_supp
  have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
      ((hφ₁_lip.continuous.measurable.comp measurable_fst).mul
        (hφ₂_lip.continuous.measurable.comp measurable_snd)).mul hJ_meas
    refine ((integrableOn_const hS_comp.measure_lt_top.ne (C := B₁ * B₂ * M_J)).integrable_indicator
      hS_comp.isClosed.measurableSet).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    by_cases hq : q ∈ S_prod
    · rw [Set.indicator_of_mem hq, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (hφ₁_nn q.1) (hφ₂_nn q.2)) (hJ_nn q.1 q.2))]
      exact mul_le_mul (mul_le_mul (hB₁ q.1) (hB₂ q.2) (hφ₂_nn q.2) hB₁_nn)
        (hJ_bd q.1 hq.1 q.2 hq.2) (hJ_nn q.1 q.2) (mul_nonneg hB₁_nn hB₂_nn)
    · rw [Set.indicator_of_notMem hq]
      have h0 : φ₁ q.1 * φ₂ q.2 = 0 := by
        by_contra hne
        exact hq ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
          subset_tsupport _ (right_ne_zero_of_mul hne)⟩
      rw [h0, zero_mul, norm_zero]
  have hw_ae : AEStronglyMeasurable w_fn (volume.restrict K₂) :=
    hw_cont.aestronglyMeasurable hK₂.isClosed.measurableSet
  have hint_K_in : ∀ z ∈ K₁,
      IntegrableOn (fun w ↦ stableLikeJumpKernel β α ψ κ z w * w_fn w) K₂ volume :=
    fun z hz ↦ by
      have hm : AEStronglyMeasurable (fun w ↦ stableLikeJumpKernel β α ψ κ z w * w_fn w)
          (volume.restrict K₂) :=
        (hJ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hw_ae
      refine (integrableOn_const hK₂.measure_lt_top.ne (C := M_JK * B₂)).mono' hm ?_
      filter_upwards [ae_restrict_mem hK₂.isClosed.measurableSet] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (hJ_nn z w) (hw_nn w hw))]
      exact mul_le_mul (hJK_bd z hz w hw) ((hw_le w hw).trans (hB₂ w)) (hw_nn w hw) hMJK_nn
  have hint_K_φ : ∀ z ∈ K₁,
      IntegrableOn (fun w ↦ stableLikeJumpKernel β α ψ κ z w * φ₂ w) K₂ volume :=
    fun z hz ↦ by
      have hm : AEStronglyMeasurable (fun w ↦ stableLikeJumpKernel β α ψ κ z w * φ₂ w)
          (volume.restrict K₂) :=
        ((hJ_meas.comp (measurable_const.prodMk measurable_id)).mul
          hφ₂_lip.continuous.measurable).aestronglyMeasurable
      refine (integrableOn_const hK₂.measure_lt_top.ne (C := M_JK * B₂)).mono' hm ?_
      filter_upwards [ae_restrict_mem hK₂.isClosed.measurableSet] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (hJ_nn z w) (hφ₂_nn w))]
      exact mul_le_mul (hJK_bd z hz w hw) (hB₂ w) (hφ₂_nn w) hMJK_nn
  have hint_K_out1 : IntegrableOn (fun z ↦
      u_fn z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w) K₁ volume := by
    have hJw : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableLikeJumpKernel β α ψ κ q.1 q.2 * hw_ae.mk w_fn q.2) :=
      hJ_meas.mul (hw_ae.stronglyMeasurable_mk.measurable.comp measurable_snd)
    have hm_in : AEStronglyMeasurable
        (fun z ↦ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w) (volume.restrict K₁) := by
      have hm1 := (hJw.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict K₂)).aestronglyMeasurable (μ := volume.restrict K₁)
      refine hm1.congr (ae_of_all _ fun z ↦ ?_)
      refine integral_congr_ae (hw_ae.ae_eq_mk.symm.mono fun w hw ↦ ?_)
      dsimp only; rw [hw]
    have hm_out : AEStronglyMeasurable (fun z ↦
        u_fn z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w) (volume.restrict K₁) :=
      ((hu_cont.aestronglyMeasurable hK₁.isClosed.measurableSet).mul hm_in)
    refine (integrableOn_const hK₁.measure_lt_top.ne
      (C := B₁ * (M_JK * B₂ * volume.real K₂))).mono' hm_out ?_
    filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
    have hin_nn : 0 ≤ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w :=
      setIntegral_nonneg hK₂.isClosed.measurableSet fun w hw ↦
        mul_nonneg (hJ_nn z w) (hw_nn w hw)
    have hin_le : ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w ≤
        M_JK * B₂ * volume.real K₂ := by
      have h1 := setIntegral_mono_on (hint_K_in z hz)
        (integrableOn_const hK₂.measure_lt_top.ne (C := M_JK * B₂))
        hK₂.isClosed.measurableSet fun w hw ↦
          mul_le_mul (hJK_bd z hz w hw) ((hw_le w hw).trans (hB₂ w)) (hw_nn w hw) hMJK_nn
      simpa [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₂)] using h1
    rw [Real.norm_of_nonneg (mul_nonneg (hu_nn z hz) hin_nn)]
    exact mul_le_mul ((hu_le z hz).trans (hB₁ z)) hin_le hin_nn hB₁_nn
  have hint_K_out2 : IntegrableOn (fun z ↦
      φ₁ z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w) K₁ volume := by
    have hJφ : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableLikeJumpKernel β α ψ κ q.1 q.2 * φ₂ q.2) :=
      hJ_meas.mul (hφ₂_lip.continuous.measurable.comp measurable_snd)
    have hm_in : Measurable (fun z ↦ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w) :=
      (hJφ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict K₂)).measurable
    refine (integrableOn_const hK₁.measure_lt_top.ne
      (C := B₁ * (M_JK * B₂ * volume.real K₂))).mono'
      (hφ₁_lip.continuous.measurable.mul hm_in).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
    have hin_nn : 0 ≤ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w :=
      setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
        mul_nonneg (hJ_nn z w) (hφ₂_nn w)
    have hin_le : ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w ≤
        M_JK * B₂ * volume.real K₂ := by
      have h1 := setIntegral_mono_on (hint_K_φ z hz)
        (integrableOn_const hK₂.measure_lt_top.ne (C := M_JK * B₂))
        hK₂.isClosed.measurableSet fun w hw ↦
          mul_le_mul (hJK_bd z hz w hw) (hB₂ w) (hφ₂_nn w) hMJK_nn
      simpa [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₂)] using h1
    rw [Real.norm_of_nonneg (mul_nonneg (hφ₁_nn z) hin_nn)]
    exact mul_le_mul (hB₁ z) hin_le hin_nn hB₁_nn
  have hstep1 : ∫ z in K₁, u_fn z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w ≤
      ∫ z in K₁, φ₁ z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w := by
    refine setIntegral_mono_on hint_K_out1 hint_K_out2 hK₁.isClosed.measurableSet fun z hz ↦ ?_
    have hin_nn : 0 ≤ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w :=
      setIntegral_nonneg hK₂.isClosed.measurableSet fun w hw ↦
        mul_nonneg (hJ_nn z w) (hw_nn w hw)
    have hin_le : ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn w ≤
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w :=
      setIntegral_mono_on (hint_K_in z hz) (hint_K_φ z hz) hK₂.isClosed.measurableSet
        fun w hw ↦ mul_le_mul_of_nonneg_left (hw_le w hw) (hJ_nn z w)
    exact mul_le_mul (hu_le z hz) hin_le hin_nn (hφ₁_nn z)
  have hstep2 : ∫ z in K₁, φ₁ z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * φ₂ w =
      ∫ q in K₁ ×ˢ K₂, φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ∂(volume.prod volume) := by
    have hint_sub : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
        (K₁ ×ˢ K₂) (volume.prod volume) :=
      hint_prod.integrableOn
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_sub
    rw [← Measure.prod_restrict, integral_prod _ hint_sub]
    refine setIntegral_congr_ae hK₁.isClosed.measurableSet (ae_of_all _ fun z _ ↦ ?_)
    have heq : (fun w ↦ φ₁ z * φ₂ w * stableLikeJumpKernel β α ψ κ z w) =
        fun w ↦ φ₁ z * (stableLikeJumpKernel β α ψ κ z w * φ₂ w) := funext fun w ↦ by ring
    rw [heq, integral_const_mul]
  have hstep3 : ∫ q in K₁ ×ˢ K₂, φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ∂(volume.prod volume) ≤
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ q.1 * φ₂ q.2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
    setIntegral_le_integral hint_prod (ae_of_all _ fun q ↦
      mul_nonneg (mul_nonneg (hφ₁_nn q.1) (hφ₂_nn q.2)) (hJ_nn q.1 q.2))
  exact hstep1.trans (hstep2 ▸ hstep3)

lemma integral_diff_thickening_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (_hK₁D : K₁ ⊆ D) (_hK₂D : K₂ ⊆ D)
    {r δ_sep C_K₁ C_K₂ M_u M_w ε h : ℝ}
    (hr : 0 < r) (_hδ_sep : 0 < δ_sep) (hr_lt : r < δ_sep / 4)
    (_hCK₁_nn : 0 ≤ C_K₁) (_hCK₂_nn : 0 ≤ C_K₂)
    (hMu_nn : 0 ≤ M_u) (hMw_nn : 0 ≤ M_w) (hε : 0 ≤ ε) (hh : 0 < h)
    (hO₁D : {y | Metric.infDist y K₁ ≤ r} ⊆ D)
    (_hO₂D : {y | Metric.infDist y K₂ ≤ r} ⊆ D)
    (hO₁_dist : ∀ x ∈ {y | Metric.infDist y K₁ ≤ r}, δ_sep ≤ Metric.infDist x K₂)
    (hO₂_dist : ∀ y ∈ {y | Metric.infDist y K₂ ≤ r}, δ_sep ≤ Metric.infDist y K₁)
    (hCK₁ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O → (∀ x ∈ S, δ_sep ≤ Metric.infDist x K₁) →
      O ⊆ {y | Metric.infDist y K₁ < δ_sep / 4} →
      ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₁ * h * volume.real S)
    (hCK₂ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O → (∀ x ∈ S, δ_sep ≤ Metric.infDist x K₂) →
      O ⊆ {y | Metric.infDist y K₂ < δ_sep / 4} →
      ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₂ * h * volume.real S)
    {φ₁ φ₂ u_fn w_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (hφ₁_supp : tsupport φ₁ ⊆ {y | Metric.infDist y K₁ ≤ r})
    (hφ₂_supp : tsupport φ₂ ⊆ {y | Metric.infDist y K₂ ≤ r})
    (hφ₁_bd : ∀ x, 0 ≤ φ₁ x ∧ φ₁ x ≤ M_u) (hφ₂_bd : ∀ y, 0 ≤ φ₂ y ∧ φ₂ y ≤ M_w)
    (hu_cont : ContinuousOn u_fn K₁) (hw_cont : ContinuousOn w_fn K₂)
    (hu_bd : ∀ z ∈ K₁, 0 ≤ u_fn z ∧ u_fn z ≤ M_u)
    (hw_bd : ∀ w ∈ K₂, 0 ≤ w_fn w ∧ w_fn w ≤ M_w)
    (hφ₁_err : ∀ z ∈ K₁, φ₁ z ≤ u_fn z + 3 * ε)
    (hφ₂_err : ∀ w ∈ K₂, φ₂ w ≤ w_fn w + 3 * ε) :
    ∫ z in D, φ₁ z * ∫ w in D, pDCan hadm D h z w * φ₂ w ≤
      (∫ z in K₁, u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
        (3 * ε * (M_u + M_w) * C_K₂ * volume.real K₁ +
          M_u * M_w * (C_K₂ * volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) +
            C_K₁ * volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂))) * h := by
  let O₁ := {y : EuclideanSpace ℝ (Fin d) | Metric.infDist y K₁ ≤ r}
  let O₂ := {y : EuclideanSpace ℝ (Fin d) | Metric.infDist y K₂ ≤ r}
  have hO₁_comp : IsCompact O₁ := isCompact_thickening hK₁ hK₁_ne hr.le
  have hO₂_comp : IsCompact O₂ := isCompact_thickening hK₂ hK₂_ne hr.le
  have hO₁_m : MeasurableSet O₁ := hO₁_comp.isClosed.measurableSet
  have hO₂_m : MeasurableSet O₂ := hO₂_comp.isClosed.measurableSet
  have hK₁_m : MeasurableSet K₁ := hK₁.isClosed.measurableSet
  have hK₂_m : MeasurableSet K₂ := hK₂.isClosed.measurableSet
  have hO₁s_m : MeasurableSet (O₁ \ K₁) := hO₁_m.diff hK₁_m
  have hO₂s_m : MeasurableSet (O₂ \ K₂) := hO₂_m.diff hK₂_m
  have hK₁_O₁ : K₁ ⊆ O₁ := fun z hz ↦ by
    change Metric.infDist z K₁ ≤ r; rw [Metric.infDist_zero_of_mem hz]; exact hr.le
  have hK₂_O₂ : K₂ ⊆ O₂ := fun w hw ↦ by
    change Metric.infDist w K₂ ≤ r; rw [Metric.infDist_zero_of_mem hw]; exact hr.le
  have hO₁_lt_K₂ : ∀ x ∈ O₁, δ_sep ≤ Metric.infDist x K₂ := hO₁_dist
  have hO₂_lt_K₁ : ∀ y ∈ O₂, δ_sep ≤ Metric.infDist y K₁ := hO₂_dist
  have hO₁_sub : O₁ ⊆ {y | Metric.infDist y K₁ < δ_sep / 4} := fun y hy ↦
    lt_of_le_of_lt hy hr_lt
  have hO₂_sub : O₂ ⊆ {y | Metric.infDist y K₂ < δ_sep / 4} := fun y hy ↦
    lt_of_le_of_lt hy hr_lt
  have hp_mono : ∀ z w, pDCan hadm D h z w ≤ pCan hadm h z w := fun z w ↦
    pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) hh z w
  have hp_nn : ∀ z w, 0 ≤ pDCan hadm D h z w := fun z w ↦ pDCan_nonneg hadm D h z w
  have hp_int : ∀ z, Integrable (fun w ↦ pDCan hadm D h z w) volume := fun z ↦
    (integrableOn_iff_integrable_of_support_subset (fun w hw ↦ by
      rw [Function.mem_support] at hw
      by_contra hnot
      exact hw (pDCan_eq_zero_of_not_mem hadm hD hh (Or.inr hnot)))).mp
      (pDCan_integrableOn_and_survivalProb_le_one hadm hD hh z).1
  have hp_can_int : ∀ z, Integrable (fun w ↦ pCan hadm h z w) volume := fun z ↦ by
    rw [← integrableOn_univ]
    exact (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh z).1
  have hpm_D : Measurable (Function.uncurry fun z w ↦ pDCan hadm D h z w) :=
    (measurable_pDCan hadm D).comp (measurable_const.prodMk measurable_id)
  have hp_int_φ₂ : ∀ z, Integrable (fun w ↦ pDCan hadm D h z w * φ₂ w) volume := fun z ↦ by
    have hm : Measurable (fun w ↦ pDCan hadm D h z w * φ₂ w) :=
      (hpm_D.comp (measurable_const.prodMk measurable_id)).mul hφ₂_cont.measurable
    refine ((hp_int z).const_mul M_w).mono' hm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp_nn z w) (hφ₂_bd w).1), mul_comm M_w]
    exact mul_le_mul_of_nonneg_left (hφ₂_bd w).2 (hp_nn z w)
  have h_in_O₂_eq : ∀ z, ∫ w in D, pDCan hadm D h z w * φ₂ w =
      ∫ w in O₂, pDCan hadm D h z w * φ₂ w := fun z ↦ by
    have hD_eq : ∫ w in D, pDCan hadm D h z w * φ₂ w = ∫ w, pDCan hadm D h z w * φ₂ w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        rw [pDCan_eq_zero_of_not_mem hadm hD hh (Or.inr hw), zero_mul]
    have hO₂_eq : ∫ w in O₂, pDCan hadm D h z w * φ₂ w = ∫ w, pDCan hadm D h z w * φ₂ w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
        have hnot : w ∉ tsupport φ₂ := fun hmem ↦ hw (hφ₂_supp hmem)
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [hD_eq, hO₂_eq]
  have hp_D_le1 : ∀ z, ∫ w in O₂, pDCan hadm D h z w * φ₂ w ≤ M_w := fun z ↦ by
    have hs1 := (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh z).2
    have hcan1 : ∫ w, pCan hadm h z w ≤ 1 := by
      simpa [survivalProb_apply, pCan_def, setIntegral_univ] using hs1
    calc ∫ w in O₂, pDCan hadm D h z w * φ₂ w
        ≤ ∫ w, pDCan hadm D h z w * M_w := by
          calc ∫ w in O₂, pDCan hadm D h z w * φ₂ w
              ≤ ∫ w, pDCan hadm D h z w * φ₂ w :=
                setIntegral_le_integral (hp_int_φ₂ z) (ae_of_all _ fun w ↦
                  mul_nonneg (hp_nn z w) (hφ₂_bd w).1)
            _ ≤ ∫ w, pDCan hadm D h z w * M_w :=
                integral_mono (hp_int_φ₂ z) ((hp_int z).mul_const M_w) fun w ↦
                  mul_le_mul_of_nonneg_left (hφ₂_bd w).2 (hp_nn z w)
      _ = (∫ w, pDCan hadm D h z w) * M_w := integral_mul_const _ _
      _ ≤ (∫ w, pCan hadm h z w) * M_w := by
          refine mul_le_mul_of_nonneg_right ?_ hMw_nn
          exact integral_mono (hp_int z) (hp_can_int z) (hp_mono z)
      _ ≤ 1 * M_w := mul_le_mul_of_nonneg_right hcan1 hMw_nn
      _ = M_w := one_mul M_w
  have houter_int : Integrable (fun z ↦ φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w) volume := by
    have hm_in : Measurable (fun z ↦ ∫ w in O₂, pDCan hadm D h z w * φ₂ w) :=
      ((hpm_D.mul (hφ₂_cont.measurable.comp
        measurable_snd)).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict O₂)).measurable
    refine ((integrableOn_const hO₁_comp.measure_lt_top.ne (C := M_u * M_w)).integrable_indicator
      hO₁_m).mono' (hφ₁_cont.measurable.mul hm_in).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have hnn_in : 0 ≤ ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
      setIntegral_nonneg hO₂_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
    by_cases hz : z ∈ O₁
    · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (mul_nonneg (hφ₁_bd z).1 hnn_in)]
      exact mul_le_mul (hφ₁_bd z).2 (hp_D_le1 z) hnn_in hMu_nn
    · have h0 : φ₁ z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hφ₁_supp hmem)
      rw [Set.indicator_of_notMem hz, h0, zero_mul, norm_zero]
  have hD_O₁_eq : ∫ z in D, φ₁ z * ∫ w in D, pDCan hadm D h z w * φ₂ w =
      ∫ z in O₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w := by
    simp_rw [h_in_O₂_eq]
    have h1 : ∫ z in D, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w =
        ∫ z, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ tsupport φ₁ := fun hmem ↦ hz (hO₁D (hφ₁_supp hmem))
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have h2 : ∫ z in O₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w =
        ∫ z, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hnot : z ∉ tsupport φ₁ := fun hmem ↦ hz (hφ₁_supp hmem)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    rw [h1, h2]
  have hO₁_split : ∫ z in O₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w =
      (∫ z in O₁ \ K₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w) +
        (∫ z in K₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w) := by
    have hunion : O₁ = (O₁ \ K₁) ∪ K₁ := (Set.sdiff_union_of_subset hK₁_O₁).symm
    conv_lhs => rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_left hK₁_m
      houter_int.integrableOn houter_int.integrableOn
  have hp_can_O₂_int : ∀ z, IntegrableOn (fun w ↦ pCan hadm h z w) O₂ volume := fun z ↦
    (hp_can_int z).integrableOn
  have hp_can_out_int : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      IntegrableOn (fun x ↦ ∫ y in O, pCan hadm h x y) S volume := by
    intro S O hSm hSlt hOm
    refine (integrableOn_const hSlt (C := 1)).mono' ?_ ?_
    · exact ((measurable_pCan_uncurry hadm h).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict O)).measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hSm] with x _
      have hnn : 0 ≤ ∫ y in O, pCan hadm h x y :=
        setIntegral_nonneg hOm (fun _ _ ↦ pCan_nonneg_prep hadm h x _)
      rw [Real.norm_of_nonneg hnn]
      have hs1 := (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh x).2
      have hcan1 : ∫ y, pCan hadm h x y ≤ 1 := by
        simpa [survivalProb_apply, pCan_def, setIntegral_univ] using hs1
      exact (setIntegral_le_integral (hp_can_int x)
        (ae_of_all _ fun _ ↦ pCan_nonneg_prep hadm h x _)).trans hcan1
  have hO₁s_lt : volume (O₁ \ K₁) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt hO₁_comp.measure_lt_top).ne
  have hO₂s_lt : volume (O₂ \ K₂) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt hO₂_comp.measure_lt_top).ne
  have hterm_O₁s : ∫ z in O₁ \ K₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w ≤
      M_u * M_w * (C_K₂ * volume.real (O₁ \ K₁)) * h := by
    have hpt1 : ∫ z in O₁ \ K₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w ≤
        ∫ z in O₁ \ K₁, M_u * M_w * ∫ w in O₂, pCan hadm h z w := by
      refine setIntegral_mono_on houter_int.integrableOn
        ((hp_can_out_int hO₁s_m hO₁s_lt hO₂_m).const_mul (M_u * M_w)) hO₁s_m fun z _ ↦ ?_
      have hnn_in : 0 ≤ ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_nonneg hO₂_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
      have hin_le : ∫ w in O₂, pDCan hadm D h z w * φ₂ w ≤ M_w * ∫ w in O₂, pCan hadm h z w := by
        calc ∫ w in O₂, pDCan hadm D h z w * φ₂ w
            ≤ ∫ w in O₂, M_w * pCan hadm h z w :=
              setIntegral_mono_on (hp_int_φ₂ z).integrableOn ((hp_can_O₂_int z).const_mul M_w)
                hO₂_m fun w _ ↦ by
                  rw [mul_comm M_w]
                  exact mul_le_mul (hp_mono z w) (hφ₂_bd w).2 (hφ₂_bd w).1
                    (pCan_nonneg_prep hadm h z w)
          _ = M_w * ∫ w in O₂, pCan hadm h z w := integral_const_mul _ _
      calc φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w
          ≤ M_u * (M_w * ∫ w in O₂, pCan hadm h z w) :=
            mul_le_mul (hφ₁_bd z).2 hin_le hnn_in hMu_nn
        _ = M_u * M_w * ∫ w in O₂, pCan hadm h z w := by ring
    have hbd1 := hCK₂ hO₁s_m hO₁s_lt hO₂_m (fun z hz ↦ hO₁_lt_K₂ z hz.1) hO₂_sub
    calc ∫ z in O₁ \ K₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w
        ≤ M_u * M_w * ∫ z in O₁ \ K₁, ∫ w in O₂, pCan hadm h z w := by
          rwa [integral_const_mul] at hpt1
      _ ≤ M_u * M_w * (C_K₂ * h * volume.real (O₁ \ K₁)) :=
          mul_le_mul_of_nonneg_left hbd1 (mul_nonneg hMu_nn hMw_nn)
      _ = M_u * M_w * (C_K₂ * volume.real (O₁ \ K₁)) * h := by ring
  have hK₁_split : ∀ z, ∫ w in O₂, pDCan hadm D h z w * φ₂ w =
      (∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w) +
        (∫ w in K₂, pDCan hadm D h z w * φ₂ w) := fun z ↦ by
    have hunion : O₂ = (O₂ \ K₂) ∪ K₂ := (Set.sdiff_union_of_subset hK₂_O₂).symm
    conv_lhs => rw [hunion]
    exact setIntegral_union disjoint_sdiff_self_left hK₂_m
      (hp_int_φ₂ z).integrableOn (hp_int_φ₂ z).integrableOn
  have hK₁_int_split : ∫ z in K₁, φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w =
      (∫ z in K₁, φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w) +
        (∫ z in K₁, φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w) := by
    have hcongr : (fun z ↦ φ₁ z * ∫ w in O₂, pDCan hadm D h z w * φ₂ w) =
        fun z ↦ (φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w) +
          (φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w) := funext fun z ↦ by
      rw [hK₁_split z, mul_add]
    have hint1 : IntegrableOn (fun z ↦ φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w)
        K₁ volume := by
      have hm_in : Measurable (fun z ↦ ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w) :=
        ((hpm_D.mul (hφ₂_cont.measurable.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (O₂ \ K₂))).measurable
      refine (integrableOn_const hK₁.measure_lt_top.ne (C := M_u * M_w)).mono'
        (hφ₁_cont.measurable.mul hm_in).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK₁_m] with z _
      have hnn : 0 ≤ ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_nonneg hO₂s_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
      rw [Real.norm_of_nonneg (mul_nonneg (hφ₁_bd z).1 hnn)]
      have hle_O₂ : ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w ≤
          ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_mono_set (hp_int_φ₂ z).integrableOn
          (ae_of_all _ fun w ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1)
          Set.sdiff_subset.eventuallySubset
      exact mul_le_mul (hφ₁_bd z).2 (hle_O₂.trans (hp_D_le1 z)) hnn hMu_nn
    have hint2 : IntegrableOn (fun z ↦ φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w)
        K₁ volume := by
      have hm_in : Measurable (fun z ↦ ∫ w in K₂, pDCan hadm D h z w * φ₂ w) :=
        ((hpm_D.mul (hφ₂_cont.measurable.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict K₂)).measurable
      refine (integrableOn_const hK₁.measure_lt_top.ne (C := M_u * M_w)).mono'
        (hφ₁_cont.measurable.mul hm_in).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK₁_m] with z _
      have hnn : 0 ≤ ∫ w in K₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_nonneg hK₂_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
      rw [Real.norm_of_nonneg (mul_nonneg (hφ₁_bd z).1 hnn)]
      have hle_O₂ : ∫ w in K₂, pDCan hadm D h z w * φ₂ w ≤
          ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_mono_set (hp_int_φ₂ z).integrableOn
          (ae_of_all _ fun w ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1) hK₂_O₂.eventuallySubset
      exact mul_le_mul (hφ₁_bd z).2 (hle_O₂.trans (hp_D_le1 z)) hnn hMu_nn
    rw [hcongr, integral_add hint1 hint2]
  have hterm_K₁_O₂s : ∫ z in K₁, φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w ≤
      M_u * M_w * (C_K₁ * volume.real (O₂ \ K₂)) * h := by
    have hint_f : IntegrableOn (fun z ↦ φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w)
        K₁ volume := by
      have hm_in : Measurable (fun z ↦ ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w) :=
        ((hpm_D.mul (hφ₂_cont.measurable.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (O₂ \ K₂))).measurable
      refine (integrableOn_const hK₁.measure_lt_top.ne (C := M_u * M_w)).mono'
        (hφ₁_cont.measurable.mul hm_in).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK₁_m] with z _
      have hnn : 0 ≤ ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_nonneg hO₂s_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
      rw [Real.norm_of_nonneg (mul_nonneg (hφ₁_bd z).1 hnn)]
      have hle_O₂ : ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w ≤
          ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_mono_set (hp_int_φ₂ z).integrableOn
          (ae_of_all _ fun w ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1)
          Set.sdiff_subset.eventuallySubset
      exact mul_le_mul (hφ₁_bd z).2 (hle_O₂.trans (hp_D_le1 z)) hnn hMu_nn
    have hpt2 : ∫ z in K₁, φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w ≤
        ∫ z in K₁, M_u * M_w * ∫ w in O₂ \ K₂, pCan hadm h z w := by
      refine setIntegral_mono_on hint_f
        ((hp_can_out_int hK₁_m hK₁.measure_lt_top.ne hO₂s_m).const_mul (M_u * M_w))
        hK₁_m fun z _ ↦ ?_
      have hnn : 0 ≤ ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_nonneg hO₂s_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
      have hin_le : ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w ≤
          M_w * ∫ w in O₂ \ K₂, pCan hadm h z w := by
        calc ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w
            ≤ ∫ w in O₂ \ K₂, M_w * pCan hadm h z w :=
              setIntegral_mono_on (hp_int_φ₂ z).integrableOn
                ((hp_can_int z).integrableOn.const_mul M_w)
                hO₂s_m fun w _ ↦ by
                  rw [mul_comm M_w]
                  exact mul_le_mul (hp_mono z w) (hφ₂_bd w).2 (hφ₂_bd w).1
                    (pCan_nonneg_prep hadm h z w)
          _ = M_w * ∫ w in O₂ \ K₂, pCan hadm h z w := integral_const_mul _ _
      calc φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w
          ≤ M_u * (M_w * ∫ w in O₂ \ K₂, pCan hadm h z w) :=
            mul_le_mul (hφ₁_bd z).2 hin_le hnn hMu_nn
        _ = M_u * M_w * ∫ w in O₂ \ K₂, pCan hadm h z w := by ring
    rw [integral_const_mul] at hpt2
    have hsw := integral_pCan_swap_eq hadm hK₁_m hO₂s_m hK₁.measure_lt_top.ne hh
    have hbd2 := hCK₁ hO₂s_m hO₂s_lt hK₁_m (fun w hw ↦ hO₂_lt_K₁ w hw.1) (hK₁_O₁.trans hO₁_sub)
    calc ∫ z in K₁, φ₁ z * ∫ w in O₂ \ K₂, pDCan hadm D h z w * φ₂ w
        ≤ M_u * M_w * ∫ w in O₂ \ K₂, ∫ z in K₁, pCan hadm h w z := hsw ▸ hpt2
      _ ≤ M_u * M_w * (C_K₁ * h * volume.real (O₂ \ K₂)) :=
          mul_le_mul_of_nonneg_left hbd2 (mul_nonneg hMu_nn hMw_nn)
      _ = M_u * M_w * (C_K₁ * volume.real (O₂ \ K₂)) * h := by ring
  have hterm_K₁_K₂ : ∫ z in K₁, φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w ≤
      (∫ z in K₁, u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
        3 * ε * (M_u + M_w) * C_K₂ * volume.real K₁ * h := by
    have hint_φ : IntegrableOn (fun z ↦ φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w)
        K₁ volume := by
      have hm_in : Measurable (fun z ↦ ∫ w in K₂, pDCan hadm D h z w * φ₂ w) :=
        ((hpm_D.mul (hφ₂_cont.measurable.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict K₂)).measurable
      refine (integrableOn_const hK₁.measure_lt_top.ne (C := M_u * M_w)).mono'
        (hφ₁_cont.measurable.mul hm_in).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK₁_m] with z _
      have hnn : 0 ≤ ∫ w in K₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_nonneg hK₂_m fun w _ ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1
      rw [Real.norm_of_nonneg (mul_nonneg (hφ₁_bd z).1 hnn)]
      have hle_O₂ : ∫ w in K₂, pDCan hadm D h z w * φ₂ w ≤
          ∫ w in O₂, pDCan hadm D h z w * φ₂ w :=
        setIntegral_mono_set (hp_int_φ₂ z).integrableOn
          (ae_of_all _ fun w ↦ mul_nonneg (hp_nn z w) (hφ₂_bd w).1) hK₂_O₂.eventuallySubset
      exact mul_le_mul (hφ₁_bd z).2 (hle_O₂.trans (hp_D_le1 z)) hnn hMu_nn
    have hw_ae : AEStronglyMeasurable w_fn (volume.restrict K₂) :=
      hw_cont.aestronglyMeasurable hK₂_m
    have hint_uw_in : ∀ z, IntegrableOn (fun w ↦ pDCan hadm D h z w * w_fn w) K₂ volume :=
      fun z ↦ by
        have hm : AEStronglyMeasurable (fun w ↦ pDCan hadm D h z w * w_fn w)
            (volume.restrict K₂) :=
          (hpm_D.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hw_ae
        refine ((hp_int z).const_mul M_w).integrableOn.mono' hm ?_
        filter_upwards [ae_restrict_mem hK₂_m] with w hw
        rw [Real.norm_of_nonneg (mul_nonneg (hp_nn z w) (hw_bd w hw).1), mul_comm M_w]
        exact mul_le_mul_of_nonneg_left (hw_bd w hw).2 (hp_nn z w)
    have hint_uw : IntegrableOn (fun z ↦ u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w)
        K₁ volume := by
      have hm_in : AEStronglyMeasurable
          (fun z ↦ ∫ w in K₂, pDCan hadm D h z w * w_fn w) (volume.restrict K₁) := by
        have hpw : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pDCan hadm D h q.1 q.2 * hw_ae.mk w_fn q.2) :=
          hpm_D.mul (hw_ae.stronglyMeasurable_mk.measurable.comp measurable_snd)
        have hm1 := (hpw.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict K₂)).aestronglyMeasurable (μ := volume.restrict K₁)
        refine hm1.congr (ae_of_all _ fun z ↦ ?_)
        refine integral_congr_ae (hw_ae.ae_eq_mk.symm.mono fun w hw ↦ ?_)
        dsimp only; rw [hw]
      refine (integrableOn_const hK₁.measure_lt_top.ne (C := M_u * M_w)).mono'
        ((hu_cont.aestronglyMeasurable hK₁_m).mul hm_in) ?_
      filter_upwards [ae_restrict_mem hK₁_m] with z hz
      have hnn : 0 ≤ ∫ w in K₂, pDCan hadm D h z w * w_fn w :=
        setIntegral_nonneg hK₂_m fun w hw ↦ mul_nonneg (hp_nn z w) (hw_bd w hw).1
      rw [Real.norm_of_nonneg (mul_nonneg (hu_bd z hz).1 hnn)]
      have hle1 : ∫ w in K₂, pDCan hadm D h z w * w_fn w ≤ M_w := by
        have hcan1 : ∫ w, pCan hadm h z w ≤ 1 := by
          simpa [survivalProb_apply, pCan_def, setIntegral_univ] using
            (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ hh z).2
        calc ∫ w in K₂, pDCan hadm D h z w * w_fn w
            ≤ ∫ w in K₂, pDCan hadm D h z w * M_w :=
              setIntegral_mono_on (hint_uw_in z) ((hp_int z).integrableOn.mul_const M_w) hK₂_m
                fun w hw ↦ mul_le_mul_of_nonneg_left (hw_bd w hw).2 (hp_nn z w)
          _ = (∫ w in K₂, pDCan hadm D h z w) * M_w := integral_mul_const _ _
          _ ≤ (∫ w, pCan hadm h z w) * M_w := by
              refine mul_le_mul_of_nonneg_right ?_ hMw_nn
              calc ∫ w in K₂, pDCan hadm D h z w
                  ≤ ∫ w, pDCan hadm D h z w :=
                    setIntegral_le_integral (hp_int z) (ae_of_all _ fun w ↦ hp_nn z w)
                _ ≤ ∫ w, pCan hadm h z w := integral_mono (hp_int z) (hp_can_int z) (hp_mono z)
          _ ≤ 1 * M_w := mul_le_mul_of_nonneg_right hcan1 hMw_nn
          _ = M_w := one_mul M_w
      exact mul_le_mul (hu_bd z hz).2 hle1 hnn hMu_nn
    have herr_int : IntegrableOn (fun z ↦
        (u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
          3 * ε * (M_u + M_w) * ∫ w in K₂, pCan hadm h z w) K₁ volume :=
      hint_uw.add ((hp_can_out_int hK₁_m hK₁.measure_lt_top.ne hK₂_m).const_mul _)
    have hpt3 : ∫ z in K₁, φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w ≤
        ∫ z in K₁, (u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
          3 * ε * (M_u + M_w) * ∫ w in K₂, pCan hadm h z w := by
      refine setIntegral_mono_on hint_φ herr_int hK₁_m fun z hz ↦ ?_
      have hpw_le : ∫ w in K₂, pDCan hadm D h z w * (φ₁ z * φ₂ w) ≤
          ∫ w in K₂, pDCan hadm D h z w * (u_fn z * w_fn w + 3 * ε * (M_u + M_w)) := by
        have hint_lhs : IntegrableOn (fun w ↦ pDCan hadm D h z w * (φ₁ z * φ₂ w))
            K₂ volume :=
          Integrable.congr ((hp_int_φ₂ z).integrableOn.const_mul (φ₁ z))
            (ae_of_all _ fun w ↦ by dsimp only; ring)
        have hint_rhs : IntegrableOn
            (fun w ↦ pDCan hadm D h z w * (u_fn z * w_fn w + 3 * ε * (M_u + M_w)))
            K₂ volume :=
          Integrable.congr (((hint_uw_in z).const_mul (u_fn z)).add
            ((hp_int z).integrableOn.const_mul (3 * ε * (M_u + M_w))))
            (ae_of_all _ fun w ↦ by simp only [Pi.add_apply]; ring)
        refine setIntegral_mono_on hint_lhs hint_rhs hK₂_m fun w hw ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hp_nn z w)
        have h1 : φ₁ z - u_fn z ≤ 3 * ε := by linarith [hφ₁_err z hz]
        have h2 : φ₂ w - w_fn w ≤ 3 * ε := by linarith [hφ₂_err w hw]
        have heq : φ₁ z * φ₂ w - u_fn z * w_fn w =
            (φ₁ z - u_fn z) * φ₂ w + u_fn z * (φ₂ w - w_fn w) := by ring
        have hsub : φ₁ z * φ₂ w - u_fn z * w_fn w ≤ 3 * ε * (M_u + M_w) := by
          rw [heq]
          have hb1 : (φ₁ z - u_fn z) * φ₂ w ≤ 3 * ε * M_w := by
            rcases le_total 0 (φ₁ z - u_fn z) with hpos | hneg
            · exact mul_le_mul h1 (hφ₂_bd w).2 (hφ₂_bd w).1 (by positivity)
            · exact (mul_nonpos_of_nonpos_of_nonneg hneg (hφ₂_bd w).1).trans (by positivity)
          have hb2 : u_fn z * (φ₂ w - w_fn w) ≤ M_u * (3 * ε) := by
            rcases le_total 0 (φ₂ w - w_fn w) with hpos | hneg
            · exact mul_le_mul (hu_bd z hz).2 h2 hpos hMu_nn
            · exact (mul_nonpos_of_nonneg_of_nonpos (hu_bd z hz).1 hneg).trans (by positivity)
          linarith
        linarith
      have hl_eq : ∫ w in K₂, pDCan hadm D h z w * (φ₁ z * φ₂ w) =
          φ₁ z * ∫ w in K₂, pDCan hadm D h z w * φ₂ w := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae hK₂_m (ae_of_all _ fun w _ ↦ by ring)
      have hr_eq : ∫ w in K₂, pDCan hadm D h z w * (u_fn z * w_fn w + 3 * ε * (M_u + M_w)) =
          (u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
            3 * ε * (M_u + M_w) * ∫ w in K₂, pDCan hadm D h z w := by
        have ha1 : (fun w ↦ pDCan hadm D h z w * (u_fn z * w_fn w + 3 * ε * (M_u + M_w))) =
            fun w ↦ u_fn z * (pDCan hadm D h z w * w_fn w) +
              3 * ε * (M_u + M_w) * pDCan hadm D h z w := funext fun w ↦ by ring
        rw [ha1, integral_add ((hint_uw_in z).const_mul _) ((hp_int z).integrableOn.const_mul _),
          integral_const_mul, integral_const_mul]
      have hcan_le : ∫ w in K₂, pDCan hadm D h z w ≤ ∫ w in K₂, pCan hadm h z w :=
        setIntegral_mono_on (hp_int z).integrableOn (hp_can_int z).integrableOn hK₂_m
          fun w _ ↦ hp_mono z w
      have hc_nn : 0 ≤ 3 * ε * (M_u + M_w) :=
        mul_nonneg (mul_nonneg (by positivity) hε) (add_nonneg hMu_nn hMw_nn)
      rw [← hl_eq]
      refine hpw_le.trans ?_
      rw [hr_eq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcan_le hc_nn)
    have hsplit_rhs : ∫ z in K₁, (u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
        3 * ε * (M_u + M_w) * ∫ w in K₂, pCan hadm h z w =
        (∫ z in K₁, u_fn z * ∫ w in K₂, pDCan hadm D h z w * w_fn w) +
          3 * ε * (M_u + M_w) * ∫ z in K₁, ∫ w in K₂, pCan hadm h z w := by
      rw [integral_add hint_uw ((hp_can_out_int hK₁_m hK₁.measure_lt_top.ne hK₂_m).const_mul _),
        integral_const_mul]
    have hbd3 := hCK₂ hK₁_m hK₁.measure_lt_top.ne hK₂_m (fun z hz ↦ hO₁_lt_K₂ z (hK₁_O₁ hz))
      (hK₂_O₂.trans hO₂_sub)
    rw [hsplit_rhs] at hpt3
    refine hpt3.trans (add_le_add le_rfl ?_)
    have hc_nn : 0 ≤ 3 * ε * (M_u + M_w) :=
      mul_nonneg (mul_nonneg (by positivity) hε) (add_nonneg hMu_nn hMw_nn)
    calc 3 * ε * (M_u + M_w) * ∫ z in K₁, ∫ w in K₂, pCan hadm h z w
        ≤ 3 * ε * (M_u + M_w) * (C_K₂ * h * volume.real K₁) :=
          mul_le_mul_of_nonneg_left hbd3 hc_nn
      _ = 3 * ε * (M_u + M_w) * C_K₂ * volume.real K₁ * h := by ring
  rw [hD_O₁_eq, hO₁_split, hK₁_int_split]
  linarith

lemma inner_nonneg_of_ae {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : ↥(dirichletL2Submodule d D)}
    (hu : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    0 ≤ ⟪u, v⟫ := by
  have hco : ⟪u, v⟫ = ⟪u.1, v.1⟫ := rfl
  rw [hco, dirichletL2_inner_eq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu, hv] with x hxu hxv
  exact mul_nonneg hxu hxv

lemma inner_le_of_ae {D : Set (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ v : ↥(dirichletL2Submodule d D)}
    (hu : (u₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ⟪u₁, v⟫ ≤ ⟪u₂, v⟫ := by
  have h1 : ⟪u₁, v⟫ = ⟪u₁.1, v.1⟫ := rfl
  have h2 : ⟪u₂, v⟫ = ⟪u₂.1, v.1⟫ := rfl
  rw [h1, h2, dirichletL2_inner_eq, dirichletL2_inner_eq]
  refine integral_mono_ae ((Lp.memLp u₁.1).integrable_mul (Lp.memLp v.1))
    ((Lp.memLp u₂.1).integrable_mul (Lp.memLp v.1)) ?_
  filter_upwards [hu, hv] with x hxu hxv
  exact mul_le_mul_of_nonneg_right hxu hxv

lemma duhamel_telescope_sum (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁U : K₁ ⊆ U) (hK₂D : K₂ ⊆ D)
    (hdisj : Disjoint U K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < t)
    {n : ℕ} (hn : 0 < n) :
    let h := (b - a) / (n : ℝ)
    ∑ k ∈ Finset.range n, ∫ z in K₁,
        dirichletSemigroupRep hadm hU (a + (k : ℝ) * h) f z *
          ∫ w in K₂, pDCan hadm D h z w *
            dirichletSemigroupRep hadm hD (t - (a + ((k : ℝ) + 1) * h)) g w ≤
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ := by
  intro h
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  let Φ : ℕ → ℝ := fun k ↦
    ⟪(dirichletSemigroup hadm hD).op (t - a - (k : ℝ) * h)
      (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (a + (k : ℝ) * h) f)), g⟫
  have hstep : ∀ k ∈ Finset.range n,
      ∫ z in K₁, dirichletSemigroupRep hadm hU (a + (k : ℝ) * h) f z *
        ∫ w in K₂, pDCan hadm D h z w *
          dirichletSemigroupRep hadm hD (t - (a + ((k : ℝ) + 1) * h)) g w ≤
        Φ k - Φ (k + 1) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hk_le : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hk_lt
    have hkh_le : ((k : ℝ) + 1) * h ≤ b - a := by
      calc ((k : ℝ) + 1) * h ≤ (n : ℝ) * ((b - a) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le hh.le
        _ = b - a := by field_simp [(Nat.cast_pos.mpr hn).ne']
    have hs : 0 < a + (k : ℝ) * h :=
      add_pos_of_pos_of_nonneg ha (mul_nonneg (Nat.cast_nonneg k) hh.le)
    have hτ : 0 < t - a - ((k : ℝ) + 1) * h := by linarith
    have hsub := inner_pDCan_sub_inner_lower hadm hU hD hUD hK₁ hK₂ hK₁U hK₂D hdisj
      hf_nn hg_nn hs hτ hh
    have heq1 : t - (a + ((k : ℝ) + 1) * h) = t - a - ((k : ℝ) + 1) * h := by ring
    have heq2 : t - a - ((k : ℝ) + 1) * h + h = t - a - (k : ℝ) * h := by ring
    have heq3 : a + (k : ℝ) * h + h = a + ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
    have heq4 : t - a - ((k : ℝ) + 1) * h = t - a - ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
    have ht1 : ⟪(dirichletSemigroup hadm hD).op (t - a - ((k : ℝ) + 1) * h + h)
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (a + (k : ℝ) * h) f)), g⟫ =
        Φ k :=
      congrArg (fun r ↦ ⟪(dirichletSemigroup hadm hD).op r
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (a + (k : ℝ) * h) f)), g⟫) heq2
    have ht2 : ⟪(dirichletSemigroup hadm hD).op (t - a - ((k : ℝ) + 1) * h)
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (a + (k : ℝ) * h + h) f)), g⟫ =
        Φ (k + 1) :=
      congrArg₂ (fun r₁ r₂ ↦ ⟪(dirichletSemigroup hadm hD).op r₁
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op r₂ f)), g⟫) heq4 heq3
    simp_rw [heq1]
    exact hsub.trans_eq (congrArg₂ (· - ·) ht1 ht2)
  have hsum_le : (∑ k ∈ Finset.range n, ∫ z in K₁,
      dirichletSemigroupRep hadm hU (a + (k : ℝ) * h) f z *
        ∫ w in K₂, pDCan hadm D h z w *
          dirichletSemigroupRep hadm hD (t - (a + ((k : ℝ) + 1) * h)) g w) ≤
      Φ 0 - Φ n := by
    refine (Finset.sum_le_sum hstep).trans_eq ?_
    rw [Finset.sum_range_sub' Φ n]
  have hΦn_nn : 0 ≤ Φ n := by
    have hnh : a + (n : ℝ) * h = b := by
      dsimp only [h]; field_simp [(Nat.cast_pos.mpr hn).ne']; ring
    have htnh : t - a - (n : ℝ) * h = t - b := by linarith
    have hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (a + (n : ℝ) * h) f)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) :=
      dirichletSemigroup_nonneg hadm hU (by linarith) hf_nn
    have hw_nn := dirichletSemigroup_nonneg hadm hD (sub_pos.mpr hb).le hu_nn
    have hw_nn' : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (((dirichletSemigroup hadm hD).op (t - a - (n : ℝ) * h)
          (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op (a + (n : ℝ) * h) f))).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [htnh] using hw_nn
    exact inner_nonneg_of_ae hw_nn' hg_nn
  have hΦ0_le : Φ 0 ≤ ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ := by
    have hta : 0 ≤ t - a := by linarith
    have hmono_UD : ((embedL2Submodule hUD ((dirichletSemigroup hadm hU).op a f)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (((dirichletSemigroup hadm hD).op a (embedL2Submodule hUD f)).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) :=
      dirichletSemigroup_mono_domain hadm hU hD hUD ha.le
        (f₁ := f) (f₂ := embedL2Submodule hUD f) hf_nn (ae_of_all _ fun _ ↦ le_rfl)
    have hmono := dirichletSemigroup_mono hadm hD hta hmono_UD
    have hle := inner_le_of_ae hmono hg_nn
    have hop : (dirichletSemigroup hadm hD).op (t - a)
        ((dirichletSemigroup hadm hD).op a (embedL2Submodule hUD f)) =
        (dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f) :=
      ((dirichletSemigroup hadm hD).op_add_apply hta ha.le (embedL2Submodule hUD f)).symm.trans
        (congrArg (fun r ↦ (dirichletSemigroup hadm hD).op r (embedL2Submodule hUD f))
          (sub_add_cancel t a))
    have hΦ0_eq : Φ 0 = ⟪(dirichletSemigroup hadm hD).op (t - a)
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op a f)), g⟫ := by
      dsimp only [Φ]
      exact congrArg₂ (fun r₁ r₂ ↦ ⟪(dirichletSemigroup hadm hD).op r₁
        (embedL2Submodule hUD ((dirichletSemigroup hadm hU).op r₂ f)), g⟫)
        (by ring) (by ring)
    exact hΦ0_eq.trans_le (hle.trans_eq (congrArg (fun x ↦ ⟪x, g⟫) hop))
  linarith

lemma setIntegral_Icc_eq_sum_Ioc {F : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hF : IntegrableOn F (Icc a b) volume)
    {M : ℕ} (hM : 0 < M) :
    let Δ := (b - a) / (M : ℝ)
    ∫ s in Icc a b, F s =
      ∑ m ∈ Finset.range M, ∫ s in Ioc (a + (m : ℝ) * Δ) (a + ((m : ℝ) + 1) * Δ), F s := by
  intro Δ
  have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  rw [integral_Icc_eq_integral_Ioc]
  have hsub : ∀ k ≤ M,
      ∫ s in Ioc a (a + (k : ℝ) * Δ), F s =
        ∑ m ∈ Finset.range k, ∫ s in Ioc (a + (m : ℝ) * Δ) (a + ((m : ℝ) + 1) * Δ), F s := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ M := Nat.le_of_succ_le hk
      have h_le1 : a ≤ a + (k : ℝ) * Δ := by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ]
      have h_le2 : a + (k : ℝ) * Δ ≤ a + ((k + 1 : ℕ) : ℝ) * Δ := by
        push_cast; linarith
      have h_le3 : a + ((k + 1 : ℕ) : ℝ) * Δ ≤ b := by
        have hkM : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
        calc a + ((k + 1 : ℕ) : ℝ) * Δ
            ≤ a + (M : ℝ) * ((b - a) / (M : ℝ)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hkM hΔ)
          _ = b := by field_simp [(Nat.cast_pos.mpr hM).ne']; ring
      have hint1 : IntegrableOn F (Ioc a (a + (k : ℝ) * Δ)) volume :=
        hF.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (h_le2.trans h_le3)))
      have hint2 : IntegrableOn F (Ioc (a + (k : ℝ) * Δ) (a + ((k + 1 : ℕ) : ℝ) * Δ)) volume :=
        hF.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc h_le1 h_le3))
      have hunion : Ioc a (a + ((k + 1 : ℕ) : ℝ) * Δ) =
          Ioc a (a + (k : ℝ) * Δ) ∪ Ioc (a + (k : ℝ) * Δ) (a + ((k + 1 : ℕ) : ℝ) * Δ) :=
        (Set.Ioc_union_Ioc_eq_Ioc h_le1 h_le2).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hint1 hint2, ih hk', Finset.sum_range_succ]
      push_cast; rfl
  have hM_eq : a + (M : ℝ) * Δ = b := by
    dsimp only [Δ]; field_simp [(Nat.cast_pos.mpr hM).ne']; ring
  have hres := hsub M le_rfl
  rwa [hM_eq] at hres

lemma sum_range_mul_eq {q : ℕ} (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (M * q), f k =
      ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range q, f (m * q + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]


end DuhamelExit

end ProbabilityTheory
