module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezPerturb
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezDbar
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezContour
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezHarnack
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezCutoff
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Finite-Depth Suárez $\bar\partial$-Data Construction

Constructs the single-depth perturbed holomorphic function $g_1$, pigeonhole-moat zero cluster
$Z_{\mathrm{act}}$, smooth cutoff $\chi_N \in C_c^2(B(0, 1))$, and bounded $C^1$ solution
$v_N$ of $g_1 \cdot \bar\partial v_N = \bar\partial \chi_N$ with uniform bound
`suarezDbarSolBound (suarezCellLower ε)` independent of the depth $N$ and threshold $\beta$.
-/

@[expose] public section

open Set Metric Filter MeasureTheory ComplexConjugate
open TauCeti (conjWirtingerDeriv pseudoHyperbolicExpr)
open scoped Real Topology ContDiff

namespace Complex

/-! ### Section 1: Algebraic, Finset, and Wirtinger helpers -/

/-- Weak triangle inequality for the pseudohyperbolic metric on the open unit disc. -/
theorem pseudoHyperbolicExpr_triangle_weak {z w ζ : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hζ : ‖ζ‖ < 1) :
    pseudoHyperbolicExpr z ζ ≤ pseudoHyperbolicExpr z w + pseudoHyperbolicExpr w ζ := by
  have h1 := pseudoHyperbolicExpr_triangle_strong hz hζ hw
  have hnn1 := TauCeti.pseudoHyperbolicExpr_nonneg z w
  have hnn2 := TauCeti.pseudoHyperbolicExpr_nonneg w ζ
  have hden : (1 : ℝ) ≤ 1 + pseudoHyperbolicExpr z w * pseudoHyperbolicExpr w ζ := by
    nlinarith
  exact h1.trans (div_le_self (add_nonneg hnn1 hnn2) hden)

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    DifferentiableAt ℝ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [differentiableAt_const]
  | insert a t ha ih =>
    have heq : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cw_ofReal_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℝ) (z : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    conjWirtingerDeriv (fun w ↦ ((∏ i ∈ s, f i w : ℝ) : ℂ)) z 1 =
      ∑ i ∈ s, conjWirtingerDeriv (fun w ↦ (f i w : ℂ)) z 1 *
        ((∏ j ∈ s.erase i, f j z : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z = 0 :=
      (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero
    simp only [Finset.prod_empty, Complex.ofReal_one, Finset.sum_empty, h0, zero_apply]
  | insert a t ha ih =>
    have hfa : DifferentiableAt ℝ (fun w ↦ (f a w : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z (hf a (Finset.mem_insert_self a t))
    have hft_real : DifferentiableAt ℝ (fun w ↦ ∏ i ∈ t, f i w) z :=
      differentiableAt_finset_prod t f z fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hft : DifferentiableAt ℝ (fun w ↦ ((∏ i ∈ t, f i w : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z hft_real
    have heq : (fun w ↦ ((∏ i ∈ insert a t, f i w : ℝ) : ℂ)) =
        fun w ↦ (f a w : ℂ) * ((∏ i ∈ t, f i w : ℝ) : ℂ) := by
      ext w; rw [Finset.prod_insert ha, Complex.ofReal_mul]
    rw [heq]
    have hmul := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (TauCeti.conjWirtingerDeriv_fun_mul hfa hft)
    simp only [add_apply, smul_apply, smul_eq_mul] at hmul
    rw [hmul, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]),
        Complex.ofReal_mul]
      ring

private lemma cw_ofReal_mul {u v : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    conjWirtingerDeriv (fun w ↦ ((u w * v w : ℝ) : ℂ)) z 1 =
      conjWirtingerDeriv (fun w ↦ (u w : ℂ)) z 1 * (v z : ℂ) +
        (u z : ℂ) * conjWirtingerDeriv (fun w ↦ (v w : ℂ)) z 1 := by
  have huC : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hu
  have hvC : DifferentiableAt ℝ (fun w ↦ (v w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hv
  have heq : (fun w ↦ ((u w * v w : ℝ) : ℂ)) = fun w ↦ (u w : ℂ) * (v w : ℂ) := by
    ext w; exact Complex.ofReal_mul _ _
  rw [heq]
  have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_mul huC hvC)
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rw [h]; ring

private lemma cw_ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℝ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    conjWirtingerDeriv (fun w ↦ ((∑ i ∈ s, f i w : ℝ) : ℂ)) z 1 =
      ∑ i ∈ s, conjWirtingerDeriv (fun w ↦ (f i w : ℂ)) z 1 := by
  have hfC : ∀ i ∈ s, DifferentiableAt ℝ (fun w ↦ (f i w : ℂ)) z := fun i hi ↦
    Complex.ofRealCLM.differentiableAt.comp z (hf i hi)
  have heq : (fun w ↦ ((∑ i ∈ s, f i w : ℝ) : ℂ)) = fun w ↦ ∑ i ∈ s, (f i w : ℂ) := by
    ext w; exact Complex.ofReal_sum s fun i ↦ f i w
  rw [heq, TauCeti.conjWirtingerDeriv_fun_sum hfC]
  simp

private lemma contDiff_cw_ofReal {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (fun z ↦ conjWirtingerDeriv (fun w ↦ (h w : ℂ)) z 1) := by
  have hhC : ContDiff ℝ 2 (fun w ↦ (h w : ℂ)) := Complex.ofRealCLM.contDiff.comp hh
  have hfd : ContDiff ℝ 1 (fderiv ℝ (fun w ↦ (h w : ℂ))) := hhC.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun w ↦ (h w : ℂ)) z 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd
  have hI : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun w ↦ (h w : ℂ)) z Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp hfd
  have heq : (fun z ↦ conjWirtingerDeriv (fun w ↦ (h w : ℂ)) z 1) =
      fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ (h w : ℂ)) z 1 +
        Complex.I * fderiv ℝ (fun w ↦ (h w : ℂ)) z Complex.I) := by
    ext z
    rw [TauCeti.conjWirtingerDeriv_apply]
    simp [smul_eq_mul]
  rw [heq]
  exact (h1.add (contDiff_const.mul hI)).const_smul _

private lemma finset_sum_union_le {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι}
    {f : ι → ℝ} (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left s₂ (Finset.mem_inter.mp hx).1)
  linarith

private lemma finset_sum_biUnion_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (t : ι → Finset κ) (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := finset_sum_union_le (s₁ := t a) (s₂ := u.biUnion t) (f := f) fun x _ ↦ hf x
    linarith

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ}
    {S : Set ℂ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun z ↦ ∑ i ∈ s, f i z) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ}
    {S : Set ℂ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    ∫ z in S, ∑ i ∈ s, f i z = ∑ i ∈ s, ∫ z in S, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
      (integrableOn_finset_sum_aux t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Section 2: Perturbation on `contourBoundaryCells` centers -/

/-- Explicit boundary-cell center lower bound achieved by 20-colored Peter Jones perturbation. -/
noncomputable def suarezCellLower (ε : ℝ) : ℝ :=
  perturbLowerBound 20 (Real.exp (-192 * suarezCarlesonConst)) (ε / 4)

/-- Definitional unfolding of `Complex.suarezCellLower`. -/
theorem suarezCellLower_def (ε : ℝ) :
    suarezCellLower ε =
      perturbLowerBound 20 (Real.exp (-192 * suarezCarlesonConst)) (ε / 4) := rfl

/-- Positivity of `Complex.suarezCellLower` for `0 < ε`. -/
theorem suarezCellLower_pos {ε : ℝ} (hε : 0 < ε) : 0 < suarezCellLower ε :=
  perturbLowerBound_pos 20 (Real.exp_pos _) (by linarith)

private lemma exists_boundary_cell_perturb
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf1 : ‖f‖ ≤ 1) (hg1 : ‖g‖ ≤ 1)
    {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ) :
    ∃ g₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖g₁ - g‖ < ε / 4 ∧ ‖g₁‖ ≤ 2 ∧
      ∀ p ∈ contourBoundaryCells f β N,
        suarezCellLower ε ≤
          ‖g₁.1 ⟨dyadicCellCenter p.1 p.2, dyadicCellCenter_mem_ball p.1 p.2⟩‖ := by
  classical
  let B := contourBoundaryCells f β N
  let δc : ℝ := Real.exp (-192 * suarezCarlesonConst)
  let S : Fin 20 → Set ℂ := fun i ↦
    {z : ℂ | ∃ p ∈ B, dyadicCellColor p.1 p.2 = finProdFinEquiv.symm i ∧
      z = dyadicCellCenter p.1 p.2}
  have hS_sub : ∀ i : Fin 20, S i ⊆ ball (0 : ℂ) 1 := by
    rintro i z ⟨p, _, _, rfl⟩
    exact dyadicCellCenter_mem_ball p.1 p.2
  have hS_sep : ∀ i : Fin 20, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S i → ∀ a ∈ F,
      δc ≤ ∏ b ∈ F.erase a, pseudoHyperbolicExpr b a := by
    intro i
    refine finset_prod_ge_of_carleson_and_separated (hS_sub i) contourCarlesonConst_pos
      (fun a ha b hb hab ↦ ?_) (fun n k hk F hF ↦ ?_)
    · rcases ha with ⟨p, hpB, hpcol, rfl⟩
      rcases hb with ⟨q, hqB, hqcol, rfl⟩
      have hp_valid : p.2 < 2 ^ p.1 :=
        (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hpB).1).2
      have hq_valid : q.2 < 2 ^ q.1 :=
        (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hqB).1).2
      have hpq : p ≠ q := fun h ↦ hab (by rw [h])
      exact half_le_pseudoHyperbolicExpr_of_same_color_ne_cell
        (dyadicCellCenter_mem_dyadicCellTop hp_valid)
        (dyadicCellCenter_mem_dyadicCellTop hq_valid)
        (hpcol.trans hqcol.symm) hpq
    · let Bnk := B.filter fun p ↦ cellSub p (n, k)
      have hF_sub_img : F ⊆ Bnk.image (fun p ↦ dyadicCellCenter p.1 p.2) := by
        intro z hzF
        obtain ⟨⟨p, hpB, _, rfl⟩, hzBox⟩ := hF hzF
        have hp_valid : p.2 < 2 ^ p.1 :=
          (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hpB).1).2
        have htop := dyadicCellCenter_mem_dyadicCellTop hp_valid
        have hsub : cellSub p (n, k) := by
          have h1 := (mem_dyadicCarlesonBox_iff_dyadicSub htop.1).mp hzBox
          rw [htop.2.1, htop.2.2] at h1
          exact h1
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, hsub⟩, rfl⟩
      have h1 : ∑ z ∈ F, (1 - ‖z‖) ≤
          ∑ z ∈ Bnk.image (fun p ↦ dyadicCellCenter p.1 p.2), (1 - ‖z‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub_img fun z hz _ ↦ by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
          exact sub_nonneg.mpr (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2)).le
      have h2 : ∑ z ∈ Bnk.image (fun p ↦ dyadicCellCenter p.1 p.2), (1 - ‖z‖) =
          ∑ p ∈ Bnk, (1 - ‖dyadicCellCenter p.1 p.2‖) := by
        refine Finset.sum_image fun p hp q hq heq ↦ ?_
        have hpv : p.2 < 2 ^ p.1 :=
          (mem_dyadicCellsUpTo_iff.mp
            (mem_contourBoundaryCells_iff.mp (Finset.mem_filter.mp hp).1).1).2
        have hqv : q.2 < 2 ^ q.1 :=
          (mem_dyadicCellsUpTo_iff.mp
            (mem_contourBoundaryCells_iff.mp (Finset.mem_filter.mp hq).1).1).2
        exact dyadicCellCenter_injOn p q hpv hqv heq
      have h3 : ∑ p ∈ Bnk, (1 - ‖dyadicCellCenter p.1 p.2‖) ≤
          ∑ p ∈ Bnk, (1 / 2 : ℝ) ^ p.1 :=
        Finset.sum_le_sum fun p _ ↦ one_sub_norm_dyadicCellCenter_le p.1 p.2
      exact h1.trans (h2.le.trans (h3.trans
        (sum_contourBoundaryCells_dyadicSub_le hf1 hβ0 hβ1 N hk)))
  obtain ⟨g₁, hg₁_dist, hg₁_lo⟩ := exists_perturb_explicit_lowerBound_on_iUnion
    (Real.exp_pos _) hS_sub hS_sep g (by linarith : 0 < ε / 4)
  have hg₁_norm : ‖g₁‖ ≤ 2 := by
    have htri := norm_sub_norm_le g₁ g
    linarith
  refine ⟨g₁, hg₁_dist, hg₁_norm, fun p hpB ↦ ?_⟩
  let i : Fin 20 := finProdFinEquiv (dyadicCellColor p.1 p.2)
  have hmem : dyadicCellCenter p.1 p.2 ∈ S i :=
    ⟨p, hpB, by simp [i], rfl⟩
  exact hg₁_lo i (dyadicCellCenter p.1 p.2) hmem

/-! ### Section 3: Carleson and local $\bar\partial$-data estimates -/

/-- Explicit boundary-ball Carleson constant for the normalized $\bar\partial$-data
`G_N = (\bar\partial \chi_N) / g_1`. -/
noncomputable def suarezDbarCarleson (c₁ : ℝ) : ℝ :=
  let K : ℕ := harnackZeroCount c₁ (99999 / 100000)
  let r_star : ℝ := moatZeroRadius c₁
  let c₂ : ℝ := harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (r_star / 2)
  ((10 : ℝ) ^ 28 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
    suarezCarlesonConst) / c₂

/-- Definitional unfolding of `Complex.suarezDbarCarleson`. -/
theorem suarezDbarCarleson_def (c₁ : ℝ) :
    suarezDbarCarleson c₁ =
      ((10 : ℝ) ^ 28 * π *
        (cellBumpGradConst + (harnackZeroCount c₁ (99999 / 100000) : ℝ) * zeroDiscGradConst) *
        suarezCarlesonConst) /
      harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (moatZeroRadius c₁ / 2) := rfl

/-- Positivity of `Complex.suarezDbarCarleson`. -/
theorem suarezDbarCarleson_pos {c₁ : ℝ} (hc₁ : 0 < c₁) : 0 < suarezDbarCarleson c₁ := by
  rw [suarezDbarCarleson_def]
  have hc₂ := harnackLowerBound_pos hc₁ (half_pos (moatZeroRadius_pos c₁))
    (R_mid := 9999 / 10000) (R₁ := 99999 / 100000)
  have h1 := cellBumpGradConst_pos
  have h2 := zeroDiscGradConst_pos
  have h3 := contourCarlesonConst_pos
  positivity

/-- Explicit local `(1 - ‖z‖)` weight constant for the normalized $\bar\partial$-data
`G_N = (\bar\partial \chi_N) / g_1`. -/
noncomputable def suarezDbarLocal (c₁ : ℝ) : ℝ :=
  let K : ℕ := harnackZeroCount c₁ (99999 / 100000)
  let r_star : ℝ := moatZeroRadius c₁
  let c₂ : ℝ := harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (r_star / 2)
  (12 * cellBumpGradConst + (K : ℝ) * (zeroDiscGradConst / r_star)) / c₂

/-- Definitional unfolding of `Complex.suarezDbarLocal`. -/
theorem suarezDbarLocal_def (c₁ : ℝ) :
    suarezDbarLocal c₁ =
      (12 * cellBumpGradConst +
        (harnackZeroCount c₁ (99999 / 100000) : ℝ) * (zeroDiscGradConst / moatZeroRadius c₁)) /
      harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (moatZeroRadius c₁ / 2) := rfl

/-- Positivity of `Complex.suarezDbarLocal`. -/
theorem suarezDbarLocal_pos {c₁ : ℝ} (hc₁ : 0 < c₁) : 0 < suarezDbarLocal c₁ := by
  rw [suarezDbarLocal_def]
  have hc₂ := harnackLowerBound_pos hc₁ (half_pos (moatZeroRadius_pos c₁))
    (R_mid := 9999 / 10000) (R₁ := 99999 / 100000)
  have hr := moatZeroRadius_pos c₁
  have h1 := cellBumpGradConst_pos
  have h2 := zeroDiscGradConst_pos
  positivity

/-- Explicit uniform $L^\infty$ bound on the normalized $\bar\partial$-solution $v_N$. -/
noncomputable def suarezDbarSolBound (c₁ : ℝ) : ℝ :=
  dbarCarlesonConst * suarezDbarCarleson c₁ + 4 * suarezDbarLocal c₁

/-- Definitional unfolding of `Complex.suarezDbarSolBound`. -/
@[simp]
theorem suarezDbarSolBound_def (c₁ : ℝ) :
    suarezDbarSolBound c₁ =
      dbarCarlesonConst * suarezDbarCarleson c₁ + 4 * suarezDbarLocal c₁ := rfl

/-- Positivity of `Complex.suarezDbarSolBound`. -/
theorem suarezDbarSolBound_pos {c₁ : ℝ} (hc₁ : 0 < c₁) : 0 < suarezDbarSolBound c₁ := by
  rw [suarezDbarSolBound_def]
  have h0 := dbarCarlesonConst_pos
  have h1 := suarezDbarCarleson_pos hc₁
  have h2 := suarezDbarLocal_pos hc₁
  positivity

private lemma one_sub_norm_mul_cw_contourCutoff_le {U : Finset (ℕ × ℕ)}
    (hU : ∀ p ∈ U, p.2 < 2 ^ p.1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) * ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ ≤
      12 * cellBumpGradConst := by
  classical
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hdiff : ∀ p ∈ U, DifferentiableAt ℝ (cellBump p.1 p.2) z := fun p _ ↦
    ((contDiff_cellBump p.1 p.2).differentiable (by norm_num)) z
  have hsum : conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1 =
      ∑ p ∈ U, conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1 :=
    cw_ofReal_sum U (fun p ↦ cellBump p.1 p.2) z hdiff
  obtain ⟨S, hScard, hSmem⟩ := exists_finset_card_le_twelve_tsupport_cellBump hz
  have hzero : ∀ p ∈ U, p ∉ S →
      conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1 = 0 := by
    intro p hpU hpS
    have hnot : z ∉ tsupport (cellBump p.1 p.2) :=
      fun hmem ↦ hpS (hSmem p.1 p.2 (hU p hpU) hmem)
    have hev : (fun w ↦ (cellBump p.1 p.2 w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw
      simp [hw]
    rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]
    rfl
  have hsum_eq : ∑ p ∈ U, conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1 =
      ∑ p ∈ U ∩ S, conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1 := by
    rw [Finset.sum_subset Finset.inter_subset_left]
    intro p hpU hpnot
    exact hzero p hpU fun hpS ↦ hpnot (Finset.mem_inter.mpr ⟨hpU, hpS⟩)
  rw [hsum, hsum_eq]
  calc (1 - ‖z‖) * ‖∑ p ∈ U ∩ S, conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1‖
      ≤ (1 - ‖z‖) * ∑ p ∈ U ∩ S,
          ‖conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) h1z.le
    _ = ∑ p ∈ U ∩ S,
          (1 - ‖z‖) * ‖conjWirtingerDeriv (fun w ↦ (cellBump p.1 p.2 w : ℂ)) z 1‖ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _p ∈ U ∩ S, cellBumpGradConst :=
        Finset.sum_le_sum fun p _ ↦
          one_sub_norm_mul_norm_conjWirtingerDeriv_cellBump_le p.1 p.2 hz
    _ = ((U ∩ S).card : ℝ) * cellBumpGradConst := by simp
    _ ≤ 12 * cellBumpGradConst := by
        have hle : (U ∩ S).card ≤ 12 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hScard
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) cellBumpGradConst_pos.le

private lemma integral_cw_contourCutoff_on_tsupport_cellBump_le
    {U : Finset (ℕ × ℕ)} (hU : ∀ p ∈ U, p.2 < 2 ^ p.1) {p : ℕ × ℕ} (hpv : p.2 < 2 ^ p.1) :
    ∫ z in tsupport (cellBump p.1 p.2),
      ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ ≤
      (10 : ℝ) ^ 18 * π * cellBumpGradConst * (1 / 2 : ℝ) ^ p.1 := by
  let wp := dyadicCellCenter p.1 p.2
  have hwp_top := dyadicCellCenter_mem_dyadicCellTop hpv
  have hwp_lt : ‖wp‖ < 1 := mem_ball_zero_iff.mp hwp_top.1
  have hwp_rad : (1 / 2 : ℝ) ^ (p.1 + 1) < 1 - ‖wp‖ := by
    have := (dyadicRadGen_bounds hwp_lt).1
    rwa [hwp_top.2.1] at this
  have hwp_le : 1 - ‖wp‖ ≤ (1 / 2 : ℝ) ^ p.1 := one_sub_norm_dyadicCellCenter_le p.1 p.2
  have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p.1 := by positivity
  set R_cov : ℝ := 2 * (10 : ℝ) ^ 6 * (1 / 2 : ℝ) ^ p.1
  set M_sup : ℝ := 96000 * cellBumpGradConst * (2 : ℝ) ^ p.1
  have hsub : tsupport (cellBump p.1 p.2) ⊆ closedBall wp R_cov := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := tsupport_cellBump_subset_ball p.1 p.2 hz
    have hph : pseudoHyperbolicExpr z wp ≤ 999 / 1000 :=
      (pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump hpv hz hwp_top).2
    have hph' : pseudoHyperbolicExpr wp z ≤ 999 / 1000 := by
      rwa [TauCeti.pseudoHyperbolicExpr_comm]
    have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le hwp_lt
      (mem_ball_zero_iff.mp hz_ball) (by norm_num) (by norm_num) hph'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hconst : (2 : ℝ) / (1 - 999 / 1000) ^ 2 = 2 * (10 : ℝ) ^ 6 := by norm_num
    rw [hconst] at hbd
    exact hbd.2.2.2.trans (mul_le_mul_of_nonneg_left hwp_le (by positivity))
  have hpt : ∀ z ∈ tsupport (cellBump p.1 p.2),
      ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ ≤ M_sup := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := tsupport_cellBump_subset_ball p.1 p.2 hz
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz_ball)
    have hph : pseudoHyperbolicExpr z wp ≤ 999 / 1000 :=
      (pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump hpv hz hwp_top).2
    have hph' : pseudoHyperbolicExpr wp z ≤ 999 / 1000 := by
      rwa [TauCeti.pseudoHyperbolicExpr_comm]
    have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le hwp_lt
      (mem_ball_zero_iff.mp hz_ball) (by norm_num) (by norm_num) hph'
    have h1z_ge : (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ p.1 ≤ 1 - ‖z‖ := by
      have hconst : (1 / 4000 : ℝ) ≤ (1 - (999 / 1000 : ℝ)) / (2 * (1 + 999 / 1000)) := by
        norm_num
      have h1 : (1 / 4000 : ℝ) * (1 - ‖wp‖) ≤ 1 - ‖z‖ :=
        (mul_le_mul_of_nonneg_right hconst (sub_nonneg.mpr hwp_lt.le)).trans hbd.1
      rw [pow_succ] at hwp_rad
      linarith
    have hloc := one_sub_norm_mul_cw_contourCutoff_le hU hz_ball
    have hdiv : ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ ≤
        12 * cellBumpGradConst / ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ p.1) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul' :
          ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ *
            ((1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ p.1) ≤
          ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ * (1 - ‖z‖) :=
        mul_le_mul_of_nonneg_left h1z_ge (norm_nonneg _)
      linarith
    refine hdiv.trans_eq ?_
    have hinv : (1 / 2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.1 = 1 := by
      rw [← mul_pow]; norm_num
    dsimp only [M_sup]
    have hpos : (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ p.1 ≠ 0 := by positivity
    rw [div_eq_iff hpos]
    linear_combination -(12 * cellBumpGradConst) * hinv
  have hcont : Continuous
      (fun z ↦ ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖) :=
    (contDiff_cw_ofReal (contDiff_contourCutoff U)).continuous.norm
  have hint_const : IntegrableOn (fun _ : ℂ ↦ M_sup) (tsupport (cellBump p.1 p.2)) volume :=
    integrableOn_const (hs := ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne)
  have hint_f : IntegrableOn
      (fun z ↦ ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖)
      (tsupport (cellBump p.1 p.2)) volume :=
    hcont.continuousOn.integrableOn_compact ((isCompact_closedBall wp R_cov).of_isClosed_subset
      (isClosed_tsupport _) hsub)
  have hle1 := setIntegral_mono_on hint_f hint_const (isClosed_tsupport _).measurableSet hpt
  rw [setIntegral_const, smul_eq_mul] at hle1
  have hcb : volume (closedBall wp R_cov) = ENNReal.ofReal (R_cov ^ 2 * π) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg R_cov)]
  have hvol : volume.real (tsupport (cellBump p.1 p.2)) ≤ R_cov ^ 2 * π :=
    (ENNReal.toReal_mono (by rw [hcb]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)).trans_eq (by rw [hcb, ENNReal.toReal_ofReal (by positivity)])
  have hmul : volume.real (tsupport (cellBump p.1 p.2)) * M_sup ≤ (R_cov ^ 2 * π) * M_sup :=
    mul_le_mul_of_nonneg_right hvol (by have := cellBumpGradConst_pos; positivity)
  have hinv : (1 / 2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.1 = 1 := by rw [← mul_pow]; norm_num
  have hcalc : (R_cov ^ 2 * π) * M_sup =
      384 * (10 : ℝ) ^ 15 * π * cellBumpGradConst * (1 / 2 : ℝ) ^ p.1 := by
    dsimp only [R_cov, M_sup]
    calc (2 * (10 : ℝ) ^ 6 * (1 / 2 : ℝ) ^ p.1) ^ 2 * π *
          (96000 * cellBumpGradConst * (2 : ℝ) ^ p.1)
        = 384 * (10 : ℝ) ^ 15 * π * cellBumpGradConst * (1 / 2 : ℝ) ^ p.1 *
            ((1 / 2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.1) := by ring
      _ = 384 * (10 : ℝ) ^ 15 * π * cellBumpGradConst * (1 / 2 : ℝ) ^ p.1 := by
            rw [hinv, mul_one]
  have hC : 0 ≤ π * cellBumpGradConst * (1 / 2 : ℝ) ^ p.1 := by
    have := cellBumpGradConst_pos; positivity
  linarith [hle1.trans hmul]

private lemma sum_contourBoundaryCells_hit_ball_le
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf1 : ‖f‖ ≤ 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (N : ℕ)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {R : ℝ} (hR : 0 < R)
    {F : Finset (ℕ × ℕ)} (hFB : F ⊆ contourBoundaryCells f β N)
    (hFball : ∀ p ∈ F, dyadicCellCenter p.1 p.2 ∈ ball ζ R) :
    ∑ p ∈ F, (1 / 2 : ℝ) ^ p.1 ≤ 24 * suarezCarlesonConst * R := by
  classical
  obtain ⟨n₀, k₁, k₂, k₃, hk₁, hk₂, hk₃, hn₀_le, hcov⟩ :=
    exists_three_dyadicCarlesonBox_cover_ball hζ hR
  let B := contourBoundaryCells f β N
  let F₁ := B.filter fun p ↦ cellSub p (n₀, k₁)
  let F₂ := B.filter fun p ↦ cellSub p (n₀, k₂)
  let F₃ := B.filter fun p ↦ cellSub p (n₀, k₃)
  have hsub : F ⊆ F₁ ∪ F₂ ∪ F₃ := by
    intro p hpF
    have hpB : p ∈ B := hFB hpF
    have hpv : p.2 < 2 ^ p.1 :=
      (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hpB).1).2
    have htop := dyadicCellCenter_mem_dyadicCellTop hpv
    have hmem : dyadicCellCenter p.1 p.2 ∈ ball (0 : ℂ) 1 ∩ ball ζ R := ⟨htop.1, hFball p hpF⟩
    have hbox := hcov hmem
    have to_sub : ∀ k, dyadicCellCenter p.1 p.2 ∈ dyadicCarlesonBox n₀ k →
        cellSub p (n₀, k) := fun k hk ↦ by
      have h1 := (mem_dyadicCarlesonBox_iff_dyadicSub htop.1).mp hk
      rwa [htop.2.1, htop.2.2] at h1
    rcases hbox with (h1 | h2) | h3
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpB, to_sub k₁ h1⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpB, to_sub k₂ h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpB, to_sub k₃ h3⟩)
  have h1 : ∑ p ∈ F, (1 / 2 : ℝ) ^ p.1 ≤ ∑ p ∈ F₁ ∪ F₂ ∪ F₃, (1 / 2 : ℝ) ^ p.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h2 : ∑ p ∈ F₁ ∪ F₂ ∪ F₃, (1 / 2 : ℝ) ^ p.1 ≤
      (∑ p ∈ F₁, (1 / 2 : ℝ) ^ p.1) + (∑ p ∈ F₂, (1 / 2 : ℝ) ^ p.1) +
        (∑ p ∈ F₃, (1 / 2 : ℝ) ^ p.1) := by
    have ha := finset_sum_union_le (s₁ := F₁ ∪ F₂) (s₂ := F₃)
      (f := fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ p.1) fun _ _ ↦ by positivity
    have hb := finset_sum_union_le (s₁ := F₁) (s₂ := F₂)
      (f := fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ p.1) fun _ _ ↦ by positivity
    linarith
  have hb1 : ∑ p ∈ F₁, (1 / 2 : ℝ) ^ p.1 ≤ suarezCarlesonConst * (1 / 2 : ℝ) ^ n₀ :=
    sum_contourBoundaryCells_dyadicSub_le hf1 hβ0 hβ1 N hk₁
  have hb2 : ∑ p ∈ F₂, (1 / 2 : ℝ) ^ p.1 ≤ suarezCarlesonConst * (1 / 2 : ℝ) ^ n₀ :=
    sum_contourBoundaryCells_dyadicSub_le hf1 hβ0 hβ1 N hk₂
  have hb3 : ∑ p ∈ F₃, (1 / 2 : ℝ) ^ p.1 ≤ suarezCarlesonConst * (1 / 2 : ℝ) ^ n₀ :=
    sum_contourBoundaryCells_dyadicSub_le hf1 hβ0 hβ1 N hk₃
  have hC := contourCarlesonConst_pos
  nlinarith

/-- Core single-depth $\bar\partial$-construction: given $\|f\| \le 1$, $\|g\| \le 1$,
$\varepsilon \in (0, 1]$, $\beta \in (0, 1/4]$, and depth $N$, constructs $g_1$ with
$\|g_1 - g\| < \varepsilon / 4$, a pigeonhole-moat zero set $Z_{\mathrm{act}}$, a smooth cutoff
$\chi$, and a $C^1$ function $v$ on $B(0, 1)$ bounded by `suarezDbarSolBound (suarezCellLower ε)`
solving $g_1 \cdot \bar\partial v = \bar\partial \chi$. -/
theorem exists_depth_dbar_data
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf1 : ‖f‖ ≤ 1) (hg1 : ‖g‖ ≤ 1)
    {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ) :
    ∃ (g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) (Z_map : ℂ → Finset ℂ) (v : ℂ → ℂ),
      let B := contourBoundaryCells f β N
      let U := contourInsideCells f β N
      let A := B.image fun p ↦ dyadicCellCenter p.1 p.2
      let Z_act := A.biUnion Z_map
      let c₁ := suarezCellLower ε
      let r_star := moatZeroRadius c₁
      let χ : ℂ → ℝ := fun z ↦ contourCutoff U z * ∏ b ∈ Z_act, zeroDiscCutoff b r_star z
      ‖g₁ - g‖ < ε / 4 ∧ ‖g₁‖ ≤ 2 ∧
      (∀ p ∈ B, c₁ ≤ ‖g₁.1 ⟨dyadicCellCenter p.1 p.2, dyadicCellCenter_mem_ball p.1 p.2⟩‖) ∧
      (∀ a ∈ A, ∀ b ∈ Z_map a, b ∈ ball (0 : ℂ) 1 ∧
        pseudoHyperbolicExpr b a ≤ 9998 / 10000) ∧
      ContDiff ℝ 2 χ ∧
      (∀ z : ℂ, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ContDiffOn ℝ 1 v (ball (0 : ℂ) 1) ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        g₁.1 ⟨z, hz⟩ * conjWirtingerDeriv v z 1 =
          conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ ≤ suarezDbarSolBound c₁) := by
  classical
  obtain ⟨g₁, hg₁_dist, hg₁_norm, hg₁_lo⟩ :=
    exists_boundary_cell_perturb hf1 hg1 hβ0 hβ1 hε0 hε1 N
  let B := contourBoundaryCells f β N
  let U := contourInsideCells f β N
  let A := B.image fun p ↦ dyadicCellCenter p.1 p.2
  let c₁ := suarezCellLower ε
  have hc₁ : 0 < c₁ := suarezCellLower_pos hε0
  have hA_ball : ∀ a ∈ A, a ∈ ball (0 : ℂ) 1 := by
    intro a ha; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    exact dyadicCellCenter_mem_ball p.1 p.2
  have hA_ge : ∀ a ∈ A, ∀ ha : a ∈ ball (0 : ℂ) 1, c₁ ≤ ‖g₁.1 ⟨a, ha⟩‖ := by
    intro a ha ha_b; obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp ha
    exact hg₁_lo p hpB
  obtain ⟨Z_map, hZ_card, hZ_mem, hZ_col, hZ_ann, hZ_mult⟩ :=
    exists_pigeonhole_moat_zeros hg₁_norm hc₁ hA_ball hA_ge
  let Z_act : Finset ℂ := A.biUnion Z_map
  let K : ℕ := harnackZeroCount c₁ (99999 / 100000)
  let r_star : ℝ := moatZeroRadius c₁
  let c₂ : ℝ := harnackLowerBound c₁ (9999 / 10000) (99999 / 100000) (r_star / 2)
  have hr_pos : 0 < r_star := moatZeroRadius_pos c₁
  have hr_le : r_star ≤ 1 / 20000 := moatZeroRadius_le c₁
  have hr_qtr : r_star ≤ 1 / 4 := hr_le.trans (by norm_num)
  have hc₂ : 0 < c₂ := harnackLowerBound_pos hc₁ (half_pos hr_pos)
  have hU_valid : ∀ p ∈ U, p.1 ≤ N ∧ p.2 < 2 ^ p.1 := fun p hp ↦
    ⟨(mem_contourInsideCells_iff.mp hp).1, (mem_contourInsideCells_iff.mp hp).2.1⟩
  have hB_rim : ∀ p ∈ U, p.1 = N → p ∈ B := fun p hp hN ↦ mem_contourBoundaryCells_of_rim hp hN
  have hB_adj : ∀ p q : ℕ × ℕ, p.1 ≤ N → p.2 < 2 ^ p.1 → q.1 ≤ N → q.2 < 2 ^ q.1 →
      dyadicCellAdj p q → p ∈ U → q ∉ U → p ∈ B ∧ q ∈ B := by
    intro p q hp1 hp2 hq1 hq2 hadj hpU hqU
    have hpt := (mem_contourInsideCells_iff.mp hpU).2.2
    have hqf : cellInside f β q.1 q.2 ≠ true := fun ht ↦
      hqU (mem_contourInsideCells_iff.mpr ⟨hq1, hq2, ht⟩)
    have hne : cellInside f β p.1 p.2 ≠ cellInside f β q.1 q.2 := by rw [hpt]; exact hqf.symm
    have hp_up : p ∈ dyadicCellsUpTo N := mem_dyadicCellsUpTo_iff.mpr ⟨hp1, hp2⟩
    have hq_up : q ∈ dyadicCellsUpTo N := mem_dyadicCellsUpTo_iff.mpr ⟨hq1, hq2⟩
    have hadj' : dyadicCellsAdjacent p q := hadj
    exact ⟨mem_contourBoundaryCells_of_adjacent_ne hp_up hq_up hadj' hne,
      mem_contourBoundaryCells_of_adjacent_ne hq_up hp_up (dyadicCellsAdjacent_symm hadj') hne.symm⟩
  have hZ_ball : ∀ b ∈ Z_act, b ∈ ball (0 : ℂ) 1 := by
    intro b hb
    obtain ⟨a, haA, hba⟩ := Finset.mem_biUnion.mp hb
    exact (hZ_mem a haA b hba).1
  let ψ : ℂ → ℝ := fun z ↦ ∏ b ∈ Z_act, zeroDiscCutoff b r_star z
  let χ : ℂ → ℝ := fun z ↦ contourCutoff U z * ψ z
  have hψ_cd : ContDiff ℝ 2 ψ :=
    contDiff_prod fun b hb ↦ contDiff_zeroDiscCutoff (hZ_ball b hb) hr_pos hr_qtr
  have hχ_cd : ContDiff ℝ 2 χ := (contDiff_contourCutoff U).mul hψ_cd
  have hχ_range : ∀ z : ℂ, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦ by
    have h1 := contourCutoff_nonneg U z
    have h2 := contourCutoff_le_one (fun p hp ↦ (hU_valid p hp).2) z
    have h3 : 0 ≤ ψ z := Finset.prod_nonneg fun b _ ↦ zeroDiscCutoff_nonneg b r_star z
    have h4 : ψ z ≤ 1 := Finset.prod_le_one₀ (fun b _ ↦ zeroDiscCutoff_nonneg b r_star z)
      fun b _ ↦ zeroDiscCutoff_le_one b r_star z
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  have hχ_tsupp : tsupport χ ⊆ ball (0 : ℂ) 1 := by
    refine (closure_minimal ?_ (isClosed_tsupport (contourCutoff U))).trans
      (tsupport_contourCutoff_subset_ball U)
    intro z hz
    have hne : contourCutoff U z ≠ 0 := fun h0 ↦ hz (by simp [χ, h0])
    exact subset_tsupport _ hne
  let Dχ : ℂ → ℂ := fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1
  have hDχ_cd : ContDiff ℝ 1 Dχ := contDiff_cw_ofReal hχ_cd
  have hDχ_tsupp : tsupport Dχ ⊆ ball (0 : ℂ) 1 := by
    refine (closure_minimal ?_ (isClosed_tsupport χ)).trans hχ_tsupp
    intro z hz
    by_contra hnot
    apply hz
    have hev : (fun w ↦ (χ w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw
      simp [hw]
    change conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0
    rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]
    rfl
  have hDχ_eq : ∀ z : ℂ, Dχ z =
      conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1 * (ψ z : ℂ) +
        (contourCutoff U z : ℂ) *
          ∑ b ∈ Z_act, conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1 *
            ((∏ b' ∈ Z_act.erase b, zeroDiscCutoff b' r_star z : ℝ) : ℂ) := fun z ↦ by
    dsimp only [Dχ, χ]
    rw [cw_ofReal_mul (((contDiff_contourCutoff U).differentiable (by norm_num)) z)
      ((hψ_cd.differentiable (by norm_num)) z)]
    congr 2
    exact cw_ofReal_finset_prod Z_act (fun b ↦ zeroDiscCutoff b r_star) z fun b hb ↦
      ((contDiff_zeroDiscCutoff (hZ_ball b hb) hr_pos hr_qtr).differentiable (by norm_num)) z
  -- Key lower bound: `c₂ ≤ ‖g₁ z‖` on all of `support Dχ`, and hence on `tsupport Dχ`.
  have hg₁_supp : ∀ z : ℂ, Dχ z ≠ 0 →
      ∃ hz : z ∈ ball (0 : ℂ) 1, c₂ ≤ ‖g₁.1 ⟨z, hz⟩‖ ∧
        ∃ a ∈ A, pseudoHyperbolicExpr z a ≤ 9999 / 10000 := by
    intro z hDz
    have hz : z ∈ ball (0 : ℂ) 1 := hDχ_tsupp (subset_tsupport _ hDz)
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hfar : ∀ b ∈ Z_act, r_star / 2 ≤ pseudoHyperbolicExpr z b := by
      intro b hb
      by_contra hlt; push Not at hlt
      have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp (hZ_ball b hb)
      have hcont : ContinuousAt (fun w ↦ pseudoHyperbolicExpr w b) z := by
        simp_rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
        exact ((continuous_id.sub continuous_const).norm.continuousAt).div
          ((continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousAt)
          (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_lt.le hb_lt).ne'
      have hev : (fun w ↦ (χ w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz, hcont.eventually (gt_mem_nhds hlt)] with w hw1 hw2
        have h0 : zeroDiscCutoff b r_star w = 0 :=
          zeroDiscCutoff_eq_zero_of_pseudoHyperbolicExpr_le hr_pos hw1 hw2.le
        have hp0 : ψ w = 0 := Finset.prod_eq_zero hb h0
        simp [χ, hp0]
      apply hDz
      change conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0
      rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]
      rfl
    by_cases hU0 : conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1 ≠ 0
    · have hexp : ∃ p ∈ B, z ∈ tsupport (cellBump p.1 p.2) := by
        by_contra hall; push Not at hall
        exact hU0 (conjWirtingerDeriv_contourCutoff_eq_zero hU_valid hB_rim hB_adj hall)
      obtain ⟨p, hpB, hpz⟩ := hexp
      have hpv : p.2 < 2 ^ p.1 :=
        (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hpB).1).2
      let a := dyadicCellCenter p.1 p.2
      have haA : a ∈ A := Finset.mem_image.mpr ⟨p, hpB, rfl⟩
      have hph : pseudoHyperbolicExpr z a ≤ 999 / 1000 :=
        (pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump hpv hpz
          (dyadicCellCenter_mem_dyadicCellTop hpv)).2
      exact ⟨hz, hZ_col a haA z hz hph hfar, a, haA, hph.trans (by norm_num)⟩
    · push Not at hU0
      have hsum_ne : ∑ b ∈ Z_act,
          conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1 *
            ((∏ b' ∈ Z_act.erase b, zeroDiscCutoff b' r_star z : ℝ) : ℂ) ≠ 0 := by
        intro h0; apply hDz; rw [hDχ_eq z, hU0, zero_mul, zero_add, h0, mul_zero]
      obtain ⟨b₀, hb₀, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hcw_ne : conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b₀ r_star w : ℂ)) z 1 ≠ 0 :=
        fun h0 ↦ hterm_ne (by simp [h0])
      have hb₀_ph : pseudoHyperbolicExpr z b₀ ≤ r_star :=
        (tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset (hZ_ball b₀ hb₀) hr_pos hr_qtr
          (subset_tsupport _ hcw_ne)).2.2
      obtain ⟨a, haA, hb₀_map⟩ := Finset.mem_biUnion.mp hb₀
      have hba_ph : pseudoHyperbolicExpr b₀ a ≤ 9998 / 10000 := (hZ_mem a haA b₀ hb₀_map).2
      have hza_ph : pseudoHyperbolicExpr z a ≤ 9999 / 10000 := by
        have htri := pseudoHyperbolicExpr_triangle_weak hz_lt
          (mem_ball_zero_iff.mp (hZ_ball b₀ hb₀)) (mem_ball_zero_iff.mp (hA_ball a haA))
        linarith
      exact ⟨hz, hZ_ann b₀ hb₀ z hz hb₀_ph hfar, a, haA, hza_ph⟩
  have hg₁_tsupp : ∀ z ∈ tsupport Dχ, ∃ hz : z ∈ ball (0 : ℂ) 1, c₂ ≤ ‖g₁.1 ⟨z, hz⟩‖ := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hDχ_tsupp hz
    refine ⟨hz_ball, ?_⟩
    have hcl : IsClosed {w : ℂ | w ∈ closedBall (0 : ℂ) 1 ∧
        ∀ hw : w ∈ ball (0 : ℂ) 1, c₂ ≤ ‖g₁.1 ⟨w, hw⟩‖} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro w hw
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hw
      rcases hw with hout | ⟨hw_ball, hlt⟩
      · filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hout] with u hu
        simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or]
        exact Or.inl hu
      · have hcont : ContinuousAt (fun u ↦ ‖bcfZeroExtend g₁.1 u‖) w :=
          (g₁.2.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_ball)).norm
        have hlt' : ‖bcfZeroExtend g₁.1 w‖ < c₂ := by
          rwa [bcfZeroExtend_of_mem g₁.1 hw_ball]
        filter_upwards [isOpen_ball.mem_nhds hw_ball,
          hcont.eventually (gt_mem_nhds hlt')] with u hu1 hu2
        simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_le]
        exact Or.inr ⟨hu1, by rwa [bcfZeroExtend_of_mem g₁.1 hu1] at hu2⟩
    have hsub : Function.support Dχ ⊆ {w : ℂ | w ∈ closedBall (0 : ℂ) 1 ∧
        ∀ hw : w ∈ ball (0 : ℂ) 1, c₂ ≤ ‖g₁.1 ⟨w, hw⟩‖} := fun w hw ↦ by
      obtain ⟨hw_b, hge, _⟩ := hg₁_supp w hw
      exact ⟨ball_subset_closedBall hw_b, fun _ ↦ hge⟩
    exact (closure_minimal hsub hcl hz).2 hz_ball
  -- Define normalized `G := Dχ / g₁` on `ball 0 1`, extended by `0` outside.
  let G : ℂ → ℂ := fun z ↦
    if hz : z ∈ ball (0 : ℂ) 1 then
      if g₁.1 ⟨z, hz⟩ = 0 then 0 else Dχ z / g₁.1 ⟨z, hz⟩
    else 0
  have hG_eq_zero_of_notMem : ∀ z, z ∉ tsupport Dχ → G z = 0 := fun z hnot ↦ by
    have h0 : Dχ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
    dsimp only [G]; split_ifs <;> simp [h0]
  have hG_tsupp_sub : tsupport G ⊆ tsupport Dχ :=
    closure_minimal (fun z hz ↦ by by_contra hnot; exact hz (hG_eq_zero_of_notMem z hnot))
      (isClosed_tsupport Dχ)
  have hG_ball : tsupport G ⊆ ball (0 : ℂ) 1 := hG_tsupp_sub.trans hDχ_tsupp
  have hG_supp : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
      ((subset_tsupport G).trans (hG_ball.trans ball_subset_closedBall))
  have hG_mul : ∀ z (hz : z ∈ ball (0 : ℂ) 1), g₁.1 ⟨z, hz⟩ * G z = Dχ z := fun z hz ↦ by
    by_cases h0 : Dχ z = 0
    · dsimp only [G]; rw [dite_eq_left_of_eq_true (eq_true hz)]; split_ifs <;> simp [h0]
    · obtain ⟨_, hge, _⟩ := hg₁_supp z h0
      have hne : g₁.1 ⟨z, hz⟩ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hge; linarith
      dsimp only [G]
      rw [dite_eq_left_of_eq_true (eq_true hz), ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        mul_div_cancel₀ _ hne]
  have hG_cd : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hmem : z ∈ tsupport Dχ
    · obtain ⟨hz, hge⟩ := hg₁_tsupp z hmem
      have hne : bcfZeroExtend g₁.1 z ≠ 0 := by
        rw [bcfZeroExtend_of_mem g₁.1 hz]
        intro h; rw [h, norm_zero] at hge; linarith
      have hg₁_cd : ContDiffAt ℝ 1 (bcfZeroExtend g₁.1) z :=
        ((g₁.2.analyticOnNhd isOpen_ball z hz).contDiffAt.of_le le_top).restrict_scalars ℝ
      have hg₁_inv_cd : ContDiffAt ℝ 1 (fun w ↦ (bcfZeroExtend g₁.1 w)⁻¹) z :=
        (((g₁.2.analyticOnNhd isOpen_ball z hz).contDiffAt.inv hne).of_le le_top).restrict_scalars ℝ
      have hdiv_cd : ContDiffAt ℝ 1 (fun w ↦ Dχ w * (bcfZeroExtend g₁.1 w)⁻¹) z :=
        hDχ_cd.contDiffAt.mul hg₁_inv_cd
      refine hdiv_cd.congr_of_eventuallyEq ?_
      have hne_ev : ∀ᶠ w in 𝓝 z, bcfZeroExtend g₁.1 w ≠ 0 :=
        hg₁_cd.continuousAt.eventually_ne hne
      filter_upwards [isOpen_ball.mem_nhds hz, hne_ev] with w hw hwn
      have hwn' : g₁.1 ⟨w, hw⟩ ≠ 0 := by rwa [bcfZeroExtend_of_mem g₁.1 hw] at hwn
      dsimp only [G]
      rw [dite_eq_left_of_eq_true (eq_true hw), ite_eq_right_iff.mpr fun h ↦ (hwn' h).elim,
        bcfZeroExtend_of_mem g₁.1 hw, div_eq_mul_inv]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport Dχ).isOpen_compl.mem_nhds hmem] with w hw
      exact hG_eq_zero_of_notMem w hw
  -- Local weight bound: `(1 - ‖z‖) * ‖G z‖ ≤ suarezDbarLocal c₁`.
  have hG_loc : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖) * ‖G z‖ ≤ suarezDbarLocal c₁ := by
    intro z hz
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    by_cases h0 : Dχ z = 0
    · have hGz0 : G z = 0 := by
        dsimp only [G]; rw [dite_eq_left_of_eq_true (eq_true hz)]; split_ifs <;> simp [h0]
      rw [hGz0, norm_zero, mul_zero]
      exact (suarezDbarLocal_pos hc₁).le
    · obtain ⟨_, hge, a, haA, hza⟩ := hg₁_supp z h0
      have hne : g₁.1 ⟨z, hz⟩ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hge; linarith
      have hGz_norm : ‖G z‖ = ‖Dχ z‖ / ‖g₁.1 ⟨z, hz⟩‖ := by
        dsimp only [G]
        rw [dite_eq_left_of_eq_true (eq_true hz), ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
          norm_div]
      have hψ_le1 : ‖(ψ z : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun b _ ↦
          zeroDiscCutoff_nonneg b r_star z)]
        exact Finset.prod_le_one₀ (fun b _ ↦ zeroDiscCutoff_nonneg b r_star z)
          fun b _ ↦ zeroDiscCutoff_le_one b r_star z
      have hU_le1 : ‖(contourCutoff U z : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (contourCutoff_nonneg U z)]
        exact contourCutoff_le_one (fun p hp ↦ (hU_valid p hp).2) z
      let Z_near := Z_act.filter fun b ↦ pseudoHyperbolicExpr z b ≤ r_star
      have hZ_near_card : Z_near.card ≤ K := hZ_mult a haA z hz hza
      have hsum_bd : ‖∑ b ∈ Z_act,
          conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1 *
            ((∏ b' ∈ Z_act.erase b, zeroDiscCutoff b' r_star z : ℝ) : ℂ)‖ ≤
          ∑ b ∈ Z_near, ‖conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1‖ := by
        have heq_sub : ∑ b ∈ Z_act,
            conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1 *
              ((∏ b' ∈ Z_act.erase b, zeroDiscCutoff b' r_star z : ℝ) : ℂ) =
            ∑ b ∈ Z_near,
              conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1 *
                ((∏ b' ∈ Z_act.erase b, zeroDiscCutoff b' r_star z : ℝ) : ℂ) := by
          rw [Finset.sum_subset (Finset.filter_subset _ _)]
          intro b hb hbnot
          have hnot_ph : ¬pseudoHyperbolicExpr z b ≤ r_star := fun hph ↦
            hbnot (Finset.mem_filter.mpr ⟨hb, hph⟩)
          have hcw0 : conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1 = 0 := by
            by_contra hne0
            exact hnot_ph (tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset
              (hZ_ball b hb) hr_pos hr_qtr (subset_tsupport _ hne0)).2.2
          simp [hcw0]
        rw [heq_sub]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun b' _ ↦
          zeroDiscCutoff_nonneg b' r_star z)]
        have hp1 : ∏ b' ∈ Z_act.erase b, zeroDiscCutoff b' r_star z ≤ 1 :=
          Finset.prod_le_one₀ (fun b' _ ↦ zeroDiscCutoff_nonneg b' r_star z)
            fun b' _ ↦ zeroDiscCutoff_le_one b' r_star z
        exact mul_le_of_le_one_right (norm_nonneg _) hp1
      have hDχ_loc : (1 - ‖z‖) * ‖Dχ z‖ ≤
          12 * cellBumpGradConst + (K : ℝ) * (zeroDiscGradConst / r_star) := by
        have htri : ‖Dχ z‖ ≤ ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ +
            ∑ b ∈ Z_near,
              ‖conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1‖ := by
          rw [hDχ_eq z]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hψ_le1
          · rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) hU_le1).trans hsum_bd
        have h1 := mul_le_mul_of_nonneg_left htri h1z.le
        rw [mul_add, Finset.mul_sum] at h1
        have h2 := one_sub_norm_mul_cw_contourCutoff_le (fun p hp ↦ (hU_valid p hp).2) hz
        have h3 : ∑ b ∈ Z_near,
            (1 - ‖z‖) * ‖conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1‖ ≤
            (K : ℝ) * (zeroDiscGradConst / r_star) := by
          calc ∑ b ∈ Z_near,
                (1 - ‖z‖) * ‖conjWirtingerDeriv (fun w ↦ (zeroDiscCutoff b r_star w : ℂ)) z 1‖
              ≤ ∑ _b ∈ Z_near, zeroDiscGradConst / r_star :=
                Finset.sum_le_sum fun b hb ↦
                  one_sub_norm_mul_norm_conjWirtingerDeriv_zeroDiscCutoff_le
                    (hZ_ball b (Finset.mem_filter.mp hb).1) hr_pos hr_qtr hz
            _ = (Z_near.card : ℝ) * (zeroDiscGradConst / r_star) := by simp
            _ ≤ (K : ℝ) * (zeroDiscGradConst / r_star) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hZ_near_card)
                  (div_nonneg zeroDiscGradConst_pos.le hr_pos.le)
        linarith
      rw [hGz_norm, suarezDbarLocal_def]
      calc (1 - ‖z‖) * (‖Dχ z‖ / ‖g₁.1 ⟨z, hz⟩‖)
          = ((1 - ‖z‖) * ‖Dχ z‖) / ‖g₁.1 ⟨z, hz⟩‖ := by ring
        _ ≤ ((1 - ‖z‖) * ‖Dχ z‖) / c₂ :=
            div_le_div_of_nonneg_left (mul_nonneg h1z.le (norm_nonneg _)) hc₂ hge
        _ ≤ (12 * cellBumpGradConst + (K : ℝ) * (zeroDiscGradConst / r_star)) / c₂ :=
            div_le_div_of_nonneg_right hDχ_loc hc₂.le
  -- Boundary-ball Carleson bound: `∫ z in ball 0 1 ∩ ball ζ r, ‖G z‖ ≤ suarezDbarCarleson c₁ * r`.
  have hG_carl : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r →
      ∫ z in ball (0 : ℂ) 1 ∩ ball ζ r, ‖G z‖ ≤ suarezDbarCarleson c₁ * r := by
    intro ζ hζ r hr
    let S_ball := ball (0 : ℂ) 1 ∩ ball ζ r
    have hS_meas : MeasurableSet S_ball :=
      isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
    let R_hit : ℝ := 3 * (10 : ℝ) ^ 8 * r
    have hR_hit_pos : 0 < R_hit := by positivity
    let B_hit := B.filter fun p ↦ dyadicCellCenter p.1 p.2 ∈ ball ζ R_hit
    -- Pointwise majorant of `‖Dχ z‖` on `S_ball` by sums over `B_hit`.
    let F_cell : (ℕ × ℕ) → ℂ → ℝ := fun p z ↦
      (tsupport (cellBump p.1 p.2)).indicator
        (fun w ↦ ‖conjWirtingerDeriv (fun u ↦ (contourCutoff U u : ℂ)) w 1‖) z
    let F_zero : ℂ → ℂ → ℝ := fun b z ↦
      ‖conjWirtingerDeriv (fun u ↦ (zeroDiscCutoff b r_star u : ℂ)) z 1‖
    have hpt_G : ∀ z ∈ S_ball, ‖G z‖ ≤ (1 / c₂) *
        ((∑ p ∈ B_hit, F_cell p z) +
          ∑ p ∈ B_hit, ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), F_zero b z) := by
      intro z hzS
      have hz_ball : z ∈ ball (0 : ℂ) 1 := hzS.1
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
      have h1z_lt_r : 1 - ‖z‖ < r := by
        have h1 := norm_sub_norm_le ζ z
        rw [hζ, norm_sub_rev] at h1
        have h2 : ‖z - ζ‖ < r := by simpa [mem_ball, dist_eq_norm] using hzS.2
        linarith
      by_cases h0 : Dχ z = 0
      · have hGz0 : G z = 0 := by
          dsimp only [G]; rw [dite_eq_left_of_eq_true (eq_true hz_ball)]; split_ifs <;> simp [h0]
        rw [hGz0, norm_zero]
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
        · exact Finset.sum_nonneg fun p _ ↦
            Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
        · exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _
      · obtain ⟨_, hge, _⟩ := hg₁_supp z h0
        have hne : g₁.1 ⟨z, hz_ball⟩ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hge; linarith
        have hGz_le : ‖G z‖ ≤ (1 / c₂) * ‖Dχ z‖ := by
          dsimp only [G]
          rw [dite_eq_left_of_eq_true (eq_true hz_ball),
            ite_eq_right_iff.mpr fun h ↦ (hne h).elim, norm_div, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hc₂ hge
        have hψ_le1 : ‖(ψ z : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun b _ ↦
            zeroDiscCutoff_nonneg b r_star z)]
          exact Finset.prod_le_one₀ (fun b _ ↦ zeroDiscCutoff_nonneg b r_star z)
            fun b _ ↦ zeroDiscCutoff_le_one b r_star z
        have hU_le1 : ‖(contourCutoff U z : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (contourCutoff_nonneg U z)]
          exact contourCutoff_le_one (fun p hp ↦ (hU_valid p hp).2) z
        have hDχ_le : ‖Dχ z‖ ≤
            ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ +
            ∑ b ∈ Z_act, F_zero b z := by
          rw [hDχ_eq z]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hψ_le1
          · rw [norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) hU_le1).trans
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun b' _ ↦
              zeroDiscCutoff_nonneg b' r_star z)]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (Finset.prod_le_one₀ (fun b' _ ↦ zeroDiscCutoff_nonneg b' r_star z)
                fun b' _ ↦ zeroDiscCutoff_le_one b' r_star z)
        have hterm1 : ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖ ≤
            ∑ p ∈ B_hit, F_cell p z := by
          by_cases hU0 : conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1 = 0
          · rw [hU0, norm_zero]
            exact Finset.sum_nonneg fun p _ ↦
              Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
          · have hexp : ∃ p ∈ B, z ∈ tsupport (cellBump p.1 p.2) := by
              by_contra hall; push Not at hall
              exact hU0 (conjWirtingerDeriv_contourCutoff_eq_zero hU_valid hB_rim hB_adj hall)
            obtain ⟨p, hpB, hpz⟩ := hexp
            have hpv : p.2 < 2 ^ p.1 :=
              (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hpB).1).2
            let wp := dyadicCellCenter p.1 p.2
            have hph : pseudoHyperbolicExpr z wp ≤ 999 / 1000 :=
              (pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump hpv hpz
                (dyadicCellCenter_mem_dyadicCellTop hpv)).2
            have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le hz_lt
              (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2))
              (by norm_num) (by norm_num) hph
            have hwp_hit : wp ∈ ball ζ R_hit := by
              rw [mem_ball, dist_eq_norm]
              have hzζ : ‖z - ζ‖ < r := by simpa [mem_ball, dist_eq_norm] using hzS.2
              have htri : ‖wp - ζ‖ ≤ ‖z - wp‖ + ‖z - ζ‖ := by
                have := norm_sub_le (wp - z) (ζ - z)
                rw [show (wp - z) - (ζ - z) = wp - ζ by ring, norm_sub_rev wp z,
                  norm_sub_rev ζ z] at this
                exact this
              have hconst : (2 : ℝ) / (1 - 999 / 1000) ^ 2 = 2 * (10 : ℝ) ^ 6 := by norm_num
              rw [hconst] at hbd
              dsimp only [R_hit]
              linarith [hbd.2.2.2]
            have hp_hit : p ∈ B_hit := Finset.mem_filter.mpr ⟨hpB, hwp_hit⟩
            calc ‖conjWirtingerDeriv (fun w ↦ (contourCutoff U w : ℂ)) z 1‖
                = F_cell p z := by simp [F_cell, Set.indicator_of_mem hpz]
              _ ≤ ∑ q ∈ B_hit, F_cell q z :=
                  Finset.single_le_sum (f := fun q ↦ F_cell q z)
                    (fun q _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) z) hp_hit
        have hterm2 : ∑ b ∈ Z_act, F_zero b z ≤
            ∑ p ∈ B_hit, ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), F_zero b z := by
          let Z_hit := B_hit.biUnion fun p ↦ Z_map (dyadicCellCenter p.1 p.2)
          have hsub_nz : ∀ b ∈ Z_act, b ∉ Z_hit → F_zero b z = 0 := by
            intro b hb hbnot
            by_contra hne0
            have hcw_ne :
                conjWirtingerDeriv (fun u ↦ (zeroDiscCutoff b r_star u : ℂ)) z 1 ≠ 0 :=
              fun h0 ↦ hne0 (by simp [F_zero, h0])
            have hb_ph : pseudoHyperbolicExpr z b ≤ r_star :=
              (tsupport_conjWirtingerDeriv_zeroDiscCutoff_subset (hZ_ball b hb) hr_pos hr_qtr
                (subset_tsupport _ hcw_ne)).2.2
            obtain ⟨a, haA, hba⟩ := Finset.mem_biUnion.mp hb
            obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp haA
            have hpa_ph : pseudoHyperbolicExpr b (dyadicCellCenter p.1 p.2) ≤ 9998 / 10000 :=
              (hZ_mem _ (Finset.mem_image.mpr ⟨p, hpB, rfl⟩) b hba).2
            have hzp : pseudoHyperbolicExpr z (dyadicCellCenter p.1 p.2) ≤ 9999 / 10000 := by
              have htri := pseudoHyperbolicExpr_triangle_weak hz_lt
                (mem_ball_zero_iff.mp (hZ_ball b hb))
                (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2))
              linarith
            have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le hz_lt
              (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2))
              (by norm_num) (by norm_num) hzp
            have hwp_hit : dyadicCellCenter p.1 p.2 ∈ ball ζ R_hit := by
              rw [mem_ball, dist_eq_norm]
              have hzζ : ‖z - ζ‖ < r := by simpa [mem_ball, dist_eq_norm] using hzS.2
              have htri : ‖dyadicCellCenter p.1 p.2 - ζ‖ ≤
                  ‖z - dyadicCellCenter p.1 p.2‖ + ‖z - ζ‖ := by
                have := norm_sub_le (dyadicCellCenter p.1 p.2 - z) (ζ - z)
                rw [show (dyadicCellCenter p.1 p.2 - z) - (ζ - z) =
                    dyadicCellCenter p.1 p.2 - ζ by ring,
                  norm_sub_rev (dyadicCellCenter p.1 p.2) z, norm_sub_rev ζ z] at this
                exact this
              have hconst : (2 : ℝ) / (1 - 9999 / 10000) ^ 2 = 2 * (10 : ℝ) ^ 8 := by norm_num
              rw [hconst] at hbd
              dsimp only [R_hit]
              linarith [hbd.2.2.2]
            exact hbnot (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, hwp_hit⟩, hba⟩)
          have h1 : ∑ b ∈ Z_act, F_zero b z = ∑ b ∈ Z_act ∩ Z_hit, F_zero b z := by
            rw [Finset.sum_subset Finset.inter_subset_left]
            intro b hb hnot
            exact hsub_nz b hb fun hhit ↦ hnot (Finset.mem_inter.mpr ⟨hb, hhit⟩)
          have h2 : ∑ b ∈ Z_act ∩ Z_hit, F_zero b z ≤ ∑ b ∈ Z_hit, F_zero b z :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ norm_nonneg _
          have h3 : ∑ b ∈ Z_hit, F_zero b z ≤
              ∑ p ∈ B_hit, ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), F_zero b z :=
            finset_sum_biUnion_le B_hit (fun p ↦ Z_map (dyadicCellCenter p.1 p.2))
              (fun b ↦ F_zero b z) fun _ ↦ norm_nonneg _
          linarith
        exact hGz_le.trans (mul_le_mul_of_nonneg_left (hDχ_le.trans (add_le_add hterm1 hterm2))
          (by positivity))
    -- Integrate both sides over `S_ball`.
    have hG_int : IntegrableOn (fun z ↦ ‖G z‖) S_ball volume :=
      (hG_cd.continuous.norm.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) 1)).mono_set
        (Set.inter_subset_left.trans ball_subset_closedBall)
    have hFc_int : ∀ p ∈ B_hit, IntegrableOn (F_cell p) S_ball volume := fun p _ ↦ by
      have hcont := (contDiff_cw_ofReal (contDiff_contourCutoff U)).continuous.norm
      exact ((hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) 1)).mono_set
        (Set.inter_subset_left.trans ball_subset_closedBall)).indicator
        (isClosed_tsupport _).measurableSet
    have hFz_int : ∀ b ∈ Z_act, IntegrableOn (F_zero b) S_ball volume := fun b hb ↦ by
      have hcont := (contDiff_cw_ofReal
        (contDiff_zeroDiscCutoff (hZ_ball b hb) hr_pos hr_qtr)).continuous.norm
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) 1)).mono_set
        (Set.inter_subset_left.trans ball_subset_closedBall)
    have hFz_int_p : ∀ p ∈ B_hit, ∀ b ∈ Z_map (dyadicCellCenter p.1 p.2),
        IntegrableOn (F_zero b) S_ball volume := fun p hp b hb ↦
      hFz_int b (Finset.mem_biUnion.mpr ⟨dyadicCellCenter p.1 p.2,
        Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩, hb⟩)
    have hmaj_int : IntegrableOn (fun z ↦ (1 / c₂) *
        ((∑ p ∈ B_hit, F_cell p z) +
          ∑ p ∈ B_hit, ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), F_zero b z)) S_ball volume :=
      ((integrableOn_finset_sum_aux B_hit hFc_int).add
        (integrableOn_finset_sum_aux B_hit fun p hp ↦
          integrableOn_finset_sum_aux _ (hFz_int_p p hp))).const_mul _
    have hint_le := setIntegral_mono_on hG_int hmaj_int hS_meas hpt_G
    rw [integral_const_mul, integral_add (integrableOn_finset_sum_aux B_hit hFc_int)
      (integrableOn_finset_sum_aux B_hit fun p hp ↦
        integrableOn_finset_sum_aux _ (hFz_int_p p hp)),
      setIntegral_finset_sum_aux B_hit hFc_int,
      setIntegral_finset_sum_aux B_hit fun p hp ↦
        integrableOn_finset_sum_aux _ (hFz_int_p p hp)] at hint_le
    have hsum_cell : ∑ p ∈ B_hit, ∫ z in S_ball, F_cell p z ≤
        (10 : ℝ) ^ 18 * π * cellBumpGradConst * ∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpv : p.2 < 2 ^ p.1 :=
        (mem_dyadicCellsUpTo_iff.mp
          (mem_contourBoundaryCells_iff.mp (Finset.mem_filter.mp hp).1).1).2
      have h1 : ∫ z in S_ball, F_cell p z ≤
          ∫ z in tsupport (cellBump p.1 p.2),
            ‖conjWirtingerDeriv (fun u ↦ (contourCutoff U u : ℂ)) z 1‖ := by
        dsimp only [F_cell]
        rw [setIntegral_indicator (isClosed_tsupport _).measurableSet]
        have hcont := (contDiff_cw_ofReal (contDiff_contourCutoff U)).continuous.norm
        refine setIntegral_mono_set
          ((hcont.continuousOn.integrableOn_compact
            (isCompact_closedBall (0 : ℂ) 1)).mono_set
            ((tsupport_cellBump_subset_ball p.1 p.2).trans ball_subset_closedBall))
          (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall Set.inter_subset_right)
      exact h1.trans (integral_cw_contourCutoff_on_tsupport_cellBump_le
        (fun q hq ↦ (hU_valid q hq).2) hpv)
    have hsum_zero : ∑ p ∈ B_hit,
        ∫ z in S_ball, ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), F_zero b z ≤
        (10 : ℝ) ^ 8 * (K : ℝ) * zeroDiscGradConst * ∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
      have haA : dyadicCellCenter p.1 p.2 ∈ A := Finset.mem_image.mpr ⟨p, hpB, rfl⟩
      rw [setIntegral_finset_sum_aux _ (hFz_int_p p hp)]
      have hterm : ∀ b ∈ Z_map (dyadicCellCenter p.1 p.2),
          ∫ z in S_ball, F_zero b z ≤
            (10 : ℝ) ^ 8 * zeroDiscGradConst * (1 / 2 : ℝ) ^ p.1 := by
        intro b hb
        have hbm := hZ_mem _ haA b hb
        have hcont := (contDiff_cw_ofReal
          (contDiff_zeroDiscCutoff hbm.1 hr_pos hr_qtr)).continuous.norm
        have h1 : ∫ z in S_ball, F_zero b z ≤ ∫ z in ball (0 : ℂ) 1, F_zero b z :=
          setIntegral_mono_set
            ((hcont.continuousOn.integrableOn_compact
              (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall)
            (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Eventually.of_forall Set.inter_subset_left)
        have h2 := integral_norm_conjWirtingerDeriv_zeroDiscCutoff_le hbm.1 hr_pos hr_qtr
        have hbm' : pseudoHyperbolicExpr (dyadicCellCenter p.1 p.2) b ≤ 9998 / 10000 := by
          rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hbm.2
        have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le
          (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2))
          (mem_ball_zero_iff.mp hbm.1) (by norm_num) (by norm_num) hbm'
        have h1b_le : 1 - ‖b‖ ≤ (10 : ℝ) ^ 8 * (1 / 2 : ℝ) ^ p.1 := by
          have hconst : (2 : ℝ) / (1 - 9998 / 10000) ^ 2 ≤ (10 : ℝ) ^ 8 := by norm_num
          have h1p := one_sub_norm_dyadicCellCenter_le p.1 p.2
          have hnn : 0 ≤ 1 - ‖dyadicCellCenter p.1 p.2‖ :=
            sub_nonneg.mpr (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2)).le
          exact hbd.2.1.trans ((mul_le_mul_of_nonneg_right hconst hnn).trans
            (mul_le_mul_of_nonneg_left h1p (by positivity)))
        have h3 : zeroDiscGradConst * (1 - ‖b‖) ≤
            (10 : ℝ) ^ 8 * zeroDiscGradConst * (1 / 2 : ℝ) ^ p.1 := by
          have := mul_le_mul_of_nonneg_left h1b_le zeroDiscGradConst_pos.le
          linarith
        exact h1.trans (h2.trans h3)
      calc ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), ∫ z in S_ball, F_zero b z
          ≤ ∑ _b ∈ Z_map (dyadicCellCenter p.1 p.2),
              (10 : ℝ) ^ 8 * zeroDiscGradConst * (1 / 2 : ℝ) ^ p.1 :=
            Finset.sum_le_sum hterm
        _ = ((Z_map (dyadicCellCenter p.1 p.2)).card : ℝ) *
              ((10 : ℝ) ^ 8 * zeroDiscGradConst * (1 / 2 : ℝ) ^ p.1) := by simp
        _ ≤ (K : ℝ) * ((10 : ℝ) ^ 8 * zeroDiscGradConst * (1 / 2 : ℝ) ^ p.1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hZ_card _ haA)
              (by have := zeroDiscGradConst_pos; positivity)
        _ = (10 : ℝ) ^ 8 * (K : ℝ) * zeroDiscGradConst * (1 / 2 : ℝ) ^ p.1 := by ring
    have hB_sum : ∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1 ≤
        72 * (10 : ℝ) ^ 8 * suarezCarlesonConst * r := by
      have h1 : ∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1 ≤ 24 * suarezCarlesonConst * R_hit :=
        sum_contourBoundaryCells_hit_ball_le hf1 hβ0 hβ1 N hζ hR_hit_pos
          (Finset.filter_subset _ _) fun p hp ↦ (Finset.mem_filter.mp hp).2
      dsimp only [R_hit] at h1
      linarith
    have hcomb : (∑ p ∈ B_hit, ∫ z in S_ball, F_cell p z) +
        ∑ p ∈ B_hit, ∫ z in S_ball, ∑ b ∈ Z_map (dyadicCellCenter p.1 p.2), F_zero b z ≤
        (10 : ℝ) ^ 18 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
          (72 * (10 : ℝ) ^ 8 * suarezCarlesonConst * r) := by
      have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      have hK_nn : 0 ≤ (K : ℝ) * zeroDiscGradConst := by
        have := zeroDiscGradConst_pos; positivity
      have hsum_nn : 0 ≤ ∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hcoeff : (10 : ℝ) ^ 8 * (K : ℝ) * zeroDiscGradConst ≤
          (10 : ℝ) ^ 18 * π * ((K : ℝ) * zeroDiscGradConst) := by
        have hnum : (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 18 * π := by nlinarith [Real.pi_gt_three]
        nlinarith
      have hstep1 : (10 : ℝ) ^ 18 * π * cellBumpGradConst * (∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1) +
          (10 : ℝ) ^ 8 * (K : ℝ) * zeroDiscGradConst * (∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1) ≤
          (10 : ℝ) ^ 18 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
            (∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1) := by
        nlinarith
      have hstep2 : (10 : ℝ) ^ 18 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
            (∑ p ∈ B_hit, (1 / 2 : ℝ) ^ p.1) ≤
          (10 : ℝ) ^ 18 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
            (72 * (10 : ℝ) ^ 8 * suarezCarlesonConst * r) := by
        refine mul_le_mul_of_nonneg_left hB_sum ?_
        have := cellBumpGradConst_pos; positivity
      linarith
    have hnum_le : (10 : ℝ) ^ 18 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
        (72 * (10 : ℝ) ^ 8 * suarezCarlesonConst * r) ≤
        ((10 : ℝ) ^ 28 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
          suarezCarlesonConst) * r := by
      have hfac : 0 ≤ π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
          suarezCarlesonConst * r := by
        have := cellBumpGradConst_pos; have := zeroDiscGradConst_pos
        have := contourCarlesonConst_pos; positivity
      have heq1 : (10 : ℝ) ^ 18 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
          (72 * (10 : ℝ) ^ 8 * suarezCarlesonConst * r) =
          (72 * (10 : ℝ) ^ 26) * (π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
            suarezCarlesonConst * r) := by ring
      have heq2 : ((10 : ℝ) ^ 28 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
            suarezCarlesonConst) * r =
          ((10 : ℝ) ^ 28) * (π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
            suarezCarlesonConst * r) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hfac
    have hfin := hint_le.trans (mul_le_mul_of_nonneg_left (hcomb.trans hnum_le) (by positivity))
    rw [suarezDbarCarleson_def]
    refine hfin.trans_eq ?_
    change (1 / c₂) * (((10 : ℝ) ^ 28 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
      suarezCarlesonConst) * r) =
      ((10 : ℝ) ^ 28 * π * (cellBumpGradConst + (K : ℝ) * zeroDiscGradConst) *
        suarezCarlesonConst) / c₂ * r
    ring
  obtain ⟨v, hv_cd, hv_dbar, hv_bd⟩ := exists_dbar_bounded_of_carleson
    (suarezDbarCarleson_pos hc₁).le (suarezDbarLocal_pos hc₁).le
    hG_cd hG_supp hG_ball hG_carl hG_loc
  exact ⟨g₁, Z_map, v, hg₁_dist, hg₁_norm, hg₁_lo, hZ_mem, hχ_cd, hχ_range, hv_cd,
    fun z hz ↦ by rw [hv_dbar z hz, hG_mul z hz], hv_bd⟩

end Complex
