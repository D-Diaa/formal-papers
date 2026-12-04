/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.SamplingWidth
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Concrete Bounded (`Fin 2`) and Unbounded (`ℕ`) RKHS Width Examples

This module provides concrete non-vacuity and separation examples for
`PaperLib.Analysis.Approximation.SamplingWidth` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-point identity-kernel RKHS (`PaperLib.RKHS.FinTwoIdSpace`)**: a bounded scalar RKHS
   on `Fin 2` whose $\ell_\infty$ evaluation embedding satisfies
   `a_0 = c_0 = g_0^{\mathrm{lin}} = 1`, `a_1 = c_1 = 1 / \sqrt{2}` vs.
   `g_1^{\mathrm{lin}} = 1` (strictly separating linear sampling $1$-width from Gelfand and
   approximation $1$-widths), and `a_2 = c_2 = g_2^{\mathrm{lin}} = 0`.
2. **Unbounded outer-product kernel (`PaperLib.RKHS.not_isBoundedKernel_natOuterSpace`)**: the
   outer-product kernel $K(m, n) = (m + 1)(n + 1)$ on $\mathbb{N}$ violates
   `PaperLib.RKHS.IsBoundedKernel`.

## Main definitions

* `PaperLib.RKHS.FinTwoIdSpace`: canonical Kolmogorov RKHS associated with the $2 \times 2$
  identity kernel on `Fin 2`.

## Main results

* `PaperLib.RKHS.isBoundedKernel_finTwoIdSpace`, `PaperLib.RKHS.norm_toLpInftyCLM_finTwoIdSpace`:
  boundedness and unit operator norm of the $\ell_\infty$ embedding for `FinTwoIdSpace`.
* `PaperLib.RKHS.approxWidth_finTwoIdSpace_zero`, `PaperLib.RKHS.gelfandWidth_finTwoIdSpace_zero`,
  `PaperLib.RKHS.linearSamplingWidth_finTwoIdSpace_zero`: exact $0$-widths equal to `1`.
* `PaperLib.RKHS.approxWidth_finTwoIdSpace_one`, `PaperLib.RKHS.gelfandWidth_finTwoIdSpace_one`,
  `PaperLib.RKHS.linearSamplingWidth_finTwoIdSpace_one`: strict separation $c_1 = a_1 = 1/\sqrt{2}
  < 1 = g_1^{\mathrm{lin}}$.
* `PaperLib.RKHS.approxWidth_finTwoIdSpace_two`, `PaperLib.RKHS.gelfandWidth_finTwoIdSpace_two`,
  `PaperLib.RKHS.linearSamplingWidth_finTwoIdSpace_two`: vanishing of all $2$-widths.
* `PaperLib.RKHS.not_isBoundedKernel_natOuterSpace`: unbounded kernel counterexample on `ℕ`.

## References

* A. Pinkus, *$n$-Widths in Approximation Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete
  (3), Vol. 7, Springer-Verlag, Berlin, 1985, `doi:10.1007/978-3-642-69894-1`.
* D. Krieg and M. Ullrich, *Function values are enough for $L_2$-approximation*, Foundations of
  Computational Mathematics **21** (2021), 1141–1151, `doi:10.1007/s10208-020-09481-w`.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace PaperLib.RKHS

section Examples

/-- Canonical Kolmogorov RKHS associated with the $2 \times 2$ identity kernel on `Fin 2`. -/
noncomputable abbrev FinTwoIdSpace :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 2)
    (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (by change Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ); exact Matrix.PosSemidef.one)

private lemma finTwoId_kernel_diag (x : Fin 2) :
    _root_.RKHS.kernel FinTwoIdSpace x x 1 = 1 := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (by change Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ); exact Matrix.PosSemidef.one)⟩
  rw [_root_.RKHS.OfKernel.kernel_ofKernel]
  simp [Matrix.one_apply]

private lemma finTwoId_inner_kerFun (x y : Fin 2) :
    ⟪_root_.RKHS.kerFun FinTwoIdSpace x 1, _root_.RKHS.kerFun FinTwoIdSpace y 1⟫_ℝ =
      if x = y then (1 : ℝ) else 0 := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i j : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (by change Matrix.PosSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ); exact Matrix.PosSemidef.one)⟩
  rw [← _root_.RKHS.kernel_inner FinTwoIdSpace y x 1 1, _root_.RKHS.OfKernel.kernel_ofKernel]
  simp [Matrix.one_apply, eq_comm]

private lemma finTwoId_norm_kerFun (x : Fin 2) :
    ‖_root_.RKHS.kerFun FinTwoIdSpace x 1‖ = 1 := by
  rw [norm_kerFun_one_eq_sqrt_re, finTwoId_kernel_diag x]; simp

/-- The identity-kernel RKHS `PaperLib.RKHS.FinTwoIdSpace` on `Fin 2` has a bounded kernel. -/
theorem isBoundedKernel_finTwoIdSpace : IsBoundedKernel ℝ FinTwoIdSpace :=
  isBoundedKernel_iff_exists_norm_le.mpr ⟨1, fun x ↦ (finTwoId_norm_kerFun x).le⟩

/-- `‖PaperLib.RKHS.toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace‖ = 1`. -/
theorem norm_toLpInftyCLM_finTwoIdSpace :
    ‖toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace‖ = 1 := by
  rw [norm_toLpInftyCLM_eq]
  refine le_antisymm
    (Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact (finTwoId_norm_kerFun x).le) zero_le_one)
    ((finTwoId_norm_kerFun 0).symm.le.trans (le_csSup isBoundedKernel_finTwoIdSpace ⟨0, rfl⟩))

/-- At `n = 0`, the approximation width of `FinTwoIdSpace` equals `1`. -/
theorem approxWidth_finTwoIdSpace_zero :
    PaperLib.Metric.approxWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 0 = 1 := by
  rw [PaperLib.Metric.approxWidth_zero, norm_toLpInftyCLM_finTwoIdSpace]

/-- At `n = 0`, the Gelfand width of `FinTwoIdSpace` equals `1`. -/
theorem gelfandWidth_finTwoIdSpace_zero :
    PaperLib.Metric.gelfandWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 0 = 1 := by
  rw [PaperLib.Metric.gelfandWidth_zero, norm_toLpInftyCLM_finTwoIdSpace]

/-- At `m = 0`, the linear sampling width of `FinTwoIdSpace` equals `1`. -/
theorem linearSamplingWidth_finTwoIdSpace_zero :
    PaperLib.Metric.linearSamplingWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 0 = 1 := by
  rw [PaperLib.Metric.linearSamplingWidth_zero, norm_toLpInftyCLM_finTwoIdSpace]

private lemma bessel_two_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e k₀ k₁ : E) (he : ‖e‖ = 1) (hk0 : ‖k₀‖ = 1) (hk1 : ‖k₁‖ = 1) (horth : ⟪k₀, k₁⟫_ℝ = 0) :
    ⟪e, k₀⟫_ℝ ^ 2 + ⟪e, k₁⟫_ℝ ^ 2 ≤ 1 := by
  have horth' : ⟪k₁, k₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hnonneg : 0 ≤ ‖e - (⟪k₀, e⟫_ℝ • k₀ + ⟪k₁, e⟫_ℝ • k₁)‖ ^ 2 := sq_nonneg _
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, sq_abs,
    hk0, hk1, horth, he, one_pow, mul_one, mul_zero, add_zero] at hnonneg
  simp only [real_inner_comm e k₀, real_inner_comm e k₁] at hnonneg ⊢
  nlinarith

private lemma finTwoId_kolmogorovWidth_one :
    _root_.Metric.kolmogorovWidth ℝ (kernelTranslateSet ℝ FinTwoIdSpace) 1 = 1 / Real.sqrt 2 := by
  let k₀ : FinTwoIdSpace := _root_.RKHS.kerFun FinTwoIdSpace 0 1
  let k₁ : FinTwoIdSpace := _root_.RKHS.kerFun FinTwoIdSpace 1 1
  have hk0 : ‖k₀‖ = 1 := finTwoId_norm_kerFun 0
  have hk1 : ‖k₁‖ = 1 := finTwoId_norm_kerFun 1
  have horth : ⟪k₀, k₁⟫_ℝ = 0 := (finTwoId_inner_kerFun 0 1).trans (by norm_num)
  have horth' : ⟪k₁, k₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hbddK := isBounded_kernelTranslateSet isBoundedKernel_finTwoIdSpace
  refine le_antisymm ?_ ?_
  · let u : FinTwoIdSpace := (1 / Real.sqrt 2 : ℝ) • (k₀ + k₁)
    let V : Submodule ℝ FinTwoIdSpace := Submodule.span ℝ {u}
    have hV : Module.rank ℝ V ≤ 1 := by
      simpa [V] using (rank_span_le (R := ℝ) ({u} : Set FinTwoIdSpace))
    have hhalf : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [u]
      rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth, horth',
        hk0, hk1]
      nlinarith [hhalf]
    have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
    have hdist_le : ∀ x : Fin 2,
        _root_.Metric.infDist (_root_.RKHS.kerFun FinTwoIdSpace x 1) (V : Set FinTwoIdSpace) ≤
          1 / Real.sqrt 2 := by
      intro x
      have hmem : (1 / Real.sqrt 2 : ℝ) • u ∈ (V : Set FinTwoIdSpace) :=
        V.smul_mem _ (Submodule.subset_span (Set.mem_singleton u))
      refine (_root_.Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      have hinner_xu : ⟪_root_.RKHS.kerFun FinTwoIdSpace x 1, u⟫_ℝ = 1 / Real.sqrt 2 := by
        dsimp [u]; rw [inner_smul_right, inner_add_right]
        rcases x with ⟨_ | _ | _, hx⟩
        · change (1 / Real.sqrt 2 : ℝ) * (⟪k₀, k₀⟫_ℝ + ⟪k₀, k₁⟫_ℝ) = _
          rw [real_inner_self_eq_norm_sq, hk0, horth]; ring
        · change (1 / Real.sqrt 2 : ℝ) * (⟪k₁, k₀⟫_ℝ + ⟪k₁, k₁⟫_ℝ) = _
          rw [real_inner_self_eq_norm_sq, hk1, horth']; ring
        · omega
      have hsq : ‖_root_.RKHS.kerFun FinTwoIdSpace x 1 - (1 / Real.sqrt 2 : ℝ) • u‖ ^ 2 =
          1 / 2 := by
        rw [norm_sub_sq_real, inner_smul_right, hinner_xu, norm_smul, hu_norm,
          finTwoId_norm_kerFun x, Real.norm_of_nonneg (by positivity)]
        nlinarith [hhalf]
      rw [real_inner_self_eq_norm_sq, hsq, show (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 by
        rw [sq, hhalf], Real.sqrt_sq (by positivity)]
    refine _root_.Metric.kolmogorovWidth_le_of_forall_infDist_le hV (by positivity) ?_
    rintro _ ⟨x, rfl⟩; exact hdist_le x
  · refine (_root_.Metric.le_kolmogorovWidth_iff hbddK).mpr fun V hV ↦ ?_
    have hfin : FiniteDimensional ℝ V :=
      Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
    have hfinrank : Module.finrank ℝ V ≤ 1 := by
      rwa [← Module.finrank_eq_rank, Nat.cast_le] at hV
    have hsum_proj : ‖V.starProjection k₀‖ ^ 2 + ‖V.starProjection k₁‖ ^ 2 ≤ 1 := by
      by_cases hdim0 : Module.finrank ℝ V = 0
      · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        subst hbot; simp
      · have hdim1 : Module.finrank ℝ V = 1 := le_antisymm hfinrank (Nat.pos_of_ne_zero hdim0)
        let b := Module.finBasisOfFinrankEq ℝ V hdim1
        let e : FinTwoIdSpace := ((‖(b 0 : FinTwoIdSpace)‖⁻¹ : ℝ)) • (b 0 : FinTwoIdSpace)
        have hb0_ne : (b 0 : FinTwoIdSpace) ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero 0)
        have he_mem : e ∈ V := V.smul_mem _ (b 0).2
        have he_norm : ‖e‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0_ne)]
        have hV_span : ℝ ∙ e = V :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem))
            (by
              rw [hdim1, finrank_span_singleton]
              exact norm_ne_zero_iff.mp (by rw [he_norm]; norm_num))
        have hproj_eq : ∀ w : FinTwoIdSpace, V.starProjection w = ⟪e, w⟫_ℝ • e := fun w ↦ by
          refine Submodule.eq_starProjection_of_mem_orthogonal (K := V) (u := w)
            (v := ⟪e, w⟫_ℝ • e) (V.smul_mem _ he_mem) ?_
          rw [V.mem_orthogonal]; intro u hu
          rw [← hV_span, Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          rw [inner_sub_right, real_inner_smul_left e w c,
            real_inner_smul_right (c • e) e (⟪e, w⟫_ℝ), real_inner_smul_left e e c,
            real_inner_self_eq_norm_sq, he_norm]
          ring
        have hbessel := bessel_two_orthonormal e k₀ k₁ he_norm hk0 hk1 horth
        calc
          ‖V.starProjection k₀‖ ^ 2 + ‖V.starProjection k₁‖ ^ 2
              = ‖⟪e, k₀⟫_ℝ • e‖ ^ 2 + ‖⟪e, k₁⟫_ℝ • e‖ ^ 2 := by rw [hproj_eq k₀, hproj_eq k₁]
          _ = ⟪e, k₀⟫_ℝ ^ 2 + ⟪e, k₁⟫_ℝ ^ 2 := by simp [norm_smul, he_norm]
          _ ≤ 1 := hbessel
    have hsum_dist : 1 ≤ _root_.Metric.infDist k₀ (V : Set FinTwoIdSpace) ^ 2 +
        _root_.Metric.infDist k₁ (V : Set FinTwoIdSpace) ^ 2 := by
      have hk0_pyth := V.norm_sq_eq_add_norm_sq_starProjection k₀
      have hk1_pyth := V.norm_sq_eq_add_norm_sq_starProjection k₁
      rw [V.starProjection_orthogonal_val k₀] at hk0_pyth
      rw [V.starProjection_orthogonal_val k₁] at hk1_pyth
      rw [hk0] at hk0_pyth; rw [hk1] at hk1_pyth
      rw [_root_.Metric.infDist_eq_norm_sub_starProjection V k₀,
        _root_.Metric.infDist_eq_norm_sub_starProjection V k₁]
      linarith [hk0_pyth, hk1_pyth, hsum_proj]
    have hbdd_err := _root_.Metric.bddAbove_image_infDist_of_isBounded hbddK V
    have hd0 := _root_.Metric.infDist_le_worstApproxError hbdd_err ⟨0, rfl⟩
    have hd1 := _root_.Metric.infDist_le_worstApproxError hbdd_err ⟨1, rfl⟩
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤
        _root_.Metric.worstApproxError (kernelTranslateSet ℝ FinTwoIdSpace) V ^ 2 := by
      have h2 : (1 : ℝ) ≤
          2 * _root_.Metric.worstApproxError (kernelTranslateSet ℝ FinTwoIdSpace) V ^ 2 := by
        nlinarith [_root_.Metric.infDist_nonneg (x := k₀) (s := (V : Set FinTwoIdSpace)),
          _root_.Metric.infDist_nonneg (x := k₁) (s := (V : Set FinTwoIdSpace)),
          _root_.Metric.worstApproxError_nonneg (kernelTranslateSet ℝ FinTwoIdSpace) V]
      calc
        (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by norm_num
        _ ≤ _root_.Metric.worstApproxError (kernelTranslateSet ℝ FinTwoIdSpace) V ^ 2 := by
          linarith
    exact (pow_le_pow_iff_left₀ (by positivity)
      (_root_.Metric.worstApproxError_nonneg _ _) two_ne_zero).mp hsq

/-- At `n = 1`, the approximation width of `FinTwoIdSpace` equals `1 / √2`. -/
theorem approxWidth_finTwoIdSpace_one :
    PaperLib.Metric.approxWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 1 = 1 / Real.sqrt 2 := by
  rw [approxWidth_toLpInftyCLM_eq_kolmogorovWidth, finTwoId_kolmogorovWidth_one]

/-- At `n = 1`, the Gelfand width of `FinTwoIdSpace` equals `1 / √2`. -/
theorem gelfandWidth_finTwoIdSpace_one :
    PaperLib.Metric.gelfandWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 1 = 1 / Real.sqrt 2 := by
  rw [gelfandWidth_toLpInftyCLM_eq_kolmogorovWidth, finTwoId_kolmogorovWidth_one]

/-- At `m = 1`, the linear sampling width of `FinTwoIdSpace` equals `1`, strictly exceeding
`gelfandWidth ... 1 = 1 / √2`. -/
theorem linearSamplingWidth_finTwoIdSpace_one :
    PaperLib.Metric.linearSamplingWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 1 = 1 := by
  refine le_antisymm
    ((PaperLib.Metric.linearSamplingWidth_le_norm _ 1).trans_eq norm_toLpInftyCLM_finTwoIdSpace)
    ?_
  rw [linearSamplingWidth_toLpInftyCLM_eq_sInf_powerFun]
  refine le_csInf ⟨_, ∅, by simp, rfl⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  have hex : ∃ z : Fin 2, z ∉ X := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin 2)) ⊆ X := fun z _ ↦ h z
    have hcard := (Finset.card_le_card hsub).trans hX
    simp at hcard
  obtain ⟨z, hz⟩ := hex
  have hpow_z : powerFun ℝ FinTwoIdSpace X z = 1 := by
    refine le_antisymm ((powerFun_le_norm X z).trans_eq (finTwoId_norm_kerFun z)) ?_
    rw [powerFun_def, _root_.Metric.le_infDist ⟨0, (nodalSpan ℝ FinTwoIdSpace X).zero_mem⟩]
    intro v hv
    rw [nodalSpan_def] at hv
    have horth : ⟪_root_.RKHS.kerFun FinTwoIdSpace z 1, v⟫_ℝ = 0 := by
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨y, hy, rfl⟩ := hu
        have hyz : z ≠ y := fun h ↦ hz (h ▸ hy)
        simpa [hyz] using finTwoId_inner_kerFun z y
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c _ _ ha => rw [inner_smul_right, ha, mul_zero]
    have hsq : 1 ≤ ‖_root_.RKHS.kerFun FinTwoIdSpace z 1 - v‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, finTwoId_norm_kerFun z]
      nlinarith [sq_nonneg ‖v‖]
    rw [dist_eq_norm]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa using hsq)
  exact hpow_z.symm.le.trans
    (le_csSup (bddAbove_range_powerFun isBoundedKernel_finTwoIdSpace X) ⟨z, rfl⟩)

/-- At `n = 2`, the approximation width of `FinTwoIdSpace` vanishes. -/
theorem approxWidth_finTwoIdSpace_two :
    PaperLib.Metric.approxWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 2 = 0 := by
  rw [approxWidth_toLpInftyCLM_eq_kolmogorovWidth]
  have hspan : kernelTranslateSet ℝ FinTwoIdSpace ⊆
      (nodalSpan ℝ FinTwoIdSpace Finset.univ : Set FinTwoIdSpace) := by
    rintro _ ⟨x, rfl⟩; exact kerFun_mem_nodalSpan (Finset.mem_univ x)
  have hrank : Module.rank ℝ (nodalSpan ℝ FinTwoIdSpace Finset.univ) ≤ (2 : ℕ) :=
    (rank_nodalSpan_le Finset.univ).trans (by simp)
  exact _root_.Metric.kolmogorovWidth_eq_zero_of_subset_subspace hrank hspan

/-- At `n = 2`, the Gelfand width of `FinTwoIdSpace` vanishes. -/
theorem gelfandWidth_finTwoIdSpace_two :
    PaperLib.Metric.gelfandWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 2 = 0 := by
  rw [PaperLib.Metric.gelfandWidth_eq_approxWidth, approxWidth_finTwoIdSpace_two]

/-- At `m = 2`, the linear sampling width of `FinTwoIdSpace` vanishes. -/
theorem linearSamplingWidth_finTwoIdSpace_two :
    PaperLib.Metric.linearSamplingWidth
      (toLpInftyCLM ℝ FinTwoIdSpace isBoundedKernel_finTwoIdSpace) 2 = 0 := by
  refine le_antisymm ?_ (PaperLib.Metric.linearSamplingWidth_nonneg _ 2)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 := by simp
  refine (linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun
    isBoundedKernel_finTwoIdSpace hcard).trans ?_
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨x, rfl⟩; simp [Finset.mem_univ]

/-- The outer-product kernel `K(m, n) = (m + 1)(n + 1)` on `ℕ` generates an RKHS violating
`PaperLib.RKHS.IsBoundedKernel`. -/
theorem not_isBoundedKernel_natOuterSpace :
    ¬ IsBoundedKernel ℝ
      (_root_.RKHS.OfKernel (_root_.RKHS.outerKernel ℝ (fun n : ℕ ↦ (n + 1 : ℝ)))) := by
  intro hK
  obtain ⟨C, hC⟩ := isBoundedKernel_iff_exists_norm_le.mp hK
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hnorm : ‖_root_.RKHS.kerFun
      (_root_.RKHS.OfKernel (_root_.RKHS.outerKernel ℝ (fun n : ℕ ↦ (n + 1 : ℝ)))) N 1‖ =
      (N + 1 : ℝ) := by
    rw [norm_kerFun_one_eq_sqrt_re, _root_.RKHS.OfKernel.kernel_ofKernel,
      _root_.RKHS.outerKernel_apply]
    have hdiag : (InnerProductSpace.rankOne ℝ (N + 1 : ℝ) (N + 1 : ℝ)) (1 : ℝ) =
        (N + 1 : ℝ) ^ 2 := by
      simp [InnerProductSpace.rankOne_apply]; ring
    rw [hdiag, RCLike.re_to_real, Real.sqrt_sq (by positivity)]
  have hle := hC N
  rw [hnorm] at hle
  linarith

end Examples

end PaperLib.RKHS
