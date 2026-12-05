/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartDiffeo

/-!
# Bent-Half-Space Weak Pullback on a $C^{1,1}$ Boundary Chart

This module pulls back a localized weak solution $\eta v$ of the truncated-domain Neumann
resolvent problem across a $C^{1,1}$ boundary-flattening chart `(chartF, chartFinv)` to a weak
solution of the bent-half-space Neumann resolvent problem `IsBentHalfSpaceNeumann` on
$\mathbb{R}^3_+$, together with $L^q$ membership and quantitative norm bounds.

## Main declarations

* `TauCeti.PDE.bentPullbackV`, `TauCeti.PDE.bentPullbackDv`, `TauCeti.PDE.bentPullbackF`,
  `TauCeti.PDE.bentPullbackG`, `TauCeti.PDE.bentPullbackDG`: pulled-back solution, gradient,
  and interior/boundary data on $\mathbb{R}^3_+$.
* `TauCeti.PDE.boundary_chart_bent_pullback`: weak-equation transfer and $L^q$ norm estimates.
-/

open MeasureTheory Filter Topology Metric Set
open scoped NNReal ENNReal ContDiff

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

public section

section ChartPullback

private abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev Vec3C : Type := EuclideanSpace ℂ (Fin 3)

private noncomputable abbrev μ₃ : Measure Euclid3 := volume

private noncomputable abbrev μHs : Measure Euclid3 := volume.restrict halfSpace3

private noncomputable abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev e2 (α : Fin 2) : Euc2 := EuclideanSpace.single α (1 : ℝ)

private noncomputable abbrev e3 (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private noncomputable def tanCLM : Euclid3 →L[ℝ] Euc2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (e2 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (e2 1)

private lemma tanCLM_apply (u : Euclid3) : tanCLM u = tangentialCoord u := by
  ext α
  fin_cases α <;> simp [tanCLM, tangentialCoord_apply, e2]

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ pQ q) :=
  ⟨by rw [pQ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f (pQ q) μ) (i : ι) :
    MemLp (fun x ↦ f x i) (pQ q) μ :=
  (EuclideanSpace.proj (𝕜 := ℂ) i : EuclideanSpace ℂ ι →L[ℂ] ℂ).comp_memLp' hf

private lemma memLp_piLp_iff {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    {f : Euclid3 → EuclideanSpace ℂ ι} :
    MemLp f (pQ q) μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) (pQ q) μ := by
  classical
  refine ⟨fun hf i ↦ memLp_piLp_apply hf i, fun hf ↦ ?_⟩
  have h1 : MemLp (fun x ↦ ∑ i : ι, (f x i) • EuclideanSpace.single i (1 : ℂ)) (pQ q) μ :=
    memLp_finsetSum Finset.univ fun i _ ↦
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ ι))).comp_memLp' (hf i)
  refine MemLp.ae_eq (Eventually.of_forall fun x ↦ ?_) h1
  ext i; simp [Pi.single_apply]

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f (pQ q) μ) (i : ι) :
    lpNorm (fun x ↦ f x i) (pQ q) μ ≤ lpNorm f (pQ q) μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top <|
    eLpNorm_mono_ae (memLp_piLp_apply hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma lpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {μ : Measure Euclid3}
    {q : ℝ} (hq : 1 ≤ q) {f : Euclid3 → EuclideanSpace ℂ ι}
    (hf : ∀ i, MemLp (fun x ↦ f x i) (pQ q) μ) :
    lpNorm f (pQ q) μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) (pQ q) μ := by
  classical
  have heq : f = ∑ i : ι, fun x ↦ (f x i) • EuclideanSpace.single i (1 : ℂ) := by
    ext x i; simp [Pi.single_apply]
  have hterm (i : ι) :
      eLpNorm (fun x ↦ (f x i) • EuclideanSpace.single i (1 : ℂ)) (pQ q) μ =
        eLpNorm (fun x ↦ f x i) (pQ q) μ :=
    eLpNorm_congr_norm_ae
      ((hf i).aestronglyMeasurable.smul_const _) (hf i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [norm_smul])
  have hle : eLpNorm f (pQ q) μ ≤ ∑ i : ι, eLpNorm (fun x ↦ f x i) (pQ q) μ := by
    conv_lhs => rw [heq]
    exact (eLpNorm_sum_le (s := Finset.univ) (p := pQ q) (fact_pQ_ge_one hq).out).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hterm i)
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ f x i) (pQ q) μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma lpNorm_add_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {f g : Euclid3 → E} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (f + g) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hle := eLpNorm_add_le (f := f) (g := g) (μ := μ) (fact_pQ_ge_one hq).out
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sub_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    (hq : 1 ≤ q) {f g : Euclid3 → E} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (f - g) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hle := eLpNorm_sub_le (f := f) (g := g) (μ := μ) (fact_pQ_ge_one hq).out
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    hle).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sum_le {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {f : ι → Euclid3 → ℂ} (hf : ∀ i, MemLp (f i) (pQ q) μ) :
    lpNorm (fun x ↦ ∑ i : ι, f i x) (pQ q) μ ≤ ∑ i : ι, lpNorm (f i) (pQ q) μ := by
  have hle : eLpNorm (fun x ↦ ∑ i : ι, f i x) (pQ q) μ ≤ ∑ i : ι, eLpNorm (f i) (pQ q) μ := by
    have heq : (fun x ↦ ∑ i : ι, f i x) = ∑ i : ι, f i := by ext x; simp
    rw [heq]
    exact eLpNorm_sum_le (s := Finset.univ) (p := pQ q) (fact_pQ_ge_one hq).out
  have hfin : ∑ i : ι, eLpNorm (f i) (pQ q) μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hf i).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq (ENNReal.toReal_sum fun i _ ↦ (hf i).eLpNorm_ne_top)

private lemma lpNorm_mul_real_le {μ : Measure Euclid3} {q C : ℝ} (hC : 0 ≤ C)
    {a : Euclid3 → ℝ} (ha_m : AEStronglyMeasurable a μ) (ha_bd : ∀ᵐ x ∂μ, |a x| ≤ C)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) :
    MemLp (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ∧
      lpNorm (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ≤ C * lpNorm f (pQ q) μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ (a x : ℂ) * f x) μ :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ha_m).mul hf.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂μ, ‖(a x : ℂ) * f x‖ ≤ ‖C • f x‖ := ha_bd.mono fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hle : eLpNorm (fun x ↦ (a x : ℂ) * f x) (pQ q) μ ≤
      ENNReal.ofReal C * eLpNorm f (pQ q) μ := by
    refine (eLpNorm_mono_ae hsm hbd).trans
      ((eLpNorm_const_smul_le (c := C) (f := f) (p := pQ q) (μ := μ)).trans_eq ?_)
    simp [Real.eNorm_eq_ofReal hC]
  refine ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), ?_⟩
  rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3} {q : ℝ}
    {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f (pQ q) μ = lpNorm g (pQ q) μ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private lemma integrable_mul_lp {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (q / (q - 1))) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hconj : ENNReal.HolderConjugate (pQ q) (pQ (q / (q - 1))) := by
    have hq' : Real.HolderConjugate q (q / (q - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hq, by field_simp [show q - 1 ≠ 0 by linarith]; ring⟩
    exact ⟨by
      rw [pQ, pQ, ← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hq'.inv_add_inv_eq_one,
        ENNReal.ofReal_one, inv_one]⟩
  exact hf.integrable_mul hg

/-- Pullback $\tilde{v}(u) = \eta(F(u)) v(F(u))$ of the localized solution $v$ to
$\mathbb{R}^3_+$. -/
@[expose] noncomputable def bentPullbackV (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (u : Euclid3) : ℂ :=
  (η (chartF z Q ψ u) : ℂ) * v (chartF z Q ψ u)

@[simp] theorem bentPullbackV_apply (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (u : Euclid3) :
    bentPullbackV z Q ψ η v u = (η (chartF z Q ψ u) : ℂ) * v (chartF z Q ψ u) := rfl

/-- Pullback weak gradient $\nabla \tilde{v}(u) = DF(u)^T \nabla(\eta v)(F(u))$ on
$\mathbb{R}^3_+$. -/
@[expose] noncomputable def bentPullbackDv (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C)
    (u : Euclid3) : Vec3C :=
  let x := chartF z Q ψ u
  let Dw_x : Vec3C := WithLp.toLp 2 fun j : Fin 3 ↦
    (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ)
  WithLp.toLp 2 fun k : Fin 3 ↦
    ∑ j : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (EuclideanSpace.single k (1 : ℝ))) j : ℂ) * Dw_x j

@[simp] theorem bentPullbackDv_apply (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C)
    (u : Euclid3) (k : Fin 3) :
    bentPullbackDv z Q ψ η v Dv u k =
      ∑ j : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (EuclideanSpace.single k (1 : ℝ))) j : ℂ) *
        ((η (chartF z Q ψ u) : ℂ) * Dv (chartF z Q ψ u) j +
          v (chartF z Q ψ u) * (partialDerivReal j η (chartF z Q ψ u) : ℂ)) := rfl

private noncomputable def bentPullbackQ (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (m : Fin 3) (u : Euclid3) : ℂ :=
  let x := chartF z Q ψ u
  v x * (∑ j : Fin 3, (Q (e3 m) j : ℂ) * (partialDerivReal j η x : ℂ))

private noncomputable def bentPullbackDq (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C)
    (m : Fin 3) (u : Euclid3) : Vec3C :=
  let x := chartF z Q ψ u
  let ζ : Euclid3 → ℝ := fun y ↦ ∑ j : Fin 3, Q (e3 m) j * partialDerivReal j η y
  let Dh_x : Vec3C := WithLp.toLp 2 fun j : Fin 3 ↦
    (ζ x : ℂ) * Dv x j + v x * (partialDerivReal j ζ x : ℂ)
  WithLp.toLp 2 fun k : Fin 3 ↦
    ∑ j : Fin 3, (((fderiv ℝ (chartF z Q ψ) u) (e3 k)) j : ℂ) * Dh_x j

/-- Pulled-back normal Neumann boundary datum $\tilde{G}(u)$ on $\mathbb{R}^3_+$. -/
noncomputable def bentPullbackG (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (u : Euclid3) : ℂ :=
  bentPullbackQ z Q ψ η v 2 u -
    (bentSlope ψ 0 u : ℂ) * bentPullbackQ z Q ψ η v 0 u -
    (bentSlope ψ 1 u : ℂ) * bentPullbackQ z Q ψ η v 1 u

/-- Pulled-back weak gradient $\nabla \tilde{G}(u)$ of the boundary datum on $\mathbb{R}^3_+$. -/
noncomputable def bentPullbackDG (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C)
    (u : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    bentPullbackDq z Q ψ η v Dv 2 u k -
      ((bentSlope ψ 0 u : ℂ) * bentPullbackDq z Q ψ η v Dv 0 u k +
        ((lineDeriv ℝ (bentSlope ψ 0) u (e3 k) : ℝ) : ℂ) * bentPullbackQ z Q ψ η v 0 u) -
      ((bentSlope ψ 1 u : ℂ) * bentPullbackDq z Q ψ η v Dv 1 u k +
        ((lineDeriv ℝ (bentSlope ψ 1) u (e3 k) : ℝ) : ℂ) * bentPullbackQ z Q ψ η v 1 u)

/-- Pulled-back interior right-hand side $\tilde{F}(u)$ on $\mathbb{R}^3_+$, shifted by
$-\partial_3 \tilde{G}(u)$ to match `IsBentHalfSpaceNeumann`. -/
noncomputable def bentPullbackF (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3)
    (ψ : Euc2 → ℝ) (η : Euclid3 → ℝ) (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C)
    (u : Euclid3) : ℂ :=
  let x := chartF z Q ψ u
  (η x : ℂ) * g x - ∑ j : Fin 3, Dv x j * (partialDerivReal j η x : ℂ) -
    bentPullbackDq z Q ψ η v Dv 0 u 0 - bentPullbackDq z Q ψ η v Dv 1 u 1 -
    bentPullbackDG z Q ψ η v Dv u 2

private lemma bentSlope_bd {ψ : Euc2 → ℝ} (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (α : Fin 2) (u : Euclid3) : |bentSlope ψ α u| ≤ 1 := by
  change |fderiv ℝ ψ (tangentialCoord u) (e2 α)| ≤ 1
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [e2] using hDψ_bd _)

private lemma bentSlope_cont {ψ : Euc2 → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (α : Fin 2) :
    Continuous (bentSlope ψ α) :=
  ((ContinuousLinearMap.apply ℝ ℝ (e2 α)).continuous.comp
    ((hψ_cd.continuous_fderiv one_ne_zero).comp (tanCLM.continuous.congr tanCLM_apply)))

private lemma chartF_df_bd (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (k j : Fin 3) (u : Euclid3) : |((fderiv ℝ (chartF z Q ψ) u) (e3 k)) j| ≤ 2 := by
  have h1 := PiLp.norm_apply_le ((fderiv ℝ (chartF z Q ψ) u) (e3 k)) j
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have hnorm : ‖fderiv ℝ (chartF z Q ψ) u‖ ≤ 2 :=
    norm_fderiv_le_of_lipschitz ℝ (lipschitz_chartF z Q hψ_cd hDψ_bd)
  simpa [e3] using hnorm

private lemma chartF_df_cont (z : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {ψ : Euc2 → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (k j : Fin 3) :
    Continuous (fun u ↦ ((fderiv ℝ (chartF z Q ψ) u) (e3 k)) j) := by
  have hcont_fd : Continuous (fun u ↦ fderiv ℝ (chartF z Q ψ) u (e3 k)) := by
    simp_rw [fderiv_chartF_e3 z Q hψ_cd]
    fin_cases k <;> dsimp only
    · exact Q.continuous.comp
        (continuous_const.add ((bentSlope_cont hψ_cd 0).smul continuous_const))
    · exact Q.continuous.comp
        (continuous_const.add ((bentSlope_cont hψ_cd 1).smul continuous_const))
    · exact continuous_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) j : Euclid3 →L[ℝ] ℝ).continuous.comp hcont_fd

private lemma zeta_smooth_and_tsupport (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) {z : Euclid3} {ρ : ℝ}
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η) (m : Fin 3) :
    let ζ : Euclid3 → ℝ := fun x ↦ ∑ j : Fin 3, Q (e3 m) j * partialDerivReal j η x
    IsSmoothCompactSupportedOn (ball z (ρ / 2)) ζ ∧ tsupport ζ ⊆ tsupport η := by
  intro ζ
  have hts : tsupport ζ ⊆ tsupport η := fun x hx ↦ by
    by_contra hnot
    have hd0 (j : Fin 3) : partialDerivReal j η =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
        hnot (tsupport_partialDerivReal_subset j η hm)
    have hev : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hd0 0, hd0 1, hd0 2] with y h0 h1 h2
      change ∑ j : Fin 3, Q (e3 m) j * partialDerivReal j η y = 0
      rw [Fin.sum_univ_three, h0, h1, h2]
      simp
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx
  have hcs : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact hη.1.isCompact ((subset_tsupport ζ).trans hts)
  refine ⟨⟨hcs, ContDiff.sum fun j _ ↦ contDiff_const.mul (hη.partialDerivReal j).2.1,
    hts.trans hη.2.2⟩, hts⟩

private lemma orthogonal_col_abs_sum_le (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3) (j : Fin 3) :
    |Q (e3 0) j| + |Q (e3 1) j| + |Q (e3 2) j| ≤ 2 := by
  have hsq : (Q (e3 0) j) ^ 2 + (Q (e3 1) j) ^ 2 + (Q (e3 2) j) ^ 2 = 1 := by
    have hnorm := Q.symm.norm_map (e3 j)
    have h1 : ‖Q.symm (e3 j)‖ ^ 2 = 1 := by rw [hnorm]; simp [e3]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    have hq (m : Fin 3) : Q (e3 m) j = (Q.symm (e3 j)) m := by
      have hflip := Q.inner_map_eq_flip (e3 m) (e3 j)
      have hL : inner ℝ (Q (e3 m)) (e3 j) = Q (e3 m) j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single j]
        · simp [e3]
        · intro r _ hr; simp [e3, hr]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hR : inner ℝ (e3 m) (Q.symm (e3 j)) = (Q.symm (e3 j)) m := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single m]
        · simp [e3]
        · intro r _ hr; simp [e3, hr]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      linarith
    simp_rw [hq]
    simpa [Real.norm_eq_abs, sq_abs] using h1
  set a := |Q (e3 0) j|
  set b := |Q (e3 1) j|
  set c := |Q (e3 2) j|
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    simpa only [a, b, c, sq_abs] using hsq
  have hsq_le : (a + b + c) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  nlinarith [abs_nonneg (Q (e3 0) j), abs_nonneg (Q (e3 1) j), abs_nonneg (Q (e3 2) j)]

private lemma bentPullback_memLp_and_bounds {D : Set Euclid3} (hD : IsOpen D)
    {q : ℝ} (hq : 1 < q) {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3}
    {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η) :
    let μD := volume.restrict D
    ∃ C : ℝ, 0 < C ∧
      ∀ (g' v' : Euclid3 → ℂ) (Dv' : Euclid3 → Vec3C),
        MemLp g' (pQ q) μD → MemLp v' (pQ q) μD → MemLp Dv' (pQ q) μD →
        MemLp (bentPullbackV z Q ψ η v') (pQ q) μHs ∧
        MemLp (bentPullbackDv z Q ψ η v' Dv') (pQ q) μHs ∧
        MemLp (bentPullbackF z Q ψ η g' v' Dv') (pQ q) μHs ∧
        MemLp (bentPullbackG z Q ψ η v') (pQ q) μHs ∧
        MemLp (bentPullbackDG z Q ψ η v' Dv') (pQ q) μHs ∧
        (∀ m : Fin 3, MemLp (bentPullbackQ z Q ψ η v' m) (pQ q) μHs ∧
          MemLp (bentPullbackDq z Q ψ η v' Dv' m) (pQ q) μHs) ∧
        lpNorm (bentPullbackF z Q ψ η g' v' Dv') (pQ q) μHs ≤
          C * (lpNorm g' (pQ q) μD + lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) ∧
        lpNorm (bentPullbackG z Q ψ η v') (pQ q) μHs ≤ C * lpNorm v' (pQ q) μD ∧
        lpNorm (bentPullbackDG z Q ψ η v' Dv') (pQ q) μHs ≤
          C * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) ∧
        lpNorm (fun x ↦ (η x : ℂ) * v' x) (pQ q) μD =
          lpNorm (bentPullbackV z Q ψ η v') (pQ q) μHs ∧
        lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
            (η x : ℂ) * Dv' x k + v' x * (partialDerivReal k η x : ℂ)) (pQ q) μD ≤
          12 * lpNorm (bentPullbackDv z Q ψ η v' Dv') (pQ q) μHs := by
  intro μD
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  obtain ⟨Bη, hBη_pos, hBη0, hBη1, _, _⟩ :=
    smooth_lipschitz_bound ⟨hη.1, hη.2.1, fun _ _ ↦ trivial⟩
  let ζ (m : Fin 3) : Euclid3 → ℝ := fun x ↦ ∑ j : Fin 3, Q (e3 m) j * partialDerivReal j η x
  have hζ_s (m : Fin 3) := (zeta_smooth_and_tsupport Q hη m).1
  have hζ_ts (m : Fin 3) := (zeta_smooth_and_tsupport Q hη m).2
  choose Bζ hBζ_pos hBζ0 hBζ1 _ _ using fun m : Fin 3 ↦
    smooth_lipschitz_bound ⟨(hζ_s m).1, (hζ_s m).2.1, fun _ _ ↦ trivial⟩
  have hnotK_η {x : Euclid3} (hx : x ∉ tsupport η) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hnotK_dη {x : Euclid3} (hx : x ∉ tsupport η) (j : Fin 3) : partialDerivReal j η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset j η hm)
  have hnotK_ζ {x : Euclid3} (hx : x ∉ tsupport η) (m : Fin 3) : ζ m x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hζ_ts m hm)
  have hnotK_dζ {x : Euclid3} (hx : x ∉ tsupport η) (m j : Fin 3) :
      partialDerivReal j (ζ m) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (hζ_ts m (tsupport_partialDerivReal_subset j (ζ m) hm))
  set Bz : ℝ := max Bη (max (Bζ 0) (max (Bζ 1) (Bζ 2)))
  have hBz_pos : 0 < Bz := lt_of_lt_of_le hBη_pos (le_max_left _ _)
  have hBη_le : Bη ≤ Bz := le_max_left _ _
  have hBζ_le (m : Fin 3) : Bζ m ≤ Bz := by
    fin_cases m
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set C : ℝ := 100 * (M_lip + 1) * Bz
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun g' v' Dv' hg' hv' hDv' ↦ ?_⟩
  have hηv := lpNorm_mul_real_le hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hBη0) hv'
  have hηg := lpNorm_mul_real_le hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hBη0) hg'
  have hvt_pb := chartF_memLp_pullback hD hψ_cd hmatch hK_sub hηv.1
    (fun x hx ↦ by simp [hnotK_η hx])
  let Dw' : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (η x : ℂ) * Dv' x j + v' x * (partialDerivReal j η x : ℂ)
  have hDw_j (j : Fin 3) : MemLp (fun x ↦ Dw' x j) (pQ q) μD := by
    have ha := (lpNorm_mul_real_le hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hBη0) (memLp_piLp_apply hDv' j)).1
    have hb := (lpNorm_mul_real_le hBη_pos.le
      (hη.partialDerivReal j).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall (hBη1 j)) hv').1
    exact ha.add (MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring) hb)
  have hDw_pb (j : Fin 3) := chartF_memLp_pullback hD hψ_cd hmatch hK_sub (hDw_j j)
    (fun x hx ↦ by
      change (η x : ℂ) * Dv' x j + v' x * (partialDerivReal j η x : ℂ) = 0
      rw [hnotK_η hx, hnotK_dη hx j]; simp)
  have hDvt_m : MemLp (bentPullbackDv z Q ψ η v' Dv') (pQ q) μHs :=
    memLp_piLp_iff.mpr fun k ↦ memLp_finsetSum Finset.univ fun j _ ↦
      (lpNorm_mul_real_le (by norm_num) (chartF_df_cont z Q hψ_cd k j).aestronglyMeasurable
        (Eventually.of_forall (chartF_df_bd z Q hψ_cd hDψ_bd k j)) (hDw_pb j).1).1
  have hq_m (m : Fin 3) : MemLp (bentPullbackQ z Q ψ η v' m) (pQ q) μHs ∧
      lpNorm (bentPullbackQ z Q ψ η v' m) (pQ q) μHs ≤ Bz * lpNorm v' (pQ q) μD := by
    have h1 := lpNorm_mul_real_le (hBζ_pos m).le (hζ_s m).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall (hBζ0 m)) hv'
    have h2 := chartF_memLp_pullback hD hψ_cd hmatch hK_sub h1.1
      (fun x hx ↦ by
        change (ζ m x : ℂ) * v' x = 0
        rw [hnotK_ζ hx m]; simp)
    have heq : (fun u ↦ (ζ m (chartF z Q ψ u) : ℂ) * v' (chartF z Q ψ u)) =
        bentPullbackQ z Q ψ η v' m := by
      ext u; dsimp only [bentPullbackQ, ζ]; push_cast; ring
    refine ⟨MemLp.ae_eq (Eventually.of_forall fun u ↦ congrFun heq u) h2.1, ?_⟩
    rw [← heq, h2.2]
    exact h1.2.trans (mul_le_mul_of_nonneg_right (hBζ_le m) ENNReal.toReal_nonneg)
  have hDq_m (m : Fin 3) : MemLp (bentPullbackDq z Q ψ η v' Dv' m) (pQ q) μHs ∧
      ∀ k : Fin 3, lpNorm (fun u ↦ bentPullbackDq z Q ψ η v' Dv' m u k) (pQ q) μHs ≤
        6 * Bz * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
    have hDj (j : Fin 3) :
        MemLp (fun x ↦ (ζ m x : ℂ) * Dv' x j + v' x * (partialDerivReal j (ζ m) x : ℂ))
          (pQ q) μD ∧
        lpNorm (fun x ↦ (ζ m x : ℂ) * Dv' x j + v' x * (partialDerivReal j (ζ m) x : ℂ))
          (pQ q) μD ≤ Bz * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
      have ha := lpNorm_mul_real_le (hBζ_pos m).le (hζ_s m).2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall (hBζ0 m)) (memLp_piLp_apply hDv' j)
      have hb := lpNorm_mul_real_le (hBζ_pos m).le
        ((hζ_s m).partialDerivReal j).2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall (hBζ1 m j)) hv'
      have hb' : MemLp (fun x ↦ v' x * (partialDerivReal j (ζ m) x : ℂ)) (pQ q) μD :=
        MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring) hb.1
      refine ⟨ha.1.add hb', ?_⟩
      have htri := lpNorm_add_le hq.le ha.1 hb'
      have hbe : lpNorm (fun x ↦ v' x * (partialDerivReal j (ζ m) x : ℂ)) (pQ q) μD =
          lpNorm (fun x ↦ (partialDerivReal j (ζ m) x : ℂ) * v' x) (pQ q) μD :=
        lpNorm_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have ha2 : lpNorm (fun x ↦ (ζ m x : ℂ) * Dv' x j) (pQ q) μD ≤
          Bz * lpNorm Dv' (pQ q) μD :=
        ha.2.trans ((mul_le_mul_of_nonneg_left (lpNorm_piLp_apply_le hDv' j) (hBζ_pos m).le).trans
          (mul_le_mul_of_nonneg_right (hBζ_le m) ENNReal.toReal_nonneg))
      have hb2 : lpNorm (fun x ↦ (partialDerivReal j (ζ m) x : ℂ) * v' x) (pQ q) μD ≤
          Bz * lpNorm v' (pQ q) μD :=
        hb.2.trans (mul_le_mul_of_nonneg_right (hBζ_le m) ENNReal.toReal_nonneg)
      have hsum_le : lpNorm (fun x ↦ (ζ m x : ℂ) * Dv' x j +
          v' x * (partialDerivReal j (ζ m) x : ℂ)) (pQ q) μD ≤
          lpNorm (fun x ↦ (ζ m x : ℂ) * Dv' x j) (pQ q) μD +
          lpNorm (fun x ↦ (partialDerivReal j (ζ m) x : ℂ) * v' x) (pQ q) μD := by
        rw [← hbe]; exact htri
      linarith
    have hDpb (j : Fin 3) := chartF_memLp_pullback hD hψ_cd hmatch hK_sub (hDj j).1
      (fun x hx ↦ by rw [hnotK_ζ hx m, hnotK_dζ hx m j]; simp)
    have hterm (k j : Fin 3) := lpNorm_mul_real_le (by norm_num : (0 : ℝ) ≤ 2)
      (chartF_df_cont z Q hψ_cd k j).aestronglyMeasurable
      (Eventually.of_forall (chartF_df_bd z Q hψ_cd hDψ_bd k j)) (hDpb j).1
    refine ⟨memLp_piLp_iff.mpr fun k ↦ memLp_finsetSum Finset.univ fun j _ ↦ (hterm k j).1,
      fun k ↦ ?_⟩
    have hsum := lpNorm_sum_le hq.le fun j ↦ (hterm k j).1
    have hle_j (j : Fin 3) : lpNorm (fun u ↦ (((fderiv ℝ (chartF z Q ψ) u) (e3 k)) j : ℂ) *
          ((ζ m (chartF z Q ψ u) : ℂ) * Dv' (chartF z Q ψ u) j +
            v' (chartF z Q ψ u) * (partialDerivReal j (ζ m) (chartF z Q ψ u) : ℂ)))
          (pQ q) μHs ≤ 2 * Bz * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
      have h2 := (hterm k j).2; rw [(hDpb j).2] at h2; linarith [(hDj j).2]
    exact hsum.trans ((Finset.sum_le_sum fun j _ ↦ hle_j j).trans_eq (by simp; ring))
  have hg0 : 0 ≤ lpNorm g' (pQ q) μD := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ lpNorm v' (pQ q) μD := ENNReal.toReal_nonneg
  have hDv0 : 0 ≤ lpNorm Dv' (pQ q) μD := ENNReal.toReal_nonneg
  have hGt : MemLp (bentPullbackG z Q ψ η v') (pQ q) μHs ∧
      lpNorm (bentPullbackG z Q ψ η v') (pQ q) μHs ≤ C * lpNorm v' (pQ q) μD := by
    have ha := lpNorm_mul_real_le zero_le_one (bentSlope_cont hψ_cd 0).aestronglyMeasurable
      (Eventually.of_forall (bentSlope_bd hDψ_bd 0)) (hq_m 0).1
    have hb := lpNorm_mul_real_le zero_le_one (bentSlope_cont hψ_cd 1).aestronglyMeasurable
      (Eventually.of_forall (bentSlope_bd hDψ_bd 1)) (hq_m 1).1
    refine ⟨((hq_m 2).1.sub ha.1).sub hb.1, ?_⟩
    have htri := (lpNorm_sub_le hq.le ((hq_m 2).1.sub ha.1) hb.1).trans
      (add_le_add (lpNorm_sub_le hq.le (hq_m 2).1 ha.1) le_rfl)
    have hC_ge : 3 * Bz ≤ C := by dsimp only [C]; nlinarith
    have hsum_bd : lpNorm (bentPullbackG z Q ψ η v') (pQ q) μHs ≤ 3 * Bz * lpNorm v' (pQ q) μD := by
      change lpNorm (bentPullbackQ z Q ψ η v' 2 -
          (fun u ↦ (bentSlope ψ 0 u : ℂ) * bentPullbackQ z Q ψ η v' 0 u) -
          (fun u ↦ (bentSlope ψ 1 u : ℂ) * bentPullbackQ z Q ψ η v' 1 u)) (pQ q) μHs ≤ _
      nlinarith [htri, ha.2, hb.2, (hq_m 0).2, (hq_m 1).2, (hq_m 2).2]
    exact hsum_bd.trans (mul_le_mul_of_nonneg_right hC_ge hv0)
  have hDG_k (k : Fin 3) : MemLp (fun u ↦ bentPullbackDG z Q ψ η v' Dv' u k) (pQ q) μHs ∧
      lpNorm (fun u ↦ bentPullbackDG z Q ψ η v' Dv' u k) (pQ q) μHs ≤
        (18 * Bz + 2 * M_lip * Bz) * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
    have ha1 := lpNorm_mul_real_le zero_le_one (bentSlope_cont hψ_cd 0).aestronglyMeasurable
      (Eventually.of_forall (bentSlope_bd hDψ_bd 0)) (memLp_piLp_apply (hDq_m 0).1 k)
    have ha2 := memLp_lineDeriv_mul isOpen_halfSpace3 (bentSlope_lipschitz hM hDψ_lip 0)
      (hq_m 0).1 k
    have hb1 := lpNorm_mul_real_le zero_le_one (bentSlope_cont hψ_cd 1).aestronglyMeasurable
      (Eventually.of_forall (bentSlope_bd hDψ_bd 1)) (memLp_piLp_apply (hDq_m 1).1 k)
    have hb2 := memLp_lineDeriv_mul isOpen_halfSpace3 (bentSlope_lipschitz hM hDψ_lip 1)
      (hq_m 1).1 k
    refine ⟨((memLp_piLp_apply (hDq_m 2).1 k).sub (ha1.1.add ha2.1)).sub (hb1.1.add hb2.1), ?_⟩
    have htri := (lpNorm_sub_le hq.le ((memLp_piLp_apply (hDq_m 2).1 k).sub (ha1.1.add ha2.1))
        (hb1.1.add hb2.1)).trans
      (add_le_add ((lpNorm_sub_le hq.le (memLp_piLp_apply (hDq_m 2).1 k) (ha1.1.add ha2.1)).trans
        (add_le_add le_rfl (lpNorm_add_le hq.le ha1.1 ha2.1)))
        (lpNorm_add_le hq.le hb1.1 hb2.1))
    have ha2' : lpNorm (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 0) x
        (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) *
        bentPullbackQ z Q ψ η v' 0 x) (pQ q) μHs ≤ M_lip * Bz * lpNorm v' (pQ q) μD := by
      have h1 : lpNorm (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 0) x
          (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) *
          bentPullbackQ z Q ψ η v' 0 x) (pQ q) μHs ≤
          M_lip * lpNorm (bentPullbackQ z Q ψ η v' 0) (pQ q) μHs := ha2.2
      exact h1.trans ((mul_le_mul_of_nonneg_left (hq_m 0).2 hM.le).trans_eq (by ring))
    have hb2' : lpNorm (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 1) x
        (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) *
        bentPullbackQ z Q ψ η v' 1 x) (pQ q) μHs ≤ M_lip * Bz * lpNorm v' (pQ q) μD := by
      have h1 : lpNorm (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 1) x
          (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) *
          bentPullbackQ z Q ψ η v' 1 x) (pQ q) μHs ≤
          M_lip * lpNorm (bentPullbackQ z Q ψ η v' 1) (pQ q) μHs := hb2.2
      exact h1.trans ((mul_le_mul_of_nonneg_left (hq_m 1).2 hM.le).trans_eq (by ring))
    change lpNorm ((fun x ↦ bentPullbackDq z Q ψ η v' Dv' 2 x k) -
        ((fun x ↦ (bentSlope ψ 0 x : ℂ) * bentPullbackDq z Q ψ η v' Dv' 0 x k) +
          (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 0) x (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) *
            bentPullbackQ z Q ψ η v' 0 x)) -
        ((fun x ↦ (bentSlope ψ 1 x : ℂ) * bentPullbackDq z Q ψ η v' Dv' 1 x k) +
          (fun x ↦ ((lineDeriv ℝ (bentSlope ψ 1) x (EuclideanSpace.single k (1 : ℝ)) : ℝ) : ℂ) *
            bentPullbackQ z Q ψ η v' 1 x))) (pQ q) μHs ≤ _
    have hMB_nonneg : 0 ≤ M_lip * Bz := by positivity
    nlinarith [htri, ha1.2, hb1.2, ha2', hb2', (hDq_m 0).2 k, (hDq_m 1).2 k, (hDq_m 2).2 k,
      hMB_nonneg, hDv0]
  have hDGt : MemLp (bentPullbackDG z Q ψ η v' Dv') (pQ q) μHs ∧
      lpNorm (bentPullbackDG z Q ψ η v' Dv') (pQ q) μHs ≤
        C * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
    refine ⟨memLp_piLp_iff.mpr fun k ↦ (hDG_k k).1, ?_⟩
    have hsum := (lpNorm_piLp_le_sum hq.le fun k ↦ (hDG_k k).1).trans
      (Finset.sum_le_sum fun k _ ↦ (hDG_k k).2)
    have hC_ge : 3 * (18 * Bz + 2 * M_lip * Bz) ≤ C := by dsimp only [C]; nlinarith
    have hsum' : ∑ _k : Fin 3, (18 * Bz + 2 * M_lip * Bz) *
        (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) =
        3 * (18 * Bz + 2 * M_lip * Bz) * (lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
      simp; ring
    exact hsum.trans (hsum'.le.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity)))
  have hFt : MemLp (bentPullbackF z Q ψ η g' v' Dv') (pQ q) μHs ∧
      lpNorm (bentPullbackF z Q ψ η g' v' Dv') (pQ q) μHs ≤
        C * (lpNorm g' (pQ q) μD + lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
    have h1 := chartF_memLp_pullback hD hψ_cd hmatch hK_sub hηg.1
      (fun x hx ↦ by simp [hnotK_η hx])
    have h2j (j : Fin 3) := lpNorm_mul_real_le hBη_pos.le
      (hη.partialDerivReal j).2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall (hBη1 j)) (memLp_piLp_apply hDv' j)
    have h2_d : MemLp (fun x ↦ ∑ j : Fin 3, Dv' x j * (partialDerivReal j η x : ℂ)) (pQ q) μD :=
      memLp_finsetSum Finset.univ fun j _ ↦
        MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring) (h2j j).1
    have h2_dn : lpNorm (fun x ↦ ∑ j : Fin 3, Dv' x j * (partialDerivReal j η x : ℂ))
        (pQ q) μD ≤ 3 * Bz * lpNorm Dv' (pQ q) μD := by
      have hs := lpNorm_sum_le hq.le
        (f := fun j x ↦ Dv' x j * (partialDerivReal j η x : ℂ)) fun j ↦
          MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring) (h2j j).1
      refine hs.trans ((Finset.sum_le_sum (g := fun _ ↦ Bz * lpNorm Dv' (pQ q) μD) fun j _ ↦
        ?_).trans_eq (by simp; ring))
      rw [lpNorm_congr_ae (Eventually.of_forall fun x ↦ mul_comm (Dv' x j) _)]
      exact (h2j j).2.trans ((mul_le_mul_of_nonneg_left (lpNorm_piLp_apply_le hDv' j)
        hBη_pos.le).trans (mul_le_mul_of_nonneg_right hBη_le hDv0))
    have h2 := chartF_memLp_pullback hD hψ_cd hmatch hK_sub h2_d
      (fun x hx ↦ by simp_rw [hnotK_dη hx]; simp)
    have hbase := ((h1.1.sub h2.1).sub (memLp_piLp_apply (hDq_m 0).1 0)).sub
      (memLp_piLp_apply (hDq_m 1).1 1)
    refine ⟨hbase.sub (hDG_k 2).1, ?_⟩
    have htri := (lpNorm_sub_le hq.le hbase (hDG_k 2).1).trans
      (add_le_add ((lpNorm_sub_le hq.le ((h1.1.sub h2.1).sub (memLp_piLp_apply (hDq_m 0).1 0))
          (memLp_piLp_apply (hDq_m 1).1 1)).trans
        (add_le_add ((lpNorm_sub_le hq.le (h1.1.sub h2.1) (memLp_piLp_apply (hDq_m 0).1 0)).trans
          (add_le_add (lpNorm_sub_le hq.le h1.1 h2.1) le_rfl)) le_rfl)) le_rfl)
    have h1n : lpNorm (fun u ↦ (η (chartF z Q ψ u) : ℂ) * g' (chartF z Q ψ u)) (pQ q) μHs ≤
        Bz * lpNorm g' (pQ q) μD := by
      rw [h1.2]; exact hηg.2.trans (mul_le_mul_of_nonneg_right hBη_le hg0)
    have h2n : lpNorm (fun u ↦ ∑ j : Fin 3, Dv' (chartF z Q ψ u) j *
        (partialDerivReal j η (chartF z Q ψ u) : ℂ)) (pQ q) μHs ≤
        3 * Bz * lpNorm Dv' (pQ q) μD := by rw [h2.2]; exact h2_dn
    have hC_ge : 34 * Bz + 2 * M_lip * Bz ≤ C := by dsimp only [C]; nlinarith
    have hsum_bd : lpNorm (bentPullbackF z Q ψ η g' v' Dv') (pQ q) μHs ≤
        (34 * Bz + 2 * M_lip * Bz) *
          (lpNorm g' (pQ q) μD + lpNorm v' (pQ q) μD + lpNorm Dv' (pQ q) μD) := by
      change lpNorm ((fun u ↦ (η (chartF z Q ψ u) : ℂ) * g' (chartF z Q ψ u)) -
          (fun u ↦ ∑ j : Fin 3, Dv' (chartF z Q ψ u) j *
            (partialDerivReal j η (chartF z Q ψ u) : ℂ)) -
          (fun u ↦ bentPullbackDq z Q ψ η v' Dv' 0 u 0) -
          (fun u ↦ bentPullbackDq z Q ψ η v' Dv' 1 u 1) -
          (fun u ↦ bentPullbackDG z Q ψ η v' Dv' u 2)) (pQ q) μHs ≤ _
      nlinarith [htri, h1n, h2n, (hDq_m 0).2 0, (hDq_m 1).2 1, (hDG_k 2).2, hBz_pos, hM]
    exact hsum_bd.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  have hDw_bd : lpNorm Dw' (pQ q) μD ≤
      12 * lpNorm (bentPullbackDv z Q ψ η v' Dv') (pQ q) μHs := by
    have hDw_pt (j : Fin 3) (u : Euclid3) :
        ‖Dw' (chartF z Q ψ u) j‖ ≤ 4 * ‖bentPullbackDv z Q ψ η v' Dv' u‖ := by
      have hdot := orthogonal_dot_complex Q (fun r ↦ Dw' (chartF z Q ψ u) r)
        (fun r ↦ if r = j then 1 else 0)
      have hL : ∑ r : Fin 3, Dw' (chartF z Q ψ u) r * (if r = j then (1 : ℂ) else 0) =
          Dw' (chartF z Q ψ u) j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr; simp [hr]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hR_e (m : Fin 3) :
          ∑ r : Fin 3, (Q (e3 m) r : ℂ) * (if r = j then (1 : ℂ) else 0) = (Q (e3 m) j : ℂ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr; simp [hr]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hL] at hdot; simp_rw [hR_e] at hdot
      have h2 : bentPullbackDv z Q ψ η v' Dv' u 2 =
          ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw' (chartF z Q ψ u) r := by
        rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]; simp [Dw']
      have h0 : bentPullbackDv z Q ψ η v' Dv' u 0 =
          ∑ r : Fin 3, (Q (e3 0) r : ℂ) * Dw' (chartF z Q ψ u) r +
          (bentSlope ψ 0 u : ℂ) * ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw' (chartF z Q ψ u) r := by
        rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]
        simp only [Dw', map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; push_cast; ring
      have h1 : bentPullbackDv z Q ψ η v' Dv' u 1 =
          ∑ r : Fin 3, (Q (e3 1) r : ℂ) * Dw' (chartF z Q ψ u) r +
          (bentSlope ψ 1 u : ℂ) * ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw' (chartF z Q ψ u) r := by
        rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]
        simp only [Dw', map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; push_cast; ring
      have hrot2 : ∑ r : Fin 3, (Q (e3 2) r : ℂ) * Dw' (chartF z Q ψ u) r =
          bentPullbackDv z Q ψ η v' Dv' u 2 := h2.symm
      have hrot0 : ∑ r : Fin 3, (Q (e3 0) r : ℂ) * Dw' (chartF z Q ψ u) r =
          bentPullbackDv z Q ψ η v' Dv' u 0 -
            (bentSlope ψ 0 u : ℂ) * bentPullbackDv z Q ψ η v' Dv' u 2 := by
        rw [h0, ← h2]; ring
      have hrot1 : ∑ r : Fin 3, (Q (e3 1) r : ℂ) * Dw' (chartF z Q ψ u) r =
          bentPullbackDv z Q ψ η v' Dv' u 1 -
            (bentSlope ψ 1 u : ℂ) * bentPullbackDv z Q ψ η v' Dv' u 2 := by
        rw [h1, ← h2]; ring
      have hn_k (k : Fin 3) : ‖bentPullbackDv z Q ψ η v' Dv' u k‖ ≤
          ‖bentPullbackDv z Q ψ η v' Dv' u‖ := PiLp.norm_apply_le _ k
      have hb0 : ‖bentPullbackDv z Q ψ η v' Dv' u 0 -
          (bentSlope ψ 0 u : ℂ) * bentPullbackDv z Q ψ η v' Dv' u 2‖ ≤
          2 * ‖bentPullbackDv z Q ψ η v' Dv' u‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul (bentSlope_bd hDψ_bd 0 u) (hn_k 2) (norm_nonneg _) zero_le_one
        linarith [hn_k 0]
      have hb1 : ‖bentPullbackDv z Q ψ η v' Dv' u 1 -
          (bentSlope ψ 1 u : ℂ) * bentPullbackDv z Q ψ η v' Dv' u 2‖ ≤
          2 * ‖bentPullbackDv z Q ψ η v' Dv' u‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul (bentSlope_bd hDψ_bd 1 u) (hn_k 2) (norm_nonneg _) zero_le_one
        linarith [hn_k 1]
      have hsumQ := orthogonal_col_abs_sum_le Q j
      rw [hdot, Fin.sum_univ_three, hrot0, hrot1, hrot2]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm0 := mul_le_mul_of_nonneg_left hb0 (abs_nonneg (Q (e3 0) j))
      have hm1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg (Q (e3 1) j))
      have hm2 := mul_le_mul_of_nonneg_left (hn_k 2) (abs_nonneg (Q (e3 2) j))
      nlinarith [norm_nonneg (bentPullbackDv z Q ψ η v' Dv' u), abs_nonneg (Q (e3 2) j)]
    have hj_le (j : Fin 3) : lpNorm (fun x ↦ Dw' x j) (pQ q) μD ≤
        4 * lpNorm (bentPullbackDv z Q ψ η v' Dv') (pQ q) μHs := by
      rw [← (hDw_pb j).2, lpNorm, lpNorm]
      have hle : eLpNorm (fun u ↦ Dw' (chartF z Q ψ u) j) (pQ q) μHs ≤
          ENNReal.ofReal 4 * eLpNorm (bentPullbackDv z Q ψ η v' Dv') (pQ q) μHs := by
        refine (eLpNorm_mono_ae (hDw_pb j).1.aestronglyMeasurable
          (Eventually.of_forall fun u ↦ ?_)).trans
          ((eLpNorm_const_smul_le (c := (4 : ℝ)) (f := bentPullbackDv z Q ψ η v' Dv')).trans_eq ?_)
        · simpa [norm_smul] using hDw_pt j u
        · simp [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 4)]
      rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDvt_m.eLpNorm_ne_top) hle
    exact (lpNorm_piLp_le_sum hq.le hDw_j).trans
      ((Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq (by simp; ring))
  exact ⟨hvt_pb.1, hDvt_m, hFt.1, hGt.1, hDGt.1, fun m ↦ ⟨(hq_m m).1, (hDq_m m).1⟩,
    hFt.2, hGt.2, hDGt.2, hvt_pb.2.symm, hDw_bd⟩

private lemma bentPullback_weak_eq {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3}
    {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ →
      (z + Q y ∈ truncatedDomain Ω R ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv)
    (hg : MemLp g (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hv : MemLp v (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (pQ q) (volume.restrict (truncatedDomain Ω R))) :
    IsBentHalfSpaceNeumann ψ lam
      (bentPullbackF z Q ψ η g v Dv) (bentPullbackG z Q ψ η v)
      (bentPullbackDG z Q ψ η v Dv)
      (bentPullbackV z Q ψ η v) (bentPullbackDv z Q ψ η v Dv) := by
  let ΩR := truncatedDomain Ω R
  let μΩ := volume.restrict ΩR
  have hΩR_open : IsOpen ΩR := by
    obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
    exact hbdry.isOpen
  have hK_cl : IsClosed (tsupport η) := isClosed_tsupport η
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  obtain ⟨Bη, hBη_pos, hBη0, hBη1, Kη, hη_lip⟩ :=
    smooth_lipschitz_bound ⟨hη.1, hη.2.1, fun _ _ ↦ trivial⟩
  let ζ (m : Fin 3) : Euclid3 → ℝ := fun x ↦ ∑ j : Fin 3, Q (e3 m) j * partialDerivReal j η x
  have hζ_s (m : Fin 3) := (zeta_smooth_and_tsupport Q hη m).1
  have hζ_ts (m : Fin 3) := (zeta_smooth_and_tsupport Q hη m).2
  choose Bζ hBζ_pos hBζ0 hBζ1 Kζ hζ_lip using fun m : Fin 3 ↦
    smooth_lipschitz_bound ⟨(hζ_s m).1, (hζ_s m).2.1, fun _ _ ↦ trivial⟩
  have hnotK_η {x : Euclid3} (hx : x ∉ tsupport η) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hnotK_dη {x : Euclid3} (hx : x ∉ tsupport η) (j : Fin 3) : partialDerivReal j η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset j η hm)
  have hnotK_ζ {x : Euclid3} (hx : x ∉ tsupport η) (m : Fin 3) : ζ m x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hζ_ts m hm)
  have hnotK_dζ {x : Euclid3} (hx : x ∉ tsupport η) (m j : Fin 3) :
      partialDerivReal j (ζ m) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (hζ_ts m (tsupport_partialDerivReal_subset j (ζ m) hm))
  have hmul_wk {a : Euclid3 → ℝ} {Ka : ℝ≥0} (ha_lip : LipschitzWith Ka a) (ha_cd : ContDiff ℝ ∞ a) :
      HasWeakGradScalarOn ΩR (fun x ↦ (a x : ℂ) * v x)
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
          (a x : ℂ) * Dv x k + v x * (partialDerivReal k a x : ℂ)) := fun k ↦ by
    have hprod := hasComplexWeakDeriv_lipschitz_mul_on hΩR_open ha_lip (hsol.hasWeakGrad k)
    have hld (x : Euclid3) : lineDeriv ℝ a x (e3 k) = partialDerivReal k a x :=
      ((ha_cd.differentiable (by simp)).differentiableAt (x := x)).lineDeriv_eq_fderiv
    have hre_eq (x : Euclid3) :
        ((a x : ℂ) * Dv x k + ((lineDeriv ℝ a x (e3 k) : ℝ) : ℂ) * v x).re =
          ((a x : ℂ) * Dv x k + v x * (partialDerivReal k a x : ℂ)).re := by
      rw [hld, mul_comm (v x)]
    have him_eq (x : Euclid3) :
        ((a x : ℂ) * Dv x k + ((lineDeriv ℝ a x (e3 k) : ℝ) : ℂ) * v x).im =
          ((a x : ℂ) * Dv x k + v x * (partialDerivReal k a x : ℂ)).im := by
      rw [hld, mul_comm (v x)]
    exact ⟨⟨hprod.1.1, LocallyIntegrableOn.congr (Eventually.of_forall hre_eq) hprod.1.2.1,
        fun φ hφ ↦ (hprod.1.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
          (Eventually.of_forall fun x ↦ by dsimp only; rw [hre_eq x])))⟩,
      ⟨hprod.2.1, LocallyIntegrableOn.congr (Eventually.of_forall him_eq) hprod.2.2.1,
        fun φ hφ ↦ (hprod.2.2.2 φ hφ).trans (congrArg _ (integral_congr_ae
          (Eventually.of_forall fun x ↦ by dsimp only; rw [him_eq x])))⟩⟩
  have hvt_wk : HasWeakGradScalarOn halfSpace3 (bentPullbackV z Q ψ η v)
      (bentPullbackDv z Q ψ η v Dv) :=
    hasWeakGrad_pullback_chartF hΩR_open hψ_cd hDψ_bd hmatch hK_cl hK_sub (hmul_wk hη_lip hη.2.1)
      (fun x hx ↦ by rw [hnotK_η hx]; simp)
      (fun x hx ↦ by
        ext j
        change (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ) = 0
        rw [hnotK_η hx, hnotK_dη hx j]; simp)
  have hq_wk (m : Fin 3) :
      HasWeakGradScalarOn halfSpace3 (bentPullbackQ z Q ψ η v m)
        (bentPullbackDq z Q ψ η v Dv m) := by
    have h1 := hasWeakGrad_pullback_chartF hΩR_open hψ_cd hDψ_bd hmatch hK_cl hK_sub
      (hmul_wk (hζ_lip m) (hζ_s m).2.1)
      (fun x hx ↦ by change (ζ m x : ℂ) * v x = 0; rw [hnotK_ζ hx m]; simp)
      (fun x hx ↦ by
        ext j; change (ζ m x : ℂ) * Dv x j + v x * (partialDerivReal j (ζ m) x : ℂ) = 0
        rw [hnotK_ζ hx m, hnotK_dζ hx m j]; simp)
    have hq_eq (u : Euclid3) : bentPullbackQ z Q ψ η v m u =
        (ζ m (chartF z Q ψ u) : ℂ) * v (chartF z Q ψ u) := by
      dsimp only [bentPullbackQ, ζ]; push_cast; ring
    intro k
    exact ⟨⟨LocallyIntegrableOn.congr
          (Eventually.of_forall fun u ↦ congrArg Complex.re (hq_eq u).symm)
          (h1 k).1.1, (h1 k).1.2.1, fun φ hφ ↦
        (integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only; rw [hq_eq u])).trans ((h1 k).1.2.2 φ hφ)⟩,
      ⟨LocallyIntegrableOn.congr
          (Eventually.of_forall fun u ↦ congrArg Complex.im (hq_eq u).symm)
          (h1 k).2.1, (h1 k).2.2.1, fun φ hφ ↦
        (integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only; rw [hq_eq u])).trans ((h1 k).2.2.2 φ hφ)⟩⟩
  have hG_wk : HasWeakGradScalarOn halfSpace3 (bentPullbackG z Q ψ η v)
      (bentPullbackDG z Q ψ η v Dv) := fun k ↦
    ((hq_wk 2 k).sub (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3
      (bentSlope_lipschitz hM hDψ_lip 0) (hq_wk 0 k))).sub
      (hasComplexWeakDeriv_lipschitz_mul_on isOpen_halfSpace3
        (bentSlope_lipschitz hM hDψ_lip 1) (hq_wk 1 k))
  obtain ⟨_, _, hmem_all⟩ := bentPullback_memLp_and_bounds hΩR_open hq hρ hM hψ_cd hDψ_bd hDψ_lip
    hmatch hη
  obtain ⟨hvt_m, hDvt_m, hFt_m, hGt_m, hDGt_m, hqm, _, _, _, _, _⟩ := hmem_all g v Dv hg hv hDv
  refine ⟨hvt_wk, hG_wk, fun φ hφ ↦ ?_⟩
  let χ : Euclid3 → ℝ := fun x ↦ η x * φ (chartFinv z Q ψ x)
  have hFinv_cd1 : ContDiff ℝ 1 (chartFinv z Q ψ) :=
    contDiff_one_iff_fderiv.mpr
      ⟨fun x ↦ (hasFDerivAt_chartFinv z Q hψ_cd x).differentiableAt,
        by
          let L_tan : Euclid3 →L[ℝ] Euc2 :=
            (WithLp.sndL 2 ℝ ℝ Euc2).comp tsEuc3ToProd.toContinuousLinearMap
          have hfd : fderiv ℝ (chartFinv z Q ψ) = fun x ↦
              ((ContinuousLinearMap.id ℝ Euclid3 -
                ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp L_tan).smulRight
                  (e3 2)).comp Q.symm.toContinuousLinearMap) :=
            funext fun x ↦ (hasFDerivAt_chartFinv z Q hψ_cd x).fderiv
          rw [hfd]
          have h1 : Continuous (fun x : Euclid3 ↦
              fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))) :=
            (hψ_cd.continuous_fderiv one_ne_zero).comp
              ((tanCLM.continuous.congr tanCLM_apply).comp
                (Q.symm.continuous.comp (continuous_id.sub continuous_const)))
          have h2 : Continuous (fun x : Euclid3 ↦
              (fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp L_tan) :=
            (ContinuousLinearMap.compL ℝ Euclid3 Euc2 ℝ).flip L_tan |>.continuous.comp h1
          have h3 : Continuous (fun x : Euclid3 ↦
              ((fderiv ℝ ψ (tangentialCoord (Q.symm (x - z)))).comp L_tan).smulRight (e3 2)) :=
            (ContinuousLinearMap.smulRightL ℝ Euclid3 Euclid3).flip (e3 2) |>.continuous.comp h2
          exact (ContinuousLinearMap.compL ℝ Euclid3 Euclid3 Euclid3).flip
            Q.symm.toContinuousLinearMap |>.continuous.comp (continuous_const.sub h3)⟩
  have hχ_cd1 : ContDiff ℝ 1 χ :=
    (hη.2.1.of_le (by simp)).mul ((hφ.2.1.of_le (by simp)).comp hFinv_cd1)
  have hχ_cs : HasCompactSupport χ := hη.1.mul_right
  let ψ_t : Euclid3 → ℂ := fun x ↦ (χ x : ℂ)
  let Dψ_t : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (partialDerivReal j χ x : ℂ)
  have hψ_wk : HasWeakGradScalarOn ΩR ψ_t Dψ_t := by
    have hψ_cd1 : ContDiff ℝ 1 ψ_t := Complex.ofRealCLM.contDiff.comp hχ_cd1
    have hfd_c : HasWeakFDerivOn (volume : Measure Euclid3) ⟨ΩR, hΩR_open⟩ ψ_t (fderiv ℝ ψ_t) :=
      hasWeakFDerivOn_of_differentiableOn
        ((hψ_cd1.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
          hΩR_open.measurableSet)
        fun x _ ↦ hψ_cd1.differentiable one_ne_zero x
    have hgrad := hasWeakGradScalarOn_of_hasWeakFDerivOn hΩR_open hfd_c
    have hval (j : Fin 3) (x : Euclid3) : fderiv ℝ ψ_t x (e3 j) = (partialDerivReal j χ x : ℂ) := by
      have hd := (hχ_cd1.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (Complex.ofRealCLM ∘ χ) x (e3 j) = (partialDerivReal j χ x : ℂ)
      rw [(Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv]
      simp [partialDerivReal_apply]
    intro j
    exact ⟨⟨(hgrad j).1.1,
        LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.re (hval j x))
          (hgrad j).1.2.1,
        fun θ hθ ↦ ((hgrad j).1.2.2 θ hθ).trans (congrArg _ (integral_congr_ae
          (Eventually.of_forall fun x ↦ by dsimp only; rw [hval j x])))⟩,
      ⟨(hgrad j).2.1,
        LocallyIntegrableOn.congr (Eventually.of_forall fun x ↦ congrArg Complex.im (hval j x))
          (hgrad j).2.2.1,
        fun θ hθ ↦ ((hgrad j).2.2.2 θ hθ).trans (congrArg _ (integral_congr_ae
          (Eventually.of_forall fun x ↦ by dsimp only; rw [hval j x])))⟩⟩
  have hψ_m : MemLp ψ_t (pQ (q / (q - 1))) μΩ :=
    (Complex.ofRealCLM.comp_memLp'
      (hχ_cd1.continuous.memLp_of_hasCompactSupport hχ_cs)).mono_measure Measure.restrict_le_self
  have hDψ_m : MemLp Dψ_t (pQ (q / (q - 1))) μΩ :=
    memLp_piLp_iff.mpr fun j ↦ by
      have hcont : Continuous (partialDerivReal j χ) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
          (hχ_cd1.continuous_fderiv one_ne_zero)
      have hcs : HasCompactSupport (partialDerivReal j χ) :=
        HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun x hx ↦ by
          by_contra hnot
          have hev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have h0 : partialDerivReal j χ x = 0 := by
            rw [partialDerivReal_apply, hev.fderiv_eq]; simp
          exact hx h0
      exact (Complex.ofRealCLM.comp_memLp'
        (hcont.memLp_of_hasCompactSupport hcs)).mono_measure Measure.restrict_le_self
  have htest := isTruncatedNeumannResolvent_test_w1p hΩ hR hcompl hq hsol hg hv hDv
    hψ_wk hψ_m hDψ_m
  have hd_χ (j : Fin 3) (x : Euclid3) :
      partialDerivReal j χ x = partialDerivReal j η x * φ (chartFinv z Q ψ x) +
        η x * ((fderiv ℝ φ (chartFinv z Q ψ x)) ((fderiv ℝ (chartFinv z Q ψ) x) (e3 j))) := by
    have hd1 := (hη.2.1.differentiable (by simp) x).hasFDerivAt
    have hd2 : HasFDerivAt (fun y ↦ φ (chartFinv z Q ψ y))
        ((fderiv ℝ φ (chartFinv z Q ψ x)).comp (fderiv ℝ (chartFinv z Q ψ) x)) x :=
      (hφ.2.1.differentiable (by simp) _).hasFDerivAt.comp x
        (hFinv_cd1.differentiable one_ne_zero x).hasFDerivAt
    rw [partialDerivReal_apply, (hd1.fun_mul hd2).fderiv]
    simp [partialDerivReal_apply]; ring
  have htest_hs : ∫ u in halfSpace3,
      ((lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
        ∑ j : Fin 3, Dv (chartF z Q ψ u) j *
          ((partialDerivReal j η (chartF z Q ψ u) * φ u +
            η (chartF z Q ψ u) * ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ)
              (chartF z Q ψ u)) (e3 j))) : ℝ) : ℂ)) =
      ∫ u in halfSpace3, (η (chartF z Q ψ u) : ℂ) * g (chartF z Q ψ u) * (φ u : ℂ) := by
    have hL := chartF_integral_eq hΩR_open hψ_cd hmatch hK_sub
      (f := fun x ↦ (lam : ℂ) * v x * ψ_t x + ∑ j : Fin 3, Dv x j * Dψ_t x j) fun x hx ↦ by
        have h0 : χ x = 0 := by simp [χ, hnotK_η hx]
        have hd0 (j : Fin 3) : partialDerivReal j χ x = 0 := by
          rw [hd_χ, hnotK_η hx, hnotK_dη hx j]; simp
        dsimp only [ψ_t, Dψ_t, WithLp.ofLp_toLp]
        simp_rw [hd0]
        simp [h0]
    have hR' := chartF_integral_eq hΩR_open hψ_cd hmatch hK_sub
      (f := fun x ↦ g x * ψ_t x) fun x hx ↦ by simp [ψ_t, χ, hnotK_η hx]
    dsimp only at htest
    rw [← hL, ← hR'] at htest
    calc _ = ∫ u in halfSpace3, ((lam : ℂ) * v (chartF z Q ψ u) * ψ_t (chartF z Q ψ u) +
              ∑ j : Fin 3, Dv (chartF z Q ψ u) j * Dψ_t (chartF z Q ψ u) j) := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [bentPullbackV, ψ_t, Dψ_t, WithLp.ofLp_toLp]
          simp_rw [hd_χ]
          dsimp only [χ]
          simp_rw [chartFinv_chartF]; push_cast; ring
      _ = ∫ u in halfSpace3, g (chartF z Q ψ u) * ψ_t (chartF z Q ψ u) := htest
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [ψ_t, χ]; rw [chartFinv_chartF]; push_cast; ring
  have hdφ_rot (u : Euclid3) (m : Fin 3) :
      ∑ j : Fin 3, (Q (e3 m) j : ℂ) *
        (((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (e3 j)) : ℝ) : ℂ) =
      (partialDerivReal m φ u : ℂ) -
        ((match m with | 0 => bentSlope ψ 0 u | 1 => bentSlope ψ 1 u | 2 => 0 : ℝ) : ℂ) *
          (partialDerivReal 2 φ u : ℂ) := by
    have hreal : ∑ j : Fin 3, Q (e3 m) j *
        ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (e3 j))) =
        (fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (Q (e3 m))) := by
      have hQm : Q (e3 m) = ∑ j : Fin 3, Q (e3 m) j • e3 j := by
        ext j; simp [e3, Pi.single_apply]
      conv_rhs => rw [hQm, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
    have hcomp_m : (fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (Q (e3 m)) =
        e3 m - (match m with
          | 0 => bentSlope ψ 0 u
          | 1 => bentSlope ψ 1 u
          | 2 => 0) • e3 2 := by
      rw [(hasFDerivAt_chartFinv z Q hψ_cd (chartF z Q ψ u)).fderiv]
      change Q.symm (Q (e3 m)) -
        (fderiv ℝ ψ (tangentialCoord (Q.symm (chartF z Q ψ u - z)))
          (tangentialCoord (Q.symm (Q (e3 m))))) • e3 2 = _
      have htan_eq : tangentialCoord (Q.symm (chartF z Q ψ u - z)) = tangentialCoord u := by
        change tangentialCoord (Q.symm (z + Q (u + ψ (tangentialCoord u) • e3 2) - z)) = _
        rw [add_sub_cancel_left, Q.symm_apply_apply, tangentialCoord_add_smul_e3_two]
      rw [Q.symm_apply_apply, htan_eq]; congr 2
      fin_cases m <;> dsimp only
      · have ht : tangentialCoord (e3 0) = e2 0 := by
          ext α; fin_cases α <;> simp [tangentialCoord_apply, e3, e2]
        change fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 0)) = bentSlope ψ 0 u
        rw [ht]; rfl
      · have ht : tangentialCoord (e3 1) = e2 1 := by
          ext α; fin_cases α <;> simp [tangentialCoord_apply, e3, e2]
        change fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 1)) = bentSlope ψ 1 u
        rw [ht]; rfl
      · have ht : tangentialCoord (e3 2) = 0 := by
          ext α; fin_cases α <;> simp [tangentialCoord_apply, e3]
        change fderiv ℝ ψ (tangentialCoord u) (tangentialCoord (e3 2)) = 0
        rw [ht, map_zero]
    have hcast : ∑ j : Fin 3, (Q (e3 m) j : ℂ) *
        (((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (e3 j)) : ℝ) : ℂ) =
        ((∑ j : Fin 3, Q (e3 m) j *
          ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (e3 j))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hreal, hcomp_m, map_sub, map_smul, smul_eq_mul]
    fin_cases m <;> simp [partialDerivReal_apply]
  have hpt (u : Euclid3) :
      ((lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
        ∑ k : Fin 3, bentPullbackDv z Q ψ η v Dv u k * (partialDerivReal k φ u : ℂ) +
        ∑ j : Fin 3, ∑ k : Fin 3,
          (bentCoeff ψ j k u : ℂ) * bentPullbackDv z Q ψ η v Dv u k *
            (partialDerivReal j φ u : ℂ)) -
      ((lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
        ∑ j : Fin 3, Dv (chartF z Q ψ u) j *
          ((partialDerivReal j η (chartF z Q ψ u) * φ u +
            η (chartF z Q ψ u) * ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ)
              (chartF z Q ψ u)) (e3 j))) : ℝ) : ℂ)) =
      -(∑ j : Fin 3, Dv (chartF z Q ψ u) j * (partialDerivReal j η (chartF z Q ψ u) : ℂ)) *
          (φ u : ℂ) +
        bentPullbackQ z Q ψ η v 0 u * (partialDerivReal 0 φ u : ℂ) +
        bentPullbackQ z Q ψ η v 1 u * (partialDerivReal 1 φ u : ℂ) +
        bentPullbackG z Q ψ η v u * (partialDerivReal 2 φ u : ℂ) := by
    let x := chartF z Q ψ u
    let Dw_x : Fin 3 → ℂ := fun j ↦
      (η x : ℂ) * Dv x j + v x * (partialDerivReal j η x : ℂ)
    let dφ_x : Fin 3 → ℂ := fun j ↦
      (((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) x) (e3 j)) : ℝ) : ℂ)
    have h2 : bentPullbackDv z Q ψ η v Dv u 2 = ∑ j : Fin 3, (Q (e3 2) j : ℂ) * Dw_x j := by
      rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]; simp [Dw_x, x]
    have h0 : bentPullbackDv z Q ψ η v Dv u 0 = ∑ j : Fin 3, (Q (e3 0) j : ℂ) * Dw_x j +
        (bentSlope ψ 0 u : ℂ) * ∑ j : Fin 3, (Q (e3 2) j : ℂ) * Dw_x j := by
      rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]
      simp only [Dw_x, x, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; push_cast; ring
    have h1 : bentPullbackDv z Q ψ η v Dv u 1 = ∑ j : Fin 3, (Q (e3 1) j : ℂ) * Dw_x j +
        (bentSlope ψ 1 u : ℂ) * ∑ j : Fin 3, (Q (e3 2) j : ℂ) * Dw_x j := by
      rw [bentPullbackDv_apply, fderiv_chartF_e3 z Q hψ_cd]
      simp only [Dw_x, x, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]; push_cast; ring
    have hr2 : ∑ j : Fin 3, (Q (e3 2) j : ℂ) * Dw_x j = bentPullbackDv z Q ψ η v Dv u 2 := h2.symm
    have hr0 : ∑ j : Fin 3, (Q (e3 0) j : ℂ) * Dw_x j =
        bentPullbackDv z Q ψ η v Dv u 0 -
          (bentSlope ψ 0 u : ℂ) * bentPullbackDv z Q ψ η v Dv u 2 := by
      rw [h0, ← h2]; ring
    have hr1 : ∑ j : Fin 3, (Q (e3 1) j : ℂ) * Dw_x j =
        bentPullbackDv z Q ψ η v Dv u 1 -
          (bentSlope ψ 1 u : ℂ) * bentPullbackDv z Q ψ η v Dv u 2 := by
      rw [h1, ← h2]; ring
    have hdot1 : ∑ j : Fin 3, Dw_x j * dφ_x j =
        ∑ k : Fin 3, bentPullbackDv z Q ψ η v Dv u k * (partialDerivReal k φ u : ℂ) +
        ∑ j : Fin 3, ∑ k : Fin 3,
          (bentCoeff ψ j k u : ℂ) * bentPullbackDv z Q ψ η v Dv u k *
            (partialDerivReal j φ u : ℂ) := by
      rw [orthogonal_dot_complex Q Dw_x dφ_x]
      have h00 : bentCoeff ψ 0 0 u = 0 := rfl
      have h01 : bentCoeff ψ 0 1 u = 0 := rfl
      have h02 : bentCoeff ψ 0 2 u = -bentSlope ψ 0 u := rfl
      have h10 : bentCoeff ψ 1 0 u = 0 := rfl
      have h11 : bentCoeff ψ 1 1 u = 0 := rfl
      have h12 : bentCoeff ψ 1 2 u = -bentSlope ψ 1 u := rfl
      have h20 : bentCoeff ψ 2 0 u = -bentSlope ψ 0 u := rfl
      have h21 : bentCoeff ψ 2 1 u = -bentSlope ψ 1 u := rfl
      have h22 : bentCoeff ψ 2 2 u = (bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2 := rfl
      have hterm (m : Fin 3) :
          (∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * Dw_x j) *
            (∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * dφ_x j) =
          (∑ j : Fin 3, (Q (e3 m) j : ℂ) * Dw_x j) *
            (∑ j : Fin 3, (Q (e3 m) j : ℂ) *
              (((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) (chartF z Q ψ u)) (e3 j)) : ℝ) : ℂ)) :=
        rfl
      simp_rw [hterm]
      conv_lhs => rw [Fin.sum_univ_three]
      rw [hr0, hr1, hr2, hdφ_rot u 0, hdφ_rot u 1, hdφ_rot u 2]
      simp only [Fin.sum_univ_three, Fin.isValue, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      push_cast; ring
    have hdot2 : ∑ j : Fin 3, (v x * (partialDerivReal j η x : ℂ)) * dφ_x j =
        bentPullbackQ z Q ψ η v 0 u * (partialDerivReal 0 φ u : ℂ) +
        bentPullbackQ z Q ψ η v 1 u * (partialDerivReal 1 φ u : ℂ) +
        bentPullbackG z Q ψ η v u * (partialDerivReal 2 φ u : ℂ) := by
      rw [orthogonal_dot_complex Q (fun j ↦ v x * (partialDerivReal j η x : ℂ)) dφ_x]
      have hqm' (m : Fin 3) :
          ∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) *
            (v x * (partialDerivReal j η x : ℂ)) =
          bentPullbackQ z Q ψ η v m u := by
        dsimp only [bentPullbackQ]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdφ' (m : Fin 3) :
          ∑ j : Fin 3, (Q (EuclideanSpace.single m (1 : ℝ)) j : ℂ) * dφ_x j =
          (partialDerivReal m φ u : ℂ) -
            ((match m with | 0 => bentSlope ψ 0 u | 1 => bentSlope ψ 1 u | 2 => 0 : ℝ) : ℂ) *
              (partialDerivReal 2 φ u : ℂ) := hdφ_rot u m
      rw [Fin.sum_univ_three, hqm' 0, hqm' 1, hqm' 2, hdφ' 0, hdφ' 1, hdφ' 2]
      dsimp only [bentPullbackG]; push_cast; ring
    have hcomb : ∑ j : Fin 3, Dv x j *
        ((partialDerivReal j η x * φ u + η x * ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ) x)
          (e3 j))) : ℝ) : ℂ) =
        (∑ j : Fin 3, Dv x j * (partialDerivReal j η x : ℂ)) * (φ u : ℂ) +
          ∑ j : Fin 3, Dw_x j * dφ_x j -
          ∑ j : Fin 3, (v x * (partialDerivReal j η x : ℂ)) * dφ_x j := by
      simp only [Dw_x, dφ_x, Fin.sum_univ_three]; push_cast; ring
    change _ - ((lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) + _) = _
    rw [hcomb, hdot1, hdot2]; ring
  have hibp0 := integral_halfSpace_tangential_ibp hq (k := 0) (by decide)
    (hqm 0).1 (memLp_piLp_apply (hqm 0).2 0) (hq_wk 0 0) hφ
  have hibp1 := integral_halfSpace_tangential_ibp hq (k := 1) (by decide)
    (hqm 1).1 (memLp_piLp_apply (hqm 1).2 1) (hq_wk 1 1) hφ
  have hsm_q' {χ' : Euclid3 → ℝ} (hχ' : IsSmoothCompactSupportedOn Set.univ χ') :
      MemLp (fun u ↦ (χ' u : ℂ)) (pQ (q / (q - 1))) μHs :=
    (Complex.ofRealCLM.comp_memLp'
      (hχ'.2.1.continuous.memLp_of_hasCompactSupport hχ'.1)).mono_measure Measure.restrict_le_self
  have hint_mul {f : Euclid3 → ℂ} (hf : MemLp f (pQ q) μHs) {χ' : Euclid3 → ℝ}
      (hχ' : IsSmoothCompactSupportedOn Set.univ χ') :
      Integrable (fun u ↦ f u * (χ' u : ℂ)) μHs :=
    integrable_mul_lp hq hf (hsm_q' hχ')
  have hbc_cont (j k : Fin 3) : Continuous (bentCoeff ψ j k) := by
    fin_cases j <;> fin_cases k
    · exact continuous_const
    · exact continuous_const
    · exact (bentSlope_cont hψ_cd 0).neg
    · exact continuous_const
    · exact continuous_const
    · exact (bentSlope_cont hψ_cd 1).neg
    · exact (bentSlope_cont hψ_cd 0).neg
    · exact (bentSlope_cont hψ_cd 1).neg
    · exact ((bentSlope_cont hψ_cd 0).pow 2).add ((bentSlope_cont hψ_cd 1).pow 2)
  have hbc_bd (j k : Fin 3) (u : Euclid3) : |bentCoeff ψ j k u| ≤ 2 := by
    fin_cases j <;> fin_cases k
    · change |(0 : ℝ)| ≤ 2; norm_num
    · change |(0 : ℝ)| ≤ 2; norm_num
    · change |-bentSlope ψ 0 u| ≤ 2; rw [abs_neg]; linarith [bentSlope_bd hDψ_bd 0 u]
    · change |(0 : ℝ)| ≤ 2; norm_num
    · change |(0 : ℝ)| ≤ 2; norm_num
    · change |-bentSlope ψ 1 u| ≤ 2; rw [abs_neg]; linarith [bentSlope_bd hDψ_bd 1 u]
    · change |-bentSlope ψ 0 u| ≤ 2; rw [abs_neg]; linarith [bentSlope_bd hDψ_bd 0 u]
    · change |-bentSlope ψ 1 u| ≤ 2; rw [abs_neg]; linarith [bentSlope_bd hDψ_bd 1 u]
    · change |(bentSlope ψ 0 u) ^ 2 + (bentSlope ψ 1 u) ^ 2| ≤ 2
      rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_abs (bentSlope ψ 0 u), sq_abs (bentSlope ψ 1 u),
        abs_nonneg (bentSlope ψ 0 u), abs_nonneg (bentSlope ψ 1 u),
        bentSlope_bd hDψ_bd 0 u, bentSlope_bd hDψ_bd 1 u]
  have hi_bent : Integrable (fun u ↦ (lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
      ∑ k : Fin 3, bentPullbackDv z Q ψ η v Dv u k * (partialDerivReal k φ u : ℂ) +
      ∑ j : Fin 3, ∑ k : Fin 3,
        (bentCoeff ψ j k u : ℂ) * bentPullbackDv z Q ψ η v Dv u k *
          (partialDerivReal j φ u : ℂ)) μHs := by
    have hi1 := hint_mul (hvt_m.const_mul (lam : ℂ)) hφ
    have hi2 := integrable_finsetSum Finset.univ fun k _ ↦
      hint_mul (memLp_piLp_apply hDvt_m k) (hφ.partialDerivReal k)
    have hi3 := integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        hint_mul (lpNorm_mul_real_le (by norm_num) (hbc_cont j k).aestronglyMeasurable
          (Eventually.of_forall (hbc_bd j k)) (memLp_piLp_apply hDvt_m k)).1
          (hφ.partialDerivReal j)
    exact (hi1.add hi2).add hi3
  have hi_q0 := hint_mul (hqm 0).1 (hφ.partialDerivReal 0)
  have hi_q1 := hint_mul (hqm 1).1 (hφ.partialDerivReal 1)
  have hi_G := hint_mul hGt_m (hφ.partialDerivReal 2)
  have hi_dvη : Integrable (fun u ↦ -(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
      (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ)) μHs := by
    have hm_d : MemLp (fun x ↦ ∑ j : Fin 3, Dv x j * (partialDerivReal j η x : ℂ)) (pQ q) μΩ :=
      memLp_finsetSum Finset.univ fun j _ ↦
        MemLp.ae_eq (Eventually.of_forall fun x ↦ by ring)
          (lpNorm_mul_real_le hBη_pos.le
            (hη.partialDerivReal j).2.1.continuous.aestronglyMeasurable
            (Eventually.of_forall (hBη1 j)) (memLp_piLp_apply hDv j)).1
    have hm_pb := (chartF_memLp_pullback hΩR_open hψ_cd hmatch hK_sub hm_d
      (fun x hx ↦ by simp_rw [hnotK_dη hx]; simp)).1
    exact hint_mul hm_pb.neg hφ
  have hi_diff : Integrable (fun u ↦
      -(∑ j : Fin 3, Dv (chartF z Q ψ u) j * (partialDerivReal j η (chartF z Q ψ u) : ℂ)) *
        (φ u : ℂ) +
      bentPullbackQ z Q ψ η v 0 u * (partialDerivReal 0 φ u : ℂ) +
      bentPullbackQ z Q ψ η v 1 u * (partialDerivReal 1 φ u : ℂ) +
      bentPullbackG z Q ψ η v u * (partialDerivReal 2 φ u : ℂ)) μHs :=
    ((hi_dvη.add hi_q0).add hi_q1).add hi_G
  have hi_test : Integrable (fun u ↦ (lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
      ∑ j : Fin 3, Dv (chartF z Q ψ u) j *
        ((partialDerivReal j η (chartF z Q ψ u) * φ u +
          η (chartF z Q ψ u) * ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ)
            (chartF z Q ψ u)) (e3 j))) : ℝ) : ℂ)) μHs :=
    (hi_bent.sub hi_diff).congr (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.sub_apply]; linear_combination hpt u)
  have hηg_m : MemLp (fun u ↦ (η (chartF z Q ψ u) : ℂ) * g (chartF z Q ψ u)) (pQ q) μHs :=
    (chartF_memLp_pullback hΩR_open hψ_cd hmatch hK_sub
      (lpNorm_mul_real_le hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall hBη0) hg).1 (fun x hx ↦ by simp [hnotK_η hx])).1
  have hi_ηg := hint_mul hηg_m hφ
  have hi_Dq0 := hint_mul (memLp_piLp_apply (hqm 0).2 0) hφ
  have hi_Dq1 := hint_mul (memLp_piLp_apply (hqm 1).2 1) hφ
  have hsub_int : (∫ u in halfSpace3, ((lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
        ∑ k : Fin 3, bentPullbackDv z Q ψ η v Dv u k * (partialDerivReal k φ u : ℂ) +
        ∑ j : Fin 3, ∑ k : Fin 3,
          (bentCoeff ψ j k u : ℂ) * bentPullbackDv z Q ψ η v Dv u k *
            (partialDerivReal j φ u : ℂ))) -
      (∫ u in halfSpace3, ((lam : ℂ) * bentPullbackV z Q ψ η v u * (φ u : ℂ) +
        ∑ j : Fin 3, Dv (chartF z Q ψ u) j *
          ((partialDerivReal j η (chartF z Q ψ u) * φ u +
            η (chartF z Q ψ u) * ((fderiv ℝ φ u) ((fderiv ℝ (chartFinv z Q ψ)
              (chartF z Q ψ u)) (e3 j))) : ℝ) : ℂ))) =
      (∫ u in halfSpace3, -(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
        (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ)) +
      (∫ u in halfSpace3, bentPullbackQ z Q ψ η v 0 u * (partialDerivReal 0 φ u : ℂ)) +
      (∫ u in halfSpace3, bentPullbackQ z Q ψ η v 1 u * (partialDerivReal 1 φ u : ℂ)) +
      (∫ u in halfSpace3, bentPullbackG z Q ψ η v u * (partialDerivReal 2 φ u : ℂ)) := by
    have h12 : Integrable (fun u ↦ -(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
        (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ) +
        bentPullbackQ z Q ψ η v 0 u * (partialDerivReal 0 φ u : ℂ)) μHs := hi_dvη.add hi_q0
    have h123 : Integrable (fun u ↦ (-(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
        (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ) +
        bentPullbackQ z Q ψ η v 0 u * (partialDerivReal 0 φ u : ℂ)) +
        bentPullbackQ z Q ψ η v 1 u * (partialDerivReal 1 φ u : ℂ)) μHs := h12.add hi_q1
    rw [← integral_sub hi_bent hi_test, integral_congr_ae (Eventually.of_forall hpt),
      integral_add h123 hi_G, integral_add h12 hi_q1, integral_add hi_dvη hi_q0]
  have hR_sp : ∫ u in halfSpace3, (bentPullbackF z Q ψ η g v Dv u * (φ u : ℂ) +
        bentPullbackDG z Q ψ η v Dv u 2 * (φ u : ℂ) +
        bentPullbackG z Q ψ η v u * (partialDerivReal 2 φ u : ℂ)) =
      (∫ u in halfSpace3, (η (chartF z Q ψ u) : ℂ) * g (chartF z Q ψ u) * (φ u : ℂ)) +
      (∫ u in halfSpace3, -(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
        (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ)) -
      (∫ u in halfSpace3, bentPullbackDq z Q ψ η v Dv 0 u 0 * (φ u : ℂ)) -
      (∫ u in halfSpace3, bentPullbackDq z Q ψ η v Dv 1 u 1 * (φ u : ℂ)) +
      (∫ u in halfSpace3, bentPullbackG z Q ψ η v u * (partialDerivReal 2 φ u : ℂ)) := by
    have hA : Integrable (fun u ↦ (η (chartF z Q ψ u) : ℂ) * g (chartF z Q ψ u) * (φ u : ℂ) +
        -(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
          (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ)) μHs := hi_ηg.add hi_dvη
    have hB : Integrable (fun u ↦ ((η (chartF z Q ψ u) : ℂ) * g (chartF z Q ψ u) * (φ u : ℂ) +
        -(∑ j : Fin 3, Dv (chartF z Q ψ u) j *
          (partialDerivReal j η (chartF z Q ψ u) : ℂ)) * (φ u : ℂ)) -
        bentPullbackDq z Q ψ η v Dv 0 u 0 * (φ u : ℂ)) μHs := hA.sub hi_Dq0
    have hFDG : Integrable (fun u ↦ bentPullbackF z Q ψ η g v Dv u * (φ u : ℂ) +
        bentPullbackDG z Q ψ η v Dv u 2 * (φ u : ℂ)) μHs :=
      (hint_mul hFt_m hφ).add (hint_mul (memLp_piLp_apply hDGt_m 2) hφ)
    rw [integral_add hFDG hi_G]
    congr 1
    rw [← integral_add hi_ηg hi_dvη, ← integral_sub hA hi_Dq0, ← integral_sub hB hi_Dq1]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [bentPullbackF]; ring
  rw [hR_sp]; linear_combination hsub_int + htest_hs + hibp0 + hibp1

/-- Pulling back a localized weak solution `η v` of the truncated-domain Neumann resolvent problem
via the $C^{1,1}$ chart-flattening diffeomorphism `chartF` yields a weak solution of the
bent-half-space Neumann resolvent problem `IsBentHalfSpaceNeumann` on $\mathbb{R}^3_+$, with
quantitative $L^q$ bounds on the pulled-back data and equivalence of localized $W^{1,q}$ norms. -/
theorem boundary_chart_bent_pullback {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3}
    {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ →
      (z + Q y ∈ truncatedDomain Ω R ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {g v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv)
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μΩ := volume.restrict ΩR
    let v_t := bentPullbackV z Q ψ η v
    let Dv_t := bentPullbackDv z Q ψ η v Dv
    let F_t := bentPullbackF z Q ψ η g v Dv
    let G_t := bentPullbackG z Q ψ η v
    let DG_t := bentPullbackDG z Q ψ η v Dv
    IsBentHalfSpaceNeumann ψ lam F_t G_t DG_t v_t Dv_t ∧
    MemLp v_t (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
    MemLp Dv_t (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
    MemLp F_t (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
    MemLp G_t (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
    MemLp DG_t (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
    (∃ C : ℝ, 0 < C ∧
      (∀ (g' v' : Euclid3 → ℂ) (Dv' : Euclid3 → Vec3C),
        MemLp g' (ENNReal.ofReal q) μΩ → MemLp v' (ENNReal.ofReal q) μΩ →
        MemLp Dv' (ENNReal.ofReal q) μΩ →
        lpNorm (bentPullbackF z Q ψ η g' v' Dv') (ENNReal.ofReal q)
            (volume.restrict halfSpace3) ≤
          C * (lpNorm g' (ENNReal.ofReal q) μΩ + lpNorm v' (ENNReal.ofReal q) μΩ +
            lpNorm Dv' (ENNReal.ofReal q) μΩ) ∧
        lpNorm (bentPullbackG z Q ψ η v') (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
          C * lpNorm v' (ENNReal.ofReal q) μΩ ∧
        lpNorm (bentPullbackDG z Q ψ η v' Dv') (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
          C * (lpNorm v' (ENNReal.ofReal q) μΩ + lpNorm Dv' (ENNReal.ofReal q) μΩ) ∧
        lpNorm (fun x ↦ (η x : ℂ) * v' x) (ENNReal.ofReal q) μΩ =
          lpNorm (bentPullbackV z Q ψ η v') (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
        lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
            (η x : ℂ) * Dv' x k + v' x * (partialDerivReal k η x : ℂ)) (ENNReal.ofReal q) μΩ ≤
          12 * lpNorm (bentPullbackDv z Q ψ η v' Dv') (ENNReal.ofReal q)
            (volume.restrict halfSpace3))) := by
  intro ΩR μΩ v_t Dv_t F_t G_t DG_t
  have hΩR_open : IsOpen ΩR := by
    obtain ⟨_, _, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
    exact hbdry.isOpen
  obtain ⟨C, hC_pos, hall⟩ :=
    bentPullback_memLp_and_bounds hΩR_open hq hρ hM hψ_cd hDψ_bd hDψ_lip hmatch hη
  obtain ⟨hvt_m, hDvt_m, hFt_m, hGt_m, hDGt_m, _, _, _, _, _, _⟩ := hall g v Dv hg hv hDv
  refine ⟨bentPullback_weak_eq hΩ hR hcompl hq hρ hM hψ_cd hDψ_bd hDψ_lip hmatch hη hsol hg hv hDv,
    hvt_m, hDvt_m, hFt_m, hGt_m, hDGt_m, C, hC_pos, fun g' v' Dv' hg' hv' hDv' ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, hF, hG, hDG, hv_eq, hDw⟩ := hall g' v' Dv' hg' hv' hDv'
  exact ⟨hF, hG, hDG, hv_eq, hDw⟩

end ChartPullback

end

end TauCeti.PDE
