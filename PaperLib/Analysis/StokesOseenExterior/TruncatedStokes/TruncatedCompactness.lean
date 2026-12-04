module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.SobolevBridge
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Compactness, Sobolev Embeddings, and Weak Closure on Truncated Domains

This module establishes Poincaré–Wirtinger, subcritical Sobolev embeddings, the $L^1 \to L^{q_0}$
pressure bootstrap, Rellich–Kondrachov compactness ($W^{1,q} \hookrightarrow L^q$ and
$W^{2,q} \hookrightarrow W^{1,q}$), Ehrling/$W^{2,q}$ gradient interpolation, weak sequential
compactness of $L^q$, weak closure of $W^{1,q}_0$, and sequential compactness/closure of
Dirichlet Stokes resolvent solutions on bounded truncated domains $\Omega_R$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace

/-! ### Private $L^q$ Norm and Component Helpers -/

section LocalHelpers

private lemma fact_one_le_ofReal {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae h]

private lemma lpNorm_norm_eq {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f : Euclid3 → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm (fun x ↦ ‖f x‖) p μ = lpNorm f p μ := by
  rw [lpNorm, lpNorm, eLpNorm_norm f hf]

private lemma lpNorm_add_le_of_memLp {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Euclid3 → E} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

private lemma lpNorm_const_smul_eq {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure Euclid3} {p : ℝ≥0∞} (c : 𝕜) (f : Euclid3 → E) :
    lpNorm (fun x ↦ c • f x) p μ = ‖c‖ * lpNorm f p μ := by
  rw [lpNorm, lpNorm, show (fun x ↦ c • f x) = c • f from rfl, eLpNorm_const_smul,
    ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

private lemma lpNorm_mono_of_ae_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → E} {g : Euclid3 → F}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f p μ ≤ lpNorm g p μ :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf h)

private lemma piLp_norm_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 ι) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  have hsq : ∀ s : Finset ι, ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq]
      nlinarith [norm_nonneg (v a), Finset.sum_nonneg (s := s) fun i _ ↦ norm_nonneg (v i)]
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.norm_sq_eq]
  exact hsq Finset.univ

private lemma memLp_re_im_iff {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → ℂ} :
    MemLp f p μ ↔ MemLp (fun x ↦ (f x).re) p μ ∧ MemLp (fun x ↦ (f x).im) p μ := by
  refine ⟨fun hf ↦ ⟨Complex.reCLM.comp_memLp' hf, Complex.imCLM.comp_memLp' hf⟩, fun ⟨hr, hi⟩ ↦ ?_⟩
  have heq : f = fun x ↦ ((f x).re : ℂ) + Complex.I • ((f x).im : ℂ) := by
    ext x; rw [smul_eq_mul, mul_comm]; exact (Complex.re_add_im (f x)).symm
  rw [heq]
  exact (Complex.ofRealCLM.comp_memLp' hr).add
    ((Complex.ofRealCLM.comp_memLp' hi).const_smul Complex.I)

private lemma lpNorm_complex_le_re_add_im {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hf : MemLp f p μ) :
    lpNorm f p μ ≤ lpNorm (fun x ↦ (f x).re) p μ + lpNorm (fun x ↦ (f x).im) p μ := by
  have ⟨hr, hi⟩ := memLp_re_im_iff.mp hf
  have h1 : MemLp (fun x ↦ ((f x).re : ℂ)) p μ := Complex.ofRealCLM.comp_memLp' hr
  have h2i : MemLp (fun x ↦ ((f x).im : ℂ)) p μ := Complex.ofRealCLM.comp_memLp' hi
  have h2 : MemLp (fun x ↦ Complex.I • ((f x).im : ℂ)) p μ := h2i.const_smul Complex.I
  have heq : f = (fun x ↦ ((f x).re : ℂ)) + (fun x ↦ Complex.I • ((f x).im : ℂ)) := by
    ext x; rw [Pi.add_apply, smul_eq_mul, mul_comm]; exact (Complex.re_add_im (f x)).symm
  conv_lhs => rw [heq]
  refine (lpNorm_add_le_of_memLp hp h1 h2).trans ?_
  have hn1 : lpNorm (fun x ↦ ((f x).re : ℂ)) p μ = lpNorm (fun x ↦ (f x).re) p μ := by
    rw [← lpNorm_norm_eq h1.aestronglyMeasurable, ← lpNorm_norm_eq hr.aestronglyMeasurable]
    congr 1; ext x; simp
  have hn2 : lpNorm (fun x ↦ Complex.I • ((f x).im : ℂ)) p μ = lpNorm (fun x ↦ (f x).im) p μ := by
    rw [lpNorm_const_smul_eq, Complex.norm_I, one_mul, ← lpNorm_norm_eq h2i.aestronglyMeasurable,
      ← lpNorm_norm_eq hi.aestronglyMeasurable]
    congr 1; ext x; simp
  rw [hn1, hn2]

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma memLp_piLp_iff {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι} :
    MemLp f p μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) p μ := by
  refine ⟨fun hf i ↦ memLp_piLp_apply hf i, fun h ↦ ?_⟩
  classical
  have heq : f = fun x ↦ ∑ i : ι, f x i • (PiLp.single 2 i (1 : 𝕜) : EuclideanSpace 𝕜 ι) := by
    ext x j; simp [Pi.single_apply]
  rw [heq]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  let e : EuclideanSpace 𝕜 ι := PiLp.single 2 i (1 : 𝕜)
  exact ((h i).norm.const_smul ‖e‖).mono' ((h i).aestronglyMeasurable.smul_const e)
    (Eventually.of_forall fun x ↦ by rw [norm_smul, Pi.smul_apply, smul_eq_mul, mul_comm])

private lemma lpNorm_piLp_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) : lpNorm f p μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
  have hcomp := memLp_piLp_iff.mp hf
  have hsum_mem : MemLp (fun x ↦ ∑ i : ι, ‖f x i‖) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hcomp i).norm
  refine (lpNorm_mono_of_ae_le hf.aestronglyMeasurable hsum_mem (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact piLp_norm_le_sum (f x))).trans ?_
  rw [lpNorm, show (fun x ↦ ∑ i : ι, ‖f x i‖) = ∑ i : ι, (fun x ↦ ‖f x i‖) by ext x; simp]
  have hfin : ∑ i : ι, eLpNorm (fun x ↦ ‖f x i‖) p μ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ (hcomp i).norm.eLpNorm_ne_top
  refine (ENNReal.toReal_mono hfin
    (eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun i x ↦ ‖f x i‖) hp)).trans_eq ?_
  rw [ENNReal.toReal_sum fun i _ ↦ (hcomp i).norm.eLpNorm_ne_top]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [lpNorm, eLpNorm_norm _ (hcomp i).aestronglyMeasurable]

private lemma lpNorm_piLp_apply_le {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (hf : MemLp f p μ) (i : ι) : lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ :=
  lpNorm_mono_of_ae_le (memLp_piLp_apply hf i).aestronglyMeasurable hf
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma lpNorm_part_scalar_le {μ : Measure Euclid3} {p : ℝ≥0∞}
    (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
    {f : Euclid3 → ℂ} (hf : MemLp f p μ) :
    lpNorm (fun x ↦ part (f x)) p μ ≤ lpNorm f p μ :=
  lpNorm_mono_of_ae_le (part.comp_memLp' hf).aestronglyMeasurable hf
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hpb (f x))

private lemma lpNorm_part_vec_le {ι : Type*} [Fintype ι] {μ : Measure Euclid3} {p : ℝ≥0∞}
    (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun i : ι ↦ part (f x i)) p μ ≤ lpNorm f p μ := by
  have hmem : MemLp (fun x ↦ WithLp.toLp 2 fun i : ι ↦ part (f x i)) p μ :=
    memLp_piLp_iff.mpr fun i ↦ part.comp_memLp' (memLp_piLp_apply hf i)
  exact lpNorm_mono_of_ae_le hmem.aestronglyMeasurable hf (Eventually.of_forall fun x ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpb (f x i)) 2)

private lemma integrable_mul_ofReal_scs {D : Set Euclid3} {q : ℝ} (hq : 1 ≤ q)
    [IsFiniteMeasure (volume.restrict D)] {f : Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict D))
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn D ψ) :
    Integrable (fun x ↦ f x * (ψ x : ℂ)) (volume.restrict D) := by
  obtain ⟨B, hB⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  have h1 := (hf.integrable (fact_one_le_ofReal hq).out).bdd_mul
    (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Complex.norm_real] using hB x)
  exact h1.congr (Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma tendsto_setIntegral_mul_of_lpNorm_tendsto_zero {D : Set Euclid3} {R q : ℝ}
    (hD_sub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    {fseq : ℕ → Euclid3 → ℝ} {f0 : Euclid3 → ℝ}
    (hfm : ∀ k, MemLp (fseq k) (ENNReal.ofReal q) (volume.restrict D))
    (hf0m : MemLp f0 (ENNReal.ofReal q) (volume.restrict D))
    (ht : Tendsto (fun k ↦ lpNorm (fun x ↦ fseq k x - f0 x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0))
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn D ψ) :
    Tendsto (fun k ↦ ∫ x in D, fseq k x * ψ x) atTop (𝓝 (∫ x in D, f0 x * ψ x)) := by
  have hvol_ne : volume D ≠ ⊤ := ((measure_mono hD_sub).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hvol_ne
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  obtain ⟨B, hB⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  let B' : ℝ := max B 0
  have hψ_bd (x : Euclid3) : |ψ x| ≤ B' := by
    have := hB x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left B 0)
  let C : ℝ := ((volume D) ^
    (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal)).toReal
  have hpow_ne : (volume D) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hvol_ne
    rw [ENNReal.toReal_one, div_one, sub_nonneg, one_div, ENNReal.toReal_ofReal (by linarith)]
    exact inv_le_one_of_one_le₀ hq
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by simpa using ht.const_mul (B' * C))
  have hi_mul {g : Euclid3 → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict D)) :
      Integrable (fun x ↦ g x * ψ x) (volume.restrict D) :=
    ((hg.integrable hq1).bdd_mul hψ.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_bd x)).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [Real.dist_eq, ← integral_sub (hi_mul (hfm k)) (hi_mul hf0m)]
  have hdiff : MemLp (fun x ↦ fseq k x - f0 x) (ENNReal.ofReal q) (volume.restrict D) :=
    (hfm k).sub hf0m
  have hsub_le : |∫ x in D, (fseq k x * ψ x - f0 x * ψ x)| ≤
      B' * ∫ x in D, |fseq k x - f0 x| := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((hdiff.integrable hq1).norm.const_mul B') (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_bd x) (abs_nonneg _)
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 hdiff.aestronglyMeasurable
  simp only [Measure.restrict_apply_univ] at h1
  have hl1 : ∫ x in D, |fseq k x - f0 x| =
      (eLpNorm (fun x ↦ fseq k x - f0 x) 1 (volume.restrict D)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hdiff.integrable hq1),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp [Real.norm_eq_abs]
  have hCl1 : ∫ x in D, |fseq k x - f0 x| ≤
      C * lpNorm (fun x ↦ fseq k x - f0 x) (ENNReal.ofReal q) (volume.restrict D) := by
    rw [hl1, lpNorm, mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hdiff.eLpNorm_ne_top hpow_ne) h1
  exact hsub_le.trans ((mul_le_mul_of_nonneg_left hCl1 (le_max_right B 0)).trans_eq
    (mul_assoc _ _ _).symm)

end LocalHelpers

/-! ### Poincaré–Wirtinger, Sobolev Embeddings, Pressure Bootstrap, and Rellich on $\Omega_R$ -/

section TruncatedDomainSobolev

private lemma truncatedDomain_lipschitz_geometry {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    let ΩR := truncatedDomain Ω R
    IsOpen ΩR ∧ ΩR ⊆ ball 0 R ∧ Bornology.IsBounded ΩR ∧ IsConnected ΩR ∧
    volume ΩR ≠ 0 ∧ ∃ L : ℝ≥0, (tsEuc3ToProd '' ΩR).IsLipschitzDomainWith L := by
  intro ΩR
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hbdd : Bornology.IsBounded ΩR := isBounded_ball.subset hsub
  have hconn : IsConnected ΩR :=
    ts_isConn_truncatedDomain hΩ.isExteriorOpenSet hΩ.isConnected hR hcompl
  have hvol_ne : volume ΩR ≠ 0 := by
    obtain ⟨x, hx⟩ := hconn.nonempty
    exact (hopen.measure_pos volume ⟨x, hx⟩).ne'
  obtain ⟨r₀, M, hbdry⟩ := hasCkHolderBoundary_truncatedDomain hΩ hR hcompl
  exact ⟨hopen, hsub, hbdd, hconn, hvol_ne, Real.toNNReal M,
    isLipschitzDomainWith_image_euclid3ToProd hbdry.hasLipschitzBoundary⟩

private lemma finrank_prod_euclid2 : Module.finrank ℝ (WithLp 2 (ℝ × Euc2)) = 3 := by
  rw [tsEuc3ToProd.toLinearEquiv.finrank_eq.symm]; simp [Euclid3]

private lemma measurePreserving_euclid3ToProd_symm_restrict {D : Set Euclid3} (hD : IsOpen D) :
    MeasurePreserving tsEuc3ToProd.symm
      (volume.restrict (tsEuc3ToProd '' D)) (volume.restrict D) := by
  have hpre : tsEuc3ToProd.symm ⁻¹' D = tsEuc3ToProd '' D := by
    ext y; refine ⟨fun hy ↦ ⟨tsEuc3ToProd.symm y, hy, tsEuc3ToProd.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change tsEuc3ToProd.symm (tsEuc3ToProd x) ∈ D
    rwa [tsEuc3ToProd.symm_apply_apply]
  rw [← hpre]; exact measurePreserving_euclid3ToProd_symm.restrict_preimage hD.measurableSet

private lemma measurePreserving_euclid3ToProd_restrict {D : Set Euclid3} (hD : IsOpen D) :
    MeasurePreserving tsEuc3ToProd
      (volume.restrict D) (volume.restrict (tsEuc3ToProd '' D)) := by
  have hopen : IsOpen (tsEuc3ToProd '' D) := tsEuc3ToProd.toHomeomorph.isOpenMap D hD
  have hmp := measurePreserving_euclid3ToProd.restrict_preimage hopen.measurableSet
  rwa [show tsEuc3ToProd ⁻¹' (tsEuc3ToProd '' D) = D by ext x; simp [Set.mem_image]] at hmp

/-- Poincaré–Wirtinger inequality for zero-mean complex scalar functions in $W^{1,q}(\Omega_R)$. -/
theorem exists_poincare_wirtinger_truncatedDomain {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 ≤ q) :
    let ΩR := truncatedDomain Ω R
    ∃ C : ℝ, 0 < C ∧ ∀ (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
      HasWeakGradScalarOn ΩR pi Dpi →
      IsZeroMeanOn ΩR pi →
      MemLp pi (ENNReal.ofReal q) (volume.restrict ΩR) →
      MemLp Dpi (ENNReal.ofReal q) (volume.restrict ΩR) →
      lpNorm pi (ENNReal.ofReal q) (volume.restrict ΩR) ≤
        C * lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) := by
  intro ΩR
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := this.out
  obtain ⟨hopen, _, hbdd, hconn, hvol_ne, L, hL⟩ :=
    truncatedDomain_lipschitz_geometry hΩ hR hcompl
  let U : Opens Euclid3 := ⟨ΩR, hopen⟩
  let U_prod : Opens (WithLp 2 (ℝ × Euc2)) :=
    ⟨tsEuc3ToProd '' (U : Set Euclid3), tsEuc3ToProd.toHomeomorph.isOpenMap _ U.2⟩
  have hbdd_p : Bornology.IsBounded (U_prod : Set (WithLp 2 (ℝ × Euc2))) :=
    tsEuc3ToProd.lipschitzWith.isBounded_image hbdd
  have hconn_p : IsPreconnected (U_prod : Set (WithLp 2 (ℝ × Euc2))) :=
    hconn.isPreconnected.image _ tsEuc3ToProd.continuous.continuousOn
  have hmp_res := measurePreserving_euclid3ToProd_symm_restrict hopen
  have hvol_p : volume (U_prod : Set (WithLp 2 (ℝ × Euc2))) ≠ 0 := by
    have h1 := congrArg (fun μ ↦ μ Set.univ) hmp_res.map_eq
    rw [Measure.map_apply tsEuc3ToProd.symm.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
    change volume (tsEuc3ToProd '' ΩR) ≠ 0
    rw [h1]; exact hvol_ne
  obtain ⟨C₀, hC₀_nn, hPW⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
      (p := ENNReal.ofReal q) (Ω := U_prod) hL hbdd_p hconn_p subset_rfl hvol_p
  refine ⟨2 * C₀ + 1, by linarith, fun pi Dpi hgrad hzm hpi hDpi ↦ ?_⟩
  have hreal_bound (part : ℂ →L[ℝ] ℝ)
      (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k)
        (fun x ↦ part (pi x)) (fun x ↦ part (Dpi x k)))
      (hpart_bd : ∀ z : ℂ, |part z| ≤ ‖z‖) :
      lpNorm (fun x ↦ part (pi x)) (ENNReal.ofReal q) (volume.restrict ΩR) ≤
        C₀ * lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) := by
    have hpi_p : MemLp (fun x ↦ part (pi x)) (ENNReal.ofReal q) (volume.restrict ΩR) :=
      part.comp_memLp' hpi
    have hDpi_p : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dpi x k))
        (ENNReal.ofReal q) (volume.restrict ΩR) :=
      memLp_piLp_iff.mpr fun k ↦ part.comp_memLp' (memLp_piLp_apply hDpi k)
    obtain ⟨w, hw_v, _, hnv, hng⟩ :=
      exists_w1p_prod_of_hasMultiIndexWeakDeriv U hpi_p hDpi_p hwk
    dsimp only [U, Opens.coe_mk] at hnv hng
    have havg_zero : ⨍ y in (U_prod : Set (WithLp 2 (ℝ × Euc2))), TauCeti.W1p.value w y = 0 := by
      rw [setAverage_eq]
      have hint_zero : ∫ y in (U_prod : Set (WithLp 2 (ℝ × Euc2))),
          TauCeti.W1p.value w y = 0 := by
        rw [integral_congr_ae hw_v]
        have hch := hmp_res.integral_comp
          tsEuc3ToProd.symm.toHomeomorph.measurableEmbedding (fun x ↦ part (pi x))
        change ∫ x in tsEuc3ToProd '' ΩR, part (pi (tsEuc3ToProd.symm x)) = 0
        rw [hch, part.integral_comp_comm hzm.1, hzm.2, map_zero]
      simp [hint_zero]
    have hpw := hPW w
    simp only [havg_zero, sub_zero] at hpw
    have hle_val : lpNorm (fun x ↦ part (pi x)) (ENNReal.ofReal q) (volume.restrict ΩR) ≤
        C₀ * lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Dpi x k))
          (ENNReal.ofReal q) (volume.restrict ΩR) := by
      rw [← hnv, ← hng, Lp.norm_def, Lp.norm_def]
      have hfin : ENNReal.ofReal C₀ * ‖TauCeti.W1p.gradient w‖ₑ ≠ ⊤ := by finiteness
      have htr := ENNReal.toReal_mono hfin hpw
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_nn, toReal_eNorm, Lp.norm_def] at htr
    exact hle_val.trans (mul_le_mul_of_nonneg_left (lpNorm_part_vec_le part hpart_bd hDpi) hC₀_nn)
  have h1 : lpNorm (fun x ↦ (pi x).re) (ENNReal.ofReal q) (volume.restrict ΩR) ≤
      C₀ * lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) :=
    hreal_bound Complex.reCLM (fun k ↦ (hgrad k).1) Complex.abs_re_le_norm
  have h2 : lpNorm (fun x ↦ (pi x).im) (ENNReal.ofReal q) (volume.restrict ΩR) ≤
      C₀ * lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) :=
    hreal_bound Complex.imCLM (fun k ↦ (hgrad k).2) Complex.abs_im_le_norm
  have hnn : 0 ≤ lpNorm Dpi (ENNReal.ofReal q) (volume.restrict ΩR) := ENNReal.toReal_nonneg
  linarith [lpNorm_complex_le_re_add_im hp1 hpi]

/-- Subcritical Sobolev embedding $W^{1,p}(\Omega_R) \hookrightarrow L^s(\Omega_R)$ for
$1 \le p, s < \infty$ with $1/p < 1/s + 1/3$. -/
theorem exists_sobolev_embedding_truncatedDomain {Ω : Set Euclid3} {R p s : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hp : 1 ≤ p) (hs : 1 ≤ s) (hgap : p⁻¹ < s⁻¹ + 1 / 3) :
    let ΩR := truncatedDomain Ω R
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Euclid3 → ℂ) (Df : Euclid3 → Vec3C),
      HasWeakGradScalarOn ΩR f Df →
      MemLp f (ENNReal.ofReal p) (volume.restrict ΩR) →
      MemLp Df (ENNReal.ofReal p) (volume.restrict ΩR) →
      MemLp f (ENNReal.ofReal s) (volume.restrict ΩR) ∧
      lpNorm f (ENNReal.ofReal s) (volume.restrict ΩR) ≤
        C * (lpNorm f (ENNReal.ofReal p) (volume.restrict ΩR) +
          lpNorm Df (ENNReal.ofReal p) (volume.restrict ΩR)) := by
  intro ΩR
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hs1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := (fact_one_le_ofReal hs).out
  obtain ⟨hopen, _, hbdd, _, _, L, hL⟩ := truncatedDomain_lipschitz_geometry hΩ hR hcompl
  let U : Opens Euclid3 := ⟨ΩR, hopen⟩
  let U_prod : Opens (WithLp 2 (ℝ × Euc2)) :=
    ⟨tsEuc3ToProd '' (U : Set Euclid3), tsEuc3ToProd.toHomeomorph.isOpenMap _ U.2⟩
  have hbdd_p : Bornology.IsBounded (U_prod : Set (WithLp 2 (ℝ × Euc2))) :=
    tsEuc3ToProd.lipschitzWith.isBounded_image hbdd
  have hmp_res := measurePreserving_euclid3ToProd_symm_restrict hopen
  have hps_enn : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal s)⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × Euc2)) : ℝ≥0∞)⁻¹ := by
    rw [finrank_prod_euclid2, ← ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < p),
      ← ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < s),
      show ((3 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3 : ℝ) by
        rw [Nat.cast_ofNat, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3)]
        norm_num,
      ← ENNReal.ofReal_add (inv_nonneg.mpr (by linarith)) (by norm_num)]
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hgap
  obtain ⟨C₀, hSob⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (p := ENNReal.ofReal p) (s := ENNReal.ofReal s) (Ω := U_prod)
      ENNReal.ofReal_ne_top hps_enn hL hbdd_p
  refine ⟨2 * (C₀ : ℝ) + 1, by positivity, fun f Df hgrad hf hDf ↦ ?_⟩
  have hreal_part (part : ℂ →L[ℝ] ℝ)
      (hwk : ∀ k : Fin 3, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k)
        (fun x ↦ part (f x)) (fun x ↦ part (Df x k)))
      (hpart_bd : ∀ z : ℂ, |part z| ≤ ‖z‖) :
      MemLp (fun x ↦ part (f x)) (ENNReal.ofReal s) (volume.restrict ΩR) ∧
      lpNorm (fun x ↦ part (f x)) (ENNReal.ofReal s) (volume.restrict ΩR) ≤
        (C₀ : ℝ) * (lpNorm f (ENNReal.ofReal p) (volume.restrict ΩR) +
          lpNorm Df (ENNReal.ofReal p) (volume.restrict ΩR)) := by
    have hf_p := part.comp_memLp' hf
    have hDf_p : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Df x k))
        (ENNReal.ofReal p) (volume.restrict ΩR) :=
      memLp_piLp_iff.mpr fun k ↦ part.comp_memLp' (memLp_piLp_apply hDf k)
    obtain ⟨w, hw_v, _, hnv, hng⟩ :=
      exists_w1p_prod_of_hasMultiIndexWeakDeriv U hf_p hDf_p hwk
    dsimp only [U, Opens.coe_mk] at hnv hng
    have heq_e : eLpNorm (fun x ↦ part (f x)) (ENNReal.ofReal s) (volume.restrict ΩR) =
        eLpNorm (TauCeti.W1p.value w) (ENNReal.ofReal s)
          (volume.restrict (U_prod : Set (WithLp 2 (ℝ × Euc2)))) := by
      rw [eLpNorm_congr_ae hw_v]
      change eLpNorm (fun x ↦ part (f x)) _ _ = eLpNorm ((fun x ↦ part (f x)) ∘ tsEuc3ToProd.symm)
        _ (volume.restrict (tsEuc3ToProd '' ΩR))
      exact (eLpNorm_comp_measurePreserving hf_p.aestronglyMeasurable hmp_res).symm
    have hfin : (C₀ : ℝ≥0∞) * ‖w‖ₑ < ⊤ := by finiteness
    refine ⟨heq_e.le.trans_lt ((hSob w).trans_lt hfin), ?_⟩
    have htr := ENNReal.toReal_mono hfin.ne (heq_e.le.trans (hSob w))
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at htr
    refine htr.trans (mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg)
    refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient w).trans ?_
    rw [hnv, hng]
    exact add_le_add (lpNorm_part_scalar_le part hpart_bd hf) (lpNorm_part_vec_le part hpart_bd hDf)
  obtain ⟨hre_m, hre_le⟩ : MemLp (fun x ↦ (f x).re) (ENNReal.ofReal s) (volume.restrict ΩR) ∧
      lpNorm (fun x ↦ (f x).re) (ENNReal.ofReal s) (volume.restrict ΩR) ≤
        (C₀ : ℝ) * (lpNorm f (ENNReal.ofReal p) (volume.restrict ΩR) +
          lpNorm Df (ENNReal.ofReal p) (volume.restrict ΩR)) :=
    hreal_part Complex.reCLM (fun k ↦ (hgrad k).1) Complex.abs_re_le_norm
  obtain ⟨him_m, him_le⟩ : MemLp (fun x ↦ (f x).im) (ENNReal.ofReal s) (volume.restrict ΩR) ∧
      lpNorm (fun x ↦ (f x).im) (ENNReal.ofReal s) (volume.restrict ΩR) ≤
        (C₀ : ℝ) * (lpNorm f (ENNReal.ofReal p) (volume.restrict ΩR) +
          lpNorm Df (ENNReal.ofReal p) (volume.restrict ΩR)) :=
    hreal_part Complex.imCLM (fun k ↦ (hgrad k).2) Complex.abs_im_le_norm
  have hf_s := memLp_re_im_iff.mpr ⟨hre_m, him_m⟩
  refine ⟨hf_s, ?_⟩
  have h0f : 0 ≤ lpNorm f (ENNReal.ofReal p) (volume.restrict ΩR) := ENNReal.toReal_nonneg
  have h0Df : 0 ≤ lpNorm Df (ENNReal.ofReal p) (volume.restrict ΩR) := ENNReal.toReal_nonneg
  linarith [lpNorm_complex_le_re_add_im hs1 hf_s]

/-- **Pressure $L^1 \to L^{q_0}$ Sobolev bootstrap** on $\Omega_R$. -/
theorem memLp_of_hasWeakGradScalarOn_integrable_truncatedDomain {Ω : Set Euclid3} {R q₀ : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq₀ : 1 ≤ q₀)
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hgrad : HasWeakGradScalarOn (truncatedDomain Ω R) pi Dpi)
    (hint : IntegrableOn pi (truncatedDomain Ω R) volume)
    (hDpi : MemLp Dpi (ENNReal.ofReal q₀) (volume.restrict (truncatedDomain Ω R))) :
    MemLp pi (ENNReal.ofReal q₀) (volume.restrict (truncatedDomain Ω R)) := by
  let ΩR := truncatedDomain Ω R
  have hfin : IsFiniteMeasure (volume.restrict ΩR) := isFiniteMeasure_restrict.mpr
    ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne
  have hstep {p s : ℝ} (hp : 1 ≤ p) (hs : 1 ≤ s) (hgap : p⁻¹ < s⁻¹ + 1 / 3) (hpq : p ≤ q₀)
      (hpi_p : MemLp pi (ENNReal.ofReal p) (volume.restrict ΩR)) :
      MemLp pi (ENNReal.ofReal s) (volume.restrict ΩR) := by
    obtain ⟨_, _, hE⟩ := exists_sobolev_embedding_truncatedDomain hΩ hR hcompl hp hs hgap
    exact (hE pi Dpi hgrad hpi_p (hDpi.mono_exponent (ENNReal.ofReal_le_ofReal hpq))).1
  have h1 : MemLp pi (ENNReal.ofReal 1) (volume.restrict ΩR) := by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.mpr hint
  have h43 := hstep le_rfl (by norm_num : (1 : ℝ) ≤ 4 / 3) (by norm_num) hq₀ h1
  by_cases hc1 : q₀ ≤ 4 / 3
  · exact h43.mono_exponent (ENNReal.ofReal_le_ofReal hc1)
  · have h2 := hstep (by norm_num) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num) (le_of_not_ge hc1) h43
    by_cases hc2 : q₀ ≤ 2
    · exact h2.mono_exponent (ENNReal.ofReal_le_ofReal hc2)
    · have h5 := hstep (by norm_num) (by norm_num : (1 : ℝ) ≤ 5) (by norm_num) (le_of_not_ge hc2) h2
      by_cases hc3 : q₀ ≤ 5
      · exact h5.mono_exponent (ENNReal.ofReal_le_ofReal hc3)
      · have hgt5 : (5 : ℝ) < q₀ := lt_of_not_ge hc3
        exact hstep (by norm_num) hq₀ (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < q₀)])
          hgt5.le h5

/-- Real-scalar Rellich–Kondrachov sequential compactness on $\Omega_R$. -/
private theorem rellich_real_truncatedDomain {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 ≤ q)
    {M : ℝ} (f : ℕ → Euclid3 → ℝ) (g : ℕ → Euclid3 → Euclid3)
    (hweak : ∀ n k, HasMultiIndexWeakDeriv (truncatedDomain Ω R) (unitMultiIndex k)
      (f n) (fun x ↦ g n x k))
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hbd : ∀ n, lpNorm (f n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (g n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤ M) :
    ∃ (f₀ : Euclid3 → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      MemLp f₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ f (φ k) x - f₀ x) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0) := by
  let ΩR := truncatedDomain Ω R
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq
  obtain ⟨hopen, _, hbdd, _, _, L, hL⟩ := truncatedDomain_lipschitz_geometry hΩ hR hcompl
  let U : Opens Euclid3 := ⟨ΩR, hopen⟩
  let U_prod : Opens (WithLp 2 (ℝ × Euc2)) :=
    ⟨tsEuc3ToProd '' (U : Set Euclid3), tsEuc3ToProd.toHomeomorph.isOpenMap _ U.2⟩
  have hK := TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith
    (p := ENNReal.ofReal q) (Ω := U_prod) hL (tsEuc3ToProd.lipschitzWith.isBounded_image hbdd)
  choose w hw_v _ hnv hng using fun n ↦
    exists_w1p_prod_of_hasMultiIndexWeakDeriv U (hf n) (hg n) (hweak n)
  obtain ⟨y, φ, hφ, hlim⟩ := hK.exists_subseq_tendsto fun n ↦
    (TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w n)).trans
      (by rw [hnv n, hng n]; exact hbd n)
  have hmp_fwd := measurePreserving_euclid3ToProd_restrict hopen
  have hmp_symm := measurePreserving_euclid3ToProd_symm_restrict hopen
  refine ⟨fun x ↦ y (tsEuc3ToProd x), φ, hφ, (Lp.memLp y).comp_measurePreserving hmp_fwd, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.mp hlim).congr fun k ↦ ?_
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe, TauCeti.W1p.valueL_apply, Lp.norm_def, lpNorm]
  have hae : ⇑(TauCeti.W1p.value (w (φ k)) - y)
      =ᵐ[volume.restrict (tsEuc3ToProd '' ΩR)]
      (fun x ↦ f (φ k) x - y (tsEuc3ToProd x)) ∘ tsEuc3ToProd.symm := by
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (w (φ k))) y, hw_v (φ k)] with z hs hv
    rw [hs, Pi.sub_apply, hv]; dsimp only [Function.comp_apply]; rw [tsEuc3ToProd.apply_symm_apply]
  change (eLpNorm (⇑(TauCeti.W1p.value (w (φ k)) - y)) (ENNReal.ofReal q)
      (volume.restrict (tsEuc3ToProd '' ΩR))).toReal =
    (eLpNorm (fun x ↦ f (φ k) x - y (tsEuc3ToProd x)) (ENNReal.ofReal q)
      (volume.restrict ΩR)).toReal
  have hmeas : AEStronglyMeasurable (fun x ↦ f (φ k) x - y (tsEuc3ToProd x))
      (volume.restrict ΩR) :=
    ((hf (φ k)).sub ((Lp.memLp y).comp_measurePreserving hmp_fwd)).aestronglyMeasurable
  rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hmeas hmp_symm]

/-- Complex-scalar Rellich–Kondrachov sequential compactness on $\Omega_R$. -/
theorem rellich_complex_truncatedDomain {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 ≤ q)
    {M : ℝ} (f : ℕ → Euclid3 → ℂ) (Df : ℕ → Euclid3 → Vec3C)
    (hgrad : ∀ n, HasWeakGradScalarOn (truncatedDomain Ω R) (f n) (Df n))
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDf : ∀ n, MemLp (Df n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hbd : ∀ n, lpNorm (f n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (Df n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤ M) :
    ∃ (f₀ : Euclid3 → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      MemLp f₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ f (φ k) x - f₀ x) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0) := by
  let ΩR := truncatedDomain Ω R
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  have hbd_part (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖) (n : ℕ) :
      lpNorm (fun x ↦ part (f n x)) (ENNReal.ofReal q) (volume.restrict ΩR) +
        lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Df n x k)) (ENNReal.ofReal q)
          (volume.restrict ΩR) ≤ M :=
    (add_le_add (lpNorm_part_scalar_le part hpb (hf n))
      (lpNorm_part_vec_le part hpb (hDf n))).trans (hbd n)
  obtain ⟨fr, φ₁, hφ₁, hfr_m, hfr_t⟩ := rellich_real_truncatedDomain hΩ hR hcompl hq
    (fun n x ↦ (f n x).re) (fun n x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Df n x k).re)
    (fun n k ↦ (hgrad n k).1) (fun n ↦ Complex.reCLM.comp_memLp' (hf n))
    (fun n ↦ memLp_piLp_iff.mpr fun k ↦ Complex.reCLM.comp_memLp' (memLp_piLp_apply (hDf n) k))
    (hbd_part Complex.reCLM Complex.abs_re_le_norm)
  obtain ⟨fi, φ₂, hφ₂, hfi_m, hfi_t⟩ := rellich_real_truncatedDomain hΩ hR hcompl hq
    (fun n x ↦ (f (φ₁ n) x).im) (fun n x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Df (φ₁ n) x k).im)
    (fun n k ↦ (hgrad (φ₁ n) k).2) (fun n ↦ Complex.imCLM.comp_memLp' (hf (φ₁ n)))
    (fun n ↦ memLp_piLp_iff.mpr fun k ↦
      Complex.imCLM.comp_memLp' (memLp_piLp_apply (hDf (φ₁ n)) k))
    (fun n ↦ hbd_part Complex.imCLM Complex.abs_im_le_norm (φ₁ n))
  let f₀ : Euclid3 → ℂ := fun x ↦ (fr x : ℂ) + Complex.I * (fi x : ℂ)
  have hf₀_m : MemLp f₀ (ENNReal.ofReal q) (volume.restrict ΩR) :=
    memLp_re_im_iff.mpr ⟨by simpa [f₀] using hfr_m, by simpa [f₀] using hfi_m⟩
  refine ⟨f₀, φ₁ ∘ φ₂, hφ₁.comp hφ₂, hf₀_m, squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun k ↦ by
      change lpNorm (f (φ₁ (φ₂ k)) - f₀) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ _
      simpa [f₀] using lpNorm_complex_le_re_add_im hp1 ((hf (φ₁ (φ₂ k))).sub hf₀_m))
    (by simpa using (hfr_t.comp hφ₂.tendsto_atTop).add hfi_t)⟩

/-- Iterate complex Rellich–Kondrachov compactness over any finite index type `ι`. -/
private theorem rellich_piLp_truncatedDomain {ι : Type*} [Fintype ι] {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 ≤ q)
    {M : ℝ} (u : ℕ → Euclid3 → EuclideanSpace ℂ ι) (Du : ℕ → ι → Euclid3 → Vec3C)
    (hgrad : ∀ n i, HasWeakGradScalarOn (truncatedDomain Ω R) (fun x ↦ u n x i) (Du n i))
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDu : ∀ n i, MemLp (Du n i) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hbd : ∀ n i, lpNorm (fun x ↦ u n x i) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (Du n i) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤ M) :
    ∃ (u₀ : Euclid3 → EuclideanSpace ℂ ι) (φ : ℕ → ℕ), StrictMono φ ∧
      MemLp u₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ u (φ k) x - u₀ x) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0) := by
  let ΩR := truncatedDomain Ω R
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  have hfin : ∀ (s : Finset ι),
      ∃ (v : ι → Euclid3 → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
        (∀ i ∈ s, MemLp (v i) (ENNReal.ofReal q) (volume.restrict ΩR) ∧
          Tendsto (fun k ↦ lpNorm (fun x ↦ u (φ k) x i - v i x) (ENNReal.ofReal q)
            (volume.restrict ΩR)) atTop (𝓝 0)) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ ↦ 0, id, strictMono_id, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s ha ih =>
      obtain ⟨v, φ₁, hφ₁, hv⟩ := ih
      obtain ⟨va, φ₂, hφ₂, hva_m, hva_t⟩ := rellich_complex_truncatedDomain hΩ hR hcompl hq
        (fun n x ↦ u (φ₁ n) x a) (fun n ↦ Du (φ₁ n) a) (fun n ↦ hgrad (φ₁ n) a)
        (fun n ↦ memLp_piLp_apply (hu (φ₁ n)) a) (fun n ↦ hDu (φ₁ n) a) (fun n ↦ hbd (φ₁ n) a)
      refine ⟨Function.update v a va, φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa [Function.update_self] using ⟨hva_m, hva_t⟩
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simpa [Function.update_of_ne hne] using
          ⟨(hv i his).1, (hv i his).2.comp hφ₂.tendsto_atTop⟩
  obtain ⟨v, φ, hφ, hv⟩ := hfin Finset.univ
  let u₀ : Euclid3 → EuclideanSpace ℂ ι := fun x ↦ WithLp.toLp 2 fun i ↦ v i x
  have hu₀_m : MemLp u₀ (ENNReal.ofReal q) (volume.restrict ΩR) :=
    memLp_piLp_iff.mpr fun i ↦ (hv i (Finset.mem_univ i)).1
  exact ⟨u₀, φ, hφ, hu₀_m, squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun k ↦ lpNorm_piLp_le_sum hp1 ((hu (φ k)).sub hu₀_m))
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ (hv i (Finset.mem_univ i)).2)⟩

/-- Vector-valued $W^{1,q}(\Omega_R; \mathbb{C}^3) \hookrightarrow L^q(\Omega_R; \mathbb{C}^3)$
Rellich–Kondrachov compactness. -/
theorem rellich_vec_truncatedDomain {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 ≤ q)
    {M : ℝ} (u : ℕ → Euclid3 → Vec3C) (Du : ℕ → Euclid3 → Mat3C)
    (hgrad : ∀ n, HasWeakSpatialGradVec (truncatedDomain Ω R) (u n) (Du n))
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDu : ∀ n, MemLp (Du n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hbd : ∀ n, lpNorm (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤ M) :
    ∃ (u₀ : Euclid3 → Vec3C) (φ : ℕ → ℕ), StrictMono φ ∧
      MemLp u₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ u (φ k) x - u₀ x) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0) := by
  let ΩR := truncatedDomain Ω R
  have hrow_m (n : ℕ) (j : Fin 3) :
      MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Du n x (j, k)) (ENNReal.ofReal q)
        (volume.restrict ΩR) :=
    memLp_piLp_iff.mpr fun k ↦ memLp_piLp_apply (hDu n) (j, k)
  refine rellich_piLp_truncatedDomain (M := M) hΩ hR hcompl hq u
    (fun n j x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Du n x (j, k))
    (fun n j k ↦ hgrad n j k) hu hrow_m (fun n j ↦ ?_)
  have h1 : lpNorm (fun x ↦ u n x j) (ENNReal.ofReal q) (volume.restrict ΩR) ≤
      lpNorm (u n) (ENNReal.ofReal q) (volume.restrict ΩR) := lpNorm_piLp_apply_le (hu n) j
  have h2 : lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Du n x (j, k)) (ENNReal.ofReal q)
      (volume.restrict ΩR) ≤ lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict ΩR) :=
    lpNorm_mono_of_ae_le (hrow_m n j).aestronglyMeasurable (hDu n) (Eventually.of_forall fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j' : Fin 3 ↦ ∑ k : Fin 3, ‖Du n x (j', k)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  linarith [hbd n]

/-- $W^{2,q}(\Omega_R; \mathbb{C}^3) \hookrightarrow W^{1,q}(\Omega_R; \mathbb{C}^3)$
Rellich–Kondrachov compactness. -/
theorem rellich_w2q_to_w1q_truncatedDomain {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 ≤ q)
    {M : ℝ} (u : ℕ → Euclid3 → Vec3C) (Du : ℕ → Euclid3 → Mat3C) (D2u : ℕ → Euclid3 → Hess3C)
    (hhess : ∀ n, HasWeakSpatialHessVec (truncatedDomain Ω R) (u n) (Du n) (D2u n))
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDu : ∀ n, MemLp (Du n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hD2u : ∀ n, MemLp (D2u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hbd : ∀ n, lpNorm (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤ M) :
    ∃ (u₀ : Euclid3 → Vec3C) (Du₀ : Euclid3 → Mat3C) (φ : ℕ → ℕ), StrictMono φ ∧
      MemLp u₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
      MemLp Du₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ∧
      HasWeakSpatialGradVec (truncatedDomain Ω R) u₀ Du₀ ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ u (φ k) x - u₀ x) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ Du (φ k) x - Du₀ x) (ENNReal.ofReal q)
        (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0) := by
  let ΩR := truncatedDomain Ω R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have hfin : IsFiniteMeasure (volume.restrict ΩR) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  obtain ⟨u₀, φ₁, hφ₁, hu₀_m, hu₀_t⟩ := rellich_vec_truncatedDomain (M := M) hΩ hR hcompl hq u Du
    (fun n ↦ (hhess n).1) hu hDu
    (fun n ↦ by
      have h0 : 0 ≤ lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) := ENNReal.toReal_nonneg
      linarith [hbd n])
  have hslice_m (n : ℕ) (p : Fin 3 × Fin 3) :
      MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2u (φ₁ n) x (p.1, p.2, l))
        (ENNReal.ofReal q) (volume.restrict ΩR) :=
    memLp_piLp_iff.mpr fun l ↦ memLp_piLp_apply (hD2u (φ₁ n)) (p.1, p.2, l)
  obtain ⟨Du₀, φ₂, hφ₂, hDu₀_m, hDu₀_t⟩ := rellich_piLp_truncatedDomain (M := M) hΩ hR hcompl hq
    (fun n ↦ Du (φ₁ n))
    (fun n p x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2u (φ₁ n) x (p.1, p.2, l))
    (fun n p l ↦ ((hhess (φ₁ n)).2 p.1 p.2 l).2)
    (fun n ↦ hDu (φ₁ n)) hslice_m
    (fun n p ↦ by
      have h1 : lpNorm (fun x ↦ Du (φ₁ n) x p) (ENNReal.ofReal q) (volume.restrict ΩR) ≤
          lpNorm (Du (φ₁ n)) (ENNReal.ofReal q) (volume.restrict ΩR) :=
        lpNorm_piLp_apply_le (hDu (φ₁ n)) p
      have h2 : lpNorm (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2u (φ₁ n) x (p.1, p.2, l))
          (ENNReal.ofReal q) (volume.restrict ΩR) ≤
          lpNorm (D2u (φ₁ n)) (ENNReal.ofReal q) (volume.restrict ΩR) :=
        lpNorm_mono_of_ae_le (hslice_m n p).aestronglyMeasurable (hD2u (φ₁ n))
          (Eventually.of_forall fun x ↦ by
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            have hstep1 : ∑ l : Fin 3, ‖D2u (φ₁ n) x (p.1, p.2, l)‖ ^ 2 ≤
                ∑ kl : Fin 3 × Fin 3, ‖D2u (φ₁ n) x (p.1, kl.1, kl.2)‖ ^ 2 := by
              rw [Fintype.sum_prod_type]
              exact Finset.single_le_sum
                (f := fun k' : Fin 3 ↦ ∑ l : Fin 3, ‖D2u (φ₁ n) x (p.1, k', l)‖ ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2)
            exact hstep1.trans (Finset.single_le_sum
              (f := fun j' : Fin 3 ↦ ∑ kl : Fin 3 × Fin 3, ‖D2u (φ₁ n) x (j', kl.1, kl.2)‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.1)))
      have h0 : 0 ≤ lpNorm (u (φ₁ n)) (ENNReal.ofReal q) (volume.restrict ΩR) :=
        ENNReal.toReal_nonneg
      linarith [hbd (φ₁ n)])
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hu_lim := hu₀_t.comp hφ₂.tendsto_atTop
  have hgrad₀ : HasWeakSpatialGradVec ΩR u₀ Du₀ := by
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
    have hweak_part (j k : Fin 3) (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
        (hpart_wk : ∀ n, HasMultiIndexWeakDeriv ΩR (unitMultiIndex k)
          (fun x ↦ part (u n x j)) (fun x ↦ part (Du n x (j, k)))) :
        HasMultiIndexWeakDeriv ΩR (unitMultiIndex k)
          (fun x ↦ part (u₀ x j)) (fun x ↦ part (Du₀ x (j, k))) := by
      have hm_u0 := part.comp_memLp' (memLp_piLp_apply hu₀_m j)
      have hm_Du0 := part.comp_memLp' (memLp_piLp_apply hDu₀_m (j, k))
      refine ⟨IntegrableOn.locallyIntegrableOn (hm_u0.integrable hq1),
        IntegrableOn.locallyIntegrableOn (hm_Du0.integrable hq1), fun ψ hψ ↦ ?_⟩
      have htu : Tendsto (fun m ↦ lpNorm (fun x ↦ part (u (φ m) x j) - part (u₀ x j))
          (ENNReal.ofReal q) (volume.restrict ΩR)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ by
          have heq : (fun x ↦ part (u (φ m) x j) - part (u₀ x j)) =
              fun x ↦ part ((u (φ m) x - u₀ x) j) := by ext x; rw [← map_sub]; rfl
          rw [heq]
          exact (lpNorm_part_scalar_le part hpb (memLp_piLp_apply ((hu (φ m)).sub hu₀_m) j)).trans
            (lpNorm_piLp_apply_le ((hu (φ m)).sub hu₀_m) j)) hu_lim
      have htDu : Tendsto (fun m ↦ lpNorm (fun x ↦ part (Du (φ m) x (j, k)) - part (Du₀ x (j, k)))
          (ENNReal.ofReal q) (volume.restrict ΩR)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ by
          have heq : (fun x ↦ part (Du (φ m) x (j, k)) - part (Du₀ x (j, k))) =
              fun x ↦ part ((Du (φ m) x - Du₀ x) (j, k)) := by ext x; rw [← map_sub]; rfl
          rw [heq]
          exact (lpNorm_part_scalar_le part hpb
            (memLp_piLp_apply ((hDu (φ m)).sub hDu₀_m) (j, k))).trans
            (lpNorm_piLp_apply_le ((hDu (φ m)).sub hDu₀_m) (j, k))) hDu₀_t
      have hL := tendsto_setIntegral_mul_of_lpNorm_tendsto_zero hsub hq
        (fun m ↦ part.comp_memLp' (memLp_piLp_apply (hu (φ m)) j))
        hm_u0 htu (hψ.multiIndexPartialDeriv (unitMultiIndex k))
      have hR := (tendsto_setIntegral_mul_of_lpNorm_tendsto_zero hsub hq
        (fun m ↦ part.comp_memLp' (memLp_piLp_apply (hDu (φ m)) (j, k)))
        hm_Du0 htDu hψ).const_mul ((-1 : ℝ) ^ multiIndexAbs (unitMultiIndex k))
      exact tendsto_nhds_unique (hL.congr fun m ↦ (hpart_wk (φ m)).2.2 ψ hψ) hR
    intro j k
    exact ⟨hweak_part j k Complex.reCLM Complex.abs_re_le_norm (fun n ↦ ((hhess n).1 j k).1),
      hweak_part j k Complex.imCLM Complex.abs_im_le_norm (fun n ↦ ((hhess n).1 j k).2)⟩
  exact ⟨u₀, Du₀, φ, hφ, hu₀_m, hDu₀_m, hgrad₀, hu_lim, hDu₀_t⟩

/-- Ehrling / $W^{2,q}$ gradient interpolation on $\Omega_R$: for every $\varepsilon > 0$ there
exists $C_\varepsilon > 0$ such that
$\|Du\|_{L^q(\Omega_R)} \le \varepsilon \|D^2 u\|_{L^q(\Omega_R)}
+ C_\varepsilon \|u\|_{L^q(\Omega_R)}$. -/
theorem exists_w2q_grad_interpolation_truncatedDomain {Ω : Set Euclid3} {R q ε : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 ≤ q) (hε : 0 < ε) :
    let ΩR := truncatedDomain Ω R
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C),
      HasWeakSpatialHessVec ΩR u Du D2u →
      MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) →
      MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) →
      MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) →
      lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR) ≤
        ε * lpNorm D2u (ENNReal.ofReal q) (volume.restrict ΩR) +
          C_ε * lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) := by
  intro ΩR
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  by_contra hno
  push Not at hno
  have hex (n : ℕ) : ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C),
      HasWeakSpatialHessVec ΩR u Du D2u ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      MemLp D2u (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR) = 1 ∧
      ε * lpNorm D2u (ENNReal.ofReal q) (volume.restrict ΩR) +
        ((n : ℝ) + 1) * lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) < 1 := by
    obtain ⟨u, Du, D2u, hh, hu, hDu, hD2u, hgt⟩ := hno ((n : ℝ) + 1) (by positivity)
    have hDu_pos : 0 < lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR) := by
      have h1 : 0 ≤ ε * lpNorm D2u (ENNReal.ofReal q) (volume.restrict ΩR) :=
        mul_nonneg hε.le ENNReal.toReal_nonneg
      have h2 : 0 ≤ ((n : ℝ) + 1) * lpNorm u (ENNReal.ofReal q) (volume.restrict ΩR) :=
        mul_nonneg (by positivity) ENNReal.toReal_nonneg
      linarith
    let c : ℂ := ((lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR))⁻¹ : ℝ)
    have hc_norm : ‖c‖ = (lpNorm Du (ENNReal.ofReal q) (volume.restrict ΩR))⁻¹ := by simp [c]
    refine ⟨c • u, c • Du, c • D2u, hh.smul c, hu.const_smul c, hDu.const_smul c,
      hD2u.const_smul c, ?_, ?_⟩
    · change lpNorm (fun x ↦ c • Du x) (ENNReal.ofReal q) (volume.restrict ΩR) = 1
      rw [lpNorm_const_smul_eq, hc_norm, inv_mul_cancel₀ hDu_pos.ne']
    · change ε * lpNorm (fun x ↦ c • D2u x) (ENNReal.ofReal q) (volume.restrict ΩR) +
          ((n : ℝ) + 1) * lpNorm (fun x ↦ c • u x) (ENNReal.ofReal q) (volume.restrict ΩR) < 1
      rw [lpNorm_const_smul_eq, lpNorm_const_smul_eq, hc_norm]
      have hmul := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hDu_pos)
      rw [inv_mul_cancel₀ hDu_pos.ne'] at hmul
      linarith
  choose u Du D2u hh hu hDu hD2u hDu1 hlt using hex
  have hbd (n : ℕ) :
      lpNorm (u n) (ENNReal.ofReal q) (volume.restrict ΩR) +
        lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict ΩR) +
        lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ 2 + ε⁻¹ := by
    have hu0 : 0 ≤ lpNorm (u n) (ENNReal.ofReal q) (volume.restrict ΩR) := ENNReal.toReal_nonneg
    have hD20 : 0 ≤ lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) := ENNReal.toReal_nonneg
    have h1 : lpNorm (u n) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ 1 := by
      have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [hlt n, mul_nonneg hε.le hD20]
    have h3 : lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ ε⁻¹ := by
      have hlt' : ε * lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ 1 := by
        linarith [hlt n, mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hu0]
      exact (le_div_iff₀' hε).mpr (by linarith) |>.trans_eq (one_div ε)
    linarith [hDu1 n]
  obtain ⟨u₀, Du₀, φ, hφ, hu₀_m, hDu₀_m, hgrad₀, hu_lim, hDu_lim⟩ :=
    rellich_w2q_to_w1q_truncatedDomain hΩ hR hcompl hq u Du D2u hh hu hDu hD2u hbd
  have hu_to_zero : Tendsto (fun k ↦ lpNorm (u (φ k)) (ENNReal.ofReal q) (volume.restrict ΩR))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    dsimp only [Function.comp_apply]
    have hD20 : 0 ≤ lpNorm (D2u (φ k)) (ENNReal.ofReal q) (volume.restrict ΩR) :=
      ENNReal.toReal_nonneg
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]
    nlinarith [hlt (φ k), mul_nonneg hε.le hD20]
  have hu₀_zero_norm : lpNorm u₀ (ENNReal.ofReal q) (volume.restrict ΩR) = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using hu_to_zero.add hu_lim) fun k ↦ ?_)
      ENNReal.toReal_nonneg
    have h1 := lpNorm_add_le_of_memLp hp1 (hu (φ k)) ((hu (φ k)).sub hu₀_m).neg
    rw [show u (φ k) + -(u (φ k) - u₀) = u₀ by ext x; simp,
      show lpNorm (-(u (φ k) - u₀)) (ENNReal.ofReal q) (volume.restrict ΩR) =
        lpNorm (fun x ↦ u (φ k) x - u₀ x) (ENNReal.ofReal q) (volume.restrict ΩR) by
          rw [lpNorm, eLpNorm_neg]; rfl] at h1
    exact h1
  have hu₀_ae_zero : u₀ =ᵐ[volume.restrict ΩR] 0 :=
    (eLpNorm_eq_zero_iff (by positivity : ENNReal.ofReal q ≠ 0)).mp
      ((ENNReal.toReal_eq_zero_iff _).mp hu₀_zero_norm |>.resolve_right hu₀_m.eLpNorm_ne_top)
  have hDu₀_norm_zero : lpNorm Du₀ (ENNReal.ofReal q) (volume.restrict ΩR) = 0 := by
    rw [lpNorm_congr_ae ((hgrad₀.congr_ae hu₀_ae_zero EventuallyEq.rfl).ae_eq
      (isOpen_truncatedDomain hΩ.isOpen R) (hasWeakSpatialGradVec_zero ΩR)), lpNorm,
      eLpNorm_zero]; simp
  have h1_le (k : ℕ) : (1 : ℝ) ≤
      lpNorm (fun x ↦ Du (φ k) x - Du₀ x) (ENNReal.ofReal q) (volume.restrict ΩR) := by
    have htri := lpNorm_add_le_of_memLp hp1 ((hDu (φ k)).sub hDu₀_m) hDu₀_m
    rwa [show (Du (φ k) - Du₀) + Du₀ = Du (φ k) by ext x; simp, hDu1 (φ k),
      hDu₀_norm_zero, add_zero] at htri
  linarith [ge_of_tendsto' hDu_lim h1_le]

end TruncatedDomainSobolev

/-! ### Weak Sequential Compactness of $L^q$ and Weak Closure of Stokes Solutions -/

section WeakCompactnessAndClosure

private lemma tendsto_toWeakSpace_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {u : ℕ → E} {u₀ : E} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E u₀)) ↔
      ∀ Λ : StrongDual 𝕜 E, Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 (Λ u₀)) :=
  (Topology.IsInducing.mk (f := fun (x : WeakSpace 𝕜 E) (Λ : StrongDual 𝕜 E) ↦ Λ x) rfl
    |>.tendsto_nhds_iff).trans tendsto_pi_nhds

private lemma memLp_ofReal_of_isSmoothCompactSupportedOn {D : Set Euclid3} {r : ℝ}
    [IsFiniteMeasure (volume.restrict D)] {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn D ψ) :
    MemLp (fun x ↦ (ψ x : ℂ)) (ENNReal.ofReal r) (volume.restrict D) := by
  obtain ⟨B, hB⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  exact MemLp.of_bound (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Complex.norm_real] using hB x)

/-- Weak sequential compactness of bounded sequences in $L^q(\mu; F)$ for $1 < q < \infty$ and
any complex Hilbert space $F$. -/
theorem exists_weak_subseq_lp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {μ : Measure Euclid3} {q M : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (u : ℕ → Lp F (ENNReal.ofReal q) μ) (hbd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (u₀ : Lp F (ENNReal.ofReal q) μ) (φ : ℕ → ℕ), StrictMono φ ∧ ‖u₀‖ ≤ M ∧
      Tendsto (fun k ↦ toWeakSpace ℂ (Lp F (ENNReal.ofReal q) μ) (u (φ k)))
        atTop (𝓝 (toWeakSpace ℂ (Lp F (ENNReal.ofReal q) μ) u₀)) := by
  have hp_gt : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq
  have : UniformConvexSpace F := @InnerProductSpace.toUniformConvexSpace F _
    InnerProductSpace.complexToReal
  have hrefl := MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (E := F) (μ := μ)
    hp_gt ENNReal.ofReal_ne_top
  have hcomp : IsCompact (toWeakSpace ℂ (Lp F (ENNReal.ofReal q) μ) ''
      closedBall (0 : Lp F (ENNReal.ofReal q) μ) M) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, φ, hφ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp) (x := fun n ↦ toWeakSpace ℂ _ (u n))
      fun n ↦ ⟨u n, mem_closedBall_zero_iff.mpr (hbd n), rfl⟩
  exact ⟨u₀, φ, hφ, mem_closedBall_zero_iff.mp hu₀, hlim⟩

/-- Weak convergence in $L^q(D; \mathbb{C})$ implies convergence of pairings against every
$g \in L^{q'}(D; \mathbb{C})$. -/
theorem tendsto_setIntegral_mul_of_tendsto_toWeakSpace_lp {D : Set Euclid3} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → Lp ℂ (ENNReal.ofReal q) (volume.restrict D)}
    {u₀ : Lp ℂ (ENNReal.ofReal q) (volume.restrict D)}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℂ (Lp ℂ (ENNReal.ofReal q) (volume.restrict D)) (u k))
      atTop (𝓝 (toWeakSpace ℂ (Lp ℂ (ENNReal.ofReal q) (volume.restrict D)) u₀)))
    {g : Euclid3 → ℂ}
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict D)) :
    Tendsto (fun k ↦ ∫ x in D, u k x * g x) atTop (𝓝 (∫ x in D, u₀ x * g x)) := by
  have hrconj : q.HolderConjugate (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
  have hconj : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q⁻¹ + (q - 1) / q = 1 := by field_simp [show q ≠ 0 by linarith]; ring
    rw [hsum, ENNReal.ofReal_one]
  have : (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) := hconj.symm
  have hint (f : Lp ℂ (ENNReal.ofReal q) (volume.restrict D)) :
      Integrable (fun x ↦ f x * g x) (volume.restrict D) :=
    (hg.integrable_mul (Lp.memLp f)).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  let Λ : StrongDual ℂ (Lp ℂ (ENNReal.ofReal q) (volume.restrict D)) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x in D, f x * g x
        map_add' := fun f₁ f₂ ↦ by
          have hae : (fun x ↦ (f₁ + f₂) x * g x) =ᵐ[volume.restrict D]
              fun x ↦ f₁ x * g x + f₂ x * g x :=
            (Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add (hint f₁) (hint f₂)]
        map_smul' := fun c f ↦ by
          have hae : (fun x ↦ (c • f) x * g x) =ᵐ[volume.restrict D]
              fun x ↦ c * (f x * g x) :=
            (Lp.coeFn_smul c f).mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul]; rfl }
      (lpNorm g (ENNReal.ofReal (q / (q - 1))) (volume.restrict D)) fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hlint : ∫⁻ x in D, ‖f x * g x‖ₑ ≤
            eLpNorm f (ENNReal.ofReal q) (volume.restrict D) *
              eLpNorm g (ENNReal.ofReal (q / (q - 1))) (volume.restrict D) := by
          rw [show (fun x ↦ ‖f x * g x‖ₑ) = fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ by ext x; simp [eNorm_mul]]
          refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict D) hrconj
            (Lp.memLp f).aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm).trans_eq ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
              (Lp.memLp f).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
              hg.aestronglyMeasurable,
            ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hg.eLpNorm_ne_top) hlint
        rwa [← ofReal_integral_norm_eq_lintegral_eNorm (hint f),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
          ENNReal.toReal_mul, ← Lp.norm_def, mul_comm] at htr
  exact (tendsto_toWeakSpace_iff.mp hlim) Λ

private lemma tendsto_setIntegral_mul_complex_of_strong {D : Set Euclid3} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {fseq : ℕ → Euclid3 → ℂ} {f0 : Euclid3 → ℂ}
    (hfm : ∀ k, MemLp (fseq k) (ENNReal.ofReal q) (volume.restrict D))
    (hf0m : MemLp f0 (ENNReal.ofReal q) (volume.restrict D))
    (ht : Tendsto (fun k ↦ lpNorm (fun x ↦ fseq k x - f0 x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0))
    {g : Euclid3 → ℂ} (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict D)) :
    Tendsto (fun k ↦ ∫ x in D, fseq k x * g x) atTop (𝓝 (∫ x in D, f0 x * g x)) := by
  have hnorm_t : Tendsto (fun k ↦ (hfm k).toLp (fseq k)) atTop (𝓝 (hf0m.toLp f0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine ht.congr fun k ↦ ?_
    rw [Lp.norm_def, lpNorm]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub ((hfm k).toLp (fseq k)) (hf0m.toLp f0),
      (hfm k).coeFn_toLp, hf0m.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hw := (toWeakSpaceCLM ℂ _).continuous.continuousAt.tendsto.comp hnorm_t
  have hpair := tendsto_setIntegral_mul_of_tendsto_toWeakSpace_lp hq hw hg
  rw [integral_congr_ae (hf0m.coeFn_toLp.mono fun x hx ↦ by rw [hx])] at hpair
  exact hpair.congr fun k ↦ integral_congr_ae ((hfm k).coeFn_toLp.mono fun x hx ↦ by rw [hx])

private lemma tendsto_setIntegral_proj_of_weak {ι : Type*} [Fintype ι] {D : Set Euclid3} {q : ℝ}
    (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {vseq : ℕ → Lp (EuclideanSpace ℂ ι) (ENNReal.ofReal q) (volume.restrict D)}
    {v0 : Lp (EuclideanSpace ℂ ι) (ENNReal.ofReal q) (volume.restrict D)}
    (hw : Tendsto (fun k ↦ toWeakSpace ℂ _ (vseq k)) atTop (𝓝 (toWeakSpace ℂ _ v0)))
    (i : ι) {g : Euclid3 → ℂ}
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict D)) :
    Tendsto (fun k ↦ ∫ x in D, vseq k x i * g x) atTop (𝓝 (∫ x in D, v0 x i * g x)) := by
  let P_lin : Lp (EuclideanSpace ℂ ι) (ENNReal.ofReal q) (volume.restrict D) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume.restrict D) :=
    { toFun := fun v ↦ (memLp_piLp_apply (Lp.memLp v) i).toLp (fun x ↦ v x i)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_piLp_apply (Lp.memLp (v₁ + v₂)) i).coeFn_toLp,
          Lp.coeFn_add ((memLp_piLp_apply (Lp.memLp v₁) i).toLp _)
            ((memLp_piLp_apply (Lp.memLp v₂) i).toLp _),
          (memLp_piLp_apply (Lp.memLp v₁) i).coeFn_toLp,
          (memLp_piLp_apply (Lp.memLp v₂) i).coeFn_toLp,
          Lp.coeFn_add v₁ v₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, PiLp.add_apply]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(memLp_piLp_apply (Lp.memLp (c • v)) i).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_piLp_apply (Lp.memLp v) i).toLp _),
          (memLp_piLp_apply (Lp.memLp v) i).coeFn_toLp, Lp.coeFn_smul c v] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, PiLp.smul_apply] }
  let P := P_lin.mkContinuous 1 fun v ↦ by
    have hv := Lp.memLp v
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    change (eLpNorm ((memLp_piLp_apply hv i).toLp (fun x ↦ v x i)) _ _).toReal ≤
      (eLpNorm v _ _).toReal
    rw [eLpNorm_congr_ae (memLp_piLp_apply hv i).coeFn_toLp]
    exact lpNorm_piLp_apply_le hv i
  have hw_i : Tendsto (fun k ↦ toWeakSpace ℂ _ (P (vseq k)))
      atTop (𝓝 (toWeakSpace ℂ _ (P v0))) := by
    rw [tendsto_toWeakSpace_iff]
    exact fun Λ ↦ (tendsto_toWeakSpace_iff.mp hw) (Λ.comp P)
  have hpair := tendsto_setIntegral_mul_of_tendsto_toWeakSpace_lp hq hw_i hg
  have hP_ae (v : Lp (EuclideanSpace ℂ ι) (ENNReal.ofReal q) (volume.restrict D)) :
      (fun x ↦ P v x * g x) =ᵐ[volume.restrict D] fun x ↦ v x i * g x :=
    (memLp_piLp_apply (Lp.memLp v) i).coeFn_toLp.mono fun x hx ↦ by
      change (memLp_piLp_apply (Lp.memLp v) i).toLp (fun y ↦ v y i) x * g x = v x i * g x
      rw [hx]
  rw [integral_congr_ae (hP_ae v0)] at hpair
  exact hpair.congr fun k ↦ integral_congr_ae (hP_ae (vseq k))

private lemma hasComplexMultiIndexWeakDeriv_of_pair_tendsto {D : Set Euclid3} {q : ℝ}
    (hq : 1 ≤ q) [IsFiniteMeasure (volume.restrict D)]
    {fseq : ℕ → Euclid3 → ℂ} {f0 : Euclid3 → ℂ}
    {gseq : ℕ → Euclid3 → ℂ} {g0 : Euclid3 → ℂ} {α : Fin 3 → ℕ}
    (hfm : ∀ k, MemLp (fseq k) (ENNReal.ofReal q) (volume.restrict D))
    (hf0m : MemLp f0 (ENNReal.ofReal q) (volume.restrict D))
    (hgm : ∀ k, MemLp (gseq k) (ENNReal.ofReal q) (volume.restrict D))
    (hg0m : MemLp g0 (ENNReal.ofReal q) (volume.restrict D))
    (hwk : ∀ k, HasComplexMultiIndexWeakDeriv D α (fseq k) (gseq k))
    (hf_p : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn D ψ →
      Tendsto (fun k ↦ ∫ x in D, fseq k x * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in D, f0 x * (ψ x : ℂ))))
    (hg_p : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn D ψ →
      Tendsto (fun k ↦ ∫ x in D, gseq k x * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in D, g0 x * (ψ x : ℂ)))) :
    HasComplexMultiIndexWeakDeriv D α f0 g0 := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq).out
  have hre_im (part : ℂ →L[ℝ] ℝ)
      (hp_wk : ∀ k, HasMultiIndexWeakDeriv D α (fun x ↦ part (fseq k x))
        (fun x ↦ part (gseq k x))) :
      HasMultiIndexWeakDeriv D α (fun x ↦ part (f0 x)) (fun x ↦ part (g0 x)) := by
    refine ⟨IntegrableOn.locallyIntegrableOn ((part.comp_memLp' hf0m).integrable hp1),
      IntegrableOn.locallyIntegrableOn ((part.comp_memLp' hg0m).integrable hp1), fun ψ hψ ↦ ?_⟩
    have hψa := hψ.multiIndexPartialDeriv α
    have hint_c {h : Euclid3 → ℂ} (hh : MemLp h (ENNReal.ofReal q) (volume.restrict D))
        {χ : Euclid3 → ℝ} (hχ : IsSmoothCompactSupportedOn D χ) :
        part (∫ x in D, h x * (χ x : ℂ)) = ∫ x in D, part (h x) * χ x := by
      rw [← part.integral_comp_comm (integrable_mul_ofReal_scs hq hh hχ)]
      congr 1; ext x; rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    have hL := (part.continuous.tendsto _).comp (hf_p _ hψa)
    have hR := ((part.continuous.tendsto _).comp (hg_p _ hψ)).const_mul
      ((-1 : ℝ) ^ multiIndexAbs α)
    rw [hint_c hf0m hψa] at hL; rw [hint_c hg0m hψ] at hR
    have heq_k (k : ℕ) : part (∫ x in D, fseq k x * (multiIndexPartialDeriv α ψ x : ℂ)) =
        (-1 : ℝ) ^ multiIndexAbs α * part (∫ x in D, gseq k x * (ψ x : ℂ)) := by
      rw [hint_c (hfm k) hψa, hint_c (hgm k) hψ]; exact (hp_wk k).2.2 ψ hψ
    exact tendsto_nhds_unique (hL.congr heq_k) hR
  exact ⟨hre_im Complex.reCLM fun k ↦ (hwk k).1, hre_im Complex.imCLM fun k ↦ (hwk k).2⟩

private lemma isDistributionalStokes_of_strong_tendsto {D : Set Euclid3} {q s₀ : ℝ}
    (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] [IsFiniteMeasure (volume.restrict D)]
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    {F u : ℕ → Euclid3 → Vec3C} {pi : ℕ → Euclid3 → ℂ}
    {F₀ u₀ : Euclid3 → Vec3C} {pi₀ : Euclid3 → ℂ}
    (hdist : ∀ k, IsDistributionalOseenResolventOn D 0 0 (s k) (F k) (u k) (pi k))
    (hF : ∀ k, MemLp (F k) (ENNReal.ofReal q) (volume.restrict D))
    (hF₀ : MemLp F₀ (ENNReal.ofReal q) (volume.restrict D))
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal q) (volume.restrict D))
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) (volume.restrict D))
    (hpi : ∀ k, MemLp (pi k) (ENNReal.ofReal q) (volume.restrict D))
    (hpi₀ : MemLp pi₀ (ENNReal.ofReal q) (volume.restrict D))
    (hF_lim : Tendsto (fun k ↦ lpNorm (fun x ↦ F k x - F₀ x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0))
    (hu_lim : Tendsto (fun k ↦ lpNorm (fun x ↦ u k x - u₀ x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0))
    (hpi_lim : Tendsto (fun k ↦ lpNorm (fun x ↦ pi k x - pi₀ x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0)) :
    IsDistributionalOseenResolventOn D 0 0 s₀ F₀ u₀ pi₀ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := (fact_one_le_ofReal hq.le).out
  have hcomp_lim {vseq : ℕ → Euclid3 → Vec3C} {v0 : Euclid3 → Vec3C}
      (hvm : ∀ k, MemLp (vseq k) (ENNReal.ofReal q) (volume.restrict D))
      (hv0m : MemLp v0 (ENNReal.ofReal q) (volume.restrict D))
      (ht : Tendsto (fun k ↦ lpNorm (fun x ↦ vseq k x - v0 x) (ENNReal.ofReal q)
        (volume.restrict D)) atTop (𝓝 0))
      (j : Fin 3) {g : Euclid3 → ℂ}
      (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict D)) :
      Tendsto (fun k ↦ ∫ x in D, vseq k x j * g x) atTop (𝓝 (∫ x in D, v0 x j * g x)) :=
    tendsto_setIntegral_mul_complex_of_strong hq (fun k ↦ memLp_piLp_apply (hvm k) j)
      (memLp_piLp_apply hv0m j)
      (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
        (fun k ↦ lpNorm_piLp_apply_le ((hvm k).sub hv0m) j) ht) hg
  refine ⟨IntegrableOn.locallyIntegrableOn (hu₀.integrable hp1),
    IntegrableOn.locallyIntegrableOn (hpi₀.integrable hp1),
    IntegrableOn.locallyIntegrableOn (hF₀.integrable hp1), ?_, ?_⟩
  · intro φ hφ
    have hdφ (k : Fin 3) : IsSmoothCompactSupportedOn D (partialDerivReal k φ) := by
      simpa [multiIndexPartialDeriv_unitMultiIndex] using
        hφ.multiIndexPartialDeriv (unitMultiIndex k)
    have hsum_t : Tendsto (fun m ↦ ∑ k : Fin 3, ∫ x in D, u m x k * (partialDerivReal k φ x : ℂ))
        atTop (𝓝 (∑ k : Fin 3, ∫ x in D, u₀ x k * (partialDerivReal k φ x : ℂ))) :=
      tendsto_finsetSum Finset.univ fun k _ ↦
        hcomp_lim hu hu₀ hu_lim k (memLp_ofReal_of_isSmoothCompactSupportedOn (hdφ k))
    have heq_m (m : ℕ) : (∑ k : Fin 3, ∫ x in D, u m x k * (partialDerivReal k φ x : ℂ)) = 0 := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦
        integrable_mul_ofReal_scs hq.le (memLp_piLp_apply (hu m) k) (hdφ k)]
      exact (hdist m).2.2.2.1 φ hφ
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_mul_ofReal_scs hq.le (memLp_piLp_apply hu₀ k) (hdφ k)]
    exact tendsto_nhds_unique (hsum_t.congr heq_m) tendsto_const_nhds
  · intro Φ hΦ
    have hdΦ (j k : Fin 3) : IsSmoothCompactSupportedOn D (partialDerivReal k (fun y ↦ Φ y j)) := by
      simpa [multiIndexPartialDeriv_unitMultiIndex] using
        (hΦ j).multiIndexPartialDeriv (unitMultiIndex k)
    have hddΦ (j k : Fin 3) : IsSmoothCompactSupportedOn D
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j)) :=
      (hΦ j).multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
    let lapΦ : Fin 3 → Euclid3 → ℂ := fun j x ↦
      ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
        (fun y ↦ Φ y j) x : ℂ)
    let divΦ : Euclid3 → ℂ := fun x ↦ ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)
    have hlap_m (j : Fin 3) : MemLp (lapΦ j) (ENNReal.ofReal (q / (q - 1))) (volume.restrict D) :=
      memLp_finsetSum Finset.univ fun k _ ↦ memLp_ofReal_of_isSmoothCompactSupportedOn (hddΦ j k)
    have hdiv_m : MemLp divΦ (ENNReal.ofReal (q / (q - 1))) (volume.restrict D) :=
      memLp_finsetSum Finset.univ fun k _ ↦ memLp_ofReal_of_isSmoothCompactSupportedOn (hdΦ k k)
    have hsplit (s' : ℝ) (v : Euclid3 → Vec3C) (p : Euclid3 → ℂ)
        (hv : MemLp v (ENNReal.ofReal q) (volume.restrict D))
        (hp : MemLp p (ENNReal.ofReal q) (volume.restrict D)) :
        ∫ x in D, ((∑ j : Fin 3, v x j *
          ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ) -
            (0 : ℝ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
            (0 : ℝ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
              (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
            (∑ k : Fin 3, (multiIndexPartialDeriv
              (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
            (0 : ℝ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
          p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
        (Complex.I * (s' : ℂ)) * (∑ j : Fin 3, ∫ x in D, v x j * (Φ x j : ℂ)) -
          (∑ j : Fin 3, ∫ x in D, v x j * lapΦ j x) - ∫ x in D, p x * divΦ x := by
      have hint1 (j : Fin 3) : Integrable (fun x ↦ v x j * ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ)))
          (volume.restrict D) := by
        rw [show (fun x ↦ v x j * ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ))) =
            fun x ↦ (Complex.I * (s' : ℂ)) * (v x j * (Φ x j : ℂ)) by ext x; ring]
        exact (integrable_mul_ofReal_scs hq.le (memLp_piLp_apply hv j) (hΦ j)).const_mul _
      have hint2 (j : Fin 3) : Integrable (fun x ↦ v x j * lapΦ j x) (volume.restrict D) := by
        rw [show (fun x ↦ v x j * lapΦ j x) = fun x ↦ ∑ k : Fin 3, v x j *
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ) by
          ext x; simp [lapΦ, Finset.mul_sum]]
        exact integrable_finsetSum Finset.univ fun k _ ↦
          integrable_mul_ofReal_scs hq.le (memLp_piLp_apply hv j) (hddΦ j k)
      have hint3 : Integrable (fun x ↦ p x * divΦ x) (volume.restrict D) := by
        rw [show (fun x ↦ p x * divΦ x) = fun x ↦ ∑ k : Fin 3, p x *
            (partialDerivReal k (fun y ↦ Φ y k) x : ℂ) by ext x; simp [divΦ, Finset.mul_sum]]
        exact integrable_finsetSum Finset.univ fun k _ ↦
          integrable_mul_ofReal_scs hq.le hp (hdΦ k k)
      have hcongr : ∀ x : Euclid3,
          ((∑ j : Fin 3, v x j *
            ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ) -
              (0 : ℝ) * ((crossE1Euclid3 (WithLp.toLp 2 (Φ x)) j : ℝ) : ℂ) +
              (0 : ℝ) * (∑ k : Fin 3, ((crossE1Euclid3 x k : ℝ) : ℂ) *
                (partialDerivReal k (fun y ↦ Φ y j) x : ℂ)) -
              (∑ k : Fin 3, (multiIndexPartialDeriv
                (unitMultiIndex k + unitMultiIndex k) (fun y ↦ Φ y j) x : ℂ)) +
              (0 : ℝ) * (partialDerivReal 0 (fun y ↦ Φ y j) x : ℂ))) -
            p x * ∑ k : Fin 3, (partialDerivReal k (fun y ↦ Φ y k) x : ℂ)) =
          ((∑ j : Fin 3, v x j * ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ))) -
            (∑ j : Fin 3, v x j * lapΦ j x)) - p x * divΦ x := by
        intro x; simp [lapΦ, divΦ, mul_sub, Finset.sum_sub_distrib]
      have hs1 : Integrable (fun x ↦ ∑ j : Fin 3, v x j * ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ)))
          (volume.restrict D) := integrable_finsetSum Finset.univ fun j _ ↦ hint1 j
      have hs2 : Integrable (fun x ↦ ∑ j : Fin 3, v x j * lapΦ j x) (volume.restrict D) :=
        integrable_finsetSum Finset.univ fun j _ ↦ hint2 j
      have hs12 : Integrable (fun x ↦
          (∑ j : Fin 3, v x j * ((Complex.I * (s' : ℂ)) * (Φ x j : ℂ))) -
          (∑ j : Fin 3, v x j * lapΦ j x)) (volume.restrict D) := hs1.sub hs2
      rw [integral_congr_ae (Eventually.of_forall hcongr), integral_sub hs12 hint3,
        integral_sub hs1 hs2, integral_finsetSum Finset.univ fun j _ ↦ hint1 j,
        integral_finsetSum Finset.univ fun j _ ↦ hint2 j, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]; congr 1; ext x; ring
    have hL_t : Tendsto (fun m ↦
        (Complex.I * (s m : ℂ)) * (∑ j : Fin 3, ∫ x in D, u m x j * (Φ x j : ℂ)) -
          (∑ j : Fin 3, ∫ x in D, u m x j * lapΦ j x) - ∫ x in D, pi m x * divΦ x) atTop
        (𝓝 ((Complex.I * (s₀ : ℂ)) * (∑ j : Fin 3, ∫ x in D, u₀ x j * (Φ x j : ℂ)) -
          (∑ j : Fin 3, ∫ x in D, u₀ x j * lapΦ j x) - ∫ x in D, pi₀ x * divΦ x)) :=
      ((((Complex.continuous_ofReal.tendsto s₀).comp hs).const_mul Complex.I).mul
        (tendsto_finsetSum Finset.univ fun j _ ↦
          hcomp_lim hu hu₀ hu_lim j (memLp_ofReal_of_isSmoothCompactSupportedOn (hΦ j)))
        |>.sub (tendsto_finsetSum Finset.univ fun j _ ↦ hcomp_lim hu hu₀ hu_lim j (hlap_m j)))
        |>.sub (tendsto_setIntegral_mul_complex_of_strong hq hpi hpi₀ hpi_lim hdiv_m)
    have hR_t : Tendsto (fun m ↦ ∑ j : Fin 3, ∫ x in D, F m x j * (Φ x j : ℂ)) atTop
        (𝓝 (∑ j : Fin 3, ∫ x in D, F₀ x j * (Φ x j : ℂ))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        hcomp_lim hF hF₀ hF_lim j (memLp_ofReal_of_isSmoothCompactSupportedOn (hΦ j))
    have heq_m (m : ℕ) :
        (Complex.I * (s m : ℂ)) * (∑ j : Fin 3, ∫ x in D, u m x j * (Φ x j : ℂ)) -
          (∑ j : Fin 3, ∫ x in D, u m x j * lapΦ j x) - ∫ x in D, pi m x * divΦ x =
        ∑ j : Fin 3, ∫ x in D, F m x j * (Φ x j : ℂ) := by
      rw [← hsplit (s m) (u m) (pi m) (hu m) (hpi m), (hdist m).2.2.2.2 Φ hΦ,
        integral_finsetSum Finset.univ fun j _ ↦
          integrable_mul_ofReal_scs hq.le (memLp_piLp_apply (hF m) j) (hΦ j)]
    rw [hsplit s₀ u₀ pi₀ hu₀ hpi₀, integral_finsetSum Finset.univ fun j _ ↦
      integrable_mul_ofReal_scs hq.le (memLp_piLp_apply hF₀ j) (hΦ j)]
    exact tendsto_nhds_unique (hL_t.congr heq_m) hR_t

private lemma hasZeroDirichletTraceOn_of_strong_limit {D : Set Euclid3} {R q : ℝ}
    (hopen : IsOpen D) (hR : 0 < R) (hsub : D ⊆ ball 0 R) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] {u : ℕ → Euclid3 → Vec3C} {Du : ℕ → Euclid3 → Mat3C}
    {u₀ : Euclid3 → Vec3C} {Du₀ : Euclid3 → Mat3C}
    (hgrad_n : ∀ n, HasWeakSpatialGradVec D (u n) (Du n))
    (htr_n : ∀ n, HasZeroDirichletTraceOn D q (u n) (Du n))
    (hgrad₀ : HasWeakSpatialGradVec D u₀ Du₀)
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (volume.restrict D))
    (hDu : ∀ n, MemLp (Du n) (ENNReal.ofReal q) (volume.restrict D))
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) (volume.restrict D))
    (hDu₀ : MemLp Du₀ (ENNReal.ofReal q) (volume.restrict D))
    (hu_lim : Tendsto (fun k ↦ lpNorm (fun x ↦ u k x - u₀ x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0))
    (hDu_lim : Tendsto (fun k ↦ lpNorm (fun x ↦ Du k x - Du₀ x) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0)) :
    HasZeroDirichletTraceOn D q u₀ Du₀ := by
  refine (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hopen hR hsub hq hgrad₀).mpr
    ⟨hu₀, hDu₀, fun j ↦ ?_⟩
  have hpart (part : ℂ →L[ℝ] ℝ) (hpb : ∀ z : ℂ, |part z| ≤ ‖z‖)
      (hwk0 : ∀ k : Fin 3, HasMultiIndexWeakDeriv D (unitMultiIndex k)
        (fun x ↦ part (u₀ x j)) (fun x ↦ part (Du₀ x (j, k))))
      (hmem_n : ∀ n, ∃ w : TauCeti.W1p volume ⟨D, hopen⟩ (ENNReal.ofReal q),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hopen⟩ (ENNReal.ofReal q) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ part (u n x j)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du n x (j, k)))) :
      ∃ w : TauCeti.W1p volume ⟨D, hopen⟩ (ENNReal.ofReal q),
        w ∈ TauCeti.w1p0Submodule volume ⟨D, hopen⟩ (ENNReal.ofReal q) ∧
        TauCeti.W1p.value w =ᵐ[volume.restrict D] (fun x ↦ part (u₀ x j)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict D]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du₀ x (j, k))) := by
    obtain ⟨w₀, hw₀_v, hw₀_g⟩ := ts_exists_w1p_of_hasMultiIdxWD ⟨D, hopen⟩
      (u := fun x ↦ part (u₀ x j))
      (g := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ part (Du₀ x (j, k)))
      (part.comp_memLp' (memLp_piLp_apply hu₀ j))
      (memLp_piLp_iff.mpr fun k ↦ part.comp_memLp' (memLp_piLp_apply hDu₀ (j, k))) hwk0
    choose wn hwn_m hwn_v hwn_g using hmem_n
    refine ⟨w₀, ?_, hw₀_v, hw₀_g⟩
    have hclosed : IsClosed (TauCeti.w1p0Submodule volume ⟨D, hopen⟩ (ENNReal.ofReal q) :
        Set (TauCeti.W1p volume ⟨D, hopen⟩ (ENNReal.ofReal q))) := by
      rw [TauCeti.coe_w1p0Submodule]; exact isClosed_closure
    refine hclosed.mem_of_tendsto (b := atTop) (f := wn) ?_ (Eventually.of_forall hwn_m)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hu_lim.add hDu_lim)
    refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans (add_le_add ?_ ?_)
    · rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, Lp.norm_def]
      change lpNorm ⇑(TauCeti.W1p.value (wn k) - TauCeti.W1p.value w₀) (ENNReal.ofReal q)
        (volume.restrict D) ≤ _
      have hae : ⇑(TauCeti.W1p.value (wn k) - TauCeti.W1p.value w₀)
          =ᵐ[volume.restrict D] fun x ↦ part ((u k x - u₀ x) j) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (wn k)) (TauCeti.W1p.value w₀),
          hwn_v k, hw₀_v] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, ← map_sub]; rfl
      rw [lpNorm_congr_ae hae]
      exact (lpNorm_part_scalar_le part hpb (memLp_piLp_apply ((hu k).sub hu₀) j)).trans
        (lpNorm_piLp_apply_le ((hu k).sub hu₀) j)
    · rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply, Lp.norm_def]
      change lpNorm ⇑(TauCeti.W1p.gradient (wn k) - TauCeti.W1p.gradient w₀) (ENNReal.ofReal q)
        (volume.restrict D) ≤ _
      have hae : ⇑(TauCeti.W1p.gradient (wn k) - TauCeti.W1p.gradient w₀)
          =ᵐ[volume.restrict D]
          fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ part ((Du k x - Du₀ x) (j, l)) := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (wn k)) (TauCeti.W1p.gradient w₀),
          hwn_g k, hw₀_g] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; ext l; simp [← map_sub, PiLp.sub_apply]
      have hrow : MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ (Du k x - Du₀ x) (j, l))
          (ENNReal.ofReal q) (volume.restrict D) :=
        memLp_piLp_iff.mpr fun l ↦ memLp_piLp_apply ((hDu k).sub hDu₀) (j, l)
      rw [lpNorm_congr_ae hae]
      exact (lpNorm_part_vec_le part hpb hrow).trans
        (lpNorm_mono_of_ae_le hrow.aestronglyMeasurable ((hDu k).sub hDu₀)
          (Eventually.of_forall fun x ↦ by
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            exact Finset.single_le_sum
              (f := fun j' : Fin 3 ↦ ∑ l : Fin 3, ‖(Du k x - Du₀ x) (j', l)‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)))
  have htr' (n : ℕ) := (hasZeroDirichletTraceOn_iff_w1p0_of_subset_ball hopen hR hsub hq
    (hgrad_n n)).mp (htr_n n)
  exact ⟨hpart Complex.reCLM Complex.abs_re_le_norm (fun k ↦ (hgrad₀ j k).1)
      (fun n ↦ ((htr' n).2.2 j).1),
    hpart Complex.imCLM Complex.abs_im_le_norm (fun k ↦ (hgrad₀ j k).2)
      (fun n ↦ ((htr' n).2.2 j).2)⟩

/-- Sequential compactness and closure of bounded Dirichlet Stokes resolvent solutions on
$\Omega_R$. -/
theorem weak_limit_isDirichletStokesResolventOn {Ω : Set Euclid3} {R q M s₀ : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 s₀))
    {F u : ℕ → Euclid3 → Vec3C} {Du : ℕ → Euclid3 → Mat3C} {D2u : ℕ → Euclid3 → Hess3C}
    {pi : ℕ → Euclid3 → ℂ} {Dpi : ℕ → Euclid3 → Vec3C}
    {F₀ : Euclid3 → Vec3C}
    (hF₀ : MemLp F₀ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hsol : ∀ n, IsDirichletStokesResolventOn (truncatedDomain Ω R) q (s n)
      (F n) (u n) (Du n) (D2u n) (pi n) (Dpi n))
    (hzm : ∀ n, IsZeroMeanOn (truncatedDomain Ω R) (pi n))
    (hF : ∀ n, MemLp (F n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDu : ∀ n, MemLp (Du n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hD2u : ∀ n, MemLp (D2u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hpi : ∀ n, MemLp (pi n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDpi : ∀ n, MemLp (Dpi n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hF_lim : Tendsto (fun n ↦ lpNorm (fun x ↦ F n x - F₀ x) (ENNReal.ofReal q)
      (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0))
    (hbd : ∀ n,
      lpNorm (u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (pi n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) +
      lpNorm (Dpi n) (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) ≤ M) :
    let ΩR := truncatedDomain Ω R
    ∃ (u₀ : Euclid3 → Vec3C) (Du₀ : Euclid3 → Mat3C) (D2u₀ : Euclid3 → Hess3C)
      (pi₀ : Euclid3 → ℂ) (Dpi₀ : Euclid3 → Vec3C) (φ : ℕ → ℕ), StrictMono φ ∧
      IsDirichletStokesResolventOn ΩR q s₀ F₀ u₀ Du₀ D2u₀ pi₀ Dpi₀ ∧
      IsZeroMeanOn ΩR pi₀ ∧
      MemLp u₀ (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      MemLp Du₀ (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      MemLp D2u₀ (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      MemLp pi₀ (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      MemLp Dpi₀ (ENNReal.ofReal q) (volume.restrict ΩR) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ u (φ k) x - u₀ x) (ENNReal.ofReal q) (volume.restrict ΩR))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ Du (φ k) x - Du₀ x) (ENNReal.ofReal q) (volume.restrict ΩR))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ lpNorm (fun x ↦ pi (φ k) x - pi₀ x) (ENNReal.ofReal q) (volume.restrict ΩR))
        atTop (𝓝 0) := by
  intro ΩR
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq.le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := this.out
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  have : IsFiniteMeasure (volume.restrict ΩR) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hnn {E : Type} [NormedAddCommGroup E] (f : Euclid3 → E) :
      0 ≤ lpNorm f (ENNReal.ofReal q) (volume.restrict ΩR) := ENNReal.toReal_nonneg
  have hbd_w2 (n : ℕ) :
      lpNorm (u n) (ENNReal.ofReal q) (volume.restrict ΩR) +
      lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict ΩR) +
      lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ M :=
    (le_add_of_nonneg_right (hnn (Dpi n))).trans' (le_add_of_nonneg_right (hnn (pi n))) |>.trans
      (hbd n)
  have hbd_pi (n : ℕ) :
      lpNorm (pi n) (ENNReal.ofReal q) (volume.restrict ΩR) +
      lpNorm (Dpi n) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ M := by
    have h0 : 0 ≤ lpNorm (u n) (ENNReal.ofReal q) (volume.restrict ΩR) +
        lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict ΩR) +
        lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict ΩR) :=
      add_nonneg (add_nonneg (hnn (u n)) (hnn (Du n))) (hnn (D2u n))
    linarith [hbd n]
  obtain ⟨u₀, Du₀, φ₁, hφ₁, hu₀_m, hDu₀_m, hgrad₀, hu_lim1, hDu_lim1⟩ :=
    rellich_w2q_to_w1q_truncatedDomain hΩ hR hcompl hq.le u Du D2u (fun n ↦ (hsol n).2.2.1)
      hu hDu hD2u hbd_w2
  obtain ⟨pi₀, φ₂, hφ₂, hpi₀_m, hpi_lim2⟩ :=
    rellich_complex_truncatedDomain hΩ hR hcompl hq.le (fun n ↦ pi (φ₁ n)) (fun n ↦ Dpi (φ₁ n))
      (fun n ↦ (hsol (φ₁ n)).2.2.2) (fun n ↦ hpi (φ₁ n)) (fun n ↦ hDpi (φ₁ n))
      (fun n ↦ hbd_pi (φ₁ n))
  let φ₁₂ := φ₁ ∘ φ₂
  obtain ⟨D2u₀_lp, φ₃, hφ₃, _, hD2u_w3⟩ := exists_weak_subseq_lp (F := Hess3C) (M := M) hq
    (fun n ↦ (hD2u (φ₁₂ n)).toLp (D2u (φ₁₂ n))) fun n ↦ by
      rw [Lp.norm_def, eLpNorm_congr_ae (hD2u (φ₁₂ n)).coeFn_toLp]
      change lpNorm (D2u (φ₁₂ n)) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ M
      have h0 : 0 ≤ lpNorm (u (φ₁₂ n)) (ENNReal.ofReal q) (volume.restrict ΩR) +
          lpNorm (Du (φ₁₂ n)) (ENNReal.ofReal q) (volume.restrict ΩR) :=
        add_nonneg (hnn _) (hnn _)
      exact (le_add_of_nonneg_left h0).trans (hbd_w2 (φ₁₂ n))
  let φ₁₂₃ := φ₁₂ ∘ φ₃
  obtain ⟨Dpi₀_lp, φ₄, hφ₄, _, hDpi_w4⟩ := exists_weak_subseq_lp (F := Vec3C) (M := M) hq
    (fun n ↦ (hDpi (φ₁₂₃ n)).toLp (Dpi (φ₁₂₃ n))) fun n ↦ by
      rw [Lp.norm_def, eLpNorm_congr_ae (hDpi (φ₁₂₃ n)).coeFn_toLp]
      change lpNorm (Dpi (φ₁₂₃ n)) (ENNReal.ofReal q) (volume.restrict ΩR) ≤ M
      exact (le_add_of_nonneg_left (hnn (pi (φ₁₂₃ n)))).trans (hbd_pi (φ₁₂₃ n))
  let φ : ℕ → ℕ := φ₁₂₃ ∘ φ₄
  have hφ : StrictMono φ := ((hφ₁.comp hφ₂).comp hφ₃).comp hφ₄
  have hu_lim := hu_lim1.comp ((hφ₂.comp hφ₃).comp hφ₄).tendsto_atTop
  have hDu_lim := hDu_lim1.comp ((hφ₂.comp hφ₃).comp hφ₄).tendsto_atTop
  have hpi_lim := hpi_lim2.comp (hφ₃.comp hφ₄).tendsto_atTop
  let D2u₀ : Euclid3 → Hess3C := D2u₀_lp
  let Dpi₀ : Euclid3 → Vec3C := Dpi₀_lp
  have hD2u₀_m : MemLp D2u₀ (ENNReal.ofReal q) (volume.restrict ΩR) := Lp.memLp D2u₀_lp
  have hDpi₀_m : MemLp Dpi₀ (ENNReal.ofReal q) (volume.restrict ΩR) := Lp.memLp Dpi₀_lp
  have hzm₀ : IsZeroMeanOn ΩR pi₀ := by
    refine ⟨hpi₀_m.integrable hp1, ?_⟩
    have hone : MemLp (fun _ : Euclid3 ↦ (1 : ℂ)) (ENNReal.ofReal (q / (q - 1)))
        (volume.restrict ΩR) :=
      MemLp.of_bound continuous_const.aestronglyMeasurable (1 : ℝ)
        (Eventually.of_forall fun _ ↦ by rw [norm_one])
    simpa using tendsto_nhds_unique
      ((tendsto_setIntegral_mul_complex_of_strong hq (fun k ↦ hpi (φ k)) hpi₀_m
        hpi_lim hone).congr fun k ↦ by simpa using (hzm (φ k)).2) tendsto_const_nhds
  have htrace₀ : HasZeroDirichletTraceOn ΩR q u₀ Du₀ :=
    hasZeroDirichletTraceOn_of_strong_limit hopen hR hsub hq.le
      (fun k ↦ (hsol (φ k)).2.2.1.1) (fun k ↦ (hsol (φ k)).2.1) hgrad₀
      (fun k ↦ hu (φ k)) (fun k ↦ hDu (φ k)) hu₀_m hDu₀_m hu_lim hDu_lim
  have hD2u_pair (j k l : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn ΩR ψ) :
      Tendsto (fun m ↦ ∫ x in ΩR, D2u (φ m) x (j, k, l) * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, D2u₀ x (j, k, l) * (ψ x : ℂ))) :=
    (tendsto_setIntegral_proj_of_weak hq (hD2u_w3.comp hφ₄.tendsto_atTop) (j, k, l)
      (memLp_ofReal_of_isSmoothCompactSupportedOn hψ)).congr fun m ↦
      integral_congr_ae ((hD2u (φ m)).coeFn_toLp.mono fun x hx ↦ by
        change ((hD2u (φ m)).toLp (D2u (φ m)) x) (j, k, l) * (ψ x : ℂ) = _; rw [hx])
  have hDpi_pair (k : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn ΩR ψ) :
      Tendsto (fun m ↦ ∫ x in ΩR, Dpi (φ m) x k * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, Dpi₀ x k * (ψ x : ℂ))) :=
    (tendsto_setIntegral_proj_of_weak hq hDpi_w4 k
      (memLp_ofReal_of_isSmoothCompactSupportedOn hψ)).congr fun m ↦
      integral_congr_ae ((hDpi (φ m)).coeFn_toLp.mono fun x hx ↦ by
        change ((hDpi (φ m)).toLp (Dpi (φ m)) x) k * (ψ x : ℂ) = _; rw [hx])
  have hpair_comp {ι : Type} [Fintype ι] {v : ℕ → Euclid3 → EuclideanSpace ℂ ι}
      {v₀ : Euclid3 → EuclideanSpace ℂ ι}
      (hv : ∀ m, MemLp (v m) (ENNReal.ofReal q) (volume.restrict ΩR))
      (hv₀ : MemLp v₀ (ENNReal.ofReal q) (volume.restrict ΩR))
      (ht : Tendsto (fun m ↦ lpNorm (fun x ↦ v m x - v₀ x) (ENNReal.ofReal q)
        (volume.restrict ΩR)) atTop (𝓝 0))
      (idx : ι) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn ΩR ψ) :
      Tendsto (fun m ↦ ∫ x in ΩR, v m x idx * (ψ x : ℂ)) atTop
        (𝓝 (∫ x in ΩR, v₀ x idx * (ψ x : ℂ))) :=
    tendsto_setIntegral_mul_complex_of_strong hq (fun m ↦ memLp_piLp_apply (hv m) idx)
      (memLp_piLp_apply hv₀ idx)
      (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
        (fun m ↦ lpNorm_piLp_apply_le ((hv m).sub hv₀) idx) ht)
      (memLp_ofReal_of_isSmoothCompactSupportedOn hψ)
  have hhess₀ : HasWeakSpatialHessVec ΩR u₀ Du₀ D2u₀ :=
    ⟨hgrad₀, fun j k l ↦
      ⟨hasComplexMultiIndexWeakDeriv_of_pair_tendsto hq.le
          (fun m ↦ memLp_piLp_apply (hu (φ m)) j) (memLp_piLp_apply hu₀_m j)
          (fun m ↦ memLp_piLp_apply (hD2u (φ m)) (j, k, l)) (memLp_piLp_apply hD2u₀_m (j, k, l))
          (fun m ↦ ((hsol (φ m)).2.2.1.2 j k l).1)
          (hpair_comp (fun m ↦ hu (φ m)) hu₀_m hu_lim j) (hD2u_pair j k l),
        hasComplexMultiIndexWeakDeriv_of_pair_tendsto hq.le
          (fun m ↦ memLp_piLp_apply (hDu (φ m)) (j, k)) (memLp_piLp_apply hDu₀_m (j, k))
          (fun m ↦ memLp_piLp_apply (hD2u (φ m)) (j, k, l)) (memLp_piLp_apply hD2u₀_m (j, k, l))
          (fun m ↦ ((hsol (φ m)).2.2.1.2 j k l).2)
          (hpair_comp (fun m ↦ hDu (φ m)) hDu₀_m hDu_lim (j, k)) (hD2u_pair j k l)⟩⟩
  have hDpi₀ : HasWeakGradScalarOn ΩR pi₀ Dpi₀ := fun k ↦
    hasComplexMultiIndexWeakDeriv_of_pair_tendsto hq.le
      (fun m ↦ hpi (φ m)) hpi₀_m (fun m ↦ memLp_piLp_apply (hDpi (φ m)) k)
      (memLp_piLp_apply hDpi₀_m k) (fun m ↦ (hsol (φ m)).2.2.2 k)
      (fun ψ hψ ↦ tendsto_setIntegral_mul_complex_of_strong hq (fun m ↦ hpi (φ m)) hpi₀_m hpi_lim
        (memLp_ofReal_of_isSmoothCompactSupportedOn hψ)) (hDpi_pair k)
  have hdist₀ : IsDistributionalOseenResolventOn ΩR 0 0 s₀ F₀ u₀ pi₀ :=
    isDistributionalStokes_of_strong_tendsto hq (hs.comp hφ.tendsto_atTop)
      (fun m ↦ (hsol (φ m)).1) (fun m ↦ hF (φ m)) hF₀ (fun m ↦ hu (φ m)) hu₀_m
      (fun m ↦ hpi (φ m)) hpi₀_m (hF_lim.comp hφ.tendsto_atTop) hu_lim hpi_lim
  exact ⟨u₀, Du₀, D2u₀, pi₀, Dpi₀, φ, hφ, ⟨hdist₀, htrace₀, hhess₀, hDpi₀⟩, hzm₀,
    hu₀_m, hDu₀_m, hD2u₀_m, hpi₀_m, hDpi₀_m, hu_lim, hDu_lim, hpi_lim⟩

end WeakCompactnessAndClosure

end TauCeti.PDE

end
