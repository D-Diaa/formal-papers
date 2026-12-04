module

public import PaperLib.Probability.Malliavin.Rademacher.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Discrete Rademacher Malliavin Calculus: Inverse OU Operator and Divergence

Inverse Ornstein–Uhlenbeck operator `L⁻¹`, Malliavin integration-by-parts duality, discrete
Malliavin–Stein weight, and adjoint divergence operator `δ` on the discrete Rademacher sequence
space `(ℕ → ℝ, rademacherSeqLaw p)`, following Privault (2008), Nourdin–Peccati–Reinert
(2010), Krokowski–Reichenbachs–Thäle (2016/2017), and Eichelsbacher–Rednoß–Thäle–Zheng (2023).

## Main declarations

* `ProbabilityTheory.rademacherPseudoInvOU`, `ProbabilityTheory.rademacherSteinWeight`: inverse
  Ornstein–Uhlenbeck operator `L⁻¹` via Riesz duality on centered `𝔻^{1,2}` gradients and discrete
  Malliavin–Stein weight `⟨DF, -D L⁻¹ F⟩_{ℓ²}`.
* `ProbabilityTheory.integral_mul_eq_tsum_rademacherPseudoInvOU`,
  `ProbabilityTheory.rademacherPseudoInvOU_ae_eq_of_duality`,
  `ProbabilityTheory.rademacherPseudoInvOU_rademacherStdCoord_ae_eq`,
  `ProbabilityTheory.rademacherSteinWeight_rademacherStdCoord_ae_eq`: Malliavin integration-by-parts
  duality, uniqueness, negation symmetry, and first-chaos evaluation.
* `ProbabilityTheory.HasRademacherDiv`, `ProbabilityTheory.InRademacherDivDomain`,
  `ProbabilityTheory.rademacherDiv`: adjoint divergence `δ`, `L²` uniqueness, single-coordinate
  and finite-support divergence formulas, and symmetric Rademacher witnesses.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private def coordAvg (p : ℕ → ℝ) (k : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  p k * rademacherFlipPos k F x + (1 - p k) * rademacherFlipNeg k F x

private lemma memLp_coordAvg {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    MemLp (coordAvg p k F) 2 (rademacherSeqLaw p) :=
  ((memLp_rademacherFlipPos hp k hF).const_mul _).add
    ((memLp_rademacherFlipNeg hp k hF).const_mul _)

/-! ### 1. Inverse Ornstein–Uhlenbeck Operator `L⁻¹` and Discrete Malliavin–Stein Weight -/

private abbrev RademacherGradSpace (p : ℕ → ℝ) :=
  lp (fun _ : ℕ ↦ Lp ℝ 2 (rademacherSeqLaw p)) 2

private lemma lp_norm_sq_eq_tsum_integral_sq {p : ℕ → ℝ} (u : RademacherGradSpace p) :
    ‖u‖ ^ 2 = ∑' k : ℕ, ∫ x, (u k x) ^ 2 ∂(rademacherSeqLaw p) := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_; rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private def rademacherGradLp {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) : Lp ℝ 2 (rademacherSeqLaw p) :=
  (memLp_rademacherGrad hp k (Lp.memLp f)).toLp (rademacherGrad p k f)

private lemma rademacherGradLp_coeFn {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) :
    (rademacherGradLp hp k f : (ℕ → ℝ) → ℝ) =ᵐ[rademacherSeqLaw p] rademacherGrad p k f :=
  MemLp.coeFn_toLp (memLp_rademacherGrad hp k (Lp.memLp f))

private lemma rademacherGradLp_norm_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) : ‖rademacherGradLp hp k f‖ ≤ ‖f‖ := by
  have hsq : ‖rademacherGradLp hp k f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    have h1 : ∫ x, inner ℝ (rademacherGradLp hp k f x) (rademacherGradLp hp k f x)
        ∂(rademacherSeqLaw p) =
        ∫ x, (rademacherGrad p k f x) ^ 2 ∂(rademacherSeqLaw p) :=
      integral_congr_ae (by
        filter_upwards [rademacherGradLp_coeFn hp k f] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq])
    have h2 : ∫ x, inner ℝ (f x) (f x) ∂(rademacherSeqLaw p) =
        ∫ x, (f x) ^ 2 ∂(rademacherSeqLaw p) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
    rw [h1, h2]; exact integral_rademacherGrad_sq_le_integral_sq hp k (Lp.memLp f)
  nlinarith [norm_nonneg (rademacherGradLp hp k f), norm_nonneg f]

private lemma rademacherGradLp_add {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (f g : Lp ℝ 2 (rademacherSeqLaw p)) :
    rademacherGradLp hp k (f + g) = rademacherGradLp hp k f + rademacherGradLp hp k g := by
  ext1
  filter_upwards [rademacherGradLp_coeFn hp k (f + g),
    rademacherGrad_ae_eq hp k (Lp.coeFn_add f g), rademacherGradLp_coeFn hp k f,
    rademacherGradLp_coeFn hp k g,
    Lp.coeFn_add (rademacherGradLp hp k f) (rademacherGradLp hp k g)] with x h0 hfg h1 h2 h3
  rw [h0, hfg, h3, Pi.add_apply, h1, h2]; exact rademacherGrad_add p k f g x

private lemma rademacherGradLp_smul {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) (c : ℝ)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) :
    rademacherGradLp hp k (c • f) = c • rademacherGradLp hp k f := by
  ext1
  filter_upwards [rademacherGradLp_coeFn hp k (c • f),
    rademacherGrad_ae_eq hp k (Lp.coeFn_smul c f), rademacherGradLp_coeFn hp k f,
    Lp.coeFn_smul c (rademacherGradLp hp k f)] with x h0 hcf h1 h2
  rw [h0, hcf, h2, Pi.smul_apply, smul_eq_mul, h1]; exact rademacherGrad_const_mul p k c f x

private lemma rademacherGradLp_sub {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (f g : Lp ℝ 2 (rademacherSeqLaw p)) :
    rademacherGradLp hp k (f - g) = rademacherGradLp hp k f - rademacherGradLp hp k g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ g, rademacherGradLp_add,
    rademacherGradLp_smul, neg_one_smul]

private def rademacherGradSubmodule {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    Submodule ℝ (RademacherGradSpace p) where
  carrier := {u | ∃ H : Lp ℝ 2 (rademacherSeqLaw p),
    (∫ x, H x ∂(rademacherSeqLaw p) = 0) ∧ ∀ k, u k = rademacherGradLp hp k H}
  zero_mem' := ⟨0,
    (integral_congr_ae (Lp.coeFn_zero ℝ 2 (rademacherSeqLaw p))).trans (by simp),
    fun k ↦ by
      rw [lp.coeFn_zero, Pi.zero_apply]; ext1
      filter_upwards [Lp.coeFn_zero ℝ 2 (rademacherSeqLaw p),
        rademacherGrad_ae_eq hp k (Lp.coeFn_zero ℝ 2 (rademacherSeqLaw p)),
        rademacherGradLp_coeFn hp k 0] with x h0 hg hlp
      rw [h0, Pi.zero_apply, hlp, hg]; simp [rademacherGrad_apply]⟩
  add_mem' := by
    rintro u v ⟨H₁, hH₁, hu⟩ ⟨H₂, hH₂, hv⟩
    have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
    refine ⟨H₁ + H₂, ?_, fun k ↦ by
      rw [lp.coeFn_add, Pi.add_apply, hu k, hv k, rademacherGradLp_add]⟩
    calc ∫ x, (H₁ + H₂ : Lp ℝ 2 (rademacherSeqLaw p)) x ∂(rademacherSeqLaw p)
        = ∫ x, (H₁ x + H₂ x) ∂(rademacherSeqLaw p) := integral_congr_ae (Lp.coeFn_add H₁ H₂)
      _ = (∫ x, H₁ x ∂(rademacherSeqLaw p)) + ∫ x, H₂ x ∂(rademacherSeqLaw p) :=
          integral_add ((Lp.memLp H₁).integrable one_le_two) ((Lp.memLp H₂).integrable one_le_two)
      _ = 0 := by rw [hH₁, hH₂, add_zero]
  smul_mem' := by
    rintro c u ⟨H, hH, hu⟩
    refine ⟨c • H, ?_, fun k ↦ by rw [lp.coeFn_smul, Pi.smul_apply, hu k, rademacherGradLp_smul]⟩
    calc ∫ x, (c • H : Lp ℝ 2 (rademacherSeqLaw p)) x ∂(rademacherSeqLaw p)
        = ∫ x, c * H x ∂(rademacherSeqLaw p) := integral_congr_ae (Lp.coeFn_smul c H)
      _ = c * ∫ x, H x ∂(rademacherSeqLaw p) := integral_const_mul c _
      _ = 0 := by rw [hH, mul_zero]

private lemma norm_le_norm_of_mem_rademacherGradSubmodule {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {u : RademacherGradSpace p} {H : Lp ℝ 2 (rademacherSeqLaw p)}
    (hmean : ∫ x, H x ∂(rademacherSeqLaw p) = 0) (hu : ∀ k, u k = rademacherGradLp hp k H) :
    ‖H‖ ≤ ‖u‖ := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hsum_norm : Summable (fun k ↦ ‖u k‖ ^ 2) := by
    simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsob : InRademacherSobolev p H := by
    refine (inRademacherSobolev_iff p H).mpr ⟨Lp.memLp H, hsum_norm.congr fun k ↦ ?_⟩
    rw [hu k, ← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [rademacherGradLp_coeFn hp k H] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hpoinc := variance_le_tsum_integral_rademacherGrad_sq hp hsob
  have hvar : Var[H; rademacherSeqLaw p] = ‖H‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp H), hmean, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ x, inner ℝ (H x) (H x) ∂(rademacherSeqLaw p) =
        ∫ x, (H x) ^ 2 ∂(rademacherSeqLaw p) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
    rw [h1]; change (∫ x, (H x) ^ 2 ∂(rademacherSeqLaw p)) - 0 ^ 2 = _; ring
  have htsum : ∑' k : ℕ, ∫ x, (rademacherGrad p k H x) ^ 2 ∂(rademacherSeqLaw p) = ‖u‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum_integral_sq u]
    refine tsum_congr fun k ↦ integral_congr_ae ?_
    rw [hu k]; filter_upwards [rademacherGradLp_coeFn hp k H] with x hx; rw [hx]
  rw [hvar, htsum] at hpoinc; nlinarith [norm_nonneg H, norm_nonneg u]

private lemma isClosed_rademacherGradSubmodule {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    IsClosed (rademacherGradSubmodule hp : Set (RademacherGradSpace p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  rw [← isSeqClosed_iff_isClosed]; intro useq u hmem htend
  choose H hH_mean hH_grad using hmem
  have hcauchy_H : CauchySeq H := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    rcases Metric.cauchySeq_iff.mp htend.cauchySeq ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_mean : ∫ x, (H m - H n : Lp ℝ 2 (rademacherSeqLaw p)) x
        ∂(rademacherSeqLaw p) = 0 := by
      calc ∫ x, (H m - H n : Lp ℝ 2 (rademacherSeqLaw p)) x ∂(rademacherSeqLaw p)
          = ∫ x, (H m x - H n x) ∂(rademacherSeqLaw p) := integral_congr_ae (Lp.coeFn_sub _ _)
        _ = (∫ x, H m x ∂(rademacherSeqLaw p)) - ∫ x, H n x ∂(rademacherSeqLaw p) :=
            integral_sub ((Lp.memLp (H m)).integrable one_le_two)
              ((Lp.memLp (H n)).integrable one_le_two)
        _ = 0 := by rw [hH_mean m, hH_mean n, sub_self]
    have hle := norm_le_norm_of_mem_rademacherGradSubmodule hp hdiff_mean (u := useq m - useq n)
      fun k ↦ by rw [lp.coeFn_sub, Pi.sub_apply, hH_grad m k, hH_grad n k, rademacherGradLp_sub]
    calc dist (H m) (H n) = ‖H m - H n‖ := dist_eq_norm _ _
      _ ≤ ‖useq m - useq n‖ := hle
      _ = dist (useq m) (useq n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hcauchy_H with ⟨Hlim, hHlim⟩
  refine ⟨Hlim, ?_, fun k ↦ ?_⟩
  · have hinner (f : Lp ℝ 2 (rademacherSeqLaw p)) :
        inner ℝ (Lp.const 2 (rademacherSeqLaw p) (1 : ℝ)) f =
          ∫ x, f x ∂(rademacherSeqLaw p) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (rademacherSeqLaw p) (1 : ℝ)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, Function.const_apply, mul_one]
    have htend0 : Tendsto (fun n ↦ ∫ x, H n x ∂(rademacherSeqLaw p)) atTop
        (𝓝 (∫ x, Hlim x ∂(rademacherSeqLaw p))) := by
      simp_rw [← hinner]; exact ((continuous_const.inner continuous_id).tendsto Hlim).comp hHlim
    exact tendsto_nhds_unique htend0 (by simp [hH_mean])
  · have htend_k : Tendsto (fun n ↦ useq n k) atTop (𝓝 (u k)) :=
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ Lp ℝ 2 (rademacherSeqLaw p)) 2 k).continuous.tendsto u).comp
        htend
    have htend_grad : Tendsto (fun n ↦ rademacherGradLp hp k (H n)) atTop
        (𝓝 (rademacherGradLp hp k Hlim)) := by
      rw [Metric.tendsto_atTop] at hHlim ⊢; intro ε hε; rcases hHlim ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      calc dist (rademacherGradLp hp k (H n)) (rademacherGradLp hp k Hlim)
          = ‖rademacherGradLp hp k (H n - Hlim)‖ := by rw [dist_eq_norm, rademacherGradLp_sub]
        _ ≤ ‖H n - Hlim‖ := rademacherGradLp_norm_le hp k _
        _ = dist (H n) Hlim := (dist_eq_norm _ _).symm
        _ < ε := hN n hn
    rw [show (fun n ↦ useq n k) = fun n ↦ rademacherGradLp hp k (H n) from
      funext fun n ↦ hH_grad n k] at htend_k
    exact tendsto_nhds_unique htend_k htend_grad

private lemma unique_of_mem_rademacherGradSubmodule {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {u : rademacherGradSubmodule hp} {H₁ H₂ : Lp ℝ 2 (rademacherSeqLaw p)}
    (h1 : (∫ x, H₁ x ∂(rademacherSeqLaw p) = 0) ∧
      ∀ k, (u : RademacherGradSpace p) k = rademacherGradLp hp k H₁)
    (h2 : (∫ x, H₂ x ∂(rademacherSeqLaw p) = 0) ∧
      ∀ k, (u : RademacherGradSpace p) k = rademacherGradLp hp k H₂) : H₁ = H₂ := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hmean : ∫ x, (H₁ - H₂ : Lp ℝ 2 (rademacherSeqLaw p)) x
      ∂(rademacherSeqLaw p) = 0 := by
    calc ∫ x, (H₁ - H₂ : Lp ℝ 2 (rademacherSeqLaw p)) x ∂(rademacherSeqLaw p)
        = ∫ x, (H₁ x - H₂ x) ∂(rademacherSeqLaw p) := integral_congr_ae (Lp.coeFn_sub H₁ H₂)
      _ = (∫ x, H₁ x ∂(rademacherSeqLaw p)) - ∫ x, H₂ x ∂(rademacherSeqLaw p) :=
          integral_sub ((Lp.memLp H₁).integrable one_le_two) ((Lp.memLp H₂).integrable one_le_two)
      _ = 0 := by rw [h1.1, h2.1, sub_self]
  have hle := norm_le_norm_of_mem_rademacherGradSubmodule hp hmean (u := 0) fun k ↦ by
    rw [lp.coeFn_zero, Pi.zero_apply, rademacherGradLp_sub, ← h1.2 k, ← h2.2 k, sub_self]
  rw [norm_zero] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private def rademacherGradInv {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (u : rademacherGradSubmodule hp) : Lp ℝ 2 (rademacherSeqLaw p) := u.2.choose

private lemma rademacherGradInv_spec {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (u : rademacherGradSubmodule hp) :
    (∫ x, rademacherGradInv hp u x ∂(rademacherSeqLaw p) = 0) ∧
      ∀ k, (u : RademacherGradSpace p) k = rademacherGradLp hp k (rademacherGradInv hp u) :=
  u.2.choose_spec

private lemma rademacherGradInv_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {u : rademacherGradSubmodule hp} {H : Lp ℝ 2 (rademacherSeqLaw p)}
    (hmean : ∫ x, H x ∂(rademacherSeqLaw p) = 0)
    (hgrad : ∀ k, (u : RademacherGradSpace p) k = rademacherGradLp hp k H) :
    rademacherGradInv hp u = H :=
  unique_of_mem_rademacherGradSubmodule hp (rademacherGradInv_spec hp u) ⟨hmean, hgrad⟩

private def rademacherDualFunctional {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) : StrongDual ℝ (rademacherGradSubmodule hp) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ inner ℝ (rademacherGradInv hp u) f
      map_add' := fun u v ↦ by
        have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
        have hadd : rademacherGradInv hp (u + v) =
            rademacherGradInv hp u + rademacherGradInv hp v := by
          refine rademacherGradInv_eq hp ?_ fun k ↦ ?_
          · calc ∫ x, (rademacherGradInv hp u + rademacherGradInv hp v :
                  Lp ℝ 2 (rademacherSeqLaw p)) x ∂(rademacherSeqLaw p)
                = ∫ x, (rademacherGradInv hp u x + rademacherGradInv hp v x)
                    ∂(rademacherSeqLaw p) := integral_congr_ae (Lp.coeFn_add _ _)
              _ = _ := integral_add ((Lp.memLp _).integrable one_le_two)
                    ((Lp.memLp _).integrable one_le_two)
              _ = 0 := by rw [(rademacherGradInv_spec hp u).1, (rademacherGradInv_spec hp v).1,
                    add_zero]
          · rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, (rademacherGradInv_spec hp u).2 k,
              (rademacherGradInv_spec hp v).2 k, rademacherGradLp_add]
        rw [hadd, inner_add_left]
      map_smul' := fun c u ↦ by
        have hsmul : rademacherGradInv hp (c • u) = c • rademacherGradInv hp u := by
          refine rademacherGradInv_eq hp ?_ fun k ↦ ?_
          · calc ∫ x, (c • rademacherGradInv hp u :
                  Lp ℝ 2 (rademacherSeqLaw p)) x ∂(rademacherSeqLaw p)
                = ∫ x, c * rademacherGradInv hp u x ∂(rademacherSeqLaw p) :=
                  integral_congr_ae (Lp.coeFn_smul c _)
              _ = c * ∫ x, rademacherGradInv hp u x ∂(rademacherSeqLaw p) :=
                  integral_const_mul c _
              _ = 0 := by rw [(rademacherGradInv_spec hp u).1, mul_zero]
          · rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
              (rademacherGradInv_spec hp u).2 k, rademacherGradLp_smul]
        rw [hsmul, inner_smul_left, RingHom.id_apply, conj_trivial, smul_eq_mul] }
    ‖f‖ fun u ↦ by
      change ‖inner ℝ (rademacherGradInv hp u) f‖ ≤ ‖f‖ * ‖u‖
      have hle := norm_le_norm_of_mem_rademacherGradSubmodule hp
        (rademacherGradInv_spec hp u).1 (rademacherGradInv_spec hp u).2
      calc ‖inner ℝ (rademacherGradInv hp u) f‖ ≤ ‖rademacherGradInv hp u‖ * ‖f‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖(u : RademacherGradSpace p)‖ * ‖f‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg f)
        _ = ‖f‖ * ‖u‖ := mul_comm _ _

private def rademacherRieszRep {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) : rademacherGradSubmodule hp :=
  have _ : CompleteSpace (rademacherGradSubmodule hp) :=
    (isClosed_rademacherGradSubmodule hp).completeSpace_coe
  (InnerProductSpace.toDual ℝ (rademacherGradSubmodule hp)).symm (rademacherDualFunctional hp f)

private def rademacherPseudoInvOULp {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (f : Lp ℝ 2 (rademacherSeqLaw p)) : Lp ℝ 2 (rademacherSeqLaw p) :=
  -(rademacherGradInv hp (rademacherRieszRep hp f))

/-- Pseudo-inverse Ornstein–Uhlenbeck operator `L⁻¹ F` on `rademacherSeqLaw p`, constructed via
Riesz representation on the Hilbert space of discrete gradients of centered observables in `𝔻^{1,2}`
(and extended by `0` outside the `p ∈ (0, 1) ^ ℕ`, `F ∈ L²` domain). -/
def rademacherPseudoInvOU (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : (ℕ → ℝ) → ℝ := by
  classical
  exact if h : (∀ k, p k ∈ Set.Ioo 0 1) ∧ MemLp F 2 (rademacherSeqLaw p) then
    (rademacherPseudoInvOULp h.1 (h.2.toLp F) : (ℕ → ℝ) → ℝ)
  else 0

/-- Discrete Malliavin–Stein weight `⟨DF, -D L⁻¹ F⟩_{ℓ²}` on `rademacherSeqLaw p`. -/
def rademacherSteinWeight (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)

/-- Definitional expansion of `ProbabilityTheory.rademacherSteinWeight`. -/
theorem rademacherSteinWeight_def (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) : rademacherSteinWeight p F =
    fun x ↦ ∑' k : ℕ, rademacherGrad p k F x *
      (-rademacherGrad p k (rademacherPseudoInvOU p F) x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rademacherSteinWeight`. -/
@[simp, grind =]
theorem rademacherSteinWeight_apply (p : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherSteinWeight p F x =
      ∑' k : ℕ, rademacherGrad p k F x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x) := by
  rfl

private lemma rademacherPseudoInvOU_eq_lp {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    rademacherPseudoInvOU p F = (rademacherPseudoInvOULp hp (hF.toLp F) : (ℕ → ℝ) → ℝ) := by
  classical
  change (if h : (∀ k, p k ∈ Set.Ioo 0 1) ∧ MemLp F 2 (rademacherSeqLaw p) then
    (rademacherPseudoInvOULp h.1 (h.2.toLp F) : (ℕ → ℝ) → ℝ) else 0) = _
  exact dite_eq_left ⟨hp, hF⟩

private lemma rademacherGrad_pseudoInvOU_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) (k : ℕ) :
    rademacherGrad p k (rademacherPseudoInvOU p F) =ᵐ[rademacherSeqLaw p]
      fun x ↦ -((rademacherRieszRep hp (hF.toLp F) : RademacherGradSpace p) k x) := by
  rw [rademacherPseudoInvOU_eq_lp hp hF, rademacherPseudoInvOULp]
  have hneg : rademacherGrad p k (-(rademacherGradInv hp (rademacherRieszRep hp (hF.toLp F))) :
        Lp ℝ 2 (rademacherSeqLaw p))
      =ᵐ[rademacherSeqLaw p]
      fun x ↦ -(rademacherGrad p k
        (rademacherGradInv hp (rademacherRieszRep hp (hF.toLp F))) x) := by
    filter_upwards [rademacherGrad_ae_eq hp k
      (Lp.coeFn_neg (rademacherGradInv hp (rademacherRieszRep hp (hF.toLp F))))] with x hx
    rw [hx]; exact rademacherGrad_neg p k _ x
  rw [(rademacherGradInv_spec hp (rademacherRieszRep hp (hF.toLp F))).2 k]
  filter_upwards [hneg,
    rademacherGradLp_coeFn hp k (rademacherGradInv hp (rademacherRieszRep hp (hF.toLp F)))]
    with x h1 h2
  rw [h1, h2]

/-- For every `F ∈ L²(rademacherSeqLaw p)` (`∀ k, p k ∈ (0, 1)`), `L⁻¹ F ∈ 𝔻^{1,2}`. -/
theorem inRademacherSobolev_rademacherPseudoInvOU {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    InRademacherSobolev p (rademacherPseudoInvOU p F) := by
  let u₀ := rademacherRieszRep hp (hF.toLp F)
  have hsum : Summable (fun k ↦ ‖(u₀ : RademacherGradSpace p) k‖ ^ 2) := by
    simpa using (lp.memℓp (u₀ : RademacherGradSpace p)).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine (inRademacherSobolev_iff p (rademacherPseudoInvOU p F)).mpr
    ⟨by rw [rademacherPseudoInvOU_eq_lp hp hF]; exact Lp.memLp _, hsum.congr fun k ↦ ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [rademacherGrad_pseudoInvOU_ae_eq hp hF k] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, neg_sq, sq]

/-- For every `F ∈ L²(rademacherSeqLaw p)` (`∀ k, p k ∈ (0, 1)`), `∫ L⁻¹ F ∂μ = 0`. -/
theorem integral_rademacherPseudoInvOU_eq_zero {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    ∫ x, rademacherPseudoInvOU p F x ∂(rademacherSeqLaw p) = 0 := by
  rw [rademacherPseudoInvOU_eq_lp hp hF, rademacherPseudoInvOULp]
  let u₀ := rademacherRieszRep hp (hF.toLp F)
  calc ∫ x, (-(rademacherGradInv hp u₀) : Lp ℝ 2 (rademacherSeqLaw p)) x
          ∂(rademacherSeqLaw p)
      = ∫ x, -(rademacherGradInv hp u₀ x) ∂(rademacherSeqLaw p) :=
        integral_congr_ae (Lp.coeFn_neg (rademacherGradInv hp u₀))
    _ = -(∫ x, rademacherGradInv hp u₀ x ∂(rademacherSeqLaw p)) := integral_neg _
    _ = 0 := by rw [(rademacherGradInv_spec hp u₀).1, neg_zero]

private def centeredLp {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {G : (ℕ → ℝ) → ℝ} (hG : MemLp G 2 (rademacherSeqLaw p)) :
    Lp ℝ 2 (rademacherSeqLaw p) :=
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  hG.toLp G - Lp.const 2 μ (∫ x, G x ∂μ)

private lemma centeredLp_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {G : (ℕ → ℝ) → ℝ} (hG : MemLp G 2 (rademacherSeqLaw p)) :
    (centeredLp hp hG : (ℕ → ℝ) → ℝ) =ᵐ[rademacherSeqLaw p]
      fun x ↦ G x - ∫ y, G y ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  change ((hG.toLp G - Lp.const 2 μ (∫ x, G x ∂μ) : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (hG.toLp G) (Lp.const 2 μ (∫ y, G y ∂μ)), MemLp.coeFn_toLp hG,
    Lp.coeFn_const 2 μ (∫ y, G y ∂μ)] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Function.const_apply]

private lemma integral_centeredLp_eq_zero {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {G : (ℕ → ℝ) → ℝ} (hG : MemLp G 2 (rademacherSeqLaw p)) :
    ∫ x, centeredLp hp hG x ∂(rademacherSeqLaw p) = 0 := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  calc ∫ x, centeredLp hp hG x ∂μ = ∫ x, (G x - ∫ y, G y ∂μ) ∂μ :=
        integral_congr_ae (centeredLp_ae_eq hp hG)
    _ = (∫ x, G x ∂μ) - ∫ _, (∫ y, G y ∂μ) ∂μ :=
        integral_sub (hG.integrable one_le_two) (integrable_const _)
    _ = 0 := by simp [probReal_univ]

private def gradSeqOfSobolev {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {G : (ℕ → ℝ) → ℝ} (hG : InRademacherSobolev p G) : rademacherGradSubmodule hp :=
  let hG' := (inRademacherSobolev_iff p G).mp hG
  have hmemℓ : Memℓp (fun k ↦ rademacherGradLp hp k (centeredLp hp hG'.1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hG'.2.congr fun k ↦ ?_
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rademacherGradLp_coeFn hp k (centeredLp hp hG'.1),
      rademacherGrad_ae_eq hp k (centeredLp_ae_eq hp hG'.1)] with x h1 h2
    rw [h1, h2, rademacherGrad_sub, rademacherGrad_const, sub_zero, RCLike.inner_apply,
      conj_trivial, sq]
  ⟨⟨(fun k ↦ rademacherGradLp hp k (centeredLp hp hG'.1) : PreLp _), hmemℓ⟩,
    ⟨centeredLp hp hG'.1, integral_centeredLp_eq_zero hp hG'.1, fun _ ↦ rfl⟩⟩

private lemma gradSeqOfSobolev_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {G : (ℕ → ℝ) → ℝ} (hG : InRademacherSobolev p G) (k : ℕ) :
    ((gradSeqOfSobolev hp hG : RademacherGradSpace p) k : (ℕ → ℝ) → ℝ)
      =ᵐ[rademacherSeqLaw p] rademacherGrad p k G := by
  let hG' := (inRademacherSobolev_iff p G).mp hG
  change (rademacherGradLp hp k (centeredLp hp hG'.1) : (ℕ → ℝ) → ℝ) =ᵐ[rademacherSeqLaw p]
    rademacherGrad p k G
  filter_upwards [rademacherGradLp_coeFn hp k (centeredLp hp hG'.1),
    rademacherGrad_ae_eq hp k (centeredLp_ae_eq hp hG'.1)] with x h1 h2
  rw [h1, h2, rademacherGrad_sub, rademacherGrad_const, sub_zero]

/-- Summability of the coordinatewise Malliavin pairing `k ↦ ∫ (D_k G)(-D_k L⁻¹ F) ∂μ`. -/
theorem summable_integral_rademacherGrad_mul_neg_rademacherPseudoInvOU {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) {F G : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p))
    (hG : InRademacherSobolev p G) :
    Summable (fun k : ℕ ↦ ∫ x,
      rademacherGrad p k G x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
        ∂(rademacherSeqLaw p)) := by
  let u₀ := rademacherRieszRep hp (hF.toLp F); let v := gradSeqOfSobolev hp hG
  refine (lp.summable_inner (𝕜 := ℝ) (v : RademacherGradSpace p) (u₀ : RademacherGradSpace p)).congr
    fun k ↦ ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [gradSeqOfSobolev_ae_eq hp hG k, rademacherGrad_pseudoInvOU_ae_eq hp hF k]
    with x hv hu
  rw [hv, hu, neg_neg, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Fundamental Malliavin integration-by-parts duality on `rademacherSeqLaw p`. -/
theorem integral_mul_eq_tsum_rademacherPseudoInvOU {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F G : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p))
    (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (hG : InRademacherSobolev p G) :
    ∫ x, G x * F x ∂(rademacherSeqLaw p) =
      ∑' k : ℕ, ∫ x, rademacherGrad p k G x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x)
        ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have _ : CompleteSpace (rademacherGradSubmodule hp) :=
    (isClosed_rademacherGradSubmodule hp).completeSpace_coe
  have hG' := (inRademacherSobolev_iff p G).mp hG
  let u₀ := rademacherRieszRep hp (hF.toLp F); let v := gradSeqOfSobolev hp hG
  have hriesz : inner ℝ u₀ v = rademacherDualFunctional hp (hF.toLp F) v :=
    InnerProductSpace.toDual_symm_apply
  have hinv_v : rademacherGradInv hp v = centeredLp hp hG'.1 :=
    rademacherGradInv_eq hp (integral_centeredLp_eq_zero hp hG'.1) fun _ ↦ rfl
  have hlhs : rademacherDualFunctional hp (hF.toLp F) v = ∫ x, G x * F x ∂μ := by
    change inner ℝ (rademacherGradInv hp v) (hF.toLp F) = ∫ x, G x * F x ∂μ
    rw [hinv_v, L2.inner_def]
    have h1 : Integrable (fun x ↦ G x * F x) μ := hG'.1.integrable_mul hF
    have h2 : Integrable (fun x ↦ (∫ y, G y ∂μ) * F x) μ := (hF.integrable one_le_two).const_mul _
    calc ∫ x, inner ℝ (centeredLp hp hG'.1 x) ((hF.toLp F) x) ∂μ
        = ∫ x, (G x - ∫ y, G y ∂μ) * F x ∂μ := integral_congr_ae (by
          filter_upwards [centeredLp_ae_eq hp hG'.1, MemLp.coeFn_toLp hF] with x ha hb
          rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm])
      _ = (∫ x, G x * F x ∂μ) - (∫ y, G y ∂μ) * ∫ x, F x ∂μ := by
          simp_rw [sub_mul]; rw [integral_sub h1 h2, integral_const_mul]
      _ = ∫ x, G x * F x ∂μ := by rw [hmean, mul_zero, sub_zero]
  rw [← hlhs, ← hriesz, real_inner_comm]
  change inner ℝ (v : RademacherGradSpace p) (u₀ : RademacherGradSpace p) = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [gradSeqOfSobolev_ae_eq hp hG k, rademacherGrad_pseudoInvOU_ae_eq hp hF k]
    with x hv hu
  rw [hv, hu, neg_neg, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Uniqueness of `rademacherPseudoInvOU p F` from centeredness and the duality identity. -/
theorem rademacherPseudoInvOU_ae_eq_of_duality {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F H : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p))
    (hmeanF : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (hH : InRademacherSobolev p H) (hmeanH : ∫ x, H x ∂(rademacherSeqLaw p) = 0)
    (hdual : ∀ G, InRademacherSobolev p G →
      ∫ x, G x * F x ∂(rademacherSeqLaw p) =
        ∑' k : ℕ, ∫ x, rademacherGrad p k G x * (-rademacherGrad p k H x)
          ∂(rademacherSeqLaw p)) :
    rademacherPseudoInvOU p F =ᵐ[rademacherSeqLaw p] H := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let D := fun x ↦ rademacherPseudoInvOU p F x - H x
  have hL := inRademacherSobolev_rademacherPseudoInvOU hp hF; have hD := hL.sub hp hH
  have hL' := (inRademacherSobolev_iff p _).mp hL
  have hH' := (inRademacherSobolev_iff p H).mp hH
  have hD' := (inRademacherSobolev_iff p D).mp hD
  have hmeanD : ∫ x, D x ∂μ = 0 := by
    rw [integral_sub (hL'.1.integrable one_le_two) (hH'.1.integrable one_le_two),
      integral_rademacherPseudoInvOU_eq_zero hp hF, hmeanH, sub_self]
  have hsum1 := summable_integral_rademacherGrad_mul_neg_rademacherPseudoInvOU hp hF hD
  have hsum2 : Summable (fun k : ℕ ↦
      ∫ x, rademacherGrad p k D x * (-rademacherGrad p k H x) ∂μ) := by
    refine Summable.of_norm_bounded ((hD'.2.add hH'.2).mul_left (1 / 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs]; have hDD := memLp_rademacherGrad hp k hD'.1
    have hDH := memLp_rademacherGrad hp k hH'.1
    calc |∫ x, rademacherGrad p k D x * (-rademacherGrad p k H x) ∂μ|
        ≤ ∫ x, |rademacherGrad p k D x * (-rademacherGrad p k H x)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (1 / 2 : ℝ) * ((rademacherGrad p k D x) ^ 2 + (rademacherGrad p k H x) ^ 2) ∂μ := by
          refine integral_mono (hDD.integrable_mul hDH.neg).abs
            ((hDD.integrable_sq.add hDH.integrable_sq).const_mul (1 / 2)) fun x ↦ ?_
          dsimp only; rw [abs_mul, abs_neg]
          nlinarith [sq_nonneg (|rademacherGrad p k D x| - |rademacherGrad p k H x|),
            sq_abs (rademacherGrad p k D x), sq_abs (rademacherGrad p k H x)]
      _ = (1 / 2 : ℝ) * ((∫ x, (rademacherGrad p k D x) ^ 2 ∂μ) +
            (∫ x, (rademacherGrad p k H x) ^ 2 ∂μ)) := by
          rw [integral_const_mul, integral_add hDD.integrable_sq hDH.integrable_sq]
  have heq : ∑' k : ℕ, ∫ x, (rademacherGrad p k D x) ^ 2 ∂μ = 0 := by
    have hsub := (hsum2.tsum_sub hsum1).symm
    have hzero : (∑' k : ℕ, ∫ x, rademacherGrad p k D x * (-rademacherGrad p k H x) ∂μ) -
        (∑' k : ℕ, ∫ x, rademacherGrad p k D x *
          (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ∂μ) = 0 := by
      rw [← hdual D hD, ← integral_mul_eq_tsum_rademacherPseudoInvOU hp hF hmeanF hD, sub_self]
    rw [hzero] at hsub; refine (tsum_congr fun k ↦ ?_).trans hsub.symm
    have hi1 : Integrable (fun x ↦ rademacherGrad p k D x * (-rademacherGrad p k H x)) μ :=
      (memLp_rademacherGrad hp k hD'.1).integrable_mul (memLp_rademacherGrad hp k hH'.1).neg
    have hi2 : Integrable (fun x ↦ rademacherGrad p k D x *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) x)) μ :=
      (memLp_rademacherGrad hp k hD'.1).integrable_mul (memLp_rademacherGrad hp k hL'.1).neg
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [show rademacherGrad p k D x =
      rademacherGrad p k (rademacherPseudoInvOU p F) x - rademacherGrad p k H x from
      rademacherGrad_sub p k _ _ x]; ring
  have hvar := variance_le_tsum_integral_rademacherGrad_sq hp hD
  rw [heq, variance_eq_sub hD'.1, hmeanD] at hvar
  have hsq_le : ∫ x, (D x) ^ 2 ∂μ ≤ 0 := by
    have : (∫ x, (D x) ^ 2 ∂μ) - (0 : ℝ) ^ 2 ≤ 0 := hvar; linarith
  have hsq0 : ∫ x, (D x) ^ 2 ∂μ = 0 := le_antisymm hsq_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hD'.1.integrable_sq).mp hsq0
  filter_upwards [hzero] with x hx; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Negation symmetry of `rademacherPseudoInvOU`: `L⁻¹(-F) =ᵐ[μ] -L⁻¹ F`. -/
theorem rademacherPseudoInvOU_neg_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    rademacherPseudoInvOU p (fun x ↦ -F x) =ᵐ[rademacherSeqLaw p]
      fun x ↦ -rademacherPseudoInvOU p F x := by
  have hFneg : MemLp (fun x ↦ -F x) 2 (rademacherSeqLaw p) := hF.neg
  rw [rademacherPseudoInvOU_eq_lp hp hFneg, rademacherPseudoInvOU_eq_lp hp hF]
  have htoLp : hFneg.toLp (fun x ↦ -F x) = -(hF.toLp F) := by
    ext1; exact (MemLp.coeFn_toLp hFneg).trans
      ((show (fun x ↦ -F x) =ᵐ[rademacherSeqLaw p] -(hF.toLp F : (ℕ → ℝ) → ℝ) from by
        filter_upwards [MemLp.coeFn_toLp hF] with x hx; simp [hx]).trans (Lp.coeFn_neg _).symm)
  have hfunc : rademacherDualFunctional hp (-(hF.toLp F)) =
      -(rademacherDualFunctional hp (hF.toLp F)) := by
    ext u; change inner ℝ (rademacherGradInv hp u) (-(hF.toLp F)) =
      -(inner ℝ (rademacherGradInv hp u) (hF.toLp F)); exact inner_neg_right _ _
  have hinv_neg (u : rademacherGradSubmodule hp) :
      rademacherGradInv hp (-u) = -(rademacherGradInv hp u) := by
    refine rademacherGradInv_eq hp ?_ fun k ↦ ?_
    · calc ∫ x, (-(rademacherGradInv hp u) : Lp ℝ 2 (rademacherSeqLaw p)) x
            ∂(rademacherSeqLaw p)
          = ∫ x, -(rademacherGradInv hp u x) ∂(rademacherSeqLaw p) :=
            integral_congr_ae (Lp.coeFn_neg _)
        _ = 0 := by rw [integral_neg, (rademacherGradInv_spec hp u).1, neg_zero]
    · rw [Submodule.coe_neg, lp.coeFn_neg, Pi.neg_apply, (rademacherGradInv_spec hp u).2 k,
        ← neg_one_smul ℝ (rademacherGradInv hp u), rademacherGradLp_smul, neg_one_smul]
  have hriesz_neg :
      rademacherRieszRep hp (-(hF.toLp F)) = -(rademacherRieszRep hp (hF.toLp F)) := by
    simp only [rademacherRieszRep, hfunc, map_neg]
  have hlp : rademacherPseudoInvOULp hp (hFneg.toLp (fun x ↦ -F x)) =
      -(rademacherPseudoInvOULp hp (hF.toLp F)) := by
    rw [htoLp, rademacherPseudoInvOULp, rademacherPseudoInvOULp, hriesz_neg, hinv_neg]
  rw [hlp]; exact Lp.coeFn_neg _

/-- Negation invariance of `rademacherSteinWeight`: `W_p(-F) =ᵐ[μ] W_p(F)`. -/
theorem rademacherSteinWeight_neg_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    {F : (ℕ → ℝ) → ℝ} (hF : MemLp F 2 (rademacherSeqLaw p)) :
    rademacherSteinWeight p (fun x ↦ -F x) =ᵐ[rademacherSeqLaw p]
      rademacherSteinWeight p F := by
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ,
      rademacherGrad p k (rademacherPseudoInvOU p (fun y ↦ -F y)) x =
        -rademacherGrad p k (rademacherPseudoInvOU p F) x := by
    rw [ae_all_iff]; intro k
    filter_upwards [rademacherGrad_ae_eq hp k (rademacherPseudoInvOU_neg_ae_eq hp hF)] with x hx
    rw [hx, rademacherGrad_neg]
  filter_upwards [hall] with x hx
  rw [rademacherSteinWeight_apply, rademacherSteinWeight_apply]
  refine tsum_congr fun k ↦ ?_; rw [rademacherGrad_neg, hx k]; ring

/-- First-chaos evaluation: `L⁻¹ Y_{k₀} =ᵐ[μ] -Y_{k₀}`. -/
theorem rademacherPseudoInvOU_rademacherStdCoord_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    (k₀ : ℕ) : rademacherPseudoInvOU p (rademacherStdCoord p k₀) =ᵐ[rademacherSeqLaw p]
      fun x ↦ -rademacherStdCoord p k₀ x := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hY := inRademacherSobolev_rademacherStdCoord hp k₀
  have hY_mem : MemLp (rademacherStdCoord p k₀) 2 (rademacherSeqLaw p) :=
    ((inRademacherSobolev_iff p _).mp hY).1
  refine rademacherPseudoInvOU_ae_eq_of_duality hp hY_mem
    (integral_rademacherStdCoord_eq_zero hp k₀)
    hY.neg (by rw [integral_neg, integral_rademacherStdCoord_eq_zero hp k₀, neg_zero])
    fun G hG ↦ ?_
  have hG_mem : MemLp G 2 (rademacherSeqLaw p) := ((inRademacherSobolev_iff p G).mp hG).1
  have htsum : ∑' k : ℕ, ∫ x,
      rademacherGrad p k G x * (-rademacherGrad p k (fun y ↦ -rademacherStdCoord p k₀ y) x)
        ∂(rademacherSeqLaw p) =
      ∫ x, rademacherGrad p k₀ G x ∂(rademacherSeqLaw p) := by
    rw [tsum_eq_single k₀]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [rademacherGrad_neg, neg_neg, rademacherGrad_rademacherStdCoord (hp k₀) k₀ x,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
    · intro k hne
      have hzero : (fun x ↦ rademacherGrad p k G x *
          (-rademacherGrad p k (fun y ↦ -rademacherStdCoord p k₀ y) x)) = 0 := by
        ext x; rw [rademacherGrad_neg, neg_neg, rademacherGrad_rademacherStdCoord (hp k₀) k x,
          ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]; rfl
      rw [hzero]; simp
  have hintGY : Integrable (fun x ↦ G x * rademacherStdCoord p k₀ x) (rademacherSeqLaw p) :=
    hG_mem.integrable_mul hY_mem
  rw [htsum, integral_rademacherSeqMeasure_eq_add_update hpIcc k₀ hintGY]
  have hpos := (memLp_rademacherFlipPos hp k₀ hG_mem).integrable one_le_two
  have hneg := (memLp_rademacherFlipNeg hp k₀ hG_mem).integrable one_le_two
  simp only [rademacherStdCoord_apply, Function.update_self, integral_mul_const]
  rw [rademacherGrad_def, integral_const_mul, integral_sub hpos hneg]
  have hprod_pos : 0 < p k₀ * (1 - p k₀) := mul_pos (hp k₀).1 (sub_pos.mpr (hp k₀).2)
  have hsq : Real.sqrt (p k₀ * (1 - p k₀)) ^ 2 = p k₀ * (1 - p k₀) := Real.sq_sqrt hprod_pos.le
  rw [show (1 - p k₀) * p k₀ = p k₀ * (1 - p k₀) from mul_comm _ _]
  have hne : Real.sqrt (p k₀ * (1 - p k₀)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  simp only [← rademacherFlipPos_apply, ← rademacherFlipNeg_apply]
  field_simp [hne]; rw [hsq]; ring

/-- First-chaos Stein weight: `W_p(Y_{k₀}) =ᵐ[μ] 1`. -/
theorem rademacherSteinWeight_rademacherStdCoord_ae_eq {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Ioo 0 1)
    (k₀ : ℕ) : rademacherSteinWeight p (rademacherStdCoord p k₀) =ᵐ[rademacherSeqLaw p]
      fun _ ↦ (1 : ℝ) := by
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ,
      rademacherGrad p k (rademacherPseudoInvOU p (rademacherStdCoord p k₀)) x =
        if k = k₀ then -1 else 0 := by
    rw [ae_all_iff]; intro k
    filter_upwards [rademacherGrad_ae_eq hp k
      (rademacherPseudoInvOU_rademacherStdCoord_ae_eq hp k₀)] with x hx
    rw [hx, rademacherGrad_neg, rademacherGrad_rademacherStdCoord (hp k₀) k x]; split_ifs <;> simp
  filter_upwards [hall] with x hx
  rw [rademacherSteinWeight_apply, tsum_eq_single k₀]
  · rw [rademacherGrad_rademacherStdCoord (hp k₀) k₀ x, hx k₀]; simp
  · intro k hne
    rw [rademacherGrad_rademacherStdCoord (hp k₀) k x,
      ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]

/-! ### 2. Adjoint Divergence `δ`, Finite-Support Formula, and Concrete Witness -/

/-- Adjoint divergence relation `δ(u) = K` on `rademacherSeqLaw p`. -/
def HasRademacherDiv (p : ℕ → ℝ) (u : ℕ → (ℕ → ℝ) → ℝ) (K : (ℕ → ℝ) → ℝ) : Prop :=
  (∀ k, MemLp (u k) 2 (rademacherSeqLaw p)) ∧
    Summable (fun k : ℕ ↦ ∫ x, (u k x) ^ 2 ∂(rademacherSeqLaw p)) ∧
    MemLp K 2 (rademacherSeqLaw p) ∧
    ∀ G, InRademacherSobolev p G →
      ∫ x, (∑' k : ℕ, rademacherGrad p k G x * u k x) ∂(rademacherSeqLaw p) =
        ∫ x, G x * K x ∂(rademacherSeqLaw p)

/-- Definitional characterization of `ProbabilityTheory.HasRademacherDiv`. -/
@[simp, grind =]
theorem hasRademacherDiv_iff (p : ℕ → ℝ) (u : ℕ → (ℕ → ℝ) → ℝ) (K : (ℕ → ℝ) → ℝ) :
    HasRademacherDiv p u K ↔
      (∀ k, MemLp (u k) 2 (rademacherSeqLaw p)) ∧
        Summable (fun k : ℕ ↦ ∫ x, (u k x) ^ 2 ∂(rademacherSeqLaw p)) ∧
        MemLp K 2 (rademacherSeqLaw p) ∧
        ∀ G, InRademacherSobolev p G →
          ∫ x, (∑' k : ℕ, rademacherGrad p k G x * u k x) ∂(rademacherSeqLaw p) =
            ∫ x, G x * K x ∂(rademacherSeqLaw p) := Iff.rfl

/-- Domain `Dom(δ)` of the discrete Rademacher divergence operator. -/
def InRademacherDivDomain (p : ℕ → ℝ) (u : ℕ → (ℕ → ℝ) → ℝ) : Prop := ∃ K, HasRademacherDiv p u K

/-- Definitional characterization of `ProbabilityTheory.InRademacherDivDomain`. -/
@[simp, grind =]
theorem inRademacherDivDomain_iff (p : ℕ → ℝ) (u : ℕ → (ℕ → ℝ) → ℝ) :
    InRademacherDivDomain p u ↔ ∃ K, HasRademacherDiv p u K := Iff.rfl

/-- Discrete Rademacher divergence operator `δ(u)` (returning `0` outside
`InRademacherDivDomain`). -/
def rademacherDiv (p : ℕ → ℝ) (u : ℕ → (ℕ → ℝ) → ℝ) : (ℕ → ℝ) → ℝ := by
  classical exact if h : InRademacherDivDomain p u then h.choose else 0

/-- Every `u ∈ InRademacherDivDomain p` satisfies `HasRademacherDiv p u (rademacherDiv p u)`. -/
theorem InRademacherDivDomain.hasRademacherDiv {p : ℕ → ℝ} {u : ℕ → (ℕ → ℝ) → ℝ}
    (hu : InRademacherDivDomain p u) : HasRademacherDiv p u (rademacherDiv p u) := by
  classical
  have heq : rademacherDiv p u = hu.choose := dite_eq_left hu
  rw [heq]; exact hu.choose_spec

/-- Uniqueness of the discrete Rademacher divergence in `L²(rademacherSeqLaw p)`. -/
theorem HasRademacherDiv.unique {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {u : ℕ → (ℕ → ℝ) → ℝ} {K₁ K₂ : (ℕ → ℝ) → ℝ}
    (h₁ : HasRademacherDiv p u K₁) (h₂ : HasRademacherDiv p u K₂) :
    K₁ =ᵐ[rademacherSeqLaw p] K₂ := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have h1 : Integrable K₁ μ := h₁.2.2.1.integrable one_le_two
  have h2 : Integrable K₂ μ := h₂.2.2.1.integrable one_le_two
  have hset : ∀ s : Set (ℕ → ℝ), MeasurableSet s →
      ∫ x in s, K₁ x ∂μ = ∫ x in s, K₂ x ∂μ := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
    | empty => simp
    | basic C hC =>
      rcases (mem_measurableCylinders C).mp hC with ⟨S, T, hT, rfl⟩
      let G : (ℕ → ℝ) → ℝ := (cylinder S T).indicator (fun _ ↦ (1 : ℝ))
      have hG : InRademacherSobolev p G := by
        refine inRademacherSobolev_of_dependsOn_finset_of_bdd hp (S := S)
          (measurable_const.indicator (MeasurableSet.cylinder S hT)) (B := 1)
          (fun x ↦ by by_cases hx : x ∈ cylinder S T <;> simp [G, hx]) fun x y hxy ↦ ?_
        have hres : S.restrict x = S.restrict y := funext fun i ↦ hxy i.1 i.2
        have hiff : x ∈ cylinder S T ↔ y ∈ cylinder S T := by rw [mem_cylinder, mem_cylinder, hres]
        by_cases hx : x ∈ cylinder S T
        · simp [G, hx, hiff.mp hx]
        · simp [G, hx, mt hiff.mpr hx]
      have heq := (h₁.2.2.2 G hG).symm.trans (h₂.2.2.2 G hG)
      have hmul (K : (ℕ → ℝ) → ℝ) : ∫ x, G x * K x ∂μ = ∫ x in cylinder S T, K x ∂μ := by
        rw [← integral_indicator (MeasurableSet.cylinder S hT)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ cylinder S T <;> simp [G, hx])
      rw [hmul K₁, hmul K₂] at heq; exact heq
    | compl C hC ih =>
      have huniv : ∫ x, K₁ x ∂μ = ∫ x, K₂ x ∂μ := by
        simpa using (h₁.2.2.2 (fun _ ↦ 1) (InRademacherSobolev.const hp 1)).symm.trans
          (h₂.2.2.2 (fun _ ↦ 1) (InRademacherSobolev.const hp 1))
      rw [setIntegral_compl hC h1, setIntegral_compl hC h2, ih, huniv]
    | iUnion g hdisj hgm ih =>
      rw [integral_iUnion hgm hdisj h1.integrableOn, integral_iUnion hgm hdisj h2.integrableOn]
      exact tsum_congr ih
  exact Integrable.ae_eq_of_forall_setIntegral_eq K₁ K₂ h1 h2 fun s hs _ ↦ hset s hs

/-- If `HasRademacherDiv p u K`, then `rademacherDiv p u =ᵐ[μ] K`. -/
theorem HasRademacherDiv.rademacherDiv_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {u : ℕ → (ℕ → ℝ) → ℝ} {K : (ℕ → ℝ) → ℝ} (h : HasRademacherDiv p u K) :
    rademacherDiv p u =ᵐ[rademacherSeqLaw p] K :=
  (InRademacherDivDomain.hasRademacherDiv ⟨K, h⟩).unique hp h

/-- Single-coordinate divergence formula: for `v ∈ L²` placed at coordinate `k₀`,
`δ(u) = (p_{k₀} v⁺_{k₀} + (1 - p_{k₀}) v⁻_{k₀}) Y_{k₀}`. -/
theorem hasRademacherDiv_single {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k₀ : ℕ)
    {v : (ℕ → ℝ) → ℝ} (hv : MemLp v 2 (rademacherSeqLaw p)) :
    HasRademacherDiv p (fun k x ↦ if k = k₀ then v x else 0)
      (fun x ↦ (p k₀ * rademacherFlipPos k₀ v x + (1 - p k₀) * rademacherFlipNeg k₀ v x) *
        rademacherStdCoord p k₀ x) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  let Ekv : (ℕ → ℝ) → ℝ := coordAvg p k₀ v
  have hEkv : MemLp Ekv 2 μ := memLp_coordAvg hp k₀ hv
  let M : ℝ := (1 + |p k₀| + |1 - p k₀|) / |2 * Real.sqrt ((1 - p k₀) * p k₀)|
  have hK : MemLp (fun x ↦ Ekv x * rademacherStdCoord p k₀ x) 2 μ := by
    refine MemLp.of_le_mul (c := M) hEkv
      (hEkv.aestronglyMeasurable.mul (measurable_rademacherStdCoord p k₀).aestronglyMeasurable) ?_
    filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k₀] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]; gcongr
    rw [rademacherStdCoord_apply, abs_div]; refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hx1 : |x k₀| = 1 := by rcases hx with h | h <;> simp [h]
    calc |x k₀ - p k₀ + (1 - p k₀)| ≤ |x k₀ - p k₀| + |1 - p k₀| := abs_add_le _ _
      _ ≤ |x k₀| + |p k₀| + |1 - p k₀| := by gcongr; exact abs_sub _ _
      _ = 1 + |p k₀| + |1 - p k₀| := by rw [hx1]
  refine ⟨fun k ↦ by by_cases h : k = k₀ <;> simp [h, hv],
    summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
      have hne : k ≠ k₀ := Finset.notMem_singleton.mp hk; simp [hne],
    hK, fun G hG ↦ ?_⟩
  have hG_mem : MemLp G 2 μ := ((inRademacherSobolev_iff p G).mp hG).1
  have htsum : (fun x ↦ ∑' k : ℕ, rademacherGrad p k G x * (if k = k₀ then v x else 0)) =
      fun x ↦ rademacherGrad p k₀ G x * v x := by
    ext x; rw [tsum_eq_single k₀ fun k hne ↦ by simp [hne]]; simp
  have hintL : Integrable (fun x ↦ rademacherGrad p k₀ G x * v x) μ :=
    (memLp_rademacherGrad hp k₀ hG_mem).integrable_mul hv
  have hintR : Integrable (fun x ↦ G x * (Ekv x * rademacherStdCoord p k₀ x)) μ :=
    hG_mem.integrable_mul hK
  rw [htsum]
  change ∫ x, rademacherGrad p k₀ G x * v x ∂μ =
    ∫ x, G x * (Ekv x * rademacherStdCoord p k₀ x) ∂μ
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k₀ hintL,
    integral_rademacherSeqMeasure_eq_add_update hpIcc k₀ hintR]
  have hDG := memLp_rademacherGrad hp k₀ hG_mem
  have hpos_v := memLp_rademacherFlipPos hp k₀ hv; have hneg_v := memLp_rademacherFlipNeg hp k₀ hv
  have hpos_G := memLp_rademacherFlipPos hp k₀ hG_mem
  have hneg_G := memLp_rademacherFlipNeg hp k₀ hG_mem
  have hlhs : p k₀ * ∫ x, rademacherGrad p k₀ G (Function.update x k₀ 1) *
        v (Function.update x k₀ 1) ∂μ +
      (1 - p k₀) * ∫ x, rademacherGrad p k₀ G (Function.update x k₀ (-1)) *
        v (Function.update x k₀ (-1)) ∂μ =
      ∫ x, rademacherGrad p k₀ G x * Ekv x ∂μ := by
    simp only [rademacherGrad_update_self]
    simp only [← rademacherFlipPos_apply, ← rademacherFlipNeg_apply]
    have hi1 : Integrable (fun x ↦ p k₀ * (rademacherGrad p k₀ G x * rademacherFlipPos k₀ v x))
        μ := (hDG.integrable_mul hpos_v).const_mul _
    have hi2 : Integrable
        (fun x ↦ (1 - p k₀) * (rademacherGrad p k₀ G x * rademacherFlipNeg k₀ v x)) μ :=
      (hDG.integrable_mul hneg_v).const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Ekv, coordAvg]; ring
  have hrhs : p k₀ * ∫ x, G (Function.update x k₀ 1) *
        (Ekv (Function.update x k₀ 1) * rademacherStdCoord p k₀ (Function.update x k₀ 1)) ∂μ +
      (1 - p k₀) * ∫ x, G (Function.update x k₀ (-1)) *
        (Ekv (Function.update x k₀ (-1)) * rademacherStdCoord p k₀ (Function.update x k₀ (-1))) ∂μ =
      ∫ x, rademacherGrad p k₀ G x * Ekv x ∂μ := by
    have hEkv_up (x c) : Ekv (Function.update x k₀ c) = Ekv x := by
      simp [Ekv, coordAvg, rademacherFlipPos_apply, rademacherFlipNeg_apply]
    simp only [hEkv_up, rademacherStdCoord_apply, Function.update_self]
    simp only [← rademacherFlipPos_apply, ← rademacherFlipNeg_apply]
    let c1 : ℝ := (1 - p k₀ + (1 - p k₀)) / (2 * Real.sqrt ((1 - p k₀) * p k₀))
    let c2 : ℝ := (-1 - p k₀ + (1 - p k₀)) / (2 * Real.sqrt ((1 - p k₀) * p k₀))
    have hi1 : Integrable (fun x ↦ p k₀ * (rademacherFlipPos k₀ G x * (Ekv x * c1))) μ :=
      (hpos_G.integrable_mul (hEkv.mul_const c1)).const_mul _
    have hi2 : Integrable (fun x ↦ (1 - p k₀) * (rademacherFlipNeg k₀ G x * (Ekv x * c2))) μ :=
      (hneg_G.integrable_mul (hEkv.mul_const c2)).const_mul _
    change p k₀ * ∫ x, rademacherFlipPos k₀ G x * (Ekv x * c1) ∂μ +
        (1 - p k₀) * ∫ x, rademacherFlipNeg k₀ G x * (Ekv x * c2) ∂μ = _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [c1, c2]; rw [rademacherGrad_apply]
    have hprod_pos : 0 < p k₀ * (1 - p k₀) := mul_pos (hp k₀).1 (sub_pos.mpr (hp k₀).2)
    have hsq : Real.sqrt (p k₀ * (1 - p k₀)) ^ 2 = p k₀ * (1 - p k₀) := Real.sq_sqrt hprod_pos.le
    rw [show (1 - p k₀) * p k₀ = p k₀ * (1 - p k₀) from mul_comm _ _]
    have hne : Real.sqrt (p k₀ * (1 - p k₀)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
    field_simp [hne]; rw [hsq]; ring
  rw [hlhs, hrhs]

/-- Single-coordinate divergence when `v` does not depend on coordinate `k₀`: `δ(u) = v Y_{k₀}`. -/
theorem hasRademacherDiv_single_of_indep_coord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k₀ : ℕ)
    {v : (ℕ → ℝ) → ℝ} (hv : MemLp v 2 (rademacherSeqLaw p))
    (hind : ∀ x c, v (Function.update x k₀ c) = v x) :
    HasRademacherDiv p (fun k x ↦ if k = k₀ then v x else 0)
      (fun x ↦ v x * rademacherStdCoord p k₀ x) := by
  have h := hasRademacherDiv_single hp k₀ hv
  convert h using 2 with x
  simp only [rademacherFlipPos_apply, rademacherFlipNeg_apply, hind]; ring

/-- Finite-support divergence formula: if `u k = 0` for `k ∉ S` and `u k ∈ L²` for `k ∈ S`, then
`u ∈ Dom(δ)` with `δ(u) = ∑_{k ∈ S} (p_k (u_k)⁺_k + (1 - p_k) (u_k)⁻_k) Y_k`. -/
theorem hasRademacherDiv_of_support_subset_finset {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {S : Finset ℕ} {u : ℕ → (ℕ → ℝ) → ℝ} (hsupp : ∀ k ∉ S, u k = 0)
    (hu : ∀ k ∈ S, MemLp (u k) 2 (rademacherSeqLaw p)) :
    HasRademacherDiv p u (fun x ↦ ∑ k ∈ S,
      (p k * rademacherFlipPos k (u k) x + (1 - p k) * rademacherFlipNeg k (u k) x) *
        rademacherStdCoord p k x) := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hu_all : ∀ k, MemLp (u k) 2 μ := fun k ↦ by
    by_cases hk : k ∈ S
    · exact hu k hk
    · rw [hsupp k hk]; exact memLp_const 0
  have hsingle (k) (hk : k ∈ S) := hasRademacherDiv_single hp k (hu k hk)
  refine ⟨hu_all, summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hsupp k hk],
    MeasureTheory.memLp_finsetSum S fun k hk ↦ (hsingle k hk).2.2.1, fun G hG ↦ ?_⟩
  have hG_mem : MemLp G 2 μ := ((inRademacherSobolev_iff p G).mp hG).1
  have htsum : (fun x ↦ ∑' k : ℕ, rademacherGrad p k G x * u k x) =
      fun x ↦ ∑ k ∈ S, rademacherGrad p k G x * u k x := by
    ext x; rw [tsum_eq_sum fun k hk ↦ by simp [hsupp k hk]]
  rw [htsum]
  have hlhs : ∫ x, (∑ k ∈ S, rademacherGrad p k G x * u k x) ∂μ =
      ∑ k ∈ S, ∫ x, rademacherGrad p k G x * u k x ∂μ :=
    MeasureTheory.integral_finsetSum S fun k hk ↦
      (memLp_rademacherGrad hp k hG_mem).integrable_mul (hu k hk)
  have hrhs : ∫ x, G x * (∑ k ∈ S,
        (p k * rademacherFlipPos k (u k) x + (1 - p k) * rademacherFlipNeg k (u k) x) *
          rademacherStdCoord p k x) ∂μ =
      ∑ k ∈ S, ∫ x, G x * ((p k * rademacherFlipPos k (u k) x +
        (1 - p k) * rademacherFlipNeg k (u k) x) * rademacherStdCoord p k x) ∂μ := by
    simp_rw [Finset.mul_sum]
    exact MeasureTheory.integral_finsetSum S fun k hk ↦
      hG_mem.integrable_mul (hsingle k hk).2.2.1
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hstep := (hsingle k hk).2.2.2 G hG
  have htsum_k : (fun x ↦ ∑' j : ℕ, rademacherGrad p j G x * (if j = k then u k x else 0)) =
      fun x ↦ rademacherGrad p k G x * u k x := by
    ext x; rw [tsum_eq_single k fun j hne ↦ by simp [hne]]; simp
  rwa [htsum_k] at hstep

/-- Every finitely supported `L²` process belongs to `InRademacherDivDomain p`. -/
theorem inRademacherDivDomain_of_support_subset_finset {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {S : Finset ℕ} {u : ℕ → (ℕ → ℝ) → ℝ} (hsupp : ∀ k ∉ S, u k = 0)
    (hu : ∀ k ∈ S, MemLp (u k) 2 (rademacherSeqLaw p)) : InRademacherDivDomain p u :=
  ⟨_, hasRademacherDiv_of_support_subset_finset hp hsupp hu⟩

/-- Explicit almost-everywhere evaluation of `rademacherDiv p u` for finitely supported `u`. -/
theorem rademacherDiv_ae_eq_sum_of_support_subset_finset {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {S : Finset ℕ} {u : ℕ → (ℕ → ℝ) → ℝ} (hsupp : ∀ k ∉ S, u k = 0)
    (hu : ∀ k ∈ S, MemLp (u k) 2 (rademacherSeqLaw p)) :
    rademacherDiv p u =ᵐ[rademacherSeqLaw p] fun x ↦ ∑ k ∈ S,
      (p k * rademacherFlipPos k (u k) x + (1 - p k) * rademacherFlipNeg k (u k) x) *
        rademacherStdCoord p k x :=
  (hasRademacherDiv_of_support_subset_finset hp hsupp hu).rademacherDiv_ae_eq
    (fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩)

/-- Concrete non-vacuity witness on symmetric Rademacher sequences (`p ≡ 1/2`): for
`F = rademacherStdCoord p 0`, `rademacherSteinWeight p F = 1` a.e. and
`u_k = (p_k (1 - p_k))^{-1/2} D_k F |D_k L⁻¹ F|` has `rademacherDiv p u = 2 * F` a.e. -/
theorem exists_nontrivial_rademacher_stein_and_div :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
    let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦
      (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
        |rademacherGrad p k (rademacherPseudoInvOU p F) x|
    (∀ k, p k ∈ Set.Ioo 0 1) ∧ InRademacherSobolev p F ∧
      (rademacherSteinWeight p F =ᵐ[rademacherSeqLaw p] fun _ ↦ (1 : ℝ)) ∧
      InRademacherDivDomain p u ∧
      (rademacherDiv p u =ᵐ[rademacherSeqLaw p] fun x ↦ 2 * F x) := by
  dsimp only; let p : ℕ → ℝ := fun _ ↦ 1 / 2
  have hp : ∀ k, p k ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let F : (ℕ → ℝ) → ℝ := rademacherStdCoord p 0
  let u : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
    |rademacherGrad p k (rademacherPseudoInvOU p F) x|
  have hF : InRademacherSobolev p F := inRademacherSobolev_rademacherStdCoord hp 0
  have hW : rademacherSteinWeight p F =ᵐ[rademacherSeqLaw p] fun _ ↦ (1 : ℝ) :=
    rademacherSteinWeight_rademacherStdCoord_ae_eq hp 0
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu0 : u 0 =ᵐ[rademacherSeqLaw p] fun _ ↦ (2 : ℝ) := by
    filter_upwards [rademacherGrad_ae_eq hp 0
      (rademacherPseudoInvOU_rademacherStdCoord_ae_eq hp 0)] with x hx
    simp only [u, p, F, hsqrt, hx, rademacherGrad_neg, rademacherGrad_rademacherStdCoord (hp 0) 0,
      ↓reduceIte]; norm_num
  have hsupp : ∀ k ∉ ({0} : Finset ℕ), u k = 0 := fun k hk ↦ by
    have hne : k ≠ 0 := Finset.notMem_singleton.mp hk; ext x
    change (Real.sqrt (p k * (1 - p k)))⁻¹ * rademacherGrad p k F x *
      |rademacherGrad p k (rademacherPseudoInvOU p F) x| = 0
    rw [show rademacherGrad p k F x = 0 by
      rw [rademacherGrad_rademacherStdCoord (hp 0) k x,
        ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)], mul_zero, zero_mul]
  have hu_mem : ∀ k ∈ ({0} : Finset ℕ), MemLp (u k) 2 (rademacherSeqLaw p) := fun k hk ↦ by
    rw [Finset.mem_singleton.mp hk]; exact (memLp_const (2 : ℝ)).ae_eq hu0.symm
  have hdom : InRademacherDivDomain p u :=
    inRademacherDivDomain_of_support_subset_finset hp hsupp hu_mem
  have hdiv : rademacherDiv p u =ᵐ[rademacherSeqLaw p] fun x ↦ 2 * F x := by
    filter_upwards [rademacherDiv_ae_eq_sum_of_support_subset_finset hp hsupp hu_mem,
      rademacherFlipPos_ae_eq hp 0 hu0, rademacherFlipNeg_ae_eq hp 0 hu0] with x h1 h2 h3
    rw [h1, Finset.sum_singleton]
    have h2' : rademacherFlipPos 0 (u 0) x = 2 := by simpa [rademacherFlipPos_apply] using h2
    have h3' : rademacherFlipNeg 0 (u 0) x = 2 := by simpa [rademacherFlipNeg_apply] using h3
    rw [h2', h3']; simp only [p, F]; ring
  exact ⟨hp, hF, hW, hdom, hdiv⟩

end ProbabilityTheory
