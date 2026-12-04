module

public import PaperLib.Probability.FunctionalLimit.L2Approx
public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Resampling.Jackknife

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.JackknifeUStatistic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Degenerate Order-2 $U$-Statistics, Hilbert–Schmidt Spectral Expansion, and Weak Limits

$L^2$ variance formula, separable-free Hilbert–Schmidt spectral expansion, and weighted chi-square
weak limit theorems for degenerate symmetric order-$2$ $U$-statistics
`ProbabilityTheory.orderedUStatistic` under product probability laws $\mu^{\otimes n}$.

## Main declarations
* `ProbabilityTheory.integral_sq_orderedUStatistic_of_degenerate`,
  `ProbabilityTheory.integral_mul_orderedUStatistic_sq_le_of_degenerate`: exact $L^2$ variance and
  uniform $4 \int h^2\,\mathrm{d}\mu^{\otimes 2}$ bound.
* `ProbabilityTheory.exists_spectralExpansion_of_isSymmetricKernel`: separable-free spectral
  expansion in $L^2(\mu^{\otimes 2})$.
* `ProbabilityTheory.tendstoInDistribution_mul_orderedUStatistic_of_spectralExpansion`,
  `ProbabilityTheory.tendstoInDistribution_mul_orderedUStatistic_degenerate`,
  `ProbabilityTheory.tendstoInDistribution_mul_orderedUStatistic_prod_degenerate`: weighted
  chi-square weak limit theorems for $n U_n(h)$ and product kernels $h_X \otimes h_Y$.
* `ProbabilityTheory.rademacherPairProd_deg_var_witness`,
  `ProbabilityTheory.tendstoInDistribution_rademacherPairProd_degenerate_witness`,
  `ProbabilityTheory.nonDegenerate_abs_var_diverges_witness`: Rademacher variance, $Z^2 - 1$ limit,
  and sharpness witnesses.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Exact $L^2$ Degenerate Variance (`Fin 2 → α`) -/

section DegenerateVariance

private lemma measurePreserving_finTwoArrow_symm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (fun p : α × α ↦ (![p.1, p.2] : Fin 2 → α)) (μ.prod μ)
      (Measure.pi fun _ : Fin 2 ↦ μ) := by
  rw [show (fun p : α × α ↦ (![p.1, p.2] : Fin 2 → α)) =
      ⇑(MeasurableEquiv.finTwoArrow (α := α)).symm from
    funext fun p ↦ ((MeasurableEquiv.finTwoArrow (α := α)).symm_apply_eq.mpr rfl).symm]
  exact (measurePreserving_finTwoArrow μ).symm

private lemma integral_finTwo_eq_prod {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) [SigmaFinite μ] (g : α × α → E) :
    ∫ y : Fin 2 → α, g (y 0, y 1) ∂(Measure.pi fun _ : Fin 2 ↦ μ) =
      ∫ p : α × α, g p ∂(μ.prod μ) := (measurePreserving_finTwoArrow μ).integral_comp' g

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma integrable_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (j : ι) :
    Integrable (fun x : ι → α ↦ f (x j)) (Measure.pi fun _ : ι ↦ μ) :=
  (measurePreserving_eval (fun _ : ι ↦ μ) j).integrable_comp_of_integrable hf

private lemma card_finTwo_emb (n : ℕ) : Fintype.card (Fin 2 ↪ Fin n) = n * (n - 1) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_succ,
    Nat.descFactorial_one]; ring

private lemma card_finTwo_emb_cast {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [card_finTwo_emb, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

private lemma cast_sub_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))

private lemma prod_finTwo_term {α : Type*} (c : ℝ) (f : α → ℝ) :
    (fun y : Fin 2 → α ↦ c * f (y 0) * f (y 1)) = fun y ↦ c * ∏ j : Fin 2, f (y j) :=
  funext fun y ↦ by rw [Fin.prod_univ_two, mul_assoc]

private lemma perm_finTwo_eq_id_or_swap (e : Equiv.Perm (Fin 2)) :
    e = Equiv.refl (Fin 2) ∨ e = Equiv.swap 0 1 := by
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases Fin.exists_fin_two.mp ⟨e 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨e 1, rfl⟩ with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl (Equiv.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1])
  · exact Or.inr (Equiv.ext fun i ↦ by fin_cases i <;> [simpa using h0; simpa using h1])
  · exact absurd (h0.trans h1.symm) hne

private lemma finTwo_emb_eq_of_card_inter_eq_two {n : ℕ} (e₁ e₂ : Fin 2 ↪ Fin n)
    (hcard : (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card = 2) :
    e₂ = e₁ ∨ e₂ = (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans e₁ := by
  classical
  have hc (e : Fin 2 ↪ Fin n) : (Finset.univ.image e).card = 2 := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have himg : Finset.univ.image e₂ = Finset.univ.image e₁ :=
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, hc e₂])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, hc e₁]))
  have hmem (j : Fin 2) : e₂ j ∈ Finset.univ.image e₁ :=
    himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (hmem 0)
  obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp (hmem 1)
  have hne : e₂ 0 ≠ e₂ 1 := e₂.injective.ne (by decide)
  fin_cases i0 <;> fin_cases i1
  · exact absurd (hi0.symm.trans hi1) hne
  · exact Or.inl (DFunLike.ext _ _ fun j ↦ by fin_cases j <;> [exact hi0.symm; exact hi1.symm])
  · refine Or.inr (DFunLike.ext _ _ fun j ↦ ?_)
    fin_cases j <;> [simpa using hi0.symm; simpa using hi1.symm]
  · exact absurd (hi0.symm.trans hi1) hne

/-- **Exact $L^2$ variance of a degenerate order-2 $U$-statistic**: for $n \ge 2$, a symmetric
kernel $h \in L^2(\mu^{\otimes 2})$ with `uStatMean μ h = 0` and `uStatProj1 μ h =ᵐ[μ] 0`,
$\int U_n(h)^2\,\mathrm{d}\mu^{\otimes n} =
\frac{2}{n(n - 1)} \int h^2\,\mathrm{d}\mu^{\otimes 2}$. -/
theorem integral_sq_orderedUStatistic_of_degenerate {n : ℕ} (hn : 2 ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ))
    (hmean : uStatMean μ h = 0) (hproj : uStatProj1 μ h =ᵐ[μ] 0) :
    ∫ x : Fin n → α, (orderedUStatistic h x) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) =
      2 / ((n : ℝ) * ((n : ℝ) - 1)) *
        ∫ y : Fin 2 → α, (h y) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  classical
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let P2 : Measure (Fin 2 → α) := Measure.pi fun _ : Fin 2 ↦ μ
  let N : ℕ := Fintype.card (Fin 2 ↪ Fin n)
  have hN_eq : N = n * (n - 1) := card_finTwo_emb n; have hn1 : 1 ≤ n - 1 := by omega
  have hN_ne : (N : ℝ) ≠ 0 := by rw [Nat.cast_ne_zero, hN_eq]; positivity
  have hmp (e : Fin 2 ↪ Fin n) := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e
  have hH_cov (e₁ e₂ : Fin 2 ↪ Fin n) : ∫ x : Fin n → α, h (x ∘ e₁) * h (x ∘ e₂) ∂Pn =
      cov[fun x : Fin n → α ↦ h (x ∘ e₁), fun x : Fin n → α ↦ h (x ∘ e₂); Pn] := by
    have hm (e : Fin 2 ↪ Fin n) : ∫ x : Fin n → α, h (x ∘ e) ∂Pn = 0 :=
      (integral_comp_mp (hmp e) hh2.aestronglyMeasurable).trans hmean
    rw [covariance, hm e₁, hm e₂]; simp only [sub_zero]
  have hproj_sq : ∫ a : α, (uStatProj1 μ h a) ^ 2 ∂μ = 0 :=
    (integral_congr_ae (hproj.mono fun a ha ↦ by rw [Pi.zero_apply] at ha; simp [ha])).trans
      (integral_zero α ℝ)
  have hinner (e₁ : Fin 2 ↪ Fin n) : ∑ e₂ : Fin 2 ↪ Fin n,
      ∫ x : Fin n → α, h (x ∘ e₁) * h (x ∘ e₂) ∂Pn = 2 * ∫ y : Fin 2 → α, (h y) ^ 2 ∂P2 := by
    let ov (e₂ : Fin 2 ↪ Fin n) : ℕ := (Finset.univ.image e₁ ∩ Finset.univ.image e₂).card
    have hc_img (e : Fin 2 ↪ Fin n) : (Finset.univ.image e).card = 2 := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    let f (e₂ : Fin 2 ↪ Fin n) : ℝ := ∫ x : Fin n → α, h (x ∘ e₁) * h (x ∘ e₂) ∂Pn
    have hsplit : ∑ e₂ : Fin 2 ↪ Fin n, f e₂ =
        (∑ e₂ ∈ Finset.univ.filter (ov · = 0), f e₂) +
          (∑ e₂ ∈ Finset.univ.filter (ov · = 1), f e₂) +
          (∑ e₂ ∈ Finset.univ.filter (ov · = 2), f e₂) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (ov · = 0)]
      have hsub1 : Finset.univ.filter (fun e₂ ↦ ¬ov e₂ = 0) =
          Finset.univ.filter (ov · = 1) ∪ Finset.univ.filter (ov · = 2) := by
        ext e₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have : ov e₂ ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (hc_img e₁)
        omega
      rw [hsub1, Finset.sum_union (Finset.disjoint_left.mpr fun e₂ h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2; omega), add_assoc]
    have h0 : ∑ e₂ ∈ Finset.univ.filter (ov · = 0), f e₂ = 0 := Finset.sum_eq_zero
      fun e₂ he₂ ↦ by dsimp only [f]; rw [hH_cov, covariance_comp_embedding_eq_zero_of_disjoint μ
        hh2 (Finset.mem_filter.mp he₂).2]
    have h1 : ∑ e₂ ∈ Finset.univ.filter (ov · = 1), f e₂ = 0 := Finset.sum_eq_zero
      fun e₂ he₂ ↦ by dsimp only [f]; rw [hH_cov, covariance_comp_embedding_eq_of_card_inter_eq_one
        μ hh_sym hh2 (Finset.mem_filter.mp he₂).2, hproj_sq]
    let e₁' : Fin 2 ↪ Fin n := (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans e₁
    have hne_e : e₁ ≠ e₁' := fun hEq ↦ e₁.injective.ne (by decide : (0 : Fin 2) ≠ 1)
      (by simpa [e₁'] using DFunLike.congr_fun hEq 0)
    have himg_e₁' : Finset.univ.image e₁' = Finset.univ.image e₁ := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, e₁']
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨Equiv.swap 0 1 i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨Equiv.swap 0 1 i, by simpa using hi⟩⟩
    have hfilter2 : Finset.univ.filter (ov · = 2) = {e₁, e₁'} := by
      ext e₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨finTwo_emb_eq_of_card_inter_eq_two e₁ e₂, fun hEq ↦ ?_⟩
      rcases hEq with rfl | rfl <;> simp [ov, himg_e₁', hc_img]
    have hf_base := integral_comp_mp (hmp e₁) (hh2.aestronglyMeasurable.pow 2)
    have hf_e₁ : f e₁ = ∫ y : Fin 2 → α, (h y) ^ 2 ∂P2 := by
      dsimp only [f]; simp_rw [← sq]; exact hf_base
    have hf_e₁' : f e₁' = ∫ y : Fin 2 → α, (h y) ^ 2 ∂P2 := by
      dsimp only [f]; simp_rw [show ∀ x : Fin n → α, h (x ∘ e₁') = h (x ∘ e₁) from
        fun x ↦ hh_sym (Equiv.swap 0 1) (x ∘ e₁), ← sq]; exact hf_base
    rw [hsplit, h0, h1, hfilter2, Finset.sum_pair hne_e, hf_e₁, hf_e₁', two_mul, zero_add, zero_add]
  have hsq_eq (x : Fin n → α) : (orderedUStatistic h x) ^ 2 = (N : ℝ)⁻¹ ^ 2 *
      ∑ e₁ : Fin 2 ↪ Fin n, ∑ e₂ : Fin 2 ↪ Fin n, h (x ∘ e₁) * h (x ∘ e₂) := by
    rw [orderedUStatistic_def, smul_eq_mul, mul_pow, sq (∑ e : Fin 2 ↪ Fin n, h (x ∘ e)),
      Finset.sum_mul_sum]
  have hint_prod (e₁ e₂ : Fin 2 ↪ Fin n) :
      Integrable (fun x : Fin n → α ↦ h (x ∘ e₁) * h (x ∘ e₂)) Pn :=
    (hh2.comp_measurePreserving (hmp e₁)).integrable_mul (hh2.comp_measurePreserving (hmp e₂))
  change ∫ x : Fin n → α, (orderedUStatistic h x) ^ 2 ∂Pn =
    2 / ((n : ℝ) * ((n : ℝ) - 1)) * ∫ y : Fin 2 → α, (h y) ^ 2 ∂P2
  simp_rw [hsq_eq]; rw [integral_const_mul, integral_finsetSum Finset.univ fun e₁ _ ↦
    integrable_finsetSum Finset.univ fun e₂ _ ↦ hint_prod e₁ e₂]
  simp_rw [integral_finsetSum Finset.univ fun e₂ _ ↦ hint_prod _ e₂, hinner,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (2 * ∫ y : Fin 2 → α, (h y) ^ 2 ∂P2)) =
    2 / (N : ℝ) * ∫ y : Fin 2 → α, (h y) ^ 2 ∂P2 from by field_simp [hN_ne],
    card_finTwo_emb_cast (by omega : 1 ≤ n)]

/-- **Uniform $L^2$ bound for scaled degenerate order-2 $U$-statistics**: under the degeneracy
hypotheses `uStatMean μ h = 0` and `uStatProj1 μ h =ᵐ[μ] 0`, for all $n \ge 2$,
$\int (n U_n(h))^2\,\mathrm{d}\mu^{\otimes n} \le 4 \int h^2\,\mathrm{d}\mu^{\otimes 2}$. -/
theorem integral_mul_orderedUStatistic_sq_le_of_degenerate {n : ℕ} (hn : 2 ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ))
    (hmean : uStatMean μ h = 0) (hproj : uStatProj1 μ h =ᵐ[μ] 0) :
    ∫ x : Fin n → α, ((n : ℝ) * orderedUStatistic h x) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      4 * ∫ y : Fin 2 → α, (h y) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  simp_rw [mul_pow, integral_const_mul,
    integral_sq_orderedUStatistic_of_degenerate hn μ hh_sym hh2 hmean hproj, ← mul_assoc]
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← mul_div_assoc, div_le_iff₀ (by nlinarith : 0 < (n : ℝ) * ((n : ℝ) - 1))]; nlinarith

end DegenerateVariance

/-! ### Part 2: Separable-Free Hilbert–Schmidt Spectral Expansion -/

section SpectralExpansion

private lemma hasSum_iff_hasSum_comp_injective {A B E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {e : A → B} (he : Function.Injective e) {f : B → E} {y : E}
    (hf_zero : ∀ b, b ∉ Set.range e → f b = 0) : HasSum f y ↔ HasSum (f ∘ e) y := by
  let i : Function.support (f ∘ e) → B := fun x ↦ e x.1
  have hsupp : Function.support f ⊆ Set.range i := fun b hb ↦ by
    obtain ⟨a, rfl⟩ := by_contra fun hnot ↦ hb (hf_zero b hnot); exact ⟨⟨a, hb⟩, rfl⟩
  exact hasSum_iff_hasSum_of_ne_zero_bij i (he.comp Subtype.coe_injective) hsupp (fun _ ↦ rfl)

private lemma integral_sub_finsetSum_sq_eq_norm_sq {ι Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {h : Ω → ℝ} (H : Lp ℝ 2 ν) (hH : (H : Ω → ℝ) =ᵐ[ν] h)
    (S : Finset ι) {T : ι → Lp ℝ 2 ν} {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ S, (T i : Ω → ℝ) =ᵐ[ν] g i) :
    ∫ ω, (h ω - ∑ i ∈ S, g i ω) ^ 2 ∂ν = ‖H - ∑ i ∈ S, T i‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (H - ∑ i ∈ S, T i)]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub H (∑ i ∈ S, T i), hH, Lp.coeFn_finsetSum S T,
    (ae_ball_iff S.countable_toSet).2 hg] with ω hsub hω hsum hterm
  rw [hsub, Pi.sub_apply, hω, hsum, Finset.sum_apply, Finset.sum_congr rfl hterm,
    Real.norm_eq_abs, sq_abs]

private lemma tendsto_norm_sub_finsetSum_sq_of_hasSum {ι E : Type*} [NormedAddCommGroup E]
    {F : E} {T : ι → E} (hsum : HasSum T F) :
    Tendsto (fun S : Finset ι ↦ ‖F - ∑ i ∈ S, T i‖ ^ 2) atTop (𝓝 0) := by
  rw [HasSum, SummationFilter.unconditional_filter] at hsum
  have hsub := (tendsto_const_nhds (x := F)).sub hsum; rw [sub_self] at hsub
  simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
    hsub.norm.pow 2

/-- **Separable-free Hilbert–Schmidt spectral expansion**: without any `[SeparableSpace]`
hypothesis on `α` or `Lp ℝ 2 μ`, every symmetric kernel $h \in L^2(\mu^{\otimes 2})$ admits
an $\ell^2$-summable eigenvalue sequence $(\lambda_m)_{m \in \mathbb{N}}$ and measurable
orthonormal eigenfunctions $(\varphi_m)_{m \in \mathbb{N}}$ in $L^2(\mu)$ whose finite tensor
truncations converge in $L^2(\mu^{\otimes 2})$ to $h$ with Parseval identity
$\sum_{m = 0}^\infty \lambda_m^2 = \int h^2\,\mathrm{d}\mu^{\otimes 2}$. -/
theorem exists_spectralExpansion_of_isSymmetricKernel
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ)) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → α → ℝ),
      (∀ m, lam m = 0 → φ m = 0) ∧ (∀ m, Measurable (φ m) ∧ MemLp (φ m) 2 μ) ∧
      (∀ m, lam m ≠ 0 → ∫ x, φ m x ^ 2 ∂μ = 1) ∧
      (Pairwise fun m₁ m₂ ↦ ∫ x, φ m₁ x * φ m₂ x ∂μ = 0) ∧
      Summable (fun m ↦ lam m ^ 2) ∧
      (∑' m, lam m ^ 2 = ∫ y : Fin 2 → α, h y ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ∧
      Tendsto (fun S : Finset ℕ ↦
        ∫ y : Fin 2 → α, (h y - ∑ m ∈ S, lam m * φ m (y 0) * φ m (y 1)) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ μ)) atTop (𝓝 0) := by
  classical
  let P2 : Measure (Fin 2 → α) := Measure.pi fun _ : Fin 2 ↦ μ
  let K₀ : α × α → ℝ := fun p ↦ h ![p.1, p.2]
  have hK₀ : MemLp K₀ 2 (μ.prod μ) :=
    hh2.comp_measurePreserving (measurePreserving_finTwoArrow_symm μ)
  let K : Lp ℝ 2 (μ.prod μ) := hK₀.toLp K₀; let H_Lp : Lp ℝ 2 P2 := hh2.toLp h
  have hadj : adjointKernelL2 K = K := by
    rw [adjointKernelL2_eq_iff]
    filter_upwards [(Measure.measurePreserving_swap (μ := μ)
      (ν := μ)).quasiMeasurePreserving.ae_eq_comp hK₀.coeFn_toLp, hK₀.coeFn_toLp] with q hq_swap hq
    change starRingEnd ℝ (K q.swap) = K q; rw [starRingEnd_apply, star_trivial]
    change (hK₀.toLp K₀ ∘ Prod.swap) q = hK₀.toLp K₀ q; rw [hq_swap, hq]
    have hs := hh_sym (Equiv.swap 0 1) ![q.1, q.2]
    rwa [show ![q.1, q.2] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![q.2, q.1] by
      ext i; fin_cases i <;> rfl] at hs
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K
  obtain ⟨s, b, nu, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_hilbertSchmidtIntegralCLM K)
    (isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq hadj).isSymmetric
  have hT_bi (i : s) : T (b i) = nu i • b i := by
    change (T : Module.End ℝ (Lp ℝ 2 μ)) (b i) = nu i • b i
    rw [hb_coe]; exact (hev i).apply_eq_smul
  let B : HilbertBasis (Fin 2 → s) ℝ (Lp ℝ 2 P2) := TauCeti.piHilbertBasis fun _ : Fin 2 ↦ b
  have hrepr (k : Fin 2 → s) : B.repr H_Lp k = if k 0 = k 1 then nu (k 0) else 0 := by
    rw [HilbertBasis.repr_apply_apply, L2.inner_def]
    have hBk_ae : (B k : (Fin 2 → α) → ℝ) =ᵐ[P2] fun y ↦ b (k 0) (y 0) * b (k 1) (y 1) :=
      (TauCeti.coeFn_piHilbertBasis (fun _ : Fin 2 ↦ b) k).mono fun y hy ↦ by
        rw [hy]; exact Fin.prod_univ_two _
    have hint : ∫ y : Fin 2 → α, ⟪(B k : (Fin 2 → α) → ℝ) y, (H_Lp : (Fin 2 → α) → ℝ) y⟫_ℝ ∂P2 =
        ∫ p : α × α, starRingEnd ℝ (b (k 0) p.1) * K p * b (k 1) p.2 ∂(μ.prod μ) := by
      have h1 : ∫ y : Fin 2 → α, ⟪(B k : (Fin 2 → α) → ℝ) y, (H_Lp : (Fin 2 → α) → ℝ) y⟫_ℝ ∂P2 =
          ∫ y : Fin 2 → α, (b (k 0) (y 0) * b (k 1) (y 1)) * h ![y 0, y 1] ∂P2 := by
        refine integral_congr_ae ?_
        filter_upwards [hBk_ae, hh2.coeFn_toLp] with y hyB hyH
        rw [hyB, hyH, RCLike.inner_apply, conj_trivial, mul_comm,
          show h y = h ![y 0, y 1] from congrArg h (funext fun i ↦ by fin_cases i <;> rfl)]
      rw [h1, show P2 = Measure.pi fun _ : Fin 2 ↦ μ from rfl,
        integral_finTwo_eq_prod μ fun p : α × α ↦ (b (k 0) p.1 * b (k 1) p.2) * h ![p.1, p.2]]
      exact integral_congr_ae (hK₀.coeFn_toLp.mono fun p hp ↦ by
        change b (k 0) p.1 * b (k 1) p.2 * K₀ p =
          starRingEnd ℝ (b (k 0) p.1) * K p * b (k 1) p.2
        rw [starRingEnd_apply, star_trivial, hp]; ring)
    rw [hint, ← inner_hilbertSchmidtIntegralCLM_right K (b (k 1)) (b (k 0))]
    change ⟪b (k 0), T (b (k 1))⟫_ℝ = _
    rw [hT_bi (k 1), inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) (k 0) (k 1)]
    split_ifs with h01 <;> [rw [h01, mul_one]; rw [mul_zero]]
  let diag : s → Fin 2 → s := fun i _ ↦ i
  have hdiag_inj : Function.Injective diag := fun _ _ hEq ↦ congrFun hEq 0
  have hH_diag : HasSum (fun i : s ↦ nu i • B (diag i)) H_Lp := by
    have hzero : ∀ k : Fin 2 → s, k ∉ Set.range diag → B.repr H_Lp k • B k = 0 := fun k hk ↦ by
      simp [hrepr k, show k 0 ≠ k 1 from fun h01 ↦
        hk ⟨k 0, funext fun j ↦ by fin_cases j <;> simp [diag, h01]⟩]
    rw [show (fun i : s ↦ nu i • B (diag i)) = fun i : s ↦ B.repr H_Lp (diag i) • B (diag i) from
      funext fun i ↦ by simp [hrepr (diag i), diag]]
    exact (hasSum_iff_hasSum_comp_injective hdiag_inj hzero).mp (B.hasSum_repr H_Lp)
  have horth_diag : Pairwise fun i₁ i₂ : s ↦ ⟪nu i₁ • B (diag i₁), nu i₂ • B (diag i₂)⟫_ℝ = 0 :=
    fun i₁ i₂ hij ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, conj_trivial,
        (orthonormal_iff_ite.mp B.orthonormal) (diag i₁) (diag i₂),
        ite_eq_right_iff.mpr fun hEq ↦ absurd hEq (hdiag_inj.ne hij), mul_zero, mul_zero]
  have hsum_nu_sq : HasSum (fun i : s ↦ nu i ^ 2) (‖H_Lp‖ ^ 2) :=
    (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth_diag hH_diag).congr_fun fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, B.orthonormal.1 (diag i), mul_one, sq_abs]
  let f_nn : s → ℝ≥0 := fun i ↦ ⟨nu i ^ 2, sq_nonneg (nu i)⟩; let S_supp := f_nn.support
  have hS_supp_iff (i : s) : i ∈ S_supp ↔ nu i ≠ 0 := by
    change f_nn i ≠ 0 ↔ nu i ≠ 0; rw [← NNReal.coe_ne_zero]; exact pow_ne_zero_iff two_ne_zero
  obtain ⟨e, he⟩ := @Countable.exists_injective_nat S_supp
    (NNReal.summable_coe.mp hsum_nu_sq.summable).countable_support_nnreal
  let invE (m : ℕ) : Option S_supp :=
    if hm : ∃ x : S_supp, e x = m then some (Classical.choose hm) else none
  have hinvE_e (x : S_supp) : invE (e x) = some x := by
    dsimp only [invE]; split_ifs with hm
    exacts [congrArg some (he (Classical.choose_spec hm)), False.elim (hm ⟨x, rfl⟩)]
  have hinvE_none {m : ℕ} (hm : m ∉ Set.range e) : invE m = none := by
    dsimp only [invE]; split_ifs with h
    exacts [False.elim (hm ⟨h.choose, h.choose_spec⟩), rfl]
  let lam : ℕ → ℝ := fun m ↦ match invE m with | some x => nu x.1 | none => 0
  let φ : ℕ → α → ℝ := fun m ↦ match invE m with
    | some x => (Lp.aestronglyMeasurable (b x.1)).aemeasurable.mk (b x.1) | none => 0
  have hlam_e (x : S_supp) : lam (e x) = nu x.1 := by dsimp only [lam]; rw [hinvE_e x]
  have hlam_ne_iff (m : ℕ) : lam m ≠ 0 ↔ ∃ x : S_supp, e x = m := by
    refine ⟨fun hne ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ hlam_e x ▸ (hS_supp_iff x.1).mp x.2⟩
    cases hx : invE m with
    | none => exfalso; apply hne; dsimp only [lam]; rw [hx]
    | some x =>
      dsimp only [invE] at hx; split_ifs at hx with hm; cases hx; exact ⟨_, hm.choose_spec⟩
  have h1 : ∀ m, lam m = 0 → φ m = 0 := fun m hm0 ↦ by
    dsimp only [φ]; rw [hinvE_none fun ⟨x, hx⟩ ↦ (hlam_ne_iff m).mpr ⟨x, hx⟩ hm0]
  have h2 : ∀ m, Measurable (φ m) ∧ MemLp (φ m) 2 μ := fun m ↦ by
    cases hx : invE m with
    | none => dsimp only [φ]; rw [hx]; exact ⟨measurable_zero, MemLp.zero⟩
    | some x =>
      dsimp only [φ]; rw [hx]; have hae := (Lp.aestronglyMeasurable (b x.1)).aemeasurable
      exact ⟨hae.measurable_mk, (Lp.memLp (b x.1)).ae_eq hae.ae_eq_mk⟩
  have hφ_ae (x : S_supp) : φ (e x) =ᵐ[μ] b x.1 := by
    dsimp only [φ]; rw [hinvE_e x]
    exact (Lp.aestronglyMeasurable (b x.1)).aemeasurable.ae_eq_mk.symm
  have h3 : ∀ m, lam m ≠ 0 → ∫ x, φ m x ^ 2 ∂μ = 1 := fun m hm0 ↦ by
    obtain ⟨x, rfl⟩ := (hlam_ne_iff m).mp hm0
    have hcongr : (fun a : α ↦ φ (e x) a ^ 2) =ᵐ[μ] fun a : α ↦ ‖b x.1 a‖ ^ 2 :=
      (hφ_ae x).mono fun a ha ↦ by dsimp only; rw [ha, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hcongr, Lp.integral_norm_sq_eq_norm_sq, b.orthonormal.1 x.1, one_pow]
  have h4 : Pairwise fun m₁ m₂ ↦ ∫ x, φ m₁ x * φ m₂ x ∂μ = 0 := fun m₁ m₂ hm12 ↦ by
    by_cases h10 : lam m₁ = 0; · simp [h1 m₁ h10]
    by_cases h20 : lam m₂ = 0; · simp [h1 m₂ h20]
    obtain ⟨x₁, rfl⟩ := (hlam_ne_iff m₁).mp h10; obtain ⟨x₂, rfl⟩ := (hlam_ne_iff m₂).mp h20
    have hcongr : (fun a : α ↦ φ (e x₁) a * φ (e x₂) a) =ᵐ[μ]
        fun a : α ↦ ⟪(b x₁.1 : α → ℝ) a, (b x₂.1 : α → ℝ) a⟫_ℝ :=
      ((hφ_ae x₁).and (hφ_ae x₂)).mono fun a ⟨ha1, ha2⟩ ↦ by
        dsimp only; rw [ha1, ha2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hcongr, ← L2.inner_def, (orthonormal_iff_ite.mp b.orthonormal) x₁.1 x₂.1,
      ite_eq_right_iff.mpr fun hEq ↦ absurd (congrArg e (Subtype.ext hEq)) hm12]
  have hH_norm_sq : ‖H_Lp‖ ^ 2 = ∫ y : Fin 2 → α, h y ^ 2 ∂P2 := by
    rw [MemLp.norm_toLp_sq]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hnotS (i : s) (hi : i ∉ Set.range (Subtype.val : S_supp → s)) : nu i = 0 := by
    rw [Subtype.range_coe] at hi; by_contra hne; exact hi ((hS_supp_iff i).mpr hne)
  have hsum_lam : HasSum (fun m : ℕ ↦ lam m ^ 2) (‖H_Lp‖ ^ 2) :=
    (hasSum_iff_hasSum_comp_injective he fun m hm ↦ by simp [lam, hinvE_none hm]).mpr <|
      ((hasSum_iff_hasSum_comp_injective Subtype.coe_injective fun i hi ↦ by
        simp [hnotS i hi]).mp hsum_nu_sq).congr_fun fun x ↦ by simp [hlam_e x]
  let T_term : ℕ → Lp ℝ 2 P2 := fun m ↦ match invE m with
    | some x => nu x.1 • B (diag x.1) | none => 0
  have hT_term_e (x : S_supp) : T_term (e x) = nu x.1 • B (diag x.1) := by
    dsimp only [T_term]; rw [hinvE_e x]
  have hT_term_ae (m : ℕ) : (T_term m : (Fin 2 → α) → ℝ) =ᵐ[P2]
      fun y : Fin 2 → α ↦ lam m * φ m (y 0) * φ m (y 1) := by
    by_cases hm : m ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hm; rw [hT_term_e x, hlam_e x]
      filter_upwards [Lp.coeFn_smul (nu x.1) (B (diag x.1)),
        TauCeti.coeFn_piHilbertBasis (fun _ : Fin 2 ↦ b) (diag x.1),
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae_eq_comp
          (hφ_ae x),
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae_eq_comp
          (hφ_ae x)] with y hsmul hB hy0 hy1
      rw [hsmul, Pi.smul_apply, hB, Fin.prod_univ_two, smul_eq_mul, mul_assoc]
      dsimp only [Function.comp_apply, Function.eval, diag] at hy0 hy1 ⊢; rw [← hy0, ← hy1]
    · simp only [T_term, lam, hinvE_none hm, zero_mul]; exact Lp.coeFn_zero ℝ 2 P2
  have hsum_T : HasSum T_term H_Lp :=
    (hasSum_iff_hasSum_comp_injective he fun m hm ↦ by simp [T_term, hinvE_none hm]).mpr <|
      ((hasSum_iff_hasSum_comp_injective Subtype.coe_injective fun i hi ↦ by
        simp [hnotS i hi]).mp hH_diag).congr_fun fun x ↦ by simp [hT_term_e x]
  have h7 : Tendsto (fun S : Finset ℕ ↦
      ∫ y : Fin 2 → α, (h y - ∑ m ∈ S, lam m * φ m (y 0) * φ m (y 1)) ^ 2 ∂P2) atTop (𝓝 0) :=
    (tendsto_norm_sub_finsetSum_sq_of_hasSum hsum_T).congr fun S ↦
      (integral_sub_finsetSum_sq_eq_norm_sq H_Lp hh2.coeFn_toLp S fun m _ ↦ hT_term_ae m).symm
  exact ⟨lam, φ, h1, h2, h3, h4, hsum_lam.summable, hsum_lam.tsum_eq.trans hH_norm_sq, h7⟩

end SpectralExpansion

/-! ### Part 3: Degenerate $U$-Statistic Weak Limit Theorems -/

section DegenerateCLT

private lemma uStatProj1_sub_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {h g : (Fin 2 → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ))
    (hg2 : MemLp g 2 (Measure.pi fun _ : Fin 2 ↦ μ)) :
    uStatProj1 μ (fun y ↦ h y - g y) =ᵐ[μ] fun x ↦ uStatProj1 μ h x - uStatProj1 μ g x := by
  have hprod {f : (Fin 2 → α) → ℝ} (hf2 : MemLp f 2 (Measure.pi fun _ : Fin 2 ↦ μ)) :
      Integrable (fun p : α × (Fin 1 → α) ↦ f (Fin.cons p.1 p.2))
        (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0).symm.integrable_comp_of_integrable
      (hf2.integrable one_le_two)).congr (ae_of_all _ fun p ↦ congrArg f
        (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2))
  have hmean_sub : uStatMean μ (fun y ↦ h y - g y) = uStatMean μ h - uStatMean μ g := by
    simp only [uStatMean_def]
    exact integral_sub (hh2.integrable one_le_two) (hg2.integrable one_le_two)
  filter_upwards [(hprod hh2).prod_right_ae, (hprod hg2).prod_right_ae] with x hxh hxg
  simp only [uStatProj1_eq_integral_finCons, hmean_sub, integral_sub hxh hxg]; ring

private lemma tendstoInDistribution_congr_eventually {ι Ω' E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z P P') (hY : ∀ i, AEMeasurable (Y i) (P i))
    (heq : ∀ᶠ i in l, X i = Y i) : TendstoInDistribution Y l Z P P' :=
  ⟨hY, hX.aemeasurable_limit,
    hX.tendsto.congr' (heq.mono fun _ hi ↦ ProbabilityMeasure.toMeasure_injective (by rw [hi]))⟩

private lemma measurePreserving_takeFin_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
    (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs), show (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) from by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        Finset.mem_range]
      exact ⟨fun h k hk ↦ by simpa [dite_eq_left hk] using h ⟨k, hk⟩,
        fun h i ↦ by simpa [dite_eq_left i.isLt] using h i.val i.isLt⟩,
    Measure.infinitePi_pi _ fun k hk ↦ by
      rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  exact (Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by simp).symm

private lemma tendstoInDistribution_pi_sum_multivariateGaussian_id
    {α κ : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    [Fintype κ] [DecidableEq κ] {V : α → EuclideanSpace ℝ κ}
    (hV_meas : Measurable V) (hV : MemLp V 2 μ) (hmean : ∫ a, V a ∂μ = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
  let Pinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmk (k : ℕ) := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k
  have hmap_k (k : ℕ) : Pinf.map (fun ω : ℕ → α ↦ V (ω k)) = μ.map V := by
    change Pinf.map (V ∘ Function.eval k) = μ.map V
    rw [← AEMeasurable.map_map_of_aemeasurable ((hmk k).map_eq.symm ▸ hV.aemeasurable)
      (hmk k).measurable.aemeasurable, (hmk k).map_eq]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → α) ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k))
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (fun _ ↦ Pinf)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
    have hm0' : ∫ ω : ℕ → α, V (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = 0 :=
      (integral_comp_mp (hmk 0) hV.aestronglyMeasurable).trans hmean
    simpa only [Function.comp_apply, Function.eval, hm0', smul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
        (P' := multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) (Z := id)
        (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ V) fun _ ↦ hV_meas)
        (fun k ↦ ⟨hV.aemeasurable.comp_quasiMeasurePreserving (hmk k).quasiMeasurePreserving,
          hV.aemeasurable.comp_quasiMeasurePreserving (hmk 0).quasiMeasurePreserving,
          (hmap_k k).trans (hmap_k 0).symm⟩)
        (hV.comp_measurePreserving (hmk 0)) (hmap_k 0 ▸ HasLaw.id)
  have hae (n : ℕ) : AEMeasurable (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))
      (Measure.pi fun _ : Fin n ↦ μ) := (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      hV.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving)
  refine ⟨hae, hclt_inf.aemeasurable_limit, hclt_inf.tendsto.congr fun n ↦ ?_⟩
  refine (ProbabilityMeasure.toMeasure_injective ?_).symm
  have hmp := measurePreserving_takeFin_infinitePi μ n
  rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, ← hmp.map_eq,
    AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hae n) hmp.measurable.aemeasurable]
  congr 1; funext ω; exact congrArg _ (Fin.sum_univ_eq_sum_range (fun k ↦ V (ω k)) n)

private def finTwoEmbEquivNe (n : ℕ) : {p : Fin n × Fin n // p.1 ≠ p.2} ≃ (Fin 2 ↪ Fin n) where
  toFun p := ⟨![p.1.1, p.1.2], fun i j hij ↦ by
    have hp := p.2; fin_cases i <;> fin_cases j <;> simp_all⟩
  invFun e := ⟨(e 0, e 1), e.injective.ne (by decide)⟩
  left_inv _ := rfl; right_inv e := DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl

private lemma sum_finTwo_emb_mul {n : ℕ} (a : Fin n → ℝ) :
    ∑ e : Fin 2 ↪ Fin n, a (e 0) * a (e 1) = (∑ j : Fin n, a j) ^ 2 - ∑ j : Fin n, (a j) ^ 2 := by
  classical
  let S_off : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let E : S_off ≃ (Fin 2 ↪ Fin n) :=
    (Equiv.subtypeEquivRight fun p ↦ by simp [S_off]).trans (finTwoEmbEquivNe n)
  rw [← Equiv.sum_comp E (fun e ↦ a (e 0) * a (e 1)),
    show (∑ p : S_off, a (E p 0) * a (E p 1)) = ∑ p : S_off, a p.1.1 * a p.1.2 from rfl,
    Finset.sum_coe_sort S_off (fun p ↦ a p.1 * a p.2), Finset.sum_filter]
  have hfull : (∑ p : Fin n × Fin n, a p.1 * a p.2) = (∑ p : Fin n × Fin n, if p.1 ≠ p.2 then
      a p.1 * a p.2 else 0) + ∑ p : Fin n × Fin n, if p.1 = p.2 then a p.1 * a p.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.1 = p.2 <;> simp [hp]
  have hprod : (∑ p : Fin n × Fin n, a p.1 * a p.2) = (∑ j : Fin n, a j) ^ 2 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, ← sq]
  have hdiag : (∑ p : Fin n × Fin n, if p.1 = p.2 then a p.1 * a p.2 else 0) =
      ∑ j : Fin n, a j ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  linarith

private lemma finset_sum_filter_ne_zero {ι : Type*} (S : Finset ι) (lam g : ι → ℝ) :
    ∑ i ∈ S, lam i * g i = ∑ i ∈ S.filter (fun i ↦ lam i ≠ 0), lam i * g i := by
  classical
  exact (Finset.sum_subset (Finset.filter_subset _ S) fun i hi hnot ↦ by
    simp only [Finset.mem_filter, not_and, not_not] at hnot; simp [hnot hi]).symm

private lemma isSymmetricKernel_finsetSum {ι α : Type*} (S : Finset ι) (lam : ι → ℝ)
    (φ : ι → α → ℝ) :
    IsSymmetricKernel (fun y : Fin 2 → α ↦ ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)) := fun e y ↦
  Finset.sum_congr rfl fun i _ ↦ by
    rcases perm_finTwo_eq_id_or_swap e with rfl | rfl <;> simp [Function.comp_apply, mul_right_comm]

private lemma memLp_finsetSum_tensor {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset ι) (lam : ι → ℝ) (φ : ι → α → ℝ)
    (hφ_mem : ∀ i, MemLp (φ i) 2 μ) :
    MemLp (fun y : Fin 2 → α ↦ ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)) 2
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
  memLp_finsetSum S fun i _ ↦ by
    rw [prod_finTwo_term]; exact (TauCeti.memLp_pi_prod (fun _ : Fin 2 ↦ hφ_mem i)).const_mul _

private lemma truncKernel_mean_and_proj1 {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (S : Finset ι) (lam : ι → ℝ) (φ : ι → α → ℝ)
    (hφ_mem : ∀ i, MemLp (φ i) 2 μ) (hφ_mean : ∀ i, lam i ≠ 0 → ∫ x, φ i x ∂μ = 0) :
    let hS : (Fin 2 → α) → ℝ := fun y ↦ ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)
    uStatMean μ hS = 0 ∧ ∀ x : α, uStatProj1 μ hS x = 0 := by
  classical
  intro hS; let S' := S.filter fun i ↦ lam i ≠ 0
  have hhS_eq (y : Fin 2 → α) : hS y = ∑ i ∈ S', lam i * φ i (y 0) * φ i (y 1) := by
    simp only [hS, mul_assoc]; exact finset_sum_filter_ne_zero S lam _
  have hmean : uStatMean μ hS = 0 := by
    rw [uStatMean_def]; simp_rw [hhS_eq]
    rw [integral_finsetSum S' fun i _ ↦ by
      rw [prod_finTwo_term]; exact (Integrable.fintype_prod_dep (μ := fun _ : Fin 2 ↦ μ)
        fun _ ↦ (hφ_mem i).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i hi ↦ ?_; simp_rw [prod_finTwo_term]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun (_ : Fin 2) ↦ φ i),
      Fin.prod_univ_two, hφ_mean i (Finset.mem_filter.mp hi).2, mul_zero, mul_zero]
  refine ⟨hmean, fun x ↦ ?_⟩
  rw [uStatProj1_eq_integral_finCons, hmean, sub_zero]
  simp_rw [hhS_eq, Fin.cons_zero, Fin.cons_one]
  rw [integral_finsetSum S' fun i _ ↦
    (integrable_eval μ ((hφ_mem i).integrable one_le_two) (0 : Fin 1)).const_mul (lam i * φ i x)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [show (fun u : Fin 1 → α ↦ lam i * φ i x * φ i (u 0)) =
      fun u ↦ (lam i * φ i x) * φ i (u 0) from rfl, integral_const_mul,
    integral_comp_eval (μ := fun _ : Fin 1 ↦ μ) (f := φ i) (hφ_mem i).aestronglyMeasurable,
    hφ_mean i (Finset.mem_filter.mp hi).2, mul_zero]

private lemma degenerate_mean_and_proj1_of_spectralExpansion
    {ι α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ))
    (lam : ι → ℝ) (φ : ι → α → ℝ) (hφ_mem : ∀ i, MemLp (φ i) 2 μ)
    (hφ_mean : ∀ i, lam i ≠ 0 → ∫ x, φ i x ∂μ = 0)
    (hL2 : Tendsto (fun S : Finset ι ↦ ∫ y : Fin 2 → α,
      (h y - ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μ)) atTop (𝓝 0)) :
    uStatMean μ h = 0 ∧ uStatProj1 μ h =ᵐ[μ] 0 := by
  let P2 : Measure (Fin 2 → α) := Measure.pi fun _ : Fin 2 ↦ μ
  let hS (S : Finset ι) (y : Fin 2 → α) : ℝ := ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)
  have hS_mem (S : Finset ι) : MemLp (hS S) 2 P2 := memLp_finsetSum_tensor μ S lam φ hφ_mem
  have hS_deg (S : Finset ι) := truncKernel_mean_and_proj1 μ S lam φ hφ_mem hφ_mean
  have hmean_sq_le (S : Finset ι) :
      uStatMean μ h ^ 2 ≤ ∫ y : Fin 2 → α, (h y - hS S y) ^ 2 ∂P2 := by
    have hdiff_mem : MemLp (fun y ↦ h y - hS S y) 2 P2 := hh2.sub (hS_mem S)
    have hmean_eq : uStatMean μ h = ∫ y, (h y - hS S y) ∂P2 := by
      rw [uStatMean_def (h := h), integral_sub (hh2.integrable one_le_two)
        ((hS_mem S).integrable one_le_two), ← uStatMean_def (h := hS S), (hS_deg S).1, sub_zero]
    have hv := variance_nonneg (fun y ↦ h y - hS S y) P2
    rw [variance_eq_sub hdiff_mem, ← hmean_eq] at hv; simpa only [Pi.pow_apply, sub_nonneg] using hv
  refine ⟨sq_eq_zero_iff.mp (le_antisymm (ge_of_tendsto hL2 (Eventually.of_forall hmean_sq_le))
    (sq_nonneg _)), ?_⟩
  have hproj_sq_le (S : Finset ι) :
      ∫ x, (uStatProj1 μ h x) ^ 2 ∂μ ≤ ∫ y : Fin 2 → α, (h y - hS S y) ^ 2 ∂P2 := by
    have hdiff_mem : MemLp (fun y ↦ h y - hS S y) 2 P2 := hh2.sub (hS_mem S)
    have hcongr : (fun x ↦ (uStatProj1 μ h x) ^ 2) =ᵐ[μ]
        fun x ↦ (uStatProj1 μ (fun y ↦ h y - hS S y) x) ^ 2 :=
      (uStatProj1_sub_ae μ hh2 (hS_mem S)).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, (hS_deg S).2 x, sub_zero]
    rw [integral_congr_ae hcongr, ← variance_uStatProj1_eq_integral_sq μ hdiff_mem]
    exact (variance_uStatProj1_le μ hdiff_mem).trans
      (variance_le_expectation_sq hdiff_mem.aestronglyMeasurable)
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (memLp_two_uStatProj1 μ hh2).integrable_sq).mp
      (le_antisymm (ge_of_tendsto hL2 (Eventually.of_forall hproj_sq_le))
        (integral_nonneg fun _ ↦ sq_nonneg _))).mono fun _ ↦ sq_eq_zero_iff.mp

private lemma tendstoInDistribution_truncKernel {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset ι) (lam : ι → ℝ) (φ : ι → α → ℝ)
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_mem : ∀ i, MemLp (φ i) 2 μ)
    (hφ_mean : ∀ i, lam i ≠ 0 → ∫ x, φ i x ∂μ = 0)
    (hφ_norm : ∀ i, lam i ≠ 0 → ∫ x, φ i x ^ 2 ∂μ = 1)
    (hφ_orth : Pairwise fun i₁ i₂ ↦ ∫ x, φ i₁ x * φ i₂ x ∂μ = 0) :
    let hS : (Fin 2 → α) → ℝ := fun y ↦ ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)
    TendstoInDistribution (fun (n : ℕ) (z : Fin n → α) ↦ (n : ℝ) * orderedUStatistic hS z)
      atTop (fun ω : ι → ℝ ↦ ∑ i ∈ S, lam i * ((ω i) ^ 2 - 1))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  classical
  intro hS
  let Pinf : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let S' : Finset ι := S.filter fun i ↦ lam i ≠ 0
  have hhS_eq (y : Fin 2 → α) : hS y = ∑ i ∈ S', lam i * φ i (y 0) * φ i (y 1) := by
    simp only [hS, mul_assoc]; exact finset_sum_filter_ne_zero S lam _
  have hWS_eq (ω : ι → ℝ) :
      (∑ i ∈ S, lam i * ((ω i) ^ 2 - 1)) = ∑ i ∈ S', lam i * ((ω i) ^ 2 - 1) :=
    finset_sum_filter_ne_zero S lam _
  have hhS_meas : Measurable hS := Finset.measurable_sum S fun i _ ↦
    ((measurable_const.mul ((hφ_meas i).comp (measurable_pi_apply 0))).mul
      ((hφ_meas i).comp (measurable_pi_apply 1)))
  have hU_meas (n : ℕ) : Measurable (fun z : Fin n → α ↦ (n : ℝ) * orderedUStatistic hS z) := by
    simp only [orderedUStatistic_def, smul_eq_mul]
    exact measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun e _ ↦
      hhS_meas.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j))))
  let κ := {i : ι // i ∈ S'}
  let V : α → EuclideanSpace ℝ κ := fun a ↦ WithLp.toLp 2 fun i : κ ↦ φ i.1 a
  have hV_meas : Measurable V :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hφ_meas i.1)
  have hV_mem : MemLp V 2 μ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.toContinuousLinearMap.comp_memLp'
      (memLp_pi_iff.mpr fun i ↦ hφ_mem i.1)
  have hV_mean : ∫ a, V a ∂μ = 0 := by
    ext i; rw [eval_integral_piLp (fun j ↦ (hφ_mem j.1).integrable one_le_two) i, PiLp.zero_apply]
    exact hφ_mean i.1 (Finset.mem_filter.mp i.2).2
  have hV_cov : TauCeti.covMatrix (μ.map V) = (1 : Matrix κ κ ℝ) := by
    refine Matrix.ext fun i₁ i₂ ↦ ?_
    rw [covMatrix_map_apply hV_mem i₁ i₂, covariance]
    have hm (i : κ) : ∫ a, (V a).ofLp i ∂μ = 0 := hφ_mean i.1 (Finset.mem_filter.mp i.2).2
    simp_rw [hm i₁, hm i₂, sub_zero]; by_cases h12 : i₁ = i₂
    · subst h12; simp_rw [V, ← sq, hφ_norm i₁.1 (Finset.mem_filter.mp i₁.2).2, Matrix.one_apply_eq]
    · simp only [V]; rw [hφ_orth (fun hEq ↦ h12 (Subtype.ext hEq)), Matrix.one_apply_ne h12]
  have hclt_V := tendstoInDistribution_pi_sum_multivariateGaussian_id μ hV_meas hV_mem hV_mean
  rw [hV_cov] at hclt_V
  let Q : EuclideanSpace ℝ κ → ℝ := fun u ↦ ∑ i : κ, lam i.1 * ((u i) ^ 2 - 1)
  have hQ_cont : Continuous Q := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) i).pow 2).sub continuous_const)
  have hQ_clt := hclt_V.continuous_comp hQ_cont
  let Z : (ι → ℝ) → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 fun i : κ ↦ ω i.1
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).symm.continuous.measurable
  have hZ_meas : Measurable Z :=
    hmeas_toLp.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hlim_law : (multivariateGaussian (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ)) =
      Pinf.map Z := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]; simp_rw [PiLp.zero_apply]
    rw [← Measure.infinitePi_map_restrict (μ := fun _ : ι ↦ gaussianReal (0 : ℝ) 1) (I := S'),
      Measure.map_map hmeas_toLp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)]; rfl
  have hQ_Z : TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → α) ↦ Q ((√(n : ℝ))⁻¹ • ∑ j : Fin n, V (z j)))
      atTop (fun ω : ι → ℝ ↦ Q (Z ω)) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) Pinf := by
    refine ⟨hQ_clt.forall_aemeasurable, (hQ_cont.measurable.comp hZ_meas).aemeasurable, ?_⟩
    have hpm_eq : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ)).map Q,
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨Pinf.map (fun ω ↦ Q (Z ω)), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by
        rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, hlim_law,
          Measure.map_map hQ_cont.measurable hZ_meas]; rfl)
    exact hpm_eq ▸ hQ_clt.tendsto
  let X_n (n : ℕ) (z : Fin n → α) : ℝ :=
    ∑ i ∈ S', lam i * (((√(n : ℝ))⁻¹ * ∑ j : Fin n, φ i (z j)) ^ 2 - 1)
  let A_n (n : ℕ) (z : Fin n → α) : ℝ :=
    ∑ i ∈ S', lam i * ((n : ℝ)⁻¹ * ∑ j : Fin n, (φ i (z j)) ^ 2 - 1)
  have hX_eq : X_n = fun (n : ℕ) (z : Fin n → α) ↦ Q ((√(n : ℝ))⁻¹ • ∑ j : Fin n, V (z j)) :=
    funext fun n ↦ funext fun z ↦ by
      dsimp only [Q, X_n]; rw [← Finset.sum_coe_sort S']
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [V, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hQZ_eq : (fun ω : ι → ℝ ↦ ∑ i ∈ S, lam i * ((ω i) ^ 2 - 1)) = fun ω ↦ Q (Z ω) :=
    funext fun ω ↦ by rw [hWS_eq ω]; dsimp only [Q, Z]; rw [← Finset.sum_coe_sort S']
  have hX_clt : TendstoInDistribution X_n atTop
      (fun ω : ι → ℝ ↦ ∑ i ∈ S, lam i * ((ω i) ^ 2 - 1))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) Pinf := by rw [hX_eq, hQZ_eq]; exact hQ_Z
  have hX_meas (n : ℕ) : Measurable (X_n n) := Finset.measurable_sum S' fun i _ ↦
    measurable_const.mul (((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (hφ_meas i).comp (measurable_pi_apply j))).pow_const 2).sub_const 1)
  have hA_meas (n : ℕ) : Measurable (A_n n) := Finset.measurable_sum S' fun i _ ↦
    measurable_const.mul (((measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      ((hφ_meas i).comp (measurable_pi_apply j)).pow_const 2)).sub_const 1))
  have hA_prob (ε : ℝ) (hε : 0 < ε) : Tendsto
      (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real {z | ε ≤ |A_n n z|}) atTop (𝓝 0) := by
    by_cases hS' : S' = ∅
    · simp only [A_n, hS', Finset.sum_empty, abs_zero, hε.not_ge, Set.ofPred_false,
        measureReal_empty, tendsto_const_nhds]
    · have hS'_ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'
      let M : ℝ := S'.sup' hS'_ne (fun i ↦ |lam i| + 1)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
        (Finset.le_sup' (fun i ↦ |lam i| + 1) hS'_ne.choose_spec)
      let δ : ℝ := ε / ((S'.card : ℝ) * M); have hδ_pos : 0 < δ := by positivity
      have hcoord (i : ι) (hi : i ∈ S') : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → α | δ ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, φ i (z j) ^ 2 - 1|}) atTop (𝓝 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        have hwlln := tendsto_measureReal_abs_avg_sub_ge_pi μ (hφ_mem i).integrable_sq hδ_pos
        rwa [hφ_norm i (Finset.mem_filter.mp hi).2] at hwlln
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono ?_
          (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _))
        (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum S' hcoord)
      intro z hz; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      by_contra hnot; push Not at hnot
      exact not_le_of_gt (lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) <|
        (Finset.sum_lt_sum_of_nonempty hS'_ne fun i hi ↦ (mul_le_mul_of_nonneg_right
          (lt_of_lt_of_le (by linarith) (Finset.le_sup' (fun k ↦ |lam k| + 1) hi)).le
            (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left (hnot i hi) hM_pos)).trans_eq <| by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp [δ]; rw [← mul_assoc, mul_div_cancel₀]
          have := Finset.card_pos.mpr hS'_ne; positivity) hz
  have hXA_clt : TendstoInDistribution (fun n z ↦ X_n n z - A_n n z) atTop
      (fun ω : ι → ℝ ↦ ∑ i ∈ S, lam i * ((ω i) ^ 2 - 1))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) Pinf :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
      (fun n ↦ ((hX_meas n).sub (hA_meas n)).aemeasurable) fun ε hε ↦ by
        simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hA_prob ε hε
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) / ((n : ℝ) - 1)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (inv_one (G := ℝ) ▸ h1.inv₀ one_ne_zero).congr'
      ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 := cast_sub_one_ne_zero hn; dsimp [c]; field_simp [hn0, hn1]
  have hscaled_clt : TendstoInDistribution (fun n z ↦ (X_n n z - A_n n z) * c n) atTop
      (fun ω : ι → ℝ ↦ ∑ i ∈ S, lam i * ((ω i) ^ 2 - 1))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) Pinf := by
    simpa only [mul_one] using hXA_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (continuous_fst.mul continuous_snd)
      (W := fun n (_ : Fin n → α) ↦ c n) (c := (1 : ℝ)) (fun _ ↦ aemeasurable_const)
      fun ε hε ↦ tendsto_const_nhds.congr' <|
        (hc_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono fun n hn ↦ by
          dsimp only
          rw [show {x : Fin n → α | ε ≤ dist (c n) 1} = ∅ from
            Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hn, measureReal_empty]
  refine tendstoInDistribution_congr_eventually hscaled_clt (fun n ↦ (hU_meas n).aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn; funext z
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hn1 := cast_sub_one_ne_zero hn
  rw [orderedUStatistic_def, smul_eq_mul, card_finTwo_emb_cast (by omega : 1 ≤ n)]
  simp_rw [hhS_eq, Function.comp_apply]; rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
  dsimp only [X_n, A_n, c]; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ((√(n : ℝ))⁻¹ * ∑ j : Fin n, φ i (z j)) ^ 2 - 1 -
      ((n : ℝ)⁻¹ * ∑ j : Fin n, φ i (z j) ^ 2 - 1) =
      (n : ℝ)⁻¹ * ∑ e : Fin 2 ↪ Fin n, φ i (z (e 0)) * φ i (z (e 1)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      sum_finTwo_emb_mul (fun j ↦ φ i (z j))]; ring
  rw [← mul_sub, hterm, show ∑ e : Fin 2 ↪ Fin n, lam i * φ i (z (e 0)) * φ i (z (e 1)) =
    lam i * ∑ e : Fin 2 ↪ Fin n, φ i (z (e 0)) * φ i (z (e 1)) from by
    simp_rw [mul_assoc (lam i), ← Finset.mul_sum]]
  set Se := ∑ e : Fin 2 ↪ Fin n, φ i (z (e 0)) * φ i (z (e 1)); field_simp [hn0, hn1]

/-- **Degenerate order-2 $U$-statistic limit theorem from a spectral expansion**: if a symmetric
kernel $h \in L^2(\mu^{\otimes 2})$ admits an $L^2(\mu^{\otimes 2})$ expansion
$\sum_{i \in \iota} \lambda_i \varphi_i(y_0)\varphi_i(y_1)$ with centered orthonormal
$(\varphi_i)_{i \in \iota}$ and $\sum_i \lambda_i^2 < \infty$ over an arbitrary index type
`ι : Type*`, then $n U_n(h) \xrightarrow{d} \mathrm{gaussianWeightedChiSqSum}\,\lambda$. -/
theorem tendstoInDistribution_mul_orderedUStatistic_of_spectralExpansion
    {ι α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ))
    (lam : ι → ℝ) (φ : ι → α → ℝ)
    (hφ_meas : ∀ i, Measurable (φ i)) (hφ_mem : ∀ i, MemLp (φ i) 2 μ)
    (hφ_mean : ∀ i, lam i ≠ 0 → ∫ x, φ i x ∂μ = 0)
    (hφ_norm : ∀ i, lam i ≠ 0 → ∫ x, φ i x ^ 2 ∂μ = 1)
    (hφ_orth : Pairwise fun i₁ i₂ ↦ ∫ x, φ i₁ x * φ i₂ x ∂μ = 0)
    (hlam_sum : Summable fun i ↦ lam i ^ 2)
    (hL2 : Tendsto (fun S : Finset ι ↦
      ∫ y : Fin 2 → α, (h y - ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) (z : Fin n → α) ↦ (n : ℝ) * orderedUStatistic h z)
      atTop (gaussianWeightedChiSqSum lam) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  let hS (S : Finset ι) (y : Fin 2 → α) : ℝ := ∑ i ∈ S, lam i * φ i (y 0) * φ i (y 1)
  obtain ⟨hmean, hproj⟩ := degenerate_mean_and_proj1_of_spectralExpansion μ hh2 lam φ
    hφ_mem hφ_mean hL2
  have hX_aem (n : ℕ) : AEMeasurable (fun z : Fin n → α ↦ (n : ℝ) * orderedUStatistic h z)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    ((memLp_two_orderedUStatistic_pi μ hh2).const_mul (n : ℝ)).aestronglyMeasurable.aemeasurable
  have hint (S : Finset ι) (n : ℕ) : Integrable (fun z : Fin n → α ↦
      dist ((n : ℝ) * orderedUStatistic (hS S) z) ((n : ℝ) * orderedUStatistic h z) ^ 2)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    dsimp only [hS]
    simpa only [Real.dist_eq, sq_abs, Pi.sub_apply] using
      (((memLp_two_orderedUStatistic_pi μ
        (memLp_finsetSum_tensor μ S lam φ hφ_mem)).const_mul (n : ℝ)).sub
          ((memLp_two_orderedUStatistic_pi μ hh2).const_mul (n : ℝ))).integrable_sq
  refine MeasureTheory.tendstoInDistribution_of_integral_dist_sq_tendsto hX_aem
    (fun S ↦ tendstoInDistribution_truncKernel μ S lam φ hφ_meas hφ_mem hφ_mean hφ_norm hφ_orth)
    (tendstoInDistribution_finset_sum_gaussianWeightedChiSqSum hlam_sum) hint ?_
  intro ε hε
  filter_upwards [hL2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with S hS_lt
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hS_sym : IsSymmetricKernel (hS S) := isSymmetricKernel_finsetSum S lam φ
  have hS_mem := memLp_finsetSum_tensor μ S lam φ hφ_mem
  have hS_deg := truncKernel_mean_and_proj1 μ S lam φ hφ_mem hφ_mean
  have hdiff_sym : IsSymmetricKernel (fun y ↦ h y - hS S y) := fun e y ↦ by
    change h (y ∘ e) - hS S (y ∘ e) = h y - hS S y; rw [hh_sym e y, hS_sym e y]
  have hdiff_mean : uStatMean μ (fun y ↦ h y - hS S y) = 0 := by
    rw [uStatMean_def (h := fun y ↦ h y - hS S y), integral_sub (hh2.integrable one_le_two)
      (hS_mem.integrable one_le_two), ← uStatMean_def, ← uStatMean_def, hmean, hS_deg.1, sub_zero]
  have hdiff_proj : uStatProj1 μ (fun y ↦ h y - hS S y) =ᵐ[μ] 0 := by
    filter_upwards [uStatProj1_sub_ae μ hh2 hS_mem, hproj] with x hsub hx
    simp only [Pi.zero_apply] at hx
    change uStatProj1 μ (fun y ↦ h y - hS S y) x = 0; rw [hsub, hx, hS_deg.2 x, sub_zero]
  have hbd := integral_mul_orderedUStatistic_sq_le_of_degenerate hn μ hdiff_sym (hh2.sub hS_mem)
    hdiff_mean hdiff_proj
  have hdist_eq (z : Fin n → α) :
      dist ((n : ℝ) * orderedUStatistic (hS S) z) ((n : ℝ) * orderedUStatistic h z) ^ 2 =
        ((n : ℝ) * orderedUStatistic (fun y ↦ h y - hS S y) z) ^ 2 := by
    have hsub_u : orderedUStatistic h z - orderedUStatistic (hS S) z =
        orderedUStatistic (fun y ↦ h y - hS S y) z := by
      rw [show (fun y ↦ h y - hS S y) = fun y ↦ h y + (-1 : ℝ) • hS S y from
          funext fun y ↦ by rw [smul_eq_mul, neg_one_mul, sub_eq_add_neg],
        orderedUStatistic_add, orderedUStatistic_smul]; simp [sub_eq_add_neg]
    rw [Real.dist_eq, sq_abs, ← neg_sub, neg_sq, ← mul_sub, hsub_u]
  rw [integral_congr_ae (.of_forall hdist_eq)]; linarith

/-- **General degenerate order-2 $U$-statistic limit theorem**: for any symmetric kernel
$h \in L^2(\mu^{\otimes 2})$ satisfying $\int h(x, y)\,\mathrm{d}\mu(y) = 0$ for $\mu$-a.e.
$x$ (with no separability assumption on $\alpha$), there exists an $\ell^2$-summable sequence
$(\lambda_m)_{m \in \mathbb{N}}$ with $\sum_m \lambda_m^2 = \int h^2\,\mathrm{d}\mu^{\otimes 2}$
such that $n U_n(h) \xrightarrow{d} \mathrm{gaussianWeightedChiSqSum}\,\lambda$. -/
theorem tendstoInDistribution_mul_orderedUStatistic_degenerate
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin 2 → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ))
    (hdeg : ∀ᵐ x ∂μ, ∫ y, h ![x, y] ∂μ = 0) :
    ∃ (lam : ℕ → ℝ),
      Summable (fun m ↦ lam m ^ 2) ∧
      (∑' m, lam m ^ 2 = ∫ y : Fin 2 → α, h y ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ∧
      TendstoInDistribution (fun (n : ℕ) (z : Fin n → α) ↦ (n : ℝ) * orderedUStatistic h z)
        atTop (gaussianWeightedChiSqSum lam) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal (0 : ℝ) 1) := by
  classical
  let P2 : Measure (Fin 2 → α) := Measure.pi fun _ : Fin 2 ↦ μ
  obtain ⟨lam, φ, _, hφ_mm, hφ_norm, hφ_orth, hlam_sum, hlam_tsum, hL2⟩ :=
    exists_spectralExpansion_of_isSymmetricKernel μ hh_sym hh2
  have hφ_mean (m₀ : ℕ) (hm₀ : lam m₀ ≠ 0) : ∫ x, φ m₀ x ∂μ = 0 := by
    let φm := φ m₀; have hφm_mem : MemLp φm 2 μ := (hφ_mm m₀).2
    have hφ1_mem : MemLp (fun y : Fin 2 → α ↦ φm (y 1)) 2 P2 :=
      hφm_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1)
    have hhφ_int : Integrable (fun y : Fin 2 → α ↦ h y * φm (y 1)) P2 :=
      hh2.integrable_mul hφ1_mem
    have hmp2 := measurePreserving_finTwoArrow_symm μ
    have hh_orth : ∫ y : Fin 2 → α, h y * φm (y 1) ∂P2 = 0 := by
      have hint_prod : Integrable (fun p : α × α ↦ h ![p.1, p.2] * φm p.2) (μ.prod μ) :=
        (hmp2.integrable_comp_of_integrable hhφ_int).congr (.of_forall fun p ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero])
      rw [← integral_comp_mp hmp2 hhφ_int.aestronglyMeasurable]
      simp_rw [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [integral_prod_symm _ hint_prod]
      refine (integral_congr_ae (hdeg.mono fun y hy ↦ ?_)).trans (integral_zero α ℝ)
      simp_rw [integral_mul_const]
      rw [show (fun x : α ↦ h ![x, y]) = fun x ↦ h ![y, x] from funext fun x ↦
        (hh_sym (Equiv.swap 0 1) ![x, y]).symm.trans
          (congrArg h (funext fun i ↦ by fin_cases i <;> rfl)), hy, zero_mul]
    have htrunc_eq (S : Finset ℕ) (hmS : m₀ ∈ S) :
        ∫ y : Fin 2 → α, (∑ m ∈ S, lam m * φ m (y 0) * φ m (y 1)) * φm (y 1) ∂P2 =
          lam m₀ * ∫ x, φm x ∂μ := by
      simp_rw [Finset.sum_mul]
      have hint_m (m : ℕ) : Integrable
          (fun y : Fin 2 → α ↦ (lam m * φ m (y 0) * φ m (y 1)) * φm (y 1)) P2 :=
        ((measurePreserving_finTwoArrow μ).integrable_comp_of_integrable
          ((((hφ_mm m).2.integrable one_le_two).mul_prod
            ((hφ_mm m).2.integrable_mul hφm_mem)).const_mul (lam m))).congr
          (ae_of_all _ fun y ↦ by
            simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, Pi.mul_apply]
            ring)
      rw [integral_finsetSum S fun m _ ↦ hint_m m]
      have hterm (m : ℕ) : ∫ y : Fin 2 → α, (lam m * φ m (y 0) * φ m (y 1)) * φm (y 1) ∂P2 =
          if m = m₀ then lam m₀ * ∫ x, φm x ∂μ else 0 := by
        rw [show (fun y : Fin 2 → α ↦ (lam m * φ m (y 0) * φ m (y 1)) * φm (y 1)) =
            fun y ↦ lam m * (φ m (y 0) * (φ m (y 1) * φm (y 1))) from funext fun _ ↦ by ring,
          show P2 = Measure.pi fun _ : Fin 2 ↦ μ from rfl,
          integral_finTwo_eq_prod μ fun p : α × α ↦ lam m * (φ m p.1 * (φ m p.2 * φm p.2)),
          integral_const_mul, integral_prod_mul (fun x ↦ φ m x) (fun x ↦ φ m x * φm x)]
        split_ifs with hmm
        · subst hmm; dsimp only [φm]; simp_rw [← sq]; rw [hφ_norm m hm₀, mul_one]
        · rw [hφ_orth hmm, mul_zero, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd hmS hnot]
    have hsq_le (S : Finset ℕ) (hmS : m₀ ∈ S) : (lam m₀ * ∫ x, φm x ∂μ) ^ 2 ≤
        ∫ y : Fin 2 → α, (h y - ∑ m ∈ S, lam m * φ m (y 0) * φ m (y 1)) ^ 2 ∂P2 := by
      let hS : (Fin 2 → α) → ℝ := fun y ↦ ∑ m ∈ S, lam m * φ m (y 0) * φ m (y 1)
      have hS_mem : MemLp hS 2 P2 := memLp_finsetSum_tensor μ S lam φ fun m ↦ (hφ_mm m).2
      have hdiff_mem : MemLp (fun y ↦ h y - hS y) 2 P2 := hh2.sub hS_mem
      let diffLp : Lp ℝ 2 P2 := hdiff_mem.toLp (fun y ↦ h y - hS y)
      let phi1Lp : Lp ℝ 2 P2 := hφ1_mem.toLp (fun y ↦ φm (y 1))
      have hinner_eq : ⟪diffLp, phi1Lp⟫_ℝ = -(lam m₀ * ∫ x, φm x ∂μ) := by
        rw [L2.inner_def, show ∫ y, ⟪(diffLp : (Fin 2 → α) → ℝ) y,
            (phi1Lp : (Fin 2 → α) → ℝ) y⟫_ℝ ∂P2 = ∫ y, (h y - hS y) * φm (y 1) ∂P2 from
          integral_congr_ae (by
            filter_upwards [hdiff_mem.coeFn_toLp, hφ1_mem.coeFn_toLp] with y hy1 hy2
            rw [hy1, hy2, RCLike.inner_apply, conj_trivial, mul_comm])]
        simp_rw [sub_mul]
        have hS_int : Integrable (fun y : Fin 2 → α ↦ hS y * φm (y 1)) P2 :=
          hS_mem.integrable_mul hφ1_mem
        rw [integral_sub hhφ_int hS_int, hh_orth, htrunc_eq S hmS, zero_sub]
      have hphi1_norm_one : ‖phi1Lp‖ = 1 := by
        have hsq1 : ‖phi1Lp‖ ^ 2 = 1 := by
          rw [MemLp.norm_toLp_sq, show (fun a : Fin 2 → α ↦ ‖φm (a 1)‖ ^ 2) =
              fun a ↦ (φm ^ 2) (a 1) from funext fun _ ↦ by simp [Real.norm_eq_abs],
            show P2 = Measure.pi fun _ : Fin 2 ↦ μ from rfl, integral_comp_eval
              (μ := fun _ : Fin 2 ↦ μ) (hφm_mem.aestronglyMeasurable.pow 2)]
          exact hφ_norm m₀ hm₀
        nlinarith [norm_nonneg phi1Lp]
      have hcs := abs_real_inner_le_norm diffLp phi1Lp
      rw [hinner_eq, hphi1_norm_one, mul_one, abs_neg] at hcs
      have hdiff_norm : ‖diffLp‖ ^ 2 = ∫ y : Fin 2 → α, (h y - hS y) ^ 2 ∂P2 := by
        rw [MemLp.norm_toLp_sq]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
      rw [← hdiff_norm]; nlinarith [sq_abs (lam m₀ * ∫ x, φm x ∂μ), norm_nonneg diffLp,
        abs_nonneg (lam m₀ * ∫ x, φm x ∂μ)]
    have hsq_zero : (lam m₀ * ∫ x, φm x ∂μ) ^ 2 = 0 := le_antisymm
      (ge_of_tendsto hL2 ((eventually_ge_atTop ({m₀} : Finset ℕ)).mono fun S hS ↦
        hsq_le S (hS (Finset.mem_singleton_self m₀)))) (sq_nonneg _)
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)).resolve_left hm₀
  exact ⟨lam, hlam_sum, hlam_tsum,
    tendstoInDistribution_mul_orderedUStatistic_of_spectralExpansion μ hh_sym hh2 lam φ
      (fun m ↦ (hφ_mm m).1) (fun m ↦ (hφ_mm m).2) hφ_mean hφ_norm hφ_orth hlam_sum hL2⟩

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact (h5.comp (h4.comp (h3.comp (h2.comp h1)))).congr (by fun_prop) (ae_of_all _ fun _ ↦ rfl)

private def splitProdEquiv (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    (Fin 2 → α × β) ≃ᵐ (Fin 2 → α) × (Fin 2 → β) where
  toFun w := (Prod.fst ∘ w, Prod.snd ∘ w)
  invFun q i := (q.1 i, q.2 i); left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp
    measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

private lemma measurePreserving_splitProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (μY : Measure β) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] :
    MeasurePreserving (splitProdEquiv α β) (Measure.pi fun _ : Fin 2 ↦ μX.prod μY)
      ((Measure.pi fun _ : Fin 2 ↦ μX).prod (Measure.pi fun _ : Fin 2 ↦ μY)) := by
  have h1 := measurePreserving_finTwoArrow (μX.prod μY)
  have h2 := measurePreserving_prodProdProdComm μX μY μX μY
  have h3 := (measurePreserving_finTwoArrow μX).symm.prod (measurePreserving_finTwoArrow μY).symm
  refine (h3.comp (h2.comp h1)).congr (splitProdEquiv α β).measurable (ae_of_all _ fun w ↦ ?_)
  ext i <;> fin_cases i <;> rfl

private lemma integral_splitProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (μY : Measure β) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (g : (Fin 2 → α) × (Fin 2 → β) → ℝ) :
    ∫ w : Fin 2 → α × β, g (Prod.fst ∘ w, Prod.snd ∘ w)
        ∂(Measure.pi fun _ : Fin 2 ↦ μX.prod μY) =
      ∫ q : (Fin 2 → α) × (Fin 2 → β), g q
        ∂((Measure.pi fun _ : Fin 2 ↦ μX).prod (Measure.pi fun _ : Fin 2 ↦ μY)) :=
  (measurePreserving_splitProd μX μY).integral_comp' g

private lemma integral_finTwo_prod_factor {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f g : α → ℝ) :
    ∫ x : Fin 2 → α, (f (x 0) * g (x 0)) * (f (x 1) * g (x 1))
      ∂(Measure.pi fun _ : Fin 2 ↦ μ) = (∫ x, f x * g x ∂μ) ^ 2 := by
  rw [integral_finTwo_eq_prod μ (fun p : α × α ↦ (f p.1 * g p.1) * (f p.2 * g p.2)),
    integral_prod_mul (fun x ↦ f x * g x) (fun x ↦ f x * g x), sq]

private lemma norm_toLp_sub_toLp_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (hf.toLp f - hg.toLp g)]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with
    ω hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]

private lemma prodKernel_L2_tendsto {α β ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (μY : Measure β) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {hX : (Fin 2 → α) → ℝ} (hhX2 : MemLp hX 2 (Measure.pi fun _ : Fin 2 ↦ μX))
    {hY : (Fin 2 → β) → ℝ} (hhY2 : MemLp hY 2 (Measure.pi fun _ : Fin 2 ↦ μY))
    (lam : ι → ℝ) (φ : ι → α → ℝ) (hφ_mem : ∀ m, MemLp (φ m) 2 μX)
    (hφ_norm : ∀ m, lam m ≠ 0 → ∫ x, φ m x ^ 2 ∂μX = 1)
    (hφ_orth : Pairwise fun m₁ m₂ ↦ ∫ x, φ m₁ x * φ m₂ x ∂μX = 0)
    (hX_exp : Tendsto (fun S : Finset ι ↦ ∫ x : Fin 2 → α,
      (hX x - ∑ m ∈ S, lam m * φ m (x 0) * φ m (x 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μX)) atTop (𝓝 0))
    (η : κ → ℝ) (ψ : κ → β → ℝ) (hψ_mem : ∀ k, MemLp (ψ k) 2 μY)
    (hψ_norm : ∀ k, η k ≠ 0 → ∫ y, ψ k y ^ 2 ∂μY = 1)
    (hψ_orth : Pairwise fun k₁ k₂ ↦ ∫ y, ψ k₁ y * ψ k₂ y ∂μY = 0)
    (hY_exp : Tendsto (fun T : Finset κ ↦ ∫ y : Fin 2 → β,
      (hY y - ∑ k ∈ T, η k * ψ k (y 0) * ψ k (y 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μY)) atTop (𝓝 0))
    (hsum_prod : Summable fun p : ι × κ ↦ (lam p.1 * η p.2) ^ 2) (Φ : ι × κ → α × β → ℝ)
    (hΦ_eq : ∀ (p : ι × κ) (w : Fin 2 → α × β), (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1) =
      (lam p.1 * φ p.1 (w 0).1 * φ p.1 (w 1).1) * (η p.2 * ψ p.2 (w 0).2 * ψ p.2 (w 1).2))
    (hΦ_mem : ∀ p, MemLp (Φ p) 2 (μX.prod μY))
    (hH2 : MemLp (fun w : Fin 2 → α × β ↦ hX (Prod.fst ∘ w) * hY (Prod.snd ∘ w)) 2
      (Measure.pi fun _ : Fin 2 ↦ μX.prod μY)) :
    Tendsto (fun U : Finset (ι × κ) ↦ ∫ w : Fin 2 → α × β,
      (hX (Prod.fst ∘ w) * hY (Prod.snd ∘ w) -
        ∑ p ∈ U, (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μX.prod μY)) atTop (𝓝 0) := by
  classical
  let P2X : Measure (Fin 2 → α) := Measure.pi fun _ : Fin 2 ↦ μX
  let P2Y : Measure (Fin 2 → β) := Measure.pi fun _ : Fin 2 ↦ μY
  let P2XY : Measure (Fin 2 → α × β) := Measure.pi fun _ : Fin 2 ↦ μX.prod μY
  let H : (Fin 2 → α × β) → ℝ := fun w ↦ hX (Prod.fst ∘ w) * hY (Prod.snd ∘ w)
  have hP_mem (p : ι × κ) :
      MemLp (fun w : Fin 2 → α × β ↦ (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1)) 2 P2XY := by
    rw [prod_finTwo_term]; exact (TauCeti.memLp_pi_prod (fun _ : Fin 2 ↦ hΦ_mem p)).const_mul _
  let P_term (p : ι × κ) : Lp ℝ 2 P2XY :=
    (hP_mem p).toLp (fun w : Fin 2 → α × β ↦ (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1))
  have hinner_P (p₁ p₂ : ι × κ) :
      ⟪P_term p₁, P_term p₂⟫_ℝ = if p₁ = p₂ then (lam p₁.1 * η p₁.2) ^ 2 else 0 := by
    rw [L2.inner_def, show ∫ w, ⟪(P_term p₁ : (Fin 2 → α × β) → ℝ) w,
        (P_term p₂ : (Fin 2 → α × β) → ℝ) w⟫_ℝ ∂P2XY =
        ∫ w, ((lam p₁.1 * η p₁.2) * Φ p₁ (w 0) * Φ p₁ (w 1)) *
          ((lam p₂.1 * η p₂.2) * Φ p₂ (w 0) * Φ p₂ (w 1)) ∂P2XY from integral_congr_ae (by
      filter_upwards [(hP_mem p₁).coeFn_toLp, (hP_mem p₂).coeFn_toLp] with w hw1 hw2
      rw [hw1, hw2, RCLike.inner_apply, conj_trivial, mul_comm])]
    simp_rw [hΦ_eq]
    let gX (x : Fin 2 → α) : ℝ :=
      (lam p₁.1 * lam p₂.1) * ((φ p₁.1 (x 0) * φ p₂.1 (x 0)) * (φ p₁.1 (x 1) * φ p₂.1 (x 1)))
    let gY (y : Fin 2 → β) : ℝ :=
      (η p₁.2 * η p₂.2) * ((ψ p₁.2 (y 0) * ψ p₂.2 (y 0)) * (ψ p₁.2 (y 1) * ψ p₂.2 (y 1)))
    rw [show P2XY = Measure.pi fun _ : Fin 2 ↦ μX.prod μY from rfl,
      show (fun w : Fin 2 → α × β ↦
          ((lam p₁.1 * φ p₁.1 (w 0).1 * φ p₁.1 (w 1).1) *
            (η p₁.2 * ψ p₁.2 (w 0).2 * ψ p₁.2 (w 1).2)) *
          ((lam p₂.1 * φ p₂.1 (w 0).1 * φ p₂.1 (w 1).1) *
            (η p₂.2 * ψ p₂.2 (w 0).2 * ψ p₂.2 (w 1).2))) =
        fun w ↦ gX (Prod.fst ∘ w) * gY (Prod.snd ∘ w) from
        funext fun w ↦ by dsimp only [gX, gY, Function.comp_apply]; ring,
      integral_splitProd μX μY (fun q ↦ gX q.1 * gY q.2), integral_prod_mul gX gY]
    dsimp only [gX, gY]; simp_rw [integral_const_mul, integral_finTwo_prod_factor]
    split_ifs with h12
    · subst h12; by_cases h0 : lam p₁.1 * η p₁.2 = 0
      · rcases mul_eq_zero.mp h0 with h0' | h0' <;> simp [h0']
      · simp_rw [← sq]; rw [hφ_norm _ (left_ne_zero_of_mul h0), hψ_norm _ (right_ne_zero_of_mul h0)]
        ring
    · by_cases hm : p₁.1 = p₂.1
      · simp [hψ_orth (fun hEq ↦ h12 (Prod.ext hm hEq))]
      · simp [hφ_orth hm]
  have horth_P : Pairwise fun p₁ p₂ : ι × κ ↦ ⟪P_term p₁, P_term p₂⟫_ℝ = 0 := fun p₁ p₂ hp12 ↦ by
    dsimp only; rw [hinner_P, ite_eq_right_iff.mpr fun h ↦ absurd h hp12]
  have hnorm_P (p : ι × κ) : ‖P_term p‖ ^ 2 = (lam p.1 * η p.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner_P, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hsum_P : Summable P_term := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨U₀, hU₀⟩ := summable_iff_vanishing_norm.1 hsum_prod (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨U₀, fun V hdisj ↦ ?_⟩
    have hsq : ‖∑ p ∈ V, P_term p‖ ^ 2 < ε ^ 2 := by
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth_P.set_pairwise V)]
      simpa only [hnorm_P, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
        hU₀ V hdisj
    nlinarith [norm_nonneg (∑ p ∈ V, P_term p)]
  let H_sum : Lp ℝ 2 P2XY := ∑' p : ι × κ, P_term p; let H_Lp : Lp ℝ 2 P2XY := hH2.toLp H
  let H_X : Lp ℝ 2 P2X := hhX2.toLp hX; let H_Y : Lp ℝ 2 P2Y := hhY2.toLp hY
  let H_XS (S : Finset ι) : Lp ℝ 2 P2X :=
    (memLp_finsetSum_tensor μX S lam φ hφ_mem).toLp fun x ↦ ∑ m ∈ S, lam m * φ m (x 0) * φ m (x 1)
  let H_YT (T : Finset κ) : Lp ℝ 2 P2Y :=
    (memLp_finsetSum_tensor μY T η ψ hψ_mem).toLp fun y ↦ ∑ k ∈ T, η k * ψ k (y 0) * ψ k (y 1)
  have hnorm_rect (S : Finset ι) (T : Finset κ) :
      ‖H_Lp - ∑ p ∈ S ×ˢ T, P_term p‖ = ‖Lp.prodMul H_X H_Y - Lp.prodMul (H_XS S) (H_YT T)‖ := by
    have hsq_eq : ‖H_Lp - ∑ p ∈ S ×ˢ T, P_term p‖ ^ 2 =
        ‖Lp.prodMul H_X H_Y - Lp.prodMul (H_XS S) (H_YT T)‖ ^ 2 := by
      rw [← integral_sub_finsetSum_sq_eq_norm_sq H_Lp hH2.coeFn_toLp (S ×ˢ T)
          fun p _ ↦ (hP_mem p).coeFn_toLp,
        ← Lp.integral_norm_sq_eq_norm_sq (Lp.prodMul H_X H_Y - Lp.prodMul (H_XS S) (H_YT T))]
      rw [show ∫ q, ‖((Lp.prodMul H_X H_Y - Lp.prodMul (H_XS S) (H_YT T) :
            Lp ℝ 2 (P2X.prod P2Y)) : (Fin 2 → α) × (Fin 2 → β) → ℝ) q‖ ^ 2 ∂(P2X.prod P2Y) =
          ∫ q : (Fin 2 → α) × (Fin 2 → β), (hX q.1 * hY q.2 -
            (∑ m ∈ S, lam m * φ m (q.1 0) * φ m (q.1 1)) *
              (∑ k ∈ T, η k * ψ k (q.2 0) * ψ k (q.2 1))) ^ 2 ∂(P2X.prod P2Y) from
        integral_congr_ae (by
          filter_upwards [Lp.coeFn_sub (Lp.prodMul H_X H_Y) (Lp.prodMul (H_XS S) (H_YT T)),
            Lp.coeFn_prodMul H_X H_Y, Lp.coeFn_prodMul (H_XS S) (H_YT T),
            Measure.quasiMeasurePreserving_fst.ae_eq_comp hhX2.coeFn_toLp,
            Measure.quasiMeasurePreserving_snd.ae_eq_comp hhY2.coeFn_toLp,
            Measure.quasiMeasurePreserving_fst.ae_eq_comp
              (memLp_finsetSum_tensor μX S lam φ hφ_mem).coeFn_toLp,
            Measure.quasiMeasurePreserving_snd.ae_eq_comp
              (memLp_finsetSum_tensor μY T η ψ hψ_mem).coeFn_toLp] with
            q hsub hp1 hp2 hx hy hxs hyt
          dsimp only [H_X, H_Y, H_XS, H_YT, Function.comp_apply] at *
          rw [hsub, Pi.sub_apply, hp1, hp2, hx, hy, hxs, hyt, Real.norm_eq_abs, sq_abs]),
        show P2X = Measure.pi fun _ : Fin 2 ↦ μX from rfl,
        show P2Y = Measure.pi fun _ : Fin 2 ↦ μY from rfl, ← integral_splitProd μX μY]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      have hsum_st : (∑ p ∈ S ×ˢ T, (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1)) =
          (∑ m ∈ S, lam m * φ m (w 0).1 * φ m (w 1).1) *
            (∑ k ∈ T, η k * ψ k (w 0).2 * ψ k (w 1).2) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ hΦ_eq (m, k) w
      change (H w - ∑ p ∈ S ×ˢ T, (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1)) ^ 2 = _
      rw [hsum_st]; rfl
    nlinarith [norm_nonneg (H_Lp - ∑ p ∈ S ×ˢ T, P_term p),
      norm_nonneg (Lp.prodMul H_X H_Y - Lp.prodMul (H_XS S) (H_YT T))]
  have hH_eq : H_Lp = H_sum := by
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have hhas := hsum_P.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨U₀, hU₀⟩ := hhas (ε / 2) (by positivity)
    let δ₁ : ℝ := min 1 ((ε / 4) / (‖H_Y‖ + 1)); let δ₂ : ℝ := (ε / 4) / (‖H_X‖ + 1)
    have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity); have hδ₂ : 0 < δ₂ := by positivity
    obtain ⟨S₁, hS₁⟩ := (hX_exp.eventually (gt_mem_nhds (sq_pos_of_pos hδ₁))).exists_forall_of_atTop
    obtain ⟨T₁, hT₁⟩ := (hY_exp.eventually (gt_mem_nhds (sq_pos_of_pos hδ₂))).exists_forall_of_atTop
    let S : Finset ι := S₁ ∪ U₀.image Prod.fst; let T : Finset κ := T₁ ∪ U₀.image Prod.snd
    have hS_lt : ‖H_X - H_XS S‖ < δ₁ := lt_of_pow_lt_pow_left₀ 2 hδ₁.le
      ((norm_toLp_sub_toLp_sq hhX2 _).trans_lt (hS₁ S Finset.subset_union_left))
    have hT_lt : ‖H_Y - H_YT T‖ < δ₂ := lt_of_pow_lt_pow_left₀ 2 hδ₂.le
      ((norm_toLp_sub_toLp_sq hhY2 _).trans_lt (hT₁ T Finset.subset_union_left))
    have hsum_lt : ‖∑ p ∈ S ×ˢ T, P_term p - H_sum‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hU₀ (S ×ˢ T) fun p hp ↦ Finset.mem_product.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp),
         Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
    have hrect_lt : ‖H_Lp - ∑ p ∈ S ×ˢ T, P_term p‖ < ε / 2 := by
      rw [hnorm_rect S T]
      have hsplit_pm : Lp.prodMul H_X H_Y - Lp.prodMul (H_XS S) (H_YT T) =
          Lp.prodMul (H_X - H_XS S) H_Y + Lp.prodMul (H_XS S) (H_Y - H_YT T) := by
        rw [← Lp.prodMulL_apply, ← Lp.prodMulL_apply, ← Lp.prodMulL_apply, ← Lp.prodMulL_apply,
          map_sub, sub_apply, map_sub]; abel
      have hXS_bd : ‖H_XS S‖ ≤ ‖H_X‖ + 1 := by
        have htri := norm_sub_le H_X (H_X - H_XS S); rw [sub_sub_cancel] at htri
        linarith [htri, hS_lt.le.trans (min_le_left _ _)]
      have h1 : ‖Lp.prodMul (H_X - H_XS S) H_Y‖ < ε / 4 := (Lp.norm_prodMul_le _ _).trans_lt <|
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt <|
          (mul_lt_mul_of_pos_right hS_lt (by positivity)).trans_le <|
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
              (div_mul_cancel₀ _ (by positivity))
      have h2 : ‖Lp.prodMul (H_XS S) (H_Y - H_YT T)‖ < ε / 4 := (Lp.norm_prodMul_le _ _).trans_lt <|
        (mul_le_mul_of_nonneg_right hXS_bd (norm_nonneg _)).trans_lt <|
          (mul_lt_mul_of_pos_left hT_lt (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity))
      rw [hsplit_pm]; exact (norm_add_le _ _).trans_lt (by linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub H_Lp (∑ p ∈ S ×ˢ T, P_term p) H_sum).trans
      (by linarith [hrect_lt, hsum_lt])
  have hsum_Lp : HasSum P_term H_Lp := by rw [hH_eq]; exact hsum_P.hasSum
  change Tendsto (fun U : Finset (ι × κ) ↦
    ∫ w, (H w - ∑ p ∈ U, (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1)) ^ 2 ∂P2XY) atTop (𝓝 0)
  exact (tendsto_norm_sub_finsetSum_sq_of_hasSum hsum_Lp).congr fun U ↦
    (integral_sub_finsetSum_sq_eq_norm_sq H_Lp hH2.coeFn_toLp U fun p _ ↦
      (hP_mem p).coeFn_toLp).symm

/-- **Product-kernel degenerate order-2 $U$-statistic limit theorem**: for any symmetric kernel
$h_X \in L^2(\mu_X^{\otimes 2})$ (not necessarily degenerate) and any degenerate symmetric kernel
$h_Y \in L^2(\mu_Y^{\otimes 2})$ with centered orthonormal $L^2(\mu_Y)$ spectral expansion
$(\eta_k, \psi_k)_{k \in \kappa}$, the product kernel $(x, y) \mapsto h_X(x_0, x_1) h_Y(y_0, y_1)$
satisfies
$n U_n(h_X \otimes h_Y) \xrightarrow{d} \mathrm{gaussianWeightedChiSqSum}(\lambda \otimes \eta)$
under $(\mu_X \otimes \mu_Y)^{\otimes n}$ without any $L^4$ assumption. -/
theorem tendstoInDistribution_mul_orderedUStatistic_prod_degenerate
    {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (μY : Measure β) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {hX : (Fin 2 → α) → ℝ} (hhX_sym : IsSymmetricKernel hX)
    (hhX2 : MemLp hX 2 (Measure.pi fun _ : Fin 2 ↦ μX))
    {hY : (Fin 2 → β) → ℝ} (hhY_sym : IsSymmetricKernel hY)
    (hhY2 : MemLp hY 2 (Measure.pi fun _ : Fin 2 ↦ μY))
    (η : κ → ℝ) (ψ : κ → β → ℝ)
    (hψ_meas : ∀ k, Measurable (ψ k)) (hψ_mem : ∀ k, MemLp (ψ k) 2 μY)
    (hψ_mean : ∀ k, η k ≠ 0 → ∫ y, ψ k y ∂μY = 0)
    (hψ_norm : ∀ k, η k ≠ 0 → ∫ y, ψ k y ^ 2 ∂μY = 1)
    (hψ_orth : Pairwise fun k₁ k₂ ↦ ∫ y, ψ k₁ y * ψ k₂ y ∂μY = 0)
    (hη_sum : Summable fun k ↦ η k ^ 2)
    (hY_exp : Tendsto (fun T : Finset κ ↦
      ∫ y : Fin 2 → β, (hY y - ∑ k ∈ T, η k * ψ k (y 0) * ψ k (y 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μY)) atTop (𝓝 0)) :
    ∃ (lam : ℕ → ℝ),
      Summable (fun m ↦ lam m ^ 2) ∧
      (∑' m, lam m ^ 2 = ∫ x : Fin 2 → α, hX x ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μX)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → α × β) ↦
          (n : ℝ) * orderedUStatistic (fun w : Fin 2 → α × β ↦
            hX (Prod.fst ∘ w) * hY (Prod.snd ∘ w)) z)
        atTop (gaussianWeightedChiSqSum fun p : ℕ × κ ↦ lam p.1 * η p.2)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μX.prod μY)
        (Measure.infinitePi fun _ : ℕ × κ ↦ gaussianReal (0 : ℝ) 1) := by
  classical
  obtain ⟨lam, φ, _, hφ_mm, hφ_norm, hφ_orth, hlam_sum, hlam_tsum, hX_exp⟩ :=
    exists_spectralExpansion_of_isSymmetricKernel μX hhX_sym hhX2
  let H : (Fin 2 → α × β) → ℝ := fun w ↦ hX (Prod.fst ∘ w) * hY (Prod.snd ∘ w)
  have hH_sym : IsSymmetricKernel H := fun e w ↦ by
    change hX ((Prod.fst ∘ w) ∘ e) * hY ((Prod.snd ∘ w) ∘ e) = H w; rw [hhX_sym e, hhY_sym e]
  have hH2 : MemLp H 2 (Measure.pi fun _ : Fin 2 ↦ μX.prod μY) :=
    (hhX2.mul_prod hhY2).comp_measurePreserving (measurePreserving_splitProd μX μY)
  let Φ (p : ℕ × κ) (z : α × β) : ℝ := if lam p.1 * η p.2 = 0 then 0 else φ p.1 z.1 * ψ p.2 z.2
  have hΦ_meas (p : ℕ × κ) : Measurable (Φ p) := by
    dsimp only [Φ]; split_ifs <;> [exact measurable_zero;
      exact ((hφ_mm p.1).1.comp measurable_fst).mul ((hψ_meas p.2).comp measurable_snd)]
  have hΦ_mem (p : ℕ × κ) : MemLp (Φ p) 2 (μX.prod μY) := by
    dsimp only [Φ]; split_ifs <;> [exact MemLp.zero; exact (hφ_mm p.1).2.mul_prod (hψ_mem p.2)]
  have hΦ_mean (p : ℕ × κ) (hp : lam p.1 * η p.2 ≠ 0) : ∫ z, Φ p z ∂(μX.prod μY) = 0 := by
    simp only [Φ, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    rw [integral_prod_mul (φ p.1) (ψ p.2), hψ_mean p.2 (right_ne_zero_of_mul hp), mul_zero]
  have hΦ_norm (p : ℕ × κ) (hp : lam p.1 * η p.2 ≠ 0) : ∫ z, Φ p z ^ 2 ∂(μX.prod μY) = 1 := by
    simp only [Φ, ite_eq_right_iff.mpr fun h ↦ absurd h hp, mul_pow]
    rw [integral_prod_mul (fun x ↦ φ p.1 x ^ 2) (fun y ↦ ψ p.2 y ^ 2),
      hφ_norm p.1 (left_ne_zero_of_mul hp), hψ_norm p.2 (right_ne_zero_of_mul hp), mul_one]
  have hΦ_orth : Pairwise fun p₁ p₂ : ℕ × κ ↦ ∫ z, Φ p₁ z * Φ p₂ z ∂(μX.prod μY) = 0 := fun p₁ p₂
      hp12 ↦ by
    by_cases h1 : lam p₁.1 * η p₁.2 = 0
    · simp only [Φ, ite_eq_left h1, zero_mul, integral_zero]
    by_cases h2 : lam p₂.1 * η p₂.2 = 0
    · simp only [Φ, ite_eq_left h2, mul_zero, integral_zero]
    simp only [Φ, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    rw [show (fun z : α × β ↦ (φ p₁.1 z.1 * ψ p₁.2 z.2) * (φ p₂.1 z.1 * ψ p₂.2 z.2)) =
        fun z ↦ (φ p₁.1 z.1 * φ p₂.1 z.1) * (ψ p₁.2 z.2 * ψ p₂.2 z.2) from
        funext fun _ ↦ by ring,
      integral_prod_mul (fun x ↦ φ p₁.1 x * φ p₂.1 x) (fun y ↦ ψ p₁.2 y * ψ p₂.2 y)]
    by_cases hm : p₁.1 = p₂.1 <;>
      [rw [hψ_orth (fun hEq ↦ hp12 (Prod.ext hm hEq)), mul_zero]; rw [hφ_orth hm, zero_mul]]
  have hsum_prod : Summable fun p : ℕ × κ ↦ (lam p.1 * η p.2) ^ 2 := by
    simp_rw [mul_pow]
    exact hlam_sum.mul_of_nonneg hη_sum (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hterm_eq (p : ℕ × κ) (w : Fin 2 → α × β) :
      (lam p.1 * η p.2) * Φ p (w 0) * Φ p (w 1) =
        (lam p.1 * φ p.1 (w 0).1 * φ p.1 (w 1).1) * (η p.2 * ψ p.2 (w 0).2 * ψ p.2 (w 1).2) := by
    dsimp only [Φ]; split_ifs with h0
    · rcases mul_eq_zero.mp h0 with h0' | h0' <;> simp [h0']
    · ring
  exact ⟨lam, hlam_sum, hlam_tsum,
    @tendstoInDistribution_mul_orderedUStatistic_of_spectralExpansion (ℕ × κ) (α × β) _
      (μX.prod μY) _ H hH_sym hH2 (fun p ↦ lam p.1 * η p.2) Φ hΦ_meas hΦ_mem hΦ_mean hΦ_norm
      hΦ_orth hsum_prod (prodKernel_L2_tendsto μX μY hhX2 hhY2 lam φ (fun m ↦ (hφ_mm m).2)
        hφ_norm hφ_orth hX_exp η ψ hψ_mem hψ_norm hψ_orth hY_exp hsum_prod Φ hterm_eq hΦ_mem
        hH2)⟩

end DegenerateCLT

/-! ### Part 4: Concrete Rademacher Base-Case and Sharpness Witnesses -/

section Witnesses

open TauCeti.Probability

private lemma memLp_rademacherPairProd :
    MemLp rademacherPairProd 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) := by
  have heq : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) = fun p ↦ p.1 ^ 2 * p.2 ^ 2 := by ext p; ring
  have hprod : MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2 (rademacherMeasure.prod rademacherMeasure) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (heq ▸
      (integrable_rademacherMeasure fun u : ℝ ↦ u ^ 2).mul_prod
        (integrable_rademacherMeasure fun u : ℝ ↦ u ^ 2))
  exact (hprod.comp_measurePreserving (measurePreserving_finTwoArrow rademacherMeasure)).ae_eq
    (ae_of_all _ fun y ↦ by simp [rademacherPairProd_apply])

private lemma memLp_id_rademacher : MemLp (id : ℝ → ℝ) 2 rademacherMeasure :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_pow_rademacherMeasure 2)

private lemma integrable_eval_rademacher {ι : Type*} [Fintype ι] (j : ι) :
    Integrable (fun x : ι → ℝ ↦ x j) (Measure.pi fun _ : ι ↦ rademacherMeasure) :=
  integrable_eval rademacherMeasure (integrable_rademacherMeasure id) j

private lemma integral_eval_rademacher {ι : Type*} [Fintype ι] (j : ι) :
    ∫ x : ι → ℝ, x j ∂(Measure.pi fun _ : ι ↦ rademacherMeasure) = 0 :=
  (integral_comp_eval (μ := fun _ : ι ↦ rademacherMeasure) (f := fun u : ℝ ↦ u)
    aestronglyMeasurable_id).trans integral_id_rademacherMeasure

private lemma uStatMean_rademacherPairProd :
    uStatMean rademacherMeasure rademacherPairProd = 0 := by
  rw [uStatMean_def]; simp_rw [rademacherPairProd_apply]
  rw [integral_finTwo_eq_prod rademacherMeasure (fun p : ℝ × ℝ ↦ p.1 * p.2),
    integral_prod_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x), integral_id_rademacherMeasure, zero_mul]

private lemma uStatProj1_rademacherPairProd (x : ℝ) :
    uStatProj1 rademacherMeasure rademacherPairProd x = 0 := by
  rw [uStatProj1_eq_integral_finCons, uStatMean_rademacherPairProd, sub_zero]
  simp_rw [rademacherPairProd_apply, Fin.cons_zero, Fin.cons_one]
  rw [integral_const_mul, integral_eval_rademacher (0 : Fin 1), mul_zero]

private lemma integral_sq_rademacherPairProd :
    ∫ y : Fin 2 → ℝ, rademacherPairProd y ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) = 1 := by
  simp_rw [rademacherPairProd_apply]
  rw [integral_finTwo_eq_prod rademacherMeasure (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2)]
  simp_rw [mul_pow]; rw [integral_prod_mul (· ^ 2) (· ^ 2), integral_pow_rademacherMeasure 2]
  norm_num

/-- **Exact degenerate variance witness (`rademacherPairProd`)**: for $n \ge 2$,
`orderedUStatistic rademacherPairProd` under `rademacherMeasure^{\otimes n}` has mean `0`,
vanishing first-order projection, and exact variance `2 / ((n : ℝ) * ((n : ℝ) - 1))`. -/
theorem rademacherPairProd_deg_var_witness {n : ℕ} (hn : 2 ≤ n) :
    uStatMean rademacherMeasure rademacherPairProd = 0 ∧
    (∀ x : ℝ, uStatProj1 rademacherMeasure rademacherPairProd x = 0) ∧
    ∫ x : Fin n → ℝ, (orderedUStatistic rademacherPairProd x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) = 2 / ((n : ℝ) * ((n : ℝ) - 1)) ∧
    Var[orderedUStatistic rademacherPairProd;
      Measure.pi fun _ : Fin n ↦ rademacherMeasure] = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hint_sq : ∫ x : Fin n → ℝ, (orderedUStatistic rademacherPairProd x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [integral_sq_orderedUStatistic_of_degenerate hn rademacherMeasure
      (fun e y ↦ isSymmetricStatistic_rademacherPairProd y e) memLp_rademacherPairProd
      uStatMean_rademacherPairProd (ae_of_all _ uStatProj1_rademacherPairProd),
      integral_sq_rademacherPairProd, mul_one]
  have hmean_n : ∫ x : Fin n → ℝ, orderedUStatistic rademacherPairProd x
      ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure) = 0 := by
    rw [integral_orderedUStatistic_pi ⟨⟨Fin.castLE hn, Fin.castLE_injective hn⟩⟩
      rademacherMeasure (memLp_rademacherPairProd.integrable one_le_two),
      ← uStatMean_def, uStatMean_rademacherPairProd]
  exact ⟨uStatMean_rademacherPairProd, uStatProj1_rademacherPairProd, hint_sq,
    (variance_of_integral_eq_zero (memLp_two_orderedUStatistic_pi rademacherMeasure
      memLp_rademacherPairProd).aemeasurable hmean_n).trans hint_sq⟩

/-- **Degenerate weak-limit witness (`rademacherPairProd`)**: under i.i.d. Rademacher draws,
$n U_n(\mathrm{rademacherPairProd})$ converges in distribution to $Z^2 - 1$ for
$Z \sim \mathcal{N}(0, 1)$, represented by
`gaussianWeightedChiSqSum (fun _ : Unit ↦ (1 : ℝ))`. -/
theorem tendstoInDistribution_rademacherPairProd_degenerate_witness :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ) ↦ (n : ℝ) * orderedUStatistic rademacherPairProd z)
      atTop (gaussianWeightedChiSqSum (fun _ : Unit ↦ (1 : ℝ)))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ rademacherMeasure)
      (Measure.infinitePi fun _ : Unit ↦ gaussianReal (0 : ℝ) 1) := by
  refine tendstoInDistribution_mul_orderedUStatistic_of_spectralExpansion rademacherMeasure
    (fun e y ↦ isSymmetricStatistic_rademacherPairProd y e) memLp_rademacherPairProd
    (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ id) (fun _ ↦ measurable_id)
    (fun _ ↦ memLp_id_rademacher) (fun _ _ ↦ integral_id_rademacherMeasure)
    (fun _ _ ↦ by simp [integral_pow_rademacherMeasure 2])
    (fun i₁ i₂ hij ↦ absurd (Subsingleton.elim i₁ i₂) hij) (hasSum_fintype _).summable ?_
  refine tendsto_atTop_of_eventually_const (i₀ := ({()} : Finset Unit)) fun S hS ↦ ?_
  rw [Finset.eq_univ_of_forall fun u ↦ hS (by simp)]; simp [rademacherPairProd_apply]

/-- **Sharpness witness for degeneracy**: both non-degeneracy failures cause $\int (n U_n(h))^2$ to
diverge to $+\infty$: (1) $h_1(y) = 1 + y_0 y_1$ has $\theta = 1 \ne 0$ (though $g_1 = 0$), and
(2) $h_2(y) = y_0 + y_1$ has $\theta = 0$ but $g_1(x) = x \ne 0$ almost surely. -/
theorem nonDegenerate_abs_var_diverges_witness :
    let h₁ : (Fin 2 → ℝ) → ℝ := fun y ↦ 1 + rademacherPairProd y
    let h₂ : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
    (IsSymmetricKernel h₁ ∧ MemLp h₁ 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) ∧
      uStatMean rademacherMeasure h₁ = 1 ∧ (∀ x : ℝ, uStatProj1 rademacherMeasure h₁ x = 0) ∧
      Tendsto (fun n : ℕ ↦ ∫ x : Fin n → ℝ, ((n : ℝ) * orderedUStatistic h₁ x) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure)) atTop atTop) ∧
    (IsSymmetricKernel h₂ ∧ MemLp h₂ 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) ∧
      uStatMean rademacherMeasure h₂ = 0 ∧ (∀ x : ℝ, uStatProj1 rademacherMeasure h₂ x = x) ∧
      ¬ (uStatProj1 rademacherMeasure h₂ =ᵐ[rademacherMeasure] 0) ∧
      Tendsto (fun n : ℕ ↦ ∫ x : Fin n → ℝ, ((n : ℝ) * orderedUStatistic h₂ x) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure)) atTop atTop) := by
  intro h₁ h₂
  have h1_sym : IsSymmetricKernel h₁ := fun e y ↦ by
    simp only [h₁, isSymmetricStatistic_rademacherPairProd y e]
  have h1_mem : MemLp h₁ 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) :=
    (memLp_const 1).add memLp_rademacherPairProd
  have h1_mean : uStatMean rademacherMeasure h₁ = 1 := by
    rw [uStatMean_def, integral_add (integrable_const 1)
      (memLp_rademacherPairProd.integrable one_le_two), integral_const, probReal_univ, one_smul,
      ← uStatMean_def, uStatMean_rademacherPairProd, add_zero]
  have h1_proj (x : ℝ) : uStatProj1 rademacherMeasure h₁ x = 0 := by
    rw [uStatProj1_eq_integral_finCons, h1_mean]
    simp_rw [h₁, rademacherPairProd_apply, Fin.cons_zero, Fin.cons_one]
    rw [integral_add (integrable_const 1) ((integrable_eval_rademacher (0 : Fin 1)).const_mul x),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_eval_rademacher (0 : Fin 1), mul_zero, add_zero, sub_self]
  have h1_div : Tendsto (fun n : ℕ ↦ ∫ x : Fin n → ℝ, ((n : ℝ) * orderedUStatistic h₁ x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with n hn
    let Pn := Measure.pi fun _ : Fin n ↦ rademacherMeasure
    have hv := variance_nonneg (fun x : Fin n → ℝ ↦ (n : ℝ) * orderedUStatistic h₁ x) Pn
    rw [variance_eq_sub ((memLp_two_orderedUStatistic_pi rademacherMeasure h1_mem).const_mul _),
      integral_const_mul, integral_orderedUStatistic_pi ⟨⟨Fin.castLE hn, Fin.castLE_injective hn⟩⟩
        rademacherMeasure (h1_mem.integrable one_le_two), ← uStatMean_def, h1_mean, mul_one] at hv
    simpa only [Function.comp_apply, Pi.pow_apply, sub_nonneg] using hv
  have h2_sym : IsSymmetricKernel h₂ := fun e y ↦ by
    dsimp only [h₂]; rcases perm_finTwo_eq_id_or_swap e with rfl | rfl <;> simp [add_comm]
  have h2_mem : MemLp h₂ 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) :=
    (memLp_id_rademacher.comp_measurePreserving (measurePreserving_eval _ 0)).add
      (memLp_id_rademacher.comp_measurePreserving (measurePreserving_eval _ 1))
  have h2_mean : uStatMean rademacherMeasure h₂ = 0 := by
    rw [uStatMean_def]; simp_rw [h₂]
    rw [integral_add (integrable_eval_rademacher 0) (integrable_eval_rademacher 1)]
    simp [integral_eval_rademacher]
  have h2_proj (x : ℝ) : uStatProj1 rademacherMeasure h₂ x = x := by
    rw [uStatProj1_eq_integral_finCons, h2_mean, sub_zero]
    simp_rw [h₂, Fin.cons_zero, Fin.cons_one]
    rw [integral_add (integrable_const x) (integrable_eval_rademacher (0 : Fin 1)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_eval_rademacher 0, add_zero]
  have h2_not_ae : ¬ (uStatProj1 rademacherMeasure h₂ =ᵐ[rademacherMeasure] 0) := fun hae ↦ by
    have h0 : ∫ x, (uStatProj1 rademacherMeasure h₂ x) ^ 2 ∂rademacherMeasure = 0 :=
      (integral_congr_ae (hae.mono fun x hx ↦ by simp [hx])).trans (integral_zero ℝ ℝ)
    linarith [(by simp [h2_proj] :
      ∫ x, (uStatProj1 rademacherMeasure h₂ x) ^ 2 ∂rademacherMeasure = 1)]
  have h2_div : Tendsto (fun n : ℕ ↦ ∫ x : Fin n → ℝ, ((n : ℝ) * orderedUStatistic h₂ x) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    filter_upwards [eventually_ge_atTop 2] with n hn
    let Pn := Measure.pi fun _ : Fin n ↦ rademacherMeasure
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hn1 := cast_sub_one_ne_zero hn
    have hU_eq (x : Fin n → ℝ) : (n : ℝ) * orderedUStatistic h₂ x = 2 * ∑ i : Fin n, x i := by
      let S_off : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      let E : S_off ≃ (Fin 2 ↪ Fin n) :=
        (Equiv.subtypeEquivRight fun p ↦ by simp [S_off]).trans (finTwoEmbEquivNe n)
      have hsum_e0 : ∑ e : Fin 2 ↪ Fin n, x (e 0) = ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, x i := by
        rw [← Equiv.sum_comp E (fun e ↦ x (e 0)),
          show (∑ p : S_off, x (E p 0)) = ∑ p : S_off, x p.1.1 from rfl,
          Finset.sum_coe_sort S_off (fun p ↦ x p.1), Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [← Finset.sum_filter, show ∀ i : Fin n, (Finset.univ.filter (i ≠ ·)) =
            Finset.univ.erase i from fun i ↦ by ext j; simp [ne_comm], Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      have hsum_e1 : ∑ e : Fin 2 ↪ Fin n, x (e 1) = ∑ e : Fin 2 ↪ Fin n, x (e 0) := by
        let swapE : (Fin 2 ↪ Fin n) ≃ (Fin 2 ↪ Fin n) :=
          ⟨fun e ↦ (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans e,
           fun e ↦ (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans e,
           fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp, fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp⟩
        rw [← Equiv.sum_comp swapE (fun e ↦ x (e 0))]
        exact Finset.sum_congr rfl fun e _ ↦ by simp [swapE]
      rw [orderedUStatistic_def, smul_eq_mul, card_finTwo_emb_cast (by omega : 1 ≤ n)]
      simp_rw [h₂, Function.comp_apply, Finset.sum_add_distrib, hsum_e1, hsum_e0,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn0, hn1]; ring
    have hsum_int : ∫ x : Fin n → ℝ, (∑ i : Fin n, x i) ^ 2 ∂Pn = (n : ℝ) := by
      have hmem_sum : MemLp (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) 2 Pn :=
        memLp_finsetSum Finset.univ fun i _ ↦
          memLp_id_rademacher.comp_measurePreserving (measurePreserving_eval _ i)
      have hmean_sum : ∫ x : Fin n → ℝ, ∑ i : Fin n, x i ∂Pn = 0 := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_rademacher i]
        simp [integral_eval_rademacher]
      have hvar := variance_sum_pi (fun _ : Fin n ↦ memLp_id_rademacher)
      have hvar_eq : (∑ i : Fin n, fun ω : Fin n → ℝ ↦ id (ω i)) =
          fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i := funext fun _ ↦ Finset.sum_apply _ _ _
      rw [hvar_eq, variance_of_integral_eq_zero hmem_sum.aemeasurable hmean_sum] at hvar
      exact hvar.trans (by simp [variance_id_rademacherMeasure])
    change 4 * (n : ℝ) ≤ ∫ x : Fin n → ℝ, ((n : ℝ) * orderedUStatistic h₂ x) ^ 2 ∂Pn
    simp_rw [hU_eq, mul_pow, integral_const_mul, hsum_int]; norm_num
  exact ⟨⟨h1_sym, h1_mem, h1_mean, h1_proj, h1_div⟩,
    ⟨h2_sym, h2_mem, h2_mean, h2_proj, h2_not_ae, h2_div⟩⟩

end Witnesses

end ProbabilityTheory
