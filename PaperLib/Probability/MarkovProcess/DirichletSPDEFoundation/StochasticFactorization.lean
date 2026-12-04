module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Da Prato–Zabczyk Deterministic and Stochastic Factorization Foundations

Unconditional proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the analytic Beta-reflection identity, deterministic semigroup Fubini factorization identity,
singular $L^p$ kernel moment bounds, singular cylindrical Hilbert–Schmidt moment bounds, and
path-law uniqueness for mild stochastic convolutions underlying Da Prato–Zabczyk's factorization
method:

1. **Euler Beta reflection identity for the fractional semigroup kernel**
   (`PaperLib.ProbabilityTheory.integral_rpow_sub_mul_rpow_eq_pi_div_sin`): for
   $\alpha \in (0, 1)$ and $s < t$,
   $$\int_s^t (t - r)^{\alpha - 1} (r - s)^{-\alpha}\,\mathrm{d}r = \frac{\pi}{\sin(\alpha \pi)}.$$
2. **Deterministic semigroup Fubini factorization and $L^p$ singular kernel estimate**
   (`PaperLib.ProbabilityTheory.integrableOn_rpow_factorizationOp_singular`,
   `PaperLib.ProbabilityTheory.factorizationOp_comp_semigroup_eq`): for $1 < p$,
   $1/p < \alpha < 1$, $\lambda \ge 0$, $T > 0$, and $f \in L^p((0, T); H)$,
   $g(r) = (G_{1 - \alpha, \lambda} f)(r)$ satisfies
   $$\int_0^T \|g(r)\|^p\,\mathrm{d}r \le
     \left(\frac{T^{1 - \alpha}}{1 - \alpha}\right)^p \int_0^T \|f(s)\|^p\,\mathrm{d}s < \infty$$
   and
   $$\frac{\sin(\alpha \pi)}{\pi} \bullet (G_{\alpha, \lambda} g)(t) = (G_{1, \lambda} f)(t)$$
   for every $t \in [0, T]$.
3. **Singular cylindrical Wiener integral moment bound and path-law uniqueness**
   (`PaperLib.ProbabilityTheory.integral_singular_semigroup_hilbertSchmidt_le`,
   `PaperLib.ProbabilityTheory.hasSamePathLaw_of_isMildStochasticConv`): under a spectral
   embedding `IsSpectralEmbedding b ev c η₀ ι e₀ M₀` with $\alpha \in (0, \eta_0 / 2)$,
   $\lambda \ge 0$, $T > 0$, and $p \ge 2$, explicit $r \in (0, 1)$ with $2\alpha + r < 1$ and
   $C > 0$ yield
   $$\int_0^t (t - s)^{-2\alpha} \sum_{k=0}^\infty
     \bigl\|e^{-\lambda(t - s)} S(t - s) (\Phi_s(\omega) e_{0,k})\bigr\|^2\,\mathrm{d}s \le
     C \cdot \frac{t^{1 - 2\alpha - r}}{1 - 2\alpha - r} \cdot M_\Phi(\omega)^2$$
   and $L^p$ integrability over $\omega$ when $\mathbb{E}[M_\Phi^p] < \infty$, together with
   pathwise indistinguishability and equality of `pathLaw` and `pathLawOn T` for any two mild
   stochastic convolutions of the same integrand.

## Main results

- `PaperLib.ProbabilityTheory.integral_rpow_sub_mul_rpow_eq_pi_div_sin`
- `PaperLib.ProbabilityTheory.factorizationOp_one_eq`
- `PaperLib.ProbabilityTheory.aestronglyMeasurable_factorizationOp`
- `PaperLib.ProbabilityTheory.integrableOn_rpow_factorizationOp_singular`
- `PaperLib.ProbabilityTheory.factorizationOp_comp_semigroup_eq`
- `PaperLib.ProbabilityTheory.integral_singular_semigroup_hilbertSchmidt_le`
- `PaperLib.ProbabilityTheory.hasSamePathLaw_of_isMildStochasticConv`

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 5, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Euler Beta Reflection Formula for the Fractional Semigroup Kernel -/

section BetaReflectionKernel

private lemma integrableOn_rpow_sub_mul_rpow {α s t : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hst : s < t) :
    IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * (r - s) ^ (-α)) (Ioo s t) volume := by
  let m : ℝ := (s + t) / 2
  have hsm : s < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  have h1 : IntervalIntegrable (fun r ↦ (t - r) ^ (α - 1) * (r - s) ^ (-α)) volume s m := by
    have hr : IntervalIntegrable (fun r ↦ (r - s) ^ (-α)) volume s m := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - s)
        (by linarith [hα.2] : -1 < -α)).comp_sub_right s
      simpa [zero_add, sub_add_cancel] using h0
    have hc : ContinuousOn (fun r ↦ (t - r) ^ (α - 1)) (uIcc s m) := by
      rw [uIcc_of_le hsm.le]
      exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun r hr ↦
        Or.inl (by linarith [hr.2] : t - r ≠ 0)
    exact hr.continuousOn_mul hc
  have h2 : IntervalIntegrable (fun r ↦ (t - r) ^ (α - 1) * (r - s) ^ (-α)) volume m t := by
    have hl : IntervalIntegrable (fun r ↦ (t - r) ^ (α - 1)) volume m t := by
      have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
        (by linarith [hα.1] : -1 < α - 1)).comp_sub_left t).symm
      simpa [sub_sub_cancel, sub_zero] using h0
    have hc : ContinuousOn (fun r ↦ (r - s) ^ (-α)) (uIcc m t) := by
      rw [uIcc_of_le hmt.le]
      exact (continuous_id.sub continuous_const).continuousOn.rpow_const fun r hr ↦
        Or.inl (by linarith [hr.1] : r - s ≠ 0)
    exact hl.mul_continuousOn hc
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp (h1.trans h2)).mono_set
    Ioo_subset_Ioc_self

/-- Euler Beta reflection formula for the fractional semigroup kernel: for $\alpha \in (0, 1)$ and
any $s < t$,
$\int_s^t (t - r)^{\alpha - 1} (r - s)^{-\alpha}\,\mathrm{d}r = \pi / \sin(\alpha \pi)$. -/
theorem integral_rpow_sub_mul_rpow_eq_pi_div_sin {α s t : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hst : s < t) :
    ∫ r in Ioo s t, (t - r) ^ (α - 1) * (r - s) ^ (-α) =
      Real.pi / Real.sin (α * Real.pi) := by
  let a : ℝ := t - s
  have ha : 0 < a := sub_pos.mpr hst
  have hu : 0 < ((1 : ℂ) - (α : ℂ)).re := by
    simpa [Complex.sub_re, Complex.one_re, Complex.ofReal_re] using sub_pos.mpr hα.2
  have hv : 0 < (α : ℂ).re := by simpa [Complex.ofReal_re] using hα.1
  have hbeta := Complex.betaIntegral_scaled ((1 : ℂ) - (α : ℂ)) (α : ℂ) ha
  have hrhs : ((a : ℂ) ^ (((1 : ℂ) - (α : ℂ)) + (α : ℂ) - 1) *
      Complex.betaIntegral ((1 : ℂ) - (α : ℂ)) (α : ℂ)) =
      ((Real.pi / Real.sin (α * Real.pi) : ℝ) : ℂ) := by
    have hexp0 : ((1 : ℂ) - (α : ℂ)) + (α : ℂ) - 1 = 0 := by ring
    have hexp1 : ((1 : ℂ) - (α : ℂ)) + (α : ℂ) = 1 := by ring
    rw [hexp0, Complex.cpow_zero, one_mul, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv,
      hexp1, Complex.Gamma_one, div_one, mul_comm, Complex.Gamma_mul_Gamma_one_sub (α : ℂ)]
    push_cast
    rw [mul_comm (α : ℂ) (Real.pi : ℂ)]
  have hlhs : (∫ x in (0 : ℝ)..a,
      (x : ℂ) ^ (((1 : ℂ) - (α : ℂ)) - 1) * ((a : ℂ) - (x : ℂ)) ^ ((α : ℂ) - 1)) =
      ((∫ x in (0 : ℝ)..a, (a - x) ^ (α - 1) * x ^ (-α) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∈ Ioc (0 : ℝ) a →
        (x : ℂ) ^ (((1 : ℂ) - (α : ℂ)) - 1) * ((a : ℂ) - (x : ℂ)) ^ ((α : ℂ) - 1) =
          (((a - x) ^ (α - 1) * x ^ (-α) : ℝ) : ℂ) := by
      filter_upwards with x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hax0 : 0 ≤ a - x := sub_nonneg.mpr hx.2
      rw [show ((1 : ℂ) - (α : ℂ)) - 1 = ((-α : ℝ) : ℂ) by push_cast; ring,
        show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx0 (-α), ← Complex.ofReal_sub a x,
        ← Complex.ofReal_cpow hax0 (α - 1)]
      push_cast
      ring
    simpa [intervalIntegrable_iff, uIoc_of_le ha.le] using hae
  have h0a : ∫ x in (0 : ℝ)..a, (a - x) ^ (α - 1) * x ^ (-α) =
      Real.pi / Real.sin (α * Real.pi) :=
    Complex.ofReal_inj.mp (hlhs.symm.trans (hbeta.trans hrhs))
  have hst_int : ∫ r in s..t, (t - r) ^ (α - 1) * (r - s) ^ (-α) =
      Real.pi / Real.sin (α * Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_sub_right (a := s) (b := t)
      (fun x : ℝ ↦ (a - x) ^ (α - 1) * x ^ (-α)) s
    rw [sub_self, show t - s = a from rfl, h0a] at hcomp
    have hsub_eq : (fun r : ℝ ↦ (t - r) ^ (α - 1) * (r - s) ^ (-α)) =
        fun r : ℝ ↦ (a - (r - s)) ^ (α - 1) * (r - s) ^ (-α) := by
      ext r; dsimp [a]; rw [show t - s - (r - s) = t - r by ring]
    rw [hsub_eq]
    exact hcomp
  rwa [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at hst_int

end BetaReflectionKernel

/-! ### 2. Deterministic Semigroup Fubini Factorization and $L^p$ Kernel Estimate -/

section DeterministicFactorization

/-- At $\alpha = 1$, `factorizationOp b ev hev 1 lam f t` reduces to the damped semigroup
convolution $\int_0^t e^{-\lambda(t - s)} S(t - s) f(s)\,\mathrm{d}s$. -/
@[simp]
theorem factorizationOp_one_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (lam : ℝ) (f : ℝ → H) (t : ℝ) :
    factorizationOp b ev hev 1 lam f t =
      ∫ s in Ioo 0 t, Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s) := by
  simp [factorizationOp_apply]

private lemma aestronglyMeasurable_spectralSemigroupOp_comp
    {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {u : X → ℝ} (hu : Measurable u) {g : X → H} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ b.spectralSemigroupOp ev hev (u x) (g x)) μ := by
  let G : ℕ → X → H := fun N x ↦
    ∑ k ∈ Finset.range N, (Real.exp (-ev k * max (u x) 0) * b.repr (g x) k) • b k
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦ ?_) ?_
  · rw [show G N = ∑ k ∈ Finset.range N, fun x ↦
        (Real.exp (-ev k * max (u x) 0) * b.repr (g x) k) • b k by ext x; simp [G]]
    refine Finset.aestronglyMeasurable_sum (M := H) (Finset.range N) fun k _ ↦ ?_
    have hexp : AEStronglyMeasurable (fun x ↦ Real.exp (-ev k * max (u x) 0)) μ :=
      (by fun_prop : Measurable fun x ↦ Real.exp (-ev k * max (u x) 0)).aestronglyMeasurable
    have hcoord : AEStronglyMeasurable (fun x ↦ b.repr (g x) k) μ := by
      have hlin : (fun x ↦ b.repr (g x) k) = fun x ↦ innerSL ℝ (b k) (g x) := by
        ext x; rw [innerSL_apply_apply, b.repr_apply_apply]
      rw [hlin]
      exact (innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable hg
    exact (hexp.mul hcoord).smul aestronglyMeasurable_const
  · refine Eventually.of_forall fun x ↦ ?_
    have hgal : ∀ N : ℕ,
        G N x = b.galerkinProj N (b.spectralSemigroupOp ev hev (u x) (g x)) := fun N ↦ by
      rw [b.galerkinProj_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [b.repr_spectralSemigroupOp]
    simp_rw [hgal]
    exact b.tendsto_galerkinProj _

/-- Strong measurability of `factorizationOp b ev hev η lam f` on `(0, T)` whenever `f` is
strongly measurable on `(0, T)`. -/
theorem aestronglyMeasurable_factorizationOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (η lam T : ℝ) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (factorizationOp b ev hev η lam f) (volume.restrict (Ioo 0 T)) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have hsg : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (η - 1) • (Real.exp (-lam * (q.1 - q.2)) •
        b.spectralSemigroupOp ev hev (q.1 - q.2) (f q.2)))
      (μT.prod μT) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (η - 1)) (μT.prod μT) :=
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (η - 1)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Real.exp (-lam * (q.1 - q.2)))
        (μT.prod μT) :=
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦ Real.exp (-lam * (q.1 - q.2))).aestronglyMeasurable
    have h3 : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ b.spectralSemigroupOp ev hev (q.1 - q.2) (f q.2)) (μT.prod μT) :=
      aestronglyMeasurable_spectralSemigroupOp_comp b hev (measurable_fst.sub measurable_snd)
        (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact h1.smul (h2.smul h3)
  let F : ℝ × ℝ → H := Set.indicator {q : ℝ × ℝ | q.2 < q.1} fun q ↦
    (q.1 - q.2) ^ (η - 1) • (Real.exp (-lam * (q.1 - q.2)) •
      b.spectralSemigroupOp ev hev (q.1 - q.2) (f q.2))
  have hF : AEStronglyMeasurable F (μT.prod μT) :=
    hsg.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hint_meas : AEStronglyMeasurable (fun r : ℝ ↦ ∫ s, F (r, s) ∂μT) μT :=
    hF.integral_prod_right'
  refine hint_meas.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hsub : Ioo 0 T ∩ Iio r = Ioo 0 r := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨⟨hs0, _⟩, hsr⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨⟨hs0, hsr.trans hr.2⟩, hsr⟩⟩
  have hslice : (fun s : ℝ ↦ F (r, s)) = Set.indicator (Iio r) fun s ↦
      (r - s) ^ (η - 1) • (Real.exp (-lam * (r - s)) •
        b.spectralSemigroupOp ev hev (r - s) (f s)) := by
    ext s
    by_cases hsr : s < r <;> simp [F, hsr]
  rw [factorizationOp_apply, hslice, setIntegral_indicator measurableSet_Iio, hsub]

private lemma integrableOn_rpow_sub_Ioo_neg_alpha {α r : ℝ} (hα : α < 1) (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ (r - s) ^ (-α)) (Ioo 0 r) volume ∧
      (∫ s in Ioo 0 r, (r - s) ^ (-α)) = r ^ (1 - α) / (1 - α) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  · have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
      (by linarith : -1 < -α)).comp_sub_left r).symm
    rw [sub_self, sub_zero] at h1
    refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp h1).mono_set
      Ioo_subset_Ioc_self, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_pos.le,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) r, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
      Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
      show -α + 1 = 1 - α by ring]

private lemma lintegral_rpow_sub_Ioo_le {α a b T : ℝ} (hα : α < 1) (ha : 0 ≤ a) (hb : b ≤ T) :
    (∫⁻ s in Ioo a b, ENNReal.ofReal ((b - s) ^ (-α))) ≤
      ENNReal.ofReal (T ^ (1 - α) / (1 - α)) := by
  by_cases hab : a ≤ b
  · have hsub : Ioo a b ⊆ Ioo 0 b := Ioo_subset_Ioo_left ha
    have hint := integrableOn_rpow_sub_Ioo_neg_alpha hα (ha.trans hab)
    have hle1 : (∫⁻ s in Ioo a b, ENNReal.ofReal ((b - s) ^ (-α))) ≤
        ∫⁻ s in Ioo 0 b, ENNReal.ofReal ((b - s) ^ (-α)) :=
      lintegral_mono_set hsub
    have heq : (∫⁻ s in Ioo 0 b, ENNReal.ofReal ((b - s) ^ (-α))) =
        ENNReal.ofReal (∫ s in Ioo 0 b, (b - s) ^ (-α)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
          Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)]
    rw [heq, hint.2] at hle1
    refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (ha.trans hab) hb (by linarith)) (by linarith)
  · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le

private lemma lintegral_rpow_sub_left_Ioo_le {α a b T : ℝ} (hα : α < 1) (ha : 0 ≤ a)
    (hb : b ≤ T) :
    (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ (-α))) ≤
      ENNReal.ofReal (T ^ (1 - α) / (1 - α)) := by
  by_cases hab : a < b
  · have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
      (by linarith : -1 < -α)).comp_sub_right a
    rw [zero_add, sub_add_cancel] at h1
    have hint : IntegrableOn (fun r ↦ (r - a) ^ (-α)) (Ioo a b) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp h1).mono_set Ioo_subset_Ioc_self
    have heq_real : ∫ r in Ioo a b, (r - a) ^ (-α) = (b - a) ^ (1 - α) / (1 - α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (-α)) a,
        sub_self, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
        Real.zero_rpow (by linarith : -α + 1 ≠ 0), sub_zero,
        show -α + 1 = 1 - α by ring]
    have heq : (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ (-α))) =
        ENNReal.ofReal (∫ r in Ioo a b, (r - a) ^ (-α)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _)]
    rw [heq, heq_real]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by linarith))
    exact Real.rpow_le_rpow (sub_nonneg.mpr hab.le) (by linarith) (by linarith)
  · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le

/-- Young-type $L^p$ bound for the singular factorization operator
$g(r) = \int_0^r (r - s)^{-\alpha} e^{-\lambda(r - s)} S(r - s) f(s)\,\mathrm{d}s$: for $1 < p$,
$\alpha \in (0, 1)$, $\lambda \ge 0$, $T > 0$, and $f \in L^p((0, T); H)$,
$\int_0^T \|g(r)\|^p\,\mathrm{d}r \le \bigl(\frac{T^{1 - \alpha}}{1 - \alpha}\bigr)^p
\int_0^T \|f(s)\|^p\,\mathrm{d}s < \infty$. -/
theorem integrableOn_rpow_factorizationOp_singular
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {α lam p T : ℝ} (hp : 1 < p) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hlam : 0 ≤ lam) (hT : 0 < T) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    IntegrableOn
      (fun r ↦ ‖factorizationOp b ev hev (1 - α) lam f r‖ ^ p) (Ioo 0 T) volume ∧
      ∫ r in Ioo 0 T, ‖factorizationOp b ev hev (1 - α) lam f r‖ ^ p ≤
        (T ^ (1 - α) / (1 - α)) ^ p * ∫ s in Ioo 0 T, ‖f s‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
  let g := factorizationOp b ev hev (1 - α) lam f
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) :=
    aestronglyMeasurable_factorizationOp b hev (1 - α) lam T hf_meas
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let K : ℝ≥0∞ := ENNReal.ofReal (T ^ (1 - α) / (1 - α))
  have hK_nn : 0 ≤ T ^ (1 - α) / (1 - α) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (by linarith [hα.2])
  let Φ : ℝ × ℝ → ℝ≥0∞ := Set.indicator {u : ℝ × ℝ | u.2 < u.1} fun u ↦
    ENNReal.ofReal ((u.1 - u.2) ^ (-α)) * ‖f u.2‖ₑ ^ p
  have hpt : ∀ r ∈ Ioo 0 T, ‖g r‖ₑ ^ p ≤ K ^ (p - 1) * ∫⁻ s in Ioo 0 T, Φ (r, s) := by
    intro r hr
    let μr : Measure ℝ := volume.restrict (Ioo 0 r)
    have hnorm_le : ‖g r‖ₑ ≤ ∫⁻ s, ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ ∂μr := by
      dsimp [g]
      rw [factorizationOp_apply, show (1 - α) - 1 = -α by ring]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hrs : 0 ≤ r - s := sub_nonneg.mpr hs.2.le
      rw [eNorm_smul, eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hrs _),
        Real.eNorm_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hexp : ENNReal.ofReal (Real.exp (-lam * (r - s))) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hsg : ‖b.spectralSemigroupOp ev hev (r - s) (f s)‖ₑ ≤ ‖f s‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [one_mul] using
          (ContinuousLinearMap.le_opNorm _ (f s)).trans
            (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev (r - s))
              (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_right hexp bot_le).trans (by simpa using hsg)
    have hsplit : (fun s : ℝ ↦ ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ) =
        fun s : ℝ ↦ (ENNReal.ofReal ((r - s) ^ (-α))) ^ (1 / q) *
          ((ENNReal.ofReal ((r - s) ^ (-α))) ^ (1 / p) * ‖f s‖ₑ) := by
      ext s
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) (by positivity) (by positivity),
        ← h1p, sub_add_cancel, ENNReal.rpow_one]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μr hpq.symm
      (f := fun s ↦ (ENNReal.ofReal ((r - s) ^ (-α))) ^ (1 / q))
      (g := fun s ↦ (ENNReal.ofReal ((r - s) ^ (-α))) ^ (1 / p) * ‖f s‖ₑ)
      (Measurable.aemeasurable (by fun_prop))
      ((Measurable.aemeasurable (by fun_prop)).mul
        (hf_meas.mono_set (Ioo_subset_Ioo_right hr.2.le)).eNorm)
    have hf_pow : (fun s : ℝ ↦ ((ENNReal.ofReal ((r - s) ^ (-α))) ^ (1 / q)) ^ q) =
        fun s : ℝ ↦ ENNReal.ofReal ((r - s) ^ (-α)) := by
      ext s; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have hg_pow : (fun s : ℝ ↦ ((ENNReal.ofReal ((r - s) ^ (-α))) ^ (1 / p) * ‖f s‖ₑ) ^ p) =
        fun s : ℝ ↦ ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ ^ p := by
      ext s
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hf_pow, hg_pow] at hhold
    rw [hsplit] at hnorm_le
    have hpow := ENNReal.rpow_le_rpow (hnorm_le.trans hhold) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div,
      show p / q = p - 1 by dsimp [q]; field_simp [hp0.ne', hp1.ne']] at hpow
    have hker : (∫⁻ s, ENNReal.ofReal ((r - s) ^ (-α)) ∂μr) ^ (p - 1) ≤ K ^ (p - 1) :=
      ENNReal.rpow_le_rpow
        (lintegral_rpow_sub_Ioo_le hα.2 (ha := le_rfl) (hb := hr.2.le)) hp1.le
    have hsub_eq : Iio r ∩ Ioo 0 T = Ioo 0 r := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨hsr, ⟨hs0, _⟩⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨hsr, ⟨hs0, hsr.trans hr.2⟩⟩⟩
    have htail_eq : (∫⁻ s, ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ ^ p ∂μr) =
        ∫⁻ s in Ioo 0 T, Φ (r, s) := by
      have hind : (fun s : ℝ ↦ Φ (r, s)) =
          Set.indicator (Iio r) fun s ↦ ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ ^ p := by
        ext s; by_cases hsr : s < r <;> simp [Φ, hsr]
      rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        hsub_eq]
    rw [htail_eq] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right hker bot_le)
  have hΦ_meas : AEMeasurable Φ (μT.prod μT) := by
    have h1 : AEMeasurable (fun u : ℝ × ℝ ↦ ENNReal.ofReal ((u.1 - u.2) ^ (-α))) (μT.prod μT) :=
      (by fun_prop : Measurable fun u : ℝ × ℝ ↦ ENNReal.ofReal ((u.1 - u.2) ^ (-α))).aemeasurable
    have h2 : AEMeasurable (fun u : ℝ × ℝ ↦ ‖f u.2‖ₑ ^ p) (μT.prod μT) :=
      (hf_meas.eNorm.pow_const p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.mul h2).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hswap : (∫⁻ r in Ioo 0 T, ∫⁻ s in Ioo 0 T, Φ (r, s)) ≤
      K * ∫⁻ s in Ioo 0 T, ‖f s‖ₑ ^ p := by
    rw [show (∫⁻ r in Ioo 0 T, ∫⁻ s in Ioo 0 T, Φ (r, s)) =
        ∫⁻ z, Φ z ∂(μT.prod μT) from (lintegral_prod Φ hΦ_meas).symm,
      lintegral_prod_symm Φ hΦ_meas]
    have hinner : ∀ s ∈ Ioo 0 T, (∫⁻ r, Φ (r, s) ∂μT) ≤ K * ‖f s‖ₑ ^ p := fun s hs ↦ by
      have hind : (fun r : ℝ ↦ Φ (r, s)) =
          Set.indicator (Ioi s) fun r ↦ ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ ^ p := by
        ext r; by_cases hsr : s < r <;> simp [Φ, hsr]
      have hsub_eq : Ioi s ∩ Ioo 0 T = Ioo s T := by
        ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨hsr, ⟨_, hrT⟩⟩ ↦ ⟨hsr, hrT⟩, fun ⟨hsr, hrT⟩ ↦ ⟨hsr, ⟨hs.1.trans hsr, hrT⟩⟩⟩
      rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hsub_eq, lintegral_mul_const' (‖f s‖ₑ ^ p) _
          (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)]
      exact mul_le_mul_of_nonneg_right (lintegral_rpow_sub_left_Ioo_le hα.2 hs.1.le le_rfl) bot_le
    calc ∫⁻ s, ∫⁻ r, Φ (r, s) ∂μT ∂μT
        ≤ ∫⁻ s in Ioo 0 T, K * ‖f s‖ₑ ^ p :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hinner)
      _ = K * ∫⁻ s in Ioo 0 T, ‖f s‖ₑ ^ p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hmain_enn : (∫⁻ r in Ioo 0 T, ‖g r‖ₑ ^ p) ≤
      ENNReal.ofReal ((T ^ (1 - α) / (1 - α)) ^ p * ∫ s in Ioo 0 T, ‖f s‖ ^ p) := by
    have hf_eq : (∫⁻ s in Ioo 0 T, ‖f s‖ₑ ^ p) = ENNReal.ofReal (∫ s in Ioo 0 T, ‖f s‖ ^ p) := by
      refine (lintegral_congr fun s ↦ ?_).trans (ofReal_integral_eq_lintegral_ofReal hf_lp
        (Eventually.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg (f s)) _)).symm
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f s)) hp0.le]
    have hK_eq : K ^ (p - 1) * K = ENNReal.ofReal ((T ^ (1 - α) / (1 - α)) ^ p) := by
      have hp_eq : (p - 1) + 1 = p := by ring
      calc K ^ (p - 1) * K
          = K ^ (p - 1) * K ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = K ^ ((p - 1) + 1) :=
            (ENNReal.rpow_add_of_nonneg (p - 1) 1 hp1.le zero_le_one).symm
        _ = K ^ p := by rw [hp_eq]
        _ = ENNReal.ofReal ((T ^ (1 - α) / (1 - α)) ^ p) := by
            dsimp [K]; exact ENNReal.ofReal_rpow_of_nonneg hK_nn hp0.le
    have hK_ne_top : K ^ (p - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp1.le ENNReal.ofReal_ne_top
    calc ∫⁻ r in Ioo 0 T, ‖g r‖ₑ ^ p
        ≤ ∫⁻ r in Ioo 0 T, K ^ (p - 1) * ∫⁻ s in Ioo 0 T, Φ (r, s) :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt)
      _ = K ^ (p - 1) * ∫⁻ r in Ioo 0 T, ∫⁻ s in Ioo 0 T, Φ (r, s) :=
          lintegral_const_mul' _ _ hK_ne_top
      _ ≤ K ^ (p - 1) * (K * ∫⁻ s in Ioo 0 T, ‖f s‖ₑ ^ p) :=
          mul_le_mul_of_nonneg_left hswap bot_le
      _ = (K ^ (p - 1) * K) * ∫⁻ s in Ioo 0 T, ‖f s‖ₑ ^ p := by rw [mul_assoc]
      _ = ENNReal.ofReal ((T ^ (1 - α) / (1 - α)) ^ p) *
            ENNReal.ofReal (∫ s in Ioo 0 T, ‖f s‖ ^ p) := by rw [hK_eq, hf_eq]
      _ = ENNReal.ofReal ((T ^ (1 - α) / (1 - α)) ^ p * ∫ s in Ioo 0 T, ‖f s‖ ^ p) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hK_nn p)).symm
  have hg_int : IntegrableOn (fun r ↦ ‖g r‖ ^ p) (Ioo 0 T) volume := by
    refine ⟨(Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hg_meas.norm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ r in Ioo 0 T, ‖‖g r‖ ^ p‖ₑ) = ∫⁻ r in Ioo 0 T, ‖g r‖ₑ ^ p :=
      lintegral_congr fun r ↦ by
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg (g r)) _),
          ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g r)) hp0.le]
    rw [heq]
    exact hmain_enn.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hK_nn p)
    (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (norm_nonneg (f s)) _)),
    ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun r ↦ Real.rpow_nonneg (norm_nonneg (g r)) _)]
  refine (lintegral_mono fun r ↦ ?_).trans hmain_enn
  rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g r)) hp0.le]

private lemma integrableOn_of_integrableOn_rpow_Ioo {H : Type*} [NormedAddCommGroup H]
    {p T t : ℝ} (hp : 1 < p) (htT : t ≤ T) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume) :
    IntegrableOn f (Ioo 0 t) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  have _ : IsFiniteMeasure μt := ⟨by simp⟩
  have hmem : MemLp f (ENNReal.ofReal p) μt := by
    rw [← integrable_norm_rpow_iff (hf_meas.mono_set hsub) (by positivity) (by simp),
      ENNReal.toReal_ofReal hp0.le]
    exact hf_lp.mono_set hsub
  exact hmem.integrable (by simp [hp.le])

private lemma integrableOn_rpow_sub_mul_norm_Ioo {a p T t : ℝ} (hp : 1 < p)
    (ha : -(1 - 1 / p) < a) (ht0 : 0 ≤ t) (htT : t ≤ T) {g : ℝ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_lp : IntegrableOn (fun s ↦ (g s) ^ p) (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ (t - s) ^ a * g s) (Ioo 0 t) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
  have haq : -1 < a * q := by
    have h1 : -(1 - 1 / p) * q = -1 := by rw [neg_mul, h1p, one_div, inv_mul_cancel₀ hq0.ne']
    nlinarith [mul_lt_mul_of_pos_right ha hq0]
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right htT
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)).mul (hg_meas.mono_set hsub), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ s, ‖(t - s) ^ a * g s‖ₑ ∂μt) = ∫⁻ s, ‖(t - s) ^ a‖ₑ * ‖g s‖ₑ ∂μt :=
    lintegral_congr fun s ↦ eNorm_mul _ _
  rw [heq]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μt hpq.symm
    (f := fun s ↦ ‖(t - s) ^ a‖ₑ) (g := fun s ↦ ‖g s‖ₑ)
    (Measurable.aemeasurable (by fun_prop)) (hg_meas.mono_set hsub).eNorm
  refine hhold.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hk :=
      (integrableOn_rpow_sub_Ioo_neg_alpha (by linarith : -a * q < 1) ht0).1.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hk
    refine (lintegral_congr_ae ?_).trans_lt hk |>.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨_, hst⟩
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
    rw [show -(-a * q) = a * q by ring, Real.eNorm_of_nonneg (Real.rpow_nonneg hts _),
      Real.eNorm_of_nonneg (Real.rpow_nonneg hts _), Real.rpow_mul hts,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hts _) hq0.le]
  · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hgl := (hg_lp.mono_set hsub).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hgl
    refine (lintegral_congr_ae ?_).trans_lt hgl |>.ne
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    rw [Real.eNorm_of_nonneg (hg_nn s), Real.eNorm_of_nonneg (Real.rpow_nonneg (hg_nn s) _),
      ← ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hp0.le]

/-- Deterministic semigroup Fubini factorization identity (Da Prato–Zabczyk): for $1 < p$,
$1/p < \alpha < 1$, $\lambda \ge 0$, $T > 0$, and $f \in L^p((0, T); H)$, letting
$g = G_{1 - \alpha, \lambda} f$, we have
$$\frac{\sin(\alpha \pi)}{\pi} \bullet (G_{\alpha, \lambda} g)(t) = (G_{1, \lambda} f)(t)$$
for every $t \in [0, T]$. -/
theorem factorizationOp_comp_semigroup_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {α lam p T : ℝ} (hp : 1 < p) (hα_low : 1 / p < α) (hα_high : α < 1)
    (hlam : 0 ≤ lam) (hT : 0 < T) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_lp : IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (Real.sin (α * Real.pi) / Real.pi) •
      factorizationOp b ev hev α lam (factorizationOp b ev hev (1 - α) lam f) t =
      factorizationOp b ev hev 1 lam f t := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hα_pos : 0 < α := lt_trans (one_div_pos.mpr hp0) hα_low
    have hα_mem : α ∈ Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_high⟩
    let g := factorizationOp b ev hev (1 - α) lam f
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) :=
      aestronglyMeasurable_factorizationOp b hev (1 - α) lam T hf_meas
    have hg_lp : IntegrableOn (fun r ↦ ‖g r‖ ^ p) (Ioo 0 T) volume :=
      (integrableOn_rpow_factorizationOp_singular b hev hp hα_mem hlam hT hf_meas hf_lp).1
    have _ : IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * ‖g r‖) (Ioo 0 t) volume :=
      integrableOn_rpow_sub_mul_norm_Ioo hp (by linarith) ht.1 ht.2 (fun r ↦ norm_nonneg (g r))
        hg_meas.norm hg_lp
    let μt : Measure ℝ := volume.restrict (Ioo 0 t)
    have hf_int_t : IntegrableOn f (Ioo 0 t) volume :=
      integrableOn_of_integrableOn_rpow_Ioo hp ht.2 hf_meas hf_lp
    have hae_inner_int : ∀ᵐ r ∂μt, IntegrableOn (fun s ↦ (r - s) ^ (-α) •
        (Real.exp (-lam * (r - s)) • b.spectralSemigroupOp ev hev (r - s) (f s)))
        (Ioo 0 r) volume := by
      let Φ : ℝ × ℝ → ℝ≥0∞ := Set.indicator {q : ℝ × ℝ | q.2 < q.1} fun q ↦
        ENNReal.ofReal ((q.1 - q.2) ^ (-α)) * ‖f q.2‖ₑ
      have hΦ_meas : AEMeasurable Φ (μt.prod μt) := by
        have h1 : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - q.2) ^ (-α)))
            (μt.prod μt) :=
          (by fun_prop : Measurable fun q : ℝ × ℝ ↦
            ENNReal.ofReal ((q.1 - q.2) ^ (-α))).aemeasurable
        have h2 : AEMeasurable (fun q : ℝ × ℝ ↦ ‖f q.2‖ₑ) (μt.prod μt) :=
          (hf_meas.mono_set (Ioo_subset_Ioo_right ht.2)).eNorm.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        exact (h1.mul h2).indicator (measurableSet_lt measurable_snd measurable_fst)
      let H_en : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ s, Φ (r, s) ∂μt
      have hH_meas : AEMeasurable H_en μt := hΦ_meas.lintegral_prod_right'
      have hH_slice : ∀ r ∈ Ioo 0 t,
          H_en r = ∫⁻ s in Ioo 0 r, ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ := fun r hr ↦ by
        have hind : (fun s : ℝ ↦ Φ (r, s)) =
            Set.indicator (Iio r) fun s ↦ ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ := by
          ext s; by_cases hsr : s < r <;> simp [Φ, hsr]
        have hsub : Iio r ∩ Ioo 0 t = Ioo 0 r := by
          ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
          exact ⟨fun ⟨hsr, ⟨hs0, _⟩⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨hsr, ⟨hs0, hsr.trans hr.2⟩⟩⟩
        dsimp [H_en]
        rw [hind, lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, hsub]
      have hH_fin : ∫⁻ r in Ioo 0 t, H_en r < ⊤ := by
        dsimp [H_en]
        rw [← lintegral_prod Φ hΦ_meas, lintegral_prod_symm Φ hΦ_meas]
        have hinner : ∀ s ∈ Ioo 0 t,
            (∫⁻ r, Φ (r, s) ∂μt) ≤ ENNReal.ofReal (t ^ (1 - α) / (1 - α)) * ‖f s‖ₑ := by
          intro s hs
          have hind : (fun r : ℝ ↦ Φ (r, s)) =
              Set.indicator (Ioi s) fun r ↦ ENNReal.ofReal ((r - s) ^ (-α)) * ‖f s‖ₑ := by
            ext r; by_cases hsr : s < r <;> simp [Φ, hsr]
          have hsub : Ioi s ∩ Ioo 0 t = Ioo s t := by
            ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
            exact ⟨fun ⟨hsr, ⟨_, hrt⟩⟩ ↦ ⟨hsr, hrt⟩, fun ⟨hsr, hrt⟩ ↦ ⟨hsr, ⟨hs.1.trans hsr, hrt⟩⟩⟩
          rw [hind, lintegral_indicator measurableSet_Ioi,
            Measure.restrict_restrict measurableSet_Ioi, hsub,
            lintegral_mul_const' (‖f s‖ₑ) _ eNorm_ne_top]
          exact mul_le_mul_of_nonneg_right (lintegral_rpow_sub_left_Ioo_le hα_high hs.1.le le_rfl)
            bot_le
        have hfin_f : ∫⁻ s in Ioo 0 t, ‖f s‖ₑ < ⊤ := by
          have h := hf_int_t.hasFiniteIntegral
          rwa [hasFiniteIntegral_iff_eNorm] at h
        calc ∫⁻ s, ∫⁻ r, Φ (r, s) ∂μt ∂μt
            ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (t ^ (1 - α) / (1 - α)) * ‖f s‖ₑ :=
              lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hinner)
          _ = ENNReal.ofReal (t ^ (1 - α) / (1 - α)) * ∫⁻ s in Ioo 0 t, ‖f s‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_f
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_lt_top' hH_meas hH_fin.ne] with
        r hr hr_lt
      refine ⟨?_, ?_⟩
      · have h1 : AEStronglyMeasurable (fun s : ℝ ↦ (r - s) ^ (-α)) (volume.restrict (Ioo 0 r)) :=
          (by fun_prop : Measurable fun s : ℝ ↦ (r - s) ^ (-α)).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-lam * (r - s)))
            (volume.restrict (Ioo 0 r)) :=
          (by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-lam * (r - s))).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun s : ℝ ↦ b.spectralSemigroupOp ev hev (r - s) (f s))
            (volume.restrict (Ioo 0 r)) :=
          aestronglyMeasurable_spectralSemigroupOp_comp b hev (measurable_const.sub measurable_id)
            (hf_meas.mono_set (Ioo_subset_Ioo_right (hr.2.le.trans ht.2)))
        exact h1.smul (h2.smul h3)
      · rw [hasFiniteIntegral_iff_eNorm]
        rw [hH_slice r hr] at hr_lt
        refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)).trans_lt
          hr_lt
        have hrs : 0 ≤ r - s := sub_nonneg.mpr hs.2.le
        rw [eNorm_smul, eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hrs _),
          Real.eNorm_of_nonneg (Real.exp_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have hexp : ENNReal.ofReal (Real.exp (-lam * (r - s))) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        have hsg : ‖b.spectralSemigroupOp ev hev (r - s) (f s)‖ₑ ≤ ‖f s‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa only [one_mul] using
            (ContinuousLinearMap.le_opNorm _ (f s)).trans
              (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev (r - s))
                (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_right hexp bot_le).trans (by simpa using hsg)
    let K : ℝ → ℝ → H := fun r s ↦
      if s < r then ((t - r) ^ (α - 1) * (r - s) ^ (-α)) •
        (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)) else 0
    have hK_int : Integrable (Function.uncurry K) (μt.prod μt) := by
      refine ⟨?_, ?_⟩
      · have hsc : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ (t - q.1) ^ (α - 1) * (q.1 - q.2) ^ (-α)) (μt.prod μt) :=
          (by fun_prop : Measurable fun q : ℝ × ℝ ↦
            (t - q.1) ^ (α - 1) * (q.1 - q.2) ^ (-α)).aestronglyMeasurable
        have hex : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ Real.exp (-lam * (t - q.2))) (μt.prod μt) :=
          (by fun_prop :
            Measurable fun q : ℝ × ℝ ↦ Real.exp (-lam * (t - q.2))).aestronglyMeasurable
        have hsg : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ b.spectralSemigroupOp ev hev (t - q.2) (f q.2)) (μt.prod μt) :=
          aestronglyMeasurable_spectralSemigroupOp_comp b hev (measurable_const.sub measurable_snd)
            ((hf_meas.mono_set (Ioo_subset_Ioo_right ht.2)).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
        exact ((hsc.smul (hex.smul hsg)).indicator
          (measurableSet_lt measurable_snd measurable_fst)).congr
          (Eventually.of_forall fun q ↦ by
            by_cases hq : q.2 < q.1
            · rw [Set.indicator_of_mem hq]; dsimp only [Function.uncurry, K]
              simp only [hq, ↓reduceIte]; rfl
            · rw [Set.indicator_of_notMem hq]; dsimp only [Function.uncurry, K]
              simp only [hq, ↓reduceIte])
      · rw [hasFiniteIntegral_iff_eNorm]
        let Φ : ℝ × ℝ → ℝ≥0∞ := Set.indicator {q : ℝ × ℝ | q.2 < q.1} fun q ↦
          ENNReal.ofReal ((t - q.1) ^ (α - 1) * (q.1 - q.2) ^ (-α)) * ‖f q.2‖ₑ
        have hΦ_meas : AEMeasurable Φ (μt.prod μt) := by
          have h1 : AEMeasurable
              (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((t - q.1) ^ (α - 1) * (q.1 - q.2) ^ (-α)))
              (μt.prod μt) :=
            (by fun_prop : Measurable fun q : ℝ × ℝ ↦
              ENNReal.ofReal ((t - q.1) ^ (α - 1) * (q.1 - q.2) ^ (-α))).aemeasurable
          have h2 : AEMeasurable (fun q : ℝ × ℝ ↦ ‖f q.2‖ₑ) (μt.prod μt) :=
            (hf_meas.mono_set (Ioo_subset_Ioo_right ht.2)).eNorm.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd
          exact (h1.mul h2).indicator (measurableSet_lt measurable_snd measurable_fst)
        have hle_Φ : ∀ᵐ q ∂(μt.prod μt), ‖Function.uncurry K q‖ₑ ≤ Φ q := by
          have hae1 : ∀ᵐ q : ℝ × ℝ ∂(μt.prod μt), q.1 ∈ Ioo 0 t :=
            QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
              (ae_restrict_mem measurableSet_Ioo)
          have hae2 : ∀ᵐ q : ℝ × ℝ ∂(μt.prod μt), q.2 ∈ Ioo 0 t :=
            QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
              (ae_restrict_mem measurableSet_Ioo)
          filter_upwards [hae1, hae2] with q hq1 _
          by_cases hq : q.2 < q.1
          · dsimp only [Function.uncurry, K, Φ]
            rw [Set.indicator_of_mem (s := {u : ℝ × ℝ | u.2 < u.1}) (mem_ofPred_eq.mpr hq)]
            simp only [hq, ↓reduceIte]
            have htr : 0 ≤ t - q.1 := sub_nonneg.mpr hq1.2.le
            have hrs : 0 ≤ q.1 - q.2 := sub_nonneg.mpr hq.le
            rw [eNorm_smul, eNorm_smul,
              Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg htr _) (Real.rpow_nonneg hrs _)),
              Real.eNorm_of_nonneg (Real.exp_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hexp : ENNReal.ofReal (Real.exp (-lam * (t - q.2))) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
            have hsg : ‖b.spectralSemigroupOp ev hev (t - q.2) (f q.2)‖ₑ ≤ ‖f q.2‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              simpa only [one_mul] using
                (ContinuousLinearMap.le_opNorm _ (f q.2)).trans
                  (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev (t - q.2))
                    (norm_nonneg _))
            exact (mul_le_mul_of_nonneg_right hexp bot_le).trans (by simpa using hsg)
          · dsimp only [Function.uncurry, K]
            simp only [hq, ↓reduceIte, eNorm_zero]
            exact bot_le
        have hswap_K : ∫⁻ q, Φ q ∂(μt.prod μt) < ⊤ := by
          rw [lintegral_prod_symm Φ hΦ_meas]
          have hinner : ∀ s ∈ Ioo 0 t,
              (∫⁻ r, Φ (r, s) ∂μt) =
                ENNReal.ofReal (Real.pi / Real.sin (α * Real.pi)) * ‖f s‖ₑ := by
            intro s hs
            have hind : (fun r : ℝ ↦ Φ (r, s)) = Set.indicator (Ioi s)
                fun r ↦ ENNReal.ofReal ((t - r) ^ (α - 1) * (r - s) ^ (-α)) * ‖f s‖ₑ := by
              ext r; by_cases hsr : s < r <;> simp [Φ, hsr]
            have hsub : Ioi s ∩ Ioo 0 t = Ioo s t := by
              ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
              exact ⟨fun ⟨hsr, ⟨_, hrt⟩⟩ ↦ ⟨hsr, hrt⟩,
                fun ⟨hsr, hrt⟩ ↦ ⟨hsr, ⟨hs.1.trans hsr, hrt⟩⟩⟩
            have hker_eq :
                (∫⁻ r in Ioo s t, ENNReal.ofReal ((t - r) ^ (α - 1) * (r - s) ^ (-α))) =
                ENNReal.ofReal (Real.pi / Real.sin (α * Real.pi)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_sub_mul_rpow hα_mem hs.2)
                ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
                  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
                    (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _)),
                integral_rpow_sub_mul_rpow_eq_pi_div_sin hα_mem hs.2]
            rw [hind, lintegral_indicator measurableSet_Ioi,
              Measure.restrict_restrict measurableSet_Ioi, hsub,
              lintegral_mul_const' (‖f s‖ₑ) _ eNorm_ne_top, hker_eq]
          have hfin_f : ∫⁻ s in Ioo 0 t, ‖f s‖ₑ < ⊤ := by
            have h := hf_int_t.hasFiniteIntegral
            rwa [hasFiniteIntegral_iff_eNorm] at h
          calc ∫⁻ s, ∫⁻ r, Φ (r, s) ∂μt ∂μt
              = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.pi / Real.sin (α * Real.pi)) * ‖f s‖ₑ :=
                lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hinner)
            _ = ENNReal.ofReal (Real.pi / Real.sin (α * Real.pi)) * ∫⁻ s in Ioo 0 t, ‖f s‖ₑ :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_f
        exact (lintegral_mono_ae hle_Φ).trans_lt hswap_K
    have hswap := MeasureTheory.integral_integral_swap (μ := μt) (ν := μt) hK_int
    have hlhs_eq : (∫ r, ∫ s, K r s ∂μt ∂μt) = factorizationOp b ev hev α lam g t := by
      rw [factorizationOp_apply]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_inner_int] with r hr hr_int
      let T_r : H →L[ℝ] H := (t - r) ^ (α - 1) •
        (Real.exp (-lam * (t - r)) • b.spectralSemigroupOp ev hev (t - r))
      have hcomm := T_r.integral_comp_comm hr_int
      have hind : (fun s : ℝ ↦ K r s) = Set.indicator (Iio r) fun s ↦
          ((t - r) ^ (α - 1) * (r - s) ^ (-α)) •
            (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)) := by
        ext s; by_cases hsr : s < r <;> simp [K, hsr]
      have hsub : Iio r ∩ Ioo 0 t = Ioo 0 r := by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨hsr, ⟨hs0, _⟩⟩ ↦ ⟨hs0, hsr⟩, fun ⟨hs0, hsr⟩ ↦ ⟨hsr, ⟨hs0, hsr.trans hr.2⟩⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Iio, Set.inter_comm, hsub]
      have hfun_eq : EqOn (fun s : ℝ ↦ T_r ((r - s) ^ (-α) • (Real.exp (-lam * (r - s)) •
          b.spectralSemigroupOp ev hev (r - s) (f s)))) (fun s : ℝ ↦
          ((t - r) ^ (α - 1) * (r - s) ^ (-α)) •
            (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)))
          (Ioo 0 r) := by
        intro s hs
        have hrt : 0 ≤ t - r := sub_nonneg.mpr hr.2.le
        have hrs : 0 ≤ r - s := sub_nonneg.mpr hs.2.le
        have hsg := congrArg (fun L : H →L[ℝ] H ↦ L (f s))
          (b.spectralSemigroupOp_add ev hev hrt hrs).symm
        dsimp only [ContinuousLinearMap.comp_apply] at hsg
        rw [show (t - r) + (r - s) = t - s by ring] at hsg
        simp only [T_r, smul_apply, map_smul]
        rw [hsg, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        calc (r - s) ^ (-α) * Real.exp (-lam * (r - s)) * (t - r) ^ (α - 1) *
              Real.exp (-lam * (t - r))
            = (t - r) ^ (α - 1) * (r - s) ^ (-α) *
                (Real.exp (-lam * (t - r)) * Real.exp (-lam * (r - s))) := by ring
          _ = (t - r) ^ (α - 1) * (r - s) ^ (-α) * Real.exp (-lam * (t - s)) := by
                rw [← Real.exp_add]; congr 2; ring
      have hcomm' := (setIntegral_congr_fun measurableSet_Ioo hfun_eq).symm.trans hcomm
      simp only [T_r, smul_apply] at hcomm'
      dsimp only [g]
      rw [factorizationOp_apply, show (1 - α) - 1 = -α by ring, ← hcomm']
    have hrhs_eq : (∫ s, ∫ r, K r s ∂μt ∂μt) =
        (Real.pi / Real.sin (α * Real.pi)) • factorizationOp b ev hev 1 lam f t := by
      have hinner : ∀ s ∈ Ioo 0 t, (∫ r, K r s ∂μt) = (Real.pi / Real.sin (α * Real.pi)) •
          (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)) := by
        intro s hs
        have hind : (fun r : ℝ ↦ K r s) = Set.indicator (Ioi s) fun r ↦
            ((t - r) ^ (α - 1) * (r - s) ^ (-α)) •
              (Real.exp (-lam * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)) := by
          ext r; by_cases hsr : s < r <;> simp [K, hsr]
        have hsub : Ioi s ∩ Ioo 0 t = Ioo s t := by
          ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
          exact ⟨fun ⟨hsr, ⟨_, hrt⟩⟩ ↦ ⟨hsr, hrt⟩, fun ⟨hsr, hrt⟩ ↦ ⟨hsr, ⟨hs.1.trans hsr, hrt⟩⟩⟩
        rw [hind, setIntegral_indicator measurableSet_Ioi, Set.inter_comm, hsub,
          integral_smul_const, integral_rpow_sub_mul_rpow_eq_pi_div_sin hα_mem hs.2]
      rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hinner), integral_smul,
        factorizationOp_one_eq]
    have hsin_pos : 0 < Real.sin (α * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
        (by nlinarith [Real.pi_pos, hα_high])
    have heq_main := hlhs_eq.symm.trans (hswap.trans hrhs_eq)
    rw [heq_main, smul_smul, div_mul_div_cancel₀ Real.pi_pos.ne',
      div_self hsin_pos.ne', one_smul]

end DeterministicFactorization

/-! ### 3. Singular Cylindrical Wiener Integral Moment Bound and Path-Law Uniqueness -/

section StochasticFactorizationBounds

/-- Singular cylindrical Hilbert–Schmidt semigroup moment bound: under
`hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀`, for any $\alpha \in (0, \eta_0 / 2)$,
$\lambda \ge 0$, $T > 0$, $p \ge 2$, and strongly progressive
$\Phi : \mathbb{R}_{\ge 0} \to \Omega \to (H_0 \toL[\mathbb{R}] H)$ symmetric on basis `(b, e₀)`
and bounded by `M_Φ ∈ L^p(P)`, there exist explicit $r \in (0, 1)$ with $2\alpha + r < 1$ and
$C > 0$ such that for all $t \in [0, T]$ and $\omega$,
$$\int_0^t (t - s)^{-2\alpha} \sum_{k=0}^\infty
  \bigl\|e^{-\lambda(t - s)} S(t - s) (\Phi_s(\omega) e_{0,k})\bigr\|^2\,\mathrm{d}s \le
  C \cdot \frac{t^{1 - 2\alpha - r}}{1 - 2\alpha - r} \cdot M_\Phi(\omega)^2$$
and the $p / 2$-power of this integral is `P`-integrable. -/
theorem integral_singular_semigroup_hilbertSchmidt_le
    {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {α lam T p : ℝ} (hα : α ∈ Ioo (0 : ℝ) (η₀ / 2)) (hlam : 0 ≤ lam)
    (hT : 0 < T) (hp : 2 ≤ p)
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ}
    (hΦ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω) (hM_lp : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hΦ_bd : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → ‖Φ s ω‖ ≤ M_Φ ω) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, 2 * α + r < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
        IntegrableOn (fun s ↦ (t - s) ^ (-2 * α) *
          ∑' k, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ k))‖ ^ 2) (Ioo 0 t) volume ∧
        ∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' k, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ k))‖ ^ 2 ≤
            C * (t ^ (1 - 2 * α - r) / (1 - 2 * α - r)) * M_Φ ω ^ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' k, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ k))‖ ^ 2) ^ (p / 2)) P) := by
  have hemb' := isSpectralEmbedding_iff.mp hemb
  have hgap : HasSpectralSummabilityGap ev c η₀ := hemb'.1
  have hM₀ : 0 < M₀ := hemb'.2.2.1
  have he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀ := hemb'.2.2.2.2
  have hev : ∀ k, 0 ≤ ev k := hgap.nonneg_at
  let η : ℝ := α + η₀ / 2
  have hη : η ∈ Ioo (0 : ℝ) η₀ := ⟨by dsimp [η]; linarith [hα.1, hgap.2.1],
    by dsimp [η]; linarith [hα.2]⟩
  let r : ℝ := 1 - η
  have hr0 : 0 < r := by dsimp [r]; linarith [hη.2, hgap.2.2.1]
  have hr1 : r < 1 := by dsimp [r]; linarith [hη.1]
  have h2αr : 2 * α + r < 1 := by dsimp [r, η]; linarith [hα.2]
  have hexp1 : 0 < 1 - 2 * α - r := by linarith
  have hsum_ev : Summable (fun k ↦ (ev k) ^ (-r)) := by
    change Summable (fun k ↦ (ev k) ^ (-(1 - η)))
    exact hgap.2.2.2.2 η hη
  have hS_pos : 0 < ∑' k, (ev k) ^ (-r) :=
    hsum_ev.tsum_pos (fun k ↦ Real.rpow_nonneg (hev k) _) 0 (Real.rpow_pos_of_pos (hgap.pos_at 0) _)
  let Kr : ℝ := (r / (2 * Real.exp 1)) ^ r
  have hKr_pos : 0 < Kr := Real.rpow_pos_of_pos (div_pos hr0 (by positivity)) r
  let C : ℝ := M₀ ^ 2 * Kr * ∑' k, (ev k) ^ (-r)
  have hC_pos : 0 < C := mul_pos (mul_pos (sq_pos_of_pos hM₀) hKr_pos) hS_pos
  have hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + lam) * u)) ∧
      (∑' k, Real.exp (-2 * (ev k + lam) * u)) ≤ (Kr * ∑' k, (ev k) ^ (-r)) * u ^ (-r) := by
    intro u hu
    have hpt : ∀ k, Real.exp (-2 * (ev k + lam) * u) ≤
        (Kr * u ^ (-r)) * (ev k) ^ (-r) := fun k ↦ by
      have hevk := hgap.pos_at k
      have hle : Real.exp (-2 * (ev k + lam) * u) ≤ Real.exp (-2 * (ev k * u)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hrp := exp_neg_two_mul_le_rpow hr0 (mul_pos hevk hu)
      rw [Real.mul_rpow hevk.le hu.le] at hrp
      exact hle.trans (hrp.trans_eq (by dsimp [Kr]; ring))
    have hsumm : Summable fun k ↦ Real.exp (-2 * (ev k + lam) * u) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpt (hsum_ev.mul_left _)
    refine ⟨hsumm, ?_⟩
    calc ∑' k, Real.exp (-2 * (ev k + lam) * u)
        ≤ ∑' k, (Kr * u ^ (-r)) * (ev k) ^ (-r) :=
          hsumm.tsum_le_tsum hpt (hsum_ev.mul_left _)
      _ = (Kr * ∑' k, (ev k) ^ (-r)) * u ^ (-r) := by rw [tsum_mul_left]; ring
  let f_trunc : ℕ → ℝ × Ω → H := fun j p ↦ Φ (min p.1.toNNReal T.toNNReal) p.2 (e₀ j)
  have hf_trunc_sm : ∀ j : ℕ, StronglyMeasurable (f_trunc j) := fun j ↦ by
    have hsm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)]
        (fun q : Set.Iic T.toNNReal × Ω ↦ Φ q.1.1 q.2 (e₀ j)) :=
      (isStronglyProgressiveOn_iff.mp (hΦ_prog j)) T.toNNReal le_rfl
    have hsm_mΩ : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun q : Set.Iic T.toNNReal × Ω ↦ Φ q.1.1 q.2 (e₀ j)) :=
      hsm.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le' T.toNNReal))
    have hproj : Measurable (fun p : ℝ × Ω ↦
        ((⟨min p.1.toNNReal T.toNNReal, min_le_right _ _⟩ : Set.Iic T.toNNReal), p.2)) :=
      ((Measurable.min measurable_real_toNNReal measurable_const).comp
        measurable_fst).subtype_mk.prodMk measurable_snd
    exact hsm_mΩ.comp_measurable hproj
  let Ψ_sq : ℝ → ℝ × Ω → ℝ := fun t p ↦
    (t - p.1) ^ (-2 * α) * ∑' j : ℕ, ∑' m : ℕ,
      (Real.exp (-lam * (t - p.1)) * Real.exp (-ev m * max (t - p.1) 0)) ^ 2 *
        ⟪f_trunc j p, b m⟫_ℝ ^ 2
  have hΨ_meas : ∀ t : ℝ, Measurable (Ψ_sq t) := fun t ↦ by
    refine (by fun_prop : Measurable fun p : ℝ × Ω ↦ (t - p.1) ^ (-2 * α)).mul ?_
    refine Measurable.tsum fun j ↦ Measurable.tsum fun m ↦ ?_
    have hexp_m : Measurable (fun p : ℝ × Ω ↦
        (Real.exp (-lam * (t - p.1)) * Real.exp (-ev m * max (t - p.1) 0)) ^ 2) := by
      fun_prop
    have hinn_m : Measurable (fun p : ℝ × Ω ↦ ⟪f_trunc j p, b m⟫_ℝ ^ 2) := by
      have hcont : Continuous (fun v : H ↦ ⟪v, b m⟫_ℝ ^ 2) :=
        ((innerSL ℝ (b m)).continuous.comp continuous_id).pow 2 |>.congr fun v ↦ by
          simp [real_inner_comm]
      exact (hcont.comp_stronglyMeasurable (hf_trunc_sm j)).measurable
    exact hexp_m.mul hinn_m
  have hΨ_eq : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) T → ∀ ω : Ω, ∀ {s : ℝ}, s ∈ Ioo 0 t →
      (t - s) ^ (-2 * α) * ∑' k, ‖Real.exp (-lam * (t - s)) •
        b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2 = Ψ_sq t (s, ω) := by
    intro t ht ω s hs
    have hsT : s.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr (by rw [Real.coe_toNNReal T hT.le]; exact hs.2.le.trans ht.2)
    dsimp [Ψ_sq, f_trunc]
    rw [min_eq_left hsT]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      b.spectralSemigroupOp_def, b.norm_sq_spectralMultiplier, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [b.repr_apply_apply, real_inner_comm (Φ s.toNNReal ω (e₀ j)) (b m), mul_pow, mul_assoc]
  have hpt_bd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) T → ∀ ω : Ω, ∀ {s : ℝ}, s ∈ Ioo 0 t →
      (t - s) ^ (-2 * α) * ∑' k, ‖Real.exp (-lam * (t - s)) •
        b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2 ≤
        (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r)) := by
    intro t ht ω s hs
    have hs_pos : 0 < (s.toNNReal : ℝ) := by
      simpa [Real.coe_toNNReal s hs.1.le] using hs.1
    have hs_le : (s.toNNReal : ℝ) ≤ T := by
      simpa [Real.coe_toNNReal s hs.1.le] using hs.2.le.trans ht.2
    have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    have hhs := tsum_norm_sq_damped_spectralSemigroupOp_le b hev he₀_bd
      (isSymmetricOnBasis_iff.mp (hΦ_symm s.toNNReal ω hs_pos hs_le))
      hts_pos.le (hexp_bound hts_pos).1
    have hbd_s : ‖Φ s.toNNReal ω‖ ^ 2 ≤ M_Φ ω ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd s.toNNReal ω hs_pos hs_le) 2
    have htsum_le : ∑' k, ‖Real.exp (-lam * (t - s)) •
        b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2 ≤
        (C * M_Φ ω ^ 2) * (t - s) ^ (-r) := by
      have h1 : M₀ ^ 2 * ‖Φ s.toNNReal ω‖ ^ 2 * ∑' k, Real.exp (-2 * (ev k + lam) * (t - s)) ≤
          M₀ ^ 2 * M_Φ ω ^ 2 * ((Kr * ∑' k, (ev k) ^ (-r)) * (t - s) ^ (-r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbd_s (sq_nonneg M₀))
          (hexp_bound hts_pos).2 (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
          (mul_nonneg (sq_nonneg M₀) (sq_nonneg (M_Φ ω)))
      exact hhs.2.trans (h1.trans_eq (by dsimp [C]; ring))
    calc (t - s) ^ (-2 * α) * ∑' k, ‖Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2
        ≤ (t - s) ^ (-2 * α) * ((C * M_Φ ω ^ 2) * (t - s) ^ (-r)) :=
          mul_le_mul_of_nonneg_left htsum_le (Real.rpow_nonneg hts_pos.le _)
      _ = (C * M_Φ ω ^ 2) * ((t - s) ^ (-2 * α) * (t - s) ^ (-r)) := by ring
      _ = (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r)) := by
          rw [← Real.rpow_add hts_pos, show -2 * α + -r = -(2 * α + r) by ring]
  refine ⟨r, ⟨hr0, hr1⟩, C, hC_pos, h2αr, ?_, ?_⟩
  · intro t ht ω
    have hmeas_Slice : Measurable (fun s : ℝ ↦ Ψ_sq t (s, ω)) :=
      (hΨ_meas t).comp (measurable_id.prodMk measurable_const)
    have hae_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (-2 * α) *
        ∑' k, ‖Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2)
        (volume.restrict (Ioo 0 t)) :=
      hmeas_Slice.aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hΨ_eq ht ω hs).symm)
    have hdom_int : IntegrableOn (fun s : ℝ ↦ (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r)))
        (Ioo 0 t) volume :=
      (integrableOn_rpow_sub_Ioo_neg_alpha h2αr ht.1).1.const_mul (C * M_Φ ω ^ 2)
    have hint_f : IntegrableOn (fun s ↦ (t - s) ^ (-2 * α) *
        ∑' k, ‖Real.exp (-lam * (t - s)) •
          b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2)
        (Ioo 0 t) volume := by
      refine hdom_int.mono' hae_meas ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (tsum_nonneg fun _ ↦ sq_nonneg _))]
      exact hpt_bd ht ω hs
    refine ⟨hint_f, ?_⟩
    calc ∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
          ∑' k, ‖Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2
        ≤ ∫ s in Ioo 0 t, (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r)) :=
          setIntegral_mono_on hint_f hdom_int measurableSet_Ioo fun s hs ↦ hpt_bd ht ω hs
      _ = (C * M_Φ ω ^ 2) * ∫ s in Ioo 0 t, (t - s) ^ (-(2 * α + r)) := integral_const_mul _ _
      _ = C * (t ^ (1 - 2 * α - r) / (1 - 2 * α - r)) * M_Φ ω ^ 2 := by
          rw [(integrableOn_rpow_sub_Ioo_neg_alpha h2αr ht.1).2,
            show 1 - (2 * α + r) = 1 - 2 * α - r by ring]
          ring
  · intro t ht
    let I_fn : Ω → ℝ := fun ω ↦ ∫ s in Ioo 0 t, (t - s) ^ (-2 * α) *
      ∑' k, ‖Real.exp (-lam * (t - s)) •
        b.spectralSemigroupOp ev hev (t - s) (Φ s.toNNReal ω (e₀ k))‖ ^ 2
    have hI_eq : ∀ ω, I_fn ω = (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Ψ_sq t (s, ω))).toReal := by
      intro ω
      have hint_w : IntegrableOn (fun s ↦ Ψ_sq t (s, ω)) (Ioo 0 t) volume := by
        have hdom_int : IntegrableOn (fun s : ℝ ↦ (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r)))
            (Ioo 0 t) volume :=
          (integrableOn_rpow_sub_Ioo_neg_alpha h2αr ht.1).1.const_mul (C * M_Φ ω ^ 2)
        refine hdom_int.mono'
          ((hΨ_meas t).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        rw [← hΨ_eq ht ω hs, Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (tsum_nonneg fun _ ↦ sq_nonneg _))]
        exact hpt_bd ht ω hs
      have hcongr : I_fn ω = ∫ s in Ioo 0 t, Ψ_sq t (s, ω) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hΨ_eq ht ω hs
      have hnn : ∀ᵐ s ∂volume.restrict (Ioo 0 t), 0 ≤ Ψ_sq t (s, ω) :=
        (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [← hΨ_eq ht ω hs]
          exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (tsum_nonneg fun _ ↦ sq_nonneg _)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_w hnn,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ by
          rw [← hΨ_eq ht ω hs]
          exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (tsum_nonneg fun _ ↦ sq_nonneg _))]
    have hI_meas : Measurable I_fn := by
      rw [show I_fn = fun ω ↦ (∫⁻ s in Ioo 0 t, ENNReal.ofReal (Ψ_sq t (s, ω))).toReal from
        funext hI_eq]
      exact (Measurable.lintegral_prod_left' (hΨ_meas t).ennreal_ofReal).ennreal_toReal
    let K_t : ℝ := C * (t ^ (1 - 2 * α - r) / (1 - 2 * α - r))
    have hKt_nn : 0 ≤ K_t :=
      mul_nonneg hC_pos.le (div_nonneg (Real.rpow_nonneg ht.1 _) hexp1.le)
    have hdom_P : Integrable (fun ω ↦ K_t ^ (p / 2) * M_Φ ω ^ p) P :=
      hM_lp.const_mul (K_t ^ (p / 2))
    refine hdom_P.mono' ((Real.continuous_rpow_const (by linarith : 0 ≤ p / 2)).measurable.comp
      hI_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hI_nn : 0 ≤ I_fn ω :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (tsum_nonneg fun _ ↦ sq_nonneg _)
    have hI_le : I_fn ω ≤ K_t * M_Φ ω ^ 2 := by
      calc I_fn ω
          ≤ ∫ s in Ioo 0 t, (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r)) := by
            refine setIntegral_mono_on ?_
              ((integrableOn_rpow_sub_Ioo_neg_alpha h2αr ht.1).1.const_mul (C * M_Φ ω ^ 2))
              measurableSet_Ioo fun s hs ↦ hpt_bd ht ω hs
            have hdom_int : IntegrableOn
                (fun s : ℝ ↦ (C * M_Φ ω ^ 2) * (t - s) ^ (-(2 * α + r))) (Ioo 0 t) volume :=
              (integrableOn_rpow_sub_Ioo_neg_alpha h2αr ht.1).1.const_mul (C * M_Φ ω ^ 2)
            refine hdom_int.mono'
              (((hΨ_meas t).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
                ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hΨ_eq ht ω hs).symm))
              ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
              (tsum_nonneg fun _ ↦ sq_nonneg _))]
            exact hpt_bd ht ω hs
        _ = (C * M_Φ ω ^ 2) * ∫ s in Ioo 0 t, (t - s) ^ (-(2 * α + r)) :=
            integral_const_mul _ _
        _ = K_t * M_Φ ω ^ 2 := by
            rw [(integrableOn_rpow_sub_Ioo_neg_alpha h2αr ht.1).2,
              show 1 - (2 * α + r) = 1 - 2 * α - r by ring]
            dsimp [K_t]; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hI_nn _)]
    calc (I_fn ω) ^ (p / 2)
        ≤ (K_t * M_Φ ω ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow hI_nn hI_le (by linarith)
      _ = K_t ^ (p / 2) * (M_Φ ω ^ 2) ^ (p / 2) :=
          Real.mul_rpow hKt_nn (sq_nonneg _)
      _ = K_t ^ (p / 2) * M_Φ ω ^ p := by
          rw [← Real.rpow_natCast (M_Φ ω) 2, ← Real.rpow_mul (hM_nn ω),
            show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]

/-- Pathwise indistinguishability, `HasSamePathLaw`, and restricted finite-horizon `pathLawOn T`
equality for any two mild stochastic convolutions `I₁, I₂` of the same integrand `Φ` against a
normal cylindrical Brownian motion `β`. -/
theorem hasSamePathLaw_of_isMildStochasticConv
    {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {e₀ : ℕ → H₀} {lam : ℝ}
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (h₁ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ I₁)
    (h₂ : IsMildStochasticConv ℱ P β b ev e₀ lam Φ I₂) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, I₁ t ω = I₂ t ω) ∧
    (∀ (hcont₁ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I₁ t ω))
      (hcont₂ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I₂ t ω)),
      HasSamePathLaw P I₁ hcont₁ P I₂ hcont₂ ∧
      ∀ T : ℝ, pathLawOn T P I₁ hcont₁ = pathLawOn T P I₂ hcont₂) := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  rw [isMildStochasticConv_iff] at h₁ h₂
  have hpt : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, I₁ t ω = I₂ t ω := fun t ↦ by
    have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, ⟪I₁ t ω, b k⟫_ℝ = ⟪I₂ t ω, b k⟫_ℝ := fun k ↦ by
      obtain ⟨J₁, hJ₁, hae₁⟩ := h₁.2.2.2 t k
      obtain ⟨J₂, hJ₂, hae₂⟩ := h₂.2.2.2 t k
      have hJeq := IsCylindricalHSWienerIntegral.ae_forall_eq_of_ae_eq hβ hJ₁ hJ₂
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hae₁, hae₂, hJeq] with ω hω₁ hω₂ hωJ
      rw [hω₁, hω₂, hωJ t le_rfl]
    filter_upwards [ae_all_iff.mpr hk] with ω hω
    apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm, hω k, real_inner_comm]
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have _ : Countable D := hD_cnt.to_subtype
  have hae_all : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, I₁ t ω = I₂ t ω := by
    filter_upwards [ae_all_iff.mpr fun q : D ↦ hpt q.1] with ω hω
    have heq : (fun t : ℝ≥0 ↦ I₁ t ω) = fun t : ℝ≥0 ↦ I₂ t ω :=
      Continuous.ext_on hD_dense (h₁.2.1 ω) (h₂.2.1 ω) fun t ht ↦ hω ⟨t, ht⟩
    exact congr_fun heq
  refine ⟨hae_all, fun hcont₁ hcont₂ ↦ ?_⟩
  have hmap : pathLaw P I₁ hcont₁ = pathLaw P I₂ hcont₂ := by
    rw [pathLaw_def, pathLaw_def]
    exact Measure.map_congr (hae_all.mono fun ω hω ↦ ContinuousMap.ext fun t ↦ hω t)
  refine ⟨(hasSamePathLaw_iff).mpr hmap, fun T ↦ ?_⟩
  rw [pathLawOn_def, pathLawOn_def, hmap]

/-- Non-degenerate $\ell^2(\mathbb{N}, \mathbb{R})$ witness for deterministic and stochastic
factorization: instantiates the Euler Beta reflection identity at $\alpha = 1/2$ (value $\pi$),
the deterministic semigroup factorization identity with a nonzero Dirichlet-Laplacian orbit at
$t = 1$, and the singular Hilbert–Schmidt semigroup moment bound on the identity operator over a
nontrivial filtered cylindrical Brownian probability space. -/
private theorem witness_stochasticFactorization_l2 :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
    let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
    ∃ (hev : ∀ k, 0 ≤ ev k)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ) (β : ℕ → ℝ≥0 → Ω → ℝ),
      IsNormalCylindricalBrownian ℱ β P ∧
      (∫ r in Ioo (0 : ℝ) 1, (1 - r) ^ ((1 / 2 : ℝ) - 1) * (r - 0) ^ (-(1 / 2 : ℝ)) = Real.pi) ∧
      ((Real.sin ((1 / 2 : ℝ) * Real.pi) / Real.pi) •
        factorizationOp b ev hev (1 / 2) 0
          (factorizationOp b ev hev (1 - 1 / 2) 0 (fun _ ↦ b 0)) 1 =
        factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1) ∧
      factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1 ≠ 0 ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C > 0, 2 * (1 / 8 : ℝ) + r < 1 ∧
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (-2 * (1 / 8 : ℝ)) *
          ∑' k, ‖Real.exp (-(0 : ℝ) * (1 - s)) •
            b.spectralSemigroupOp ev hev (1 - s) ((ContinuousLinearMap.id ℝ H) (b k))‖ ^ 2 ≤
          C * ((1 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ) - r) / (1 - 2 * (1 / 8 : ℝ) - r)) * 1 ^ 2 := by
  intro H b ev
  have hgap := hasSpectralSummabilityGap_dirichletLaplacian
  have hev : ∀ k, 0 ≤ ev k := hgap.nonneg_at
  obtain ⟨Ω, mΩ, hnt, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℕ
  have hntH : Nontrivial H := ⟨b 0, 0, fun h ↦ by
    have hn := congrArg norm h; simp [b.orthonormal.1 0] at hn⟩
  have hemb : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2)
      (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1 :=
    isSpectralEmbedding_iff.mpr
      ⟨hgap, Function.injective_id, zero_lt_one, fun _ ↦ rfl, fun k ↦ (b.orthonormal.1 k).le⟩
  have hbeta := integral_rpow_sub_mul_rpow_eq_pi_div_sin (α := 1 / 2) (s := 0) (t := 1)
    ⟨by norm_num, by norm_num⟩ zero_lt_one
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at hbeta
  have hb4 : IntegrableOn (fun _ : ℝ ↦ ‖b 0‖ ^ (4 : ℝ)) (Ioo 0 1) volume := by
    rw [b.orthonormal.1 0, Real.one_rpow]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hfact := factorizationOp_comp_semigroup_eq b hev (α := 1 / 2) (lam := 0) (p := 4)
    (T := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_lt_one
    aestronglyMeasurable_const hb4 (t := 1) ⟨zero_le_one, le_rfl⟩
  have hnonzero : factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1 ≠ 0 := by
    intro hzero
    have heq : factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1 =
        (∫ s in Ioo (0 : ℝ) 1, Real.exp (-ev 0 * (1 - s))) • b 0 := by
      rw [factorizationOp_one_eq, ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
      rw [neg_zero, zero_mul, Real.exp_zero, one_smul]
      apply b.repr.injective
      ext k
      rw [b.repr_spectralSemigroupOp, max_eq_left hs1, map_smul, b.repr_self]
      by_cases hk : k = 0 <;> simp [hk]
    have hinn := congrArg (fun x : H ↦ ⟪x, b 0⟫_ℝ) hzero
    rw [heq, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow,
      mul_one, inner_zero_left] at hinn
    have hpos : 0 < ∫ s in Ioo (0 : ℝ) 1, Real.exp (-ev 0 * (1 - s)) := by
      have hcont : Continuous fun s : ℝ ↦ Real.exp (-ev 0 * (1 - s)) := by fun_prop
      refine setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) |>.mpr ?_
      have hsupp : Function.support (fun s : ℝ ↦ Real.exp (-ev 0 * (1 - s))) = Set.univ :=
        Function.support_eq_iff.mpr
          ⟨fun s _ ↦ (Real.exp_pos _).ne', fun _ h ↦ False.elim (h trivial)⟩
      rw [hsupp]
      simp
    exact hpos.ne' hinn
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨r, hr, C, hC_pos, h2αr, hbd, _⟩ :=
    integral_singular_semigroup_hilbertSchmidt_le hemb (α := 1 / 8) (lam := 0) (T := 1) (p := 2)
      ⟨by norm_num, by norm_num⟩ le_rfl zero_lt_one le_rfl
      (Φ := fun _ _ ↦ ContinuousLinearMap.id ℝ H) (M_Φ := fun _ ↦ 1)
      (fun j ↦ isStronglyProgressiveOn_const ℱ (1 : ℝ).toNNReal (b j))
      (fun _ _ _ _ ↦ isSymmetricOnBasis_iff.mpr fun j k ↦ by simp)
      (fun _ ↦ zero_le_one) ((integrable_const _ : Integrable (fun _ ↦ (1 : ℝ) ^ (2 : ℝ)) P))
      (fun _ _ _ _ ↦ ContinuousLinearMap.norm_id_le)
  exact ⟨hev, Ω, mΩ, hnt, ℱ, P, β, hβ, hbeta, hfact, hnonzero, r, hr, C, hC_pos, h2αr,
    (hbd 1 ⟨zero_le_one, le_rfl⟩ (Classical.arbitrary Ω)).2⟩

end StochasticFactorizationBounds

end PaperLib.ProbabilityTheory

