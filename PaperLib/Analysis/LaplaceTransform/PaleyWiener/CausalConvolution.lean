module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.BromwichInversion

/-!
# Causal Hankel/Laplace Convolution, Fubini Pairing, and Laplace Multiplication

This module develops causal convolution and conjugated causal convolution on
`𝓓(posHalfLine, ℂ)` for positive-half-line Hankel operators and one-sided Laplace analysis,
following:
1. Causal convolution `PaleyWiener.causalConv`
   $(f *_+ g)(t) = \int_0^\infty f(s)g(t-s)\,\mathrm{d}s$
   and conjugated causal convolution `PaleyWiener.causalConjConv`
   $(f \star \tilde{g})(t) = \int_0^\infty f(s)\overline{g(t-s)}\,\mathrm{d}s$.
2. Compact support additivity $[a_{0,1} + a_{0,2}, a_1 + a_2] \subset (0, \infty)$, Hermitian
   symmetry $(g \star \tilde{f})(t) = \overline{(f \star \tilde{g})(t)}$, Fubini Hankel/convolution
   pairing `PaleyWiener.integral_Ioi_mul_causalConjConv`, and exact one-sided Laplace
   multiplication (`PaleyWiener.oneSidedLaplace_causalConv`,
   `PaleyWiener.oneSidedLaplace_causalConjConv`,
   `PaleyWiener.oneSidedLaplace_causalConjConv_self_ofReal`,
   `PaleyWiener.posTestCausalConjConv_posBump12Test_ne_zero`).
3. Smoothness (`ContDiff ℝ ∞`), iterated derivative identities, uniform seminorm bounds, bundled
   operations `PaleyWiener.posTestCausalConv` and `PaleyWiener.posTestCausalConjConv` on
   `𝓓(posHalfLine, ℂ)`, and joint sequential continuity in `PaleyWiener.IsSeqTendstoPosTest`.

## Main declarations

- `PaleyWiener.causalConv`, `PaleyWiener.causalConjConv`
- `PaleyWiener.isSupportedOnIcc_causalConv`, `PaleyWiener.isSupportedOnIcc_causalConjConv`,
  `PaleyWiener.integral_Ioi_mul_causalConv`, `PaleyWiener.integral_Ioi_mul_causalConjConv`
- `PaleyWiener.oneSidedLaplace_causalConv`, `PaleyWiener.oneSidedLaplace_causalConjConv`,
  `PaleyWiener.oneSidedLaplace_causalConjConv_self_ofReal`
- `PaleyWiener.posTestCausalConv`, `PaleyWiener.posTestCausalConjConv`,
  `PaleyWiener.IsSeqTendstoPosTest.causalConv`, `PaleyWiener.IsSeqTendstoPosTest.causalConjConv`,
  `PaleyWiener.posTestCausalConjConv_posBump12Test_ne_zero`
-/

@[expose] public section

section CausalConvolution

open Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace PaleyWiener

/-- Causal convolution $(f *_+ g)(t) = \int_0^\infty f(s)g(t - s)\,\mathrm{d}s$ on $(0, \infty)$. -/
noncomputable def causalConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), f s * g (t - s)

/-- Definitional unfolding of `causalConv`. -/
lemma causalConv_def (f g : ℝ → ℂ) (t : ℝ) :
    causalConv f g t = ∫ s in Ioi (0 : ℝ), f s * g (t - s) := rfl

/-- `causalConv` vanishes when its left factor is zero. -/
@[simp, grind =]
lemma causalConv_zero_left (g : ℝ → ℂ) (t : ℝ) : causalConv 0 g t = 0 := by
  simp [causalConv_def]

/-- `causalConv` vanishes when its right factor is zero. -/
@[simp, grind =]
lemma causalConv_zero_right (f : ℝ → ℂ) (t : ℝ) : causalConv f 0 t = 0 := by
  simp [causalConv_def]

/-- Conjugated causal convolution
$(f \star \tilde{g})(t) = \int_0^\infty f(s)\overline{g(t - s)}\,\mathrm{d}s$
on $(0, \infty)$. -/
noncomputable def causalConjConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), f s * Star.star (g (t - s))

/-- Definitional unfolding of `causalConjConv`. -/
lemma causalConjConv_def (f g : ℝ → ℂ) (t : ℝ) :
    causalConjConv f g t = ∫ s in Ioi (0 : ℝ), f s * Star.star (g (t - s)) := rfl

/-- Expressing `causalConjConv f g` as `causalConv f (fun u ↦ star (g u))`. -/
lemma causalConjConv_eq_causalConv_star (f g : ℝ → ℂ) :
    causalConjConv f g = causalConv f (fun u ↦ Star.star (g u)) := rfl

/-- `causalConjConv` vanishes when its left factor is zero. -/
@[simp, grind =]
lemma causalConjConv_zero_left (g : ℝ → ℂ) (t : ℝ) : causalConjConv 0 g t = 0 := by
  simp [causalConjConv_def]

/-- `causalConjConv` vanishes when its right factor is zero. -/
@[simp, grind =]
lemma causalConjConv_zero_right (f : ℝ → ℂ) (t : ℝ) : causalConjConv f 0 t = 0 := by
  simp [causalConjConv_def]

/-- If $0 < a_0$ and `IsSupportedOnIcc f a₀ a`, then `causalConv f g t` equals the full-line
integral $\int_{\mathbb{R}} f(s) g(t - s)\,\mathrm{d}s$. -/
lemma causalConv_eq_integral_of_isSupportedOnIcc {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf : IsSupportedOnIcc f a₀ a) (g : ℝ → ℂ) (t : ℝ) :
    causalConv f g t = ∫ s : ℝ, f s * g (t - s) := by
  rw [causalConv_def]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  rw [mem_Ioi, not_lt] at hs
  simp [hf.eq_zero_of_nonpos ha₀ hs]

/-- If $0 < a_0$ and `IsSupportedOnIcc f a₀ a`, then `causalConv f g t` equals the set integral
over $[a_0, a]$. -/
lemma causalConv_eq_setIntegral_Icc {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf : IsSupportedOnIcc f a₀ a) (g : ℝ → ℂ) (t : ℝ) :
    causalConv f g t = ∫ s in Icc a₀ a, f s * g (t - s) := by
  rw [causalConv_eq_integral_of_isSupportedOnIcc ha₀ hf]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  simp [hf s hs]

/-- Support additivity for causal convolution: if $f$ is supported on $[a_{0,1}, a_1]$ and $g$ is
supported on $[a_{0,2}, a_2]$, then `causalConv f g` is supported on
$[a_{0,1} + a_{0,2}, a_1 + a_2]$. -/
theorem isSupportedOnIcc_causalConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (hf : IsSupportedOnIcc f a₀₁ a₁) (hg : IsSupportedOnIcc g a₀₂ a₂) :
    IsSupportedOnIcc (causalConv f g) (a₀₁ + a₀₂) (a₁ + a₂) := by
  intro t ht
  rw [causalConv_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  by_cases hfs : s ∈ Icc a₀₁ a₁
  · have hts : t - s ∉ Icc a₀₂ a₂ := fun hgs ↦
      ht ⟨by linarith [hfs.1, hgs.1], by linarith [hfs.2, hgs.2]⟩
    simp [hg (t - s) hts]
  · simp [hf s hfs]

/-- Support additivity for conjugated causal convolution. -/
theorem isSupportedOnIcc_causalConjConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (hf : IsSupportedOnIcc f a₀₁ a₁) (hg : IsSupportedOnIcc g a₀₂ a₂) :
    IsSupportedOnIcc (causalConjConv f g) (a₀₁ + a₀₂) (a₁ + a₂) :=
  isSupportedOnIcc_causalConv hf hg.star

/-- Commutativity of causal convolution for functions supported on compact subintervals of
$(0, \infty)$. -/
lemma causalConv_comm {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ} (ha₀₁ : 0 < a₀₁) (ha₀₂ : 0 < a₀₂)
    (hf : IsSupportedOnIcc f a₀₁ a₁) (hg : IsSupportedOnIcc g a₀₂ a₂) (t : ℝ) :
    causalConv f g t = causalConv g f t := by
  rw [causalConv_eq_integral_of_isSupportedOnIcc ha₀₁ hf,
    causalConv_eq_integral_of_isSupportedOnIcc ha₀₂ hg,
    ← integral_sub_left_eq_self (fun s : ℝ ↦ f s * g (t - s)) volume t]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [sub_sub_cancel, mul_comm]

/-- Hermitian symmetry of conjugated causal convolution: for functions supported in $(0, \infty)$,
$(g \star \tilde{f})(t) = \overline{(f \star \tilde{g})(t)}$. -/
theorem causalConjConv_comm_star {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ} (ha₀₁ : 0 < a₀₁)
    (ha₀₂ : 0 < a₀₂) (hf : IsSupportedOnIcc f a₀₁ a₁) (hg : IsSupportedOnIcc g a₀₂ a₂) (t : ℝ) :
    causalConjConv g f t = Star.star (causalConjConv f g t) := by
  rw [causalConjConv_eq_causalConv_star, causalConv_comm ha₀₂ ha₀₁ hg hf.star,
    causalConv_eq_integral_of_isSupportedOnIcc ha₀₁ hf.star,
    causalConjConv_eq_causalConv_star,
    causalConv_eq_integral_of_isSupportedOnIcc ha₀₁ hf]
  simp only [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [map_mul, Complex.conj_conj]

/-- Continuity of `causalConv f g` for continuous functions supported on compact intervals with
$0 < a_{0,1}$. -/
lemma continuous_causalConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ} (ha₀₁ : 0 < a₀₁)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_cont : Continuous g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) :
    Continuous (causalConv f g) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_supp.hasCompactSupport
  have hint_f : Integrable (fun s : ℝ ↦ ‖f s‖ * max M 0) volume :=
    (hf_supp.integrable_of_continuous hf_cont).norm.mul_const (max M 0)
  have heq_fn : causalConv f g = fun t : ℝ ↦ ∫ s : ℝ, f s * g (t - s) :=
    funext (causalConv_eq_integral_of_isSupportedOnIcc ha₀₁ hf_supp g)
  rw [heq_fn, ContinuousAt]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun t s ↦ f s * g (t - s))
    (fun s ↦ ‖f s‖ * max M 0)
    (Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable
      (hf_cont.mul (hg_cont.comp (continuous_const.sub continuous_id))))
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ ?_)
    hint_f
    (Eventually.of_forall fun s ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM (t - s)).trans (le_max_left M 0)) (norm_nonneg _)
  · exact tendsto_const_nhds.mul (hg_cont.continuousAt.tendsto.comp
      (tendsto_id.sub tendsto_const_nhds))

/-- Fubini Hankel pairing identity for causal convolution: for continuous $f, g$ compactly
supported in $(0, \infty)$ and continuous $h : \mathbb{R} \to \mathbb{C}$,
$\int_0^\infty h(t)(f *_+ g)(t)\,\mathrm{d}t =
\int_0^\infty \int_0^\infty f(u)g(v)h(u + v)\,\mathrm{d}v\,\mathrm{d}u$. -/
theorem integral_Ioi_mul_causalConv {f g h : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₀₂ : 0 < a₀₂)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_cont : Continuous g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂)
    (hh_cont : Continuous h) :
    (∫ t in Ioi (0 : ℝ), h t * causalConv f g t) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), f u * g v * h (u + v) := by
  have hconv_supp := isSupportedOnIcc_causalConv hf_supp hg_supp
  have hlhs_all : (∫ t in Ioi (0 : ℝ), h t * causalConv f g t) =
      ∫ t : ℝ, ∫ u : ℝ, h t * (f u * g (t - u)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [mem_Ioi, not_lt] at ht
      simp [hconv_supp.eq_zero_of_nonpos (add_pos ha₀₁ ha₀₂) ht]]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [causalConv_eq_integral_of_isSupportedOnIcc ha₀₁ hf_supp, integral_const_mul]
  let F : ℝ → ℝ → ℂ := fun t u ↦ h t * (f u * g (t - u))
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hh_cont.comp continuous_fst).mul
        ((hf_cont.comp continuous_snd).mul
          (hg_cont.comp (continuous_fst.sub continuous_snd)))
    · refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := a₀₁ + a₀₂) (b := a₁ + a₂)).prod
          (isCompact_Icc (a := a₀₁) (b := a₁))) fun p hp ↦ ?_
      rcases p with ⟨t, u⟩
      by_contra hmem
      apply hp
      dsimp only [Function.uncurry, F]
      by_cases hu : u ∈ Icc a₀₁ a₁
      · have ht : t ∉ Icc (a₀₁ + a₀₂) (a₁ + a₂) := fun ht_in ↦ hmem ⟨ht_in, hu⟩
        have htu : t - u ∉ Icc a₀₂ a₂ := fun htu_in ↦
          ht ⟨by linarith [hu.1, htu_in.1], by linarith [hu.2, htu_in.2]⟩
        simp [hg_supp (t - u) htu]
      · simp [hf_supp u hu]
  rw [hlhs_all, integral_integral_swap hF_int]
  symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
    rw [mem_Ioi, not_lt] at hu; simp [hf_supp.eq_zero_of_nonpos ha₀₁ hu]]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
    rw [mem_Ioi, not_lt] at hv; simp [hg_supp.eq_zero_of_nonpos ha₀₂ hv]]
  rw [← integral_add_left_eq_self (fun t : ℝ ↦ h t * (f u * g (t - u))) u]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only [F]
  rw [add_sub_cancel_left]; ring

/-- Fubini Hankel pairing identity for conjugated causal convolution:
$\int_0^\infty h(t)(f \star \tilde{g})(t)\,\mathrm{d}t =
\int_0^\infty \int_0^\infty f(u)\overline{g(v)}h(u + v)\,\mathrm{d}v\,\mathrm{d}u$. -/
theorem integral_Ioi_mul_causalConjConv {f g h : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₀₂ : 0 < a₀₂)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_cont : Continuous g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂)
    (hh_cont : Continuous h) :
    (∫ t in Ioi (0 : ℝ), h t * causalConjConv f g t) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), f u * Star.star (g v) * h (u + v) :=
  integral_Ioi_mul_causalConv ha₀₁ ha₀₂ hf_cont hf_supp
    hg_cont.star hg_supp.star hh_cont

/-- Exact one-sided Laplace multiplication for causal convolution:
$\mathcal{L}(f *_+ g)(z) = (\mathcal{L}f)(z) \cdot (\mathcal{L}g)(z)$ for all $z \in \mathbb{C}$. -/
theorem oneSidedLaplace_causalConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₀₂ : 0 < a₀₂)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_cont : Continuous g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) (z : ℂ) :
    oneSidedLaplace (causalConv f g) z = oneSidedLaplace f z * oneSidedLaplace g z := by
  rw [oneSidedLaplace_def,
    integral_Ioi_mul_causalConv ha₀₁ ha₀₂ hf_cont hf_supp hg_cont hg_supp (by fun_prop)]
  have hfact : ∀ u : ℝ, (∫ v in Ioi (0 : ℝ),
      f u * g v * Complex.exp (-z * ((u + v : ℝ) : ℂ))) =
      (Complex.exp (-z * (u : ℂ)) * f u) * oneSidedLaplace g z := fun u ↦ by
    have heq : (fun v : ℝ ↦ f u * g v * Complex.exp (-z * ((u + v : ℝ) : ℂ))) =
        fun v : ℝ ↦ (Complex.exp (-z * (u : ℂ)) * f u) * (Complex.exp (-z * (v : ℂ)) * g v) := by
      ext v
      have hexp : -z * ((u + v : ℝ) : ℂ) = -z * (u : ℂ) + -z * (v : ℂ) := by push_cast; ring
      rw [hexp, Complex.exp_add]; ring
    rw [heq, integral_const_mul, ← oneSidedLaplace_def]
  simp_rw [hfact, integral_mul_const, ← oneSidedLaplace_def]

/-- Exact one-sided Laplace multiplication for conjugated causal convolution:
$\mathcal{L}(f \star \tilde{g})(z) =
(\mathcal{L}f)(z) \cdot \overline{(\mathcal{L}g)(\overline{z})}$
for all $z \in \mathbb{C}$. -/
theorem oneSidedLaplace_causalConjConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₀₂ : 0 < a₀₂)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_cont : Continuous g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) (z : ℂ) :
    oneSidedLaplace (causalConjConv f g) z =
      oneSidedLaplace f z * schwarzReflect (oneSidedLaplace g) z := by
  rw [causalConjConv_eq_causalConv_star,
    oneSidedLaplace_causalConv ha₀₁ ha₀₂ hf_cont hf_supp
      (by fun_prop) hg_supp.star z,
    oneSidedLaplace_star_eq_schwarzReflect]

/-- Real-axis positivity of self-conjugated causal convolution: for any $r \in \mathbb{R}$,
$\mathcal{L}(f \star \tilde{f})(r) = \|(\mathcal{L}f)(r)\|^2 \ge 0$. -/
theorem oneSidedLaplace_causalConjConv_self_ofReal {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀ a) (r : ℝ) :
    oneSidedLaplace (causalConjConv f f) (r : ℂ) =
      ((‖oneSidedLaplace f (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [oneSidedLaplace_causalConjConv ha₀ ha₀ hf_cont hf_supp hf_cont hf_supp (r : ℂ)]
  simp only [schwarzReflect_apply, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.mul_conj']; push_cast; rfl

/-- Smoothness of causal convolution via Paley--Wiener multiplication and Laplace uniqueness. -/
theorem contDiff_causalConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₁ : a₀₁ ≤ a₁) (ha₀₂ : 0 < a₀₂) (ha₂ : a₀₂ ≤ a₂)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) :
    ContDiff ℝ ∞ (causalConv f g) := by
  have hw := (isOneSidedPaleyWienerOn_oneSidedLaplace ha₀₁ ha₁ hf_smooth hf_supp).mul
    (isOneSidedPaleyWienerOn_oneSidedLaplace ha₀₂ ha₂ hg_smooth hg_supp)
  have heq : causalConv f g = bromwichInversion 0 (oneSidedLaplace f * oneSidedLaplace g) := by
    refine eq_of_oneSidedLaplace_eq_of_continuous (add_pos ha₀₁ ha₀₂)
      (continuous_causalConv ha₀₁ hf_smooth.continuous hf_supp hg_smooth.continuous hg_supp)
      (isSupportedOnIcc_causalConv hf_supp hg_supp)
      (contDiff_bromwichInversion_zero (add_le_add ha₁ ha₂) hw).continuous
      (isSupportedOnIcc_bromwichInversion_zero (add_le_add ha₁ ha₂) hw) ?_
    ext z
    rw [oneSidedLaplace_causalConv ha₀₁ ha₀₂ hf_smooth.continuous hf_supp
      hg_smooth.continuous hg_supp z,
      oneSidedLaplace_bromwichInversion_zero (add_pos ha₀₁ ha₀₂) (add_le_add ha₁ ha₂) hw]
    rfl
  rw [heq]
  exact contDiff_bromwichInversion_zero (add_le_add ha₁ ha₂) hw

/-- Smoothness of conjugated causal convolution `causalConjConv f g` for smooth functions
supported in $(0, \infty)$. -/
theorem contDiff_causalConjConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₁ : a₀₁ ≤ a₁) (ha₀₂ : 0 < a₀₂) (ha₂ : a₀₂ ≤ a₂)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) :
    ContDiff ℝ ∞ (causalConjConv f g) :=
  contDiff_causalConv ha₀₁ ha₁ ha₀₂ ha₂ hf_smooth hf_supp
    (show ContDiff ℝ ∞ fun u ↦ Star.star (g u) from
      Complex.conjCLE.contDiff.comp hg_smooth) hg_supp.star

/-- Iterated derivative identity $(f *_+ g)^{(n)} = f *_+ g^{(n)}$ for smooth functions supported
in $(0, \infty)$. -/
theorem iteratedDeriv_causalConv {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₁ : a₀₁ ≤ a₁) (ha₀₂ : 0 < a₀₂) (ha₂ : a₀₂ ≤ a₂)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) (n : ℕ) :
    _root_.iteratedDeriv n (causalConv f g) = causalConv f (_root_.iteratedDeriv n g) := by
  have hconv_smooth := contDiff_causalConv ha₀₁ ha₁ ha₀₂ ha₂ hf_smooth hf_supp hg_smooth hg_supp
  have hconv_supp := isSupportedOnIcc_causalConv hf_supp hg_supp
  have hgn_smooth := contDiff_top_iteratedDeriv hg_smooth n
  have hgn_supp := hg_supp.iteratedDeriv n
  refine eq_of_oneSidedLaplace_eq_of_continuous (add_pos ha₀₁ ha₀₂)
    (contDiff_top_iteratedDeriv hconv_smooth n).continuous (hconv_supp.iteratedDeriv n)
    (continuous_causalConv ha₀₁ hf_smooth.continuous hf_supp hgn_smooth.continuous hgn_supp)
    (isSupportedOnIcc_causalConv hf_supp hgn_supp) ?_
  ext z
  rw [oneSidedLaplace_iteratedDeriv (add_pos ha₀₁ ha₀₂) hconv_smooth hconv_supp n z,
    oneSidedLaplace_causalConv ha₀₁ ha₀₂ hf_smooth.continuous hf_supp hg_smooth.continuous
      hg_supp z,
    oneSidedLaplace_causalConv ha₀₁ ha₀₂ hf_smooth.continuous hf_supp hgn_smooth.continuous
      hgn_supp z,
    oneSidedLaplace_iteratedDeriv ha₀₂ hg_smooth hg_supp n z]
  ring

/-- Quantitative uniform derivative seminorm bound for causal convolution:
`derivSupSeminorm n (causalConv f g) ≤ (a₁ - a₀₁) * derivSupSeminorm 0 f * derivSupSeminorm n g`. -/
theorem derivSupSeminorm_causalConv_le {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (ha₀₁ : 0 < a₀₁) (ha₁ : a₀₁ ≤ a₁) (ha₀₂ : 0 < a₀₂) (ha₂ : a₀₂ ≤ a₂)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : IsSupportedOnIcc g a₀₂ a₂) (n : ℕ) :
    derivSupSeminorm n (causalConv f g) ≤
      (a₁ - a₀₁) * derivSupSeminorm 0 f * derivSupSeminorm n g := by
  have hconv_smooth := contDiff_causalConv ha₀₁ ha₁ ha₀₂ ha₂ hf_smooth hf_supp hg_smooth hg_supp
  have hconv_supp := isSupportedOnIcc_causalConv hf_supp hg_supp
  refine (derivSupSeminorm_le_iff hconv_smooth hconv_supp.hasCompactSupport).mpr fun t ↦ ?_
  rw [iteratedDeriv_causalConv ha₀₁ ha₁ ha₀₂ ha₂ hf_smooth hf_supp hg_smooth hg_supp n,
    causalConv_eq_setIntegral_Icc ha₀₁ hf_supp]
  have hgn_cont : Continuous (_root_.iteratedDeriv n g) :=
    (contDiff_top_iteratedDeriv hg_smooth n).continuous
  have hint : IntegrableOn (fun s : ℝ ↦ ‖f s * _root_.iteratedDeriv n g (t - s)‖)
      (Icc a₀₁ a₁) volume :=
    (continuous_norm.comp (hf_smooth.continuous.mul
      (hgn_cont.comp (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmono := setIntegral_mono_on (s := Icc a₀₁ a₁) hint
    (integrableOn_const (μ := volume) (C := derivSupSeminorm 0 f * derivSupSeminorm n g)
      (hs := (measure_Icc_lt_top (a := a₀₁) (b := a₁)).ne))
    measurableSet_Icc fun s _ ↦ by
      change ‖f s * _root_.iteratedDeriv n g (t - s)‖ ≤
        derivSupSeminorm 0 f * derivSupSeminorm n g
      have hf0 : ‖f s‖ ≤ derivSupSeminorm 0 f := by
        simpa using norm_iteratedDeriv_le_derivSupSeminorm hf_smooth hf_supp.hasCompactSupport 0 s
      rw [norm_mul]
      exact mul_le_mul hf0
        (norm_iteratedDeriv_le_derivSupSeminorm hg_smooth hg_supp.hasCompactSupport n (t - s))
        (norm_nonneg _)
        (derivSupSeminorm_nonneg hf_smooth hf_supp.hasCompactSupport 0)
  rw [setIntegral_const, Real.volume_real_Icc_of_le ha₁, smul_eq_mul] at hmono
  exact (norm_integral_le_integral_norm _).trans (hmono.trans_eq (by ring))

/-- Bundled causal convolution on `𝓓(posHalfLine, ℂ)`. -/
noncomputable def posTestCausalConv (φ ψ : 𝓓(posHalfLine, ℂ)) : 𝓓(posHalfLine, ℂ) :=
  let hφ := exists_isSupportedOnIcc_of_posTest φ
  let hψ := exists_isSupportedOnIcc_of_posTest ψ
  mkPosTest (add_pos hφ.choose_spec.1 hψ.choose_spec.1)
    (contDiff_causalConv hφ.choose_spec.1 hφ.choose_spec.2.choose_spec.1
      hψ.choose_spec.1 hψ.choose_spec.2.choose_spec.1 φ.contDiff
      hφ.choose_spec.2.choose_spec.2 ψ.contDiff hψ.choose_spec.2.choose_spec.2)
    (isSupportedOnIcc_causalConv hφ.choose_spec.2.choose_spec.2
      hψ.choose_spec.2.choose_spec.2)

/-- Evaluating `posTestCausalConv φ ψ` at $t \in \mathbb{R}$ gives `causalConv φ ψ t`. -/
@[simp, grind =]
theorem posTestCausalConv_apply (φ ψ : 𝓓(posHalfLine, ℂ)) (t : ℝ) :
    posTestCausalConv φ ψ t = causalConv φ ψ t := rfl

/-- Definitional unfolding of the underlying function of `posTestCausalConv`. -/
lemma posTestCausalConv_def (φ ψ : 𝓓(posHalfLine, ℂ)) :
    (posTestCausalConv φ ψ : ℝ → ℂ) = causalConv φ ψ := rfl

/-- Bundled conjugated causal convolution $(\varphi \star \tilde{\psi})$ on `𝓓(posHalfLine, ℂ)`. -/
noncomputable def posTestCausalConjConv (φ ψ : 𝓓(posHalfLine, ℂ)) : 𝓓(posHalfLine, ℂ) :=
  posTestCausalConv φ (Star.star ψ)

/-- Evaluating `posTestCausalConjConv φ ψ` at $t \in \mathbb{R}$ gives `causalConjConv φ ψ t`. -/
@[simp, grind =]
theorem posTestCausalConjConv_apply (φ ψ : 𝓓(posHalfLine, ℂ)) (t : ℝ) :
    posTestCausalConjConv φ ψ t = causalConjConv φ ψ t := rfl

/-- Definitional unfolding of `posTestCausalConjConv`. -/
lemma posTestCausalConjConv_def (φ ψ : 𝓓(posHalfLine, ℂ)) :
    posTestCausalConjConv φ ψ = posTestCausalConv φ (Star.star ψ) := rfl

/-- Hermitian symmetry of `posTestCausalConjConv` on `𝓓(posHalfLine, ℂ)`. -/
theorem posTestCausalConjConv_comm_star (φ ψ : 𝓓(posHalfLine, ℂ)) :
    posTestCausalConjConv ψ φ = Star.star (posTestCausalConjConv φ ψ) := by
  obtain ⟨a₀₁, ha₀₁, a₁, _, hφ⟩ := exists_isSupportedOnIcc_of_posTest φ
  obtain ⟨a₀₂, ha₀₂, a₂, _, hψ⟩ := exists_isSupportedOnIcc_of_posTest ψ
  ext t
  exact causalConjConv_comm_star ha₀₁ ha₀₂ hφ hψ t

/-- Right-subtraction distributivity for `causalConv` when $f$ is continuous and supported on
$[a_{0,1}, a_1]$ with $0 < a_{0,1}$ and $g_1, g_2$ are continuous. -/
lemma causalConv_sub_right {f g₁ g₂ : ℝ → ℂ} {a₀₁ a₁ : ℝ} (ha₀₁ : 0 < a₀₁)
    (hf_cont : Continuous f) (hf_supp : IsSupportedOnIcc f a₀₁ a₁)
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂) :
    causalConv f (g₁ - g₂) = causalConv f g₁ - causalConv f g₂ := by
  ext t
  simp only [Pi.sub_apply, causalConv_eq_setIntegral_Icc ha₀₁ hf_supp, mul_sub]
  exact integral_sub
    ((hf_cont.mul (hg₁_cont.comp
      (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact isCompact_Icc)
    ((hf_cont.mul (hg₂_cont.comp
      (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact isCompact_Icc)

/-- Joint sequential continuity of `posTestCausalConv` in `IsSeqTendstoPosTest`. -/
theorem IsSeqTendstoPosTest.causalConv {u v : ℕ → 𝓓(posHalfLine, ℂ)}
    {f g : 𝓓(posHalfLine, ℂ)} (hu : IsSeqTendstoPosTest u f) (hv : IsSeqTendstoPosTest v g) :
    IsSeqTendstoPosTest (fun k ↦ posTestCausalConv (u k) (v k)) (posTestCausalConv f g) := by
  obtain ⟨a₀₁, ha₀₁, a₁, ha₁, hsupp₁, hlim₁⟩ := hu
  obtain ⟨a₀₂, ha₀₂, a₂, ha₂, hsupp₂, hlim₂⟩ := hv
  have hf_supp := isSupportedOnIcc_limit_of_seq hsupp₁ (hlim₁ 0)
  have hg_supp := isSupportedOnIcc_limit_of_seq hsupp₂ (hlim₂ 0)
  refine ⟨a₀₁ + a₀₂, add_pos ha₀₁ ha₀₂, a₁ + a₂, add_le_add ha₁ ha₂,
    fun k ↦ isSupportedOnIcc_causalConv (hsupp₁ k) (hsupp₂ k), fun n ↦ ?_⟩
  have hlim_u0 : Tendsto (fun k ↦ derivSupSeminorm 0 ⇑(u k)) atTop (𝓝 (derivSupSeminorm 0 ⇑f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hlim₁ 0)
    rw [Real.norm_eq_abs, abs_le]
    have h1 : derivSupSeminorm 0 ⇑(u k) ≤
        derivSupSeminorm 0 ⇑(u k - f) + derivSupSeminorm 0 ⇑f := by
      have heq : ⇑(u k) = ⇑(u k - f) + ⇑f := by ext t; simp
      conv_lhs => rw [heq]
      exact derivSupSeminorm_add_le (u k - f).contDiff (u k - f).hasCompactSupport
        f.contDiff f.hasCompactSupport 0
    have h2 : derivSupSeminorm 0 ⇑f ≤
        derivSupSeminorm 0 ⇑(u k) + derivSupSeminorm 0 ⇑(u k - f) := by
      have hm := map_add_le_add (testFunctionDerivSeminorm 0) (u k) ((-1 : ℂ) • (u k - f))
      have hsum : u k + (-1 : ℂ) • (u k - f) = f := by ext t; simp
      rw [hsum, map_smul_eq_mul, norm_neg, norm_one, one_mul] at hm
      exact hm
    exact ⟨by linarith, by linarith⟩
  have hlim_rhs : Tendsto (fun k ↦
      (a₁ - a₀₁) * derivSupSeminorm 0 ⇑(u k) * derivSupSeminorm n ⇑(v k - g) +
      (a₂ - a₀₂) * derivSupSeminorm 0 ⇑g * derivSupSeminorm n ⇑(u k - f)) atTop (𝓝 0) := by
    have hA : Tendsto (fun k ↦ (a₁ - a₀₁) * derivSupSeminorm 0 ⇑(u k) *
        derivSupSeminorm n ⇑(v k - g)) atTop (𝓝 0) := by
      simpa using (hlim_u0.const_mul (a₁ - a₀₁)).mul (hlim₂ n)
    have hB : Tendsto (fun k ↦ (a₂ - a₀₂) * derivSupSeminorm 0 ⇑g *
        derivSupSeminorm n ⇑(u k - f)) atTop (𝓝 0) := by
      simpa using (hlim₁ n).const_mul ((a₂ - a₀₂) * derivSupSeminorm 0 ⇑g)
    simpa using hA.add hB
  refine squeeze_zero (fun k ↦ derivSupSeminorm_nonneg
    (posTestCausalConv (u k) (v k) - posTestCausalConv f g).contDiff
    (posTestCausalConv (u k) (v k) - posTestCausalConv f g).hasCompactSupport n)
    (fun k ↦ ?_) hlim_rhs
  have hdecomp : ⇑(posTestCausalConv (u k) (v k) - posTestCausalConv f g) =
      PaleyWiener.causalConv ⇑(u k) ⇑(v k - g) + PaleyWiener.causalConv ⇑g ⇑(u k - f) := by
    ext t
    have h1 := congr_fun (causalConv_sub_right ha₀₁ (u k).continuous (hsupp₁ k)
      (v k).continuous g.continuous) t
    have h2 := congr_fun (causalConv_sub_right ha₀₂ g.continuous hg_supp
      (u k).continuous f.continuous) t
    have hc1 := causalConv_comm ha₀₁ ha₀₂ (hsupp₁ k) hg_supp t
    have hc2 := causalConv_comm ha₀₁ ha₀₂ hf_supp hg_supp t
    have hv_sub : ⇑(v k - g) = ⇑(v k) - ⇑g := rfl
    have hu_sub : ⇑(u k - f) = ⇑(u k) - ⇑f := rfl
    change PaleyWiener.causalConv ⇑(u k) ⇑(v k) t - PaleyWiener.causalConv ⇑f ⇑g t =
      PaleyWiener.causalConv ⇑(u k) ⇑(v k - g) t + PaleyWiener.causalConv ⇑g ⇑(u k - f) t
    rw [hv_sub, hu_sub, h1, h2]
    dsimp only [Pi.sub_apply]
    rw [← hc1, ← hc2]
    ring
  rw [hdecomp]
  have hvk_supp : IsSupportedOnIcc ⇑(v k - g) a₀₂ a₂ :=
    fun t ht ↦ by simp [hsupp₂ k t ht, hg_supp t ht]
  have huk_supp : IsSupportedOnIcc ⇑(u k - f) a₀₁ a₁ :=
    fun t ht ↦ by simp [hsupp₁ k t ht, hf_supp t ht]
  have hd_add := derivSupSeminorm_add_le
    (contDiff_causalConv ha₀₁ ha₁ ha₀₂ ha₂ (u k).contDiff (hsupp₁ k) (v k - g).contDiff hvk_supp)
    (isSupportedOnIcc_causalConv (hsupp₁ k) hvk_supp).hasCompactSupport
    (contDiff_causalConv ha₀₂ ha₂ ha₀₁ ha₁ g.contDiff hg_supp (u k - f).contDiff huk_supp)
    (isSupportedOnIcc_causalConv hg_supp huk_supp).hasCompactSupport n
  exact hd_add.trans (add_le_add
    (derivSupSeminorm_causalConv_le ha₀₁ ha₁ ha₀₂ ha₂ (u k).contDiff (hsupp₁ k)
      (v k - g).contDiff hvk_supp n)
    (derivSupSeminorm_causalConv_le ha₀₂ ha₂ ha₀₁ ha₁ g.contDiff hg_supp
      (u k - f).contDiff huk_supp n))

/-- Joint sequential continuity of `posTestCausalConjConv` in `IsSeqTendstoPosTest`. -/
theorem IsSeqTendstoPosTest.causalConjConv {u v : ℕ → 𝓓(posHalfLine, ℂ)}
    {f g : 𝓓(posHalfLine, ℂ)} (hu : IsSeqTendstoPosTest u f) (hv : IsSeqTendstoPosTest v g) :
    IsSeqTendstoPosTest (fun k ↦ posTestCausalConjConv (u k) (v k))
      (posTestCausalConjConv f g) :=
  hu.causalConv hv.star

/-- Non-vanishing witness for `posTestCausalConjConv` evaluated on `posBump12Test`. -/
theorem posTestCausalConjConv_posBump12Test_ne_zero :
    posTestCausalConjConv posBump12Test posBump12Test ≠ 0 := fun h ↦ by
  have hlap := oneSidedLaplace_causalConjConv_self_ofReal zero_lt_one contDiff_posBump12.continuous
    isSupportedOnIcc_posBump12 0
  have h0 : causalConjConv posBump12 posBump12 = 0 := by
    ext t; exact congr_fun (congr_arg DFunLike.coe h) t
  rw [h0, Complex.ofReal_zero, oneSidedLaplace_zero_left] at hlap
  have hnorm_zero : ‖oneSidedLaplace posBump12 0‖ = 0 :=
    sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hlap.symm)
  exact oneSidedLaplace_posBump12_zero_ne_zero (norm_eq_zero.mp hnorm_zero)

end PaleyWiener

end CausalConvolution
