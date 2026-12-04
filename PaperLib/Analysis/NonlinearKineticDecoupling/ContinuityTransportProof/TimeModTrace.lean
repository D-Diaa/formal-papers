module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.RenormalizedHelpers
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModHelpers
public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.WeakStarLimits

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spatial Pairing Traces and Global Logarithmic-Cutoff Balance

Provides the 1D continuous trace infrastructure connecting the distributional renormalized
continuity equation to time-continuous $L^{p'}$ representatives and the integrated renormalized
balance identity:

1. **Smooth bounded arctan truncation** (`arctanTrunc`, `properties_comp_arctanTrunc`):
   $\tau_k(s) = k \arctan(s / k)$ and the bounded-$L^\infty$ / Lipschitz renormalizers
   $\beta_k = \beta \circ \tau_k$, uniformly dominated by $|s|^{p'}$ in both value and defect.
2. **Spatial Pairing Extension** (`exists_continuousOn_spatial_pairing_of_renorm`,
   `exists_continuousOn_weak_spatial_pairing`): upgrades the distributional renormalized
   continuity equation against product test functions $\eta(t) \zeta(x)$ to a continuous trace
   $F_\zeta \in C([0, T])$ realizing $\int \beta(u(t)) \zeta$ for a.e. $t \in (0, T)$.
3. **Global Spatial Balance via Log-Cutoff** (`exists_continuousOn_global_balance_of_bdd`,
   `exists_continuousOn_global_balance_of_renorm`): sends $R \to \infty$ in
   `timeModLogCutoff R` under the linear-growth drift decomposition
   $\|b\| / (1 + \|x\|) = b_1 + b_2 \in L^1((0, T); L^1 + L^\infty)$ and then passes $k \to \infty$
   in $\beta \circ \tau_k$ to obtain the global continuous trace of
   $t \mapsto \int_{\mathbb{R}^d} \beta(u(t, x))\,dx$ for every admissible balance renormalizer
   $\beta$ ($1 \le p' < \infty$).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Smooth Bounded Arctan Truncation -/

section ArctanTrunc

/-- Smooth bounded odd truncation $\tau_k(s) = k \arctan(s / k)$ for $k > 0$. -/
def arctanTrunc (k s : ℝ) : ℝ := k * Real.arctan (s / k)

@[simp, grind =]
lemma arctanTrunc_apply (k s : ℝ) : arctanTrunc k s = k * Real.arctan (s / k) := rfl

lemma arctanTrunc_zero (k : ℝ) : arctanTrunc k 0 = 0 := by simp [arctanTrunc]

lemma contDiff_arctanTrunc (k : ℝ) : ContDiff ℝ ∞ (arctanTrunc k) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const k))

lemma hasDerivAt_arctanTrunc {k : ℝ} (hk : 0 < k) (s : ℝ) :
    HasDerivAt (arctanTrunc k) (1 / (1 + (s / k) ^ 2)) s := by
  have h := (Real.hasDerivAt_arctan (s / k)).comp s ((hasDerivAt_id s).div_const k)
  have hm := h.const_mul k
  refine hm.congr_deriv ?_
  field_simp [hk.ne']

lemma deriv_arctanTrunc {k : ℝ} (hk : 0 < k) (s : ℝ) :
    deriv (arctanTrunc k) s = 1 / (1 + (s / k) ^ 2) :=
  (hasDerivAt_arctanTrunc hk s).deriv

lemma deriv_arctanTrunc_pos {k : ℝ} (hk : 0 < k) (s : ℝ) :
    0 < deriv (arctanTrunc k) s := by
  rw [deriv_arctanTrunc hk s]; positivity

lemma deriv_arctanTrunc_le_one {k : ℝ} (hk : 0 < k) (s : ℝ) :
    deriv (arctanTrunc k) s ≤ 1 := by
  rw [deriv_arctanTrunc hk s]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg (s / k)]) (by positivity)

lemma abs_deriv_arctanTrunc_le_one {k : ℝ} (hk : 0 < k) (s : ℝ) :
    |deriv (arctanTrunc k) s| ≤ 1 := by
  rw [abs_of_pos (deriv_arctanTrunc_pos hk s)]
  exact deriv_arctanTrunc_le_one hk s

lemma abs_arctanTrunc_eq {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    |arctanTrunc k s| = k * Real.arctan (|s| / k) := by
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · simp [arctanTrunc]
  · rw [arctanTrunc_apply, abs_mul, abs_of_pos hkpos]
    rcases le_total 0 s with hs | hs
    · have hnn : 0 ≤ Real.arctan (s / k) :=
        Real.arctan_nonneg.mpr (div_nonneg hs hkpos.le)
      rw [abs_of_nonneg hnn, abs_of_nonneg hs]
    · have hneg : s / k = -((-s) / k) := by ring
      rw [hneg, Real.arctan_neg, abs_neg,
        abs_of_nonneg (Real.arctan_nonneg.mpr (div_nonneg (neg_nonneg.mpr hs) hkpos.le)),
        abs_of_nonpos hs]

lemma abs_arctanTrunc_le_abs {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    |arctanTrunc k s| ≤ |s| := by
  rw [abs_arctanTrunc_eq hk s]
  have h := arctanTailRenorm_nonneg hk s
  rw [arctanTailRenorm_apply] at h
  linarith

lemma abs_arctanTrunc_le_mul {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    |arctanTrunc k s| ≤ 2 * k := by
  rw [abs_arctanTrunc_eq hk s]
  have hlt : Real.arctan (|s| / k) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith

lemma abs_sub_arctanTrunc_eq_arctanTailRenorm {k : ℝ} (hk : 0 < k) (s : ℝ) :
    |s - arctanTrunc k s| = arctanTailRenorm k s := by
  rcases le_total 0 s with hs | hs
  · have h1 : arctanTrunc k s ≤ s := by
      have h := arctanTailRenorm_nonneg hk.le s
      rw [arctanTailRenorm_apply, abs_of_nonneg hs] at h
      linarith [arctanTrunc_apply k s]
    rw [abs_of_nonneg (sub_nonneg.mpr h1), arctanTailRenorm_apply, abs_of_nonneg hs,
      arctanTrunc_apply]
  · have hneg : arctanTrunc k s = -arctanTrunc k (-s) := by
      simp [arctanTrunc, neg_div, Real.arctan_neg]
    have h1 : arctanTrunc k (-s) ≤ -s := by
      have h := arctanTailRenorm_nonneg hk.le (-s)
      rw [arctanTailRenorm_apply, abs_of_nonneg (neg_nonneg.mpr hs)] at h
      linarith [arctanTrunc_apply k (-s)]
    have hle : s - arctanTrunc k s ≤ 0 := by linarith
    rw [abs_of_nonpos hle, hneg, arctanTailRenorm_apply, abs_of_nonpos hs, arctanTrunc_apply]
    ring

lemma abs_mul_deriv_arctanTrunc_le_abs_arctanTrunc {k : ℝ} (hk : 0 < k) (s : ℝ) :
    |s * deriv (arctanTrunc k) s| ≤ |arctanTrunc k s| := by
  rw [abs_mul, abs_of_pos (deriv_arctanTrunc_pos hk s), abs_arctanTrunc_eq hk.le s,
    deriv_arctanTrunc hk s]
  have h := arctanTailRenorm_defect_nonneg hk s
  rw [abs_mul_deriv_arctanTailRenorm_le hk s, arctanTailRenorm_apply] at h
  have hrew : |s| * (1 / (1 + (s / k) ^ 2)) = |s| - |s| * (s ^ 2 / (s ^ 2 + k ^ 2)) := by
    have hpos : s ^ 2 + k ^ 2 ≠ 0 := by positivity
    field_simp [hk.ne']; ring
  linarith

lemma tendsto_arctanTrunc_atTop (s : ℝ) :
    Tendsto (fun k : ℝ ↦ arctanTrunc k s) atTop (𝓝 s) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hnorm : Tendsto (fun k : ℝ ↦ ‖arctanTrunc k s - s‖) atTop (𝓝 0) := by
    refine (tendsto_arctanTailRenorm_atTop s).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (abs_sub_arctanTrunc_eq_arctanTailRenorm hk s).symm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

lemma tendsto_deriv_arctanTrunc_atTop (s : ℝ) :
    Tendsto (fun k : ℝ ↦ deriv (arctanTrunc k) s) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℝ ↦ (s / k) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := s)).div_atTop tendsto_id).pow 2
  have h1 : Tendsto (fun k : ℝ ↦ 1 / (1 + (s / k) ^ 2)) atTop (𝓝 1) := by
    have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ (by norm_num)
    rw [add_zero, inv_one] at hinv
    exact hinv.congr fun k ↦ (one_div _).symm
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (deriv_arctanTrunc hk s).symm

/-- Composition $\beta_k(s) = \beta(\tau_k(s))$ for any $C^1$ balance renormalizer $\beta$ with
$\beta(0) = 0$ and $|\beta(s)|, |s \beta'(s)| \le C |s|^q$ ($q \ge 1$): simultaneously bounded in
$L^\infty(\mathbb{R})$, Lipschitz on $\mathbb{R}$, and uniformly dominated by $|s|^q$ in both value
and defect! -/
lemma properties_comp_arctanTrunc {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β) (hβ0 : β 0 = 0)
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q)
    (hβ_val : ∀ s : ℝ, |β s| ≤ C * |s| ^ q)
    (hβ_der : ∀ s : ℝ, |s * deriv β s| ≤ C * |s| ^ q)
    {k : ℝ} (hk : 0 < k) :
    ContDiff ℝ 1 (fun s ↦ β (arctanTrunc k s)) ∧
    β (arctanTrunc k 0) = 0 ∧
    (∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
      (∀ s : ℝ, |β (arctanTrunc k s)| ≤ B₀) ∧
      (∀ s : ℝ, |deriv (fun r ↦ β (arctanTrunc k r)) s| ≤ B₁)) ∧
    (∀ s : ℝ, |β (arctanTrunc k s)| ≤ C * |s| ^ q) ∧
    (∀ s : ℝ, |s * deriv (fun r ↦ β (arctanTrunc k r)) s| ≤ C * |s| ^ q) ∧
    (∀ s : ℝ,
      |s * deriv (fun r ↦ β (arctanTrunc k r)) s - β (arctanTrunc k s)| ≤ 2 * C * |s| ^ q) := by
  have hcd : ContDiff ℝ 1 (fun s ↦ β (arctanTrunc k s)) :=
    hβ_c1.comp ((contDiff_arctanTrunc k).of_le (by simp))
  have h0 : β (arctanTrunc k 0) = 0 := by simp [hβ0]
  have hchain : ∀ s : ℝ, deriv (fun r ↦ β (arctanTrunc k r)) s =
      deriv β (arctanTrunc k s) * deriv (arctanTrunc k) s := fun s ↦ by
    have hd1 := (hβ_c1.differentiable one_ne_zero (arctanTrunc k s)).hasDerivAt
    have hd2 := hasDerivAt_arctanTrunc hk s
    exact (hd1.comp s hd2).deriv.trans (by rw [hd2.deriv])
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -(2 * k)) (b := 2 * k)).exists_bound_of_continuousOn
    hβ_c1.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -(2 * k)) (b := 2 * k)).exists_bound_of_continuousOn
    (hβ_c1.continuous_deriv le_rfl).continuousOn
  have htau_mem : ∀ s : ℝ, arctanTrunc k s ∈ Set.Icc (-(2 * k)) (2 * k) := fun s ↦
    abs_le.mp (abs_arctanTrunc_le_mul hk.le s)
  have hb0 : ∀ s : ℝ, |β (arctanTrunc k s)| ≤ max M₀ 0 := fun s ↦
    (hM₀ _ (htau_mem s)).trans (le_max_left _ _)
  have hb1 : ∀ s : ℝ, |deriv (fun r ↦ β (arctanTrunc k r)) s| ≤ max M₁ 0 := fun s ↦ by
    rw [hchain s, abs_mul]
    calc |deriv β (arctanTrunc k s)| * |deriv (arctanTrunc k) s|
        ≤ max M₁ 0 * 1 :=
          mul_le_mul ((hM₁ _ (htau_mem s)).trans (le_max_left _ _))
            (abs_deriv_arctanTrunc_le_one hk s) (abs_nonneg _) (le_max_right _ _)
      _ = max M₁ 0 := mul_one _
  have hval : ∀ s : ℝ, |β (arctanTrunc k s)| ≤ C * |s| ^ q := fun s ↦
    (hβ_val (arctanTrunc k s)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_arctanTrunc_le_abs hk.le s) hq.le) hC)
  have hsder : ∀ s : ℝ, |s * deriv (fun r ↦ β (arctanTrunc k r)) s| ≤ C * |s| ^ q := fun s ↦ by
    rw [hchain s, show s * (deriv β (arctanTrunc k s) * deriv (arctanTrunc k) s) =
      (s * deriv (arctanTrunc k) s) * deriv β (arctanTrunc k s) by ring, abs_mul]
    calc |s * deriv (arctanTrunc k) s| * |deriv β (arctanTrunc k s)|
        ≤ |arctanTrunc k s| * |deriv β (arctanTrunc k s)| :=
          mul_le_mul_of_nonneg_right (abs_mul_deriv_arctanTrunc_le_abs_arctanTrunc hk s)
            (abs_nonneg _)
      _ = |arctanTrunc k s * deriv β (arctanTrunc k s)| := (abs_mul _ _).symm
      _ ≤ C * |arctanTrunc k s| ^ q := hβ_der (arctanTrunc k s)
      _ ≤ C * |s| ^ q :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (abs_arctanTrunc_le_abs hk.le s) hq.le) hC
  have hdef : ∀ s : ℝ,
      |s * deriv (fun r ↦ β (arctanTrunc k r)) s - β (arctanTrunc k s)| ≤ 2 * C * |s| ^ q :=
    fun s ↦ (abs_sub _ _).trans (by linarith [hsder s, hval s])
  exact ⟨hcd, h0, ⟨max M₀ 0, max M₁ 0, le_max_right _ _, le_max_right _ _, hb0, hb1⟩,
    hval, hsder, hdef⟩

end ArctanTrunc

/-! ### Section 2: Spatial Pairing Extension from Distributional Renormalization -/

section SpatialPairing

lemma isSmoothCompactTestOn_prod {d : ℕ} {T : ℝ}
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Ioo 0 T)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) (fun q ↦ η q.1 * ζ q.2) := by
  refine ⟨(hη_cd.comp contDiff_fst).mul (hζ_cd.comp contDiff_snd), ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (hη_cs.isCompact.prod hζ_cs.isCompact)
      fun q hq ↦ ?_
    rw [Function.mem_support] at hq
    exact ⟨subset_tsupport η fun h0 ↦ hq (by simp [h0]),
      subset_tsupport ζ fun h0 ↦ hq (by simp [h0])⟩
  · refine (closure_minimal ?_ (isClosed_tsupport η |>.prod (isClosed_tsupport ζ))).trans
      (Set.prod_mono hη_sub (subset_univ _))
    intro q hq
    rw [Function.mem_support] at hq
    exact ⟨subset_tsupport η fun h0 ↦ hq (by simp [h0]),
      subset_tsupport ζ fun h0 ↦ hq (by simp [h0])⟩

lemma deriv_fst_prod {d : ℕ} (η : ℝ → ℝ) (hη : Differentiable ℝ η)
    (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ η s * ζ q.2) q.1 = deriv η q.1 * ζ q.2 :=
  ((hη q.1).hasDerivAt.mul_const (ζ q.2)).deriv

lemma fderiv_snd_prod {d : ℕ} (η : ℝ → ℝ) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ : Differentiable ℝ ζ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ η q.1 * ζ x) q.2 = η q.1 • fderiv ℝ ζ q.2 :=
  ((hζ q.2).hasFDerivAt.const_mul (η q.1)).fderiv

/-- Upgrades the distributional renormalized continuity equation tested against $\eta(t) \zeta(x)$
to a continuous trace $F_\zeta \in C([0, T])$ agreeing a.e. on $(0, T)$ with
$t \mapsto \int \beta(u(t, x)) \zeta(x)\,dx$. -/
lemma exists_continuousOn_spatial_pairing_of_renorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    (hβ_bd : p' ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |deriv β s| ≤ C)
    (h_renorm : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q) = 0)
    (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    let Gζ : ℝ → ℝ := fun t ↦ ∫ x,
      (fderiv ℝ ζ x (β (u t x) • b t x) -
        (∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) *
          (u t x * deriv β (u t x) - β (u t x)) * ζ x)
    IntegrableOn (fun t ↦ ∫ x, β (u t x) * ζ x) (Set.Ioo 0 T) volume ∧
    IntegrableOn Gζ (Set.Ioo 0 T) volume ∧
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc 0 T) ∧
      (fun t ↦ ∫ x, β (u t x) * ζ x) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, Gζ s := by
  intro Gζ
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ζ
  have hK : IsCompact K := hζ_cs.isCompact
  obtain ⟨Cζ, hCζ⟩ := hζ_cs.exists_bound_of_continuous hζ_cd.continuous
  obtain ⟨CDζ, hCDζ⟩ := (hζ_cs.fderiv ℝ).exists_bound_of_continuous
    (hζ_cd.continuous_fderiv (by simp))
  have hA_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) * ζ q.2)
      (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_comp_renorm hpp' hu_meas hu_bdd hβ_c1 hβ_bd hK)
      (hζ_cd.continuous.comp continuous_snd) fun q ↦ hCζ q.2
  have hA_univ : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) * ζ q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
      have h0 : ζ q.2 = 0 := eq_zero_of_notMem_tsupport fun h ↦ hqK ⟨hq.1, h⟩
      simp [h0]) hA_K
  have hB1_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2)) (Set.Ioo 0 T ×ˢ K) volume := by
    have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp hu_meas hu_bdd hβ_c1 hβ_bd hK
    have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2))
        (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      ((continuous_fst : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
        (continuous_snd : Continuous (fun p :
          (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
        ).comp_aestronglyMeasurable
        (((hζ_cd.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable.prodMk
          hβb.aestronglyMeasurable)
    refine (hβb.norm.const_mul (max CDζ 0)).mono' hm (ae_of_all _ fun q ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hCDζ q.2).trans (le_max_left _ _)) (norm_nonneg _))
  have hB2_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
        (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2)
      (Set.Ioo 0 T ×ˢ K) volume :=
    integrableOn_mul_of_continuous_bound
      (integrableOn_div_mul_defect hpp' hDb_meas hdiv_lp hu_meas hu_bdd hβ_c1 hβ_bd hK)
      (hζ_cd.continuous.comp continuous_snd) fun q ↦ hCζ q.2
  have hB_univ : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2) -
        (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
          (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    integrableOn_univ_of_compact_support hK (fun q hq hqK ↦ by
      have hn : q.2 ∉ tsupport ζ := fun h ↦ hqK ⟨hq.1, h⟩
      have h0 : ζ q.2 = 0 := eq_zero_of_notMem_tsupport hn
      have hD0 : fderiv ℝ ζ q.2 = 0 := by
        have hev : ζ =ᶠ[𝓝 q.2] 0 :=
          Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hn)
            fun y hy ↦ eq_zero_of_notMem_tsupport hy
        simpa using hev.fderiv_eq
      simp [h0, hD0]) (hB1_K.sub hB2_K)
  set fζ : ℝ → ℝ := fun t ↦ ∫ x, β (u t x) * ζ x
  have hA_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) * ζ q.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    rwa [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
  have hB_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2) -
        (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
          (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    rwa [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
  have hfζ_int : IntegrableOn fζ (Set.Ioo 0 T) volume := hA_prod.integral_prod_left
  have hGζ_int : IntegrableOn Gζ (Set.Ioo 0 T) volume := hB_prod.integral_prod_left
  refine ⟨hfζ_int, hGζ_int, exists_continuousOn_primitive_of_weak_deriv hT hfζ_int hGζ_int ?_⟩
  intro η hη_cd hη_cs hη_sub
  set φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ η q.1 * ζ q.2
  have hφ_test : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ :=
    isSmoothCompactTestOn_prod hη_cd hη_cs hη_sub hζ_cd hζ_cs
  have hzero := h_renorm φ hφ_test
  obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨CDη, hCDη⟩ := hη_cs.deriv.exists_bound_of_continuous (hη_cd.continuous_deriv (by simp))
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable (by simp)
  have hζ_diff : Differentiable ℝ ζ := hζ_cd.differentiable (by simp)
  have hAη_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv η q.1 * (β (u q.1 q.2) * ζ q.2))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    refine (hA_prod.norm.const_mul (max CDη 0)).mono'
      (((hη_cd.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable.mul
        hA_prod.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul ((hCDη q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  have hBη_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      η q.1 * (fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2) -
        (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
          (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    refine (hB_prod.norm.const_mul (max Cη 0)).mono'
      ((hη_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
        hB_prod.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul ((hCη q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  have hrew_integrand : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
        (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
          (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q =
      deriv η q.1 * (β (u q.1 q.2) * ζ q.2) +
        η q.1 * (fderiv ℝ ζ q.2 (β (u q.1 q.2) • b q.1 q.2) -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * ζ q.2) := fun q ↦ by
    dsimp only [φ]
    rw [deriv_fst_prod η hη_diff ζ q, fderiv_snd_prod η hζ_diff q, smul_apply, smul_eq_mul]
    ring
  rw [volume_prod_restrict_Ioo_univ] at hzero
  simp_rw [hrew_integrand] at hzero
  rw [integral_add hAη_prod hBη_prod, integral_prod _ hAη_prod, integral_prod _ hBη_prod] at hzero
  have hlhs : (∫ t in Set.Ioo 0 T, ∫ x, deriv η t * (β (u t x) * ζ x)) =
      ∫ t in Set.Ioo 0 T, fζ t * deriv η t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  have hrhs : (∫ t in Set.Ioo 0 T, ∫ x, η t *
      (fderiv ℝ ζ x (β (u t x) • b t x) -
        (∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) *
          (u t x * deriv β (u t x) - β (u t x)) * ζ x)) =
      ∫ t in Set.Ioo 0 T, Gζ t * η t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  linarith [hzero, hlhs, hrhs]

/-- Also provides the weak-transport spatial pairing trace
($u \partial_t \varphi + u b \cdot \nabla \varphi = 0$) against $\zeta \in C_c^\infty(\mathbb{R}^d)$
directly, without requiring $Db$. -/
lemma exists_continuousOn_weak_spatial_pairing {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)) = 0)
    (ζ : EuclideanSpace ℝ (Fin d) → ℝ) (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc 0 T) ∧
      (fun t ↦ ∫ x, u t x * ζ x) =ᵐ[volume.restrict (Set.Ioo 0 T)] F := by
  have h := exists_continuousOn_spatial_pairing_of_renorm hT hpp'
    hb_meas (Db := fun _ _ ↦ 0) measurable_const hb_lp
    (by simp [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 from rfl])
    hu_meas hu_bdd (β := id) contDiff_id (fun _ ↦ ⟨1, zero_le_one, fun _ ↦ by simp⟩)
    (fun φ hφ ↦ by
      simpa [deriv_id''] using hu_weak φ hφ) ζ hζ_cd hζ_cs
  obtain ⟨_, _, F, hF_cont, hF_ae, _⟩ := h
  exact ⟨F, hF_cont, hF_ae⟩

end SpatialPairing

/-! ### Section 3: Global Spatial Balance via Logarithmic Cutoff for Bounded Renormalizers -/

section GlobalLogCutoffBalance

/-- Passes $R \to \infty$ in `timeModLogCutoff R` to obtain the global 1D continuous primitive of
$t \mapsto \int_{\mathbb{R}^d} \beta(u(t, x))\,dx$ whenever $p' < \infty$ and
$\beta \in C^1(\mathbb{R})$ satisfies $|\beta(s)| \le B_0$ (for the $b_1 \in L^1_t L^1_x$ flux
error), $|\beta'(s)| \le B_1$, $|\beta(s)| \le C_0 |s|^{p'}$ (for the $b_2 \in L^1_t L^\infty_x$
flux error and global spatial integrability), and $|\mathrm{defect}(\beta, s)| \le C_1 |s|^{p'}$. -/
lemma exists_continuousOn_global_balance_of_bdd {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') (hp'_top : p' ≠ ⊤)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hgrowth : ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β)
    {B₀ C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hβ_bdd : ∀ s : ℝ, |β s| ≤ B₀)
    (hβ_pow : ∀ s : ℝ, |β s| ≤ C₀ * |s| ^ p'.toReal)
    (hβ_def_pow : ∀ s : ℝ, |s * deriv β s - β s| ≤ C₁ * |s| ^ p'.toReal)
    (h_renorm : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (β (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
          (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
            (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φ q) = 0) :
    let divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
    let g_glob : ℝ → ℝ := fun t ↦ -∫ x, divb t x * (u t x * deriv β (u t x) - β (u t x))
    IntegrableOn (fun t ↦ ∫ x, β (u t x)) (Set.Ioo 0 T) volume ∧
    IntegrableOn g_glob (Set.Ioo 0 T) volume ∧
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc 0 T) ∧
      (fun t ↦ ∫ x, β (u t x)) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, g_glob s := by
  intro divb g_glob
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
  have hq_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  obtain ⟨M, hM0, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  -- Global spacetime integrability of `|u|^{p'}` on `(0, T) × ℝ^d`
  have hu_rpow_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal ≤ ENNReal.ofReal (M ^ p'.toReal) := by
    filter_upwards [hMt] with t ⟨hut_mem, hut_le⟩
    have hlp := hut_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top hut_mem.aestronglyMeasurable] at hlp
    calc ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal
        = ((∫⁻ x, ‖u t x‖ₑ ^ p'.toReal) ^ (1 / p'.toReal)) ^ p'.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal M) ^ p'.toReal := ENNReal.rpow_le_rpow hlp hq_pos.le
      _ = ENNReal.ofReal (M ^ p'.toReal) := ENNReal.ofReal_rpow_of_nonneg hM0 hq_pos.le
  have hu_rpow_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |u q.1 q.2| ^ p'.toReal)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |u q.1 q.2| ^ p'.toReal) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le).measurable.comp hu_meas
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ‖|u t x| ^ p'.toReal‖ₑ ≤ ENNReal.ofReal (M ^ p'.toReal) := by
      filter_upwards [hu_rpow_slice] with t ht
      have heq_x : ∀ x, ‖|u t x| ^ p'.toReal‖ₑ = ‖u t x‖ₑ ^ p'.toReal := fun x ↦ by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le, Real.eNorm_eq_ofReal_abs]
      simp_rw [heq_x]; exact ht
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖|u t x| ^ p'.toReal‖ₑ
        ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (M ^ p'.toReal) := lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (M ^ p'.toReal) * volume (Set.Ioo (0 : ℝ) T) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  have hβu_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    refine (hu_rpow_prod.const_mul C₀).mono'
      ((hβ_c1.continuous.measurable.comp hu_meas).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hβ_pow (u q.1 q.2))
  have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
  have hdiv_def_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hdef_cont : Continuous (fun s ↦ s * deriv β s - β s) :=
      (continuous_id.mul (hβ_c1.continuous_deriv le_rfl)).sub hβ_c1.continuous
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))) :=
      hdiv_meas.mul (hdef_cont.measurable.comp hu_meas)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ‖divb t x * (u t x * deriv β (u t x) - β (u t x))‖ₑ ≤
          ENNReal.ofReal (C₁ * M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume := by
      filter_upwards [hu_rpow_slice] with t hut_int
      have hm_d : AEStronglyMeasurable (divb t) volume :=
        (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have hd_le : ∀ᵐ x ∂volume, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume :=
        (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun _ hx ↦
          hx.trans (eLpNorm_exponent_top hm_d).ge
      have hmeas_ut : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u t x‖ₑ ^ p'.toReal :=
        (hu_meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _
      calc ∫⁻ x, ‖divb t x * (u t x * deriv β (u t x) - β (u t x))‖ₑ
          ≤ ∫⁻ x, eLpNorm (divb t) ⊤ volume *
              (ENNReal.ofReal C₁ * ‖u t x‖ₑ ^ p'.toReal) := by
            refine lintegral_mono_ae (hd_le.mono fun x hx ↦ ?_)
            rw [eNorm_mul]
            refine mul_le_mul' hx ?_
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
              ← ENNReal.ofReal_mul hC₁]
            exact ENNReal.ofReal_le_ofReal (hβ_def_pow _)
        _ = eLpNorm (divb t) ⊤ volume * (ENNReal.ofReal C₁ * ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal) := by
            rw [lintegral_const_mul _ (f := fun x ↦ ENNReal.ofReal C₁ * ‖u t x‖ₑ ^ p'.toReal)
              (measurable_const.mul hmeas_ut), lintegral_const_mul _ hmeas_ut]
        _ ≤ eLpNorm (divb t) ⊤ volume * (ENNReal.ofReal C₁ * ENNReal.ofReal (M ^ p'.toReal)) :=
            mul_le_mul_right (mul_le_mul_right hut_int _) _
        _ = ENNReal.ofReal (C₁ * M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume := by
            rw [← ENNReal.ofReal_mul hC₁, mul_comm]
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖divb t x * (u t x * deriv β (u t x) - β (u t x))‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            ENNReal.ofReal (C₁ * M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (C₁ * M ^ p'.toReal) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (divb t) ⊤ volume :=
          lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hdiv_meas)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiv_lp
  set f_glob : ℝ → ℝ := fun t ↦ ∫ x, β (u t x)
  have hf_glob_int : IntegrableOn f_glob (Set.Ioo 0 T) volume := hβu_prod.integral_prod_left
  have hg_glob_int : IntegrableOn g_glob (Set.Ioo 0 T) volume :=
    hdiv_def_prod.integral_prod_left.neg
  refine ⟨hf_glob_int, hg_glob_int,
    exists_continuousOn_primitive_of_weak_deriv hT hf_glob_int hg_glob_int ?_⟩
  intro η hη_cd hη_cs hη_sub
  obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨CDη, hCDη⟩ := hη_cs.deriv.exists_bound_of_continuous (hη_cd.continuous_deriv (by simp))
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable (by simp)
  set ζn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ timeModLogCutoff ((n : ℝ) + 1)
  have hζn_lim : ∀ x : EuclideanSpace ℝ (Fin d), Tendsto (fun n : ℕ ↦ ζn n x) atTop (𝓝 1) :=
    fun x ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (Real.log (2 + ‖x‖ ^ 2)))] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : Real.log (2 + ‖x‖ ^ 2) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hpos]
        have hc : Real.log (2 + ‖x‖ ^ 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
        linarith
      exact (timeModLogCutoff_eq_one_of_le hpos hle).symm
  -- 1. Dominated convergence of the time-derivative term
  have hlhs_lim : Tendsto (fun n : ℕ ↦
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ, β (u q.1 q.2) * (deriv η q.1 * ζn n q.2))
      atTop (𝓝 (∫ t in Set.Ioo 0 T, f_glob t * deriv η t)) := by
    have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        max CDη 0 * ‖β (u q.1 q.2)‖)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := hβu_prod.norm.const_mul _
    have hlim_prod : Tendsto (fun n : ℕ ↦
        ∫ q, β (u q.1 q.2) * (deriv η q.1 * ζn n q.2)
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume))
        atTop (𝓝 (∫ q, β (u q.1 q.2) * deriv η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume))) := by
      refine tendsto_integral_of_dominated_convergence (fun q ↦ max CDη 0 * ‖β (u q.1 q.2)‖)
        (fun n ↦ hβu_prod.aestronglyMeasurable.mul
          (((hη_cd.continuous_deriv (by simp)).comp continuous_fst).mul
            ((contDiff_timeModLogCutoff _).continuous.comp continuous_snd)).aestronglyMeasurable)
        hdom (fun n ↦ ae_of_all _ fun q ↦ ?_)
        (ae_of_all _ fun q ↦ by
          simpa using ((hζn_lim q.2).const_mul (deriv η q.1)).const_mul (β (u q.1 q.2)))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
      calc ‖β (u q.1 q.2)‖ * (‖deriv η q.1‖ * ζn n q.2)
          ≤ ‖β (u q.1 q.2)‖ * (max CDη 0 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul ((hCDη q.1).trans (le_max_left _ _))
                (timeModLogCutoff_le_one _ _) (timeModLogCutoff_nonneg _ _) (le_max_right _ _))
              (norm_nonneg _)
        _ = max CDη 0 * ‖β (u q.1 q.2)‖ := by ring
    have hprod_eq : (∫ q, β (u q.1 q.2) * deriv η q.1
        ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) =
        ∫ t in Set.Ioo 0 T, f_glob t * deriv η t := by
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) * deriv η q.1)
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        refine hdom.mono' (hβu_prod.aestronglyMeasurable.mul
          ((hη_cd.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul ((hCDη q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _)
          (le_max_right _ _)
      rw [integral_prod _ hi]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      change ∫ y, β (u t y) * deriv η t = f_glob t * deriv η t
      exact integral_mul_const _ _
    simpa only [volume_prod_restrict_Ioo_univ, hprod_eq] using hlim_prod
  -- 2. Dominated convergence of the divergence-defect term
  have hdiv_lim : Tendsto (fun n : ℕ ↦
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * (η q.1 * ζn n q.2))
      atTop (𝓝 (-∫ t in Set.Ioo 0 T, g_glob t * η t)) := by
    have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        max Cη 0 * ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := hdiv_def_prod.norm.const_mul _
    have hlim_prod : Tendsto (fun n : ℕ ↦
        ∫ q, divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) *
          (η q.1 * ζn n q.2) ∂((volume.restrict (Set.Ioo 0 T)).prod volume))
        atTop (𝓝 (∫ q, divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume))) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun n ↦ hdiv_def_prod.aestronglyMeasurable.mul
          (((hη_cd.continuous.comp continuous_fst).mul
            ((contDiff_timeModLogCutoff _).continuous.comp continuous_snd)).aestronglyMeasurable))
        hdom (fun n ↦ ae_of_all _ fun q ↦ ?_)
        (ae_of_all _ fun q ↦ by
          simpa using ((hζn_lim q.2).const_mul (η q.1)).const_mul _)
      rw [norm_mul _ (η q.1 * ζn n q.2), norm_mul (η q.1),
        Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
      calc ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖ *
              (‖η q.1‖ * ζn n q.2)
          ≤ ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖ *
              (max Cη 0 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul ((hCη q.1).trans (le_max_left _ _))
                (timeModLogCutoff_le_one _ _) (timeModLogCutoff_nonneg _ _) (le_max_right _ _))
              (norm_nonneg _)
        _ = max Cη 0 * ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖ := by
            ring
    have hprod_eq : (∫ q, divb q.1 q.2 *
        (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * η q.1
        ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) =
        -∫ t in Set.Ioo 0 T, g_glob t * η t := by
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * η q.1)
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        refine hdom.mono' (hdiv_def_prod.aestronglyMeasurable.mul
          (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul ((hCη q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _)
          (le_max_right _ _)
      rw [integral_prod _ hi, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      change ∫ y, divb t y * (u t y * deriv β (u t y) - β (u t y)) * η t = -(g_glob t * η t)
      dsimp only [g_glob]
      rw [integral_mul_const]; ring
    simpa only [volume_prod_restrict_Ioo_univ, hprod_eq] using hlim_prod
  -- 3. Vanishing of the spatial gradient cutoff error via `b₁ ∈ L^1_t L^1_x` and `b₂ ∈ L^1_t L^∞_x`
  obtain ⟨b₁, b₂, hb₁_meas, hb₂_meas, hb₁_int, hb₂_lp, hb_decomp⟩ := hgrowth
  obtain ⟨Ccut, hCcut0, hCcut⟩ := exists_timeModLogCutoff_fderiv_const (d := d)
  have hb₁_prod : Integrable (Function.uncurry b₁)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    rwa [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
  have hβ_b₂_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |β (u q.1 q.2)| * ‖b₂ q.1 q.2‖)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        |β (u q.1 q.2)| * ‖b₂ q.1 q.2‖) :=
      (continuous_abs.measurable.comp (hβ_c1.continuous.measurable.comp hu_meas)).mul
        hb₂_meas.norm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ‖|β (u t x)| * ‖b₂ t x‖‖ₑ ≤
          ENNReal.ofReal (C₀ * M ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume := by
      filter_upwards [hu_rpow_slice] with t hut_int
      have hm_b2 : AEStronglyMeasurable (b₂ t) volume :=
        (hb₂_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have hb2_le : ∀ᵐ x ∂volume, ‖b₂ t x‖ₑ ≤ eLpNorm (b₂ t) ⊤ volume :=
        (eNorm_ae_le_eLpNormEssSup (b₂ t) volume).mono fun _ hx ↦
          hx.trans (eLpNorm_exponent_top hm_b2).ge
      have hmeas_ut : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u t x‖ₑ ^ p'.toReal :=
        (hu_meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _
      calc ∫⁻ x, ‖|β (u t x)| * ‖b₂ t x‖‖ₑ
          ≤ ∫⁻ x, (ENNReal.ofReal C₀ * ‖u t x‖ₑ ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume := by
            refine lintegral_mono_ae (hb2_le.mono fun x hx ↦ ?_)
            rw [eNorm_mul, Real.eNorm_eq_ofReal (abs_nonneg _), eNorm_norm]
            refine mul_le_mul' ?_ hx
            rw [Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
              ← ENNReal.ofReal_mul hC₀]
            exact ENNReal.ofReal_le_ofReal (hβ_pow _)
        _ = (ENNReal.ofReal C₀ * ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume := by
            rw [lintegral_mul_const _ (f := fun x ↦ ENNReal.ofReal C₀ * ‖u t x‖ₑ ^ p'.toReal)
              (measurable_const.mul hmeas_ut), lintegral_const_mul _ hmeas_ut]
        _ ≤ (ENNReal.ofReal C₀ * ENNReal.ofReal (M ^ p'.toReal)) * eLpNorm (b₂ t) ⊤ volume :=
            mul_le_mul_left (mul_le_mul_right hut_int _) _
        _ = ENNReal.ofReal (C₀ * M ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume := by
            rw [← ENNReal.ofReal_mul hC₀]
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖|β (u t x)| * ‖b₂ t x‖‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            ENNReal.ofReal (C₀ * M ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (C₀ * M ^ p'.toReal) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume :=
          lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hb₂_meas)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb₂_lp
  -- Majorant `W(t, x) := |β(u(t, x))| * ‖b(t, x)‖ / (1 + ‖x‖)` is globally integrable!
  set W : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ |β (u q.1 q.2)| * (‖b q.1 q.2‖ / (1 + ‖q.2‖))
  have hW_prod : Integrable W ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hmW : Measurable W :=
      (continuous_abs.measurable.comp (hβ_c1.continuous.measurable.comp hu_meas)).mul
        (hb_meas.norm.div (measurable_const.add continuous_snd.norm.measurable))
    have hdomW : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        B₀ * ‖b₁ q.1 q.2‖ + |β (u q.1 q.2)| * ‖b₂ q.1 q.2‖)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
      (hb₁_prod.norm.const_mul B₀).add hβ_b₂_prod
    refine hdomW.mono' hmW.aestronglyMeasurable ?_
    have hdec_prod : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T)).prod volume,
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2 := by
      rwa [← volume_prod_restrict_Ioo_univ]
    filter_upwards [hdec_prod] with q hq
    have hnn : 0 ≤ W q := mul_nonneg (abs_nonneg _) (div_nonneg (norm_nonneg _) (by positivity))
    rw [Real.norm_of_nonneg hnn]
    dsimp only [W]
    rw [hq]
    calc |β (u q.1 q.2)| * (b₁ q.1 q.2 + b₂ q.1 q.2)
        ≤ |β (u q.1 q.2)| * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (le_abs_self _) (le_abs_self _)) (abs_nonneg _)
      _ = |β (u q.1 q.2)| * ‖b₁ q.1 q.2‖ + |β (u q.1 q.2)| * ‖b₂ q.1 q.2‖ := mul_add _ _ _
      _ ≤ B₀ * ‖b₁ q.1 q.2‖ + |β (u q.1 q.2)| * ‖b₂ q.1 q.2‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right (hβ_bdd _) (norm_nonneg _)) _
  have hW_int : IntegrableOn W (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rwa [IntegrableOn, volume_prod_restrict_Ioo_univ]
  have hflux_lim : Tendsto (fun n : ℕ ↦
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2))
      atTop (𝓝 0) := by
    have hmaj_lim : Tendsto (fun n : ℕ ↦
        (max Cη 0 * Ccut * ∫ q in Set.Ioo 0 T ×ˢ Set.univ, W q) / ((n : ℝ) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm ?_ hmaj_lim
    intro n
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpt_bound : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        ‖η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖ ≤
          (max Cη 0 * Ccut / ((n : ℝ) + 1)) * W q := fun q ↦ by
      rw [norm_mul]
      have h1 : ‖fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖ ≤
          ‖fderiv ℝ (ζn n) q.2‖ * (|β (u q.1 q.2)| * ‖b q.1 q.2‖) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖fderiv ℝ (ζn n) q.2‖ * (1 + ‖q.2‖) ≤ Ccut / ((n : ℝ) + 1) := by
        rw [mul_comm]; exact hCcut hpos_n q.2
      have h3 : ‖fderiv ℝ (ζn n) q.2‖ * ‖b q.1 q.2‖ ≤
          (Ccut / ((n : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) := by
        have hpos_x : 0 < 1 + ‖q.2‖ := by positivity
        calc ‖fderiv ℝ (ζn n) q.2‖ * ‖b q.1 q.2‖
            = (‖fderiv ℝ (ζn n) q.2‖ * (1 + ‖q.2‖)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) := by
              field_simp [hpos_x.ne']
          _ ≤ (Ccut / ((n : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) :=
              mul_le_mul_of_nonneg_right h2 (div_nonneg (norm_nonneg _) hpos_x.le)
      calc ‖η q.1‖ * ‖fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖
          ≤ max Cη 0 * (|β (u q.1 q.2)| * (‖fderiv ℝ (ζn n) q.2‖ * ‖b q.1 q.2‖)) := by
            refine mul_le_mul ((hCη q.1).trans (le_max_left _ _)) ?_ (norm_nonneg _)
              (le_max_right _ _)
            linarith [h1]
        _ ≤ max Cη 0 * (|β (u q.1 q.2)| *
              ((Ccut / ((n : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
              (le_max_right _ _)
        _ = (max Cη 0 * Ccut / ((n : ℝ) + 1)) * W q := by dsimp only [W]; ring
    have hflux_int : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      have hm_flux : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) := by
        have hm1 : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ η q.1) :=
          hη_cd.continuous.measurable.comp measurable_fst
        have hm2 : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) :=
          ((continuous_fst : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
            (continuous_snd : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))).measurable.comp
            ((((contDiff_timeModLogCutoff _).continuous_fderiv
              (by simp)).measurable.comp measurable_snd).prodMk
              ((hβ_c1.continuous.measurable.comp hu_meas).smul hb_meas))
        exact hm1.mul hm2
      refine (hW_int.const_mul (max Cη 0 * Ccut / ((n : ℝ) + 1))).mono'
        hm_flux.aestronglyMeasurable (ae_of_all _ hpt_bound)
    calc ‖∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖
        ≤ ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            ‖η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (max Cη 0 * Ccut / ((n : ℝ) + 1)) * W q :=
          integral_mono hflux_int.norm (hW_int.const_mul _) hpt_bound
      _ = (max Cη 0 * Ccut * ∫ q in Set.Ioo 0 T ×ˢ Set.univ, W q) / ((n : ℝ) + 1) := by
          rw [integral_const_mul]; ring
  -- 4. Combine the three limits with `h_renorm (fun q ↦ η q.1 * ζn n q.2) = 0`
  have hcomb_lim : Tendsto (fun n : ℕ ↦
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ, β (u q.1 q.2) * (deriv η q.1 * ζn n q.2)) +
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) -
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) *
          (η q.1 * ζn n q.2)))
      atTop (𝓝 ((∫ t in Set.Ioo 0 T, f_glob t * deriv η t) + 0 -
        (-∫ t in Set.Ioo 0 T, g_glob t * η t))) :=
    (hlhs_lim.add hflux_lim).sub hdiv_lim
  have hcomb_zero : ∀ n : ℕ,
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ, β (u q.1 q.2) * (deriv η q.1 * ζn n q.2)) +
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) -
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) *
          (η q.1 * ζn n q.2)) = 0 := fun n ↦ by
    set φn : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ η q.1 * ζn n q.2
    have hφn : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φn :=
      isSmoothCompactTestOn_prod hη_cd hη_cs hη_sub (contDiff_timeModLogCutoff _)
        (hasCompactSupport_timeModLogCutoff (by positivity))
    have h0 := h_renorm φn hφn
    have hζ_diff : Differentiable ℝ (ζn n) := (contDiff_timeModLogCutoff _).differentiable (by simp)
    have hrew : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        β (u q.1 q.2) * deriv (fun s ↦ φn (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φn (q.1, x)) q.2 (β (u q.1 q.2) • b q.1 q.2) -
          divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * φn q =
        (β (u q.1 q.2) * (deriv η q.1 * ζn n q.2) +
          η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) -
          divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) *
            (η q.1 * ζn n q.2) := fun q ↦ by
      dsimp only [φn]
      rw [deriv_fst_prod η hη_diff (ζn n) q, fderiv_snd_prod η hζ_diff q, smul_apply, smul_eq_mul]
    have hi1 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        β (u q.1 q.2) * (deriv η q.1 * ζn n q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      rw [IntegrableOn, volume_prod_restrict_Ioo_univ]
      refine (hβu_prod.norm.const_mul (max CDη 0)).mono'
        (hβu_prod.aestronglyMeasurable.mul
          (((hη_cd.continuous_deriv (by simp)).comp continuous_fst).mul
            ((contDiff_timeModLogCutoff _).continuous.comp continuous_snd)).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
      calc ‖β (u q.1 q.2)‖ * (‖deriv η q.1‖ * ζn n q.2)
          ≤ ‖β (u q.1 q.2)‖ * (max CDη 0 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul ((hCDη q.1).trans (le_max_left _ _))
                (timeModLogCutoff_le_one _ _) (timeModLogCutoff_nonneg _ _) (le_max_right _ _))
              (norm_nonneg _)
        _ = max CDη 0 * ‖β (u q.1 q.2)‖ := by ring
    have hi2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hm_flux : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) :=
        (hη_cd.continuous.measurable.comp measurable_fst).mul
          (((continuous_fst : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
            (continuous_snd : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))).measurable.comp
            ((((contDiff_timeModLogCutoff _).continuous_fderiv
              (by simp)).measurable.comp measurable_snd).prodMk
              ((hβ_c1.continuous.measurable.comp hu_meas).smul hb_meas)))
      refine (hW_int.const_mul (max Cη 0 * Ccut / ((n : ℝ) + 1))).mono'
        hm_flux.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul]
      have h1 : ‖fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖ ≤
          ‖fderiv ℝ (ζn n) q.2‖ * (|β (u q.1 q.2)| * ‖b q.1 q.2‖) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖fderiv ℝ (ζn n) q.2‖ * (1 + ‖q.2‖) ≤ Ccut / ((n : ℝ) + 1) := by
        rw [mul_comm]; exact hCcut hpos_n q.2
      have hpos_x : 0 < 1 + ‖q.2‖ := by positivity
      have h3 : ‖fderiv ℝ (ζn n) q.2‖ * ‖b q.1 q.2‖ ≤
          (Ccut / ((n : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) := by
        calc ‖fderiv ℝ (ζn n) q.2‖ * ‖b q.1 q.2‖
            = (‖fderiv ℝ (ζn n) q.2‖ * (1 + ‖q.2‖)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) := by
              field_simp [hpos_x.ne']
          _ ≤ (Ccut / ((n : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) :=
              mul_le_mul_of_nonneg_right h2 (div_nonneg (norm_nonneg _) hpos_x.le)
      calc ‖η q.1‖ * ‖fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)‖
          ≤ max Cη 0 * (|β (u q.1 q.2)| *
              ((Ccut / ((n : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)))) :=
            mul_le_mul ((hCη q.1).trans (le_max_left _ _))
              ((by linarith [h1] : _ ≤ |β (u q.1 q.2)| * (‖fderiv ℝ (ζn n) q.2‖ * ‖b q.1 q.2‖)
                ).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)))
              (norm_nonneg _) (le_max_right _ _)
        _ = (max Cη 0 * Ccut / ((n : ℝ) + 1)) * W q := by dsimp only [W]; ring
    have hi3 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) *
          (η q.1 * ζn n q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      rw [IntegrableOn, volume_prod_restrict_Ioo_univ]
      refine (hdiv_def_prod.norm.const_mul (max Cη 0)).mono'
        (hdiv_def_prod.aestronglyMeasurable.mul
          (((hη_cd.continuous.comp continuous_fst).mul
            ((contDiff_timeModLogCutoff _).continuous.comp continuous_snd)).aestronglyMeasurable))
        (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul _ (η q.1 * ζn n q.2), norm_mul (η q.1),
        Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
      calc ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖ *
              (‖η q.1‖ * ζn n q.2)
          ≤ ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖ *
              (max Cη 0 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul ((hCη q.1).trans (le_max_left _ _))
                (timeModLogCutoff_le_one _ _) (timeModLogCutoff_nonneg _ _) (le_max_right _ _))
              (norm_nonneg _)
        _ = max Cη 0 * ‖divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2))‖ := by
            ring
    have h0' : (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        ((β (u q.1 q.2) * (deriv η q.1 * ζn n q.2) +
          η q.1 * fderiv ℝ (ζn n) q.2 (β (u q.1 q.2) • b q.1 q.2)) -
          divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) *
            (η q.1 * ζn n q.2))) = 0 := by
      refine (setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
        fun q _ ↦ (hrew q).symm).trans h0
    have hsplit1 := integral_sub (hi1.add hi2) hi3
    have hsplit2 := integral_add hi1 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsplit1 hsplit2
    rw [← hsplit2, ← hsplit1]
    exact h0'
  have heq0 := tendsto_nhds_unique (hcomb_lim.congr fun n ↦ hcomb_zero n) tendsto_const_nhds
  linarith

/-- Passes $k \to \infty$ in $\beta_k = \beta \circ \tau_k$ from
`exists_continuousOn_global_balance_of_bdd` to establish the global 1D continuous trace of
$t \mapsto \int_{\mathbb{R}^d} \beta(u(t, x))\,dx$ for ANY $C^1$ balance renormalizer $\beta$
with $\beta(0) = 0$ and $|\beta(s)|, |s \beta'(s)| \le C |s|^{p'}$ ($1 \le p' < \infty$)! -/
lemma exists_continuousOn_global_balance_of_renorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') (hp'_top : p' ≠ ⊤)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hgrowth : ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (h_renorm_all : ∀ (γ : ℝ → ℝ), ContDiff ℝ 1 γ →
      (∃ Cγ : ℝ, 0 ≤ Cγ ∧ ∀ s : ℝ, |deriv γ s| ≤ Cγ) →
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (γ (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (γ (u q.1 q.2) • b q.1 q.2) -
            (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
              (u q.1 q.2 * deriv γ (u q.1 q.2) - γ (u q.1 q.2)) * φ q) = 0)
    {β : ℝ → ℝ} (hβ_c1 : ContDiff ℝ 1 β) (hβ0 : β 0 = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hβ_val : ∀ s : ℝ, |β s| ≤ C * |s| ^ p'.toReal)
    (hβ_der : ∀ s : ℝ, |s * deriv β s| ≤ C * |s| ^ p'.toReal) :
    let divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
    let g_glob : ℝ → ℝ := fun t ↦ -∫ x, divb t x * (u t x * deriv β (u t x) - β (u t x))
    IntegrableOn (fun t ↦ ∫ x, β (u t x)) (Set.Ioo 0 T) volume ∧
    IntegrableOn g_glob (Set.Ioo 0 T) volume ∧
    ∃ F : ℝ → ℝ,
      ContinuousOn F (Set.Icc 0 T) ∧
      (fun t ↦ ∫ x, β (u t x)) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, g_glob s := by
  intro divb g_glob
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
  have hq_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  obtain ⟨M, hM0, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  have hu_rpow_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal ≤ ENNReal.ofReal (M ^ p'.toReal) := by
    filter_upwards [hMt] with t ⟨hut_mem, hut_le⟩
    have hlp := hut_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top hut_mem.aestronglyMeasurable] at hlp
    calc ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal
        = ((∫⁻ x, ‖u t x‖ₑ ^ p'.toReal) ^ (1 / p'.toReal)) ^ p'.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal M) ^ p'.toReal := ENNReal.rpow_le_rpow hlp hq_pos.le
      _ = ENNReal.ofReal (M ^ p'.toReal) := ENNReal.ofReal_rpow_of_nonneg hM0 hq_pos.le
  have hu_rpow_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |u q.1 q.2| ^ p'.toReal)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ |u q.1 q.2| ^ p'.toReal) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le).measurable.comp hu_meas
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ‖|u t x| ^ p'.toReal‖ₑ ≤ ENNReal.ofReal (M ^ p'.toReal) := by
      filter_upwards [hu_rpow_slice] with t ht
      have heq_x : ∀ x, ‖|u t x| ^ p'.toReal‖ₑ = ‖u t x‖ₑ ^ p'.toReal := fun x ↦ by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le, Real.eNorm_eq_ofReal_abs]
      simp_rw [heq_x]; exact ht
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖|u t x| ^ p'.toReal‖ₑ
        ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal (M ^ p'.toReal) := lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (M ^ p'.toReal) * volume (Set.Ioo (0 : ℝ) T) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  have hβ_def_bound : ∀ s : ℝ, |s * deriv β s - β s| ≤ 2 * C * |s| ^ p'.toReal := fun s ↦
    (abs_sub _ _).trans (by linarith [hβ_der s, hβ_val s])
  have hβu_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    refine (hu_rpow_prod.const_mul C).mono'
      ((hβ_c1.continuous.measurable.comp hu_meas).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hβ_val (u q.1 q.2))
  have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
  have hdiv_rpow_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal) :=
      hdiv_meas.norm.mul
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le).measurable.comp hu_meas)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ‖‖divb t x‖ * |u t x| ^ p'.toReal‖ₑ ≤
          ENNReal.ofReal (M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume := by
      filter_upwards [hu_rpow_slice] with t hut_int
      have hm_d : AEStronglyMeasurable (divb t) volume :=
        (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
      have hd_le : ∀ᵐ x ∂volume, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume :=
        (eNorm_ae_le_eLpNormEssSup (divb t) volume).mono fun _ hx ↦
          hx.trans (eLpNorm_exponent_top hm_d).ge
      have hmeas_ut : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖u t x‖ₑ ^ p'.toReal :=
        (hu_meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _
      calc ∫⁻ x, ‖‖divb t x‖ * |u t x| ^ p'.toReal‖ₑ
          ≤ ∫⁻ x, eLpNorm (divb t) ⊤ volume * ‖u t x‖ₑ ^ p'.toReal := by
            refine lintegral_mono_ae (hd_le.mono fun x hx ↦ ?_)
            rw [eNorm_mul, eNorm_norm,
              Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
              ← Real.eNorm_eq_ofReal_abs]
            exact mul_le_mul_left hx _
        _ = eLpNorm (divb t) ⊤ volume * ∫⁻ x, ‖u t x‖ₑ ^ p'.toReal :=
            lintegral_const_mul _ hmeas_ut
        _ ≤ eLpNorm (divb t) ⊤ volume * ENNReal.ofReal (M ^ p'.toReal) :=
            mul_le_mul_right hut_int _
        _ = ENNReal.ofReal (M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume := mul_comm _ _
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖‖divb t x‖ * |u t x| ^ p'.toReal‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (M ^ p'.toReal) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (divb t) ⊤ volume :=
          lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hdiv_meas)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiv_lp
  have hdiv_def_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)))
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    have hdef_cont : Continuous (fun s ↦ s * deriv β s - β s) :=
      (continuous_id.mul (hβ_c1.continuous_deriv le_rfl)).sub hβ_c1.continuous
    refine (hdiv_rpow_prod.const_mul (2 * C)).mono'
      ((hdiv_meas.mul (hdef_cont.measurable.comp hu_meas)).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (u q.1 q.2 * _ - _)]
    calc ‖divb q.1 q.2‖ * |u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)|
        ≤ ‖divb q.1 q.2‖ * (2 * C * |u q.1 q.2| ^ p'.toReal) :=
          mul_le_mul_of_nonneg_left (hβ_def_bound _) (norm_nonneg _)
      _ = 2 * C * (‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal) := by ring
  set f_glob : ℝ → ℝ := fun t ↦ ∫ x, β (u t x)
  have hf_glob_int : IntegrableOn f_glob (Set.Ioo 0 T) volume := hβu_prod.integral_prod_left
  have hg_glob_int : IntegrableOn g_glob (Set.Ioo 0 T) volume :=
    hdiv_def_prod.integral_prod_left.neg
  refine ⟨hf_glob_int, hg_glob_int,
    exists_continuousOn_primitive_of_weak_deriv hT hf_glob_int hg_glob_int ?_⟩
  intro η hη_cd hη_cs hη_sub
  obtain ⟨Cη, hCη⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨CDη, hCDη⟩ := hη_cs.deriv.exists_bound_of_continuous (hη_cd.continuous_deriv (by simp))
  -- Extract the 1D weak-derivative identity directly for any bounded-`L^∞` renormalizer `γ`:
  have hweak_bdd : ∀ (γ : ℝ → ℝ), ContDiff ℝ 1 γ →
      ∀ {B₀ B₁ C₀ C₁ : ℝ}, 0 ≤ B₁ → 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ s : ℝ, |γ s| ≤ B₀) → (∀ s : ℝ, |deriv γ s| ≤ B₁) →
      (∀ s : ℝ, |γ s| ≤ C₀ * |s| ^ p'.toReal) →
      (∀ s : ℝ, |s * deriv γ s - γ s| ≤ C₁ * |s| ^ p'.toReal) →
      (∫ t in Set.Ioo 0 T, (∫ x, γ (u t x)) * deriv η t) =
        -∫ t in Set.Ioo 0 T,
          (-∫ x, divb t x * (u t x * deriv γ (u t x) - γ (u t x))) * η t := by
    intro γ hγ_c1 B₀ B₁ C₀ C₁ hB₁ hC₀ hC₁ hγ_b0 hγ_b1 hγ_pow hγ_def
    obtain ⟨_, hgγ_int, Fγ, _, hFγ_ae, hFγ_diff⟩ :=
      exists_continuousOn_global_balance_of_bdd hT hpp' hp'_top hb_meas hDb_meas
        hgrowth hdiv_lp hu_meas hu_bdd hγ_c1 hC₀ hC₁ hγ_b0 hγ_pow hγ_def
        (h_renorm_all γ hγ_c1 ⟨B₁, hB₁, hγ_b1⟩)
    set gγ : ℝ → ℝ := fun t ↦ -∫ x, divb t x * (u t x * deriv γ (u t x) - γ (u t x))
    have hgγ_ii : IntervalIntegrable gγ volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hgγ_int
    have hFγ_eq : Set.EqOn (fun t ↦ Fγ 0 + ∫ s in (0 : ℝ)..t, gγ s) Fγ (Set.uIcc 0 T) :=
      fun t ht ↦ by
        dsimp only
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_of_le ht.1, ← hFγ_diff 0 t le_rfl ht.1 ht.2]; ring
    have hFγ_ac : AbsolutelyContinuousOnInterval Fγ 0 T :=
      ((LipschitzWith.const (Fγ 0)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
        (hgγ_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
          Set.left_mem_uIcc)).congr hFγ_eq
    have hneT : ∀ᵐ t : ℝ, t ≠ T := by rw [ae_iff]; simp
    have hFγ_der : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt Fγ (gγ t) t := by
      filter_upwards [hgγ_ii.ae_hasDerivAt_integral, hneT] with t ht hne hmem
      have hd := (ht (uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc).const_add (Fγ 0)
      rw [Set.uIoc_of_le hT.le] at hmem
      have htT : t < T := lt_of_le_of_ne hmem.2 hne
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 htT] with r hr
      exact (hFγ_eq (by rw [Set.uIcc_of_le hT.le]; exact ⟨hr.1.le, hr.2.le⟩)).symm
    have hη_ac : AbsolutelyContinuousOnInterval η 0 T :=
      ((hη_cd.of_le (by simp) : ContDiff ℝ 1 η)).contDiffOn.absolutelyContinuousOnInterval
    have hη_der : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt η (deriv η t) t :=
      Eventually.of_forall fun t _ ↦ (hη_cd.differentiable (by simp) t).hasDerivAt
    have hibp := hFγ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hη_ac hFγ_der hη_der
    have hη0 : η 0 = 0 := eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl 0 (hη_sub h).1
    have hηT : η T = 0 := eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (hη_sub h).2
    rw [hη0, hηT, mul_zero, mul_zero, sub_self, zero_sub,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    refine (integral_congr_ae (hFγ_ae.mono fun t ht ↦ ?_)).trans hibp
    dsimp only at ht ⊢; rw [ht]
  set βk : ℕ → ℝ → ℝ := fun k s ↦ β (arctanTrunc ((k : ℝ) + 1) s)
  have hk_id : ∀ k : ℕ,
      (∫ t in Set.Ioo 0 T, (∫ x, βk k (u t x)) * deriv η t) =
        -∫ t in Set.Ioo 0 T,
          (-∫ x, divb t x * (u t x * deriv (βk k) (u t x) - βk k (u t x))) * η t := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨hcd_k, _, ⟨_, B₁, _, hB₁, hb0_k, hb1_k⟩, hval_k, _, hdef_k⟩ :=
      properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos
    exact hweak_bdd (βk k) hcd_k hB₁ hC (by positivity) hb0_k hb1_k hval_k hdef_k
  -- Pointwise convergence of `βk k s → β s` and `deriv (βk k) s → deriv β s` as `k → ∞`
  have hβk_lim : ∀ s : ℝ, Tendsto (fun k : ℕ ↦ βk k s) atTop (𝓝 (β s)) := fun s ↦
    (hβ_c1.continuous.tendsto (s)).comp
      ((tendsto_arctanTrunc_atTop s).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hdef_k_lim : ∀ s : ℝ,
      Tendsto (fun k : ℕ ↦ s * deriv (βk k) s - βk k s)
        atTop (𝓝 (s * deriv β s - β s)) := fun s ↦ by
    have hder_lim : Tendsto (fun k : ℕ ↦ deriv (βk k) s) atTop (𝓝 (deriv β s)) := by
      have h1 : Tendsto (fun k : ℕ ↦
          deriv β (arctanTrunc ((k : ℝ) + 1) s) * deriv (arctanTrunc ((k : ℝ) + 1)) s)
          atTop (𝓝 (deriv β s * 1)) :=
        (((hβ_c1.continuous_deriv le_rfl).tendsto s).comp
          ((tendsto_arctanTrunc_atTop s).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul
          ((tendsto_deriv_arctanTrunc_atTop s).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [mul_one] at h1
      refine h1.congr fun k ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hd1 := (hβ_c1.differentiable one_ne_zero (arctanTrunc ((k : ℝ) + 1) s)).hasDerivAt
      have hd2 := hasDerivAt_arctanTrunc hk_pos s
      exact ((hd1.comp s hd2).deriv.trans (by rw [hd2.deriv])).symm
    exact (hder_lim.const_mul s).sub (hβk_lim s)
  -- Dominated convergence on `(0, T) × ℝ^d` for both LHS and RHS
  have hlhs_lim : Tendsto (fun k : ℕ ↦ ∫ t in Set.Ioo 0 T, (∫ x, βk k (u t x)) * deriv η t)
      atTop (𝓝 (∫ t in Set.Ioo 0 T, f_glob t * deriv η t)) := by
    have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        max CDη 0 * (C * |u q.1 q.2| ^ p'.toReal))
        ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
      (hu_rpow_prod.const_mul C).const_mul (max CDη 0)
    have hprod_lim : Tendsto (fun k : ℕ ↦
        ∫ q, βk k (u q.1 q.2) * deriv η q.1 ∂((volume.restrict (Set.Ioo 0 T)).prod volume))
        atTop (𝓝 (∫ q, β (u q.1 q.2) * deriv η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume))) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun k ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hcd_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos).1
          exact ((hcd_k.continuous.measurable.comp hu_meas).mul
            ((hη_cd.continuous_deriv (by simp)).measurable.comp
              measurable_fst)).aestronglyMeasurable)
        hdom (fun k ↦ ae_of_all _ fun q ↦ ?_)
        (ae_of_all _ fun q ↦ (hβk_lim (u q.1 q.2)).mul_const (deriv η q.1))
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hval_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos).2.2.2.1
      rw [norm_mul, Real.norm_eq_abs (βk k _), mul_comm]
      exact mul_le_mul ((hCDη q.1).trans (le_max_left _ _)) (hval_k _)
        (abs_nonneg _) (le_max_right _ _)
    have hrew_k : ∀ k : ℕ,
        (∫ q, βk k (u q.1 q.2) * deriv η q.1 ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) =
          ∫ t in Set.Ioo 0 T, (∫ x, βk k (u t x)) * deriv η t := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      obtain ⟨hcd_k, _, _, hval_k, _, _⟩ :=
        properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ βk k (u q.1 q.2) * deriv η q.1)
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        refine hdom.mono' (((hcd_k.continuous.measurable.comp hu_meas).mul
          ((hη_cd.continuous_deriv (by simp)).measurable.comp
            measurable_fst)).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs (βk k _), mul_comm]
        exact mul_le_mul ((hCDη q.1).trans (le_max_left _ _)) (hval_k _)
          (abs_nonneg _) (le_max_right _ _)
      rw [integral_prod _ hi]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      change ∫ y, βk k (u t y) * deriv η t = (∫ x, βk k (u t x)) * deriv η t
      exact integral_mul_const _ _
    have hrew_lim :
        (∫ q, β (u q.1 q.2) * deriv η q.1 ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) =
          ∫ t in Set.Ioo 0 T, f_glob t * deriv η t := by
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ β (u q.1 q.2) * deriv η q.1)
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        refine hdom.mono' (hβu_prod.aestronglyMeasurable.mul
          ((hη_cd.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs (β _), mul_comm]
        exact mul_le_mul ((hCDη q.1).trans (le_max_left _ _)) (hβ_val _)
          (abs_nonneg _) (le_max_right _ _)
      rw [integral_prod _ hi]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      change ∫ y, β (u t y) * deriv η t = f_glob t * deriv η t
      exact integral_mul_const _ _
    simpa only [hrew_k, hrew_lim] using hprod_lim
  have hrhs_lim : Tendsto (fun k : ℕ ↦
      -∫ t in Set.Ioo 0 T,
        (-∫ x, divb t x * (u t x * deriv (βk k) (u t x) - βk k (u t x))) * η t)
      atTop (𝓝 (-∫ t in Set.Ioo 0 T, g_glob t * η t)) := by
    have hdom : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        max Cη 0 * (2 * C * (‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal)))
        ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
      (hdiv_rpow_prod.const_mul (2 * C)).const_mul (max Cη 0)
    have hprod_lim : Tendsto (fun k : ℕ ↦
        ∫ q, divb q.1 q.2 * (u q.1 q.2 * deriv (βk k) (u q.1 q.2) - βk k (u q.1 q.2)) * η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume))
        atTop (𝓝 (∫ q, divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume))) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun k ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hcd_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos).1
          have hdef_cont : Continuous (fun s ↦ s * deriv (βk k) s - βk k s) :=
            (continuous_id.mul (hcd_k.continuous_deriv le_rfl)).sub hcd_k.continuous
          exact ((hdiv_meas.mul (hdef_cont.measurable.comp hu_meas)).mul
            (hη_cd.continuous.measurable.comp measurable_fst)).aestronglyMeasurable)
        hdom (fun k ↦ ae_of_all _ fun q ↦ ?_)
        (ae_of_all _ fun q ↦
          ((hdef_k_lim (u q.1 q.2)).const_mul (divb q.1 q.2)).mul_const (η q.1))
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdef_k :=
        (properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos).2.2.2.2.2
      rw [norm_mul, norm_mul, Real.norm_eq_abs (u q.1 q.2 * _ - _)]
      calc ‖divb q.1 q.2‖ * |u q.1 q.2 * deriv (βk k) (u q.1 q.2) - βk k (u q.1 q.2)| * ‖η q.1‖
          ≤ ‖divb q.1 q.2‖ * (2 * C * |u q.1 q.2| ^ p'.toReal) * max Cη 0 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (hdef_k _) (norm_nonneg _))
              ((hCη q.1).trans (le_max_left _ _)) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (by positivity))
        _ = max Cη 0 * (2 * C * (‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal)) := by ring
    have hrew_k : ∀ k : ℕ,
        (∫ q, divb q.1 q.2 * (u q.1 q.2 * deriv (βk k) (u q.1 q.2) - βk k (u q.1 q.2)) * η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) =
          -∫ t in Set.Ioo 0 T,
            (-∫ x, divb t x * (u t x * deriv (βk k) (u t x) - βk k (u t x))) * η t := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      obtain ⟨hcd_k, _, _, _, _, hdef_k⟩ :=
        properties_comp_arctanTrunc hβ_c1 hβ0 hC hq_pos hβ_val hβ_der hk_pos
      have hdef_cont : Continuous (fun s ↦ s * deriv (βk k) s - βk k s) :=
        (continuous_id.mul (hcd_k.continuous_deriv le_rfl)).sub hcd_k.continuous
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          divb q.1 q.2 * (u q.1 q.2 * deriv (βk k) (u q.1 q.2) - βk k (u q.1 q.2)) * η q.1)
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        refine hdom.mono' (((hdiv_meas.mul (hdef_cont.measurable.comp hu_meas)).mul
          (hη_cd.continuous.measurable.comp measurable_fst)).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_mul, norm_mul, Real.norm_eq_abs (u q.1 q.2 * _ - _)]
        calc ‖divb q.1 q.2‖ * |u q.1 q.2 * deriv (βk k) (u q.1 q.2) - βk k (u q.1 q.2)| * ‖η q.1‖
            ≤ ‖divb q.1 q.2‖ * (2 * C * |u q.1 q.2| ^ p'.toReal) * max Cη 0 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (hdef_k _) (norm_nonneg _))
                ((hCη q.1).trans (le_max_left _ _)) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (by positivity))
          _ = max Cη 0 * (2 * C * (‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal)) := by ring
      rw [integral_prod _ hi, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      change ∫ y, divb t y * (u t y * deriv (βk k) (u t y) - βk k (u t y)) * η t =
        -((-∫ x, divb t x * (u t x * deriv (βk k) (u t x) - βk k (u t x))) * η t)
      rw [integral_mul_const]; ring
    have hrew_lim :
        (∫ q, divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * η q.1
          ∂((volume.restrict (Set.Ioo 0 T)).prod volume)) =
          -∫ t in Set.Ioo 0 T, g_glob t * η t := by
      have hi : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          divb q.1 q.2 * (u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)) * η q.1)
          ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
        refine hdom.mono' (hdiv_def_prod.aestronglyMeasurable.mul
          (hη_cd.continuous.comp continuous_fst).aestronglyMeasurable)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_mul, norm_mul, Real.norm_eq_abs (u q.1 q.2 * _ - _)]
        calc ‖divb q.1 q.2‖ * |u q.1 q.2 * deriv β (u q.1 q.2) - β (u q.1 q.2)| * ‖η q.1‖
            ≤ ‖divb q.1 q.2‖ * (2 * C * |u q.1 q.2| ^ p'.toReal) * max Cη 0 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (hβ_def_bound _) (norm_nonneg _))
                ((hCη q.1).trans (le_max_left _ _)) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (by positivity))
          _ = max Cη 0 * (2 * C * (‖divb q.1 q.2‖ * |u q.1 q.2| ^ p'.toReal)) := by ring
      rw [integral_prod _ hi, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      change ∫ y, divb t y * (u t y * deriv β (u t y) - β (u t y)) * η t = -(g_glob t * η t)
      dsimp only [g_glob]
      rw [integral_mul_const]; ring
    simpa only [hrew_k, hrew_lim] using hprod_lim
  exact tendsto_nhds_unique (hlhs_lim.congr fun k ↦ hk_id k) hrhs_lim

end GlobalLogCutoffBalance

end MeasureTheory.ContinuityTransportProof
