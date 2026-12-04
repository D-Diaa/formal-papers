module

public import PaperLib.Analysis.PDE.BrezisKatoRegularity

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Whole-Space Pohozaev Identities for Critical Semilinear Elliptic Equations

Whole-space Nehari testing, Pohozaev virial, and Pucci--Serrin elimination identities, together
with defocusing and nonzero-frequency critical nonexistence theorems and a three-dimensional
positive ground-state witness, for weak solutions $u \in W^{1,2}(\mathbb{R}^N)$ of the autonomous
two-power semilinear elliptic equation
$$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u \quad \text{in }
\mathbb{R}^N,$$
including the Sobolev critical exponent $2^* = 2 N / (N - 2)$ when $N \ge 3$.

Following Pohozaev (1965, *Soviet Math. Dokl.* 6, 1408--1411), Brezis--Kato (1979, *J. Math. Pures
Appl.* 58, 137--151), and Pucci--Serrin (1986, *Indiana Univ. Math. J.* 35, 681--703), any
essentially bounded weak solution with $\kappa \neq 0$ and $p, q > 2$ has $L^2(\mathbb{R}^N)$
forcing and therefore lifts by global elliptic difference-quotient regularity to
$W^{2,2}(\mathbb{R}^N)$, furnishing weak coordinate derivatives $d_j = \partial_j u \in
W^{1,2}(\mathbb{R}^N)$ with symmetric weak Hessian $\partial_i d_j = \partial_j d_i$. Testing the
weak equation against the radial virial multiplier $w_n = \sum_{j=1}^N (\varphi_n(x) x_j) d_j$,
integrating quadratic terms by parts via Meyers--Serrin density and nonlinear power terms via
clamped $C^1$ primitives, and passing $n \to \infty$ by dominated convergence yields the bounded
whole-space Pohozaev identity. Combining with Brezis--Kato global $L^\infty(\mathbb{R}^N)$
boundedness (`EllipticPDE.exists_ae_abs_le_of_isWeakTwoPowerSol`) removes the boundedness
assumption unconditionally for all $p, q \in (2, 2^*]$ in dimensions $N \ge 3$.

## Main declarations

* `EllipticPDE.nehari_of_isWeakTwoPowerSol`: whole-space Nehari identity obtained by testing
  `EllipticPDE.IsWeakTwoPowerSol` against $u$ itself.
* `EllipticPDE.pohozaev_virial_of_ae_bounded`: whole-space Pohozaev virial identity for any
  essentially bounded weak solution with $\kappa \neq 0$ and $p, q > 2$.
* `EllipticPDE.pohozaev_virial_of_isWeakTwoPowerSol`: unconditional whole-space Pohozaev virial
  identity for every weak solution in dimension $N \ge 3$ with $\kappa \neq 0$ and
  $p, q \in (2, 2^*]$.
* `EllipticPDE.pohozaev_multiplierFree_of_isWeakTwoPowerSol`,
  `EllipticPDE.pohozaev_multiplierFree_dim3`: multiplier-free Pohozaev identities eliminating
  $\lambda \|u\|_{L^2(\mathbb{R}^N)}^2$ in general dimension $N \ge 3$ and specialized to $N = 3$.
* `EllipticPDE.pohozaev_gradientFree_of_isWeakTwoPowerSol`,
  `EllipticPDE.eq_zero_of_critical_ne_zero_lam`: gradient-free Pucci--Serrin identity and
  vanishing of whole-space pure-critical weak solutions whenever $\lambda \neq 0$.
* `EllipticPDE.eq_zero_of_defocusing`: vanishing of weak solutions when $\kappa > 0$ and
  $c_1, c_2 \le 0$ across all real frequencies $\lambda \in \mathbb{R}$.
* `EllipticPDE.exists_pos_kwong_isWeakTwoPowerSol_dim3`: positive nontrivial Kwong ground-state
  witness in dimension $N = 3$ realizing the multiplier-free Pohozaev identity with strict
  positivity.
-/

public section
noncomputable section

namespace EllipticPDE

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" N ")" => W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤Ω[N] 2
local notation "H₀¹(" N ")" => W1p0 (volume : Measure (EuclideanSpace ℝ (Fin N))) ⊤Ω[N] 2

private local instance instFactOneLeTwo : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Whole-space Nehari testing identity -/

section NehariIdentity

private lemma abs_rpow_sub_two_mul_self_self {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |t| ^ (r - 2) * t * t = |t| ^ r := by
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow hr.ne']
  · calc |t| ^ (r - 2) * t * t = |t| ^ (r - 2) * (t * t) := by ring
      _ = |t| ^ (r - 2) * |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs, sq]
      _ = |t| ^ r := by rw [← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring

private lemma integral_value_sq_eq_norm_sq {N : ℕ} (u : H¹(N)) :
    (∫ x : ℝ^[N], (W1p.value u x) ^ 2) = ‖W1p.value u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, W1p.inner_value_eq_setIntegral]
  simp only [Opens.coe_top, setIntegral_univ, sq]

private lemma integral_norm_gradient_sq_eq_norm_sq {N : ℕ} (u : H¹(N)) :
    (∫ x : ℝ^[N], ‖W1p.gradient u x‖ ^ 2) = ‖W1p.gradient u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ, real_inner_self_eq_norm_sq]

/-- **Whole-space Nehari testing identity**: for any $N \in \mathbb{N}$, exponents $p, q > 0$,
and weak solution $u \in W^{1,2}(\mathbb{R}^N)$ of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$, testing the weak equation
against $\varphi = u$ yields
$\kappa \|\nabla u\|_{L^2(\mathbb{R}^N)}^2 = \lambda \|u\|_{L^2(\mathbb{R}^N)}^2 +
c_1 \int_{\mathbb{R}^N} |u|^p + c_2 \int_{\mathbb{R}^N} |u|^q$. -/
theorem nehari_of_isWeakTwoPowerSol {N : ℕ} {κ lam c₁ c₂ p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    κ * ‖W1p.gradient u‖ ^ 2 =
      lam * ‖W1p.value u‖ ^ 2 +
      c₁ * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
      c₂ * (∫ x : ℝ^[N], |W1p.value u x| ^ q) := by
  have h := (isWeakTwoPowerSol_iff.mp hsol).2.2 u
  have hg : (∫ x : ℝ^[N], ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ) = ‖W1p.gradient u‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using integral_norm_gradient_sq_eq_norm_sq u
  have hv : (∫ x : ℝ^[N], W1p.value u x * W1p.value u x) = ‖W1p.value u‖ ^ 2 := by
    simpa only [sq] using integral_value_sq_eq_norm_sq u
  have hp_eq : (∫ x : ℝ^[N], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value u x) =
      ∫ x : ℝ^[N], |W1p.value u x| ^ p :=
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_rpow_sub_two_mul_self_self hp _)
  have hq_eq : (∫ x : ℝ^[N], |W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value u x) =
      ∫ x : ℝ^[N], |W1p.value u x| ^ q :=
    integral_congr_ae (Eventually.of_forall fun x ↦ abs_rpow_sub_two_mul_self_self hq _)
  rwa [hg, hv, hp_eq, hq_eq] at h

end NehariIdentity

/-! ### Integration by parts in $W^{1,2}(\mathbb{R}^N)$ and global $W^{2,2}$ derivatives -/

section VirialCore

private lemma memLp_mul_bounded {N : ℕ} {g : ℝ^[N] → ℝ} (hg_cont : Continuous g) {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K) (a : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    MemLp (fun x ↦ g x * a x) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
  refine MemLp.of_le ((Lp.memLp a).const_mul K)
    (hg_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)

private def mulBoundedLpL {N : ℕ} (g : ℝ^[N] → ℝ) (hg_cont : Continuous g) {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K) :
    Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) →L[ℝ]
      Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
  let L : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    { toFun a := (memLp_mul_bounded hg_cont hK hg a).toLp (fun x ↦ g x * a x)
      map_add' a b := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add a b] with x hx; simp only [Pi.add_apply, hx, mul_add]
      map_smul' c a := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c a] with x hx
        simp only [Pi.smul_apply, hx, smul_eq_mul]; ring }
  L.mkContinuous K fun a ↦ by
    change ‖(memLp_mul_bounded hg_cont hK hg a).toLp (fun x ↦ g x * a x)‖ ≤ K * ‖a‖
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hK, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top a).ne) ?_
    calc eLpNorm (fun x ↦ g x * a x) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
        ≤ eLpNorm (K • (a : ℝ^[N] → ℝ)) 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
          eLpNorm_mono_ae (memLp_mul_bounded hg_cont hK hg a).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
              exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _))
      _ = ENNReal.ofReal K * eLpNorm a 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK]

private lemma inner_mulBoundedLpL {N : ℕ} (g : ℝ^[N] → ℝ) (hg_cont : Continuous g) {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ x, |g x| ≤ K)
    (a b : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))) :
    ⟪mulBoundedLpL g hg_cont hK hg a, b⟫_ℝ = ∫ x : ℝ^[N], g x * a x * b x := by
  rw [MeasureTheory.L2.inner_def]; simp only [Opens.coe_top, setIntegral_univ]
  have hcoe : (mulBoundedLpL g hg_cont hK hg a : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g x * a x := by
    change ((memLp_mul_bounded hg_cont hK hg a).toLp (fun x ↦ g x * a x) : ℝ^[N] → ℝ) =ᵐ[volume] _
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (memLp_mul_bounded hg_cont hK hg a).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx]; ring

private lemma exists_bound_val_and_grad {N : ℕ} {η : ℝ^[N] → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |η x| ≤ K) ∧ (∀ x, ‖∇ η x‖ ≤ K) := by
  obtain ⟨C₁, hC₁⟩ := hη.continuous.abs.bddAbove_range_of_hasCompactSupport
    (hηc.comp_left abs_zero)
  obtain ⟨C₂, hC₂⟩ := ((hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport ((hηc.fderiv ℝ).norm)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hC₁ ⟨x, rfl⟩).trans ((le_max_left C₁ C₂).trans (le_max_right 0 _))
  · rw [norm_gradient_eq_norm_fderiv]
    exact (hC₂ ⟨x, rfl⟩).trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))

private lemma integral_mul_value_mul_inner_gradient_eq {N : ℕ}
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (ξ : ℝ^[N]) (u : H¹(N)) :
    ∫ x : ℝ^[N], η x * W1p.value u x * ⟪W1p.gradient u x, ξ⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value u x) ^ 2 := by
  obtain ⟨K, hK, hη_le, hgrad_le⟩ := exists_bound_val_and_grad hη hηc
  obtain ⟨L, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  have hld_eq : ∀ x, lineDeriv ℝ η x ξ = ⟪∇ η x, ξ⟫_ℝ := fun x ↦ by
    rw [(hη.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_left]
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ η x ξ) := by
    rw [funext hld_eq]; exact (ContDiff.continuous_gradient hη (by simp)).inner continuous_const
  have hld_le : ∀ x, |lineDeriv ℝ η x ξ| ≤ K * ‖ξ‖ := fun x ↦ by
    rw [hld_eq x]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad_le x) (norm_nonneg _))
  let M₁ := mulBoundedLpL (fun x ↦ lineDeriv ℝ η x ξ) hld_cont
    (mul_nonneg hK (norm_nonneg _)) hld_le
  let M₂ := mulBoundedLpL η hη.continuous hK hη_le
  let Gξ : H¹(N) →L[ℝ] Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    ((innerSL ℝ ξ).compLpL 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))).comp W1p.gradientL
  let Φ : H¹(N) → ℝ := fun w ↦
    ⟪M₁ (W1p.valueL w), W1p.valueL w⟫_ℝ + 2 * ⟪M₂ (W1p.valueL w), Gξ w⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    ((M₁.comp W1p.valueL).continuous.inner W1p.valueL.continuous).add
      (continuous_const.mul ((M₂.comp W1p.valueL).continuous.inner Gξ.continuous))
  have hΦ_eq : ∀ w : H¹(N),
      Φ w = (∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value w x) ^ 2) +
        2 * ∫ x : ℝ^[N], η x * W1p.value w x * ⟪W1p.gradient w x, ξ⟫_ℝ := fun w ↦ by
    dsimp only [Φ]; rw [inner_mulBoundedLpL, inner_mulBoundedLpL]; congr 1
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [W1p.valueL_apply]; ring)
    · congr 1
      have hG : (Gξ w : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ ⟪W1p.gradient w x, ξ⟫_ℝ := by
        have h : (Gξ w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
            fun x ↦ (innerSL ℝ ξ) (W1p.gradientL w x) :=
          (innerSL ℝ ξ).coeFn_compLpL (W1p.gradientL w)
        simp only [Opens.coe_top, Measure.restrict_univ] at h
        filter_upwards [h] with x hx
        rw [hx, W1p.gradientL_apply, innerSL_apply_apply, real_inner_comm]
      refine integral_congr_ae ?_
      filter_upwards [hG] with x hx; simp only [W1p.valueL_apply, hx]
  have hsmooth : ∀ w : H¹(N),
      (∃ f : ℝ^[N] → ℝ, ContDiffOn ℝ ∞ f (⊤Ω[N] : Set ℝ^[N]) ∧
        (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] f) → Φ w = 0 := by
    rintro w ⟨f, hf, hw⟩
    have hf1 : ContDiffOn ℝ 1 f (⊤Ω[N] : Set ℝ^[N]) := hf.of_le (by simp)
    have hfy : ∀ y ∈ (⊤Ω[N] : Set ℝ^[N]), DifferentiableAt ℝ f y := fun y hy ↦
      (hf1.differentiableOn one_ne_zero y hy).differentiableAt (isOpen_univ.mem_nhds hy)
    have hgrad : ∀ᵐ y ∂volume.restrict (⊤Ω[N] : Set ℝ^[N]),
        innerSL ℝ (W1p.gradient w y) = fderiv ℝ f y :=
      ((W1p.hasWeakFDerivOn w).congr_ae hw).ae_eq_fderiv
        ((hf1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).locallyIntegrableOn
          isOpen_univ.measurableSet) hfy
    simp only [Opens.coe_top, Measure.restrict_univ] at hw hgrad
    have hderiv2 : ∀ x, fderiv ℝ (fun y ↦ (f y) ^ 2) x ξ = 2 * f x * fderiv ℝ f x ξ := fun x ↦ by
      have hfx := (hfy x trivial).hasFDerivAt
      have hmul : HasFDerivAt (fun y ↦ f y * f y) (f x • fderiv ℝ f x + f x • fderiv ℝ f x) x :=
        hfx.mul hfx
      rw [show (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y from funext fun y ↦ pow_two (f y),
        hmul.fderiv, add_apply, smul_apply, smul_eq_mul]; ring
    have hibp := integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_univ (hf1.pow 2)
      hη_lip hηc (subset_univ _) ξ
    have he1 : ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (W1p.value w x) ^ 2 =
        ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (f x) ^ 2 :=
      integral_congr_ae (hw.mono fun _ hx ↦ by simp only [hx])
    have he2 : 2 * ∫ x : ℝ^[N], η x * W1p.value w x * ⟪W1p.gradient w x, ξ⟫_ℝ =
        ∫ x : ℝ^[N], η x * fderiv ℝ (fun y ↦ (f y) ^ 2) x ξ := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hw, hgrad] with x hwx hgx
      rw [hderiv2 x, hwx, ← innerSL_apply_apply ℝ (W1p.gradient w x) ξ, hgx]; ring
    rw [hΦ_eq w, he1, he2, hibp, neg_add_cancel]
  have h0 : Φ u = 0 :=
    closure_minimal (fun (w : Wkp volume ⊤Ω[N] 2 1) hw ↦ by
      obtain ⟨f, hf, hwf⟩ := hw; rw [Wkp.value_one] at hwf; exact hsmooth w ⟨f, hf, hwf⟩)
      (isClosed_eq hΦ_cont continuous_const)
      (Wkp.dense_contDiffOn_representatives (by simp : (2 : ℝ≥0∞) ≠ ⊤) 1 u)
  rw [hΦ_eq u] at h0; linarith only [h0]

private def clampedPow (p M s : ℝ) : ℝ :=
  |max (-M) (min s M)| ^ (p - 2) * max (-M) (min s M)

private def clampedPrim (p M t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, clampedPow p M s

private lemma continuous_clampedPow {p M : ℝ} (hp : 2 < p) : Continuous (clampedPow p M) := by
  have hclamp : Continuous (fun s : ℝ ↦ max (-M) (min s M)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact (hclamp.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hclamp

private lemma abs_clampedPow_le {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M) (s : ℝ) :
    |clampedPow p M s| ≤ M ^ (p - 1) := by
  have hc_abs : |max (-M) (min s M)| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [clampedPow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |max (-M) (min s M)| ^ (p - 2) * |max (-M) (min s M)|
      ≤ M ^ (p - 2) * M := mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hc_abs (by linarith))
        hc_abs (abs_nonneg _) (Real.rpow_nonneg hM _)
    _ = M ^ (p - 1) := by
        by_cases hM0 : M = 0
        · simp [hM0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [show M ^ (p - 2) * M = M ^ (p - 2) * M ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add (lt_of_le_of_ne hM (Ne.symm hM0))]; ring_nf

private lemma hasDerivAt_clampedPrim {p M : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (clampedPrim p M) (clampedPow p M t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_clampedPow hp).intervalIntegrable 0 t)
    ((continuous_clampedPow hp).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_clampedPow hp).continuousAt

private lemma contDiff_clampedPrim {p M : ℝ} (hp : 2 < p) : ContDiff ℝ 1 (clampedPrim p M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_clampedPrim hp t).differentiableAt, ?_⟩
  rw [show deriv (clampedPrim p M) = clampedPow p M from
    funext fun t ↦ (hasDerivAt_clampedPrim hp t).deriv]
  exact continuous_clampedPow hp

private lemma nnnorm_deriv_clampedPrim_le {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M) (t : ℝ) :
    ‖deriv (clampedPrim p M) t‖₊ ≤ (M ^ (p - 1)).toNNReal := by
  rw [(hasDerivAt_clampedPrim hp t).deriv]
  change |clampedPow p M t| ≤ ((M ^ (p - 1)).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hM _)]
  exact abs_clampedPow_le hp hM t

private lemma clampedPow_of_abs_le {p M t : ℝ} (ht : |t| ≤ M) :
    clampedPow p M t = |t| ^ (p - 2) * t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht; simp [clampedPow, min_eq_left h2, max_eq_right h1]

private lemma clampedPrim_of_abs_le {p M t : ℝ} (hp : 2 < p) (hM : 0 ≤ M) (ht : |t| ≤ M) :
    clampedPrim p M t = |t| ^ p / p := by
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ M → clampedPrim p M u = u ^ p / p := fun u hu huM ↦ by
    have hcongr : Set.EqOn (clampedPow p M) (fun r ↦ r ^ (p - 1)) (Set.uIcc 0 u) := fun r hr ↦ by
      rw [Set.uIcc_of_le hu] at hr
      have hr_abs : |r| ≤ M := by rw [abs_of_nonneg hr.1]; exact hr.2.trans huM
      rw [clampedPow_of_abs_le hr_abs, abs_of_nonneg hr.1]
      by_cases hr0 : r = 0
      · simp [hr0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · rw [show r ^ (p - 2) * r = r ^ (p - 2) * r ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (lt_of_le_of_ne hr.1 (Ne.symm hr0))]; ring_nf
    rw [clampedPrim, intervalIntegral.integral_congr hcongr,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact hpos t h0 ht
  · have hodd : ∀ r : ℝ, clampedPow p M (-r) = -clampedPow p M r := fun r ↦ by
      have hclamp' : max (-M) (min (-r) M) = -max (-M) (min r M) := by
        rcases le_total r M with h1 | h1 <;> rcases le_total (-M) r with h2 | h2
        · simp [min_eq_left h1, max_eq_right h2, min_eq_left (by linarith : -r ≤ M),
            max_eq_right (by linarith : -M ≤ -r)]
        · simp [min_eq_left (by linarith : r ≤ M), max_eq_left h2,
            min_eq_right (by linarith : M ≤ -r), max_eq_right (by linarith : -M ≤ M)]
        · simp [min_eq_right h1, max_eq_right (by linarith : -M ≤ M),
            min_eq_left (by linarith : -r ≤ M), max_eq_left (by linarith : -r ≤ -M)]
        · simp [show M = 0 by linarith, show r = 0 by linarith]
      rw [clampedPow, clampedPow, hclamp', abs_neg]; ring
    have heven : clampedPrim p M t = clampedPrim p M (-t) := by
      rw [clampedPrim, clampedPrim]
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t) (clampedPow p M)
      simp only [neg_zero, neg_neg, hodd, intervalIntegral.integral_neg] at h1
      rw [intervalIntegral.integral_symm (a := t) (b := 0), ← h1, neg_neg]
    rw [heven, hpos (-t) (by linarith) (by rwa [abs_of_neg h0] at ht), abs_of_neg h0]

private lemma integral_mul_abs_rpow_mul_inner_gradient_eq {N : ℕ} {p M : ℝ}
    (hp : 2 < p) (hM : 0 ≤ M) {v : H¹(N)}
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (ξ : ℝ^[N]) :
    ∫ x : ℝ^[N], η x * (|W1p.value v x| ^ (p - 2) * W1p.value v x) * ⟪W1p.gradient v x, ξ⟫_ℝ =
      -(1 / p) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value v x| ^ p := by
  obtain ⟨L, hη_lip⟩ :=
    (hη.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).lipschitzWith_of_hasCompactSupport
      hηc one_ne_zero
  let uM : H¹(N) := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    (contDiff_clampedPrim hp) (nnnorm_deriv_clampedPrim_le hp hM) intervalIntegral.integral_same v
  have hu_val : (W1p.value uM : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ |W1p.value v x| ^ p / p := by
    have h := W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (contDiff_clampedPrim hp) (nnnorm_deriv_clampedPrim_le hp hM) intervalIntegral.integral_same v
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h, hv_bd] with x hx hbx; rw [hx, clampedPrim_of_abs_le hp hM hbx]
  have hu_grad : (W1p.gradient uM : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (|W1p.value v x| ^ (p - 2) * W1p.value v x) • W1p.gradient v x := by
    have h := W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      (contDiff_clampedPrim hp) (nnnorm_deriv_clampedPrim_le hp hM) intervalIntegral.integral_same v
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h, hv_bd] with x hx hbx
    rw [hx, (hasDerivAt_clampedPrim hp _).deriv, clampedPow_of_abs_le hbx]
  have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    uM hη_lip hηc (subset_univ _) ξ
  simp only [Opens.coe_top, setIntegral_univ] at hibp
  have hlhs : ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * W1p.value uM x =
      (1 / p) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value v x| ^ p :=
    (integral_congr_ae (hu_val.mono fun _ hx ↦ by rw [hx]; ring)).trans
      (integral_const_mul (1 / p) _)
  have hrhs : ∫ x : ℝ^[N], η x * ⟪W1p.gradient uM x, ξ⟫_ℝ =
      ∫ x : ℝ^[N], η x * (|W1p.value v x| ^ (p - 2) * W1p.value v x) *
        ⟪W1p.gradient v x, ξ⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hu_grad] with x hx; rw [hx, real_inner_smul_left]; ring
  rw [hlhs, hrhs] at hibp; linarith only [hibp]

private lemma integrable_rpow_mul_of_ae_bounded {N : ℕ} {r M : ℝ} (hr : 2 < r)
    {u : H¹(N)} (hu_bd : ∀ᵐ x : ℝ^[N], |W1p.value u x| ≤ M) (φ : H¹(N)) :
    Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (r - 2) * W1p.value u x * W1p.value φ x)
      volume := by
  have hu_m : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value u)
  have hφ_m : AEStronglyMeasurable (W1p.value φ : ℝ^[N] → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value φ)
  have hdom : Integrable (fun x : ℝ^[N] ↦ |W1p.value u x| * |W1p.value φ x|) volume := by
    have h : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value u x‖ * ‖W1p.value φ x‖)
        (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
      (Lp.memLp (W1p.value u)).norm.integrable_mul (Lp.memLp (W1p.value φ)).norm
    simpa only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs] using h
  refine (hdom.const_mul (M ^ (r - 2))).mono'
    ((((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id)
      |>.comp_aestronglyMeasurable hu_m).mul hφ_m) ?_
  filter_upwards [hu_bd] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma exists_coord_derivs_of_unit_sol_bounded {N : ℕ} {lam c₁ c₂ p q M : ℝ}
    (hp : 2 < p) (hq : 2 < q) (hM : 0 ≤ M) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol 1 lam c₁ c₂ p q u)
    (hu_bd : ∀ᵐ x : ℝ^[N], |W1p.value u x| ≤ M) :
    ∃ d : Fin N → H¹(N),
      (∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) ∧
      (∀ i j : Fin N,
        (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
        fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) := by
  let u₀ : H₀¹(N) := ⟨u, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top u⟩
  let f : ℝ^[N] → ℝ := fun x ↦ lam * W1p.value u x +
    c₁ * (|W1p.value u x| ^ (p - 2) * W1p.value u x) +
    c₂ * (|W1p.value u x| ^ (q - 2) * W1p.value u x)
  have hu_m : AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ)
      (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := Lp.aestronglyMeasurable (W1p.value u)
  have hf_m : AEStronglyMeasurable f (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    (((continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        continuous_id))).add
      (continuous_const.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
        continuous_id))).comp_aestronglyMeasurable hu_m
  let K : ℝ := |lam| + |c₁| * M ^ (p - 2) + |c₂| * M ^ (q - 2)
  have hK : 0 ≤ K := by positivity
  have hf_mem : MemLp f 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N])) := by
    refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul K) hf_m ?_
    have hu_bd' : ∀ᵐ x ∂volume.restrict (⊤Ω[N] : Set ℝ^[N]), |W1p.value u x| ≤ M := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu_bd
    filter_upwards [hu_bd'] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    have htri : |f x| ≤ |lam * W1p.value u x| +
        |c₁ * (|W1p.value u x| ^ (p - 2) * W1p.value u x)| +
        |c₂ * (|W1p.value u x| ^ (q - 2) * W1p.value u x)| :=
      abs_add_three _ _ _
    refine htri.trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    dsimp only [K]; rw [add_mul, add_mul, ← mul_assoc |c₁|, ← mul_assoc |c₂|]
    gcongr
  have hweak : PDE.IsWeakSolutionDirichlet
      (fun _ : ℝ^[N] ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (hf_mem.toLp f) u₀ := by
    rw [PDE.isWeakSolutionDirichlet_iff]; intro w
    have hcongr : ∫ x in (⊤Ω[N] : Set ℝ^[N]), (hf_mem.toLp f) x * W1p.value (w : H¹(N)) x =
        ∫ x : ℝ^[N], f x * W1p.value (w : H¹(N)) x := by
      have hc := integral_congr_ae (hf_mem.coeFn_toLp.mono fun x hx ↦
        congrArg (· * W1p.value (w : H¹(N)) x) hx)
      simpa only [Opens.coe_top, setIntegral_univ] using hc
    have h1 : Integrable (fun x : ℝ^[N] ↦ lam * (W1p.value u x * W1p.value (w : H¹(N)) x))
        volume := by
      have hmul : Integrable (fun x : ℝ^[N] ↦ W1p.value u x * W1p.value (w : H¹(N)) x)
          (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
        (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value (w : H¹(N))))
      simpa only [Opens.coe_top, Measure.restrict_univ] using hmul.const_mul lam
    have h2 := (integrable_rpow_mul_of_ae_bounded hp hu_bd (w : H¹(N))).const_mul c₁
    have h3 := (integrable_rpow_mul_of_ae_bounded hq hu_bd (w : H¹(N))).const_mul c₂
    have hsplit : ∫ x : ℝ^[N], f x * W1p.value (w : H¹(N)) x =
        lam * (∫ x, W1p.value u x * W1p.value (w : H¹(N)) x) +
        c₁ * (∫ x, |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value (w : H¹(N)) x) +
        c₂ * (∫ x, |W1p.value u x| ^ (q - 2) * W1p.value u x * W1p.value (w : H¹(N)) x) := by
      have hR := integral_add (h1.add h2) h3
      simp only [Pi.add_apply] at hR
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at hR
      exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [f]; ring)).trans hR
    have hsolw := (isWeakTwoPowerSol_iff.mp hsol).2.2 (w : H¹(N)); rw [one_mul] at hsolw
    have hlhs : PDE.energyFormH1 (fun _ : ℝ^[N] ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (u₀ : H¹(N)) (w : H¹(N)) =
        ∫ x : ℝ^[N], ⟪W1p.gradient u x, W1p.gradient (w : H¹(N)) x⟫_ℝ := by
      rw [PDE.energyFormH1_one_zero_zero_eq_inner, W1p.inner_gradient_eq_setIntegral]
      simp only [Opens.coe_top, setIntegral_univ]; rfl
    exact hlhs.trans (hsolw.trans (hsplit.symm.trans hcongr.symm))
  have hA : ∀ ξ : ℝ^[N], (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec 1 ξ) := fun ξ ↦ by
    rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]; simp
  obtain ⟨U, hU⟩ := PDE.UniformlyEllipticOn.exists_lowerOrder_eq (lam := 1) one_pos hA hweak
  let e : Fin N → ℝ^[N] := fun j ↦ EuclideanSpace.basisFun (Fin N) ℝ j
  choose d hd_wd hd_grad using fun j : Fin N ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (e j)
  have hvalU : Wkp.value 2 U = W1p.value u :=
    (Wkp.value_lowerOrder_one U).symm.trans (congrArg W1p.value hU)
  refine ⟨d, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have hwd_u : HasWeakLineDerivOn volume ⊤Ω[N] (W1p.value u)
        (fun x ↦ ⟪W1p.gradient u x, e j⟫_ℝ) (e j) := by
      simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (e j)
    have hwd_d : HasWeakLineDerivOn volume ⊤Ω[N] (W1p.value u) (W1p.value (d j)) (e j) :=
      hvalU ▸ hd_wd j
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwd_d.ae_eq hwd_u
  · simpa only [Opens.coe_top, Measure.restrict_univ] using
      ((hd_grad j (e i)).trans (Wkp.inner_iteratedGradient_one_apply_ae_eq U (e i) (e j))).trans
        (hd_grad i (e j)).symm

private def unitBump (N : ℕ) : ContDiffBump (0 : ℝ^[N]) := ⟨1, 2, one_pos, one_lt_two⟩

private def radCutoff {N : ℕ} (n : ℕ) (x : ℝ^[N]) : ℝ := unitBump N (((n : ℝ) + 1)⁻¹ • x)

private lemma contDiff_radCutoff {N : ℕ} (n : ℕ) : ContDiff ℝ ∞ (radCutoff (N := N) n) :=
  (unitBump N).contDiff.comp (contDiff_const_smul _)

private lemma hasCompactSupport_radCutoff {N : ℕ} (n : ℕ) :
    HasCompactSupport (radCutoff (N := N) n) :=
  (unitBump N).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero (((n : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity)))

private lemma radCutoff_nonneg {N : ℕ} (n : ℕ) (x : ℝ^[N]) : 0 ≤ radCutoff n x :=
  (unitBump N).nonneg

private lemma radCutoff_le_one {N : ℕ} (n : ℕ) (x : ℝ^[N]) : radCutoff n x ≤ 1 :=
  (unitBump N).le_one

private lemma radCutoff_eventuallyEq_one {N : ℕ} {n : ℕ} {x : ℝ^[N]}
    (hx : ‖x‖ < (n : ℝ) + 1) : radCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  apply (unitBump N).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    inv_mul_le_iff₀ hn]
  exact ((mem_ball_zero_iff.1 hy).le).trans (by simp [unitBump])

private lemma radCutoff_eventuallyEq_zero {N : ℕ} {n : ℕ} {x : ℝ^[N]}
    (hx : 2 * ((n : ℝ) + 1) < ‖x‖) : radCutoff n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  apply (unitBump N).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), le_inv_mul_iff₀ hn]
  dsimp only [unitBump]; linarith [hy]

private lemma exists_norm_fderiv_unitBump_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ^[N], ‖fderiv ℝ (unitBump N) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((unitBump N).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (((unitBump N).hasCompactSupport.fderiv ℝ).norm)
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun x ↦ hC ⟨x, rfl⟩⟩

private lemma norm_mul_gradient_radCutoff_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ^[N], ‖fderiv ℝ (unitBump N) x‖ ≤ C) (n : ℕ) (x : ℝ^[N]) :
    ‖x‖ * ‖∇ (radCutoff n) x‖ ≤ 2 * C := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hx : 2 * ((n : ℝ) + 1) < ‖x‖
  · have hfd : fderiv ℝ (radCutoff n) x = 0 := by
      rw [(radCutoff_eventuallyEq_zero hx).fderiv_eq, fderiv_const_apply]
    rw [norm_gradient_eq_norm_fderiv, hfd, norm_zero, mul_zero]; linarith
  · push Not at hx
    have hfd : fderiv ℝ (radCutoff n) x =
        ((n : ℝ) + 1)⁻¹ • fderiv ℝ (unitBump N) (((n : ℝ) + 1)⁻¹ • x) :=
      fderiv_comp_smul (f := unitBump N) (x := x) ((n : ℝ) + 1)⁻¹
    rw [norm_gradient_eq_norm_fderiv, hfd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), ← mul_assoc]
    exact mul_le_mul ((mul_inv_le_iff₀ hn).mpr hx) (hbound _) (norm_nonneg _) zero_le_two

private lemma tendsto_radCutoff {N : ℕ} (x : ℝ^[N]) :
    Tendsto (fun n : ℕ ↦ radCutoff n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  have hx : ‖x‖ < (n : ℝ) + 1 := by
    have : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith
  exact (radCutoff_eventuallyEq_one hx).eq_of_nhds.symm

private lemma gradient_radCutoff_eventually_zero {N : ℕ} (x : ℝ^[N]) :
    ∀ᶠ n : ℕ in atTop, ∇ (radCutoff n) x = 0 := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  have hx : ‖x‖ < (n : ℝ) + 1 := by
    have : ‖x‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith
  rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv,
    (radCutoff_eventuallyEq_one hx).fderiv_eq, fderiv_const_apply, norm_zero]

private lemma tendsto_integral_radCutoff_mul {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], radCutoff n x * g x) atTop (𝓝 (∫ x : ℝ^[N], g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
    (fun n ↦ (contDiff_radCutoff n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    hg.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg n x)]
    simpa only [one_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (radCutoff_le_one n x) (abs_nonneg (g x))
  · simpa only [one_mul] using (tendsto_radCutoff x).mul_const (g x)

private lemma tendsto_integral_inner_grad_radCutoff_mul {N : ℕ} {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_unitBump_le N
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) atTop
      (𝓝 (∫ _ : ℝ^[N], (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C) * ‖g x‖)
      (fun n ↦ (((ContDiff.continuous_gradient (contDiff_radCutoff n) (by simp)).inner
        continuous_id).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (hg.norm.const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_comm _ _).trans_le (norm_mul_gradient_radCutoff_le hC hbound n x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [gradient_radCutoff_eventually_zero x] with n hn; simp [hn]
  simpa only [integral_zero] using hlim

private lemma tendsto_integral_grad_radCutoff_cross {N : ℕ} (v : H¹(N)) :
    Tendsto (fun n : ℕ ↦
      ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_unitBump_le N
  have hgv_m : AEStronglyMeasurable (W1p.gradient v : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient v)
  have hgv_sq : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ)
      atTop (𝓝 (∫ _ : ℝ^[N], (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C) * ‖W1p.gradient v x‖ ^ 2)
      (fun n ↦ (((ContDiff.continuous_gradient (contDiff_radCutoff n)
          (by simp)).aestronglyMeasurable.inner hgv_m).mul
        (hgv_m.inner continuous_id.aestronglyMeasurable)))
      (hgv_sq.const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      calc |⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ| * |⟪W1p.gradient v x, x⟫_ℝ|
          ≤ (‖∇ (radCutoff n) x‖ * ‖W1p.gradient v x‖) * (‖W1p.gradient v x‖ * ‖x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖x‖ * ‖∇ (radCutoff n) x‖) * ‖W1p.gradient v x‖ ^ 2 := by ring
        _ ≤ (2 * C) * ‖W1p.gradient v x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (norm_mul_gradient_radCutoff_le hC hbound n x) (sq_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [gradient_radCutoff_eventually_zero x] with n hn; simp [hn]
  simpa only [integral_zero] using hlim

private def virialWeight {N : ℕ} (n : ℕ) (j : Fin N) (x : ℝ^[N]) : ℝ :=
  radCutoff n x * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ

private lemma contDiff_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) :
    ContDiff ℝ ∞ (virialWeight n j) :=
  (contDiff_radCutoff n).mul (contDiff_id.inner ℝ contDiff_const)

private lemma hasCompactSupport_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) :
    HasCompactSupport (virialWeight n j) :=
  (hasCompactSupport_radCutoff n).mul_right

private lemma inner_gradient_virialWeight {N : ℕ} (n : ℕ) (j : Fin N) (x y : ℝ^[N]) :
    ⟪∇ (virialWeight n j) x, y⟫_ℝ =
      ⟪∇ (radCutoff n) x, y⟫_ℝ * ⟪x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ +
        radCutoff n x * ⟪y, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ j
  have h1 : HasFDerivAt (radCutoff n) (fderiv ℝ (radCutoff n) x) x :=
    ((contDiff_radCutoff n).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ^[N] ↦ ⟪z, e⟫_ℝ) (innerSL ℝ e) x := by
    rw [show (fun z : ℝ^[N] ↦ ⟪z, e⟫_ℝ) = (innerSL ℝ e : ℝ^[N] → ℝ) from
      funext fun z ↦ by simp [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ e).hasFDerivAt
  have hprod : HasFDerivAt (virialWeight n j)
      (radCutoff n x • innerSL ℝ e + ⟪x, e⟫_ℝ • fderiv ℝ (radCutoff n) x) x :=
    h1.mul h2
  rw [inner_gradient_left, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, ← inner_gradient_left]
  rw [real_inner_comm e y]; ring

private lemma sum_lineDeriv_virialWeight {N : ℕ} (n : ℕ) (x : ℝ^[N]) :
    (∑ j : Fin N, lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j)) =
      (N : ℝ) * radCutoff n x + ⟪∇ (radCutoff n) x, x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hterm : ∀ j : Fin N, lineDeriv ℝ (virialWeight n j) x (b j) =
      ⟪∇ (radCutoff n) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ + radCutoff n x := fun j ↦ by
    have hbb : ⟪b j, b j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [((contDiff_virialWeight n j).differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left, inner_gradient_virialWeight,
      show ⟪b j, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ = 1 from hbb, mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (∑ j : Fin N, ⟪∇ (radCutoff n) x, b j⟫_ℝ * ⟪x, b j⟫_ℝ) = ⟪∇ (radCutoff n) x, x⟫_ℝ by
      simpa only [real_inner_comm (b _) x] using b.sum_inner_mul_inner (∇ (radCutoff n) x) x,
    add_comm]

private lemma integrable_radCutoff_mul {N : ℕ} (n : ℕ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦ radCutoff n x * g x) volume :=
  hg.norm.mono' ((contDiff_radCutoff n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radCutoff_nonneg n x), Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (radCutoff_le_one n x) (abs_nonneg _))

private lemma integrable_inner_grad_radCutoff_mul {N : ℕ} (n : ℕ) {g : ℝ^[N] → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦ ⟪∇ (radCutoff n) x, x⟫_ℝ * g x) volume := by
  obtain ⟨Cb, hCb, hCb_bound⟩ := exists_norm_fderiv_unitBump_le N
  refine (hg.norm.const_mul (2 * Cb)).mono'
    ((((ContDiff.continuous_gradient (contDiff_radCutoff n) (by simp)).inner
      continuous_id).aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    ((mul_comm _ _).trans_le (norm_mul_gradient_radCutoff_le hCb hCb_bound n x))) (abs_nonneg _)

private lemma integrable_lineDeriv_virialWeight_mul {N : ℕ} (n : ℕ) (j : Fin N)
    {g : ℝ^[N] → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : ℝ^[N] ↦
      lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) volume := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  obtain ⟨K, _, _, hK_grad⟩ :=
    exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
  have hld_eq : ∀ x, lineDeriv ℝ (virialWeight n j) x (b j) =
      ⟪∇ (virialWeight n j) x, b j⟫_ℝ := fun x ↦ by
    rw [((contDiff_virialWeight n j).differentiable (by simp) x).lineDeriv_eq_fderiv,
      inner_gradient_left]
  have hcont : Continuous (fun x ↦ lineDeriv ℝ (virialWeight n j) x (b j)) := by
    rw [funext hld_eq]
    exact (ContDiff.continuous_gradient (contDiff_virialWeight n j) (by simp)).inner
      continuous_const
  refine (hg.norm.const_mul K).mono'
    (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, hld_eq x]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 j, mul_one]; exact hK_grad x)

private lemma sum_integral_lineDeriv_virialWeight_mul {N : ℕ} (n : ℕ)
    {g : ℝ^[N] → ℝ} (hg : Integrable g volume) :
    (∑ j : Fin N, ∫ x : ℝ^[N],
        lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) =
      (N : ℝ) * (∫ x : ℝ^[N], radCutoff n x * g x) +
        ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * g x := by
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ integrable_lineDeriv_virialWeight_mul n j hg)]
  have hcongr : (fun x : ℝ^[N] ↦ ∑ j : Fin N,
        lineDeriv ℝ (virialWeight n j) x (EuclideanSpace.basisFun (Fin N) ℝ j) * g x) =
      fun x ↦ (N : ℝ) * (radCutoff n x * g x) + ⟪∇ (radCutoff n) x, x⟫_ℝ * g x :=
    funext fun x ↦ by rw [← Finset.sum_mul, sum_lineDeriv_virialWeight]; ring
  rw [hcongr, integral_add ((integrable_radCutoff_mul n hg).const_mul (N : ℝ))
    (integrable_inner_grad_radCutoff_mul n hg), integral_const_mul]

private lemma virial_mass_term {N : ℕ} (n : ℕ) (v : H¹(N)) (wj : Fin N → H¹(N))
    (hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    (∫ x : ℝ^[N], W1p.value v x * W1p.value (∑ j : Fin N, wj j) x) =
      (-(N : ℝ) / 2) * (∫ x : ℝ^[N], radCutoff n x * (W1p.value v x) ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * (W1p.value v x) ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hv_sq : Integrable (fun x : ℝ^[N] ↦ (W1p.value v x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.value v)).integrable_sq
  have hinner_sum : (∫ x : ℝ^[N], W1p.value v x * W1p.value (∑ j : Fin N, wj j) x) =
      ∑ j : Fin N, ∫ x : ℝ^[N], W1p.value v x * W1p.value (wj j) x := by
    have hi : ∀ w : H¹(N), (∫ x : ℝ^[N], W1p.value v x * W1p.value w x) =
        ⟪W1p.value v, W1p.value w⟫_ℝ := fun w ↦ by
      simpa only [Opens.coe_top, setIntegral_univ] using (W1p.inner_value_eq_setIntegral v w).symm
    rw [hi, show W1p.value (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.value (wj j) by
      simp only [← W1p.valueL_apply, map_sum], inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hi (wj j)).symm
  have hterm : ∀ j : Fin N, ∫ x : ℝ^[N], W1p.value v x * W1p.value (wj j) x =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N],
        lineDeriv ℝ (virialWeight n j) x (b j) * (W1p.value v x) ^ 2 := fun j ↦
    (integral_congr_ae ((hwj_val j).mono fun _ hx ↦ by rw [hx]; ring)).trans
      (integral_mul_value_mul_inner_gradient_eq (contDiff_virialWeight n j)
        (hasCompactSupport_virialWeight n j) (b j) v)
  rw [hinner_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n hv_sq]; ring

private lemma virial_pow_term {N : ℕ} {p M : ℝ} (hp : 2 < p) (hM : 0 ≤ M)
    (n : ℕ) (v : H¹(N)) (hv_pow : Integrable (fun x : ℝ^[N] ↦ |W1p.value v x| ^ p) volume)
    (hv_bd : ∀ᵐ x : ℝ^[N], |W1p.value v x| ≤ M) (wj : Fin N → H¹(N))
    (hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ virialWeight n j x * ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) * W1p.value v x * W1p.value (∑ j : Fin N, wj j) x =
      (-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value v x| ^ p) -
        (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * |W1p.value v x| ^ p) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hval_ae : (W1p.value (∑ j : Fin N, wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ∑ j : Fin N, W1p.value (wj j) x := by
    rw [show W1p.value (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.value (wj j) by
      simp only [← W1p.valueL_apply, map_sum]]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin N ↦ W1p.value (wj j))
  have h1 : ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) * W1p.value v x *
        W1p.value (∑ j : Fin N, wj j) x =
      ∑ j : Fin N, ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) * W1p.value v x *
        W1p.value (wj j) x :=
    (integral_congr_ae (hval_ae.mono fun _ hx ↦ by rw [hx, Finset.mul_sum])).trans
      (integral_finsetSum Finset.univ fun j _ ↦ integrable_rpow_mul_of_ae_bounded hp hv_bd (wj j))
  have hterm : ∀ j : Fin N, ∫ x : ℝ^[N], |W1p.value v x| ^ (p - 2) *
      W1p.value v x * W1p.value (wj j) x =
      -(1 / p) * ∫ x : ℝ^[N], lineDeriv ℝ (virialWeight n j) x (b j) * |W1p.value v x| ^ p :=
    fun j ↦ (integral_congr_ae ((hwj_val j).mono fun _ hx ↦ by rw [hx]; ring)).trans
      (integral_mul_abs_rpow_mul_inner_gradient_eq hp hM hv_bd (contDiff_virialWeight n j)
        (hasCompactSupport_virialWeight n j) (b j))
  rw [h1, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n hv_pow]; ring

private lemma virial_grad_term_A {N : ℕ} (n : ℕ) (v : H¹(N)) (d : Fin N → H¹(N))
    (hd_val : ∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin N,
      (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ) :
    (∑ j : Fin N, ∫ x : ℝ^[N], virialWeight n j x * ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ) =
      (-(N : ℝ) / 2) * (∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient v x‖ ^ 2) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖W1p.gradient v x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgv_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hint_ij : ∀ j i : Fin N, Integrable
      (fun x : ℝ^[N] ↦ virialWeight n j x * W1p.value (d i) x *
        ⟪W1p.gradient (d i) x, b j⟫_ℝ) volume := fun j i ↦ by
    obtain ⟨K, _, hK_val, _⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    have ha_m : AEStronglyMeasurable (W1p.value (d i) : ℝ^[N] → ℝ) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.value (d i))
    have hb_m : AEStronglyMeasurable (W1p.gradient (d i) : ℝ^[N] → ℝ^[N]) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.gradient (d i))
    have hdom : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (d i) x‖ * ‖W1p.gradient (d i) x‖)
        volume := by
      have h : Integrable (fun x : ℝ^[N] ↦ ‖W1p.value (d i) x‖ * ‖W1p.gradient (d i) x‖)
          (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
        (Lp.memLp (W1p.value (d i))).norm.integrable_mul (Lp.memLp (W1p.gradient (d i))).norm
      simpa only [Opens.coe_top, Measure.restrict_univ] using h
    refine (hdom.const_mul K).mono'
      (((contDiff_virialWeight n j).continuous.aestronglyMeasurable.mul ha_m).mul
        (hb_m.inner aestronglyMeasurable_const)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |virialWeight n j x| * |W1p.value (d i) x| * |⟪W1p.gradient (d i) x, b j⟫_ℝ|
        ≤ K * |W1p.value (d i) x| * (‖W1p.gradient (d i) x‖ * ‖b j‖) := by
          gcongr; · exact hK_val x
          · exact abs_real_inner_le_norm _ _
      _ = K * (|W1p.value (d i) x| * ‖W1p.gradient (d i) x‖) := by rw [b.orthonormal.1 j]; ring
  have hterm_j : ∀ j : Fin N, ∫ x : ℝ^[N], virialWeight n j x *
        ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ x : ℝ^[N], lineDeriv ℝ (virialWeight n j) x (b j) *
        ‖W1p.gradient v x‖ ^ 2 := fun j ↦ by
    have hexpand : ∫ x : ℝ^[N], virialWeight n j x * ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ =
        ∑ i : Fin N, ∫ x : ℝ^[N], virialWeight n j x * W1p.value (d i) x *
          ⟪W1p.gradient (d i) x, b j⟫_ℝ := by
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_ij j i)]; refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hd_val, ae_all_iff.mpr (fun i ↦ hd_symm i j)] with x hdv hds
      rw [← b.sum_inner_mul_inner (W1p.gradient v x) (W1p.gradient (d j) x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_comm (W1p.gradient (d j) x) (b i), ← hdv i, hds i]; ring
    rw [hexpand, Finset.sum_congr rfl fun i _ ↦ integral_mul_value_mul_inner_gradient_eq
      (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j) (b j) (d i),
      ← Finset.mul_sum]; congr 1
    have hdi_sq : ∀ i : Fin N, Integrable
        (fun x : ℝ^[N] ↦ lineDeriv ℝ (virialWeight n j) x (b j) * (W1p.value (d i) x) ^ 2)
        volume := fun i ↦ integrable_lineDeriv_virialWeight_mul n j (by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            (Lp.memLp (W1p.value (d i))).integrable_sq)
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hdi_sq i)]; refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hd_val] with x hdv
    rw [← Finset.mul_sum]; congr 1
    have hnorm := b.sum_inner_mul_inner (W1p.gradient v x) (W1p.gradient v x)
    rw [real_inner_self_eq_norm_sq] at hnorm; rw [← hnorm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdv i, real_inner_comm (b i), sq]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, ← Finset.mul_sum,
    sum_integral_lineDeriv_virialWeight_mul n hgv_sq]; ring

private lemma virial_grad_term_B {N : ℕ} (n : ℕ) (v : H¹(N)) :
    (∑ j : Fin N, ∫ x : ℝ^[N],
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ *
          ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) =
      (∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient v x‖ ^ 2) +
        ∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgv_m : AEStronglyMeasurable (W1p.gradient v : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient v)
  have hgv_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hint_B : ∀ j : Fin N, Integrable
      (fun x : ℝ^[N] ↦ ⟪W1p.gradient v x, b j⟫_ℝ *
        ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) volume := fun j ↦ by
    obtain ⟨K, _, _, hK_grad⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    refine (hgv_sq.const_mul K).mono'
      ((hgv_m.inner aestronglyMeasurable_const).mul
        (hgv_m.inner (ContDiff.continuous_gradient (contDiff_virialWeight n j)
          (by simp)).aestronglyMeasurable)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪W1p.gradient v x, b j⟫_ℝ| * |⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ|
        ≤ (‖W1p.gradient v x‖ * ‖b j‖) * (‖W1p.gradient v x‖ * ‖∇ (virialWeight n j) x‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖W1p.gradient v x‖ * 1) * (‖W1p.gradient v x‖ * K) := by
          rw [b.orthonormal.1 j]; gcongr; exact hK_grad x
      _ = K * ‖W1p.gradient v x‖ ^ 2 := by ring
  obtain ⟨Cb, hCb, hCb_bound⟩ := exists_norm_fderiv_unitBump_le N
  have hcross_int : Integrable (fun x : ℝ^[N] ↦
      ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ) volume := by
    refine (hgv_sq.const_mul (2 * Cb)).mono'
      (((ContDiff.continuous_gradient (contDiff_radCutoff n)
        (by simp)).aestronglyMeasurable.inner hgv_m).mul
        (hgv_m.inner continuous_id.aestronglyMeasurable)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ| * |⟪W1p.gradient v x, x⟫_ℝ|
        ≤ (‖∇ (radCutoff n) x‖ * ‖W1p.gradient v x‖) * (‖W1p.gradient v x‖ * ‖x‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖x‖ * ‖∇ (radCutoff n) x‖) * ‖W1p.gradient v x‖ ^ 2 := by ring
      _ ≤ (2 * Cb) * ‖W1p.gradient v x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_mul_gradient_radCutoff_le hCb hCb_bound n x)
            (sq_nonneg _)
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_B j),
    ← integral_add (integrable_radCutoff_mul n hgv_sq) hcross_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hinner_j : ∀ j : Fin N,
      ⟪W1p.gradient v x, b j⟫_ℝ * ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ =
      radCutoff n x * (⟪W1p.gradient v x, b j⟫_ℝ * ⟪b j, W1p.gradient v x⟫_ℝ) +
      ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * (⟪W1p.gradient v x, b j⟫_ℝ * ⟪b j, x⟫_ℝ) :=
    fun j ↦ by
      rw [real_inner_comm (∇ (virialWeight n j) x) (W1p.gradient v x),
        inner_gradient_virialWeight, real_inner_comm (W1p.gradient v x) (b j),
        real_inner_comm x (b j)]; ring
  dsimp only
  rw [Finset.sum_congr rfl fun j _ ↦ hinner_j j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

private lemma virial_grad_term {N : ℕ} (n : ℕ) (v : H¹(N)) (d wj : Fin N → H¹(N))
    (hd_val : ∀ j : Fin N, (W1p.value (d j) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hd_symm : ∀ i j : Fin N,
      (fun x ↦ ⟪W1p.gradient (d j) x, EuclideanSpace.basisFun (Fin N) ℝ i⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪W1p.gradient (d i) x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ)
    (hwj_grad : ∀ j : Fin N, (W1p.gradient (wj j) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ virialWeight n j x • W1p.gradient (d j) x +
        ⟪W1p.gradient v x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ •
          ∇ (virialWeight n j) x) :
    (∫ x : ℝ^[N], ⟪W1p.gradient v x, W1p.gradient (∑ j : Fin N, wj j) x⟫_ℝ) =
      ((1 - (N : ℝ) / 2) * ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient v x‖ ^ 2) +
        (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient v x⟫_ℝ * ⟪W1p.gradient v x, x⟫_ℝ) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖W1p.gradient v x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hgv_m : AEStronglyMeasurable (W1p.gradient v : ℝ^[N] → ℝ^[N]) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient v)
  have hgv_sq : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient v x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient v)).norm.integrable_sq
  have hinner_sum : (∫ x : ℝ^[N], ⟪W1p.gradient v x, W1p.gradient (∑ j : Fin N, wj j) x⟫_ℝ) =
      ∑ j : Fin N, ⟪W1p.gradient v, W1p.gradient (wj j)⟫_ℝ := by
    have hi : ∀ w : H¹(N), (∫ x : ℝ^[N], ⟪W1p.gradient v x, W1p.gradient w x⟫_ℝ) =
        ⟪W1p.gradient v, W1p.gradient w⟫_ℝ := fun w ↦ by
      rw [MeasureTheory.L2.inner_def]; simp only [Opens.coe_top, setIntegral_univ]
    rw [hi, show W1p.gradient (∑ j : Fin N, wj j) = ∑ j : Fin N, W1p.gradient (wj j) by
      simp only [← W1p.gradientL_apply, map_sum], inner_sum]
  have hsplit : ∀ j : Fin N, ⟪W1p.gradient v, W1p.gradient (wj j)⟫_ℝ =
      (∫ x : ℝ^[N], virialWeight n j x * ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ) +
      (∫ x : ℝ^[N], ⟪W1p.gradient v x, b j⟫_ℝ *
        ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) := fun j ↦ by
    obtain ⟨K, _, hK_val, hK_grad⟩ :=
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    have hint_A : Integrable
        (fun x : ℝ^[N] ↦ virialWeight n j x * ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ)
        volume := by
      have h1 : Integrable (fun x : ℝ^[N] ↦ ⟪W1p.gradient v x, W1p.gradient (d j) x⟫_ℝ) volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient v) (W1p.gradient (d j))
      refine (h1.norm.const_mul K).mono'
        ((contDiff_virialWeight n j).continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK_val x) (abs_nonneg _)
    have hint_B : Integrable
        (fun x : ℝ^[N] ↦ ⟪W1p.gradient v x, b j⟫_ℝ *
          ⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ) volume := by
      refine (hgv_sq.const_mul K).mono'
        ((hgv_m.inner aestronglyMeasurable_const).mul
          (hgv_m.inner (ContDiff.continuous_gradient (contDiff_virialWeight n j)
            (by simp)).aestronglyMeasurable)) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |⟪W1p.gradient v x, b j⟫_ℝ| * |⟪W1p.gradient v x, ∇ (virialWeight n j) x⟫_ℝ|
          ≤ (‖W1p.gradient v x‖ * ‖b j‖) * (‖W1p.gradient v x‖ * ‖∇ (virialWeight n j) x‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖W1p.gradient v x‖ * 1) * (‖W1p.gradient v x‖ * K) := by
            rw [b.orthonormal.1 j]; gcongr; exact hK_grad x
        _ = K * ‖W1p.gradient v x‖ ^ 2 := by ring
    rw [MeasureTheory.L2.inner_def]; simp only [Opens.coe_top, setIntegral_univ]
    rw [← integral_add hint_A hint_B]
    refine integral_congr_ae ?_
    filter_upwards [hwj_grad j] with x hx
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hinner_sum, Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib,
    virial_grad_term_A n v d hd_val hd_symm, virial_grad_term_B n v]; ring

private lemma pohozaev_virial_unit_of_ae_bounded {N : ℕ} {lam c₁ c₂ p q M : ℝ}
    (hp2 : 2 < p) (hq2 : 2 < q) (hM : 0 ≤ M) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol 1 lam c₁ c₂ p q u)
    (hu_bd : ∀ᵐ x : ℝ^[N], |W1p.value u x| ≤ M) :
    (((N : ℝ) - 2) / 2) * ‖W1p.gradient u‖ ^ 2 =
      ((N : ℝ) / 2) * lam * ‖W1p.value u‖ ^ 2 +
      ((N : ℝ) / p) * c₁ * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
      ((N : ℝ) / q) * c₂ * (∫ x : ℝ^[N], |W1p.value u x| ^ q) := by
  obtain ⟨hp_int, hq_int, hweak_u⟩ := isWeakTwoPowerSol_iff.mp hsol
  obtain ⟨d, hd_val, hd_symm⟩ := exists_coord_derivs_of_unit_sol_bounded hp2 hq2 hM hsol hu_bd
  have hv_sq_int : Integrable (fun x : ℝ^[N] ↦ (W1p.value u x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.value u)).integrable_sq
  have hgv_sq_int : Integrable (fun x : ℝ^[N] ↦ ‖W1p.gradient u x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have htrunc : ∀ n : ℕ,
      ((1 - (N : ℝ) / 2) * ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient u x‖ ^ 2) +
        (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient u x⟫_ℝ * ⟪W1p.gradient u x, x⟫_ℝ) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖W1p.gradient u x‖ ^ 2) =
      lam * ((-(N : ℝ) / 2) * (∫ x : ℝ^[N], radCutoff n x * (W1p.value u x) ^ 2) -
          (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * (W1p.value u x) ^ 2)) +
        c₁ * ((-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value u x| ^ p) -
          (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * |W1p.value u x| ^ p)) +
        c₂ * ((-(N : ℝ) / q) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value u x| ^ q) -
          (1 / q) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * |W1p.value u x| ^ q)) := fun n ↦ by
    choose K hK hK_val hK_grad using fun j : Fin N ↦
      exists_bound_val_and_grad (contDiff_virialWeight n j) (hasCompactSupport_virialWeight n j)
    let wj : Fin N → H¹(N) := fun j ↦
      W1p.contDiffSMul (virialWeight n j) (contDiff_virialWeight n j) (hK j)
        (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
    have hwj_val : ∀ j : Fin N, (W1p.value (wj j) : ℝ^[N] → ℝ) =ᵐ[volume]
        fun x ↦ virialWeight n j x * ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ :=
      fun j ↦ by
        have h1 := W1p.value_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
          (contDiff_virialWeight n j) (hK j) (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
        simp only [Opens.coe_top, Measure.restrict_univ] at h1
        filter_upwards [h1, hd_val j] with x hx1 hxd
        exact hx1.trans ((smul_eq_mul _ _).trans (congrArg (virialWeight n j x * ·) hxd))
    have hwj_grad : ∀ j : Fin N, (W1p.gradient (wj j) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ virialWeight n j x • W1p.gradient (d j) x +
          ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin N) ℝ j⟫_ℝ • ∇ (virialWeight n j) x :=
      fun j ↦ by
        have h1 := W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
          (contDiff_virialWeight n j) (hK j) (fun x _ ↦ hK_val j x) (fun x _ ↦ hK_grad j x) (d j)
        simp only [Opens.coe_top, Measure.restrict_univ] at h1
        filter_upwards [h1, hd_val j] with x hx1 hxd
        exact hx1.trans (congrArg (virialWeight n j x • W1p.gradient (d j) x + ·)
          (congrArg (· • ∇ (virialWeight n j) x) hxd))
    have htest := hweak_u (∑ j : Fin N, wj j); rw [one_mul] at htest
    rwa [virial_grad_term n u d wj hd_val hd_symm hwj_grad, virial_mass_term n u wj hwj_val,
      virial_pow_term hp2 hM n u hp_int hu_bd wj hwj_val,
      virial_pow_term hq2 hM n u hq_int hu_bd wj hwj_val] at htest
  have hlhs_lim : Tendsto (fun n : ℕ ↦
      ((1 - (N : ℝ) / 2) * ∫ x : ℝ^[N], radCutoff n x * ‖W1p.gradient u x‖ ^ 2) +
        (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, W1p.gradient u x⟫_ℝ * ⟪W1p.gradient u x, x⟫_ℝ) -
        (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * ‖W1p.gradient u x‖ ^ 2))
      atTop (𝓝 (((1 - (N : ℝ) / 2) * ‖W1p.gradient u‖ ^ 2 + 0) - (1 / 2 : ℝ) * 0)) := by
    have h1 := (tendsto_integral_radCutoff_mul hgv_sq_int).const_mul (1 - (N : ℝ) / 2)
    rw [integral_norm_gradient_sq_eq_norm_sq u] at h1
    exact (h1.add (tendsto_integral_grad_radCutoff_cross u)).sub
      ((tendsto_integral_inner_grad_radCutoff_mul hgv_sq_int).const_mul (1 / 2 : ℝ))
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      lam * ((-(N : ℝ) / 2) * (∫ x : ℝ^[N], radCutoff n x * (W1p.value u x) ^ 2) -
          (1 / 2 : ℝ) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * (W1p.value u x) ^ 2)) +
        c₁ * ((-(N : ℝ) / p) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value u x| ^ p) -
          (1 / p) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * |W1p.value u x| ^ p)) +
        c₂ * ((-(N : ℝ) / q) * (∫ x : ℝ^[N], radCutoff n x * |W1p.value u x| ^ q) -
          (1 / q) * (∫ x : ℝ^[N], ⟪∇ (radCutoff n) x, x⟫_ℝ * |W1p.value u x| ^ q)))
      atTop
      (𝓝 (lam * ((-(N : ℝ) / 2) * ‖W1p.value u‖ ^ 2 - (1 / 2 : ℝ) * 0) +
        c₁ * ((-(N : ℝ) / p) * (∫ x : ℝ^[N], |W1p.value u x| ^ p) - (1 / p) * 0) +
        c₂ * ((-(N : ℝ) / q) * (∫ x : ℝ^[N], |W1p.value u x| ^ q) - (1 / q) * 0))) := by
    have hm1 := (tendsto_integral_radCutoff_mul hv_sq_int).const_mul (-(N : ℝ) / 2)
    rw [integral_value_sq_eq_norm_sq u] at hm1
    have hm := (hm1.sub ((tendsto_integral_inner_grad_radCutoff_mul hv_sq_int).const_mul
      (1 / 2 : ℝ))).const_mul lam
    have hp_lim := (((tendsto_integral_radCutoff_mul hp_int).const_mul (-(N : ℝ) / p)).sub
      ((tendsto_integral_inner_grad_radCutoff_mul hp_int).const_mul (1 / p))).const_mul c₁
    have hq_lim := (((tendsto_integral_radCutoff_mul hq_int).const_mul (-(N : ℝ) / q)).sub
      ((tendsto_integral_inner_grad_radCutoff_mul hq_int).const_mul (1 / q))).const_mul c₂
    exact (hm.add hp_lim).add hq_lim
  rw [funext htrunc] at hlhs_lim
  have heq := congrArg Neg.neg (tendsto_nhds_unique hlhs_lim hrhs_lim)
  have hL : (((N : ℝ) - 2) / 2) * ‖W1p.gradient u‖ ^ 2 =
      -(((1 - (N : ℝ) / 2) * ‖W1p.gradient u‖ ^ 2 + 0) - (1 / 2 : ℝ) * 0) := by ring
  have hR : -(lam * ((-(N : ℝ) / 2) * ‖W1p.value u‖ ^ 2 - (1 / 2 : ℝ) * 0) +
        c₁ * ((-(N : ℝ) / p) * (∫ x : ℝ^[N], |W1p.value u x| ^ p) - (1 / p) * 0) +
        c₂ * ((-(N : ℝ) / q) * (∫ x : ℝ^[N], |W1p.value u x| ^ q) - (1 / q) * 0)) =
      ((N : ℝ) / 2) * lam * ‖W1p.value u‖ ^ 2 +
        ((N : ℝ) / p) * c₁ * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
        ((N : ℝ) / q) * c₂ * (∫ x : ℝ^[N], |W1p.value u x| ^ q) := by ring
  exact hL.trans (heq.trans hR)

/-- **Bounded-solution whole-space Pohozaev virial identity**: for any dimension $N \in \mathbb{N}$,
$\kappa \neq 0$, exponents $p > 2$ and $q > 2$, and essentially bounded weak solution
$u \in W^{1,2}(\mathbb{R}^N)$ of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$, one has
$\frac{N - 2}{2} \kappa \|\nabla u\|_{L^2(\mathbb{R}^N)}^2 =
\frac{N}{2} \lambda \|u\|_{L^2(\mathbb{R}^N)}^2 + \frac{N}{p} c_1 \int_{\mathbb{R}^N} |u|^p +
\frac{N}{q} c_2 \int_{\mathbb{R}^N} |u|^q$. -/
theorem pohozaev_virial_of_ae_bounded {N : ℕ} {κ lam c₁ c₂ p q : ℝ}
    (hκ : κ ≠ 0) (hp2 : 2 < p) (hq2 : 2 < q) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x : ℝ^[N], |W1p.value u x| ≤ M) :
    (((N : ℝ) - 2) / 2) * κ * ‖W1p.gradient u‖ ^ 2 =
      ((N : ℝ) / 2) * lam * ‖W1p.value u‖ ^ 2 +
      ((N : ℝ) / p) * c₁ * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
      ((N : ℝ) / q) * c₂ * (∫ x : ℝ^[N], |W1p.value u x| ^ q) := by
  obtain ⟨M, hM, hu_bd⟩ := hbdd
  have hunit := pohozaev_virial_unit_of_ae_bounded hp2 hq2 hM (hsol.scale_kappa hκ) hu_bd
  have hmul := congrArg (κ * ·) hunit
  have hL : (((N : ℝ) - 2) / 2) * κ * ‖W1p.gradient u‖ ^ 2 =
      κ * ((((N : ℝ) - 2) / 2) * ‖W1p.gradient u‖ ^ 2) := by ring
  have hR : κ * (((N : ℝ) / 2) * (lam / κ) * ‖W1p.value u‖ ^ 2 +
        ((N : ℝ) / p) * (c₁ / κ) * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
        ((N : ℝ) / q) * (c₂ / κ) * (∫ x : ℝ^[N], |W1p.value u x| ^ q)) =
      ((N : ℝ) / 2) * lam * ‖W1p.value u‖ ^ 2 +
        ((N : ℝ) / p) * c₁ * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
        ((N : ℝ) / q) * c₂ * (∫ x : ℝ^[N], |W1p.value u x| ^ q) := by
    field_simp [hκ]
  exact hL.trans (hmul.trans hR)

end VirialCore

/-! ### Unconditional critical Pohozaev identities, nonexistence, and $N = 3$ Kwong witness -/

section CriticalIdentitiesAndConsequences

/-- **Unconditional critical and subcritical whole-space Pohozaev virial identity**: for every
dimension $N \ge 3$, $\kappa \neq 0$, exponents $p, q \in (2, 2^*]$ (including the critical Sobolev
exponent $2^* = 2 N / (N - 2)$), and weak solution $u \in W^{1,2}(\mathbb{R}^N)$ of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$, one has
$\frac{N - 2}{2} \kappa \|\nabla u\|_{L^2(\mathbb{R}^N)}^2 =
\frac{N}{2} \lambda \|u\|_{L^2(\mathbb{R}^N)}^2 + \frac{N}{p} c_1 \int_{\mathbb{R}^N} |u|^p +
\frac{N}{q} c_2 \int_{\mathbb{R}^N} |u|^q$. -/
theorem pohozaev_virial_of_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    (((N : ℝ) - 2) / 2) * κ * ‖W1p.gradient u‖ ^ 2 =
      ((N : ℝ) / 2) * lam * ‖W1p.value u‖ ^ 2 +
      ((N : ℝ) / p) * c₁ * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
      ((N : ℝ) / q) * c₂ * (∫ x : ℝ^[N], |W1p.value u x| ^ q) :=
  pohozaev_virial_of_ae_bounded hκ hp2 hq2 hsol
    (exists_ae_abs_le_of_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit hsol)

/-- **Multiplier-free whole-space Pohozaev identity**: subtracting the whole-space Pohozaev virial
identity from $\frac{N}{2}$ times the Nehari identity eliminates
$\lambda \|u\|_{L^2(\mathbb{R}^N)}^2$ and yields
$\kappa \|\nabla u\|_{L^2(\mathbb{R}^N)}^2 =
c_1 \frac{N(p - 2)}{2 p} \int_{\mathbb{R}^N} |u|^p +
c_2 \frac{N(q - 2)}{2 q} \int_{\mathbb{R}^N} |u|^q$
for every weak solution $u \in W^{1,2}(\mathbb{R}^N)$ with $N \ge 3$, $\kappa \neq 0$, and
$p, q \in (2, 2^*]$. -/
theorem pohozaev_multiplierFree_of_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    κ * ‖W1p.gradient u‖ ^ 2 =
      c₁ * ((N : ℝ) * (p - 2) / (2 * p)) * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
      c₂ * ((N : ℝ) * (q - 2) / (2 * q)) * (∫ x : ℝ^[N], |W1p.value u x| ^ q) := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  have hq0 : q ≠ 0 := (zero_lt_two.trans hq2).ne'
  have hneh := nehari_of_isWeakTwoPowerSol (zero_lt_two.trans hp2) (zero_lt_two.trans hq2) hsol
  have hpoh := pohozaev_virial_of_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit hsol
  have hcomb : κ * ‖W1p.gradient u‖ ^ 2 =
      ((N : ℝ) / 2) * (κ * ‖W1p.gradient u‖ ^ 2) -
        (((N : ℝ) - 2) / 2) * κ * ‖W1p.gradient u‖ ^ 2 := by ring
  rw [hcomb, hneh, hpoh]; field_simp [hp0, hq0]; ring

/-- **Three-dimensional multiplier-free Pohozaev identity**: in dimension $N = 3$, for any
$\kappa \neq 0$ and exponents $p, q \in (2, 6]$ (including the critical exponent $2^* = 6$), every
weak solution $u \in W^{1,2}(\mathbb{R}^3)$ of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$ satisfies
$\kappa \|\nabla u\|_{L^2(\mathbb{R}^3)}^2 =
c_1 \frac{3(p - 2)}{2 p} \int_{\mathbb{R}^3} |u|^p +
c_2 \frac{3(q - 2)}{2 q} \int_{\mathbb{R}^3} |u|^q$. -/
theorem pohozaev_multiplierFree_dim3 {κ lam c₁ c₂ p q : ℝ}
    (hκ : κ ≠ 0) (hp2 : 2 < p) (hp6 : p ≤ 6) (hq2 : 2 < q) (hq6 : q ≤ 6) {u : H¹(3)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    κ * ‖W1p.gradient u‖ ^ 2 =
      c₁ * (3 * (p - 2) / (2 * p)) * (∫ x : ℝ^[3], |W1p.value u x| ^ p) +
      c₂ * (3 * (q - 2) / (2 * q)) * (∫ x : ℝ^[3], |W1p.value u x| ^ q) := by
  simpa only [Nat.cast_ofNat] using pohozaev_multiplierFree_of_isWeakTwoPowerSol
    (by decide : 3 ≤ 3) hκ hp2 (by rwa [sobolevCritExp_three]) hq2 (by rwa [sobolevCritExp_three])
    hsol

/-- **Gradient-free Pucci--Serrin identity**: subtracting $\frac{N - 2}{2}$ times the Nehari
identity from the whole-space Pohozaev virial identity eliminates
$\kappa \|\nabla u\|_{L^2(\mathbb{R}^N)}^2$ and yields
$\lambda \|u\|_{L^2(\mathbb{R}^N)}^2 + c_1 \bigl(\frac{N}{p} - \frac{N - 2}{2}\bigr)
\int_{\mathbb{R}^N} |u|^p + c_2 \bigl(\frac{N}{q} - \frac{N - 2}{2}\bigr)
\int_{\mathbb{R}^N} |u|^q = 0$
for every weak solution $u \in W^{1,2}(\mathbb{R}^N)$ with $N \ge 3$, $\kappa \neq 0$, and
$p, q \in (2, 2^*]$. -/
theorem pohozaev_gradientFree_of_isWeakTwoPowerSol {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : κ ≠ 0) (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    lam * ‖W1p.value u‖ ^ 2 +
      c₁ * ((N : ℝ) / p - ((N : ℝ) - 2) / 2) * (∫ x : ℝ^[N], |W1p.value u x| ^ p) +
      c₂ * ((N : ℝ) / q - ((N : ℝ) - 2) / 2) * (∫ x : ℝ^[N], |W1p.value u x| ^ q) = 0 := by
  have hneh := nehari_of_isWeakTwoPowerSol (zero_lt_two.trans hp2) (zero_lt_two.trans hq2) hsol
  have hpoh := pohozaev_virial_of_isWeakTwoPowerSol hN hκ hp2 hp_crit hq2 hq_crit hsol
  have hsub : (((N : ℝ) - 2) / 2) * (κ * ‖W1p.gradient u‖ ^ 2) =
      (((N : ℝ) - 2) / 2) * κ * ‖W1p.gradient u‖ ^ 2 := by ring
  rw [hneh, hpoh] at hsub
  linear_combination -hsub

/-- **Whole-space pure-critical nonexistence at nonzero frequency**: for $N \ge 3$, $\kappa \neq 0$,
and any $\lambda \neq 0$ and $c_1, c_2 \in \mathbb{R}$, every weak solution
$u \in W^{1,2}(\mathbb{R}^N)$ of the pure Sobolev-critical equation ($p = q = 2^*$) is identically
zero. -/
theorem eq_zero_of_critical_ne_zero_lam {N : ℕ} (hN : 3 ≤ N) {κ lam c₁ c₂ : ℝ}
    (hκ : κ ≠ 0) (hlam : lam ≠ 0) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ (sobolevCritExp N) (sobolevCritExp N) u) :
    u = 0 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpstar_gt2 := two_lt_sobolevCritExp hN
  have hgfree := pohozaev_gradientFree_of_isWeakTwoPowerSol hN hκ hpstar_gt2 le_rfl
    hpstar_gt2 le_rfl hsol
  have hcoeff : (N : ℝ) / sobolevCritExp N - ((N : ℝ) - 2) / 2 = 0 := by
    rw [sobolevCritExp_def]; field_simp [show (N : ℝ) - 2 ≠ 0 by linarith]; ring
  simp only [hcoeff, mul_zero, zero_mul, add_zero] at hgfree
  have hnorm0 : ‖W1p.value u‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hgfree).resolve_left hlam)
  exact W1p.ext_value ((norm_eq_zero.mp hnorm0).trans W1p.value_zero.symm)

private lemma eq_zero_of_norm_gradient_eq_zero {N : ℕ} (hN : 3 ≤ N) {u : H¹(N)}
    (hg0 : ‖W1p.gradient u‖ = 0) : u = 0 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpstar_gt2 := two_lt_sobolevCritExp hN
  have hpstar_pos := sobolevCritExp_pos hN
  let _ : Fact (1 ≤ ENNReal.ofReal (sobolevCritExp N)) :=
    ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hexp : (ENNReal.ofReal (sobolevCritExp N))⁻¹ +
      (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos hpstar_pos,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < N),
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar_pos.le) (inv_nonneg.mpr (by linarith)),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [sobolevCritExp_def]; field_simp; ring
  let S := W1p.sobolevEmbeddingTopL (mu := volume) (p := (2 : ℝ≥0∞))
    (pstar := ENNReal.ofReal (sobolevCritExp N)) ENNReal.ofReal_ne_top hexp
  have hSle := W1p.norm_sobolevEmbeddingTopL_le (mu := volume) (p := (2 : ℝ≥0∞))
    (pstar := ENNReal.ofReal (sobolevCritExp N)) ENNReal.ofReal_ne_top hexp u
  rw [hg0, mul_zero] at hSle
  have hSz0 : S u = 0 := norm_eq_zero.mp (le_antisymm hSle (norm_nonneg (S u)))
  have hae : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
      (W1p.value (0 : H¹(N)) : ℝ^[N] → ℝ) := by
    have h1 := W1p.coeFn_sobolevEmbeddingTopL (mu := volume) (p := (2 : ℝ≥0∞))
      (pstar := ENNReal.ofReal (sobolevCritExp N)) ENNReal.ofReal_ne_top hexp u
    rw [hSz0] at h1; rw [W1p.value_zero]
    exact h1.symm.trans ((Lp.coeFn_zero ℝ (ENNReal.ofReal (sobolevCritExp N)) _).trans
      (Lp.coeFn_zero ℝ 2 _).symm)
  exact W1p.ext_value (Lp.ext hae)

/-- **Whole-space defocusing nonexistence**: in dimension $N \ge 3$, if $\kappa > 0$,
$c_1 \le 0$, $c_2 \le 0$, and $p, q \in (2, 2^*]$, then for every real frequency
$\lambda \in \mathbb{R}$ (including $\lambda \ge 0$, where the Nehari identity is indefinite), the
only weak solution $u \in W^{1,2}(\mathbb{R}^N)$ of
$-\kappa \Delta u = \lambda u + c_1 |u|^{p - 2} u + c_2 |u|^{q - 2} u$ is $u = 0$. -/
theorem eq_zero_of_defocusing {N : ℕ} (hN : 3 ≤ N)
    {κ lam c₁ c₂ p q : ℝ} (hκ : 0 < κ) (hc₁ : c₁ ≤ 0) (hc₂ : c₂ ≤ 0)
    (hp2 : 2 < p) (hp_crit : p ≤ sobolevCritExp N)
    (hq2 : 2 < q) (hq_crit : q ≤ sobolevCritExp N) {u : H¹(N)}
    (hsol : IsWeakTwoPowerSol κ lam c₁ c₂ p q u) :
    u = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmfree := pohozaev_multiplierFree_of_isWeakTwoPowerSol hN hκ.ne' hp2 hp_crit hq2 hq_crit hsol
  have ht1 : c₁ * ((N : ℝ) * (p - 2) / (2 * p)) * (∫ x : ℝ^[N], |W1p.value u x| ^ p) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hc₁
        (div_nonneg (mul_nonneg hN_pos.le (by linarith)) (by linarith)))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have ht2 : c₂ * ((N : ℝ) * (q - 2) / (2 * q)) * (∫ x : ℝ^[N], |W1p.value u x| ^ q) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hc₂
        (div_nonneg (mul_nonneg hN_pos.le (by linarith)) (by linarith)))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hg_sq : ‖W1p.gradient u‖ ^ 2 = 0 := by
    have hle : κ * ‖W1p.gradient u‖ ^ 2 ≤ 0 := by linarith
    have hge : 0 ≤ κ * ‖W1p.gradient u‖ ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
    exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left hκ.ne'
  exact eq_zero_of_norm_gradient_eq_zero hN (sq_eq_zero_iff.mp hg_sq)

/-- **Intended-domain three-dimensional Kwong ground-state witness**: for any subcritical exponent
$p \in (2, 6)$ and any exponent $q \in (2, 6]$ (including the critical exponent $2^* = 6$), Kwong's
unit-frequency ground state defines a nonzero, almost-everywhere strictly positive weak solution
$u \in W^{1,2}(\mathbb{R}^3)$ of $-\Delta u = -u + |u|^{p - 2} u + 0 \cdot |u|^{q - 2} u$
($\kappa = 1$, $\lambda = -1$, $c_1 = 1$, $c_2 = 0$) satisfying
$0 < \|\nabla u\|_{L^2(\mathbb{R}^3)}^2 = \frac{3(p - 2)}{2 p} \int_{\mathbb{R}^3} |u|^p$. -/
theorem exists_pos_kwong_isWeakTwoPowerSol_dim3 {p q : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6) (hq2 : 2 < q) (hq6 : q ≤ 6) :
    ∃ u : H¹(3),
      u ≠ 0 ∧
      (∀ᵐ x : ℝ^[3], 0 < W1p.value u x) ∧
      IsWeakTwoPowerSol 1 (-1) 1 0 p q u ∧
      0 < ‖W1p.gradient u‖ ^ 2 ∧
      ‖W1p.gradient u‖ ^ 2 = (3 * (p - 2) / (2 * p)) * ∫ x : ℝ^[3], |W1p.value u x| ^ p := by
  have hsub : IsEnergySubcritical 3 p :=
    isEnergySubcritical_iff.mpr ⟨by decide, hp2, fun _ ↦ by
      rw [sobolevCriticalExp_def]; norm_num; exact hp6⟩
  obtain ⟨w, w_rad, hw_ne, _, hw_sol, hw_pos, _, hw_rad_ae, _, _⟩ :=
    kwong_fixedFreq_uniqueness_proof hsub one_pos
  let u : H¹(3) := (w : H¹(3))
  have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
  have hu_pos : ∀ᵐ x : ℝ^[3], 0 < W1p.value u x :=
    hw_rad_ae.mono fun x hx ↦ hx ▸ hw_pos ‖x‖ (norm_nonneg x)
  have hp_int := (integrable_abs_value_rpow_of_two_le_le_crit (by decide : 3 ≤ 3) hp2.le
    (by rw [sobolevCritExp_three]; exact hp6.le) u).2.1
  have hq_int := (integrable_abs_value_rpow_of_two_le_le_crit (by decide : 3 ≤ 3) hq2.le
    (by rw [sobolevCritExp_three]; exact hq6) u).2.1
  have hsol : IsWeakTwoPowerSol 1 (-1) 1 0 p q u := by
    refine isWeakTwoPowerSol_iff.mpr ⟨hp_int, hq_int, fun φ ↦ ?_⟩
    let v : H₀¹(3) := ⟨φ, W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top φ⟩
    have hweak := (isAutonomousLimitSol_iff.mp hw_sol).integral_eq v
    simp only [Opens.coe_top, setIntegral_univ, Pi.zero_apply, zero_mul, integral_zero,
      add_zero, one_mul] at hweak ⊢
    change (∫ x : ℝ^[3], ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ) +
        (∫ x : ℝ^[3], W1p.value u x * W1p.value φ x) =
        ∫ x : ℝ^[3], |W1p.value u x| ^ (p - 2) * W1p.value u x * W1p.value φ x at hweak
    linarith
  have hgrad_pos : 0 < ‖W1p.gradient u‖ ^ 2 := by
    refine sq_pos_of_ne_zero fun hg0 ↦ hu_ne ?_
    exact eq_zero_of_norm_gradient_eq_zero (by decide : 3 ≤ 3) hg0
  have hpoh := pohozaev_multiplierFree_dim3 one_ne_zero hp2 hp6.le hq2 hq6 hsol
  simp only [one_mul, zero_mul, add_zero] at hpoh
  exact ⟨u, hu_ne, hu_pos, hsol, hgrad_pos, hpoh⟩

end CriticalIdentitiesAndConsequences

end EllipticPDE

end
end
