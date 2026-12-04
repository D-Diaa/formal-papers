module

public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction
public import PaperLib.Geometry.SymplecticFloer.SymplecticCapacity

import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.CeramiLinking
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.ClarkeGalerkin
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexApprox
import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexGauge
import PaperLib.Geometry.SymplecticFloer.ComplexCalculus
import PaperLib.Geometry.SymplecticFloer.CylinderHamiltonian
import PaperLib.Geometry.SymplecticFloer.FourierGalerkin
import PaperLib.Geometry.SymplecticFloer.GalerkinAction
import PaperLib.Geometry.SymplecticFloer.LinkingMinimax
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Compactness.Compact

/-!
# Coincidence of Hofer–Zehnder and Ekeland–Hofer–Zehnder Capacities on Convex Domains

Proves the Hofer–Zehnder upper bound $c_{\mathrm{HZ}}(U) \le c_{\mathrm{EHZ}}(U)$ and hence
the full coincidence $c_{\mathrm{HZ}}(U) = c_{\mathrm{EHZ}}(U)$ for every nonempty bounded open
convex set $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$) via outer smooth strictly
convex approximation, a gauge-adapted modified Hamiltonian, finite-dimensional Rabinowitz linking
under the Cerami condition, and uniform $H^{1/2}$/$H^1$ compactness, entirely under standard Lean
axioms.

## Main results

- `hoferZehnderCapacity_le_ehzCapacity_of_convex`: the Hofer–Zehnder capacity is bounded above by
  the Ekeland–Hofer–Zehnder capacity on every nonempty bounded open convex subset of
  $\mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$).
- `hoferZehnderCapacity_eq_ehzCapacity_of_convex`: coincidence
  $c_{\mathrm{HZ}}(U) = c_{\mathrm{EHZ}}(U)$ on every nonempty bounded open convex subset of
  $\mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$).
- `hoferZehnderCapacity_eq_ehzCapacity_symplecticBall`: concrete non-degenerate witness on the
  open symplectic ball $B^{2n}(R)$.

## References

- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, Math. Z. 200 (1989),
  355--378.
- H. Hofer and E. Zehnder, *A new capacity for symplectic manifolds*, in *Analysis, et cetera*,
  Academic Press, 1990, pp. 405--427.
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti Topology intervalIntegral
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval NNReal Pointwise

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Phase (n : ℕ) := E n × E n
private abbrev CSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev IccZ (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-! ### 1. Fourier, integral, and trigonometric-polynomial helpers -/

section FourierHelpers

private lemma icc_union_neg_pos (N : ℕ) : IccZ N = Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) :=
  by ext k; simp only [IccZ, Finset.mem_Icc, Finset.mem_union]; omega

private lemma disjoint_icc_neg_pos (N : ℕ) :
    Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega

private lemma int_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, (f t + g t) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma int_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, (f t - g t) = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
  integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma int_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    {f : ι → ℝ → F} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in (0 : ℝ)..1, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t :=
  integral_finsetSum fun i hi ↦ (hf i hi).intervalIntegrable 0 1

private lemma int_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t) : ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..1, g t :=
  integral_mono_on (μ := volume) zero_le_one (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1) h

private lemma cont_fe {n : ℕ} (k : ℤ) {f : ℝ → CSpace n} (hf : Continuous f) :
    Continuous (fun t ↦ fourierExp k t • f t) := (continuous_fourierExp k).fun_smul hf

private lemma int_inner_right {n : ℕ} {f : ℝ → CSpace n} (hf : Continuous f) (a : CSpace n) :
    ∫ t in (0 : ℝ)..1, realInnerC (f t) a = realInnerC (∫ t in (0 : ℝ)..1, f t) a := by
  simpa [realInnerCLM_apply, realInnerC_comm] using ContinuousLinearMap.intervalIntegral_comp_comm
    (realInnerCLM a) (f := f) (hf.intervalIntegrable (μ := volume) 0 1)

private lemma cont_inner {n : ℕ} {X : Type*} [TopologicalSpace X] {f g : X → CSpace n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ realInnerC (f x) (g x)) := by
  simp_rw [realInnerC_eq_sum]
  exact continuous_finsetSum _ fun j _ ↦
    ((Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp hf)).mul
      (Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp hg))).add
      ((Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp hf)).mul
        (Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp hg)))

private lemma inner_toC {n : ℕ} (u v : Phase n) :
    realInnerC (phaseComplexEquiv n u) (phaseComplexEquiv n v) = symplecticInner u v := by
  have h1 := norm_sq_phaseComplexEquiv (u + v)
  have h2 := norm_sq_phaseComplexEquiv u; have h3 := norm_sq_phaseComplexEquiv v
  rw [map_add, norm_sq_add_realInnerC] at h1
  rw [symplecticInner_apply, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
    inner_add_right, inner_add_left, inner_add_right, inner_add_right] at h1
  rw [symplecticInner_apply] at h2 h3 ⊢; linarith [real_inner_comm u.1 v.1, real_inner_comm u.2 v.2]

private lemma realInnerC_complexGradH_self {n : ℕ} (G : SmoothConvexGauge n) (w : CSpace n) :
    realInnerC (complexGradH G w) w = 2 * complexGaugeH G w := by
  have h := inner_toC (G.gradH ((phaseComplexEquiv n).symm w)) ((phaseComplexEquiv n).symm w)
  rw [(phaseComplexEquiv n).apply_symm_apply, ← complexGradH_apply] at h
  rw [h, G.symplecticInner_gradH_self, complexGaugeH_apply, G.H_apply]; ring

private lemma complexGaugeHStar_smul {n : ℕ} (G : SmoothConvexGauge n) {c : ℝ} (hc : 0 ≤ c)
    (w : CSpace n) : complexGaugeHStar G (c • w) = c ^ 2 * complexGaugeHStar G w := by
  rw [complexGaugeHStar_apply, complexGaugeHStar_apply, G.HStar_apply, G.HStar_apply, map_smul,
    symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K hc]; ring

private lemma clarkeExtCoeff_eq_zero_of_not_mem {n N : ℕ} (c : ClarkeGalerkinSpace n N)
    {k : ℤ} (hk : k ∉ IccZ N) : clarkeExtCoeff c k = 0 := by
  rw [clarkeExtCoeff_apply]; exact dite_eq_right fun h ↦ absurd (Finset.mem_of_mem_erase h) hk

private lemma norm_symm_bounds {n : ℕ} (w : CSpace n) :
    ‖(phaseComplexEquiv n).symm w‖ ≤ ‖w‖ ∧ ‖w‖ ^ 2 ≤ 2 * ‖(phaseComplexEquiv n).symm w‖ ^ 2 := by
  set z := (phaseComplexEquiv n).symm w; have h := norm_sq_phaseComplexEquiv z
  rw [(phaseComplexEquiv n).apply_symm_apply, symplecticInner_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  refine ⟨?_, by linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2]⟩
  have hsq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Prod.norm_def, h]; rcases le_total ‖z.1‖ ‖z.2‖ with hle | hle
    · rw [max_eq_right hle]; nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    · rw [max_eq_left hle]; nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  nlinarith [norm_nonneg z, norm_nonneg w]

private lemma mem_IccZ_of_natAbs_le {k : ℤ} {N : ℕ} (h : k.natAbs ≤ N) : k ∈ IccZ N :=
  Finset.mem_Icc.mpr <| abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast h)

private lemma not_mem_IccZ_of_lt_abs {N : ℕ} {k : ℤ} (h : (N : ℤ) < |k|) : k ∉ IccZ N := by
  rw [Finset.mem_Icc]; rcases lt_or_ge k 0 with hk | hk
  · rw [abs_of_neg hk] at h; omega
  · rw [abs_of_nonneg hk] at h; omega

private lemma norm_inv_smul_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

private lemma galerkinLoop_zero_smul {n N : ℕ} (r : ℝ) (u : GalerkinV n N) (t : ℝ) :
    galerkinLoop 0 (r • u) t = r • galerkinLoop 0 u t := by
  rw [galerkinLoop_eq_add_evalCLM, galerkinLoop_eq_add_evalCLM, zero_add, zero_add, map_smul]

private lemma integral_norm_sq_galerkinLoop_zero {n N : ℕ} (u : GalerkinV n N) :
    ∫ t in (0 : ℝ)..1, ‖galerkinLoop 0 u t‖ ^ 2 = ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2 := by
  rw [show (fun t ↦ ‖galerkinLoop 0 u t‖ ^ 2) = fun t ↦ ‖∑ k ∈ IccZ N, fourierExp k t •
    modeCoeff n N k u‖ ^ 2 from funext fun t ↦ by rw [galerkinLoop_def, zero_add],
    integral_norm_sq_trigPoly]

private lemma modeCoeff_eq_integral_of_crit {n N : ℕ} {Hbar : CSpace n → ℝ}
    {u : GalerkinV n N} (hcrit : galerkinGrad Hbar 0 u = 0) {k : ℤ} (hk : k ∈ IccZ N) :
    (2 * Real.pi * (k : ℝ)) • modeCoeff n N k u =
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop 0 u t) := by
  have hm := modeCoeff_galerkinGrad Hbar 0 u hk; rw [hcrit, map_zero] at hm
  exact sub_eq_zero.mp ((smul_eq_zero.mp hm.symm).resolve_left
    (inv_ne_zero (galerkinWeight_pos k).ne'))

private lemma exists_strictMono_atTop_of_unbdd {a : ℕ → ℝ} (hunb : ∀ R : ℝ, ∃ j : ℕ, R < a j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 < a (φ k) := by
  have hstep : ∀ k : ℕ, ∃ j : ℕ, k < j ∧ (k : ℝ) + 1 < a j := fun k ↦ by
    obtain ⟨j, hj⟩ := hunb (max ((k : ℝ) + 1)
      ((Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ a))
    exact ⟨j, lt_of_not_ge fun hle ↦ not_lt_of_ge ((Finset.le_sup' a
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)) hj,
      (le_max_left _ _).trans_lt hj⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hunb 1))
    fun k prev ↦ Classical.choose (hstep (max prev (k + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    (le_max_left _ _).trans_lt (Classical.choose_spec (hstep (max (φ k) (k + 1)))).1, fun k ↦ ?_⟩
  cases k with
  | zero => simpa [φ] using Classical.choose_spec (hunb 1)
  | succ k =>
    have : ((k + 1 : ℕ) : ℝ) ≤ ((max (φ k) (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right (φ k) (k + 1)
    linarith [(Classical.choose_spec (hstep (max (φ k) (k + 1)))).2]

private lemma ae_galerkinLoop_ne_zero {n N : ℕ} {v : GalerkinV n N} (hv : v ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), galerkinLoop 0 v t ≠ 0 := by
  obtain ⟨k₀, hk₀, hne₀⟩ : ∃ k₀ ∈ IccZ N, modeCoeff n N k₀ v ≠ 0 := by
    by_contra h; push Not at h
    exact hv (galerkinV_ext_modeCoeff fun k hk ↦ by rw [map_zero]; exact h k hk)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, modeCoeff n N k₀ v j ≠ 0 := by
    by_contra h; push Not at h; exact hne₀ (by ext j; exact h j)
  let P : Polynomial ℂ := ∑ m ∈ Finset.range (2 * N + 1),
    Polynomial.C (modeCoeff n N ((m : ℤ) - (N : ℤ)) v j) * Polynomial.X ^ m
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    rw [Finset.mem_Icc] at hk₀; let m₀ : ℕ := (k₀ + (N : ℤ)).toNat
    have hcoeff : P.coeff m₀ = modeCoeff n N k₀ v j := by
      change (Polynomial.lcoeff ℂ m₀) P = _; dsimp only [P]
      rw [map_sum, Finset.sum_eq_single m₀
        (fun m _ hne ↦ by simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Ne.symm hne])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by dsimp [m₀]; omega)) hnot)]
      simp [Polynomial.lcoeff_apply, show (m₀ : ℤ) - (N : ℤ) = k₀ by dsimp [m₀]; omega]
    rw [hP0, Polynomial.coeff_zero] at hcoeff; exact hj hcoeff.symm
  have hpow : ∀ (t : ℝ) (m : ℕ), fourierExp 1 t ^ m = fourierExp (m : ℤ) t := fun t m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, fourierExp_mul_fourierExp]; push_cast; rfl
  have hinj : Set.InjOn (fourierExp 1) (Ioc (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    simp only [fourierExp_def, Int.cast_one, mul_one] at heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hre : t₁ = t₂ + (m : ℝ) := by
      simpa using congrArg Complex.re (mul_left_cancel₀
        (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0)
        (by linear_combination hm : ((2 : ℂ) * Real.pi * Complex.I) * (t₁ : ℂ) =
          ((2 : ℂ) * Real.pi * Complex.I) * ((t₂ : ℂ) + (m : ℂ))))
    have : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [ht₁.1, ht₂.2])
    have : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [ht₁.2, ht₂.1])
    simp [hre, show m = 0 by omega]
  have hfin : ({t ∈ Ioc (0 : ℝ) 1 | galerkinLoop 0 v t = 0}).Finite := by
    refine Set.Finite.of_finite_image ((Finset.finite_toSet P.roots.toFinset).subset ?_)
      (hinj.mono fun _ ht ↦ ht.1)
    rintro _ ⟨t, ⟨_, hvt⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have heval : Polynomial.eval (fourierExp 1 t) P =
        fourierExp (N : ℤ) t * galerkinLoop 0 v t j := by
      change (Polynomial.evalRingHom (fourierExp 1 t)) P = _
      dsimp only [P]; rw [map_sum, galerkinLoop_def, zero_add, WithLp.ofLp_sum,
        Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ) - (N : ℤ))
        (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨(k + (N : ℤ)).toNat, Finset.mem_range.mpr
          (by rw [Finset.mem_Icc] at hk; omega), by rw [Finset.mem_Icc] at hk; omega⟩)
        fun m _ ↦ by
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, hpow, PiLp.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_comm (fourierExp (N : ℤ) t), fourierExp_mul_fourierExp,
            show ((m : ℤ) - (N : ℤ)) + (N : ℤ) = (m : ℤ) by omega, mul_comm]
    rw [heval, hvt, PiLp.zero_apply, mul_zero]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc,
    show {t : ℝ | ¬galerkinLoop 0 v t ≠ 0} ∩ Ioc (0 : ℝ) 1 =
      {t ∈ Ioc (0 : ℝ) 1 | galerkinLoop 0 v t = 0} by ext t; simp [and_comm] ]
  exact hfin.countable.measure_zero volume

private lemma galerkinAction_euler_identity {n N : ℕ} {Hbar : CSpace n → ℝ}
    (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar) (u : GalerkinV n N) :
    2 * galerkinAction Hbar 0 u - ⟪galerkinGrad Hbar 0 u, u⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (realInnerC (gradC Hbar (galerkinLoop 0 u t)) (galerkinLoop 0 u t) -
        2 * Hbar (galerkinLoop 0 u t)) := by
  have hgc : Continuous (fun t ↦ gradC Hbar (galerkinLoop 0 u t)) :=
    (contDiff_gradC (k := (1 : ℕ∞)) hHbar).continuous.comp (continuous_galerkinLoop 0 u)
  have hinner_grad : ⟪galerkinGrad Hbar 0 u, u⟫_ℝ =
      (∑ k ∈ IccZ N, 2 * Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) -
        ∫ t in (0 : ℝ)..1, realInnerC (gradC Hbar (galerkinLoop 0 u t)) (galerkinLoop 0 u t) := by
    rw [inner_galerkinV, Finset.sum_congr rfl fun k hk ↦ (by
      rw [modeCoeff_galerkinGrad Hbar 0 u hk, realInnerC_real_smul_left,
        mul_inv_cancel_left₀ (galerkinWeight_pos k).ne', realInnerC_sub_left,
        realInnerC_real_smul_left, realInnerC_self, ← int_inner_right (cont_fe (-k) hgc)]
      congr 1; exact integral_congr fun t _ ↦ by rw [realInnerC_smul_unit, star_fourierExp] :
      galerkinWeight k * realInnerC (modeCoeff n N k (galerkinGrad Hbar 0 u)) (modeCoeff n N k u) =
        2 * Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 -
          ∫ t in (0 : ℝ)..1, realInnerC (gradC Hbar (galerkinLoop 0 u t))
            (fourierExp k t • modeCoeff n N k u)),
      Finset.sum_sub_distrib,
      ← int_sum (IccZ N) fun k _ ↦ cont_inner hgc (cont_fe k continuous_const)]
    exact congrArg _ (integral_congr fun t _ ↦ by
      rw [← realInnerC_sum_right, galerkinLoop_def, zero_add])
  have hsub := int_sub
    (f := fun t ↦ realInnerC (gradC Hbar (galerkinLoop 0 u t)) (galerkinLoop 0 u t))
    (g := fun t ↦ 2 * Hbar (galerkinLoop 0 u t)) (cont_inner hgc (continuous_galerkinLoop 0 u))
    (continuous_const.mul (hHbar.continuous.comp (continuous_galerkinLoop 0 u)))
  rw [intervalIntegral.integral_const_mul] at hsub
  rw [galerkinAction_def, hinner_grad, hsub, mul_sub, Finset.mul_sum,
    Finset.sum_congr rfl fun (k : ℤ) _ ↦ (by ring :
      2 * (Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) =
        2 * Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2)]
  linarith

private lemma contDiff_one_galerkinGrad {n N : ℕ} {Hbar : CSpace n → ℝ}
    (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar) : ContDiff ℝ 1 (galerkinGrad (N := N) Hbar 0) := by
  have heq : galerkinGrad (N := N) Hbar 0 = fun u ↦ ∑ k ∈ IccZ N, modeInsert n N k
      ((galerkinWeight k)⁻¹ • ((2 * Real.pi * (k : ℝ)) • modeCoeff n N k u -
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop 0 u t))) := by
    ext u; rw [← fromCoeffs_eq_sum_modeInsert]
    exact galerkinV_ext_modeCoeff fun k hk ↦ by
      rw [modeCoeff_galerkinGrad Hbar 0 u hk, modeCoeff_fromCoeffs hk]
  rw [heq]
  exact ContDiff.sum fun k _ ↦ (modeInsert n N k).contDiff.comp <|
    ContDiff.const_smul (galerkinWeight k)⁻¹ <|
      (ContDiff.const_smul (2 * Real.pi * (k : ℝ)) (modeCoeff n N k).contDiff).sub <|
        ((((contDiff_fourierExp (-k)).of_le (by simp)).comp contDiff_snd).smul
          ((contDiff_gradC (k := (1 : ℕ∞)) hHbar).comp
            ((contDiff_galerkinLoop_uncurry 0).of_le (by simp)))).parametric_intervalIntegral

private lemma tendsto_integral_of_unif_comp {E₁ F₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {x : ℕ → ℝ → E₁} {xStar : ℝ → E₁} {g : E₁ → F₁}
    (hx_cont : ∀ j, Continuous (x j)) (hxStar_cont : Continuous xStar) (hg_cont : Continuous g)
    (hunif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ, ‖x j t - xStar t‖ < ε) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, g (x j t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, g (xStar t))) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hxStar_cont.continuousOn
  have huc := Metric.uniformContinuousOn_iff.mp <| (isCompact_closedBall (0 : E₁)
    (max R 0 + 1)).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  obtain ⟨J, hJ⟩ := hunif (min δ 1) (lt_min hδ_pos zero_lt_one)
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [dist_eq_norm, ← int_sub (f := fun t ↦ g (x j t)) (g := fun t ↦ g (xStar t))
    (hg_cont.comp (hx_cont j)) (hg_cont.comp hxStar_cont)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hR' := hR t ⟨ht.1.le, ht.2⟩; have hdiff := hJ j hj t
    have htri := norm_add_le (x j t - xStar t) (xStar t); rw [sub_add_cancel] at htri
    simpa [dist_eq_norm] using (hδ (x j t)
      (by rw [mem_closedBall, dist_zero_right]; linarith [hdiff.trans_le (min_le_right _ _),
        le_max_left R 0])
      (xStar t) (by rw [mem_closedBall, dist_zero_right]; linarith [le_max_left R 0])
      (by rw [dist_eq_norm]; exact hdiff.trans_le (min_le_left _ _))).le
  simp only [sub_zero, abs_one, mul_one] at hle; linarith

private lemma tendsto_fourier_comp_of_unif {n : ℕ}
    {x : ℕ → ℝ → CSpace n} {xStar : ℝ → CSpace n} {g : CSpace n → CSpace n}
    (hx_cont : ∀ j, Continuous (x j)) (hxStar_cont : Continuous xStar) (hg_cont : Continuous g)
    (hunif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ, ‖x j t - xStar t‖ < ε) (k : ℤ) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • g (x j t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, fourierExp (-k) t • g (xStar t))) :=
  tendsto_integral_of_unif_comp (E₁ := ℝ × CSpace n)
    (x := fun j t ↦ (t, x j t)) (xStar := fun t ↦ (t, xStar t))
    (g := fun p ↦ fourierExp (-k) p.1 • g p.2)
    (fun j ↦ continuous_id.prodMk (hx_cont j)) (continuous_id.prodMk hxStar_cont)
    (((continuous_fourierExp (-k)).comp continuous_fst).smul (hg_cont.comp continuous_snd))
    (fun ε hε ↦ let ⟨J, hJ⟩ := hunif ε hε
      ⟨J, fun j hj t ↦ by rw [Prod.norm_def]; simp [hJ j hj t]⟩)

private lemma h1_bound_of_galerkin_critPt {n N : ℕ} {Hbar : CSpace n → ℝ} {Cg : ℝ}
    (hHbar : ContDiff ℝ (2 : ℕ∞) Hbar) (hgrad_lin : ∀ w, ‖gradC Hbar w‖ ≤ Cg * (1 + ‖w‖))
    {u : GalerkinV n N} (hcrit : galerkinGrad Hbar 0 u = 0) :
    (∑ k ∈ IccZ N, (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖modeCoeff n N k u‖ ^ 2 ≤
        2 * Cg ^ 2 * (1 + ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2)) ∧
      (∑ k ∈ IccZ N, (1 + |(k : ℝ)|) ^ 2 * ‖modeCoeff n N k u‖ ^ 2 ≤
        2 * ‖u‖ ^ 2 + (4 * Cg ^ 2 / (2 * Real.pi) ^ 2) * (1 + ‖u‖ ^ 2)) := by
  have hgc : Continuous (fun t ↦ gradC Hbar (galerkinLoop 0 u t)) :=
    (contDiff_gradC (k := (1 : ℕ∞)) hHbar).continuous.comp (continuous_galerkinLoop 0 u)
  have hL2_u : ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_galerkinV]; exact Finset.sum_le_sum fun k _ ↦ by
      nlinarith [one_le_galerkinWeight k, sq_nonneg ‖modeCoeff n N k u‖]
  have hgrad_L2 : ∫ t in (0 : ℝ)..1, ‖gradC Hbar (galerkinLoop 0 u t)‖ ^ 2 ≤
      2 * Cg ^ 2 * (1 + ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2) := by
    have h1 := int_mono (f := fun t ↦ ‖gradC Hbar (galerkinLoop 0 u t)‖ ^ 2)
      (g := fun t ↦ 2 * Cg ^ 2 * (1 + ‖galerkinLoop 0 u t‖ ^ 2)) (hgc.norm.pow 2)
      (continuous_const.mul (continuous_const.add ((continuous_galerkinLoop 0 u).norm.pow 2)))
      fun t _ ↦ by
        have hle := pow_le_pow_left₀ (norm_nonneg _) (hgrad_lin (galerkinLoop 0 u t)) 2
        rw [mul_pow] at hle; nlinarith [sq_nonneg (1 - ‖galerkinLoop 0 u t‖), sq_nonneg Cg]
    rw [intervalIntegral.integral_const_mul,
      int_add (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ ‖galerkinLoop 0 u t‖ ^ 2)
        continuous_const ((continuous_galerkinLoop 0 u).norm.pow 2),
      intervalIntegral.integral_const, integral_norm_sq_galerkinLoop_zero] at h1
    simpa only [sub_zero, one_smul] using h1
  have hfreq : ∑ k ∈ IccZ N, (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖modeCoeff n N k u‖ ^ 2 ≤
      2 * Cg ^ 2 * (1 + ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2) := by
    have heq : ∀ k ∈ IccZ N, (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖modeCoeff n N k u‖ ^ 2 =
        ‖∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC Hbar (galerkinLoop 0 u t)‖ ^ 2 :=
      fun k hk ↦ by
        rw [← modeCoeff_eq_integral_of_crit hcrit hk, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (show 0 < 2 * Real.pi by positivity)]; ring
    exact (Finset.sum_congr rfl heq ▸ bessel_ineq_finset (IccZ N) hgc).trans hgrad_L2
  refine ⟨hfreq, ?_⟩
  have h1 : ∑ k ∈ IccZ N, (1 + |(k : ℝ)|) ^ 2 * ‖modeCoeff n N k u‖ ^ 2 ≤
      2 * (∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2) + (2 / (2 * Real.pi) ^ 2) *
        ∑ k ∈ IccZ N, (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖modeCoeff n N k u‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      have hc : (2 / (2 * Real.pi) ^ 2) * (2 * Real.pi * |(k : ℝ)|) ^ 2 =
          2 * |(k : ℝ)| ^ 2 := by field_simp [Real.pi_ne_zero]
      nlinarith [sq_nonneg (1 - |(k : ℝ)|), sq_nonneg ‖modeCoeff n N k u‖]
  have h2 := mul_le_mul_of_nonneg_left (hfreq.trans (mul_le_mul_of_nonneg_left
    (show 1 + ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2 ≤ 1 + ‖u‖ ^ 2 by linarith) (by positivity)))
    (by positivity : 0 ≤ 2 / (2 * Real.pi) ^ 2)
  linarith [show 2 / (2 * Real.pi) ^ 2 * (2 * Cg ^ 2 * (1 + ‖u‖ ^ 2)) =
    4 * Cg ^ 2 / (2 * Real.pi) ^ 2 * (1 + ‖u‖ ^ 2) by ring]

end FourierHelpers

/-! ### 2. Gauge-adapted modified Hamiltonian and Cerami identity -/

section ModifiedHamiltonian

private structure ConvexModHam {n : ℕ} (G : SmoothConvexGauge n) (F' : Phase n → ℝ) (m : ℝ) where
  (α ε b C₄ Cg K_err M_ψ c_H c_H_up r_supp : ℝ)
  (β : ℝ → ℝ) (Hbar : CSpace n → ℝ)
  (hα_gt : (ehzCapacity G.K).toReal < α) (hα_pos : 0 < α) (hε_pos : 0 < ε) (hb_lt_m : b < m)
  (hC₄_pos : 0 < C₄) (hc_H_pos : 0 < c_H) (hc_H_up_pos : 0 < c_H_up) (hr_supp_lt : r_supp < 1)
  hHbar_def : ∀ w, Hbar w = β (2 * complexGaugeH G w) + (m - F' ((phaseComplexEquiv n).symm w))
  (hHbar_cd : ContDiff ℝ ∞ Hbar) (hHbar_nn : ∀ w, 0 ≤ Hbar w)
  (hHbar_lb : ∀ w, 2 * α * complexGaugeH G w - b ≤ Hbar w) (hHbar_q4 : ∀ w, Hbar w ≤ C₄ * ‖w‖ ^ 4)
  hgrad_eq : ∀ w, gradC Hbar w = (2 * deriv β (2 * complexGaugeH G w)) • complexGradH G w -
    gradC (fun z ↦ F' ((phaseComplexEquiv n).symm z)) w
  (hgrad_lin : ∀ w, ‖gradC Hbar w‖ ≤ Cg * (1 + ‖w‖))
  (hgrad_err : ∀ w, ‖gradC Hbar w - (2 * α) • complexGradH G w‖ ≤ K_err)
  (hH_coercive : ∀ w, c_H * ‖w‖ ^ 2 ≤ complexGaugeH G w)
  (hH_upper : ∀ w, complexGaugeH G w ≤ c_H_up * ‖w‖ ^ 2)
  hpsi_bd : ∀ w, |realInnerC (gradC Hbar w) w - 2 * Hbar w| ≤ M_ψ
  hpsi_far : ∀ w, 1 + ε ≤ 2 * complexGaugeH G w →
    realInnerC (gradC Hbar w) w - 2 * Hbar w = 2 * (b - m)
  (hβ_le1 : ∀ s ≤ 1, β s = 0 ∧ deriv β s = 0) (hβ_leg : ∀ s, 0 ≤ s → deriv β s * s - β s ≤ b)
  hF'_out : ∀ w, r_supp < 2 * complexGaugeH G w →
    F' ((phaseComplexEquiv n).symm w) = 0 ∧
      gradC (fun z ↦ F' ((phaseComplexEquiv n).symm z)) w = 0

private lemma ConvexModHam.far_of_norm_ge {n : ℕ} {G : SmoothConvexGauge n} {F' : Phase n → ℝ}
    {m : ℝ} (d : ConvexModHam G F' m) {w : CSpace n}
    (hw : Real.sqrt ((1 + d.ε) / (2 * d.c_H)) ≤ ‖w‖) : 1 + d.ε ≤ 2 * complexGaugeH G w := by
  have h2cH : 0 < 2 * d.c_H := mul_pos two_pos d.hc_H_pos
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
  rw [Real.sq_sqrt (div_nonneg (by linarith [d.hε_pos]) h2cH.le), div_le_iff₀ h2cH] at hsq
  linarith [d.hH_coercive w]

private lemma exists_convex_mod_ham {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    {U' : Set (Phase n)} {F' : Phase n → ℝ} {m δ₀ : ℝ}
    (hU'_open : IsOpen U') (hU'_sub : U' ⊆ G.K) (hF'_cd : ContDiff ℝ ∞ F')
    (hF'_comp : HasCompactSupport F') (hF'_supp : tsupport F' ⊆ U')
    (hF'_bds : ∀ z, 0 ≤ F' z ∧ F' z ≤ m) (hδ₀ : 0 < δ₀) (hF'_peak : ∀ z, ‖z‖ < δ₀ → F' z = m)
    (hcK_lt_m : (ehzCapacity G.K).toReal < m) : Nonempty (ConvexModHam G F' m) := by
  let eC := phaseComplexEquiv n; set cK : ℝ := (ehzCapacity G.K).toReal
  have hcK_pos : 0 < cK := ENNReal.toReal_pos
    (ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G).1.ne'
    (ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G).2
  let α : ℝ := (cK + m) / 2; have hcK_lt_α : cK < α := by dsimp [α]; linarith
  have hα_pos : 0 < α := hcK_pos.trans hcK_lt_α
  let ε : ℝ := (m - α) / α; have hε_pos : 0 < ε := div_pos (by dsimp [α]; linarith) hα_pos
  let b : ℝ := α * (1 + ε / 2)
  have hb_lt_m : b < m := by
    have : b = (α + m) / 2 := by dsimp [b, ε]; field_simp [hα_pos.ne']; ring
    dsimp [α] at *; linarith
  obtain ⟨β, hβ_cd, hβ_le1, hdβ_le1, hdβ_ge, hβ_ge, _, _, hβ_nn, hβ_lb, hβ_ub, hβ_leg⟩ :=
    exists_smooth_convex_hinge (a := 1) (b := 1 + ε) (slope := α) (base := 0) (by linarith) hα_pos
  have hmid : (1 + (1 + ε)) / 2 = 1 + ε / 2 := by ring
  let HF : CSpace n → ℝ := fun w ↦ F' (eC.symm w)
  have hHF_cd : ContDiff ℝ ∞ HF := hF'_cd.comp eC.symm.contDiff
  let Hbar : CSpace n → ℝ := fun w ↦ β (2 * complexGaugeH G w) + (m - HF w)
  have hHbar_cd : ContDiff ℝ ∞ Hbar := by
    refine (contDiff_iff_contDiffAt.mpr fun w ↦ ?_).add (contDiff_const.sub hHF_cd)
    by_cases hw : w = 0
    · subst hw; refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_const.mul (continuous_complexGaugeH G)).continuousAt.eventually
        (Iio_mem_nhds (by rw [complexGaugeH_apply, map_zero, G.H_apply, G.j_zero]; norm_num :
          2 * complexGaugeH G 0 < 1))] with z hz using hβ_le1 _ hz.le
    · exact hβ_cd.contDiffAt.comp w ((funext fun z ↦ by rw [complexGaugeH_apply] :
        (fun z ↦ 2 * complexGaugeH G z) = fun z ↦ 2 * G.H (eC.symm z)) ▸ contDiffAt_const.mul
          ((G.contDiffAt_H fun h ↦ hw (by simpa using congrArg eC h)).comp w
            eC.symm.contDiff.contDiffAt))
  have hgrad_eq : ∀ w, gradC Hbar w =
      (2 * deriv β (2 * complexGaugeH G w)) • complexGradH G w - gradC HF w := fun w ↦ by
    have h2 := ((hβ_cd.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt w
      ((hasFDerivAt_complexGaugeH G w).const_mul 2)
    have h3 : HasFDerivAt (fun z ↦ m - HF z) (-(realInnerCLM (gradC HF w))) w :=
      ((hasFDerivAt_const m w).sub
        (hasFDerivAt_gradC (hHF_cd.differentiable (by simp) w))).congr_fderiv (by ext v; simp)
    refine gradC_eq_of_hasFDerivAt ((h2.add h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
    simp [realInnerC_sub_left, realInnerC_real_smul_left]; ring
  have ⟨r_supp, hr_supp_lt, hr_supp_bd⟩ :
      ∃ r_supp < 1, ∀ z ∈ tsupport F', (G.j z) ^ 2 ≤ r_supp := by
    by_cases hne : (tsupport F').Nonempty
    · obtain ⟨zMax, hzMax_mem, hzMax⟩ :=
        hF'_comp.exists_isMaxOn hne (G.continuous_j.pow 2).continuousOn
      have hlt : G.j zMax < 1 := by
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU'_open zMax (hF'_supp hzMax_mem)
        by_cases hz0 : zMax = 0
        · simp [hz0]
        · let η : ℝ := δ / (2 * ‖zMax‖)
          have hη_pos : 0 < η := div_pos hδ_pos (mul_pos two_pos (norm_pos_iff.mpr hz0))
          have hle1 := (G.mem_K_iff _).mp <| hU'_sub <| hball <| by
            rw [mem_ball, dist_eq_norm, show (1 + η) • zMax - zMax = η • zMax by module, norm_smul,
              Real.norm_of_nonneg hη_pos.le]; dsimp [η]
            field_simp [(norm_pos_iff.mpr hz0).ne']; linarith
          rw [G.j_smul zMax (by linarith)] at hle1; nlinarith [G.j_nonneg zMax]
      exact ⟨(G.j zMax) ^ 2, by nlinarith [G.j_nonneg zMax], fun z hz ↦ hzMax hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, zero_lt_one, fun z hz ↦ by simp [hne] at hz⟩
  have hF'_out : ∀ w, r_supp < 2 * complexGaugeH G w → HF w = 0 ∧ gradC HF w = 0 := fun w hw ↦ by
    have hnotSupp : eC.symm w ∉ tsupport F' := fun h ↦ by
      rw [complexGaugeH_apply, G.H_apply] at hw; linarith [hr_supp_bd _ h]
    have hev : HF =ᶠ[𝓝 w] 0 := by
      filter_upwards [((isClosed_tsupport F').isOpen_compl.preimage eC.symm.continuous).mem_nhds
        hnotSupp] with z hz using show F' (eC.symm z) = 0 from image_eq_zero_of_notMem_tsupport hz
    exact ⟨show F' (eC.symm w) = 0 from image_eq_zero_of_notMem_tsupport hnotSupp,
      gradC_eq_of_hasFDerivAt
        (((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev).congr_fderiv (by ext v; simp))⟩
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hnorm_bds⟩ := G.exists_norm_bounds
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
  let c_H : ℝ := c₁ ^ 2 / 4; let c_H_up : ℝ := c₂ ^ 2 / 2
  have hc_H_pos : 0 < c_H := by dsimp [c_H]; positivity
  have hH_coercive : ∀ w, c_H * ‖w‖ ^ 2 ≤ complexGaugeH G w := fun w ↦ by
    rw [complexGaugeH_apply, G.H_apply]; dsimp [c_H]
    have := pow_le_pow_left₀ (by positivity) (hnorm_bds (eC.symm w)).1 2
    nlinarith [mul_pow c₁ ‖eC.symm w‖ 2, (norm_symm_bounds w).2]
  have hH_upper : ∀ w, complexGaugeH G w ≤ c_H_up * ‖w‖ ^ 2 := fun w ↦ by
    rw [complexGaugeH_apply, G.H_apply]; dsimp [c_H_up]
    have := pow_le_pow_left₀ (G.j_nonneg _) ((hnorm_bds (eC.symm w)).2.trans
      (mul_le_mul_of_nonneg_left (norm_symm_bounds w).1 hc₂_pos.le)) 2
    nlinarith [mul_pow c₂ ‖w‖ 2]
  let δ₁ : ℝ := min δ₀ (c₂ + 1)⁻¹; have hδ₁_pos : 0 < δ₁ := lt_min hδ₀ (inv_pos.mpr (by linarith))
  let C₄ : ℝ := (α * c₂ ^ 2) / δ₁ ^ 2 + max m 0 / δ₁ ^ 4 + 1
  have hHbar_q4 : ∀ w, Hbar w ≤ C₄ * ‖w‖ ^ 4 := fun w ↦ by
    by_cases hw : ‖w‖ < δ₁
    · have h1 : ‖eC.symm w‖ < δ₀ := (norm_symm_bounds w).1.trans_lt (hw.trans_le (min_le_left _ _))
      have hle1 : c₂ * ‖w‖ ≤ 1 := (mul_le_mul_of_nonneg_left (hw.trans_le (min_le_right _ _)).le
        hc₂_pos.le).trans (by rw [mul_inv_le_iff₀ (by linarith)]; linarith)
      have h2 : 2 * complexGaugeH G w ≤ 1 := by
        have := hH_upper w; dsimp [c_H_up] at this
        nlinarith [mul_nonneg hc₂_pos.le (norm_nonneg w), mul_pow c₂ ‖w‖ 2]
      rw [show Hbar w = 0 by dsimp [Hbar, HF]; rw [hβ_le1 _ h2, hF'_peak _ h1]; ring]; positivity
    · push Not at hw
      have h1 : Hbar w ≤ α * c₂ ^ 2 * ‖w‖ ^ 2 + max m 0 := by
        have hβ1 := hβ_ub (2 * complexGaugeH G w) zero_le_one
          (by rw [complexGaugeH_apply, G.H_apply]; positivity)
        have h2 := hH_upper w; dsimp [c_H_up] at h2
        dsimp [Hbar]; nlinarith [(hF'_bds (eC.symm w)).1, le_max_left m 0]
      have ha : α * c₂ ^ 2 * ‖w‖ ^ 2 ≤ (α * c₂ ^ 2) / δ₁ ^ 2 * ‖w‖ ^ 4 := by
        rw [← mul_div_right_comm (α * c₂ ^ 2) (‖w‖ ^ 4) (δ₁ ^ 2),
          le_div_iff₀ (sq_pos_of_pos hδ₁_pos)]
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₁_pos.le hw 2)
          (show (0 : ℝ) ≤ α * c₂ ^ 2 * ‖w‖ ^ 2 by positivity)
        linarith
      have hb : max m 0 ≤ max m 0 / δ₁ ^ 4 * ‖w‖ ^ 4 := by
        rw [← mul_div_right_comm (max m 0) (‖w‖ ^ 4) (δ₁ ^ 4), le_div_iff₀ (pow_pos hδ₁_pos 4)]
        nlinarith [pow_le_pow_left₀ hδ₁_pos.le hw 4, le_max_right m 0]
      dsimp [C₄]; nlinarith [pow_nonneg (norm_nonneg w) 4]
  obtain ⟨MH, _, hMH⟩ := exists_linear_bound_complexGradH G
  let R_far : ℝ := Real.sqrt ((1 + ε) / (2 * c_H)) + 1
  have hfar_ball : ∀ w, R_far < ‖w‖ → 1 + ε ≤ 2 * complexGaugeH G w := fun w hw ↦ by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show Real.sqrt ((1 + ε) / (2 * c_H)) ≤ ‖w‖ by dsimp [R_far] at hw; linarith) 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)] at hsq; linarith [hH_coercive w]
  have hcomp_far : IsCompact (closedBall (0 : CSpace n) R_far) := isCompact_closedBall 0 R_far
  have hgradC_cont : Continuous (gradC Hbar) :=
    (contDiff_gradC (k := (1 : ℕ∞)) (hHbar_cd.of_le (by simp))).continuous
  obtain ⟨K₀, hK₀⟩ := hcomp_far.exists_bound_of_continuousOn
    (hgradC_cont.sub ((continuous_const (y := 2 * α)).fun_smul
      (continuous_complexGradH G))).continuousOn
  let K_err : ℝ := max K₀ 0
  have hgrad_err : ∀ w, ‖gradC Hbar w - (2 * α) • complexGradH G w‖ ≤ K_err := fun w ↦ by
    by_cases hw : ‖w‖ ≤ R_far
    · exact (hK₀ w (mem_closedBall_zero_iff.mpr hw)).trans (le_max_left _ _)
    · rw [hgrad_eq w, hdβ_ge _ (hfar_ball w (lt_of_not_ge hw)),
        (hF'_out w (by linarith [hfar_ball w (lt_of_not_ge hw)])).2, sub_zero, sub_self, norm_zero]
      exact le_max_right _ _
  have hpsi_far : ∀ w, 1 + ε ≤ 2 * complexGaugeH G w →
      realInnerC (gradC Hbar w) w - 2 * Hbar w = 2 * (b - m) := fun w hge ↦ by
    rw [hgrad_eq w, hdβ_ge _ hge, (hF'_out w (by linarith)).2, sub_zero,
      realInnerC_real_smul_left, realInnerC_complexGradH_self]
    dsimp [Hbar]; rw [hβ_ge _ hge, (hF'_out w (by linarith)).1, hmid]; dsimp [b]; ring
  obtain ⟨M₀, hM₀⟩ := hcomp_far.exists_bound_of_continuousOn
    ((cont_inner hgradC_cont continuous_id).sub
      (continuous_const.mul hHbar_cd.continuous)).continuousOn
  exact ⟨{
    α, ε, b, C₄, Cg := 2 * α * MH + K_err, K_err, M_ψ := max (max M₀ 0) |2 * (b - m)|,
    c_H, c_H_up, r_supp, β, Hbar, hα_gt := hcK_lt_α, hα_pos, hε_pos, hb_lt_m,
    hC₄_pos := by dsimp [C₄]; positivity, hc_H_pos, hc_H_up_pos := by dsimp [c_H_up]; positivity,
    hr_supp_lt, hHbar_def := fun _ ↦ rfl, hHbar_cd, hHbar_q4, hgrad_eq,
    hHbar_nn := fun w ↦ by
      dsimp [Hbar]; linarith [hβ_nn (2 * complexGaugeH G w), (hF'_bds (eC.symm w)).2],
    hHbar_lb := fun w ↦ by
      have h1 := hβ_lb (2 * complexGaugeH G w); rw [hmid, zero_add] at h1
      dsimp [Hbar, b]; linarith [(hF'_bds (eC.symm w)).2],
    hgrad_lin := fun w ↦ by
      have htri := norm_add_le
        (gradC Hbar w - (2 * α) • complexGradH G w) ((2 * α) • complexGradH G w)
      rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by positivity)] at htri
      nlinarith [hgrad_err w, hMH w, le_max_right K₀ 0, norm_nonneg w],
    hgrad_err, hH_coercive, hH_upper, hpsi_far, hF'_out,
    hpsi_bd := fun w ↦ by
      by_cases hw : ‖w‖ ≤ R_far
      · exact (Real.norm_eq_abs _ ▸ hM₀ w (mem_closedBall_zero_iff.mpr hw)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · rw [hpsi_far w (hfar_ball w (lt_of_not_ge hw))]; exact le_max_right _ _,
    hβ_le1 := fun s hs ↦ ⟨hβ_le1 s hs, hdβ_le1 s hs⟩,
    hβ_leg := fun s hs ↦ by
      have h := hβ_leg s hs (by linarith); rw [hmid, sub_zero] at h; exact h }⟩

end ModifiedHamiltonian

/-! ### 3. Finite-dimensional Galerkin linking and Cerami condition -/

section GalerkinLinking

private lemma galerkinAction_ge_on_gamma {n N : ℕ} {G : SmoothConvexGauge n} {F' : Phase n → ℝ}
    {m : ℝ} (d : ConvexModHam G F' m) :
    let ρ : ℝ := min 1 (Real.pi / Real.sqrt (2 * d.C₄))
    ∀ u ∈ linkingGamma (Y := GalerkinY n N) (Z := GalerkinZ n N) ρ,
      ρ ^ 2 / 4 ≤ galerkinAction d.Hbar 0 u := by
  intro ρ u hu; rw [mem_linkingGamma_iff] at hu; rcases hu with ⟨hfst, hsnd⟩
  have h2C₄ : 0 < 2 * d.C₄ := mul_pos two_pos d.hC₄_pos
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos Real.pi_pos (Real.sqrt_pos.mpr h2C₄))
  have hquad : ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 = ρ ^ 2 / 2 := by
    rw [icc_union_neg_pos, Finset.sum_union (disjoint_icc_neg_pos N),
      Finset.sum_eq_zero fun k hk ↦ by
        rw [modeCoeff_eq_zero_of_fst_zero hfst (Finset.mem_Icc.mp hk).2]; simp, zero_add]
    have hpos : ∑ k ∈ Finset.Icc 1 (N : ℤ), Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 =
        (1 / 2) * ∑ k ∈ Finset.Icc 1 (N : ℤ), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [galerkinWeight_of_ne_zero (by omega),
        abs_of_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast (show (0 : ℤ) ≤ k by omega))]; ring
    rw [hpos, ← norm_sq_galerkinZ, hsnd]; ring
  have hloop_eq : ∀ t : ℝ, galerkinLoop 0 u t =
      ∑ j : Fin N, fourierExp ((j.1 : ℤ) + 1) t • modeCoeff n N ((j.1 : ℤ) + 1) u := fun t ↦ by
    rw [galerkinLoop_def, zero_add]; change ∑ k ∈ IccZ N, fourierExp k t • modeCoeff n N k u = _
    rw [icc_union_neg_pos, Finset.sum_union (disjoint_icc_neg_pos N),
      Finset.sum_eq_zero fun k hk ↦ by
        rw [modeCoeff_eq_zero_of_fst_zero hfst (Finset.mem_Icc.mp hk).2]; simp, zero_add]
    exact (Finset.sum_bij (fun (j : Fin N) _ ↦ (j.1 : ℤ) + 1)
      (fun j _ ↦ by rw [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
      (fun k hk ↦ ⟨⟨(k - 1).toNat, by rw [Finset.mem_Icc] at hk; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_Icc] at hk; simp; omega⟩) fun _ _ ↦ rfl).symm
  have h1 : ∫ t in (0 : ℝ)..1, d.Hbar (galerkinLoop 0 u t) ≤ d.C₄ * ∫ t in (0 : ℝ)..1,
      ‖∑ j : Fin N, fourierExp ((j.1 : ℤ) + 1) t • modeCoeff n N ((j.1 : ℤ) + 1) u‖ ^ 4 := by
    have hle := int_mono (f := fun t ↦ d.Hbar (galerkinLoop 0 u t))
      (g := fun t ↦ d.C₄ * ‖galerkinLoop 0 u t‖ ^ 4)
      (d.hHbar_cd.continuous.comp (continuous_galerkinLoop 0 u))
      (continuous_const.mul ((continuous_norm.comp (continuous_galerkinLoop 0 u)).pow 4))
      fun t _ ↦ d.hHbar_q4 _
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans_eq (congrArg (d.C₄ * ·) (integral_congr fun t _ ↦ by rw [hloop_eq t]))
  have h3 : ∑ j : Fin N, ((j.1 : ℝ) + 1) * ‖modeCoeff n N ((j.1 : ℤ) + 1) u‖ ^ 2 =
      ρ ^ 2 / (2 * Real.pi) := by
    have hz := norm_sq_galerkinZ_fin u; rw [hsnd] at hz
    rw [Finset.sum_congr rfl (g := fun j : Fin N ↦ (2 * Real.pi) *
      (((j.1 : ℝ) + 1) * ‖modeCoeff n N ((j.1 : ℤ) + 1) u‖ ^ 2)) (fun _ _ ↦ by ring),
      ← Finset.mul_sum] at hz
    rw [eq_div_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)]; linarith
  have hl4 := hHalf_l4_bound (fun j : Fin N ↦ modeCoeff n N ((j.1 : ℤ) + 1) u); rw [h3] at hl4
  have hρ_sq : 2 * d.C₄ * ρ ^ 2 ≤ Real.pi ^ 2 := by
    have hsq := pow_le_pow_left₀ hρ_pos.le (min_le_right 1 (Real.pi / Real.sqrt (2 * d.C₄))) 2
    rw [div_pow, Real.sq_sqrt h2C₄.le, le_div_iff₀ h2C₄] at hsq; linarith
  have hbound : d.C₄ * (2 * (ρ ^ 2 / (2 * Real.pi)) ^ 2) ≤ ρ ^ 2 / 4 := by
    rw [show d.C₄ * (2 * (ρ ^ 2 / (2 * Real.pi)) ^ 2) =
      (2 * d.C₄ * ρ ^ 2) * ρ ^ 2 / (4 * Real.pi ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ρ]
  rw [galerkinAction_def]; linarith [mul_le_mul_of_nonneg_left hl4 d.hC₄_pos.le]

private lemma cerami_bounded_galerkin {n N : ℕ} {G : SmoothConvexGauge n} {F' : Phase n → ℝ}
    {m : ℝ} (d : ConvexModHam G F' m) {c : ℝ} (hc : 0 < c) (u : ℕ → GalerkinV n N)
    (hF_lim : Tendsto (galerkinAction d.Hbar 0 ∘ u) atTop (𝓝 c))
    (hcer_lim : Tendsto (fun j ↦ (1 + ‖u j‖) * ‖galerkinGrad d.Hbar 0 (u j)‖) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range u) := by
  by_contra hunb
  obtain ⟨φ, hφ_mono, hφ_norm⟩ := exists_strictMono_atTop_of_unbdd (a := fun j ↦ ‖u j‖) fun R ↦ by
    by_contra hle; push Not at hle
    exact hunb ((Metric.isBounded_iff_subset_closedBall (0 : GalerkinV n N)).mpr ⟨max R 0, by
      rintro _ ⟨j, rfl⟩; rw [mem_closedBall, dist_zero_right]
      exact (hle j).trans (le_max_left _ _)⟩)
  have hφ_pos : ∀ k, 0 < ‖u (φ k)‖ := fun k ↦ by linarith [hφ_norm k, Nat.cast_nonneg (α := ℝ) k]
  let vSeq : ℕ → GalerkinV n N := fun k ↦ (‖u (φ k)‖)⁻¹ • u (φ k)
  obtain ⟨v, hv_mem, ψ, hψ_mono, hv_tend⟩ :=
    (isCompact_sphere (0 : GalerkinV n N) 1).tendsto_subseq (x := vSeq) fun k ↦
      mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self (hφ_pos k))
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_mem
  let ρ : ℕ → ℕ := φ ∘ ψ; have hρ_mono : StrictMono ρ := hφ_mono.comp hψ_mono
  have hρ_atTop : Tendsto (fun j ↦ ‖u (ρ j)‖) atTop atTop :=
    (tendsto_atTop_mono (f := fun k : ℕ ↦ (k : ℝ)) (g := fun k : ℕ ↦ ‖u (φ k)‖)
      (fun k ↦ by linarith [hφ_norm k]) tendsto_natCast_atTop_atTop).comp hψ_mono.tendsto_atTop
  let psi : CSpace n → ℝ := fun w ↦ realInnerC (gradC d.Hbar w) w - 2 * d.Hbar w
  have hpsi_cont : Continuous psi :=
    (cont_inner (contDiff_gradC (k := (1 : ℕ∞)) (d.hHbar_cd.of_le (by simp))).continuous
      continuous_id).sub (continuous_const.mul d.hHbar_cd.continuous)
  have hdom_lim : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, psi (galerkinLoop 0 (u (ρ j)) t))
      atTop (𝓝 (2 * (d.b - m))) := by
    rw [show (fun j ↦ ∫ t in (0 : ℝ)..1, psi (galerkinLoop 0 (u (ρ j)) t)) =
      fun j ↦ ∫ t in Ioc (0 : ℝ) 1, psi (galerkinLoop 0 (u (ρ j)) t) from
        funext fun j ↦ intervalIntegral.integral_of_le zero_le_one,
      show (2 * (d.b - m) : ℝ) = ∫ _ in Ioc (0 : ℝ) 1, (2 * (d.b - m) : ℝ) by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ d.M_ψ)
      (fun j ↦ (hpsi_cont.comp (continuous_galerkinLoop 0 (u (ρ j)))).aestronglyMeasurable)
      (integrable_const d.M_ψ)
      (fun j ↦ Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact d.hpsi_bd _) ?_
    filter_upwards [ae_galerkinLoop_ne_zero hv_ne] with t ht
    have ht_eval : Tendsto (fun j ↦ galerkinLoop 0 (vSeq (ψ j)) t) atTop
        (𝓝 (galerkinLoop 0 v t)) :=
      ((by simpa [galerkinLoop_eq_add_evalCLM] using
        (galerkinEvalCLM n N t).continuous : Continuous fun w ↦ galerkinLoop 0 w t).tendsto v).comp
          hv_tend
    have hnorm_tend : Tendsto (fun j ↦ ‖galerkinLoop 0 (u (ρ j)) t‖) atTop atTop :=
      (hρ_atTop.atTop_mul_pos (norm_pos_iff.mpr ht) ht_eval.norm).congr fun j ↦ by
        rw [show galerkinLoop 0 (u (ρ j)) t = ‖u (ρ j)‖ • galerkinLoop 0 (vSeq (ψ j)) t by
          rw [← galerkinLoop_zero_smul]; dsimp [vSeq, ρ]
          rw [smul_smul, mul_inv_cancel₀ (hφ_pos (ψ j)).ne', one_smul],
          norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact tendsto_const_nhds.congr' <| (hnorm_tend.eventually
      (eventually_ge_atTop (Real.sqrt ((1 + d.ε) / (2 * d.c_H))))).mono fun j hj ↦
        (d.hpsi_far _ (d.far_of_norm_ge hj)).symm
  have hinner_lim : Tendsto (fun j ↦ ⟪galerkinGrad d.Hbar 0 (u (ρ j)), u (ρ j)⟫_ℝ)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun j ↦ by
      rw [Real.norm_eq_abs]; change |⟪galerkinGrad d.Hbar 0 (u (ρ j)), u (ρ j)⟫_ℝ| ≤
        (1 + ‖u (ρ j)‖) * ‖galerkinGrad d.Hbar 0 (u (ρ j))‖
      exact (abs_real_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg (galerkinGrad d.Hbar 0 (u (ρ j))), norm_nonneg (u (ρ j))]))
      (hcer_lim.comp hρ_mono.tendsto_atTop)
  have heuler_lim : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, psi (galerkinLoop 0 (u (ρ j)) t))
      atTop (𝓝 (2 * c)) := by
    rw [show (fun j ↦ ∫ t in (0 : ℝ)..1, psi (galerkinLoop 0 (u (ρ j)) t)) = fun j ↦
      2 * galerkinAction d.Hbar 0 (u (ρ j)) - ⟪galerkinGrad d.Hbar 0 (u (ρ j)), u (ρ j)⟫_ℝ from
        funext fun j ↦ (galerkinAction_euler_identity (d.hHbar_cd.of_le (by simp)) (u (ρ j))).symm]
    simpa only [sub_zero, Function.comp_apply] using
      ((hF_lim.comp hρ_mono.tendsto_atTop).const_mul 2).sub hinner_lim
  linarith [tendsto_nhds_unique hdom_lim heuler_lim, d.hb_lt_m]

private lemma galerkin_sigma_estimate {n N₀ N : ℕ} {G : SmoothConvexGauge n} {F' : Phase n → ℝ}
    {m α₁ α₂ θ κY κS : ℝ} (d : ConvexModHam G F' m) (c : ClarkeGalerkinSpace n N₀)
    (hN : N₀ ≤ N) (hquad_c : clarkeGalerkinQuad c = 1) (hα₁_pos : 0 < α₁) (hα₂_pos : 0 < α₂)
    (hα_split : 2 * d.α = 2 * α₁ + 2 * α₂) (hdual_c : clarkeGalerkinDual G c < α₁)
    (hθ_pos : 0 < θ) (hθ1 : θ ≤ 1 / 4)
    (hθ_Cneg : 2 * θ * (∑ k ∈ Finset.Icc (-(N₀ : ℤ)) (-1),
      galerkinWeight k * ‖clarkeExtCoeff c k‖ ^ 2) ≤
      α₂ * d.c_H * (∑ k ∈ Finset.Icc 1 (N₀ : ℤ), ‖clarkeExtCoeff c k‖ ^ 2))
    (hκY_le1 : κY ≤ θ) (hκY_le2 : κY ≤ 2 * α₂ * d.c_H)
    {zNpos : GalerkinZ n N} (hzNpos_eq : zNpos = WithLp.snd (fromCoeffs n N (clarkeExtCoeff c)))
    (hzNpos_pos : 0 < ‖zNpos‖) (hκS_eq : κS =
      (α₂ * d.c_H * (∑ k ∈ Finset.Icc 1 (N₀ : ℤ), ‖clarkeExtCoeff c k‖ ^ 2)) / ‖zNpos‖ ^ 2)
    {u : GalerkinV n N} {s : ℝ} (hs : 0 ≤ s) (hsnd : WithLp.snd u = s • ((‖zNpos‖)⁻¹ • zNpos)) :
    galerkinAction d.Hbar 0 u ≤ d.b - κY * ‖WithLp.fst u‖ ^ 2 - κS * s ^ 2 := by
  let cK : ℤ → CSpace n := clarkeExtCoeff c
  let lam : ℝ := s / ‖zNpos‖; have hlam_nn : 0 ≤ lam := div_nonneg hs hzNpos_pos.le
  let bY : ℤ → CSpace n := fun k ↦ modeCoeff n N k u - lam • cK k
  set loop := galerkinLoop 0 u
  have hmode_pos : ∀ k ∈ Finset.Icc 1 (N : ℤ), modeCoeff n N k u = lam • cK k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; let mIdx : Fin N := ⟨(k - 1).toNat, by omega⟩
    have hmk : (mIdx.1 : ℤ) + 1 = k := by dsimp [mIdx]; omega
    have h1 : modeCoeff n N ((mIdx.1 : ℤ) + 1) u =
        modeCoeff n N ((mIdx.1 : ℤ) + 1) (lam • fromCoeffs n N cK) := by
      ext j; rw [modeCoeff_pos_apply, modeCoeff_pos_apply, hsnd, smul_smul, ← div_eq_mul_inv]
      simp only [lam, cK, hzNpos_eq]; rfl
    rw [← hmk, h1, map_smul, hmk, modeCoeff_fromCoeffs (by rw [Finset.mem_Icc]; omega)]
  have hsub_all : IccZ N₀ ⊆ IccZ N := fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
  have hsub_pos : Finset.Icc 1 (N₀ : ℤ) ⊆ Finset.Icc 1 (N : ℤ) :=
    fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
  have hsub_neg : Finset.Icc (-(N₀ : ℤ)) (-1) ⊆ Finset.Icc (-(N : ℤ)) (-1) :=
    fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
  set I_rot := ∫ t in (0 : ℝ)..1, realInnerC (loop t) (clarkeRotDerivLoop c t)
  set I_H := ∫ t in (0 : ℝ)..1, complexGaugeH G (loop t)
  set S_bY := ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), galerkinWeight k * ‖bY k‖ ^ 2
  set S_neg := ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), galerkinWeight k * ‖modeCoeff n N k u‖ ^ 2
  set S_pos0 := ∑ k ∈ Finset.Icc 1 (N₀ : ℤ), ‖cK k‖ ^ 2
  have hint_u_rot : I_rot =
      ∑ k ∈ IccZ N, 2 * Real.pi * (k : ℝ) * realInnerC (modeCoeff n N k u) (cK k) := by
    have hfn : ∀ t : ℝ, realInnerC (loop t) (clarkeRotDerivLoop c t) = ∑ k ∈ IccZ N,
        realInnerC (loop t) (fourierExp k t • ((2 * Real.pi * (k : ℝ)) • cK k)) := fun t ↦ by
      rw [clarkeRotDerivLoop_eq_sum_extCoeff,
        Finset.sum_subset hsub_all fun k _ hnot ↦ by
          rw [clarkeExtCoeff_eq_zero_of_not_mem c hnot, smul_zero, smul_zero],
        realInnerC_sum_right]
    dsimp only [I_rot]; simp_rw [hfn]
    rw [int_sum (IccZ N) fun k _ ↦
      cont_inner (continuous_galerkinLoop 0 u) (cont_fe k continuous_const)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_congr fun t _ ↦ by rw [realInnerC_smul_unit, star_fourierExp],
      int_inner_right (cont_fe (-k) (continuous_galerkinLoop 0 u)), realInnerC_real_smul_right]
    have hrew : ∀ t : ℝ, fourierExp (-k) t • galerkinLoop 0 u t =
        ∑ l ∈ IccZ N, fourierExp (l - k) t • modeCoeff n N l u := fun t ↦ by
      rw [galerkinLoop_def, zero_add, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [smul_smul, fourierExp_mul_fourierExp, show -k + l = l - k by omega]
    simp_rw [hrew]; rw [int_sum _ fun l _ ↦ cont_fe _ continuous_const, Finset.sum_eq_single k
      (fun l _ hlk ↦ by rw [integral_fourierExp_smul_const,
        ite_eq_right_iff.mpr fun h ↦ absurd (sub_eq_zero.mp h) hlk]) (fun h ↦ absurd hk h),
      sub_self, integral_fourierExp_smul_const]; simp only [↓reduceIte]
  have hquad_id : ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 =
      -(1 / 2) * S_bY + lam * I_rot - lam ^ 2 := by
    have hc_quadN : ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖cK k‖ ^ 2 = 1 := by
      rw [← hquad_c, clarkeGalerkinQuad_eq_sum_extCoeff]
      exact (Finset.sum_subset hsub_all fun k _ hnot ↦ by
        dsimp only [cK]; rw [clarkeExtCoeff_eq_zero_of_not_mem c hnot]; simp).symm
    have hneg_w : (∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), Real.pi * (k : ℝ) * ‖bY k‖ ^ 2) =
        -(1 / 2) * S_bY := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [galerkinWeight_of_ne_zero (by omega),
        abs_of_nonpos (show (k : ℝ) ≤ 0 by exact_mod_cast (show k ≤ 0 by omega))]; ring
    have hbY_neg : ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖bY k‖ ^ 2 =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), Real.pi * (k : ℝ) * ‖bY k‖ ^ 2 :=
      (Finset.sum_subset (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) fun k hk hnot ↦ by
        rw [Finset.mem_Icc] at hk hnot
        by_cases hk0 : k = 0
        · simp [hk0]
        · dsimp [bY]; rw [hmode_pos k (by rw [Finset.mem_Icc]; omega), sub_self]; simp).symm
    have hdiff : ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖bY k‖ ^ 2 =
        (∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2) -
          lam * (∑ k ∈ IccZ N, 2 * Real.pi * (k : ℝ) * realInnerC (modeCoeff n N k u) (cK k)) +
          lam ^ 2 * ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖cK k‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : ‖bY k‖ ^ 2 = ‖modeCoeff n N k u‖ ^ 2 -
          2 * lam * realInnerC (modeCoeff n N k u) (cK k) + lam ^ 2 * ‖cK k‖ ^ 2 := by
        dsimp only [bY]; rw [sub_eq_add_neg, norm_sq_add_realInnerC, norm_neg, norm_smul,
          Real.norm_of_nonneg hlam_nn, mul_pow, realInnerC_neg_right, realInnerC_real_smul_right]
        ring
      rw [hsq]; ring
    rw [hint_u_rot, ← hneg_w, ← hbY_neg, hdiff, hc_quadN]; ring
  have hfenchel : lam * I_rot ≤ 2 * α₁ * I_H + lam ^ 2 := by
    let r : ℝ := lam / (2 * α₁); have hr_nn : 0 ≤ r := div_nonneg hlam_nn (by positivity)
    have hint := int_mono (f := fun t ↦ realInnerC (loop t) (r • clarkeRotDerivLoop c t))
      (g := fun t ↦ complexGaugeH G (loop t) + r ^ 2 * complexGaugeHStar G (clarkeRotDerivLoop c t))
      (cont_inner (continuous_galerkinLoop 0 u)
        ((continuous_const (y := r)).fun_smul (continuous_clarkeRotDerivLoop c)))
      (((continuous_complexGaugeH G).comp (continuous_galerkinLoop 0 u)).add
        (continuous_const.mul ((continuous_complexGaugeHStar G).comp
          (continuous_clarkeRotDerivLoop c)))) fun t _ ↦ by
        have hfy := fenchel_young_strong_complex G (loop t) (r • clarkeRotDerivLoop c t)
        rw [complexGaugeHStar_smul G hr_nn] at hfy
        nlinarith [G.strongConvexConst_pos,
          sq_nonneg ‖loop t - complexGradHStar G (r • clarkeRotDerivLoop c t)‖]
    rw [integral_congr fun t _ ↦ realInnerC_real_smul_right r (loop t) (clarkeRotDerivLoop c t),
      intervalIntegral.integral_const_mul,
      int_add (f := fun t ↦ complexGaugeH G (loop t))
        (g := fun t ↦ r ^ 2 * complexGaugeHStar G (clarkeRotDerivLoop c t))
        ((continuous_complexGaugeH G).comp (continuous_galerkinLoop 0 u))
        (continuous_const.mul ((continuous_complexGaugeHStar G).comp
          (continuous_clarkeRotDerivLoop c))), intervalIntegral.integral_const_mul] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 2 * α₁)
    have hdual_le : (lam ^ 2 / α₁) * clarkeGalerkinDual G c ≤ lam ^ 2 := by
      have := mul_le_mul_of_nonneg_left hdual_c.le (div_nonneg (sq_nonneg lam) hα₁_pos.le)
      rwa [div_mul_cancel₀ _ hα₁_pos.ne'] at this
    have hL : 2 * α₁ * (r * I_rot) = lam * I_rot := by dsimp [r]; field_simp [hα₁_pos.ne']
    have hR : 2 * α₁ * (r ^ 2 * ∫ t in (0 : ℝ)..1, complexGaugeHStar G (clarkeRotDerivLoop c t)) =
        (lam ^ 2 / α₁) * clarkeGalerkinDual G c := by
      rw [clarkeGalerkinDual_apply]; dsimp [r]; field_simp [hα₁_pos.ne']
    linarith
  have hH_L2 : d.c_H * (‖modeCoeff n N 0 u‖ ^ 2 + lam ^ 2 * S_pos0) ≤ I_H := by
    have hint := int_mono (f := fun t ↦ d.c_H * ‖loop t‖ ^ 2)
      (g := fun t ↦ complexGaugeH G (loop t))
      (continuous_const.mul ((continuous_galerkinLoop 0 u).norm.pow 2))
      ((continuous_complexGaugeH G).comp (continuous_galerkinLoop 0 u)) fun t _ ↦ d.hH_coercive _
    rw [intervalIntegral.integral_const_mul, integral_norm_sq_galerkinLoop_zero] at hint
    have hsum_ge : ‖modeCoeff n N 0 u‖ ^ 2 + lam ^ 2 * S_pos0 ≤
        ∑ k ∈ IccZ N, ‖modeCoeff n N k u‖ ^ 2 := by
      rw [icc_union_neg_pos, Finset.sum_union (disjoint_icc_neg_pos N)]
      refine add_le_add (Finset.single_le_sum (f := fun k ↦ ‖modeCoeff n N k u‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (by rw [Finset.mem_Icc]; omega)) ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_pos (fun _ _ _ ↦ sq_nonneg _)).trans_eq'
        (Finset.sum_congr rfl fun k hk ↦ by
          rw [hmode_pos k (hsub_pos hk), norm_smul, Real.norm_of_nonneg hlam_nn, mul_pow])
    exact (mul_le_mul_of_nonneg_left hsum_ge d.hc_H_pos.le).trans hint
  have hHbar_int : 2 * d.α * I_H - d.b ≤ ∫ t in (0 : ℝ)..1, d.Hbar (loop t) := by
    have hint := int_mono (f := fun t ↦ 2 * d.α * complexGaugeH G (loop t) - d.b)
      (g := fun t ↦ d.Hbar (loop t))
      ((continuous_const.mul ((continuous_complexGaugeH G).comp
        (continuous_galerkinLoop 0 u))).sub continuous_const)
      (d.hHbar_cd.continuous.comp (continuous_galerkinLoop 0 u)) fun t _ ↦ d.hHbar_lb _
    rw [int_sub (f := fun t ↦ 2 * d.α * complexGaugeH G (loop t)) (g := fun _ ↦ d.b)
        (continuous_const.mul ((continuous_complexGaugeH G).comp (continuous_galerkinLoop 0 u)))
        continuous_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      at hint
    simpa only [sub_zero, one_smul] using hint
  have hneg_shift : θ * S_neg ≤ (1 / 2) * S_bY +
      2 * θ * (∑ k ∈ Finset.Icc (-(N₀ : ℤ)) (-1), galerkinWeight k * ‖cK k‖ ^ 2) * lam ^ 2 := by
    have h1 : S_neg ≤ 2 * S_bY +
        2 * lam ^ 2 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), galerkinWeight k * ‖cK k‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ha := norm_add_le (bY k) (lam • cK k)
      rw [show bY k + lam • cK k = modeCoeff n N k u by dsimp [bY]; abel,
        norm_smul, Real.norm_of_nonneg hlam_nn] at ha
      have hsq1 : ‖modeCoeff n N k u‖ ^ 2 ≤ 2 * ‖bY k‖ ^ 2 + 2 * (lam ^ 2 * ‖cK k‖ ^ 2) := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, mul_pow lam ‖cK k‖ 2,
          sq_nonneg (‖bY k‖ - lam * ‖cK k‖)]
      linarith [mul_le_mul_of_nonneg_left hsq1 (galerkinWeight_pos k).le]
    rw [(Finset.sum_subset hsub_neg fun k hk hnot ↦ by
      rw [Finset.mem_Icc] at hk hnot
      rw [show cK k = 0 from clarkeExtCoeff_eq_zero_of_not_mem c
        (by rw [Finset.mem_Icc]; omega)]; simp).symm] at h1
    linarith [mul_le_mul_of_nonneg_left h1 hθ_pos.le,
      mul_le_mul_of_nonneg_right (by linarith : 2 * θ ≤ 1 / 2)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (galerkinWeight_pos k).le (sq_nonneg _) : 0 ≤ S_bY)]
  have hnormY_split : ‖WithLp.fst u‖ ^ 2 = ‖modeCoeff n N 0 u‖ ^ 2 + S_neg := by
    rw [norm_sq_galerkinY, ← Finset.add_sum_erase _ _ (by rw [Finset.mem_Icc]; omega : (0 : ℤ) ∈ _),
      galerkinWeight_zero, one_mul]
    exact congrArg _ (Finset.sum_congr
      (by ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega) fun _ _ ↦ rfl)
  have h2 : κY * ‖WithLp.fst u‖ ^ 2 ≤ 2 * α₂ * d.c_H * ‖modeCoeff n N 0 u‖ ^ 2 + θ * S_neg := by
    rw [hnormY_split, mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hκY_le2 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hκY_le1
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (galerkinWeight_pos k).le (sq_nonneg _)))
  have hlam_s : κS * s ^ 2 = α₂ * d.c_H * S_pos0 * lam ^ 2 := by
    rw [hκS_eq]; dsimp [lam, cK, S_pos0]; rw [div_pow]; ring
  rw [galerkinAction_def, hquad_id]; rw [hα_split] at hHbar_int
  linarith [mul_le_mul_of_nonneg_left hH_L2 (show 0 ≤ 2 * α₂ by positivity),
    mul_le_mul_of_nonneg_right hθ_Cneg (sq_nonneg lam)]

private lemma exists_galerkin_critPts {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    {F' : Phase n → ℝ} {m : ℝ} (d : ConvexModHam G F' m) :
    ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ u : GalerkinV n N, galerkinGrad d.Hbar 0 u = 0 ∧ γ ≤ galerkinAction d.Hbar 0 u := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcK_pos : 0 < cK := ENNReal.toReal_pos
    (ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G).1.ne'
    (ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G).2
  let α₁ : ℝ := (d.α + cK) / 2; let α₂ : ℝ := (d.α - cK) / 2
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; linarith [d.hα_gt]
  have hα₂_pos : 0 < α₂ := by dsimp [α₂]; linarith [d.hα_gt]
  obtain ⟨N₀, c, hN₀_ge1, hquad_c, hdual_c⟩ := exists_clarkeGalerkin_near_ehzCapacity G hα₂_pos
  let ρ : ℝ := min 1 (Real.pi / Real.sqrt (2 * d.C₄))
  have hρ_pos : 0 < ρ :=
    lt_min zero_lt_one (div_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos two_pos d.hC₄_pos)))
  let L_pos : ℝ := ∑ k ∈ Finset.Icc 1 (N₀ : ℤ), ‖clarkeExtCoeff c k‖ ^ 2
  let C_neg : ℝ := ∑ k ∈ Finset.Icc (-(N₀ : ℤ)) (-1), galerkinWeight k * ‖clarkeExtCoeff c k‖ ^ 2
  let M_pos : ℝ := ∑ k ∈ Finset.Icc 1 (N₀ : ℤ), galerkinWeight k * ‖clarkeExtCoeff c k‖ ^ 2
  have hM_ge2 : 2 ≤ M_pos := by
    have hq : ∑ k ∈ IccZ N₀, Real.pi * (k : ℝ) * ‖clarkeExtCoeff c k‖ ^ 2 = 1 :=
      clarkeGalerkinQuad_eq_sum_extCoeff c ▸ hquad_c
    rw [icc_union_neg_pos, Finset.sum_union (disjoint_icc_neg_pos N₀)] at hq
    have hneg_le : ∑ k ∈ Finset.Icc (-(N₀ : ℤ)) 0,
        Real.pi * (k : ℝ) * ‖clarkeExtCoeff c k‖ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ by
        have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hk0,
          sq_nonneg ‖clarkeExtCoeff c k‖]
    have hpos_eq : M_pos =
        2 * ∑ k ∈ Finset.Icc 1 (N₀ : ℤ), Real.pi * (k : ℝ) * ‖clarkeExtCoeff c k‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [galerkinWeight_of_ne_zero (by omega),
        abs_of_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast (show (0 : ℤ) ≤ k by omega))]; ring
    linarith
  have hL_pos : 0 < L_pos := by
    by_contra hle; push Not at hle
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hM0 : M_pos = 0 := Finset.sum_eq_zero fun k hk ↦ by rw [h0 k hk, mul_zero]
    linarith
  have hC_neg_nn : 0 ≤ C_neg :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (galerkinWeight_pos k).le (sq_nonneg _)
  refine ⟨ρ ^ 2 / 4, N₀, by positivity, hN₀_ge1, fun N hN ↦ ?_⟩
  let zNpos : GalerkinZ n N := WithLp.snd (fromCoeffs n N (clarkeExtCoeff c))
  have hzNpos_sq_eq : ‖zNpos‖ ^ 2 = M_pos := by
    dsimp [zNpos, M_pos]; rw [norm_sq_galerkinZ]
    refine (Finset.sum_congr rfl fun k hk ↦ by
      rw [modeCoeff_fromCoeffs (by rw [Finset.mem_Icc] at hk ⊢; omega)]).trans ?_
    exact (Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) fun k hk hnot ↦ by
      rw [Finset.mem_Icc] at hk hnot
      rw [clarkeExtCoeff_eq_zero_of_not_mem c (by rw [Finset.mem_Icc]; omega)]; simp).symm
  have hzNpos_pos : 0 < ‖zNpos‖ := lt_of_not_ge fun hle ↦ by
    rw [le_antisymm hle (norm_nonneg _), zero_pow two_ne_zero] at hzNpos_sq_eq; linarith
  let eN : GalerkinZ n N := (‖zNpos‖)⁻¹ • zNpos
  have heN : ‖eN‖ = 1 := norm_inv_smul_self hzNpos_pos
  have hαcL_pos : 0 < α₂ * d.c_H * L_pos := mul_pos (mul_pos hα₂_pos d.hc_H_pos) hL_pos
  let θ : ℝ := min (1 / 4) ((α₂ * d.c_H * L_pos) / (2 * (C_neg + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hαcL_pos (by linarith))
  have hθ_Cneg : 2 * θ * C_neg ≤ α₂ * d.c_H * L_pos := by
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_right (1 / 4 : ℝ) ((α₂ * d.c_H * L_pos) / (2 * (C_neg + 1))))
      (show (0 : ℝ) ≤ 2 * (C_neg + 1) by positivity)
    rw [mul_div_cancel₀ _ (by linarith : (2 * (C_neg + 1) : ℝ) ≠ 0)] at h1; linarith [hθ_pos]
  let κY : ℝ := min θ (2 * α₂ * d.c_H); let κS : ℝ := (α₂ * d.c_H * L_pos) / ‖zNpos‖ ^ 2
  have hκY_pos : 0 < κY := lt_min hθ_pos (mul_pos (mul_pos two_pos hα₂_pos) d.hc_H_pos)
  have hκS_pos : 0 < κS := div_pos hαcL_pos (sq_pos_of_pos hzNpos_pos)
  have hsigma_est : ∀ u : GalerkinV n N, ∀ s : ℝ, 0 ≤ s → WithLp.snd u = s • eN →
      galerkinAction d.Hbar 0 u ≤ d.b - κY * ‖WithLp.fst u‖ ^ 2 - κS * s ^ 2 := fun u s hs hsnd ↦
    galerkin_sigma_estimate d c hN hquad_c hα₁_pos hα₂_pos (by dsimp [α₁, α₂]; ring)
      (by dsimp [α₁, α₂] at *; linarith) hθ_pos (min_le_left _ _) hθ_Cneg (min_le_left _ _)
      (min_le_right _ _) rfl hzNpos_pos rfl hs hsnd
  let τ : ℝ := max (ρ + 1)
    (max (Real.sqrt (max d.b 0 / κY) + 1) (Real.sqrt (max d.b 0 / κS) + 1))
  have hτ_sq : ∀ {κ : ℝ}, 0 < κ → Real.sqrt (max d.b 0 / κ) ≤ τ → d.b ≤ κ * τ ^ 2 :=
    fun {κ} hκ hle ↦ by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt (div_nonneg (le_max_right _ _) hκ.le), div_le_iff₀ hκ] at hsq
      linarith [le_max_left d.b 0]
  refine exists_critPt_linkingMinimax_of_cerami
    (Y := GalerkinY n N) (Z := GalerkinZ n N) (e := eN) (τ := τ) heN hρ_pos
    (lt_of_lt_of_le (lt_add_one ρ) (le_max_left _ _)) (by positivity)
    (F := galerkinAction d.Hbar 0) (gF := galerkinGrad d.Hbar 0)
    (fun u ↦ hasFDerivAt_galerkinAction (d.hHbar_cd.of_le (by simp)) 0 u)
    (contDiff_one_galerkinGrad (d.hHbar_cd.of_le (by simp))) (galerkinAction_ge_on_gamma d) ?_
    (fun c hc u hFl hcl ↦ cerami_bounded_galerkin d hc u hFl hcl)
  intro u hu; rw [mem_linkingSigmaBoundary_iff, mem_linkingSigma_iff] at hu
  rcases hu with ⟨⟨_, s, hs0, _, hsnd⟩, hy_eq | hz0 | hzτ⟩
  · have hEst := hsigma_est u s hs0 hsnd; rw [hy_eq] at hEst
    nlinarith [hτ_sq hκY_pos ((le_add_of_nonneg_right zero_le_one).trans
      ((le_max_left _ _).trans (le_max_right (ρ + 1) _))), sq_nonneg s]
  · rw [galerkinAction_def]
    have hquad_np : ∑ k ∈ IccZ N, Real.pi * (k : ℝ) * ‖modeCoeff n N k u‖ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ by
        by_cases hk : 1 ≤ k
        · rw [modeCoeff_eq_zero_of_snd_zero hz0 hk]; simp
        · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hk0,
            sq_nonneg ‖modeCoeff n N k u‖]
    linarith [integral_nonneg (μ := volume) zero_le_one fun t _ ↦ d.hHbar_nn (galerkinLoop 0 u t)]
  · have hs_eq : s = τ := sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul s τ eN, ← hsnd, hzτ, sub_self])).resolve_right
        fun h ↦ by rw [h, norm_zero] at heN; norm_num at heN)
    have hEst := hsigma_est u s hs0 hsnd; rw [hs_eq] at hEst
    nlinarith [hτ_sq hκS_pos ((le_add_of_nonneg_right zero_le_one).trans
      ((le_max_right _ _).trans (le_max_right (ρ + 1) _))), sq_nonneg ‖WithLp.fst u‖]

end GalerkinLinking

/-! ### 4. Uniform $H^{1/2}$/$H^1$ compactness, limit orbit, and exterior exclusion -/

section LimitOrbitAndExclusion

private lemma galerkin_critPts_norm_bdd {n : ℕ} (G : SmoothConvexGauge n)
    {F' : Phase n → ℝ} {m γ : ℝ} (d : ConvexModHam G F' m) (hγ_pos : 0 < γ) (N₀ : ℕ)
    (uSeq : ∀ N : ℕ, GalerkinV n N) (hu_crit : ∀ N ≥ N₀, galerkinGrad d.Hbar 0 (uSeq N) = 0)
    (hu_act : ∀ N ≥ N₀, γ ≤ galerkinAction d.Hbar 0 (uSeq N)) :
    ∃ R : ℝ, ∀ N ≥ N₀, ‖uSeq N‖ ≤ R := by
  by_contra hunb; push Not at hunb
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := exists_strictMono_atTop_of_unbdd (a := fun N ↦
    if N₀ ≤ N then ‖uSeq N‖ else 0) fun R ↦ by
      obtain ⟨N, hN, hgt⟩ := hunb (max R 0)
      exact ⟨N, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]
                   exact (le_max_left R 0).trans_lt hgt⟩
  have hφ_ge : ∀ k : ℕ, N₀ ≤ φ k := fun k ↦ by
    by_contra hlt; have hgt := hφ_gt k
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hgt; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hφ_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖uSeq (φ k)‖ := fun k ↦ by simpa [hφ_ge k] using hφ_gt k
  have hφ_pos : ∀ k : ℕ, 0 < ‖uSeq (φ k)‖ := fun k ↦ by
    linarith [hφ_norm k, Nat.cast_nonneg (α := ℝ) k]
  let vSeq : ∀ k : ℕ, GalerkinV n (φ k) := fun k ↦ (‖uSeq (φ k)‖)⁻¹ • uSeq (φ k)
  have hv_norm : ∀ k : ℕ, ‖vSeq k‖ = 1 := fun k ↦ norm_inv_smul_self (hφ_pos k)
  have hu_scale : ∀ k t, galerkinLoop 0 (uSeq (φ k)) t =
      ‖uSeq (φ k)‖ • galerkinLoop 0 (vSeq k) t := fun k t ↦ by
    rw [← galerkinLoop_zero_smul]; dsimp [vSeq]
    rw [smul_smul, mul_inv_cancel₀ (hφ_pos k).ne', one_smul]
  have hv_H1 : ∀ k : ℕ, ∑ l ∈ IccZ (φ k), (1 + |(l : ℝ)|) ^ 2 * ‖modeCoeff n (φ k) l (vSeq k)‖ ^ 2 ≤
      2 + 8 * d.Cg ^ 2 / (2 * Real.pi) ^ 2 := fun k ↦ by
    set u := uSeq (φ k)
    have hu1 := (h1_bound_of_galerkin_critPt (d.hHbar_cd.of_le (by simp)) d.hgrad_lin
      (hu_crit (φ k) (hφ_ge k))).2
    have hscale : ∑ l ∈ IccZ (φ k), (1 + |(l : ℝ)|) ^ 2 * ‖modeCoeff n (φ k) l (vSeq k)‖ ^ 2 =
        (‖u‖ ^ 2)⁻¹ * ∑ l ∈ IccZ (φ k), (1 + |(l : ℝ)|) ^ 2 * ‖modeCoeff n (φ k) l u‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp [vSeq]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hφ_pos k).le),
        mul_pow, inv_pow]; ring
    rw [hscale]; refine (mul_le_mul_of_nonneg_left hu1 (inv_nonneg.mpr (sq_nonneg _))).trans ?_
    rw [inv_mul_le_iff₀ (sq_pos_of_pos (hφ_pos k))]
    have hge1 : 1 ≤ ‖u‖ ^ 2 := by have := hφ_norm k; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2)
      (show (0 : ℝ) ≤ 4 * d.Cg ^ 2 / (2 * Real.pi) ^ 2 by positivity)
    linarith [show 4 * d.Cg ^ 2 / (2 * Real.pi) ^ 2 * (2 * ‖u‖ ^ 2) =
        8 * d.Cg ^ 2 / (2 * Real.pi) ^ 2 * ‖u‖ ^ 2 by ring,
      show (2 + 8 * d.Cg ^ 2 / (2 * Real.pi) ^ 2) * ‖u‖ ^ 2 =
        2 * ‖u‖ ^ 2 + 8 * d.Cg ^ 2 / (2 * Real.pi) ^ 2 * ‖u‖ ^ 2 by ring]
  have hgt_ex : ∀ N : ℕ, ∃ k : ℕ, N < φ (k + 1) := fun N ↦
    ⟨N, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hφ_mono.id_le (N + 1))⟩
  classical
  let idx : ℕ → ℕ := fun N ↦ if φ 0 ≤ N then Nat.find (hgt_ex N) else 0
  have hidx_le : ∀ N, φ 0 ≤ N → φ (idx N) ≤ N := fun N hN ↦ by
    dsimp [idx]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]
    cases hk : Nat.find (hgt_ex N) with
    | zero => exact hN
    | succ m => have := Nat.find_min (hgt_ex N) (show m < Nat.find (hgt_ex N) by omega); omega
  have hidx_atTop : Tendsto idx atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨φ K, fun N hN ↦ by
      have h0 : φ 0 ≤ N := (hφ_mono.monotone (Nat.zero_le K)).trans hN
      dsimp [idx]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
      exact le_of_not_gt fun hK ↦ not_lt_of_ge
        ((hφ_mono.monotone (Nat.succ_le_of_lt hK)).trans hN) (Nat.find_spec (hgt_ex N))⟩
  let cV : ℕ → ℤ → CSpace n := fun N l ↦
    if φ 0 ≤ N then modeCoeff n (φ (idx N)) l (vSeq (idx N)) else 0
  let C1v : ℝ := Real.sqrt (2 + 8 * d.Cg ^ 2 / (2 * Real.pi) ^ 2)
  have hcV_supp : ∀ (N : ℕ) (l : ℤ), (N : ℤ) < |l| → cV N l = 0 := fun N l hl ↦ by
    dsimp [cV]; split_ifs with h0
    · exact modeCoeff_eq_zero_of_not_mem (not_mem_IccZ_of_lt_abs
        ((show (φ (idx N) : ℤ) ≤ N by exact_mod_cast hidx_le N h0).trans_lt hl)) _
    · rfl
  have hcV_H1 : ∀ N : ℕ, ∑ l ∈ IccZ N, (1 + |(l : ℝ)|) ^ 2 * ‖cV N l‖ ^ 2 ≤ C1v ^ 2 := fun N ↦ by
    dsimp [cV]; split_ifs with h0
    · rw [← Finset.sum_subset (s₁ := IccZ (φ (idx N))) (s₂ := IccZ N)
        (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; have := hidx_le N h0; omega)
        fun l _ hnot ↦ by rw [modeCoeff_eq_zero_of_not_mem hnot]; simp,
        Real.sq_sqrt (by positivity)]; exact hv_H1 (idx N)
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]; positivity
  obtain ⟨σ, cStar, hσ_mono, _, _, hpt, hv_cont, hv_per, hv_coeff, hv_unif, _⟩ :=
    exists_subseq_h1_convergent (Real.sqrt_nonneg _) cV hcV_supp hcV_H1
  let vStar : ℝ → CSpace n := fun t ↦ ∑' l : ℤ, fourierExp l t • cStar l
  have hloop_v : ∀ j, φ 0 ≤ σ j → ∀ t : ℝ,
      galerkinLoop 0 (vSeq (idx (σ j))) t = ∑ l ∈ IccZ (σ j), fourierExp l t • cV (σ j) l :=
    fun j hj t ↦ by
      rw [galerkinLoop_def, zero_add]; dsimp [cV]; simp only [hj, ↓reduceIte]
      exact Finset.sum_subset (s₁ := IccZ (φ (idx (σ j)))) (s₂ := IccZ (σ j))
        (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; have := hidx_le (σ j) hj; omega)
        fun l _ hnot ↦ by rw [modeCoeff_eq_zero_of_not_mem hnot]; simp
  have hlam_atTop : Tendsto (fun j ↦ ‖uSeq (φ (idx (σ j)))‖) atTop atTop :=
    (tendsto_atTop_mono (f := fun m : ℕ ↦ (m : ℝ)) (g := fun m : ℕ ↦ ‖uSeq (φ m)‖)
      (fun m ↦ by linarith [hφ_norm m]) tendsto_natCast_atTop_atTop).comp
      (hidx_atTop.comp hσ_mono.tendsto_atTop)
  have hv_ne_zero : ∃ t₀ : ℝ, vStar t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hL2_0 : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1,
        ‖∑ l ∈ IccZ (σ j), fourierExp l t • cV (σ j) l‖ ^ 2) atTop (𝓝 0) := by
      have h := tendsto_integral_of_unif_comp (x := fun j t ↦ ∑ l ∈ IccZ (σ j),
        fourierExp l t • cV (σ j) l) (xStar := vStar) (g := fun w : CSpace n ↦ ‖w‖ ^ 2)
        (fun _ ↦ continuous_finsetSum _ fun l _ ↦ cont_fe l continuous_const) hv_cont
        (continuous_norm.pow 2) hv_unif
      have h0 : ∫ t in (0 : ℝ)..1, ‖vStar t‖ ^ 2 = 0 := by simp [hall]
      rwa [h0] at h
    have hnorm_le_0 : Tendsto (fun j ↦ ‖vSeq (idx (σ j))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ (by
        simpa using (hL2_0.const_mul (1 + 2 * d.Cg ^ 2)).add
          ((tendsto_const_nhds (x := 2 * d.Cg ^ 2)).div_atTop
            ((hlam_atTop.atTop_mul_atTop₀ hlam_atTop).congr fun _ ↦ (sq _).symm)))
      filter_upwards [hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop (φ 0))] with j hj
      set mIdx := idx (σ j); set lam := ‖uSeq (φ mIdx)‖; have hlam_pos : 0 < lam := hφ_pos mIdx
      set Ij := ∫ t in (0 : ℝ)..1, ‖∑ l ∈ IccZ (σ j), fourierExp l t • cV (σ j) l‖ ^ 2
      have hfreq := (h1_bound_of_galerkin_critPt (d.hHbar_cd.of_le (by simp)) d.hgrad_lin
        (hu_crit (φ mIdx) (hφ_ge mIdx))).1
      have hL2_u : ∑ l ∈ IccZ (φ mIdx), ‖modeCoeff n (φ mIdx) l (uSeq (φ mIdx))‖ ^ 2 =
          lam ^ 2 * Ij := by
        dsimp only [Ij]; simp_rw [← hloop_v j hj]; rw [integral_norm_sq_galerkinLoop_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp [vSeq]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le),
          mul_pow, inv_pow]; field_simp [hlam_pos.ne']; rfl
      have hnorm_u : lam ^ 2 ≤ (∑ l ∈ IccZ (φ mIdx), ‖modeCoeff n (φ mIdx) l (uSeq (φ mIdx))‖ ^ 2) +
          ∑ l ∈ IccZ (φ mIdx), (2 * Real.pi * |(l : ℝ)|) ^ 2 *
            ‖modeCoeff n (φ mIdx) l (uSeq (φ mIdx))‖ ^ 2 := by
        change ‖uSeq (φ mIdx)‖ ^ 2 ≤ _; rw [norm_sq_galerkinV, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        by_cases hl : l = 0
        · subst hl; rw [galerkinWeight_zero]; simp
        · rw [galerkinWeight_of_ne_zero hl]
          have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
          have : (1 : ℝ) ≤ 2 * Real.pi * |(l : ℝ)| := by nlinarith [Real.two_le_pi]
          have : 2 * Real.pi * |(l : ℝ)| ≤ (2 * Real.pi * |(l : ℝ)|) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖modeCoeff n (φ mIdx) l (uSeq (φ mIdx))‖]
      have hbd : lam ^ 2 ≤ lam ^ 2 * Ij + 2 * d.Cg ^ 2 * (1 + lam ^ 2 * Ij) := by
        rw [hL2_u] at hfreq hnorm_u; linarith
      have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (sq_nonneg lam))
      rw [inv_mul_cancel₀ (sq_pos_of_pos hlam_pos).ne'] at hmul; rw [hv_norm mIdx, one_pow]
      linarith [show (lam ^ 2)⁻¹ * (lam ^ 2 * Ij + 2 * d.Cg ^ 2 * (1 + lam ^ 2 * Ij)) =
        (1 + 2 * d.Cg ^ 2) * Ij + 2 * d.Cg ^ 2 / lam ^ 2 by field_simp [hlam_pos.ne']; ring]
    have h1_0 : (1 : ℝ) = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun j ↦ by rw [hv_norm (idx (σ j)), one_pow]) hnorm_le_0
    norm_num at h1_0
  have hweak_v : ∀ k : ℤ, (2 * Real.pi * (k : ℝ)) • cStar k =
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • ((2 * d.α) • complexGradH G (vStar t)) := fun k ↦ by
    have hlimR1 := tendsto_fourier_comp_of_unif
      (fun j ↦ continuous_finsetSum _ fun l _ ↦ cont_fe l continuous_const) hv_cont
      ((continuous_const (y := 2 * d.α)).fun_smul (continuous_complexGradH G)) hv_unif k
    have hlim_err : Tendsto (fun j ↦ (2 * Real.pi * (k : ℝ)) • cV (σ j) k -
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • ((2 * d.α) • complexGradH G
          (∑ l ∈ IccZ (σ j), fourierExp l t • cV (σ j) l))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := d.K_err)).div_atTop hlam_atTop)
      filter_upwards [hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop (φ 0)),
        (hidx_atTop.comp hσ_mono.tendsto_atTop).eventually (eventually_ge_atTop k.natAbs)]
        with j hj hjk
      have hkj : k ∈ IccZ (φ (idx (σ j))) :=
        mem_IccZ_of_natAbs_le ((hjk : k.natAbs ≤ idx (σ j)).trans (hφ_mono.id_le _))
      set mIdx := idx (σ j); set lam := ‖uSeq (φ mIdx)‖; have hlam_pos : 0 < lam := hφ_pos mIdx
      have hv_eq_int : (2 * Real.pi * (k : ℝ)) • cV (σ j) k =
          ∫ t in (0 : ℝ)..1,
            fourierExp (-k) t • (lam⁻¹ • gradC d.Hbar (galerkinLoop 0 (uSeq (φ mIdx)) t)) := by
        dsimp [cV]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; dsimp [vSeq]
        rw [map_smul, smul_comm, modeCoeff_eq_integral_of_crit (hu_crit (φ mIdx) (hφ_ge mIdx)) hkj,
          ← intervalIntegral.integral_smul]
        exact integral_congr fun t _ ↦ by rw [smul_comm]
      rw [hv_eq_int, ← int_sub
        (f := fun t ↦ fourierExp (-k) t • (lam⁻¹ • gradC d.Hbar (galerkinLoop 0 (uSeq (φ mIdx)) t)))
        (g := fun t ↦ fourierExp (-k) t • ((2 * d.α) • complexGradH G
          (∑ l ∈ IccZ (σ j), fourierExp l t • cV (σ j) l)))
        (cont_fe (-k) ((continuous_const (y := lam⁻¹)).fun_smul
          ((contDiff_gradC (k := (1 : ℕ∞)) (d.hHbar_cd.of_le (by simp))).continuous.comp
            (continuous_galerkinLoop 0 (uSeq (φ mIdx))))))
        (cont_fe (-k) ((continuous_const (y := 2 * d.α)).fun_smul ((continuous_complexGradH G).comp
          (continuous_finsetSum _ fun l _ ↦ cont_fe l continuous_const))))]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d.K_err / lam)
        fun t _ ↦ by
          rw [← smul_sub, norm_smul, norm_fourierExp, one_mul, ← hloop_v j hj t]
          have hhom : (2 * d.α) • complexGradH G (galerkinLoop 0 (vSeq mIdx) t) =
              lam⁻¹ • ((2 * d.α) • complexGradH G (galerkinLoop 0 (uSeq (φ mIdx)) t)) := by
            rw [hu_scale mIdx t, complexGradH_smul G hlam_pos.le, smul_smul, smul_smul]
            congr 1; field_simp [hlam_pos.ne']
          rw [hhom, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le),
            inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (d.hgrad_err _) hlam_pos.le).trans_eq (by simp)
    exact sub_eq_zero.mp (tendsto_nhds_unique (((hpt k).const_smul _).sub hlimR1) hlim_err)
  have hv_deriv : ∀ t : ℝ,
      HasDerivAt vStar (Complex.I • ((2 * d.α) • complexGradH G (vStar t))) t :=
    hasDerivAt_of_weak_fourier_eq hv_cont hv_per
      (continuous_const.fun_smul ((continuous_complexGradH G).comp hv_cont))
      (fun t ↦ by simp [vStar, hv_per t]) hv_coeff hweak_v
  have hHv_deriv0 : ∀ t : ℝ, HasDerivAt (fun s ↦ complexGaugeH G (vStar s)) 0 t := fun t ↦
    ((hasFDerivAt_complexGaugeH G (vStar t)).comp_hasDerivAt t (hv_deriv t)).congr_deriv <| by
      rw [realInnerCLM_apply, realInnerC_comm, smul_comm, realInnerC_real_smul_left,
        realInnerC_I_smul_self, mul_zero]
  have hHv_const : ∀ t : ℝ, complexGaugeH G (vStar t) = complexGaugeH G (vStar 0) := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hHv_deriv0 s).differentiableAt)
      (fun s ↦ (hHv_deriv0 s).deriv) t 0
  obtain ⟨t₀, ht₀⟩ := hv_ne_zero
  have hκ_pos : 0 < complexGaugeH G (vStar 0) :=
    hHv_const t₀ ▸ (mul_pos d.hc_H_pos (sq_pos_of_pos (norm_pos_iff.mpr ht₀))).trans_le
      (d.hH_coercive _)
  set r₀ : ℝ := Real.sqrt (complexGaugeH G (vStar 0) / d.c_H_up)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hκ_pos d.hc_H_up_pos)
  have hv_norm_min : ∀ t : ℝ, r₀ ≤ ‖vStar t‖ := fun t ↦
    (Real.sqrt_le_sqrt ((div_le_iff₀ d.hc_H_up_pos).mpr
      (by rw [← hHv_const t]; linarith [d.hH_upper (vStar t)]))).trans_eq
        (Real.sqrt_sq (norm_nonneg _))
  obtain ⟨J₁, hJ₁⟩ := hv_unif (r₀ / 2) (half_pos hr₀_pos)
  obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.mp <|
    (hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop (φ 0))).and <|
      hlam_atTop.eventually (eventually_ge_atTop (Real.sqrt ((1 + d.ε) / (2 * d.c_H)) / (r₀ / 2)))
  let j := max J₁ J₂; have hj2 := hJ₂ j (le_max_right _ _); set mIdx := idx (σ j)
  have hu_far : ∀ t : ℝ, 1 + d.ε ≤ 2 * complexGaugeH G (galerkinLoop 0 (uSeq (φ mIdx)) t) :=
    fun t ↦ d.far_of_norm_ge <| by
      have hdiff : ‖galerkinLoop 0 (vSeq mIdx) t - vStar t‖ < r₀ / 2 := by
        simpa [vStar, ← hloop_v j hj2.1 t] using hJ₁ j (le_max_left _ _) t
      have hv_ge : r₀ / 2 ≤ ‖galerkinLoop 0 (vSeq mIdx) t‖ := by
        have htri := norm_add_le (vStar t - galerkinLoop 0 (vSeq mIdx) t)
          (galerkinLoop 0 (vSeq mIdx) t)
        rw [sub_add_cancel, norm_sub_rev] at htri; linarith [hv_norm_min t]
      rw [hu_scale mIdx t, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := mul_le_mul hj2.2 hv_ge (half_pos hr₀_pos).le (norm_nonneg _)
      rwa [div_mul_cancel₀ _ (half_pos hr₀_pos).ne'] at h1
  have heuler := galerkinAction_euler_identity (d.hHbar_cd.of_le (by simp)) (uSeq (φ mIdx))
  rw [hu_crit (φ mIdx) (hφ_ge mIdx), inner_zero_left, sub_zero,
    integral_congr fun t _ ↦ d.hpsi_far _ (hu_far t)] at heuler
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at heuler
  linarith [hu_act (φ mIdx) (hφ_ge mIdx), d.hb_lt_m]

private lemma exists_nonconst_limit_orbit {n : ℕ} [NeZero n] (G : SmoothConvexGauge n)
    {F' : Phase n → ℝ} {m : ℝ} (d : ConvexModHam G F' m) :
    ∃ xStar : ℝ → CSpace n, Function.Periodic xStar 1 ∧
      (∀ t, HasDerivAt xStar (-(Complex.I • gradC (fun z ↦ F' ((phaseComplexEquiv n).symm z))
        (xStar t))) t) ∧ ∃ t₁ t₂, xStar t₁ ≠ xStar t₂ := by
  obtain ⟨γ, N₀, hγ_pos, _, hcrit_all⟩ := exists_galerkin_critPts G d
  let uSeq : ∀ N : ℕ, GalerkinV n N := fun N ↦
    if h : N₀ ≤ N then Classical.choose (hcrit_all N h) else 0
  have hu_crit : ∀ N ≥ N₀, galerkinGrad d.Hbar 0 (uSeq N) = 0 := fun N hN ↦ by
    simpa [uSeq, dite_eq_left hN] using (Classical.choose_spec (hcrit_all N hN)).1
  have hu_act : ∀ N ≥ N₀, γ ≤ galerkinAction d.Hbar 0 (uSeq N) := fun N hN ↦ by
    simpa [uSeq, dite_eq_left hN] using (Classical.choose_spec (hcrit_all N hN)).2
  obtain ⟨R, hR⟩ := galerkin_critPts_norm_bdd G d hγ_pos N₀ uSeq hu_crit hu_act
  let R₀ : ℝ := max R 0
  let C₁ : ℝ := Real.sqrt (2 * R₀ ^ 2 + (4 * d.Cg ^ 2 / (2 * Real.pi) ^ 2) * (1 + R₀ ^ 2))
  let cU : ℕ → ℤ → CSpace n := fun N k ↦ if N₀ ≤ N then modeCoeff n N k (uSeq N) else 0
  have hcU_supp : ∀ (N : ℕ) (k : ℤ), (N : ℤ) < |k| → cU N k = 0 := fun N k hk ↦ by
    by_cases hN : N₀ ≤ N
    · simpa [cU, hN] using modeCoeff_eq_zero_of_not_mem (not_mem_IccZ_of_lt_abs hk) (uSeq N)
    · simp [cU, hN]
  have hcU_H1 : ∀ N : ℕ, ∑ k ∈ IccZ N, (1 + |(k : ℝ)|) ^ 2 * ‖cU N k‖ ^ 2 ≤ C₁ ^ 2 := fun N ↦ by
    dsimp [cU]; split_ifs with hN
    · rw [Real.sq_sqrt (by positivity)]
      have hsq : ‖uSeq N‖ ^ 2 ≤ R₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hR N hN).trans (le_max_left R 0)) 2
      have h1 := (h1_bound_of_galerkin_critPt
        (d.hHbar_cd.of_le (by simp)) d.hgrad_lin (hu_crit N hN)).2
      nlinarith [show (0 : ℝ) ≤ 4 * d.Cg ^ 2 / (2 * Real.pi) ^ 2 by positivity]
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]; positivity
  obtain ⟨σ, cStar, hσ_mono, _, _, hpt, hx_cont, hx_per, hx_coeff, hx_unif, hquad_lim⟩ :=
    exists_subseq_h1_convergent (Real.sqrt_nonneg _) cU hcU_supp hcU_H1
  let xStar : ℝ → CSpace n := fun t ↦ ∑' k : ℤ, fourierExp k t • cStar k
  have hloop_u : ∀ j, N₀ ≤ σ j → ∀ t : ℝ,
      galerkinLoop 0 (uSeq (σ j)) t = ∑ k ∈ IccZ (σ j), fourierExp k t • cU (σ j) k :=
    fun j hj t ↦ by rw [galerkinLoop_def, zero_add]; dsimp [cU]; simp [hj]
  have hgrad_cont : Continuous (gradC d.Hbar) :=
    (contDiff_gradC (k := (1 : ℕ∞)) (d.hHbar_cd.of_le (by simp))).continuous
  have hweak_x : ∀ k : ℤ, (2 * Real.pi * (k : ℝ)) • cStar k =
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • gradC d.Hbar (xStar t) := fun k ↦ by
    refine tendsto_nhds_unique ((hpt k).const_smul _)
      ((tendsto_fourier_comp_of_unif (fun _ ↦ continuous_finsetSum _ fun l _ ↦
        cont_fe l continuous_const) hx_cont hgrad_cont hx_unif k).congr' ?_)
    filter_upwards [hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop (max N₀ k.natAbs))]
      with j hj
    have hj0 : N₀ ≤ σ j := (le_max_left _ _).trans hj
    simp_rw [← hloop_u j hj0]; dsimp [cU]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
    exact (modeCoeff_eq_integral_of_crit (hu_crit (σ j) hj0)
      (mem_IccZ_of_natAbs_le ((le_max_right _ _).trans hj))).symm
  have hx_deriv : ∀ t : ℝ, HasDerivAt xStar (Complex.I • gradC d.Hbar (xStar t)) t :=
    hasDerivAt_of_weak_fourier_eq hx_cont hx_per (hgrad_cont.comp hx_cont)
      (fun t ↦ by simp [xStar, hx_per t]) hx_coeff hweak_x
  have hact_ge : γ ≤
      (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) - ∫ t in (0 : ℝ)..1, d.Hbar (xStar t) := by
    refine ge_of_tendsto ((hquad_lim.sub (tendsto_integral_of_unif_comp
      (fun _ ↦ continuous_finsetSum _ fun l _ ↦ cont_fe l continuous_const) hx_cont
      d.hHbar_cd.continuous hx_unif)).congr' ?_)
      ((hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop N₀)).mono fun j hj ↦ hu_act (σ j) hj)
    filter_upwards [hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop N₀)] with j hj
    rw [galerkinAction_def]; simp_rw [hloop_u j hj]; dsimp [cU]; simp [hj]
  have hx_nonconst : ∃ t₁ t₂, xStar t₁ ≠ xStar t₂ := by
    by_contra hall; push Not at hall
    have hc_eq : ∀ k : ℤ, k ≠ 0 → cStar k = 0 := fun k hk ↦ by
      rw [← hx_coeff k, show (fun t ↦ fourierExp (-k) t • xStar t) =
        fun t ↦ fourierExp (-k) t • xStar 0 from funext fun t ↦ by rw [hall t 0],
        integral_fourierExp_smul_const, ite_eq_right_iff.mpr fun h ↦ absurd (neg_eq_zero.mp h) hk]
    have hq0 : (∑' k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2) = 0 := by
      have hfn : ∀ k : ℤ, Real.pi * (k : ℝ) * ‖cStar k‖ ^ 2 = 0 := fun k ↦ by
        by_cases hk : k = 0 <;> simp [hk, hc_eq]
      simp_rw [hfn]; exact tsum_zero
    linarith [integral_nonneg (μ := volume) zero_le_one fun t _ ↦ d.hHbar_nn (xStar t)]
  have hle1 : ∀ t : ℝ, 2 * complexGaugeH G (xStar t) ≤ 1 := by
    by_contra hex; push Not at hex; obtain ⟨t₁, ht₁⟩ := hex
    set s₁ : ℝ := 2 * complexGaugeH G (xStar t₁)
    let f2H : ℝ → ℝ := fun t ↦ 2 * complexGaugeH G (xStar t)
    let S : Set ℝ := {t : ℝ | f2H t = s₁}
    have hcont2H : Continuous f2H :=
      continuous_const.mul ((continuous_complexGaugeH G).comp hx_cont)
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun t ht ↦ by
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont2H) t
        (by change f2H t = s₁ at ht; change d.r_supp < f2H t; linarith [d.hr_supp_lt])
      refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
      change f2H u = s₁
      refine ((convex_ball t δ).is_const_of_fderivWithin_eq_zero (f := f2H) (fun r _ ↦
        (((hasFDerivAt_complexGaugeH G (xStar r)).const_mul 2).comp_hasDerivAt r
          (hx_deriv r)).differentiableAt.differentiableWithinAt) (fun r hr ↦ ?_) hu
        (Metric.mem_ball_self hδ_pos)).trans ht
      have hd0 : HasDerivAt f2H 0 r :=
        (((hasFDerivAt_complexGaugeH G (xStar r)).const_mul 2).comp_hasDerivAt r
          (hx_deriv r)).congr_deriv <| by
        rw [smul_apply, realInnerCLM_apply, d.hgrad_eq, (d.hF'_out _ (hball hr)).2, sub_zero,
          realInnerC_comm, smul_comm, realInnerC_real_smul_left, realInnerC_I_smul_self,
          mul_zero, smul_zero]
      rw [fderivWithin_of_isOpen isOpen_ball hr, hd0.hasFDerivAt.fderiv]; ext; simp
    have hall_s₁ : ∀ t : ℝ, 2 * complexGaugeH G (xStar t) = s₁ := fun t ↦ by
      have hU : S = Set.univ := IsClopen.eq_univ ⟨isClosed_eq hcont2H continuous_const, hS_open⟩
        ⟨t₁, rfl⟩
      have hmem : t ∈ S := hU.symm ▸ Set.mem_univ t; exact hmem
    have heuler_lim : Tendsto (fun j ↦ 2 * galerkinAction d.Hbar 0 (uSeq (σ j))) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, (realInnerC (gradC d.Hbar (xStar t)) (xStar t) -
          2 * d.Hbar (xStar t)))) := by
      refine (tendsto_integral_of_unif_comp
        (g := fun w : CSpace n ↦ realInnerC (gradC d.Hbar w) w - 2 * d.Hbar w)
        (fun _ ↦ continuous_finsetSum _ fun l _ ↦ cont_fe l continuous_const) hx_cont
        ((cont_inner hgrad_cont continuous_id).sub (continuous_const.mul d.hHbar_cd.continuous))
        hx_unif).congr' ?_
      filter_upwards [hσ_mono.tendsto_atTop.eventually (eventually_ge_atTop N₀)] with j hj
      have heu := galerkinAction_euler_identity (d.hHbar_cd.of_le (by simp)) (uSeq (σ j))
      rw [hu_crit (σ j) hj, inner_zero_left, sub_zero] at heu
      simpa only [← hloop_u j hj] using heu.symm
    have hpsi_val : ∫ t in (0 : ℝ)..1, (realInnerC (gradC d.Hbar (xStar t)) (xStar t) -
        2 * d.Hbar (xStar t)) = 2 * (deriv d.β s₁ * s₁ - d.β s₁ - m) := by
      rw [integral_congr fun t _ ↦ (by
        have hgt : d.r_supp < 2 * complexGaugeH G (xStar t) := by
          rw [hall_s₁ t]; linarith [d.hr_supp_lt]
        rw [d.hgrad_eq, d.hHbar_def, (d.hF'_out _ hgt).1, (d.hF'_out _ hgt).2, sub_zero, sub_zero,
          hall_s₁ t, realInnerC_real_smul_left, realInnerC_complexGradH_self, hall_s₁ t]; ring :
        realInnerC (gradC d.Hbar (xStar t)) (xStar t) - 2 * d.Hbar (xStar t) =
          2 * (deriv d.β s₁ * s₁ - d.β s₁ - m))]; simp
    have h2γ_le : 2 * γ ≤ 2 * (deriv d.β s₁ * s₁ - d.β s₁ - m) :=
      hpsi_val ▸ ge_of_tendsto heuler_lim ((hσ_mono.tendsto_atTop.eventually
        (eventually_ge_atTop N₀)).mono fun j hj ↦ by linarith [hu_act (σ j) hj])
    linarith [d.hβ_leg s₁ (by linarith), d.hb_lt_m]
  refine ⟨xStar, hx_per, fun t ↦ ?_, hx_nonconst⟩
  have hgr : gradC d.Hbar (xStar t) =
      -gradC (fun z ↦ F' ((phaseComplexEquiv n).symm z)) (xStar t) := by
    rw [d.hgrad_eq, (d.hβ_le1 _ (hle1 t)).2]; simp
  simpa [hgr, smul_neg] using hx_deriv t

end LimitOrbitAndExclusion

/-! ### 5. Main capacity coincidence theorems and symplectic-ball witness -/

section MainTheorems

private lemma realInnerC_I_smul_phaseComplexEquiv {n : ℕ} (u v : Phase n) :
    realInnerC (Complex.I • phaseComplexEquiv n u) (phaseComplexEquiv n v) =
      stdSymplecticForm u v := by
  have hrot := rot_phaseComplexEquiv_symm_I_smul (phaseComplexEquiv n u)
  have h1 := inner_toC ((phaseComplexEquiv n).symm (Complex.I • phaseComplexEquiv n u)) v
  rw [(phaseComplexEquiv n).apply_symm_apply] at h1
  rw [h1, stdSymplecticForm_eq_symplecticInner u v, symplecticInner_apply, symplecticInner_apply]
  have hfst : ((phaseComplexEquiv n).symm (Complex.I • phaseComplexEquiv n u)).1 = -u.2 := by
    have h := congrArg Prod.snd hrot; dsimp at h
    rw [(phaseComplexEquiv n).symm_apply_apply] at h; exact neg_eq_iff_eq_neg.mp h
  have hsnd : ((phaseComplexEquiv n).symm (Complex.I • phaseComplexEquiv n u)).2 = u.1 := by
    have h := congrArg Prod.fst hrot; dsimp at h; rwa [(phaseComplexEquiv n).symm_apply_apply] at h
  rw [hfst, hsnd, inner_neg_left, inner_neg_right]; dsimp; ring

private lemma convex_symplecticBall (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Convex ℝ (symplecticBall n R) := by
  have hpre : symplecticBall n R = (phaseComplexEquiv n) ⁻¹' ball (0 : CSpace n) R := by
    ext x; rw [mem_symplecticBall_iff_sq hR, mem_preimage, mem_ball, dist_zero_right]
    have hnorm := norm_sq_phaseComplexEquiv x
    rw [symplecticInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hnorm
    constructor <;> intro h <;> nlinarith [norm_nonneg (phaseComplexEquiv n x)]
  rw [hpre]; exact (convex_ball (0 : CSpace n) R).linear_preimage (phaseComplexEquiv n).toLinearMap

/-- On every nonempty bounded open convex subset $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$
($n \ge 1$), the Hofer–Zehnder capacity is bounded above by the Ekeland–Hofer–Zehnder capacity:
$$c_{\mathrm{HZ}}(U) \le c_{\mathrm{EHZ}}(U).$$ -/
theorem hoferZehnderCapacity_le_ehzCapacity_of_convex {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U)
    (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    TauCeti.hoferZehnderCapacity n U ≤ TauCeti.ehzCapacity U := by
  rw [TauCeti.hoferZehnderCapacity_def]; refine iSup₂_le fun F m ↦ iSup_le fun hF ↦ ?_
  by_contra hlt; push Not at hlt
  have hm_pos : 0 < m := lt_of_not_ge fun hm ↦ by
    rw [ENNReal.ofReal_eq_zero.mpr hm] at hlt; exact not_lt_of_ge bot_le hlt
  obtain ⟨V₀, hV₀_open, ⟨z₀, hz₀_V₀⟩, hV₀_sub, hV₀_eq⟩ := hF.exists_open_eq_max
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hV₀_open z₀ hz₀_V₀
  let U' : Set (Phase n) := (· + (-z₀)) '' U; let F' : Phase n → ℝ := fun z ↦ F (z + z₀)
  have hU'_open : IsOpen U' := (Homeomorph.addRight (-z₀)).isOpenMap U hUopen
  have hU'_bdd : Bornology.IsBounded U' := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Phase n)).mp hUbdd
    refine (Metric.isBounded_iff_subset_ball (-z₀)).mpr ⟨R, fun _ ⟨x, hx, he⟩ ↦ ?_⟩
    subst he; simpa [mem_ball, dist_eq_norm] using hR hx
  have hU'_conv : Convex ℝ U' :=
    (show U' = (fun x ↦ (-z₀) + x) '' U by ext x; simp [U', add_comm]) ▸ hUconv.translate (-z₀)
  have hF'_supp : tsupport F' ⊆ U' := by
    change tsupport (F ∘ Homeomorph.addRight z₀) ⊆ U'
    rw [tsupport_comp_eq_preimage F (Homeomorph.addRight z₀)]
    exact fun z hz ↦ ⟨z + z₀, hUopen.interior_eq ▸ hF.tsupport_subset hz, by simp⟩
  have hcap_lt : ehzCapacity U' < ENNReal.ofReal m :=
    (ehzCapacity_image_add_right hUne hUbdd (-z₀)).symm ▸ hlt
  set cU : ℝ := (ehzCapacity U').toReal
  have hcU_lt : cU < m := by
    simpa [ENNReal.toReal_ofReal hm_pos.le] using
      ENNReal.toReal_strict_mono (ENNReal.ofReal_ne_top (r := m)) hcap_lt
  let μ : ℝ := if cU = 0 then 2 else Real.sqrt ((cU + m) / (2 * cU))
  have ⟨hμ_gt1, hμ_sq⟩ : 1 < μ ∧ μ ^ 2 * cU < m := by
    dsimp [μ]; split_ifs with hc0
    · exact ⟨by norm_num, by simp [hc0, hm_pos]⟩
    · have hcU_pos : 0 < cU := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
      have hrew : (cU + m) / (2 * cU) * cU = (cU + m) / 2 := by field_simp [hcU_pos.ne']
      exact ⟨by rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]; linarith,
        by rw [Real.sq_sqrt (by positivity), hrew]; linarith⟩
  obtain ⟨G, hcl_sub, hK_sub⟩ := exists_smoothConvexGauge_between_outer hU'_bdd hU'_open hU'_conv
    ⟨z₀, hV₀_sub hz₀_V₀, by simp⟩ hμ_gt1
  have hcK_lt_m : (ehzCapacity G.K).toReal < m := by
    have hmono := ehzCapacity_mono hK_sub ⟨0, (G.mem_K_iff 0).mpr (by simp)⟩ (hU'_bdd.smul₀ μ)
    rw [ehzCapacity_smul (zero_lt_one.trans hμ_gt1) (hUne.image _) hU'_bdd] at hmono
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_lt (hcap_lt.trans_le le_top))) hmono
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg μ)] at htr; exact htr.trans_lt hμ_sq
  obtain ⟨d⟩ := exists_convex_mod_ham G (F' := F') hU'_open (subset_closure.trans hcl_sub)
    (hF.contDiff.comp (contDiff_id.add contDiff_const))
    (hF.hasCompactSupport.comp_homeomorph (Homeomorph.addRight z₀)) hF'_supp
    (fun z ↦ ⟨hF.nonneg _, hF.le_max _⟩) hδ₀_pos
    (fun z hz ↦ hV₀_eq (z + z₀) (hball₀ (by rw [mem_ball, dist_eq_norm]; simpa using hz))) hcK_lt_m
  obtain ⟨xStar, hx_per, hx_deriv, t₁, t₂, hne⟩ := exists_nonconst_limit_orbit G d
  let γ_orb : ℝ → Phase n := fun t ↦ (phaseComplexEquiv n).symm (xStar t) + z₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_orb
      ((stdSymplecticForm (V := E n)).hamiltonianVectorField F (γ_orb t)) t := fun t ↦ by
    refine (((phaseComplexEquiv n).symm.hasFDerivAt.comp_hasDerivAt t
      (hx_deriv t)).add_const z₀).congr_deriv ?_
    rw [(stdSymplecticForm (V := E n)).eq_hamiltonianVectorField_iff]; intro v
    have hcomp : HasFDerivAt (fun z : CSpace n ↦ F' ((phaseComplexEquiv n).symm z))
        ((fderiv ℝ F (γ_orb t)).comp (phaseComplexEquiv n).symm.toContinuousLinearMap) (xStar t) :=
      (hF.contDiff.differentiable (by simp) _).hasFDerivAt.comp (xStar t)
        ((phaseComplexEquiv n).symm.hasFDerivAt.add_const z₀)
    rw [← realInnerC_I_smul_phaseComplexEquiv, ContinuousLinearEquiv.coe_coe,
      (phaseComplexEquiv n).apply_symm_apply, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, realInnerC_gradC_eq_fderiv, hcomp.fderiv]; simp
  exact hne ((phaseComplexEquiv n).symm.injective (add_right_cancel
    (hF.no_fast_periodic_orbit γ_orb 1 zero_lt_one le_rfl hγ_deriv
      (fun t ↦ by simp [γ_orb, hx_per t]) t₁ t₂)))

/-- Coincidence of the Hofer–Zehnder and Ekeland–Hofer–Zehnder capacities on every nonempty
bounded open convex subset $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$):
$$c_{\mathrm{HZ}}(U) = c_{\mathrm{EHZ}}(U).$$ -/
theorem hoferZehnderCapacity_eq_ehzCapacity_of_convex {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U)
    (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    TauCeti.hoferZehnderCapacity n U = TauCeti.ehzCapacity U :=
  le_antisymm (hoferZehnderCapacity_le_ehzCapacity_of_convex hUne hUbdd hUopen hUconv)
    (ehzCapacity_le_hoferZehnderCapacity_of_convex hUne hUbdd hUopen hUconv)

/-- Concrete non-degenerate witness of the convex capacity coincidence theorem on the open
symplectic ball $B^{2n}(R)$ of radius $R > 0$: both capacities coincide and equal $\pi R^2$. -/
theorem hoferZehnderCapacity_eq_ehzCapacity_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    TauCeti.hoferZehnderCapacity n (TauCeti.symplecticBall n R) =
        TauCeti.ehzCapacity (TauCeti.symplecticBall n R) ∧
      TauCeti.ehzCapacity (TauCeti.symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) :=
  ⟨hoferZehnderCapacity_eq_ehzCapacity_of_convex ⟨0, zero_mem_symplecticBall hR⟩
      (isBounded_symplecticBall n hR) (isOpen_symplecticBall n R) (convex_symplecticBall n hR),
    ehzCapacity_symplecticBall hR⟩

end MainTheorems

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
