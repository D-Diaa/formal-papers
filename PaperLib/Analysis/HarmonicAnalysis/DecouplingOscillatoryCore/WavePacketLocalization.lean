module

public import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximalKernel
public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.WavePacketDecay

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Schrödinger Wave-Packet Parabolic Spacetime Tube Localization

This module establishes rapid spacetime decay of the Schrödinger propagator
`PaperLib.DispersiveDivergence.fourierDispersiveOp` of individual wave packets outside the
parabolic wave-packet tube `schrodingerWaveTube` via repeated non-stationary phase integration
by parts under standard Lean axioms.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (tube localization):
  `schrodingerWavePacket_tube_localization` proves super-polynomial decay in $R^{-\delta}$.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. (2)
  182 (2015), 351–389.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped ContDiff

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.DispersiveDivergence

section TubeLocalization

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_schrodingerEnlargedFreqCutoff (n : ℕ) (R : ℝ) (θ : Fin n → ℤ) :
    Continuous (schrodingerEnlargedFreqCutoff n R θ) := by
  rw [show schrodingerEnlargedFreqCutoff n R θ = fun ξ ↦ ∏ i : Fin n, schrodingerEnlargedBump1D
      ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
    from funext (schrodingerEnlargedFreqCutoff_apply n R θ)]
  exact (contDiff_finset_prod Finset.univ fun i _ ↦
    (schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞))).comp
      (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.sub
        contDiff_const).div_const _)).continuous

private lemma real_prod_le_one_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (Finset.prod_induction f (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith)⟩) ⟨zero_le_one, le_rfl⟩
    fun i hi ↦ ⟨h0 i hi, h1 i hi⟩).2

private lemma contDiffAt_ofReal_invAffine (a₀ a₁ u : ℝ) (hu : a₀ + a₁ * u ≠ 0) :
    ContDiffAt ℝ ∞ (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹) u :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))).contDiffAt.inv (Complex.ofReal_ne_zero.mpr hu)

private lemma mul_ascFactorial_succ (k : ℕ) :
    ∀ d : ℕ, k * Nat.ascFactorial (k + 1) d = Nat.ascFactorial k (d + 1)
  | 0 => by rw [Nat.ascFactorial_zero, mul_one, Nat.ascFactorial_succ, Nat.ascFactorial_zero,
      add_zero, mul_one]
  | d + 1 => by
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, mul_left_comm, mul_ascFactorial_succ k d]
    ring

private lemma ascFactorial_one : ∀ d : ℕ, Nat.ascFactorial 1 d = d.factorial
  | 0 => by simp
  | d + 1 => by rw [Nat.ascFactorial_succ, ascFactorial_one d, Nat.factorial_succ]; ring

private lemma invAffine_iteratedDeriv_bound {a b a₀ a₁ ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hp : ∀ u ∈ Set.Ioo a b, ω₀ ≤ |a₀ + a₁ * u|) :
    ∀ (d k : ℕ), 1 ≤ k → ∀ u ∈ Set.Ioo a b,
      ‖iteratedDeriv d (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹ ^ k) u‖ ≤
        (Nat.ascFactorial k d : ℝ) * |a₁| ^ d * ω₀⁻¹ ^ (k + d)
  | 0, k, _, u, hu => by
    simp only [Nat.ascFactorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one, add_zero,
      iteratedDeriv_zero, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hω₀ (hp u hu)) k
  | d + 1, k, hk, u, hu => by
    rcases k with _ | k'
    · omega
    have hderiv_ev : (fun s : ℝ ↦
        deriv (fun z : ℝ ↦ ((a₀ + a₁ * z : ℝ) : ℂ)⁻¹ ^ (k' + 1)) s) =ᶠ[𝓝 u]
        fun s ↦ ((-(↑(k' + 1) : ℂ) * (a₁ : ℂ)) * ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹ ^ (k' + 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      have hs0_r : a₀ + a₁ * s ≠ 0 := fun h0 ↦ by
        have := hp s hs; rw [h0, abs_zero] at this; linarith
      have hs0 : ((a₀ + a₁ * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0_r
      have h1 : HasDerivAt (fun z : ℝ ↦ ((a₀ + a₁ * z : ℝ) : ℂ)) (a₁ : ℂ) s := by
        simpa using (((hasDerivAt_id s).const_mul a₁).const_add a₀).ofReal_comp
      have h2 := (h1.inv hs0).pow (k' + 1)
      change HasDerivAt (fun z : ℝ ↦ ((a₀ + a₁ * z : ℝ) : ℂ)⁻¹ ^ (k' + 1)) _ s at h2
      rw [h2.deriv, Nat.add_sub_cancel]; dsimp only [Pi.inv_apply]; ring
    have hu0_r : a₀ + a₁ * u ≠ 0 := fun h0 ↦ by
      have := hp u hu; rw [h0, abs_zero] at this; linarith
    have hpow_cd : ContDiffAt ℝ d (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹ ^ (k' + 2)) u :=
      ((contDiffAt_ofReal_invAffine a₀ a₁ u hu0_r).of_le (by simp)).pow (k' + 2)
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq,
      show (fun s : ℝ ↦ (-(↑(k' + 1) : ℂ) * (a₁ : ℂ)) *
          ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹ ^ (k' + 2)) =
        (-(↑(k' + 1) : ℂ) * (a₁ : ℂ)) •
          (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹ ^ (k' + 2)) from rfl,
      iteratedDeriv_const_smul hpow_cd, smul_eq_mul]
    have ih := invAffine_iteratedDeriv_bound hω₀ hp d (k' + 2) (by omega) u hu
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    calc ((k' + 1 : ℕ) : ℝ) * |a₁| *
          ‖iteratedDeriv d (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹ ^ (k' + 2)) u‖
        ≤ ((k' + 1 : ℕ) : ℝ) * |a₁| *
            ((Nat.ascFactorial (k' + 2) d : ℝ) * |a₁| ^ d * ω₀⁻¹ ^ (k' + 2 + d)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (((k' + 1 : ℕ) : ℝ) * (Nat.ascFactorial (k' + 2) d : ℝ)) *
            |a₁| ^ (d + 1) * ω₀⁻¹ ^ (k' + 1 + (d + 1)) := by ring
      _ = (Nat.ascFactorial (k' + 1) (d + 1) : ℝ) * |a₁| ^ (d + 1) *
            ω₀⁻¹ ^ (k' + 1 + (d + 1)) := by
          have hasc' : ((k' + 1 : ℕ) : ℝ) * (Nat.ascFactorial (k' + 2) d : ℝ) =
              (Nat.ascFactorial (k' + 1) (d + 1) : ℝ) := by
            exact_mod_cast mul_ascFactorial_succ (k' + 1) d
          rw [hasc']

private noncomputable def stepQuad (a₀ a₁ : ℝ) (φ : ℝ → ℂ) (s : ℝ) : ℂ :=
  -deriv (fun u ↦ φ u * (-Complex.I * ((a₀ + a₁ * u : ℝ) : ℂ)⁻¹)) s

private lemma intervalIntegral_stepQuad {a b a₀ t c₀ : ℝ} (_hab : a ≤ b)
    (hp : ∀ u ∈ Set.Ioo a b, a₀ + 2 * t * u ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Set.Ioo a b) :
    ∫ s in a..b, φ s * Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀)) =
      ∫ s in a..b, stepQuad a₀ (2 * t) φ s *
        Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀)) := by
  let q : ℝ → ℂ := fun u ↦ -Complex.I * ((a₀ + 2 * t * u : ℝ) : ℂ)⁻¹
  let ufun : ℝ → ℂ := fun u ↦ φ u * q u
  let vfun : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ↑(a₀ * u + t * u ^ 2 + c₀))
  have hufun_cd : ContDiff ℝ 1 ufun := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : u ∈ Set.Ioo a b
    · refine (hφ.contDiffAt).mul (contDiffAt_const.mul
        ((contDiffAt_ofReal_invAffine a₀ (2 * t) u (hp u hu)).of_le (by simp)))
    · have hu_ev : ufun =ᶠ[𝓝 u] 0 := by
        have hnot : u ∉ tsupport φ := fun h ↦ hu (hsupp h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with s hs
        simp [ufun, hs]
      exact contDiffAt_const.congr_of_eventuallyEq hu_ev
  have ha0 : ufun a = 0 := by
    have : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).1.ne rfl
    simp [ufun, this]
  have hb0 : ufun b = 0 := by
    have : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).2.ne rfl
    simp [ufun, this]
  have hu_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt ufun (deriv ufun s) s := fun s _ ↦
    (hufun_cd.differentiable (by decide) s).hasDerivAt
  have hv_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt vfun ((Complex.I * ((a₀ + 2 * t * s : ℝ) : ℂ)) * vfun s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ a₀ * z + t * z ^ 2 + c₀) (a₀ + 2 * t * s) s := by
      have ha : HasDerivAt (fun z : ℝ ↦ a₀ * z) a₀ s := by
        simpa using (hasDerivAt_id s).const_mul a₀
      have hb : HasDerivAt (fun z : ℝ ↦ t * z ^ 2) (2 * t * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul t using 1; ring
      simpa using (ha.add hb).add_const c₀
    have h2 := ((h1.ofReal_comp).const_mul Complex.I).cexp
    simpa [vfun, mul_comm] using h2
  have hv_cont : Continuous (fun s : ℝ ↦ (Complex.I * ((a₀ + 2 * t * s : ℝ) : ℂ)) * vfun s) := by
    dsimp only [vfun]
    refine (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).mul ?_
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_pow 2))).add continuous_const)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    ((hufun_cd.continuous_deriv (by decide)).intervalIntegrable a b)
    (hv_cont.intervalIntegrable a b)
  rw [ha0, hb0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hlhs : ∫ s in a..b, φ s * Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀)) =
      ∫ s in a..b, ufun s * ((Complex.I * ((a₀ + 2 * t * s : ℝ) : ℂ)) * vfun s) := by
    refine intervalIntegral.integral_congr fun s _hs ↦ ?_
    by_cases hs_mem : s ∈ Set.Ioo a b
    · have hne : ((a₀ + 2 * t * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp s hs_mem)
      dsimp only [ufun, q, vfun]
      calc φ s * Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀))
          = φ s * ((-Complex.I * Complex.I) *
              (((a₀ + 2 * t * s : ℝ) : ℂ)⁻¹ * ((a₀ + 2 * t * s : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀)) := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, inv_mul_cancel₀ hne, mul_one, mul_one]
        _ = φ s * (-Complex.I * ((a₀ + 2 * t * s : ℝ) : ℂ)⁻¹) *
              (Complex.I * ((a₀ + 2 * t * s : ℝ) : ℂ) *
                Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀))) := by ring
    · have h0 : φ s = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hs_mem (hsupp h)
      simp [ufun, h0]
  rw [hlhs, hibp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [stepQuad, ufun, q, vfun]; ring

private def stepQuadConst : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j + 1, k => stepQuadConst j k * ∑ i ∈ Finset.range (j + k + 2),
      ((j + k + 1).choose i : ℝ) * ((j + k + 1 - i).factorial : ℝ)

private lemma stepQuadConst_nonneg : ∀ j k : ℕ, 0 ≤ stepQuadConst j k
  | 0, _ => zero_le_one
  | j + 1, k => mul_nonneg (stepQuadConst_nonneg j k)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma stepQuad_bound_iter {a b a₀ a₁ ω₀ L' : ℝ} (hω₀ : 0 < ω₀) (hL' : 0 < L')
    (ha₁ : |a₁| ≤ ω₀ * L') (hp : ∀ u ∈ Set.Ioo a b, ω₀ ≤ |a₀ + a₁ * u|) :
    ∀ (j k : ℕ) (A : ℝ) (_hA : 0 ≤ A) (φ : ℝ → ℂ),
      ContDiff ℝ (j + k) φ → tsupport φ ⊆ Set.Ioo a b →
      (∀ r ≤ j + k, ∀ u ∈ Set.Ioo a b, ‖iteratedDeriv r φ u‖ ≤ A * L' ^ r) →
      ContDiff ℝ k ((stepQuad a₀ a₁)^[j] φ) ∧ tsupport ((stepQuad a₀ a₁)^[j] φ) ⊆ Set.Ioo a b ∧
        ∀ r ≤ k, ∀ u ∈ Set.Ioo a b,
          ‖iteratedDeriv r ((stepQuad a₀ a₁)^[j] φ) u‖ ≤
            stepQuadConst j k * A * (ω₀⁻¹ * L') ^ j * L' ^ r
  | 0, k, A, _, φ, hφ, hsupp, hbd =>
      ⟨by simpa using hφ, hsupp, fun r hr u hu ↦ by
        simpa [stepQuadConst] using hbd r (by simpa using hr) u hu⟩
  | j + 1, k, A, hA, φ, hφ, hsupp, hbd => by
    let M : ℕ := j + k
    let K₁ : ℝ := ∑ i ∈ Finset.range (M + 2),
      ((M + 1).choose i : ℝ) * ((M + 1 - i).factorial : ℝ)
    let q : ℝ → ℂ := fun u ↦ -Complex.I * ((a₀ + a₁ * u : ℝ) : ℂ)⁻¹
    let pq : ℝ → ℂ := fun u ↦ φ u * q u
    have hpq_cd : ContDiff ℝ (M + 1) pq := by
      rw [contDiff_iff_contDiffAt]; intro u
      by_cases hu : u ∈ Set.Ioo a b
      · have hu_r : a₀ + a₁ * u ≠ 0 := fun h0 ↦ by
          have := hp u hu; rw [h0, abs_zero] at this; linarith
        have hφ_m : ContDiff ℝ (M + 1) φ := by
          have heq : ((M : WithTop ℕ∞) + 1) = (j + 1 : ℕ) + (k : ℕ) := by
            dsimp [M]; push_cast; ring
          exact hφ.of_le (le_of_eq heq)
        refine (hφ_m.contDiffAt).mul
          (contDiffAt_const.mul ((contDiffAt_ofReal_invAffine a₀ a₁ u hu_r).of_le (by simp)))
      · have hu_ev : pq =ᶠ[𝓝 u] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hu (hsupp h))] with s hs
          simp [pq, hs]
        exact contDiffAt_const.congr_of_eventuallyEq hu_ev
    have hstep_cd : ContDiff ℝ M (stepQuad a₀ a₁ φ) := by
      change ContDiff ℝ M (fun u ↦ -deriv pq u)
      exact ((contDiff_succ_iff_deriv.mp hpq_cd).2.2).neg
    have hstep_supp : tsupport (stepQuad a₀ a₁ φ) ⊆ Set.Ioo a b := by
      refine (closure_minimal (fun u hu ↦ ?_) isClosed_closure).trans hsupp
      by_contra hnot; apply hu
      have hev : pq =ᶠ[𝓝 u] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with s hs; simp [pq, hs]
      dsimp only [stepQuad]; rw [hev.deriv_eq]; simp
    have hstep_bd : ∀ r ≤ M, ∀ u ∈ Set.Ioo a b,
        ‖iteratedDeriv r (stepQuad a₀ a₁ φ) u‖ ≤ (K₁ * A * (ω₀⁻¹ * L')) * L' ^ r := by
      intro r hr u hu
      have hu_r : a₀ + a₁ * u ≠ 0 := fun h0 ↦ by
        have := hp u hu; rw [h0, abs_zero] at this; linarith
      have hq_cd : ContDiffAt ℝ (r + 1) q u :=
        contDiffAt_const.mul ((contDiffAt_ofReal_invAffine a₀ a₁ u hu_r).of_le (by simp))
      have hφ_cdAt : ContDiffAt ℝ (r + 1) φ u := by
        have hle : ((r + 1 : ℕ) : WithTop ℕ∞) ≤ (j + 1 : ℕ) + (k : ℕ) := by
          have : r + 1 ≤ j + 1 + k := by dsimp [M] at hr; omega
          exact_mod_cast this
        exact (hφ.of_le hle).contDiffAt
      rw [show stepQuad a₀ a₁ φ = -deriv pq from rfl, iteratedDeriv_neg, norm_neg,
        ← iteratedDeriv_succ']
      rw [show pq = φ * q from rfl, iteratedDeriv_mul hφ_cdAt hq_cd]
      have hq_bd : ∀ d : ℕ, ‖iteratedDeriv d q u‖ ≤ (d.factorial : ℝ) * ω₀⁻¹ * L' ^ d := by
        intro d
        have hinv_cd : ContDiffAt ℝ d (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹) u :=
          (contDiffAt_ofReal_invAffine a₀ a₁ u hu_r).of_le (by simp)
        change ‖iteratedDeriv d ((-Complex.I) • fun s ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹) u‖ ≤ _
        rw [iteratedDeriv_const_smul hinv_cd, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I,
          one_mul]
        have hinv := invAffine_iteratedDeriv_bound hω₀ hp d 1 le_rfl u hu
        simp only [pow_one, ascFactorial_one] at hinv
        calc ‖iteratedDeriv d (fun s : ℝ ↦ ((a₀ + a₁ * s : ℝ) : ℂ)⁻¹) u‖
            ≤ (d.factorial : ℝ) * |a₁| ^ d * ω₀⁻¹ ^ (1 + d) := hinv
          _ = (d.factorial : ℝ) * ω₀⁻¹ * (|a₁| * ω₀⁻¹) ^ d := by
              rw [add_comm 1 d, pow_succ', mul_pow]; ring
          _ ≤ (d.factorial : ℝ) * ω₀⁻¹ * L' ^ d := by
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d)
                (by positivity)
              calc |a₁| * ω₀⁻¹ ≤ (ω₀ * L') * ω₀⁻¹ :=
                    mul_le_mul_of_nonneg_right ha₁ (inv_nonneg.mpr hω₀.le)
                _ = L' := by field_simp [hω₀.ne']
      calc ‖∑ i ∈ Finset.range (r + 2),
              ((r + 1).choose i : ℂ) * iteratedDeriv i φ u * iteratedDeriv (r + 1 - i) q u‖
          ≤ ∑ i ∈ Finset.range (r + 2),
              ‖((r + 1).choose i : ℂ) * iteratedDeriv i φ u * iteratedDeriv (r + 1 - i) q u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (r + 2),
              ((r + 1).choose i : ℝ) * (A * L' ^ i) *
                (((r + 1 - i).factorial : ℝ) * ω₀⁻¹ * L' ^ (r + 1 - i)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (hbd i (by omega) u hu) (Nat.cast_nonneg _)) (hq_bd (r + 1 - i))
              (norm_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.range (r + 2),
              ((r + 1).choose i : ℝ) * ((r + 1 - i).factorial : ℝ)) *
              A * (ω₀⁻¹ * L') * L' ^ r := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_le : i ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hexp : L' ^ i * L' ^ (r + 1 - i) = L' * L' ^ r := by
              rw [← pow_add, show i + (r + 1 - i) = r + 1 by omega, pow_succ']
            calc ((r + 1).choose i : ℝ) * (A * L' ^ i) *
                  (((r + 1 - i).factorial : ℝ) * ω₀⁻¹ * L' ^ (r + 1 - i))
                = ((r + 1).choose i : ℝ) * ((r + 1 - i).factorial : ℝ) * A * ω₀⁻¹ *
                    (L' ^ i * L' ^ (r + 1 - i)) := by ring
              _ = ((r + 1).choose i : ℝ) * ((r + 1 - i).factorial : ℝ) * A *
                    (ω₀⁻¹ * L') * L' ^ r := by rw [hexp]; ring
        _ ≤ K₁ * A * (ω₀⁻¹ * L') * L' ^ r := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ hA) (by positivity)) (pow_nonneg hL'.le r)
            have hchoose : ∀ i ∈ Finset.range (r + 2),
                ((r + 1).choose i * (r + 1 - i).factorial : ℝ) ≤
                  ((M + 1).choose i * (M + 1 - i).factorial : ℝ) := fun i hi ↦ by
              have hi' : i ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 : (r + 1).choose i * (r + 1 - i).factorial * i.factorial =
                  (r + 1).factorial := by
                calc (r + 1).choose i * (r + 1 - i).factorial * i.factorial
                    = (r + 1).choose i * i.factorial * (r + 1 - i).factorial := by ring
                  _ = (r + 1).factorial := Nat.choose_mul_factorial_mul_factorial hi'
              have h2 : (M + 1).choose i * (M + 1 - i).factorial * i.factorial =
                  (M + 1).factorial := by
                calc (M + 1).choose i * (M + 1 - i).factorial * i.factorial
                    = (M + 1).choose i * i.factorial * (M + 1 - i).factorial := by ring
                  _ = (M + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
              have hle_nat : (r + 1).choose i * (r + 1 - i).factorial ≤
                  (M + 1).choose i * (M + 1 - i).factorial :=
                Nat.le_of_mul_le_mul_right (by rw [h1, h2]; exact Nat.factorial_le (by omega))
                  (Nat.factorial_pos i)
              exact_mod_cast hle_nat
            refine (Finset.sum_le_sum hchoose).trans ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ by positivity
    have hrec := stepQuad_bound_iter hω₀ hL' ha₁ hp j k (K₁ * A * (ω₀⁻¹ * L'))
      (by positivity) (stepQuad a₀ a₁ φ) hstep_cd hstep_supp hstep_bd
    rw [Function.iterate_succ_apply]
    refine ⟨hrec.1, hrec.2.1, fun r hr u hu ↦ ?_⟩
    refine (hrec.2.2 r hr u hu).trans_eq ?_
    change _ = (stepQuadConst j k * K₁) * A * (ω₀⁻¹ * L') ^ (j + 1) * L' ^ r
    rw [pow_succ']; ring

private lemma intervalIntegral_stepQuad_iter {a b a₀ t c₀ : ℝ} (hab : a ≤ b)
    (hp : ∀ u ∈ Set.Ioo a b, a₀ + 2 * t * u ≠ 0) :
    ∀ (j : ℕ) (φ : ℝ → ℂ), ContDiff ℝ j φ → tsupport φ ⊆ Set.Ioo a b →
      (tsupport ((stepQuad a₀ (2 * t))^[j] φ) ⊆ Set.Ioo a b ∧
        ∫ s in a..b, φ s * Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀)) =
          ∫ s in a..b, ((stepQuad a₀ (2 * t))^[j] φ) s *
            Complex.exp (Complex.I * ↑(a₀ * s + t * s ^ 2 + c₀)))
  | 0, φ, _, hsupp => ⟨hsupp, rfl⟩
  | j + 1, φ, hφ, hsupp => by
    have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast Nat.le_add_left 1 j)
    have hcd : ContDiff ℝ j (stepQuad a₀ (2 * t) φ) := by
      let q : ℝ → ℂ := fun u ↦ -Complex.I * ((a₀ + 2 * t * u : ℝ) : ℂ)⁻¹
      let pq : ℝ → ℂ := fun u ↦ φ u * q u
      have hpq_cd : ContDiff ℝ (j + 1) pq := by
        rw [contDiff_iff_contDiffAt]; intro u
        by_cases hu : u ∈ Set.Ioo a b
        · refine (hφ.contDiffAt).mul (contDiffAt_const.mul
            ((contDiffAt_ofReal_invAffine a₀ (2 * t) u (hp u hu)).of_le (by simp)))
        · have hu_ev : pq =ᶠ[𝓝 u] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hu (hsupp h))] with s hs
            simp [pq, hs]
          exact contDiffAt_const.congr_of_eventuallyEq hu_ev
      change ContDiff ℝ j (fun u ↦ -deriv pq u)
      exact ((contDiff_succ_iff_deriv.mp hpq_cd).2.2).neg
    have hsupp1 : tsupport (stepQuad a₀ (2 * t) φ) ⊆ Set.Ioo a b := by
      refine (closure_minimal (fun u hu ↦ ?_) isClosed_closure).trans hsupp
      by_contra hnot; apply hu
      have hev : (fun s ↦ φ s * (-Complex.I * ((a₀ + 2 * t * s : ℝ) : ℂ)⁻¹)) =ᶠ[𝓝 u] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with s hs; simp [hs]
      dsimp only [stepQuad]; rw [hev.deriv_eq]; simp
    have ih := intervalIntegral_stepQuad_iter (c₀ := c₀) hab hp j (stepQuad a₀ (2 * t) φ) hcd hsupp1
    rw [Function.iterate_succ_apply]
    exact ⟨ih.1, (intervalIntegral_stepQuad hab hp h1 hsupp).trans ih.2⟩

/-- Rapid parabolic spacetime tube localization of the Schrödinger propagator of a single wave
packet: outside `schrodingerWaveTube n R δ θ v` for $\lvert t \rvert \le R$, the propagator decays
faster than any negative power of $R^\delta$. -/
theorem schrodingerWavePacket_tube_localization (n N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℂ) (θ v : Fin n → ℤ) (t : ℝ)
        (x : EuclideanSpace ℝ (Fin n)),
        t ∈ Set.Icc (-R) R → (x, t) ∉ schrodingerWaveTube n R δ θ v →
        ‖fourierDispersiveOp (fun r ↦ r ^ 2) t
            (schrodingerWavePacket R g θ v) x‖ ≤
          C * R ^ (-((N : ℝ) * δ)) * ‖schrodingerWavePacketCoeff R g θ v‖ := by
  classical
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun {R} hR g θ v t x _ hnot ↦ ?_⟩
    exfalso; apply hnot
    rw [mem_schrodingerWaveTube_iff]
    have hz : x - schrodingerSpatialCenter 0 R v + (2 * t) • schrodingerCapCenter 0 R θ = 0 :=
      Subsingleton.elim _ 0
    rw [hz, norm_zero]
    exact (Real.rpow_pos_of_pos (by linarith) _).le
  | succ m =>
    choose Ce hCe0 hCe_bd using fun k : Fin (N +
      1) ↦ schrodingerEnlargedBump1D_iteratedDeriv_bound k.1
    let Bemax : ℝ := 1 + ∑ k : Fin (N + 1), Ce k
    have hBemax_pos : 0 < Bemax := by
      have : 0 ≤ ∑ k : Fin (N + 1), Ce k := Finset.sum_nonneg fun k _ ↦ hCe0 k
      linarith
    have hBemax_bd : ∀ k, k ≤ N → ∀ (s : ℝ),
        ‖iteratedDeriv k schrodingerEnlargedBump1D s‖ ≤ Bemax := fun k hk s ↦
      (hCe_bd ⟨k, Nat.lt_succ_of_le hk⟩ s).trans (by
        have := Finset.single_le_sum (fun j _ ↦ hCe0 j) (Finset.mem_univ ⟨k, Nat.lt_succ_of_le hk⟩)
        linarith)
    let Cq : ℝ := stepQuadConst N 0
    have hCq0 : 0 ≤ Cq := stepQuadConst_nonneg N 0
    let C₁ : ℝ := (4 * Real.pi * Real.sqrt (m + 1)) ^ N
    let C₂ : ℝ := Cq * Bemax * (2 * Real.sqrt (m + 1) * (Real.pi⁻¹ + 4 * Real.sqrt (m + 1))) ^ N
    let C : ℝ := max 1 (max C₁ C₂)
    refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun {R} hR g θ v t x ht hnot ↦ ?_⟩
    have hR0 : 0 < R := by linarith
    have hδf := schrodingerCapScale_pos hR0
    have hR_pos : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR0 _
    let w : EuclideanSpace ℝ (Fin (m + 1)) :=
      x - schrodingerSpatialCenter (m + 1) R v + (2 * t) • schrodingerCapCenter (m + 1) R θ
    have hw_gt : R ^ (1 / 2 + δ) < ‖w‖ := not_le.mp (by
      simpa [mem_schrodingerWaveTube_iff, w] using hnot)
    -- Common formula for fourierDispersiveOp of schrodingerWavePacket
    let c₀ : ℝ := ⟪schrodingerSpatialCenter (m + 1) R v, schrodingerCapCenter (m + 1) R θ⟫_ℝ
    let F_int : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun ξ ↦
      (schrodingerEnlargedFreqCutoff (m + 1) R θ ξ : ℂ) *
        Complex.exp (Complex.I * ↑(⟪x - schrodingerSpatialCenter (m + 1) R v, ξ⟫_ℝ + t * ‖ξ‖ ^ 2))
    have hdisp_eq : fourierDispersiveOp (fun r ↦ r ^ 2) t
        (schrodingerWavePacket R g θ v) x =
        ((2 * Real.pi) ^ (m + 1) : ℝ)⁻¹ • (schrodingerWavePacketCoeff R g θ v *
          Complex.exp (Complex.I * ↑c₀) * ∫ ξ, F_int ξ) := by
      rw [fourierDispersiveOp_apply, ← integral_const_mul]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; rw [schrodingerWavePacket_apply]
      have hin : ⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2 - ⟪schrodingerSpatialCenter (m + 1) R v,
          ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ =
          c₀ + (⟪x - schrodingerSpatialCenter (m + 1) R v, ξ⟫_ℝ + t * ‖ξ‖ ^ 2) := by
        rw [inner_sub_right, inner_sub_left]; dsimp [c₀]; ring
      dsimp only [F_int]
      calc Complex.exp (Complex.I * ↑(⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2)) *
            (schrodingerWavePacketCoeff R g θ v *
              Complex.exp (-Complex.I * ↑⟪schrodingerSpatialCenter (m + 1) R v,
                ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ) *
              ↑(schrodingerEnlargedFreqCutoff (m + 1) R θ ξ))
          = schrodingerWavePacketCoeff R g θ v * ↑(schrodingerEnlargedFreqCutoff (m + 1) R θ ξ) *
              (Complex.exp (Complex.I * ↑(⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2)) *
                Complex.exp (Complex.I * ↑(-⟪schrodingerSpatialCenter (m + 1) R v,
                  ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ))) := by
            rw [Complex.ofReal_neg, mul_neg, neg_mul]; ring
        _ = schrodingerWavePacketCoeff R g θ v * Complex.exp (Complex.I * ↑c₀) *
              (↑(schrodingerEnlargedFreqCutoff (m + 1) R θ ξ) *
                Complex.exp (Complex.I * ↑(⟪x - schrodingerSpatialCenter (m + 1) R v, ξ⟫_ℝ +
                  t * ‖ξ‖ ^ 2))) := by
            rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, show (⟪x, ξ⟫_ℝ + t * ‖ξ‖ ^ 2) +
              (-⟪schrodingerSpatialCenter (m + 1) R v, ξ - schrodingerCapCenter (m + 1) R θ⟫_ℝ) =
              c₀ + (⟪x - schrodingerSpatialCenter (m + 1) R v, ξ⟫_ℝ + t * ‖ξ‖ ^ 2) by linarith]
            rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    let box : Set (EuclideanSpace ℝ (Fin (m + 1))) := schrodingerEnlargedCap (m + 1) R θ
    have hbox_meas : MeasurableSet box := by
      rw [show box = ⋂ i, (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ξ i) ⁻¹'
          Set.Icc (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
            (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R) from by
          ext ξ; simp only [box, mem_schrodingerEnlargedCap_iff, Set.mem_iInter,
            Set.mem_preimage, Set.mem_Icc, abs_le]
          refine forall_congr' fun i ↦ ⟨fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
    have hvol_box : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) box =
        ENNReal.ofReal ((2 * schrodingerCapScale R) ^ (m + 1)) := by
      let e := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
      rw [show box = e ⁻¹' Set.univ.pi (fun i ↦ Set.Icc
          (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
          (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R)) from by
          ext ξ; simp only [box, mem_schrodingerEnlargedCap_iff, Set.mem_preimage,
            Set.mem_univ_pi, Set.mem_Icc, abs_le, e,
            MeasurableEquiv.toLp_symm_apply]
          refine forall_congr' fun i ↦ ⟨fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
      change (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      have hlen : ∀ i : Fin (m + 1), (volume : Measure ℝ)
          (Set.Icc (schrodingerCapCenter (m + 1) R θ i - schrodingerCapScale R)
            (schrodingerCapCenter (m + 1) R θ i + schrodingerCapScale R)) =
          ENNReal.ofReal (2 * schrodingerCapScale R) := fun i ↦ by
        rw [Real.volume_Icc]; congr 1; ring
      simp_rw [hlen, Finset.prod_const, Finset.card_fin]
      exact (ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * schrodingerCapScale R) (m + 1)).symm
    have hF_triv : ‖∫ ξ, F_int ξ‖ ≤ (2 * schrodingerCapScale R) ^ (m + 1) := by
      have hvan : ∀ ξ ∉ box, F_int ξ = 0 := fun ξ hnot ↦ by
        dsimp only [F_int]
        rw [schrodingerEnlargedFreqCutoff_eq_zero_of_notMem hR0 hnot, Complex.ofReal_zero, zero_mul]
      have hbox_ind : Set.indicator box F_int = F_int := funext fun ξ ↦ by
        by_cases h : ξ ∈ box
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, hvan ξ h]
      have hbd1 : ∀ ξ ∈ box, ‖F_int ξ‖ ≤ 1 := fun ξ _ ↦ by
        dsimp only [F_int]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (schrodingerEnlargedFreqCutoff_nonneg θ ξ)]
        exact schrodingerEnlargedFreqCutoff_le_one θ ξ
      have hint_box : IntegrableOn F_int box := by
        have hF_cont : Continuous F_int :=
          (Complex.continuous_ofReal.comp
            (continuous_schrodingerEnlargedFreqCutoff (m + 1) R θ)).mul
            (Complex.continuous_exp.comp (by fun_prop))
        exact (hF_cont.integrable_of_hasCompactSupport (by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall (schrodingerCapCenter (m + 1) R θ)
              (Real.sqrt (m + 1) * schrodingerCapScale R)) fun ξ hξ ↦ ?_
          have hmem : ξ ∈ box := by
            by_contra hnot; exact hξ (hvan ξ hnot)
          rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) hδf.le), EuclideanSpace.norm_sq_eq, mul_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
          calc ∑ i : Fin (m + 1), ‖ξ i - schrodingerCapCenter (m + 1) R θ i‖ ^ 2
              ≤ ∑ _ : Fin (m + 1), (schrodingerCapScale R) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                  (mem_schrodingerEnlargedCap_iff.mp hmem i) 2
            _ = ((m : ℝ) + 1) * (schrodingerCapScale R) ^ 2 := by simp)).integrableOn
      have hbm : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) box < ⊤ := by
        rw [hvol_box]; exact ENNReal.ofReal_lt_top
      rw [← hbox_ind, integral_indicator hbox_meas]
      calc ‖∫ ξ in box, F_int ξ‖
          ≤ ∫ ξ in box, ‖F_int ξ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in box, (1 : ℝ) :=
            setIntegral_mono_on hint_box.norm (integrableOn_const hbm.ne) hbox_meas hbd1
        _ = (2 * schrodingerCapScale R) ^ (m + 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol_box,
              ENNReal.toReal_ofReal (by positivity)]
    have hscale_le : ((2 * Real.pi) ^ (m + 1))⁻¹ * (2 * schrodingerCapScale R) ^ (m + 1) ≤ 1 := by
      have h1 : (2 * Real.pi)⁻¹ * (2 * schrodingerCapScale R) = R ^ (-(1 / 2 : ℝ)) := by
        rw [schrodingerCapScale_apply]; field_simp [Real.pi_ne_zero]
      rw [← inv_pow, ← mul_pow, h1]
      exact pow_le_one₀ (Real.rpow_nonneg hR0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num))
    by_cases hw_small : ‖w‖ ≤ 4 * Real.pi * Real.sqrt (m + 1) * R ^ (1 / 2 : ℝ)
    · have hRδ_lt : R ^ δ < 4 * Real.pi * Real.sqrt (m + 1) := by
        have hlt : R ^ (1 / 2 : ℝ) * R ^ δ < R ^ (1 / 2 : ℝ) * (4 * Real.pi * Real.sqrt (m + 1)) :=
          by rw [← Real.rpow_add hR0, mul_comm (R ^ (1 / 2 : ℝ))]; exact hw_gt.trans_le hw_small
        exact lt_of_mul_lt_mul_left hlt hR_pos.le
      have h1_le : 1 ≤ C₁ * R ^ (-((N : ℝ) * δ)) := by
        have hpos : 0 < R ^ ((N : ℝ) * δ) := Real.rpow_pos_of_pos hR0 _
        rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, one_le_div hpos,
          mul_comm (N : ℝ) δ, Real.rpow_mul hR0.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hR0.le _) hRδ_lt.le N
      rw [hdisp_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ((2 * Real.pi) ^ (m + 1))⁻¹ * (‖schrodingerWavePacketCoeff R g θ v‖ * ‖∫ ξ, F_int ξ‖)
          ≤ ((2 * Real.pi) ^ (m + 1))⁻¹ *
              (‖schrodingerWavePacketCoeff R g θ v‖ * (2 * schrodingerCapScale R) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_triv (norm_nonneg _))
              (by positivity)
        _ = (((2 * Real.pi) ^ (m + 1))⁻¹ * (2 * schrodingerCapScale R) ^ (m + 1)) *
              ‖schrodingerWavePacketCoeff R g θ v‖ := by ring
        _ ≤ 1 * ‖schrodingerWavePacketCoeff R g θ v‖ :=
            mul_le_mul_of_nonneg_right hscale_le (norm_nonneg _)
        _ ≤ (C₁ * R ^ (-((N : ℝ) * δ))) * ‖schrodingerWavePacketCoeff R g θ v‖ :=
            mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)
        _ ≤ C * R ^ (-((N : ℝ) * δ)) * ‖schrodingerWavePacketCoeff R g θ v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((le_max_left C₁ C₂).trans (le_max_right _ _)) (by positivity)) (norm_nonneg _)
    -- Case 2: 4 * π * √(m+1) * R^(1/2) < ‖w‖
    push Not at hw_small
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : Fin (m + 1) ↦ |w i|)
      ⟨0, Finset.mem_univ _⟩
    have hnorm_w : ‖w‖ ≤ Real.sqrt (m + 1) * |w i₀| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
        EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
      calc ∑ i : Fin (m + 1), ‖w i‖ ^ 2
          ≤ ∑ _ : Fin (m + 1), |w i₀| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              (hi₀ j (Finset.mem_univ j)) 2
        _ = ((m : ℝ) + 1) * |w i₀| ^ 2 := by simp
    have hwi₀_pi : 4 * Real.pi * R ^ (1 / 2 : ℝ) < |w i₀| := by
      have hsq_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
      nlinarith [mul_lt_mul_of_pos_left hw_small hsq_pos]
    let ω₀ : ℝ := R ^ (1 / 2 + δ) / (2 * Real.sqrt (m + 1))
    have hω₀_pos : 0 < ω₀ := by positivity
    have hwi₀_ω₀ : 2 * ω₀ < |w i₀| := by
      dsimp [ω₀]
      have hsq_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
      calc 2 * (R ^ (1 / 2 + δ) / (2 * Real.sqrt (m + 1))) =
        R ^ (1 / 2 + δ) / Real.sqrt (m + 1) := by
            ring
        _ < ‖w‖ / Real.sqrt (m + 1) := div_lt_div_of_pos_right hw_gt hsq_pos
        _ ≤ |w i₀| := (div_le_iff₀ hsq_pos).mpr (by linarith)
    let a : ℝ := -schrodingerCapScale R
    let b : ℝ := schrodingerCapScale R
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hp_lb : ∀ u ∈ Set.Ioo a b, ω₀ ≤ |w i₀ + 2 * t * u| := fun u hu ↦ by
      have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
      have hu_abs : |u| ≤ schrodingerCapScale R := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
      have htu : |2 * t * u| ≤ 2 * Real.pi * R ^ (1 / 2 : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |t| * |u| ≤ 2 * R * schrodingerCapScale R :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht_abs two_pos.le) hu_abs (abs_nonneg _)
                (by positivity)
          _ = 2 * Real.pi * (R * R ^ (-(1 / 2 : ℝ))) := by rw [schrodingerCapScale_apply]; ring
          _ = 2 * Real.pi * R ^ (1 / 2 : ℝ) := by
              congr 1; nth_rw 1 [← Real.rpow_one R]
              rw [← Real.rpow_add hR0]; norm_num
      have htri : |w i₀| - |2 * t * u| ≤ |w i₀ + 2 * t * u| := by
        linarith [abs_sub_abs_le_abs_add (w i₀) (2 * t * u)]
      linarith
    let L' : ℝ := (Real.pi⁻¹ + 4 * Real.sqrt (m + 1)) * R ^ (1 / 2 : ℝ)
    have hL'_pos : 0 < L' := by positivity
    have ha₁ : |2 * t| ≤ ω₀ * L' := by
      have ht_abs : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
      have hRδ1 : 1 ≤ R ^ δ := Real.one_le_rpow hR hδ.le
      have hsq_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by positivity)
      calc |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * R := mul_le_mul_of_nonneg_left ht_abs two_pos.le
        _ ≤ 2 * R * R ^ δ := le_mul_of_one_le_right (by positivity) hRδ1
        _ = (R ^ (1 / 2 + δ) / (2 * Real.sqrt (m + 1))) *
              ((4 * Real.sqrt (m + 1)) * R ^ (1 / 2 : ℝ)) := by
            rw [Real.rpow_add hR0]; field_simp [hsq_pos.ne']
            ring_nf; rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
        _ ≤ ω₀ * L' := by
            refine mul_le_mul_of_nonneg_left ?_ hω₀_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hR_pos.le
            linarith [inv_nonneg.mpr Real.pi_pos.le]
    -- Slice F_int via center shift ξ = c_θ + z and piFinSuccAbove i₀
    let box' : Set (Fin m → ℝ) :=
      {y | ∀ j, y j ∈ Set.Icc (-schrodingerCapScale R) (schrodingerCapScale R)}
    have hbox'_meas : MeasurableSet box' := by
      rw [show box' = ⋂ j : Fin m, (fun y : Fin m → ℝ ↦ y j) ⁻¹'
          Set.Icc (-schrodingerCapScale R) (schrodingerCapScale R) from by
        ext y; simp only [Set.mem_iInter, Set.mem_preimage, box', Set.mem_ofPred_eq]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (measurable_pi_apply j)
    have hvol_box' : (volume : Measure (Fin m → ℝ)) box' =
        ENNReal.ofReal ((2 * schrodingerCapScale R) ^ m) := by
      rw [show box' = Set.univ.pi (fun _ ↦ Set.Icc (-schrodingerCapScale R) (schrodingerCapScale R))
          from by ext y; simp only [Set.mem_univ_pi, box', Set.mem_ofPred_eq]]
      change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      have hlen : (volume : Measure ℝ) (Set.Icc (-schrodingerCapScale R) (schrodingerCapScale R)) =
          ENNReal.ofReal (2 * schrodingerCapScale R) := by
        rw [Real.volume_Icc]; congr 1; ring
      simp_rw [hlen, Finset.prod_const, Finset.card_fin]
      exact (ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * schrodingerCapScale R) m).symm
    have h1D_bd : ∀ y ∈ box',
        ‖∫ u in a..b,
          (schrodingerEnlargedFreqCutoff (m + 1) R θ
            (schrodingerCapCenter (m + 1) R θ + WithLp.toLp 2 (Fin.insertNth i₀ u y)) : ℂ) *
          Complex.exp (Complex.I * ((w i₀ * u + t * u ^ 2 + 0 : ℝ) : ℂ))‖ ≤
          (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N := fun y _hy ↦ by
      let c_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀,
        schrodingerEnlargedBump1D (((WithLp.toLp 2 (Fin.insertNth i₀ 0 y) :
          EuclideanSpace ℝ (Fin (m + 1))) j) / schrodingerCapScale R)
      let φ : ℝ → ℂ := fun u ↦ (c_rest : ℂ) *
        (schrodingerEnlargedBump1D (u / schrodingerCapScale R) : ℂ)
      have hφ_eq : ∀ u : ℝ,
          (schrodingerEnlargedFreqCutoff (m + 1) R θ
            (schrodingerCapCenter (m + 1) R θ + WithLp.toLp 2 (Fin.insertNth i₀ u y)) : ℂ) =
          φ u := fun u ↦ by
        let zu : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.insertNth i₀ u y)
        change (schrodingerEnlargedFreqCutoff (m + 1) R θ
            (schrodingerCapCenter (m + 1) R θ + zu) : ℂ) = φ u
        dsimp only [φ, c_rest]
        rw [schrodingerEnlargedFreqCutoff_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : (schrodingerCapCenter (m + 1) R θ + zu) i₀ -
            schrodingerCapCenter (m + 1) R θ i₀ = u := by
          dsimp only [zu]
          simp only [PiLp.add_apply, add_sub_cancel_left, Fin.insertNth_apply_same]
        have hrest : ∀ j ∈ Finset.univ.erase i₀,
            (schrodingerCapCenter (m + 1) R θ + zu) j -
              schrodingerCapCenter (m + 1) R θ j =
            (WithLp.toLp 2 (Fin.insertNth i₀ 0 y) : EuclideanSpace ℝ (Fin (m + 1))) j :=
          fun j hj ↦ by
            have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
            dsimp only [zu]
            simp only [PiLp.add_apply, add_sub_cancel_left, Fin.insertNth_apply_succAbove]
        rw [h0, Finset.prod_congr rfl fun j hj ↦ by rw [hrest j hj], mul_comm, Complex.ofReal_mul]
      have hφ_cd : ContDiff ℝ N φ :=
        contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
          ((schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞))).comp
            (contDiff_id.div_const _))).of_le (by simp))
      have hφ_supp : tsupport φ ⊆ Set.Ioo a b := by
        refine Set.Subset.trans (closure_minimal (fun u hu ↦ ?_)
          (isClosed_Icc (a := -(7 / 8 : ℝ) * schrodingerCapScale R)
            (b := (7 / 8 : ℝ) * schrodingerCapScale R)))
          (Set.Icc_subset_Ioo (by dsimp [a]; linarith) (by dsimp [b]; linarith))
        by_contra hnot; apply hu
        have hb0 : schrodingerEnlargedBump1D (u / schrodingerCapScale R) = 0 := by
          by_contra hne
          have hm : u / schrodingerCapScale R ∈
              Function.support (schrodingerEnlargedBump1D : ℝ → ℝ) := hne
          rw [schrodingerEnlargedBump1D.support_eq, Metric.mem_ball, dist_zero_right,
            Real.norm_eq_abs, schrodingerEnlargedBump1D_rOut, abs_div, abs_of_pos hδf,
            div_lt_iff₀ hδf] at hm
          have hmem : u ∈ Set.Icc (-(7 / 8 : ℝ) * schrodingerCapScale R)
              ((7 / 8 : ℝ) * schrodingerCapScale R) := by
            have habs := abs_lt.mp hm
            exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
          exact hnot hmem
        dsimp only [φ]; rw [hb0, Complex.ofReal_zero, mul_zero]
      have hc_le : |c_rest| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ schrodingerEnlargedBump1D.nonneg)]
        exact real_prod_le_one_loc _ _ (fun _ _ ↦ schrodingerEnlargedBump1D.nonneg)
          fun _ _ ↦ schrodingerEnlargedBump1D.le_one
      have hφ_bd : ∀ r ≤ N, ∀ u ∈ Set.Ioo a b, ‖iteratedDeriv r φ u‖ ≤ Bemax * L' ^ r := by
        intro r hr u _
        have h1d_cd : ContDiff ℝ ∞ (fun s : ℝ ↦
            (schrodingerEnlargedBump1D (s / schrodingerCapScale R) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp
            ((schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.div_const _))
        rw [show φ = (c_rest : ℂ) • (fun s : ℝ ↦
            (schrodingerEnlargedBump1D (s / schrodingerCapScale R) : ℂ)) from rfl,
          iteratedDeriv_const_smul (h1d_cd.of_le (by simp)).contDiffAt, smul_eq_mul,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖iteratedDeriv r (fun s : ℝ ↦
            (schrodingerEnlargedBump1D (s / schrodingerCapScale R) : ℂ)) u‖ ≤
            Bemax * (schrodingerCapScale R)⁻¹ ^ r := by
          simpa [sub_zero] using iteratedDeriv_bump_affine_bound Bemax hBemax_pos.le
            (schrodingerEnlargedBump1D.contDiff (n := (⊤ : ℕ∞))) (hBemax_bd r hr) 0
            (schrodingerCapScale R) hδf u
        have hscale_le_L : (schrodingerCapScale R)⁻¹ ≤ L' := by
          rw [schrodingerCapScale_apply, mul_inv, Real.rpow_neg hR0.le, inv_inv]
          dsimp only [L']; nlinarith [Real.sqrt_nonneg (m + 1), hR_pos.le]
        calc |c_rest| * ‖iteratedDeriv r _ u‖
            ≤ 1 * (Bemax * (schrodingerCapScale R)⁻¹ ^ r) :=
              mul_le_mul hc_le h1 (norm_nonneg _) zero_le_one
          _ ≤ Bemax * L' ^ r := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale_le_L r)
                hBemax_pos.le
      have hiter_bd := stepQuad_bound_iter hω₀_pos hL'_pos ha₁ hp_lb N 0 Bemax hBemax_pos.le φ
        (by simpa using hφ_cd) hφ_supp (by simpa using hφ_bd)
      have hp_ne : ∀ u ∈ Set.Ioo a b, w i₀ + 2 * t * u ≠ 0 := fun u hu h0 ↦ by
        have := hp_lb u hu; rw [h0, abs_zero] at this; linarith
      have hibp := intervalIntegral_stepQuad_iter (c₀ := (0 : ℝ)) hab hp_ne N φ hφ_cd hφ_supp
      rw [show ∫ u in a..b, (schrodingerEnlargedFreqCutoff (m + 1) R θ _ : ℂ) * _ =
          ∫ u in a..b, φ u * Complex.exp (Complex.I * ((w i₀ * u + t * u ^ 2 + 0 : ℝ) : ℂ)) from
          intervalIntegral.integral_congr fun u _ ↦ by rw [hφ_eq u],
        hibp.2]
      calc ‖∫ u in a..b, ((stepQuad (w i₀) (2 * t))^[N] φ) u *
              Complex.exp (Complex.I * ((w i₀ * u + t * u ^ 2 + 0 : ℝ) : ℂ))‖
          ≤ ∫ u in a..b, ‖((stepQuad (w i₀) (2 * t))^[N] φ) u *
              Complex.exp (Complex.I * ((w i₀ * u + t * u ^ 2 + 0 : ℝ) : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ _ in a..b, Cq * Bemax * (ω₀⁻¹ * L') ^ N := by
            refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun u _hu ↦ ?_
            · exact ((hiter_bd.1.continuous.mul (Complex.continuous_exp.comp
                (by fun_prop))).norm).intervalIntegrable _ _
            · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
              by_cases huo : u ∈ Set.Ioo a b
              · simpa [Cq] using hiter_bd.2.2 0 le_rfl u huo
              · have h0 : ((stepQuad (w i₀) (2 * t))^[N] φ) u = 0 :=
                  image_eq_zero_of_notMem_tsupport fun hmem ↦ huo (hibp.1 hmem)
                rw [h0, norm_zero]; positivity
        _ = (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N := by
            rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 2 * schrodingerCapScale R
              from by dsimp [a, b]; ring]; ring
    -- Shift ξ = c_θ + z and integrate via Fubini
    let F_sh : EuclideanSpace ℝ (Fin (m + 1)) → ℂ :=
      fun z ↦ F_int (schrodingerCapCenter (m + 1) R θ + z)
    have hF_sh_eq : ∫ ξ, F_int ξ = ∫ z, F_sh z :=
      (integral_add_left_eq_self F_int (schrodingerCapCenter (m + 1) R θ)).symm
    have hF_sh_cont : Continuous F_sh := by
      dsimp only [F_sh, F_int]
      have hphase_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ⟪x - schrodingerSpatialCenter (m + 1) R v, ξ⟫_ℝ + t * ‖ξ‖ ^ 2) :=
        (continuous_const.inner continuous_id).add (continuous_const.mul (continuous_norm.pow 2))
      exact ((Complex.continuous_ofReal.comp
        (continuous_schrodingerEnlargedFreqCutoff (m + 1) R θ)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hphase_cont)))).comp
        (continuous_const.add continuous_id)
    have hF_sh_supp : HasCompactSupport F_sh := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 (Real.sqrt (m + 1) * schrodingerCapScale R)) fun z hz ↦ ?_
      have hmem : schrodingerCapCenter (m + 1) R θ + z ∈ box := by
        by_contra hnot; apply hz
        dsimp only [F_sh, F_int]
        rw [schrodingerEnlargedFreqCutoff_eq_zero_of_notMem hR0 hnot, Complex.ofReal_zero, zero_mul]
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hδf.le), EuclideanSpace.norm_sq_eq, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)]
      calc ∑ i : Fin (m + 1), ‖z i‖ ^ 2
          ≤ ∑ _ : Fin (m + 1), (schrodingerCapScale R) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := mem_schrodingerEnlargedCap_iff.mp hmem i
            simp only [PiLp.add_apply, add_sub_cancel_left] at hi
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = ((m : ℝ) + 1) * (schrodingerCapScale R) ^ 2 := by simp
    have hF_sh_int : Integrable F_sh volume := hF_sh_cont.integrable_of_hasCompactSupport hF_sh_supp
    have hF_sh_fubini : ∫ z, F_sh z =
        ∫ y : Fin m → ℝ, ∫ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y)) := by
      rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
        1))).symm.integral_comp'
        (g := fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ F_sh z)]
      dsimp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm.integral_comp'
        (g := fun x : Fin (m + 1) → ℝ ↦ F_sh (WithLp.toLp 2 x))]
      have hint_e : Integrable (fun x : Fin (m + 1) → ℝ ↦ F_sh (WithLp.toLp 2 x)) volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
          1))).symm.integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _) |>.mpr hF_sh_int
      have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
          F_sh (WithLp.toLp 2 (Fin.insertNth i₀ p.1 p.2))) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm.integrable_comp_emb
          (MeasurableEquiv.measurableEmbedding _) |>.mpr hint_e
      exact integral_prod_symm _ hint_p
    have hslice_sh : ∀ y : Fin m → ℝ,
        ‖∫ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y))‖ ≤
          if y ∈ box' then (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N else 0 :=
      fun y ↦ by
        by_cases hy : y ∈ box'
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
          let const_y : ℝ :=
            ⟪x - schrodingerSpatialCenter (m + 1) R v, schrodingerCapCenter (m + 1) R θ⟫_ℝ +
            t * ‖schrodingerCapCenter (m + 1) R θ‖ ^ 2 +
            ∑ j : Fin m, (w (i₀.succAbove j) * y j + t * y j ^ 2)
          have hphase_sh : ∀ u : ℝ,
              ⟪x - schrodingerSpatialCenter (m + 1) R v,
                schrodingerCapCenter (m + 1) R θ + WithLp.toLp 2 (Fin.insertNth i₀ u y)⟫_ℝ +
              t * ‖schrodingerCapCenter (m + 1) R θ + WithLp.toLp 2 (Fin.insertNth i₀ u y)‖ ^ 2 =
              const_y + (w i₀ * u + t * u ^ 2 + 0) := fun u ↦ by
            let zu : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.insertNth i₀ u y)
            have hnorm_sq : ‖schrodingerCapCenter (m + 1) R θ + zu‖ ^ 2 =
                ‖schrodingerCapCenter (m + 1) R θ‖ ^ 2 +
                2 * ⟪schrodingerCapCenter (m + 1) R θ, zu⟫_ℝ + ‖zu‖ ^ 2 := by
              rw [norm_add_sq_real]
            have hinner_w : ⟪x - schrodingerSpatialCenter (m + 1) R v, zu⟫_ℝ +
                t * (2 * ⟪schrodingerCapCenter (m + 1) R θ, zu⟫_ℝ) = ⟪w, zu⟫_ℝ := by
              rw [show w = (x - schrodingerSpatialCenter (m + 1) R v) +
                (2 * t) • schrodingerCapCenter (m + 1) R θ from rfl,
                inner_add_left, real_inner_smul_left]; ring
            change ⟪x - schrodingerSpatialCenter (m + 1) R v,
                schrodingerCapCenter (m + 1) R θ + zu⟫_ℝ +
              t * ‖schrodingerCapCenter (m + 1) R θ + zu‖ ^ 2 = _
            rw [inner_add_right, hnorm_sq, show t * (‖schrodingerCapCenter (m + 1) R θ‖ ^ 2 +
                2 * ⟪schrodingerCapCenter (m + 1) R θ, zu⟫_ℝ + ‖zu‖ ^ 2) =
                t * ‖schrodingerCapCenter (m + 1) R θ‖ ^ 2 +
                t * (2 * ⟪schrodingerCapCenter (m + 1) R θ, zu⟫_ℝ) + t * ‖zu‖ ^ 2 by ring]
            have hsum_w : ⟪w, zu⟫_ℝ + t * ‖zu‖ ^ 2 =
                (w i₀ * u + t * u ^ 2) + ∑ j : Fin m, (w (i₀.succAbove j) * y j + t * y j ^ 2) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq]
              simp only [star_trivial, Real.norm_eq_abs, sq_abs]
              rw [Fin.sum_univ_succAbove _ i₀, Fin.sum_univ_succAbove _ i₀, mul_add,
                Finset.mul_sum]
              rw [show zu.ofLp i₀ * w.ofLp i₀ +
                  ∑ i, zu.ofLp (i₀.succAbove i) * w.ofLp (i₀.succAbove i) +
                  (t * zu.ofLp i₀ ^ 2 + ∑ i, t * zu.ofLp (i₀.succAbove i) ^ 2) =
                  (zu.ofLp i₀ * w.ofLp i₀ + t * zu.ofLp i₀ ^ 2) +
                  (∑ i, zu.ofLp (i₀.succAbove i) * w.ofLp (i₀.succAbove i) +
                    ∑ i, t * zu.ofLp (i₀.succAbove i) ^ 2) from by ring,
                ← Finset.sum_add_distrib]
              dsimp only [zu]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun j _ ↦ by ring
            dsimp [const_y]; linarith [hinner_w, hsum_w]
          have hvan : ∀ u ∉ Set.Ioc a b,
              F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y)) = 0 := fun u hu ↦ by
            have hu_out : schrodingerEnlargedBump1D (u / schrodingerCapScale R) = 0 := by
              by_contra hne
              have hm : u / schrodingerCapScale R ∈
                  Function.support (schrodingerEnlargedBump1D : ℝ → ℝ) := hne
              rw [schrodingerEnlargedBump1D.support_eq, Metric.mem_ball, dist_zero_right,
                Real.norm_eq_abs, schrodingerEnlargedBump1D_rOut, abs_div, abs_of_pos hδf,
                div_lt_iff₀ hδf] at hm
              exact hu (by
                have habs := abs_lt.mp hm
                exact ⟨by dsimp [a]; linarith [habs.1], by dsimp [b]; linarith [habs.2]⟩)
            have hcut0 : schrodingerEnlargedFreqCutoff (m + 1) R θ
                (schrodingerCapCenter (m + 1) R θ + WithLp.toLp 2 (Fin.insertNth i₀ u y)) = 0 := by
              rw [schrodingerEnlargedFreqCutoff_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              simp only [PiLp.add_apply, add_sub_cancel_left, Fin.insertNth_apply_same]
              exact hu_out
            dsimp only [F_sh, F_int]; rw [hcut0, Complex.ofReal_zero, zero_mul]
          have hI_eq : ∫ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y)) =
              Complex.exp (Complex.I * ↑const_y) * ∫ u in a..b,
                (schrodingerEnlargedFreqCutoff (m + 1) R θ
                  (schrodingerCapCenter (m + 1) R θ + WithLp.toLp 2 (Fin.insertNth i₀ u y)) : ℂ) *
                Complex.exp (Complex.I * ((w i₀ * u + t * u ^ 2 + 0 : ℝ) : ℂ)) := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
              ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            dsimp only [F_sh, F_int]
            rw [hphase_sh u, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
          rw [hI_eq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact h1D_bd y hy
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
          have hzero : ∀ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y)) = 0 := fun u ↦ by
            have hnot_box : schrodingerCapCenter (m + 1) R θ +
                WithLp.toLp 2 (Fin.insertNth i₀ u y) ∉ box := fun hmem ↦ hy fun j ↦ by
              have hj := mem_schrodingerEnlargedCap_iff.mp hmem (i₀.succAbove j)
              simp only [PiLp.add_apply, add_sub_cancel_left,
                Fin.insertNth_apply_succAbove, abs_le] at hj
              exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
            dsimp only [F_sh, F_int]
            rw [schrodingerEnlargedFreqCutoff_eq_zero_of_notMem hR0 hnot_box,
              Complex.ofReal_zero, zero_mul]
          simp [hzero]
    have hF_bd : ‖∫ ξ, F_int ξ‖ ≤
        (2 * schrodingerCapScale R) ^ (m + 1) * Cq * Bemax * (ω₀⁻¹ * L') ^ N := by
      rw [hF_sh_eq, hF_sh_fubini]
      have hbox'_lt : (volume : Measure (Fin m → ℝ)) box' < ⊤ := by
        rw [hvol_box']; exact ENNReal.ofReal_lt_top
      have hint_y : Integrable (fun y : Fin m → ℝ ↦
          ∫ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y))) volume := by
        have hint_e : Integrable (fun x : Fin (m + 1) → ℝ ↦ F_sh (WithLp.toLp 2 x)) volume :=
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m +
            1))).symm.integrable_comp_emb
            (MeasurableEquiv.measurableEmbedding _) |>.mpr hF_sh_int
        have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
            F_sh (WithLp.toLp 2 (Fin.insertNth i₀ p.1 p.2))) volume :=
          (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm.integrable_comp_emb
            (MeasurableEquiv.measurableEmbedding _) |>.mpr hint_e
        exact hint_p.integral_prod_right
      have hint_ind : Integrable (fun y : Fin m → ℝ ↦
          if y ∈ box' then (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N else 0)
          volume := by
        rw [show (fun y : Fin m → ℝ ↦
            if y ∈ box' then (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N else 0) =
            box'.indicator (fun _ ↦
              (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N) from
          funext fun y ↦ by by_cases h : y ∈ box' <;> simp [h]]
        exact (integrableOn_const
          (C := 2 * schrodingerCapScale R * Cq * Bemax * (ω₀⁻¹ * L') ^ N)
          (hC := by finiteness) hbox'_lt.ne).integrable_indicator hbox'_meas
      calc ‖∫ y : Fin m → ℝ, ∫ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y))‖
          ≤ ∫ y : Fin m → ℝ, ‖∫ u : ℝ, F_sh (WithLp.toLp 2 (Fin.insertNth i₀ u y))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : Fin m → ℝ, if y ∈ box'
              then (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N else 0 :=
            integral_mono hint_y.norm hint_ind hslice_sh
        _ = (2 * schrodingerCapScale R) ^ m *
              ((2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N) := by
            rw [show (fun y : Fin m → ℝ ↦ if y ∈ box'
                then (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N else 0) =
                box'.indicator (fun _ ↦
                  (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N) from
                funext fun y ↦ by by_cases h : y ∈ box' <;> simp [h],
              integral_indicator hbox'_meas,
              show ∫ y in box', (2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N =
                (volume.real box') *
                  ((2 * schrodingerCapScale R) * Cq * Bemax * (ω₀⁻¹ * L') ^ N) from by
                rw [setIntegral_const, smul_eq_mul],
              Measure.real, hvol_box', ENNReal.toReal_ofReal (by positivity)]
        _ = (2 * schrodingerCapScale R) ^ (m + 1) * Cq * Bemax * (ω₀⁻¹ * L') ^ N := by
            rw [pow_succ]; ring
    have hωL_eq : ω₀⁻¹ * L' =
        (2 * Real.sqrt (m + 1) * (Real.pi⁻¹ + 4 * Real.sqrt (m + 1))) * R ^ (-δ) := by
      dsimp only [ω₀, L']
      have h1 : R ^ (1 / 2 : ℝ) / R ^ (1 / 2 + δ) = R ^ (-δ) := by
        rw [Real.rpow_add hR0, ← div_div, div_self hR_pos.ne', one_div, Real.rpow_neg hR0.le]
      calc (R ^ (1 / 2 + δ) / (2 * Real.sqrt (m + 1)))⁻¹ *
            ((Real.pi⁻¹ + 4 * Real.sqrt (m + 1)) * R ^ (1 / 2 : ℝ))
          = (2 * Real.sqrt (m + 1) * (Real.pi⁻¹ + 4 * Real.sqrt (m + 1))) *
              (R ^ (1 / 2 : ℝ) / R ^ (1 / 2 + δ)) := by
            have hsq : Real.sqrt (m + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsq]
        _ = _ := by rw [h1]
    have hrpow_N : (ω₀⁻¹ * L') ^ N =
        (2 * Real.sqrt (m + 1) * (Real.pi⁻¹ + 4 * Real.sqrt (m + 1))) ^ N *
          R ^ (-((N : ℝ) * δ)) := by
      rw [hωL_eq, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; ring_nf
    rw [hdisp_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ((2 * Real.pi) ^ (m + 1))⁻¹ * (‖schrodingerWavePacketCoeff R g θ v‖ * ‖∫ ξ, F_int ξ‖)
        ≤ ((2 * Real.pi) ^ (m + 1))⁻¹ * (‖schrodingerWavePacketCoeff R g θ v‖ *
            ((2 * schrodingerCapScale R) ^ (m + 1) * Cq * Bemax * (ω₀⁻¹ * L') ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_bd (norm_nonneg _))
            (by positivity)
      _ = (((2 * Real.pi) ^ (m + 1))⁻¹ * (2 * schrodingerCapScale R) ^ (m + 1)) *
            (Cq * Bemax * (ω₀⁻¹ * L') ^ N) * ‖schrodingerWavePacketCoeff R g θ v‖ := by ring
      _ ≤ 1 * (C₂ * R ^ (-((N : ℝ) * δ))) * ‖schrodingerWavePacketCoeff R g θ v‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hscale_le ?_ (by positivity) zero_le_one)
            (norm_nonneg _)
          rw [hrpow_N]; dsimp only [C₂]; ring_nf; rfl
      _ ≤ C * R ^ (-((N : ℝ) * δ)) * ‖schrodingerWavePacketCoeff R g θ v‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_right C₁ C₂).trans (le_max_right _ _)) (by positivity)) (norm_nonneg _)

end TubeLocalization


end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
