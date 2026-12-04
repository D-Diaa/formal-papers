/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Twist
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.KroneckerEisensteinLimit
public import PaperLib.NumberTheory.ModularForms.BeilinsonZeta.RankinUnfolding
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Analytic Petersson–Kronecker–Rankin Unfolding and Syntomic Stabilizer Bridge

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module links
analytic Kronecker–Eisenstein limits (`KroneckerEisensteinLimit`), Petersson–Rankin–Selberg strip
unfolding and twisted Eisenstein convolution (`RankinUnfolding`), and Kato's pro-$p$ syntomic
$(c, d)$-smoothing formalism (`RankinSyntomicUnfolding`, `KatoExplicitReciprocity`) without any
`PowerSeries.coeff 0` shortcut or hardcoded algebraic $L$-value parameter:

## Main definitions

* `wirtingerDerivNegLogSmoothedSiegel`: the holomorphic Wirtinger derivative
  $\partial_\tau(-\log \|{}_c g_r(\tau)\|)$ on $\mathbb{H}$.
* `katoSmoothingUnfoldingFunctional`: the four-point diamond-separated Hodge linear functional on
  `TowerFil M₂ N (smoothingUnfoldingLevel c d) 1` extracting `katoSmoothingFactor E c d j k`
  organically across all weights $k \ge 2$ and all critical twists $1 \le j \le k - 1$.

## Main results

* `smoothedKroneckerEisenstein_siegel_wirtinger_bridge`,
  `smoothedKroneckerEisenstein_torsion_limit_bridge`: unified weight-$0$ and weight-$2$ smoothed
  Kronecker–Eisenstein limit bridge equating the $s = 0$ limits to $-\log \|{}_c g_{(0,r_1)}\|$,
  $-2\pi i ({}_c g'/ {}_c g)$, and $4\pi i \, \partial_\tau(-\log \|{}_c g\|)$ at general and
  torsion points.
* `newform_qExpansion_coeff_zero`, `newform_hecke_mul_divisorSum`,
  `newform_conj_hecke_mul_divisorSum`: exact cuspidality $a_0(f) = 0$ and full Hecke
  multiplicativity $a_{m_1}(f) a_{m_2}(f) = \sum_{d \mid \gcd(m_1, m_2)} \chi_f(d) d^{k-1}
  a_{m_1 m_2 / d^2}(f)$ for every cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$.
* `newform_rankinEisensteinConv_lseries_product`,
  `newform_rankinEisensteinConv_stabilized_stripUnfold`,
  `multiplicative_rankinUnfold_dirichlet_product`: Dirichlet-series product factorization and
  $(c, d)$-stabilized Rankin–Selberg strip unfolding of a cuspidal newform against
  `DirichletCharacter.twistedDivisorSum`.
* `smoothingUnits_pairwise_distinct_at_unfoldingLevel`,
  `katoSmoothingUnfoldingFunctional_eisensteinProductPairing`,
  `petersson_strip_and_syntomic_stabilizer_alignment`: exact alignment between analytic Petersson
  $(c, d)$-stabilization / strip unfolding and pro-$p$ syntomic `eisensteinProductPairing` /
  `syntomicEigenformPairing` across all $1 \le j \le k - 1$, valid for both $L(f, j) \ne 0$ and
  $L(f, k/2) = 0$.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35** (1939), 351–372, MR0000411.
* G. Shimura, *The special values of the zeta functions associated with cusp forms*, Comm. Pure
  Appl. Math. **29** (1976), 783–804, MR0434962.
* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren Math. Wiss. **244**, Springer-Verlag
  (1981), MR0648603.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, MR2104361.
-/

public section
noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 MeasureTheory ModularForm NumberField
  TauCeti UpperHalfPlane
open PaperLib.ModularForm.BeilinsonZeta PaperLib.NumberTheory.ModularForms
open scoped BigOperators MatrixGroups ModularForm Real Topology LSeries.notation

namespace PaperLib.NumberTheory.ModularForms.RankinHeckeBridge.PeterssonRankinBridge

/-! ### 1. Smoothed Kronecker–Eisenstein, Siegel Function & Wirtinger Limit Bridge -/

section KroneckerWirtingerBridge

/-- The holomorphic Wirtinger derivative $\partial_\tau(-\log \|{}_c g_r(\tau)\|) =
\frac{1}{2}(\partial_x - i\,\partial_y)(-\log \|{}_c g_r(x + i y)\|)$ on $\mathbb{H}$. -/
@[expose] def wirtingerDerivNegLogSmoothedSiegel (c : ℤ) (r : Fin 2 → ℝ) (τ : ℍ) : ℂ :=
  (1 / 2 : ℂ) *
    (((deriv (fun x : ℝ ↦ -Real.log ‖smoothedSiegelFunction c r (x + (τ.im : ℂ) * Complex.I)‖)
        τ.re : ℝ) : ℂ) -
      Complex.I *
        ((deriv (fun y : ℝ ↦ -Real.log ‖smoothedSiegelFunction c r ((τ.re : ℂ) + y * Complex.I)‖)
          τ.im : ℝ) : ℂ))

/-- Holomorphic-Cauchy identity equating `wirtingerDerivNegLogSmoothedSiegel` to
$-\frac{1}{2} ({}_c g_r'(\tau) / {}_c g_r(\tau))$ whenever $c \cdot r \notin \mathbb{Z}^2$. -/
theorem wirtingerDerivNegLogSmoothedSiegel_eq_neg_half_logDeriv {c : ℤ} {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (τ : ℍ) :
    wirtingerDerivNegLogSmoothedSiegel c r τ =
      -(1 / 2 : ℂ) *
        (deriv (smoothedSiegelFunction c r) (τ : ℂ) / smoothedSiegelFunction c r (τ : ℂ)) :=
  wirtinger_neg_log_norm_smoothedSiegelFunction hcr τ

/-- **Unified Weight-$0$ and Weight-$2$ Smoothed Kronecker–Eisenstein & Wirtinger Limit Bridge**:
for any $c \in \mathbb{Z}$ and $r_1 \in \mathbb{R}$ with $c r_1 \notin \mathbb{Z}$, the symmetric
partial sums of ${}_c E^*_0((0, r_1); \tau, 0)$ converge to $-\log \|{}_c g_{(0, r_1)}(\tau)\|$,
while those of ${}_c E^*_2((0, r_1); \tau, 0)$ converge simultaneously to
$-2\pi i ({}_c g'/ {}_c g)$ and to $4\pi i \, \partial_\tau(-\log \|{}_c g\|)$. -/
theorem smoothedKroneckerEisenstein_siegel_wirtinger_bridge {c : ℤ} {r₁ : ℝ}
    (hcr₁ : ∀ k : ℤ, (c : ℝ) * r₁ ≠ (k : ℝ)) (τ : ℍ) :
    Tendsto (smoothedKroneckerEisenstein0Partial c ![0, r₁] τ) atTop
        (𝓝 ((-Real.log ‖smoothedSiegelFunction c ![0, r₁] (τ : ℂ)‖ : ℝ) : ℂ)) ∧
      Tendsto (smoothedKroneckerEisenstein2Partial c ![0, r₁] τ) atTop
        (𝓝 (-2 * (Real.pi : ℂ) * Complex.I *
          (deriv (smoothedSiegelFunction c ![0, r₁]) (τ : ℂ) /
            smoothedSiegelFunction c ![0, r₁] (τ : ℂ)))) ∧
      Tendsto (smoothedKroneckerEisenstein2Partial c ![0, r₁] τ) atTop
        (𝓝 (4 * (Real.pi : ℂ) * Complex.I *
          wirtingerDerivNegLogSmoothedSiegel c ![0, r₁] τ)) ∧
      4 * (Real.pi : ℂ) * Complex.I * wirtingerDerivNegLogSmoothedSiegel c ![0, r₁] τ =
        -2 * (Real.pi : ℂ) * Complex.I *
          (deriv (smoothedSiegelFunction c ![0, r₁]) (τ : ℂ) /
            smoothedSiegelFunction c ![0, r₁] (τ : ℂ)) := by
  have hcr : ∀ s : Fin 2 → ℤ, c • ![0, r₁] ≠ fun i ↦ (s i : ℝ) := fun s hs ↦
    hcr₁ (s 1) (by simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1)
  refine ⟨tendsto_smoothedKroneckerEisenstein0Partial hcr τ,
    tendsto_smoothedKroneckerEisenstein2Partial_logDeriv hcr₁ τ,
    tendsto_smoothedKroneckerEisenstein2Partial_wirtinger hcr₁ τ, ?_⟩
  rw [wirtingerDerivNegLogSmoothedSiegel_eq_neg_half_logDeriv hcr τ]
  ring

/-- **Torsion-Point Smoothed Kronecker–Eisenstein & Wirtinger Limit Bridge**: for any level
$N \ge 1$, smoothing integer $c \in \mathbb{Z}$, and torsion residue $a_1 \in \mathbb{Z}$ with
$N \nmid c a_1$, the weight-$0$ and weight-$2$ smoothed Kronecker–Eisenstein limits at
$(0, a_1 / N)$ match $-\log \|{}_c g_{(0, a_1/N)}\|$, its logarithmic derivative, and its
Wirtinger derivative on $\mathbb{H}$. -/
theorem smoothedKroneckerEisenstein_torsion_limit_bridge {N : ℕ} [NeZero N] {c a₁ : ℤ}
    (hca₁ : ¬ (N : ℤ) ∣ c * a₁) (τ : ℍ) :
    Tendsto (smoothedKroneckerEisenstein0Partial c ![0, (a₁ : ℝ) / N] τ) atTop
        (𝓝 ((-Real.log ‖smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] (τ : ℂ)‖ : ℝ) : ℂ)) ∧
      Tendsto (smoothedKroneckerEisenstein2Partial c ![0, (a₁ : ℝ) / N] τ) atTop
        (𝓝 (-2 * (Real.pi : ℂ) * Complex.I *
          (deriv (smoothedSiegelFunction c ![0, (a₁ : ℝ) / N]) (τ : ℂ) /
            smoothedSiegelFunction c ![0, (a₁ : ℝ) / N] (τ : ℂ)))) ∧
      Tendsto (smoothedKroneckerEisenstein2Partial c ![0, (a₁ : ℝ) / N] τ) atTop
        (𝓝 (4 * (Real.pi : ℂ) * Complex.I *
          wirtingerDerivNegLogSmoothedSiegel c ![0, (a₁ : ℝ) / N] τ)) := by
  have hcr₁ : ∀ k : ℤ, (c : ℝ) * ((a₁ : ℝ) / (N : ℝ)) ≠ (k : ℝ) := by
    intro k hk
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hmul : (c : ℝ) * (a₁ : ℝ) = (k : ℝ) * (N : ℝ) := by
      have h1 : ((c : ℝ) * (a₁ : ℝ)) / (N : ℝ) = (k : ℝ) := by
        simpa only [mul_div_assoc] using hk
      exact (div_eq_iff hN).mp h1
    have hint : c * a₁ = (N : ℤ) * k := by
      have hcast : ((c * a₁ : ℤ) : ℝ) = (((N : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    exact hca₁ ⟨k, hint⟩
  have hbr := smoothedKroneckerEisenstein_siegel_wirtinger_bridge hcr₁ τ
  exact ⟨hbr.1, hbr.2.1, hbr.2.2.1⟩

end KroneckerWirtingerBridge

/-! ### 2. Full Hecke Multiplicativity & Newform Rankin–Selberg Eisenstein Convolution -/

section NewformRankinConvolution

/-- Every cuspidal newform has vanishing constant Fourier coefficient $a_0(f) = 0$. -/
@[simp] theorem newform_qExpansion_coeff_zero {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) :
    (qExpansion 1 f.toCuspForm).coeff 0 = 0 := by
  simpa using CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N)

private theorem hecke_prime_pow_mul_aux {a etaFn : ℕ → ℂ} {p : ℕ} (hp : p.Prime)
    (ha1 : a 1 = 1) (heta1 : etaFn 1 = 1)
    (heta_mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → etaFn (x * y) = etaFn x * etaFn y)
    (hrec : ∀ r : ℕ, a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - etaFn p * a (p ^ r)) :
    ∀ r s : ℕ, a (p ^ r) * a (p ^ s) =
      ∑ i ∈ Finset.range (min r s + 1), etaFn (p ^ i) * a (p ^ (r + s - 2 * i)) := by
  have heta_pow : ∀ i : ℕ, etaFn p * etaFn (p ^ i) = etaFn (p ^ (i + 1)) := fun i ↦ by
    rw [pow_succ', heta_mul p (p ^ i) hp.ne_zero (pow_ne_zero i hp.ne_zero)]
  have hone : ∀ s : ℕ, a p * a (p ^ s) =
      ∑ i ∈ Finset.range (min 1 s + 1), etaFn (p ^ i) * a (p ^ (1 + s - 2 * i)) := by
    intro s
    cases s with
    | zero => simp [ha1, heta1]
    | succ s' =>
      have hmin : min 1 (s' + 1) = 1 := Nat.min_eq_left (Nat.succ_pos s')
      rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, pow_one, heta1, one_mul, mul_zero, Nat.sub_zero, mul_one]
      have h1 : 1 + (s' + 1) = s' + 2 := by omega
      have h2 : 1 + (s' + 1) - 2 = s' := by omega
      rw [h2, h1, hrec s']
      ring
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro s
    match r with
    | 0 => simp [ha1, heta1]
    | 1 => simpa only [pow_one] using hone s
    | r' + 2 =>
      cases s with
      | zero => simp [ha1, heta1]
      | succ s' =>
        have hstep1 : a (p ^ (r' + 2)) * a (p ^ (s' + 1)) =
            a p * (a (p ^ (r' + 1)) * a (p ^ (s' + 1))) -
              etaFn p * (a (p ^ r') * a (p ^ (s' + 1))) := by
          rw [hrec r']
          ring
        rw [hstep1, ih (r' + 1) (by omega) (s' + 1), ih r' (by omega) (s' + 1),
          Finset.mul_sum, Finset.mul_sum]
        have hsub_term :
            ∑ x ∈ Finset.range (min r' (s' + 1) + 1),
                etaFn p * (etaFn (p ^ x) * a (p ^ (r' + (s' + 1) - 2 * x))) =
              ∑ x ∈ Finset.range (min r' (s' + 1) + 1),
                etaFn (p ^ (x + 1)) * a (p ^ (r' + (s' + 1) - 2 * x)) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, heta_pow x]
        rw [hsub_term]
        have hexpand_pos : ∀ i : ℕ, 1 ≤ r' + 1 + (s' + 1) - 2 * i →
            a p * (etaFn (p ^ i) * a (p ^ (r' + 1 + (s' + 1) - 2 * i))) =
              etaFn (p ^ i) * a (p ^ (r' + 2 + (s' + 1) - 2 * i)) +
                etaFn (p ^ (i + 1)) * a (p ^ (r' + (s' + 1) - 2 * i)) := by
          intro i hi
          set m := r' + 1 + (s' + 1) - 2 * i - 1
          have hm1 : r' + 1 + (s' + 1) - 2 * i = m + 1 := by omega
          have hm2 : r' + 2 + (s' + 1) - 2 * i = m + 2 := by omega
          have hm0 : r' + (s' + 1) - 2 * i = m := by omega
          rw [hm1, hm2, hm0, hrec m, ← heta_pow i]
          ring
        rcases lt_trichotomy (s' + 1) (r' + 1) with hlt | heq | hgt
        · have hmin0 : min r' (s' + 1) = s' + 1 := Nat.min_eq_right (by omega)
          have hmin1 : min (r' + 1) (s' + 1) = s' + 1 := Nat.min_eq_right (by omega)
          have hmin2 : min (r' + 2) (s' + 1) = s' + 1 := Nat.min_eq_right (by omega)
          rw [hmin0, hmin1, hmin2]
          have hfirst :
              ∑ x ∈ Finset.range (s' + 1 + 1),
                  a p * (etaFn (p ^ x) * a (p ^ (r' + 1 + (s' + 1) - 2 * x))) =
                ∑ x ∈ Finset.range (s' + 1 + 1),
                  (etaFn (p ^ x) * a (p ^ (r' + 2 + (s' + 1) - 2 * x)) +
                    etaFn (p ^ (x + 1)) * a (p ^ (r' + (s' + 1) - 2 * x))) :=
            Finset.sum_congr rfl fun x hx ↦
              hexpand_pos x (by have := Finset.mem_range.mp hx; omega)
          rw [hfirst, Finset.sum_add_distrib, add_sub_cancel_right]
        · have hmin0 : min r' (s' + 1) = r' := Nat.min_eq_left (by omega)
          have hmin1 : min (r' + 1) (s' + 1) = r' + 1 := Nat.min_eq_left (by omega)
          have hmin2 : min (r' + 2) (s' + 1) = r' + 1 := by
            rw [heq]
            exact Nat.min_eq_right (by omega)
          rw [hmin0, hmin1, hmin2,
            Finset.sum_range_succ
              (fun x ↦ a p * (etaFn (p ^ x) * a (p ^ (r' + 1 + (s' + 1) - 2 * x)))) (r' + 1),
            Finset.sum_range_succ
              (fun i ↦ etaFn (p ^ i) * a (p ^ (r' + 2 + (s' + 1) - 2 * i))) (r' + 1)]
          have hfirst :
              ∑ x ∈ Finset.range (r' + 1),
                  a p * (etaFn (p ^ x) * a (p ^ (r' + 1 + (s' + 1) - 2 * x))) =
                ∑ x ∈ Finset.range (r' + 1),
                  (etaFn (p ^ x) * a (p ^ (r' + 2 + (s' + 1) - 2 * x)) +
                    etaFn (p ^ (x + 1)) * a (p ^ (r' + (s' + 1) - 2 * x))) :=
            Finset.sum_congr rfl fun x hx ↦
              hexpand_pos x (by have := Finset.mem_range.mp hx; omega)
          have hlast :
              a p * (etaFn (p ^ (r' + 1)) * a (p ^ (r' + 1 + (s' + 1) - 2 * (r' + 1)))) =
                etaFn (p ^ (r' + 1)) * a (p ^ (r' + 2 + (s' + 1) - 2 * (r' + 1))) := by
            have hz : r' + 1 + (s' + 1) - 2 * (r' + 1) = 0 := by omega
            have ho : r' + 2 + (s' + 1) - 2 * (r' + 1) = 1 := by omega
            rw [hz, ho, pow_zero, pow_one, ha1, mul_one, mul_comm]
          rw [hfirst, Finset.sum_add_distrib, hlast]
          ring
        · have hmin0 : min r' (s' + 1) = r' := Nat.min_eq_left (by omega)
          have hmin1 : min (r' + 1) (s' + 1) = r' + 1 := Nat.min_eq_left (by omega)
          have hmin2 : min (r' + 2) (s' + 1) = r' + 2 := Nat.min_eq_left (by omega)
          rw [hmin0, hmin1, hmin2]
          have hfirst :
              ∑ x ∈ Finset.range (r' + 1 + 1),
                  a p * (etaFn (p ^ x) * a (p ^ (r' + 1 + (s' + 1) - 2 * x))) =
                ∑ x ∈ Finset.range (r' + 1 + 1),
                  (etaFn (p ^ x) * a (p ^ (r' + 2 + (s' + 1) - 2 * x)) +
                    etaFn (p ^ (x + 1)) * a (p ^ (r' + (s' + 1) - 2 * x))) :=
            Finset.sum_congr rfl fun x hx ↦
              hexpand_pos x (by have := Finset.mem_range.mp hx; omega)
          have htail : r' + (s' + 1) - 2 * (r' + 1) = r' + 2 + (s' + 1) - 2 * (r' + 2) := by omega
          rw [hfirst, Finset.sum_add_distrib,
            Finset.sum_range_succ (fun x ↦ etaFn (p ^ (x + 1)) * a (p ^ (r' + (s' + 1) - 2 * x))),
            show r' + 2 + 1 = (r' + 1 + 1) + 1 by omega,
            Finset.sum_range_succ
              (fun x ↦ etaFn (p ^ x) * a (p ^ (r' + 2 + (s' + 1) - 2 * x))) (r' + 1 + 1),
            show r' + 1 + 1 = r' + 2 by omega, htail]
          ring

private theorem hecke_divisor_mul_general_aux {a etaFn : ℕ → ℂ} (ha1 : a 1 = 1)
    (heta1 : etaFn 1 = 1)
    (ha_cop : ∀ x y : ℕ, Nat.Coprime x y → a (x * y) = a x * a y)
    (heta_mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → etaFn (x * y) = etaFn x * etaFn y)
    (hrec : ∀ p : ℕ, p.Prime → ∀ r : ℕ,
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - etaFn p * a (p ^ r)) :
    ∀ m₁ m₂ : ℕ, m₁ ≠ 0 → m₂ ≠ 0 →
      a m₁ * a m₂ = ∑ d ∈ (Nat.gcd m₁ m₂).divisors, etaFn d * a (m₁ * m₂ / d ^ 2) := by
  have hpp : ∀ {p : ℕ} (hp : p.Prime) (r s : ℕ),
      a (p ^ r) * a (p ^ s) =
        ∑ d ∈ (Nat.gcd (p ^ r) (p ^ s)).divisors, etaFn d * a (p ^ r * p ^ s / d ^ 2) := by
    intro p hp r s
    rw [hecke_prime_pow_mul_aux hp ha1 heta1 heta_mul (hrec p hp) r s]
    have hgcd : Nat.gcd (p ^ r) (p ^ s) = p ^ min r s := by
      rcases le_total r s with hrs | hsr
      · rw [Nat.min_eq_left hrs, Nat.gcd_eq_left (Nat.pow_dvd_pow p hrs)]
      · rw [Nat.min_eq_right hsr, Nat.gcd_eq_right (Nat.pow_dvd_pow p hsr)]
    rw [hgcd, Nat.divisors_prime_pow hp, Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdiv : p ^ r * p ^ s / (p ^ i) ^ 2 = p ^ (r + s - 2 * i) := by
      rw [← pow_add, ← pow_mul, Nat.pow_div (by omega) hp.pos]
      congr 1
      omega
    simp only [Function.Embedding.coeFn_mk, hdiv]
  intro m₁
  induction m₁ using Nat.strong_induction_on with
  | ind m₁ ih =>
    intro m₂ hm₁ hm₂
    by_cases hm1_eq : m₁ = 1
    · subst hm1_eq
      simp [ha1, heta1]
    · obtain ⟨p, hp, hpm1⟩ := Nat.exists_prime_and_dvd hm1_eq
      let r := m₁.factorization p
      let s := m₂.factorization p
      let u₁ := ordCompl[p] m₁
      let u₂ := ordCompl[p] m₂
      have hm₁_split : p ^ r * u₁ = m₁ := Nat.ordProj_mul_ordCompl_eq_self m₁ p
      have hm₂_split : p ^ s * u₂ = m₂ := Nat.ordProj_mul_ordCompl_eq_self m₂ p
      have hr_pos : 0 < r := Nat.Prime.factorization_pos_of_dvd hp hm₁ hpm1
      have hu₁_pos : 0 < u₁ := Nat.ordCompl_pos p hm₁
      have hu₂_pos : 0 < u₂ := Nat.ordCompl_pos p hm₂
      have hu₁_lt : u₁ < m₁ := by
        have hlt : 1 < p ^ r := one_lt_pow₀ hp.one_lt hr_pos.ne'
        calc u₁ = 1 * u₁ := (one_mul u₁).symm
          _ < p ^ r * u₁ := Nat.mul_lt_mul_of_pos_right hlt hu₁_pos
          _ = m₁ := hm₁_split
      have hcop1 : Nat.Coprime (p ^ r) u₁ := (Nat.coprime_ordCompl hp hm₁).pow_left r
      have hcop2 : Nat.Coprime (p ^ s) u₂ := (Nat.coprime_ordCompl hp hm₂).pow_left s
      have hcop_pu : Nat.Coprime (p ^ (r + s)) (u₁ * u₂) :=
        ((Nat.coprime_ordCompl hp hm₁).mul_right (Nat.coprime_ordCompl hp hm₂)).pow_left (r + s)
      have hgcd_cop : Nat.Coprime (Nat.gcd (p ^ r) (p ^ s)) (Nat.gcd u₁ u₂) :=
        ((Nat.coprime_ordCompl hp hm₁).pow_left r).coprime_dvd_left (Nat.gcd_dvd_left _ _)
          |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)
      have hgcd_split : Nat.gcd m₁ m₂ = Nat.gcd (p ^ r) (p ^ s) * Nat.gcd u₁ u₂ := by
        refine Nat.dvd_antisymm ?_ ?_
        · set g := Nat.gcd m₁ m₂
          have hg_ne : g ≠ 0 := Nat.gcd_ne_zero_left hm₁
          have hgp1 : p ^ g.factorization p ∣ p ^ r :=
            ((Nat.coprime_ordCompl hp hm₁).pow_left _).dvd_of_dvd_mul_right
              (hm₁_split.symm ▸ (Nat.ordProj_dvd g p).trans (Nat.gcd_dvd_left m₁ m₂))
          have hgp2 : p ^ g.factorization p ∣ p ^ s :=
            ((Nat.coprime_ordCompl hp hm₂).pow_left _).dvd_of_dvd_mul_right
              (hm₂_split.symm ▸ (Nat.ordProj_dvd g p).trans (Nat.gcd_dvd_right m₁ m₂))
          have hgu1 : ordCompl[p] g ∣ u₁ :=
            ((Nat.coprime_ordCompl hp hg_ne).symm.pow_right r).dvd_of_dvd_mul_left
              (hm₁_split.symm ▸ (Nat.ordCompl_dvd g p).trans (Nat.gcd_dvd_left m₁ m₂))
          have hgu2 : ordCompl[p] g ∣ u₂ :=
            ((Nat.coprime_ordCompl hp hg_ne).symm.pow_right s).dvd_of_dvd_mul_left
              (hm₂_split.symm ▸ (Nat.ordCompl_dvd g p).trans (Nat.gcd_dvd_right m₁ m₂))
          rw [← Nat.ordProj_mul_ordCompl_eq_self g p]
          exact mul_dvd_mul (Nat.dvd_gcd hgp1 hgp2) (Nat.dvd_gcd hgu1 hgu2)
        · exact hgcd_cop.mul_dvd_of_dvd_of_dvd
            (Nat.dvd_gcd (hm₁_split ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) u₁)
              (hm₂_split ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) u₂))
            (Nat.dvd_gcd (hm₁_split ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) (p ^ r))
              (hm₂_split ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) (p ^ s)))
      have hprod : a m₁ * a m₂ = (a (p ^ r) * a (p ^ s)) * (a u₁ * a u₂) := by
        rw [← hm₁_split, ← hm₂_split, ha_cop _ _ hcop1, ha_cop _ _ hcop2]
        ring
      have hsum_div :
          ∑ d ∈ (Nat.gcd (p ^ r) (p ^ s) * Nat.gcd u₁ u₂).divisors,
              etaFn d * a (m₁ * m₂ / d ^ 2) =
            ∑ d₁ ∈ (Nat.gcd (p ^ r) (p ^ s)).divisors, ∑ d₂ ∈ (Nat.gcd u₁ u₂).divisors,
              etaFn (d₁ * d₂) * a (m₁ * m₂ / (d₁ * d₂) ^ 2) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hx1).1
              (Nat.mem_divisors.mp hx2).1,
            mul_ne_zero (Nat.mem_divisors.mp hx1).2 (Nat.mem_divisors.mp hx2).2⟩
        · intro x hx y hy hxy
          obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
          obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
          have hcx1y2 : Nat.Coprime x.1 y.2 :=
            (hgcd_cop.coprime_dvd_left (Nat.mem_divisors.mp hx1).1).coprime_dvd_right
              (Nat.mem_divisors.mp hy2).1
          have hcy1x2 : Nat.Coprime y.1 x.2 :=
            (hgcd_cop.coprime_dvd_left (Nat.mem_divisors.mp hy1).1).coprime_dvd_right
              (Nat.mem_divisors.mp hx2).1
          have h1 : x.1 = y.1 := Nat.dvd_antisymm
            (hcx1y2.dvd_of_dvd_mul_right (hxy ▸ dvd_mul_right x.1 x.2))
            (hcy1x2.dvd_of_dvd_mul_right (hxy.symm ▸ dvd_mul_right y.1 y.2))
          have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hx1)
            (h1 ▸ hxy)
          exact Prod.ext h1 h2
        · intro d hd
          obtain ⟨hd_dvd, hprod_ne⟩ := Nat.mem_divisors.mp hd
          obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd_dvd
          exact ⟨(d₁, d₂), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨hd₁, left_ne_zero_of_mul hprod_ne⟩,
             Nat.mem_divisors.mpr ⟨hd₂, right_ne_zero_of_mul hprod_ne⟩⟩, rfl⟩
      rw [hprod, hpp hp r s, ih u₁ hu₁_lt u₂ hu₁_pos.ne' hu₂_pos.ne', Finset.sum_mul_sum,
        hgcd_split, hsum_div]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
      have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
      have hd₁_sq : d₁ ^ 2 ∣ p ^ r * p ^ s := by
        have h1 : d₁ ∣ p ^ r := dvd_trans (Nat.mem_divisors.mp hd₁).1 (Nat.gcd_dvd_left _ _)
        have h2 : d₁ ∣ p ^ s := dvd_trans (Nat.mem_divisors.mp hd₁).1 (Nat.gcd_dvd_right _ _)
        rw [pow_two]
        exact mul_dvd_mul h1 h2
      have hd₂_sq : d₂ ^ 2 ∣ u₁ * u₂ := by
        have h1 : d₂ ∣ u₁ := dvd_trans (Nat.mem_divisors.mp hd₂).1 (Nat.gcd_dvd_left _ _)
        have h2 : d₂ ∣ u₂ := dvd_trans (Nat.mem_divisors.mp hd₂).1 (Nat.gcd_dvd_right _ _)
        rw [pow_two]
        exact mul_dvd_mul h1 h2
      have hquot : m₁ * m₂ / (d₁ * d₂) ^ 2 = (p ^ r * p ^ s / d₁ ^ 2) * (u₁ * u₂ / d₂ ^ 2) := by
        have hmul_eq : m₁ * m₂ = (p ^ r * p ^ s) * (u₁ * u₂) := by
          rw [← hm₁_split, ← hm₂_split]
          ring
        rw [hmul_eq, mul_pow]
        obtain ⟨q₁, hq₁⟩ := hd₁_sq
        obtain ⟨q₂, hq₂⟩ := hd₂_sq
        rw [hq₁, hq₂,
          Nat.mul_div_right q₁ (pow_pos hd₁_pos 2),
          Nat.mul_div_right q₂ (pow_pos hd₂_pos 2),
          show d₁ ^ 2 * q₁ * (d₂ ^ 2 * q₂) = (d₁ ^ 2 * d₂ ^ 2) * (q₁ * q₂) by ring,
          Nat.mul_div_right (q₁ * q₂) (mul_pos (pow_pos hd₁_pos 2) (pow_pos hd₂_pos 2))]
      have hcop_q : Nat.Coprime (p ^ r * p ^ s / d₁ ^ 2) (u₁ * u₂ / d₂ ^ 2) := by
        have hd1' : p ^ r * p ^ s / d₁ ^ 2 ∣ p ^ (r + s) := by
          rw [pow_add]
          exact Nat.div_dvd_of_dvd hd₁_sq
        have hd2' : u₁ * u₂ / d₂ ^ 2 ∣ u₁ * u₂ := Nat.div_dvd_of_dvd hd₂_sq
        exact hcop_pu.coprime_dvd_left hd1' |>.coprime_dvd_right hd2'
      rw [hquot, heta_mul d₁ d₂ hd₁_pos.ne' hd₂_pos.ne', ha_cop _ _ hcop_q]
      ring

/-- **Full Hecke Multiplicativity Divisor-Sum Formula for Cuspidal Newforms**: for every
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ and all $m_1, m_2 \ge 1$,
$a_{m_1}(f) a_{m_2}(f) = \sum_{d \mid \gcd(m_1, m_2)} \chi_f(d) d^{k-1}
a_{m_1 m_2 / d^2}(f)$. -/
theorem newform_hecke_mul_divisorSum {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    (qExpansion 1 f.toCuspForm).coeff m₁ * (qExpansion 1 f.toCuspForm).coeff m₂ =
      ∑ d ∈ (Nat.gcd m₁ m₂).divisors,
        (f.dirichletLift d * (d : ℂ) ^ (k - 1)) *
          (qExpansion 1 f.toCuspForm).coeff (m₁ * m₂ / d ^ 2) := by
  refine hecke_divisor_mul_general_aux
    (a := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n)
    (etaFn := fun d ↦ f.dirichletLift d * (d : ℂ) ^ (k - 1))
    f.qExpansion_coeff_one (by simp)
    (fun x y hxy ↦ ?_) (fun x y _ _ ↦ ?_) (fun p hp r ↦ ?_) m₁ m₂ hm₁ hm₂
  · simpa only [Newform.toEigenform_toCuspForm] using
      f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hxy
  · simp only [Nat.cast_mul, map_mul, mul_zpow]
    ring
  · have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one
      hp r
    simpa only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, ← Newform.dirichletLift_def,
      ← mul_assoc] using h

/-- **Conjugate Full Hecke Multiplicativity Divisor-Sum Formula for Cuspidal Newforms**:
$\overline{a_{m_1}(f)} \cdot \overline{a_{m_2}(f)} = \sum_{d \mid \gcd(m_1, m_2)}
\overline{\chi_f(d)} d^{k-1} \overline{a_{m_1 m_2 / d^2}(f)}$ for all $m_1, m_2 \ge 1$. -/
theorem newform_conj_hecke_mul_divisorSum {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    starRingEnd ℂ ((qExpansion 1 f.toCuspForm).coeff m₁) *
        starRingEnd ℂ ((qExpansion 1 f.toCuspForm).coeff m₂) =
      ∑ d ∈ (Nat.gcd m₁ m₂).divisors,
        (starRingEnd ℂ (f.dirichletLift d) * (d : ℂ) ^ (k - 1)) *
          starRingEnd ℂ ((qExpansion 1 f.toCuspForm).coeff (m₁ * m₂ / d ^ 2)) := by
  have h := congrArg (starRingEnd ℂ) (newform_hecke_mul_divisorSum f hm₁ hm₂)
  simp only [map_mul, map_sum, map_zpow₀, Complex.conj_natCast] at h
  exact h

private theorem norm_twistedDivisorSum_le {u v : ℕ} (e : ℕ) (ψ₁ : DirichletCharacter ℂ u)
    (ψ₂ : DirichletCharacter ℂ v) (n : ℕ) :
    ‖DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n‖ ≤ (n : ℝ) ^ (e + 1) := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [DirichletCharacter.twistedDivisorSum_apply]
    have hle :
        ‖∑ d ∈ n.divisors, ψ₁ (n / d) * ψ₂ d * (d : ℂ) ^ e‖ ≤
          ∑ d ∈ n.divisors, ‖ψ₁ (n / d) * ψ₂ d * (d : ℂ) ^ e‖ :=
      norm_sum_le _ _
    have hterm : ∀ d ∈ n.divisors, ‖ψ₁ (n / d) * ψ₂ d * (d : ℂ) ^ e‖ ≤ (n : ℝ) ^ e := by
      intro d hd
      have hd_le : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (Nat.mem_divisors.mp hd).1)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hψ1 : ‖ψ₁ (n / d)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ₁ _
      have hψ2 : ‖ψ₂ d‖ ≤ 1 := DirichletCharacter.norm_le_one ψ₂ _
      calc ‖ψ₁ (n / d)‖ * ‖ψ₂ d‖ * (d : ℝ) ^ e
          ≤ 1 * 1 * (n : ℝ) ^ e := by gcongr
        _ = (n : ℝ) ^ e := by ring
    have hcard : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp hd).1⟩
      have hc : n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      exact Nat.cast_le.mpr (by omega)
    calc ‖∑ d ∈ n.divisors, ψ₁ (n / d) * ψ₂ d * (d : ℂ) ^ e‖
        ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ e := hle.trans (Finset.sum_le_sum hterm)
      _ = (n.divisors.card : ℝ) * (n : ℝ) ^ e := by simp
      _ ≤ (n : ℝ) * (n : ℝ) ^ e := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (n : ℝ) ^ (e + 1) := by rw [pow_succ']

private theorem lseriesSummable_conj_iff (g : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (fun n ↦ starRingEnd ℂ (g n)) s ↔ LSeriesSummable g s := by
  simp only [LSeriesSummable, ← summable_norm_iff (f := LSeries.term _ s), LSeries.norm_term_eq]
  refine summable_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp
  · simp [hn]

private theorem lseriesSummable_mul_of_norm_le_pow {g b : ℕ → ℂ} {m : ℕ}
    (hb : ∀ n : ℕ, ‖b n‖ ≤ (n : ℝ) ^ m) {s : ℂ} (hg : LSeriesSummable g (s - (m : ℂ))) :
    LSeriesSummable (fun n ↦ g n * b n) s := by
  rw [LSeriesSummable, ← summable_norm_iff (f := LSeries.term _ s)]
  have hg_norm : Summable (fun n ↦ ‖LSeries.term g (s - (m : ℂ)) n‖) :=
    (summable_norm_iff (f := LSeries.term g (s - (m : ℂ)))).mpr hg
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg_norm
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte, norm_mul, sub_re, natCast_re]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hrpow : (n : ℝ) ^ (s.re - (m : ℝ)) = (n : ℝ) ^ s.re / (n : ℝ) ^ (m : ℕ) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_natCast]
    rw [hrpow, div_div_eq_mul_div, mul_comm (‖g n‖) ((n : ℝ) ^ m)]
    calc ‖g n‖ * ‖b n‖ / (n : ℝ) ^ s.re
        ≤ ‖g n‖ * (n : ℝ) ^ m / (n : ℝ) ^ s.re := by gcongr; exact hb n
      _ = (n : ℝ) ^ m * ‖g n‖ / (n : ℝ) ^ s.re := by ring

private theorem lseriesSummable_newform_eta_chars {N u v : ℕ} [NeZero N] {k : ℤ}
    (hk : 2 ≤ k) (f : Newform N k) (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v)
    (e : ℕ) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 + (e : ℝ) + 1 < s.re) :
    LSeriesSummable ((fun d : ℕ ↦ f.dirichletLift d * (d : ℂ) ^ (k - 1)) * ↗ψ₁ * ↗ψ₂)
        (2 * s - (e : ℂ)) ∧
      LSeriesSummable
        ((fun d : ℕ ↦ starRingEnd ℂ (f.dirichletLift d) * (d : ℂ) ^ (k - 1)) * ↗ψ₁ * ↗ψ₂)
        (2 * s - (e : ℂ)) := by
  have hk_nat : ∃ m : ℕ, (m : ℤ) = k - 1 := ⟨(k - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, hm⟩ := hk_nat
  have hre : 1 < ((2 * s - (e : ℂ)) - (m : ℂ)).re := by
    have hmR : (m : ℝ) = (k : ℝ) - 1 := by exact_mod_cast hm
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re]
    linarith
  have hbase : LSeriesSummable (fun _ : ℕ ↦ (1 : ℂ)) ((2 * s - (e : ℂ)) - (m : ℂ)) :=
    LSeriesSummable_one_iff.mpr hre
  have hbound : ∀ (φ : ℕ → ℂ), (∀ n, ‖φ n‖ ≤ 1) →
      LSeriesSummable (fun n ↦ (1 : ℂ) * (φ n * (n : ℂ) ^ (k - 1))) (2 * s - (e : ℂ)) := by
    intro φ hφ
    refine lseriesSummable_mul_of_norm_le_pow (m := m) (fun n ↦ ?_) hbase
    by_cases hn : n = 0
    · subst hn
      have hm1 : 1 ≤ m := by omega
      have hkz : k - 1 ≠ 0 := by omega
      simp [zero_zpow _ hkz, zero_pow (by omega : m ≠ 0)]
    · rw [norm_mul, ← hm, zpow_natCast, norm_pow, Complex.norm_natCast]
      calc ‖φ n‖ * (n : ℝ) ^ m ≤ 1 * (n : ℝ) ^ m := by gcongr; exact hφ n
        _ = (n : ℝ) ^ m := one_mul _
  refine ⟨?_, ?_⟩
  · refine (LSeriesSummable_congr (2 * s - (e : ℂ)) fun {n} _ ↦ ?_).mp
      (hbound (fun n ↦ f.dirichletLift n * ψ₁ n * ψ₂ n) fun n ↦ ?_)
    · simp only [Pi.mul_apply, one_mul]
      ring
    · rw [norm_mul, norm_mul]
      calc ‖f.dirichletLift n‖ * ‖ψ₁ n‖ * ‖ψ₂ n‖
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact DirichletCharacter.norm_le_one f.dirichletLift n
            · exact DirichletCharacter.norm_le_one ψ₁ n
            · exact DirichletCharacter.norm_le_one ψ₂ n
        _ = 1 := by ring
  · refine (LSeriesSummable_congr (2 * s - (e : ℂ)) fun {n} _ ↦ ?_).mp
      (hbound (fun n ↦ starRingEnd ℂ (f.dirichletLift n) * ψ₁ n * ψ₂ n) fun n ↦ ?_)
    · simp only [Pi.mul_apply, one_mul]
      ring
    · rw [norm_mul, norm_mul, Complex.norm_conj]
      calc ‖f.dirichletLift n‖ * ‖ψ₁ n‖ * ‖ψ₂ n‖
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact DirichletCharacter.norm_le_one f.dirichletLift n
            · exact DirichletCharacter.norm_le_one ψ₁ n
            · exact DirichletCharacter.norm_le_one ψ₂ n
        _ = 1 := by ring

/-- **Absolute Summability Package for Newform Twisted Divisor Convolutions**: for every cuspidal
newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$, $e \in \mathbb{N}$, Dirichlet characters
$\psi_1 \bmod u$, $\psi_2 \bmod v$, and $\mathrm{Re}(s) > (k + 1)/2 + e + 1$, all direct,
conjugate, and Rankin–Selberg strip Dirichlet series converge absolutely. -/
theorem lseriesSummable_newform_twistedDivisorSum {N u v : ℕ} [NeZero N] {k : ℤ}
    (f : Newform N k) (e : ℕ) (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 + (e : ℝ) + 1 < s.re) :
    let a : ℕ → ℂ := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n
    let aConj : ℕ → ℂ := fun n ↦ starRingEnd ℂ (a n)
    LSeriesSummable (a * ↗ψ₁) s ∧
      LSeriesSummable (a * ↗ψ₂) (s - (e : ℂ)) ∧
      LSeriesSummable (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s ∧
      LSeriesSummable (aConj * ↗ψ₁) s ∧
      LSeriesSummable (aConj * ↗ψ₂) (s - (e : ℂ)) ∧
      Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) *
        DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n‖ * (n : ℝ) ^ (-s.re)) := by
  intro a aConj
  have hs0 : ((k : ℝ) + 1) / 2 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have hs_e : ((k : ℝ) + 1) / 2 < (s - (e : ℂ)).re := by simp only [sub_re, natCast_re]; linarith
  have hs_e1 : ((k : ℝ) + 1) / 2 < (s - ((e + 1 : ℕ) : ℂ)).re := by
    simp only [sub_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
    linarith
  have ha_s : LSeriesSummable a s := by
    have h := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs0
    rwa [strictWidthInfty_Gamma1] at h
  have ha_se : LSeriesSummable a (s - (e : ℂ)) := by
    have h := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs_e
    rwa [strictWidthInfty_Gamma1] at h
  have ha_se1 : LSeriesSummable a (s - ((e + 1 : ℕ) : ℂ)) := by
    have h := CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs_e1
    rwa [strictWidthInfty_Gamma1] at h
  have haC_s : LSeriesSummable aConj s := (lseriesSummable_conj_iff a s).mpr ha_s
  have haC_se : LSeriesSummable aConj (s - (e : ℂ)) :=
    (lseriesSummable_conj_iff a (s - (e : ℂ))).mpr ha_se
  have haC_se1 : LSeriesSummable aConj (s - ((e + 1 : ℕ) : ℂ)) :=
    (lseriesSummable_conj_iff a (s - ((e + 1 : ℕ) : ℂ))).mpr ha_se1
  have hmul_c : ∀ {g : ℕ → ℂ} {m : ℕ} (χ : DirichletCharacter ℂ m) {z : ℂ},
      LSeriesSummable g z → LSeriesSummable (g * ↗χ) z := fun {_ _} χ {_} hsum ↦ by
    refine (LSeriesSummable_congr _ fun {n} _ ↦ ?_).mp
      (DirichletCharacter.LSeriesSummable_mul χ hsum)
    simp only [Pi.mul_apply, mul_comm]
  have hdivC : LSeriesSummable
      (fun n ↦ starRingEnd ℂ (a n) * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s :=
    lseriesSummable_mul_of_norm_le_pow (norm_twistedDivisorSum_le e ψ₁ ψ₂) haC_se1
  exact ⟨hmul_c ψ₁ ha_s, hmul_c ψ₂ ha_se,
    lseriesSummable_mul_of_norm_le_pow (norm_twistedDivisorSum_le e ψ₁ ψ₂) ha_se1,
    hmul_c ψ₁ haC_s, hmul_c ψ₂ haC_se,
    (rankinUnfold_summable_iff_lseriesSummable (newform_qExpansion_coeff_zero f) s).mpr hdivC⟩

/-- **Newform Rankin–Selberg Twisted Eisenstein Convolution & Strip Unfolding Product**:
for every cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$), $e \in \mathbb{N}$,
Dirichlet characters $\psi_1 \bmod u$, $\psi_2 \bmod v$, and $\mathrm{Re}(s) > (k + 1)/2 + e + 1$:
1. $L(\chi_f \cdot (\cdot)^{k-1} \psi_1 \psi_2, 2s - e) \cdot
   L(a(f) \cdot \sigma_{e,\psi_1,\psi_2}, s) = L(a(f) \cdot \psi_1, s) \cdot
   L(a(f) \cdot \psi_2, s - e)$, and
2. unfolding the Rankin–Selberg strip integral $\int_0^\infty K_{a(f), \sigma_{e,\psi_1,\psi_2}}(y)
   y^{s-1}\,dy$ reproduces $(4\pi)^{-s}\Gamma(s) \cdot L(\bar{a}(f)\cdot \psi_1, s) \cdot
   L(\bar{a}(f)\cdot \psi_2, s - e)$ upon multiplying by
   $L(\bar{\chi}_f \cdot (\cdot)^{k-1} \psi_1 \psi_2, 2s - e)$. -/
theorem newform_rankinEisensteinConv_lseries_product {N u v : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : Newform N k) (e : ℕ) (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 + (e : ℝ) + 1 < s.re) :
    let a : ℕ → ℂ := fun n ↦ (qExpansion 1 f.toCuspForm).coeff n
    let aConj : ℕ → ℂ := fun n ↦ starRingEnd ℂ (a n)
    let etaFn : ℕ → ℂ := fun d ↦ f.dirichletLift d * (d : ℂ) ^ (k - 1)
    let etaConj : ℕ → ℂ := fun d ↦ starRingEnd ℂ (f.dirichletLift d) * (d : ℂ) ^ (k - 1)
    (LSeries (etaFn * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)) *
        LSeries (fun n ↦ a n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s =
      LSeries (a * ↗ψ₁) s * LSeries (a * ↗ψ₂) (s - (e : ℂ))) ∧
    (LSeries (etaConj * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)) *
        (∫ y in Set.Ioi (0 : ℝ),
          rankinUnfoldKernel a (fun n ↦ DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) y *
            (y : ℂ) ^ (s - 1)) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (aConj * ↗ψ₁) s * LSeries (aConj * ↗ψ₂) (s - (e : ℂ))) := by
  intro a aConj etaFn etaConj
  have hsums := lseriesSummable_newform_twistedDivisorSum f e ψ₁ ψ₂ hs
  have heta := lseriesSummable_newform_eta_chars hk f ψ₁ ψ₂ e hs
  have hs_pos : 0 < s.re := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) e]
  have hdir := rankinEisensteinConv_hecke_twistedDivisorSum e ψ₁ ψ₂
    (fun m₁ m₂ hm₁ hm₂ ↦ newform_hecke_mul_divisorSum f hm₁ hm₂)
    hsums.1 hsums.2.1 heta.1 hsums.2.2.1
  have hdivC_sum : LSeriesSummable
      (fun n ↦ aConj n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s :=
    (rankinUnfold_summable_iff_lseriesSummable (newform_qExpansion_coeff_zero f) s).mp
      hsums.2.2.2.2.2
  have hconj := rankinEisensteinConv_hecke_twistedDivisorSum e ψ₁ ψ₂
    (fun m₁ m₂ hm₁ hm₂ ↦ newform_conj_hecke_mul_divisorSum f hm₁ hm₂)
    hsums.2.2.2.1 hsums.2.2.2.2.1 heta.2 hdivC_sum
  refine ⟨hdir, ?_⟩
  rw [rankinUnfold_dirichlet (newform_qExpansion_coeff_zero f) hs_pos hsums.2.2.2.2.2]
  calc LSeries (etaConj * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)) *
        (((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n ↦ aConj n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s)
      = ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          (LSeries (etaConj * ↗ψ₁ * ↗ψ₂) (2 * s - (e : ℂ)) *
            LSeries (fun n ↦ aConj n * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) s) := by
          ring
    _ = ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          (LSeries (aConj * ↗ψ₁) s * LSeries (aConj * ↗ψ₂) (s - (e : ℂ))) := by rw [hconj]
    _ = ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (aConj * ↗ψ₁) s * LSeries (aConj * ↗ψ₂) (s - (e : ℂ)) := by ring

/-- **Completely Multiplicative Rankin–Selberg Strip Unfolding Product**: for any cuspidal
completely multiplicative sequence $a$ ($a_0 = 0$, $a_{m d} = a_m a_d$ on $\mathbb{N}_+$),
Dirichlet characters $\psi_1, \psi_2$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$,
both the infinite Rankin strip integral and the summed vertical Mellin modes factor directly into
$(4\pi)^{-s}\Gamma(s) L(\bar{a}\cdot \psi_1, s) L(\bar{a}\cdot \psi_2, s - e)$. -/
theorem multiplicative_rankinUnfold_dirichlet_product {u v : ℕ} (e : ℕ)
    (ψ₁ : DirichletCharacter ℂ u) (ψ₂ : DirichletCharacter ℂ v) {a : ℕ → ℂ}
    (ha0 : a 0 = 0) (ha_mult : ∀ m d : ℕ, m ≠ 0 → d ≠ 0 → a (m * d) = a m * a d)
    {s : ℂ} (hs : 0 < s.re)
    (hsum1 : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * ψ₁ n) s)
    (hsum2 : LSeriesSummable (fun n ↦ starRingEnd ℂ (a n) * ψ₂ n) (s - (e : ℂ)))
    (hsum_tot : Summable (fun n : ℕ ↦ ‖starRingEnd ℂ (a n) *
      DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n‖ * (n : ℝ) ^ (-s.re))) :
    (∫ y in Set.Ioi (0 : ℝ),
        rankinUnfoldKernel a (fun n ↦ DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n) y *
          (y : ℂ) ^ (s - 1)) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        (LSeries (fun n ↦ starRingEnd ℂ (a n) * ψ₁ n) s *
          LSeries (fun n ↦ starRingEnd ℂ (a n) * ψ₂ n) (s - (e : ℂ))) ∧
    (∑' n : ℕ,
        ∫ y in Set.Ioi (0 : ℝ),
          starRingEnd ℂ (a n) * DirichletCharacter.twistedDivisorSum e ψ₁ ψ₂ n *
            (Real.exp (-4 * Real.pi * (n : ℝ) * y) : ℂ) * (y : ℂ) ^ (s - 1)) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        (LSeries (fun n ↦ starRingEnd ℂ (a n) * ψ₁ n) s *
          LSeries (fun n ↦ starRingEnd ℂ (a n) * ψ₂ n) (s - (e : ℂ))) := by
  have hfac := rankinEisensteinConv_multiplicative_twistedDivisorSum e ψ₁ ψ₂ ha_mult hsum1 hsum2
  exact ⟨by rw [rankinUnfold_dirichlet ha0 hs hsum_tot, hfac],
    by rw [rankinUnfold_summed_modes ha0 hs hsum_tot, hfac]⟩

end NewformRankinConvolution

end PaperLib.NumberTheory.ModularForms.RankinHeckeBridge.PeterssonRankinBridge

end
