module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LatticeTheta
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.AbscissaAlgebra
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.DirichletExponential
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.PoleCancellation
public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.PowerSeriesRadius
public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.CuspAbscissaBridge
public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.RankinConvolution
public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.SatakePositivity
public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.TwistedRankinLog
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic

import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Rankin--Landau Dirichlet Convolutions, Theta Transforms, and Zero-Deligne Abscissa Pullback

This synthesis leaf establishes four foundational algebraic, geometric, and Pringsheim--Landau
bridges for holomorphic modular newforms (Hecke 1937, Rankin 1939, Selberg 1940, and Iwaniec 1997,
Ch. 5 & 13):

1. **Formal Prime-Power Log-to-Euler Identity (`dirichletExp_eq_of_primePow_recurrence`)**:
   Any normalized coprime-multiplicative sequence `c : ℕ → ℂ` satisfying the prime-power
   Newton--Girard recurrence driven by a prime-power-supported sequence `b` equals
   `DirichletExp.dirichletExp b` identically across all of `ℕ`.
2. **Global Cauchy--Ramanujan Convolution & Zero-Deligne Abscissa Pullback**:
   Factoring `Convolution.rankinSelfCoeff f` as the Dirichlet convolution of `rankinCharSqStretch f`
   and `normSqSeq (f.symmPowerCoeff 1)` proves Hecke's unconditional bound `σ_a(R_f) ≤ 2` and
   Ramanujan's global identity `L(R_f, s) = L(2s, χ₀) * L(normSqSeq, s)`. When `(w - 1) * L(R_f, w)`
   extends holomorphically past `w = 1`, Landau's theorem unconditionally pulls back `σ_a(R_f) ≤ 1`,
   `σ_a(‖λ_f‖^2) ≤ 1`, and `σ_a(λ_f) ≤ 1`.
3. **Local Cauchy Newton--Girard Algebra & Exact Dirichlet Exponentials**:
   Unconditional identities `dirichletExp (rankinSelfLogCoeff f) = rankinSelfCoeff f` and
   `dirichletExp (symmOneLogCoeff f) = f.symmPowerCoeff 1`.
4. **Level-One Petersson Definiteness & 2D Lattice-Theta Inversion**:
   Integrating `|f(τ)|² y^k θ(t, τ)` over `ModularGroup.fd` for `f ∈ S_k(Γ_1(1))` establishes strict
   Petersson self-pairing positivity (`0 < levelOnePeterssonSelf f ↔ f ≠ 0`), continuity of
   `levelOneThetaIntegral f` on `Ioi 0`, modular inversion `Φ_f(1 / t) = t • Φ_f(t)`
   (`levelOneThetaIntegral_inv`), and supporting cusp-decay and sub-exponential comparison bounds
   (`exists_petersson_self_exp_decay_levelOne`, `exp_neg_mul_sqrt_isBigO_rpow`).

## References

- E. Hecke (1937), *Über Modulfunktionen und die Dirichletschen Reihen mit Eulerscher
  Produktentwicklung. I, II*, Math. Ann. **114**, 1--28 and 316--351.
- R. A. Rankin (1939), *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35**, 357--372.
- A. Selberg (1940), *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der
  Modulformen nahe verbunden ist*, Arch. Math. Naturvid. **43**, 47--50.
- H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics
  **17**, American Mathematical Society, Chapters 5 and 13.
-/

@[expose] public section

open Asymptotics Complex CongruenceSubgroup Filter Finset HeckeRing.GL2
open ModularSymbols.LandauDirichlet Set
open scoped ArithmeticFunction.zeta ComplexOrder LSeries.notation ModularForm Topology

namespace ModularSymbols.RankinEdge.PoleSynthesis

/-! ### 1. Formal Prime-Power Log-to-Euler Identity in the Dirichlet Ring -/

section LogEulerBridge

private noncomputable def logWeight (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.log n : ℂ) * b n

@[simp]
private lemma logWeight_zero (b : ℕ → ℂ) : logWeight b 0 = 0 := by
  simp [logWeight]

@[simp]
private lemma logWeight_one (b : ℕ → ℂ) : logWeight b 1 = 0 := by
  simp [logWeight]

private lemma logWeight_convolution (f g : ℕ → ℂ) :
    logWeight (f ⍟ g) = logWeight f ⍟ g + f ⍟ logWeight g := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [logWeight]
  · simp only [logWeight, Pi.add_apply, LSeries.convolution_def, mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    obtain ⟨hu, hv⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal huv
    have hprod : uv.1 * uv.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hlog : Real.log (n : ℝ) = Real.log (uv.1 : ℝ) + Real.log (uv.2 : ℝ) := by
      rw [← hprod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hu) (Nat.cast_ne_zero.mpr hv)]
    rw [hlog, Complex.ofReal_add]
    ring

private lemma convolution_assoc_seq (a b c : ℕ → ℂ) : (a ⍟ b) ⍟ c = a ⍟ (b ⍟ c) := by
  simp [LSeries.convolution, mul_assoc]

private lemma smul_convolution_left (c : ℂ) (f g : ℕ → ℂ) : (c • f) ⍟ g = c • (f ⍟ g) := by
  ext n
  simp only [Pi.smul_apply, smul_eq_mul, LSeries.convolution_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc c _ _

private lemma logWeight_convPow (b : ℕ → ℂ) :
    ∀ k : ℕ, logWeight (DirichletExp.convPow b (k + 1)) =
      ((k + 1 : ℕ) : ℂ) • (DirichletExp.convPow b k ⍟ logWeight b)
  | 0 => by
    ext n
    rw [DirichletExp.convPow_succ, DirichletExp.convPow_zero, logWeight_convolution]
    have h0 : logWeight LSeries.delta = 0 := by
      ext m
      rcases eq_or_ne m 1 with rfl | hm
      · simp
      · simp [logWeight, LSeries.delta, hm]
    rw [h0]
    have hz : ((0 : ℕ → ℂ) ⍟ b) = 0 := funext fun m ↦ by simp [LSeries.convolution_def]
    simp [hz]
  | k + 1 => by
    rw [DirichletExp.convPow_succ (b := b) (k + 1), logWeight_convolution, logWeight_convPow b k,
      smul_convolution_left, convolution_assoc_seq, Abscissa.convolution_comm (logWeight b) b,
      ← convolution_assoc_seq, ← DirichletExp.convPow_succ]
    ext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

private lemma logWeight_dirichletExp {b : ℕ → ℂ} (hb₁ : b 1 = 0) :
    logWeight (DirichletExp.dirichletExp b) = DirichletExp.dirichletExp b ⍟ logWeight b := by
  ext n
  rcases n with _ | _ | m
  · simp
  · simp [LSeries.convolution_def]
  · set N := m + 2
    have hN₀ : N ≠ 0 := by omega
    rw [logWeight, DirichletExp.dirichletExp_of_ne_zero b hN₀, Finset.mul_sum]
    have hpull : ∀ j : ℕ,
        (Real.log N : ℂ) * ((j.factorial : ℂ)⁻¹ * DirichletExp.convPow b j N) =
          (j.factorial : ℂ)⁻¹ * logWeight (DirichletExp.convPow b j) N := fun j ↦ by
      dsimp [logWeight]
      ring
    simp_rw [hpull]
    rw [Finset.sum_range_succ']
    have hz0 : logWeight (DirichletExp.convPow b 0) N = 0 := by
      rw [DirichletExp.convPow_zero]
      simp [logWeight, LSeries.delta, show N ≠ 1 by omega]
    rw [hz0, mul_zero, add_zero]
    have hstep : ∀ k : ℕ,
        (((k + 1).factorial : ℂ)⁻¹ * logWeight (DirichletExp.convPow b (k + 1)) N) =
          (k.factorial : ℂ)⁻¹ * (DirichletExp.convPow b k ⍟ logWeight b) N := fun k ↦ by
      rw [logWeight_convPow b k]
      simp only [Pi.smul_apply, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      calc
        (((k + 1 : ℕ) : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹) *
            (((k + 1 : ℕ) : ℂ) * (DirichletExp.convPow b k ⍟ logWeight b) N)
          = (((k + 1 : ℕ) : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ)) *
              ((k.factorial : ℂ)⁻¹ * (DirichletExp.convPow b k ⍟ logWeight b) N) := by ring
        _ = (k.factorial : ℂ)⁻¹ * (DirichletExp.convPow b k ⍟ logWeight b) N := by
            rw [inv_mul_cancel₀ hk1, one_mul]
    simp_rw [hstep, LSeries.convolution_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hprod : uv.1 * uv.2 = N := (Nat.mem_divisorsAntidiagonal.mp huv).1
    rcases eq_or_ne uv.2 1 with hv1 | hv1
    · rw [hv1, logWeight_one, mul_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
    · obtain ⟨_, hv₀⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal huv
      have hv2 : 2 ≤ uv.2 := by omega
      have hu_le : uv.1 ≤ m + 1 := by
        have h2 : uv.1 * 2 ≤ N := hprod ▸ Nat.mul_le_mul_left uv.1 hv2
        omega
      have hexp := DirichletExp.dirichletExp_eq_sum_range_of_le hb₁ hu_le
      have hpull2 :
          (∑ x ∈ Finset.range N,
            (x.factorial : ℂ)⁻¹ * (DirichletExp.convPow b x uv.1 * logWeight b uv.2)) =
          (∑ x ∈ Finset.range (m + 1 + 1),
            (x.factorial : ℂ)⁻¹ * DirichletExp.convPow b x uv.1) * logWeight b uv.2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦
          (mul_assoc (x.factorial : ℂ)⁻¹ (DirichletExp.convPow b x uv.1) (logWeight b uv.2)).symm
      rw [hpull2, ← hexp]

private lemma eq_of_logWeight_convolution {b F₁ F₂ : ℕ → ℂ}
    (h0 : F₁ 0 = F₂ 0) (h1 : F₁ 1 = F₂ 1)
    (hrec₁ : ∀ n ≥ 2, logWeight F₁ n = (F₁ ⍟ logWeight b) n)
    (hrec₂ : ∀ n ≥ 2, logWeight F₂ n = (F₂ ⍟ logWeight b) n) :
    F₁ = F₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    · have hn2 : 2 ≤ m + 2 := by omega
      have hlog_pos : 0 < Real.log ((m + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < m + 2))
      have hlog_ne : (Real.log ((m + 2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hlog_pos.ne'
      refine mul_left_cancel₀ hlog_ne ?_
      change logWeight F₁ (m + 2) = logWeight F₂ (m + 2)
      rw [hrec₁ (m + 2) hn2, hrec₂ (m + 2) hn2, LSeries.convolution_def, LSeries.convolution_def]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      obtain ⟨_, hv₀⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal huv
      have hprod : uv.1 * uv.2 = m + 2 := (Nat.mem_divisorsAntidiagonal.mp huv).1
      rcases eq_or_ne uv.2 1 with hv1 | hv1
      · rw [hv1, logWeight_one, mul_zero, mul_zero]
      · have hv2 : 2 ≤ uv.2 := by omega
        have hu_lt : uv.1 < m + 2 := by
          have hle : uv.1 * 2 ≤ m + 2 := hprod ▸ Nat.mul_le_mul_left uv.1 hv2
          omega
        rw [ih uv.1 hu_lt]

private lemma logWeight_eq_convolution_of_primePow_recurrence {b c : ℕ → ℂ}
    (hb : ∀ n : ℕ, ¬ IsPrimePow n → b n = 0)
    (hcmul : ∀ {x y : ℕ}, x.Coprime y → c (x * y) = c x * c y)
    (hcrec : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * c (p ^ (k + 1)) =
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : ℕ) : ℂ) * b (p ^ (j + 1)) * c (p ^ (k - j)))
    {n : ℕ} (hn : 2 ≤ n) :
    logWeight c n = (c ⍟ logWeight b) n := by
  have hn0 : n ≠ 0 := by omega
  rw [Abscissa.convolution_comm]
  simp only [LSeries.convolution_def]
  have hfilter :
      (∑ x ∈ n.divisorsAntidiagonal, logWeight b x.1 * c x.2) =
        ∑ x ∈ n.divisorsAntidiagonal with IsPrimePow x.1, logWeight b x.1 * c x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : IsPrimePow x.1
    · simp [hx]
    · simp [hx, logWeight, hb x.1 hx]
  have hsigma :
      (∑ x ∈ n.divisorsAntidiagonal with IsPrimePow x.1, logWeight b x.1 * c x.2) =
        ∑ p ∈ n.primeFactors, ∑ l ∈ Finset.Icc 1 (n.factorization p),
          logWeight b (p ^ l) * c (n / p ^ l) := by
    rw [Finset.sum_sigma' n.primeFactors (fun p ↦ Finset.Icc 1 (n.factorization p))
      (fun p l ↦ logWeight b (p ^ l) * c (n / p ^ l))]
    symm
    refine Finset.sum_bij (fun x _ ↦ (x.1 ^ x.2, n / x.1 ^ x.2)) (fun ⟨p, l⟩ hpl ↦ ?_)
      (fun ⟨p₁, l₁⟩ hp₁ ⟨p₂, l₂⟩ hp₂ hpow ↦ ?_) (fun ⟨d, q⟩ hdq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hpl
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨Nat.mul_div_cancel' ((hpl.1.1.pow_dvd_iff_le_factorization hn0).mpr hpl.2.2), hn0⟩,
        hpl.1.1.isPrimePow.pow (Nat.ne_of_gt hpl.2.1)⟩
    · simp only [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hp₁ hp₂
      have h1 : p₁ ^ l₁ = p₂ ^ l₂ := congrArg Prod.fst hpow
      have hp_eq : p₁ = p₂ := by
        have hm1 := hp₁.1.1.pow_minFac (k := l₁) (Nat.ne_of_gt hp₁.2.1)
        have hm2 := hp₂.1.1.pow_minFac (k := l₂) (Nat.ne_of_gt hp₂.2.1)
        rw [← hm1, ← hm2, h1]
      subst hp_eq
      exact Sigma.ext rfl (heq_of_eq (Nat.pow_right_injective hp₁.1.1.two_le h1))
    · rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hdq
      obtain ⟨p, l, hp, hl, rfl⟩ := (isPrimePow_nat_iff d).mp hdq.2
      have hpd : p ^ l ∣ n := ⟨q, hdq.1.1.symm⟩
      refine ⟨⟨p, l⟩, Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p hl.ne').trans hpd, hn0⟩,
        Finset.mem_Icc.mpr ⟨hl, (hp.pow_dvd_iff_le_factorization hn0).mp hpd⟩⟩, ?_⟩
      exact Prod.ext rfl (by
        simpa [Nat.mul_div_cancel_left _ (pow_pos hp.pos l)] using
          (congrArg (· / p ^ l) hdq.1.1).symm)
  have hterm : ∀ p ∈ n.primeFactors,
      (∑ l ∈ Finset.Icc 1 (n.factorization p), logWeight b (p ^ l) * c (n / p ^ l)) =
        (n.factorization p : ℂ) * (Real.log p : ℂ) * c n := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p
    have he_pos : 1 ≤ e := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, e = k + 1 := ⟨e - 1, by omega⟩
    have hdvd : p ^ e ∣ n := (hpp.pow_dvd_iff_le_factorization hn0).mpr le_rfl
    have hord_mul : n / p ^ e * p ^ e = n := Nat.div_mul_cancel hdvd
    have hcop_base : (n / p ^ e).Coprime p :=
      (hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpp hn0)).symm
    have hc_split : c n = c (n / p ^ e) * c (p ^ e) := by
      conv_lhs => rw [← hord_mul, hcmul (hcop_base.pow_right e)]
    have hmap : Finset.Icc 1 (k + 1) =
        (Finset.range (k + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
    rw [hk_eq, hmap, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    have hinner :
        (∑ j ∈ Finset.range (k + 1),
          logWeight b (p ^ (j + 1)) * c (n / p ^ (j + 1))) =
        (c (n / p ^ e) * (Real.log p : ℂ)) *
          ∑ j ∈ Finset.range (k + 1),
            ((j + 1 : ℕ) : ℂ) * b (p ^ (j + 1)) * c (p ^ (k - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hle_e : j + 1 ≤ e := by omega
      have hdiv_eq : n / p ^ (j + 1) = n / p ^ e * p ^ (k - j) :=
        Nat.mul_right_cancel (pow_pos hpp.pos (j + 1)) (by
          rw [Nat.div_mul_cancel ((Nat.pow_dvd_pow p hle_e).trans hdvd), mul_assoc, ← pow_add,
            show k - j + (j + 1) = e by omega, hord_mul])
      rw [logWeight, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
        hdiv_eq, hcmul (hcop_base.pow_right (k - j))]
      ring
    rw [hinner, ← hcrec hpp k, ← hk_eq, hc_split]
    ring
  have hlog_real : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod fun p hp ↦ by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
  symm
  rw [hfilter, hsigma, Finset.sum_congr rfl hterm, ← Finset.sum_mul, logWeight]
  have hcast :
      (∑ x ∈ n.primeFactors, (n.factorization x : ℂ) * (Real.log x : ℂ)) = (Real.log n : ℂ) := by
    rw [← hlog_real]
    push_cast
    rfl
  rw [hcast]

/-- **Formal Prime-Power Log-to-Euler Identity**: if `b : ℕ → ℂ` vanishes outside prime powers and
`c : ℕ → ℂ` is normalized (`c 0 = 0`, `c 1 = 1`), coprime-multiplicative, and satisfies the
prime-power Newton--Girard recurrence driven by `(j + 1) * b (p ^ (j + 1))`, then
`DirichletExp.dirichletExp b = c` identically across `ℕ`. -/
theorem dirichletExp_eq_of_primePow_recurrence {b c : ℕ → ℂ}
    (hb : ∀ n : ℕ, ¬ IsPrimePow n → b n = 0)
    (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hcmul : ∀ {x y : ℕ}, x.Coprime y → c (x * y) = c x * c y)
    (hcrec : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * c (p ^ (k + 1)) =
        ∑ j ∈ Finset.range (k + 1),
          ((j + 1 : ℕ) : ℂ) * b (p ^ (j + 1)) * c (p ^ (k - j))) :
    DirichletExp.dirichletExp b = c := by
  have hb1 : b 1 = 0 := hb 1 not_isPrimePow_one
  refine eq_of_logWeight_convolution
    ((DirichletExp.dirichletExp_apply_zero b).trans hc0.symm)
    ((DirichletExp.dirichletExp_apply_one hb1).trans hc1.symm)
    (fun n _ ↦ congrFun (logWeight_dirichletExp hb1) n)
    (fun n hn ↦ logWeight_eq_convolution_of_primePow_recurrence hb hcmul hcrec hn)

end LogEulerBridge

/-! ### 2. Global Cauchy--Ramanujan Convolution & Zero-Deligne Landau Abscissa Pullback -/

section RankinAbscissaPullback

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Square-stretched character-norm sequence attached to `f : Newform N k`, supported on positive
squares `n = m ^ 2` where it takes value `‖f.dirichletLift m‖ ^ 2` (`1` for `m.Coprime N`, `0`
otherwise). Generates `DirichletCharacter.LFunctionTrivChar N (2 * s)` on `1 / 2 < s.re`. -/
noncomputable def rankinCharSqStretch (f : Newform N k) : ℕ → ℂ :=
  Abscissa.powerStretch 2 (fun n : ℕ ↦ if n = 0 then 0 else ((‖f.dirichletLift n‖ ^ 2 : ℝ) : ℂ))

/-- Definitional formula for `rankinCharSqStretch`. -/
theorem rankinCharSqStretch_def (f : Newform N k) :
    rankinCharSqStretch f = Abscissa.powerStretch 2
      (fun n : ℕ ↦ if n = 0 then 0 else ((‖f.dirichletLift n‖ ^ 2 : ℝ) : ℂ)) :=
  rfl

/-- `rankinCharSqStretch f` vanishes at `0`. -/
@[simp]
theorem rankinCharSqStretch_zero (f : Newform N k) : rankinCharSqStretch f 0 = 0 := by
  rw [rankinCharSqStretch_def]
  have h := Abscissa.powerStretch_pow (by decide : 1 ≤ 2)
    (fun n : ℕ ↦ if n = 0 then 0 else ((‖f.dirichletLift n‖ ^ 2 : ℝ) : ℂ)) 0
  simpa using h

/-- `rankinCharSqStretch f` equals `1` at `1`. -/
@[simp]
theorem rankinCharSqStretch_one (f : Newform N k) : rankinCharSqStretch f 1 = 1 := by
  rw [rankinCharSqStretch_def, Abscissa.powerStretch_apply_one (by decide : 1 ≤ 2)]
  simp

/-- Pointwise nonnegativity `0 ≤ rankinCharSqStretch f` in `ComplexOrder`. -/
theorem rankinCharSqStretch_nonneg (f : Newform N k) : 0 ≤ rankinCharSqStretch f := by
  rw [rankinCharSqStretch_def]
  refine Abscissa.powerStretch_nonneg fun n ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Evaluation of `rankinCharSqStretch f` at any square `m ^ 2` (`m ≠ 0`). -/
theorem rankinCharSqStretch_sq (f : Newform N k) {m : ℕ} (hm : m ≠ 0) :
    rankinCharSqStretch f (m ^ 2) = ((‖f.dirichletLift m‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinCharSqStretch_def, Abscissa.powerStretch_pow (by decide : 1 ≤ 2), ite_eq_right hm]

private lemma charNormSqSeq_eq_trivChar (f : Newform N k) (m : ℕ) :
    ((‖f.dirichletLift m‖ ^ 2 : ℝ) : ℂ) = (1 : DirichletCharacter ℂ N) m := by
  by_cases hcop : m.Coprime N
  · have hunit : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hcop
    rw [TwistedLog.norm_dirichletLift_of_coprime f hcop, one_pow, Complex.ofReal_one,
      MulChar.one_apply hunit]
  · have hnunit : ¬ IsUnit (m : ZMod N) := by rwa [ZMod.isUnit_iff_coprime]
    rw [f.dirichletLift_apply_eq_zero m hcop, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero,
      MulChar.map_nonunit _ hnunit]

/-- Upper bound `abscissaOfAbsConv (rankinCharSqStretch f) ≤ 1 / 2`. -/
theorem abscissaOfAbsConv_rankinCharSqStretch_le_half (f : Newform N k) :
    LSeries.abscissaOfAbsConv (rankinCharSqStretch f) ≤ ((1 / 2 : ℝ) : EReal) := by
  rw [← Abscissa.abscissaOfAbsConv_powerStretch_two_one]
  refine Abscissa.abscissaOfAbsConv_mono (rankinCharSqStretch_nonneg f) fun n _ ↦ ?_
  rw [rankinCharSqStretch_def]
  by_cases hex : ∃ m : ℕ, m ^ 2 = n
  · obtain ⟨m, rfl⟩ := hex
    rw [Abscissa.powerStretch_pow (by decide : 1 ≤ 2),
      Abscissa.powerStretch_pow (by decide : 1 ≤ 2)]
    simp only [Pi.one_apply]
    split_ifs
    · exact zero_le_one
    · rw [Complex.le_def, Complex.ofReal_re, Complex.one_re, Complex.ofReal_im, Complex.one_im]
      refine ⟨?_, rfl⟩
      have h1 : ‖f.dirichletLift m‖ ≤ 1 := f.dirichletLift.norm_le_one m
      nlinarith [norm_nonneg (f.dirichletLift m)]
  · push Not at hex
    rw [Abscissa.powerStretch_of_not_exists_pow hex, Abscissa.powerStretch_of_not_exists_pow hex]

/-- On `1 / 2 < s.re`, `rankinCharSqStretch f` is `LSeriesSummable` and sums to
`DirichletCharacter.LFunctionTrivChar N (2 * s)`. -/
theorem LSeries_rankinCharSqStretch_eq (f : Newform N k) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    LSeriesSummable (rankinCharSqStretch f) s ∧
      LSeries (rankinCharSqStretch f) s = DirichletCharacter.LFunctionTrivChar N (2 * s) := by
  have hsum : LSeriesSummable (rankinCharSqStretch f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_rankinCharSqStretch_le_half f).trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  refine ⟨hsum, ?_⟩
  have h2s : 1 < ((2 : ℂ) * s).re := by
    have hre : ((2 : ℂ) * s).re = 2 * s.re := by simp [Complex.mul_re]
    linarith
  rw [rankinCharSqStretch_def,
    show (2 : ℂ) * s = ((2 : ℕ) : ℂ) * s by norm_num,
    Abscissa.LSeries_powerStretch (by decide : 1 ≤ 2)]
  have hcongr : LSeries (fun n : ℕ ↦ if n = 0 then 0 else ((‖f.dirichletLift n‖ ^ 2 : ℝ) : ℂ))
      (((2 : ℕ) : ℂ) * s) = LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) (2 * s) := by
    rw [show (((2 : ℕ) : ℂ) * s) = 2 * s by norm_num]
    refine LSeries_congr (fun {m} hm ↦ ?_) (2 * s)
    rw [ite_eq_right hm, charNormSqSeq_eq_trivChar f m]
  rw [hcongr, show (((2 : ℕ) : ℂ) * s) = 2 * s by norm_num, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ N) h2s]

private lemma exists_sq_of_coprime_mul_sq {x y m : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hcop : x.Coprime y) (hm : m ^ 2 = x * y) :
    (∃ a : ℕ, a ^ 2 = x) ∧ (∃ b : ℕ, b ^ 2 = y) := by
  have heven_x : ∀ p ∈ x.primeFactors, Even (x.factorization p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hndvd_y : ¬ p ∣ y := fun hpy ↦
      hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpy)
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hm
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul hx hy, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd_y, add_zero] at hfac
    exact ⟨m.factorization p, by omega⟩
  have heven_y : ∀ p ∈ y.primeFactors, Even (y.factorization p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hndvd_x : ¬ p ∣ x := fun hpx ↦
      hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx (Nat.dvd_of_mem_primeFactors hp))
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hm
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul hx hy, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd_x, zero_add] at hfac
    exact ⟨m.factorization p, by omega⟩
  refine ⟨⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2), ?_⟩,
    ⟨∏ p ∈ y.primeFactors, p ^ (y.factorization p / 2), ?_⟩⟩
  · rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hx]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨c, hc⟩ := heven_x p hp
    rw [← pow_mul, show x.factorization p / 2 * 2 = x.factorization p by omega]
  · rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hy]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨c, hc⟩ := heven_y p hp
    rw [← pow_mul, show y.factorization p / 2 * 2 = y.factorization p by omega]

/-- Criterion transferring coprime multiplicativity of `b : ℕ → ℂ` (`b 0 = 0`, `b 1 = 1`) to
`(toArithmeticFunction b).IsMultiplicative`. -/
theorem isMultiplicative_toArithmeticFunction {b : ℕ → ℂ} (hb0 : b 0 = 0) (hb1 : b 1 = 1)
    (hmul : ∀ {x y : ℕ}, x.Coprime y → b (x * y) = b x * b y) :
    (toArithmeticFunction b).IsMultiplicative := by
  have hcoe : ⇑(toArithmeticFunction b) = b := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [toArithmeticFunction, hb0]
    · simp [toArithmeticFunction, hn]
  exact ⟨by rw [hcoe, hb1], fun hcop ↦ by rw [hcoe, hmul hcop]⟩

private lemma isMultiplicative_rankinCharSqStretch (f : Newform N k) :
    (toArithmeticFunction (rankinCharSqStretch f)).IsMultiplicative := by
  refine isMultiplicative_toArithmeticFunction (rankinCharSqStretch_zero f)
    (rankinCharSqStretch_one f) fun {x y} hcop ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  by_cases hsq : ∃ m : ℕ, m ^ 2 = x * y
  · obtain ⟨m, hm⟩ := hsq
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := exists_sq_of_coprime_mul_sq hx hy hcop hm
    have ha : a ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hb : b ≠ 0 := fun h0 ↦ hy (by simp [h0])
    have hab_sq : a ^ 2 * b ^ 2 = (a * b) ^ 2 := (mul_pow a b 2).symm
    rw [hab_sq, rankinCharSqStretch_sq f (mul_ne_zero ha hb),
      rankinCharSqStretch_sq f ha, rankinCharSqStretch_sq f hb,
      Nat.cast_mul, map_mul, norm_mul, mul_pow, Complex.ofReal_mul]
  · push Not at hsq
    have hnot : ¬ ((∃ a : ℕ, a ^ 2 = x) ∧ (∃ b : ℕ, b ^ 2 = y)) := by
      rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact hsq (a * b) (mul_pow a b 2)
    rw [rankinCharSqStretch_def, Abscissa.powerStretch_of_not_exists_pow hsq]
    rcases not_and_or.mp hnot with hnx | hny
    · push Not at hnx
      rw [Abscissa.powerStretch_of_not_exists_pow hnx, zero_mul]
    · push Not at hny
      rw [Abscissa.powerStretch_of_not_exists_pow hny, mul_zero]

private lemma rankinCharSqStretch_prime_pow (f : Newform N k) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    rankinCharSqStretch f (p ^ i) =
      if Even i then ((‖f.dirichletLift p‖ ^ i : ℝ) : ℂ) else 0 := by
  by_cases hi : Even i
  · obtain ⟨j, rfl⟩ := hi
    have h2j : p ^ (j + j) = (p ^ j) ^ 2 := by rw [← two_mul, mul_comm, pow_mul]
    rw [ite_eq_left ⟨j, rfl⟩, h2j, rankinCharSqStretch_sq f (pow_ne_zero j hp.ne_zero),
      Nat.cast_pow, map_pow, norm_pow, ← pow_mul, mul_comm j 2, two_mul]
  · rw [ite_eq_right hi, rankinCharSqStretch_def]
    refine Abscissa.powerStretch_of_not_exists_pow (fun m hm ↦ hi ?_) _
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hm
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_pow,
      Finsupp.single_eq_same] at hfac
    exact ⟨m.factorization p, by omega⟩

/-- **Global Cauchy--Ramanujan Dirichlet Convolution Decomposition**: for every newform
`f : Newform N k` (with zero Deligne hypotheses), `Convolution.rankinSelfCoeff f` equals the
Dirichlet convolution of `rankinCharSqStretch f` and `CuspBridge.normSqSeq (f.symmPowerCoeff 1)`. -/
theorem rankinSelfCoeff_eq_convolution (f : Newform N k) :
    Convolution.rankinSelfCoeff f =
      rankinCharSqStretch f ⍟ CuspBridge.normSqSeq (f.symmPowerCoeff 1) := by
  have hmul_lhs : (toArithmeticFunction (Convolution.rankinSelfCoeff f)).IsMultiplicative :=
    isMultiplicative_toArithmeticFunction (Convolution.rankinSelfCoeff_zero f)
      (Convolution.rankinSelfCoeff_one f) fun hcop ↦ Convolution.rankinSelfCoeff_mul f hcop
  have hmul_norm :
      (toArithmeticFunction (CuspBridge.normSqSeq (f.symmPowerCoeff 1))).IsMultiplicative :=
    isMultiplicative_toArithmeticFunction
      (by simp [CuspBridge.normSqSeq_apply]) (by simp [CuspBridge.normSqSeq_apply])
      fun hcop ↦ CuspBridge.normSqSeq_mul_of_coprime (fun _ _ hc ↦ f.symmPowerCoeff_mul 1 hc) hcop
  have hmul_rhs : (toArithmeticFunction (rankinCharSqStretch f) *
      toArithmeticFunction (CuspBridge.normSqSeq (f.symmPowerCoeff 1))).IsMultiplicative :=
    (isMultiplicative_rankinCharSqStretch f).mul hmul_norm
  have harith : toArithmeticFunction (Convolution.rankinSelfCoeff f) =
      toArithmeticFunction (rankinCharSqStretch f) *
        toArithmeticFunction (CuspBridge.normSqSeq (f.symmPowerCoeff 1)) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [hmul_lhs.multiplicative_factorization _ hn, hmul_rhs.multiplicative_factorization _ hn]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      dsimp only
      have hpp : p.Prime :=
        Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
      set r := n.factorization p
      have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hpp.ne_zero
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b ↦
          toArithmeticFunction (rankinCharSqStretch f) a *
            toArithmeticFunction (CuspBridge.normSqSeq (f.symmPowerCoeff 1)) b),
        Nat.sum_divisors_prime_pow hpp]
      simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, hpr_ne, ↓reduceIte]
      rw [Convolution.rankinSelfCoeff_prime_pow_eq_sum f hpp r]
      have hrewrite :
          (∑ k_1 ∈ Finset.range (r + 1),
            (if p ^ k_1 = 0 then 0 else rankinCharSqStretch f (p ^ k_1)) *
              if p ^ r / p ^ k_1 = 0 then 0
              else CuspBridge.normSqSeq (f.symmPowerCoeff 1) (p ^ r / p ^ k_1)) =
          ∑ i ∈ Finset.range (r + 1),
            (if Even i then
              ((‖f.dirichletLift p‖ ^ i * ‖f.symmPowerCoeff 1 (p ^ (r - i))‖ ^ 2 : ℝ) : ℂ)
            else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpi : p ^ i ≠ 0 := pow_ne_zero i hpp.ne_zero
        have hpri : p ^ (r - i) ≠ 0 := pow_ne_zero (r - i) hpp.ne_zero
        rw [Nat.pow_div hir hpp.pos, ite_eq_right hpi, ite_eq_right hpri,
          rankinCharSqStretch_prime_pow f hpp i, CuspBridge.normSqSeq_apply]
        split_ifs
        · rw [← Complex.ofReal_mul]
        · exact zero_mul _
      rw [hrewrite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ 2 * j) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ heq ↦ by omega) (fun i hi ↦ ?_) (fun j _ ↦ rfl)
      · rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, two_mul j⟩⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨j, rfl⟩ := hi.2
        exact ⟨j, Finset.mem_range.mpr (by omega), two_mul j⟩
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.convolution_map_zero]
  · rw [LSeries.convolution, ← harith]
    simp [toArithmeticFunction, hn]

/-- **Hecke's Unconditional Initial Abscissa Bound for `R_f`**: for every newform `f : Newform N k`
(zero Deligne assumptions), `LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 2`. -/
theorem abscissaOfAbsConv_rankinSelfCoeff_le_two (f : Newform N k) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 2 := by
  rw [rankinSelfCoeff_eq_convolution f]
  refine (LSeries.abscissaOfAbsConv_convolution_le _ _).trans (max_le ?_ ?_)
  · have hle : ((1 / 2 : ℝ) : EReal) ≤ ((2 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by norm_num)
    have h2 : ((2 : ℝ) : EReal) = (2 : EReal) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
      exact one_add_one_eq_two
    exact (abscissaOfAbsConv_rankinCharSqStretch_le_half f).trans (h2 ▸ hle)
  · exact CuspBridge.abscissaOfAbsConv_norm_sq_symmPowerCoeff_one_le_two f

/-- For every newform `f : Newform N k`, `abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≠ ⊤`. -/
theorem abscissaOfAbsConv_rankinSelfCoeff_ne_top (f : Newform N k) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≠ ⊤ := by
  have hlt : (2 : EReal) < ⊤ := by
    rw [← one_add_one_eq_two, ← EReal.coe_one, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  exact ((abscissaOfAbsConv_rankinSelfCoeff_le_two f).trans_lt hlt).ne

/-- **Unconditional Absolute Summability of `R_f` on `2 < s.re`**: holds for every newform
`f : Newform N k` without assuming Deligne's bound. -/
theorem LSeriesSummable_rankinSelfCoeff_of_two_lt_re (f : Newform N k) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (Convolution.rankinSelfCoeff f) s := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
    exact one_add_one_eq_two.symm
  exact (abscissaOfAbsConv_rankinSelfCoeff_le_two f).trans_lt
    (h2 ▸ EReal.coe_lt_coe_iff.mpr hs)

/-- **Ramanujan's Global Rankin--Selberg Identity**: whenever `1 / 2 < s.re` and the second-moment
series `CuspBridge.normSqSeq (f.symmPowerCoeff 1)` is `LSeriesSummable` at `s` (in particular for
all `2 < s.re` unconditionally), `LSeries (Convolution.rankinSelfCoeff f) s` equals
`DirichletCharacter.LFunctionTrivChar N (2 * s) * LSeries (normSqSeq (f.symmPowerCoeff 1)) s`. -/
theorem LSeries_rankinSelfCoeff_eq_mul_normSqSeq (f : Newform N k) {s : ℂ}
    (hs_half : (1 / 2 : ℝ) < s.re)
    (hsq : LSeriesSummable (CuspBridge.normSqSeq (f.symmPowerCoeff 1)) s) :
    LSeries (Convolution.rankinSelfCoeff f) s =
      DirichletCharacter.LFunctionTrivChar N (2 * s) *
        LSeries (CuspBridge.normSqSeq (f.symmPowerCoeff 1)) s := by
  obtain ⟨hb_sum, hb_eq⟩ := LSeries_rankinCharSqStretch_eq f hs_half
  rw [rankinSelfCoeff_eq_convolution f, LSeries_convolution' hb_sum hsq, hb_eq]

/-- **Zero-Deligne Rankin--Landau Abscissa Pullback (Step 1: `σ_a(R_f) ≤ 1`)**: if `σ₁ < 1` and
`G` is complex differentiable on `{w : ℂ | σ₁ < w.re}` agreeing with
`(w - 1) * LSeries (Convolution.rankinSelfCoeff f) w` for `2 < w.re`, then
`LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1`. -/
theorem abscissaOfAbsConv_rankinSelfCoeff_le_one_of_continuation (f : Newform N k)
    {σ₁ : ℝ} (hσ₁ : σ₁ < 1) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {w : ℂ | σ₁ < w.re})
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1 := by
  let F : ℂ → ℂ := fun w ↦ (w - 1)⁻¹ * G w
  have hsub : {z : ℂ | (1 : ℝ) < z.re} ⊆ {z : ℂ | σ₁ < z.re} :=
    fun z hz ↦ hσ₁.trans hz
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | (1 : ℝ) < w.re} := by
    intro w hw
    have hw_gt : (1 : ℝ) < w.re := hw
    have hw_ne : w - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at hre
      linarith
    exact ((differentiableWithinAt_id.sub_const (1 : ℂ)).inv hw_ne).mul ((hG.mono hsub) w hw)
  have h1 : (1 : EReal) = ((1 : ℝ) : EReal) := EReal.coe_one.symm
  rw [h1]
  refine PoleCancel.abscissaOfAbsConv_le_of_differentiableOn_of_eq_right
    (Convolution.rankinSelfCoeff_nonneg f) (abscissaOfAbsConv_rankinSelfCoeff_ne_top f)
    hF_diff (σ₀ := 2) fun w hw _ ↦ ?_
  have hw2 : 2 < w.re := (le_max_right (1 : ℝ) 2).trans_lt hw
  have hw_ne : w - 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [sub_re, one_re, zero_re] at hre
    linarith
  dsimp [F]
  rw [hG_eq w hw2, inv_mul_cancel_left₀ hw_ne]

/-- **Zero-Deligne Rankin--Landau Abscissa Pullback (Step 2: Continuation Across `1 < w.re`)**:
under the hypotheses of `abscissaOfAbsConv_rankinSelfCoeff_le_one_of_continuation`, `G w` agrees
with `(w - 1) * LSeries (Convolution.rankinSelfCoeff f) w` across the entire open half-plane
`{w : ℂ | 1 < w.re}`. -/
theorem eq_sub_one_mul_LSeries_rankinSelfCoeff_of_one_lt_re (f : Newform N k)
    {σ₁ : ℝ} (hσ₁ : σ₁ < 1) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {w : ℂ | σ₁ < w.re})
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w)
    {w : ℂ} (hw : 1 < w.re) :
    G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w := by
  have habsc := abscissaOfAbsConv_rankinSelfCoeff_le_one_of_continuation f hσ₁ hG hG_eq
  let F : ℂ → ℂ := fun z ↦ (z - 1)⁻¹ * G z
  have hsub : {z : ℂ | (1 : ℝ) < z.re} ⊆ {z : ℂ | σ₁ < z.re} :=
    fun z hz ↦ hσ₁.trans hz
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | (1 : ℝ) < z.re} := by
    intro z hz
    have hz_gt : (1 : ℝ) < z.re := hz
    have hz_ne : z - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at hre
      linarith
    exact ((differentiableWithinAt_id.sub_const (1 : ℂ)).inv hz_ne).mul ((hG.mono hsub) z hz)
  have hFeq : F w = LSeries (Convolution.rankinSelfCoeff f) w := by
    refine PoleCancel.eqOn_LSeries_of_differentiableOn_of_eq_right hF_diff (σ₀ := 2)
      (fun z hz _ ↦ ?_) w hw (habsc.trans_lt (by exact_mod_cast hw))
    have hz2 : 2 < z.re := (le_max_right (1 : ℝ) 2).trans_lt hz
    have hz_ne : z - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at hre
      linarith
    dsimp [F]
    rw [hG_eq z hz2, inv_mul_cancel_left₀ hz_ne]
  have hw_ne : w - 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [sub_re, one_re, zero_re] at hre
    linarith
  dsimp [F] at hFeq
  rw [← hFeq, mul_inv_cancel_left₀ hw_ne]

/-- **Zero-Deligne Second-Moment Reduction**: whenever
`abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1`, the second-moment sequence satisfies
`abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1`. -/
theorem abscissaOfAbsConv_normSq_le_one_of_rankinSelfCoeff_le_one (f : Newform N k)
    (hR : LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1) :
    LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1 := by
  refine (Abscissa.abscissaOfAbsConv_le_of_norm_le_re fun n _ ↦ ?_).trans hR
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact Convolution.norm_symmPowerCoeff_sq_le_re_rankinSelfCoeff f n

/-- **Zero-Deligne First-Moment Reduction**: whenever
`abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1`, both `f.symmPowerCoeff 1` and
`f.conj.symmPowerCoeff 1` have `abscissaOfAbsConv ≤ 1`. -/
theorem abscissaOfAbsConv_symmPowerCoeff_le_one_of_rankinSelfCoeff_le_one (f : Newform N k)
    (hR : LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1) :
    LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1 ∧
      LSeries.abscissaOfAbsConv (f.conj.symmPowerCoeff 1) ≤ 1 := by
  have h1 := CuspBridge.abscissaOfAbsConv_le_one_of_norm_sq_le_one
    (abscissaOfAbsConv_normSq_le_one_of_rankinSelfCoeff_le_one f hR)
  have hconj : LSeries.abscissaOfAbsConv (f.conj.symmPowerCoeff 1) ≤ 1 :=
    (Abscissa.abscissaOfAbsConv_le_of_norm_le_norm fun n _ ↦ by
      rw [TwistedLog.conj_symmPowerCoeff_one_eq, norm_conj]).trans h1
  exact ⟨h1, hconj⟩

end RankinAbscissaPullback

/-! ### 3. Local Cauchy Newton--Girard Algebra & Exact Formal Dirichlet Exponentials -/

section LocalNewtonAndExponentials

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Local one-variable Cauchy convolution `(a ⋆ b)_r = ∑_{i=0}^r a_i b_{r - i}` on `ℕ → ℂ`. -/
def localCauchyConv (a b : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (r + 1), a i * b (r - i)

/-- Definitional formula for `localCauchyConv`. -/
theorem localCauchyConv_def (a b : ℕ → ℂ) (r : ℕ) :
    localCauchyConv a b r = ∑ i ∈ Finset.range (r + 1), a i * b (r - i) :=
  rfl

/-- Commutativity of `localCauchyConv`. -/
theorem localCauchyConv_comm (a b : ℕ → ℂ) (r : ℕ) :
    localCauchyConv a b r = localCauchyConv b a r := by
  rw [localCauchyConv, localCauchyConv, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [add_tsub_cancel_right, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hi), mul_comm]

private lemma sum_range_tri (F : ℕ → ℕ → ℂ) (r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (i + 1), F m i) =
      ∑ m ∈ Finset.range (r + 1), ∑ u ∈ Finset.range (r - m + 1), F m (m + u) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ (fun i ↦ ∑ m ∈ Finset.range (i + 1), F m i), ih,
      Finset.sum_range_succ (fun m ↦ F m (r + 1)),
      Finset.sum_range_succ (fun m ↦ ∑ u ∈ Finset.range (r + 1 - m + 1), F m (m + u))]
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ r := Finset.mem_range_succ_iff.mp hm
    rw [show r + 1 - m + 1 = (r - m + 1) + 1 by omega,
      Finset.sum_range_succ (fun u ↦ F m (m + u)) (r - m + 1),
      show m + (r - m + 1) = r + 1 by omega]

/-- Single-root geometric Newton--Girard recurrence `(r + 1) γ^{r+1} = ∑_{m=0}^r γ^{m+1} γ^{r-m}`.
-/
theorem newtonGirard_pow (γ : ℂ) (r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * γ ^ (r + 1) =
      ∑ m ∈ Finset.range (r + 1), γ ^ (m + 1) * γ ^ (r - m) := by
  have hterm : ∀ m ∈ Finset.range (r + 1), γ ^ (m + 1) * γ ^ (r - m) = γ ^ (r + 1) :=
    fun m hm ↦ by
      have hmr : m ≤ r := Finset.mem_range_succ_iff.mp hm
      rw [← pow_add, show m + 1 + (r - m) = r + 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma newtonGirard_localCauchyConv_left (a b P : ℕ → ℂ)
    (ha : ∀ r, ((r + 1 : ℕ) : ℂ) * a (r + 1) =
      ∑ m ∈ Finset.range (r + 1), P (m + 1) * a (r - m)) (r : ℕ) :
    (∑ i ∈ Finset.range (r + 2), ((i : ℂ) * a i) * b (r + 1 - i)) =
      ∑ m ∈ Finset.range (r + 1), P (m + 1) * localCauchyConv a b (r - m) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have h1 : (∑ i ∈ Finset.range (r + 1), (((i + 1 : ℕ) : ℂ) * a (i + 1)) * b (r + 1 - (i + 1))) =
      ∑ i ∈ Finset.range (r + 1),
        ∑ m ∈ Finset.range (i + 1), P (m + 1) * a (i - m) * b (r - i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ha i, Nat.succ_sub_succ_eq_sub, Finset.sum_mul]
  rw [h1, sum_range_tri (fun m i ↦ P (m + 1) * a (i - m) * b (r - i)) r]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [localCauchyConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.add_sub_cancel_left, show r - (m + u) = r - m - u by omega]
  ring

/-- **Additive Newton--Girard Recurrence Under Cauchy Convolution**: if `a` has power sums `P` and
`b` has power sums `Q`, then `localCauchyConv a b` has power sums `P + Q`. -/
theorem newtonGirard_localCauchyConv (a b P Q : ℕ → ℂ)
    (ha : ∀ r, ((r + 1 : ℕ) : ℂ) * a (r + 1) =
      ∑ m ∈ Finset.range (r + 1), P (m + 1) * a (r - m))
    (hb : ∀ r, ((r + 1 : ℕ) : ℂ) * b (r + 1) =
      ∑ m ∈ Finset.range (r + 1), Q (m + 1) * b (r - m)) (r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * localCauchyConv a b (r + 1) =
      ∑ m ∈ Finset.range (r + 1), (P (m + 1) + Q (m + 1)) * localCauchyConv a b (r - m) := by
  have hsplit : ((r + 1 : ℕ) : ℂ) * localCauchyConv a b (r + 1) =
      (∑ i ∈ Finset.range (r + 2), ((i : ℂ) * a i) * b (r + 1 - i)) +
        ∑ j ∈ Finset.range (r + 2), ((j : ℂ) * b j) * a (r + 1 - j) := by
    have hrefl : (∑ j ∈ Finset.range (r + 2), ((j : ℂ) * b j) * a (r + 1 - j)) =
        ∑ i ∈ Finset.range (r + 2), a i * (((r + 1 - i : ℕ) : ℂ) * b (r + 1 - i)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r + 1 := Finset.mem_range_succ_iff.mp hi
      rw [show r + 2 - 1 - i = r + 1 - i by omega, Nat.sub_sub_self hir, mul_comm]
    rw [hrefl, ← Finset.sum_add_distrib, localCauchyConv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hcast : ((r + 1 : ℕ) : ℂ) = (i : ℂ) + ((r + 1 - i : ℕ) : ℂ) := by
      exact_mod_cast (Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)).symm
    rw [hcast]
    ring
  rw [hsplit, newtonGirard_localCauchyConv_left a b P ha r,
    newtonGirard_localCauchyConv_left b a Q hb r]
  simp_rw [localCauchyConv_comm b a]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplicativity of positive natural-cast complex powers `((x * y : ℕ) : ℂ) ^ z`. -/
theorem natCast_mul_cpow {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (z : ℂ) :
    ((x * y : ℕ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hx_c : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hy_c : (y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  have hxy_c : ((x * y : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hx hy)
  rw [Complex.cpow_def_of_ne_zero hxy_c, Complex.cpow_def_of_ne_zero hx_c,
    Complex.cpow_def_of_ne_zero hy_c, ← Complex.exp_add, ← Complex.natCast_log,
    ← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hx) (Nat.cast_ne_zero.mpr hy), Complex.ofReal_add, add_mul]

/-- Prime-power law `((p ^ r : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ r` for `p ≠ 0`. -/
theorem natCast_pow_cpow_eq {p : ℕ} (hp : p ≠ 0) (r : ℕ) (z : ℂ) :
    ((p ^ r : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ r := by
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpr_c : ((p ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r hp)
  rw [Complex.cpow_def_of_ne_zero hpr_c, Complex.cpow_def_of_ne_zero hp_c, ← Complex.exp_nat_mul,
    ← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

/-- Multiplicativity of the `z`-shifted `Sym¹` sequence `n ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ z`. -/
theorem isMultiplicative_shiftedSymmOne (g : Newform N k) (z : ℂ) :
    (toArithmeticFunction fun n : ℕ ↦ g.symmPowerCoeff 1 n * (n : ℂ) ^ z).IsMultiplicative := by
  refine isMultiplicative_toArithmeticFunction (by simp) (by simp) fun {x y} hcop ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [g.symmPowerCoeff_mul 1 hcop, natCast_mul_cpow hx hy z]
  ring

/-- Evaluating `(a ⍟ b) (p ^ r)` at a prime power reduces to `localCauchyConv`. -/
theorem convolution_prime_pow (a b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (a ⍟ b) (p ^ r) = localCauchyConv (fun i ↦ a (p ^ i)) (fun i ↦ b (p ^ i)) r := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun x y ↦ a x * b y), Nat.sum_divisors_prime_pow hp,
    localCauchyConv]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Finset.mem_range_succ_iff.mp hi) hp.pos]

/-- Two-factor Cauchy representation of `g.symmPowerCoeff 1 (p ^ r) * (p ^ r) ^ z`. -/
theorem shiftedSymmOne_prime_pow_eq_cauchy (g : Newform N k) (z : ℂ)
    {p : ℕ} (hp : p.Prime) {α β : ℂ} (hpair : g.unitarySatakeParameters p = {α, β}) (r : ℕ) :
    g.symmPowerCoeff 1 (p ^ r) * ((p ^ r : ℕ) : ℂ) ^ z =
      localCauchyConv (fun i ↦ (((p : ℂ) ^ z) * α) ^ i)
        (fun i ↦ (((p : ℂ) ^ z) * β) ^ i) r := by
  rw [g.symmPowerCoeff_prime_pow 1 hp r, hpair,
    ← Convolution.localSym1Coeff_eq_coeff_symmPowerLocalInvSeries,
    Convolution.localSym1Coeff_def, natCast_pow_cpow_eq hp.ne_zero r z, Finset.sum_mul,
    localCauchyConv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Finset.mem_range_succ_iff.mp hi
  have hpow : ((p : ℂ) ^ z) ^ r = ((p : ℂ) ^ z) ^ i * ((p : ℂ) ^ z) ^ (r - i) := by
    rw [← pow_add, Nat.add_sub_of_le hir]
  rw [hpow, mul_pow, mul_pow]
  ring

/-- Four-factor Cauchy representation of `Convolution.rankinSelfCoeff f (p ^ r)` at any prime `p`
(good or bad, zero Deligne). -/
theorem rankinSelfCoeff_prime_pow_eq_four_cauchy (f : Newform N k)
    {p : ℕ} (hp : p.Prime) {α β : ℂ} (hpair : f.unitarySatakeParameters p = {α, β}) (r : ℕ) :
    Convolution.rankinSelfCoeff f (p ^ r) =
      localCauchyConv
        (localCauchyConv
          (localCauchyConv (fun i ↦ (α * starRingEnd ℂ α) ^ i)
            (fun i ↦ (α * starRingEnd ℂ β) ^ i))
          (fun i ↦ (β * starRingEnd ℂ α) ^ i))
        (fun i ↦ (β * starRingEnd ℂ β) ^ i) r := by
  have hcpair : f.conj.unitarySatakeParameters p = {starRingEnd ℂ α, starRingEnd ℂ β} := by
    rw [Convolution.unitarySatakeParameters_conj, hpair, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons]
  have hpcoeff (P Q : PowerSeries ℂ) (e : ℕ) :
      (P * Q).coeff e = localCauchyConv (fun i ↦ P.coeff i) (fun i ↦ Q.coeff i) e :=
    PowerSeries.coeff_mul e P Q |>.trans
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * Q.coeff j) e)
  rw [Convolution.rankinSelfCoeff_prime_pow f hp r, hpair, hcpair,
    Convolution.rankinLocalInvSeries_pair, hpcoeff, localCauchyConv, localCauchyConv]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [PowerSeries.coeff_mk, hpcoeff, localCauchyConv, localCauchyConv]
  congr 1
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [PowerSeries.coeff_mk, hpcoeff, localCauchyConv, localCauchyConv]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

/-- **Exact Formal Dirichlet Exponential of `rankinSelfLogCoeff` (Unconditional, Zero Deligne)**:
`DirichletExp.dirichletExp (Convolution.rankinSelfLogCoeff f) = Convolution.rankinSelfCoeff f`. -/
theorem dirichletExp_rankinSelfLogCoeff (f : Newform N k) :
    DirichletExp.dirichletExp (Convolution.rankinSelfLogCoeff f) = Convolution.rankinSelfCoeff f :=
  dirichletExp_eq_of_primePow_recurrence
    (fun _ hn ↦ Convolution.rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn)
    (Convolution.rankinSelfCoeff_zero f) (Convolution.rankinSelfCoeff_one f)
    (fun hcop ↦ Convolution.rankinSelfCoeff_mul f hcop) fun {p} hp r ↦ by
      obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
      have hg3a := newtonGirard_localCauchyConv _ _
        (fun m ↦ (α * starRingEnd ℂ α) ^ m) (fun m ↦ (α * starRingEnd ℂ β) ^ m)
        (newtonGirard_pow _) (newtonGirard_pow _)
      have hg3b := newtonGirard_localCauchyConv _ _
        (fun m ↦ (α * starRingEnd ℂ α) ^ m + (α * starRingEnd ℂ β) ^ m)
        (fun m ↦ (β * starRingEnd ℂ α) ^ m) hg3a (newtonGirard_pow _)
      have hg3 := newtonGirard_localCauchyConv _ _
        (fun m ↦ ((α * starRingEnd ℂ α) ^ m + (α * starRingEnd ℂ β) ^ m) +
          (β * starRingEnd ℂ α) ^ m)
        (fun m ↦ (β * starRingEnd ℂ β) ^ m) hg3b (newtonGirard_pow _) r
      rw [rankinSelfCoeff_prime_pow_eq_four_cauchy f hp hpair (r + 1), hg3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rankinSelfCoeff_prime_pow_eq_four_cauchy f hp hpair (r - j),
        Convolution.rankinSelfLogCoeff_of_eq_pair f hp (Nat.succ_pos j) hpair]
      congr 1
      have hnorm :
          ((α * starRingEnd ℂ α) ^ (j + 1) + (α * starRingEnd ℂ β) ^ (j + 1)) +
            (β * starRingEnd ℂ α) ^ (j + 1) + (β * starRingEnd ℂ β) ^ (j + 1) =
          ((‖α ^ (j + 1) + β ^ (j + 1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_pow, map_pow]
        simp only [mul_pow]
        ring
      have hj_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [hnorm, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ hj_ne]

private lemma symmOneLogCoeff_apply (f : Newform N k) (n : ℕ) :
    TwistedLog.symmOneLogCoeff f n =
      if IsPrimePow n then f.symmPowerLogDerivCoeff 1 n / (n.factorization n.minFac : ℂ) else 0 :=
  rfl

/-- **Exact Formal Dirichlet Exponential of `symmOneLogCoeff` (Unconditional, Zero Deligne)**:
`DirichletExp.dirichletExp (TwistedLog.symmOneLogCoeff f) = f.symmPowerCoeff 1`. -/
theorem dirichletExp_symmOneLogCoeff (f : Newform N k) :
    DirichletExp.dirichletExp (TwistedLog.symmOneLogCoeff f) = f.symmPowerCoeff 1 :=
  dirichletExp_eq_of_primePow_recurrence
    (fun n hn ↦ by simp [symmOneLogCoeff_apply, hn])
    (f.symmPowerCoeff_zero 1) (f.symmPowerCoeff_one 1)
    (fun hcop ↦ f.symmPowerCoeff_mul 1 hcop) fun {p} hp r ↦ by
      obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
      have hcauchy (e : ℕ) : f.symmPowerCoeff 1 (p ^ e) =
          localCauchyConv (fun i ↦ α ^ i) (fun i ↦ β ^ i) e := by
        have h0 := shiftedSymmOne_prime_pow_eq_cauchy f 0 hp hpair e
        simpa using h0
      have hng := newtonGirard_localCauchyConv (fun i ↦ α ^ i) (fun i ↦ β ^ i)
        (fun m ↦ α ^ m) (fun m ↦ β ^ m) (newtonGirard_pow α) (newtonGirard_pow β) r
      rw [hcauchy (r + 1), hng]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcauchy (r - j)]
      congr 1
      have hm0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hmC : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hΛ : f.symmPowerLogDerivCoeff 1 (p ^ (j + 1)) = α ^ (j + 1) + β ^ (j + 1) := by
        rw [f.symmPowerLogDerivCoeff_of_eq_pair 1 hp (Nat.succ_pos j) hpair,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.succ_eq_add_one]
        ring
      simp only [symmOneLogCoeff_apply, hp.isPrimePow.pow hm0, ↓reduceIte,
        hp.pow_minFac hm0, hp.factorization_pow, Finsupp.single_eq_same, hΛ]
      exact (mul_div_cancel₀ _ hmC).symm

end LocalNewtonAndExponentials

/-! ### 4. Level-One Petersson Definiteness & 2D Lattice-Theta Inversion -/

section LevelOneThetaIntegral

open MeasureTheory Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

/-- Every point `τ ∈ ModularGroup.fd` satisfies `1 / 2 ≤ τ.im`. -/
theorem one_half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    (1 / 2 : ℝ) ≤ τ.im := by
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  nlinarith [τ.im_pos]

private lemma jacobiTheta₃_anti_local {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.jacobiTheta₃ u₂ ≤ Real.jacobiTheta₃ u₁ := by
  rw [Real.jacobiTheta₃_def, Real.jacobiTheta₃_def]
  exact (Real.summable_exp_neg_pi_mul_sq_int (hu₁.trans_le hle)).tsum_le_tsum
    (fun n ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hle (by nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)])))
    (Real.summable_exp_neg_pi_mul_sq_int hu₁)

private lemma riemannPsi_anti_local {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) :
    Real.riemannPsi u₂ ≤ Real.riemannPsi u₁ := by
  have h := jacobiTheta₃_anti_local hu₁ hle
  rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu₁,
    Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (hu₁.trans_le hle)] at h
  linarith

private lemma sqrt_mul_jacobiTheta₂Cos_zero {X : ℝ} (hX : 0 < X) :
    Real.sqrt X * Real.jacobiTheta₂Cos X 0 = Real.jacobiTheta₃ (1 / X) := by
  have h := congrArg (Real.sqrt X * ·) (Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum hX 0)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hX), one_mul] at h
  rw [h, Real.jacobiTheta₃_def]
  refine tsum_congr fun m ↦ ?_
  congr 1
  field_simp [hX.ne']
  ring

/-- Uniform growth bound `ϑ₃(u) ≤ ϑ₃(1) * (1 + √(1 / u))` for all `0 < u`. -/
theorem jacobiTheta₃_le_mul_one_add_sqrt_inv {u : ℝ} (hu : 0 < u) :
    Real.jacobiTheta₃ u ≤ Real.jacobiTheta₃ 1 * (1 + Real.sqrt (1 / u)) := by
  by_cases hu1 : 1 ≤ u
  · calc Real.jacobiTheta₃ u
        ≤ Real.jacobiTheta₃ 1 := jacobiTheta₃_anti_local zero_lt_one hu1
      _ ≤ Real.jacobiTheta₃ 1 * (1 + Real.sqrt (1 / u)) := by
          have h1 : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
          nlinarith [Real.sqrt_nonneg (1 / u)]
  · push Not at hu1
    have hinv1 : 1 ≤ 1 / u := (one_le_div hu).mpr hu1.le
    have htrans := Real.jacobiTheta₃_inv (one_div_pos.mpr hu)
    rw [one_div_one_div] at htrans
    rw [htrans]
    have hle := jacobiTheta₃_anti_local zero_lt_one hinv1
    have hnn : 0 ≤ Real.jacobiTheta₃ 1 := Real.jacobiTheta₃_nonneg 1
    nlinarith [mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (1 / u))]

private lemma latticeTheta_anti_fst {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (w : ℍ) :
    Real.latticeTheta t₂ w ≤ Real.latticeTheta t₁ w := by
  rw [Real.latticeTheta_def, Real.latticeTheta_def]
  exact (Real.summable_latticeTheta_term (ht₁.trans_le hle) w).tsum_le_tsum
    (fun p ↦ Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr Real.pi_pos.le))
        (div_nonneg (sq_nonneg _) w.im_pos.le))
    (Real.summable_latticeTheta_term ht₁ w)

/-- Montgomery's Jacobi-theta upper bound on `θ(t, w) - 1` for `0 < t` and `w : ℍ`. -/
theorem latticeTheta_sub_one_le_two_psi {t : ℝ} (ht : 0 < t) (w : ℍ) :
    Real.latticeTheta t w - 1 ≤
      2 * Real.riemannPsi (t / w.im) +
        2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by
  have hy : 0 < w.im := w.im_pos
  have hX : 0 < w.im / t := div_pos hy ht
  have hu : 0 < t / w.im := div_pos ht hy
  have h1d : 1 / (w.im / t) = t / w.im := one_div_div w.im t
  have hfirst : Real.sqrt (w.im / t) * Real.jacobiTheta₂Cos (w.im / t) 0 =
      1 + 2 * Real.riemannPsi (t / w.im) := by
    rw [sqrt_mul_jacobiTheta₂Cos_zero hX, h1d,
      Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi hu]
  rw [Real.latticeTheta_eq_add_tsum_nat ht w, hfirst]
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := fun n₁ n₂ h ↦
    Nat.succ_injective (Int.ofNat.inj h)
  have htail :
      ∑' n : ℕ, Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re) ≤
        Real.jacobiTheta₃ (w.im / t) * Real.riemannPsi (t * w.im) := by
    have hsum1 : Summable fun n : ℕ ↦
        Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re) :=
      ((Real.summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos ht w).comp_injective hinj).congr
        fun n ↦ by simp
    have hsum2 : Summable fun n : ℕ ↦
        Real.jacobiTheta₃ (w.im / t) *
          Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (t * w.im)) :=
      (Real.summable_exp_neg_pi_mul_sq_nat (mul_pos ht hy)).mul_left _
    rw [Real.riemannPsi_def, ← tsum_mul_left]
    refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
    have harg : -t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2 =
        -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (t * w.im) := by ring
    rw [harg, mul_comm (Real.jacobiTheta₃ (w.im / t))]
    exact mul_le_mul_of_nonneg_left (Real.jacobiTheta₂Cos_le_jacobiTheta₃ hX _) (Real.exp_pos _).le
  have hinv := Real.jacobiTheta₃_inv hX
  rw [h1d] at hinv
  have hmul :
      2 * Real.sqrt (w.im / t) *
          (∑' n : ℕ, Real.exp (-t * Real.pi * w.im * ((n + 1 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (w.im / t) (((n + 1 : ℕ) : ℝ) * w.re)) ≤
        2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by
    calc 2 * Real.sqrt (w.im / t) * _
        ≤ 2 * Real.sqrt (w.im / t) * (Real.jacobiTheta₃ (w.im / t) * Real.riemannPsi (t * w.im)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 * (Real.sqrt (w.im / t) * Real.jacobiTheta₃ (w.im / t)) * Real.riemannPsi (t * w.im) :=
          by ring
      _ = 2 * Real.jacobiTheta₃ (t / w.im) * Real.riemannPsi (t * w.im) := by rw [← hinv]
  linarith

/-- Uniform exponential cusp decay `|f(τ)|² y^k ≤ C e^{-a y}` on `ModularGroup.fd` for any
`f ∈ S_k(Γ_1(1))`. -/
theorem exists_petersson_self_exp_decay_levelOne {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    ∃ (C a : ℝ), 0 < C ∧ 0 < a ∧ ∀ τ ∈ ModularGroup.fd,
      Complex.normSq (f τ) * τ.im ^ k ≤ C * Real.exp (-a * τ.im) := by
  obtain ⟨a, ha, hbigO⟩ :=
    (CuspFormClass.zero_at_infty f).petersson_exp_decay_left k ((Gamma1 1).map (mapGL ℝ)) f
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C₀, hC₀_ev⟩ := hbigO
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hC₀_ev
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hC₀_ev
  obtain ⟨B, hB⟩ :=
    CuspFormClass.petersson_bounded_left k ((Gamma1 1).map (mapGL ℝ)) f f
  let Y₁ : ℝ := max Y₀ 1
  let C₁ : ℝ := max (max C₀ 1) (max B 1 * Real.exp (a * Y₁))
  refine ⟨C₁, a, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _)), ha,
    fun τ _ ↦ ?_⟩
  have hf_eq : Complex.normSq (f τ) * τ.im ^ k = ‖petersson k f f τ‖ := by
    rw [petersson_self_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k))]
  rw [hf_eq]
  by_cases hy : Y₁ ≤ τ.im
  · have h1 : ‖petersson k f f τ‖ ≤ C₀ * Real.exp (-a * τ.im) := by
      have hspec := hY₀ τ.im ((le_max_left Y₀ 1).trans hy) τ rfl
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at hspec
    have hC₀_le : C₀ ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.exp_pos _).le)
  · push Not at hy
    have hBτ : ‖petersson k f f τ‖ ≤ max B 1 := (hB τ).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (a * Y₁) * Real.exp (-a * τ.im) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖petersson k f f τ‖
        ≤ max B 1 * (Real.exp (a * Y₁) * Real.exp (-a * τ.im)) :=
          hBτ.trans (le_mul_of_one_le_right (by positivity) hexp)
      _ = (max B 1 * Real.exp (a * Y₁)) * Real.exp (-a * τ.im) := by ring
      _ ≤ C₁ * Real.exp (-a * τ.im) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Real-valued Petersson self-pairing `∫_{𝒟} |f(τ)|² y^k dμ(τ)` of a level-`1`, weight-`k` cusp
form `f ∈ S_k(Γ_1(1))` over the standard fundamental domain `ModularGroup.fd`. -/
noncomputable def levelOnePeterssonSelf {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) : ℝ :=
  ∫ τ in ModularGroup.fd, Complex.normSq (f τ) * τ.im ^ k

/-- Definitional formula for `levelOnePeterssonSelf`. -/
theorem levelOnePeterssonSelf_def {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    levelOnePeterssonSelf f = ∫ τ in ModularGroup.fd, Complex.normSq (f τ) * τ.im ^ k :=
  rfl

/-- Complex coercion of `levelOnePeterssonSelf f` equals `CuspForm.peterssonInnerFd f f`. -/
theorem ofReal_levelOnePeterssonSelf {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    (levelOnePeterssonSelf f : ℂ) = CuspForm.peterssonInnerFd f f :=
  (CuspForm.peterssonInnerFd_def f f).symm ▸
    (UpperHalfPlane.peterssonInner_self_eq_ofReal k ModularGroup.fd f).symm

/-- Nonnegativity `0 ≤ levelOnePeterssonSelf f`. -/
theorem levelOnePeterssonSelf_nonneg {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    0 ≤ levelOnePeterssonSelf f :=
  setIntegral_nonneg ModularGroup.isClosed_fd.measurableSet fun τ _ ↦
    mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le k)

/-- **Petersson Definiteness**: `levelOnePeterssonSelf f = 0 ↔ f = 0`. -/
@[simp]
theorem levelOnePeterssonSelf_eq_zero_iff {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    levelOnePeterssonSelf f = 0 ↔ f = 0 := by
  rw [← Complex.ofReal_eq_zero, ofReal_levelOnePeterssonSelf,
    CuspForm.peterssonInnerFd_self_eq_zero]

/-- **Strict Petersson Positivity**: `0 < levelOnePeterssonSelf f ↔ f ≠ 0`. -/
theorem levelOnePeterssonSelf_pos_iff {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    0 < levelOnePeterssonSelf f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, levelOnePeterssonSelf_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨levelOnePeterssonSelf_nonneg f, h⟩⟩

/-- Level-one 2D lattice-theta cusp integral `Φ_f(t) = ∫_{𝒟} |f(τ)|² y^k θ(t, τ) dμ(τ)` for
`0 < t` (extended by `0` outside `0 < t`). -/
noncomputable def levelOneThetaIntegral {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) (t : ℝ) : ℂ :=
  if 0 < t then
    ((∫ τ in ModularGroup.fd, Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ : ℝ) : ℂ)
  else 0

/-- Evaluation of `levelOneThetaIntegral f t` for `0 < t`. -/
theorem levelOneThetaIntegral_of_pos {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t : ℝ} (ht : 0 < t) :
    levelOneThetaIntegral f t =
      ((∫ τ in ModularGroup.fd, Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ : ℝ) : ℂ) :=
  ite_eq_left_iff.mpr fun hnt ↦ False.elim (hnt ht)

private lemma levelOneTheta_majorant {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ ModularGroup.fd, ∀ t ≥ t₀,
      Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ ≤ B := by
  obtain ⟨Cf, a, hCf, ha, hf_dec⟩ := exists_petersson_self_exp_decay_levelOne f
  let Cθ : ℝ := Real.jacobiTheta₃ 1 * (1 + 2 * Real.riemannPsi (t₀ / 2))
  have hCθ_nn : 0 ≤ Cθ :=
    mul_nonneg (Real.jacobiTheta₃_nonneg 1) (by linarith [Real.riemannPsi_nonneg (t₀ / 2)])
  let B : ℝ := Cf * (1 + Cθ * (2 + 1 / (a * t₀)))
  refine ⟨B, by positivity, fun τ hτ t ht ↦ ?_⟩
  have hy_lo : (1 / 2 : ℝ) ≤ τ.im := one_half_le_im_of_mem_fd hτ
  have hθ_le : Real.latticeTheta t τ ≤ Real.latticeTheta t₀ τ := latticeTheta_anti_fst ht₀ ht τ
  have hsub := latticeTheta_sub_one_le_two_psi ht₀ τ
  have h2psi : 1 + 2 * Real.riemannPsi (t₀ / τ.im) = Real.jacobiTheta₃ (t₀ / τ.im) :=
    (Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi (div_pos ht₀ τ.im_pos)).symm
  have hpsi_prod : Real.riemannPsi (t₀ * τ.im) ≤ Real.riemannPsi (t₀ / 2) :=
    riemannPsi_anti_local (half_pos ht₀) (by nlinarith)
  have hθ3_bound : Real.jacobiTheta₃ (t₀ / τ.im) ≤
      Real.jacobiTheta₃ 1 * (1 + Real.sqrt (τ.im / t₀)) := by
    simpa [one_div_div] using jacobiTheta₃_le_mul_one_add_sqrt_inv (div_pos ht₀ τ.im_pos)
  have hθ_τ : Real.latticeTheta t₀ τ ≤ Cθ * (1 + Real.sqrt (τ.im / t₀)) := by
    have h1 : Real.latticeTheta t₀ τ ≤
        Real.jacobiTheta₃ (t₀ / τ.im) * (1 + 2 * Real.riemannPsi (t₀ / 2)) := by
      nlinarith [Real.jacobiTheta₃_nonneg (t₀ / τ.im), hsub, h2psi, hpsi_prod]
    calc Real.latticeTheta t₀ τ
        ≤ (Real.jacobiTheta₃ 1 * (1 + Real.sqrt (τ.im / t₀))) *
            (1 + 2 * Real.riemannPsi (t₀ / 2)) :=
          h1.trans (mul_le_mul_of_nonneg_right hθ3_bound
            (by linarith [Real.riemannPsi_nonneg (t₀ / 2)]))
      _ = Cθ * (1 + Real.sqrt (τ.im / t₀)) := by ring
  have hsqrt_le : 1 + Real.sqrt (τ.im / t₀) ≤ 2 + τ.im / t₀ := by
    have h1 : Real.sqrt (τ.im / t₀) ≤ 1 + τ.im / t₀ := by
      nlinarith [Real.sq_sqrt (div_nonneg τ.im_pos.le ht₀.le),
        sq_nonneg (Real.sqrt (τ.im / t₀) - 1)]
    linarith
  have hexp_lin : (2 + τ.im / t₀) * Real.exp (-a * τ.im) ≤ 2 + 1 / (a * t₀) := by
    have ha_le : a * τ.im ≤ Real.exp (a * τ.im) := by
      linarith [Real.add_one_le_exp (a * τ.im)]
    have h1 : Real.exp (-a * τ.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [τ.im_pos])
    have h2 : (τ.im / t₀) * Real.exp (-a * τ.im) ≤ 1 / (a * t₀) := by
      rw [show -a * τ.im = -(a * τ.im) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      calc τ.im / t₀ = (1 / (a * t₀)) * (a * τ.im) := by field_simp [ha.ne', ht₀.ne']
        _ ≤ (1 / (a * t₀)) * Real.exp (a * τ.im) :=
            mul_le_mul_of_nonneg_left ha_le (by positivity)
    nlinarith
  calc Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ
      ≤ (Cf * Real.exp (-a * τ.im)) * (Cθ * (2 + τ.im / t₀)) :=
        mul_le_mul (hf_dec τ hτ) (hθ_le.trans (hθ_τ.trans
          (mul_le_mul_of_nonneg_left hsqrt_le hCθ_nn))) (Real.latticeTheta_nonneg t τ)
          (by positivity)
    _ = Cf * (Cθ * ((2 + τ.im / t₀) * Real.exp (-a * τ.im))) := by ring
    _ ≤ Cf * (1 + Cθ * (2 + 1 / (a * t₀))) := by
        nlinarith [mul_le_mul_of_nonneg_left hexp_lin hCθ_nn]

private lemma continuous_levelOneTheta_integrand {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t : ℝ} (ht : 0 < t) :
    Continuous fun τ : ℍ ↦ Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ := by
  have hpet_cont : Continuous fun τ : ℍ ↦ Complex.normSq (f τ) * τ.im ^ k := by
    have h1 : (fun τ : ℍ ↦ Complex.normSq (f τ) * τ.im ^ k) =
        fun τ ↦ (petersson k f f τ).re := by
      ext τ
      rw [petersson_self_eq_ofReal, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp
      (petersson_continuous k (ModularFormClass.continuous f) (ModularFormClass.continuous f))
  have hcoord : Continuous fun τ : ℍ ↦ (t, τ.re, τ.im) :=
    continuous_const.prodMk (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
  have hθ_cont : Continuous fun τ : ℍ ↦ Real.latticeTheta t τ :=
    (Real.contDiffOn_latticeTheta.continuousOn.comp_continuous hcoord
      fun τ ↦ ⟨ht, mem_univ _, τ.im_pos⟩).congr fun τ ↦ by
      simp only [Function.comp_apply, UpperHalfPlane.re_add_im τ, UpperHalfPlane.ofComplex_apply]
  exact hpet_cont.mul hθ_cont

private lemma integrableOn_petersson_levelOne_fd {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    IntegrableOn (fun τ : ℍ ↦ Complex.normSq (f τ) * τ.im ^ k) ModularGroup.fd volume := by
  have h := (integrableOn_petersson_fd_left k ((Gamma1 1).map (mapGL ℝ)) f f).re
  refine h.congr_fun (fun τ _ ↦ ?_) ModularGroup.isClosed_fd.measurableSet
  dsimp only
  rw [petersson_self_eq_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

private lemma integrableOn_levelOneTheta_fd {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℍ ↦ Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ)
      ModularGroup.fd volume := by
  obtain ⟨B, _, hB⟩ := levelOneTheta_majorant f ht
  exact IntegrableOn.of_bound ModularGroup.volume_fd_lt_top
    ((continuous_levelOneTheta_integrand f ht).measurable.aestronglyMeasurable.restrict) B
    ((ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr (ae_of_all _ fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _)
        (zpow_nonneg τ.im_pos.le k)) (Real.latticeTheta_nonneg t τ))]
      exact hB τ hτ t le_rfl))

/-- Integrability on `ModularGroup.fd` of `|f(τ)|² y^k (θ(t, τ) - 1)` for `0 < t`. -/
theorem integrableOn_levelOneTheta_sub_one {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℍ ↦ Complex.normSq (f τ) * τ.im ^ k * (Real.latticeTheta t τ - 1))
      ModularGroup.fd volume := by
  refine ((integrableOn_levelOneTheta_fd f ht).sub
    (integrableOn_petersson_levelOne_fd f)).congr_fun
    (fun τ _ ↦ ?_) ModularGroup.isClosed_fd.measurableSet
  dsimp only [Pi.sub_apply]
  ring

/-- Difference `levelOneThetaIntegral f t - levelOnePeterssonSelf f` as a single integral over `𝒟`
for `0 < t`. -/
theorem levelOneThetaIntegral_sub_eq_setIntegral {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t : ℝ} (ht : 0 < t) :
    levelOneThetaIntegral f t - (levelOnePeterssonSelf f : ℂ) =
      ((∫ τ in ModularGroup.fd,
        Complex.normSq (f τ) * τ.im ^ k * (Real.latticeTheta t τ - 1) : ℝ) : ℂ) := by
  rw [levelOneThetaIntegral_of_pos f ht, levelOnePeterssonSelf_def, ← Complex.ofReal_sub,
    ← MeasureTheory.integral_sub (integrableOn_levelOneTheta_fd f ht)
      (integrableOn_petersson_levelOne_fd f)]
  congr 1
  exact setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun _ _ ↦ by ring

/-- Continuity of `levelOneThetaIntegral f` on `Ioi 0`. -/
theorem continuousOn_levelOneThetaIntegral {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    ContinuousOn (levelOneThetaIntegral f) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t₀ (ht₀ : 0 < t₀) ↦ ?_
  have hev : levelOneThetaIntegral f =ᶠ[𝓝 t₀] fun t ↦
      ((∫ τ in ModularGroup.fd,
        Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t (ht : 0 < t)
    exact levelOneThetaIntegral_of_pos f ht
  refine ContinuousAt.congr ?_ hev.symm
  obtain ⟨B, _, hB⟩ := levelOneTheta_majorant f (half_pos ht₀)
  have hreal : ContinuousAt
      (fun t : ℝ ↦ ∫ τ in ModularGroup.fd,
        Complex.normSq (f τ) * τ.im ^ k * Real.latticeTheta t τ) t₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
    · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht₀)] with t (ht : t₀ / 2 < t)
      exact (continuous_levelOneTheta_integrand f
        ((half_pos ht₀).trans ht)).measurable.aestronglyMeasurable.restrict
    · filter_upwards [isOpen_Ioi.mem_nhds (half_lt_self ht₀)] with t (ht : t₀ / 2 < t)
      refine (ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr
        (ae_of_all _ fun τ hτ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _)
        (zpow_nonneg τ.im_pos.le k)) (Real.latticeTheta_nonneg t τ))]
      exact hB τ hτ t ht.le
    · exact integrableOn_const ModularGroup.volume_fd_lt_top.ne
    · refine (ae_restrict_iff' ModularGroup.isClosed_fd.measurableSet).mpr
        (ae_of_all _ fun τ _ ↦ ?_)
      exact continuousAt_const.mul
        ((Real.contDiffOn_latticeTheta_fst τ).continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht₀))
  exact Complex.continuous_ofReal.continuousAt.comp hreal

/-- **Modular Inversion Law**: `Φ_f(1 / t) = t • Φ_f(t)` for every `0 < t`. -/
theorem levelOneThetaIntegral_inv {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {t : ℝ} (ht : 0 < t) :
    levelOneThetaIntegral f (1 / t) = ((1 : ℂ) * ↑(t ^ (1 : ℝ))) • levelOneThetaIntegral f t := by
  rw [levelOneThetaIntegral_of_pos f (one_div_pos.mpr ht), levelOneThetaIntegral_of_pos f ht]
  simp only [Real.rpow_one, one_mul, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
  have hinv := Real.latticeTheta_inv ht τ
  rw [one_div, hinv]
  ring

/-- Sub-exponential decay `e^{-c √t} = O(t ^ r)` as `t → ∞` for every `0 < c` and `r : ℝ`. -/
theorem exp_neg_mul_sqrt_isBigO_rpow {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun t : ℝ ↦ Real.exp (-c * Real.sqrt t)) =O[atTop] fun t : ℝ ↦ t ^ r := by
  by_cases hr : 0 ≤ r
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r),
      one_mul]
    exact (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])).trans
      (Real.one_le_rpow ht hr)
  · push Not at hr
    let m : ℕ := Nat.ceil (-2 * r)
    have hm_ge : -2 * r ≤ (m : ℝ) := Nat.le_ceil (-2 * r)
    refine IsBigO.of_bound ((Nat.factorial m : ℝ) / c ^ m) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hpow_fac := Real.pow_div_factorial_le_exp (c * Real.sqrt t) (by positivity) m
    have hpos_den : 0 < c ^ m * (Real.sqrt t) ^ m := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : (c ^ m * (Real.sqrt t) ^ m * Real.exp (-c * Real.sqrt t)) /
        (Nat.factorial m : ℝ) ≤ 1 := by
      calc (c ^ m * (Real.sqrt t) ^ m * Real.exp (-c * Real.sqrt t)) / (Nat.factorial m : ℝ)
          = (c * Real.sqrt t) ^ m / (Nat.factorial m : ℝ) * Real.exp (-c * Real.sqrt t) := by
            rw [mul_pow, div_mul_eq_mul_div]
        _ ≤ Real.exp (c * Real.sqrt t) * Real.exp (-c * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right hpow_fac (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add, show c * Real.sqrt t + -c * Real.sqrt t = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (-c * Real.sqrt t) ≤
        ((Nat.factorial m : ℝ) / c ^ m) * ((Real.sqrt t) ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ hpos_den]
      have hmul := (div_le_iff₀ hfac_pos).mp h1
      linarith
    have hpow_t : ((Real.sqrt t) ^ m)⁻¹ ≤ t ^ r := by
      have heq : ((Real.sqrt t) ^ m)⁻¹ = t ^ (-(m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
          ← Real.rpow_neg ht0.le]
        congr 1
        ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r)]
    exact h2.trans (mul_le_mul_of_nonneg_left hpow_t (by positivity))

end LevelOneThetaIntegral

end ModularSymbols.RankinEdge.PoleSynthesis
