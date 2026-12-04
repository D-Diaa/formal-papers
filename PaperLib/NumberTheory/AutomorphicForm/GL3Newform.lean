module

public import PaperLib.NumberTheory.AutomorphicForm.CubicSchur
public import PaperLib.NumberTheory.Automorphic.SL3Maass.SpectralTest
public import PaperLib.NumberTheory.LSeries.Uncompleted
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Spherical $\mathrm{GL}_3$ Cuspidal Newforms, induced $\mathrm{GL}_2$ Forms, and Oldforms

Spherical automorphic newform data, Satake-reconstructed Fourier--Whittaker and log-derivative
coefficients, contragredient duality, induced $\mathrm{GL}_2$ Maass newform parameters, and
Gram--Schmidt oldform translates:
* **Multiplicative Hecke and log-derivative coefficients**:
  `AutomorphicForm.gl3HeckeCoeffFromSatake`, `AutomorphicForm.gl3LogDerivCoeffFromSatake`, and
  `AutomorphicForm.gl3LFunctionCard`;
* **Spherical $\mathrm{GL}_3$ cuspidal newforms and contragredients**:
  `AutomorphicForm.GL3CuspNewform`, `AutomorphicForm.GL3CuspNewform.contragredient`, unramified and
  ramified Hecke/log-derivative evaluations, and zero equivalence with completed $L$-functions on
  $\Re(s) \ge 1/2$;
* **Induced $\mathrm{GL}_2$ Maass newforms, oldforms, and minimal Eisenstein series**:
  `AutomorphicForm.GL2MaassNewform`, `AutomorphicForm.unorthOldCoeff0`,
  `AutomorphicForm.unorthOldCoeff1`, `AutomorphicForm.unorthOldCoeff2`,
  `AutomorphicForm.gramSchmidtOldCoeff`, and `AutomorphicForm.minEisensteinCoeff`.

## Main declarations

- Satake-reconstructed coefficients and $L$-function card:
  `AutomorphicForm.gl3HeckeCoeffFromSatake`, `AutomorphicForm.gl3LogDerivCoeffFromSatake`,
  `AutomorphicForm.gl3LFunctionCard`.
- Spherical $\mathrm{GL}_3$ newforms: `AutomorphicForm.GL3CuspNewform`,
  `AutomorphicForm.GL3CuspNewform.heckeCoeff`, `AutomorphicForm.GL3CuspNewform.logDerivCoeff`,
  `AutomorphicForm.GL3CuspNewform.toLFunctionCard`, `AutomorphicForm.GL3CuspNewform.lFunction`,
  `AutomorphicForm.GL3CuspNewform.contragredient`.
- Induced $\mathrm{GL}_2$ forms, oldforms, and minimal Eisenstein coefficients:
  `AutomorphicForm.GL2MaassNewform`, `AutomorphicForm.unorthOldCoeff0`,
  `AutomorphicForm.unorthOldCoeff1`, `AutomorphicForm.unorthOldCoeff2`,
  `AutomorphicForm.gramSchmidtOldCoeff`, `AutomorphicForm.minEisensteinCoeff`.
-/

@[expose] public section

open Complex ComplexConjugate

namespace AutomorphicForm

open PaperLib.AutomorphicForm

/-! ### 1. Spherical $\mathrm{GL}_3$ Cuspidal Newforms, Hecke Coefficients, and Contragredient -/
section GL3Newforms

/-- Multiplicative $\mathrm{GL}_3$ Fourier--Whittaker coefficients reconstructed from local Satake
triples via `AutomorphicForm.cubicSchurEval`. Returns $0$ if $m = 0$ or $n = 0$. -/
noncomputable def gl3HeckeCoeffFromSatake (satake : ℕ → Fin 3 → ℂ) (m n : ℕ) : ℂ :=
  if m = 0 ∨ n = 0 then 0
  else ∏ q ∈ (m * n).primeFactors, cubicSchurEval
    (m.factorization q) (n.factorization q) (satake q 0) (satake q 1) (satake q 2)

/-- Definitional unfolding of `AutomorphicForm.gl3HeckeCoeffFromSatake`. -/
lemma gl3HeckeCoeffFromSatake_def (satake : ℕ → Fin 3 → ℂ) (m n : ℕ) :
    gl3HeckeCoeffFromSatake satake m n = if m = 0 ∨ n = 0 then 0
      else ∏ q ∈ (m * n).primeFactors, cubicSchurEval
        (m.factorization q) (n.factorization q) (satake q 0) (satake q 1) (satake q 2) := rfl

@[simp, grind =]
theorem gl3HeckeCoeffFromSatake_one_one (satake : ℕ → Fin 3 → ℂ) :
    gl3HeckeCoeffFromSatake satake 1 1 = 1 := by simp [gl3HeckeCoeffFromSatake_def]

@[simp, grind =]
theorem gl3HeckeCoeffFromSatake_zero_left (satake : ℕ → Fin 3 → ℂ) (n : ℕ) :
    gl3HeckeCoeffFromSatake satake 0 n = 0 := by simp [gl3HeckeCoeffFromSatake_def]

@[simp, grind =]
theorem gl3HeckeCoeffFromSatake_zero_right (satake : ℕ → Fin 3 → ℂ) (m : ℕ) :
    gl3HeckeCoeffFromSatake satake m 0 = 0 := by simp [gl3HeckeCoeffFromSatake_def]

/-- Prime-power evaluation of `AutomorphicForm.gl3HeckeCoeffFromSatake`. -/
theorem gl3HeckeCoeffFromSatake_prime_pow (satake : ℕ → Fin 3 → ℂ) {q : ℕ} (hq : q.Prime)
    (k l : ℕ) :
    gl3HeckeCoeffFromSatake satake (q ^ k) (q ^ l) =
      cubicSchurEval k l (satake q 0) (satake q 1) (satake q 2) := by
  rw [gl3HeckeCoeffFromSatake_def, ite_eq_right (by simp [hq.ne_zero]), ← pow_add]
  by_cases hkl : k + l = 0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    simp
  · rw [Nat.primeFactors_pow q hkl, hq.primeFactors, Finset.prod_singleton,
      hq.factorization_pow, hq.factorization_pow]; simp

/-- Multiplicativity of `AutomorphicForm.gl3HeckeCoeffFromSatake` on coprime index pairs. -/
theorem gl3HeckeCoeffFromSatake_mul_of_coprime (satake : ℕ → Fin 3 → ℂ)
    {m₁ n₁ m₂ n₂ : ℕ} (hcop : Nat.Coprime (m₁ * n₁) (m₂ * n₂)) :
    gl3HeckeCoeffFromSatake satake (m₁ * m₂) (n₁ * n₂) =
      gl3HeckeCoeffFromSatake satake m₁ n₁ * gl3HeckeCoeffFromSatake satake m₂ n₂ := by
  by_cases h0 : m₁ = 0 ∨ n₁ = 0 ∨ m₂ = 0 ∨ n₂ = 0
  · rcases h0 with rfl | rfl | rfl | rfl <;> simp
  · push Not at h0; rcases h0 with ⟨hm1, hn1, hm2, hn2⟩
    have hfz : ∀ {a b d q : ℕ}, Disjoint a.primeFactors (b * d).primeFactors →
        q ∈ a.primeFactors → b ≠ 0 → d ≠ 0 → b.factorization q = 0 := fun {a b d q} hdisj hq hb hd ↦
      Nat.factorization_eq_zero_of_not_dvd fun hdv ↦ Finset.disjoint_left.mp hdisj hq
        (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq, dvd_mul_of_dvd_left hdv d, mul_ne_zero hb hd⟩)
    rw [gl3HeckeCoeffFromSatake_def, gl3HeckeCoeffFromSatake_def, gl3HeckeCoeffFromSatake_def,
      ite_eq_right (by simp [hm1, hn1, hm2, hn2]), ite_eq_right (by tauto), ite_eq_right (by tauto),
      show m₁ * m₂ * (n₁ * n₂) = (m₁ * n₁) * (m₂ * n₂) by ring, hcop.primeFactors_mul,
      Finset.prod_union hcop.disjoint_primeFactors]
    have hd := hcop.disjoint_primeFactors
    have hd' : Disjoint (m₁ * n₁).primeFactors (n₂ * m₂).primeFactors := by rwa [mul_comm n₂ m₂]
    have hds' : Disjoint (m₂ * n₂).primeFactors (n₁ * m₁).primeFactors := by
      rw [mul_comm n₁ m₁]; exact hd.symm
    congr 1
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [Nat.factorization_mul hm1 hm2, Nat.factorization_mul hn1 hn2, Finsupp.add_apply,
        Finsupp.add_apply, hfz hd hq hm2 hn2, hfz hd' hq hn2 hm2, add_zero, add_zero]
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [Nat.factorization_mul hm1 hm2, Nat.factorization_mul hn1 hn2, Finsupp.add_apply,
        Finsupp.add_apply, hfz hd.symm hq hm1 hn1, hfz hds' hq hn1 hm1, zero_add, zero_add]

/-- Complex conjugation commutes with `AutomorphicForm.gl3HeckeCoeffFromSatake`. -/
theorem gl3HeckeCoeffFromSatake_conj (satake : ℕ → Fin 3 → ℂ) (m n : ℕ) :
    gl3HeckeCoeffFromSatake (fun q j ↦ conj (satake q j)) m n =
      conj (gl3HeckeCoeffFromSatake satake m n) := by
  rw [gl3HeckeCoeffFromSatake_def, gl3HeckeCoeffFromSatake_def]; split_ifs
  · simp
  · rw [map_prod]; exact Finset.prod_congr rfl fun q _ ↦
      (map_cubicSchurEval (starRingEnd ℂ) _ _ _ _ _).symm

/-- Log-derivative coefficient $C_\pi(n)$ reconstructed from local Satake triples. -/
noncomputable def gl3LogDerivCoeffFromSatake (satake : ℕ → Fin 3 → ℂ) (n : ℕ) : ℂ :=
  if IsPrimePow n then cubicPowerSum (n.factorization n.minFac)
    (satake n.minFac 0) (satake n.minFac 1) (satake n.minFac 2) else 0

/-- Definitional unfolding of `AutomorphicForm.gl3LogDerivCoeffFromSatake`. -/
lemma gl3LogDerivCoeffFromSatake_def (satake : ℕ → Fin 3 → ℂ) (n : ℕ) :
    gl3LogDerivCoeffFromSatake satake n = if IsPrimePow n then
      cubicPowerSum (n.factorization n.minFac)
        (satake n.minFac 0) (satake n.minFac 1) (satake n.minFac 2) else 0 := rfl

@[simp, grind =]
theorem gl3LogDerivCoeffFromSatake_zero (satake : ℕ → Fin 3 → ℂ) :
    gl3LogDerivCoeffFromSatake satake 0 = 0 := by
  simp [gl3LogDerivCoeffFromSatake_def, not_isPrimePow_zero]

@[simp, grind =]
theorem gl3LogDerivCoeffFromSatake_one (satake : ℕ → Fin 3 → ℂ) :
    gl3LogDerivCoeffFromSatake satake 1 = 0 := by
  simp [gl3LogDerivCoeffFromSatake_def, not_isPrimePow_one]

/-- Prime-power evaluation of `AutomorphicForm.gl3LogDerivCoeffFromSatake`. -/
theorem gl3LogDerivCoeffFromSatake_prime_pow (satake : ℕ → Fin 3 → ℂ) {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) :
    gl3LogDerivCoeffFromSatake satake (p ^ k) =
      cubicPowerSum k (satake p 0) (satake p 1) (satake p 2) := by
  have hk0 : k ≠ 0 := by omega
  have hne1 : p ^ k ≠ 1 := fun h ↦ by have := Nat.one_lt_pow hk0 hp.one_lt; omega
  have hmin : (p ^ k).minFac = p := (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hne1) hp).mp
    ((Nat.minFac_prime hne1).dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
  rw [gl3LogDerivCoeffFromSatake_def, ite_eq_left (hp.isPrimePow.pow hk0), hmin,
    hp.factorization_pow, Finsupp.single_eq_same]

/-- Complex conjugation commutes with `AutomorphicForm.gl3LogDerivCoeffFromSatake`. -/
theorem gl3LogDerivCoeffFromSatake_conj (satake : ℕ → Fin 3 → ℂ) (n : ℕ) :
    gl3LogDerivCoeffFromSatake (fun q j ↦ conj (satake q j)) n =
      conj (gl3LogDerivCoeffFromSatake satake n) := by
  rw [gl3LogDerivCoeffFromSatake_def, gl3LogDerivCoeffFromSatake_def]
  split_ifs <;> simp [cubicPowerSum_def]

/-- Canonical `TauCeti.LFunctions.AnalyticLFunctionData` card for a spherical $\mathrm{GL}_3$
cuspidal newform of level $N$, with gamma shifts $(-\mu_0, -\mu_1, -\mu_2)$ and zero polar
divisor. -/
noncomputable def gl3LFunctionCard (N : ℕ) (hN : 0 < N) (coeff : ℕ → ℂ)
    (archParam : Fin 3 → ℂ) (rootNumber : ℂ) (completedL : ℂ → ℂ) :
    TauCeti.LFunctions.AnalyticLFunctionData where
  coeff := coeff; conductor := ⟨N, hN⟩; gammaR := {-archParam 0, -archParam 1, -archParam 2}
  gammaC := 0; rootNumber := rootNumber; completed := completedL; polarOrder := 0

/-- Definitional unfolding of `AutomorphicForm.gl3LFunctionCard`. -/
lemma gl3LFunctionCard_def (N : ℕ) (hN : 0 < N) (coeff : ℕ → ℂ) (archParam : Fin 3 → ℂ)
    (rootNumber : ℂ) (completedL : ℂ → ℂ) :
    gl3LFunctionCard N hN coeff archParam rootNumber completedL =
      { coeff := coeff, conductor := ⟨N, hN⟩, gammaR := {-archParam 0, -archParam 1, -archParam 2},
        gammaC := 0, rootNumber := rootNumber, completed := completedL, polarOrder := 0 } := rfl

/-- Normalized spherical cuspidal $\mathrm{GL}_3$ newform $\pi$ of level $N \ge 1$ with trivial
central character, archimedean parameter $\mu_\pi$, Satake parameters, $L(1, \pi, \mathrm{Ad}) > 0$,
and completed standard $L$-function $\Lambda(s, \pi)$. -/
structure GL3CuspNewform (N : ℕ) where
  /-- Positivity of $N$. -/
  level_pos : 0 < N
  /-- Archimedean spectral parameter $\mu_\pi \in \mathfrak{a}^*$. -/
  archParam : Fin 3 → ℂ
  /-- Trace-zero condition $\mu_0 + \mu_1 + \mu_2 = 0$. -/
  inSpectralPlane : InSpectralPlane archParam
  /-- Archimedean unitarity $\{\mu_j\} = \{-\overline{\mu_j}\}$. -/
  archUnitary : ({archParam 0, archParam 1, archParam 2} : Multiset ℂ) =
    {-star (archParam 0), -star (archParam 1), -star (archParam 2)}
  /-- Archimedean Kim--Sarnak bound $|\Re(\mu_j)| \le 5/14$. -/
  archKimSarnak : ∀ j : Fin 3, |(archParam j).re| ≤ theta3
  /-- Local Satake parameters $(\alpha_q, \beta_q, \gamma_q)$ at each prime $q$. -/
  satake : ℕ → Fin 3 → ℂ
  /-- Real exponent $\tau$ in the ramified parameter $\rho_N = i\tau$. -/
  ramifiedExp : ℝ
  /-- Unramified determinant $\alpha_q \beta_q \gamma_q = 1$ for $q \nmid N$. -/
  unramified_prod : ∀ q : ℕ, q.Prime → ¬ q ∣ N → satake q 0 * satake q 1 * satake q 2 = 1
  /-- Unramified unitarity for $q \nmid N$. -/
  unramified_unitary : ∀ q : ℕ, q.Prime → ¬ q ∣ N →
    ({(satake q 0)⁻¹, (satake q 1)⁻¹, (satake q 2)⁻¹} : Multiset ℂ) =
      {star (satake q 0), star (satake q 1), star (satake q 2)}
  /-- Unramified Kim--Sarnak bound $|\alpha_q|, |\beta_q|, |\gamma_q| \le q^{5/14}$. -/
  unramified_kimSarnak : ∀ q : ℕ, q.Prime → ¬ q ∣ N → ∀ j : Fin 3, ‖satake q j‖ ≤ (q : ℝ) ^ theta3
  /-- Ramified Satake parameters at prime level $N$. -/
  ramified_satake : N.Prime →
    satake N 0 = (N : ℂ) ^ (-(1 / 2 : ℂ) - (ramifiedExp : ℂ) * Complex.I) ∧
      satake N 1 = (N : ℂ) ^ (2 * (ramifiedExp : ℂ) * Complex.I) ∧ satake N 2 = 0
  /-- Root number $\varepsilon(\pi)$. -/
  rootNumber : ℂ
  /-- Completed standard $L$-function $\Lambda(s, \pi)$. -/
  completedL : ℂ → ℂ
  /-- Positive adjoint $L$-value $L(1, \pi, \mathrm{Ad})$. -/
  adjointLOne : ℝ
  /-- Positivity of $L(1, \pi, \mathrm{Ad})$. -/
  adjointLOne_pos : 0 < adjointLOne
  /-- Dirichlet series agreement of $\Lambda(s, \pi)$ on $\Re(s) > 1$. -/
  dirichletAgreement : (gl3LFunctionCard N level_pos (gl3HeckeCoeffFromSatake satake 1)
    archParam rootNumber completedL).HasDirichletAgreement
  /-- Entire continuation of $\Lambda(s, \pi)$ (zero polar divisor). -/
  meromorphicContinuation : (gl3LFunctionCard N level_pos (gl3HeckeCoeffFromSatake satake 1)
    archParam rootNumber completedL).HasMeromorphicContinuation
  /-- Functional equation $\Lambda(s, \pi) = \varepsilon(\pi)\Lambda(1 - s, \widetilde{\pi})$. -/
  functionalEquation : (gl3LFunctionCard N level_pos (gl3HeckeCoeffFromSatake satake 1)
    archParam rootNumber completedL).HasFunctionalEquation
  /-- Finite order of $\Lambda(s, \pi)$. -/
  finiteOrder : (gl3LFunctionCard N level_pos (gl3HeckeCoeffFromSatake satake 1)
    archParam rootNumber completedL).IsFiniteOrder
  /-- Jacquet--Shalika nonvanishing of $\Lambda(s, \pi)$ on $\Re(s) \ge 1$. -/
  completedL_ne_zero_of_one_le_re : ∀ s : ℂ, 1 ≤ s.re → completedL s ≠ 0
  /-- Dirichlet series expansion of $-\frac{L'}{L}(s, \pi)$ on $\Re(s) > 1$. -/
  hasSum_neg_logDeriv : ∀ s : ℂ, 1 < s.re →
    LSeriesHasSum (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
      gl3LogDerivCoeffFromSatake satake n) s
      (-logDeriv (PaperLib.LSeries.lFunction (gl3LFunctionCard N level_pos
        (gl3HeckeCoeffFromSatake satake 1) archParam rootNumber completedL)) s)

namespace GL3CuspNewform
variable {N : ℕ} (π : GL3CuspNewform N)

/-- The archimedean parameter of $\pi$ lies in the unitary automorphic spectrum. -/
theorem isAutomorphicSpectrumParam : IsAutomorphicSpectrumParam π.archParam :=
  ⟨π.inSpectralPlane, π.archUnitary, π.archKimSarnak⟩

/-- Fourier--Whittaker coefficient $A_\pi(m, n)$ of $\pi$. -/
noncomputable def heckeCoeff (m n : ℕ) : ℂ := gl3HeckeCoeffFromSatake π.satake m n

/-- Definitional unfolding of `AutomorphicForm.GL3CuspNewform.heckeCoeff`. -/
lemma heckeCoeff_def (m n : ℕ) : π.heckeCoeff m n = gl3HeckeCoeffFromSatake π.satake m n := rfl

@[simp, grind =]
theorem heckeCoeff_one_one : π.heckeCoeff 1 1 = 1 := gl3HeckeCoeffFromSatake_one_one π.satake

/-- Multiplicativity of $A_\pi(m, n)$ on coprime index pairs. -/
theorem heckeCoeff_mul_of_coprime {m₁ n₁ m₂ n₂ : ℕ} (hcop : Nat.Coprime (m₁ * n₁) (m₂ * n₂)) :
    π.heckeCoeff (m₁ * m₂) (n₁ * n₂) = π.heckeCoeff m₁ n₁ * π.heckeCoeff m₂ n₂ :=
  gl3HeckeCoeffFromSatake_mul_of_coprime π.satake hcop

/-- Prime-power evaluation $A_\pi(q^k, q^l) = s_{(k+l, k, 0)}(\alpha_q, \beta_q, \gamma_q)$. -/
theorem heckeCoeff_prime_pow {q : ℕ} (hq : q.Prime) (k l : ℕ) :
    π.heckeCoeff (q ^ k) (q ^ l) =
      cubicSchurEval k l (π.satake q 0) (π.satake q 1) (π.satake q 2) :=
  gl3HeckeCoeffFromSatake_prime_pow π.satake hq k l

/-- First Hecke coefficient $A_\pi(1, q) = \alpha_q + \beta_q + \gamma_q$. -/
theorem heckeCoeff_one_prime {q : ℕ} (hq : q.Prime) :
    π.heckeCoeff 1 q = π.satake q 0 + π.satake q 1 + π.satake q 2 := by
  simpa only [pow_zero, pow_one, cubicSchurEval_zero_one] using π.heckeCoeff_prime_pow hq 0 1

/-- Dual first Hecke coefficient
$A_\pi(q, 1) = \alpha_q\beta_q + \alpha_q\gamma_q + \beta_q\gamma_q$. -/
theorem heckeCoeff_prime_one {q : ℕ} (hq : q.Prime) :
    π.heckeCoeff q 1 = π.satake q 0 * π.satake q 1 + π.satake q 0 * π.satake q 2 +
      π.satake q 1 * π.satake q 2 := by
  simpa only [pow_zero, pow_one, cubicSchurEval_one_zero] using π.heckeCoeff_prime_pow hq 1 0

/-- Unitary symmetry $A_\pi(m, n) = \overline{A_\pi(n, m)}$ whenever $\gcd(mn, N) = 1$. -/
theorem heckeCoeff_conj_of_coprime {m n : ℕ} (hcop : Nat.Coprime (m * n) N) :
    π.heckeCoeff m n = star (π.heckeCoeff n m) := by
  rw [heckeCoeff_def, heckeCoeff_def, gl3HeckeCoeffFromSatake_def, gl3HeckeCoeffFromSatake_def]
  by_cases h0 : m = 0 ∨ n = 0
  · rcases h0 with rfl | rfl <;> simp
  · rw [ite_eq_right h0, ite_eq_right (by tauto), mul_comm n m, Complex.star_def, map_prod]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hnot : ¬ q ∣ N := fun hqN ↦
      hqp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hqN)
    have hprod := π.unramified_prod q hqp hnot
    have hα0 : π.satake q 0 ≠ 0 := fun h ↦ by simp [h] at hprod
    have hβ0 : π.satake q 1 ≠ 0 := fun h ↦ by simp [h] at hprod
    have hγ0 : π.satake q 2 ≠ 0 := fun h ↦ by simp [h] at hprod
    have hbc : π.satake q 1 * π.satake q 2 = (π.satake q 0)⁻¹ :=
      mul_left_cancel₀ hα0 (by rw [mul_inv_cancel₀ hα0, ← mul_assoc, hprod])
    have hac : π.satake q 0 * π.satake q 2 = (π.satake q 1)⁻¹ :=
      mul_left_cancel₀ hβ0 (by rw [mul_inv_cancel₀ hβ0, mul_left_comm, ← mul_assoc, hprod])
    have hab : π.satake q 0 * π.satake q 1 = (π.satake q 2)⁻¹ :=
      mul_right_cancel₀ hγ0 (by rw [inv_mul_cancel₀ hγ0, hprod])
    exact cubicSchurEval_star_of_multiset_eq _ _ hprod
      (by rw [hbc, hac, hab]; exact π.unramified_unitary q hqp hnot)

/-- At a prime level $N$, the ramified Satake parameters satisfy
$|\alpha_N|, |\beta_N|, |\gamma_N| \le 1$. -/
theorem norm_satake_ramified_le_one (hN : N.Prime) (j : Fin 3) : ‖π.satake N j‖ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := π.ramified_satake hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.one_le
  match j with
  | 0 =>
    rw [h0, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos,
      show (-(1 / 2 : ℂ) - (π.ramifiedExp : ℂ) * Complex.I).re = -(1 / 2 : ℝ) by simp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  | 1 =>
    rw [h1, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos,
      show (2 * (π.ramifiedExp : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
  | 2 => simp [h2]

/-- At a prime level $N$, $A_\pi(N^j, 1) = N^{-j(1/2 - i\tau)}$. -/
theorem heckeCoeff_ramified_pow_one (hN : N.Prime) (j : ℕ) :
    π.heckeCoeff (N ^ j) 1 =
      (N : ℂ) ^ (-(j : ℂ) * ((1 / 2 : ℂ) - (π.ramifiedExp : ℂ) * Complex.I)) := by
  obtain ⟨h0, h1, h2⟩ := π.ramified_satake hN
  have hprod : π.satake N 0 * π.satake N 1 =
      (N : ℂ) ^ (-(1 / 2 : ℂ) + (π.ramifiedExp : ℂ) * Complex.I) := by
    rw [h0, h1, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hN.ne_zero)]; congr 1; ring
  have hev := π.heckeCoeff_prime_pow hN j 0
  rw [pow_zero, h2, cubicSchurEval_zero_right_zero, hprod, ← Complex.cpow_nat_mul] at hev
  rw [hev]; congr 1; ring

/-- Multiplicative splitting at prime level $N$:
$A_\pi(N^j, N^i) = A_\pi(N^j, 1) A_\pi(1, N^i)$. -/
theorem heckeCoeff_ramified_pow_mul (hN : N.Prime) (j i : ℕ) :
    π.heckeCoeff (N ^ j) (N ^ i) = π.heckeCoeff (N ^ j) 1 * π.heckeCoeff 1 (N ^ i) := by
  obtain ⟨_, _, h2⟩ := π.ramified_satake hN
  rw [π.heckeCoeff_prime_pow hN j i, h2, cubicSchurEval_mul_zero_right]
  have h1 := π.heckeCoeff_prime_pow hN j 0; have h3 := π.heckeCoeff_prime_pow hN 0 i
  rw [pow_zero, h2] at h1 h3; rw [h1, h3]

/-- Log-derivative Dirichlet coefficient $C_\pi(n)$ of $\pi$. -/
noncomputable def logDerivCoeff (n : ℕ) : ℂ := gl3LogDerivCoeffFromSatake π.satake n

/-- Definitional unfolding of `AutomorphicForm.GL3CuspNewform.logDerivCoeff`. -/
lemma logDerivCoeff_def (n : ℕ) : π.logDerivCoeff n = gl3LogDerivCoeffFromSatake π.satake n := rfl

@[simp, grind =]
theorem logDerivCoeff_zero : π.logDerivCoeff 0 = 0 := gl3LogDerivCoeffFromSatake_zero π.satake

@[simp, grind =]
theorem logDerivCoeff_one : π.logDerivCoeff 1 = 0 := gl3LogDerivCoeffFromSatake_one π.satake

/-- Prime-power evaluation $C_\pi(p^k) = \alpha_p^k + \beta_p^k + \gamma_p^k$ for $k \ge 1$. -/
theorem logDerivCoeff_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    π.logDerivCoeff (p ^ k) = cubicPowerSum k (π.satake p 0) (π.satake p 1) (π.satake p 2) :=
  gl3LogDerivCoeffFromSatake_prime_pow π.satake hp hk

/-- At every prime $p$, $C_\pi(p) = A_\pi(1, p)$. -/
theorem logDerivCoeff_prime_eq_heckeCoeff {p : ℕ} (hp : p.Prime) :
    π.logDerivCoeff p = π.heckeCoeff 1 p := by
  have h1 := π.logDerivCoeff_prime_pow hp (le_refl 1)
  rw [pow_one, cubicPowerSum_one, cubicSchurEval_zero_one] at h1
  rw [h1, π.heckeCoeff_one_prime hp]

/-- At every prime $p$, $C_\pi(p^2) = A_\pi(1, p^2) - A_\pi(p, 1)$. -/
theorem logDerivCoeff_prime_sq_eq {p : ℕ} (hp : p.Prime) :
    π.logDerivCoeff (p ^ 2) = π.heckeCoeff 1 (p ^ 2) - π.heckeCoeff p 1 := by
  rw [π.logDerivCoeff_prime_pow hp (by omega), cubicPowerSum_two_eq_cubicSchurEval]
  have h1 := π.heckeCoeff_prime_pow hp 0 2; have h2 := π.heckeCoeff_prime_pow hp 1 0
  rw [pow_zero] at h1 h2; rw [pow_one] at h2; rw [h1, h2]

/-- Uniform Satake bound $|C_\pi(p^k)| \le 3 p^{5k/14}$ at prime level $N$, including $p = N$. -/
theorem norm_logDerivCoeff_prime_pow_le (hN : N.Prime) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ‖π.logDerivCoeff (p ^ k)‖ ≤ 3 * (p : ℝ) ^ (theta3 * (k : ℝ)) := by
  rw [π.logDerivCoeff_prime_pow hp hk,
    ← show ((p : ℝ) ^ theta3) ^ k = (p : ℝ) ^ (theta3 * (k : ℝ)) by
      rw [← Real.rpow_natCast ((p : ℝ) ^ theta3), ← Real.rpow_mul (Nat.cast_nonneg p)]]
  by_cases hpN : p ∣ N
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hN).mp hpN
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ theta3 :=
      Real.one_le_rpow (by exact_mod_cast hp.one_le) theta3_pos.le
    exact norm_cubicPowerSum_le ((π.norm_satake_ramified_le_one hN 0).trans h1)
      ((π.norm_satake_ramified_le_one hN 1).trans h1)
      ((π.norm_satake_ramified_le_one hN 2).trans h1) k
  · exact norm_cubicPowerSum_le (π.unramified_kimSarnak p hp hpN 0)
      (π.unramified_kimSarnak p hp hpN 1) (π.unramified_kimSarnak p hp hpN 2) k

/-- The `TauCeti.LFunctions.AnalyticLFunctionData` card of $\pi$. -/
noncomputable def toLFunctionCard : TauCeti.LFunctions.AnalyticLFunctionData :=
  gl3LFunctionCard N π.level_pos (π.heckeCoeff 1) π.archParam π.rootNumber π.completedL

/-- Definitional unfolding of `AutomorphicForm.GL3CuspNewform.toLFunctionCard`. -/
lemma toLFunctionCard_def : π.toLFunctionCard =
    gl3LFunctionCard N π.level_pos (π.heckeCoeff 1) π.archParam π.rootNumber π.completedL := rfl

/-- The uncompleted standard $L$-function $L(s, \pi)$ of $\pi$. -/
noncomputable def lFunction : ℂ → ℂ := PaperLib.LSeries.lFunction π.toLFunctionCard

/-- Definitional unfolding of `AutomorphicForm.GL3CuspNewform.lFunction`. -/
lemma lFunction_def : π.lFunction = PaperLib.LSeries.lFunction π.toLFunctionCard := rfl

/-- Because $\Lambda(s, \pi)$ has zero polar divisor, `toLFunctionCard.entireCompletion` equals
`π.completedL` identically. -/
theorem entireCompletion_eq_completedL : π.toLFunctionCard.entireCompletion = π.completedL := by
  have hM : π.toLFunctionCard.HasMeromorphicContinuation := π.meromorphicContinuation
  have hpol : π.toLFunctionCard.polarPolynomial = 1 := by
    simp [TauCeti.LFunctions.AnalyticLFunctionData.polarPolynomial_def, toLFunctionCard_def,
      gl3LFunctionCard_def]
  have hcont : Continuous π.completedL := continuous_iff_continuousAt.mpr fun s ↦
    (hM.analyticAt s (by simp [toLFunctionCard_def, gl3LFunctionCard_def])).continuousAt
  exact (hM.entireCompletion_unique hcont fun s _ ↦ by
    change π.completedL s = π.toLFunctionCard.polarPolynomial.eval s * π.completedL s
    rw [hpol]; simp).symm

/-- For every $s \in \mathbb{C}$, $L(s, \pi)$ is analytic at $s$. -/
theorem analyticAt_lFunction (s : ℂ) : AnalyticAt ℂ π.lFunction s :=
  PaperLib.LSeries.HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero
    π.meromorphicContinuation (by simp [gl3LFunctionCard_def])

/-- On $\Re(s) \ge 1/2$, the zeros of $L(s, \pi)$ coincide with those of $\Lambda(s, \pi)$. -/
theorem lFunction_eq_zero_iff_completedL_eq_zero_of_re_ge_half {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    π.lFunction s = 0 ↔ π.completedL s = 0 := by
  have hM : π.toLFunctionCard.HasMeromorphicContinuation := π.meromorphicContinuation
  rw [lFunction_def,
    PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero hM
      (by simp [toLFunctionCard_def, gl3LFunctionCard_def])]
  have hpow : (((π.toLFunctionCard.conductor : ℕ) : ℂ) ^ (-s / 2)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr π.toLFunctionCard.conductor.ne_zero))
  have hinv : π.toLFunctionCard.invGammaFactor s ≠ 0 := fun hz ↦ by
    rw [TauCeti.LFunctions.AnalyticLFunctionData.invGammaFactor_eq_zero_iff_exists] at hz
    rcases hz with ⟨μ, hμ, n, hsn⟩ | ⟨ν, hν, _⟩
    · have hμ' : μ = -π.archParam 0 ∨ μ = -π.archParam 1 ∨ μ = -π.archParam 2 := by
        simpa [toLFunctionCard_def, gl3LFunctionCard_def] using hμ
      have hre : (s + μ).re = -(2 * (n : ℝ)) := by simpa using congrArg Complex.re hsn
      have hbd : ∀ j : Fin 3, (1 / 7 : ℝ) ≤ (s + -π.archParam j).re := fun j ↦ by
        have hj := (abs_le.mp (π.archKimSarnak j)).2; rw [theta3_def] at hj
        simp only [Complex.add_re, Complex.neg_re]; linarith
      rcases hμ' with rfl | rfl | rfl <;> linarith [hbd 0, hbd 1, hbd 2, Nat.cast_nonneg (α := ℝ) n]
    · simp [toLFunctionCard_def, gl3LFunctionCard_def] at hν
  change (((π.toLFunctionCard.conductor : ℕ) : ℂ) ^ (-s / 2) *
      π.toLFunctionCard.invGammaFactor s * π.completedL s = 0) ↔ π.completedL s = 0
  simp [hpow, hinv]

private lemma card_contragredient_eq_dual :
    gl3LFunctionCard N π.level_pos
      (gl3HeckeCoeffFromSatake (fun q j ↦ conj (π.satake q j)) 1)
      (-π.archParam) (conj π.rootNumber) (conj ∘ π.completedL ∘ conj) =
    π.toLFunctionCard.dual := by
  have hcoeff : gl3HeckeCoeffFromSatake (fun q j ↦ conj (π.satake q j)) 1 =
      fun n ↦ conj (π.heckeCoeff 1 n) := funext fun n ↦ gl3HeckeCoeffFromSatake_conj π.satake 1 n
  have hgamma : ({-(-π.archParam 0), -(-π.archParam 1), -(-π.archParam 2)} : Multiset ℂ) =
      ({-π.archParam 0, -π.archParam 1, -π.archParam 2} : Multiset ℂ).map conj := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, map_neg, neg_neg]
    simpa only [Multiset.insert_eq_cons, Complex.star_def] using π.archUnitary
  ext : 1
  · funext n; simp [gl3LFunctionCard_def, hcoeff, toLFunctionCard_def]
  · simp [gl3LFunctionCard_def, toLFunctionCard_def]; rfl
  · simpa [gl3LFunctionCard_def, toLFunctionCard_def] using hgamma
  · simp [gl3LFunctionCard_def, toLFunctionCard_def]
  · simp [gl3LFunctionCard_def, toLFunctionCard_def]
  · simp [gl3LFunctionCard_def, toLFunctionCard_def]
  · ext s; simp [gl3LFunctionCard_def, toLFunctionCard_def]

/-- The contragredient newform $\widetilde{\pi}$ of $\pi$, with archimedean parameter $-\mu_\pi$,
conjugate Satake parameters, and reflected completed $L$-function
$\Lambda(s, \widetilde{\pi}) = \overline{\Lambda(\overline{s}, \pi)}$. -/
noncomputable def contragredient : GL3CuspNewform N where
  level_pos := π.level_pos
  archParam := -π.archParam
  inSpectralPlane := inSpectralPlane_neg π.inSpectralPlane
  archUnitary := by
    simpa only [Pi.neg_apply, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      star_neg, neg_neg] using congrArg (Multiset.map fun z : ℂ ↦ -z) π.archUnitary
  archKimSarnak j := by simpa using π.archKimSarnak j
  satake q j := conj (π.satake q j)
  ramifiedExp := -π.ramifiedExp
  unramified_prod q hq hnd := by
    simpa only [map_mul, map_one] using congrArg conj (π.unramified_prod q hq hnd)
  unramified_unitary q hq hnd := by
    simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, map_inv₀,
      Complex.star_def, Complex.conj_conj] using
        congrArg (Multiset.map conj) (π.unramified_unitary q hq hnd)
  unramified_kimSarnak q hq hnd j := by
    simpa only [Complex.norm_conj] using π.unramified_kimSarnak q hq hnd j
  ramified_satake hN := by
    obtain ⟨h0, h1, h2⟩ := π.ramified_satake hN; have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine ⟨?_, ?_, by simp [h2]⟩
    · rw [h0, ← Complex.ofReal_natCast, ← TauCeti.ofReal_cpow_conj hN0]
      simp only [Complex.ofReal_natCast, map_sub, map_neg, map_div₀, map_one, map_ofNat, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; congr 1; ring
    · rw [h1, ← Complex.ofReal_natCast, ← TauCeti.ofReal_cpow_conj hN0]
      simp only [Complex.ofReal_natCast, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]; congr 1; ring
  rootNumber := conj π.rootNumber
  completedL := conj ∘ π.completedL ∘ conj
  adjointLOne := π.adjointLOne
  adjointLOne_pos := π.adjointLOne_pos
  dirichletAgreement := by rw [π.card_contragredient_eq_dual]; exact π.dirichletAgreement.dual
  meromorphicContinuation := by
    rw [π.card_contragredient_eq_dual]; exact π.meromorphicContinuation.dual
  functionalEquation := by rw [π.card_contragredient_eq_dual]; exact π.functionalEquation.dual
  finiteOrder := by
    rw [π.card_contragredient_eq_dual]
    have hM : π.toLFunctionCard.HasMeromorphicContinuation := π.meromorphicContinuation
    rw [hM.dual.isFiniteOrder_iff_exists_bound]
    obtain ⟨A, hA, C, hC, hbd⟩ := hM.isFiniteOrder_iff_exists_bound.mp π.finiteOrder
    have hcont : Continuous (conj ∘ π.completedL ∘ conj) := Complex.continuous_conj.comp
      ((hM.differentiable_entireCompletion.continuous.congr
        fun s ↦ congrFun π.entireCompletion_eq_completedL s).comp Complex.continuous_conj)
    have hpol : π.toLFunctionCard.dual.polarPolynomial = 1 := by
      rw [TauCeti.LFunctions.AnalyticLFunctionData.polarPolynomial_def,
        show π.toLFunctionCard.dual.polarOrder = 0 by
          ext s; simp [toLFunctionCard_def, gl3LFunctionCard_def]]; simp
    have hent := (hM.dual.entireCompletion_unique hcont fun s _ ↦ by
      rw [hpol]; simp [toLFunctionCard_def, gl3LFunctionCard_def]).symm
    refine ⟨A, hA, C, hC, fun z ↦ ?_⟩
    rw [hent]; have hz := hbd (conj z); rw [π.entireCompletion_eq_completedL] at hz
    simpa [Function.comp_apply, Complex.norm_conj] using hz
  completedL_ne_zero_of_one_le_re s hs := by
    simp only [Function.comp_apply, ne_eq, map_eq_zero]
    exact π.completedL_ne_zero_of_one_le_re (conj s) (by simpa using hs)
  hasSum_neg_logDeriv s hs := by
    have hld : logDeriv (PaperLib.LSeries.lFunction π.toLFunctionCard.dual) s =
        conj (logDeriv π.lFunction (conj s)) := by
      rw [logDeriv_apply, logDeriv_apply,
        show PaperLib.LSeries.lFunction π.toLFunctionCard.dual = conj ∘ π.lFunction ∘ conj from
          funext fun z ↦ PaperLib.LSeries.dual_lFunction π.toLFunctionCard z,
        Function.comp_apply, Function.comp_apply, map_div₀]
      congr 1; exact (by simpa [Complex.conj_conj] using
        (π.analyticAt_lFunction (conj s)).differentiableAt.hasDerivAt.conj_conj :
          HasDerivAt (conj ∘ π.lFunction ∘ conj) (conj (deriv π.lFunction (conj s))) s).deriv
    rw [π.card_contragredient_eq_dual, hld, ← map_neg]
    refine ((π.hasSum_neg_logDeriv (conj s) (by simpa using hs)).map
      Complex.conjCLE.toContinuousLinearMap.toAddMonoidHom Complex.conjCLE.continuous).congr_fun
      fun n ↦ ?_
    change LSeries.term _ s n = conj (LSeries.term _ (conj s) n); simp only [LSeries.term]
    split_ifs with hn
    · simp
    · rw [map_div₀, map_mul, Complex.conj_ofReal, ← gl3LogDerivCoeffFromSatake_conj,
        ← Complex.ofReal_natCast, ← TauCeti.ofReal_cpow_conj (Nat.cast_nonneg n),
        Complex.conj_conj, Complex.ofReal_natCast]

/-- The $L$-function card of $\widetilde{\pi}$ equals the dual card of $\pi$. -/
theorem contragredient_toLFunctionCard :
    π.contragredient.toLFunctionCard = π.toLFunctionCard.dual := π.card_contragredient_eq_dual

@[simp, grind =]
theorem contragredient_heckeCoeff (m n : ℕ) :
    π.contragredient.heckeCoeff m n = star (π.heckeCoeff m n) :=
  gl3HeckeCoeffFromSatake_conj π.satake m n

/-- For indices coprime to $N$, $A_{\widetilde{\pi}}(m, n) = A_\pi(n, m)$. -/
theorem contragredient_heckeCoeff_of_coprime {m n : ℕ} (hcop : Nat.Coprime (m * n) N) :
    π.contragredient.heckeCoeff m n = π.heckeCoeff n m := by
  rw [π.contragredient_heckeCoeff, π.heckeCoeff_conj_of_coprime hcop, star_star]

end GL3CuspNewform
end GL3Newforms

/-! ### 2. Induced $\mathrm{GL}_2$ Maass Newforms, Oldforms, and Minimal Eisenstein Series -/
section InducedAndOldforms

/-- A spherical cuspidal $\mathrm{GL}_2$ Maass newform $\phi$ of level $M \ge 1$ with trivial
central character, inducing maximal Eisenstein series on $\mathrm{GL}_3$. -/
structure GL2MaassNewform (M : ℕ) where
  /-- Positivity of $M$. -/
  level_pos : 0 < M
  /-- Langlands parameter $t_\phi$ (Laplace eigenvalue $\frac{1}{4} - t_\phi^2$). -/
  langlandsParam : ℂ
  /-- Unitary/Kim--Sarnak constraint: $t_\phi \in i\mathbb{R}$ or $t_\phi \in [-7/64, 7/64]$. -/
  langlandsParam_spec :
    langlandsParam.re = 0 ∨ (langlandsParam.im = 0 ∧ |langlandsParam.re| ≤ theta2)
  /-- Local $\mathrm{GL}_2$ Satake parameters $(\alpha_{\phi, q}, \beta_{\phi, q})$. -/
  satake : ℕ → Fin 2 → ℂ
  /-- Unramified determinant $\alpha_{\phi, q} \beta_{\phi, q} = 1$ for $q \nmid M$. -/
  unramified_prod : ∀ q : ℕ, q.Prime → ¬ q ∣ M → satake q 0 * satake q 1 = 1
  /-- Unramified Kim--Sarnak bound $|\alpha_{\phi, q}|, |\beta_{\phi, q}| \le q^{7/64}$. -/
  unramified_kimSarnak : ∀ q : ℕ, q.Prime → ¬ q ∣ M → ∀ j : Fin 2, ‖satake q j‖ ≤ (q : ℝ) ^ theta2
  /-- Positive adjoint $L$-value $L(1, \phi, \mathrm{Ad})$. -/
  adjointLOne : ℝ
  /-- Positivity of $L(1, \phi, \mathrm{Ad})$. -/
  adjointLOne_pos : 0 < adjointLOne
  /-- Boundary value $u \mapsto L(1 + i u, \phi)$ on $\Re(s) = 1$. -/
  lFunctionOnLine : ℝ → ℂ
  /-- Nonvanishing of $L(1 + i u, \phi)$ on $\Re(s) = 1$. -/
  lFunctionOnLine_ne_zero : ∀ u : ℝ, lFunctionOnLine u ≠ 0
  /-- Induced maximal Eisenstein Fourier--Whittaker coefficients $A_{(\phi, i\tau)}(m, n)$. -/
  eisensteinCoeff : ℝ → ℕ → ℕ → ℂ
  /-- Agreement with the unramified induced Schur product whenever $\gcd(mn, M) = 1$. -/
  eisensteinCoeff_coprime : ∀ τ : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime (m * n) M →
    eisensteinCoeff τ m n = gl3HeckeCoeffFromSatake
      (fun q ↦ ![(q : ℂ) ^ (-(τ : ℂ) * Complex.I) * satake q 0,
        (q : ℂ) ^ (-(τ : ℂ) * Complex.I) * satake q 1,
        (q : ℂ) ^ (2 * (τ : ℂ) * Complex.I)]) m n

namespace GL2MaassNewform
variable {M : ℕ} (φ : GL2MaassNewform M)

/-- Induced $\mathrm{GL}_3$ parameter
$\mu_{\phi, i\tau} = (i\tau + t_\phi, i\tau - t_\phi, -2i\tau)$. -/
def inducedArchParam (τ : ℝ) : Fin 3 → ℂ :=
  ![(τ : ℂ) * Complex.I + φ.langlandsParam, (τ : ℂ) * Complex.I - φ.langlandsParam,
    (-2 * τ : ℂ) * Complex.I]

/-- Definitional unfolding of `AutomorphicForm.GL2MaassNewform.inducedArchParam`. -/
lemma inducedArchParam_def (τ : ℝ) : φ.inducedArchParam τ =
    ![(τ : ℂ) * Complex.I + φ.langlandsParam, (τ : ℂ) * Complex.I - φ.langlandsParam,
      (-2 * τ : ℂ) * Complex.I] := rfl

/-- The induced $\mathrm{GL}_3$ parameter $\mu_{\phi, i\tau}$ has trace zero. -/
theorem inSpectralPlane_inducedArchParam (τ : ℝ) : InSpectralPlane (φ.inducedArchParam τ) := by
  rw [inSpectralPlane_iff, inducedArchParam_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

/-- The real parts of $\mu_{\phi, i\tau}$ are bounded by $\theta_2 = 7/64$. -/
theorem re_inducedArchParam_le_theta2 (τ : ℝ) (j : Fin 3) :
    |(φ.inducedArchParam τ j).re| ≤ theta2 := by
  have ht : |φ.langlandsParam.re| ≤ theta2 :=
    φ.langlandsParam_spec.elim (fun h0 ↦ by rw [h0, abs_zero]; exact theta2_pos.le) And.right
  fin_cases j <;> simp [inducedArchParam_def, ht, theta2_pos.le]

/-- Exact squared norm identity $\|\mu_{\phi, i\tau}\|^2 = 2|t_\phi|^2 + 6\tau^2$. -/
theorem spectralNormSq_inducedArchParam (τ : ℝ) :
    spectralNormSq (φ.inducedArchParam τ) = 2 * ‖φ.langlandsParam‖ ^ 2 + 6 * τ ^ 2 := by
  rw [spectralNormSq_def, Fin.sum_univ_three, inducedArchParam_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat]; ring

/-- Unramified prime-power bound
$|A_{(\phi, i\tau)}(p^r, p^u)| \le \frac{(r+1)(u+1)(r+u+2)}{2} p^{\theta_2(r+u)}$ for
$p \nmid M$. -/
theorem norm_eisensteinCoeff_prime_pow_le (τ : ℝ) {p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ M)
    (r u : ℕ) :
    ‖φ.eisensteinCoeff τ (p ^ r) (p ^ u)‖ ≤
      (((r + 1) * (u + 1) * (r + u + 2) : ℝ) / 2) * ((p : ℝ) ^ theta2) ^ (r + u) := by
  have hcop : Nat.Coprime (p ^ r * p ^ u) M := by
    rw [← pow_add]; exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left _
  rw [φ.eisensteinCoeff_coprime τ (p ^ r) (p ^ u) (Nat.one_le_pow _ _ hp.pos)
    (Nat.one_le_pow _ _ hp.pos) hcop, gl3HeckeCoeffFromSatake_prime_pow _ hp r u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ theta2 :=
    Real.one_le_rpow (by exact_mod_cast hp.one_le) theta2_pos.le
  have hnorm_u : ∀ c : ℝ, ‖(p : ℂ) ^ ((c : ℂ) * Complex.I)‖ = 1 := fun c ↦ by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos]; simp
  have hu0 : ‖(p : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using hnorm_u (-τ)
  have hu2 : ‖(p : ℂ) ^ (2 * (τ : ℂ) * Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hnorm_u (2 * τ)
  refine norm_cubicSchurEval_of_norm_mul_eq_one r u hp1 ?_
    (by rw [norm_mul, hu0, one_mul]; exact φ.unramified_kimSarnak p hp hnd 0)
    (by rw [norm_mul, hu0, one_mul]; exact φ.unramified_kimSarnak p hp hnd 1) hu2.le
  calc ‖(p : ℂ) ^ (-(τ : ℂ) * Complex.I) * φ.satake p 0 *
          ((p : ℂ) ^ (-(τ : ℂ) * Complex.I) * φ.satake p 1)‖
      = ‖(p : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ * ‖(p : ℂ) ^ (-(τ : ℂ) * Complex.I)‖ *
          ‖φ.satake p 0 * φ.satake p 1‖ := by rw [← norm_mul, ← norm_mul]; congr 1; ring
    _ = 1 := by rw [hu0, φ.unramified_prod p hp hnd]; simp

end GL2MaassNewform

/-- Unorthogonalized $0$-th oldform translate $A^{(0)}(m, n) = A(m, n)$. -/
def unorthOldCoeff0 (A : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ := A m n

/-- Definitional unfolding of `AutomorphicForm.unorthOldCoeff0`. -/
lemma unorthOldCoeff0_def (A : ℕ → ℕ → ℂ) (m n : ℕ) : unorthOldCoeff0 A m n = A m n := rfl

/-- Unorthogonalized $1$-st oldform translate
$A^{(1)}(m, n) = N^{1/2}(A(m/N, N n) + A(m, n/N))$ (with non-integral arguments set to $0$). -/
noncomputable def unorthOldCoeff1 (N : ℕ) (A : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    ((if N ∣ m then A (m / N) (N * n) else 0) + (if N ∣ n then A m (n / N) else 0))

/-- Definitional unfolding of `AutomorphicForm.unorthOldCoeff1`. -/
lemma unorthOldCoeff1_def (N : ℕ) (A : ℕ → ℕ → ℂ) (m n : ℕ) :
    unorthOldCoeff1 N A m n = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ((if N ∣ m then A (m / N) (N * n) else 0) + (if N ∣ n then A m (n / N) else 0)) := rfl

/-- Unorthogonalized $2$-nd oldform translate $A^{(2)}(m, n) = N A(m/N, n)$. -/
def unorthOldCoeff2 (N : ℕ) (A : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  (N : ℂ) * (if N ∣ m then A (m / N) n else 0)

/-- Definitional unfolding of `AutomorphicForm.unorthOldCoeff2`. -/
lemma unorthOldCoeff2_def (N : ℕ) (A : ℕ → ℕ → ℂ) (m n : ℕ) :
    unorthOldCoeff2 N A m n = (N : ℂ) * (if N ∣ m then A (m / N) n else 0) := rfl

/-- Gram--Schmidt orthogonalized level-$N$ oldform coefficients $B^{(j)}(m, n)$ ($j = 0, 1, 2$)
for coefficient tuple `c = ![c₁₀, c₁₁, c₂₀, c₂₁, c₂₂]`. -/
noncomputable def gramSchmidtOldCoeff (N : ℕ) (A : ℕ → ℕ → ℂ) (c : Fin 5 → ℂ) :
    Fin 3 → ℕ → ℕ → ℂ
  | 0, m, n => unorthOldCoeff0 A m n
  | 1, m, n => (1 + c 1) * unorthOldCoeff1 N A m n + c 0 * unorthOldCoeff0 A m n
  | 2, m, n =>
      (1 + c 4) * unorthOldCoeff2 N A m n + c 3 * unorthOldCoeff1 N A m n +
        c 2 * unorthOldCoeff0 A m n

/-- Definitional unfolding of `AutomorphicForm.gramSchmidtOldCoeff`. -/
lemma gramSchmidtOldCoeff_def (N : ℕ) (A : ℕ → ℕ → ℂ) (c : Fin 5 → ℂ) (m n : ℕ) :
    gramSchmidtOldCoeff N A c 0 m n = unorthOldCoeff0 A m n ∧
      gramSchmidtOldCoeff N A c 1 m n =
        (1 + c 1) * unorthOldCoeff1 N A m n + c 0 * unorthOldCoeff0 A m n ∧
      gramSchmidtOldCoeff N A c 2 m n =
        (1 + c 4) * unorthOldCoeff2 N A m n + c 3 * unorthOldCoeff1 N A m n +
          c 2 * unorthOldCoeff0 A m n := ⟨rfl, rfl, rfl⟩

/-- At indices coprime to a prime $N$, the first unorthogonalized oldform translate vanishes. -/
theorem unorthOldCoeff1_eq_zero_of_coprime {N m n : ℕ} (hN : N.Prime)
    (hm : Nat.Coprime m N) (hn : Nat.Coprime n N) (A : ℕ → ℕ → ℂ) :
    unorthOldCoeff1 N A m n = 0 := by
  have hnm : ¬ N ∣ m := fun hd ↦ hN.not_dvd_one (hm ▸ Nat.dvd_gcd hd dvd_rfl)
  have hnn : ¬ N ∣ n := fun hd ↦ hN.not_dvd_one (hn ▸ Nat.dvd_gcd hd dvd_rfl)
  simp [unorthOldCoeff1_def, hnm, hnn]

/-- At indices coprime to a prime $N$, the second unorthogonalized oldform translate vanishes. -/
theorem unorthOldCoeff2_eq_zero_of_coprime {N m n : ℕ} (hN : N.Prime)
    (hm : Nat.Coprime m N) (A : ℕ → ℕ → ℂ) : unorthOldCoeff2 N A m n = 0 := by
  have hnm : ¬ N ∣ m := fun hd ↦ hN.not_dvd_one (hm ▸ Nat.dvd_gcd hd dvd_rfl)
  simp [unorthOldCoeff2_def, hnm]

@[simp, grind =]
theorem gramSchmidtOldCoeff_zero (N : ℕ) (A : ℕ → ℕ → ℂ) (c : Fin 5 → ℂ) (m n : ℕ) :
    gramSchmidtOldCoeff N A c 0 m n = A m n := rfl

/-- Coprime reduction $B^{(1)}(m, n) = c_{10} A(m, n)$. -/
theorem gramSchmidtOldCoeff_one_of_coprime {N m n : ℕ} (hN : N.Prime)
    (hm : Nat.Coprime m N) (hn : Nat.Coprime n N) (A : ℕ → ℕ → ℂ) (c : Fin 5 → ℂ) :
    gramSchmidtOldCoeff N A c 1 m n = c 0 * A m n := by
  rw [(gramSchmidtOldCoeff_def N A c m n).2.1, unorthOldCoeff1_eq_zero_of_coprime hN hm hn,
    unorthOldCoeff0_def, mul_zero, zero_add]

/-- Coprime reduction $B^{(2)}(m, n) = c_{20} A(m, n)$. -/
theorem gramSchmidtOldCoeff_two_of_coprime {N m n : ℕ} (hN : N.Prime)
    (hm : Nat.Coprime m N) (hn : Nat.Coprime n N) (A : ℕ → ℕ → ℂ) (c : Fin 5 → ℂ) :
    gramSchmidtOldCoeff N A c 2 m n = c 2 * A m n := by
  rw [(gramSchmidtOldCoeff_def N A c m n).2.2, unorthOldCoeff2_eq_zero_of_coprime hN hm,
    unorthOldCoeff1_eq_zero_of_coprime hN hm hn, unorthOldCoeff0_def]; ring

/-- Minimal Eisenstein level-$1$ spherical Fourier--Whittaker coefficients $A_s(m, n)$ on the
tempered plane $s = (i t_1, i t_2, -i(t_1 + t_2))$. -/
noncomputable def minEisensteinCoeff (t₁ t₂ : ℝ) (m n : ℕ) : ℂ :=
  gl3HeckeCoeffFromSatake
    (fun q ↦ ![(q : ℂ) ^ (-(t₁ : ℂ) * Complex.I), (q : ℂ) ^ (-(t₂ : ℂ) * Complex.I),
      (q : ℂ) ^ (((t₁ + t₂ : ℝ) : ℂ) * Complex.I)]) m n

/-- Definitional unfolding of `AutomorphicForm.minEisensteinCoeff`. -/
lemma minEisensteinCoeff_def (t₁ t₂ : ℝ) (m n : ℕ) : minEisensteinCoeff t₁ t₂ m n =
    gl3HeckeCoeffFromSatake (fun q ↦ ![(q : ℂ) ^ (-(t₁ : ℂ) * Complex.I),
      (q : ℂ) ^ (-(t₂ : ℂ) * Complex.I), (q : ℂ) ^ (((t₁ + t₂ : ℝ) : ℂ) * Complex.I)]) m n := rfl

/-- Prime-power bound $|A_{(i t_1, i t_2)}(p^r, p^u)| \le \frac{(r+1)(u+1)(r+u+2)}{2}$. -/
theorem norm_minEisensteinCoeff_prime_pow_le (t₁ t₂ : ℝ) {p : ℕ} (hp : p.Prime) (r u : ℕ) :
    ‖minEisensteinCoeff t₁ t₂ (p ^ r) (p ^ u)‖ ≤
      ((r + 1) * (u + 1) * (r + u + 2) : ℝ) / 2 := by
  rw [minEisensteinCoeff_def, gl3HeckeCoeffFromSatake_prime_pow _ hp r u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hnorm : ∀ c : ℝ, ‖(p : ℂ) ^ ((c : ℂ) * Complex.I)‖ = 1 := fun c ↦ by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos]; simp
  simpa only [one_pow, mul_one] using norm_cubicSchurEval_le r u (zero_le_one' ℝ)
    (by simpa only [Complex.ofReal_neg] using (hnorm (-t₁)).le)
    (by simpa only [Complex.ofReal_neg] using (hnorm (-t₂)).le) (hnorm (t₁ + t₂)).le

end InducedAndOldforms

end AutomorphicForm
