module

public import PaperLib.NumberTheory.IwasawaTheory.ChebotarevKolyvaginPrimes
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.Polynomial.Distinguished
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import TauCeti.RingTheory.PowerSeries.OneAddXPow
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AlgHom
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Cyclotomic Tower Zeta Elements, Kolyvagin Bounds, and Iwasawa $\Lambda$-Torsion

Under standard Lean axioms, this module formalizes the passage from finite-layer Kolyvagin and
Euler-system divisibility bounds across cyclotomic layers $n \ge 0$ to Iwasawa
$\Lambda = \mathbb{Z}_p⟦T⟧$-torsion and vanishing $\Lambda$-corank of finitely generated
separated Iwasawa modules (Mazur--Rubin, *Mem. Amer. Math. Soc.* 168 (2004), §5.3, Theorem 5.3.10,
and Kato, *Astérisque* 295 (2004), §13 and Theorem 12.4):

1. **Cyclotomic augmentation polynomials and Weierstrass division**: `cyclotomicAugPoly`,
   `cyclotomicAugSeries`, `cyclotomicNormPoly`, `cyclotomicNormSeries`, monicity and degree $p^n$,
   recursive transition, norm factorization, and `cyclotomicQuotientEquiv`.
2. **$(I, T)$-adic filtration and cofinal intersection**: `augFiltrationIdeal`, prime-power
   containment $\omega_{p, n}(T) \in (I, T)^{n + 1}$, and
   `iInf_span_cyclotomicAugSeries_eq_bot_of_isHausdorff` over Hausdorff rings, $\mathbb{Z}$, and
   $\mathbb{Z}_p$.
3. **Projective cyclotomic tower and Kato zeta series**: `CyclotomicLayerAlg`,
   `cyclotomicLayerTransition`, `cyclotomicTowerProj`, `padicCyclotomicProj`,
   `existsUnique_limitSeries_of_compatible_layers`, `KatoZetaSeries`, `KatoZetaSeries.Nonvanishing`,
   `unitKatoZetaSeries`, and `linearKatoZetaSeries`.
4. **Kolyvagin annihilation, separation, and $\Lambda$-limit torsion**:
   `KolyvaginLayerAnnihilator`, `quotientLinearKolyvaginAnnihilator`,
   `defectQuotientUnitKolyvaginAnnihilator`, `IsCyclotomicSeparated`,
   `isTorsion_of_kolyvaginLayerAnnihilator`, `isTorsion_of_ideal_layer_bound`,
   `eq_zero_of_linearMap_powerSeries`, and `not_surjective_linearMap_powerSeries`.
5. **Sharpness counterexamples**: `vanishingZeta_free_not_isTorsion`,
   `vanishingZeta_surjective_id_powerSeries`, `span_X_sub_C_p_eq`, `evalAtPadicP`,
   `unboundedDefect_quotient_not_uniform_annihilator`, and `unboundedDefect_free_not_isTorsion`.
-/

@[expose] public section

noncomputable section

open IsLocalRing Polynomial
open scoped Pointwise Polynomial

namespace NumberTheory.IwasawaTheory.LambdaTorsion

/-! ### 1. Cyclotomic Distinguished Augmentation Polynomials and Division Theory -/

section CyclotomicAugmentation

variable {R : Type*} [CommRing R]

/-- Layer-$n$ cyclotomic augmentation polynomial $\omega_{p, n}(X) = (1 + X)^{p^n} - 1$. -/
def cyclotomicAugPoly (p n : ℕ) : R[X] :=
  (1 + Polynomial.X) ^ (p ^ n) - 1

/-- Layer-$n$ cyclotomic augmentation series $\omega_{p, n}(T) = (1 + T)^{p^n} - 1$. -/
def cyclotomicAugSeries (p n : ℕ) : PowerSeries R :=
  ((cyclotomicAugPoly p n : R[X]) : PowerSeries R)

/-- Relative cyclotomic trace $\nu_{p, m, n}(X) = \sum_{i < p^{n - m}} (1 + X)^{i p^m}$. -/
def cyclotomicNormPoly (p m n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (p ^ (n - m)), (1 + Polynomial.X) ^ (i * p ^ m)

/-- Power-series image $\nu_{p, m, n}(T) \in R⟦T⟧$ of `cyclotomicNormPoly`. -/
def cyclotomicNormSeries (p m n : ℕ) : PowerSeries R :=
  ((cyclotomicNormPoly p m n : R[X]) : PowerSeries R)

/-- Explicit power-series formula $\omega_{p, n}(T) = (1 + T)^{p^n} - 1$ in `PowerSeries R`. -/
theorem cyclotomicAugSeries_eq (p n : ℕ) :
    cyclotomicAugSeries (R := R) p n = (1 + PowerSeries.X) ^ (p ^ n) - 1 := by
  rw [cyclotomicAugSeries, cyclotomicAugPoly]
  simp

/-- At the base layer $n = 0$, $\omega_{p, 0}(X) = X$. -/
@[scoped simp]
theorem cyclotomicAugPoly_zero (p : ℕ) : cyclotomicAugPoly (R := R) p 0 = Polynomial.X := by
  rw [cyclotomicAugPoly, pow_zero, pow_one, add_sub_cancel_left]

/-- At the base layer $n = 0$, $\omega_{p, 0}(T) = T$ in `PowerSeries R`. -/
@[scoped simp]
theorem cyclotomicAugSeries_zero (p : ℕ) : cyclotomicAugSeries (R := R) p 0 = PowerSeries.X := by
  rw [cyclotomicAugSeries, cyclotomicAugPoly_zero, Polynomial.coe_X]

/-- Evaluating $\omega_{p, n}(X)$ at $X = 0$ gives $0$ in every layer $n \ge 0$. -/
theorem eval_zero_cyclotomicAugPoly (p n : ℕ) : (cyclotomicAugPoly (R := R) p n).eval 0 = 0 := by
  rw [cyclotomicAugPoly]
  simp

/-- The constant coefficient $[X^0]\omega_{p, n}(X)$ vanishes in $R[X]$. -/
theorem coeff_zero_cyclotomicAugPoly (p n : ℕ) : (cyclotomicAugPoly (R := R) p n).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_cyclotomicAugPoly]

/-- The constant coefficient $\omega_{p, n}(0)$ vanishes in `PowerSeries R`. -/
theorem constantCoeff_cyclotomicAugSeries (p n : ℕ) :
    PowerSeries.constantCoeff (cyclotomicAugSeries (R := R) p n) = 0 := by
  rw [cyclotomicAugSeries, Polynomial.constantCoeff_coe, coeff_zero_cyclotomicAugPoly]

private lemma coeff_one_one_add_X_pow (m : ℕ) :
    ((1 + Polynomial.X : R[X]) ^ m).coeff 1 = (m : R) := by
  induction m with
  | zero =>
    rw [pow_zero]
    simp [Polynomial.coeff_one]
  | succ m ih =>
    have h0 : ((1 + Polynomial.X : R[X]) ^ m).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ih, Polynomial.coeff_mul_X, h0,
      Nat.cast_add, Nat.cast_one]

/-- The linear coefficient $[X^1]\omega_{p, n}(X)$ equals $p^n$ in $R$. -/
theorem coeff_one_cyclotomicAugPoly (p n : ℕ) :
    (cyclotomicAugPoly (R := R) p n).coeff 1 = (p : R) ^ n := by
  have h1 : (1 : R[X]).coeff 1 = 0 := by simp [Polynomial.coeff_one]
  rw [cyclotomicAugPoly, Polynomial.coeff_sub, coeff_one_one_add_X_pow, h1, sub_zero, Nat.cast_pow]

/-- The linear coefficient $[T^1]\omega_{p, n}(T)$ in `PowerSeries R` equals $p^n$. -/
theorem coeff_one_cyclotomicAugSeries (p n : ℕ) :
    PowerSeries.coeff 1 (cyclotomicAugSeries (R := R) p n) = (p : R) ^ n := by
  rw [cyclotomicAugSeries, Polynomial.coeff_coe, coeff_one_cyclotomicAugPoly]

/-- Whenever $p \ne 0$, $\omega_{p, n}(X)$ is monic. -/
theorem monic_cyclotomicAugPoly {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    (cyclotomicAugPoly (R := R) p n).Monic := by
  rw [cyclotomicAugPoly]
  exact TauCeti.Polynomial.monic_one_add_X_pow_sub_one (pow_ne_zero n hp)

/-- Over a nontrivial commutative ring $R$ with $p \ne 0$, $\deg(\omega_{p, n}) = p^n$. -/
theorem degree_cyclotomicAugPoly [Nontrivial R] {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    (cyclotomicAugPoly (R := R) p n).degree = (p ^ n : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_cyclotomicAugPoly hp n).ne_zero,
    cyclotomicAugPoly, TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]

/-- Recursive cyclotomic transition $\omega_{p, n + 1}(X) = (1 + \omega_{p, n}(X))^p - 1$. -/
theorem cyclotomicAugPoly_succ_eq (p n : ℕ) :
    cyclotomicAugPoly (R := R) p (n + 1) = (1 + cyclotomicAugPoly p n) ^ p - 1 := by
  rw [cyclotomicAugPoly, cyclotomicAugPoly, add_sub_cancel, ← pow_mul, ← pow_succ]

/-- Compositional tower law $\omega_{p, m}(\omega_{p, n}(X)) = \omega_{p, n + m}(X)$ in $R[X]$. -/
theorem cyclotomicAugPoly_comp (p m n : ℕ) :
    (cyclotomicAugPoly (R := R) p m).comp (cyclotomicAugPoly p n) =
      cyclotomicAugPoly p (n + m) := by
  rw [cyclotomicAugPoly, cyclotomicAugPoly, cyclotomicAugPoly, Polynomial.sub_comp,
    Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    add_sub_cancel, ← pow_mul, ← pow_add]

/-- Recursive formula $\omega_{p, n + 1}(T) = (1 + \omega_{p, n}(T))^p - 1$ in `PowerSeries R`. -/
theorem cyclotomicAugSeries_succ_eq (p n : ℕ) :
    cyclotomicAugSeries (R := R) p (n + 1) = (1 + cyclotomicAugSeries p n) ^ p - 1 := by
  rw [cyclotomicAugSeries_eq, cyclotomicAugSeries_eq, add_sub_cancel, ← pow_mul, ← pow_succ]

/-- In characteristic $p$, Frobenius reduces $\omega_{p, n}(T)$ to $T^{p^n}$. -/
theorem cyclotomicAugSeries_charP (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) :
    cyclotomicAugSeries (R := R) p n = PowerSeries.X ^ (p ^ n) := by
  rw [cyclotomicAugSeries_eq]
  exact PowerSeries.one_add_X_pow_sub_one_eq_X_pow p R n

/-- Norm identity $\nu_{p, m, n}(X) \cdot \omega_{p, m}(X) = \omega_{p, n}(X)$ for $m \le n$. -/
theorem cyclotomicNormPoly_mul_cyclotomicAugPoly (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    cyclotomicNormPoly (R := R) p m n * cyclotomicAugPoly p m = cyclotomicAugPoly p n := by
  rw [cyclotomicNormPoly, cyclotomicAugPoly, cyclotomicAugPoly]
  have hsum : (∑ i ∈ Finset.range (p ^ (n - m)), (1 + Polynomial.X : R[X]) ^ (i * p ^ m)) =
      ∑ i ∈ Finset.range (p ^ (n - m)), ((1 + Polynomial.X : R[X]) ^ (p ^ m)) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, pow_mul]
  rw [hsum, geom_sum_mul, ← pow_mul, ← pow_add, Nat.add_sub_of_le h]

/-- Norm identity $\nu_{p, m, n}(T) \cdot \omega_{p, m}(T) = \omega_{p, n}(T)$ for $m \le n$. -/
theorem cyclotomicNormSeries_mul_cyclotomicAugSeries (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    cyclotomicNormSeries (R := R) p m n * cyclotomicAugSeries p m = cyclotomicAugSeries p n := by
  rw [cyclotomicNormSeries, cyclotomicAugSeries, cyclotomicAugSeries, ← Polynomial.coe_mul,
    cyclotomicNormPoly_mul_cyclotomicAugPoly p h]

/-- Divisibility $\omega_{p, m}(X) \mid \omega_{p, n}(X)$ in $R[X]$ for $m \le n$. -/
theorem cyclotomicAugPoly_dvd_of_le (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    cyclotomicAugPoly (R := R) p m ∣ cyclotomicAugPoly p n :=
  ⟨cyclotomicNormPoly p m n, by rw [mul_comm, cyclotomicNormPoly_mul_cyclotomicAugPoly p h]⟩

/-- Divisibility $\omega_{p, m}(T) \mid \omega_{p, n}(T)$ in `PowerSeries R` for $m \le n$. -/
theorem cyclotomicAugSeries_dvd_of_le (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    cyclotomicAugSeries (R := R) p m ∣ cyclotomicAugSeries p n :=
  ⟨cyclotomicNormSeries p m n, by rw [mul_comm, cyclotomicNormSeries_mul_cyclotomicAugSeries p h]⟩

/-- Antitone ideal containment $(\omega_{p, n}) \le (\omega_{p, m})$ in $R[X]$ for $m \le n$. -/
theorem span_cyclotomicAugPoly_antitone (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    Ideal.span {cyclotomicAugPoly (R := R) p n} ≤ Ideal.span {cyclotomicAugPoly p m} :=
  Ideal.span_singleton_le_span_singleton.mpr (cyclotomicAugPoly_dvd_of_le p h)

/-- Antitone ideal containment $(\omega_{p, n}) \le (\omega_{p, m})$ in `PowerSeries R`. -/
theorem span_cyclotomicAugSeries_antitone (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    Ideal.span {cyclotomicAugSeries (R := R) p n} ≤ Ideal.span {cyclotomicAugSeries p m} :=
  Ideal.span_singleton_le_span_singleton.mpr (cyclotomicAugSeries_dvd_of_le p h)

/-- Evaluating $\nu_{p, m, n}(X)$ at $X = 0$ yields $p^{n - m}$. -/
theorem eval_zero_cyclotomicNormPoly (p m n : ℕ) :
    (cyclotomicNormPoly (R := R) p m n).eval 0 = (p : R) ^ (n - m) := by
  change Polynomial.evalRingHom 0 (cyclotomicNormPoly (R := R) p m n) = (p : R) ^ (n - m)
  rw [cyclotomicNormPoly, map_sum]
  have h1 : ∀ i ∈ Finset.range (p ^ (n - m)),
      Polynomial.evalRingHom (0 : R) ((1 + Polynomial.X : R[X]) ^ (i * p ^ m)) = (1 : R) := by
    intro i _
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one, Nat.cast_pow]

/-- The constant coefficient $\nu_{p, m, n}(0)$ in `PowerSeries R` equals $p^{n - m}$. -/
theorem constantCoeff_cyclotomicNormSeries (p m n : ℕ) :
    PowerSeries.constantCoeff (cyclotomicNormSeries (R := R) p m n) = (p : R) ^ (n - m) := by
  rw [cyclotomicNormSeries, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    eval_zero_cyclotomicNormPoly]

/-- Euclidean division identity for any polynomial $f \in R[X]$ by $\omega_{p, n}(X)$. -/
theorem divModByMonic_cyclotomicAugPoly (p n : ℕ) (f : R[X]) :
    f %ₘ cyclotomicAugPoly p n + cyclotomicAugPoly p n * (f /ₘ cyclotomicAugPoly p n) = f :=
  Polynomial.modByMonic_add_div f (cyclotomicAugPoly p n)

/-- Degree bound $\deg(f \bmod \omega_{p, n}) < p^n$ when $R$ is nontrivial and $p \ne 0$. -/
theorem degree_modByMonic_cyclotomicAugPoly_lt [Nontrivial R] {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    (f : R[X]) :
    (f %ₘ cyclotomicAugPoly p n).degree < (p ^ n : ℕ) := by
  rw [← degree_cyclotomicAugPoly (R := R) hp n]
  exact Polynomial.degree_modByMonic_lt f (monic_cyclotomicAugPoly hp n)

/-- For prime $p$ and $(p : R) \in I$, $\omega_{p, n}(X)$ is Weierstrass distinguished at $I$. -/
theorem isDistinguishedAt_cyclotomicAugPoly {p : ℕ} [Fact p.Prime] {I : Ideal R}
    (hI : (p : R) ∈ I) (n : ℕ) :
    (cyclotomicAugPoly (R := R) p n).IsDistinguishedAt I := by
  rw [cyclotomicAugPoly]
  exact TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one Fact.out hI n

/-- **Weierstrass division by $\omega_{p, n}(T)$ in `PowerSeries R`.** -/
theorem exists_weierstrassDivision_cyclotomicAugSeries {p : ℕ} [Fact p.Prime] {I : Ideal R}
    [IsAdicComplete I R] (hI : (p : R) ∈ I) (n : ℕ) (f : PowerSeries R) :
    ∃ (q : PowerSeries R) (r : R[X]),
      f.IsWeierstrassDivisionAt ((cyclotomicAugPoly (R := R) p n : R[X]) : PowerSeries R) q r I ∧
        f = cyclotomicAugSeries p n * q + (r : PowerSeries R) := by
  have hD := (isDistinguishedAt_cyclotomicAugPoly hI n).isWeierstrassDivisorAt'
  exact ⟨hD.div f, hD.mod f, hD.isWeierstrassDivisionAt_div_mod f,
    (hD.isWeierstrassDivisionAt_div_mod f).eq_mul_add⟩

/-- **Weierstrass finite-layer quotient isomorphism**
$R[X] / (\omega_{p, n}(X)) \simeq_R R⟦T⟧ / (\omega_{p, n}(T))$. -/
def cyclotomicQuotientEquiv {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) :
    (R[X] ⧸ Ideal.span {cyclotomicAugPoly (R := R) p n}) ≃ₐ[R]
      (PowerSeries R ⧸ Ideal.span {cyclotomicAugSeries (R := R) p n}) :=
  (isDistinguishedAt_cyclotomicAugPoly hI n).algEquivQuotient

/-- Action of `cyclotomicQuotientEquiv` on polynomial residue classes. -/
@[scoped simp]
theorem cyclotomicQuotientEquiv_mk {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) (g : R[X]) :
    cyclotomicQuotientEquiv hI n
        (Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p n}) g) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugSeries (R := R) p n}) (g : PowerSeries R) := rfl

/-- Inverse action of `cyclotomicQuotientEquiv` on coerced polynomial classes. -/
@[scoped simp]
theorem cyclotomicQuotientEquiv_symm_mk_coe {p : ℕ} [Fact p.Prime] {I : Ideal R}
    [IsAdicComplete I R] (hI : (p : R) ∈ I) (n : ℕ) (g : R[X]) :
    (cyclotomicQuotientEquiv hI n).symm
        (Ideal.Quotient.mk (Ideal.span {cyclotomicAugSeries (R := R) p n}) (g : PowerSeries R)) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p n}) g := by
  rw [AlgEquiv.symm_apply_eq, cyclotomicQuotientEquiv_mk]

end CyclotomicAugmentation

/-! ### 2. Augmentation Filtration $(I, T)^{n+1}$ and Cofinal Identity $\bigcap_n (\omega_n) = 0$ -/

section CofinalIntersection

variable {R : Type*} [CommRing R]

/-- Augmentation filtration ideal $\{f \in R⟦T⟧ \mid f(0) \in I\}$. -/
def augFiltrationIdeal (I : Ideal R) : Ideal (PowerSeries R) :=
  I.comap PowerSeries.constantCoeff

/-- Membership in `augFiltrationIdeal I` is determined by the constant coefficient. -/
theorem mem_augFiltrationIdeal_iff {I : Ideal R} {f : PowerSeries R} :
    f ∈ augFiltrationIdeal I ↔ PowerSeries.constantCoeff f ∈ I := Iff.rfl

/-- The indeterminate $T$ belongs to `augFiltrationIdeal I` for every ideal $I$. -/
theorem X_mem_augFiltrationIdeal (I : Ideal R) :
    (PowerSeries.X : PowerSeries R) ∈ augFiltrationIdeal I := by
  rw [mem_augFiltrationIdeal_iff, PowerSeries.constantCoeff_X]
  exact I.zero_mem

/-- A constant power series $C(r)$ belongs to `augFiltrationIdeal I` iff $r \in I$. -/
theorem C_mem_augFiltrationIdeal_iff {I : Ideal R} {r : R} :
    PowerSeries.C r ∈ augFiltrationIdeal I ↔ r ∈ I := by
  rw [mem_augFiltrationIdeal_iff, PowerSeries.constantCoeff_C]

/-- For local $R$, `augFiltrationIdeal (maximalIdeal R) = maximalIdeal (PowerSeries R)`. -/
theorem augFiltrationIdeal_maximalIdeal [IsLocalRing R] :
    augFiltrationIdeal (maximalIdeal R) = maximalIdeal (PowerSeries R) :=
  TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff.symm

/-- Whenever $(p : R) \in I$, $\nu_{p, n, n + 1}(T)$ belongs to `augFiltrationIdeal I`. -/
theorem cyclotomicNormSeries_succ_mem_augFiltrationIdeal {p : ℕ} {I : Ideal R}
    (hpI : (p : R) ∈ I) (n : ℕ) :
    cyclotomicNormSeries p n (n + 1) ∈ augFiltrationIdeal I := by
  rw [mem_augFiltrationIdeal_iff, constantCoeff_cyclotomicNormSeries, Nat.add_sub_cancel_left,
    pow_one]
  exact hpI

/-- **$(I, T)$-adic filtration**: if $(p : R) \in I$, $\omega_{p, n}(T) \in (I, T)^{n + 1}$. -/
theorem cyclotomicAugSeries_mem_augFiltrationIdeal_pow {p : ℕ} {I : Ideal R} (hpI : (p : R) ∈ I)
    (n : ℕ) : cyclotomicAugSeries (R := R) p n ∈ augFiltrationIdeal I ^ (n + 1) := by
  induction n with
  | zero =>
    rw [cyclotomicAugSeries_zero, pow_one]
    exact X_mem_augFiltrationIdeal I
  | succ n ih =>
    rw [← cyclotomicNormSeries_mul_cyclotomicAugSeries p (Nat.le_succ n), pow_succ']
    exact Ideal.mul_mem_mul (cyclotomicNormSeries_succ_mem_augFiltrationIdeal hpI n) ih

/-- Degree-$k$ coefficients of $\omega_{p, n}(T)$ lie in $I^{n + 1 - k}$ if $(p : R) \in I$. -/
theorem coeff_cyclotomicAugSeries_mem_pow {p : ℕ} {I : Ideal R} (hpI : (p : R) ∈ I) (n k : ℕ) :
    PowerSeries.coeff k (cyclotomicAugSeries (R := R) p n) ∈ I ^ (n + 1 - k) := by
  have hmem := cyclotomicAugSeries_mem_augFiltrationIdeal_pow hpI n
  rw [augFiltrationIdeal, PowerSeries.mem_comap_constantCoeff_pow_iff] at hmem
  exact hmem k

/-- Principal ideal bound $(\omega_{p, n}(T)) \le (I, T)^{n + 1}$ when $(p : R) \in I$. -/
theorem span_cyclotomicAugSeries_le_augFiltrationIdeal_pow {p : ℕ} {I : Ideal R}
    (hpI : (p : R) ∈ I) (n : ℕ) :
    Ideal.span {cyclotomicAugSeries (R := R) p n} ≤ augFiltrationIdeal I ^ (n + 1) :=
  (Ideal.span_singleton_le_iff_mem _).mpr (cyclotomicAugSeries_mem_augFiltrationIdeal_pow hpI n)

/-- **Cofinal intersection theorem over $I$-adically Hausdorff rings.** -/
theorem iInf_span_cyclotomicAugSeries_eq_bot_of_isHausdorff {p : ℕ} {I : Ideal R}
    (hpI : (p : R) ∈ I) [IsHausdorff I R] :
    ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := R) p n} = ⊥ := by
  have hH : IsHausdorff (augFiltrationIdeal I) (PowerSeries R) :=
    PowerSeries.isHausdorff_comap_constantCoeff (I := I)
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  refine hH.haus' f fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have hpow : Ideal.span {cyclotomicAugSeries (R := R) p n} ≤ augFiltrationIdeal I ^ n :=
    (span_cyclotomicAugSeries_le_augFiltrationIdeal_pow hpI n).trans
      (Ideal.pow_le_pow_right (Nat.le_succ n))
  exact hpow (Ideal.mem_iInf.mp hf n)

/-- Over an $I$-adically Hausdorff ring with $(p : R) \in I$, divisibility by every $\omega_{p, n}$
forces $f = 0$. -/
theorem eq_zero_of_forall_cyclotomicAugSeries_dvd {p : ℕ} {I : Ideal R} (hpI : (p : R) ∈ I)
    [IsHausdorff I R] {f : PowerSeries R}
    (hf : ∀ n : ℕ, cyclotomicAugSeries (R := R) p n ∣ f) : f = 0 := by
  have hmem : f ∈ ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := R) p n} :=
    Ideal.mem_iInf.mpr fun n ↦ Ideal.mem_span_singleton.mpr (hf n)
  rwa [iInf_span_cyclotomicAugSeries_eq_bot_of_isHausdorff hpI, Ideal.mem_bot] at hmem

/-- **Cofinal intersection theorem over Noetherian domains** where $(p : R)$ is not a unit. -/
theorem iInf_span_cyclotomicAugSeries_eq_bot_of_not_isUnit [IsDomain R] [IsNoetherianRing R]
    {p : ℕ} (hp : ¬ IsUnit (p : R)) :
    ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := R) p n} = ⊥ := by
  let I : Ideal R := Ideal.span {(p : R)}
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ hp (Ideal.span_singleton_eq_top.mp htop)
  have hHaus : IsHausdorff I R := IsHausdorff.of_isDomain (R := R) (I := I) hI_ne_top
  exact @iInf_span_cyclotomicAugSeries_eq_bot_of_isHausdorff R _ p I
    (Ideal.mem_span_singleton_self (p : R)) hHaus

/-- Over $\mathbb{Z}$ for any $p > 1$, $\bigcap_{n \ge 0} (\omega_{p, n}(T)) = \{0\}$. -/
theorem iInf_span_cyclotomicAugSeries_int_eq_bot {p : ℕ} (hp : 1 < p) :
    ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := ℤ) p n} = ⊥ := by
  refine iInf_span_cyclotomicAugSeries_eq_bot_of_not_isUnit fun hu ↦ ?_
  have habs : Int.natAbs (p : ℤ) = 1 := Int.isUnit_iff_natAbs_eq.mp hu
  rw [Int.natAbs_natCast] at habs
  omega

/-- Over $\mathbb{Z}_p$, $\bigcap_{n \ge 0} (\omega_{p, n}(T)) = \{0\}$ in $\mathbb{Z}_p⟦T⟧$. -/
theorem iInf_span_cyclotomicAugSeries_padicInt_eq_bot (p : ℕ) [Fact p.Prime] :
    ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p n} = ⊥ :=
  iInf_span_cyclotomicAugSeries_eq_bot_of_not_isUnit (PadicInt.p_nonunit (p := p))

/-- Non-divisibility propagates upward across $n \ge n_0$. -/
theorem forall_ge_not_mem_span_of_not_mem {p n₀ : ℕ} {f : PowerSeries R}
    (hf : f ∉ Ideal.span {cyclotomicAugSeries (R := R) p n₀}) {n : ℕ} (hn : n₀ ≤ n) :
    f ∉ Ideal.span {cyclotomicAugSeries (R := R) p n} :=
  fun hmem ↦ hf (span_cyclotomicAugSeries_antitone p hn hmem)

/-- **Eventual finite-layer nonvanishing of nonzero zeta series** in $\mathbb{Z}_p⟦T⟧$. -/
theorem exists_layer_not_mem_span_of_ne_zero {p : ℕ} [Fact p.Prime] {z : PowerSeries ℤ_[p]}
    (hz : z ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → z ∉ Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p n} := by
  by_contra hall
  refine hz ?_
  have hmem : z ∈ ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p n} := by
    rw [Ideal.mem_iInf]
    intro n
    by_contra hnot
    exact hall ⟨n, fun m hm ↦ forall_ge_not_mem_span_of_not_mem hnot hm⟩
  rwa [iInf_span_cyclotomicAugSeries_padicInt_eq_bot p, Ideal.mem_bot] at hmem

end CofinalIntersection

/-! ### 3. Projective Cyclotomic Tower $R_n = R[X] / (\omega_{p, n})$ -/

section CyclotomicTower

/-- The finite cyclotomic layer algebra $R_n = R[X] / (\omega_{p, n}(X))$. -/
abbrev CyclotomicLayerAlg (R : Type*) [CommRing R] (p n : ℕ) : Type _ :=
  R[X] ⧸ Ideal.span {cyclotomicAugPoly (R := R) p n}

variable {R : Type*} [CommRing R]

/-- Canonical transition $R$-algebra map $R_n \to R_m$ for $m \le n$. -/
def cyclotomicLayerTransition (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    CyclotomicLayerAlg R p n →ₐ[R] CyclotomicLayerAlg R p m :=
  Ideal.Quotient.factorₐ R (span_cyclotomicAugPoly_antitone p h)

/-- Single-step cyclotomic transition $R_{n + 1} \to R_n$. -/
def cyclotomicLayerStep (p n : ℕ) :
    CyclotomicLayerAlg R p (n + 1) →ₐ[R] CyclotomicLayerAlg R p n :=
  cyclotomicLayerTransition p (Nat.le_succ n)

/-- Action of `cyclotomicLayerTransition` on polynomial residue classes. -/
@[scoped simp]
theorem cyclotomicLayerTransition_mk (p : ℕ) {m n : ℕ} (h : m ≤ n) (g : R[X]) :
    cyclotomicLayerTransition p h
        (Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p n}) g) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p m}) g := rfl

/-- Reflexivity of `cyclotomicLayerTransition`. -/
@[scoped simp]
theorem cyclotomicLayerTransition_refl (p : ℕ) {n : ℕ} (h : n ≤ n) :
    cyclotomicLayerTransition (R := R) p h = AlgHom.id R (CyclotomicLayerAlg R p n) := by
  ext x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Functorial composition of cyclotomic layer transitions across $k \le m \le n$. -/
theorem cyclotomicLayerTransition_comp (p : ℕ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (cyclotomicLayerTransition (R := R) p hkm).comp (cyclotomicLayerTransition p hmn) =
      cyclotomicLayerTransition p (hkm.trans hmn) := by
  ext x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Every cyclotomic layer transition map $R_n \to R_m$ ($m \le n$) is surjective. -/
theorem cyclotomicLayerTransition_surjective (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (cyclotomicLayerTransition (R := R) p h) := by
  intro y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p n}) g, rfl⟩

/-- Completed Iwasawa projection $R⟦T⟧ \to R_n$ over an $I$-adically complete
ring $R$ with $(p : R) \in I$. -/
def cyclotomicTowerProj {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) : PowerSeries R →ₐ[R] CyclotomicLayerAlg R p n :=
  (cyclotomicQuotientEquiv hI n).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ R (Ideal.span {cyclotomicAugSeries (R := R) p n}))

/-- On coerced polynomials $g \in R[X]$, `cyclotomicTowerProj` is the quotient map to $R_n$. -/
@[scoped simp]
theorem cyclotomicTowerProj_coe {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) (g : R[X]) :
    cyclotomicTowerProj hI n (g : PowerSeries R) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p n}) g :=
  cyclotomicQuotientEquiv_symm_mk_coe hI n g

/-- `cyclotomicTowerProj` maps $T$ to the residue class of $X$ in $R_n$. -/
@[scoped simp]
theorem cyclotomicTowerProj_X {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) :
    cyclotomicTowerProj hI n PowerSeries.X =
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := R) p n}) Polynomial.X := by
  rw [← Polynomial.coe_X, cyclotomicTowerProj_coe]

/-- Surjectivity of `cyclotomicTowerProj` onto every finite layer $R_n$. -/
theorem cyclotomicTowerProj_surjective {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) : Function.Surjective (cyclotomicTowerProj hI n) :=
  (cyclotomicQuotientEquiv hI n).symm.surjective.comp Ideal.Quotient.mk_surjective

/-- The kernel of `cyclotomicTowerProj` at layer $n$ is $(\omega_{p, n}(T))$. -/
theorem ker_cyclotomicTowerProj {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) :
    RingHom.ker (cyclotomicTowerProj hI n) = Ideal.span {cyclotomicAugSeries (R := R) p n} := by
  ext f
  rw [RingHom.mem_ker, cyclotomicTowerProj, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff _ (cyclotomicQuotientEquiv hI n).symm.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

/-- A formal power series $f$ vanishes in layer $n$ iff $\omega_{p, n}(T)$ divides $f$. -/
theorem cyclotomicTowerProj_eq_zero_iff {p : ℕ} [Fact p.Prime] {I : Ideal R} [IsAdicComplete I R]
    (hI : (p : R) ∈ I) (n : ℕ) (f : PowerSeries R) :
    cyclotomicTowerProj hI n f = 0 ↔ cyclotomicAugSeries p n ∣ f := by
  rw [← RingHom.mem_ker, ker_cyclotomicTowerProj, Ideal.mem_span_singleton]

/-- **Projective compatibility of `cyclotomicTowerProj`** across layers $m \le n$. -/
theorem cyclotomicLayerTransition_cyclotomicTowerProj {p : ℕ} [Fact p.Prime] {I : Ideal R}
    [IsAdicComplete I R] (hI : (p : R) ∈ I) {m n : ℕ} (h : m ≤ n) (f : PowerSeries R) :
    cyclotomicLayerTransition p h (cyclotomicTowerProj hI n f) = cyclotomicTowerProj hI m f := by
  have hEq : (cyclotomicLayerTransition p h).comp (cyclotomicTowerProj hI n) =
      cyclotomicTowerProj hI m := by
    refine (isDistinguishedAt_cyclotomicAugPoly hI n).algHom_ext ?_ ?_
    · rw [AlgHom.comp_apply]
      change cyclotomicLayerTransition p h (cyclotomicTowerProj hI n (cyclotomicAugSeries p n)) = 0
      rw [(cyclotomicTowerProj_eq_zero_iff hI n _).mpr dvd_rfl, map_zero]
    · rw [AlgHom.comp_apply, cyclotomicTowerProj_X, cyclotomicLayerTransition_mk,
        cyclotomicTowerProj_X]
  exact DFunLike.congr_fun hEq f

/-- Canonical completed projection $\mathbb{Z}_p⟦T⟧ \to \mathbb{Z}_p[X] / (\omega_{p, n}(X))$. -/
def padicCyclotomicProj (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries ℤ_[p] →ₐ[ℤ_[p]] CyclotomicLayerAlg ℤ_[p] p n :=
  cyclotomicTowerProj ((mem_maximalIdeal (p : ℤ_[p])).mpr (PadicInt.p_nonunit (p := p))) n

/-- Action of `padicCyclotomicProj` on polynomials $g \in \mathbb{Z}_p[X]$. -/
@[scoped simp]
theorem padicCyclotomicProj_coe (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℤ_[p][X]) :
    padicCyclotomicProj p n (g : PowerSeries ℤ_[p]) =
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := ℤ_[p]) p n}) g :=
  cyclotomicTowerProj_coe _ n g

/-- Surjectivity of `padicCyclotomicProj` onto every finite layer over $\mathbb{Z}_p$. -/
theorem padicCyclotomicProj_surjective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective (padicCyclotomicProj p n) :=
  cyclotomicTowerProj_surjective _ n

/-- The kernel of `padicCyclotomicProj` at layer $n$ is $(\omega_{p, n}(T))$. -/
theorem ker_padicCyclotomicProj (p : ℕ) [Fact p.Prime] (n : ℕ) :
    RingHom.ker (padicCyclotomicProj p n) = Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p n} :=
  ker_cyclotomicTowerProj _ n

/-- A $p$-adic power series maps to $0$ in layer $n$ iff $\omega_{p, n}(T)$ divides it. -/
theorem padicCyclotomicProj_eq_zero_iff (p : ℕ) [Fact p.Prime] (n : ℕ) (f : PowerSeries ℤ_[p]) :
    padicCyclotomicProj p n f = 0 ↔ cyclotomicAugSeries p n ∣ f :=
  cyclotomicTowerProj_eq_zero_iff _ n f

/-- Multi-step transition compatibility of `padicCyclotomicProj` for $m \le n$. -/
@[scoped simp]
theorem cyclotomicLayerTransition_padicCyclotomicProj (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (h : m ≤ n) (f : PowerSeries ℤ_[p]) :
    cyclotomicLayerTransition p h (padicCyclotomicProj p n f) = padicCyclotomicProj p m f :=
  cyclotomicLayerTransition_cyclotomicTowerProj _ h f

/-- Single-step transition compatibility of `padicCyclotomicProj` from layer $n + 1$ to $n$. -/
@[scoped simp]
theorem cyclotomicLayerStep_padicCyclotomicProj (p : ℕ) [Fact p.Prime] (n : ℕ)
    (f : PowerSeries ℤ_[p]) :
    cyclotomicLayerStep p n (padicCyclotomicProj p (n + 1) f) = padicCyclotomicProj p n f :=
  cyclotomicLayerTransition_padicCyclotomicProj p (Nat.le_succ n) f

/-- For nonzero $z_\infty \in \mathbb{Z}_p⟦T⟧$, all projections above some $n_0$ are nonzero. -/
theorem exists_padicCyclotomicProj_ne_zero {p : ℕ} [Fact p.Prime] {z : PowerSeries ℤ_[p]}
    (hz : z ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → padicCyclotomicProj p n z ≠ 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_layer_not_mem_span_of_ne_zero hz
  refine ⟨n₀, fun n hn h0 ↦ hn₀ n hn ?_⟩
  rwa [← ker_padicCyclotomicProj, RingHom.mem_ker]

end CyclotomicTower

/-! ### 4. Norm-Compatible Kato Zeta Series and Concrete Realizations -/

section KatoZeta

/-- **Norm-compatible cyclotomic zeta tower (Kato, *Astérisque* 295, §13).** -/
structure KatoZetaSeries (p : ℕ) [Fact p.Prime] where
  /-- Finite-layer zeta class $z_n \in \mathbb{Z}_p[X] / (\omega_{p, n}(X))$ at layer $n$. -/
  layer : ∀ n : ℕ, CyclotomicLayerAlg ℤ_[p] p n
  /-- Single-step transition compatibility $R_{n + 1} \to R_n$ across the cyclotomic tower. -/
  step_layer : ∀ n : ℕ, cyclotomicLayerStep p n (layer (n + 1)) = layer n
  /-- Completed Iwasawa zeta power series $z_\infty \in \mathbb{Z}_p⟦T⟧$. -/
  limitSeries : PowerSeries ℤ_[p]
  /-- Compatibility between $z_\infty$ and every finite-layer zeta class $z_n$. -/
  proj_limitSeries : ∀ n : ℕ, padicCyclotomicProj p n limitSeries = layer n

/-- Two `KatoZetaSeries` coincide whenever their limit power series coincide. -/
theorem KatoZetaSeries.ext {p : ℕ} [Fact p.Prime] {Z₁ Z₂ : KatoZetaSeries p}
    (h : Z₁.limitSeries = Z₂.limitSeries) : Z₁ = Z₂ := by
  cases Z₁ with
  | mk l₁ s₁ f₁ p₁ =>
    cases Z₂ with
    | mk l₂ s₂ f₂ p₂ =>
      subst h
      have hl : l₁ = l₂ := funext fun n ↦ (p₁ n).symm.trans (p₂ n)
      subst hl
      rfl

/-- Multi-step transition compatibility $z_m = \mathrm{tr}_{n \to m}(z_n)$ for $m \le n$. -/
theorem KatoZetaSeries.transition_layer {p : ℕ} [Fact p.Prime] (Z : KatoZetaSeries p) {m n : ℕ}
    (h : m ≤ n) : cyclotomicLayerTransition p h (Z.layer n) = Z.layer m := by
  rw [← Z.proj_limitSeries n, cyclotomicLayerTransition_padicCyclotomicProj, Z.proj_limitSeries]

/-- Canonical `KatoZetaSeries` projecting $z_\infty \in \mathbb{Z}_p⟦T⟧$ to all finite layers. -/
def KatoZetaSeries.ofPowerSeries (p : ℕ) [Fact p.Prime] (z : PowerSeries ℤ_[p]) :
    KatoZetaSeries p where
  layer n := padicCyclotomicProj p n z
  step_layer n := cyclotomicLayerStep_padicCyclotomicProj p n z
  limitSeries := z
  proj_limitSeries _ := rfl

/-- Limit series of `KatoZetaSeries.ofPowerSeries`. -/
@[scoped simp]
theorem KatoZetaSeries.limitSeries_ofPowerSeries (p : ℕ) [Fact p.Prime] (z : PowerSeries ℤ_[p]) :
    (KatoZetaSeries.ofPowerSeries p z).limitSeries = z := rfl

/-- Finite-layer component of `KatoZetaSeries.ofPowerSeries`. -/
@[scoped simp]
theorem KatoZetaSeries.layer_ofPowerSeries (p : ℕ) [Fact p.Prime] (z : PowerSeries ℤ_[p]) (n : ℕ) :
    (KatoZetaSeries.ofPowerSeries p z).layer n = padicCyclotomicProj p n z := rfl

private lemma compatible_transition_of_step {p : ℕ} [Fact p.Prime]
    {z : ∀ n : ℕ, CyclotomicLayerAlg ℤ_[p] p n}
    (hz : ∀ n : ℕ, cyclotomicLayerStep p n (z (n + 1)) = z n) {m n : ℕ} (h : m ≤ n) :
    cyclotomicLayerTransition p h (z n) = z m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : m ≤ m + d := Nat.le_add_right m d
    have h2 : m + d ≤ m + (d + 1) := by omega
    rw [← cyclotomicLayerTransition_comp p h1 h2, AlgHom.comp_apply]
    have hstep : cyclotomicLayerTransition p h2 (z (m + (d + 1))) = z (m + d) := by
      have heq : m + (d + 1) = (m + d) + 1 := (add_assoc m d 1).symm
      cases heq
      exact hz (m + d)
    rw [hstep, ih h1]

/-- **Inverse-limit existence and uniqueness for norm-compatible cyclotomic zeta families.** -/
theorem existsUnique_limitSeries_of_compatible_layers (p : ℕ) [Fact p.Prime]
    (z : ∀ n : ℕ, CyclotomicLayerAlg ℤ_[p] p n)
    (hz : ∀ n : ℕ, cyclotomicLayerStep p n (z (n + 1)) = z n) :
    ∃! F : PowerSeries ℤ_[p], ∀ n : ℕ, padicCyclotomicProj p n F = z n := by
  have hpM : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
    (mem_maximalIdeal (p : ℤ_[p])).mpr (PadicInt.p_nonunit (p := p))
  choose G hG using fun n ↦ padicCyclotomicProj_surjective p n (z n)
  have hω : ∀ {m n : ℕ}, m ≤ n →
      G m - G n ∈ Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p m} := by
    intro m n hmn
    rw [← ker_padicCyclotomicProj, RingHom.sub_mem_ker_iff, hG m,
      ← cyclotomicLayerTransition_padicCyclotomicProj p hmn, hG n,
      compatible_transition_of_step hz hmn]
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → G m - G n ∈ maximalIdeal (PowerSeries ℤ_[p]) ^ m := by
    intro m n hmn
    have hsub : Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p m} ≤
        maximalIdeal (PowerSeries ℤ_[p]) ^ m := by
      rw [← augFiltrationIdeal_maximalIdeal]
      exact (span_cyclotomicAugSeries_le_augFiltrationIdeal_pow hpM m).trans
        (Ideal.pow_le_pow_right (Nat.le_succ m))
    exact hsub (hω hmn)
  obtain ⟨F, hF⟩ := IsPrecomplete.prec' (I := maximalIdeal (PowerSeries ℤ_[p])) G fun hmn ↦ by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hcauchy hmn
  have hF_proj : ∀ n : ℕ, padicCyclotomicProj p n F = z n := by
    intro n
    let ω : Ideal (PowerSeries ℤ_[p]) := Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p n}
    rw [← hG n, ← RingHom.sub_mem_ker_iff, ker_padicCyclotomicProj]
    change F - G n ∈ ω
    rw [← Submodule.Quotient.eq]
    refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal (PowerSeries ℤ_[p]))).mpr fun i ↦ ?_
    have hk : Submodule.Quotient.mk (p := ω) (G n) =
        Submodule.Quotient.mk (p := ω) (G (max i n)) :=
      (Submodule.Quotient.eq ω).mpr (hω (le_max_right i n))
    have hFk : F ≡ G (max i n)
        [SMOD maximalIdeal (PowerSeries ℤ_[p]) ^ i •
          (⊤ : Submodule (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]))] :=
      (hF (max i n)).symm.mono
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left i n)))
    rw [hk]
    exact (hFk.map ω.mkQ).mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.smul_top_le_comap_smul_top _ _))
  refine ⟨F, hF_proj, fun F' hF' ↦ ?_⟩
  have hdiff : F' - F ∈ ⨅ n : ℕ, Ideal.span {cyclotomicAugSeries (R := ℤ_[p]) p n} := by
    rw [Ideal.mem_iInf]
    intro n
    rw [← ker_padicCyclotomicProj, RingHom.sub_mem_ker_iff, hF' n, hF_proj n]
  rw [iInf_span_cyclotomicAugSeries_padicInt_eq_bot p, Ideal.mem_bot, sub_eq_zero] at hdiff
  exact hdiff

/-- Assembles a `KatoZetaSeries` from any step-compatible projective family. -/
def KatoZetaSeries.ofCompatibleLayers (p : ℕ) [Fact p.Prime]
    (z : ∀ n : ℕ, CyclotomicLayerAlg ℤ_[p] p n)
    (hz : ∀ n : ℕ, cyclotomicLayerStep p n (z (n + 1)) = z n) : KatoZetaSeries p where
  layer := z
  step_layer := hz
  limitSeries := (existsUnique_limitSeries_of_compatible_layers p z hz).choose
  proj_limitSeries := (existsUnique_limitSeries_of_compatible_layers p z hz).choose_spec.1

/-- Layer recovery for `KatoZetaSeries.ofCompatibleLayers`. -/
@[scoped simp]
theorem KatoZetaSeries.layer_ofCompatibleLayers (p : ℕ) [Fact p.Prime]
    (z : ∀ n : ℕ, CyclotomicLayerAlg ℤ_[p] p n)
    (hz : ∀ n : ℕ, cyclotomicLayerStep p n (z (n + 1)) = z n) (n : ℕ) :
    (KatoZetaSeries.ofCompatibleLayers p z hz).layer n = z n := rfl

/-- Predicate asserting that a norm-compatible cyclotomic zeta tower has $z_\infty \ne 0$. -/
def KatoZetaSeries.Nonvanishing {p : ℕ} [Fact p.Prime] (Z : KatoZetaSeries p) : Prop :=
  Z.limitSeries ≠ 0

/-- **Finite-layer detection of zeta nonvanishing**: `Z.Nonvanishing` holds iff some `Z.layer n` is
nonzero. -/
theorem KatoZetaSeries.nonvanishing_iff_exists_layer_ne_zero {p : ℕ} [Fact p.Prime]
    (Z : KatoZetaSeries p) : Z.Nonvanishing ↔ ∃ n : ℕ, Z.layer n ≠ 0 := by
  constructor
  · intro hZ
    obtain ⟨n₀, hn₀⟩ := exists_padicCyclotomicProj_ne_zero hZ
    exact ⟨n₀, (Z.proj_limitSeries n₀) ▸ hn₀ n₀ le_rfl⟩
  · rintro ⟨n, hn⟩ h0
    apply hn
    rw [← Z.proj_limitSeries n, h0, map_zero]

/-- Whenever `Z.Nonvanishing` holds, `Z.layer n ≠ 0` for all sufficiently large $n \ge n_0$. -/
theorem KatoZetaSeries.exists_threshold_layer_ne_zero {p : ℕ} [Fact p.Prime] {Z : KatoZetaSeries p}
    (hZ : Z.Nonvanishing) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Z.layer n ≠ 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_padicCyclotomicProj_ne_zero hZ
  exact ⟨n₀, fun n hn ↦ (Z.proj_limitSeries n) ▸ hn₀ n hn⟩

/-- **Ground realization 1 (`unitKatoZetaSeries`)**: $z_\infty = 1$ over $\mathbb{Z}_p$. -/
def unitKatoZetaSeries (p : ℕ) [Fact p.Prime] : KatoZetaSeries p :=
  KatoZetaSeries.ofPowerSeries p 1

/-- Limit power series of `unitKatoZetaSeries`. -/
@[scoped simp]
theorem limitSeries_unitKatoZetaSeries (p : ℕ) [Fact p.Prime] :
    (unitKatoZetaSeries p).limitSeries = 1 := rfl

/-- Ground producer 1 for `KatoZetaSeries.Nonvanishing`: $z_\infty = 1$ is nonvanishing. -/
theorem nonvanishing_unitKatoZetaSeries (p : ℕ) [Fact p.Prime] :
    (unitKatoZetaSeries p).Nonvanishing := one_ne_zero

/-- **Ground realization 2 (`linearKatoZetaSeries`)**: $z_\infty = T - p$ over $\mathbb{Z}_p$. -/
def linearKatoZetaSeries (p : ℕ) [Fact p.Prime] : KatoZetaSeries p :=
  KatoZetaSeries.ofPowerSeries p (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))

/-- Limit power series of `linearKatoZetaSeries`. -/
@[scoped simp]
theorem limitSeries_linearKatoZetaSeries (p : ℕ) [Fact p.Prime] :
    (linearKatoZetaSeries p).limitSeries = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) := rfl

/-- Ground producer 2 for `KatoZetaSeries.Nonvanishing`: $z_\infty = T - p$ is nonvanishing. -/
theorem nonvanishing_linearKatoZetaSeries (p : ℕ) [Fact p.Prime] :
    (linearKatoZetaSeries p).Nonvanishing := by
  intro h0
  have hc := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) h0
  simp only [limitSeries_linearKatoZetaSeries, map_sub, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, zero_sub, map_zero, neg_eq_zero] at hc
  exact (PadicInt.irreducible_p (p := p)).ne_zero hc

/-- At base layer $n = 0$, $z_\infty = T - p$ projects to a nonzero residue class in $R_0$. -/
theorem layer_zero_linearKatoZetaSeries_ne_zero (p : ℕ) [Fact p.Prime] :
    (linearKatoZetaSeries p).layer 0 ≠ 0 := by
  have hcoe : (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) =
      ((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  change padicCyclotomicProj p 0 (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) ≠ 0
  rw [hcoe, padicCyclotomicProj_coe]
  intro hmem
  rw [Ideal.Quotient.eq_zero_iff_mem, cyclotomicAugPoly_zero, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval 0) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    Polynomial.eval_mul, zero_mul, neg_eq_zero] at hev
  exact (PadicInt.irreducible_p (p := p)).ne_zero hev

end KatoZeta

/-! ### 5. Finite-Layer Kolyvagin Annihilation and Cyclotomically Separated Modules -/

section KolyvaginLayers

/-- Congruent power series modulo $(\omega_{p, n}(T))$ act identically on $M / \omega_{p, n} M$. -/
theorem smul_quotSMulTop_eq_of_sub_mem_span {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module (PowerSeries R) M] {p n : ℕ} {f g : PowerSeries R}
    (hfg : f - g ∈ Ideal.span {cyclotomicAugSeries (R := R) p n})
    (q : QuotSMulTop (cyclotomicAugSeries (R := R) p n) M) :
    f • q = g • q := by
  let S : Submodule (PowerSeries R) M :=
    cyclotomicAugSeries (R := R) p n • (⊤ : Submodule (PowerSeries R) M)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
  change Submodule.Quotient.mk (p := S) (f • x) = Submodule.Quotient.mk (p := S) (g • x)
  rw [Submodule.Quotient.eq]
  rcases Ideal.mem_span_singleton.mp hfg with ⟨u, hu⟩
  have hsub : f • x - g • x = cyclotomicAugSeries (R := R) p n • (u • x) := by
    rw [← sub_smul, hu, mul_smul]
  rw [hsub]
  exact Submodule.smul_mem_pointwise_smul (u • x) (cyclotomicAugSeries (R := R) p n) ⊤ trivial

/-- Series with equal projections in $R_n$ act identically on $M / \omega_{p, n} M$. -/
theorem smul_quotSMulTop_eq_of_padicCyclotomicProj_eq {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] {n : ℕ} {f g : PowerSeries ℤ_[p]}
    (hfg : padicCyclotomicProj p n f = padicCyclotomicProj p n g)
    (q : QuotSMulTop (cyclotomicAugSeries (R := ℤ_[p]) p n) M) :
    f • q = g • q := by
  refine smul_quotSMulTop_eq_of_sub_mem_span (R := ℤ_[p]) ?_ q
  rw [← ker_padicCyclotomicProj, RingHom.sub_mem_ker_iff]
  exact hfg

/-- **Finite-layer Kolyvagin coinvariant annihilator (Mazur--Rubin §5.3, Kato §13).** -/
structure KolyvaginLayerAnnihilator (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] where
  /-- Underlying norm-compatible cyclotomic zeta tower. -/
  zeta : KatoZetaSeries p
  /-- Tower-uniform exponent $c \in \mathbb{N}$ of the Kolyvagin defect $p^c$. -/
  defectExp : ℕ
  /-- Nonvanishing of the Iwasawa zeta series $z_\infty \in \mathbb{Z}_p⟦T⟧$. -/
  nonvanishing : zeta.Nonvanishing
  /-- Finite-layer Kolyvagin annihilation of $M / \omega_{p, n} M$. -/
  layer_coinvariant_annihilated :
    ∀ (n : ℕ) (r : ℤ_[p][X]),
      Ideal.Quotient.mk (Ideal.span {cyclotomicAugPoly (R := ℤ_[p]) p n}) r = zeta.layer n →
        ∀ q : QuotSMulTop (cyclotomicAugSeries (R := ℤ_[p]) p n) M,
          ((p : PowerSeries ℤ_[p]) ^ defectExp * (r : PowerSeries ℤ_[p])) • q = 0

/-- Candidate global annihilator series $p^c z_\infty \in \mathbb{Z}_p⟦T⟧$. -/
def KolyvaginLayerAnnihilator.annihilatorSeries {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] (K : KolyvaginLayerAnnihilator p M) :
    PowerSeries ℤ_[p] :=
  (p : PowerSeries ℤ_[p]) ^ K.defectExp * K.zeta.limitSeries

/-- Nonvanishing of $p^c z_\infty$ in the integral domain $\mathbb{Z}_p⟦T⟧$. -/
theorem KolyvaginLayerAnnihilator.annihilatorSeries_ne_zero {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] (K : KolyvaginLayerAnnihilator p M) :
    K.annihilatorSeries ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero K.defectExp ?_) K.nonvanishing
  intro hp0
  have hc := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) hp0
  rw [map_natCast, map_zero] at hc
  exact (PadicInt.irreducible_p (p := p)).ne_zero hc

/-- Lifting finite-layer polynomial Kolyvagin annihilation yields
$(p^c z_\infty) \cdot x \in \omega_{p, n} M$ for all $n \ge 0$ and $x \in M$. -/
theorem KolyvaginLayerAnnihilator.mem_cyclotomicAugSeries_smul {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] (K : KolyvaginLayerAnnihilator p M)
    (n : ℕ) (x : M) :
    K.annihilatorSeries • x ∈
      cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M) := by
  let S : Submodule (PowerSeries ℤ_[p]) M :=
    cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (K.zeta.layer n)
  have hproj : padicCyclotomicProj p n K.annihilatorSeries =
      padicCyclotomicProj p n
        ((p : PowerSeries ℤ_[p]) ^ K.defectExp * (r : PowerSeries ℤ_[p])) := by
    rw [KolyvaginLayerAnnihilator.annihilatorSeries, map_mul, map_mul,
      K.zeta.proj_limitSeries n, padicCyclotomicProj_coe, hr]
  let q : QuotSMulTop (cyclotomicAugSeries (R := ℤ_[p]) p n) M := Submodule.Quotient.mk x
  have hq : Submodule.Quotient.mk (p := S) (K.annihilatorSeries • x) =
      Submodule.Quotient.mk (p := S) 0 := by
    rw [Submodule.Quotient.mk_zero]
    change K.annihilatorSeries • q = 0
    rw [smul_quotSMulTop_eq_of_padicCyclotomicProj_eq hproj q]
    exact K.layer_coinvariant_annihilated n r hr q
  have hsub : K.annihilatorSeries • x - 0 ∈ S := (Submodule.Quotient.eq S).mp hq
  rwa [sub_zero] at hsub

/-- Constructs a `KolyvaginLayerAnnihilator` from $(p^c z_\infty) \cdot x \in \omega_{p, n} M$. -/
def KolyvaginLayerAnnihilator.ofTowerDivisibility {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] (Z : KatoZetaSeries p) (c : ℕ)
    (hZ : Z.Nonvanishing)
    (hdiv : ∀ (n : ℕ) (x : M),
      ((p : PowerSeries ℤ_[p]) ^ c * Z.limitSeries) • x ∈
        cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M)) :
    KolyvaginLayerAnnihilator p M where
  zeta := Z
  defectExp := c
  nonvanishing := hZ
  layer_coinvariant_annihilated n r hr q := by
    let S : Submodule (PowerSeries ℤ_[p]) M :=
      cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    have hproj : padicCyclotomicProj p n
        ((p : PowerSeries ℤ_[p]) ^ c * (r : PowerSeries ℤ_[p])) =
        padicCyclotomicProj p n ((p : PowerSeries ℤ_[p]) ^ c * Z.limitSeries) := by
      rw [map_mul, map_mul, padicCyclotomicProj_coe, hr, Z.proj_limitSeries n]
    rw [smul_quotSMulTop_eq_of_padicCyclotomicProj_eq hproj, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_zero S]
    refine (Submodule.Quotient.eq S).mpr ?_
    rw [sub_zero]
    exact hdiv n x

/-- Surjective $\Lambda$-linear maps push `KolyvaginLayerAnnihilator` structures forward. -/
def KolyvaginLayerAnnihilator.ofSurjective {p : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (K : KolyvaginLayerAnnihilator p M) (f : M →ₗ[PowerSeries ℤ_[p]] N)
    (hf : Function.Surjective f) :
    KolyvaginLayerAnnihilator p N :=
  KolyvaginLayerAnnihilator.ofTowerDivisibility K.zeta K.defectExp K.nonvanishing fun n y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_smul]
    have hmem := (Submodule.mem_smul_pointwise_iff_exists (K.annihilatorSeries • x)
      (cyclotomicAugSeries (R := ℤ_[p]) p n) (⊤ : Submodule (PowerSeries ℤ_[p]) M)).mp
      (K.mem_cyclotomicAugSeries_smul n x)
    rcases hmem with ⟨m, _, hm⟩
    refine (Submodule.mem_smul_pointwise_iff_exists _
      (cyclotomicAugSeries (R := ℤ_[p]) p n) (⊤ : Submodule (PowerSeries ℤ_[p]) N)).mpr
      ⟨f m, trivial, ?_⟩
    rw [← f.map_smul, hm]
    rfl

/-- **Ground producer 1 for `KolyvaginLayerAnnihilator`**: $\mathbb{Z}_p⟦T⟧ / (T - p)$ ($c = 0$). -/
def quotientLinearKolyvaginAnnihilator (p : ℕ) [Fact p.Prime] :
    KolyvaginLayerAnnihilator p
      (PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) :=
  KolyvaginLayerAnnihilator.ofTowerDivisibility (linearKatoZetaSeries p) 0
    (nonvanishing_linearKatoZetaSeries p) fun _ x ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h0 : ((p : PowerSeries ℤ_[p]) ^ 0 * (linearKatoZetaSeries p).limitSeries) •
          (Ideal.Quotient.mk (Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) f) = 0 := by
        rw [pow_zero, one_mul, limitSeries_linearKatoZetaSeries]
        change Ideal.Quotient.mk _ ((PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * f) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right f _ (Ideal.mem_span_singleton_self _)
      rw [h0]
      exact Submodule.zero_mem _

/-- The horizontal ground module $\mathbb{Z}_p⟦T⟧ / (T - p)$ is nontrivial. -/
theorem nontrivial_quotientLinear (p : ℕ) [Fact p.Prime] :
    Nontrivial (PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
  intro hu
  have hmem : PowerSeries.X - PowerSeries.C (p : ℤ_[p]) ∈ maximalIdeal (PowerSeries ℤ_[p]) := by
    rw [← augFiltrationIdeal_maximalIdeal, mem_augFiltrationIdeal_iff, map_sub,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]
    exact neg_mem ((mem_maximalIdeal (p : ℤ_[p])).mpr (PadicInt.p_nonunit (p := p)))
  exact (maximalIdeal.isMaximal (PowerSeries ℤ_[p])).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem hu)

/-- **Ground producer 2 for `KolyvaginLayerAnnihilator`**: $\mathbb{Z}_p⟦T⟧ / (p^{c + 1})$. -/
def defectQuotientUnitKolyvaginAnnihilator (p : ℕ) [Fact p.Prime] (c : ℕ) :
    KolyvaginLayerAnnihilator p
      (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p]) ^ (c + 1)}) :=
  KolyvaginLayerAnnihilator.ofTowerDivisibility (unitKatoZetaSeries p) (c + 1)
    (nonvanishing_unitKatoZetaSeries p) fun _ x ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h0 : ((p : PowerSeries ℤ_[p]) ^ (c + 1) * (unitKatoZetaSeries p).limitSeries) •
          (Ideal.Quotient.mk (Ideal.span {(p : PowerSeries ℤ_[p]) ^ (c + 1)}) f) = 0 := by
        rw [limitSeries_unitKatoZetaSeries, mul_one]
        change Ideal.Quotient.mk _ ((p : PowerSeries ℤ_[p]) ^ (c + 1) * f) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right f _ (Ideal.mem_span_singleton_self _)
      rw [h0]
      exact Submodule.zero_mem _

/-- The vertical defect ground module $\mathbb{Z}_p⟦T⟧ / (p^{c + 1})$ is nontrivial. -/
theorem nontrivial_defectQuotient (p : ℕ) [Fact p.Prime] (c : ℕ) :
    Nontrivial (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p]) ^ (c + 1)}) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
  intro hu
  have hc0 : PowerSeries.constantCoeff ((p : PowerSeries ℤ_[p]) ^ (c + 1)) =
      (p : ℤ_[p]) ^ (c + 1) := by simp
  have hu0 : IsUnit ((p : ℤ_[p]) ^ (c + 1)) := hc0 ▸ hu.map PowerSeries.constantCoeff
  rw [pow_succ'] at hu0
  exact PadicInt.p_nonunit (p := p) (isUnit_of_mul_isUnit_left hu0)

/-- **Cyclotomic separation predicate**: $\bigcap_{n \ge 0} \omega_{p, n}(T) M = \{0\}$. -/
def IsCyclotomicSeparated (R : Type*) [CommRing R] (p : ℕ) (M : Type*) [AddCommGroup M]
    [Module (PowerSeries R) M] : Prop :=
  ∀ x : M,
    (∀ n : ℕ, x ∈ cyclotomicAugSeries (R := R) p n • (⊤ : Submodule (PowerSeries R) M)) → x = 0

/-- Every $(I, T)$-adically Hausdorff `PowerSeries R`-module with $(p : R) \in I$ is separated. -/
theorem isCyclotomicSeparated_of_isHausdorff {R : Type*} [CommRing R] {p : ℕ} {I : Ideal R}
    (hpI : (p : R) ∈ I) (M : Type*) [AddCommGroup M] [Module (PowerSeries R) M]
    [IsHausdorff (augFiltrationIdeal I) M] :
    IsCyclotomicSeparated R p M := by
  intro x hx
  refine IsHausdorff.haus' (I := augFiltrationIdeal I) x fun n ↦ ?_
  rw [SModEq.zero]
  have hle : cyclotomicAugSeries (R := R) p n • (⊤ : Submodule (PowerSeries R) M) ≤
      augFiltrationIdeal I ^ n • ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mono_left
      ((span_cyclotomicAugSeries_le_augFiltrationIdeal_pow hpI n).trans
        (Ideal.pow_le_pow_right (Nat.le_succ n)))
  exact hle (hx n)

/-- **Krull separation**: every finitely generated $\mathbb{Z}_p⟦T⟧$-module is separated. -/
theorem isCyclotomicSeparated_of_module_finite (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] [Module.Finite (PowerSeries ℤ_[p]) M] :
    IsCyclotomicSeparated ℤ_[p] p M := by
  have hpI : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
    (mem_maximalIdeal (p : ℤ_[p])).mpr (PadicInt.p_nonunit (p := p))
  have hH : IsHausdorff (augFiltrationIdeal (maximalIdeal ℤ_[p])) M := by
    rw [augFiltrationIdeal_maximalIdeal]
    infer_instance
  exact @isCyclotomicSeparated_of_isHausdorff ℤ_[p] _ p (maximalIdeal ℤ_[p]) hpI M _ _ hH

/-- Ground producer 1 for `IsCyclotomicSeparated`: $\mathbb{Z}_p⟦T⟧$. -/
theorem isCyclotomicSeparated_powerSeries (p : ℕ) [Fact p.Prime] :
    IsCyclotomicSeparated ℤ_[p] p (PowerSeries ℤ_[p]) :=
  isCyclotomicSeparated_of_module_finite p (PowerSeries ℤ_[p])

/-- Ground producer 2 for `IsCyclotomicSeparated`: every cyclic quotient $\mathbb{Z}_p⟦T⟧ / J$. -/
theorem isCyclotomicSeparated_quotient (p : ℕ) [Fact p.Prime] (J : Ideal (PowerSeries ℤ_[p])) :
    IsCyclotomicSeparated ℤ_[p] p (PowerSeries ℤ_[p] ⧸ J) :=
  isCyclotomicSeparated_of_module_finite p (PowerSeries ℤ_[p] ⧸ J)

/-- Ground producer 3 for `IsCyclotomicSeparated`: `Fin r → PowerSeries ℤ_[p]`. -/
theorem isCyclotomicSeparated_pi_fin (p : ℕ) [Fact p.Prime] (r : ℕ) :
    IsCyclotomicSeparated ℤ_[p] p (Fin r → PowerSeries ℤ_[p]) :=
  isCyclotomicSeparated_of_module_finite p (Fin r → PowerSeries ℤ_[p])

/-- Every submodule of a cyclotomically separated $\mathbb{Z}_p⟦T⟧$-module is separated. -/
theorem isCyclotomicSeparated_submodule (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℤ_[p]) M] (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (N : Submodule (PowerSeries ℤ_[p]) M) :
    IsCyclotomicSeparated ℤ_[p] p N := by
  intro x hx
  refine Subtype.ext (hsep (x : M) fun n ↦ ?_)
  rcases (Submodule.mem_smul_pointwise_iff_exists x
    (cyclotomicAugSeries (R := ℤ_[p]) p n) (⊤ : Submodule (PowerSeries ℤ_[p]) N)).mp (hx n)
    with ⟨y, _, hy⟩
  exact (Submodule.mem_smul_pointwise_iff_exists (x : M)
    (cyclotomicAugSeries (R := ℤ_[p]) p n) (⊤ : Submodule (PowerSeries ℤ_[p]) M)).mpr
    ⟨(y : M), trivial, congrArg Subtype.val hy⟩

end KolyvaginLayers

/-! ### 6. Passage to the $\Lambda$-Limit: Mazur--Rubin Thm 5.3.10 & Kato Thm 12.4 -/

section LambdaLimit

/-- Core limit vanishing principle: if $a \cdot x \in \omega_{p, n} M$ for all $n \ge 0$ on a
cyclotomically separated module $M$, then $a \cdot x = 0$. -/
theorem smul_eq_zero_of_forall_cyclotomicAugSeries_smul {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module (PowerSeries R) M] {p : ℕ} (hsep : IsCyclotomicSeparated R p M)
    {a : PowerSeries R} {x : M}
    (hax : ∀ n : ℕ, a • x ∈ cyclotomicAugSeries (R := R) p n • (⊤ : Submodule (PowerSeries R) M)) :
    a • x = 0 :=
  hsep (a • x) hax

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]

/-- Under `IsCyclotomicSeparated`, $p^c z_\infty$ annihilates every element of $M$. -/
theorem smul_eq_zero_of_kolyvaginLayerAnnihilator (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M) (x : M) :
    K.annihilatorSeries • x = 0 :=
  smul_eq_zero_of_forall_cyclotomicAugSeries_smul hsep fun n ↦ K.mem_cyclotomicAugSeries_smul n x

/-- Under `IsCyclotomicSeparated`, $p^c z_\infty \in \mathrm{ann}_\Lambda(M)$. -/
theorem annihilatorSeries_mem_annihilator (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M) :
    K.annihilatorSeries ∈ Module.annihilator (PowerSeries ℤ_[p]) M :=
  Module.mem_annihilator.mpr (smul_eq_zero_of_kolyvaginLayerAnnihilator hsep K)

/-- Principal ideal containment $(p^c z_\infty) \le \mathrm{ann}_\Lambda(M)$. -/
theorem span_annihilatorSeries_le_annihilator (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M) :
    Ideal.span {K.annihilatorSeries} ≤ Module.annihilator (PowerSeries ℤ_[p]) M :=
  (Ideal.span_singleton_le_iff_mem _).mpr (annihilatorSeries_mem_annihilator hsep K)

/-- Nonvanishing of $\mathrm{ann}_\Lambda(M)$ from a `KolyvaginLayerAnnihilator`. -/
theorem annihilator_ne_bot_of_kolyvaginLayerAnnihilator (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M) :
    Module.annihilator (PowerSeries ℤ_[p]) M ≠ ⊥ := by
  intro hbot
  have hmem := annihilatorSeries_mem_annihilator hsep K
  rw [hbot, Ideal.mem_bot] at hmem
  exact K.annihilatorSeries_ne_zero hmem

/-- **Main $\Lambda$-torsion theorem on cyclotomically separated modules (Mazur--Rubin Thm 5.3.10,
Kato Thm 12.4).** -/
theorem isTorsion_of_kolyvaginLayerAnnihilator (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M) :
    Module.IsTorsion (PowerSeries ℤ_[p]) M := by
  intro x
  refine ⟨⟨K.annihilatorSeries, mem_nonZeroDivisors_of_ne_zero K.annihilatorSeries_ne_zero⟩, ?_⟩
  exact smul_eq_zero_of_kolyvaginLayerAnnihilator hsep K x

/-- **Main $\Lambda$-torsion theorem on finitely generated $\mathbb{Z}_p⟦T⟧$-modules.** -/
theorem isTorsion_of_finite_of_kolyvaginLayerAnnihilator [Module.Finite (PowerSeries ℤ_[p]) M]
    (K : KolyvaginLayerAnnihilator p M) :
    K.annihilatorSeries ∈ Module.annihilator (PowerSeries ℤ_[p]) M ∧
      K.annihilatorSeries ≠ 0 ∧
      Module.IsTorsion (PowerSeries ℤ_[p]) M :=
  ⟨annihilatorSeries_mem_annihilator (isCyclotomicSeparated_of_module_finite p M) K,
    K.annihilatorSeries_ne_zero,
    isTorsion_of_kolyvaginLayerAnnihilator (isCyclotomicSeparated_of_module_finite p M) K⟩

/-- Every $\Lambda$-submodule $N \le M$ inherits annihilation by $p^c z_\infty$ and
$\mathbb{Z}_p⟦T⟧$-torsion. -/
theorem isTorsion_submodule_of_kolyvaginLayerAnnihilator (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M) (N : Submodule (PowerSeries ℤ_[p]) M) :
    K.annihilatorSeries ∈ Module.annihilator (PowerSeries ℤ_[p]) N ∧
      Module.IsTorsion (PowerSeries ℤ_[p]) N := by
  have hann : K.annihilatorSeries ∈ Module.annihilator (PowerSeries ℤ_[p]) N := by
    rw [Module.mem_annihilator]
    intro y
    apply Subtype.ext
    exact smul_eq_zero_of_kolyvaginLayerAnnihilator hsep K (y : M)
  refine ⟨hann, fun y ↦ ?_⟩
  refine ⟨⟨K.annihilatorSeries, mem_nonZeroDivisors_of_ne_zero K.annihilatorSeries_ne_zero⟩, ?_⟩
  exact Module.mem_annihilator.mp hann y

/-- Direct power-series formulation of Kato Thm 12.4 / Mazur--Rubin Thm 5.3.10 on finitely
generated $\mathbb{Z}_p⟦T⟧$-modules. -/
theorem isTorsion_of_forall_layer_smul_mem [Module.Finite (PowerSeries ℤ_[p]) M]
    {z : PowerSeries ℤ_[p]} (hz : z ≠ 0) (c : ℕ)
    (hlayer : ∀ (n : ℕ) (x : M),
      ((p : PowerSeries ℤ_[p]) ^ c * z) • x ∈
        cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M)) :
    (p : PowerSeries ℤ_[p]) ^ c * z ∈ Module.annihilator (PowerSeries ℤ_[p]) M ∧
      (p : PowerSeries ℤ_[p]) ^ c * z ≠ 0 ∧
      Module.IsTorsion (PowerSeries ℤ_[p]) M :=
  isTorsion_of_finite_of_kolyvaginLayerAnnihilator
    (KolyvaginLayerAnnihilator.ofTowerDivisibility (KatoZetaSeries.ofPowerSeries p z) c hz hlayer)

/-- **Error-ideal Kolyvagin bound**: $J \cdot (z_\infty) \le \mathrm{ann}_\Lambda(M)$ from uniform
layer divisibility. -/
theorem ideal_mul_span_le_annihilator_of_forall_layer (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    {J : Ideal (PowerSeries ℤ_[p])} {z : PowerSeries ℤ_[p]}
    (hlayer : ∀ ⦃j : PowerSeries ℤ_[p]⦄, j ∈ J → ∀ (n : ℕ) (x : M),
      (j * z) • x ∈
        cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M)) :
    J * Ideal.span {z} ≤ Module.annihilator (PowerSeries ℤ_[p]) M := by
  rw [Ideal.mul_le]
  intro j hj f hf
  rw [Module.mem_annihilator]
  intro x
  rcases Ideal.mem_span_singleton.mp hf with ⟨u, rfl⟩
  have hcomm : j * (z * u) = u * (j * z) := by ring
  rw [hcomm, mul_smul]
  have hjz : (j * z) • x = 0 :=
    smul_eq_zero_of_forall_cyclotomicAugSeries_smul hsep fun n ↦ hlayer hj n x
  rw [hjz, smul_zero]

/-- On a finitely generated $\mathbb{Z}_p⟦T⟧$-module $M$, a nonzero error ideal $J \ne \bot$ and
$z_\infty \ne 0$ force $J \cdot (z_\infty) \ne \bot$ and $\Lambda$-torsion. -/
theorem isTorsion_of_ideal_layer_bound [Module.Finite (PowerSeries ℤ_[p]) M]
    {J : Ideal (PowerSeries ℤ_[p])} (hJ : J ≠ ⊥) {z : PowerSeries ℤ_[p]} (hz : z ≠ 0)
    (hlayer : ∀ ⦃j : PowerSeries ℤ_[p]⦄, j ∈ J → ∀ (n : ℕ) (x : M),
      (j * z) • x ∈
        cyclotomicAugSeries (R := ℤ_[p]) p n • (⊤ : Submodule (PowerSeries ℤ_[p]) M)) :
    J * Ideal.span {z} ≤ Module.annihilator (PowerSeries ℤ_[p]) M ∧
      J * Ideal.span {z} ≠ ⊥ ∧
      Module.IsTorsion (PowerSeries ℤ_[p]) M := by
  have hsep := isCyclotomicSeparated_of_module_finite p M
  have hle := ideal_mul_span_le_annihilator_of_forall_layer hsep hlayer
  obtain ⟨j, hjJ, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hjz_ne : j * z ≠ 0 := mul_ne_zero hj0 hz
  have hjz_mem : j * z ∈ J * Ideal.span {z} :=
    Ideal.mul_mem_mul hjJ (Ideal.mem_span_singleton_self z)
  refine ⟨hle, fun hbot ↦ hjz_ne (Ideal.mem_bot.mp (hbot ▸ hjz_mem)), fun x ↦ ?_⟩
  refine ⟨⟨j * z, mem_nonZeroDivisors_of_ne_zero hjz_ne⟩, ?_⟩
  exact Module.mem_annihilator.mp (hle hjz_mem) x

/-- Every $\Lambda$-linear map from a torsion $\mathbb{Z}_p⟦T⟧$-module into $\mathbb{Z}_p⟦T⟧$
vanishes. -/
theorem eq_zero_of_linearMap_powerSeries_of_isTorsion
    (htors : Module.IsTorsion (PowerSeries ℤ_[p]) M)
    (φ : M →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) : φ = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨s, hax⟩ := @htors x
  have hmul : (s : PowerSeries ℤ_[p]) * φ x = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← Submonoid.smul_def, hax, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (nonZeroDivisors.ne_zero s.2)

/-- **Mazur--Rubin reflexive dual vanishing ($\mathrm{Hom}_\Lambda(M, \Lambda) = 0$).** -/
theorem eq_zero_of_linearMap_powerSeries (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M)
    (φ : M →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) : φ = 0 :=
  eq_zero_of_linearMap_powerSeries_of_isTorsion (isTorsion_of_kolyvaginLayerAnnihilator hsep K) φ

/-- Triviality of $\mathrm{Hom}_\Lambda(M, \Lambda)$ on finitely generated modules admitting a
`KolyvaginLayerAnnihilator`. -/
theorem subsingleton_linearMap_powerSeries [Module.Finite (PowerSeries ℤ_[p]) M]
    (K : KolyvaginLayerAnnihilator p M) :
    Subsingleton (M →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) :=
  subsingleton_of_forall_eq 0
    (eq_zero_of_linearMap_powerSeries (isCyclotomicSeparated_of_module_finite p M) K)

/-- **Vanishing $\Lambda$-corank consequence**: no $\Lambda$-linear map $M \to \mathbb{Z}_p⟦T⟧$ is
surjective. -/
theorem not_surjective_linearMap_powerSeries (hsep : IsCyclotomicSeparated ℤ_[p] p M)
    (K : KolyvaginLayerAnnihilator p M)
    (φ : M →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) :
    ¬ Function.Surjective φ := by
  rw [eq_zero_of_linearMap_powerSeries hsep K φ]
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj 1
  exact one_ne_zero hx.symm

end LambdaLimit

/-! ### 7. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

variable (p : ℕ) [Fact p.Prime]

/-- **Vanishing-zeta sharpness (part 1)**: when $z_\infty = 0$, $X = \mathbb{Z}_p⟦T⟧$ trivially
satisfies $(p^c z_\infty) \cdot x \in \omega_{p, n} X$ at every layer $n \ge 0$. -/
theorem vanishingZeta_layer_smul_mem (c n : ℕ) (x : PowerSeries ℤ_[p]) :
    ((p : PowerSeries ℤ_[p]) ^ c * (0 : PowerSeries ℤ_[p])) • x ∈
      cyclotomicAugSeries (R := ℤ_[p]) p n •
        (⊤ : Submodule (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p])) := by
  rw [mul_zero, zero_smul]
  exact Submodule.zero_mem _

/-- **Vanishing-zeta sharpness (part 2)**: $\mathrm{ann}_\Lambda(\mathbb{Z}_p⟦T⟧) = \bot$. -/
theorem vanishingZeta_annihilator_eq_bot :
    Module.annihilator (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Ideal.mem_bot]
  have h1 := Module.mem_annihilator.mp ha 1
  rwa [smul_eq_mul, mul_one] at h1

/-- **Vanishing-zeta sharpness (part 3)**: despite satisfying all finite-layer divisibility
relations for $z_\infty = 0$, $X = \mathbb{Z}_p⟦T⟧$ is NOT $\mathbb{Z}_p⟦T⟧$-torsion. -/
theorem vanishingZeta_free_not_isTorsion :
    IsCyclotomicSeparated ℤ_[p] p (PowerSeries ℤ_[p]) ∧
      (∀ (n : ℕ) (x : PowerSeries ℤ_[p]),
        ((p : PowerSeries ℤ_[p]) ^ 0 * (0 : PowerSeries ℤ_[p])) • x ∈
          cyclotomicAugSeries (R := ℤ_[p]) p n •
            (⊤ : Submodule (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]))) ∧
      ¬ Module.IsTorsion (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) := by
  refine ⟨isCyclotomicSeparated_powerSeries p, vanishingZeta_layer_smul_mem p 0, ?_⟩
  intro htors
  obtain ⟨⟨s, hs⟩, hs1⟩ := @htors (1 : PowerSeries ℤ_[p])
  have hmul : s * 1 = 0 := hs1
  rw [mul_one] at hmul
  exact nonZeroDivisors.ne_zero hs hmul

/-- **Vanishing-zeta sharpness (part 4)**: $\mathbb{Z}_p⟦T⟧$ admits a surjective $\Lambda$-linear
map onto $\mathbb{Z}_p⟦T⟧$, so $\mathrm{Hom}_\Lambda(X, \Lambda) \ne 0$. -/
theorem vanishingZeta_surjective_id_powerSeries :
    Function.Surjective
        (LinearMap.id : PowerSeries ℤ_[p] →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) ∧
      (LinearMap.id : PowerSeries ℤ_[p] →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) ≠ 0 := by
  refine ⟨Function.surjective_id, fun h0 ↦ one_ne_zero (LinearMap.congr_fun h0 1)⟩

/-- The linear Eisenstein polynomial $X - p \in \mathbb{Z}_p[X]$ is Weierstrass distinguished. -/
theorem isDistinguishedAt_X_sub_C_p :
    (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
  have hE : (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    simpa using TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible
      (PadicInt.irreducible_p (p := p)) Nat.one_pos
  exact ⟨hE.isWeaklyEisensteinAt, Polynomial.monic_X_sub_C (p : ℤ_[p])⟩

/-- Identification of `(T - p)` in `PowerSeries ℤ_[p]` with the coerced polynomial span. -/
theorem span_X_sub_C_p_eq :
    Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])} =
      Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : PowerSeries ℤ_[p])} := by
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]

/-- Explicit $\mathbb{Z}_p$-algebra isomorphism $\mathbb{Z}_p⟦T⟧ / (T - p) \simeq \mathbb{Z}_p$. -/
def evalAtPadicP :
    (PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) ≃ₐ[ℤ_[p]]
      ℤ_[p] :=
  (Ideal.quotientEquivAlgOfEq ℤ_[p] (span_X_sub_C_p_eq p)).trans
    ((isDistinguishedAt_X_sub_C_p p).algEquivQuotient.symm.trans
      (Polynomial.quotientSpanXSubCAlgEquiv (p : ℤ_[p])))

/-- On polynomial residue classes, `evalAtPadicP` evaluates $g \in \mathbb{Z}_p[X]$ at $p$. -/
@[scoped simp]
theorem evalAtPadicP_mk_coe (g : ℤ_[p][X]) :
    evalAtPadicP p
        (Ideal.Quotient.mk (Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])})
          (g : PowerSeries ℤ_[p])) = g.eval (p : ℤ_[p]) := by
  have hf : (isDistinguishedAt_X_sub_C_p p).algEquivQuotient.symm
      (Ideal.Quotient.mk
        (Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : PowerSeries ℤ_[p])})
        (g : PowerSeries ℤ_[p])) =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X - Polynomial.C (p : ℤ_[p])}) g := by
    rw [AlgEquiv.symm_apply_eq, Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    rfl
  rw [evalAtPadicP, AlgEquiv.trans_apply, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    hf, Polynomial.quotientSpanXSubCAlgEquiv_mk]

/-- Under `evalAtPadicP`, the class of $\omega_{p, n}(T)$ maps to $(1 + p)^{p^n} - 1$. -/
theorem evalAtPadicP_mk_cyclotomicAugSeries (n : ℕ) :
    evalAtPadicP p
        (Ideal.Quotient.mk (Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])})
          (cyclotomicAugSeries (R := ℤ_[p]) p n)) = (1 + (p : ℤ_[p])) ^ (p ^ n) - 1 := by
  rw [cyclotomicAugSeries, evalAtPadicP_mk_coe, cyclotomicAugPoly]
  simp

/-- **Unbounded-defect sharpness (exact coinvariant annihilation)**: on $M = \mathbb{Z}_p⟦T⟧ /
(T - p)$ with $z_\infty = 1$, there exists $c : \mathbb{N} \to \mathbb{N}$ such that
$(p^{c(n)} z_\infty) \cdot x \in \omega_{p, n} M$ at EVERY layer $n \ge 0$, yet for EVERY uniform
$c \in \mathbb{N}$, $p^c z_\infty \notin \mathrm{ann}_\Lambda(M)$. -/
theorem unboundedDefect_quotient_not_uniform_annihilator :
    (unitKatoZetaSeries p).Nonvanishing ∧
      (∃ c : ℕ → ℕ, ∀ (n : ℕ)
        (x : PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}),
        ((p : PowerSeries ℤ_[p]) ^ c n * (unitKatoZetaSeries p).limitSeries) • x ∈
          cyclotomicAugSeries (R := ℤ_[p]) p n •
            (⊤ : Submodule (PowerSeries ℤ_[p])
              (PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}))) ∧
      (∀ c : ℕ,
        (p : PowerSeries ℤ_[p]) ^ c * (unitKatoZetaSeries p).limitSeries ∉
          Module.annihilator (PowerSeries ℤ_[p])
            (PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])})) := by
  let J : Ideal (PowerSeries ℤ_[p]) := Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hω_ne : ∀ n : ℕ, ((1 + (p : ℤ_[p])) ^ (p ^ n) - 1 : ℤ_[p]) ≠ 0 := by
    intro n
    have h1lt : 1 < 1 + p := by omega
    have hgt : 1 < (1 + p) ^ (p ^ n) := one_lt_pow₀ h1lt (pow_ne_zero n hp_prime.ne_zero)
    have hnat : (((1 + p) ^ (p ^ n) - 1 : ℕ) : ℤ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hgt)
    simpa [Nat.cast_sub (le_of_lt hgt)] using hnat
  choose c u hcu using fun n ↦
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hω_ne n) (PadicInt.irreducible_p (p := p))
  let ψ : PowerSeries ℤ_[p] →+* ℤ_[p] :=
    (evalAtPadicP p).toAlgHom.toRingHom.comp (Ideal.Quotient.mk J)
  have hψ : ∀ k : ℕ, evalAtPadicP p (Ideal.Quotient.mk J ((p : PowerSeries ℤ_[p]) ^ k)) =
      (p : ℤ_[p]) ^ k := fun k ↦
    (map_pow ψ (p : PowerSeries ℤ_[p]) k).trans (congrArg (· ^ k) (map_natCast ψ p))
  refine ⟨nonvanishing_unitKatoZetaSeries p, ⟨c, fun n x ↦ ?_⟩, fun c₀ hc₀ ↦ ?_⟩
  · rw [limitSeries_unitKatoZetaSeries, mul_one]
    let gInv : PowerSeries ℤ_[p] :=
      ((Polynomial.C (↑(u n)⁻¹ : ℤ_[p]) : ℤ_[p][X]) : PowerSeries ℤ_[p])
    have h1_mem : Ideal.Quotient.mk J ((p : PowerSeries ℤ_[p]) ^ c n) =
        Ideal.Quotient.mk J (cyclotomicAugSeries (R := ℤ_[p]) p n * gInv) := by
      apply (evalAtPadicP p).injective
      have hright : evalAtPadicP p
          (Ideal.Quotient.mk J (cyclotomicAugSeries (R := ℤ_[p]) p n * gInv)) =
          ((1 + (p : ℤ_[p])) ^ (p ^ n) - 1) * (↑(u n)⁻¹ : ℤ_[p]) := by
        rw [map_mul, map_mul, evalAtPadicP_mk_cyclotomicAugSeries, evalAtPadicP_mk_coe,
          Polynomial.eval_C]
      rw [hψ (c n), hright, hcu n, mul_right_comm, Units.mul_inv, one_mul]
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsmul : (p : PowerSeries ℤ_[p]) ^ c n • Ideal.Quotient.mk J f =
        cyclotomicAugSeries (R := ℤ_[p]) p n • Ideal.Quotient.mk J (gInv * f) := by
      change Ideal.Quotient.mk J ((p : PowerSeries ℤ_[p]) ^ c n * f) =
        Ideal.Quotient.mk J (cyclotomicAugSeries (R := ℤ_[p]) p n * (gInv * f))
      rw [map_mul, h1_mem, ← map_mul, mul_assoc]
    rw [hsmul]
    exact Submodule.smul_mem_pointwise_smul
      (Ideal.Quotient.mk J (gInv * f)) (cyclotomicAugSeries (R := ℤ_[p]) p n) ⊤ trivial
  · rw [limitSeries_unitKatoZetaSeries, mul_one, Module.mem_annihilator] at hc₀
    have h1 := hc₀ (Ideal.Quotient.mk J 1)
    have hact : ((p : PowerSeries ℤ_[p]) ^ c₀ • Ideal.Quotient.mk J 1) =
        Ideal.Quotient.mk J ((p : PowerSeries ℤ_[p]) ^ c₀) := by
      change Ideal.Quotient.mk J ((p : PowerSeries ℤ_[p]) ^ c₀ * 1) = _
      rw [mul_one]
    rw [hact] at h1
    have hev : (p : ℤ_[p]) ^ c₀ = 0 := by rw [← hψ c₀, h1, map_zero]
    exact pow_ne_zero c₀ (PadicInt.irreducible_p (p := p)).ne_zero hev

/-- **Unbounded-defect sharpness (filtration decay on a non-torsion module)**: on $X =
\mathbb{Z}_p⟦T⟧$ with $z_\infty = 1$ and $c_n = n + 1$, $(p^{n + 1} z_\infty) \cdot x \in
\mathfrak{m}_\Lambda^{n + 1} X$ for all $n \ge 0$, yet $X$ is NOT $\mathbb{Z}_p⟦T⟧$-torsion. -/
theorem unboundedDefect_free_not_isTorsion :
    (unitKatoZetaSeries p).Nonvanishing ∧
      (∀ (n : ℕ) (x : PowerSeries ℤ_[p]),
        ((p : PowerSeries ℤ_[p]) ^ (n + 1) * (unitKatoZetaSeries p).limitSeries) • x ∈
          maximalIdeal (PowerSeries ℤ_[p]) ^ (n + 1) •
            (⊤ : Submodule (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]))) ∧
      ¬ Module.IsTorsion (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) := by
  refine ⟨nonvanishing_unitKatoZetaSeries p, fun n x ↦ ?_, (vanishingZeta_free_not_isTorsion p).2.2⟩
  rw [limitSeries_unitKatoZetaSeries, mul_one]
  have hp_mem : (p : PowerSeries ℤ_[p]) ∈ maximalIdeal (PowerSeries ℤ_[p]) := by
    rw [← augFiltrationIdeal_maximalIdeal, mem_augFiltrationIdeal_iff, map_natCast]
    exact (mem_maximalIdeal (p : ℤ_[p])).mpr (PadicInt.p_nonunit (p := p))
  have hpow_mem : (p : PowerSeries ℤ_[p]) ^ (n + 1) ∈
      maximalIdeal (PowerSeries ℤ_[p]) ^ (n + 1) :=
    Ideal.pow_mem_pow hp_mem (n + 1)
  exact Submodule.smul_mem_smul hpow_mem trivial

end SharpnessCounterexamples

/-- **Combined Chebotarev–Kolyvagin finite-layer annihilation and $\Lambda$-torsion**
(Mazur–Rubin Ch. 3 & Thm. 5.3.10 and Kato Thm. 12.4): given an odd prime `p`, a Kolyvagin
involution endomorphism `E` with transverse global reciprocity class at an admissible Kolyvagin
prime `ℓ`, and a finite-layer Kolyvagin annihilator `K` on a finitely generated
$\mathbb{Z}_p⟦T⟧$-module `M`, local Selmer evaluation at `ℓ` is annihilated by `p ^ j` while `M`
is $\mathbb{Z}_p⟦T⟧$-torsion with trivial $\Lambda$-linear dual. -/
theorem selmerBase_annihilated_and_isTorsion_of_kolyvaginTower
    {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ}
    {Hglob : Type*} [AddCommGroup Hglob] [Module (ZMod (p ^ k)) Hglob]
    {T : Type*} [AddCommGroup T] [Module (ZMod (p ^ k)) T]
    (E : ChebotarevKolyvagin.KolyvaginInvolutionEndomorphism (ZMod (p ^ k)) T)
    (𝒢 : ChebotarevKolyvagin.GlobalKolyvaginReciprocityLaw (ZMod (p ^ k)) Hglob
      (fun _ => ChebotarevKolyvagin.LocalKolyvaginCohomology E))
    {ℓ j : ℕ} (hℓ : ℓ ∈ 𝒢.places)
    (hsplit : 𝒢.localSplit ℓ = ChebotarevKolyvagin.kolyvaginLocalTateSplitting E hodd)
    {κ : Hglob} (hκ : κ ∈ ChebotarevKolyvagin.selmerTransverse 𝒢 {ℓ})
    (hκloc : 𝒢.loc ℓ κ = (0, E.kerFrobSubOneEquiv hodd ((p ^ j : ℕ) : ZMod (p ^ k))))
    {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [Module.Finite (PowerSeries ℤ_[p]) M] (K : KolyvaginLayerAnnihilator p M) :
    (∀ η ∈ ChebotarevKolyvagin.selmerBase 𝒢, ((p ^ j : ℕ) : ZMod (p ^ k)) • 𝒢.loc ℓ η = 0) ∧
      Module.IsTorsion (PowerSeries ℤ_[p]) M ∧
      Subsingleton (M →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) := by
  have htor := (isTorsion_of_finite_of_kolyvaginLayerAnnihilator K).2.2
  refine ⟨fun η hη ↦ ?_, htor, subsingleton_linearMap_powerSeries K⟩
  exact ChebotarevKolyvagin.selmerBase_annihilated_at_kolyvagin_prime_of_transverse_pow
    hodd E 𝒢 hℓ hsplit hκ hκloc hη

/-- Closed `0`-binder ground producer 1 for `KatoZetaSeries`. -/
noncomputable def closedThreeAdicUnitKatoZeta : KatoZetaSeries 3 :=
  unitKatoZetaSeries 3

/-- Closed `0`-binder ground producer 2 for `KatoZetaSeries`. -/
noncomputable def closedTwoAdicLinearKatoZeta : KatoZetaSeries 2 :=
  linearKatoZetaSeries 2

/-- Closed `0`-binder rank-`2` ground producer 1 for `KolyvaginLayerAnnihilator`. -/
noncomputable def closedThreeAdicQuotientAnnihilator : KolyvaginLayerAnnihilator 3
    (Fin 2 → (PowerSeries ℤ_[3] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (3 : ℤ_[3])})) :=
  KolyvaginLayerAnnihilator.ofTowerDivisibility (linearKatoZetaSeries 3) 0
    (nonvanishing_linearKatoZetaSeries 3) fun _ v ↦ by
      have hv : (((3 : ℕ) : PowerSeries ℤ_[3]) ^ 0 * (linearKatoZetaSeries 3).limitSeries) • v =
          0 := funext fun i ↦ smul_eq_zero_of_kolyvaginLayerAnnihilator
          (isCyclotomicSeparated_quotient 3 _) (quotientLinearKolyvaginAnnihilator 3) (v i)
      exact hv ▸ Submodule.zero_mem _

/-- Closed `0`-binder rank-`2` ground producer 2 for `KolyvaginLayerAnnihilator`. -/
noncomputable def closedTwoAdicDefectAnnihilator : KolyvaginLayerAnnihilator 2
    (Fin 2 → (PowerSeries ℤ_[2] ⧸ Ideal.span {(2 : PowerSeries ℤ_[2]) ^ (1 + 1)})) :=
  KolyvaginLayerAnnihilator.ofTowerDivisibility (unitKatoZetaSeries 2) (1 + 1)
    (nonvanishing_unitKatoZetaSeries 2) fun _ v ↦ by
      have hv : (((2 : ℕ) : PowerSeries ℤ_[2]) ^ (1 + 1) * (unitKatoZetaSeries 2).limitSeries) •
          v = 0 := funext fun i ↦ smul_eq_zero_of_kolyvaginLayerAnnihilator
          (isCyclotomicSeparated_quotient 2 _) (defectQuotientUnitKolyvaginAnnihilator 2 1) (v i)
      exact hv ▸ Submodule.zero_mem _

end NumberTheory.IwasawaTheory.LambdaTorsion
