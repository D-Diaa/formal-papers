module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.QuadraticAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperspecial Unramified Lattice Splitting for Unitary Dual Pairs
At an odd residue prime $p \ge 3$ unramified in a quadratic algebra $E = \mathbb{Q}(\sqrt{d})$,
this module constructs the hyperspecial maximal compact unitary subgroup $K_V = U(L_V)$ of a
$p$-unimodular $\sigma$-Hermitian lattice $L_V$, the lattice indicator Schwartz function
$\varphi_0 = \mathbf{1}_{L_X}$ on $\mathrm{Mat}_{m \times n}(E)$, Kudla's unramified metaplectic
splitting factor $\beta^{\mathrm{unr}}_{W_v, \chi_v}(g, j_L)$, and the normalized spherical
Siegel--Weil section $f_{\varphi_0}(g, s)$.
Following C. Moeglin, M.-F. Vigneras, and J.-L. Waldspurger (1987, *Lecture Notes in Math.* 1291,
Ch. II), S. S. Kudla (1994, *Israel J. Math.* 87, Proposition 5.3), and M. Harris, S. S. Kudla,
and W. J. Sweet (1996, *J. Reine Angew. Math.* 483, Section 1), we prove that every hyperspecial
element $k \in K_V$ has unit norm determinant $N_{E/\mathbb{Q}}(\det k) = 1$, trivial splitting
value $\beta^{\mathrm{unr}}(k, 0) = 1$, trivial lattice cocycle, strict scalar-$+1$ invariance of
$\varphi_0$ under $K_V \times K_W$, and spherical evaluation $f_{\varphi_0}(k, s) = 1$.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.HyperspecialSplit
open scoped Matrix
noncomputable section
/-- Primality typeclass instance for the inert odd prime $p = 7$. -/
scoped instance instHyperspecialPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Exact $p$-adic valuation, $p$-integrality, and $p$-units over $\mathbb{Q}$ -/
/-- Exact $p$-adic order $v_p(q) \in \mathbb{Z}$ of $q \in \mathbb{Q}$ at a prime $p$. -/
def ordPrimeRat (p : ℕ) [hp : Fact p.Prime] (q : ℚ) : ℤ :=
  (q.num.natAbs.factorization (⟨p, hp.out⟩ : {l : ℕ // l.Prime}).1 : ℤ) -
    (q.den.factorization (⟨p, hp.out⟩ : {l : ℕ // l.Prime}).1 : ℤ)
/-- At $q = 0$, the reduced rational representation $0 / 1$ evaluates to $0$. -/
@[scoped simp] theorem ordPrimeRat_zero (p : ℕ) [Fact p.Prime] : ordPrimeRat p 0 = 0 := by
  simp [ordPrimeRat]
/-- At $q = 1$, the $p$-adic valuation vanishes. -/
@[scoped simp] theorem ordPrimeRat_one (p : ℕ) [Fact p.Prime] : ordPrimeRat p 1 = 0 := by
  simp [ordPrimeRat]
/-- Negation preserves the $p$-adic valuation on $\mathbb{Q}$. -/
@[scoped simp] theorem ordPrimeRat_neg (p : ℕ) [Fact p.Prime] (q : ℚ) : ordPrimeRat p (-q) =
    ordPrimeRat p q := by simp [ordPrimeRat]
/-- On $z \in \mathbb{Z}$, `ordPrimeRat` equals the $p$-factorization multiplicity of $|z|$. -/
theorem ordPrimeRat_intCast (p : ℕ) [Fact p.Prime] {z : ℤ} : ordPrimeRat p (z : ℚ) =
    (z.natAbs.factorization p : ℤ) := by simp [ordPrimeRat]
/-- The prime uniformizer $(p : \mathbb{Q})$ has exact $p$-adic valuation $1$. -/
theorem ordPrimeRat_prime_cast (p : ℕ) [hp : Fact p.Prime] : ordPrimeRat p (p : ℚ) = 1 := by
  have hcast : ((p : ℤ) : ℚ) = (p : ℚ) := Int.cast_natCast p
  rw [← hcast, ordPrimeRat_intCast]
  simp [hp.out.factorization_self]
/-- Multiplicativity $v_p(q_1 q_2) = v_p(q_1) + v_p(q_2)$ for nonzero $q_1, q_2 \in \mathbb{Q}$. -/
theorem ordPrimeRat_mul (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ordPrimeRat p (q₁ * q₂) = ordPrimeRat p q₁ + ordPrimeRat p q₂ := by
  have hq12 : q₁ * q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
  have hn1 : q₁.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq₁)
  have hn2 : q₂.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq₂)
  have hn12 : (q₁ * q₂).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq12)
  have hrat : ((q₁ * q₂).num : ℚ) * (q₁.den : ℚ) * (q₂.den : ℚ) =
      (q₁.num : ℚ) * (q₂.num : ℚ) * ((q₁ * q₂).den : ℚ) := by
    rw [← Rat.mul_den_eq_num (q₁ * q₂), ← Rat.mul_den_eq_num q₁, ← Rat.mul_den_eq_num q₂]
    ring
  have hint : (q₁ * q₂).num * (q₁.den : ℤ) * (q₂.den : ℤ) =
      q₁.num * q₂.num * ((q₁ * q₂).den : ℤ) := by exact_mod_cast hrat
  have hnat : (q₁ * q₂).num.natAbs * q₁.den * q₂.den =
      q₁.num.natAbs * q₂.num.natAbs * (q₁ * q₂).den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hint
  have hfac := congrArg (fun k : ℕ => (k.factorization p : ℤ)) hnat
  rw [Nat.factorization_mul (mul_ne_zero hn12 q₁.den_nz) q₂.den_nz,
    Nat.factorization_mul hn12 q₁.den_nz,
    Nat.factorization_mul (mul_ne_zero hn1 hn2) (q₁ * q₂).den_nz,
    Nat.factorization_mul hn1 hn2] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add] at hfac
  dsimp only [ordPrimeRat]
  linarith
/-- Inversion negates the $p$-adic valuation for every nonzero $q \in \mathbb{Q}$. -/
theorem ordPrimeRat_inv (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) : ordPrimeRat p q⁻¹ =
    -ordPrimeRat p q := by
  have hmul := ordPrimeRat_mul p hq (inv_ne_zero hq)
  rw [mul_inv_cancel₀ hq, ordPrimeRat_one] at hmul
  linarith
/-- Natural-number power law $v_p(q^k) = k \, v_p(q)$ for nonzero $q \in \mathbb{Q}$. -/
theorem ordPrimeRat_pow (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (k : ℕ) : ordPrimeRat p (q ^ k)
    = (k : ℤ) * ordPrimeRat p q := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ordPrimeRat_mul p (pow_ne_zero k hq) hq, ih]
      push_cast
      ring
/-- Integer power law $v_p(q^r) = r \, v_p(q)$ for nonzero $q \in \mathbb{Q}$. -/
theorem ordPrimeRat_zpow (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (r : ℤ) : ordPrimeRat p (q ^
    r) = r * ordPrimeRat p q := by
  cases r with
  | ofNat k => simpa using ordPrimeRat_pow p hq k
  | negSucc k =>
      rw [zpow_negSucc, ordPrimeRat_inv p (pow_ne_zero (k + 1) hq), ordPrimeRat_pow p hq (k + 1),
        Int.negSucc_eq]
      push_cast
      ring
/-- $p$-integrality $q \in \mathbb{Z}_{(p)}$: either $q = 0$ or $v_p(q) \ge 0$. -/
def IsPadicIntegral (p : ℕ) [Fact p.Prime] (q : ℚ) : Prop := q = 0 ∨ 0 ≤ ordPrimeRat p q
/-- $q \in \mathbb{Q}$ is $p$-integral if and only if $p$ does not divide `q.den`. -/
theorem isPadicIntegral_iff_not_dvd_den (p : ℕ) [hp : Fact p.Prime] (q : ℚ) : IsPadicIntegral p q ↔
    ¬ p ∣ q.den := by
  by_cases hq : q = 0
  · subst hq
    simp [IsPadicIntegral, hp.out.not_dvd_one]
  · constructor
    · rintro (rfl | hnonneg)
      · exact absurd rfl hq
      · intro hdvd
        have hnotnum : ¬ p ∣ q.num.natAbs := fun hnum => by
          have h1 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnum hdvd
          rw [q.reduced.gcd_eq_one] at h1
          exact hp.out.not_dvd_one h1
        have hfnum := Nat.factorization_eq_zero_of_not_dvd hnotnum
        have hfden := (hp.out.dvd_iff_one_le_factorization q.den_nz).mp hdvd
        dsimp only [ordPrimeRat] at hnonneg
        rw [hfnum] at hnonneg
        omega
    · intro hnotdvd
      right
      dsimp only [ordPrimeRat]
      rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd]
      omega
/-- Zero is $p$-integral at every prime $p$. -/
@[scoped simp] theorem isPadicIntegral_zero (p : ℕ) [Fact p.Prime] : IsPadicIntegral p 0 := Or.inl
    rfl
/-- One is $p$-integral at every prime $p$. -/
@[scoped simp] theorem isPadicIntegral_one (p : ℕ) [hp : Fact p.Prime] : IsPadicIntegral p 1 := by
  rw [isPadicIntegral_iff_not_dvd_den]
  exact hp.out.not_dvd_one
/-- Every integer cast $(z : \mathbb{Q})$ is $p$-integral. -/
theorem isPadicIntegral_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) : IsPadicIntegral p (z : ℚ) := by
  right
  rw [ordPrimeRat_intCast]
  omega
/-- Closure of $\mathbb{Z}_{(p)}$ under negation. -/
theorem isPadicIntegral_neg (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : IsPadicIntegral p q) :
    IsPadicIntegral p (-q) := by
  rw [isPadicIntegral_iff_not_dvd_den] at hq ⊢
  rwa [Rat.neg_den]
/-- Closure of $\mathbb{Z}_{(p)}$ under addition. -/
theorem isPadicIntegral_add (p : ℕ) [hp : Fact p.Prime] {q₁ q₂ : ℚ} (hq₁ : IsPadicIntegral p q₁)
    (hq₂ : IsPadicIntegral p q₂) : IsPadicIntegral p (q₁ + q₂) := by
  rw [isPadicIntegral_iff_not_dvd_den] at hq₁ hq₂ ⊢
  intro hdvd
  rcases hp.out.dvd_mul.mp (dvd_trans hdvd (Rat.add_den_dvd q₁ q₂)) with h1 | h2
  · exact hq₁ h1
  · exact hq₂ h2
private theorem isPadicIntegral_sub (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ} (hq₁ : IsPadicIntegral p q₁)
    (hq₂ : IsPadicIntegral p q₂) : IsPadicIntegral p (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact isPadicIntegral_add p hq₁ (isPadicIntegral_neg p hq₂)
/-- Closure of $\mathbb{Z}_{(p)}$ under multiplication. -/
theorem isPadicIntegral_mul (p : ℕ) [hp : Fact p.Prime] {q₁ q₂ : ℚ} (hq₁ : IsPadicIntegral p q₁)
    (hq₂ : IsPadicIntegral p q₂) : IsPadicIntegral p (q₁ * q₂) := by
  rw [isPadicIntegral_iff_not_dvd_den] at hq₁ hq₂ ⊢
  intro hdvd
  rcases hp.out.dvd_mul.mp (dvd_trans hdvd (Rat.mul_den_dvd q₁ q₂)) with h1 | h2
  · exact hq₁ h1
  · exact hq₂ h2
/-- $p$-adic unit predicate $q \in \mathbb{Z}_{(p)}^\times$: $q \ne 0$ and $v_p(q) = 0$. -/
def IsPadicUnitRat (p : ℕ) [Fact p.Prime] (q : ℚ) : Prop := q ≠ 0 ∧ ordPrimeRat p q = 0
/-- One is a $p$-adic unit at every prime $p$. -/
@[scoped simp] theorem isPadicUnitRat_one (p : ℕ) [Fact p.Prime] : IsPadicUnitRat p 1 :=
  ⟨one_ne_zero, ordPrimeRat_one p⟩
private theorem isPadicUnitRat_neg (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : IsPadicUnitRat p q) :
    IsPadicUnitRat p (-q) := ⟨neg_ne_zero.mpr hq.1, by rw [ordPrimeRat_neg, hq.2]⟩
/-- Closure of $\mathbb{Z}_{(p)}^\times$ under multiplication. -/
theorem isPadicUnitRat_mul (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ} (hq₁ : IsPadicUnitRat p q₁) (hq₂ :
    IsPadicUnitRat p q₂) : IsPadicUnitRat p (q₁ * q₂) := by
  refine ⟨mul_ne_zero hq₁.1 hq₂.1, ?_⟩
  rw [ordPrimeRat_mul p hq₁.1 hq₂.1, hq₁.2, hq₂.2, add_zero]
private theorem isPadicUnitRat_inv (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : IsPadicUnitRat p q) :
    IsPadicUnitRat p q⁻¹ := ⟨inv_ne_zero hq.1, by rw [ordPrimeRat_inv p hq.1, hq.2, neg_zero]⟩
private theorem isPadicIntegral_of_unit (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : IsPadicUnitRat p q) :
    IsPadicIntegral p q := Or.inr (by rw [hq.2])
/-- Nonzero $q \in \mathbb{Q}$ is a $p$-unit iff both $q$ and $q^{-1}$ lie in $\mathbb{Z}_{(p)}$.
-/
theorem isPadicUnitRat_iff_integral_inv (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    IsPadicUnitRat p q ↔ IsPadicIntegral p q ∧ IsPadicIntegral p q⁻¹ := by
  constructor
  · intro hu
    exact ⟨isPadicIntegral_of_unit p hu, isPadicIntegral_of_unit p (isPadicUnitRat_inv p hu)⟩
  · rintro ⟨rfl | hv1, hzero | hv2⟩
    · exact absurd rfl hq
    · exact absurd rfl hq
    · exact absurd hzero (inv_ne_zero hq)
    · rw [ordPrimeRat_inv p hq] at hv2
      exact ⟨hq, by linarith⟩
/-- At every odd prime $p \ge 3$, $2$ is a $p$-adic unit in $\mathbb{Z}_{(p)}^\times$. -/
theorem isPadicUnitRat_two_of_three_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) : IsPadicUnitRat p 2 :=
    by
  refine ⟨by norm_num, ?_⟩
  have hcast : ((2 : ℤ) : ℚ) = (2 : ℚ) := by norm_num
  rw [← hcast, ordPrimeRat_intCast]
  have hlt : 2 < p := by omega
  have habs : (2 : ℤ).natAbs = 2 := rfl
  rw [habs, Nat.factorization_eq_zero_of_lt hlt]
  rfl
/-- At $p \ge 3$, $d \in \mathbb{Z}_{(p)}^\times$ gives a unit `QuadraticAlgebra.discr d 0`. -/
theorem isPadicUnitRat_discr_of_three_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {d : ℚ} (hd :
    IsPadicUnitRat p d) : IsPadicUnitRat p (QuadraticAlgebra.discr d 0) := by
  have h2 : IsPadicUnitRat p 2 := isPadicUnitRat_two_of_three_le p hp3
  have hdiscr : QuadraticAlgebra.discr d 0 = 2 * 2 * d := by
    rw [QuadraticAlgebra.discr_def]
    ring
  rw [hdiscr]
  exact isPadicUnitRat_mul p (isPadicUnitRat_mul p h2 h2) hd

/-! ### Quadratic $p$-integrality, matrix $p$-integrality, and hyperspecial unitary subgroups -/
/-- Coordinatewise $p$-integrality of $z \in \mathrm{QuadraticAlgebra}\;\mathbb{Q}\;d\;0$. -/
def IsQuadIntegral (p : ℕ) [Fact p.Prime] {d : ℚ} (z : QuadraticAlgebra ℚ d 0) : Prop :=
  IsPadicIntegral p z.re ∧ IsPadicIntegral p z.im
/-- Zero is $p$-integral in `QuadraticAlgebra ℚ d 0`. -/
@[scoped simp] theorem isQuadIntegral_zero (p : ℕ) [Fact p.Prime] {d : ℚ} : IsQuadIntegral p (0 :
    QuadraticAlgebra ℚ d 0) := ⟨isPadicIntegral_zero p, isPadicIntegral_zero p⟩
/-- One is $p$-integral in `QuadraticAlgebra ℚ d 0`. -/
@[scoped simp] theorem isQuadIntegral_one (p : ℕ) [Fact p.Prime] {d : ℚ} : IsQuadIntegral p (1 :
    QuadraticAlgebra ℚ d 0) := ⟨isPadicIntegral_one p, isPadicIntegral_zero p⟩
private theorem isQuadIntegral_algebraMap (p : ℕ) [Fact p.Prime] {d q : ℚ} (hq : IsPadicIntegral p
    q) : IsQuadIntegral p (algebraMap ℚ (QuadraticAlgebra ℚ d 0) q) := ⟨hq, isPadicIntegral_zero p⟩
/-- Closure of quadratic $p$-integrality under negation. -/
theorem isQuadIntegral_neg (p : ℕ) [Fact p.Prime] {d : ℚ} {z : QuadraticAlgebra ℚ d 0} (hz :
    IsQuadIntegral p z) : IsQuadIntegral p (-z) :=
  ⟨isPadicIntegral_neg p hz.1, isPadicIntegral_neg p hz.2⟩
/-- Closure of quadratic $p$-integrality under addition. -/
theorem isQuadIntegral_add (p : ℕ) [Fact p.Prime] {d : ℚ} {z₁ z₂ : QuadraticAlgebra ℚ d 0} (hz₁ :
    IsQuadIntegral p z₁) (hz₂ : IsQuadIntegral p z₂) : IsQuadIntegral p (z₁ + z₂) :=
  ⟨isPadicIntegral_add p hz₁.1 hz₂.1, isPadicIntegral_add p hz₁.2 hz₂.2⟩
private theorem isQuadIntegral_sub (p : ℕ) [Fact p.Prime] {d : ℚ} {z₁ z₂ : QuadraticAlgebra ℚ d 0}
    (hz₁ : IsQuadIntegral p z₁) (hz₂ : IsQuadIntegral p z₂) : IsQuadIntegral p (z₁ - z₂) :=
  ⟨isPadicIntegral_sub p hz₁.1 hz₂.1, isPadicIntegral_sub p hz₁.2 hz₂.2⟩
/-- Closure of quadratic $p$-integrality under Galois conjugation `star`. -/
theorem isQuadIntegral_star (p : ℕ) [Fact p.Prime] {d : ℚ} {z : QuadraticAlgebra ℚ d 0} (hz :
    IsQuadIntegral p z) : IsQuadIntegral p (star z) :=
  ⟨by simpa using hz.1, by simpa using isPadicIntegral_neg p hz.2⟩
/-- Closure of quadratic $p$-integrality under multiplication when $d \in \mathbb{Z}_{(p)}$. -/
theorem isQuadIntegral_mul (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {z₁ z₂ :
    QuadraticAlgebra ℚ d 0} (hz₁ : IsQuadIntegral p z₁) (hz₂ : IsQuadIntegral p z₂) :
    IsQuadIntegral p (z₁ * z₂) := by
  refine ⟨?_, ?_⟩
  · change IsPadicIntegral p (z₁.re * z₂.re + d * z₁.im * z₂.im)
    exact isPadicIntegral_add p (isPadicIntegral_mul p hz₁.1 hz₂.1)
      (isPadicIntegral_mul p (isPadicIntegral_mul p hd hz₁.2) hz₂.2)
  · change IsPadicIntegral p (z₁.re * z₂.im + z₁.im * z₂.re + 0 * z₁.im * z₂.im)
    simpa using isPadicIntegral_add p
      (isPadicIntegral_mul p hz₁.1 hz₂.2) (isPadicIntegral_mul p hz₁.2 hz₂.1)
/-- Norm $N_{E/\mathbb{Q}}(z)$ of a $p$-integral element lies in $\mathbb{Z}_{(p)}$. -/
theorem isQuadIntegral_norm (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {z :
    QuadraticAlgebra ℚ d 0} (hz : IsQuadIntegral p z) : IsPadicIntegral p (QuadraticAlgebra.norm z)
    := by
  rw [QuadraticAlgebra.norm_def]
  simpa using isPadicIntegral_sub p (isPadicIntegral_mul p hz.1 hz.1)
    (isPadicIntegral_mul p (isPadicIntegral_mul p hd hz.2) hz.2)
/-- The $\mathbb{Z}_{(p)}$-order $\mathbb{Z}_{(p)}[\sqrt{d}]$ inside `QuadraticAlgebra ℚ d 0`. -/
def quadIntegralSubring (p : ℕ) [Fact p.Prime] (d : ℚ) (hd : IsPadicIntegral p d) : Subring
    (QuadraticAlgebra ℚ d 0) where
  carrier := {z | IsQuadIntegral p z}
  mul_mem' hz₁ hz₂ := isQuadIntegral_mul p hd hz₁ hz₂
  one_mem' := isQuadIntegral_one p
  add_mem' hz₁ hz₂ := isQuadIntegral_add p hz₁ hz₂
  zero_mem' := isQuadIntegral_zero p
  neg_mem' hz := isQuadIntegral_neg p hz
/-- Concrete membership in the $3$-integral Gaussian subring $\mathbb{Z}_{(3)}[i]$. -/
theorem mem_quadIntegralSubring_three : (⟨2 / 5, -4 / 7⟩ : QuadraticAlgebra ℚ (-1) 0) ∈
    quadIntegralSubring 3 (-1) (isPadicIntegral_neg 3 (isPadicIntegral_one 3)) := by
  change IsQuadIntegral 3 (⟨2 / 5, -4 / 7⟩ : QuadraticAlgebra ℚ (-1) 0)
  refine ⟨?_, ?_⟩
  · rw [isPadicIntegral_iff_not_dvd_den]
    norm_num
  · rw [isPadicIntegral_iff_not_dvd_den]
    norm_num
/-- Entrywise $p$-integrality of a matrix over `QuadraticAlgebra ℚ d 0`. -/
def IsMatIntegral (p : ℕ) [Fact p.Prime] {d : ℚ} {ι κ : Type*} (M : Matrix ι κ (QuadraticAlgebra ℚ
    d 0)) : Prop := ∀ i j, IsQuadIntegral p (M i j)
/-- The zero matrix is entrywise $p$-integral. -/
@[scoped simp] theorem isMatIntegral_zero (p : ℕ) [Fact p.Prime] {d : ℚ} {ι κ : Type*} :
    IsMatIntegral p (0 : Matrix ι κ (QuadraticAlgebra ℚ d 0)) := fun _ _ => isQuadIntegral_zero p
/-- The identity matrix is entrywise $p$-integral. -/
@[scoped simp] theorem isMatIntegral_one (p : ℕ) [Fact p.Prime] {d : ℚ} {ι : Type*} [DecidableEq ι]
    : IsMatIntegral p (1 : Matrix ι ι (QuadraticAlgebra ℚ d 0)) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]
/-- Entrywise $p$-integrality is closed under matrix addition. -/
theorem isMatIntegral_add (p : ℕ) [Fact p.Prime] {d : ℚ} {ι κ : Type*} {A B : Matrix ι κ
    (QuadraticAlgebra ℚ d 0)} (hA : IsMatIntegral p A) (hB : IsMatIntegral p B) : IsMatIntegral p
    (A + B) := fun i j => isQuadIntegral_add p (hA i j) (hB i j)
/-- Entrywise $p$-integrality is closed under matrix negation. -/
theorem isMatIntegral_neg (p : ℕ) [Fact p.Prime] {d : ℚ} {ι κ : Type*} {A : Matrix ι κ
    (QuadraticAlgebra ℚ d 0)} (hA : IsMatIntegral p A) : IsMatIntegral p (-A) := fun i j =>
    isQuadIntegral_neg p (hA i j)
private theorem isMatIntegral_sub (p : ℕ) [Fact p.Prime] {d : ℚ} {ι κ : Type*} {A B : Matrix ι κ
    (QuadraticAlgebra ℚ d 0)} (hA : IsMatIntegral p A) (hB : IsMatIntegral p B) : IsMatIntegral p
    (A - B) := fun i j => isQuadIntegral_sub p (hA i j) (hB i j)
/-- Entrywise $p$-integrality is closed under conjugate transposition `ᴴ`. -/
theorem isMatIntegral_conjTranspose (p : ℕ) [Fact p.Prime] {d : ℚ} {ι κ : Type*} {A : Matrix ι κ
    (QuadraticAlgebra ℚ d 0)} (hA : IsMatIntegral p A) : IsMatIntegral p Aᴴ := fun i j =>
    isQuadIntegral_star p (hA j i)
/-- Entrywise $p$-integrality is closed under matrix products for $d \in \mathbb{Z}_{(p)}$. -/
theorem isMatIntegral_mul (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {ι κ μ : Type*}
    [Fintype κ] {A : Matrix ι κ (QuadraticAlgebra ℚ d 0)} {B : Matrix κ μ (QuadraticAlgebra ℚ d 0)}
    (hA : IsMatIntegral p A) (hB : IsMatIntegral p B) : IsMatIntegral p (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  change (∑ k : κ, A i k * B k j) ∈ quadIntegralSubring p d hd
  exact Subring.sum_mem (quadIntegralSubring p d hd) fun k _ =>
    isQuadIntegral_mul p hd (hA i k) (hB k j)
/-- Determinant of a $p$-integral square matrix is $p$-integral when $d \in \mathbb{Z}_{(p)}$. -/
theorem isMatIntegral_det (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (QuadraticAlgebra ℚ d 0)} (hM : IsMatIntegral p M)
    : IsQuadIntegral p M.det := by
  rw [Matrix.det_apply']
  change (∑ σ : Equiv.Perm ι,
    ((Equiv.Perm.sign σ : ℤ) : QuadraticAlgebra ℚ d 0) * ∏ i : ι, M (σ i) i) ∈
      quadIntegralSubring p d hd
  refine Subring.sum_mem (quadIntegralSubring p d hd) fun σ _ =>
    Subring.mul_mem (quadIntegralSubring p d hd)
      (isQuadIntegral_algebraMap p (isPadicIntegral_intCast p (Equiv.Perm.sign σ : ℤ)))
      (Subring.prod_mem (quadIntegralSubring p d hd) fun i _ => hM (σ i) i)
/-- $p$-unimodular $\sigma$-Hermitian Gram matrix $H$ with unit $\det(H).\mathrm{re}$. -/
def IsUnimodularGram (p : ℕ) [Fact p.Prime] {d : ℚ} {m : ℕ} (H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0)) : Prop :=
  H.IsHermitian ∧ IsMatIntegral p H ∧ IsPadicUnitRat p H.det.re
/-- The identity matrix $I_m$ is a $p$-unimodular $\sigma$-Hermitian Gram matrix. -/
theorem isUnimodularGram_one (p : ℕ) [Fact p.Prime] (d : ℚ) (m : ℕ) : IsUnimodularGram p (1 :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)) := by
  refine ⟨Matrix.isHermitian_one, isMatIntegral_one p, ?_⟩
  rw [Matrix.det_one]
  exact isPadicUnitRat_one p
private theorem isUnit_det_of_isUnimodularGram (p : ℕ) [Fact p.Prime] {d : ℚ} {m : ℕ} {H : Matrix
    (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)} (hH : IsUnimodularGram p H) : IsUnit H.det := by
  have hstar : star H.det = H.det := by rw [← Matrix.det_conjTranspose, hH.1.eq]
  have him : H.det.im = 0 := by
    have h1 : (star H.det).im = H.det.im := congrArg QuadraticAlgebra.im hstar
    have h2 : (star H.det).im = -H.det.im := by simp
    linarith
  have hdet_eq : H.det = algebraMap ℚ (QuadraticAlgebra ℚ d 0) H.det.re :=
    QuadraticAlgebra.ext (by simp) (by simp [him])
  rw [hdet_eq]
  exact IsUnit.map (algebraMap ℚ (QuadraticAlgebra ℚ d 0)) (IsUnit.mk0 H.det.re hH.2.2.1)
/-- Hyperspecial integral unitary subgroup $K_V = U(L_V) \le \mathrm{GL}_m(E)$ preserving $H$. -/
def hyperspecialUnitary (p : ℕ) [Fact p.Prime] (d : ℚ) (hd : IsPadicIntegral p d) {m : ℕ} (H :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)) : Subgroup ((Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ) where
  carrier := {k | k.valᴴ * H * k.val = H ∧ IsMatIntegral p k.val ∧ IsMatIntegral p k.inv}
  one_mem' := ⟨by simp, isMatIntegral_one p, isMatIntegral_one p⟩
  mul_mem' {k₁ k₂} hk₁ hk₂ := by
    refine ⟨?_, isMatIntegral_mul p hd hk₁.2.1 hk₂.2.1, isMatIntegral_mul p hd hk₂.2.2 hk₁.2.2⟩
    change (k₁.val * k₂.val)ᴴ * H * (k₁.val * k₂.val) = H
    have hassoc : (k₁.val * k₂.val)ᴴ * H * (k₁.val * k₂.val) =
        k₂.valᴴ * (k₁.valᴴ * H * k₁.val) * k₂.val := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hk₁.1, hk₂.1]
  inv_mem' {k} hk := by
    refine ⟨?_, hk.2.2, hk.2.1⟩
    change k.invᴴ * H * k.inv = H
    have hassoc : k.invᴴ * (k.valᴴ * H * k.val) * k.inv =
        (k.val * k.inv)ᴴ * H * (k.val * k.inv) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    nth_rw 1 [← hk.1]
    rw [hassoc, k.val_inv]
    simp
/-- Determinant norm identity: for every $k \in K_V = U(L_V)$, $N_{E/\mathbb{Q}}(\det k) = 1$. -/
theorem norm_det_mem_hyperspecialUnitary (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d)
    {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)} (hH : IsUnimodularGram p H) {k :
    (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hk : k ∈ hyperspecialUnitary p d hd H) :
    QuadraticAlgebra.norm k.val.det = 1 := by
  have hdet : (k.valᴴ * H * k.val).det = H.det := congrArg Matrix.det hk.1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  have hmul : (star k.val.det * k.val.det) * H.det = 1 * H.det := by
    calc (star k.val.det * k.val.det) * H.det
      _ = star k.val.det * H.det * k.val.det := by ring
      _ = 1 * H.det := by rw [hdet, one_mul]
  have hstar_mul : star k.val.det * k.val.det = 1 :=
    (isUnit_det_of_isUnimodularGram p hH).mul_right_cancel hmul
  have hre : (star k.val.det * k.val.det).re = 1 := congrArg QuadraticAlgebra.re hstar_mul
  rw [QuadraticAlgebra.norm_def]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at hre
  linarith
/-- For $k \in K_V = U(L_V)$, $N_{E/\mathbb{Q}}(\det k)$ is a $p$-unit of $p$-adic valuation $0$.
-/
theorem ord_norm_det_hyperspecialUnitary (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d)
    {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)} (hH : IsUnimodularGram p H) {k :
    (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hk : k ∈ hyperspecialUnitary p d hd H) :
    IsPadicUnitRat p (QuadraticAlgebra.norm k.val.det) ∧ ordPrimeRat p (QuadraticAlgebra.norm
    k.val.det) = 0 := by
  rw [norm_det_mem_hyperspecialUnitary p hd hH hk]
  exact ⟨isPadicUnitRat_one p, ordPrimeRat_one p⟩
/-- For $k \in K_V = U(L_V)$, both $\det(k)$ and $\det(k^{-1})$ are $p$-integral. -/
theorem det_integral_hyperspecialUnitary (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d)
    {m : ℕ} {H : Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)} {k : (Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ} (hk : k ∈ hyperspecialUnitary p d hd H) : IsQuadIntegral p
    k.val.det ∧ IsQuadIntegral p k.inv.det :=
  ⟨isMatIntegral_det p hd hk.2.1, isMatIntegral_det p hd hk.2.2⟩

/-! ### Lattice indicator $\varphi_0 = \mathbf{1}_{L_X}$ and $K_V \times K_W$ bi-invariance -/
/-- Characteristic indicator $\varphi_0 = \mathbf{1}_{L_X}$ of $p$-integral matrices. -/
def latticeIndicator (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} (X : Matrix (Fin m) (Fin n)
    (QuadraticAlgebra ℚ d 0)) : ℂ :=
  @ite ℂ (IsMatIntegral p X) (Classical.propDecidable (IsMatIntegral p X)) 1 0
private theorem latticeIndicator_of_integral (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} {X : Matrix
    (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)} (hX : IsMatIntegral p X) : latticeIndicator p X = 1
    := by simp [latticeIndicator, hX]
private theorem latticeIndicator_of_not_integral (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} {X :
    Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)} (hX : ¬ IsMatIntegral p X) : latticeIndicator
    p X = 0 := by simp [latticeIndicator, hX]
/-- Evaluation at the origin: $\varphi_0(0) = 1$. -/
@[scoped simp] theorem latticeIndicator_zero (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} :
    latticeIndicator p (0 : Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)) = 1 :=
  latticeIndicator_of_integral p (isMatIntegral_zero p)
/-- Evaluation at the square identity matrix: $\varphi_0(I_m) = 1$. -/
theorem latticeIndicator_one_mat (p : ℕ) [Fact p.Prime] (d : ℚ) (m : ℕ) : latticeIndicator p (1 :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)) = 1 :=
  latticeIndicator_of_integral p (isMatIntegral_one p)
/-- Idempotence $\varphi_0(X)^2 = \varphi_0(X)$ of the lattice indicator. -/
@[scoped simp] theorem latticeIndicator_sq (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} (X : Matrix
    (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)) : latticeIndicator p X ^ 2 = latticeIndicator p X :=
    by
  by_cases hX : IsMatIntegral p X
  · rw [latticeIndicator_of_integral p hX]
    norm_num
  · rw [latticeIndicator_of_not_integral p hX]
    norm_num
/-- Real-valuedness under complex conjugation: $\overline{\varphi_0(X)} = \varphi_0(X)$. -/
@[scoped simp] theorem star_latticeIndicator (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} (X : Matrix
    (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)) : star (latticeIndicator p X) = latticeIndicator p X
    := by
  by_cases hX : IsMatIntegral p X
  · rw [latticeIndicator_of_integral p hX, star_one]
  · rw [latticeIndicator_of_not_integral p hX, star_zero]
/-- Translation invariance $\varphi_0(X + \Lambda) = \varphi_0(X)$ under $p$-integral shifts. -/
theorem latticeIndicator_add_integral (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} (X Λ : Matrix (Fin
    m) (Fin n) (QuadraticAlgebra ℚ d 0)) (hΛ : IsMatIntegral p Λ) : latticeIndicator p (X + Λ) =
    latticeIndicator p X := by
  by_cases hX : IsMatIntegral p X
  · rw [latticeIndicator_of_integral p (isMatIntegral_add p hX hΛ),
      latticeIndicator_of_integral p hX]
  · have hsum : ¬ IsMatIntegral p (X + Λ) := fun hXL => by
      have hX' := isMatIntegral_sub p hXL hΛ
      rw [add_sub_cancel_right] at hX'
      exact hX hX'
    rw [latticeIndicator_of_not_integral p hsum, latticeIndicator_of_not_integral p hX]
/-- Bi-invariance $\varphi_0(k_V X k_W^{-1}) = \varphi_0(X)$ on $K_V \times K_W$. -/
theorem latticeIndicator_biinvariant (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {m n
    : ℕ} {HV : Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)} {HW : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra ℚ d 0)} {kV : (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hkV : kV ∈
    hyperspecialUnitary p d hd HV) {kW : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ} (hkW :
    kW ∈ hyperspecialUnitary p d hd HW) (X : Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)) :
    latticeIndicator p (kV.val * X * kW.inv) = latticeIndicator p X := by
  by_cases hX : IsMatIntegral p X
  · have hact := isMatIntegral_mul p hd (isMatIntegral_mul p hd hkV.2.1 hX) hkW.2.2
    rw [latticeIndicator_of_integral p hact, latticeIndicator_of_integral p hX]
  · have hnotact : ¬ IsMatIntegral p (kV.val * X * kW.inv) := fun hY => by
      have hrec : kV.inv * (kV.val * X * kW.inv) * kW.val = X := by
        have hassoc : kV.inv * (kV.val * X * kW.inv) * kW.val =
            (kV.inv * kV.val) * X * (kW.inv * kW.val) := by simp only [Matrix.mul_assoc]
        rw [hassoc, kV.inv_val, kW.inv_val, Matrix.one_mul, Matrix.mul_one]
      have hX' := isMatIntegral_mul p hd (isMatIntegral_mul p hd hkV.2.2 hY) hkW.2.1
      rw [hrec] at hX'
      exact hX hX'
    rw [latticeIndicator_of_not_integral p hnotact, latticeIndicator_of_not_integral p hX]
private theorem latticeIndicator_inv_mul_mul (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p
    d) {m n : ℕ} {HV : Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)} {HW : Matrix (Fin n) (Fin
    n) (QuadraticAlgebra ℚ d 0)} {kV : (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hkV :
    kV ∈ hyperspecialUnitary p d hd HV) {kW : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ}
    (hkW : kW ∈ hyperspecialUnitary p d hd HW) (X : Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d
    0)) : latticeIndicator p (kV.inv * X * kW.val) = latticeIndicator p X :=
  latticeIndicator_biinvariant p hd
    ((hyperspecialUnitary p d hd HV).inv_mem hkV) ((hyperspecialUnitary p d hd HW).inv_mem hkW) X

/-! ### Unramified quadratic & inert splitting characters and Kudla Proposition 5.3 -/
/-- Unramified quadratic character $\omega_p : \mathbb{Q}^\times \to \mathbb{C}^\times$. -/
def unramifiedQuadChar (p : ℕ) [Fact p.Prime] : ℚˣ →* ℂˣ where
  toFun a := (-1 : ℂˣ) ^ ordPrimeRat p (a : ℚ)
  map_one' := by simp
  map_mul' a b := by rw [Units.val_mul, ordPrimeRat_mul p a.ne_zero b.ne_zero, zpow_add]
/-- Every $p$-adic unit $a \in \mathbb{Z}_{(p)}^\times$ lies in $\ker(\omega_p)$. -/
theorem unramifiedQuadChar_of_unit (p : ℕ) [Fact p.Prime] {a : ℚˣ} (ha : ordPrimeRat p (a : ℚ) = 0)
    : unramifiedQuadChar p a = 1 := by
  change (-1 : ℂˣ) ^ ordPrimeRat p (a : ℚ) = 1
  rw [ha, zpow_zero]
/-- At the prime uniformizer $p \in \mathbb{Q}^\times$, $\omega_p(p) = -1$. -/
theorem unramifiedQuadChar_prime (p : ℕ) [hp : Fact p.Prime] : unramifiedQuadChar p (Units.mk0 (p :
    ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) = -1 := by
  change (-1 : ℂˣ) ^ ordPrimeRat p (p : ℚ) = -1
  rw [ordPrimeRat_prime_cast p, zpow_one]
/-- Arithmetic inertness of an odd prime $p \ge 3$ in `QuadraticAlgebra ℚ d 0`. -/
def IsInertPrime (p : ℕ) [Fact p.Prime] (d : ℚ) : Prop :=
  3 ≤ p ∧ IsPadicUnitRat p d ∧ ∀ r : ZMod p, r ^ 2 * (d.den : ZMod p) ≠ (d.num : ZMod p)
/-- Every prime $p \equiv 3 \pmod{4}$ is unramified and inert in $\mathbb{Q}(i)$. -/
theorem isInertPrime_neg_one_mod_four (p : ℕ) [Fact p.Prime] (hmod : p % 4 = 3) : IsInertPrime p
    (-1) := by
  have hp3 : 3 ≤ p := by omega
  refine ⟨hp3, isPadicUnitRat_neg p (isPadicUnitRat_one p), ?_⟩
  intro r hr
  have hden : ((-1 : ℚ).den : ZMod p) = 1 := by norm_num
  have hnum : ((-1 : ℚ).num : ZMod p) = -1 := by norm_num
  rw [hden, hnum, mul_one] at hr
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hr
    exact one_ne_zero (neg_eq_zero.mp hr.symm)
  have hflt : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have hk : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [hk, pow_mul, hr] at hflt
  have hodd : (-1 : ZMod p) ^ (2 * (p / 4) + 1) = -1 := by
    rw [pow_add, pow_mul]
    simp
  rw [hodd] at hflt
  have htwo : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_cast
      _ = (-1 : ZMod p) + 1 := by nth_rw 1 [← hflt]
      _ = 0 := by ring
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
  omega
/-- Inertness of $p = 3$ in $\mathbb{Q}(i) = \mathrm{QuadraticAlgebra}\;\mathbb{Q}\;(-1)\;0$. -/
theorem isInertPrime_three_neg_one : IsInertPrime 3 (-1) :=
  isInertPrime_neg_one_mod_four 3 (by decide)
/-- Inertness of $p = 7$ in $\mathbb{Q}(i) = \mathrm{QuadraticAlgebra}\;\mathbb{Q}\;(-1)\;0$. -/
theorem isInertPrime_seven_neg_one : IsInertPrime 7 (-1) :=
  isInertPrime_neg_one_mod_four 7 (by decide)
private theorem dvd_num_of_pos_ordPrimeRat {p : ℕ} [hp : Fact p.Prime] {t : ℚ} (ht0 : t ≠ 0) (hpos
    : 0 < ordPrimeRat p t) : (p : ℤ) ∣ t.num := by
  have hnotden := (isPadicIntegral_iff_not_dvd_den p t).mp (Or.inr (le_of_lt hpos))
  dsimp only [ordPrimeRat] at hpos
  rw [Nat.factorization_eq_zero_of_not_dvd hnotden] at hpos
  have hfnum : 1 ≤ t.num.natAbs.factorization p := by omega
  have hn0 : t.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht0)
  exact Int.natCast_dvd.mpr ((hp.out.dvd_iff_one_le_factorization hn0).mpr hfnum)
private theorem ordPrimeRat_one_sub_of_pos {p : ℕ} [hp : Fact p.Prime] {t : ℚ} (ht0 : t ≠ 0) (hpos
    : 0 < ordPrimeRat p t) : 1 - t ≠ 0 ∧ ordPrimeRat p (1 - t) = 0 := by
  have hne : 1 - t ≠ 0 := fun hsub => by
    have ht1 : t = 1 := by linarith
    rw [ht1, ordPrimeRat_one] at hpos
    omega
  refine ⟨hne, ?_⟩
  have hint_t : IsPadicIntegral p t := Or.inr (le_of_lt hpos)
  have hint_u : IsPadicIntegral p (1 - t) := isPadicIntegral_sub p (isPadicIntegral_one p) hint_t
  have hnot_u : ¬ p ∣ (1 - t).den := (isPadicIntegral_iff_not_dvd_den p (1 - t)).mp hint_u
  rcases hint_u with hzero | hge
  · exact absurd hzero hne
  · by_contra hne0
    have hu_pos : 0 < ordPrimeRat p (1 - t) := lt_of_le_of_ne hge (Ne.symm hne0)
    have hdvd_t : (p : ℤ) ∣ t.num := dvd_num_of_pos_ordPrimeRat ht0 hpos
    have hdvd_u : (p : ℤ) ∣ (1 - t).num := dvd_num_of_pos_ordPrimeRat hne hu_pos
    let u : ℚ := 1 - t
    have hrat : (t.num : ℚ) * (u.den : ℚ) + (u.num : ℚ) * (t.den : ℚ) =
        (t.den : ℚ) * (u.den : ℚ) := by
      rw [← Rat.mul_den_eq_num t, ← Rat.mul_den_eq_num u]
      dsimp only [u]
      ring
    have hint_eq : t.num * (u.den : ℤ) + u.num * (t.den : ℤ) = ((t.den * u.den : ℕ) : ℤ) := by
      exact_mod_cast hrat
    have hdvd_sum : (p : ℤ) ∣ ((t.den * u.den : ℕ) : ℤ) := by
      rw [← hint_eq]
      exact dvd_add (dvd_mul_of_dvd_left hdvd_t _) (dvd_mul_of_dvd_left hdvd_u _)
    rcases hp.out.dvd_mul.mp (Int.ofNat_dvd.mp hdvd_sum) with hdt | hdu
    · exact (isPadicIntegral_iff_not_dvd_den p t).mp hint_t hdt
    · exact hnot_u hdu
private theorem ordPrimeRat_sq_sub_of_inert {p : ℕ} [Fact p.Prime] {d w : ℚ} (hinert : IsInertPrime
    p d) (hw : IsPadicUnitRat p w) : w ^ 2 - d ≠ 0 ∧ ordPrimeRat p (w ^ 2 - d) = 0 := by
  let s : ℚ := w ^ 2 - d
  have hint_w : IsPadicIntegral p w := isPadicIntegral_of_unit p hw
  have hint_s : IsPadicIntegral p s := by
    change IsPadicIntegral p (w ^ 2 - d)
    rw [sq]
    exact isPadicIntegral_sub p (isPadicIntegral_mul p hint_w hint_w)
      (isPadicIntegral_of_unit p hinert.2.1)
  have hnot_dvd_snum : ¬ (p : ℤ) ∣ s.num := fun hdvd_s => by
    have hrat : ((w.num : ℚ) ^ 2 * (d.den : ℚ) - (d.num : ℚ) * (w.den : ℚ) ^ 2) * (s.den : ℚ) =
        (s.num : ℚ) * (w.den : ℚ) ^ 2 * (d.den : ℚ) := by
      rw [← Rat.mul_den_eq_num w, ← Rat.mul_den_eq_num d, ← Rat.mul_den_eq_num s]
      dsimp only [s]
      ring
    have hint_eq : (w.num ^ 2 * (d.den : ℤ) - d.num * (w.den : ℤ) ^ 2) * (s.den : ℤ) =
        s.num * (w.den : ℤ) ^ 2 * (d.den : ℤ) := by exact_mod_cast hrat
    have hzmod := congrArg (Int.cast : ℤ → ZMod p) hint_eq
    have hs0 : (s.num : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s.num p).mpr hdvd_s
    have hsden_ne : (s.den : ZMod p) ≠ 0 := fun hz =>
      (isPadicIntegral_iff_not_dvd_den p s).mp hint_s ((ZMod.natCast_eq_zero_iff s.den p).mp hz)
    have hwden_ne : (w.den : ZMod p) ≠ 0 := fun hz =>
      (isPadicIntegral_iff_not_dvd_den p w).mp hint_w ((ZMod.natCast_eq_zero_iff w.den p).mp hz)
    push_cast [hs0] at hzmod
    simp only [zero_mul] at hzmod
    have hmul_eq := sub_eq_zero.mp ((mul_eq_zero.mp hzmod).resolve_right hsden_ne)
    have hr_eq : ((w.num : ZMod p) * (w.den : ZMod p)⁻¹) ^ 2 * (d.den : ZMod p) =
        (d.num : ZMod p) := by
      calc ((w.num : ZMod p) * (w.den : ZMod p)⁻¹) ^ 2 * (d.den : ZMod p)
        _ = ((w.num : ZMod p) ^ 2 * (d.den : ZMod p)) * ((w.den : ZMod p) ^ 2)⁻¹ := by
              rw [mul_pow, ← inv_pow]
              ring
        _ = (d.num : ZMod p) := by
              rw [hmul_eq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hwden_ne), mul_one]
    exact hinert.2.2 ((w.num : ZMod p) * (w.den : ZMod p)⁻¹) hr_eq
  have hs_ne : s ≠ 0 := fun hs0 => by
    apply hnot_dvd_snum
    rw [hs0]
    simp
  refine ⟨hs_ne, ?_⟩
  rcases hint_s with hzero | hge
  · exact absurd hzero hs_ne
  · by_contra hne0
    exact hnot_dvd_snum (dvd_num_of_pos_ordPrimeRat hs_ne (lt_of_le_of_ne hge (Ne.symm hne0)))
private theorem ordPrimeRat_sq_sub_of_lt {p : ℕ} [Fact p.Prime] {x y c : ℚ} (hx : x ≠ 0) (hy : y ≠
    0) (hc : IsPadicUnitRat p c) (hlt : ordPrimeRat p x < ordPrimeRat p y) : ordPrimeRat p (x ^ 2 -
    c * y ^ 2) = 2 * ordPrimeRat p x := by
  let t : ℚ := c * (y * x⁻¹) ^ 2
  have hyx : y * x⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero hx)
  have ht0 : t ≠ 0 := mul_ne_zero hc.1 (pow_ne_zero 2 hyx)
  have ht_pos : 0 < ordPrimeRat p t := by
    change 0 < ordPrimeRat p (c * (y * x⁻¹) ^ 2)
    rw [ordPrimeRat_mul p hc.1 (pow_ne_zero 2 hyx), hc.2, zero_add, ordPrimeRat_pow p hyx 2,
      ordPrimeRat_mul p hy (inv_ne_zero hx), ordPrimeRat_inv p hx]
    omega
  have h1t := ordPrimeRat_one_sub_of_pos ht0 ht_pos
  have hfac : x ^ 2 - c * y ^ 2 = x ^ 2 * (1 - t) := by
    dsimp only [t]
    field_simp [hx]
  rw [hfac, ordPrimeRat_mul p (pow_ne_zero 2 hx) h1t.1, h1t.2, add_zero, ordPrimeRat_pow p hx 2]
  omega
/-- At an inert odd prime $p$, $v_p(N_{E/\mathbb{Q}}(u))$ is even on $E^\times$. -/
theorem even_ord_norm_of_isInertPrime (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d) (u
    : (QuadraticAlgebra ℚ d 0)ˣ) : Even (ordPrimeRat p (QuadraticAlgebra.norm (u : QuadraticAlgebra
    ℚ d 0))) := by
  let x : ℚ := (u : QuadraticAlgebra ℚ d 0).re
  let y : ℚ := (u : QuadraticAlgebra ℚ d 0).im
  have hnorm_ne := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit).ne_zero
  have hnorm_eq : QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0) = x ^ 2 - d * y ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    change x * x + 0 * x * y - d * y * y = x ^ 2 - d * y ^ 2
    ring
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx0 => hnorm_ne (by
      rw [hnorm_eq, hx0, hy]
      ring)
    have hsq : QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0) = x ^ 2 := by
      rw [hnorm_eq, hy]
      ring
    rw [hsq, ordPrimeRat_pow p hx 2]
    exact ⟨ordPrimeRat p x, by ring⟩
  · by_cases hx : x = 0
    · have hdy : QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0) = (-d) * y ^ 2 := by
        rw [hnorm_eq, hx]
        ring
      have hnd := isPadicUnitRat_neg p hinert.2.1
      rw [hdy, ordPrimeRat_mul p hnd.1 (pow_ne_zero 2 hy), hnd.2, zero_add, ordPrimeRat_pow p hy 2]
      exact ⟨ordPrimeRat p y, by ring⟩
    · rcases lt_trichotomy (ordPrimeRat p x) (ordPrimeRat p y) with hlt | heq | hgt
      · rw [hnorm_eq, ordPrimeRat_sq_sub_of_lt hx hy hinert.2.1 hlt]
        exact ⟨ordPrimeRat p x, by ring⟩
      · let w : ℚ := x * y⁻¹
        have hw_unit : IsPadicUnitRat p w := ⟨mul_ne_zero hx (inv_ne_zero hy), by
          change ordPrimeRat p (x * y⁻¹) = 0
          rw [ordPrimeRat_mul p hx (inv_ne_zero hy), ordPrimeRat_inv p hy, heq]
          ring⟩
        have hws := ordPrimeRat_sq_sub_of_inert hinert hw_unit
        have hfac : QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0) = y ^ 2 * (w ^ 2 - d) := by
          rw [hnorm_eq]
          dsimp only [w]
          field_simp [hy]
        rw [hfac, ordPrimeRat_mul p (pow_ne_zero 2 hy) hws.1, hws.2, add_zero,
          ordPrimeRat_pow p hy 2]
        exact ⟨ordPrimeRat p y, by ring⟩
      · have hnd := isPadicUnitRat_neg p hinert.2.1
        have hd_ne : d ≠ 0 := hinert.2.1.1
        have hfac : QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0) =
            (-d) * (y ^ 2 - d⁻¹ * x ^ 2) := by
          rw [hnorm_eq]
          field_simp [hd_ne]
          ring
        have hsub_ne : y ^ 2 - d⁻¹ * x ^ 2 ≠ 0 := fun h0 => hnorm_ne (by rw [hfac, h0, mul_zero])
        rw [hfac, ordPrimeRat_mul p hnd.1 hsub_ne, hnd.2, zero_add,
          ordPrimeRat_sq_sub_of_lt hy hx (isPadicUnitRat_inv p hinert.2.1) hgt]
        exact ⟨ordPrimeRat p y, by ring⟩
/-- Half-norm $p$-adic valuation $\lfloor v_p(N_{E/\mathbb{Q}}(u)) / 2 \rfloor$ on $E^\times$. -/
def halfNormOrd (p : ℕ) [Fact p.Prime] {d : ℚ} (u : (QuadraticAlgebra ℚ d 0)ˣ) : ℤ :=
  ordPrimeRat p (QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0)) / 2
/-- At an inert odd prime $p$, `2 * halfNormOrd p u` equals $v_p(N_{E/\mathbb{Q}}(u))$ exactly. -/
theorem two_mul_halfNormOrd (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d) (u :
    (QuadraticAlgebra ℚ d 0)ˣ) : 2 * halfNormOrd p u = ordPrimeRat p (QuadraticAlgebra.norm (u :
    QuadraticAlgebra ℚ d 0)) := by
  rcases even_ord_norm_of_isInertPrime p hinert u with ⟨k, hk⟩
  dsimp only [halfNormOrd]
  rw [hk]
  omega
/-- Multiplicativity of `halfNormOrd` across $E^\times$ at an inert odd prime $p$. -/
theorem halfNormOrd_mul (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d) (u₁ u₂ :
    (QuadraticAlgebra ℚ d 0)ˣ) : halfNormOrd p (u₁ * u₂) = halfNormOrd p u₁ + halfNormOrd p u₂ := by
  have hn1 := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u₁.isUnit).ne_zero
  have hn2 := (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u₂.isUnit).ne_zero
  have h1 := two_mul_halfNormOrd p hinert u₁
  have h2 := two_mul_halfNormOrd p hinert u₂
  have h12 := two_mul_halfNormOrd p hinert (u₁ * u₂)
  rw [Units.val_mul, map_mul, ordPrimeRat_mul p hn1 hn2] at h12
  omega
/-- Every $p$-integral unit $u \in \mathcal{O}_{E,(p)}^\times$ has `halfNormOrd p u = 0`. -/
theorem halfNormOrd_eq_zero_of_integral (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d)
    {u : (QuadraticAlgebra ℚ d 0)ˣ} (hu : IsQuadIntegral p (u : QuadraticAlgebra ℚ d 0))
    (hu_inv : IsQuadIntegral p u.inv) : halfNormOrd p u = 0 := by
  have hn_int := isQuadIntegral_norm p hd hu
  have hinv_int := isQuadIntegral_norm p hd hu_inv
  have hmul : QuadraticAlgebra.norm (u : QuadraticAlgebra ℚ d 0) *
      QuadraticAlgebra.norm u.inv = 1 := by rw [← map_mul, u.val_inv, map_one]
  rw [eq_inv_of_mul_eq_one_right hmul] at hinv_int
  have hunit := (isPadicUnitRat_iff_integral_inv p (left_ne_zero_of_mul_eq_one hmul)).mpr
    ⟨hn_int, hinv_int⟩
  dsimp only [halfNormOrd]
  rw [hunit.2]
  rfl
/-- Unramified splitting character $\chi_p(u) = (-1)^{v_p(N(u))/2}$ at an inert odd prime $p$. -/
def inertSplittingChar (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d) :
    (QuadraticAlgebra ℚ d 0)ˣ →* ℂˣ where
  toFun u := (-1 : ℂˣ) ^ halfNormOrd p u
  map_one' := by
    change (-1 : ℂˣ) ^ halfNormOrd p 1 = 1
    simp [halfNormOrd]
  map_mul' u₁ u₂ := by
    change (-1 : ℂˣ) ^ halfNormOrd p (u₁ * u₂) =
      (-1 : ℂˣ) ^ halfNormOrd p u₁ * (-1 : ℂˣ) ^ halfNormOrd p u₂
    rw [halfNormOrd_mul p hinert u₁ u₂, zpow_add]
/-- Restriction $\chi_p|_{\mathbb{Q}^\times} = \omega_p$ on $\mathbb{Q}^\times$. -/
theorem inertSplittingChar_algebraMap (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d) (a
    : ℚˣ) : inertSplittingChar p hinert (Units.map (algebraMap ℚ (QuadraticAlgebra ℚ d
    0)).toMonoidHom a) = unramifiedQuadChar p a := by
  change (-1 : ℂˣ) ^
    halfNormOrd p (Units.map (algebraMap ℚ (QuadraticAlgebra ℚ d 0)).toMonoidHom a) =
      (-1 : ℂˣ) ^ ordPrimeRat p (a : ℚ)
  congr 1
  dsimp only [halfNormOrd]
  rw [Units.coe_map]
  change ordPrimeRat p (QuadraticAlgebra.norm (algebraMap ℚ (QuadraticAlgebra ℚ d 0) (a : ℚ))) / 2 =
    ordPrimeRat p (a : ℚ)
  rw [QuadraticAlgebra.norm_algebraMap, ordPrimeRat_pow p a.ne_zero 2]
  omega
/-- Triviality $\chi_p(u) = 1$ on all $p$-integral units $u \in \mathcal{O}_{E,(p)}^\times$. -/
theorem inertSplittingChar_of_integral (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d)
    {u : (QuadraticAlgebra ℚ d 0)ˣ} (hu : IsQuadIntegral p (u : QuadraticAlgebra ℚ d 0))
    (hu_inv : IsQuadIntegral p u.inv) : inertSplittingChar p hinert u = 1 := by
  change (-1 : ℂˣ) ^ halfNormOrd p u = 1
  rw [halfNormOrd_eq_zero_of_integral p (isPadicIntegral_of_unit p hinert.2.1) hu hu_inv, zpow_zero]
/-- Local metaplectic splitting parameters $(\varepsilon_v, \lambda_v^{-1}, \chi_v)$ over $E$. -/
structure MetaplecticSplitting (d : ℚ) where
  /-- Local Weil fourth-root-of-unity factor $\varepsilon_v \in \mathbb{C}^\times$. -/
  weilIndex : ℂˣ
  /-- Inverse Hasse/Kottwitz discriminant sign $\lambda_v^{-1} \in \mathbb{C}^\times$. -/
  hasseInverse : ℂˣ
  /-- Multiplicative determinant splitting character $\chi_v : E^\times \to \mathbb{C}^\times$. -/
  detChar : (QuadraticAlgebra ℚ d 0)ˣ →* ℂˣ
/-- Extensionality for `MetaplecticSplitting`. -/
@[scoped ext] theorem metaplecticSplitting_ext {d : ℚ} {S₁ S₂ : MetaplecticSplitting d} (hw :
    S₁.weilIndex = S₂.weilIndex) (hh : S₁.hasseInverse = S₂.hasseInverse) (hc : S₁.detChar =
    S₂.detChar) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
/-- Unramified metaplectic splitting at $p$ with $\varepsilon_v \lambda_v^{-1} = 1$. -/
def IsUnramifiedSplitting (p : ℕ) [Fact p.Prime] {d : ℚ} (S : MetaplecticSplitting d) : Prop :=
  S.weilIndex * S.hasseInverse = 1 ∧
    ∀ u : (QuadraticAlgebra ℚ d 0)ˣ,
      IsQuadIntegral p (u : QuadraticAlgebra ℚ d 0) → IsQuadIntegral p u.inv → S.detChar u = 1
/-- Kudla's local splitting factor $\beta(g, j_L)$ over $\mathrm{GL}_m(E)$. -/
def localSplittingBeta {d : ℚ} (S : MetaplecticSplitting d) {m : ℕ} (g : (Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ) (jL : ℕ) : ℂˣ :=
  (S.weilIndex * S.hasseInverse) ^ jL * S.detChar (Units.map Matrix.detMonoidHom g)
/-- Induced lattice 2-cocycle $c_{L_X}(g_1, g_2)$ attached to $\beta$. -/
def latticeCocycle {d : ℚ} (S : MetaplecticSplitting d) {m : ℕ} (g₁ g₂ : (Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ) (j₁ j₂ j₁₂ : ℕ) : ℂˣ :=
  localSplittingBeta S (g₁ * g₂) j₁₂ * (localSplittingBeta S g₁ j₁ * localSplittingBeta S g₂ j₂)⁻¹
/-- The $\chi_v$-split Weil action $(\omega_{\psi_v, \chi_v}(g_V, g_W)\varphi)(X)$. -/
def splitWeilAction {d : ℚ} (S : MetaplecticSplitting d) {m n : ℕ} (jV jW : ℕ) (gV : (Matrix (Fin
    m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ) (gW : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d
    0))ˣ) (φ : Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0) → ℂ) (X : Matrix (Fin m) (Fin n)
    (QuadraticAlgebra ℚ d 0)) : ℂ :=
  ((localSplittingBeta S gV jV * (localSplittingBeta S gW jW)⁻¹ : ℂˣ) : ℂ) *
    φ (gV.inv * X * gW.val)
/-- **Kudla Proposition 5.3 (Part 1)**: $\chi_v(\det k) = 1$ and $\beta(k, 0) = 1$ on $K_V$. -/
theorem kudla_hyperspecial_beta_eq_one (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {S
    : MetaplecticSplitting d} (hS : IsUnramifiedSplitting p S) {m : ℕ} {H : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0)} {k : (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hk : k ∈
    hyperspecialUnitary p d hd H) : S.detChar (Units.map Matrix.detMonoidHom k) = 1 ∧
    localSplittingBeta S k 0 = 1 := by
  have hdet := det_integral_hyperspecialUnitary p hd hk
  let udet : (QuadraticAlgebra ℚ d 0)ˣ := Units.map Matrix.detMonoidHom k
  have hchar : S.detChar udet = 1 := hS.2 udet hdet.1 hdet.2
  refine ⟨hchar, ?_⟩
  dsimp only [localSplittingBeta]
  rw [pow_zero, one_mul]
  exact hchar
/-- **Kudla Proposition 5.3 (Part 2)**: triviality $c_{L_X}(k_1, k_2) = 1$ of the cocycle. -/
theorem kudla_hyperspecial_cocycle_one (p : ℕ) [Fact p.Prime] {d : ℚ} {S : MetaplecticSplitting d}
    (hS : IsUnramifiedSplitting p S) {m : ℕ} (k₁ k₂ : (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d
    0))ˣ) : latticeCocycle S k₁ k₂ 0 0 0 = 1 := by
  dsimp only [latticeCocycle, localSplittingBeta]
  rw [hS.1, one_pow, one_mul, one_mul, one_mul, map_mul, map_mul, mul_inv_cancel]
/-- **Kudla Proposition 5.3 (Part 3)**: $K_V \times K_W$ fixes $\varphi_0$ with scalar $+1$. -/
theorem kudla_hyperspecial_fixes_phi (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {S :
    MetaplecticSplitting d} (hS : IsUnramifiedSplitting p S) {m n : ℕ} {HV : Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0)} {HW : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0)} {kV : (Matrix
    (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hkV : kV ∈ hyperspecialUnitary p d hd HV) {kW :
    (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ} (hkW : kW ∈ hyperspecialUnitary p d hd HW)
    (X : Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0)) : splitWeilAction S 0 0 kV kW
    (latticeIndicator p) X = latticeIndicator p X := by
  have hbV := (kudla_hyperspecial_beta_eq_one p hd hS hkV).2
  have hbW := (kudla_hyperspecial_beta_eq_one p hd hS hkW).2
  dsimp only [splitWeilAction]
  rw [hbV, hbW, inv_one, mul_one, Units.val_one, one_mul,
    latticeIndicator_inv_mul_mul p hd hkV hkW X]

/-! ### Normalized spherical Siegel--Weil sections, ground instances, and sharpness -/
/-- Iwasawa decomposition triple $(B, a_L, (k_V, k_W))$ over `QuadraticAlgebra ℚ d 0`. -/
structure IwasawaTriple (d : ℚ) (m n : ℕ) where
  /-- Hermitian matrix $B$ parameterizing the Siegel unipotent radical element $n(B)$. -/
  unipotentSym : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0)
  /-- Invertible Siegel Levi factor $a_L \in \mathrm{GL}_n(E)$. -/
  leviFactor : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ
  /-- Left dual-pair compact factor $k_V \in \mathrm{GL}_m(E)$. -/
  leftCompact : (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ
  /-- Right dual-pair compact factor $k_W \in \mathrm{GL}_n(E)$. -/
  rightCompact : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ
/-- Extensionality for `IwasawaTriple`. -/
@[scoped ext] theorem iwasawaTriple_ext {d : ℚ} {m n : ℕ} {T₁ T₂ : IwasawaTriple d m n} (hu :
    T₁.unipotentSym = T₂.unipotentSym) (hl : T₁.leviFactor = T₂.leviFactor) (hcV : T₁.leftCompact =
    T₂.leftCompact) (hcW : T₁.rightCompact = T₂.rightCompact) : T₁ = T₂ := by
  cases T₁
  cases T₂
  congr
/-- Hyperspecial admissibility of $(B, a_L, k_V, k_W)$: $B^H = B$, $k_V \in K_V$, $k_W \in K_W$. -/
def IsHyperspecialIwasawa (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d) {m n : ℕ} (HV :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)) (HW : Matrix (Fin n) (Fin n) (QuadraticAlgebra
    ℚ d 0)) (T : IwasawaTriple d m n) : Prop :=
  T.unipotentSym.IsHermitian ∧
    T.leftCompact ∈ hyperspecialUnitary p d hd HV ∧
    T.rightCompact ∈ hyperspecialUnitary p d hd HW
/-- Right translation of an Iwasawa triple by a compact pair $(k_V', k_W')$. -/
def mulCompactIwasawa {d : ℚ} {m n : ℕ} (T : IwasawaTriple d m n) (kV : (Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ) (kW : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ) :
    IwasawaTriple d m n where
  unipotentSym := T.unipotentSym
  leviFactor := T.leviFactor
  leftCompact := T.leftCompact * kV
  rightCompact := T.rightCompact * kW
/-- Pure compact Iwasawa triple $(0, 1, k_V, k_W)$. -/
def compactIwasawa {d : ℚ} {m n : ℕ} (kV : (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ) (kW
    : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ) : IwasawaTriple d m n where
  unipotentSym := 0
  leviFactor := 1
  leftCompact := kV
  rightCompact := kW
/-- Diagonal invertible matrix unit in $\mathrm{GL}_n(E)$ from mutually inverse diagonal vectors.
-/
def diagonalUnit {d : ℚ} {n : ℕ} (v w : Fin n → QuadraticAlgebra ℚ d 0) (hvw : ∀ i, v i * w i = 1)
    : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ where
  val := Matrix.diagonal v
  inv := Matrix.diagonal w
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact hvw i
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    rw [mul_comm]
    exact hvw i
/-- Determinant of `diagonalUnit` equals the product of its diagonal entries. -/
theorem det_diagonalUnit {d : ℚ} {n : ℕ} (v w : Fin n → QuadraticAlgebra ℚ d 0) (hvw : ∀ i, v i * w
    i = 1) : (diagonalUnit v w hvw).val.det = ∏ i, v i := Matrix.det_diagonal
/-- Scalar prime-power Levi matrix $p^r \cdot I_n \in \mathrm{GL}_n(E)$ for $r \in \mathbb{Z}$. -/
def scalarPrimePow (p : ℕ) [hp : Fact p.Prime] (d : ℚ) (n : ℕ) (r : ℤ) : (Matrix (Fin n) (Fin n)
    (QuadraticAlgebra ℚ d 0))ˣ :=
  Units.map (Matrix.scalar (Fin n)).toMonoidHom
    (Units.map (algebraMap ℚ (QuadraticAlgebra ℚ d 0)).toMonoidHom
      ((Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ^ r))
/-- Determinant of the scalar prime-power Levi matrix $p^r \cdot I_n$ equals $(p^r)^n$. -/
theorem det_scalarPrimePow (p : ℕ) [Fact p.Prime] (d : ℚ) (n : ℕ) (r : ℤ) : (scalarPrimePow p d n
    r).val.det = algebraMap ℚ (QuadraticAlgebra ℚ d 0) (((p : ℚ) ^ r) ^ n) := by
  dsimp only [scalarPrimePow]
  rw [Units.coe_map, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, map_pow]
/-- Levi-scaled compact Iwasawa triple $m(p^r I_n) \cdot (k_V, k_W)$ for $r \in \mathbb{Z}$. -/
def leviIwasawa (p : ℕ) [Fact p.Prime] {d : ℚ} {m n : ℕ} (r : ℤ) (kV : (Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ) (kW : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ) :
    IwasawaTriple d m n where
  unipotentSym := 0
  leviFactor := scalarPrimePow p d n r
  leftCompact := kV
  rightCompact := kW
/-- Critical Siegel--Weil center point $s_0 = (m - n) / 2 \in \mathbb{C}$. -/
def siegelWeilCenter (m n : ℕ) : ℂ := ((m : ℂ) - (n : ℂ)) / 2
/-- Siegel--Weil section $f_\varphi(T, s)$ associated to an Iwasawa triple $T$. -/
def siegelWeilSection (p : ℕ) [Fact p.Prime] {d : ℚ} (S : MetaplecticSplitting d) {m n : ℕ} (s₀ :
    ℂ) (φ : Matrix (Fin m) (Fin n) (QuadraticAlgebra ℚ d 0) → ℂ) (T : IwasawaTriple d m n) (s : ℂ)
    : ℂ :=
  ((S.detChar (Units.map Matrix.detMonoidHom T.leviFactor) : ℂˣ) : ℂ) *
    (p : ℂ) ^ (-(s + s₀) * (halfNormOrd p (Units.map Matrix.detMonoidHom T.leviFactor) : ℂ)) *
    splitWeilAction S 0 0 T.leftCompact T.rightCompact φ 0
private theorem cpow_mul_natCast {x : ℂ} (hx : x ≠ 0) (y : ℂ) (k : ℕ) : x ^ (y * (k : ℂ)) = (x ^ y)
    ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hexp : y * ((k + 1 : ℕ) : ℂ) = y * (k : ℂ) + y := by
        push_cast
        ring
      rw [hexp, Complex.cpow_add _ _ hx, ih, pow_succ]
private theorem cpow_mul_intCast {x : ℂ} (hx : x ≠ 0) (y : ℂ) (r : ℤ) : x ^ (y * (r : ℂ)) = (x ^ y)
    ^ r := by
  cases r with
  | ofNat k => simpa using cpow_mul_natCast hx y k
  | negSucc k =>
      have hexp : y * (Int.negSucc k : ℂ) = -(y * ((k + 1 : ℕ) : ℂ)) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [hexp, Complex.cpow_neg, cpow_mul_natCast hx y (k + 1), zpow_negSucc]
/-- **Spherical Section Right-$K$-Invariance**: for $\varphi_0 = \mathbf{1}_{L_X}$,
$f_{\varphi_0}(T \cdot k', s) = f_{\varphi_0}(T, s)$ for all $k' \in K_V \times K_W$. -/
theorem siegelWeilSection_right_compact (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d)
    {S : MetaplecticSplitting d} (hS : IsUnramifiedSplitting p S) {m n : ℕ} {HV : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra ℚ d 0)} {HW : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0)} {T :
    IwasawaTriple d m n} (hT : IsHyperspecialIwasawa p hd HV HW T) {kV : (Matrix (Fin m) (Fin m)
    (QuadraticAlgebra ℚ d 0))ˣ} (hkV : kV ∈ hyperspecialUnitary p d hd HV) {kW : (Matrix (Fin n)
    (Fin n) (QuadraticAlgebra ℚ d 0))ˣ} (hkW : kW ∈ hyperspecialUnitary p d hd HW) (s₀ s : ℂ) :
    siegelWeilSection p S s₀ (latticeIndicator p) (mulCompactIwasawa T kV kW) s = siegelWeilSection
    p S s₀ (latticeIndicator p) T s := by
  have hc1 := kudla_hyperspecial_fixes_phi p hd hS
    ((hyperspecialUnitary p d hd HV).mul_mem hT.2.1 hkV)
    ((hyperspecialUnitary p d hd HW).mul_mem hT.2.2 hkW) 0
  have hc2 := kudla_hyperspecial_fixes_phi p hd hS hT.2.1 hT.2.2 0
  dsimp only [siegelWeilSection, mulCompactIwasawa]
  rw [hc1, hc2]
/-- **Spherical Section Normalization**: $f_{\varphi_0}(k, s) = 1$ on $K_V \times K_W$. -/
theorem siegelWeilSection_spherical_one (p : ℕ) [Fact p.Prime] {d : ℚ} (hd : IsPadicIntegral p d)
    {S : MetaplecticSplitting d} (hS : IsUnramifiedSplitting p S) {m n : ℕ} {HV : Matrix (Fin m)
    (Fin m) (QuadraticAlgebra ℚ d 0)} {HW : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0)} {kV :
    (Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hkV : kV ∈ hyperspecialUnitary p d hd HV)
    {kW : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ} (hkW : kW ∈ hyperspecialUnitary p d
    hd HW) (s₀ s : ℂ) : siegelWeilSection p S s₀ (latticeIndicator p) (compactIwasawa kV kW) s = 1
    := by
  have hc := kudla_hyperspecial_fixes_phi p hd hS hkV hkW 0
  dsimp only [siegelWeilSection, compactIwasawa]
  rw [map_one, map_one, Units.val_one, one_mul, hc, latticeIndicator_zero, mul_one]
  have hz : halfNormOrd p (1 : (QuadraticAlgebra ℚ d 0)ˣ) = 0 := by simp [halfNormOrd]
  rw [hz]
  simp
/-- **Levi Iwasawa Power Law**: $f_{\varphi_0}(m(p^r I_n)k, s) = (-1)^{nr}(p^{-(s+s_0)})^{nr}$. -/
theorem siegelWeilSection_levi_scaling (p : ℕ) [Fact p.Prime] {d : ℚ} (hinert : IsInertPrime p d)
    {S : MetaplecticSplitting d} (hS : IsUnramifiedSplitting p S) (hchar : S.detChar =
    inertSplittingChar p hinert) {m n : ℕ} {HV : Matrix (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0)}
    {HW : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0)} {hd : IsPadicIntegral p d} {kV : (Matrix
    (Fin m) (Fin m) (QuadraticAlgebra ℚ d 0))ˣ} (hkV : kV ∈ hyperspecialUnitary p d hd HV) {kW :
    (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ d 0))ˣ} (hkW : kW ∈ hyperspecialUnitary p d hd HW)
    (r : ℤ) (s₀ s : ℂ) : siegelWeilSection p S s₀ (latticeIndicator p) (leviIwasawa p r kV kW) s =
    (-1 : ℂ) ^ ((n : ℤ) * r) * ((p : ℂ) ^ (-(s + s₀))) ^ ((n : ℤ) * r) := by
  have hp3 : 3 ≤ p := hinert.1
  have hp_nat_ne : p ≠ 0 := by omega
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_nat_ne
  have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_nat_ne
  have hc := kudla_hyperspecial_fixes_phi p hd hS hkV hkW 0
  let uA : (QuadraticAlgebra ℚ d 0)ˣ := Units.map Matrix.detMonoidHom (scalarPrimePow p d n r)
  have huA_val : (uA : QuadraticAlgebra ℚ d 0) =
      algebraMap ℚ (QuadraticAlgebra ℚ d 0) (((p : ℚ) ^ r) ^ n) := det_scalarPrimePow p d n r
  have hhalf : halfNormOrd p uA = (n : ℤ) * r := by
    dsimp only [halfNormOrd]
    rw [huA_val, QuadraticAlgebra.norm_algebraMap, ordPrimeRat_pow p (pow_ne_zero n (zpow_ne_zero r
      hp_q_ne)) 2, ordPrimeRat_pow p (zpow_ne_zero r hp_q_ne) n, ordPrimeRat_zpow p hp_q_ne r,
      ordPrimeRat_prime_cast p, mul_one]
    omega
  have hdet_char : ((S.detChar uA : ℂˣ) : ℂ) = (-1 : ℂ) ^ ((n : ℤ) * r) := by
    rw [hchar]
    change (((-1 : ℂˣ) ^ halfNormOrd p uA : ℂˣ) : ℂ) = (-1 : ℂ) ^ ((n : ℤ) * r)
    rw [hhalf, Units.val_zpow_eq_zpow_val]
    rfl
  dsimp only [siegelWeilSection, leviIwasawa]
  change ((S.detChar uA : ℂˣ) : ℂ) * (p : ℂ) ^ (-(s + s₀) * (halfNormOrd p uA : ℂ)) *
      splitWeilAction S 0 0 kV kW (latticeIndicator p) 0 = _
  rw [hdet_char, hhalf, hc, latticeIndicator_zero, mul_one, cpow_mul_intCast hp_ne]

/-! ### Ground instances at $p = 3$ (rank $2$) and $p = 7$ (rank $3$) over $\mathbb{Q}(i)$ -/
private theorem isHermitian_add_conjTranspose {d : ℚ} {n : ℕ} (M : Matrix (Fin n) (Fin n)
    (QuadraticAlgebra ℚ d 0)) : (M + Mᴴ).IsHermitian := by
  change (M + Mᴴ)ᴴ = M + Mᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
/-- The four Gaussian fourth roots of unity $\{1, i, -1, -i\} \subset \mathbb{Z}[i]^\times$. -/
def fourthRootGaussian : Fin 4 → QuadraticAlgebra ℚ (-1) 0
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨3, _⟩ => ⟨0, -1⟩
/-- Every $\zeta \in \{\pm 1, \pm i\}$ satisfies $\zeta \bar{\zeta} = 1$. -/
theorem fourthRootGaussian_mul_star (c : Fin 4) : fourthRootGaussian c * star (fourthRootGaussian
    c) = 1 := by
  fin_cases c
  · simp [fourthRootGaussian]
  · refine congr_arg₂ QuadraticAlgebra.mk ?_ ?_
    · dsimp [fourthRootGaussian, Star.star]
      norm_num
    · dsimp [fourthRootGaussian, Star.star]
      norm_num
  · simp [fourthRootGaussian]
  · refine congr_arg₂ QuadraticAlgebra.mk ?_ ?_
    · dsimp [fourthRootGaussian, Star.star]
      norm_num
    · dsimp [fourthRootGaussian, Star.star]
      norm_num
/-- Diagonal unitary matrix in $\mathrm{GL}_n(\mathbb{Q}(i))$ with entries in $\{\pm 1, \pm i\}$. -/
def phaseUnitaryUnit {n : ℕ} (idx : Fin n → Fin 4) : (Matrix (Fin n) (Fin n) (QuadraticAlgebra ℚ
    (-1) 0))ˣ :=
  diagonalUnit (fun i => fourthRootGaussian (idx i)) (fun i => star (fourthRootGaussian (idx i)))
    (fun i => fourthRootGaussian_mul_star (idx i))
/-- Every diagonal fourth-root-of-unity matrix lies in the hyperspecial unitary group $U(I_n)$. -/
theorem phaseUnitary_mem_hyperspecial (p : ℕ) [Fact p.Prime] (hd : IsPadicIntegral p (-1)) {n : ℕ}
    (idx : Fin n → Fin 4) : phaseUnitaryUnit idx ∈ hyperspecialUnitary p (-1) hd 1 := by
  have hint : ∀ c : Fin 4, IsQuadIntegral p (fourthRootGaussian c) := by
    intro c
    fin_cases c
    · exact ⟨isPadicIntegral_intCast p 1, isPadicIntegral_intCast p 0⟩
    · exact ⟨isPadicIntegral_intCast p 0, isPadicIntegral_intCast p 1⟩
    · exact ⟨isPadicIntegral_intCast p (-1), isPadicIntegral_intCast p 0⟩
    · exact ⟨isPadicIntegral_intCast p 0, isPadicIntegral_intCast p (-1)⟩
  refine ⟨?_, ?_, ?_⟩
  · change (Matrix.diagonal fun i => fourthRootGaussian (idx i))ᴴ * 1 *
        Matrix.diagonal (fun i => fourthRootGaussian (idx i)) = 1
    rw [Matrix.mul_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    rw [mul_comm]
    exact fourthRootGaussian_mul_star (idx i)
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · simpa [phaseUnitaryUnit, diagonalUnit] using hint (idx i)
    · simp [phaseUnitaryUnit, diagonalUnit, Matrix.diagonal_apply_ne _ hij]
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · simpa [phaseUnitaryUnit, diagonalUnit] using isQuadIntegral_star p (hint (idx i))
    · simp [phaseUnitaryUnit, diagonalUnit, Matrix.diagonal_apply_ne _ hij]
/-- Closed ground producer 1 for `MetaplecticSplitting (-1)` at inert prime $p = 3$. -/
def splittingGaussianThree : MetaplecticSplitting (-1) where
  weilIndex := Units.mk0 Complex.I Complex.I_ne_zero
  hasseInverse := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  detChar := inertSplittingChar 3 isInertPrime_three_neg_one
/-- Closed ground producer 2 for `MetaplecticSplitting (-1)` at inert prime $p = 7$. -/
def splittingGaussianSeven : MetaplecticSplitting (-1) where
  weilIndex := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  hasseInverse := Units.mk0 Complex.I Complex.I_ne_zero
  detChar := inertSplittingChar 7 isInertPrime_seven_neg_one
/-- Ground evaluation exercising all fields of `splittingGaussianThree` and unramifiedness. -/
theorem splittingGaussianThree_eval : (splittingGaussianThree.weilIndex : ℂ) = Complex.I ∧
    (splittingGaussianThree.hasseInverse : ℂ) = -Complex.I ∧ splittingGaussianThree.detChar
    (Units.map (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)).toMonoidHom (Units.mk0 3 (by norm_num)))
    = -1 ∧ IsUnramifiedSplitting 3 splittingGaussianThree := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only [splittingGaussianThree]
    rw [inertSplittingChar_algebraMap]
    exact unramifiedQuadChar_prime 3
  · refine ⟨Units.ext (by simp [splittingGaussianThree, Complex.I_mul_I]), fun u hu hu_inv =>
      inertSplittingChar_of_integral 3 isInertPrime_three_neg_one hu hu_inv⟩
/-- Ground evaluation exercising all fields of `splittingGaussianSeven` and unramifiedness. -/
theorem splittingGaussianSeven_eval : (splittingGaussianSeven.weilIndex : ℂ) = -Complex.I ∧
    (splittingGaussianSeven.hasseInverse : ℂ) = Complex.I ∧ splittingGaussianSeven.detChar
    (Units.map (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)).toMonoidHom (Units.mk0 7 (by norm_num)))
    = -1 ∧ IsUnramifiedSplitting 7 splittingGaussianSeven := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only [splittingGaussianSeven]
    rw [inertSplittingChar_algebraMap]
    exact unramifiedQuadChar_prime 7
  · refine ⟨Units.ext (by simp [splittingGaussianSeven, Complex.I_mul_I]), fun u hu hu_inv =>
      inertSplittingChar_of_integral 7 isInertPrime_seven_neg_one hu hu_inv⟩
/-- Non-degeneracy: the two ground `MetaplecticSplitting` producers are distinct. -/
theorem splittingGaussian_distinct : splittingGaussianThree ≠ splittingGaussianSeven := by
  intro heq
  have hw := congrArg (fun S => (S.weilIndex : ℂ)) heq
  dsimp only [splittingGaussianThree, splittingGaussianSeven] at hw
  simp only [Units.val_mk0] at hw
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := two_mul Complex.I
      _ = -Complex.I + Complex.I := by nth_rw 1 [hw]
      _ = 0 := neg_add_cancel Complex.I
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2
/-- Closed ground producer 1 for `IwasawaTriple` in rank $2$ at $p = 3$ over $\mathbb{Q}(i)$. -/
def iwasawaGaussianRankTwo : IwasawaTriple (-1) 2 2 where
  unipotentSym :=
    Matrix.of ![![(⟨1, 0⟩ : QuadraticAlgebra ℚ (-1) 0), ⟨0, 1⟩], ![0, ⟨3, 0⟩]] +
      (Matrix.of ![![(⟨1, 0⟩ : QuadraticAlgebra ℚ (-1) 0), ⟨0, 1⟩], ![0, ⟨3, 0⟩]])ᴴ
  leviFactor := scalarPrimePow 3 (-1) 2 1
  leftCompact := phaseUnitaryUnit ![1, 0]
  rightCompact := phaseUnitaryUnit ![1, 2]
/-- Closed ground producer 2 for `IwasawaTriple` in rank $3$ at $p = 7$ over $\mathbb{Q}(i)$. -/
def iwasawaGaussianRankThree : IwasawaTriple (-1) 3 3 where
  unipotentSym :=
    Matrix.of ![![(⟨1, 0⟩ : QuadraticAlgebra ℚ (-1) 0), ⟨0, 2⟩, 0], ![0, ⟨2, 0⟩, ⟨3, 0⟩],
      ![0, 0, ⟨-1, 0⟩]] +
    (Matrix.of ![![(⟨1, 0⟩ : QuadraticAlgebra ℚ (-1) 0), ⟨0, 2⟩, 0], ![0, ⟨2, 0⟩, ⟨3, 0⟩],
      ![0, 0, ⟨-1, 0⟩]])ᴴ
  leviFactor := scalarPrimePow 7 (-1) 3 1
  leftCompact := phaseUnitaryUnit ![1, 2, 0]
  rightCompact := phaseUnitaryUnit ![3, 0, 2]
/-- Ground field evaluation and hyperspecial admissibility of `iwasawaGaussianRankTwo`. -/
theorem iwasawaGaussianRankTwo_fields : iwasawaGaussianRankTwo.unipotentSym 0 1 = ⟨0, 1⟩ ∧
    iwasawaGaussianRankTwo.leviFactor.val.det = ⟨9, 0⟩ ∧ iwasawaGaussianRankTwo.leftCompact.val 1 1
    ≠ iwasawaGaussianRankTwo.rightCompact.val 1 1 ∧ IsHyperspecialIwasawa 3 (isPadicIntegral_neg 3
    (isPadicIntegral_one 3)) 1 1 iwasawaGaussianRankTwo := by
  refine ⟨?_, ?_, ?_, isHermitian_add_conjTranspose _,
    phaseUnitary_mem_hyperspecial 3 _ ![1, 0], phaseUnitary_mem_hyperspecial 3 _ ![1, 2]⟩
  · dsimp only [iwasawaGaussianRankTwo]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · dsimp only [iwasawaGaussianRankTwo]
    rw [det_scalarPrimePow]
    exact QuadraticAlgebra.ext (by norm_num) (by norm_num)
  · intro heq
    have hre := congrArg QuadraticAlgebra.re heq
    change (1 : ℚ) = -1 at hre
    norm_num at hre
/-- Ground Siegel--Weil section evaluation: $f_{\varphi_0}(T_2, 1) = 1 / 9$. -/
theorem iwasawaGaussianRankTwo_section : siegelWeilCenter 2 2 = 0 ∧ siegelWeilSection 3
    splittingGaussianThree (siegelWeilCenter 2 2) (latticeIndicator 3) iwasawaGaussianRankTwo 1 =
    (1 / 9 : ℂ) := by
  have hcenter : siegelWeilCenter 2 2 = 0 := by
    dsimp only [siegelWeilCenter]
    norm_num
  refine ⟨hcenter, ?_⟩
  have hfields := iwasawaGaussianRankTwo_fields
  have hS := splittingGaussianThree_eval.2.2.2
  have hlevi_eq := siegelWeilSection_levi_scaling 3 isInertPrime_three_neg_one hS rfl
    hfields.2.2.2.2.1 hfields.2.2.2.2.2 1 0 1
  have hsame : siegelWeilSection 3 splittingGaussianThree 0 (latticeIndicator 3)
      iwasawaGaussianRankTwo 1 = siegelWeilSection 3 splittingGaussianThree 0 (latticeIndicator 3)
      (leviIwasawa 3 1 iwasawaGaussianRankTwo.leftCompact iwasawaGaussianRankTwo.rightCompact) 1 :=
    rfl
  rw [hcenter, hsame, hlevi_eq]
  simp only [add_zero, Complex.cpow_neg_one]
  norm_num
/-- Ground field evaluation and hyperspecial admissibility of `iwasawaGaussianRankThree`. -/
theorem iwasawaGaussianRankThree_fields : iwasawaGaussianRankThree.unipotentSym 0 1 = ⟨0, 2⟩ ∧
    iwasawaGaussianRankThree.leviFactor.val.det = ⟨343, 0⟩ ∧
    iwasawaGaussianRankThree.leftCompact.val 0 0 ≠ iwasawaGaussianRankThree.rightCompact.val 0 0 ∧
    IsHyperspecialIwasawa 7 (isPadicIntegral_neg 7 (isPadicIntegral_one 7)) 1 1
    iwasawaGaussianRankThree := by
  refine ⟨?_, ?_, ?_, isHermitian_add_conjTranspose _,
    phaseUnitary_mem_hyperspecial 7 _ ![1, 2, 0], phaseUnitary_mem_hyperspecial 7 _ ![3, 0, 2]⟩
  · dsimp only [iwasawaGaussianRankThree]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  · dsimp only [iwasawaGaussianRankThree]
    rw [det_scalarPrimePow]
    exact QuadraticAlgebra.ext (by norm_num) (by norm_num)
  · intro heq
    have him := congrArg QuadraticAlgebra.im heq
    change (1 : ℚ) = -1 at him
    norm_num at him
/-- Ground Siegel--Weil section evaluation: $f_{\varphi_0}(T_3, 1) = -1 / 343$. -/
theorem iwasawaGaussianRankThree_section : siegelWeilCenter 3 3 = 0 ∧ siegelWeilSection 7
    splittingGaussianSeven (siegelWeilCenter 3 3) (latticeIndicator 7) iwasawaGaussianRankThree 1 =
    -(1 / 343 : ℂ) := by
  have hcenter : siegelWeilCenter 3 3 = 0 := by
    dsimp only [siegelWeilCenter]
    norm_num
  refine ⟨hcenter, ?_⟩
  have hfields := iwasawaGaussianRankThree_fields
  have hS := splittingGaussianSeven_eval.2.2.2
  have hlevi_eq := siegelWeilSection_levi_scaling 7 isInertPrime_seven_neg_one hS rfl
    hfields.2.2.2.2.1 hfields.2.2.2.2.2 1 0 1
  have hsame : siegelWeilSection 7 splittingGaussianSeven 0 (latticeIndicator 7)
      iwasawaGaussianRankThree 1 = siegelWeilSection 7 splittingGaussianSeven 0 (latticeIndicator 7)
      (leviIwasawa 7 1 iwasawaGaussianRankThree.leftCompact
        iwasawaGaussianRankThree.rightCompact) 1 := rfl
  rw [hcenter, hsame, hlevi_eq]
  simp only [add_zero, Complex.cpow_neg_one]
  norm_num

/-! ### Sharpness counterexamples -/
/-- Split $3$-unimodular Hermitian Gram matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def splitHermitianGramTwo : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0) :=
  Matrix.of ![![⟨0, 0⟩, ⟨1, 0⟩], ![⟨1, 0⟩, ⟨0, 0⟩]]
/-- Non-integral parahoric dilation $\mathrm{diag}(1/3, 3) \in \mathrm{SL}_2(\mathbb{Q}(i))$. -/
def parahoricDilationThree : (Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0))ˣ :=
  diagonalUnit
    (fun i => if i = 0 then ⟨1 / 3, 0⟩ else ⟨3, 0⟩)
    (fun i => if i = 0 then ⟨3, 0⟩ else ⟨1 / 3, 0⟩)
    (by
      intro i
      by_cases hi : i = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi)]
        exact congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_right_of_eq_false _ _ (eq_false hi)]
        exact congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num))
/-- **Sharpness Counterexample 1**: $\mathrm{diag}(1/3, 3)$ moves $L_X$ so $\varphi_0(g I_2) = 0$.
-/
theorem parahoricDilation_moves_lattice : parahoricDilationThree.valᴴ * splitHermitianGramTwo *
    parahoricDilationThree.val = splitHermitianGramTwo ∧
    (parahoricDilationThree : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)).det = 1 ∧
    latticeIndicator 3 (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) = 1 ∧
    latticeIndicator 3 (parahoricDilationThree.val * 1) = 0 := by
  have h0 : ((0 : Fin 2) = 0) = True := eq_true rfl
  have h1 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
  refine ⟨?_, ?_, latticeIndicator_one_mat 3 (-1) 2, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i
    · fin_cases j
      · simp only [parahoricDilationThree, diagonalUnit, splitHermitianGramTwo, Matrix.mul_apply,
          Fin.sum_univ_two]
        exact QuadraticAlgebra.ext (by simp) (by simp)
      · simp only [parahoricDilationThree, diagonalUnit, splitHermitianGramTwo, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
        refine QuadraticAlgebra.ext ?_ ?_
        · suffices h : (3 : ℚ)⁻¹ * (3 : QuadraticAlgebra ℚ (-1) 0).re =
              (1 : QuadraticAlgebra ℚ (-1) 0).re by simpa using h
          change (3 : ℚ)⁻¹ * 3 = 1
          norm_num
        · suffices h : (3 : ℚ)⁻¹ * (3 : QuadraticAlgebra ℚ (-1) 0).im =
              (1 : QuadraticAlgebra ℚ (-1) 0).im by simpa using h
          change (3 : ℚ)⁻¹ * 0 = 0
          norm_num
    · fin_cases j
      · simp only [parahoricDilationThree, diagonalUnit, splitHermitianGramTwo, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
        refine QuadraticAlgebra.ext ?_ ?_
        · suffices h : (3 : QuadraticAlgebra ℚ (-1) 0).re * (3 : ℚ)⁻¹ =
              (1 : QuadraticAlgebra ℚ (-1) 0).re by simpa using h
          change (3 : ℚ) * 3⁻¹ = 1
          norm_num
        · suffices h : (3 : QuadraticAlgebra ℚ (-1) 0).im * (3 : ℚ)⁻¹ =
              (1 : QuadraticAlgebra ℚ (-1) 0).im by simpa using h
          change (0 : ℚ) * 3⁻¹ = 0
          norm_num
      · simp only [parahoricDilationThree, diagonalUnit, splitHermitianGramTwo, Matrix.mul_apply,
          Fin.sum_univ_two]
        exact QuadraticAlgebra.ext (by simp) (by simp)
  · dsimp only [parahoricDilationThree, diagonalUnit]
    rw [Matrix.det_diagonal, Fin.prod_univ_two, ite_eq_left_of_eq_true _ _ h0,
      ite_eq_right_of_eq_false _ _ h1]
    exact congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num)
  · rw [Matrix.mul_one]
    apply latticeIndicator_of_not_integral 3
    intro hint
    have h00 : IsPadicIntegral 3 (parahoricDilationThree.val 0 0).re := (hint 0 0).1
    rw [isPadicIntegral_iff_not_dvd_den] at h00
    change ¬ 3 ∣ (1 / 3 : ℚ).den at h00
    norm_num at h00
/-- Canonical ring embedding $\iota : \mathbb{Q}(i) \hookrightarrow \mathbb{C}$. -/
def gaussianToComplex : QuadraticAlgebra ℚ (-1) 0 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by
    change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I = 1
    simp
  map_mul' z w := by
    change ((z.re * w.re + (-1) * z.im * w.im : ℚ) : ℂ) +
        ((z.re * w.im + z.im * w.re + 0 * z.im * w.im : ℚ) : ℂ) * Complex.I = _
    push_cast
    calc (z.re : ℂ) * (w.re : ℂ) + (-1) * (z.im : ℂ) * (w.im : ℂ) +
          ((z.re : ℂ) * (w.im : ℂ) + (z.im : ℂ) * (w.re : ℂ) + 0 * (z.im : ℂ) * (w.im : ℂ)) *
            Complex.I
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * ((w.re : ℂ) + (w.im : ℂ) * Complex.I) -
            (z.im : ℂ) * (w.im : ℂ) * (Complex.I * Complex.I + 1) := by ring
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by
            rw [Complex.I_mul_I, neg_add_cancel, mul_zero, sub_zero]
  map_zero' := by
    change ((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I = 0
    simp
  map_add' z w := by
    change ((z.re + w.re : ℚ) : ℂ) + ((z.im + w.im : ℚ) : ℂ) * Complex.I = _
    push_cast
    ring
/-- Archimedean Hilbert-90 character $\chi_{\mathrm{ram}}(u) = \iota(u)\iota(\bar{u})^{-1}$. -/
def ramifiedHilbertChar : (QuadraticAlgebra ℚ (-1) 0)ˣ →* ℂˣ where
  toFun u :=
    Units.map gaussianToComplex.toMonoidHom u *
      (Units.map gaussianToComplex.toMonoidHom
        (Units.map (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := -1) (b := 0)).toRingHom.toMonoidHom
          u))⁻¹
  map_one' := by simp
  map_mul' u₁ u₂ := by
    simp only [map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
/-- Imaginary Gaussian unit $i \in \mathbb{Z}[i]^\times$ with inverse $-i$. -/
def gaussianImaginaryUnit : (QuadraticAlgebra ℚ (-1) 0)ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num)
  inv_val := congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num)
/-- Evaluation of `gaussianToComplex` and `ramifiedHilbertChar` at $i \in \mathbb{Z}[i]^\times$. -/
theorem ramifiedHilbertChar_eval : gaussianToComplex (fourthRootGaussian 1) = Complex.I ∧
    ramifiedHilbertChar gaussianImaginaryUnit = -1 := by
  refine ⟨by simp [gaussianToComplex, fourthRootGaussian], ?_⟩
  apply Units.ext
  simp [ramifiedHilbertChar, gaussianToComplex, gaussianImaginaryUnit]
/-- Ramified metaplectic splitting replacing $\chi_3$ by `ramifiedHilbertChar`. -/
def ramifiedGaussianSplitting : MetaplecticSplitting (-1) where
  weilIndex := Units.mk0 Complex.I Complex.I_ne_zero
  hasseInverse := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  detChar := ramifiedHilbertChar
/-- Hyperspecial unitary element $\mathrm{diag}(i, 1) \in U(I_2)(\mathbb{Z}_{(3)}[i])$. -/
def diagImaginaryUnitaryTwo : (Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0))ˣ :=
  phaseUnitaryUnit ![1, 0]
/-- **Sharpness Counterexample 2**: ramified $\chi_{\mathrm{ram}}$ gives $\beta(k_V, 0) = -1$. -/
theorem ramifiedSplitting_breaks_fixity : diagImaginaryUnitaryTwo ∈ hyperspecialUnitary 3 (-1)
    (isPadicIntegral_neg 3 (isPadicIntegral_one 3)) 1 ∧ localSplittingBeta
    ramifiedGaussianSplitting diagImaginaryUnitaryTwo 0 = -1 ∧ splitWeilAction
    ramifiedGaussianSplitting 0 0 diagImaginaryUnitaryTwo (1 : (Matrix (Fin 2) (Fin 2)
    (QuadraticAlgebra ℚ (-1) 0))ˣ) (latticeIndicator 3) 0 = -1 := by
  have hkV : diagImaginaryUnitaryTwo ∈
      hyperspecialUnitary 3 (-1) (isPadicIntegral_neg 3 (isPadicIntegral_one 3)) 1 :=
    phaseUnitary_mem_hyperspecial 3 _ ![1, 0]
  have hbeta : localSplittingBeta ramifiedGaussianSplitting diagImaginaryUnitaryTwo 0 = -1 := by
    dsimp only [localSplittingBeta, ramifiedGaussianSplitting]
    rw [pow_zero, one_mul]
    have hdet_eq :
        Units.map Matrix.detMonoidHom diagImaginaryUnitaryTwo = gaussianImaginaryUnit := by
      apply Units.ext
      dsimp only [diagImaginaryUnitaryTwo, phaseUnitaryUnit, diagonalUnit, gaussianImaginaryUnit]
      rw [Units.coe_map]
      change (Matrix.diagonal fun i : Fin 2 => fourthRootGaussian (![1, 0] i)).det = ⟨0, 1⟩
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      simp [fourthRootGaussian]
    rw [hdet_eq]
    exact ramifiedHilbertChar_eval.2
  refine ⟨hkV, hbeta, ?_⟩
  dsimp only [splitWeilAction]
  have hb1 : localSplittingBeta ramifiedGaussianSplitting
      (1 : (Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0))ˣ) 0 = 1 := by
    dsimp only [localSplittingBeta]
    rw [pow_zero, one_mul, map_one, map_one]
  rw [hbeta, hb1, inv_one, mul_one]
  simp [latticeIndicator_zero]
/-- Corollary of Counterexample 2: `ramifiedGaussianSplitting` violates `IsUnramifiedSplitting`. -/
theorem not_unramified_ramifiedSplitting : ¬ IsUnramifiedSplitting 3 ramifiedGaussianSplitting := by
  intro hunr
  have hfix := ramifiedSplitting_breaks_fixity
  have hb_one := (kudla_hyperspecial_beta_eq_one 3
    (isPadicIntegral_neg 3 (isPadicIntegral_one 3)) hunr hfix.1).2
  rw [hfix.2.1] at hb_one
  have hval : ((-1 : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ) := congrArg Units.val hb_one
  norm_num at hval
/-- Gaussian unit $1 + i \in \mathbb{Q}(i)^\times$ with inverse $(1 - i)/2$. -/
def gaussianOnePlusI : (QuadraticAlgebra ℚ (-1) 0)ˣ where
  val := ⟨1, 1⟩
  inv := ⟨1 / 2, -(1 / 2)⟩
  val_inv := congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num)
  inv_val := congr_arg₂ QuadraticAlgebra.mk (by norm_num) (by norm_num)
/-- **Sharpness Counterexample 3**: at ramified $p = 2$, $v_2(N(1 + i)) = 1$ is odd. -/
theorem ramified_two_odd_norm_ord : QuadraticAlgebra.norm (gaussianOnePlusI : QuadraticAlgebra ℚ
    (-1) 0) = 2 ∧ ordPrimeRat 2 (QuadraticAlgebra.norm (gaussianOnePlusI : QuadraticAlgebra ℚ (-1)
    0)) = 1 ∧ ¬ Even (ordPrimeRat 2 (QuadraticAlgebra.norm (gaussianOnePlusI : QuadraticAlgebra ℚ
    (-1) 0))) ∧ ¬ IsInertPrime 2 (-1) := by
  have hnorm : QuadraticAlgebra.norm (gaussianOnePlusI : QuadraticAlgebra ℚ (-1) 0) = 2 := by
    rw [QuadraticAlgebra.norm_def]
    dsimp only [gaussianOnePlusI]
    norm_num
  have hord :
      ordPrimeRat 2 (QuadraticAlgebra.norm (gaussianOnePlusI : QuadraticAlgebra ℚ (-1) 0)) = 1 := by
    rw [hnorm]
    exact ordPrimeRat_prime_cast 2
  refine ⟨hnorm, hord, ?_, ?_⟩
  · rw [hord]
    decide
  · intro hinert
    have hev := even_ord_norm_of_isInertPrime 2 hinert gaussianOnePlusI
    rw [hord] at hev
    exact absurd hev (by decide)
end
end RepresentationTheory.WeilRepresentation.HyperspecialSplit

end
