module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Pro-$p$ Tower Moduli, Kato Smoothing Multipliers, and Betti Parity Projectors

Algebraic foundations for cyclotomic pro-$p$ tower levels $M = N p^n$ ($N \ge 1$, prime
$p \nmid N$, $n \ge 1$), Kato's auxiliary $(c, d)$-smoothing twist factors, Stickelberger
distribution cocycles, and Betti complex-conjugation parity projectors across critical twists
$1 \le r \le k - 1$ ($k \ge 2$):

1. **Pro-$p$ cyclotomic tower moduli**: `TowerModulus`, composite modulus $M = N p^n$, tower step
   $n \mapsto n + 1$, coprimality $\gcd(N, p^n) = 1$, and divisibility invariants.
2. **Auxiliary $(c, d)$-smoothing twist multipliers**: `smoothingFactor`,
   `katoSmoothingMultiplier`, `smoothing_exponent_sum`, critical reflection symmetry
   $r \mapsto k - r$, factored Euler
   expansion, Stickelberger distribution cocycle, strict interior nonvanishing ($2 \le r \le k
   - 2$),
   and exact endpoint nonvanishing criteria at $r \in \{1, k - 1\}$.
3. **Critical parity signs and Betti parity projectors**: `criticalParitySign`, involutive square
   law, even/odd character evaluations, `parityProjector`, idempotence, orthogonality,
   completeness, fixed-eigenspace characterization, and `criticalParityProjector`.
4. **Concrete producers and sharpness counterexamples**: closed ground `TowerModulus` producers at
   $n = 1, 2$ ($M = 15, 75$), primitive quadratic, quartic, and wild mod-$25$ Dirichlet
   characters,
   Betti conjugation on $\mathbb{C}$, critical-endpoint smoothing degeneracy, and
   mismatched-parity
   period annihilation.
-/

@[expose] public section

open Complex
open scoped Real

namespace NumberTheory.KubotaTwistedFactor

/-! ### 1. Pro-$p$ Cyclotomic Tower Moduli $M = N p^n$ ($n \ge 1$) -/

section ProTowerModuli

/-- Pro-$p$ cyclotomic tower modulus $M = N p^n$ with tame level $N \ge 1$, prime $p$ coprime to
$N$, and arbitrary tower exponent $n \ge 1$. -/
structure TowerModulus where
  /-- Tame conductor factor $N \ge 1$ prime to $p$. -/
  tameLevel : ℕ
  /-- Prime $p$ of the $p$-adic tower. -/
  prime : ℕ
  /-- Tower exponent $n \ge 1$. -/
  exponent : ℕ
  /-- Positivity $N \ge 1$ of the tame level. -/
  tameLevel_pos : 1 ≤ tameLevel
  /-- Primality of $p$. -/
  prime_isPrime : prime.Prime
  /-- Coprimality $\gcd(p, N) = 1$ between the tower prime and tame level. -/
  coprime_prime_tame : prime.Coprime tameLevel
  /-- Tower exponent $n \ge 1$ is positive. -/
  exponent_pos : 1 ≤ exponent

/-- Composite pro-level $M = N p^n$ associated to a `TowerModulus`. -/
def TowerModulus.modulus (M : TowerModulus) : ℕ :=
  M.tameLevel * M.prime ^ M.exponent

/-- Unfolding of `TowerModulus.modulus`. -/
@[scoped simp]
theorem TowerModulus.modulus_def (M : TowerModulus) :
    M.modulus = M.tameLevel * M.prime ^ M.exponent :=
  rfl

open scoped TowerModulus

/-- Successor tower level $M' = N p^{n + 1}$ ascending one step in the pro-$p$ tower. -/
def TowerModulus.step (M : TowerModulus) : TowerModulus where
  tameLevel := M.tameLevel
  prime := M.prime
  exponent := M.exponent + 1
  tameLevel_pos := M.tameLevel_pos
  prime_isPrime := M.prime_isPrime
  coprime_prime_tame := M.coprime_prime_tame
  exponent_pos := Nat.le_add_left 1 M.exponent

/-- Modulus identity `(M.step).modulus = M.modulus * M.prime` along a pro-$p$ tower step. -/
theorem TowerModulus.step_modulus (M : TowerModulus) :
    M.step.modulus = M.modulus * M.prime := by
  simp only [TowerModulus.step, TowerModulus.modulus_def, pow_succ]
  ring

/-- Iterated tower shift $M^{(m)} = N p^{n + m}$ ascending $m \ge 0$ steps in the pro-$p$ tower. -/
def TowerModulus.shift (M : TowerModulus) (m : ℕ) : TowerModulus where
  tameLevel := M.tameLevel
  prime := M.prime
  exponent := M.exponent + m
  tameLevel_pos := M.tameLevel_pos
  prime_isPrime := M.prime_isPrime
  coprime_prime_tame := M.coprime_prime_tame
  exponent_pos := le_trans M.exponent_pos (Nat.le_add_right M.exponent m)

/-- Modulus identity `(M.shift m).modulus = M.modulus * M.prime ^ m` across $m$ tower steps. -/
theorem TowerModulus.shift_modulus (M : TowerModulus) (m : ℕ) :
    (M.shift m).modulus = M.modulus * M.prime ^ m := by
  simp only [TowerModulus.shift, TowerModulus.modulus_def, pow_add]
  ring

/-- Divisibility `M.modulus ∣ (M.shift m).modulus` along arbitrary tower transitions. -/
theorem TowerModulus.modulus_dvd_shift_modulus (M : TowerModulus) (m : ℕ) :
    M.modulus ∣ (M.shift m).modulus := by
  rw [M.shift_modulus]
  exact Nat.dvd_mul_right M.modulus (M.prime ^ m)

/-- Strict positivity $0 < N p^n$ of a `TowerModulus`. -/
theorem TowerModulus.modulus_pos (M : TowerModulus) : 0 < M.modulus :=
  Nat.mul_pos M.tameLevel_pos (pow_pos M.prime_isPrime.pos M.exponent)

/-- Nonvanishing $N p^n \neq 0$ of a `TowerModulus`. -/
theorem TowerModulus.modulus_ne_zero (M : TowerModulus) : M.modulus ≠ 0 :=
  M.modulus_pos.ne'

/-- Coprimality $\gcd(N, p^n) = 1$ between the tame level and wild $p$-power factor. -/
theorem TowerModulus.coprime_tame_prime_pow (M : TowerModulus) :
    M.tameLevel.Coprime (M.prime ^ M.exponent) :=
  M.coprime_prime_tame.symm.pow_right M.exponent

/-- Divisibility $N \mid N p^n$ and $p^n \mid N p^n$ into the composite pro-level. -/
theorem TowerModulus.dvd_modulus_factors (M : TowerModulus) :
    M.tameLevel ∣ M.modulus ∧ M.prime ^ M.exponent ∣ M.modulus :=
  ⟨Nat.dvd_mul_right M.tameLevel (M.prime ^ M.exponent),
    Nat.dvd_mul_left (M.prime ^ M.exponent) M.tameLevel⟩

/-- Because $n \ge 1$, the tower prime $p$ divides $M = N p^n$ while $p \nmid N$. -/
theorem TowerModulus.prime_dvd_modulus (M : TowerModulus) :
    M.prime ∣ M.modulus ∧ ¬ M.prime ∣ M.tameLevel :=
  ⟨dvd_trans (dvd_pow_self M.prime (Nat.ne_of_gt M.exponent_pos)) M.dvd_modulus_factors.2,
    M.prime_isPrime.coprime_iff_not_dvd.mp M.coprime_prime_tame⟩

/-- Euler totient factorization $\varphi(N p^n) = \varphi(N)\,p^{n - 1}\,(p - 1)$ across arbitrary
pro-$p$ tower levels $n \ge 1$. -/
theorem TowerModulus.totient_modulus (M : TowerModulus) :
    M.modulus.totient =
      M.tameLevel.totient * (M.prime ^ (M.exponent - 1) * (M.prime - 1)) := by
  rw [M.modulus_def, Nat.totient_mul M.coprime_tame_prime_pow,
    Nat.totient_prime_pow M.prime_isPrime M.exponent_pos]

/-- Character-twisted Galois trace
$\mathcal{T}_M(\chi, z) = \sum_{u \in (\mathbb{Z}/M\mathbb{Z})^\times} \chi(u)\,z(u)$ on
$(\mathbb{Z}/M\mathbb{Z})^\times$. -/
def galoisTwistedTrace {R : Type*} [CommRing R] {M : ℕ} [NeZero M]
    (χ : DirichletCharacter R M) (z : (ZMod M)ˣ → R) : R :=
  ∑ u : (ZMod M)ˣ, χ (u : ZMod M) * z u

/-- Unfolding of `galoisTwistedTrace`. -/
@[scoped simp]
theorem galoisTwistedTrace_def {R : Type*} [CommRing R] {M : ℕ} [NeZero M]
    (χ : DirichletCharacter R M) (z : (ZMod M)ˣ → R) :
    galoisTwistedTrace χ z = ∑ u : (ZMod M)ˣ, χ (u : ZMod M) * z u :=
  rfl

/-- **Fourier-Galois orthogonality sum on $(\mathbb{Z}/M\mathbb{Z})^\times$**: when $R$ is an
integral domain with enough roots of unity, summing $\chi^{-1}(u)\,\mathcal{T}_M(\chi, z)$ over all
Dirichlet characters $\chi$ modulo $M$ extracts $\varphi(M)\,z(u)$. -/
theorem fourier_galois_orthogonality_sum {R : Type*} [CommRing R] [IsDomain R]
    (M : ℕ) [NeZero M] [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod M)ˣ)]
    (z : (ZMod M)ˣ → R) (u : (ZMod M)ˣ) :
    ∑ χ : DirichletCharacter R M, χ⁻¹ (u : ZMod M) * galoisTwistedTrace χ z =
      (M.totient : R) * z u := by
  simp only [galoisTwistedTrace, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (v : (ZMod M)ˣ) :
      ∑ χ : DirichletCharacter R M, χ⁻¹ (u : ZMod M) * (χ (v : ZMod M) * z v) =
        (if (u : ZMod M) = (v : ZMod M) then (M.totient : R) else 0) * z v := by
    have hpull :
        ∑ χ : DirichletCharacter R M, χ⁻¹ (u : ZMod M) * (χ (v : ZMod M) * z v) =
          (∑ χ : DirichletCharacter R M, χ (u : ZMod M)⁻¹ * χ (v : ZMod M)) * z v := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro χ _
      have hinv_eq : χ⁻¹ (u : ZMod M) = χ (u : ZMod M)⁻¹ := by
        apply (u.isUnit.map χ).mul_left_cancel
        have hinv_one : (u : ZMod M)⁻¹ * (u : ZMod M) = 1 :=
          (ZMod.inv_mul_eq_one_of_isUnit u.isUnit (u : ZMod M)).mpr rfl
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit, ← map_mul,
          mul_comm, hinv_one, map_one]
      rw [hinv_eq, mul_assoc]
    rw [hpull, DirichletCharacter.sum_char_inv_mul_char_eq R u.isUnit (v : ZMod M)]
  simp_rw [hterm]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte]
  · intro v _ hvu
    rw [ite_eq_right (fun heq ↦ hvu (Units.ext heq).symm), zero_mul]
  · intro hu_not_mem
    exact absurd (Finset.mem_univ u) hu_not_mem

/-- **Exact Fourier-Galois inversion on $(\mathbb{Z}/M\mathbb{Z})^\times$**: over a characteristic
zero field with enough roots of unity,
$z(u) = \varphi(M)^{-1} \sum_{\chi} \chi^{-1}(u)\,\mathcal{T}_M(\chi, z)$. -/
theorem fourier_galois_inversion {E : Type*} [Field E] [CharZero E]
    (M : ℕ) [NeZero M] [HasEnoughRootsOfUnity E (Monoid.exponent (ZMod M)ˣ)]
    (z : (ZMod M)ˣ → E) (u : (ZMod M)ˣ) :
    z u = (M.totient : E)⁻¹ *
      ∑ χ : DirichletCharacter E M, χ⁻¹ (u : ZMod M) * galoisTwistedTrace χ z := by
  have htot_ne : (M.totient : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  rw [fourier_galois_orthogonality_sum M z u, inv_mul_cancel_left₀ htot_ne]

/-- Norm pushforward $(\mathrm{norm}_{M' \to d}\ z)(v) = \sum_{u \mapsto v} z(u)$ along
`ZMod.unitsMap` for $d \mid M'$. -/
def towerNormMap {R : Type*} [AddCommMonoid R] {d M' : ℕ} [NeZero M'] (hd : d ∣ M')
    (z : (ZMod M')ˣ → R) (v : (ZMod d)ˣ) : R :=
  ∑ u ∈ Finset.univ.filter (fun u : (ZMod M')ˣ ↦ ZMod.unitsMap hd u = v), z u

/-- **Pro-$p$ tower trace-norm compatibility**: inflating $\chi$ modulo $d \mid M'$ via
`changeLevel hd χ` identifies $\mathcal{T}_{M'}(\mathrm{changeLevel}\ \chi, z)$ with
$\mathcal{T}_d(\chi, \mathrm{towerNormMap}\ z)$. -/
theorem galoisTwistedTrace_changeLevel {R : Type*} [CommRing R] {d M' : ℕ}
    [NeZero d] [NeZero M'] (hd : d ∣ M')
    (χ : DirichletCharacter R d) (z : (ZMod M')ˣ → R) :
    galoisTwistedTrace (DirichletCharacter.changeLevel hd χ) z =
      galoisTwistedTrace χ (towerNormMap hd z) := by
  simp only [galoisTwistedTrace, towerNormMap]
  symm
  have hcongr :
      ∑ v : (ZMod d)ˣ, χ (v : ZMod d) *
          ∑ u ∈ Finset.univ.filter (fun u : (ZMod M')ˣ ↦ ZMod.unitsMap hd u = v), z u =
        ∑ v : (ZMod d)ˣ,
          ∑ u ∈ Finset.univ.filter (fun u : (ZMod M')ˣ ↦ ZMod.unitsMap hd u = v),
            (DirichletCharacter.changeLevel hd χ) (u : ZMod M') * z u := by
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    congr 1
    rw [← (Finset.mem_filter.mp hu).2, ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom,
      DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply]
  rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to (fun u _ ↦ Finset.mem_univ (ZMod.unitsMap hd u)) _

/-- **Wild ramified annihilation of inflated classes**: if $d \mid M'$ and $\chi$ modulo $M'$ does
not factor through $d$, then $\mathcal{T}_{M'}(\chi, z_0 \circ \mathrm{unitsMap}) = 0$. -/
theorem galoisTwistedTrace_inflate_eq_zero_of_not_factorsThrough
    {R : Type*} [CommRing R] [IsDomain R] {d M' : ℕ} [NeZero M'] (hd : d ∣ M')
    {χ : DirichletCharacter R M'} (hnot : ¬ χ.FactorsThrough d) (z₀ : (ZMod d)ˣ → R) :
    galoisTwistedTrace χ (fun u ↦ z₀ (ZMod.unitsMap hd u)) = 0 := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hnot
  have hex : ∃ k : (ZMod M')ˣ, ZMod.unitsMap hd k = 1 ∧ χ (k : ZMod M') ≠ 1 := by
    by_contra! hall
    apply hnot
    intro k hk
    exact MonoidHom.mem_ker.mpr (Units.ext
      (by simpa only [MulChar.coe_toUnitHom, Units.val_one] using hall k (MonoidHom.mem_ker.mp hk)))
  rcases hex with ⟨k, hk_ker, hk_ne⟩
  refine eq_zero_of_mul_eq_self_left hk_ne ?_
  simp only [galoisTwistedTrace, Finset.mul_sum]
  refine Fintype.sum_bijective (fun u : (ZMod M')ˣ ↦ k * u)
    (Group.mulLeft_bijective k) _ _ (fun u ↦ ?_)
  have hku : χ (k : ZMod M') * χ (u : ZMod M') = χ ((k * u : (ZMod M')ˣ) : ZMod M') := by
    rw [Units.val_mul, map_mul]
  rw [← mul_assoc, hku, (ZMod.unitsMap hd).map_mul k u, hk_ker, one_mul]

end ProTowerModuli

/-! ### 2. Kato's Auxiliary $(c, d)$-Smoothing Twist Multipliers -/

section KatoSmoothing

/-- Single auxiliary Kato smoothing factor $s_e(\chi, c) = c^2 - c^e\,\chi^{-1}(c)$ at exponent
$e \in \mathbb{N}$ and auxiliary integer $c \in \mathbb{N}$. -/
noncomputable def smoothingFactor {R : Type*} [CommRing R] {M : ℕ}
    (e : ℕ) (χ : DirichletCharacter R M) (c : ℕ) : R :=
  (c : R) ^ 2 - (c : R) ^ e * χ⁻¹ (c : ZMod M)

/-- Unfolding of `smoothingFactor`. -/
@[scoped simp]
theorem smoothingFactor_def {R : Type*} [CommRing R] {M : ℕ}
    (e : ℕ) (χ : DirichletCharacter R M) (c : ℕ) :
    smoothingFactor e χ c = (c : R) ^ 2 - (c : R) ^ e * χ⁻¹ (c : ZMod M) :=
  rfl

/-- Kato's two-parameter auxiliary $(c, d)$-smoothing twist multiplier
$(c^2 - c^{k + 1 - r}\,\chi^{-1}(c))\,(d^2 - d^{r + 1}\,\chi^{-1}(d))$ for $1 \le r \le k - 1$. -/
noncomputable def katoSmoothingMultiplier {R : Type*} [CommRing R] {M : ℕ}
    (k r : ℕ) (χ : DirichletCharacter R M) (c d : ℕ) : R :=
  smoothingFactor (k + 1 - r) χ c * smoothingFactor (r + 1) χ d

/-- Unfolding of `katoSmoothingMultiplier`. -/
@[scoped simp]
theorem katoSmoothingMultiplier_def {R : Type*} [CommRing R] {M : ℕ}
    (k r : ℕ) (χ : DirichletCharacter R M) (c d : ℕ) :
    katoSmoothingMultiplier k r χ c d =
      ((c : R) ^ 2 - (c : R) ^ (k + 1 - r) * χ⁻¹ (c : ZMod M)) *
        ((d : R) ^ 2 - (d : R) ^ (r + 1) * χ⁻¹ (d : ZMod M)) :=
  rfl

/-- Sum of exponents $(k + 1 - r) + (r + 1) = k + 2$ across the critical strip $1 \le r \le k -
1$. -/
theorem smoothing_exponent_sum {k r : ℕ} (hr_high : r ≤ k - 1) :
    (k + 1 - r) + (r + 1) = k + 2 := by
  omega

/-- **Critical-reflection duality**: for $1 \le r \le k - 1$, reflecting $r \mapsto k - r$ swaps
$(c, d) \leftrightarrow (d, c)$. -/
theorem katoSmoothingMultiplier_reflect_swap {R : Type*} [CommRing R] {M : ℕ}
    {k r : ℕ} (hr_low : 1 ≤ r) (hr_high : r ≤ k - 1)
    (χ : DirichletCharacter R M) (c d : ℕ) :
    katoSmoothingMultiplier k (k - r) χ c d = katoSmoothingMultiplier k r χ d c := by
  have he1 : k + 1 - (k - r) = r + 1 := by omega
  have he2 : k - r + 1 = k + 1 - r := by omega
  simp only [katoSmoothingMultiplier, he1, he2, mul_comm]

/-- **Factored Euler-type expansion** across $1 \le r \le k - 1$:
$\mu_{c, d}(k, r, \chi)
= c^2 d^2\,(1 - c^{k - 1 - r}\,\chi^{-1}(c))\,(1 - d^{r - 1}\,\chi^{-1}(d))$. -/
theorem katoSmoothingMultiplier_factored {R : Type*} [CommRing R] {M : ℕ}
    {k r : ℕ} (hr_low : 1 ≤ r) (hr_high : r ≤ k - 1)
    (χ : DirichletCharacter R M) (c d : ℕ) :
    katoSmoothingMultiplier k r χ c d =
      (c : R) ^ 2 * (d : R) ^ 2 *
        (1 - (c : R) ^ (k - 1 - r) * χ⁻¹ (c : ZMod M)) *
          (1 - (d : R) ^ (r - 1) * χ⁻¹ (d : ZMod M)) := by
  have hc_exp : k + 1 - r = 2 + (k - 1 - r) := by omega
  have hd_exp : r + 1 = 2 + (r - 1) := by omega
  rw [katoSmoothingMultiplier_def, hc_exp, hd_exp, pow_add, pow_add]
  ring

/-- **Stickelberger-Kato distribution cocycle identity** for `smoothingFactor`:
$s_e(\chi, c_1 c_2) = c_1^2\,s_e(\chi, c_2) + c_2^e\,\chi^{-1}(c_2)\,s_e(\chi, c_1)$. -/
theorem smoothingFactor_mul_cocycle {R : Type*} [CommRing R] {M : ℕ}
    (e : ℕ) (χ : DirichletCharacter R M) (c₁ c₂ : ℕ) :
    smoothingFactor e χ (c₁ * c₂) =
      (c₁ : R) ^ 2 * smoothingFactor e χ c₂ +
        (c₂ : R) ^ e * χ⁻¹ (c₂ : ZMod M) * smoothingFactor e χ c₁ := by
  simp only [smoothingFactor_def, Nat.cast_mul, mul_pow, map_mul]
  ring

/-- Inflation invariance of `katoSmoothingMultiplier` under `DirichletCharacter.changeLevel` when
$c$ and $d$ are coprime to the upper level $M'$. -/
theorem katoSmoothingMultiplier_changeLevel {R : Type*} [CommRing R] {d₀ M' : ℕ}
    (hd₀ : d₀ ∣ M') (χ : DirichletCharacter R d₀) (k r : ℕ) {c d : ℕ}
    (hc : c.Coprime M') (hd : d.Coprime M') :
    katoSmoothingMultiplier k r (DirichletCharacter.changeLevel hd₀ χ) c d =
      katoSmoothingMultiplier k r χ c d := by
  have hc_eq : (DirichletCharacter.changeLevel hd₀ χ)⁻¹ (c : ZMod M') = χ⁻¹ (c : ZMod d₀) := by
    rw [← map_inv]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ⁻¹ hd₀ (Nat.isCoprime_iff_coprime.mpr hc)
  have hd_eq : (DirichletCharacter.changeLevel hd₀ χ)⁻¹ (d : ZMod M') = χ⁻¹ (d : ZMod d₀) := by
    rw [← map_inv]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ⁻¹ hd₀ (Nat.isCoprime_iff_coprime.mpr hd)
  simp only [katoSmoothingMultiplier_def, hc_eq, hd_eq]

/-- Complex norm $\lvert \psi(c) \rvert = 1$ for any Dirichlet character at a coprime integer
$c$. -/
theorem norm_char_eq_one_of_coprime {M : ℕ} [NeZero M]
    (ψ : DirichletCharacter ℂ M) {c : ℕ} (hc : c.Coprime M) :
    ‖ψ (c : ZMod M)‖ = 1 := by
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime c hc
  have hu : (u : ZMod M) = (c : ZMod M) := ZMod.coe_unitOfCoprime c hc
  have hpow : ψ (c : ZMod M) ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

/-- Nonvanishing of `smoothingFactor e χ b` in $\mathbb{C}$ whenever $e \ge 3$ and $b \ge 2$
(holding unconditionally even when $\gcd(b, M) > 1$, where $\chi^{-1}(b) = 0$). -/
theorem smoothingFactor_ne_zero_of_three_le {M : ℕ} [NeZero M]
    {e b : ℕ} (he3 : 3 ≤ e) (hb2 : 2 ≤ b)
    (χ : DirichletCharacter ℂ M) :
    smoothingFactor e χ b ≠ 0 := by
  by_cases hb_cop : b.Coprime M
  · intro hzero
    have hnorm := congrArg norm (sub_eq_zero.mp hzero)
    rw [norm_mul, norm_pow, norm_pow, norm_char_eq_one_of_coprime χ⁻¹ hb_cop, mul_one,
      Complex.norm_natCast] at hnorm
    have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    exact (pow_lt_pow_right₀ hb_gt (by omega)).ne hnorm
  · have hnu : ¬ IsUnit (b : ZMod M) := fun hu =>
      hb_cop ((ZMod.isUnit_iff_coprime b M).mp hu)
    rw [smoothingFactor_def, χ⁻¹.map_nonunit hnu, mul_zero, sub_zero]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))

/-- Exact endpoint nonvanishing criterion for `smoothingFactor 2 χ b`: for $b \ge 1$ coprime to
$M$, $b^2 - b^2 \chi^{-1}(b) \neq 0$ over a characteristic-zero integral domain iff $\chi(b)
\neq 1$. -/
theorem smoothingFactor_two_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {M : ℕ} (χ : DirichletCharacter R M) {b : ℕ} (hb_pos : 1 ≤ b) (hb_cop : b.Coprime M) :
    smoothingFactor 2 χ b ≠ 0 ↔ χ (b : ZMod M) ≠ 1 := by
  have hb_ne : (b : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hfact : smoothingFactor 2 χ b = (b : R) ^ 2 * (1 - χ⁻¹ (b : ZMod M)) := by
    rw [smoothingFactor_def]
    ring
  let ub : (ZMod M)ˣ := ZMod.unitOfCoprime b hb_cop
  have hub : (ub : ZMod M) = (b : ZMod M) := ZMod.coe_unitOfCoprime b hb_cop
  have hunit_mul : χ (b : ZMod M) * χ⁻¹ (b : ZMod M) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, ← hub, MulChar.one_apply ub.isUnit]
  rw [hfact, mul_ne_zero_iff, and_iff_right hb_ne, sub_ne_zero, ne_comm]
  refine ⟨fun hne h1 ↦ hne ?_, fun hne hinv1 ↦ hne ?_⟩
  · rw [h1, one_mul] at hunit_mul
    exact hunit_mul
  · rw [hinv1, mul_one] at hunit_mul
    exact hunit_mul

/-- **Strict interior nonvanishing of Kato's smoothing multiplier**: for every interior critical
integer $2 \le r \le k - 2$ ($k \ge 4$), every complex Dirichlet character $\chi$ modulo $M \ge 1$,
and all $c, d \ge 2$, $\mu_{c, d}(k, r, \chi) \neq 0$. -/
theorem katoSmoothingMultiplier_ne_zero_of_interior {M : ℕ} [NeZero M]
    {k r : ℕ} (hr_low : 2 ≤ r) (hr_high : r ≤ k - 2)
    (χ : DirichletCharacter ℂ M) {c d : ℕ}
    (hc2 : 2 ≤ c) (hd2 : 2 ≤ d) :
    katoSmoothingMultiplier k r χ c d ≠ 0 := by
  rw [katoSmoothingMultiplier]
  exact mul_ne_zero (smoothingFactor_ne_zero_of_three_le (by omega) hc2 χ)
    (smoothingFactor_ne_zero_of_three_le (by omega) hd2 χ)

end KatoSmoothing

/-! ### 3. Critical Parity Signs and Betti Complex-Conjugation Parity Projectors -/

section BettiParity

/-- Twisted critical parity sign $\epsilon(r, \chi) = (-1)^{r - 1}\,\chi(-1)$. -/
def criticalParitySign {R : Type*} [CommRing R] {M : ℕ}
    (r : ℕ) (χ : DirichletCharacter R M) : R :=
  (-1 : R) ^ (r - 1) * χ (-1)

/-- Unfolding of `criticalParitySign`. -/
@[scoped simp]
theorem criticalParitySign_def {R : Type*} [CommRing R] {M : ℕ}
    (r : ℕ) (χ : DirichletCharacter R M) :
    criticalParitySign r χ = (-1 : R) ^ (r - 1) * χ (-1) :=
  rfl

/-- Unconditional involutive square identity $\epsilon(r, \chi)^2 = 1$ in any commutative ring. -/
theorem criticalParitySign_sq_eq_one {R : Type*} [CommRing R] {M : ℕ}
    (r : ℕ) (χ : DirichletCharacter R M) :
    criticalParitySign r χ ^ 2 = 1 := by
  have hchar_sq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hsign_sq : ((-1 : R) ^ (r - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    criticalParitySign r χ ^ 2 = ((-1 : R) ^ (r - 1)) ^ 2 * (χ (-1) * χ (-1)) := by
      rw [criticalParitySign_def]
      ring
    _ = 1 := by rw [hsign_sq, hchar_sq, mul_one]

/-- Over an integral domain, `criticalParitySign r χ` is always $+1$ or $-1$. -/
theorem criticalParitySign_eq_one_or_neg_one {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}
    (r : ℕ) (χ : DirichletCharacter R M) :
    criticalParitySign r χ = 1 ∨ criticalParitySign r χ = -1 :=
  sq_eq_one_iff.mp (criticalParitySign_sq_eq_one r χ)

/-- Evaluation of `criticalParitySign` for even ($\chi(-1) = 1$) and odd ($\chi(-1) = -1$)
Dirichlet characters. -/
theorem criticalParitySign_even_and_odd {R : Type*} [CommRing R] {M : ℕ}
    (r : ℕ) (χ : DirichletCharacter R M) :
    (χ.Even → criticalParitySign r χ = (-1 : R) ^ (r - 1)) ∧
      (χ.Odd → criticalParitySign r χ = -((-1 : R) ^ (r - 1))) := by
  refine ⟨fun hχ ↦ ?_, fun hχ ↦ ?_⟩
  · rw [criticalParitySign_def, hχ, mul_one]
  · rw [criticalParitySign_def, hχ]
    ring

/-- Sign alternation $\epsilon(r + 1, \chi) = -\epsilon(r, \chi)$ along adjacent critical twists
$r \ge 1$. -/
theorem criticalParitySign_succ {R : Type*} [CommRing R] {M : ℕ}
    {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter R M) :
    criticalParitySign (r + 1) χ = -criticalParitySign r χ := by
  have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
  rw [criticalParitySign_def, criticalParitySign_def, hsub, pow_succ]
  ring

/-- Betti complex-conjugation parity projector
$\Pi_s(\iota) = \frac{1}{2}(\mathrm{id}_V + s \cdot \iota)$ on an $E$-vector space $V$. -/
def parityProjector {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    (s : E) (iota : Module.End E V) : Module.End E V :=
  (2 : E)⁻¹ • ((1 : Module.End E V) + s • iota)

/-- Pointwise evaluation of `parityProjector`. -/
@[scoped simp]
theorem parityProjector_apply {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    (s : E) (iota : Module.End E V) (v : V) :
    parityProjector s iota v = (2 : E)⁻¹ • (v + s • iota v) :=
  rfl

/-- **Idempotence** $\Pi_s(\iota) \circ \Pi_s(\iota) = \Pi_s(\iota)$ when $\mathrm{char}(E) \neq
2$,
$\iota^2 = \mathrm{id}_V$, and $s^2 = 1$. -/
theorem parityProjector_idem {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    (h2 : (2 : E) ≠ 0) {s : E} (hs : s ^ 2 = 1)
    {iota : Module.End E V} (hiota : ∀ v : V, iota (iota v) = v) :
    parityProjector s iota * parityProjector s iota = parityProjector s iota := by
  ext v
  change parityProjector s iota (parityProjector s iota v) = parityProjector s iota v
  simp only [parityProjector_apply, map_smul, map_add, hiota]
  have hc1 : (2 : E)⁻¹ * (2 : E)⁻¹ * (1 + s ^ 2) = (2 : E)⁻¹ := by
    rw [hs, one_add_one_eq_two, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hc2 : (2 : E)⁻¹ * (2 : E)⁻¹ * 2 = (2 : E)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  calc
    _ = ((2 : E)⁻¹ * (2 : E)⁻¹ * (1 + s ^ 2)) • v +
          (((2 : E)⁻¹ * (2 : E)⁻¹ * 2) * s) • iota v := by module
    _ = (2 : E)⁻¹ • (v + s • iota v) := by
      rw [hc1, hc2]
      module

/-- **Orthogonality and completeness of opposite parity projectors**: $\Pi_s \circ \Pi_{-s} = 0$
and $\Pi_s + \Pi_{-s} = \mathrm{id}_V$ when $\mathrm{char}(E) \neq 2$, $\iota^2 = \mathrm{id}_V$,
and $s^2 = 1$. -/
theorem parityProjector_orthog_and_complete {E : Type*} [Field E]
    {V : Type*} [AddCommGroup V] [Module E V]
    (h2 : (2 : E) ≠ 0) {s : E} (hs : s ^ 2 = 1)
    {iota : Module.End E V} (hiota : ∀ v : V, iota (iota v) = v) :
    parityProjector s iota * parityProjector (-s) iota = 0 ∧
      parityProjector s iota + parityProjector (-s) iota = (1 : Module.End E V) := by
  refine ⟨?_, ?_⟩
  · ext v
    change parityProjector s iota (parityProjector (-s) iota v) = 0
    simp only [parityProjector_apply, map_smul, map_add, hiota]
    calc
      _ = ((2 : E)⁻¹ * (2 : E)⁻¹ * (1 - s ^ 2)) • v := by module
      _ = 0 := by rw [hs, sub_self, mul_zero, zero_smul]
  · ext v
    change parityProjector s iota v + parityProjector (-s) iota v = v
    simp only [parityProjector_apply]
    calc
      _ = ((2 : E)⁻¹ * 2) • v := by module
      _ = v := by rw [inv_mul_cancel₀ h2, one_smul]

/-- **Eigenvalue equivariance** $\iota(\Pi_s(\iota)(v)) = s \cdot \Pi_s(\iota)(v)$ whenever
$\iota^2 = \mathrm{id}_V$ and $s^2 = 1$. -/
theorem iota_parityProjector_apply {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    {s : E} (hs : s ^ 2 = 1)
    {iota : Module.End E V} (hiota : ∀ v : V, iota (iota v) = v) (v : V) :
    iota (parityProjector s iota v) = s • parityProjector s iota v := by
  simp only [parityProjector_apply, map_smul, map_add, hiota]
  have hcs : s ^ 2 * (2 : E)⁻¹ = (2 : E)⁻¹ := by rw [hs, one_mul]
  calc
    _ = (s * (2 : E)⁻¹) • v + (s ^ 2 * (2 : E)⁻¹) • iota v := by
      rw [hcs]
      module
    _ = s • ((2 : E)⁻¹ • (v + s • iota v)) := by module

/-- Exact fixed-eigenspace characterization: when $\mathrm{char}(E) \neq 2$, $\iota^2 =
\mathrm{id}_V$,
and $s^2 = 1$, $\Pi_s(\iota)(v) = v \iff \iota(v) = s \cdot v$. -/
theorem parityProjector_eq_self_iff {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module
   E V]
    (h2 : (2 : E) ≠ 0) {s : E} (hs : s ^ 2 = 1)
    {iota : Module.End E V} (hiota : ∀ v : V, iota (iota v) = v) (v : V) :
    parityProjector s iota v = v ↔ iota v = s • v := by
  refine ⟨fun hfix ↦ ?_, fun heig ↦ ?_⟩
  · rw [← hfix]
    exact iota_parityProjector_apply hs hiota v
  · rw [parityProjector_apply, heig]
    have hs1 : (2 : E)⁻¹ * (1 + s ^ 2) = 1 := by
      rw [hs, one_add_one_eq_two, inv_mul_cancel₀ h2]
    calc
      _ = ((2 : E)⁻¹ * (1 + s ^ 2)) • v := by module
      _ = v := by rw [hs1, one_smul]

/-- Critical Betti parity projector selecting the $(-1)^{r - 1}\chi(-1)$-eigenspace of $\iota$. -/
def criticalParityProjector {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    {M : ℕ} (r : ℕ) (χ : DirichletCharacter E M) (iota : Module.End E V) : Module.End E V :=
  parityProjector (criticalParitySign r χ) iota

/-- Idempotence and opposite-eigenspace annihilation for `criticalParityProjector`. -/
theorem criticalParityProjector_idem_and_kills_opposite {E : Type*} [Field E]
    {V : Type*} [AddCommGroup V] [Module E V]
    {M : ℕ} (h2 : (2 : E) ≠ 0) (r : ℕ) (χ : DirichletCharacter E M)
    {iota : Module.End E V} (hiota : ∀ v : V, iota (iota v) = v) :
    criticalParityProjector r χ iota * criticalParityProjector r χ iota =
        criticalParityProjector r χ iota ∧
      ∀ v : V, iota v = (-criticalParitySign r χ) • v → criticalParityProjector r χ iota v = 0
   := by
  refine ⟨parityProjector_idem h2 (criticalParitySign_sq_eq_one r χ) hiota, fun v hv ↦ ?_⟩
  rw [criticalParityProjector, parityProjector_apply, hv]
  calc
    _ = ((2 : E)⁻¹ * (1 - criticalParitySign r χ ^ 2)) • v := by module
    _ = 0 := by rw [criticalParitySign_sq_eq_one r χ, sub_self, mul_zero, zero_smul]

end BettiParity

/-! ### 4. Concrete Ground Producers ($n = 1, 2$) and Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Closed ground `TowerModulus` producer #1: $(N, p, n) = (3, 5, 1)$ of modulus $M = 15$. -/
def towerThreeFiveOne : TowerModulus where
  tameLevel := 3
  prime := 5
  exponent := 1
  tameLevel_pos := by decide
  prime_isPrime := Nat.prime_five
  coprime_prime_tame := by decide
  exponent_pos := by decide

/-- Closed ground `TowerModulus` producer #2: $(N, p, n) = (3, 5, 2)$ of modulus $M = 75$
($n = 2$). -/
def towerThreeFiveTwo : TowerModulus where
  tameLevel := 3
  prime := 5
  exponent := 2
  tameLevel_pos := by decide
  prime_isPrime := Nat.prime_five
  coprime_prime_tame := by decide
  exponent_pos := by decide

/-- Verification of closed ground `TowerModulus` producers at $n = 1$ ($M = 15$) and $n = 2$
($M = 75$). -/
theorem towerThreeFive_moduli_and_totients :
    towerThreeFiveOne.modulus = 15 ∧ towerThreeFiveTwo.modulus = 75 ∧
      towerThreeFiveOne.step = towerThreeFiveTwo ∧
      towerThreeFiveOne.modulus.totient = 8 ∧
      towerThreeFiveTwo.modulus.totient = 40 :=
  ⟨by decide, by decide, rfl, by decide, by decide⟩

/-- Computable integer-valued primitive quadratic character modulo $5$. -/
def quadCharFiveInt : DirichletCharacter ℤ 5 where
  toFun x := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by decide

/-- Complex primitive quadratic character modulo $5$ ($\chi(1) = \chi(4) = 1$,
$\chi(2) = \chi(3) = -1$). -/
noncomputable def quadCharFive : DirichletCharacter ℂ 5 :=
  quadCharFiveInt.ringHomComp (Int.castRingHom ℂ)

/-- Primitivity of `quadCharFive` at modulus $5$. -/
theorem isPrimitive_quadCharFive : quadCharFive.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_five quadCharFive.conductor
      quadCharFive.conductor_dvd_level with h1 | h5
  · exfalso
    let u2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    have hval := congrArg (fun χ : DirichletCharacter ℂ 5 ↦ χ (u2 : ZMod 5))
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    rw [MulChar.one_apply u2.isUnit] at hval
    have hq2 : quadCharFive (u2 : ZMod 5) = -1 := by
      rw [quadCharFive, MulChar.ringHomComp_apply,
        show quadCharFiveInt (u2 : ZMod 5) = -1 by decide, map_neg, map_one]
    rw [hq2] at hval
    norm_num at hval
  · exact h5

/-- Discrete logarithm $(\mathbb{Z}/5\mathbb{Z})^\times \to
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$
sending the primitive root $2 \mapsto 1$. -/
def discreteLogFive : (ZMod 5)ˣ →* Multiplicative (ZMod 4) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 5) = 1 then 0 else if (u : ZMod 5) = 2 then 1
      else if (u : ZMod 5) = 4 then 2 else 3)
  map_one' := by decide
  map_mul' := by decide

/-- Order-$4$ unit homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \to
\mathbb{C}^\times$
sending $1 \mapsto i$. -/
def powComplexUnitI : Multiplicative (ZMod 4) →* ℂˣ :=
  let uI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩
  { toFun := fun x ↦ uI ^ (Multiplicative.toAdd x).val
    map_one' := rfl
    map_mul' := fun x y ↦ by
      have h4 : uI ^ 4 = 1 := Units.ext (by simp [uI, pow_succ])
      rw [toAdd_mul, ZMod.val_add]
      conv_rhs =>
        rw [← pow_add,
          ← Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 4,
          pow_add, pow_mul, h4, one_pow, one_mul] }

/-- Concrete odd order-$4$ Dirichlet character modulo $5$ sending $2 \mapsto i$ and $4 \equiv -1
\mapsto -1$. -/
noncomputable def quarticCharFive : DirichletCharacter ℂ 5 :=
  MulChar.ofUnitHom (powComplexUnitI.comp discreteLogFive)

/-- Primitivity, oddness, and critical smoothing nonvanishing of `quarticCharFive` across all
$r \in \{1, 2, 3\}$ at weight $k = 4$, $(c, d) = (2, 2)$. -/
theorem producer_quarticCharFive_weight_four :
    quarticCharFive.IsPrimitive ∧ quarticCharFive.Odd ∧
      criticalParitySign 1 quarticCharFive = -1 ∧
      criticalParitySign 2 quarticCharFive = 1 ∧
      criticalParitySign 3 quarticCharFive = -1 ∧
      (∀ r ∈ ({1, 2, 3} : Finset ℕ), katoSmoothingMultiplier 4 r quarticCharFive 2 2 ≠ 0) := by
  let u2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hq2 : quarticCharFive ((2 : ℕ) : ZMod 5) = Complex.I := by
    change quarticCharFive (u2 : ZMod 5) = Complex.I
    rw [quarticCharFive, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      show discreteLogFive u2 = Multiplicative.ofAdd (1 : ZMod 4) by decide]
    change (((⟨Complex.I, -Complex.I, _, _⟩ : ℂˣ) ^ (1 : ZMod 4).val : ℂˣ) : ℂ) = Complex.I
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
  have hq2_ne1 : quarticCharFive ((2 : ℕ) : ZMod 5) ≠ 1 := by
    rw [hq2]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hprim : quarticCharFive.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_five quarticCharFive.conductor
        quarticCharFive.conductor_dvd_level with h1 | h5
    · exfalso
      have hval := congrArg (fun χ : DirichletCharacter ℂ 5 ↦ χ (u2 : ZMod 5))
        (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
      rw [MulChar.one_apply u2.isUnit] at hval
      exact hq2_ne1 hval
    · exact h5
  let u4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by decide)
  have hodd : quarticCharFive.Odd := by
    rw [DirichletCharacter.Odd, show (-1 : ZMod 5) = (u4 : ZMod 5) by decide,
      quarticCharFive, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      show discreteLogFive u4 = Multiplicative.ofAdd (2 : ZMod 4) by decide]
    change (((⟨Complex.I, -Complex.I, _, _⟩ : ℂˣ) ^ (2 : ZMod 4).val : ℂˣ) : ℂ) = -1
    rw [show (2 : ZMod 4).val = 2 by decide, Units.val_pow_eq_pow_val]
    exact Complex.I_sq
  have hs1 : criticalParitySign 1 quarticCharFive = -1 := by
    rw [(criticalParitySign_even_and_odd 1 quarticCharFive).2 hodd]
    norm_num
  have hs2 : criticalParitySign 2 quarticCharFive = 1 := by
    rw [(criticalParitySign_even_and_odd 2 quarticCharFive).2 hodd]
    norm_num
  have hs3 : criticalParitySign 3 quarticCharFive = -1 := by
    rw [(criticalParitySign_even_and_odd 3 quarticCharFive).2 hodd]
    norm_num
  have hsm2 : smoothingFactor 2 quarticCharFive 2 ≠ 0 :=
    (smoothingFactor_two_ne_zero_iff quarticCharFive (by omega) (by decide)).mpr hq2_ne1
  refine ⟨hprim, hodd, hs1, hs2, hs3, ?_⟩
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact mul_ne_zero
      (smoothingFactor_ne_zero_of_three_le (by omega) (by omega) quarticCharFive) hsm2
  · exact katoSmoothingMultiplier_ne_zero_of_interior (by omega) (by omega) quarticCharFive
      (by omega) (by omega)
  · exact mul_ne_zero hsm2
      (smoothingFactor_ne_zero_of_three_le (by omega) (by omega) quarticCharFive)

/-- Wild $5$-Sylow logarithm $(\mathbb{Z}/25\mathbb{Z})^\times \to
\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$
via $u \mapsto (u^4 - 1) / 5 \bmod 5$. -/
def wildLogTwentyFive : (ZMod 25)ˣ →* Multiplicative (ZMod 5) where
  toFun u := Multiplicative.ofAdd (((u ^ 4 : (ZMod 25)ˣ).val.val / 5 : ℕ) : ZMod 5)
  map_one' := by decide
  map_mul' := by decide

/-- Order-$5$ unit homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z}) \to
\mathbb{C}^\times$
sending $1 \mapsto e^{2\pi i / 5}$. -/
noncomputable def powUnitZetaFive : Multiplicative (ZMod 5) →* ℂˣ :=
  let uZ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _)
  { toFun := fun x ↦ uZ ^ (Multiplicative.toAdd x).val
    map_one' := rfl
    map_mul' := fun x y ↦ by
      have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 :=
        Complex.isPrimitiveRoot_exp 5 (by omega)
      have h5 : uZ ^ 5 = 1 := Units.ext (by simpa [uZ] using hprim.pow_eq_one)
      rw [toAdd_mul, ZMod.val_add]
      conv_rhs =>
        rw [← pow_add,
          ← Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 5,
          pow_add, pow_mul, h5, one_pow, one_mul] }

/-- Concrete wild order-$5$ Dirichlet character modulo $25 = 5^2$ at tower exponent $n = 2$. -/
noncomputable def wildCharTwentyFive : DirichletCharacter ℂ 25 :=
  MulChar.ofUnitHom (powUnitZetaFive.comp wildLogTwentyFive)

/-- Primitivity of `wildCharTwentyFive` at modulus $25 = 5^2$ ($n = 2$). -/
theorem isPrimitive_wildCharTwentyFive : wildCharTwentyFive.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  by_contra hne25
  have hmem : wildCharTwentyFive.conductor ∈ (25 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨wildCharTwentyFive.conductor_dvd_level, by omega⟩
  have hcases : ∀ d ∈ (25 : ℕ).divisors, d = 1 ∨ d = 5 ∨ d = 25 := by decide
  have hdvd5 : wildCharTwentyFive.conductor ∣ 5 := by
    rcases hcases _ hmem with h1 | h5 | h25
    · rw [h1]
      exact one_dvd 5
    · rw [h5]
    · exact absurd h25 hne25
  have hfac5 : wildCharTwentyFive.FactorsThrough 5 :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd _ (by decide : 5 ∣ 25)).mpr hdvd5
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (by decide : 5 ∣ 25)] at hfac5
  let u6 : (ZMod 25)ˣ := ZMod.unitOfCoprime 6 (by decide)
  have hu6_ker : u6 ∈ (ZMod.unitsMap (by decide : 5 ∣ 25)).ker := by
    rw [MonoidHom.mem_ker]
    decide
  have hu6_one := congrArg Units.val (MonoidHom.mem_ker.mp (hfac5 hu6_ker))
  rw [MulChar.coe_toUnitHom, Units.val_one, wildCharTwentyFive, MulChar.ofUnitHom_coe,
    MonoidHom.comp_apply, show wildLogTwentyFive u6 = Multiplicative.ofAdd (4 : ZMod 5) by decide]
    at hu6_one
  change (((Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 5)) (Complex.exp_ne_zero _)) ^
    (4 : ZMod 5).val : ℂˣ) : ℂ) = 1 at hu6_one
  rw [show (4 : ZMod 5).val = 4 by decide, Units.val_pow_eq_pow_val, Units.val_mk0] at hu6_one
  exact (Complex.isPrimitiveRoot_exp 5 (by omega)).pow_ne_one_of_pos_of_lt
    (by omega) (by omega) hu6_one

/-- Concrete $\mathbb{R}$-linear complex conjugation involution $z \mapsto \bar{z}$ on
$\mathbb{C}$. -/
def conjRealEnd : Module.End ℝ ℂ where
  toFun z := starRingEnd ℂ z
  map_add' x y := map_add (starRingEnd ℂ) x y
  map_smul' r z := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]

/-- Concrete verification of `parityProjector` on `conjRealEnd` extracting $\mathrm{re}(z)$ and
$i\,\mathrm{im}(z)$, and `katoSmoothingMultiplier 2 1 quadCharFive 2 3 = 144`. -/
theorem producer_parity_and_quad_smoothing (z : ℂ) :
    parityProjector (1 : ℝ) conjRealEnd z = (z.re : ℂ) ∧
      parityProjector (-1 : ℝ) conjRealEnd z = Complex.I * (z.im : ℂ) ∧
      katoSmoothingMultiplier 2 1 quadCharFive 2 3 = 144 := by
  have hre : parityProjector (1 : ℝ) conjRealEnd z = (2 : ℂ)⁻¹ * (z + starRingEnd ℂ z) := by
    simp only [parityProjector_apply, conjRealEnd, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have him : parityProjector (-1 : ℝ) conjRealEnd z = (2 : ℂ)⁻¹ * (z - starRingEnd ℂ z) := by
    simp only [parityProjector_apply, conjRealEnd, LinearMap.coe_mk, AddHom.coe_mk, neg_one_smul,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, sub_eq_add_neg]
  have hq2 : quadCharFive⁻¹ ((2 : ℕ) : ZMod 5) = -1 := by
    have h2 : quadCharFive ((2 : ℕ) : ZMod 5) = -1 := by
      rw [quadCharFive, MulChar.ringHomComp_apply,
        show quadCharFiveInt ((2 : ℕ) : ZMod 5) = -1 by decide, map_neg, map_one]
    have h2_ne : quadCharFive ((2 : ℕ) : ZMod 5) ≠ 0 := by
      rw [h2]
      norm_num
    have hu2 : IsUnit ((2 : ℕ) : ZMod 5) := by decide
    apply mul_left_cancel₀ h2_ne
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu2, h2]
    norm_num
  have hq3 : quadCharFive⁻¹ ((3 : ℕ) : ZMod 5) = -1 := by
    have h3 : quadCharFive ((3 : ℕ) : ZMod 5) = -1 := by
      rw [quadCharFive, MulChar.ringHomComp_apply,
        show quadCharFiveInt ((3 : ℕ) : ZMod 5) = -1 by decide, map_neg, map_one]
    have h3_ne : quadCharFive ((3 : ℕ) : ZMod 5) ≠ 0 := by
      rw [h3]
      norm_num
    have hu3 : IsUnit ((3 : ℕ) : ZMod 5) := by decide
    apply mul_left_cancel₀ h3_ne
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu3, h3]
    norm_num
  rw [hre, him, Complex.add_conj, Complex.sub_conj]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    ring
  · push_cast
    ring
  · rw [katoSmoothingMultiplier_def, hq2, hq3]
    norm_num

/-- **Hypothesis Sharpness #1 (Critical-endpoint smoothing degeneracy at $r = k - 1$ and
$r = 1$)**: for the nontrivial primitive character `quadCharFive` and coprime auxiliary integer
$c = 4 \ge 2$ ($\gcd(4, 5) = 1$), $\mathrm{quadCharFive}(4) = 1$ forces
`katoSmoothingMultiplier k (k - 1) quadCharFive 4 d = 0` and
`katoSmoothingMultiplier k 1 quadCharFive c 4 = 0` for every $k \ge 2$, proving that
`katoSmoothingMultiplier_ne_zero_of_interior` is sharp at both endpoints of $1 \le r \le k -
1$. -/
theorem sharpness_critical_endpoint_smoothing_zero :
    (2 ≤ (4 : ℕ) ∧ Nat.Coprime 4 5 ∧ quadCharFive ≠ 1) ∧
      (∀ k d : ℕ, 2 ≤ k → katoSmoothingMultiplier k (k - 1) quadCharFive 4 d = 0) ∧
      (∀ k c : ℕ, katoSmoothingMultiplier k 1 quadCharFive c 4 = 0) := by
  have hq4_inv : quadCharFive⁻¹ ((4 : ℕ) : ZMod 5) = 1 := by
    have h4 : quadCharFive ((4 : ℕ) : ZMod 5) = 1 := by
      rw [quadCharFive, MulChar.ringHomComp_apply,
        show quadCharFiveInt ((4 : ℕ) : ZMod 5) = 1 by decide, map_one]
    rw [MulChar.inv_apply_eq_inv, h4, Ring.inverse_one]
  have hne1 : quadCharFive ≠ 1 := by
    have hcond : quadCharFive.conductor = 5 :=
      (DirichletCharacter.isPrimitive_def _).mp isPrimitive_quadCharFive
    intro heq
    have h1 : quadCharFive.conductor = 1 :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
    omega
  refine ⟨⟨by decide, by decide, hne1⟩, fun k d hk ↦ ?_, fun k c ↦ ?_⟩
  · have hexp : k + 1 - (k - 1) = 2 := by omega
    rw [katoSmoothingMultiplier_def, hexp, hq4_inv, mul_one, sub_self, zero_mul]
  · rw [katoSmoothingMultiplier_def, show 1 + 1 = 2 by rfl, hq4_inv, mul_one, sub_self, mul_zero]

/-- **Hypothesis Sharpness #2 (Mismatched Betti parity annihilates nonzero real periods)**:
for any odd twist parity $s = -1$ (such as `quarticCharFive` at $r = 1$ or $r = 3$), the nonzero
real period $1 \in \mathbb{C}$ satisfies `conjRealEnd 1 = 1` and is annihilated by
`parityProjector (-1) conjRealEnd`, whereas the matching imaginary period $i$ is fixed. -/
theorem sharpness_mismatched_betti_period_zero :
    (1 : ℂ) ≠ 0 ∧ conjRealEnd (1 : ℂ) = 1 ∧
      parityProjector (-1 : ℝ) conjRealEnd (1 : ℂ) = 0 ∧
      parityProjector (-1 : ℝ) conjRealEnd Complex.I = Complex.I := by
  refine ⟨one_ne_zero, map_one (starRingEnd ℂ), ?_, ?_⟩
  · rw [(producer_parity_and_quad_smoothing 1).2.1, Complex.one_im, Complex.ofReal_zero, mul_zero]
  · rw [(producer_parity_and_quad_smoothing Complex.I).2.1, Complex.I_im, Complex.ofReal_one,
      mul_one]

end ConcreteProducersAndSharpness

end NumberTheory.KubotaTwistedFactor
