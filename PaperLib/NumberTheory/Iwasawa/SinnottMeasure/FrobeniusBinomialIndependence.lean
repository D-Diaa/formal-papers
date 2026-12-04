module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.NumberTheory.Padics.Measure.Dilation
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi

/-!
# Characteristic-$p$ $p$-Adic Binomial Series and the Sinnott-Mahler Independence Theorem

For a prime $p$ and a commutative ring (or field) $k$ of characteristic $p$, write
$t = 1 + X \in k\llbracket X \rrbracket \subset k((X)) = k((t - 1))$ (`LaurentSeries k`, denoted
`k⸨X⸩`). Each $\alpha \in \mathbb{Z}_p$ defines a formal binomial power series
$t^\alpha = (1 + X)^\alpha = \sum_{n \ge 0} \overline{\binom{\alpha}{n}} X^n$ in
$k\llbracket X \rrbracket$, obtained by reducing `PowerSeries.binomialSeries ℤ_[p] α` along
$\mathbb{Z}_p \to \mathbb{F}_p \to k$.

Following W. Sinnott (1984), *Invent. Math.* 75, 273-282, §2 (Proposition 2.1) and S. Lang (1990),
*Cyclotomic Fields I and II*, GTM 121, Ch. 16, §2-§3, this module proves the exponential group laws
of $t^\alpha$, the Frobenius $p^N$-power substitution law, the $p^N$-adic truncation congruence
modulo $X^{p^N}$, linear independence of distinct-exponent series over $k$, and the Sinnott-Mahler
algebraic independence theorem for $\mathbb{Q}$-linearly independent $p$-adic exponents.

## Main declarations

* `Iwasawa.FrobeniusBinomial.padicToCharP`: canonical residue ring homomorphism `ℤ_[p] →+* k`.
* `Iwasawa.FrobeniusBinomial.charPBinomPow`, `Iwasawa.FrobeniusBinomial.charPBinomLaurent`:
  characteristic-`p` binomial series $t^\alpha = (1 + X)^\alpha$ in `k⟦X⟧` and `LaurentSeries k`.
* `Iwasawa.FrobeniusBinomial.charPBinomPow_mul_eq_subst`,
  `Iwasawa.FrobeniusBinomial.charPBinomPow_p_pow_mul`,
  `Iwasawa.FrobeniusBinomial.subst_X_pow_charPBinomPow`: multiplicative substitution law
  $(t^a)^\alpha = t^{a\alpha}$ and Frobenius $p^N$-power laws
  $t^{p^N \alpha} = (t^\alpha)^{p^N} = t^\alpha(X^{p^N})$.
* `Iwasawa.FrobeniusBinomial.X_pow_dvd_charPBinomPow_sub_pow_appr`: congruence
  $t^\alpha \equiv (1 + X)^{\alpha_N} \pmod{X^{p^N}}$ for $\alpha_N = \alpha.\mathrm{appr}\,N$.
* `Iwasawa.FrobeniusBinomial.linearIndependent_charPBinomPow`,
  `Iwasawa.FrobeniusBinomial.linearIndependent_charPBinomLaurent`,
  `Iwasawa.FrobeniusBinomial.charPBinomPow_injective`,
  `Iwasawa.FrobeniusBinomial.charPBinomLaurent_injective`: linear independence of
  $\{t^\alpha\}_{\alpha \in \mathbb{Z}_p}$ over $k$ and injectivity of $\alpha \mapsto t^\alpha$.
* `Iwasawa.FrobeniusBinomial.linearIndependent_int_iff_rat`,
  `Iwasawa.FrobeniusBinomial.algebraicIndependent_charPBinomPow`,
  `Iwasawa.FrobeniusBinomial.algebraicIndependent_charPBinomLaurent`,
  `Iwasawa.FrobeniusBinomial.transcendental_charPBinomLaurent`: Sinnott-Mahler algebraic
  independence theorem and single-exponent transcendence corollary.
* `Iwasawa.FrobeniusBinomial.transcendental_charPBinomLaurent_zmod_two`,
  `Iwasawa.FrobeniusBinomial.transcendental_charPBinomLaurent_zmod_three`,
  `Iwasawa.FrobeniusBinomial.not_linearIndependent_rat_one_two`,
  `Iwasawa.FrobeniusBinomial.not_algebraicIndependent_charPBinomLaurent_one_two`: concrete
  witnesses at $p = 2, 3$ and sharpness for $\alpha = (1, 2)$.
-/

@[expose] public section

open AbstractMeasure PowerSeries
open scoped LaurentSeries Polynomial

namespace Iwasawa.FrobeniusBinomial

/-! ### Part 1: Characteristic-$p$ Binomial Series $t^\alpha = (1 + X)^\alpha$ and Frobenius Law -/

/-- Canonical ring homomorphism `ℤ_[p] →+* k` into a commutative ring `k` of characteristic `p`,
factoring through `PadicInt.toZMod : ℤ_[p] →+* ZMod p` and `ZMod p →+* k`. -/
noncomputable def padicToCharP (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] :
    ℤ_[p] →+* k :=
  (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod

theorem padicToCharP_apply (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) :
    padicToCharP p k α = ZMod.castHom (dvd_refl p) k (PadicInt.toZMod α) :=
  rfl

theorem padicToCharP_p (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] :
    padicToCharP p k (p : ℤ_[p]) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]

/-- Over any nontrivial commutative ring `k` of characteristic `p`, the kernel of
`padicToCharP p k` is the maximal ideal `pℤ_[p]` of `ℤ_[p]`. -/
theorem ker_padicToCharP (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Nontrivial k]
    [CharP k p] :
    RingHom.ker (padicToCharP p k) = IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [← PadicInt.ker_toZMod]
  ext α
  simp only [RingHom.mem_ker, padicToCharP_apply]
  exact map_eq_zero_iff (ZMod.castHom (dvd_refl p) k) (RingHom.injective _)

/-- Characteristic-`p` formal binomial power series $t^\alpha = (1 + X)^\alpha$ in `k⟦X⟧` for
$\alpha \in \mathbb{Z}_p$, obtained by mapping `PowerSeries.binomialSeries ℤ_[p] α` along
`padicToCharP p k`. -/
noncomputable def charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) : k⟦X⟧ :=
  (binomialSeries ℤ_[p] α).map (padicToCharP p k)

@[simp] theorem coeff_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) (n : ℕ) :
    PowerSeries.coeff n (charPBinomPow p k α) = padicToCharP p k (Ring.choose α n) := by
  simp [charPBinomPow]

@[simp] theorem constantCoeff_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] (α : ℤ_[p]) :
    PowerSeries.constantCoeff (charPBinomPow p k α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_charPBinomPow, Ring.choose_zero_right,
    map_one]

theorem coeff_one_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) :
    PowerSeries.coeff 1 (charPBinomPow p k α) = padicToCharP p k α := by
  rw [coeff_charPBinomPow, Ring.choose_one_right]

@[simp] theorem charPBinomPow_zero (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] :
    charPBinomPow p k 0 = 1 := by simp [charPBinomPow]

@[simp] theorem charPBinomPow_natCast (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (n : ℕ) : charPBinomPow p k (n : ℤ_[p]) = (1 + X : k⟦X⟧) ^ n := by
  simp [charPBinomPow, binomialSeries_nat]

@[simp] theorem charPBinomPow_one (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] :
    charPBinomPow p k 1 = 1 + X := by simpa using charPBinomPow_natCast p k 1

/-- **Exponential Group Law in $k\llbracket X \rrbracket$**: $t^{\alpha + \beta} = t^\alpha t^\beta$
for all $\alpha, \beta \in \mathbb{Z}_p$. -/
theorem charPBinomPow_add (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α β : ℤ_[p]) : charPBinomPow p k (α + β) = charPBinomPow p k α * charPBinomPow p k β := by
  simp only [charPBinomPow, binomialSeries_add, map_mul]

theorem charPBinomPow_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (s : Finset ι) (f : ι → ℤ_[p]) :
    charPBinomPow p k (∑ i ∈ s, f i) = ∏ i ∈ s, charPBinomPow p k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, charPBinomPow_add, ih, Finset.prod_insert ha]

theorem charPBinomPow_nsmul (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (n : ℕ) (α : ℤ_[p]) : charPBinomPow p k (n • α) = (charPBinomPow p k α) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, charPBinomPow_add, ih, pow_succ]

theorem charPBinomPow_natCast_mul (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (n : ℕ) (α : ℤ_[p]) : charPBinomPow p k ((n : ℤ_[p]) * α) = (charPBinomPow p k α) ^ n := by
  rw [← nsmul_eq_mul, charPBinomPow_nsmul]

theorem charPBinomPow_neg_mul_cancel (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) : charPBinomPow p k (-α) * charPBinomPow p k α = 1 := by
  rw [← charPBinomPow_add, neg_add_cancel, charPBinomPow_zero]

theorem mul_charPBinomPow_neg_cancel (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) : charPBinomPow p k α * charPBinomPow p k (-α) = 1 := by
  rw [← charPBinomPow_add, add_neg_cancel, charPBinomPow_zero]

/-- `charPBinomPow p k α` bundled as an explicit unit in `k⟦X⟧ˣ` with inverse
`charPBinomPow p k (-α)`. -/
noncomputable def charPBinomUnit (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) : k⟦X⟧ˣ where
  val := charPBinomPow p k α
  inv := charPBinomPow p k (-α)
  val_inv := mul_charPBinomPow_neg_cancel p k α
  inv_val := charPBinomPow_neg_mul_cancel p k α

theorem isUnit_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) :
    IsUnit (charPBinomPow p k α) :=
  (charPBinomUnit p k α).isUnit

theorem charPBinomPow_neg_eq_invOfUnit (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (α : ℤ_[p]) :
    charPBinomPow p k (-α) = PowerSeries.invOfUnit (charPBinomPow p k α) 1 := by
  have h1 : charPBinomPow p k α * PowerSeries.invOfUnit (charPBinomPow p k α) 1 = 1 :=
    PowerSeries.mul_invOfUnit (charPBinomPow p k α) 1 (by simp)
  calc
    charPBinomPow p k (-α) =
        charPBinomPow p k (-α) *
          (charPBinomPow p k α * PowerSeries.invOfUnit (charPBinomPow p k α) 1) := by
      rw [h1, mul_one]
    _ = PowerSeries.invOfUnit (charPBinomPow p k α) 1 := by
      rw [← mul_assoc, charPBinomPow_neg_mul_cancel, one_mul]

/-- Over a field `k` of characteristic `p`, `t^{-\alpha}` equals `(t^\alpha)⁻¹` in `k⟦X⟧`. -/
theorem charPBinomPow_neg (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (α : ℤ_[p]) :
    charPBinomPow p k (-α) = (charPBinomPow p k α)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact charPBinomPow_neg_mul_cancel p k α

/-- Integer-multiple exponent law for `charPBinomPow` via `charPBinomUnit`. -/
theorem charPBinomPow_zsmul (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (m : ℤ) (α : ℤ_[p]) :
    charPBinomPow p k (m • α) = ((charPBinomUnit p k α ^ m : k⟦X⟧ˣ) : k⟦X⟧) := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
    exact charPBinomPow_nsmul p k n α
  | negSucc n =>
    rw [negSucc_zsmul, zpow_negSucc]
    have hu : (charPBinomUnit p k α ^ (n + 1))⁻¹ = charPBinomUnit p k (-((n + 1) • α)) := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
      change (charPBinomPow p k α) ^ (n + 1) * charPBinomPow p k (-((n + 1) • α)) = 1
      rw [← charPBinomPow_nsmul, mul_charPBinomPow_neg_cancel]
    exact (congrArg Units.val hu).symm

/-- Canonical `k`-algebra embedding `k⟦X⟧ →ₐ[k] LaurentSeries k` compatible with the default
`Algebra k (LaurentSeries k)` instance (`HahnSeries.powerSeriesAlgebra`). -/
noncomputable def powerSeriesToLaurentAlgHom (k : Type*) [Field k] :
    k⟦X⟧ →ₐ[k] LaurentSeries k :=
  { HahnSeries.ofPowerSeries ℤ k with
    commutes' := fun _ ↦ rfl }

/-- Image of $t^\alpha = (1 + X)^\alpha$ in `LaurentSeries k` (`k⸨X⸩ = k((t - 1))`) via the
canonical coercion `k⟦X⟧ → LaurentSeries k` (`HahnSeries.ofPowerSeries ℤ k`). -/
noncomputable def charPBinomLaurent (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (α : ℤ_[p]) : LaurentSeries k :=
  ((charPBinomPow p k α : k⟦X⟧) : LaurentSeries k)

theorem charPBinomLaurent_eq_algebraMap (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (α : ℤ_[p]) :
    charPBinomLaurent p k α = algebraMap k⟦X⟧ (LaurentSeries k) (charPBinomPow p k α) :=
  rfl

theorem charPBinomLaurent_eq_powerSeriesToLaurentAlgHom (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [CharP k p] (α : ℤ_[p]) :
    charPBinomLaurent p k α = powerSeriesToLaurentAlgHom k (charPBinomPow p k α) :=
  rfl

@[simp] theorem charPBinomLaurent_zero (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    charPBinomLaurent p k 0 = 1 := by simp [charPBinomLaurent, PowerSeries.coe_one]

@[simp] theorem charPBinomLaurent_one (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    charPBinomLaurent p k 1 = ((1 + X : k⟦X⟧) : LaurentSeries k) := by simp [charPBinomLaurent]

@[simp] theorem charPBinomLaurent_natCast (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (n : ℕ) :
    charPBinomLaurent p k (n : ℤ_[p]) = (((1 + X : k⟦X⟧) : LaurentSeries k)) ^ n := by
  rw [charPBinomLaurent, charPBinomPow_natCast, PowerSeries.coe_pow]

/-- **Exponential Group Law in $k((t - 1))$**: $t^{\alpha + \beta} = t^\alpha t^\beta$ in
`LaurentSeries k`. -/
theorem charPBinomLaurent_add (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (α β : ℤ_[p]) :
    charPBinomLaurent p k (α + β) = charPBinomLaurent p k α * charPBinomLaurent p k β := by
  rw [charPBinomLaurent, charPBinomPow_add, PowerSeries.coe_mul]
  rfl

theorem charPBinomLaurent_sum {ι : Type*} (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (s : Finset ι) (f : ι → ℤ_[p]) :
    charPBinomLaurent p k (∑ i ∈ s, f i) = ∏ i ∈ s, charPBinomLaurent p k (f i) := by
  rw [charPBinomLaurent, charPBinomPow_sum]
  exact map_prod (HahnSeries.ofPowerSeries ℤ k) (fun i ↦ charPBinomPow p k (f i)) s

@[simp] theorem charPBinomLaurent_ne_zero (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (α : ℤ_[p]) : charPBinomLaurent p k α ≠ 0 := by
  intro h
  have hmul : charPBinomLaurent p k α * charPBinomLaurent p k (-α) = 1 := by
    rw [← charPBinomLaurent_add, add_neg_cancel, charPBinomLaurent_zero]
  rw [h, zero_mul] at hmul
  exact zero_ne_one hmul

@[simp] theorem charPBinomLaurent_neg (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (α : ℤ_[p]) : charPBinomLaurent p k (-α) = (charPBinomLaurent p k α)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← charPBinomLaurent_add, neg_add_cancel, charPBinomLaurent_zero]

theorem charPBinomLaurent_sub (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (α β : ℤ_[p]) :
    charPBinomLaurent p k (α - β) = charPBinomLaurent p k α / charPBinomLaurent p k β := by
  rw [sub_eq_add_neg, charPBinomLaurent_add, charPBinomLaurent_neg, div_eq_mul_inv]

theorem charPBinomLaurent_nsmul (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (n : ℕ) (α : ℤ_[p]) : charPBinomLaurent p k (n • α) = (charPBinomLaurent p k α) ^ n := by
  rw [charPBinomLaurent, charPBinomPow_nsmul, PowerSeries.coe_pow]
  rfl

theorem charPBinomLaurent_zsmul (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (m : ℤ) (α : ℤ_[p]) : charPBinomLaurent p k (m • α) = (charPBinomLaurent p k α) ^ m := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, charPBinomLaurent_nsmul]
  | negSucc n => rw [negSucc_zsmul, zpow_negSucc, charPBinomLaurent_neg, charPBinomLaurent_nsmul]

@[simp] theorem charPBinomLaurent_intCast (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (m : ℤ) :
    charPBinomLaurent p k (m : ℤ_[p]) = (((1 + X : k⟦X⟧) : LaurentSeries k)) ^ m := by
  have hm : (m : ℤ_[p]) = m • (1 : ℤ_[p]) := (zsmul_one m).symm
  rw [hm, charPBinomLaurent_zsmul, charPBinomLaurent_one]

/-- In characteristic $p$, $(1 + X)^{p^N} - 1 = X^{p^N}$ in $k\llbracket X \rrbracket$. -/
theorem one_add_X_pow_char_pow_sub_one (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (N : ℕ) :
    (1 + X : k⟦X⟧) ^ (p ^ N) - 1 = X ^ (p ^ N) := by
  have hchar : CharP k⟦X⟧ p := charP_of_injective_ringHom PowerSeries.C_injective p
  rw [add_pow_char_pow, one_pow, add_sub_cancel_left]

/-- Integral Mahler-Amice dilation law on `ℤ_[p]⟦X⟧`: for all $a, \alpha \in \mathbb{Z}_p$,
$(1 + X)^{a\alpha}$ equals $(1 + Y)^\alpha$ evaluated at $Y = (1 + X)^a - 1$. -/
theorem binomialSeries_mul_eq_subst {p : ℕ} [Fact p.Prime] (a α : ℤ_[p]) :
    binomialSeries ℤ_[p] (a * α) =
      (binomialSeries ℤ_[p] α).subst (binomialSeries ℤ_[p] a - 1) := by
  have h := AbstractMeasure.amiceTransform_map_mulLeft (dirac ℤ_[p] α) a
  simpa only [map_dirac, ContinuousMap.coe_mulLeft, amiceTransform_dirac] using h

/-- Characteristic-`p` binomial substitution law: for all $a, \alpha \in \mathbb{Z}_p$,
$t^{a\alpha}$ is obtained by substituting $t^a - 1$ for $X$ in $t^\alpha$. -/
theorem charPBinomPow_mul_eq_subst (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (a α : ℤ_[p]) :
    charPBinomPow p k (a * α) =
      (charPBinomPow p k α).subst (charPBinomPow p k a - 1) := by
  have hsub : HasSubst (binomialSeries ℤ_[p] a - 1) :=
    TauCeti.hasSubst_binomialSeries_sub_one a
  rw [charPBinomPow, binomialSeries_mul_eq_subst]
  change MvPowerSeries.map (padicToCharP p k)
    ((binomialSeries ℤ_[p] α).subst (binomialSeries ℤ_[p] a - 1)) = _
  rw [PowerSeries.map_subst hsub]
  have hinner : MvPowerSeries.map (padicToCharP p k) (binomialSeries ℤ_[p] a - 1) =
      charPBinomPow p k a - 1 := by
    change PowerSeries.map (padicToCharP p k) (binomialSeries ℤ_[p] a - 1) = _
    rw [map_sub, map_one]
    rfl
  rw [hinner]
  rfl

/-- **Frobenius $p^N$-Power Law (Exponent Form)**: $t^{p^N \alpha} = (t^\alpha)^{p^N}$ in
$k\llbracket X \rrbracket$. -/
theorem charPBinomPow_p_pow_mul (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (N : ℕ) (α : ℤ_[p]) :
    charPBinomPow p k (((p : ℤ_[p]) ^ N) * α) = (charPBinomPow p k α) ^ (p ^ N) := by
  rw [← Nat.cast_pow, charPBinomPow_natCast_mul]

/-- **Frobenius $p^N$-Power Law (Substitution Form)**: substituting $X^{p^N}$ for $X$ in
$t^\alpha$ produces $(t^\alpha)^{p^N}$ over any commutative ring $k$ of characteristic $p$. -/
theorem subst_X_pow_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (N : ℕ) (α : ℤ_[p]) :
    (charPBinomPow p k α).subst (X ^ (p ^ N)) = (charPBinomPow p k α) ^ (p ^ N) := by
  have ha : charPBinomPow p k ((p : ℤ_[p]) ^ N) - 1 = (X : k⟦X⟧) ^ (p ^ N) := by
    rw [← Nat.cast_pow, charPBinomPow_natCast, one_add_X_pow_char_pow_sub_one]
  rw [← ha, ← charPBinomPow_mul_eq_subst, charPBinomPow_p_pow_mul]

/-! ### Part 2: $p^N$-Approximation Congruence and Distinct-Exponent Linear Independence -/

private lemma X_pow_dvd_subst_X_pow_sub_C {k : Type*} [CommRing k] {m : ℕ} (hm : m ≠ 0)
    (f : k⟦X⟧) :
    (X : k⟦X⟧) ^ m ∣ f.subst (X ^ m) - PowerSeries.C (PowerSeries.constantCoeff f) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, PowerSeries.coeff_subst_X_pow hm, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_C]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · have hndvd : ¬ m ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hn
    simp [hndvd, hn0]

/-- **Congruence Modulo $X^{p^N}$**: for every $\alpha \in \mathbb{Z}_p$ and $N \in \mathbb{N}$,
$t^\alpha \equiv (1 + X)^{\alpha.\mathrm{appr}\,N} \pmod{X^{p^N}}$ in $k\llbracket X \rrbracket$. -/
theorem X_pow_dvd_charPBinomPow_sub_pow_appr (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] (α : ℤ_[p]) (N : ℕ) :
    (X : k⟦X⟧) ^ (p ^ N) ∣ charPBinomPow p k α - (1 + X : k⟦X⟧) ^ (α.appr N) := by
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec N α)
  have hα : α = (α.appr N : ℤ_[p]) + (p : ℤ_[p]) ^ N * γ := by
    linear_combination hγ
  have hpow : charPBinomPow p k α =
      (1 + X : k⟦X⟧) ^ (α.appr N) * (charPBinomPow p k γ).subst (X ^ (p ^ N)) := by
    conv_lhs => rw [hα]
    rw [charPBinomPow_add, charPBinomPow_natCast, charPBinomPow_p_pow_mul,
      ← subst_X_pow_charPBinomPow]
  have hdecomp :
      charPBinomPow p k α - (1 + X : k⟦X⟧) ^ (α.appr N) =
        (1 + X : k⟦X⟧) ^ (α.appr N) * ((charPBinomPow p k γ).subst (X ^ (p ^ N)) - 1) := by
    rw [hpow, mul_sub, mul_one]
  rw [hdecomp]
  refine dvd_mul_of_dvd_right ?_ _
  have hpN : p ^ N ≠ 0 := pow_ne_zero N (Fact.out : p.Prime).ne_zero
  have hC := X_pow_dvd_subst_X_pow_sub_C hpN (charPBinomPow p k γ)
  rwa [constantCoeff_charPBinomPow, map_one] at hC

private lemma appr_eq_of_le_of_appr_eq {p : ℕ} [Fact p.Prime] {m N : ℕ} (hm : m ≤ N)
    {x y : ℤ_[p]} (hxy : x.appr m ≤ y.appr m) (hN : x.appr N = y.appr N) :
    x.appr m = y.appr m := by
  have hx_le : x.appr m ≤ x.appr N := PadicInt.appr_mono x hm
  have hy_le : y.appr m ≤ y.appr N := PadicInt.appr_mono y hm
  have hd1 : p ^ m ∣ y.appr N - x.appr m := hN ▸ PadicInt.dvd_appr_sub_appr x m N hm
  have hd2 : p ^ m ∣ y.appr N - y.appr m := PadicInt.dvd_appr_sub_appr y m N hm
  have hsub_eq : (y.appr N - x.appr m) - (y.appr N - y.appr m) = y.appr m - x.appr m := by
    omega
  have hd_diff : p ^ m ∣ y.appr m - x.appr m := hsub_eq ▸ Nat.dvd_sub hd1 hd2
  have hlt : y.appr m - x.appr m < p ^ m :=
    lt_of_le_of_lt (Nat.sub_le _ _) (PadicInt.appr_lt y m)
  have hzero : y.appr m - x.appr m = 0 := Nat.eq_zero_of_dvd_of_lt hd_diff hlt
  omega

/-- Distinctness of $p$-adic canonical approximations persists from level $m$ to every level
$N \ge m$. -/
theorem appr_ne_of_le {p : ℕ} [Fact p.Prime] {m N : ℕ} (hm : m ≤ N) {α β : ℤ_[p]}
    (hne : α.appr m ≠ β.appr m) :
    α.appr N ≠ β.appr N := by
  intro hN
  rcases le_total (α.appr m) (β.appr m) with hle | hle
  · exact hne (appr_eq_of_le_of_appr_eq hm hle hN)
  · exact hne (appr_eq_of_le_of_appr_eq hm hle hN.symm).symm

/-- Distinct $p$-adic integers have distinct canonical approximations at some finite level $m$. -/
theorem exists_appr_ne_of_ne {p : ℕ} [Fact p.Prime] {α β : ℤ_[p]} (hne : α ≠ β) :
    ∃ m : ℕ, α.appr m ≠ β.appr m := by
  by_contra hall
  have heq : ∀ m : ℕ, α.appr m = β.appr m :=
    fun m ↦ not_ne_iff.mp (fun h ↦ hall ⟨m, h⟩)
  apply hne
  rw [← PadicInt.ext_of_toZModPow]
  intro m
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  have hmem := Ideal.sub_mem _ (PadicInt.appr_spec m α) (PadicInt.appr_spec m β)
  rwa [heq m, sub_sub_sub_cancel_right] at hmem

/-- For any finite set $s \subseteq \mathbb{Z}_p$, there exists a truncation level
$N \in \mathbb{N}$ such that $\alpha \mapsto \alpha.\mathrm{appr}\,N$ is injective on $s$. -/
theorem exists_injOn_appr_finset {p : ℕ} [Fact p.Prime] (s : Finset ℤ_[p]) :
    ∃ N : ℕ, Set.InjOn (fun α : ℤ_[p] ↦ α.appr N) s := by
  classical
  have hex : ∀ x : { ab : ℤ_[p] × ℤ_[p] // ab ∈ s.offDiag },
      ∃ m : ℕ, x.1.1.appr m ≠ x.1.2.appr m :=
    fun x ↦ exists_appr_ne_of_ne (Finset.mem_offDiag.mp x.2).2.2
  choose m hm using hex
  refine ⟨s.offDiag.attach.sup m, fun α hα β hβ hEq ↦ ?_⟩
  by_contra hne
  let x : { ab : ℤ_[p] × ℤ_[p] // ab ∈ s.offDiag } :=
    ⟨(α, β), Finset.mem_offDiag.mpr ⟨hα, hβ, hne⟩⟩
  exact appr_ne_of_le (Finset.le_sup (Finset.mem_attach _ x)) (hm x) hEq

/-- **Distinct-Exponent Linear Independence in $k\llbracket X \rrbracket$** (Sinnott 1984,
§2, Lang, GTM 121, Ch. 16 §2): over any commutative ring $k$ of characteristic $p$, the family
$\{t^\alpha\}_{\alpha \in \mathbb{Z}_p}$ is linearly independent over $k$. -/
theorem linearIndependent_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] :
    LinearIndependent k (charPBinomPow p k) := by
  rw [linearIndependent_iff']
  intro s c hrel α₀ hα₀
  obtain ⟨N, hinj⟩ := exists_injOn_appr_finset s
  set P : k[X] := ∑ α ∈ s, c α • (1 + Polynomial.X : k[X]) ^ (α.appr N)
  have hP_coe : (P : k⟦X⟧) = ∑ α ∈ s, c α • (1 + X : k⟦X⟧) ^ (α.appr N) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_smul, Polynomial.coe_pow,
      Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  have hdvd : (X : k⟦X⟧) ^ (p ^ N) ∣ (P : k⟦X⟧) := by
    have hdiff :
        (P : k⟦X⟧) = -(∑ α ∈ s, c α • (charPBinomPow p k α - (1 + X : k⟦X⟧) ^ (α.appr N))) := by
      rw [hP_coe]
      simp only [smul_sub, Finset.sum_sub_distrib, hrel, zero_sub, neg_neg]
    rw [hdiff, dvd_neg]
    refine Finset.dvd_sum fun α _ ↦ ?_
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_right (X_pow_dvd_charPBinomPow_sub_pow_appr p k α N) _
  have hP_zero : P = 0 := by
    ext m
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge m (p ^ N) with hm | hm
    · have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd m hm
      rwa [Polynomial.coeff_coe] at h0
    · change Polynomial.lcoeff k m P = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_one_add_X_pow]
      have hlt : α.appr N < m := lt_of_lt_of_le (PadicInt.appr_lt α N) hm
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, smul_zero]
  have hQ_zero : ∑ α ∈ s, c α • (Polynomial.X : k[X]) ^ (α.appr N) = 0 := by
    have heval := congrArg (Polynomial.aeval (Polynomial.X - 1 : k[X])) hP_zero
    simpa [P, add_sub_cancel] using heval
  have hcoeff := congrArg (Polynomial.lcoeff k (α₀.appr N)) hQ_zero
  rw [map_zero, map_sum, Finset.sum_eq_single α₀] at hcoeff
  · rw [map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
      at hcoeff
    exact hcoeff
  · intro α hα hne
    have happr_ne : α₀.appr N ≠ α.appr N := fun h ↦ hne (hinj hα hα₀ h.symm)
    rw [map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ite_eq_right happr_ne, smul_zero]
  · intro hnot
    exact absurd hα₀ hnot

/-- **Distinct-Exponent Linear Independence in $k((t - 1))$**: over any field $k$ of
characteristic $p$, the family $\{t^\alpha\}_{\alpha \in \mathbb{Z}_p}$ in `LaurentSeries k` is
linearly independent over $k$. -/
theorem linearIndependent_charPBinomLaurent (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] :
    LinearIndependent k (charPBinomLaurent p k) := by
  rw [linearIndependent_iff']
  intro s c hrel
  have hrel' : HahnSeries.ofPowerSeries ℤ k (∑ i ∈ s, c i • charPBinomPow p k i) =
      HahnSeries.ofPowerSeries ℤ k 0 := by
    rw [map_zero, map_sum]
    simpa only [← PowerSeries.coe_smul, charPBinomLaurent] using hrel
  exact linearIndependent_iff'.mp (linearIndependent_charPBinomPow p k) s c
    (HahnSeries.ofPowerSeries_injective hrel')

/-- Over any nontrivial commutative ring $k$ of characteristic $p$, the exponent map
$\alpha \mapsto t^\alpha \in k\llbracket X \rrbracket$ is injective on $\mathbb{Z}_p$. -/
theorem charPBinomPow_injective (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Nontrivial k]
    [CharP k p] :
    Function.Injective (charPBinomPow p k) :=
  (linearIndependent_charPBinomPow p k).injective

/-- Over any field $k$ of characteristic $p$, the exponent map
$\alpha \mapsto t^\alpha \in k((t - 1))$ is injective on $\mathbb{Z}_p$. -/
theorem charPBinomLaurent_injective (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    Function.Injective (charPBinomLaurent p k) :=
  (linearIndependent_charPBinomLaurent p k).injective

/-! ### Part 3: Sinnott-Mahler Algebraic Independence Theorem -/

/-- A family $\alpha : \iota \to \mathbb{Z}_p$ is $\mathbb{Z}$-linearly independent in
$\mathbb{Z}_p$ if and only if its image in $\mathbb{Q}_p$ is $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_int_iff_rat {p : ℕ} [Fact p.Prime] {ι : Type*} (α : ι → ℤ_[p]) :
    LinearIndependent ℤ α ↔ LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p])) := by
  have hinj : Function.Injective (PadicInt.Coe.ringHom (p := p)).toIntLinearMap :=
    fun _ _ h ↦ PadicInt.coe_inj.mp h
  have hker : LinearMap.ker (PadicInt.Coe.ringHom (p := p)).toIntLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have h1 : LinearIndependent ℤ α ↔ LinearIndependent ℤ (fun i ↦ (α i : ℚ_[p])) :=
    (LinearMap.linearIndependent_iff (PadicInt.Coe.ringHom (p := p)).toIntLinearMap hker).symm
  exact h1.trans (LinearIndependent.iff_fractionRing ℤ ℚ)

/-- Evaluating a monomial $c X^e \in k[X_i]_{i \in \iota}$ at the family
$i \mapsto t^{\alpha_i} \in k\llbracket X \rrbracket$ yields
$c \cdot t^{\sum_{i \in \mathrm{supp}(e)} e_i \alpha_i}$. -/
theorem aeval_monomial_charPBinomPow {ι : Type*} (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    [CharP k p] (α : ι → ℤ_[p]) (e : ι →₀ ℕ) (c : k) :
    MvPolynomial.aeval (fun i ↦ charPBinomPow p k (α i)) (MvPolynomial.monomial e c) =
      c • charPBinomPow p k (∑ i ∈ e.support, (e i : ℤ_[p]) * α i) := by
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  congr 1
  rw [Finsupp.prod, charPBinomPow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [charPBinomPow_natCast_mul]

/-- **Sinnott-Mahler Algebraic Independence in $k\llbracket X \rrbracket$ ($\mathbb{Z}$-form)**:
if $\alpha : \iota \to \mathbb{Z}_p$ is $\mathbb{Z}$-linearly independent, then
$\{t^{\alpha_i}\}_{i \in \iota}$ is algebraically independent over $k$. -/
theorem algebraicIndependent_charPBinomPow_of_int {ι : Type*} (p : ℕ) [Fact p.Prime]
    (k : Type*) [CommRing k] [CharP k p] (α : ι → ℤ_[p]) (hα : LinearIndependent ℤ α) :
    AlgebraicIndependent k (fun i ↦ charPBinomPow p k (α i)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let expMap : (ι →₀ ℕ) → ℤ_[p] := fun e ↦ ∑ i ∈ e.support, (e i : ℤ_[p]) * α i
  have hexp_eq : ∀ e : ι →₀ ℕ,
      expMap e = (Finsupp.linearCombination ℤ α) (e.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
    intro e
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.sum, expMap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [natCast_zsmul, nsmul_eq_mul]
  have hexp_inj : Function.Injective expMap := by
    intro e₁ e₂ heq
    rw [hexp_eq, hexp_eq] at heq
    have hm := linearIndependent_iff_injective_finsuppLinearCombination.mp hα heq
    exact Finsupp.mapRange_injective (Nat.cast : ℕ → ℤ) Nat.cast_zero Nat.cast_injective hm
  have hlin : LinearIndependent k (fun e : ι →₀ ℕ ↦ charPBinomPow p k (expMap e)) :=
    (linearIndependent_charPBinomPow p k).comp expMap hexp_inj
  have hsum : ∑ e ∈ P.support, P.coeff e • charPBinomPow p k (expMap e) = 0 := by
    have hterm : ∀ e : ι →₀ ℕ,
        P.coeff e • charPBinomPow p k (expMap e) =
          MvPolynomial.aeval (fun i ↦ charPBinomPow p k (α i))
            (MvPolynomial.monomial e (P.coeff e)) :=
      fun e ↦ (aeval_monomial_charPBinomPow p k α e (P.coeff e)).symm
    simp_rw [hterm]
    rw [← map_sum, MvPolynomial.support_sum_monomial_coeff P]
    exact hP
  have hcoeffs := linearIndependent_iff'.mp hlin P.support (fun e ↦ P.coeff e) hsum
  refine MvPolynomial.ext P 0 fun e ↦ ?_
  change P.coeff e = 0
  by_cases he : e ∈ P.support
  · exact hcoeffs e he
  · exact MvPolynomial.notMem_support_iff.mp he

/-- **Sinnott-Mahler Algebraic Independence in $k\llbracket X \rrbracket$** (Sinnott 1984,
Proposition 2.1, Lang, GTM 121, Ch. 16 §2-§3): if $(\alpha_i)_{i \in \iota}$ in $\mathbb{Z}_p$ is
$\mathbb{Q}$-linearly independent in $\mathbb{Q}_p$, then $\{t^{\alpha_i}\}_{i \in \iota}$ is
algebraically independent over $k$ in $k\llbracket X \rrbracket$. -/
theorem algebraicIndependent_charPBinomPow {ι : Type*} (p : ℕ) [Fact p.Prime] (k : Type*)
    [CommRing k] [CharP k p] (α : ι → ℤ_[p])
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) :
    AlgebraicIndependent k (fun i ↦ charPBinomPow p k (α i)) :=
  algebraicIndependent_charPBinomPow_of_int p k α ((linearIndependent_int_iff_rat α).mpr hα)

/-- **Sinnott-Mahler Algebraic Independence in $k((t - 1))$ ($\mathbb{Z}$-form)**: over any field
$k$ of characteristic $p$, if $\alpha : \iota \to \mathbb{Z}_p$ is $\mathbb{Z}$-linearly
independent, then $\{t^{\alpha_i}\}_{i \in \iota}$ is algebraically independent over $k$ in
`LaurentSeries k`. -/
theorem algebraicIndependent_charPBinomLaurent_of_int {ι : Type*} (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] (α : ι → ℤ_[p]) (hα : LinearIndependent ℤ α) :
    AlgebraicIndependent k (fun i ↦ charPBinomLaurent p k (α i)) := by
  have heq : (fun i ↦ charPBinomLaurent p k (α i)) =
      powerSeriesToLaurentAlgHom k ∘ (fun i ↦ charPBinomPow p k (α i)) :=
    funext fun i ↦ charPBinomLaurent_eq_powerSeriesToLaurentAlgHom p k (α i)
  rw [heq]
  exact (AlgHom.algebraicIndependent_iff (powerSeriesToLaurentAlgHom k)
    HahnSeries.ofPowerSeries_injective).mpr (algebraicIndependent_charPBinomPow_of_int p k α hα)

/-- **Sinnott-Mahler Algebraic Independence Theorem in $k((t - 1))$** (Sinnott 1984,
Proposition 2.1, Lang, GTM 121, Ch. 16 §2-§3): over any field $k$ of characteristic $p$, if
$(\alpha_i)_{i \in \iota}$ in $\mathbb{Z}_p$ is $\mathbb{Q}$-linearly independent in
$\mathbb{Q}_p$, then $\{t^{\alpha_i}\}_{i \in \iota}$ is algebraically independent over $k$ in
`LaurentSeries k` (`k⸨X⸩`). -/
theorem algebraicIndependent_charPBinomLaurent {ι : Type*} (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [CharP k p] (α : ι → ℤ_[p])
    (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[p]))) :
    AlgebraicIndependent k (fun i ↦ charPBinomLaurent p k (α i)) :=
  algebraicIndependent_charPBinomLaurent_of_int p k α ((linearIndependent_int_iff_rat α).mpr hα)

/-- Single-exponent transcendence in $k\llbracket X \rrbracket$: for every nonzero
$\alpha \in \mathbb{Z}_p$, $t^\alpha$ is transcendental over $k$. -/
theorem transcendental_charPBinomPow (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    {α : ℤ_[p]} (hα : α ≠ 0) :
    Transcendental k (charPBinomPow p k α) := by
  have hlin : LinearIndependent ℚ (fun _ : Unit ↦ (α : ℚ_[p])) :=
    linearIndependent_unique_iff.mpr (PadicInt.coe_ne_zero.mpr hα)
  exact (algebraicIndependent_charPBinomPow p k (fun _ : Unit ↦ α) hlin).transcendental ()

/-- **Single-Exponent Transcendence in $k((t - 1))$**: over any field $k$ of characteristic $p$
and every nonzero $\alpha \in \mathbb{Z}_p$, $t^\alpha \in k((t - 1))$ is transcendental
over $k$. -/
theorem transcendental_charPBinomLaurent (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    {α : ℤ_[p]} (hα : α ≠ 0) :
    Transcendental k (charPBinomLaurent p k α) := by
  have hlin : LinearIndependent ℚ (fun _ : Unit ↦ (α : ℚ_[p])) :=
    linearIndependent_unique_iff.mpr (PadicInt.coe_ne_zero.mpr hα)
  exact (algebraicIndependent_charPBinomLaurent p k (fun _ : Unit ↦ α) hlin).transcendental ()

/-! ### Part 4: Concrete Non-Vacuity Witnesses and Sharpness for Dependent Exponents -/

/-- Unconditional concrete transcendence witness at $p = 2$, $k = \mathbb{F}_2$, $\alpha = 1$. -/
theorem transcendental_charPBinomLaurent_zmod_two :
    Transcendental (ZMod 2) (charPBinomLaurent 2 (ZMod 2) 1) :=
  transcendental_charPBinomLaurent 2 (ZMod 2) one_ne_zero

/-- Unconditional concrete transcendence witness at $p = 3$, $k = \mathbb{F}_3$, $\alpha = 1$. -/
theorem transcendental_charPBinomLaurent_zmod_three :
    Transcendental (ZMod 3) (charPBinomLaurent 3 (ZMod 3) 1) :=
  transcendental_charPBinomLaurent 3 (ZMod 3) one_ne_zero

/-- Unconditional concrete algebraic independence witness on `Fin 1` at $p = 2$,
$k = \mathbb{F}_2$. -/
theorem algebraicIndependent_fin_one_zmod_two :
    AlgebraicIndependent (ZMod 2) (fun _ : Fin 1 ↦ charPBinomLaurent 2 (ZMod 2) 1) :=
  algebraicIndependent_charPBinomLaurent 2 (ZMod 2) (fun _ : Fin 1 ↦ 1)
    (linearIndependent_unique_iff.mpr one_ne_zero)

/-- Unconditional concrete algebraic independence witness on `Fin 1` at $p = 3$,
$k = \mathbb{F}_3$. -/
theorem algebraicIndependent_fin_one_zmod_three :
    AlgebraicIndependent (ZMod 3) (fun _ : Fin 1 ↦ charPBinomLaurent 3 (ZMod 3) 1) :=
  algebraicIndependent_charPBinomLaurent 3 (ZMod 3) (fun _ : Fin 1 ↦ 1)
    (linearIndependent_unique_iff.mpr one_ne_zero)

/-- Sharpness of $\mathbb{Q}$-linear independence (hypothesis side): the exponent pair
$\alpha = (1, 2) : \mathrm{Fin}\,2 \to \mathbb{Z}_p$ is $\mathbb{Q}$-linearly dependent in
$\mathbb{Q}_p$. -/
theorem not_linearIndependent_rat_one_two (p : ℕ) [Fact p.Prime] :
    ¬ LinearIndependent ℚ (fun i : Fin 2 ↦ ((![(1 : ℤ_[p]), 2] i : ℤ_[p]) : ℚ_[p])) := by
  intro hlin
  have hsum :
      ∑ i : Fin 2, (![(-2 : ℚ), 1] i) • ((![(1 : ℤ_[p]), 2] i : ℤ_[p]) : ℚ_[p]) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PadicInt.coe_one, one_smul]
    have htwo : ((2 : ℤ_[p]) : ℚ_[p]) = (2 : ℚ_[p]) := by
      simpa using PadicInt.coe_natCast (p := p) 2
    rw [htwo]
    norm_num
  have hzero := linearIndependent_iff'.mp hlin Finset.univ ![(-2 : ℚ), 1] hsum 1 (Finset.mem_univ 1)
  exact one_ne_zero hzero

/-- Explicit nonzero polynomial $X_0^2 - X_1 \in k[X_0, X_1]$ vanishing on $(t^1, t^2)$ in
`LaurentSeries k`. -/
theorem aeval_sq_sub_charPBinomLaurent_one_two (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] :
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≠ 0 ∧
      MvPolynomial.aeval (fun i : Fin 2 ↦ charPBinomLaurent p k (![(1 : ℤ_[p]), 2] i))
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = 0 := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have hev := congrArg (MvPolynomial.eval ![(0 : k), 1]) hzero
    simp only [map_sub, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero] at hev
    have h1 : (-1 : k) = 0 := by linear_combination hev
    exact one_ne_zero (neg_eq_zero.mp h1)
  · simp only [map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have htwo : (2 : ℤ_[p]) = 1 + 1 := one_add_one_eq_two.symm
    rw [htwo, charPBinomLaurent_add, sq, sub_self]

/-- **Sharpness of $\mathbb{Q}$-Linear Independence (Conclusion Side)**: for the
$\mathbb{Q}$-linearly dependent pair $\alpha = (1, 2) : \mathrm{Fin}\,2 \to \mathbb{Z}_p$, the
Laurent-series pair $(t^1, t^2)$ is NOT algebraically independent over $k$. -/
theorem not_algebraicIndependent_charPBinomLaurent_one_two (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [CharP k p] :
    ¬ AlgebraicIndependent k (fun i : Fin 2 ↦ charPBinomLaurent p k (![(1 : ℤ_[p]), 2] i)) := by
  intro halg
  obtain ⟨hne, heval⟩ := aeval_sq_sub_charPBinomLaurent_one_two p k
  exact hne (halg.eq_zero_of_aeval_eq_zero _ heval)

end Iwasawa.FrobeniusBinomial

end
