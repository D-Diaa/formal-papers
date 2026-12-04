module

public import PaperLib.NumberTheory.LSeries.SelfDual
public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.ModularForms.LFunction.Sign

/-!
# Symmetric-Power L-Functions of Modular Newforms

Symmetric-power $L$-functions $L(s, \mathrm{Sym}^m f)$ of a normalized modular newform
`f : HeckeRing.GL2.Newform N k`:

1. **Unitary Satake parameters & local factors**: `Newform.unitarySatakeParameters`, canonical
   `Quot.lift` definitions of `symmPowerLocalInvSeries`, `symmPowerLocalFactor`, and
   `symmPowerLogDerivCoeffAt` on unordered pairs (without `Classical.choice`), global Dirichlet
   coefficients `Newform.symmPowerCoeff`, and log-derivative coefficients
   `Newform.symmPowerLogDerivCoeff`, with specializations at $m = 0$ and $m = 1$.
2. **Analytic Euler product & $-\frac{L'}{L}$ on $\mathrm{Re}(s) > 1$**: under
   `ModularForm.HasDeligneGoodPrimeBound`, unitary Satake parameters satisfy $\|\alpha\| \le 1$
   (equality at good primes), `LSeries (f.symmPowerCoeff m)` converges absolutely and does not
   vanish on $\mathrm{Re}(s) > 1$, equals its `HasProd` Euler product, and satisfies
   $-\frac{L'}{L}(s, \mathrm{Sym}^m f) =
     \sum_{n \ge 1} \Lambda_{\mathrm{Sym}^m f}(n)\Lambda(n) n^{-s}$.
3. **Archimedean gamma factors & `AnalyticLFunctionData`**: `symmPowerConductor`,
   `symmPowerGammaR`, `symmPowerGammaC`, `Newform.symmPowerLData`, unconditional self-duality
   when `f.χ = 1`, comparison with the normal-form Riemann zeta card at $m = 0$, and unconditional
   analytic properties at $m = 1$ under standard Lean axioms.

## Main declarations

- `HeckeRing.GL2.Newform.unitarySatakeParameters`,
  `HeckeRing.GL2.Newform.card_unitarySatakeParameters`,
  `HeckeRing.GL2.Newform.sum_unitarySatakeParameters`,
  `HeckeRing.GL2.Newform.prod_unitarySatakeParameters`,
  `HeckeRing.GL2.Newform.unitarySatakeParameters_of_not_coprime`.
- `HeckeRing.GL2.Newform.symmPowerLocalInvSeries`, `HeckeRing.GL2.Newform.symmPowerLocalFactor`,
  `HeckeRing.GL2.Newform.symmPowerLogDerivCoeffAt`.
- `HeckeRing.GL2.Newform.symmPowerCoeff`, `HeckeRing.GL2.Newform.symmPowerLogDerivCoeff`,
  `HeckeRing.GL2.Newform.symmPowerCoeff_zero`, `HeckeRing.GL2.Newform.symmPowerCoeff_one`,
  `HeckeRing.GL2.Newform.symmPowerCoeff_mul`, `HeckeRing.GL2.Newform.symmPowerCoeff_prime_pow`,
  `HeckeRing.GL2.Newform.symmPowerCoeff_zero_eq_zeta`,
  `HeckeRing.GL2.Newform.symmPowerCoeff_one_eq_unitary`,
  `HeckeRing.GL2.Newform.symmPowerLogDerivCoeff_prime_pow`,
  `HeckeRing.GL2.Newform.symmPowerLogDerivCoeff_zero_eq`,
  `HeckeRing.GL2.Newform.symmPowerLogDerivCoeff_of_eq_pair`.
- `HeckeRing.GL2.Newform.norm_mem_unitarySatakeParameters_le_one`,
  `HeckeRing.GL2.Newform.norm_mem_unitarySatakeParameters_eq_one`,
  `HeckeRing.GL2.Newform.LSeriesSummable_symmPowerCoeff`,
  `HeckeRing.GL2.Newform.LSeries_eulerProduct_hasProd_symmPowerCoeff`,
  `HeckeRing.GL2.Newform.LSeries_symmPowerCoeff_ne_zero`,
  `HeckeRing.GL2.Newform.LSeriesSummable_symmPowerLogDerivCoeff_mul_vonMangoldt`,
  `HeckeRing.GL2.Newform.neg_logDeriv_LSeries_symmPowerCoeff_eq`.
- `HeckeRing.GL2.Newform.symmPowerConductor`, `HeckeRing.GL2.Newform.symmPowerGammaR`,
  `HeckeRing.GL2.Newform.symmPowerGammaC`, `HeckeRing.GL2.Newform.symmPowerLData`,
  `HeckeRing.GL2.Newform.symmPowerLData_isSelfDual_of_χ_eq_one`,
  `HeckeRing.GL2.Newform.symmPowerLData_zero_eq`,
  `HeckeRing.GL2.Newform.symmPowerLData_zero_eqOffZero_riemannZetaData`,
  `HeckeRing.GL2.Newform.symmPowerLData_one_analytic_props`.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter MeasureTheory Polynomial Topology UpperHalfPlane
open scoped ArithmeticFunction.zeta

namespace HeckeRing.GL2.Newform

/-! ### 1. Unitary Normalization and Canonical Pair Lifting -/

section UnitarySatake

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The **unitarily normalized Satake parameters** of `f` at `p`, dividing by
`p ^ ((k - 1) / 2)`. -/
def unitarySatakeParameters (f : Newform N k) (p : ℕ) : Multiset ℂ :=
  (f.satakeParameters p).map (· / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))

/-- Definitional expansion of `Newform.unitarySatakeParameters`. -/
theorem unitarySatakeParameters_def (f : Newform N k) (p : ℕ) :
    f.unitarySatakeParameters p =
      (f.satakeParameters p).map (· / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) := (rfl)

/-- There are two unitarily normalized Satake parameters at every `p`. -/
@[simp] theorem card_unitarySatakeParameters (f : Newform N k) (p : ℕ) :
    (f.unitarySatakeParameters p).card = 2 := by
  rw [unitarySatakeParameters_def, Multiset.card_map, f.card_satakeParameters p]

/-- The unitarily normalized Satake parameters at `p` form an unordered pair. -/
theorem exists_unitarySatakeParameters_eq_pair (f : Newform N k) (p : ℕ) :
    ∃ α β : ℂ, f.unitarySatakeParameters p = {α, β} :=
  Multiset.card_eq_two.mp (f.card_unitarySatakeParameters p)

/-- The unitarily normalized Satake parameters at `p` sum to `a_p / p ^ ((k - 1) / 2)`. -/
@[simp] theorem sum_unitarySatakeParameters (f : Newform N k) (p : ℕ) :
    (f.unitarySatakeParameters p).sum =
      (qExpansion 1 f.toCuspForm).coeff p / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  let c : ℂ := (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  rw [unitarySatakeParameters_def, show (fun x : ℂ ↦ x / c) = (· * c⁻¹) from
      funext (div_eq_mul_inv · c), Multiset.sum_map_mul_right, Multiset.map_id',
    f.sum_satakeParameters p, ← div_eq_mul_inv]

private lemma ofReal_rpow_half_sq_complex (p : ℕ) (k : ℤ) :
    (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ^ 2 = (p : ℂ) ^ (k - 1) := by
  have hk : (((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by push_cast; ring
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), hk,
    Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]

/-- For `p ≠ 0`, the product of `f.unitarySatakeParameters p` is `f.dirichletLift p`. -/
@[simp] theorem prod_unitarySatakeParameters (f : Newform N k) {p : ℕ} (hp : p ≠ 0) :
    (f.unitarySatakeParameters p).prod = f.dirichletLift p := by
  obtain ⟨α, β, h⟩ := f.exists_satakeParameters_eq_pair p
  obtain ⟨-, hprod⟩ := (f.satakeParameters_eq_pair_iff p).mp h
  let c : ℂ := (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
  rw [unitarySatakeParameters_def, h, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    show (α / c) * (β / c) = (α * β) / c ^ 2 by ring, hprod, ofReal_rpow_half_sq_complex p k,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp))]

/-- Characterization of `{α, β}` as `f.unitarySatakeParameters p` at `p ≠ 0`. -/
theorem unitarySatakeParameters_eq_pair_iff (f : Newform N k) {p : ℕ} (hp : p ≠ 0) {α β : ℂ} :
    f.unitarySatakeParameters p = {α, β} ↔
      α + β = (qExpansion 1 f.toCuspForm).coeff p /
          (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ∧ α * β = f.dirichletLift p := by
  refine ⟨fun h ↦ ?_, fun ⟨hsum, hprod⟩ ↦ ?_⟩
  · have hs := congrArg Multiset.sum h; have hp' := congrArg Multiset.prod h
    rw [f.sum_unitarySatakeParameters p, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton] at hs
    rw [f.prod_unitarySatakeParameters hp, Multiset.insert_eq_cons, Multiset.prod_cons,
      Multiset.prod_singleton] at hp'
    exact ⟨hs.symm, hp'.symm⟩
  · obtain ⟨γ, η, hγη⟩ := f.exists_unitarySatakeParameters_eq_pair p
    have hs : γ + η = α + β := by
      rw [hsum]; simpa [Multiset.insert_eq_cons] using
        (congrArg Multiset.sum hγη).symm.trans (f.sum_unitarySatakeParameters p)
    have hp' : γ * η = α * β := by
      rw [hprod]; simpa [Multiset.insert_eq_cons] using
        (congrArg Multiset.prod hγη).symm.trans (f.prod_unitarySatakeParameters hp)
    have hroots : ∀ {u v : ℂ},
        (Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) :
          ℂ[X]).roots = {u, v} ↔ u + v = α + β ∧ u * v = α * β := by
      intro u v
      have hpoly : (Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X +
          Polynomial.C (α * β) : ℂ[X]) = Polynomial.C 1 * Polynomial.X ^ 2 +
            Polynomial.C (-(α + β)) * Polynomial.X + Polynomial.C (α * β) := by
        rw [map_neg, map_add, map_one]; ring
      rw [hpoly, roots_quadratic_eq_pair_iff_of_ne_zero one_ne_zero]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linear_combination a, by linear_combination -b⟩,
        fun ⟨a, b⟩ ↦ ⟨by linear_combination a, by linear_combination -b⟩⟩
    rw [hγη, ← (hroots (u := γ) (v := η)).mpr ⟨hs, hp'⟩,
      (hroots (u := α) (v := β)).mpr ⟨rfl, rfl⟩]

/-- At `¬ p.Coprime N`, `f.unitarySatakeParameters p` is `{a_p / p ^ ((k - 1) / 2), 0}`. -/
theorem unitarySatakeParameters_of_not_coprime (f : Newform N k) {p : ℕ} (hpN : ¬ p.Coprime N) :
    f.unitarySatakeParameters p =
      {(qExpansion 1 f.toCuspForm).coeff p / (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ), 0} := by
  rw [unitarySatakeParameters_def, f.satakeParameters_of_not_coprime hpN, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, zero_div, ← Multiset.insert_eq_cons]

end UnitarySatake

section PairLift

private def pairListFn {α : Type*} (g : ℂ → ℂ → α) (default : α) : List ℂ → α
  | [x, y] => g x y
  | _ => default

private lemma pairListFn_perm {α : Type*} (g : ℂ → ℂ → α) (hg : ∀ x y, g x y = g y x)
    (default : α) {l₁ l₂ : List ℂ} (h : List.Perm l₁ l₂) :
    pairListFn g default l₁ = pairListFn g default l₂ := by
  induction h with
  | nil => rfl
  | @cons a l₁ l₂ h _ => cases l₁ with
    | nil => rw [List.perm_nil.mp h.symm]
    | cons b l₁' => cases l₁' with
      | nil => rw [List.perm_singleton.mp h.symm]
      | cons c l₁'' =>
        have hlen := h.length_eq
        cases l₂ with | nil => simp at hlen | cons b' l₂' =>
          cases l₂' with | nil => simp at hlen | cons c' l₂'' => rfl
  | swap x y l => cases l with | nil => dsimp [pairListFn]; exact (hg x y).symm | cons _ _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def pairMultisetLift {α : Type*} (g : ℂ → ℂ → α) (hg : ∀ x y, g x y = g y x)
    (default : α) (s : Multiset ℂ) : α :=
  Quot.lift (pairListFn g default) (fun _ _ h ↦ pairListFn_perm g hg default h) s

private lemma pairMultisetLift_map_conj {α : Type*} (g : ℂ → ℂ → α) (hg : ∀ x y, g x y = g y x)
    (default : α) (s : Multiset ℂ) : pairMultisetLift g hg default (s.map conj) =
      pairMultisetLift (fun x y ↦ g (conj x) (conj y)) (fun x y ↦ hg (conj x) (conj y))
        default s := by
  induction s using Quot.inductionOn with
  | h l => rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l'⟩⟩⟩ <;> rfl

private def symmPowerLocalInvSeriesFn (m : ℕ) (α β : ℂ) : PowerSeries ℂ :=
  ∏ j ∈ Finset.range (m + 1), PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)

private lemma symmPowerLocalInvSeriesFn_comm (m : ℕ) (α β : ℂ) :
    symmPowerLocalInvSeriesFn m α β = symmPowerLocalInvSeriesFn m β α := by
  unfold symmPowerLocalInvSeriesFn; rw [← Finset.prod_range_reflect]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [show m + 1 - 1 - j = m - j by omega,
      Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm (α ^ j)]

/-- The local inverse Euler power series of `Sym^m` on an unordered pair `s : Multiset ℂ`
(defaulting to `0` when `s.card ≠ 2`), defined canonically via `Quot.lift`. -/
def symmPowerLocalInvSeries (m : ℕ) (s : Multiset ℂ) : PowerSeries ℂ :=
  pairMultisetLift (symmPowerLocalInvSeriesFn m) (symmPowerLocalInvSeriesFn_comm m) 0 s

/-- Evaluation of `symmPowerLocalInvSeries` on an unordered pair `{α, β}`. -/
theorem symmPowerLocalInvSeries_pair (m : ℕ) (α β : ℂ) :
    symmPowerLocalInvSeries m {α, β} =
      ∏ j ∈ Finset.range (m + 1), PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r) := by rfl

/-- The constant coefficient of `symmPowerLocalInvSeries m {α, β}` is `1`. -/
theorem coeff_zero_symmPowerLocalInvSeries_pair (m : ℕ) (α β : ℂ) :
    (symmPowerLocalInvSeries m {α, β}).coeff 0 = 1 := by
  rw [symmPowerLocalInvSeries_pair, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_eq_one fun j _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, pow_zero]

/-- At `m = 0`, `symmPowerLocalInvSeries 0 {α, β}` is `PowerSeries.mk (fun _ ↦ 1)`. -/
theorem symmPowerLocalInvSeries_zero_pair (α β : ℂ) :
    symmPowerLocalInvSeries 0 {α, β} = PowerSeries.mk (fun _ ↦ 1) := by
  rw [symmPowerLocalInvSeries_pair]; simp

/-- Conjugating a multiset conjugates the coefficients of `symmPowerLocalInvSeries`. -/
theorem coeff_symmPowerLocalInvSeries_map_conj (m r : ℕ) (s : Multiset ℂ) :
    (symmPowerLocalInvSeries m (s.map conj)).coeff r =
      conj ((symmPowerLocalInvSeries m s).coeff r) := by
  rw [symmPowerLocalInvSeries, symmPowerLocalInvSeries, pairMultisetLift_map_conj]
  induction s using Quot.inductionOn with
  | h l =>
    rcases l with _ | ⟨α, _ | ⟨β, _ | ⟨γ, l'⟩⟩⟩ <;> try (simp [pairMultisetLift, pairListFn]; done)
    change (symmPowerLocalInvSeriesFn m (conj α) (conj β)).coeff r =
      conj ((symmPowerLocalInvSeriesFn m α β).coeff r)
    have hconj : symmPowerLocalInvSeriesFn m (conj α) (conj β) =
        (symmPowerLocalInvSeriesFn m α β).map (starRingEnd ℂ) := by
      unfold symmPowerLocalInvSeriesFn; rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by
        ext e; simp [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rw [hconj, PowerSeries.coeff_map]

private def symmPowerLocalFactorFn (m : ℕ) (x α β : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (m + 1), (1 - α ^ (m - j) * β ^ j * x)

private lemma symmPowerLocalFactorFn_comm (m : ℕ) (x α β : ℂ) :
    symmPowerLocalFactorFn m x α β = symmPowerLocalFactorFn m x β α := by
  unfold symmPowerLocalFactorFn; rw [← Finset.prod_range_reflect]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [show m + 1 - 1 - j = m - j by omega,
      Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm (α ^ j)]

/-- The local Euler polynomial factor of `Sym^m` on an unordered pair `s : Multiset ℂ`. -/
def symmPowerLocalFactor (m : ℕ) (s : Multiset ℂ) (x : ℂ) : ℂ :=
  pairMultisetLift (symmPowerLocalFactorFn m x) (symmPowerLocalFactorFn_comm m x) 0 s

/-- Evaluation of `symmPowerLocalFactor` on an unordered pair `{α, β}`. -/
theorem symmPowerLocalFactor_pair (m : ℕ) (α β x : ℂ) :
    symmPowerLocalFactor m {α, β} x =
      ∏ j ∈ Finset.range (m + 1), (1 - α ^ (m - j) * β ^ j * x) := by rfl

private def symmPowerLogDerivCoeffAtFn (m l : ℕ) (α β : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), α ^ ((m - j) * l) * β ^ (j * l)

private lemma symmPowerLogDerivCoeffAtFn_comm (m l : ℕ) (α β : ℂ) :
    symmPowerLogDerivCoeffAtFn m l α β = symmPowerLogDerivCoeffAtFn m l β α := by
  unfold symmPowerLogDerivCoeffAtFn; rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [show m + 1 - 1 - j = m - j by omega,
      Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm (α ^ (j * l))]

/-- The local logarithmic-derivative Satake coefficient on an unordered pair `s`. -/
def symmPowerLogDerivCoeffAt (m l : ℕ) (s : Multiset ℂ) : ℂ :=
  pairMultisetLift (symmPowerLogDerivCoeffAtFn m l) (symmPowerLogDerivCoeffAtFn_comm m l) 0 s

/-- Evaluation of `symmPowerLogDerivCoeffAt` on an unordered pair `{α, β}`. -/
theorem symmPowerLogDerivCoeffAt_pair (m l : ℕ) (α β : ℂ) :
    symmPowerLogDerivCoeffAt m l {α, β} =
      ∑ j ∈ Finset.range (m + 1), α ^ ((m - j) * l) * β ^ (j * l) := by rfl

end PairLift

/-! ### 2. Global Symmetric-Power Coefficients and Algebraic Identities -/

section GlobalCoeffs

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The `n`-th Dirichlet coefficient of the `m`-th symmetric-power $L$-function of a newform `f`. -/
def symmPowerCoeff (f : Newform N k) (m n : ℕ) : ℂ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (symmPowerLocalInvSeries m (f.unitarySatakeParameters p)).coeff (n.factorization p)

/-- Definitional expansion of `Newform.symmPowerCoeff`. -/
theorem symmPowerCoeff_def (f : Newform N k) (m n : ℕ) :
    f.symmPowerCoeff m n = if n = 0 then 0 else ∏ p ∈ n.primeFactors,
      (symmPowerLocalInvSeries m (f.unitarySatakeParameters p)).coeff (n.factorization p) := (rfl)

/-- The `0`-th symmetric-power Dirichlet coefficient is `0`. -/
@[simp] theorem symmPowerCoeff_zero (f : Newform N k) (m : ℕ) : f.symmPowerCoeff m 0 = 0 := by
  simp [symmPowerCoeff_def]

/-- The `1`-st symmetric-power Dirichlet coefficient is `1`. -/
@[simp] theorem symmPowerCoeff_one (f : Newform N k) (m : ℕ) : f.symmPowerCoeff m 1 = 1 := by
  simp [symmPowerCoeff_def]

/-- The symmetric-power Dirichlet coefficients are multiplicative on coprime arguments. -/
theorem symmPowerCoeff_mul (f : Newform N k) (m : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    f.symmPowerCoeff m (a * b) = f.symmPowerCoeff m a * f.symmPowerCoeff m b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  simp only [symmPowerCoeff_def, ha, hb, mul_ne_zero ha hb, ↓reduceIte,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finsupp.add_apply]
  rw [Finset.prod_union hab.disjoint_primeFactors]
  congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ ?_
  · have hndvd : ¬ p ∣ b := fun h ↦ Finset.disjoint_left.mp hab.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hb⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  · have hndvd : ¬ p ∣ a := fun h ↦ Finset.disjoint_right.mp hab.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, ha⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]

/-- At `p ^ r` (`p` prime), `f.symmPowerCoeff m (p ^ r)` is the `r`-th local coefficient at `p`. -/
theorem symmPowerCoeff_prime_pow (f : Newform N k) (m : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    f.symmPowerCoeff m (p ^ r) =
      (symmPowerLocalInvSeries m (f.unitarySatakeParameters p)).coeff r := by
  rcases eq_or_ne r 0 with rfl | hr
  · obtain ⟨α, β, h⟩ := f.exists_unitarySatakeParameters_eq_pair p
    rw [pow_zero, f.symmPowerCoeff_one m, h, coeff_zero_symmPowerLocalInvSeries_pair]
  · simp [symmPowerCoeff_def, hp.ne_zero, Nat.primeFactors_pow p hr, hp.primeFactors,
      hp.factorization_pow]

/-- At `m = 0`, `f.symmPowerCoeff 0` agrees with `ArithmeticFunction.zeta`. -/
@[simp] theorem symmPowerCoeff_zero_eq_zeta (f : Newform N k) (n : ℕ) :
    f.symmPowerCoeff 0 n = (ArithmeticFunction.zeta n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simp only [symmPowerCoeff_def, hn, ↓reduceIte, ArithmeticFunction.zeta_apply]
  norm_cast
  refine Finset.prod_eq_one fun p _ ↦ ?_
  obtain ⟨α, β, h⟩ := f.exists_unitarySatakeParameters_eq_pair p
  rw [h, symmPowerLocalInvSeries_zero_pair, PowerSeries.coeff_mk]

/-- At `m = 1`, `f.symmPowerCoeff 1 n` is `a_n(f) / n ^ ((k - 1) / 2)`. -/
theorem symmPowerCoeff_one_eq_unitary (f : Newform N k) (n : ℕ) :
    f.symmPowerCoeff 1 n =
      (qExpansion 1 f.toCuspForm).coeff n / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  have ha0 : (qExpansion 1 f.toCuspForm).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [ha0]
  | one => simp [f.isNorm]
  | prime_pow p r hp _ =>
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    obtain ⟨hsum, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp.ne_zero).mp hpair
    let c : ℂ := (((p : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
    have hsum' : α + β = (qExpansion 1 f.toCuspForm).coeff p / c := hsum
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    let u : ℕ → ℂ := fun j ↦ (qExpansion 1 f.toCuspForm).coeff (p ^ j) / c ^ j
    have hrec : ∀ j : ℕ, u (j + 2) = (α + β) * u (j + 1) - (α * β) * u j := by
      intro j
      have hrec_f := f.toEigenform.qExpansion_coeff_prime_pow_add_two
        f.toEigenform_qExpansion_coeff_one hp j
      have hc2 : c ^ 2 = (p : ℂ) ^ (k - 1) := ofReal_rpow_half_sq_complex p k
      simp only [u, toEigenform_toCuspForm, toEigenform_χ] at hrec_f ⊢
      rw [hrec_f, hsum', hprod, dirichletLift_def, ← hc2]
      simp only [pow_add, pow_one]; field_simp [hc_ne]
    have hu_sum := ModularForm.hecke_prime_pow_eq_sum_satake (by simp [u, f.isNorm])
      (by simp [u, c, hsum]) hrec r
    have hseries : (symmPowerLocalInvSeries 1 {α, β}).coeff r =
        ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j) := by
      rw [symmPowerLocalInvSeries_pair, Finset.prod_range_succ, Finset.prod_range_one,
        PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (PowerSeries.mk fun r ↦ (α ^ (1 - 0) * β ^ 0) ^ r).coeff i *
            (PowerSeries.mk fun r ↦ (α ^ (1 - 1) * β ^ 1) ^ r).coeff j)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [PowerSeries.coeff_mk]
    have hcr : c ^ r = (((p ^ r : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) := by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      dsimp only [c]
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0, Nat.cast_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm]
    rw [f.symmPowerCoeff_prime_pow 1 hp r, hpair, hseries, ← hu_sum]; simp [u, hcr]
  | coprime a b _ _ hcop iha ihb =>
    have hmul := f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hcop
    simp only [toEigenform_toCuspForm] at hmul
    rw [f.symmPowerCoeff_mul 1 hcop, iha, ihb, hmul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), Complex.ofReal_mul]; ring

/-- The coefficient `Λ_{Sym^m f}(n)` appearing in `-L'/L(s, Sym^m f)`. -/
def symmPowerLogDerivCoeff (f : Newform N k) (m n : ℕ) : ℂ :=
  if n.primeFactors.card = 1 then
    symmPowerLogDerivCoeffAt m (n.factorization n.minFac) (f.unitarySatakeParameters n.minFac)
  else 0

/-- Definitional expansion of `Newform.symmPowerLogDerivCoeff`. -/
theorem symmPowerLogDerivCoeff_def (f : Newform N k) (m n : ℕ) :
    f.symmPowerLogDerivCoeff m n = if n.primeFactors.card = 1 then
      symmPowerLogDerivCoeffAt m (n.factorization n.minFac) (f.unitarySatakeParameters n.minFac)
    else 0 := (rfl)

/-- At `n = 0`, `symmPowerLogDerivCoeff` vanishes. -/
@[simp] theorem symmPowerLogDerivCoeff_zero (f : Newform N k) (m : ℕ) :
    f.symmPowerLogDerivCoeff m 0 = 0 := by simp [symmPowerLogDerivCoeff_def]

/-- At `n = 1`, `symmPowerLogDerivCoeff` vanishes. -/
@[simp] theorem symmPowerLogDerivCoeff_one (f : Newform N k) (m : ℕ) :
    f.symmPowerLogDerivCoeff m 1 = 0 := by simp [symmPowerLogDerivCoeff_def]

/-- Off prime powers, `symmPowerLogDerivCoeff` vanishes. -/
theorem symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow (f : Newform N k) (m : ℕ)
    {n : ℕ} (hn : ¬ IsPrimePow n) : f.symmPowerLogDerivCoeff m n = 0 := by
  rw [isPrimePow_iff_card_primeFactors_eq_one] at hn; simp [symmPowerLogDerivCoeff_def, hn]

/-- At `p ^ l` (`l ≥ 1`), `symmPowerLogDerivCoeff` is `symmPowerLogDerivCoeffAt m l` at `p`. -/
theorem symmPowerLogDerivCoeff_prime_pow (f : Newform N k) (m : ℕ) {p l : ℕ}
    (hp : p.Prime) (hl : 1 ≤ l) : f.symmPowerLogDerivCoeff m (p ^ l) =
      symmPowerLogDerivCoeffAt m l (f.unitarySatakeParameters p) := by
  have hl0 : l ≠ 0 := by omega
  have hcard : (p ^ l).primeFactors.card = 1 := by
    rw [Nat.primeFactors_pow p hl0, hp.primeFactors, Finset.card_singleton]
  simp [symmPowerLogDerivCoeff_def, hcard, hp.pow_minFac hl0, hp.factorization_pow]

/-- At `m = 0`, `symmPowerLogDerivCoeff` is the indicator of prime powers. -/
theorem symmPowerLogDerivCoeff_zero_eq (f : Newform N k) (n : ℕ) :
    f.symmPowerLogDerivCoeff 0 n = if IsPrimePow n then 1 else 0 := by
  by_cases hn : IsPrimePow n
  · have hcard : n.primeFactors.card = 1 := isPrimePow_iff_card_primeFactors_eq_one.mp hn
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair n.minFac
    rw [symmPowerLogDerivCoeff_def]; simp only [hcard, ↓reduceIte, hn, hpair,
      symmPowerLogDerivCoeffAt_pair]; simp
  · simp [hn, f.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow 0 hn]

/-- Explicit formula for `f.symmPowerLogDerivCoeff m (p ^ l)` at `{α, β}`. -/
theorem symmPowerLogDerivCoeff_of_eq_pair (f : Newform N k) (m : ℕ) {p l : ℕ}
    (hp : p.Prime) (hl : 1 ≤ l) {α β : ℂ} (hpair : f.unitarySatakeParameters p = {α, β}) :
    f.symmPowerLogDerivCoeff m (p ^ l) =
      ∑ j ∈ Finset.range (m + 1), α ^ ((m - j) * l) * β ^ (j * l) := by
  rw [f.symmPowerLogDerivCoeff_prime_pow m hp hl, hpair, symmPowerLogDerivCoeffAt_pair]

end GlobalCoeffs

/-! ### 3. Unitary Bounds, Analytic Euler Product, and `-L'/L` on `1 < s.re` -/

section AnalyticEuler

variable {N : ℕ} [NeZero N] {k : ℤ}

private lemma norm_mul_le_one_of_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Under `HasDeligneGoodPrimeBound`, every unitary Satake parameter at a good prime has norm `1`.
-/
theorem norm_mem_unitarySatakeParameters_eq_one (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) {α : ℂ}
    (hα : α ∈ f.unitarySatakeParameters p) : ‖α‖ = 1 := by
  let R : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
  have hu : ‖f.dirichletLift p‖ = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact DirichletCharacter.unit_norm_eq_one f.dirichletLift (ZMod.unitOfCoprime p hpN)
  have hsym : starRingEnd ℂ ((qExpansion 1 f.toCuspForm).coeff p) =
      (f.dirichletLift p)⁻¹ * (qExpansion 1 f.toCuspForm).coeff p := by
    have hne : f.dirichletLift p ≠ 0 := by
      rw [f.dirichletLift_apply_of_coprime hpN]; exact Units.ne_zero _
    exact (eq_inv_mul_iff_mul_eq₀ hne).mpr
      (f.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN).symm
  have hDp : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k := hD
  rw [ModularForm.hasDeligneGoodPrimeBound_iff] at hDp
  obtain ⟨α₀, β₀, hsum, hprod, hα₀, hβ₀⟩ :=
    ModularForm.exists_satake_roots_of_norm_le_two_mul_unit_symm hR_pos.le hu hsym (hDp p hp hpN)
  have hsat : f.satakeParameters p = {α₀, β₀} := by
    rw [f.satakeParameters_eq_pair_iff p]
    exact ⟨hsum, by rw [hprod, ofReal_rpow_half_sq_complex p k]⟩
  rw [unitarySatakeParameters_def, hsat, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.mem_cons, Multiset.mem_singleton] at hα
  rcases hα with rfl | rfl <;> simp [R, hα₀, hβ₀, abs_of_pos hR_pos, hR_pos.ne']

/-- Under `HasDeligneGoodPrimeBound`, every unitary Satake parameter at any prime has norm `≤ 1`.
-/
theorem norm_mem_unitarySatakeParameters_le_one (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    {p : ℕ} (hp : p.Prime) {α : ℂ} (hα : α ∈ f.unitarySatakeParameters p) : ‖α‖ ≤ 1 := by
  by_cases hpN : p.Coprime N
  · exact (f.norm_mem_unitarySatakeParameters_eq_one hD hp hpN hα).le
  · rw [f.unitarySatakeParameters_of_not_coprime hpN, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · have hbad := f.norm_qExpansion_coeff_prime_le_of_dvd hp (hp.dvd_iff_not_coprime.mpr hpN)
      have hR_pos : 0 < (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact (div_le_one hR_pos).mpr hbad
    · simp

private noncomputable def divisorFold : ℕ → ArithmeticFunction ℝ
  | 0 => ArithmeticFunction.zeta
  | m + 1 => divisorFold m * ArithmeticFunction.zeta

private lemma divisorFold_isMultiplicative (m : ℕ) : (divisorFold m).IsMultiplicative := by
  induction m with
  | zero => exact ArithmeticFunction.isMultiplicative_zeta.natCast
  | succ m ih => exact ih.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private lemma divisorFold_nonneg (m n : ℕ) : 0 ≤ divisorFold m n := by
  induction m generalizing n with
  | zero => simp [divisorFold, ArithmeticFunction.zeta_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [divisorFold, ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih x.1) (by
      simp [ArithmeticFunction.zeta_apply]; split_ifs <;> norm_num)

private lemma norm_coeff_prod_geometric_le (m : ℕ) {p : ℕ} (hp : p.Prime) (z : ℕ → ℂ)
    (hz : ∀ j ≤ m, ‖z j‖ ≤ 1) (r : ℕ) :
    ‖(∏ j ∈ Finset.range (m + 1), PowerSeries.mk (fun e ↦ z j ^ e)).coeff r‖ ≤
      divisorFold m (p ^ r) := by
  induction m generalizing r with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.prod_singleton, PowerSeries.coeff_mk, divisorFold,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      ite_eq_right (fun h ↦ (pow_ne_zero r hp.ne_zero h).elim), Nat.cast_one]
    exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (hz 0 le_rfl))
  | succ m ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (∏ k ∈ Finset.range (m + 1), PowerSeries.mk (fun e ↦ z k ^ e)).coeff i *
        (PowerSeries.mk (fun e ↦ z (m + 1) ^ e)).coeff j),
      divisorFold, ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, PowerSeries.coeff_mk]
    have hzm : ‖z (m + 1) ^ (r - i)‖ ≤ 1 := (norm_pow_le _ _).trans
      (pow_le_one₀ (norm_nonneg _) (hz (m + 1) le_rfl))
    exact (mul_le_mul (ih (fun j hj ↦ hz j (Nat.le_succ_of_le hj)) i) hzm (norm_nonneg _)
      (divisorFold_nonneg m _)).trans_eq (mul_one _)

private lemma norm_symmPowerCoeff_le_divisorFold (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m n : ℕ) : ‖f.symmPowerCoeff m n‖ ≤ divisorFold m n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [f.symmPowerCoeff_zero m, norm_zero]; exact divisorFold_nonneg m 0
  rw [symmPowerCoeff_def, ite_eq_right (fun h ↦ (hn h).elim), norm_prod]
  calc
    ∏ p ∈ n.primeFactors,
        ‖(symmPowerLocalInvSeries m (f.unitarySatakeParameters p)).coeff (n.factorization p)‖
      ≤ ∏ p ∈ n.primeFactors, divisorFold m (p ^ n.factorization p) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
        have hα := f.norm_mem_unitarySatakeParameters_le_one hD hpp (α := α) (by rw [hpair]; simp)
        have hβ := f.norm_mem_unitarySatakeParameters_le_one hD hpp (α := β) (by rw [hpair]; simp)
        rw [hpair, symmPowerLocalInvSeries_pair]
        refine norm_coeff_prod_geometric_le m hpp (fun j ↦ α ^ (m - j) * β ^ j)
          (fun j _ ↦ norm_mul_le_one_of_le_one ((norm_pow_le _ _).trans (pow_le_one₀
            (norm_nonneg _) hα)) ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hβ))) _
    _ = divisorFold m n := ((divisorFold_isMultiplicative m).multiplicative_factorization _ hn).symm

private lemma LSeriesSummable_divisorFold (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (divisorFold m n : ℂ)) s := by
  induction m with
  | zero =>
    refine (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [divisorFold, ArithmeticFunction.zeta_apply, hn]
  | succ m ih =>
    refine (ih.convolution (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs)).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, divisorFold,
      ArithmeticFunction.mul_apply, Complex.ofReal_sum, LSeries.convolution_def]
    congr 1; exact Finset.sum_congr rfl fun p hp ↦ by
      simp [ArithmeticFunction.zeta_apply, (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2]

/-- Under `HasDeligneGoodPrimeBound`, `LSeries (f.symmPowerCoeff m) s` converges absolutely on
`1 < s.re`. -/
theorem LSeriesSummable_symmPowerCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m : ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (f.symmPowerCoeff m) s := by
  refine .of_norm ((LSeriesSummable_divisorFold m hs).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le s ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (divisorFold_nonneg m n)]
  exact norm_symmPowerCoeff_le_divisorFold f hD m n

private lemma hasSum_symmPowerLocalInvSeries_prime_pow (m : ℕ) {α β x : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hx : ‖x‖ < 1) :
    HasSum (fun e : ℕ ↦ (symmPowerLocalInvSeries m {α, β}).coeff e * x ^ e)
      (symmPowerLocalFactor m {α, β} x)⁻¹ := by
  have hK : ∀ K : ℕ,
      Summable (fun e : ℕ ↦
        ‖(∏ j ∈ Finset.range K, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)).coeff e *
          x ^ e‖) ∧
      HasSum (fun e : ℕ ↦
        (∏ j ∈ Finset.range K, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)).coeff e *
          x ^ e)
        (∏ j ∈ Finset.range K, (1 - α ^ (m - j) * β ^ j * x)⁻¹) := by
    intro K; induction K with
    | zero =>
      have hs0 : HasSum (fun e : ℕ ↦
          (∏ j ∈ Finset.range 0, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)).coeff e *
            x ^ e) 1 := (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun e ↦ by
        simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
        split_ifs with he <;> simp [he]
      exact ⟨hs0.summable.norm, by simpa using hs0⟩
    | succ K ih =>
      set P := ∏ j ∈ Finset.range K, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)
      set z : ℂ := α ^ (m - K) * β ^ K
      have hz : ‖z‖ ≤ 1 := norm_mul_le_one_of_le_one
        ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hα))
        ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hβ))
      have hzx : ‖z * x‖ < 1 := (norm_mul_le _ _).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg x) hz).trans_lt hx)
      have hg_norm : Summable (fun r : ℕ ↦ ‖(z * x) ^ r‖) :=
        (summable_geometric_of_norm_lt_one hzx).norm
      have hconv_eq (e : ℕ) : (∑ kl ∈ Finset.antidiagonal e, (P.coeff kl.1 * x ^ kl.1) *
          (z * x) ^ kl.2) = (P * PowerSeries.mk (fun r ↦ z ^ r)).coeff e * x ^ e := by
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun kl hkl ↦ by
          rw [PowerSeries.coeff_mk, mul_pow, ← (Finset.mem_antidiagonal.mp hkl : kl.1 + kl.2 = e),
            pow_add]; ring
      have hprod_sum : Summable (fun e : ℕ ↦ ‖(P * PowerSeries.mk (fun r ↦ z ^ r)).coeff e *
          x ^ e‖) :=
        (summable_norm_sum_mul_antidiagonal_of_summable_norm ih.1 hg_norm).congr
          fun e ↦ by rw [hconv_eq e]
      have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.1 hg_norm
      simp_rw [hconv_eq] at htsum
      rw [ih.2.tsum_eq, (hasSum_geometric_of_norm_lt_one hzx).tsum_eq] at htsum
      refine ⟨by simpa [Finset.prod_range_succ, P, z] using hprod_sum, ?_⟩
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      change HasSum (fun e ↦ (P * PowerSeries.mk (fun r ↦ z ^ r)).coeff e * x ^ e) _
      rw [htsum]; exact (Summable.of_norm hprod_sum).hasSum
  simpa only [symmPowerLocalInvSeries_pair, symmPowerLocalFactor_pair, Finset.prod_inv_distrib]
    using (hK (m + 1)).2

private lemma symmPowerLocalFactor_ne_zero_of_norm_lt_one (m : ℕ) {α β x : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hx : ‖x‖ < 1) :
    symmPowerLocalFactor m {α, β} x ≠ 0 := by
  rw [symmPowerLocalFactor_pair, Finset.prod_ne_zero_iff]
  intro j _ h0
  have hnorm : ‖α ^ (m - j) * β ^ j * x‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  have h12 : ‖α ^ (m - j) * β ^ j‖ ≤ 1 := norm_mul_le_one_of_le_one
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hα))
    ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hβ))
  linarith [(norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg x) h12).trans_lt hx)]

private lemma tsum_term_symmPowerCoeff_prime_pow (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m : ℕ) (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun e : ℕ ↦ LSeries.term (f.symmPowerCoeff m) s (p.val ^ e))
      (symmPowerLocalFactor m (f.unitarySatakeParameters p.val) ((p.val : ℂ) ^ (-s)))⁻¹ := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p.val
  have hα := f.norm_mem_unitarySatakeParameters_le_one hD p.prop (α := α) (by rw [hpair]; simp)
  have hβ := f.norm_mem_unitarySatakeParameters_le_one hD p.prop (α := β) (by rw [hpair]; simp)
  have hx : ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  rw [hpair]
  exact (hasSum_symmPowerLocalInvSeries_prime_pow m hα hβ hx).congr_fun fun e ↦ by
    rw [TauCeti.LSeries.term_pow p.val p.prop.ne_zero e, f.symmPowerCoeff_prime_pow m p.prop e,
      hpair]

/-- Under `HasDeligneGoodPrimeBound`, `LSeries (f.symmPowerCoeff m) s` equals its Satake Euler
product over primes on `1 < s.re`. -/
theorem LSeries_eulerProduct_hasProd_symmPowerCoeff (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (symmPowerLocalFactor m (f.unitarySatakeParameters p.val) ((p.val : ℂ) ^ (-s)))⁻¹)
      (LSeries (f.symmPowerCoeff m) s) := by
  have H := EulerProduct.eulerProduct_hasProd (f := LSeries.term (f.symmPowerCoeff m) s) (by simp)
    (TauCeti.LSeries.term_mul_of_coprime fun _ _ hcop ↦ f.symmPowerCoeff_mul m hcop)
    (f.LSeriesSummable_symmPowerCoeff hD m hs).norm (LSeries.term_zero _ _)
  exact H.congr_fun fun p ↦ (tsum_term_symmPowerCoeff_prime_pow f hD m p hs).tsum_eq.symm

/-- Under `HasDeligneGoodPrimeBound`, `LSeries (f.symmPowerCoeff m) s` does not vanish on
`1 < s.re`. -/
theorem LSeries_symmPowerCoeff_ne_zero (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m : ℕ) {s : ℂ} (hs : 1 < s.re) : LSeries (f.symmPowerCoeff m) s ≠ 0 := by
  refine TauCeti.LSeries.LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero (f.symmPowerCoeff_one m)
    (fun _ _ hcop ↦ f.symmPowerCoeff_mul m hcop) (f.LSeriesSummable_symmPowerCoeff hD m hs)
    fun p ↦ ?_
  rw [(tsum_term_symmPowerCoeff_prime_pow f hD m p hs).tsum_eq]
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p.val
  have hα := f.norm_mem_unitarySatakeParameters_le_one hD p.prop (α := α) (by rw [hpair]; simp)
  have hβ := f.norm_mem_unitarySatakeParameters_le_one hD p.prop (α := β) (by rw [hpair]; simp)
  have hx : ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  rw [hpair]; exact inv_ne_zero (symmPowerLocalFactor_ne_zero_of_norm_lt_one m hα hβ hx)

/-- Under `HasDeligneGoodPrimeBound`, the von Mangoldt weighted symmetric-power `LSeries`
converges absolutely on `1 < s.re`. -/
theorem LSeriesSummable_symmPowerLogDerivCoeff_mul_vonMangoldt (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ f.symmPowerLogDerivCoeff m n * ArithmeticFunction.vonMangoldt n) s := by
  have hvm := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left ((m : ℝ) + 1)
  refine .of_norm (hvm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right (fun h ↦ (hn h).elim),
    ite_eq_right (fun h ↦ (hn h).elim), norm_mul, Complex.norm_real]
  have hcoeff_bd : ‖f.symmPowerLogDerivCoeff m n‖ ≤ (m : ℝ) + 1 := by
    by_cases hp : IsPrimePow n
    · have hcard : n.primeFactors.card = 1 := isPrimePow_iff_card_primeFactors_eq_one.mp hp
      have hmin_p : n.minFac.Prime := Nat.minFac_prime hp.ne_one
      obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair n.minFac
      have hα := f.norm_mem_unitarySatakeParameters_le_one hD hmin_p (α := α) (by rw [hpair]; simp)
      have hβ := f.norm_mem_unitarySatakeParameters_le_one hD hmin_p (α := β) (by rw [hpair]; simp)
      rw [symmPowerLogDerivCoeff_def]; simp only [hcard, ↓reduceIte, hpair,
        symmPowerLogDerivCoeffAt_pair]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ norm_mul_le_one_of_le_one
        ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hα))
        ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hβ))).trans_eq (by simp))
    · rw [f.symmPowerLogDerivCoeff_eq_zero_of_not_isPrimePow m hp, norm_zero]; positivity
  rw [mul_div_assoc]; gcongr

private lemma X_mul_derivative_geom_series (z : ℂ) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.mk (fun r ↦ z ^ r)) =
      PowerSeries.mk (fun l ↦ if l = 0 then 0 else z ^ l) * PowerSeries.mk (fun r ↦ z ^ r) := by
  ext e
  rcases e with _ | e; · simp [PowerSeries.coeff_mul]
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (PowerSeries.mk (fun l ↦ if l = 0 then 0 else z ^ l)).coeff i *
        (PowerSeries.mk (fun r ↦ z ^ r)).coeff j),
    Finset.sum_range_succ', PowerSeries.coeff_mk]
  simp only [↓reduceIte, zero_mul, add_zero]
  calc
    z ^ (e + 1) * ((e : ℂ) + 1) = ∑ _ ∈ Finset.range (e + 1), z ^ (e + 1) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ Finset.range (e + 1),
          (PowerSeries.mk (fun l ↦ if l = 0 then 0 else z ^ l)).coeff (i + 1) *
            (PowerSeries.mk (fun r ↦ z ^ r)).coeff (e + 1 - (i + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          ite_eq_right (fun h ↦ (Nat.succ_ne_zero i h).elim), ← pow_add,
          show i + 1 + (e + 1 - (i + 1)) = e + 1 by omega]

private lemma X_mul_derivative_prod_geom (m : ℕ) (α β : ℂ) :
    PowerSeries.X * PowerSeries.derivative (symmPowerLocalInvSeries m {α, β}) =
      PowerSeries.mk (fun l ↦ if l = 0 then 0 else symmPowerLogDerivCoeffAt m l {α, β}) *
        symmPowerLocalInvSeries m {α, β} := by
  rw [symmPowerLocalInvSeries_pair]
  have hind : ∀ s : Finset ℕ,
      PowerSeries.X * PowerSeries.derivative
          (∏ j ∈ s, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)) =
        (∑ j ∈ s, PowerSeries.mk (fun l ↦ if l = 0 then 0 else (α ^ (m - j) * β ^ j) ^ l)) *
          ∏ j ∈ s, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r) := by
    classical
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, mul_add, smul_eq_mul,
        smul_eq_mul]
      set F := PowerSeries.mk (fun r ↦ (α ^ (m - a) * β ^ a) ^ r)
      set P := ∏ j ∈ s, PowerSeries.mk (fun r ↦ (α ^ (m - j) * β ^ j) ^ r)
      set L := PowerSeries.mk (fun l ↦ if l = 0 then 0 else (α ^ (m - a) * β ^ a) ^ l)
      set S := ∑ j ∈ s, PowerSeries.mk (fun l ↦ if l = 0 then 0 else (α ^ (m - j) * β ^ j) ^ l)
      calc
        PowerSeries.X * (F * PowerSeries.derivative P) +
            PowerSeries.X * (P * PowerSeries.derivative F)
            = F * (PowerSeries.X * PowerSeries.derivative P) +
                P * (PowerSeries.X * PowerSeries.derivative F) := by ring
        _ = F * (S * P) + P * (L * F) := by rw [ih, X_mul_derivative_geom_series]
        _ = (L + S) * (F * P) := by ring
  have hsum : (∑ j ∈ Finset.range (m + 1),
      PowerSeries.mk (fun l ↦ if l = 0 then 0 else (α ^ (m - j) * β ^ j) ^ l)) =
      PowerSeries.mk (fun l ↦ if l = 0 then 0 else symmPowerLogDerivCoeffAt m l {α, β}) := by
    ext l; rw [map_sum, PowerSeries.coeff_mk]
    rcases eq_or_ne l 0 with rfl | hl
    · simp [PowerSeries.coeff_mk]
    · simp only [hl, ↓reduceIte, symmPowerLogDerivCoeffAt_pair, PowerSeries.coeff_mk]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [← hsum]; exact hind (Finset.range (m + 1))

private lemma sum_symmPowerLogDerivCoeffAt_mul_coeff (m : ℕ) (α β : ℂ) (e : ℕ) :
    ∑ l ∈ Finset.Icc 1 e, symmPowerLogDerivCoeffAt m l {α, β} *
        (symmPowerLocalInvSeries m {α, β}).coeff (e - l) =
      (e : ℂ) * (symmPowerLocalInvSeries m {α, β}).coeff e := by
  have hcoeff := congrArg (PowerSeries.coeff e) (X_mul_derivative_prod_geom m α β)
  rcases e with _ | e; · simp
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (PowerSeries.mk fun l ↦
      if l = 0 then 0 else symmPowerLogDerivCoeffAt m l {α, β}).coeff i *
      (symmPowerLocalInvSeries m {α, β}).coeff j),
    Finset.sum_range_succ'] at hcoeff
  simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero] at hcoeff
  have hmap : Finset.Icc 1 (e + 1) = (Finset.range (e + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
  rw [hmap, Finset.sum_map]
  simpa [PowerSeries.coeff_mk, mul_comm] using hcoeff.symm

private lemma convolution_symmPowerLogDerivCoeff_mul_vonMangoldt (f : Newform N k) (m n : ℕ) :
    LSeries.convolution (fun d ↦ f.symmPowerLogDerivCoeff m d * ArithmeticFunction.vonMangoldt d)
      (f.symmPowerCoeff m) n = Complex.log n * f.symmPowerCoeff m n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simp only [LSeries.convolution_def]
  have hsplit :
      ∑ x ∈ n.divisorsAntidiagonal,
        (f.symmPowerLogDerivCoeff m x.1 * ArithmeticFunction.vonMangoldt x.1) *
          f.symmPowerCoeff m x.2 =
        ∑ x ∈ n.divisorsAntidiagonal with IsPrimePow x.1,
          (f.symmPowerLogDerivCoeff m x.1 * ArithmeticFunction.vonMangoldt x.1) *
            f.symmPowerCoeff m x.2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      split_ifs with hx' <;> [rfl; simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hx']]
  have hsigma :
      ∑ x ∈ n.divisorsAntidiagonal with IsPrimePow x.1,
        (f.symmPowerLogDerivCoeff m x.1 * ArithmeticFunction.vonMangoldt x.1) *
          f.symmPowerCoeff m x.2 =
        ∑ p ∈ n.primeFactors, ∑ l ∈ Finset.Icc 1 (n.factorization p),
          (f.symmPowerLogDerivCoeff m (p ^ l) * ArithmeticFunction.vonMangoldt (p ^ l)) *
            f.symmPowerCoeff m (n / (p ^ l)) := by
    rw [Finset.sum_sigma' n.primeFactors (fun p ↦ Finset.Icc 1 (n.factorization p))
      (fun p l ↦ (f.symmPowerLogDerivCoeff m (p ^ l) * ArithmeticFunction.vonMangoldt (p ^ l)) *
        f.symmPowerCoeff m (n / (p ^ l)))]; symm
    refine Finset.sum_bij (fun x _ ↦ (x.1 ^ x.2, n / x.1 ^ x.2)) (fun ⟨p, l⟩ hpl ↦ ?_)
      (fun ⟨p₁, l₁⟩ hp₁ ⟨p₂, l₂⟩ hp₂ hpow ↦ ?_) (fun ⟨d, q⟩ hdq ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hpl
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨Nat.mul_div_cancel' ((hpl.1.1.pow_dvd_iff_le_factorization hn).mpr hpl.2.2), hn⟩,
        hpl.1.1.isPrimePow.pow (by omega)⟩
    · rw [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hp₁ hp₂
      simp only at hp₁ hp₂
      have h1 : p₁ ^ l₁ = p₂ ^ l₂ := congrArg Prod.fst hpow
      have hp1 : Nat.Prime p₁ := hp₁.1.1
      have hp2 : Nat.Prime p₂ := hp₂.1.1
      have hp_eq : p₁ = p₂ := by
        rw [← hp1.pow_minFac (k := l₁) (by omega), ← hp2.pow_minFac (k := l₂) (by omega), h1]
      subst hp_eq; exact Sigma.ext rfl (heq_of_eq (Nat.pow_right_injective hp1.two_le h1))
    · rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hdq
      obtain ⟨p, l, hp, hl, rfl⟩ := (isPrimePow_nat_iff d).mp hdq.2
      have hpd : p ^ l ∣ n := ⟨q, hdq.1.1.symm⟩
      refine ⟨⟨p, l⟩, Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p hl.ne').trans hpd, hn⟩,
        Finset.mem_Icc.mpr ⟨hl, (hp.pow_dvd_iff_le_factorization hn).mp hpd⟩⟩, ?_⟩
      exact Prod.ext rfl (by simpa [Nat.mul_div_cancel_left _ (pow_pos hp.pos l)] using
        (congrArg (· / p ^ l) hdq.1.1).symm)
  have hterm : ∀ p ∈ n.primeFactors,
      ∑ l ∈ Finset.Icc 1 (n.factorization p),
        (f.symmPowerLogDerivCoeff m (p ^ l) * ArithmeticFunction.vonMangoldt (p ^ l)) *
          f.symmPowerCoeff m (n / (p ^ l)) =
      (n.factorization p : ℂ) * (Real.log p : ℂ) * f.symmPowerCoeff m n := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ n.factorization p ∣ n := (hpp.pow_dvd_iff_le_factorization hn).mpr le_rfl
    have hord_mul : n / p ^ n.factorization p * p ^ n.factorization p = n := Nat.div_mul_cancel hdvd
    have hcop : (n / p ^ n.factorization p).Coprime (p ^ n.factorization p) :=
      Nat.Coprime.pow_right _ (hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpp hn)).symm
    have ha_n : f.symmPowerCoeff m n = f.symmPowerCoeff m (n / p ^ n.factorization p) *
        f.symmPowerCoeff m (p ^ n.factorization p) := by
      conv_lhs => rw [← hord_mul, f.symmPowerCoeff_mul m hcop]
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    calc
      ∑ l ∈ Finset.Icc 1 (n.factorization p),
          (f.symmPowerLogDerivCoeff m (p ^ l) * ArithmeticFunction.vonMangoldt (p ^ l)) *
            f.symmPowerCoeff m (n / (p ^ l))
          = (f.symmPowerCoeff m (n / p ^ n.factorization p) * (Real.log p : ℂ)) *
              ∑ l ∈ Finset.Icc 1 (n.factorization p), symmPowerLogDerivCoeffAt m l {α, β} *
                (symmPowerLocalInvSeries m {α, β}).coeff (n.factorization p - l) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
            have hle : l ≤ n.factorization p := (Finset.mem_Icc.mp hl).2
            have hcop_l : (n / p ^ n.factorization p).Coprime (p ^ (n.factorization p - l)) :=
              Nat.Coprime.pow_right _
                (hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpp hn)).symm
            have hdiv_eq : n / p ^ l = n / p ^ n.factorization p * p ^ (n.factorization p - l) :=
              Nat.mul_right_cancel (pow_pos hpp.pos l) (by
                rw [Nat.div_mul_cancel ((Nat.pow_dvd_pow p hle).trans hdvd), mul_assoc, ← pow_add,
                  Nat.sub_add_cancel hle, hord_mul])
            rw [f.symmPowerLogDerivCoeff_prime_pow m hpp hl1,
              ArithmeticFunction.vonMangoldt_apply_pow (by omega),
              ArithmeticFunction.vonMangoldt_apply_prime hpp, hdiv_eq,
              f.symmPowerCoeff_mul m hcop_l, f.symmPowerCoeff_prime_pow m hpp, hpair]; ring
      _ = (f.symmPowerCoeff m (n / p ^ n.factorization p) * (Real.log p : ℂ)) *
            ((n.factorization p : ℂ) * (symmPowerLocalInvSeries m {α, β}).coeff
              (n.factorization p)) := by rw [sum_symmPowerLogDerivCoeffAt_mul_coeff]
      _ = (n.factorization p : ℂ) * (Real.log p : ℂ) * f.symmPowerCoeff m n := by
            rw [ha_n, f.symmPowerCoeff_prime_pow m hpp, hpair]; ring
  rw [hsplit, hsigma, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hlog_real : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log n := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.cast_prod, Real.log_prod fun p hp ↦ by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
  rw [← Complex.natCast_log, ← hlog_real]; push_cast; rfl

/-- Under `HasDeligneGoodPrimeBound`, `-logDeriv (LSeries (f.symmPowerCoeff m)) s` equals
the von Mangoldt weighted symmetric-power `LSeries` on `1 < s.re`. -/
theorem neg_logDeriv_LSeries_symmPowerCoeff_eq (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (LSeries (f.symmPowerCoeff m)) s =
      LSeries (fun n ↦ f.symmPowerLogDerivCoeff m n * ArithmeticFunction.vonMangoldt n) s := by
  have habsc : LSeries.abscissaOfAbsConv (f.symmPowerCoeff m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      f.LSeriesSummable_symmPowerCoeff hD m (by simpa using hy)
  have hderiv := LSeries_deriv (habsc.trans_lt (by exact_mod_cast hs))
  have hconv := LSeries_convolution'
    (f.LSeriesSummable_symmPowerLogDerivCoeff_mul_vonMangoldt hD m hs)
    (f.LSeriesSummable_symmPowerCoeff hD m hs)
  have hcongr : LSeries (LSeries.convolution (fun d ↦ f.symmPowerLogDerivCoeff m d *
      ArithmeticFunction.vonMangoldt d) (f.symmPowerCoeff m)) s =
      LSeries (LSeries.logMul (f.symmPowerCoeff m)) s :=
    LSeries_congr (fun {n} _ ↦ convolution_symmPowerLogDerivCoeff_mul_vonMangoldt f m n) s
  rw [logDeriv_apply, hderiv, neg_div, neg_neg]; symm
  rw [eq_div_iff (f.LSeries_symmPowerCoeff_ne_zero hD m hs), ← hconv, hcongr]

end AnalyticEuler

/-! ### 4. Archimedean Gamma Factors and `AnalyticLFunctionData` Cards -/

section AnalyticData

open PaperLib.LSeries TauCeti.LFunctions

/-- The conductor `N ^ m` of the `m`-th symmetric-power $L$-function of a level-`N` newform. -/
def symmPowerConductor (N m : ℕ) [NeZero N] : ℕ+ := ⟨N ^ m, pow_pos (NeZero.pos N) m⟩

/-- Definitional expansion of `symmPowerConductor`. -/
theorem symmPowerConductor_def (N m : ℕ) [NeZero N] :
    symmPowerConductor N m = ⟨N ^ m, pow_pos (NeZero.pos N) m⟩ := (rfl)

/-- Coercion of `symmPowerConductor N m` to `ℕ`. -/
@[simp] theorem coe_symmPowerConductor (N m : ℕ) [NeZero N] :
    ((symmPowerConductor N m : ℕ+) : ℕ) = N ^ m := (rfl)

/-- At `m = 0`, the symmetric-power conductor is `1`. -/
@[simp] theorem symmPowerConductor_zero (N : ℕ) [NeZero N] :
    symmPowerConductor N 0 = 1 := Subtype.ext (pow_zero N)

/-- At `m = 1`, the symmetric-power conductor is `N`. -/
@[simp] theorem symmPowerConductor_one (N : ℕ) [NeZero N] :
    symmPowerConductor N 1 = ⟨N, NeZero.pos N⟩ := Subtype.ext (pow_one N)

/-- The real archimedean gamma shifts of the `m`-th symmetric-power $L$-function. -/
def symmPowerGammaR (m : ℕ) : Multiset ℂ :=
  if Even m then {if Even (m / 2) then (0 : ℂ) else 1} else 0

/-- Definitional expansion of `symmPowerGammaR`. -/
theorem symmPowerGammaR_def (m : ℕ) :
    symmPowerGammaR m = if Even m then {if Even (m / 2) then (0 : ℂ) else 1} else 0 := (rfl)

/-- At `m = 0`, `symmPowerGammaR 0 = {0}`. -/
@[simp] theorem symmPowerGammaR_zero : symmPowerGammaR 0 = {0} := by simp [symmPowerGammaR_def]

/-- At `m = 1`, `symmPowerGammaR 1 = 0`. -/
@[simp] theorem symmPowerGammaR_one : symmPowerGammaR 1 = 0 := by simp [symmPowerGammaR_def]

/-- The real symmetric-power gamma shifts are fixed by conjugation. -/
@[simp] theorem symmPowerGammaR_map_conj (m : ℕ) :
    (symmPowerGammaR m).map conj = symmPowerGammaR m := by
  rw [symmPowerGammaR_def]; split_ifs <;> simp

/-- The complex archimedean gamma shifts of the `m`-th symmetric-power $L$-function in weight `k`.
-/
def symmPowerGammaC (k : ℤ) (m : ℕ) : Multiset ℂ :=
  if Even m then (Finset.Icc 1 (m / 2)).val.map (fun l : ℕ ↦ (l : ℂ) * ((k : ℂ) - 1))
  else (Finset.range (m / 2 + 1)).val.map (fun l : ℕ ↦ ((l : ℂ) + 1 / 2) * ((k : ℂ) - 1))

/-- Definitional expansion of `symmPowerGammaC`. -/
theorem symmPowerGammaC_def (k : ℤ) (m : ℕ) :
    symmPowerGammaC k m =
      if Even m then (Finset.Icc 1 (m / 2)).val.map (fun l : ℕ ↦ (l : ℂ) * ((k : ℂ) - 1))
      else (Finset.range (m / 2 + 1)).val.map (fun l : ℕ ↦ ((l : ℂ) + 1 / 2) * ((k : ℂ) - 1)) :=
  (rfl)

/-- At `m = 0`, `symmPowerGammaC k 0 = 0`. -/
@[simp] theorem symmPowerGammaC_zero (k : ℤ) : symmPowerGammaC k 0 = 0 := by
  simp [symmPowerGammaC_def]

/-- At `m = 1`, `symmPowerGammaC k 1 = {((k : ℂ) - 1) / 2}`. -/
@[simp] theorem symmPowerGammaC_one (k : ℤ) : symmPowerGammaC k 1 = {((k : ℂ) - 1) / 2} := by
  rw [symmPowerGammaC_def, ite_eq_right (fun h ↦ (Nat.not_even_one h).elim)]; norm_num; ring

/-- The complex symmetric-power gamma shifts are fixed by conjugation. -/
@[simp] theorem symmPowerGammaC_map_conj (k : ℤ) (m : ℕ) :
    (symmPowerGammaC k m).map conj = symmPowerGammaC k m := by
  rw [symmPowerGammaC_def]; split_ifs
  · rw [Multiset.map_map]; congr 1; ext l; simp
  · rw [Multiset.map_map]; congr 1; ext l
    simp only [Function.comp_apply, map_mul, map_add, map_natCast, map_div₀, map_one, map_ofNat,
      map_sub, map_intCast]

/-- The degree of the `m`-th symmetric-power archimedean factor is `m + 1`. -/
theorem symmPowerDegree (k : ℤ) (m : ℕ) :
    (symmPowerGammaR m).card + 2 * (symmPowerGammaC k m).card = m + 1 := by
  rw [symmPowerGammaR_def, symmPowerGammaC_def]
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h2 : Even (n + n) := ⟨n, rfl⟩; have hn : (n + n) / 2 = n := by omega
    by_cases hn2 : Even n <;> simp [h2, hn, hn2] <;> omega
  · have h2 : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
    have hn : (2 * n + 1) / 2 = n := by omega
    simp [h2, hn]; omega

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The `AnalyticLFunctionData` card attached to the `m`-th symmetric-power $L$-function of `f`. -/
noncomputable def symmPowerLData (f : Newform N k) (m : ℕ) : AnalyticLFunctionData :=
  AnalyticLFunctionData.ofSeries (f.symmPowerCoeff m) (symmPowerConductor N m)
    (symmPowerGammaR m) (symmPowerGammaC k m)
    (if m = 0 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0)

/-- Definitional expansion of `Newform.symmPowerLData`. -/
theorem symmPowerLData_def (f : Newform N k) (m : ℕ) :
    f.symmPowerLData m = AnalyticLFunctionData.ofSeries (f.symmPowerCoeff m)
      (symmPowerConductor N m) (symmPowerGammaR m) (symmPowerGammaC k m)
      (if m = 0 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0) := (rfl)

/-- Coefficient sequence of `f.symmPowerLData m`. -/
@[simp] theorem symmPowerLData_coeff (f : Newform N k) (m : ℕ) :
    (f.symmPowerLData m).coeff = f.symmPowerCoeff m := by
  rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_coeff]

/-- Conductor of `f.symmPowerLData m`. -/
@[simp] theorem symmPowerLData_conductor (f : Newform N k) (m : ℕ) :
    (f.symmPowerLData m).conductor = symmPowerConductor N m := by
  rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_conductor]

/-- Real gamma shifts of `f.symmPowerLData m`. -/
@[simp] theorem symmPowerLData_gammaR (f : Newform N k) (m : ℕ) :
    (f.symmPowerLData m).gammaR = symmPowerGammaR m := by
  rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_gammaR]

/-- Complex gamma shifts of `f.symmPowerLData m`. -/
@[simp] theorem symmPowerLData_gammaC (f : Newform N k) (m : ℕ) :
    (f.symmPowerLData m).gammaC = symmPowerGammaC k m := by
  rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_gammaC]

/-- Polar divisor of `f.symmPowerLData m`. -/
@[simp] theorem symmPowerLData_polarOrder (f : Newform N k) (m : ℕ) :
    (f.symmPowerLData m).polarOrder =
      if m = 0 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0 := by
  rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_polarOrder]

/-- Degree of `f.symmPowerLData m`. -/
@[simp] theorem symmPowerLData_degree (f : Newform N k) (m : ℕ) :
    (f.symmPowerLData m).degree = m + 1 := by
  rw [AnalyticLFunctionData.degree_def, symmPowerLData_gammaR, symmPowerLData_gammaC,
    symmPowerDegree]

private lemma meromorphicContinuation_conj_conj {σ : ℝ} {F : ℂ → ℂ}
    (hF : ∀ s, conj (F (conj s)) = F s) (s : ℂ) :
    conj (TauCeti.meromorphicContinuation σ F (conj s)) =
      TauCeti.meromorphicContinuation σ F s := by
  classical
  by_cases h : ∃ g : ℂ → ℂ, MeromorphicNFOn g Set.univ ∧ Set.EqOn g F {z | σ < z.re}
  · have hΛ := TauCeti.meromorphicContinuation_eqOn h
    have hNF := TauCeti.meromorphicNFOn_meromorphicContinuation σ F
    have hNF_conj : MeromorphicNFOn (conj ∘ TauCeti.meromorphicContinuation σ F ∘ conj) Set.univ :=
      fun z _ ↦ by
        have hg := hNF (Set.mem_univ (conj z))
        rw [meromorphicNFAt_iff_analyticAt_or] at hg ⊢
        rcases hg with ha | ⟨hm, ho, hz⟩
        · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr ha)
        · exact Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hm,
            by simpa only [TauCeti.meromorphicOrderAt_conj_conj] using ho,
            by simp [Function.comp_apply, hz]⟩
    exact congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := σ) hNF_conj hNF
      fun z hz ↦ by simp only [Function.comp_apply, hΛ (by simpa using hz : σ < (conj z).re),
        hF z, hΛ hz]) s
  · rw [TauCeti.meromorphicContinuation_of_not_exists h, Pi.zero_apply, map_zero]; rfl

/-- For a newform `f` of trivial nebentypus (`f.χ = 1`), every symmetric-power card
`f.symmPowerLData m` is unconditionally self-dual (`IsSelfDual`) under standard Lean axioms. -/
theorem symmPowerLData_isSelfDual_of_χ_eq_one (f : Newform N k) (hχ : f.χ = 1) (m : ℕ) :
    PaperLib.LSeries.IsSelfDual (f.symmPowerLData m) := by
  have hsd_f : f.IsSelfDual := f.isSelfDual_of_χ_eq_one hχ
  have hconj_sat : ∀ p : ℕ, p ≠ 0 →
      (f.unitarySatakeParameters p).map conj = f.unitarySatakeParameters p := by
    intro p hp
    obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
    obtain ⟨hsum, hprod⟩ := (f.unitarySatakeParameters_eq_pair_iff hp).mp hpair
    calc
      (f.unitarySatakeParameters p).map conj = {conj α, conj β} := by
        rw [hpair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          ← Multiset.insert_eq_cons]
      _ = f.unitarySatakeParameters p := by
        symm; rw [f.unitarySatakeParameters_eq_pair_iff hp]
        refine ⟨by rw [← map_add, hsum, map_div₀,
            (f.isSelfDual_iff_forall_conj_coeff_eq.mp hsd_f) p, Complex.conj_ofReal], ?_⟩
        rw [← map_mul, hprod]
        by_cases hpN : p.Coprime N
        · rw [f.dirichletLift_apply_of_coprime hpN, hχ, MonoidHom.one_apply, Units.val_one, map_one]
        · rw [f.dirichletLift_apply_eq_zero p hpN, map_zero]
  have hconj_coeff : ∀ n : ℕ, conj ((f.symmPowerLData m).coeff n) =
      (f.symmPowerLData m).coeff n := by
    intro n; rw [symmPowerLData_coeff]
    rcases eq_or_ne n 0 with rfl | hn; · simp
    simp only [symmPowerCoeff_def, hn, ↓reduceIte, map_prod]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [← coeff_symmPowerLocalInvSeries_map_conj,
        hconj_sat p (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hgamma_conj : ∀ s : ℂ,
      conj ((f.symmPowerLData m).gammaFactor (conj s)) = (f.symmPowerLData m).gammaFactor s := by
    intro s
    rw [← AnalyticLFunctionData.gammaFactor_dual, AnalyticLFunctionData.gammaFactor_def,
      AnalyticLFunctionData.gammaFactor_def, AnalyticLFunctionData.dual_gammaR,
      AnalyticLFunctionData.dual_gammaC, symmPowerLData_gammaR, symmPowerLData_gammaC,
      symmPowerGammaR_map_conj, symmPowerGammaC_map_conj]
  have hcomp_conj : ∀ s : ℂ,
      conj ((f.symmPowerLData m).completed (conj s)) = (f.symmPowerLData m).completed s := by
    intro s; rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_completed]
    refine meromorphicContinuation_conj_conj (fun z ↦ ?_) s
    have hpow := TauCeti.ofReal_cpow_conj (Nat.cast_nonneg ((symmPowerConductor N m : ℕ+) : ℕ))
      (conj z / 2)
    rw [Complex.ofReal_natCast, map_div₀, Complex.conj_conj, map_ofNat] at hpow
    have hL : conj (LSeries (f.symmPowerCoeff m) (conj z)) = LSeries (f.symmPowerCoeff m) z := by
      have hc : star (f.symmPowerCoeff m) = f.symmPowerCoeff m := funext fun n ↦ by
        simpa [Complex.star_def, symmPowerLData_coeff] using hconj_coeff n
      have hstar := congrArg conj (TauCeti.LSeries.LSeries_star (f.symmPowerCoeff m) z)
      rw [hc] at hstar; simpa [Complex.star_def] using hstar
    have hγ' : (AnalyticLFunctionData.ofSeries (f.symmPowerCoeff m) (symmPowerConductor N m)
        (symmPowerGammaR m) (symmPowerGammaC k m)
        (if m = 0 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0)).gammaFactor =
        (f.symmPowerLData m).gammaFactor := rfl
    rw [map_mul, map_mul, ← hpow, hγ', hgamma_conj z, hL]
  rw [isSelfDual_iff_components]
  refine ⟨hconj_coeff, by simp, by simp, ?_, hcomp_conj, ?_⟩
  · have h2 : conj ((f.symmPowerLData m).completed 2) = (f.symmPowerLData m).completed 2 := by
      simpa only [map_ofNat] using hcomp_conj 2
    have hm1 : conj ((f.symmPowerLData m).completed (-1)) =
        (f.symmPowerLData m).completed (-1) := by
      simpa only [map_neg, map_one] using hcomp_conj (-1)
    rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_rootNumber, ← symmPowerLData_def,
      map_div₀, Complex.conj_conj, h2, hm1]
  · intro s; simp only [symmPowerLData_polarOrder]; split_ifs
    · simp [Finsupp.single_apply, eq_comm (a := (0 : ℂ)), eq_comm (a := (1 : ℂ)),
        map_eq_one_iff _ (starRingEnd ℂ).injective]
    · simp

/-- At `m = 0`, `f.symmPowerLData 0` equals the canonical meromorphic-normal-form presentation of
`riemannZetaData`. -/
theorem symmPowerLData_zero_eq (f : Newform N k) :
    f.symmPowerLData 0 =
      { riemannZetaData with completed := toMeromorphicNFOn completedRiemannZeta Set.univ } := by
  have hcoeff : f.symmPowerCoeff 0 = riemannZetaData.coeff := by
    ext n; simp [f.symmPowerCoeff_zero_eq_zeta n]
  rw [symmPowerLData_def, hcoeff, symmPowerConductor_zero, symmPowerGammaR_zero,
    symmPowerGammaC_zero]
  simp only [↓reduceIte, ← riemannZetaData_conductor, ← riemannZetaData_gammaR,
    ← riemannZetaData_gammaC, ← riemannZetaData_polarOrder]
  exact ofSeries_riemannZetaData

/-- At `m = 0`, `f.symmPowerLData 0` satisfies `EqOffZero` against the canonical
meromorphic-normal-form Riemann zeta card. -/
theorem symmPowerLData_zero_eqOffZero_riemannZetaData (f : Newform N k) :
    (f.symmPowerLData 0).EqOffZero
      { riemannZetaData with completed := toMeromorphicNFOn completedRiemannZeta Set.univ } := by
  rw [f.symmPowerLData_zero_eq]

/-- Away from `{0, 1}`, `(f.symmPowerLData 0).completed s = riemannZetaData.completed s`. -/
theorem symmPowerLData_zero_completed_eq (f : Newform N k) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (f.symmPowerLData 0).completed s = riemannZetaData.completed s := by
  rw [f.symmPowerLData_zero_eq, riemannZetaData_completed]
  exact TauCeti.toMeromorphicNFOn_apply_of_analyticAt TauCeti.meromorphic_completedRiemannZeta
    (TauCeti.analyticAt_completedRiemannZeta hs0 hs1)

private lemma hasMeromorphicContinuation_normalizedRiemannZeta :
    ({ riemannZetaData with completed := toMeromorphicNFOn completedRiemannZeta Set.univ } :
      AnalyticLFunctionData).HasMeromorphicContinuation := by
  refine ⟨meromorphicOn_univ.mp (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [meromorphicOrderAt_congr
      (TauCeti.meromorphic_completedRiemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ p)), ← riemannZetaData_completed]
    exact riemannZetaData_hasMeromorphicContinuation.meromorphicOrderAt_eq p hp
  · have han := riemannZetaData_hasMeromorphicContinuation.analyticAt p hp
    rw [riemannZetaData_completed] at han
    have hnf := meromorphicNFOn_toMeromorphicNFOn completedRiemannZeta Set.univ (Set.mem_univ p)
    exact han.congr ((hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds han.meromorphicNFAt).mp
      (TauCeti.meromorphic_completedRiemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ p))).symm

/-- At `m = 0`, `(f.symmPowerLData 0).entireCompletion = riemannZetaData.entireCompletion`. -/
@[simp] theorem symmPowerLData_zero_entireCompletion (f : Newform N k) :
    (f.symmPowerLData 0).entireCompletion = riemannZetaData.entireCompletion := by
  rw [f.symmPowerLData_zero_eq]; symm
  apply hasMeromorphicContinuation_normalizedRiemannZeta.entireCompletion_unique
    riemannZetaData_hasMeromorphicContinuation.differentiable_entireCompletion.continuous
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [riemannZetaData_hasMeromorphicContinuation.entireCompletion_eq hs,
    AnalyticLFunctionData.polarPolynomial_def, AnalyticLFunctionData.polarPolynomial_def]
  simp only [riemannZetaData_completed]
  rw [TauCeti.toMeromorphicNFOn_apply_of_analyticAt TauCeti.meromorphic_completedRiemannZeta
    (TauCeti.analyticAt_completedRiemannZeta hs0 hs1)]

private noncomputable def symmPowerOneCompletion (f : Newform N k) (s : ℂ) : ℂ :=
  2 * (N : ℂ) ^ (-(((k : ℂ) - 1) / 4)) *
    CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) (s + ((k : ℂ) - 1) / 2)

private lemma LSeries_qExpansion_eq_L_of_lt_re (f : Newform N k) (hk : 0 < k) {t : ℂ}
    (ht : ((k : ℝ) + 1) / 2 < t.re) :
    LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) t = ModularForm.L hk f.toCuspForm t := by
  let U : Set ℂ := {z : ℂ | ((k : ℝ) + 1) / 2 < z.re}
  have habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
      CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm
  have hL_an : AnalyticOnNhd ℂ (LSeries fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) U :=
    (LSeries_analyticOnNhd _).mono fun z (hz : ((k : ℝ) + 1) / 2 < z.re) ↦
      habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  have hM_an : AnalyticOnNhd ℂ (ModularForm.L hk f.toCuspForm) U := fun z _ ↦
    (CuspForm.differentiable_L hk f.toCuspForm).analyticAt z
  let w : ℂ := ((k : ℝ) / 2 + 2 : ℝ)
  have hev : LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) =ᶠ[𝓝 w]
      ModularForm.L hk f.toCuspForm := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp [w] : (k : ℝ) / 2 + 1 < w.re)] with z hz
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
      CuspForm.LSeries_qExpansion_coeff_eq hk f.toCuspForm hz
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hM_an
    (convex_halfSpace_re_gt (((k : ℝ) + 1) / 2)).isPreconnected
    (by simp only [U, Set.mem_ofPred_eq, Complex.ofReal_re, w]; linarith) hev ht

private lemma LSeries_symmPowerCoeff_one_eq (f : Newform N k) (s : ℂ) :
    LSeries (f.symmPowerCoeff 1) s =
      LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (s + ((k : ℂ) - 1) / 2) := by
  have hc : f.symmPowerCoeff 1 =
      fun n ↦ (qExpansion 1 f.toCuspForm).coeff n * (n : ℂ) ^ (-(((k : ℂ) - 1) / 2)) := by
    ext n; rw [f.symmPowerCoeff_one_eq_unitary n, Complex.cpow_neg, div_eq_mul_inv]; congr 2
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
  rw [hc]; exact TauCeti.LSeries.LSeries_mul_natCast_cpow_neg _ _ s

private lemma symmPowerOneCompletion_eq_series (f : Newform N k) (hk : 0 < k) {s : ℂ}
    (hs : 1 < s.re) :
    symmPowerOneCompletion f s =
      ((symmPowerConductor N 1 : ℕ+) : ℂ) ^ (s / 2) * (f.symmPowerLData 1).gammaFactor s *
        LSeries (f.symmPowerCoeff 1) s := by
  let t : ℂ := s + ((k : ℂ) - 1) / 2
  have ht_re : ((k : ℝ) + 1) / 2 < t.re := by
    simp only [t, add_re, div_ofNat_re, sub_re, intCast_re, one_re]; linarith
  have ht_pos : 0 < t.re := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [t, add_re, div_ofNat_re, sub_re, intCast_re, one_re]; linarith
  have hγ : Complex.Gammaℂ t ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ht_pos)
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos ht_pos zero_lt_one))
  have hNpow : (N : ℂ) ^ (-(((k : ℂ) - 1) / 4)) * (N : ℂ) ^ (t / 2) = (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]; congr 1; simp only [t]; ring
  rw [symmPowerOneCompletion,
    CuspForm.frickeCompletedL_eq_cpow_mul_Λ f.toCuspForm (N.toPNat (NeZero.pos N)) hk t,
    show ((N.toPNat (NeZero.pos N) : ℕ+) : ℕ) = N from rfl, LSeries_symmPowerCoeff_one_eq,
    LSeries_qExpansion_eq_L_of_lt_re f hk ht_re,
    ModularForm.L_apply_of_ne_zero hk f.toCuspForm (Complex.ne_zero_of_re_pos ht_pos),
    show (f.symmPowerLData 1).gammaFactor s = Complex.Gammaℂ t by
      simp [AnalyticLFunctionData.gammaFactor_def, t]]
  calc
    2 * (N : ℂ) ^ (-(((k : ℂ) - 1) / 4)) * ((N : ℂ) ^ (t / 2) * ModularForm.Λ hk f.toCuspForm t)
        = 2 * (N : ℂ) ^ (s / 2) * ModularForm.Λ hk f.toCuspForm t := by rw [← hNpow]; ring
    _ = ((symmPowerConductor N 1 : ℕ+) : ℂ) ^ (s / 2) * Complex.Gammaℂ t *
          (ModularForm.Λ hk f.toCuspForm t * (2 / Complex.Gammaℂ t)) := by simp; field_simp [hγ]

private lemma exp_decay_of_atImInfty {F : ℍ → ℂ}
    (hcont : ContinuousOn (fun u : ℝ ↦ F (ofComplex (Complex.I * u))) (Set.Ioi 0))
    {c : ℝ} (_hc : 0 < c) (hO : F =O[atImInfty] fun τ ↦ Real.exp (-c * τ.im)) :
    ∃ C ≥ 0, ∀ u ∈ Set.Ioi (1 : ℝ),
      ‖F (ofComplex (Complex.I * u))‖ ≤ C * Real.exp (-c * u ^ (1 : ℝ)) := by
  obtain ⟨D, hD_pos, hD⟩ := hO.exists_pos
  have htend : Tendsto (fun u : ℝ ↦ ofComplex (Complex.I * u)) atTop atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [ofComplex_apply_of_im_pos (by simpa using ht : 0 < (Complex.I * (t : ℂ)).im), ← coe_im]
  have hEv := htend.eventually hD.bound
  rw [eventually_atTop] at hEv; obtain ⟨T, hT⟩ := hEv
  let T' : ℝ := max T 1
  have hcont_div : ContinuousOn (fun u : ℝ ↦ ‖F (ofComplex (Complex.I * u))‖ / Real.exp (-c * u))
      (Set.Icc 1 T') :=
    ((hcont.mono fun u (hu : u ∈ Set.Icc 1 T') ↦ lt_of_lt_of_le zero_lt_one hu.1).norm.div
      (by fun_prop) fun u _ ↦ (Real.exp_pos _).ne')
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T')).exists_bound_of_continuousOn hcont_div
  refine ⟨max D (max E 0), le_trans hD_pos.le (le_max_left _ _), fun u hu ↦ ?_⟩
  have hu1 : 1 < u := hu; rw [Real.rpow_one]
  by_cases huT : u ≤ T'
  · have h1 := hE u ⟨hu1.le, huT⟩
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le),
      div_le_iff₀ (Real.exp_pos _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left E 0).trans (le_max_right D (max E 0))) (Real.exp_pos _).le)
  · have h1 := hT u ((le_max_left T 1).trans (le_of_not_ge huT))
    have him : (ofComplex (Complex.I * u)).im = u := by
      simp [ofComplex_apply_of_im_pos (by simpa using lt_trans zero_lt_one hu1 :
        0 < (Complex.I * (u : ℂ)).im)]
    rw [him, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left D _) (Real.exp_pos _).le)

open ConjAct Pointwise in
private lemma orderLE_Λ_cuspForm (f : Newform N k) (hk : 0 < k) :
    TauCeti.OrderLE (ModularForm.Λ hk f.toCuspForm) 1 := by
  let P := ModularForm.weakFEPair hk f.toCuspForm
  have hS : IsStrongFEPair P := CuspForm.isStrongFEPair hk f.toCuspForm
  have hΛ_eq : ModularForm.Λ hk f.toCuspForm = P.Λ₀ := by
    ext s; change P.Λ s = P.Λ₀ s; rw [WeakFEPair.Λ, hS.hf₀, hS.hg₀]; simp
  rw [hΛ_eq]
  obtain ⟨c₁, hc₁, hc₁O⟩ := ModularFormClass.exp_decay_atImInfty' (f := f.toCuspForm)
    (CuspFormClass.zero_at_infty f.toCuspForm)
  obtain ⟨C₁, hC₁, hbf⟩ := exp_decay_of_atImInfty (by fun_prop) hc₁ hc₁O
  let _ : (ConjAct.toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ •
      ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))).IsArithmetic := by
    simpa [show (ModularGroup.S : GL (Fin 2) ℝ) = Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S
        from rfl, show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl, map_inv] using
      Subgroup.IsArithmetic.conj
        ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S)⁻¹
  obtain ⟨c₂, hc₂, hc₂O⟩ := ModularFormClass.exp_decay_atImInfty'
    (f := ModularForm.translate f.toCuspForm ModularGroup.S)
    (CuspFormClass.zero_at_infty (CuspForm.translate f.toCuspForm ModularGroup.S))
  obtain ⟨C₂, hC₂, hbg⟩ := exp_decay_of_atImInfty (by fun_prop) hc₂ hc₂O
  exact P.orderLE_Λ₀_of_norm_sub_le_exp_neg_mul_rpow hC₁ hc₁ one_pos hC₂ hc₂ one_pos
    (fun u hu ↦ by rw [hS.hf₀, sub_zero]; exact hbf u hu)
    (fun u hu ↦ by rw [hS.hg₀, sub_zero]; exact hbg u hu)

/-- **Unconditional analytic properties at `m = 1`**: for any newform `f` of positive weight
`0 < k` and trivial nebentypus `f.χ = 1`, `f.symmPowerLData 1` satisfies Dirichlet agreement,
meromorphic continuation, the functional equation, `OrderLE ... entireCompletion 1`,
nonvanishing at `2`, and critical-strip confinement `0 ≤ ρ.re ≤ 1` for all zeros of `completed`,
proved under standard Lean axioms. -/
theorem symmPowerLData_one_analytic_props (f : Newform N k) (hk : 0 < k) (hχ : f.χ = 1) :
    (f.symmPowerLData 1).HasDirichletAgreement ∧
      (f.symmPowerLData 1).HasMeromorphicContinuation ∧
      (f.symmPowerLData 1).HasFunctionalEquation ∧
      TauCeti.OrderLE (f.symmPowerLData 1).entireCompletion 1 ∧
      (f.symmPowerLData 1).completed 2 ≠ 0 ∧
      ∀ ρ : ℂ, (f.symmPowerLData 1).completed ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  let d := f.symmPowerLData 1
  have hdiff_one : Differentiable ℂ (symmPowerOneCompletion f) :=
    ((CuspForm.differentiable_frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N))).comp
      (differentiable_id.add_const (((k : ℂ) - 1) / 2))).const_mul _
  have hcomp : d.completed = symmPowerOneCompletion f := by
    rw [show d = f.symmPowerLData 1 from rfl, symmPowerLData_def,
      AnalyticLFunctionData.ofSeries_completed]
    refine TauCeti.meromorphicContinuation_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff_one).meromorphicNFOn fun s hs ↦ ?_
    have h1 := symmPowerOneCompletion_eq_series f hk hs
    have hγeq : (AnalyticLFunctionData.ofSeries (f.symmPowerCoeff 1) (symmPowerConductor N 1)
        (symmPowerGammaR 1) (symmPowerGammaC k 1)
        (if (1 : ℕ) = 0 then Finsupp.single 0 1 + Finsupp.single 1 1 else 0)).gammaFactor =
        (f.symmPowerLData 1).gammaFactor := rfl
    rw [← hγeq] at h1; exact h1
  have hdiff : Differentiable ℂ d.completed := hcomp ▸ hdiff_one
  have hD : d.HasDirichletAgreement := by
    refine ⟨by simp [d, f.symmPowerCoeff_one 1], by simp [d], fun s hs ↦ ?_⟩
    rw [hcomp, symmPowerOneCompletion_eq_series f hk hs]; simp [d]
  have hM : d.HasMeromorphicContinuation :=
    ⟨fun s ↦ (hdiff.analyticAt s).meromorphicAt, fun p hp ↦ by simp [d] at hp,
      fun p _ ↦ hdiff.analyticAt p⟩
  have hnonvan_gt_one : ∀ s : ℂ, 1 < s.re → d.completed s ≠ 0 := by
    intro s hs; rw [hD.completed_eq s hs, symmPowerLData_conductor, symmPowerConductor_one]
    have hpow0 : (N : ℂ) ^ (s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    have ht_re : ((k : ℝ) + 1) / 2 < (s + ((k : ℂ) - 1) / 2).re := by
      simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]; linarith
    have ht_pos : 0 < (s + ((k : ℂ) - 1) / 2).re := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]; linarith
    have hγ0 : d.gammaFactor s ≠ 0 := by
      rw [AnalyticLFunctionData.gammaFactor_def, symmPowerLData_gammaR, symmPowerLData_gammaC,
        symmPowerGammaR_one, symmPowerGammaC_one]
      simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, Multiset.map_singleton,
        Multiset.prod_singleton, ← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ht_pos)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos ht_pos zero_lt_one))
    have hL0 : LSeries d.coeff s ≠ 0 := by
      rw [symmPowerLData_coeff, LSeries_symmPowerCoeff_one_eq]
      exact f.LSeries_ne_zero_of_lt_re ht_re
    exact mul_ne_zero (mul_ne_zero hpow0 hγ0) hL0
  have hne2 : d.completed 2 ≠ 0 := hnonvan_gt_one 2 (by norm_num)
  have hsd : d.dual = d :=
    PaperLib.LSeries.IsSelfDual.dual_eq (symmPowerLData_isSelfDual_of_χ_eq_one f hχ 1)
  have hfe_val : ∀ s : ℂ,
      d.completed (1 - s) = (Complex.I ^ k * f.frickeSign hχ) * d.completed s := by
    intro s; rw [hcomp, symmPowerOneCompletion, symmPowerOneCompletion]
    rw [show (1 - s) + ((k : ℂ) - 1) / 2 = (k : ℂ) - (s + ((k : ℂ) - 1) / 2) by ring,
      f.frickeCompletedL_sub_eq hχ (s + ((k : ℂ) - 1) / 2)]; ring
  have hsign := f.I_zpow_mul_frickeSign_eq_one_or_neg_one hχ
  have hroot_eq : d.rootNumber = Complex.I ^ k * f.frickeSign hχ := by
    have hconj_m1 : conj (d.completed (-1)) = d.completed (-1) := by
      simpa [AnalyticLFunctionData.dual_completed_apply] using
        congrArg (fun x : AnalyticLFunctionData ↦ x.completed (-1)) hsd
    have hval_m1 : d.completed (-1) = (Complex.I ^ k * f.frickeSign hχ) * d.completed 2 := by
      simpa [show (1 : ℂ) - 2 = -1 by norm_num] using hfe_val 2
    have hrn : d.rootNumber = d.completed 2 / conj (d.completed (-1)) := by
      change (f.symmPowerLData 1).rootNumber = _
      rw [symmPowerLData_def, AnalyticLFunctionData.ofSeries_rootNumber]; rfl
    rw [hrn, hconj_m1, hval_m1, mul_comm (Complex.I ^ k * f.frickeSign hχ) (d.completed 2),
      div_mul_cancel_left₀ hne2]
    rcases hsign with h | h <;> simp [h]
  have hF : d.HasFunctionalEquation := by
    refine ⟨?_, fun s ↦ by simp [d], fun s _ _ ↦ ?_⟩
    · rw [hroot_eq]; rcases hsign with h | h <;> simp [h]
    · have hdual : d.dual.completed = d.completed := congrArg AnalyticLFunctionData.completed hsd
      have hfe2 := hfe_val (1 - s); rw [sub_sub_cancel] at hfe2
      rw [hdual, hroot_eq]
      rcases hsign with h | h
      · rw [h, one_mul] at hfe2 ⊢; exact hfe2
      · rw [h, neg_one_mul] at hfe2 ⊢; rw [hfe2]
  have hord : TauCeti.OrderLE d.entireCompletion 1 := by
    have hent : d.entireCompletion = d.completed := by
      symm; refine hM.entireCompletion_unique hdiff.continuous fun s _ ↦ ?_
      simp [d, AnalyticLFunctionData.polarPolynomial_def]
    rw [hent, hcomp]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hfun : symmPowerOneCompletion f = fun s : ℂ ↦
        2 * (N : ℂ) ^ (s / 2) * ModularForm.Λ hk f.toCuspForm (s + ((k : ℂ) - 1) / 2) := by
      ext s
      rw [symmPowerOneCompletion,
        CuspForm.frickeCompletedL_eq_cpow_mul_Λ f.toCuspForm (N.toPNat (NeZero.pos N)) hk,
        show ((N.toPNat (NeZero.pos N) : ℕ+) : ℕ) = N from rfl]
      have hadd : (N : ℂ) ^ (-(((k : ℂ) - 1) / 4)) *
          (N : ℂ) ^ ((s + ((k : ℂ) - 1) / 2) / 2) = (N : ℂ) ^ (s / 2) := by
        rw [← Complex.cpow_add _ _ hN0]; congr 1; ring
      rw [← mul_assoc, mul_assoc 2, hadd]
    rw [hfun]
    have hord_pow : TauCeti.OrderLE (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) 1 := by
      have heq : (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) =
          fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) / 2 * s) := by
        ext s; rw [Complex.cpow_def_of_ne_zero hN0]; ring_nf
      rw [heq]; exact TauCeti.orderLE_cexp_mul (Complex.log (N : ℂ) / 2)
    have hord_Λ : TauCeti.OrderLE (fun s : ℂ ↦
        ModularForm.Λ hk f.toCuspForm (s + ((k : ℂ) - 1) / 2)) 1 := by
      simpa using (orderLE_Λ_cuspForm f hk).comp_mul_add 1 (((k : ℂ) - 1) / 2)
    exact (hord_pow.const_mul 2).mul hord_Λ
  refine ⟨hD, hM, hF, hord, hne2, fun ρ hρ ↦ ?_⟩
  by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · have hne := hnonvan_gt_one (1 - conj ρ) (by simp; linarith)
    have hfeq := hF.completed_eq ρ (by simp [d]) (by simp [d])
    rw [hρ, AnalyticLFunctionData.dual_completed_apply] at hfeq
    have heps : d.rootNumber ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hF.norm_rootNumber]; exact one_ne_zero)
    have h0 := (mul_eq_zero.mp hfeq.symm).resolve_left heps
    rw [map_eq_zero, map_sub, map_one] at h0; exact hne h0
  · exact hnonvan_gt_one ρ hgt hρ

end AnalyticData

end HeckeRing.GL2.Newform

end
