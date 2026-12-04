module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Proof of Julia Robinson's Interpretability of $\mathbb{Z}$ in $\mathcal{O}_K$

This module proves `juliaRobinson_ringOfIntegers_int_proof`, establishing that for every
algebraic number field `K : Type`, the ring of rational integers $\mathbb{Z}$ is injectively
$\emptyset$-interpretable in `NumberField.RingOfIntegers K` in `FirstOrder.Language.ring`.

## Proof overview

Fix an algebraic number field `K` of degree `d = Module.finrank ℚ K > 0` and write
$\mathcal{O}_K = \mathrm{NumberField.RingOfIntegers}\ K$.
1. **Uniformly finite divisor-shift family**: For each `m : 𝓞 K`, define
   $S_m := \{x \in \mathcal{O}_K \mid m \ne 0 \land \forall j \in \{1, \dots, d + 1\},\;
   (x + j) \mid m\}$.
   By pigeonhole over the `d` complex embeddings `K →ₐ[ℚ] ℂ`, every `x ∈ S_m` admits a shift
   `j₀ ∈ {1, ..., d + 1}` with `‖σ (x + j₀)‖ ≥ 1 / 2` for all `σ`, bounding every conjugate of `x`
   in terms of `|Algebra.norm ℤ m|`. Hence `S_m` is finite via
   `NumberField.Embeddings.finite_of_norm_le`.
2. **Parameter-free arithmetic definition of $\mathbb{N} \subseteq \mathcal{O}_K$**: Using
   `A(m, a, q; y) ↔ y ∈ S_m ∧ ¬ IsCoprime (a - y) q`, the formula
   $\Phi_\mathbb{N}(x) :\iff \exists m, a, q,\; A(m, a, q; x) \land \forall y,\;
   (A(m, a, q; y) \land y \ne 0 \to A(m, a, q; y - 1))$
   defines `Set.range (Nat.cast : ℕ → 𝓞 K)`:
   - Soundness follows by descending induction from `x` and finiteness of `S_m`.
   - Completeness for `n : ℕ` takes `m = (n + d + 1)!`, picks `n + 1` primes `p₀ < ⋯ < pₙ`
     strictly above the maximum norm `|N(y - z)|` on `S_m × S_m`, sets `q = ∏ k, pₖ`, and chooses
     `a ≡ k (mod pₖ)` via `Nat.chineseRemainderOfFinset`.
3. **First-order realization and interpretation**: Setting $\Phi_\mathbb{Z}(x) :\iff
   \Phi_\mathbb{N}(x) \lor \Phi_\mathbb{N}(-x)$ in `FirstOrder.Language.ring` gives a
   parameter-free 1-dimensional domain formula defining `Set.range (Int.cast : ℤ → 𝓞 K)`,
   yielding an injective $\emptyset$-interpretation of $\mathbb{Z}$ in $\mathcal{O}_K$.
-/

section AlgebraicNumberTheoryHelpers

open scoped BigOperators NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The divisor-shift subset
`S_m = {x : 𝓞 K | m ≠ 0 ∧ ∀ j : Fin (d + 1), (x + (j + 1)) ∣ m}` where `d = finrank ℚ K`. -/
private def divisorShiftSet (m : 𝓞 K) : Set (𝓞 K) :=
  {x : 𝓞 K | m ≠ 0 ∧
    ∀ j : Fin (Module.finrank ℚ K + 1), (x + ((j.1 + 1 : ℕ) : 𝓞 K)) ∣ m}

/-- Every algebraic integer divides its rational integer norm in `𝓞 K`. -/
private lemma dvd_norm_int (z : 𝓞 K) : z ∣ (Algebra.norm ℤ z : 𝓞 K) := by
  let P : Polynomial ℤ := (Algebra.lmul ℤ (𝓞 K) z).charpoly
  have hroot : Polynomial.aeval z P = 0 := Algebra.aeval_self_charpoly_lmul z
  have hsplit : P.divX * Polynomial.X + Polynomial.C (P.coeff 0) = P :=
    Polynomial.divX_mul_X_add P
  have h0 : Polynomial.aeval z P.divX * z + (P.coeff 0 : 𝓞 K) = 0 := by
    have h := congrArg (Polynomial.aeval z) hsplit
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, hroot] at h
    exact h
  have hdvd_coeff : z ∣ (P.coeff 0 : 𝓞 K) := by
    refine ⟨-Polynomial.aeval z P.divX, ?_⟩
    linear_combination h0
  have hdet : Algebra.norm ℤ z = (-1 : ℤ) ^ Module.finrank ℤ (𝓞 K) * P.coeff 0 := by
    rw [Algebra.norm_apply]
    exact LinearMap.det_eq_sign_charpoly_coeff (Algebra.lmul ℤ (𝓞 K) z)
  have hcast : (Algebra.norm ℤ z : 𝓞 K) =
      ((-1 : ℤ) ^ Module.finrank ℤ (𝓞 K) : 𝓞 K) * (P.coeff 0 : 𝓞 K) := by
    exact_mod_cast hdet
  rw [hcast]
  exact dvd_mul_of_dvd_right hdvd_coeff _

/-- A rational prime `p` is never a unit in `𝓞 K`. -/
private lemma not_isUnit_natPrime_cast {p : ℕ} (hp : p.Prime) : ¬ IsUnit ((p : ℕ) : 𝓞 K) := by
  intro hu
  have hnu : IsUnit (Algebra.norm ℤ ((p : ℕ) : 𝓞 K)) := hu.map (Algebra.norm ℤ)
  have hnorm : Algebra.norm ℤ ((p : ℕ) : 𝓞 K) = (p : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
    have heq : ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [heq, Algebra.norm_algebraMap]
  rw [hnorm] at hnu
  have hpos : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
  have hp_unit : IsUnit (p : ℤ) := (isUnit_pow_iff hpos.ne').mp hnu
  have h1 : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hp_unit
  exact hp.ne_one (by simpa using h1)

/-- If `z` is not coprime to a rational prime `p` in `𝓞 K`, then `p` divides `Algebra.norm ℤ z`. -/
private lemma prime_dvd_norm_int_of_not_isCoprime {p : ℕ} (hp : p.Prime) {z : 𝓞 K}
    (hnc : ¬ IsCoprime z ((p : ℕ) : 𝓞 K)) : (p : ℤ) ∣ Algebra.norm ℤ z := by
  by_contra hndvd
  have hndvd_nat : ¬ p ∣ (Algebra.norm ℤ z).natAbs := fun h ↦ hndvd (Int.natCast_dvd.mpr h)
  have hcop_nat : Nat.Coprime p (Algebra.norm ℤ z).natAbs :=
    hp.coprime_iff_not_dvd.mpr hndvd_nat
  have hcop_int : IsCoprime (Algebra.norm ℤ z) (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    exact hcop_nat
  obtain ⟨u, v, huv⟩ := hcop_int
  obtain ⟨w, hw⟩ := dvd_norm_int z
  refine hnc ⟨(u : 𝓞 K) * w, (v : 𝓞 K), ?_⟩
  have hcast : (u : 𝓞 K) * (Algebra.norm ℤ z : 𝓞 K) + (v : 𝓞 K) * ((p : ℕ) : 𝓞 K) = 1 := by
    have h := congrArg (Int.cast : ℤ → 𝓞 K) huv
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h
  rw [hw] at hcast
  linear_combination hcast

/-- The product of the complex norms of all conjugates of `y : 𝓞 K` equals `|Algebra.norm ℤ y|`. -/
private lemma prod_norm_embeddings_eq_abs_norm_int (y : 𝓞 K) :
    ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (y : K)‖ = |(Algebra.norm ℤ y : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (y : K), ← Algebra.coe_norm_int y]
  have hmap : algebraMap ℚ ℂ (Algebra.norm ℤ y : ℚ) = ((Algebra.norm ℤ y : ℤ) : ℂ) := by
    simp
  rw [hmap, Complex.norm_intCast]

/-- If `y ∣ m` with `m ≠ 0` in `𝓞 K`, then `|Algebra.norm ℤ y| ≤ |Algebra.norm ℤ m|`. -/
private lemma abs_norm_int_le_of_dvd {y m : 𝓞 K} (hdvd : y ∣ m) (hm : m ≠ 0) :
    |(Algebra.norm ℤ y : ℝ)| ≤ |(Algebra.norm ℤ m : ℝ)| := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hm
  have hnc0 : Algebra.norm ℤ c ≠ 0 := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).not.mpr hc0
  have hge1 : (1 : ℝ) ≤ |(Algebra.norm ℤ c : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ c| := Int.one_le_abs hnc0
    exact_mod_cast h1
  rw [map_mul, Int.cast_mul, abs_mul]
  calc
    |(Algebra.norm ℤ y : ℝ)| = |(Algebra.norm ℤ y : ℝ)| * 1 := (mul_one _).symm
    _ ≤ |(Algebra.norm ℤ y : ℝ)| * |(Algebra.norm ℤ c : ℝ)| :=
      mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)

/-- Pigeonhole lemma: for every `x : 𝓞 K`, some shift `j₀ ∈ {1, ..., d + 1}` keeps every complex
conjugate of `x + j₀` at distance at least `1 / 2` from `0`. -/
private lemma exists_shift_half_le_norm (x : 𝓞 K) :
    ∃ j₀ : Fin (Module.finrank ℚ K + 1),
      ∀ σ : K →ₐ[ℚ] ℂ, (1 / 2 : ℝ) ≤ ‖σ ((x + ((j₀.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K)‖ := by
  classical
  by_contra h
  push Not at h
  let f : Fin (Module.finrank ℚ K + 1) → (K →ₐ[ℚ] ℂ) := fun j ↦ Classical.choose (h j)
  have hf : ∀ j, ‖f j ((x + ((j.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K)‖ < 1 / 2 :=
    fun j ↦ Classical.choose_spec (h j)
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) < Fintype.card (Fin (Module.finrank ℚ K + 1)) := by
    rw [Fintype.card_fin, AlgHom.card]
    exact Nat.lt_succ_self _
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h1 := hf j₁
  have h2 := hf j₂
  rw [heq] at h1
  set σ : K →ₐ[ℚ] ℂ := f j₂
  let z : ℤ := (j₁.1 : ℤ) - (j₂.1 : ℤ)
  have hdiff : (z : ℂ) =
      σ ((x + ((j₁.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K) -
        σ ((x + ((j₂.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K) := by
    simp only [z, map_add, map_natCast]
    push_cast
    ring
  have hlt1 : ‖(z : ℂ)‖ < 1 := by
    rw [hdiff]
    calc
      ‖σ ((x + ((j₁.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K) -
          σ ((x + ((j₂.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K)‖
          ≤ ‖σ ((x + ((j₁.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K)‖ +
            ‖σ ((x + ((j₂.1 + 1 : ℕ) : 𝓞 K) : 𝓞 K) : K)‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hne_int : z ≠ 0 := by
    intro hzero
    exact hne (Fin.ext (by omega))
  have hge1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h1z : (1 : ℤ) ≤ |z| := Int.one_le_abs hne_int
    exact_mod_cast h1z
  linarith

/-- Every `divisorShiftSet m` is finite. -/
private lemma finite_divisorShiftSet (m : 𝓞 K) : (divisorShiftSet m).Finite := by
  classical
  set d := Module.finrank ℚ K
  set B : ℝ := (2 : ℝ) ^ (d - 1) * |(Algebra.norm ℤ m : ℝ)| + (d + 1 : ℝ)
  have hfinK : {z : K | IsIntegral ℤ z ∧ ∀ φ : K →+* ℂ, ‖φ z‖ ≤ B}.Finite :=
    NumberField.Embeddings.finite_of_norm_le K ℂ B
  have hfinO : ((fun z : 𝓞 K ↦ (z : K)) ⁻¹'
      {z : K | IsIntegral ℤ z ∧ ∀ φ : K →+* ℂ, ‖φ z‖ ≤ B}).Finite :=
    hfinK.preimage (fun _ _ _ _ h ↦ Subtype.ext h)
  refine hfinO.subset ?_
  intro x hx
  rcases hx with ⟨hm, hdvd⟩
  refine ⟨NumberField.RingOfIntegers.isIntegral_coe x, fun φ ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := exists_shift_half_le_norm x
  set y : 𝓞 K := x + ((j₀.1 + 1 : ℕ) : 𝓞 K)
  set σ₀ : K →ₐ[ℚ] ℂ := φ.toRatAlgHom
  have hcard_erase : (Finset.univ.erase σ₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, AlgHom.card]
  have hprod_ge : ‖σ₀ (y : K)‖ * (1 / 2 : ℝ) ^ (d - 1) ≤ |(Algebra.norm ℤ m : ℝ)| := by
    calc
      ‖σ₀ (y : K)‖ * (1 / 2 : ℝ) ^ (d - 1)
          = ‖σ₀ (y : K)‖ * ∏ _σ ∈ Finset.univ.erase σ₀, (1 / 2 : ℝ) := by
            rw [Finset.prod_const, hcard_erase]
      _ ≤ ‖σ₀ (y : K)‖ * ∏ σ ∈ Finset.univ.erase σ₀, ‖σ (y : K)‖ := by
            gcongr with σ _
            exact hj₀ σ
      _ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (y : K)‖ :=
            Finset.mul_prod_erase Finset.univ (fun σ ↦ ‖σ (y : K)‖) (Finset.mem_univ σ₀)
      _ = |(Algebra.norm ℤ y : ℝ)| := prod_norm_embeddings_eq_abs_norm_int y
      _ ≤ |(Algebra.norm ℤ m : ℝ)| := abs_norm_int_le_of_dvd (hdvd j₀) hm
  have hy_le : ‖σ₀ (y : K)‖ ≤ (2 : ℝ) ^ (d - 1) * |(Algebra.norm ℤ m : ℝ)| := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hpow_pos.le
    have hcancel : (2 : ℝ) ^ (d - 1) * (‖σ₀ (y : K)‖ * (1 / 2 : ℝ) ^ (d - 1)) = ‖σ₀ (y : K)‖ := by
      calc
        (2 : ℝ) ^ (d - 1) * (‖σ₀ (y : K)‖ * (1 / 2 : ℝ) ^ (d - 1))
            = ‖σ₀ (y : K)‖ * ((2 : ℝ) * (1 / 2 : ℝ)) ^ (d - 1) := by
              rw [mul_pow]; ring
        _ = ‖σ₀ (y : K)‖ := by norm_num
    linarith
  have hdecomp : φ (x : K) = σ₀ (y : K) - ((j₀.1 + 1 : ℕ) : ℂ) := by
    have hσ : σ₀ (x : K) = φ (x : K) := rfl
    have hy_val : σ₀ (y : K) = σ₀ (x : K) + ((j₀.1 + 1 : ℕ) : ℂ) := by
      simp [y]
    rw [hy_val, hσ]
    ring
  have hj_le : (j₀.1 + 1 : ℝ) ≤ (d + 1 : ℝ) := by
    have hlt : j₀.1 < d + 1 := j₀.2
    have hle : j₀.1 + 1 ≤ d + 1 := hlt
    exact_mod_cast hle
  calc
    ‖φ (x : K)‖ = ‖σ₀ (y : K) - ((j₀.1 + 1 : ℕ) : ℂ)‖ := by rw [hdecomp]
    _ ≤ ‖σ₀ (y : K)‖ + ‖((j₀.1 + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
    _ = ‖σ₀ (y : K)‖ + ((j₀.1 + 1 : ℕ) : ℝ) := by rw [Complex.norm_natCast]
    _ ≤ (2 : ℝ) ^ (d - 1) * |(Algebra.norm ℤ m : ℝ)| + (d + 1 : ℝ) := by
      push_cast
      linarith

/-- Strictly increasing sequence of rational primes strictly larger than `B`. -/
private noncomputable def largePrimeSeq (B : ℕ) : ℕ → ℕ
  | 0 => Classical.choose (Nat.exists_infinite_primes (B + 1))
  | k + 1 => Classical.choose (Nat.exists_infinite_primes (largePrimeSeq B k + 1))

private lemma largePrimeSeq_prime (B k : ℕ) : (largePrimeSeq B k).Prime := by
  cases k with
  | zero => exact (Classical.choose_spec (Nat.exists_infinite_primes (B + 1))).2
  | succ k => exact (Classical.choose_spec (Nat.exists_infinite_primes (largePrimeSeq B k + 1))).2

private lemma largePrimeSeq_strictMono (B : ℕ) : StrictMono (largePrimeSeq B) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h := (Classical.choose_spec (Nat.exists_infinite_primes (largePrimeSeq B k + 1))).1
  change largePrimeSeq B k < Classical.choose (Nat.exists_infinite_primes (largePrimeSeq B k + 1))
  omega

private lemma lt_largePrimeSeq (B k : ℕ) : B < largePrimeSeq B k := by
  have h0 : B + 1 ≤ largePrimeSeq B 0 :=
    (Classical.choose_spec (Nat.exists_infinite_primes (B + 1))).1
  have hmono : largePrimeSeq B 0 ≤ largePrimeSeq B k :=
    (largePrimeSeq_strictMono B).monotone (Nat.zero_le k)
  omega

/-- The semantic predicate `A(m, a, q; y) ↔ y ∈ S_m ∧ ¬ IsCoprime (a - y) q`. -/
private def coprimeSlice (m a q y : 𝓞 K) : Prop :=
  y ∈ divisorShiftSet m ∧ ¬ IsCoprime (a - y) q

/-- The parameter-free arithmetic predicate defining `ℕ ⊆ 𝓞 K`. -/
private def natDefPred (x : 𝓞 K) : Prop :=
  ∃ m a q : 𝓞 K, coprimeSlice m a q x ∧
    ∀ y : 𝓞 K, coprimeSlice m a q y → y ≠ 0 → coprimeSlice m a q (y - 1)

/-- `natDefPred` defines precisely the image of `ℕ` in `𝓞 K`. -/
private theorem natDefPred_iff (x : 𝓞 K) :
    natDefPred x ↔ ∃ n : ℕ, (n : 𝓞 K) = x := by
  constructor
  · rintro ⟨m, a, q, hx, hstep⟩
    by_contra hnot
    have hne : ∀ k : ℕ, x ≠ (k : 𝓞 K) := fun k hk ↦ hnot ⟨k, hk.symm⟩
    have hdesc : ∀ k : ℕ, coprimeSlice m a q (x - (k : 𝓞 K)) := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        have hnz : x - (k : 𝓞 K) ≠ 0 := sub_ne_zero.mpr (hne k)
        have hnext := hstep _ ih hnz
        have heq : x - (k : 𝓞 K) - 1 = x - ((k + 1 : ℕ) : 𝓞 K) := by
          push_cast
          ring
        rwa [heq] at hnext
    have hinj : Function.Injective (fun k : ℕ ↦ x - (k : 𝓞 K)) := by
      intro k₁ k₂ h
      have hcast : (k₁ : 𝓞 K) = (k₂ : 𝓞 K) := by linear_combination -h
      exact Nat.cast_injective hcast
    have hsub : Set.range (fun k : ℕ ↦ x - (k : 𝓞 K)) ⊆ divisorShiftSet m := by
      rintro _ ⟨k, rfl⟩
      exact (hdesc k).1
    exact (Set.infinite_range_of_injective hinj).not_finite
      ((finite_divisorShiftSet m).subset hsub)
  · rintro ⟨n, rfl⟩
    classical
    set d := Module.finrank ℚ K
    set m : 𝓞 K := (((n + d + 1).factorial : ℕ) : 𝓞 K)
    have hm0 : m ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmem_nat : ∀ k ≤ n, (k : 𝓞 K) ∈ divisorShiftSet m := by
      intro k hk
      refine ⟨hm0, fun j ↦ ?_⟩
      have hpos : 0 < k + (j.1 + 1) := Nat.succ_pos _
      have hle : k + (j.1 + 1) ≤ n + d + 1 := by
        have hj : j.1 < d + 1 := j.2
        omega
      have hdvd_nat : k + (j.1 + 1) ∣ (n + d + 1).factorial :=
        Nat.dvd_factorial hpos hle
      have hdvd_cast : ((k + (j.1 + 1) : ℕ) : 𝓞 K) ∣ m :=
        Nat.cast_dvd_cast hdvd_nat
      simpa only [Nat.cast_add] using hdvd_cast
    let F : Finset (𝓞 K) := (finite_divisorShiftSet m).toFinset
    let B : ℕ := (F ×ˢ F).sup (fun p : 𝓞 K × 𝓞 K ↦ (Algebra.norm ℤ (p.1 - p.2)).natAbs)
    let p : ℕ → ℕ := largePrimeSeq B
    have hp : ∀ k, (p k).Prime := largePrimeSeq_prime B
    have hp_lt : ∀ k, B < p k := lt_largePrimeSeq B
    have hp_nz : ∀ k ∈ Finset.range (n + 1), p k ≠ 0 := fun k _ ↦ (hp k).ne_zero
    have hp_pair : Set.Pairwise (Finset.range (n + 1) : Set ℕ) (Function.onFun Nat.Coprime p) := by
      intro i _ j _ hij
      have hne : p i ≠ p j := (largePrimeSeq_strictMono B).injective.ne hij
      exact (Nat.coprime_primes (hp i) (hp j)).mpr hne
    let crt := Nat.chineseRemainderOfFinset id p (Finset.range (n + 1)) hp_nz hp_pair
    let a : 𝓞 K := (crt.1 : 𝓞 K)
    let q : 𝓞 K := ∏ k ∈ Finset.range (n + 1), ((p k : ℕ) : 𝓞 K)
    have hmod : ∀ k ≤ n, ((p k : ℕ) : 𝓞 K) ∣ (a - (k : 𝓞 K)) := by
      intro k hk
      have hmeq : crt.1 ≡ k [MOD p k] := crt.2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      have hzdvd : (p k : ℤ) ∣ ((crt.1 : ℤ) - (k : ℤ)) := by
        have hzmeq : (crt.1 : ℤ) ≡ (k : ℤ) [ZMOD (p k : ℤ)] := Int.natCast_modEq_iff.mpr hmeq
        exact Int.modEq_iff_dvd.mp hzmeq.symm
      obtain ⟨t, ht⟩ := hzdvd
      refine ⟨(t : 𝓞 K), ?_⟩
      have hcast := congrArg (Int.cast : ℤ → 𝓞 K) ht
      simpa only [a, Int.cast_sub, Int.cast_natCast, Int.cast_mul] using hcast
    have hslice_iff : ∀ y : 𝓞 K, coprimeSlice m a q y ↔ ∃ k ≤ n, y = (k : 𝓞 K) := by
      intro y
      constructor
      · rintro ⟨hyS, hnc⟩
        have hex : ∃ k ∈ Finset.range (n + 1), ¬ IsCoprime (a - y) ((p k : ℕ) : 𝓞 K) := by
          by_contra hall
          push Not at hall
          exact hnc (IsCoprime.prod_right hall)
        obtain ⟨k, hk_mem, hnc_k⟩ := hex
        have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        have hnc_diff : ¬ IsCoprime ((k : 𝓞 K) - y) ((p k : ℕ) : 𝓞 K) := by
          intro hcop
          obtain ⟨r, s, hrs⟩ := hcop
          obtain ⟨t, ht⟩ := hmod k hk
          refine hnc_k ⟨r, s - r * t, ?_⟩
          linear_combination hrs + r * ht
        have hdvd_norm : (p k : ℤ) ∣ Algebra.norm ℤ ((k : 𝓞 K) - y) :=
          prime_dvd_norm_int_of_not_isCoprime (hp k) hnc_diff
        have hdvd_abs : p k ∣ (Algebra.norm ℤ ((k : 𝓞 K) - y)).natAbs :=
          Int.natCast_dvd.mp hdvd_norm
        have hpair_mem : ((k : 𝓞 K), y) ∈ F ×ˢ F := by
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · exact (Set.Finite.mem_toFinset _).mpr (hmem_nat k hk)
          · exact (Set.Finite.mem_toFinset _).mpr hyS
        have hle_B : (Algebra.norm ℤ ((k : 𝓞 K) - y)).natAbs ≤ B :=
          Finset.le_sup (f := fun pair : 𝓞 K × 𝓞 K ↦ (Algebra.norm ℤ (pair.1 - pair.2)).natAbs)
            hpair_mem
        have hlt_p : (Algebra.norm ℤ ((k : 𝓞 K) - y)).natAbs < p k := lt_of_le_of_lt hle_B (hp_lt k)
        have hzero_abs : (Algebra.norm ℤ ((k : 𝓞 K) - y)).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd_abs hlt_p
        have hzero_norm : Algebra.norm ℤ ((k : 𝓞 K) - y) = 0 :=
          Int.natAbs_eq_zero.mp hzero_abs
        have hzero_diff : (k : 𝓞 K) - y = 0 :=
          (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp hzero_norm
        exact ⟨k, hk, (sub_eq_zero.mp hzero_diff).symm⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨hmem_nat k hk, fun hcop ↦ ?_⟩
        obtain ⟨r, s, hrs⟩ := hcop
        have hdvd1 : ((p k : ℕ) : 𝓞 K) ∣ (a - (k : 𝓞 K)) := hmod k hk
        have hdvd2 : ((p k : ℕ) : 𝓞 K) ∣ q :=
          Finset.dvd_prod_of_mem (fun i ↦ ((p i : ℕ) : 𝓞 K))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        have hdvd_one : ((p k : ℕ) : 𝓞 K) ∣ 1 := by
          rw [← hrs]
          exact dvd_add (dvd_mul_of_dvd_right hdvd1 r) (dvd_mul_of_dvd_right hdvd2 s)
        exact not_isUnit_natPrime_cast (K := K) (hp k) (isUnit_of_dvd_one hdvd_one)
    refine ⟨m, a, q, (hslice_iff (n : 𝓞 K)).mpr ⟨n, le_rfl, rfl⟩, fun y hy hnz ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := (hslice_iff y).mp hy
    cases k with
    | zero => exact False.elim (hnz (by simp))
    | succ k' =>
      refine (hslice_iff _).mpr ⟨k', Nat.le_of_succ_le hk, ?_⟩
      push_cast
      ring

end AlgebraicNumberTheoryHelpers

section FirstOrderRingFormula

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Lifts a `Language.ring` term past one newly introduced bound variable. -/
private def liftRingTerm {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

private lemma realize_liftRingTerm {R α : Type*} [Ring R] [FirstOrder.Ring.CompatibleRing R]
    {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) (v : α → R) (xs : Fin n → R) (a : R) :
    (liftRingTerm t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [liftRingTerm, Term.realize_relabel]
  congr 1
  ext i
  cases i with
  | inl x => rfl
  | inr j => simp

/-- Divisibility formula `∃ c, v = u * c` in `Language.ring`. -/
private def dvdFormula {α : Type*} {n : ℕ} (u v : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  BoundedFormula.ex
    (Term.bdEqual (liftRingTerm v) (liftRingTerm u * Term.var (Sum.inr (Fin.last n))))

private lemma realize_dvdFormula {R α : Type*} [Ring R] [FirstOrder.Ring.CompatibleRing R]
    {n : ℕ} (u v : Language.ring.Term (α ⊕ Fin n)) (val : α → R) (xs : Fin n → R) :
    (dvdFormula u v).Realize val xs ↔
      u.realize (Sum.elim val xs) ∣ v.realize (Sum.elim val xs) := by
  simp only [dvdFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    realize_liftRingTerm, Dvd.dvd]

/-- Non-coprimality formula `¬ ∃ r s, r * u + s * q = 1` in `Language.ring`. -/
private def notCoprimeFormula {α : Type*} {n : ℕ} (u q : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  (BoundedFormula.ex (BoundedFormula.ex
    (Term.bdEqual
      (Term.var (Sum.inr (Fin.castSucc (Fin.last n))) * liftRingTerm (liftRingTerm u) +
        Term.var (Sum.inr (Fin.last (n + 1))) * liftRingTerm (liftRingTerm q))
      1))).not

private lemma realize_notCoprimeFormula {R α : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R]
    {n : ℕ} (u q : Language.ring.Term (α ⊕ Fin n)) (val : α → R) (xs : Fin n → R) :
    (notCoprimeFormula u q).Realize val xs ↔
      ¬ IsCoprime (u.realize (Sum.elim val xs)) (q.realize (Sum.elim val xs)) := by
  simp only [notCoprimeFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_one, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
    realize_liftRingTerm, IsCoprime]

/-- Divisor-shift membership formula `m ≠ 0 ∧ ∀ j : Fin (d + 1), (y + (j + 1)) ∣ m`. -/
private noncomputable def divisorShiftFormula {α : Type*} {n : ℕ} (d : ℕ)
    (m y : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  (Term.bdEqual m 0).not ⊓
    BoundedFormula.iInf fun j : Fin (d + 1) ↦
      dvdFormula (y + FirstOrder.Ring.intRingTerm ((j.1 + 1 : ℕ) : ℤ)) m

private lemma realize_divisorShiftFormula {R α : Type*} [Ring R]
    [FirstOrder.Ring.CompatibleRing R]
    {n : ℕ} (d : ℕ) (m y : Language.ring.Term (α ⊕ Fin n)) (val : α → R) (xs : Fin n → R) :
    (divisorShiftFormula d m y).Realize val xs ↔
      m.realize (Sum.elim val xs) ≠ 0 ∧
        ∀ j : Fin (d + 1),
          (y.realize (Sum.elim val xs) + ((j.1 + 1 : ℕ) : R)) ∣ m.realize (Sum.elim val xs) := by
  simp only [divisorShiftFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero, BoundedFormula.realize_iInf,
    realize_dvdFormula, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_intRingTerm,
    Int.cast_natCast]

/-- Coprime-slice formula `A(m, a, q; y)` in `Language.ring`. -/
private noncomputable def coprimeSliceFormula {α : Type*} {n : ℕ} (d : ℕ)
    (m a q y : Language.ring.Term (α ⊕ Fin n)) :
    Language.ring.BoundedFormula α n :=
  divisorShiftFormula d m y ⊓ notCoprimeFormula (a + -y) q

private lemma realize_coprimeSliceFormula {R α : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R]
    {n : ℕ} (d : ℕ) (m a q y : Language.ring.Term (α ⊕ Fin n)) (val : α → R) (xs : Fin n → R) :
    (coprimeSliceFormula d m a q y).Realize val xs ↔
      (m.realize (Sum.elim val xs) ≠ 0 ∧
        ∀ j : Fin (d + 1),
          (y.realize (Sum.elim val xs) + ((j.1 + 1 : ℕ) : R)) ∣ m.realize (Sum.elim val xs)) ∧
      ¬ IsCoprime (a.realize (Sum.elim val xs) - y.realize (Sum.elim val xs))
        (q.realize (Sum.elim val xs)) := by
  simp only [coprimeSliceFormula, BoundedFormula.realize_inf, realize_divisorShiftFormula,
    realize_notCoprimeFormula, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg,
    ← sub_eq_add_neg]

/-- Parameter-free `Language.ring` formula expressing that a term `t` satisfies `natDefPred`. -/
private noncomputable def natTermFormula {α : Type*} (d : ℕ) (t : Language.ring.Term α) :
    Language.ring.Formula α :=
  BoundedFormula.exs (n := 3)
    (coprimeSliceFormula d
        (Term.var (Sum.inr (0 : Fin 3)))
        (Term.var (Sum.inr (1 : Fin 3)))
        (Term.var (Sum.inr (2 : Fin 3)))
        (t.relabel Sum.inl) ⊓
      BoundedFormula.all
        ((coprimeSliceFormula d
            (Term.var (Sum.inr (Fin.castSucc (0 : Fin 3))))
            (Term.var (Sum.inr (Fin.castSucc (1 : Fin 3))))
            (Term.var (Sum.inr (Fin.castSucc (2 : Fin 3))))
            (Term.var (Sum.inr (Fin.last 3))) ⊓
          (Term.bdEqual (Term.var (Sum.inr (Fin.last 3))) 0).not).imp
          (coprimeSliceFormula d
            (Term.var (Sum.inr (Fin.castSucc (0 : Fin 3))))
            (Term.var (Sum.inr (Fin.castSucc (1 : Fin 3))))
            (Term.var (Sum.inr (Fin.castSucc (2 : Fin 3))))
            (Term.var (Sum.inr (Fin.last 3)) + -1))))

private lemma realize_natTermFormula {K : Type*} [Field K] [NumberField K] {α : Type*}
    (t : Language.ring.Term α) (v : α → NumberField.RingOfIntegers K) :
    (natTermFormula (Module.finrank ℚ K) t).Realize v ↔
      natDefPred (t.realize v) := by
  rw [natTermFormula, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_coprimeSliceFormula,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, FirstOrder.Ring.realize_zero,
    FirstOrder.Ring.realize_one, Term.realize_var, Term.realize_relabel, Sum.elim_inr,
    Sum.elim_comp_inl, Fin.snoc_castSucc, Fin.snoc_last, ← sub_eq_add_neg]
  constructor
  · rintro ⟨xs, h0, hstep⟩
    exact ⟨xs 0, xs 1, xs 2, h0, fun y hy hnz ↦ hstep y ⟨hy, hnz⟩⟩
  · rintro ⟨m, a, q, h0, hstep⟩
    exact ⟨![m, a, q], h0, fun y ⟨hy, hnz⟩ ↦ hstep y hy hnz⟩

/-- Parameter-free `Language.ring` formula defining `ℤ ⊆ 𝓞 K` for number fields of degree `d`. -/
private noncomputable def intInRingOfIntegersFormula (d : ℕ) : Language.ring.Formula (Fin 1) :=
  natTermFormula d (Term.var 0) ⊔ natTermFormula d (-Term.var 0)

private lemma realize_intInRingOfIntegersFormula {K : Type*} [Field K] [NumberField K]
    (v : Fin 1 → NumberField.RingOfIntegers K) :
    (intInRingOfIntegersFormula (Module.finrank ℚ K)).Realize v ↔
      ∃ z : ℤ, (z : NumberField.RingOfIntegers K) = v 0 := by
  rw [intInRingOfIntegersFormula, Formula.realize_sup, realize_natTermFormula,
    realize_natTermFormula, natDefPred_iff, natDefPred_iff]
  simp only [Term.realize_var, FirstOrder.Ring.realize_neg]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨(n : ℤ), by simpa using hn⟩
    · refine ⟨-(n : ℤ), ?_⟩
      rw [Int.cast_neg, Int.cast_natCast, hn, neg_neg]
  · rintro ⟨z, hz⟩
    cases z with
    | ofNat n =>
      left
      exact ⟨n, by simpa using hz⟩
    | negSucc n =>
      right
      refine ⟨n + 1, ?_⟩
      rw [← hz, Int.cast_negSucc, neg_neg]

/-- Atomic function-graph formulas for a definable subring in 1 dimension. -/
private def subringFunFormula (R : Type*) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(∅ : Set R)]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
  | _, .add =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inl (0, 0)) + Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0)))
  | _, .mul =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0)))
  | _, .neg =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (-Term.var (Sum.inl (0, 0))) (Term.var (Sum.inr 0)))
  | _, .zero =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal 0 (Term.var (Sum.inr 0)))
  | _, .one =>
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal 1 (Term.var (Sum.inr 0)))

/-- Constructs an injective $\emptyset$-interpretation of `ℤ` in `NumberField.RingOfIntegers K`. -/
private theorem injectiveEmptyInterpretable_int_ringOfIntegers_direct
    (K : Type) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) := by
  let R := NumberField.RingOfIntegers K
  let domF : Language.ring[[(∅ : Set R)]].Formula (Fin 1) :=
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (intInRingOfIntegersFormula (Module.finrank ℚ K))
  let eqF : Language.ring[[(∅ : Set R)]].Formula (Fin 1 ⊕ Fin 1) :=
    (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
  have hdom : ∀ v : Fin 1 → R, domF.Realize v ↔ ∃ z : ℤ, (z : R) = v 0 := fun v ↦ by
    rw [LHom.realize_onFormula]
    exact realize_intInRingOfIntegersFormula v
  let coord : {v : Fin 1 → R // domF.Realize v} → ℤ :=
    fun v ↦ Classical.choose ((hdom v.1).mp v.2)
  have hcoord : ∀ v : {v : Fin 1 → R // domF.Realize v}, (coord v : R) = v.1 0 :=
    fun v ↦ Classical.choose_spec ((hdom v.1).mp v.2)
  have hsurj : Function.Surjective coord := fun z ↦ by
    have hv : domF.Realize ![(z : R)] := (hdom ![(z : R)]).mpr ⟨z, rfl⟩
    refine ⟨⟨![(z : R)], hv⟩, ?_⟩
    exact Int.cast_injective (hcoord ⟨![(z : R)], hv⟩)
  have hequiv : ∀ x y : {v : Fin 1 → R // domF.Realize v},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    rw [LHom.realize_onFormula, Formula.realize_equal]
    simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr, ← hcoord x, ← hcoord y,
      Int.cast_inj]
  have hfun : ∀ {l : ℕ} (f : Language.ring.Functions l)
      (x : Fin l → {v : Fin 1 → R // domF.Realize v})
      (y : {v : Fin 1 → R // domF.Realize v}),
      (subringFunFormula R f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | add =>
      rw [subringFunFormula, LHom.realize_onFormula, Formula.realize_equal,
        FirstOrder.Ring.CompatibleRing.funMap_add]
      simp only [FirstOrder.Ring.realize_add, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        ← hcoord (x 0), ← hcoord (x 1), ← hcoord y, ← Int.cast_add, Int.cast_inj]
    | mul =>
      rw [subringFunFormula, LHom.realize_onFormula, Formula.realize_equal,
        FirstOrder.Ring.CompatibleRing.funMap_mul]
      simp only [FirstOrder.Ring.realize_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        ← hcoord (x 0), ← hcoord (x 1), ← hcoord y, ← Int.cast_mul, Int.cast_inj]
    | neg =>
      rw [subringFunFormula, LHom.realize_onFormula, Formula.realize_equal,
        FirstOrder.Ring.CompatibleRing.funMap_neg]
      simp only [FirstOrder.Ring.realize_neg, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        ← hcoord (x 0), ← hcoord y, ← Int.cast_neg, Int.cast_inj]
    | zero =>
      rw [subringFunFormula, LHom.realize_onFormula, Formula.realize_equal,
        FirstOrder.Ring.CompatibleRing.funMap_zero]
      simp only [FirstOrder.Ring.realize_zero, Term.realize_var, Sum.elim_inr, ← hcoord y]
      rw [eq_comm, Int.cast_eq_zero, eq_comm]
    | one =>
      rw [subringFunFormula, LHom.realize_onFormula, Formula.realize_equal,
        FirstOrder.Ring.CompatibleRing.funMap_one]
      simp only [FirstOrder.Ring.realize_one, Term.realize_var, Sum.elim_inr, ← hcoord y]
      rw [eq_comm, Int.cast_eq_one, eq_comm]
  have hinj : Function.Injective coord := by
    intro x y hxy
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0, ← hcoord x, ← hcoord y, hxy]
  exact ⟨Interpretation.ofAtomic 1 domF eqF coord hsurj hequiv (subringFunFormula R) hfun
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r), hinj⟩

/-- **Proof of Julia Robinson's Ring-of-Integers Interpretability Theorem**: for every algebraic
number field `K : Type`, the ring $\mathbb{Z}$ is injectively $\emptyset$-interpretable in
`NumberField.RingOfIntegers K` in `FirstOrder.Language.ring`. -/
public theorem juliaRobinson_ringOfIntegers_int_proof :
    ∀ (K : Type) [Field K] [NumberField K],
      InjectiveEmptyInterpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) :=
  fun K _ _ ↦ injectiveEmptyInterpretable_int_ringOfIntegers_direct K

end FirstOrderRingFormula
