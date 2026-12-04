/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Enumerative.QuantumKTheory.GenusZeroCorrelator

/-!
# Exact Ordinary Genus-Zero K-Theoretic J-Function and Two-Way Range Theorem

This module formalizes the ordinary genus-zero K-theoretic $J$-function of a point and the
Coates--Givental / Y.-P. Lee exact closed-form factorization and two-way range characterization
over nilpotent ideals in commutative $\mathbb{Q}$-algebras. All declarations are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.nilpExpPole`: truncated polar exponential
  $\exp_N(\tau / (1 - q)) = \exp_N(-\tau / u) \in A(\!(u)\!)$ over a commutative
  $\mathbb{Q}$-algebra $A$.
* `PaperLib.AlgebraicGeometry.expPoleSeries`: formal generating series
  $\exp(-w / u) \in A(\!(u)\!)[\![w]\!]$.
* `PaperLib.AlgebraicGeometry.polarTerm`: the $n$-th polar correlator term
  $\langle t(L_1 - 1), \dots, t(L_n - 1), (1 - q L_{n+1})^{-1} \rangle_{0, n + 1} \in A(\!(u)\!)$.
* `PaperLib.AlgebraicGeometry.ordinaryJ`: the ordinary genus-zero K-theoretic $J$-function of a
  point, $\mathcal{J}_{\mathrm{pt}}^{\mathrm{ord}}(t) \in A(\!(u)\!)$.
* `PaperLib.AlgebraicGeometry.ordinaryJFactor`: the power-series factor
  $p_t(u) = 1 - \sum_{m \ge 0} (h^{(m+1)})|_N(\tau)\,u^m \in A[\![u]\!]$ in the closed form of
  $\mathcal{J}_{\mathrm{pt}}^{\mathrm{ord}}(t)$.

## Main results

* `PaperLib.AlgebraicGeometry.nilpExpPole_add`, `PaperLib.AlgebraicGeometry.nilpExpPole_neg_mul`,
  `PaperLib.AlgebraicGeometry.nilpExpPole_eq_of_le`, `PaperLib.AlgebraicGeometry.map_nilpExpPole`:
  additive exponential law, inverse law, cutoff stability, and functoriality for `nilpExpPole`.
* `PaperLib.AlgebraicGeometry.smul_polarTerm_eq`, `PaperLib.AlgebraicGeometry.map_ordinaryJ`,
  `PaperLib.AlgebraicGeometry.ordinaryJ_eq_of_le`: Borel-transformed exponential cancellation
  identity, $\mathbb{Q}$-algebra functoriality, and nilpotency-bound stability.
* `PaperLib.AlgebraicGeometry.ordinaryJ_eq_exp_mul`, `PaperLib.AlgebraicGeometry.ordinaryJ_C`:
  exact closed-form factorization $\mathcal{J}_{\mathrm{pt}}^{\mathrm{ord}}(t) =
  (-u)\,\exp_N(\tau/(-u))\,p_t(u)$ and its constant-input specialization.
* `PaperLib.AlgebraicGeometry.mem_range_ordinaryJ_iff`,
  `PaperLib.AlgebraicGeometry.eq_of_neg_X_mul_nilpExpPole_mul_eq`: exact two-way range
  characterization on $J[\![u]\!]$ and uniqueness of the $(\tau, p)$ factorization.
* `PaperLib.AlgebraicGeometry.zero_notMem_range_ordinaryJ`,
  `PaperLib.AlgebraicGeometry.exists_mem_cone_notMem_range_ordinaryJ`: zero exclusion and strict
  containment inside the swept cone over any nontrivial commutative $\mathbb{Q}$-algebra.

## References

* A. Givental, *On the WDVV equation in quantum K-theory*, Michigan Math. J. 48 (2000), 295–304.
  DOI: 10.1307/mmj/1030132720.
* Y.-P. Lee, *Quantum K-theory, I: Foundations*, Duke Math. J. 121 (2004), 389–424.
  DOI: 10.1215/s0012-7094-04-12131-1.
* T. Coates and A. Givental, *Quantum Riemann–Roch, Lefschetz and Serre*, Ann. of Math. (2) 165
  (2007), 15–53. DOI: 10.4007/annals.2007.165.15.
* D. A. Cox and S. Katz, *Mirror Symmetry and Algebraic Geometry*, Mathematical Surveys and
  Monographs 68, AMS, 1999. DOI: 10.1090/surv/068.
* M. A. Guest, *Harmonic Maps, Loop Groups, and Integrable Systems*, London Mathematical Society
  Student Texts 38, Cambridge University Press, 1997. DOI: 10.1017/cbo9781139174848.

## Tags

quantum K-theory, J-function, Coates-Givental, Givental cone, formal Laurent series
-/

public section

open Finset

namespace PaperLib.AlgebraicGeometry

/-! ### Local Laurent and ideal helpers -/

section LocalHelpers

private lemma sum_antidiagonal_eq_range {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : ℕ × ℕ → M) :
    ∑ p ∈ HasAntidiagonal.antidiagonal m, f p = ∑ i ∈ range (m + 1), f (i, m - i) :=
  Nat.sum_antidiagonal_eq_sum_range_succ_mk f m

private def laurentMapRingHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext z; simp [HahnSeries.map_coeff]
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private lemma smul_mul_smul_laurent {A : Type*} [CommRing A] (a b : A)
    (x y : LaurentSeries A) : (a • x) * (b • y) = (a * b) • (x * y) := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul,
    map_mul]; ring

private lemma prod_mem_ideal_pow {A ι : Type*} [CommRing A] {J : Ideal A}
    {s : Finset ι} {f : ι → A} (hf : ∀ i ∈ s, f i ∈ J) :
    ∏ i ∈ s, f i ∈ J ^ s.card := by
  induction s using cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [prod_cons, card_cons, pow_succ']
    exact Ideal.mul_mem_mul (hf a (mem_cons_self a s)) (ih fun i hi ↦ hf i (mem_cons_of_mem hi))

end LocalHelpers

/-! ### Nilpotent polar exponential -/

section NilpExpPole

private lemma invNegX_pow {A : Type*} [CommRing A] (k : ℕ) :
    (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ k =
      HahnSeries.single (-(k : ℤ)) ((-1 : A) ^ k) := by
  rw [HahnSeries.single_pow]; congr 1; simp

private lemma negX_mul_invNegX {A : Type*} [CommRing A] :
    -((PowerSeries.X : PowerSeries A) : LaurentSeries A) * HahnSeries.single (-1 : ℤ) (-1 : A) =
      1 := by
  rw [HahnSeries.ofPowerSeries_X, neg_mul, HahnSeries.single_mul_single, one_mul,
    show (1 : ℤ) + -1 = 0 by ring, HahnSeries.single_neg, neg_neg]; rfl

private lemma one_add_X_mul_invNegX {A : Type*} [CommRing A] :
    1 + (1 + ((PowerSeries.X : PowerSeries A) : LaurentSeries A)) *
        HahnSeries.single (-1 : ℤ) (-1 : A) = HahnSeries.single (-1 : ℤ) (-1 : A) := by
  rw [add_mul, one_mul]
  have hX : ((PowerSeries.X : PowerSeries A) : LaurentSeries A) *
      HahnSeries.single (-1 : ℤ) (-1 : A) = -1 := by
    linear_combination -(negX_mul_invNegX (A := A))
  rw [hX]; ring

private lemma smul_invNegX_pow_eq_single {A : Type*} [CommRing A] (a : A) (k : ℕ) :
    a • (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ k =
      HahnSeries.single (-(k : ℤ)) (a * (-1 : A) ^ k) := by
  ext z; rw [invNegX_pow, HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Truncated polar exponential `exp(τ / (1 - q)) = exp(-τ / u)` in `LaurentSeries A`, where
`u = X = q - 1` and `(-X)⁻¹ = HahnSeries.single (-1) (-1)`. -/
@[expose]
noncomputable def nilpExpPole (N : ℕ) (τ : A) : LaurentSeries A :=
  ∑ k ∈ range N,
    (algebraMap ℚ A (1 / (k.factorial : ℚ)) * τ ^ k) •
      (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ k

/-- Definitional unfolding of `nilpExpPole`. -/
lemma nilpExpPole_def (N : ℕ) (τ : A) :
    nilpExpPole N τ =
      ∑ k ∈ range N, (algebraMap ℚ A (1 / (k.factorial : ℚ)) * τ ^ k) •
        (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ k := rfl

/-- Coefficient of `nilpExpPole N τ` at `-(m : ℤ)` for `m < N`. -/
theorem coeff_nilpExpPole_neg {N m : ℕ} (hm : m < N) (τ : A) :
    (nilpExpPole N τ).coeff (-(m : ℤ)) =
      algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m := by
  rw [nilpExpPole_def, HahnSeries.coeff_sum, sum_eq_single m]
  · rw [smul_invNegX_pow_eq_single, HahnSeries.coeff_single_same, mul_assoc, ← mul_pow,
      mul_neg_one]
  · intro k _ hk; rw [smul_invNegX_pow_eq_single, HahnSeries.coeff_single_of_ne]
    intro h; exact hk (by omega)
  · intro h; exact absurd (mem_range.mpr hm) h

/-- For `1 ≤ N`, `nilpExpPole N 0 = 1`. -/
@[simp, grind =]
theorem nilpExpPole_zero {N : ℕ} (hN : 1 ≤ N) : nilpExpPole N (0 : A) = 1 := by
  rw [nilpExpPole_def, sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (mem_range.mpr hN) h

/-- **Additive exponential law**: for `τ₁, τ₂ ∈ J` with `J ^ N = ⊥`,
`nilpExpPole N τ₁ * nilpExpPole N τ₂ = nilpExpPole N (τ₁ + τ₂)`. -/
theorem nilpExpPole_add {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) {τ₁ τ₂ : A}
    (h₁ : τ₁ ∈ J) (h₂ : τ₂ ∈ J) :
    nilpExpPole N τ₁ * nilpExpPole N τ₂ = nilpExpPole N (τ₁ + τ₂) := by
  set s : LaurentSeries A := HahnSeries.single (-1 : ℤ) (-1 : A)
  rw [nilpExpPole_def, nilpExpPole_def, nilpExpPole_def, sum_mul_sum,
    sum_range_mul_sum_range_trunc N _ fun a _ b _ hge ↦ by
      have hprod : τ₁ ^ a * τ₂ ^ b = 0 := by
        have hm : τ₁ ^ a * τ₂ ^ b ∈ J ^ (a + b) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h₁ a) (Ideal.pow_mem_pow h₂ b)
        have hbot := Ideal.pow_le_pow_right hge hm; rwa [hN, Ideal.mem_bot] at hbot
      rw [smul_mul_smul_laurent, show algebraMap ℚ A (1 / (a.factorial : ℚ)) * τ₁ ^ a *
        (algebraMap ℚ A (1 / (b.factorial : ℚ)) * τ₂ ^ b) = 0 by
        calc _ = algebraMap ℚ A (1 / (a.factorial : ℚ)) *
              algebraMap ℚ A (1 / (b.factorial : ℚ)) * (τ₁ ^ a * τ₂ ^ b) := by ring
          _ = 0 := by rw [hprod, mul_zero], zero_smul]]
  refine sum_congr rfl fun m _ ↦ ?_
  have h1 : ∀ p ∈ HasAntidiagonal.antidiagonal m,
      ((algebraMap ℚ A (1 / (p.1.factorial : ℚ)) * τ₁ ^ p.1) • s ^ p.1) *
        ((algebraMap ℚ A (1 / (p.2.factorial : ℚ)) * τ₂ ^ p.2) • s ^ p.2) =
      ((algebraMap ℚ A (1 / (p.1.factorial : ℚ)) * τ₁ ^ p.1) *
        (algebraMap ℚ A (1 / (p.2.factorial : ℚ)) * τ₂ ^ p.2)) • s ^ m := fun p hp ↦ by
    rw [smul_mul_smul_laurent, ← pow_add, HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [sum_congr rfl h1, ← sum_smul]; congr 1
  rw [sum_antidiagonal_eq_range, add_pow, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hA := algebraMap_inv_fact_mul_inv_fact (A := A)
    (show i ≤ m by have := mem_range.mp hi; omega)
  calc algebraMap ℚ A (1 / (i.factorial : ℚ)) * τ₁ ^ i *
        (algebraMap ℚ A (1 / ((m - i).factorial : ℚ)) * τ₂ ^ (m - i))
      = (algebraMap ℚ A (1 / (i.factorial : ℚ)) *
          algebraMap ℚ A (1 / ((m - i).factorial : ℚ))) *
          (τ₁ ^ i * τ₂ ^ (m - i)) := by ring
    _ = algebraMap ℚ A (1 / (m.factorial : ℚ)) *
          (τ₁ ^ i * τ₂ ^ (m - i) * (m.choose i : A)) := by
      rw [hA]; ring

/-- Multiplicative inverse law: `nilpExpPole N (-τ) * nilpExpPole N τ = 1`. -/
theorem nilpExpPole_neg_mul {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) {τ : A} (hτ : τ ∈ J) :
    nilpExpPole N (-τ) * nilpExpPole N τ = 1 := by
  by_cases hN0 : N = 0
  · subst hN0; have := subsingleton_of_pow_zero_eq_bot hN; exact Subsingleton.elim _ _
  rw [nilpExpPole_add hN (J.neg_mem hτ) hτ, neg_add_cancel, nilpExpPole_zero (by omega)]

/-- Stability of `nilpExpPole` for `N ≤ M` when `τ ∈ J` and `J ^ N = ⊥`. -/
theorem nilpExpPole_eq_of_le {J : Ideal A} {N M : ℕ} (hN : J ^ N = ⊥) (hNM : N ≤ M) {τ : A}
    (hτ : τ ∈ J) : nilpExpPole M τ = nilpExpPole N τ := by
  rw [nilpExpPole_def, nilpExpPole_def]; symm
  refine sum_subset (range_mono hNM) fun k _ hk ↦ ?_
  have hge : N ≤ k := by simp only [mem_range, not_lt] at hk; exact hk
  rw [show τ ^ k = 0 by
    rw [show k = N + (k - N) by omega, pow_add, ideal_pow_elem_eq_zero hN hτ, zero_mul],
    mul_zero, zero_smul]

/-- Functoriality of `nilpExpPole` under ring homomorphisms of `ℚ`-algebras. -/
@[simp, grind =]
theorem map_nilpExpPole {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (N : ℕ)
    (τ : A) : (nilpExpPole N τ).map f = nilpExpPole N (f τ) := by
  ext z; rw [HahnSeries.map_coeff, nilpExpPole_def, nilpExpPole_def, HahnSeries.coeff_sum,
    HahnSeries.coeff_sum, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_invNegX_pow_eq_single, smul_invNegX_pow_eq_single, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  split_ifs
  · simp [map_mul, map_pow]
  · exact map_zero f

/-- Cancellation of `(-X) * nilpExpPole N τ₁` by `(-X)⁻¹ * nilpExpPole N (-τ₂)`. -/
lemma invNegX_mul_nilpExpPole_cancel {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥)
    {τ₁ τ₂ : A} (h₁ : τ₁ ∈ J) (h₂ : τ₂ ∈ J) (p : LaurentSeries A) :
    HahnSeries.single (-1 : ℤ) (-1 : A) * nilpExpPole N (-τ₂) *
      (-((PowerSeries.X : PowerSeries A) : LaurentSeries A) * nilpExpPole N τ₁ * p) =
      nilpExpPole N (τ₁ - τ₂) * p := by
  calc _ = (-((PowerSeries.X : PowerSeries A) : LaurentSeries A) *
        HahnSeries.single (-1 : ℤ) (-1 : A)) *
        (nilpExpPole N (-τ₂) * nilpExpPole N τ₁) * p := by ring
    _ = nilpExpPole N (τ₁ - τ₂) * p := by
        rw [negX_mul_invNegX, nilpExpPole_add hN (J.neg_mem h₂) h₁, one_mul, neg_add_eq_sub]

end NilpExpPole

/-! ### Exact ordinary J-function and two-way range theorem -/

section OrdinaryJDef

/-- Generating series `exp(-w / u) = ∑_{m ≥ 0} (1 / m!) • (-X)⁻¹^m w^m` in
`PowerSeries (LaurentSeries A)`. -/
@[expose]
noncomputable def expPoleSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries (LaurentSeries A) :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ A (1 / (m.factorial : ℚ)) • (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ m

/-- Definitional unfolding of `expPoleSeries`. -/
lemma expPoleSeries_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    expPoleSeries A = PowerSeries.mk fun m ↦
      algebraMap ℚ A (1 / (m.factorial : ℚ)) •
        (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ m := rfl

/-- The `n`-th polar correlator term
`⟨t(L), ..., t(L), 1 / (1 - (1 + u) L)⟩_{0, n + 1}` in `LaurentSeries A`. -/
@[expose]
noncomputable def polarTerm {A : Type*} [CommRing A] (n : ℕ) (t : PowerSeries A) :
    LaurentSeries A :=
  ∑ r ∈ range (n - 1),
    HahnSeries.C
      (∑ k : Fin n → Fin (n - 1),
        (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) *
          ∏ i : Fin n, PowerSeries.coeff (k i).val t) *
      ((1 + ((PowerSeries.X : PowerSeries A) : LaurentSeries A)) ^ r *
        (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ (r + 1))

/-- Definitional unfolding of `polarTerm`. -/
lemma polarTerm_def {A : Type*} [CommRing A] (n : ℕ) (t : PowerSeries A) :
    polarTerm n t =
      ∑ r ∈ range (n - 1),
        HahnSeries.C
          (∑ k : Fin n → Fin (n - 1),
            (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) *
              ∏ i : Fin n, PowerSeries.coeff (k i).val t) *
          ((1 + ((PowerSeries.X : PowerSeries A) : LaurentSeries A)) ^ r *
            (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ (r + 1)) := rfl

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The **ordinary genus-zero K-theoretic J-function** of a point,
`J^{ord}_{pt}(t) = -u + t(u) + ∑_{2 ≤ n < N} (1 / n!) • polarTerm n t`. -/
@[expose]
noncomputable def ordinaryJ (N : ℕ) (t : PowerSeries A) : LaurentSeries A :=
  -((PowerSeries.X : PowerSeries A) : LaurentSeries A) + (t : LaurentSeries A) +
    ∑ n ∈ Ico 2 N, algebraMap ℚ A (1 / (n.factorial : ℚ)) • polarTerm n t

/-- Definitional unfolding of `ordinaryJ`. -/
lemma ordinaryJ_def (N : ℕ) (t : PowerSeries A) :
    ordinaryJ N t =
      -((PowerSeries.X : PowerSeries A) : LaurentSeries A) + (t : LaurentSeries A) +
        ∑ n ∈ Ico 2 N, algebraMap ℚ A (1 / (n.factorial : ℚ)) • polarTerm n t := rfl

/-- The power-series factor `1 - ∑_{m ≥ 0} evalNilp N (D^{m+1} (borelSeries t)) τ * u^m`
appearing in the closed form `ordinaryJ N t = (-X) * nilpExpPole N τ * ordinaryJFactor N t`. -/
@[expose]
noncomputable def ordinaryJFactor (N : ℕ) (t : PowerSeries A) : PowerSeries A :=
  1 - PowerSeries.mk fun m ↦
    evalNilp N (PowerSeries.derivative^[m + 1] (borelSeries t))
      (lagrangeFixedPoint N (borelSeries t))

/-- Definitional unfolding of `ordinaryJFactor`. -/
lemma ordinaryJFactor_def (N : ℕ) (t : PowerSeries A) :
    ordinaryJFactor N t =
      1 - PowerSeries.mk fun m ↦
        evalNilp N (PowerSeries.derivative^[m + 1] (borelSeries t))
          (lagrangeFixedPoint N (borelSeries t)) := rfl

/-- Coefficient formula for `ordinaryJFactor N t - 1`. -/
@[simp, grind =]
theorem coeff_ordinaryJFactor_sub_one (N : ℕ) (t : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff m (ordinaryJFactor N t - 1) =
      -evalNilp N (PowerSeries.derivative^[m + 1] (borelSeries t))
        (lagrangeFixedPoint N (borelSeries t)) := by
  rw [ordinaryJFactor_def, sub_sub_cancel_left, map_neg, PowerSeries.coeff_mk]

/-- When all coefficients of `t` lie in `J`, all coefficients of `ordinaryJFactor N t - 1`
lie in `J`. -/
theorem coeff_ordinaryJFactor_sub_one_mem {J : Ideal A} (N : ℕ) {t : PowerSeries A}
    (ht : ∀ k, PowerSeries.coeff k t ∈ J) (m : ℕ) :
    PowerSeries.coeff m (ordinaryJFactor N t - 1) ∈ J := by
  rw [coeff_ordinaryJFactor_sub_one]
  refine J.neg_mem (evalNilp_mem_of_coeff_mem (fun k ↦ ?_) _)
  rw [PowerSeries.coeff_iterate_derivative]; exact J.mul_mem_left _ (coeff_borelSeries_mem ht _)

omit [Algebra ℚ A] in
/-- Functoriality of `polarTerm` under ring homomorphisms. -/
theorem map_polarTerm {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ) (t : PowerSeries A) :
    (polarTerm n t).map f = polarTerm n (PowerSeries.map f t) := by
  let F := laurentMapRingHom f
  change F (polarTerm n t) = polarTerm n (PowerSeries.map f t)
  have hX : F ((PowerSeries.X : PowerSeries A) : LaurentSeries A) =
      ((PowerSeries.X : PowerSeries B) : LaurentSeries B) := by
    ext z; change (((PowerSeries.X : PowerSeries A) : LaurentSeries A).map f).coeff z = _
    rw [HahnSeries.map_coeff, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_X,
      HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
  have hinv : F (HahnSeries.single (-1 : ℤ) (-1 : A)) =
      HahnSeries.single (-1 : ℤ) (-1 : B) := by
    ext z; change ((HahnSeries.single (-1 : ℤ) (-1 : A)).map f).coeff z = _
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [polarTerm_def, polarTerm_def, map_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_add, map_one, hX, hinv]
  change HahnSeries.map (HahnSeries.C _) f * _ = _
  rw [HahnSeries.map_C]; congr 2; rw [map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast, map_prod]
  congr 1

/-- **Functoriality of `ordinaryJ`** under ring homomorphisms of `ℚ`-algebras. -/
theorem map_ordinaryJ {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B) (N : ℕ)
    (t : PowerSeries A) : (ordinaryJ N t).map f = ordinaryJ N (PowerSeries.map f t) := by
  let F := laurentMapRingHom f
  change F (ordinaryJ N t) = ordinaryJ N (PowerSeries.map f t)
  have ht_map : ∀ p : PowerSeries A,
      F (p : LaurentSeries A) = (PowerSeries.map f p : LaurentSeries B) := by
    intro p; ext z; change ((p : LaurentSeries A).map f).coeff z = _
    rw [HahnSeries.map_coeff]
    rcases lt_or_ge z 0 with hz | hz
    · rw [coeff_coe_powerSeries_neg _ hz, coeff_coe_powerSeries_neg _ hz, map_zero]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) := ⟨z.toNat, by omega⟩
      rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_map]
  rw [ordinaryJ_def, ordinaryJ_def, map_add, map_add, map_neg, ht_map, ht_map,
    PowerSeries.map_X, map_sum]
  congr 1; refine sum_congr rfl fun n _ ↦ ?_
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  change HahnSeries.map (HahnSeries.C _) f * (polarTerm n t).map f = _
  rw [HahnSeries.map_C, RingHom.map_rat_algebraMap, map_polarTerm]

/-- **Stability across nilpotency bounds**: if `J ^ N = ⊥`, `N ≤ M`, and all coefficients of `t`
lie in `J`, then `ordinaryJ M t = ordinaryJ N t`. -/
theorem ordinaryJ_eq_of_le {J : Ideal A} {N M : ℕ} (hN : J ^ N = ⊥) (hNM : N ≤ M)
    {t : PowerSeries A} (ht : ∀ k, PowerSeries.coeff k t ∈ J) :
    ordinaryJ M t = ordinaryJ N t := by
  rw [ordinaryJ_def, ordinaryJ_def]; congr 1; symm
  refine sum_subset (Ico_subset_Ico_right hNM) fun n hn hnot ↦ ?_
  have hge : N ≤ n := by simp only [mem_Ico] at hn hnot; omega
  have hpt : polarTerm n t = 0 := by
    rw [polarTerm_def]; refine sum_eq_zero fun r _ ↦ ?_
    have hsum0 : ∑ k : Fin n → Fin (n - 1),
        (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) *
          ∏ i : Fin n, PowerSeries.coeff (k i).val t = 0 :=
      sum_eq_zero fun k _ ↦ by
        have hmem : ∏ i : Fin n, PowerSeries.coeff (k i).val t ∈ J ^ n := by
          have := prod_mem_ideal_pow (s := univ) (f := fun i : Fin n ↦
            PowerSeries.coeff (k i).val t) fun i _ ↦ ht _
          simpa [card_univ, Fintype.card_fin] using this
        have hbot := Ideal.pow_le_pow_right hge hmem
        rw [hN, Ideal.mem_bot] at hbot; rw [hbot, mul_zero]
    rw [hsum0, map_zero, zero_mul]
  rw [hpt, smul_zero]

private lemma sum_choose_pole {R : Type*} [CommRing R] (m : ℕ) :
    ∑ r ∈ range (m + 1), (m.choose r : R) •
      ((1 + ((PowerSeries.X : PowerSeries R) : LaurentSeries R)) ^ r *
        (HahnSeries.single (-1 : ℤ) (-1 : R)) ^ (r + 1)) =
      (HahnSeries.single (-1 : ℤ) (-1 : R)) ^ (m + 1) := by
  set z : LaurentSeries R := HahnSeries.single (-1 : ℤ) (-1 : R)
  set q : LaurentSeries R := 1 + ((PowerSeries.X : PowerSeries R) : LaurentSeries R)
  have hbin := add_pow (q * z) (1 : LaurentSeries R) m
  rw [add_comm (q * z) 1, one_add_X_mul_invNegX] at hbin
  have hmul : ∑ r ∈ range (m + 1), (m.choose r : R) • (q ^ r * z ^ (r + 1)) =
      (∑ r ∈ range (m + 1),
        (q * z) ^ r * 1 ^ (m - r) * (m.choose r : LaurentSeries R)) * z := by
    rw [sum_mul]; refine sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, pow_succ, ← HahnSeries.C_mul_eq_smul, map_natCast]; ring
  rw [hmul, ← hbin, pow_succ]

private lemma coeff_pow_eq_sum_fin {R : Type*} [CommRing R] (h : PowerSeries R) :
    ∀ (n K M : ℕ), K < M → PowerSeries.coeff K (h ^ n) =
      ∑ k ∈ univ.filter (fun k : Fin n → Fin M ↦ ∑ i, (k i).val = K),
        ∏ i : Fin n, PowerSeries.coeff (k i).val h := by
  intro n; induction n with
  | zero =>
    intro K M _; rw [pow_zero]; by_cases hK : K = 0
    · subst hK; simp
    · simp [PowerSeries.coeff_one, hK, eq_comm]
  | succ n ih =>
    intro K M hKM; rw [pow_succ', PowerSeries.coeff_mul, sum_antidiagonal_eq_range]
    have hsplit :
        ∑ i ∈ range (K + 1), PowerSeries.coeff i h * PowerSeries.coeff (K - i) (h ^ n) =
        ∑ a ∈ univ.filter (fun a : Fin M ↦ a.val ≤ K),
          ∑ k' ∈ univ.filter (fun k' : Fin n → Fin M ↦ ∑ j, (k' j).val = K - a.val),
            PowerSeries.coeff a.val h * ∏ j : Fin n, PowerSeries.coeff (k' j).val h := by
      refine sum_nbij' (fun i ↦ if hi : i < M then ⟨i, hi⟩ else ⟨0, by omega⟩)
        (fun a ↦ a.val) ?_ ?_ ?_ ?_ ?_
      · intro i hi; have : i ≤ K := by have := mem_range.mp hi; omega
        simp only [mem_filter, mem_univ, true_and, dite_eq_left (by omega : i < M)]; exact this
      · intro a ha; exact mem_range.mpr (by have := (mem_filter.mp ha).2; omega)
      · intro i hi; have : i < M := by have := mem_range.mp hi; omega
        simp [dite_eq_left this]
      · intro a _; simp [a.isLt]
      · intro i hi; have : i ≤ K := by have := mem_range.mp hi; omega
        simp only [dite_eq_left (by omega : i < M)]
        rw [ih (K - i) M (by omega), mul_sum]
    rw [hsplit, sum_sigma']
    refine sum_nbij' (fun s ↦ Fin.cons s.1 s.2) (fun k ↦ ⟨k 0, Fin.tail k⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, k'⟩ hs
      have h1 : a.val ≤ K := (mem_filter.mp (mem_sigma.mp hs).1).2
      have h2 : ∑ j : Fin n, (k' j).val = K - a.val := (mem_filter.mp (mem_sigma.mp hs).2).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · intro k hk; have hsum : ∑ i : Fin (n + 1), (k i).val = K := (mem_filter.mp hk).2
      rw [Fin.sum_univ_succ] at hsum
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
        mem_filter.mpr ⟨mem_univ _, by
          change ∑ j : Fin n, (k j.succ).val = K - (k 0).val; omega⟩⟩
    · rintro ⟨a, k'⟩ _; ext <;> simp
    · intro k _; exact Fin.cons_self_tail k
    · rintro ⟨a, k'⟩ _; rw [Fin.prod_univ_succ]; rfl

private lemma smul_polarTerm_rat_id {n r : ℕ} (hn : 2 ≤ n) (k : Fin n → Fin (n - 1))
    (hrK : r ≤ n - 2 - ∑ i : Fin n, (k i).val) (hK : ∑ i : Fin n, (k i).val ≤ n - 2) :
    (1 / (n.factorial : ℚ)) * (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : ℚ) =
      (1 / ((n * (n - 1) : ℕ) : ℚ)) *
        (1 / ((n - 2 - ∑ i : Fin n, (k i).val).factorial : ℚ)) *
        ((n - 2 - ∑ i : Fin n, (k i).val).choose r : ℚ) *
        (∏ i : Fin n, (1 / ((k i).val.factorial : ℚ))) := by
  set K := ∑ i : Fin n, (k i).val
  have hspec := prod_factorial_mul_genusZeroKCorrelator (k := Option.elim' r fun i ↦ (k i).val)
    (by simp; omega) (by simp [Fintype.sum_option]; omega)
  simp only [Fintype.card_option, Fintype.card_fin, Fintype.sum_option, Option.elim'_none,
    Option.elim'_some, Fintype.prod_option] at hspec
  have hqspec : ((n - 2 - K - r).factorial : ℚ) *
      ((r.factorial : ℚ) * ∏ i : Fin n, ((k i).val.factorial : ℚ)) *
      (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : ℚ) =
      ((n - 2).factorial : ℚ) := by
    rw [show n + 1 - 3 = n - 2 by omega, show n - 2 - (r + K) = n - 2 - K - r by omega] at hspec
    exact_mod_cast hspec
  have hch : (((n - 2 - K).choose r : ℚ) * (r.factorial : ℚ)) *
      ((n - 2 - K - r).factorial : ℚ) = ((n - 2 - K).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrK
  have hnfact : (n.factorial : ℚ) = ((n * (n - 1) : ℕ) : ℚ) * ((n - 2).factorial : ℚ) := by
    exact_mod_cast (show n.factorial = (n * (n - 1)) * (n - 2).factorial by
      rw [show n = (n - 2) + 2 by omega]; simp [Nat.factorial_succ]; ring)
  have hnn : ((n * (n - 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hp : (∏ i : Fin n, ((k i).val.factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hinvp : ∏ i : Fin n, (1 / ((k i).val.factorial : ℚ)) =
      (∏ i : Fin n, ((k i).val.factorial : ℚ))⁻¹ := by simp [prod_inv_distrib]
  have hgc : (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : ℚ) =
      ((n - 2).factorial : ℚ) / (((n - 2 - K - r).factorial : ℚ) * (r.factorial : ℚ) *
        ∏ i : Fin n, ((k i).val.factorial : ℚ)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hqspec
  have hch' : ((n - 2 - K).choose r : ℚ) =
      ((n - 2 - K).factorial : ℚ) /
        ((r.factorial : ℚ) * ((n - 2 - K - r).factorial : ℚ)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hch
  rw [hinvp, hgc, hch', hnfact]; field_simp

/-- **Exponential cancellation identity**: for `2 ≤ n`,
`(1 / n!) • polarTerm n t =
  (1 / (n * (n - 1))) • ((-X)⁻¹ * [w^{n-2}] (e^{-w/X} * (borelSeries t)^n))`. -/
theorem smul_polarTerm_eq {n : ℕ} (hn : 2 ≤ n) (t : PowerSeries A) :
    algebraMap ℚ A (1 / (n.factorial : ℚ)) • polarTerm n t =
      algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) •
        (HahnSeries.single (-1 : ℤ) (-1 : A) *
          PowerSeries.coeff (n - 2)
            (expPoleSeries A *
              (PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A) (borelSeries t)) ^ n)) := by
  set z : LaurentSeries A := HahnSeries.single (-1 : ℤ) (-1 : A)
  set q : LaurentSeries A := 1 + ((PowerSeries.X : PowerSeries A) : LaurentSeries A)
  set h : PowerSeries A := borelSeries t
  have hswap : polarTerm n t = ∑ k : Fin n → Fin (n - 1),
      HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val t) *
        ∑ r ∈ range (n - 1),
          ((genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) •
            (q ^ r * z ^ (r + 1))) := by
    rw [polarTerm_def]; simp_rw [map_sum, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_; rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← HahnSeries.C_mul_eq_smul, map_mul,
      mul_comm (HahnSeries.C (genusZeroKCorrelator _ : A))]; ring
  rw [hswap, smul_sum]
  have hinner : ∀ k : Fin n → Fin (n - 1),
      algebraMap ℚ A (1 / (n.factorial : ℚ)) •
        (HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val t) *
          ∑ r ∈ range (n - 1),
            ((genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) •
              (q ^ r * z ^ (r + 1)))) =
      if ∑ i : Fin n, (k i).val ≤ n - 2 then
        algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) •
          (z * (algebraMap ℚ A (1 / ((n - 2 - ∑ i : Fin n, (k i).val).factorial : ℚ)) •
            z ^ (n - 2 - ∑ i : Fin n, (k i).val)) *
            HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val h))
      else 0 := fun k ↦ by
    set K := ∑ i : Fin n, (k i).val; by_cases hK : K ≤ n - 2
    · rw [ite_eq_left hK]
      have hsub : ∑ r ∈ range (n - 1),
          ((genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) •
            (q ^ r * z ^ (r + 1))) =
        ∑ r ∈ range (n - 2 - K + 1),
          ((genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) •
            (q ^ r * z ^ (r + 1))) := by
        symm; refine sum_subset (range_mono (by omega)) fun r hr hr' ↦ ?_
        have hgt : Fintype.card (Option (Fin n)) - 3 <
            ∑ x : Option (Fin n), Option.elim' r (fun i ↦ (k i).val) x := by
          simp only [Fintype.card_option, Fintype.card_fin, Fintype.sum_option, Option.elim'_none,
            Option.elim'_some]; simp only [mem_range] at hr hr'; omega
        rw [genusZeroKCorrelator_eq_zero_of_sum_gt hgt, Nat.cast_zero, zero_smul]
      rw [hsub, ← HahnSeries.C_mul_eq_smul, mul_sum, mul_sum]
      have hterm : ∀ r ∈ range (n - 2 - K + 1),
          HahnSeries.C (algebraMap ℚ A (1 / (n.factorial : ℚ))) *
            (HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val t) *
              ((genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) •
                (q ^ r * z ^ (r + 1)))) =
          (algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) *
            algebraMap ℚ A (1 / ((n - 2 - K).factorial : ℚ))) •
            (HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val h) *
              (((n - 2 - K).choose r : A) • (q ^ r * z ^ (r + 1)))) := fun r hr ↦ by
        have hA := congrArg (algebraMap ℚ A)
          (smul_polarTerm_rat_id (r := r) hn k (by have := mem_range.mp hr; omega) hK)
        simp only [map_mul, map_natCast, map_prod] at hA
        have hbh : ∏ i : Fin n, PowerSeries.coeff (k i).val h =
            (∏ i : Fin n, algebraMap ℚ A (1 / ((k i).val.factorial : ℚ))) *
              ∏ i : Fin n, PowerSeries.coeff (k i).val t := by
          simp_rw [h, coeff_borelSeries, prod_mul_distrib]
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul,
          ← HahnSeries.C_mul_eq_smul, hbh]
        calc HahnSeries.C (algebraMap ℚ A (1 / (n.factorial : ℚ))) *
              (HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val t) *
                (HahnSeries.C (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) *
                  (q ^ r * z ^ (r + 1))))
            = HahnSeries.C (algebraMap ℚ A (1 / (n.factorial : ℚ)) *
                (genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A)) *
              HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val t) *
                (q ^ r * z ^ (r + 1)) := by
              rw [map_mul]; ring
          _ = _ := by rw [hA]; simp only [map_mul]; ring
      rw [sum_congr rfl hterm, ← smul_sum, ← mul_sum, sum_choose_pole (n - 2 - K), pow_succ',
        ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul,
        map_mul]; ring
    · rw [ite_eq_right hK, show ∑ r ∈ range (n - 1),
        ((genusZeroKCorrelator (Option.elim' r fun i ↦ (k i).val) : A) •
          (q ^ r * z ^ (r + 1))) = 0 by
          refine sum_eq_zero fun r _ ↦ ?_
          rw [genusZeroKCorrelator_eq_zero_of_sum_gt (by
            simp only [Fintype.card_option, Fintype.card_fin, Fintype.sum_option,
              Option.elim'_none, Option.elim'_some]; omega), Nat.cast_zero, zero_smul],
        mul_zero, smul_zero]
  rw [sum_congr rfl fun k _ ↦ hinner k, ← sum_filter,
    ← sum_fiberwise_of_maps_to (g := fun k : Fin n → Fin (n - 1) ↦ ∑ i, (k i).val)
      (t := range (n - 1)) fun k hk ↦ mem_range.mpr (by have := (mem_filter.mp hk).2; omega),
    PowerSeries.coeff_mul, sum_antidiagonal_eq_range, mul_sum, smul_sum]
  have hre : ∑ K ∈ range (n - 1),
      ∑ k ∈ (univ.filter (fun k : Fin n → Fin (n - 1) ↦ ∑ i, (k i).val ≤ n - 2)).filter
        (fun k ↦ ∑ i, (k i).val = K),
        algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) •
          (z * (algebraMap ℚ A (1 / ((n - 2 - ∑ i : Fin n, (k i).val).factorial : ℚ)) •
            z ^ (n - 2 - ∑ i : Fin n, (k i).val)) *
            HahnSeries.C (∏ i : Fin n, PowerSeries.coeff (k i).val h)) =
      ∑ K ∈ range (n - 1), algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) •
        (z * ((algebraMap ℚ A (1 / ((n - 2 - K).factorial : ℚ)) • z ^ (n - 2 - K)) *
          HahnSeries.C (PowerSeries.coeff K (h ^ n)))) := by
    refine sum_congr rfl fun K hK ↦ ?_
    have hKlt : K < n - 1 := mem_range.mp hK
    rw [show (univ.filter (fun k : Fin n → Fin (n - 1) ↦ ∑ i, (k i).val ≤ n - 2)).filter
          (fun k ↦ ∑ i, (k i).val = K) =
          univ.filter (fun k : Fin n → Fin (n - 1) ↦ ∑ i, (k i).val = K) by
        ext k; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩,
      coeff_pow_eq_sum_fin h n K (n - 1) hKlt, map_sum, mul_sum, mul_sum, smul_sum]
    refine sum_congr rfl fun k hk ↦ ?_; rw [(mem_filter.mp hk).2, mul_assoc]
  rw [hre, show n - 2 + 1 = n - 1 by omega]
  refine sum_nbij (fun K ↦ n - 2 - K)
    (fun K hK ↦ mem_range.mpr (by have := mem_range.mp hK; omega))
    (fun a ha b hb hab ↦ by
      have := mem_range.mp ha; have := mem_range.mp hb; dsimp at hab; omega)
    (fun j hj ↦ ⟨n - 2 - j, mem_range.mpr (by have := mem_range.mp hj; omega), by
      have := mem_range.mp hj; dsimp; omega⟩)
    fun K hK ↦ by
      have hKlt : K < n - 1 := mem_range.mp hK
      have hpow :
          (PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A) h) ^ n =
            PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A) (h ^ n) :=
        (map_pow (PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A)) h n).symm
      rw [show n - 2 - (n - 2 - K) = K by omega, expPoleSeries_def, PowerSeries.coeff_mk]
      dsimp only; rw [hpow, PowerSeries.coeff_map]

private lemma coeff_map_C_pow {R : Type*} [CommRing R] (h : PowerSeries R) (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.map (HahnSeries.C : R →+* LaurentSeries R) h) ^ n) =
      HahnSeries.C (PowerSeries.coeff k (h ^ n)) := by
  rw [← (PowerSeries.map (HahnSeries.C : R →+* LaurentSeries R)).map_pow, PowerSeries.coeff_map]

private lemma coeff_negX_pow_mul {R : Type*} [CommRing R] (m k : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff k ((-PowerSeries.X) ^ m * f) =
      if m ≤ k then (-1 : R) ^ m * PowerSeries.coeff (k - m) f else 0 := by
  rw [neg_eq_neg_one_mul, mul_pow, show (-1 : PowerSeries R) = PowerSeries.C (-1) by simp,
    ← map_pow PowerSeries.C, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma derivative_invFact_negX_pow (m : ℕ) :
    PowerSeries.derivative (R := A)
        (algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) • (-PowerSeries.X) ^ (m + 1)) =
      -(algebraMap ℚ A (1 / (m.factorial : ℚ)) • (-PowerSeries.X) ^ m) := by
  have hrat :
      (1 / ((m + 1).factorial : ℚ)) * ((m + 1 : ℕ) : ℚ) = 1 / (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
  have hA : algebraMap ℚ A (1 / ((m + 1).factorial : ℚ)) * ((m + 1 : ℕ) : A) =
      algebraMap ℚ A (1 / (m.factorial : ℚ)) := by
    have := congrArg (algebraMap ℚ A) hrat; rwa [map_mul, map_natCast] at this
  rw [PowerSeries.derivative.map_smul, PowerSeries.derivative_pow, map_neg,
    PowerSeries.derivative_X, Nat.add_sub_cancel, mul_neg_one, smul_neg]
  congr 1; ext k
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hA]

private lemma evalNilp_pow_negX {R : Type*} [CommRing R] {N : ℕ} {τ : R} (hτ : τ ^ N = 0)
    (m : ℕ) : evalNilp N ((-PowerSeries.X) ^ m) τ = (-τ) ^ m := by
  by_cases hN0 : N = 0
  · subst hN0; have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hτ.symm)
    exact Subsingleton.elim _ _
  have h1 : evalNilp N (-PowerSeries.X) τ = -τ := by
    by_cases hN1 : N = 1
    · subst hN1; have hτ0 : τ = 0 := by simpa using hτ
      subst hτ0; simp [evalNilp_def]
    · rw [evalNilp_def, sum_eq_single 1]
      · simp
      · intro k _ hk; rw [map_neg, PowerSeries.coeff_X, ite_eq_right hk, neg_zero, zero_mul]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
  induction m with
  | zero => rw [pow_zero, pow_zero, evalNilp_one (Nat.pos_of_ne_zero hN0)]
  | succ m ih => rw [pow_succ, pow_succ, evalNilp_mul hτ, ih, h1]

private lemma evalNilp_taylorShift {N : ℕ} (hN : 1 ≤ N) {τ : A} (hτ : τ ^ N = 0)
    (f : PowerSeries A) :
    ∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
      evalNilp N (PowerSeries.derivative^[m] f) τ = PowerSeries.coeff 0 f := by
  let term : ℕ → PowerSeries A := fun m ↦
    algebraMap ℚ A (1 / (m.factorial : ℚ)) •
      ((-PowerSeries.X) ^ m * PowerSeries.derivative^[m] f)
  let T : PowerSeries A := ∑ m ∈ range N, term m
  have hT_eval : evalNilp N T τ = ∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) *
      (-τ) ^ m * evalNilp N (PowerSeries.derivative^[m] f) τ := by
    rw [show evalNilp N T τ = ∑ m ∈ range N, evalNilp N (term m) τ by
        simp only [T, evalNilp_def, map_sum, sum_mul]; exact sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [evalNilp_smul, evalNilp_mul hτ, evalNilp_pow_negX hτ, mul_assoc]
  have hT0 : PowerSeries.coeff 0 T = PowerSeries.coeff 0 f := by
    rw [map_sum, sum_eq_single 0]
    · simp [term]
    · intro m _ hm; simp [term, coeff_negX_pow_mul, show ¬m ≤ 0 by omega]
    · intro h; exact absurd (mem_range.mpr hN) h
  let u : ℕ → PowerSeries A := fun m ↦
    algebraMap ℚ A (1 / (m.factorial : ℚ)) •
      ((-PowerSeries.X) ^ m * PowerSeries.derivative^[m + 1] f)
  have hd : PowerSeries.derivative T = u (N - 1) := by
    rw [map_sum, sum_range_eq_zero_add_Ico hN]
    have hd0 : PowerSeries.derivative (term 0) = u 0 := by simp [term, u]
    have hdm : ∀ m ∈ Ico 1 N,
        PowerSeries.derivative (term m) = u m - u (m - 1) := fun m hm ↦ by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 :=
        ⟨m - 1, (Nat.sub_add_cancel (mem_Ico.mp hm).1).symm⟩
      simp only [term, u, Nat.add_sub_cancel, ← smul_mul_assoc, Derivation.leibniz,
        derivative_invFact_negX_pow, smul_eq_mul,
        ← Function.iterate_succ_apply' PowerSeries.derivative]
      ring
    have hshift : ∑ m ∈ Ico 1 N, (u m - u (m - 1)) =
        ∑ m ∈ Ico 1 N, (u (m - 1 + 1) - u (m - 1)) :=
      sum_congr rfl fun m hm ↦ by rw [Nat.sub_add_cancel (mem_Ico.mp hm).1]
    rw [hd0, sum_congr rfl hdm, hshift, sum_Ico_shift N (fun m ↦ u (m + 1) - u m),
      sum_range_sub u (N - 1)]
    ring
  have hzero : ∀ k ∈ range N, k ≠ 0 → PowerSeries.coeff k T = 0 := fun k hk hk0 ↦ by
    have hklt : k - 1 < N - 1 := by have := mem_range.mp hk; omega
    have hdk : PowerSeries.coeff (k - 1) (PowerSeries.derivative T) = 0 := by
      rw [hd]; simp [u, coeff_negX_pow_mul, show ¬N - 1 ≤ k - 1 by omega]
    rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hdk
    have hcast : ((k - 1 : ℕ) : A) + 1 = (k : A) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → A) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0))
    rw [hcast] at hdk
    calc PowerSeries.coeff k T
        = PowerSeries.coeff k T * ((k : A) * algebraMap ℚ A (1 / (k : ℚ))) := by
          rw [mul_comm (k : A), algebraMap_rat_inv_mul_nat hk0, mul_one]
      _ = PowerSeries.coeff k T * (k : A) * algebraMap ℚ A (1 / (k : ℚ)) := by ring
      _ = 0 := by rw [hdk, zero_mul]
  rw [← hT_eval, evalNilp_def, sum_eq_single 0]
  · simp [hT0]
  · intro k hk hk0; rw [hzero k hk hk0, zero_mul]
  · intro h; exact absurd (mem_range.mpr hN) h

private lemma coeff_smul_polarTerm_nonneg {n : ℕ} (hn : 2 ≤ n) (t : PowerSeries A) (k : ℕ) :
    (algebraMap ℚ A (1 / (n.factorial : ℚ)) • polarTerm n t).coeff (k : ℤ) = 0 := by
  rw [smul_polarTerm_eq hn t, HahnSeries.coeff_smul, HahnSeries.coeff_single_mul,
    PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have h0 : ∀ p ∈ HasAntidiagonal.antidiagonal (n - 2),
      (PowerSeries.coeff p.1 (expPoleSeries A) *
        PowerSeries.coeff p.2
          ((PowerSeries.map (HahnSeries.C : A →+* LaurentSeries A) (borelSeries t)) ^ n)).coeff
        ((k : ℤ) - -1) = 0 := fun p _ ↦ by
    rw [expPoleSeries_def, PowerSeries.coeff_mk, coeff_map_C_pow, smul_invNegX_pow_eq_single,
      mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_of_ne (by omega), smul_zero]
  rw [sum_eq_zero h0, mul_zero, smul_zero]

private lemma coeff_smul_polarTerm_neg {n : ℕ} (hn : 2 ≤ n) (t : PowerSeries A) (j : ℕ) :
    (algebraMap ℚ A (1 / (n.factorial : ℚ)) • polarTerm n t).coeff (-((j + 1 : ℕ) : ℤ)) =
      algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) *
        (algebraMap ℚ A (1 / (j.factorial : ℚ)) * (-1 : A) ^ (j + 1) *
          PowerSeries.coeff (n - 2) (PowerSeries.X ^ j * (borelSeries t) ^ n)) := by
  rw [smul_polarTerm_eq hn t, HahnSeries.coeff_smul, HahnSeries.coeff_single_mul,
    show -((j + 1 : ℕ) : ℤ) - -1 = -(j : ℤ) by push_cast; ring, PowerSeries.coeff_mul,
    sum_antidiagonal_eq_range, HahnSeries.coeff_sum, smul_eq_mul]
  congr 1
  by_cases hj : j ≤ n - 2
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hj, sum_eq_single j]
    · rw [expPoleSeries_def, PowerSeries.coeff_mk, coeff_map_C_pow, smul_invNegX_pow_eq_single]
      dsimp only
      rw [mul_comm (HahnSeries.single _ _), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.coeff_single_same, smul_eq_mul, pow_succ']
      ring
    · intro i _ hij
      rw [expPoleSeries_def, PowerSeries.coeff_mk, coeff_map_C_pow, smul_invNegX_pow_eq_single]
      dsimp only
      rw [mul_comm (HahnSeries.single _ _), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.coeff_single_of_ne (by omega), smul_zero]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hj, mul_zero,
      sum_eq_zero fun i hi ↦ ?_, mul_zero]
    have hi' : i < n - 2 + 1 := mem_range.mp hi
    rw [expPoleSeries_def, PowerSeries.coeff_mk, coeff_map_C_pow, smul_invNegX_pow_eq_single]
    dsimp only
    rw [mul_comm (HahnSeries.single _ _), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_of_ne (by omega), smul_zero]

private lemma coeff_negX_mul_nilpExpPole_mul_factor (N : ℕ) (t : PowerSeries A) (z : ℤ) :
    (-((PowerSeries.X : PowerSeries A) : LaurentSeries A) *
      nilpExpPole N (lagrangeFixedPoint N (borelSeries t)) *
      (ordinaryJFactor N t : LaurentSeries A)).coeff z =
      -∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) *
        (-lagrangeFixedPoint N (borelSeries t)) ^ m *
        ((ordinaryJFactor N t : LaurentSeries A).coeff (z - 1 + m)) := by
  rw [mul_assoc, HahnSeries.ofPowerSeries_X, neg_mul, HahnSeries.coeff_neg,
    HahnSeries.coeff_single_mul, one_mul, nilpExpPole_def, sum_mul, HahnSeries.coeff_sum]
  congr 1; refine sum_congr rfl fun m _ ↦ ?_
  rw [smul_invNegX_pow_eq_single, HahnSeries.coeff_single_mul,
    show z - 1 - -(m : ℤ) = z - 1 + m by ring, mul_assoc (algebraMap _ _ _), ← mul_pow,
    mul_neg_one]

/-- **Exact Closed-Form Theorem (Coates--Givental / Y.-P. Lee)**:
for any commutative `ℚ`-algebra `A`, ideal `J` with `J ^ N = ⊥`, and `t : PowerSeries A`
with all coefficients in `J`, letting `τ = lagrangeFixedPoint N (borelSeries t)`:
`ordinaryJ N t = (-X) * nilpExpPole N τ * ordinaryJFactor N t`. -/
theorem ordinaryJ_eq_exp_mul {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) {t : PowerSeries A}
    (ht : ∀ k, PowerSeries.coeff k t ∈ J) :
    ordinaryJ N t =
      -((PowerSeries.X : PowerSeries A) : LaurentSeries A) *
        nilpExpPole N (lagrangeFixedPoint N (borelSeries t)) *
        (ordinaryJFactor N t : LaurentSeries A) := by
  by_cases hN0 : N = 0
  · subst hN0; have := subsingleton_of_pow_zero_eq_bot hN; exact Subsingleton.elim _ _
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  set h := borelSeries t; set τ := lagrangeFixedPoint N h
  have hh : ∀ k, PowerSeries.coeff k h ∈ J := coeff_borelSeries_mem ht
  have hτ_pow : τ ^ N = 0 := ideal_pow_elem_eq_zero hN (lagrangeFixedPoint_mem N hh)
  have hτ_eq : τ = evalNilp N h τ := lagrangeFixedPoint_eq hN hh
  have hconst_deriv : ∀ k : ℕ, PowerSeries.coeff 0 (PowerSeries.derivative^[k] h) =
      PowerSeries.coeff k t := fun k ↦ by
    have hc : PowerSeries.coeff 0 (PowerSeries.derivative^[k] h) =
        (k.factorial : A) * PowerSeries.coeff k h := by
      simpa using PowerSeries.constantCoeff_iterate_derivative h k
    rw [hc, coeff_borelSeries, ← mul_assoc, mul_comm (k.factorial : A),
      algebraMap_rat_inv_mul_nat (Nat.factorial_ne_zero _), one_mul]
  ext z; rw [coeff_negX_mul_nilpExpPole_mul_factor, ordinaryJ_def, HahnSeries.coeff_add,
    HahnSeries.coeff_add, HahnSeries.ofPowerSeries_X, HahnSeries.coeff_neg,
    HahnSeries.coeff_single, HahnSeries.coeff_sum]
  rcases lt_or_ge z 0 with hz | hz
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = -((j + 1 : ℕ) : ℤ) := ⟨(-z - 1).toNat, by omega⟩
    rw [ite_eq_right (by omega), neg_zero, zero_add, coeff_coe_powerSeries_neg _ (by omega),
      zero_add, sum_congr rfl fun n hn ↦ coeff_smul_polarTerm_neg (mem_Ico.mp hn).1 t j]
    let gterm : ℕ → PowerSeries A := fun r ↦
      algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) •
        ((-PowerSeries.X) ^ (j + 2 + r) * PowerSeries.derivative^[r + 1] h)
    let G : PowerSeries A :=
      -(algebraMap ℚ A (1 / ((j + 2).factorial : ℚ)) • (-PowerSeries.X) ^ (j + 2)) +
        ∑ r ∈ range N, gterm r
    have hG_eval : evalNilp N G τ =
        -∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
          ((ordinaryJFactor N t : LaurentSeries A).coeff (-((j + 1 : ℕ) : ℤ) - 1 + m)) := by
      have hG_exp : evalNilp N G τ =
          -(algebraMap ℚ A (1 / ((j + 2).factorial : ℚ)) * (-τ) ^ (j + 2)) +
            ∑ r ∈ range N, algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) *
              (-τ) ^ (j + 2 + r) * evalNilp N (PowerSeries.derivative^[r + 1] h) τ := by
        rw [evalNilp_add, show evalNilp N (-(algebraMap ℚ A (1 / ((j + 2).factorial : ℚ)) •
            (-PowerSeries.X) ^ (j + 2))) τ = -(algebraMap ℚ A (1 / ((j + 2).factorial : ℚ)) *
              (-τ) ^ (j + 2)) by
          rw [← zero_sub, evalNilp_sub, evalNilp_zero_series, zero_sub, evalNilp_smul,
            evalNilp_pow_negX hτ_pow]]
        congr 1
        rw [show evalNilp N (∑ r ∈ range N, gterm r) τ =
            ∑ r ∈ range N, evalNilp N (gterm r) τ by
            simp only [evalNilp_def, map_sum, sum_mul]; exact sum_comm]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [evalNilp_smul, evalNilp_mul hτ_pow, evalNilp_pow_negX hτ_pow, mul_assoc]
      rw [hG_exp]
      have hpow0 : ∀ k, N ≤ k → (-τ) ^ k = 0 := fun k hk ↦ by
        rw [neg_eq_neg_one_mul, mul_pow,
          show τ ^ k = 0 by rw [show k = N + (k - N) by omega, pow_add, hτ_pow, zero_mul],
          mul_zero]
      have hsum_neg : ∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
            ((ordinaryJFactor N t : LaurentSeries A).coeff (-((j + 1 : ℕ) : ℤ) - 1 + m)) =
          (algebraMap ℚ A (1 / ((j + 2).factorial : ℚ)) * (-τ) ^ (j + 2)) -
            ∑ r ∈ range N, algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) *
              (-τ) ^ (j + 2 + r) * evalNilp N (PowerSeries.derivative^[r + 1] h) τ := by
        by_cases hjN : N ≤ j + 2
        · have hR0 : ∑ r ∈ range N, algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) *
              (-τ) ^ (j + 2 + r) * evalNilp N (PowerSeries.derivative^[r + 1] h) τ = 0 :=
            sum_eq_zero fun r _ ↦ by rw [hpow0 (j + 2 + r) (by omega), mul_zero, zero_mul]
          rw [hpow0 (j + 2) hjN, mul_zero, hR0, sub_zero]
          refine sum_eq_zero fun m hm ↦ ?_
          have : m < N := mem_range.mp hm
          rw [coeff_coe_powerSeries_neg _ (by omega), mul_zero]
        · have hsub : ∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
              ((ordinaryJFactor N t : LaurentSeries A).coeff (-((j + 1 : ℕ) : ℤ) - 1 + m)) =
              ∑ m ∈ Ico (j + 2) N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
                ((ordinaryJFactor N t : LaurentSeries A).coeff
                  (-((j + 1 : ℕ) : ℤ) - 1 + m)) := by
            symm
            refine sum_subset (fun m hm ↦ mem_range.mpr (mem_Ico.mp hm).2) fun m hm hnot ↦ ?_
            have : m < j + 2 := by simp only [mem_range, mem_Ico] at hm hnot; omega
            rw [coeff_coe_powerSeries_neg _ (by omega), mul_zero]
          rw [hsub]
          have hshift :
              ∑ m ∈ Ico (j + 2) N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
                ((ordinaryJFactor N t : LaurentSeries A).coeff (-((j + 1 : ℕ) : ℤ) - 1 + m)) =
              ∑ r ∈ range (N - (j + 2)), algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) *
                (-τ) ^ (j + 2 + r) * PowerSeries.coeff r (ordinaryJFactor N t) :=
            sum_nbij (fun m ↦ m - (j + 2))
              (fun m hm ↦ mem_range.mpr (by have := mem_Ico.mp hm; omega))
              (fun a ha b hb hab ↦ by
                have := mem_Ico.mp ha; have := mem_Ico.mp hb; dsimp at hab; omega)
              (fun r hr ↦ ⟨j + 2 + r,
                mem_Ico.mpr ⟨by omega, by have := mem_range.mp hr; omega⟩,
                by dsimp; omega⟩)
              fun m hm ↦ by
                have hm2 : j + 2 ≤ m := (mem_Ico.mp hm).1
                rw [show j + 2 + (m - (j + 2)) = m by omega,
                  show -((j + 1 : ℕ) : ℤ) - 1 + m = ((m - (j + 2) : ℕ) : ℤ) by omega,
                  LaurentSeries.coeff_coe_powerSeries]
          rw [hshift, show ∑ r ∈ range N, algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) *
                (-τ) ^ (j + 2 + r) * evalNilp N (PowerSeries.derivative^[r + 1] h) τ =
              ∑ r ∈ range (N - (j + 2)), algebraMap ℚ A (1 / ((j + 2 + r).factorial : ℚ)) *
                (-τ) ^ (j + 2 + r) * evalNilp N (PowerSeries.derivative^[r + 1] h) τ by
            symm; refine sum_subset (range_mono (by omega)) fun r _ hnot ↦ ?_
            rw [hpow0 (j + 2 + r) (by simp only [mem_range, not_lt] at hnot; omega),
              mul_zero, zero_mul]]
          rw [sum_range_eq_zero_add_Ico (by omega : 1 ≤ N - (j + 2)),
            sum_range_eq_zero_add_Ico (by omega : 1 ≤ N - (j + 2))]
          have h0 : PowerSeries.coeff 0 (ordinaryJFactor N t) =
              1 - evalNilp N (PowerSeries.derivative^[1] h) τ := by
            simp [ordinaryJFactor_def, h, τ]
          have hge : ∀ r ∈ Ico 1 (N - (j + 2)), PowerSeries.coeff r (ordinaryJFactor N t) =
              -evalNilp N (PowerSeries.derivative^[r + 1] h) τ := fun r hr ↦ by
            have hr0 : r ≠ 0 := by have := mem_Ico.mp hr; omega
            simp [ordinaryJFactor_def, PowerSeries.coeff_one, hr0, h, τ]
          rw [h0, sum_congr rfl fun r hr ↦ by rw [hge r hr, mul_neg], sum_neg_distrib]; ring
      rw [hsum_neg]; ring
    rw [← hG_eval, lagrange_inversion_nilp hN G h hh]
    have hG0 : PowerSeries.coeff 0 G = 0 := by simp [G, gterm, map_sum]
    let u : ℕ → PowerSeries A := fun r ↦
      algebraMap ℚ A (1 / ((j + 1 + r).factorial : ℚ)) •
        ((-PowerSeries.X) ^ (j + 1 + r) * PowerSeries.derivative^[r + 1] h)
    have hGd : PowerSeries.derivative G =
        algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) •
          ((-PowerSeries.X) ^ (j + 1) * (1 - PowerSeries.derivative h)) + u N := by
      have hd1 : PowerSeries.derivative (R := A)
            (-(algebraMap ℚ A (1 / ((j + 2).factorial : ℚ)) • (-PowerSeries.X) ^ (j + 2))) =
          algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) • (-PowerSeries.X) ^ (j + 1) := by
        rw [map_neg, derivative_invFact_negX_pow (j + 1), neg_neg]
      have hd2 : ∀ r ∈ range N,
          PowerSeries.derivative (gterm r) = u (r + 1) - u r := fun r _ ↦ by
        simp only [gterm, u, ← smul_mul_assoc, Derivation.leibniz,
          show j + 2 + r = (j + 1 + r) + 1 by omega,
          show j + 1 + (r + 1) = (j + 1 + r) + 1 by omega,
          derivative_invFact_negX_pow, smul_eq_mul,
          ← Function.iterate_succ_apply' PowerSeries.derivative]
        ring
      rw [show G = _ from rfl, map_add, hd1, map_sum, sum_congr rfl hd2, sum_range_sub u N]
      simp only [u, add_zero, zero_add, Function.iterate_one, mul_sub, mul_one, smul_sub]; ring
    rw [hG0, zero_add, hGd]
    have hdrop : ∀ n ∈ Ico 1 N,
        PowerSeries.coeff (n - 1) ((algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) •
          ((-PowerSeries.X) ^ (j + 1) * (1 - PowerSeries.derivative h)) + u N) * h ^ n) =
        algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * (-1 : A) ^ (j + 1) *
          (PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) -
            PowerSeries.coeff (n - 1)
              (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ n)) := by
      intro n hn; have hnN : n < N := (mem_Ico.mp hn).2
      rw [add_mul, map_add,
        show u N * h ^ n = algebraMap ℚ A (1 / ((j + 1 + N).factorial : ℚ)) •
          ((-PowerSeries.X) ^ (j + 1 + N) * (PowerSeries.derivative^[N + 1] h * h ^ n)) by
          simp [u, mul_assoc],
        PowerSeries.coeff_smul, coeff_negX_pow_mul, ite_eq_right (by omega), smul_zero, add_zero,
        smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, coeff_negX_pow_mul]
      have hsub_mul : (1 - PowerSeries.derivative h) * h ^ n =
          h ^ n - PowerSeries.derivative h * h ^ n := by ring
      rw [hsub_mul]
      by_cases hjn : j + 1 ≤ n - 1
      · rw [ite_eq_left hjn, PowerSeries.coeff_X_pow_mul', ite_eq_left hjn,
          mul_assoc (PowerSeries.X ^ (j + 1)), PowerSeries.coeff_X_pow_mul', ite_eq_left hjn,
          map_sub, mul_assoc]
      · rw [ite_eq_right hjn, PowerSeries.coeff_X_pow_mul', ite_eq_right hjn,
          mul_assoc (PowerSeries.X ^ (j + 1)), PowerSeries.coeff_X_pow_mul', ite_eq_right hjn,
          sub_zero, mul_zero, mul_zero]
    have hRHS_eq : ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) * PowerSeries.coeff (n - 1)
          ((algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) •
            ((-PowerSeries.X) ^ (j + 1) * (1 - PowerSeries.derivative h)) + u N) * h ^ n) =
        ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
          (algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * (-1 : A) ^ (j + 1) *
            (PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) -
              PowerSeries.coeff (n - 1)
                (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ n))) :=
      sum_congr rfl fun n hn ↦ by rw [hdrop n hn]
    rw [hRHS_eq]
    by_cases hN2 : N = 1
    · subst hN2; simp
    have hNge2 : 2 ≤ N := by omega
    have hsplit1 : ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
          (algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * (-1 : A) ^ (j + 1) *
            (PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) -
              PowerSeries.coeff (n - 1)
                (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ n))) =
        algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * (-1 : A) ^ (j + 1) *
          ((∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
              PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n)) -
            ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
              PowerSeries.coeff (n - 1)
                (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ n)) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ ↦ by ring
    rw [hsplit1]
    have hS1 : ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
          PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) =
        ∑ n ∈ Ico 2 N, algebraMap ℚ A (1 / (n : ℚ)) *
          PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) := by
      rw [show Ico 1 N = insert 1 (Ico 2 N) by ext k; simp only [mem_Ico, mem_insert]; omega,
        sum_insert (by simp), Nat.sub_self, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega), mul_zero, zero_add]
    have hS2 : ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
          PowerSeries.coeff (n - 1)
            (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ n) =
        ∑ n ∈ Ico 2 N, algebraMap ℚ A (1 / ((n - 1 : ℕ) : ℚ)) *
          PowerSeries.coeff (n - 2)
            (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ (n - 1)) := by
      rw [show Ico 1 N = insert (N - 1) (Ico 1 (N - 1)) by
          ext k; simp only [mem_Ico, mem_insert]; omega,
        sum_insert (by simp only [mem_Ico]; omega), mul_assoc (PowerSeries.X ^ (j + 1)),
        powerSeries_deriv_mul_pow_eq_zero hN hh hN1, mul_zero, map_zero, mul_zero, zero_add]
      refine sum_nbij (fun m ↦ m + 1)
        (fun m hm ↦ by simp only [mem_Ico] at hm ⊢; omega)
        (fun _ _ _ _ hab ↦ Nat.succ.inj hab)
        (fun n hn ↦ ⟨n - 1, mem_Ico.mpr ⟨by have := mem_Ico.mp hn; omega,
          by have := mem_Ico.mp hn; omega⟩, by have := mem_Ico.mp hn; dsimp; omega⟩)
        fun m _ ↦ by simp [show m + 1 - 2 = m - 1 by omega]
    rw [hS1, hS2, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
    have hleib : PowerSeries.derivative (PowerSeries.X ^ (j + 1) * h ^ n) =
        ((j + 1 : ℕ) : PowerSeries A) * (PowerSeries.X ^ j * h ^ n) +
          (n : PowerSeries A) *
            (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ (n - 1)) := by
      rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_pow,
        PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul]
      ring
    have hc := congrArg (PowerSeries.coeff (n - 2)) hleib
    rw [PowerSeries.coeff_derivative, show n - 2 + 1 = n - 1 by omega, map_add,
      show ((n - 2 : ℕ) : A) + 1 = ((n - 1 : ℕ) : A) by
        simpa [Nat.cast_add, Nat.cast_one] using
          congrArg (Nat.cast : ℕ → A) (show n - 2 + 1 = n - 1 by omega),
      show PowerSeries.coeff (n - 2)
          (((j + 1 : ℕ) : PowerSeries A) * (PowerSeries.X ^ j * h ^ n)) =
        ((j + 1 : ℕ) : A) * PowerSeries.coeff (n - 2) (PowerSeries.X ^ j * h ^ n) by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul],
      show PowerSeries.coeff (n - 2) ((n : PowerSeries A) *
        (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ (n - 1))) =
        (n : A) * PowerSeries.coeff (n - 2)
          (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ (n - 1)) by
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]] at hc
    have hfact_j : algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * ((j + 1 : ℕ) : A) =
        algebraMap ℚ A (1 / (j.factorial : ℚ)) := by
      have hrat :
          (1 / ((j + 1).factorial : ℚ)) * ((j + 1 : ℕ) : ℚ) = 1 / (j.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      have := congrArg (algebraMap ℚ A) hrat; rwa [map_mul, map_natCast] at this
    have hmul : ((n * (n - 1) : ℕ) : A) *
        (algebraMap ℚ A (1 / (n : ℚ)) *
            PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) -
          algebraMap ℚ A (1 / ((n - 1 : ℕ) : ℚ)) * PowerSeries.coeff (n - 2)
            (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ (n - 1))) =
        ((j + 1 : ℕ) : A) * PowerSeries.coeff (n - 2) (PowerSeries.X ^ j * h ^ n) := by
      have h1 : (n : A) * ((n - 1 : ℕ) : A) * algebraMap ℚ A (1 / (n : ℚ)) =
          ((n - 1 : ℕ) : A) := by
        calc _ = ((n - 1 : ℕ) : A) * (algebraMap ℚ A (1 / (n : ℚ)) * (n : A)) := by ring
          _ = _ := by rw [algebraMap_rat_inv_mul_nat (by omega), mul_one]
      have h2 : (n : A) * ((n - 1 : ℕ) : A) * algebraMap ℚ A (1 / ((n - 1 : ℕ) : ℚ)) =
          (n : A) := by
        calc _ = (n : A) *
              (algebraMap ℚ A (1 / ((n - 1 : ℕ) : ℚ)) * ((n - 1 : ℕ) : A)) := by ring
          _ = _ := by rw [algebraMap_rat_inv_mul_nat (by omega), mul_one]
      rw [Nat.cast_mul, mul_sub, ← mul_assoc, h1, ← mul_assoc, h2]; linear_combination hc
    calc algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) *
          (algebraMap ℚ A (1 / (j.factorial : ℚ)) * (-1 : A) ^ (j + 1) *
            PowerSeries.coeff (n - 2) (PowerSeries.X ^ j * h ^ n))
        = algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * (-1 : A) ^ (j + 1) *
            (algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) *
              (((j + 1 : ℕ) : A) * PowerSeries.coeff (n - 2) (PowerSeries.X ^ j * h ^ n))) := by
            rw [← hfact_j]; ring
      _ = algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * (-1 : A) ^ (j + 1) *
            ((algebraMap ℚ A (1 / ((n * (n - 1) : ℕ) : ℚ)) * ((n * (n - 1) : ℕ) : A)) *
              (algebraMap ℚ A (1 / (n : ℚ)) *
                  PowerSeries.coeff (n - 1) (PowerSeries.X ^ (j + 1) * h ^ n) -
                algebraMap ℚ A (1 / ((n - 1 : ℕ) : ℚ)) * PowerSeries.coeff (n - 2)
                  (PowerSeries.X ^ (j + 1) * PowerSeries.derivative h * h ^ (n - 1)))) := by
            rw [← hmul]; ring
      _ = _ := by
            rw [algebraMap_rat_inv_mul_nat (Nat.mul_ne_zero (by omega) (by omega)), one_mul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) := ⟨z.toNat, by omega⟩
    rw [LaurentSeries.coeff_coe_powerSeries,
      sum_eq_zero fun n hn ↦ coeff_smul_polarTerm_nonneg (mem_Ico.mp hn).1 t k, add_zero]
    have hts := evalNilp_taylorShift hN1 hτ_pow (PowerSeries.derivative^[k] h)
    rw [hconst_deriv k] at hts
    have hfac_coeff : ∀ m : ℕ, (ordinaryJFactor N t : LaurentSeries A).coeff (k - 1 + m : ℤ) =
        if k = 0 ∧ m = 0 then 0
        else if k + m = 1 then 1 - evalNilp N (PowerSeries.derivative^[1] h) τ
        else -evalNilp N (PowerSeries.derivative^[k + m] h) τ := fun m ↦ by
      by_cases hkm : k = 0 ∧ m = 0
      · rw [ite_eq_left hkm, hkm.1, hkm.2]; exact coeff_coe_powerSeries_neg _ (by omega)
      · rw [ite_eq_right hkm, show (k : ℤ) - 1 + m = ((k + m - 1 : ℕ) : ℤ) by omega,
          LaurentSeries.coeff_coe_powerSeries, ordinaryJFactor_def, map_sub, PowerSeries.coeff_one,
          PowerSeries.coeff_mk]
        by_cases h1 : k + m = 1
        · rw [ite_eq_left h1, ite_eq_left (by omega : k + m - 1 = 0),
            show k + m - 1 + 1 = 1 by omega]
        · rw [ite_eq_right h1, ite_eq_right (by omega : k + m - 1 ≠ 0), zero_sub,
            show k + m - 1 + 1 = k + m by omega]
    cases k with
    | zero =>
      rw [ite_eq_right (by omega), neg_zero, zero_add, ← hts, sum_range_eq_zero_add_Ico hN1,
        sum_range_eq_zero_add_Ico hN1]
      simp only [Nat.cast_zero, zero_sub, Nat.factorial_zero, Nat.cast_one, div_one,
        map_one, pow_zero, mul_one, one_mul, Function.iterate_zero, id_eq]
      rw [show (-1 + (0 : ℤ)) = (-1 : ℤ) by rfl,
        coeff_coe_powerSeries_neg _ (by omega), zero_add]
      by_cases hN2 : N = 1
      · subst hN2
        have hτ0 : τ = 0 := by simpa using hτ_pow
        have hh0 : PowerSeries.coeff 0 h = 0 := by
          have hm := hh 0; rw [pow_one] at hN; rwa [hN, Ideal.mem_bot] at hm
        simp [hτ0, evalNilp_def, hh0]
      · have hsplit : Ico 1 N = insert 1 (Ico 2 N) := by
          ext m; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
        have h1 : (ordinaryJFactor N t : LaurentSeries A).coeff (-1 + ((1 : ℕ) : ℤ)) =
            1 - evalNilp N (PowerSeries.derivative^[1] h) τ := by simpa using hfac_coeff 1
        have hge : ∀ m ∈ Ico 2 N,
            (ordinaryJFactor N t : LaurentSeries A).coeff (-1 + (m : ℤ)) =
            -evalNilp N (PowerSeries.derivative^[m] h) τ := fun m hm ↦ by
          have hm2 : 2 ≤ m := (mem_Ico.mp hm).1
          have := hfac_coeff m; simp only [Nat.cast_zero, zero_add] at this
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this; simpa using this
        rw [h1, show ∑ m ∈ Ico 2 N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
              (ordinaryJFactor N t : LaurentSeries A).coeff (-1 + (m : ℤ)) =
            ∑ m ∈ Ico 2 N, -(algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
              evalNilp N (PowerSeries.derivative^[m] h) τ) from
          sum_congr rfl fun m hm ↦ by rw [hge m hm, mul_neg], sum_neg_distrib]
        simp only [Nat.factorial_one, Nat.cast_one, div_one, map_one, pow_one, one_mul, ← hτ_eq]
        ring
    | succ k =>
      cases k with
      | zero =>
        rw [ite_eq_left (by omega : ((0 + 1 : ℕ) : ℤ) = 1), ← hts,
          sum_range_eq_zero_add_Ico hN1, sum_range_eq_zero_add_Ico hN1]
        have h0 : (ordinaryJFactor N t : LaurentSeries A).coeff (0 : ℤ) =
            1 - evalNilp N (PowerSeries.derivative^[1] h) τ := by simpa using hfac_coeff 0
        have hge : ∀ m ∈ Ico 1 N, (ordinaryJFactor N t : LaurentSeries A).coeff (m : ℤ) =
            -evalNilp N (PowerSeries.derivative^[1 + m] h) τ := fun m hm ↦ by
          have := hfac_coeff m; have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this; simpa using this
        simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one, one_mul,
          Nat.cast_zero, zero_add, sub_self]
        rw [h0, show ∑ m ∈ Ico 1 N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
              (ordinaryJFactor N t : LaurentSeries A).coeff (m : ℤ) =
            ∑ m ∈ Ico 1 N, -(algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-τ) ^ m *
              evalNilp N (PowerSeries.derivative^[1 + m] h) τ) from
          sum_congr rfl fun m hm ↦ by rw [hge m hm, mul_neg], sum_neg_distrib]
        simp only [← Function.iterate_add_apply, add_comm _ 1]; ring
      | succ k =>
        rw [ite_eq_right (by omega), neg_zero, zero_add, ← hts, ← sum_neg_distrib]
        refine sum_congr rfl fun m _ ↦ ?_
        have hm := hfac_coeff m
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hm
        rw [hm, mul_neg, neg_neg, ← Function.iterate_add_apply, add_comm m]

/-- **Constant-input specialization**: for `τ ∈ J` with `J ^ N = ⊥`,
`ordinaryJ N (PowerSeries.C τ) = (-X) * nilpExpPole N τ`. -/
theorem ordinaryJ_C {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) {τ : A} (hτ : τ ∈ J) :
    ordinaryJ N (PowerSeries.C τ) =
      -((PowerSeries.X : PowerSeries A) : LaurentSeries A) * nilpExpPole N τ := by
  by_cases hN0 : N = 0
  · subst hN0; have := subsingleton_of_pow_zero_eq_bot hN; exact Subsingleton.elim _ _
  have ht : ∀ k, PowerSeries.coeff k (PowerSeries.C τ) ∈ J := fun k ↦ by
    cases k with | zero => simpa using hτ | succ _ => simp
  rw [ordinaryJ_eq_exp_mul hN ht, borelSeries_C, lagrangeFixedPoint_C (by omega)]
  have hfac : ordinaryJFactor N (PowerSeries.C τ) = 1 := by
    rw [ordinaryJFactor_def, borelSeries_C]
    have h0 :
        (PowerSeries.mk fun m ↦ evalNilp N (PowerSeries.derivative^[m + 1] (PowerSeries.C τ))
          (lagrangeFixedPoint N (PowerSeries.C τ))) = 0 := by
      ext m; rw [PowerSeries.coeff_mk, map_zero, Function.iterate_succ_apply,
        PowerSeries.derivative_C]
      have hz : (PowerSeries.derivative^[m]) (0 : PowerSeries A) = 0 := by
        induction m with
        | zero => rfl
        | succ _ ih => rw [Function.iterate_succ_apply', ih, map_zero]
      rw [hz, evalNilp_zero_series]
    rw [h0, sub_zero]
  rw [hfac, map_one, mul_one]

/-- **Exact Two-Way Range Characterization (Coates--Givental / Y.-P. Lee)**:
`f` lies in the range of `ordinaryJ N` on inputs `t` with coefficients in `J` iff
`f = (-X) * nilpExpPole N τ * p` for some `τ ∈ J` and `p : PowerSeries A` with
`∀ k, coeff k (p - 1) ∈ J`. -/
theorem mem_range_ordinaryJ_iff {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) (f : LaurentSeries A) :
    (∃ t : PowerSeries A, (∀ k, PowerSeries.coeff k t ∈ J) ∧ ordinaryJ N t = f) ↔
      ∃ τ ∈ J, ∃ p : PowerSeries A, (∀ k, PowerSeries.coeff k (p - 1) ∈ J) ∧
        f = -((PowerSeries.X : PowerSeries A) : LaurentSeries A) * nilpExpPole N τ *
          (p : LaurentSeries A) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨lagrangeFixedPoint N (borelSeries t),
      lagrangeFixedPoint_mem N (coeff_borelSeries_mem ht),
      ordinaryJFactor N t, coeff_ordinaryJFactor_sub_one_mem N ht, ordinaryJ_eq_exp_mul hN ht⟩
  · rintro ⟨τ, hτ, p, hp, rfl⟩
    by_cases hN0 : N = 0
    · subst hN0; have := subsingleton_of_pow_zero_eq_bot hN
      exact ⟨0, fun _ ↦ by simp, Subsingleton.elim _ _⟩
    have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    let a : ℕ → A := fun r ↦ match r with | 0 => τ | r + 1 => -PowerSeries.coeff r (p - 1)
    have ha_mem : ∀ r, a r ∈ J := fun r ↦ by
      cases r with | zero => exact hτ | succ r => exact J.neg_mem (hp r)
    let t : PowerSeries A := PowerSeries.mk fun k ↦
      ∑ m ∈ range N, algebraMap ℚ A (1 / (m.factorial : ℚ)) * a (k + m) * (-τ) ^ m
    have ht_mem : ∀ k, PowerSeries.coeff k t ∈ J := fun k ↦ by
      rw [PowerSeries.coeff_mk]
      exact J.sum_mem fun _ _ ↦ J.mul_mem_right _ (J.mul_mem_left _ (ha_mem _))
    have hτ_pow : τ ^ N = 0 := ideal_pow_elem_eq_zero hN hτ
    have heval : ∀ r : ℕ,
        evalNilp N (PowerSeries.derivative^[r] (borelSeries t)) τ = a r := fun r ↦ by
      rw [evalNilp_def]
      have hterm : ∀ j ∈ range N,
          PowerSeries.coeff j (PowerSeries.derivative^[r] (borelSeries t)) * τ ^ j =
            ∑ m ∈ range N, (algebraMap ℚ A (1 / (j.factorial : ℚ)) *
              algebraMap ℚ A (1 / (m.factorial : ℚ)) * (-1 : A) ^ m) *
              (a (j + r + m) * τ ^ (j + m)) := fun j _ ↦ by
        rw [PowerSeries.coeff_iterate_derivative, coeff_borelSeries]
        have hrat : (((j + 1).ascFactorial r : ℕ) : ℚ) * (1 / ((j + r).factorial : ℚ)) =
            1 / (j.factorial : ℚ) := by
          have hasc : j.factorial * (j + 1).ascFactorial r = (j + r).factorial := by
            induction r with
            | zero => simp
            | succ r ih =>
              rw [Nat.ascFactorial_succ, mul_left_comm, ih,
                show j + (r + 1) = (j + r) + 1 by omega, Nat.factorial_succ]
              ring
          have hq : (j.factorial : ℚ) * (((j + 1).ascFactorial r : ℕ) : ℚ) =
              ((j + r).factorial : ℚ) := by exact_mod_cast hasc
          have : (j.factorial : ℚ) ≠ 0 := by positivity
          have : ((j + r).factorial : ℚ) ≠ 0 := by positivity
          rw [← hq]; field_simp
        have hA : (((j + 1).ascFactorial r : ℕ) : A) *
            algebraMap ℚ A (1 / ((j + r).factorial : ℚ)) =
            algebraMap ℚ A (1 / (j.factorial : ℚ)) := by
          have := congrArg (algebraMap ℚ A) hrat; rwa [map_mul, map_natCast] at this
        rw [← mul_assoc, hA, PowerSeries.coeff_mk, mul_sum, sum_mul]
        exact sum_congr rfl fun m _ ↦ by rw [neg_eq_neg_one_mul, mul_pow, pow_add]; ring
      rw [sum_congr rfl hterm, sum_range_mul_sum_range_trunc N _ fun j _ m _ hge ↦ by
        rw [show τ ^ (j + m) = 0 by
            rw [show j + m = N + (j + m - N) by omega, pow_add, hτ_pow, zero_mul],
          mul_zero, mul_zero]]
      have hgrp : ∀ s ∈ range N,
          ∑ q ∈ HasAntidiagonal.antidiagonal s, (algebraMap ℚ A (1 / (q.1.factorial : ℚ)) *
              algebraMap ℚ A (1 / (q.2.factorial : ℚ)) * (-1 : A) ^ q.2) *
              (a (q.1 + r + q.2) * τ ^ (q.1 + q.2)) =
            (∑ q ∈ HasAntidiagonal.antidiagonal s,
              algebraMap ℚ A (1 / (q.1.factorial : ℚ)) *
                algebraMap ℚ A (1 / (q.2.factorial : ℚ)) * (-1 : A) ^ q.2) *
              (a (r + s) * τ ^ s) := by
        intro s _; rw [sum_mul]; refine sum_congr rfl fun q hq ↦ ?_
        have h2 := HasAntidiagonal.mem_antidiagonal.mp hq
        rw [show q.1 + r + q.2 = r + s by omega, h2]
      rw [sum_congr rfl hgrp, sum_eq_single 0]
      · simp
      · intro s _ hs; rw [sum_antidiagonal_eq_range]
        have hbin : ∑ i ∈ range (s + 1), algebraMap ℚ A (1 / (i.factorial : ℚ)) *
            algebraMap ℚ A (1 / ((s - i).factorial : ℚ)) * (-1 : A) ^ (s - i) = 0 := by
          have hq : ∑ i ∈ range (s + 1), algebraMap ℚ A (1 / (i.factorial : ℚ)) *
              algebraMap ℚ A (1 / ((s - i).factorial : ℚ)) * (-1 : A) ^ (s - i) =
              algebraMap ℚ A (1 / (s.factorial : ℚ)) *
                ∑ i ∈ range (s + 1), (1 : A) ^ i * (-1 : A) ^ (s - i) * (s.choose i : A) := by
            rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
            rw [algebraMap_inv_fact_mul_inv_fact (show i ≤ s by have := mem_range.mp hi; omega),
              one_pow, one_mul]; ring
          rw [hq, ← add_pow, add_neg_cancel, zero_pow hs, mul_zero]
        rw [hbin, zero_mul]
      · intro h; exact absurd (mem_range.mpr hN1) h
    have hτ_eq : lagrangeFixedPoint N (borelSeries t) = τ :=
      (lagrangeFixedPoint_unique hN (coeff_borelSeries_mem ht_mem) (heval 0).symm).symm
    have hfac_eq : ordinaryJFactor N t = p := by
      ext m
      have hsub : PowerSeries.coeff m (ordinaryJFactor N t - 1) = PowerSeries.coeff m (p - 1) := by
        rw [coeff_ordinaryJFactor_sub_one, hτ_eq, heval (m + 1)]; simp [a]
      rw [map_sub, map_sub] at hsub; linear_combination hsub
    exact ⟨t, ht_mem, by rw [ordinaryJ_eq_exp_mul hN ht_mem, hτ_eq, hfac_eq]⟩

/-- **Uniqueness of the `(τ, p)` factorization**: if `J ^ N = ⊥`, `τ₁, τ₂ ∈ J`, and
`coeff 0 (p₁ - 1) ∈ J`, then
`(-X) * nilpExpPole N τ₁ * p₁ = (-X) * nilpExpPole N τ₂ * p₂` implies `τ₁ = τ₂` and
`p₁ = p₂`. -/
theorem eq_of_neg_X_mul_nilpExpPole_mul_eq {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥)
    {τ₁ τ₂ : A} (h₁ : τ₁ ∈ J) (h₂ : τ₂ ∈ J) {p₁ p₂ : PowerSeries A}
    (hp₁ : PowerSeries.coeff 0 (p₁ - 1) ∈ J)
    (heq : -((PowerSeries.X : PowerSeries A) : LaurentSeries A) * nilpExpPole N τ₁ *
        (p₁ : LaurentSeries A) =
      -((PowerSeries.X : PowerSeries A) : LaurentSeries A) * nilpExpPole N τ₂ *
        (p₂ : LaurentSeries A)) :
    τ₁ = τ₂ ∧ p₁ = p₂ := by
  by_cases hN0 : N = 0
  · subst hN0; have := subsingleton_of_pow_zero_eq_bot hN
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hcancel :
      nilpExpPole N (τ₁ - τ₂) * (p₁ : LaurentSeries A) = (p₂ : LaurentSeries A) := by
    have h := congrArg
      (fun x ↦ HahnSeries.single (-1 : ℤ) (-1 : A) * nilpExpPole N (-τ₂) * x) heq
    rw [invNegX_mul_nilpExpPole_cancel hN h₁ h₂, invNegX_mul_nilpExpPole_cancel hN h₂ h₂,
      sub_self, nilpExpPole_zero (Nat.pos_of_ne_zero hN0), one_mul] at h
    exact h
  set δ : A := τ₁ - τ₂; have hδJ : δ ∈ J := J.sub_mem h₁ h₂
  have hcoeff1 : (nilpExpPole N δ * (p₁ : LaurentSeries A)).coeff (-1 : ℤ) = 0 := by
    rw [hcancel, coeff_coe_powerSeries_neg _ (by omega)]
  have hsum_neg1 : (nilpExpPole N δ * (p₁ : LaurentSeries A)).coeff (-1 : ℤ) =
      ∑ k ∈ Ico 1 N, algebraMap ℚ A (1 / (k.factorial : ℚ)) * (-δ) ^ k *
        PowerSeries.coeff (k - 1) p₁ := by
    rw [nilpExpPole_def, sum_mul, HahnSeries.coeff_sum,
      sum_range_eq_zero_add_Ico (Nat.pos_of_ne_zero hN0)]
    have h0 : ((algebraMap ℚ A (1 / ((0 : ℕ).factorial : ℚ)) * δ ^ 0) •
        (HahnSeries.single (-1 : ℤ) (-1 : A)) ^ 0 *
          (p₁ : LaurentSeries A)).coeff (-1 : ℤ) = 0 := by
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one, one_smul,
        one_mul]
      exact coeff_coe_powerSeries_neg _ (by omega)
    rw [h0, zero_add]; refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    rw [smul_invNegX_pow_eq_single, HahnSeries.coeff_single_mul,
      show (-1 : ℤ) - (-(k : ℤ)) = ((k - 1 : ℕ) : ℤ) by omega,
      LaurentSeries.coeff_coe_powerSeries, mul_assoc (algebraMap _ _ _), ← mul_pow, mul_neg_one]
  have hδ_pow : ∀ m : ℕ, 1 ≤ m → δ ∈ J ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simpa using hδJ
    | succ m hm ih =>
      by_cases hN2 : N = 1
      · subst hN2
        have hbot : δ ∈ (⊥ : Ideal A) := by rwa [← hN, pow_one]
        rw [Ideal.mem_bot.mp hbot]; exact Ideal.zero_mem _
      have hsplit : Ico 1 N = insert 1 (Ico 2 N) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      rw [hsum_neg1, hsplit, sum_insert (by simp)] at hcoeff1
      simp only [Nat.factorial_one, Nat.cast_one, div_one, map_one, pow_one, one_mul,
        Nat.sub_self] at hcoeff1
      have hrest : ∑ k ∈ Ico 2 N, algebraMap ℚ A (1 / (k.factorial : ℚ)) * (-δ) ^ k *
          PowerSeries.coeff (k - 1) p₁ ∈ J ^ (m + 1) :=
        (J ^ (m + 1)).sum_mem fun k hk ↦ by
          have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          have hle : m + 1 ≤ m * k := by nlinarith
          have hdk : (-δ) ^ k ∈ J ^ (m + 1) := Ideal.pow_le_pow_right hle
            (show (-δ) ^ k ∈ J ^ (m * k) by
              rw [pow_mul]; exact Ideal.pow_mem_pow ((J ^ m).neg_mem ih) k)
          exact (J ^ (m + 1)).mul_mem_right _ ((J ^ (m + 1)).mul_mem_left _ hdk)
      have ha : PowerSeries.coeff 0 p₁ = 1 + PowerSeries.coeff 0 (p₁ - 1) := by
        rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_one]; ring
      have hδa : δ * PowerSeries.coeff 0 (p₁ - 1) ∈ J ^ (m + 1) := by
        rw [pow_succ]; exact Ideal.mul_mem_mul ih hp₁
      have hδ_eq : δ = -(δ * PowerSeries.coeff 0 (p₁ - 1)) +
          ∑ k ∈ Ico 2 N, algebraMap ℚ A (1 / (k.factorial : ℚ)) * (-δ) ^ k *
            PowerSeries.coeff (k - 1) p₁ := by rw [ha] at hcoeff1; linear_combination -hcoeff1
      rw [hδ_eq]; exact (J ^ (m + 1)).add_mem ((J ^ (m + 1)).neg_mem hδa) hrest
  have hδ0 : δ = 0 := by
    have hm := hδ_pow N (Nat.pos_of_ne_zero hN0); rwa [hN, Ideal.mem_bot] at hm
  refine ⟨sub_eq_zero.mp hδ0, ?_⟩
  rw [hδ0, nilpExpPole_zero (Nat.pos_of_ne_zero hN0), one_mul] at hcancel
  ext k; simpa [LaurentSeries.coeff_coe_powerSeries] using
    congrArg (fun s : LaurentSeries A ↦ s.coeff (k : ℤ)) hcancel

/-- **Strict containment / zero exclusion**: when `[Nontrivial A]` and `J ^ N = ⊥`, `0` does not
lie in the range of `ordinaryJ N` on inputs with coefficients in `J`. -/
theorem zero_notMem_range_ordinaryJ [Nontrivial A] {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) :
    ¬ ∃ t : PowerSeries A, (∀ k, PowerSeries.coeff k t ∈ J) ∧ ordinaryJ N t = 0 := by
  rintro ⟨t, ht, h0⟩
  rcases (mem_range_ordinaryJ_iff hN 0).mp ⟨t, ht, h0⟩ with ⟨τ, hτ, p, hp, hpeq⟩
  have hN0 : N ≠ 0 := fun hz ↦ by
    subst hz; have := subsingleton_of_pow_zero_eq_bot hN
    exact false_of_nontrivial_of_subsingleton A
  have hp0 : p = 0 := by
    have h := congrArg
      (fun x ↦ HahnSeries.single (-1 : ℤ) (-1 : A) * nilpExpPole N (-τ) * x) hpeq
    rw [mul_zero, invNegX_mul_nilpExpPole_cancel hN hτ hτ, sub_self,
      nilpExpPole_zero (Nat.pos_of_ne_zero hN0), one_mul] at h
    ext k; simpa [LaurentSeries.coeff_coe_powerSeries] using
      (congrArg (fun s : LaurentSeries A ↦ s.coeff (k : ℤ)) h).symm
  have h1J : (1 : A) ∈ J := by
    have := hp 0; rw [hp0, zero_sub, map_neg, PowerSeries.coeff_zero_eq_constantCoeff,
      map_one] at this
    exact neg_neg (1 : A) ▸ J.neg_mem this
  have h10 := ideal_pow_elem_eq_zero hN h1J
  simp at h10

/-- Strict containment witness: `0` lies in the unrestricted cone
`⋃_{τ ∈ J} (-X) * nilpExpPole N τ * PowerSeries A` yet misses the range of `ordinaryJ N`. -/
theorem exists_mem_cone_notMem_range_ordinaryJ [Nontrivial A] {J : Ideal A} {N : ℕ}
    (hN : J ^ N = ⊥) :
    ∃ f : LaurentSeries A,
      (∃ τ ∈ J, ∃ p : PowerSeries A,
        f = -((PowerSeries.X : PowerSeries A) : LaurentSeries A) * nilpExpPole N τ *
          (p : LaurentSeries A)) ∧
      ¬ ∃ t : PowerSeries A, (∀ k, PowerSeries.coeff k t ∈ J) ∧ ordinaryJ N t = f :=
  ⟨0, ⟨0, J.zero_mem, 0, by simp⟩, zero_notMem_range_ordinaryJ hN⟩

end OrdinaryJDef

/-! ### Concrete `[Nontrivial]` witness over `ℚ[X] / (X²)` -/

section ConcreteWitness

/-- Non-vacuity and strict-containment witness on the nontrivial dual-number `ℚ`-algebra
`R = ℚ[X] ⧸ Ideal.span {X^2}` with nilpotent ideal `J = Ideal.span {ε}`
(`J ^ 2 = ⊥`, `ε ≠ 0`). -/
private theorem exists_nontrivial_ordinaryJ_witness :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (_ : Nontrivial R) (J : Ideal R) (ε : R),
      J ^ 2 = ⊥ ∧ ε ∈ J ∧ ε ≠ 0 ∧
        ordinaryJ 2 (PowerSeries.C ε) =
          -((PowerSeries.X : PowerSeries R) : LaurentSeries R) * nilpExpPole 2 ε ∧
        ¬ ∃ t : PowerSeries R, (∀ k, PowerSeries.coeff k t ∈ J) ∧ ordinaryJ 2 t = 0 := by
  let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X ^ 2}
  let R := Polynomial ℚ ⧸ I
  have h1not : (1 : Polynomial ℚ) ∉ I := by
    rw [Ideal.mem_span_singleton]; rintro ⟨q, hq⟩
    by_cases hq0 : q = 0
    · simp [hq0] at hq
    · have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_one, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
        hq0, Polynomial.natDegree_X_pow] at hdeg; omega
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ h1not (h ▸ Submodule.mem_top)
  let mk : Polynomial ℚ →+* R := Ideal.Quotient.mk I
  let ε : R := mk Polynomial.X; let J : Ideal R := Ideal.span {ε}
  have hε_ne : ε ≠ 0 := fun h0 ↦ by
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem; rcases hmem with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · simp [hq0] at hq
    · have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
        hq0, Polynomial.natDegree_X_pow] at hdeg; omega
  have hJ2 : J ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    change (mk Polynomial.X) ^ 2 = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨R, inferInstance, inferInstance, inferInstance, J, ε, hJ2,
    Ideal.subset_span (Set.mem_singleton _), hε_ne,
    ordinaryJ_C hJ2 (Ideal.subset_span (Set.mem_singleton _)), zero_notMem_range_ordinaryJ hJ2⟩

end ConcreteWitness

end PaperLib.AlgebraicGeometry
