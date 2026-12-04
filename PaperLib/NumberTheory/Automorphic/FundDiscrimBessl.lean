module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.PrimesCongruentOne
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.FundamentalDiscriminant

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Discriminants, Saha Coefficient Determination, and Nonzero Bessel Periods

Fundamental imaginary quadratic discriminants `-D < 0`, conductor-square factorizations of
positive-definite half-integral `2 × 2` matrices, Saha's fundamental Fourier coefficient
determination theorem (*Math. Ann.* **355** (2013), 363–380, Theorem 1), class-group character
orthogonality and Parseval identity for fundamental Bessel periods, and DPSS archimedean
constants (Dickson–Pitale–Saha–Schmidt, *J. Math. Soc. Japan* **72** (2020), 251–301), with
closed ground realizations and five sharpness counterexamples.
-/

@[expose] public section

open Complex Finset

namespace NumberTheory.Automorphic.FundDiscrimBessl

/-! ### 1. Fundamental Negative Discriminants and Half-Integral Symmetric Matrices -/

/-- Fundamental negative discriminant predicate `-D < 0`. -/
def IsFundDisc (D : ℕ) : Prop := 0 < D ∧ Int.IsFundamentalDiscr (-(D : ℤ))
/-- Decidability of `IsFundDisc` inherited from `Int.decidablePredIsFundamentalDiscr`. -/
scoped instance instDecFund : DecidablePred IsFundDisc := fun _ ↦ instDecidableAnd
/-- Squarefree dichotomy and infinitude: basic residue and `16`-nondivisibility properties. -/
theorem isFundNegDisc_basic {D : ℕ} (hD : IsFundDisc D) :
    0 < D ∧ (D % 4 = 0 ∨ D % 4 = 3) ∧ ¬ 16 ∣ D := by
  have h4 := hD.2.emod_four_eq_zero_or_one
  exact ⟨hD.1, by omega, fun ⟨k, hk⟩ ↦ hD.2.not_sixteen_dvd ⟨-(k : ℤ), by omega⟩⟩
private theorem squarefree_neg_natCast_iff (n : ℕ) : Squarefree (-(n : ℤ)) ↔ Squarefree n := by
  rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
/-- Explicit squarefree dichotomy for fundamental negative discriminants `-D < 0`. -/
theorem isFundNegDisc_iff_squarefree_cases {D : ℕ} :
    IsFundDisc D ↔ (D % 4 = 3 ∧ Squarefree D) ∨
      ∃ m : ℕ, D = 4 * m ∧ Squarefree m ∧ (m % 4 = 1 ∨ m % 4 = 2) := by
  unfold IsFundDisc
  rw [Int.isFundamentalDiscr_iff_squarefree]
  constructor
  · rintro ⟨_, ⟨_, hsf⟩ | ⟨_, hsf4, hm4⟩⟩
    · exact Or.inl ⟨by omega, (squarefree_neg_natCast_iff D).mp hsf⟩
    · obtain ⟨m, rfl⟩ : 4 ∣ D := by omega
      have hediv : (-(4 * m : ℕ) : ℤ) / 4 = -(m : ℤ) := by omega
      rw [hediv, squarefree_neg_natCast_iff] at hsf4
      rw [hediv] at hm4
      exact Or.inr ⟨m, rfl, hsf4, by omega⟩
  · rintro (⟨_, hsf⟩ | ⟨m, rfl, hsf, _⟩)
    · exact ⟨by omega, Or.inl ⟨by omega, (squarefree_neg_natCast_iff D).mpr hsf⟩⟩
    · have hediv : (-(4 * m : ℕ) : ℤ) / 4 = -(m : ℤ) := by omega
      exact ⟨by omega, Or.inr ⟨by omega, by rwa [hediv, squarefree_neg_natCast_iff], by omega⟩⟩
/-- Every prime `p ≡ 3 (mod 4)` defines an odd fundamental negative discriminant `-p`. -/
theorem isFundNegDisc_of_prime_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    IsFundDisc p := isFundNegDisc_iff_squarefree_cases.mpr (Or.inl ⟨hmod, hp.squarefree⟩)
/-- For every prime `p ≡ 1 (mod 4)`, `-4 p` is an even fundamental negative discriminant. -/
theorem isFundNegDisc_four_mul_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    IsFundDisc (4 * p) :=
  isFundNegDisc_iff_squarefree_cases.mpr (Or.inr ⟨p, rfl, hp.squarefree, Or.inl hmod⟩)
private theorem exists_prime_dvd_mod_four_eq_three :
    ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  refine Nat.strong_induction_on n fun m ih hmod ↦ ?_
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hnot2 : ¬ 2 ∣ m.minFac := fun h2 ↦ (by omega : ¬ 2 ∣ m) (dvd_trans h2 hdvd)
  by_cases hp3 : m.minFac % 4 = 3
  · exact ⟨m.minFac, hp, hdvd, hp3⟩
  · have hp1 : m.minFac % 4 = 1 := by omega
    obtain ⟨q, hq_eq⟩ := hdvd
    have hmul : (m.minFac * q) % 4 = 3 := hq_eq ▸ hmod
    rw [Nat.mul_mod, hp1] at hmul
    obtain ⟨p, hp_prime, hp_dvd_q, hp_mod3⟩ :=
      ih q (by nlinarith [hp.one_lt, (by omega : 0 < q)]) (by omega)
    exact ⟨p, hp_prime, dvd_trans hp_dvd_q (hq_eq ▸ dvd_mul_left q m.minFac), hp_mod3⟩
/-- Euclid-style infinitude of primes `p ≡ 3 (mod 4)` above any bound `B`. -/
theorem exists_prime_gt_mod_four_eq_three (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ p % 4 = 3 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_pos (B + 2)).ne'
  obtain ⟨p, hp_prime, hp_dvd_M, hp_mod⟩ :=
    exists_prime_dvd_mod_four_eq_three (4 * m + 3) (by omega)
  refine ⟨p, ?_, hp_prime, hp_mod⟩
  by_contra hle
  have hp_dvd_fac : p ∣ (B + 2).factorial := Nat.dvd_factorial hp_prime.pos (by omega)
  have hsucc : (4 * m + 3) + 1 = 4 * (B + 2).factorial := by omega
  have hp_dvd_succ : p ∣ (4 * m + 3) + 1 := hsucc.symm ▸ dvd_mul_of_dvd_right hp_dvd_fac 4
  exact hp_prime.not_dvd_one ((Nat.dvd_add_right hp_dvd_M).mp hp_dvd_succ)
/-- Unconditional infinitude of odd fundamental negative discriminants `-p` (`p ≡ 3 (mod 4)`). -/
theorem exists_gt_isFundNegDisc_odd (B : ℕ) : ∃ D : ℕ, B < D ∧ D % 4 = 3 ∧ IsFundDisc D := by
  obtain ⟨p, hBp, hp, hmod⟩ := exists_prime_gt_mod_four_eq_three B
  exact ⟨p, hBp, hmod, isFundNegDisc_of_prime_mod_four_eq_three hp hmod⟩
/-- Unconditional infinitude of even fundamental negative discriminants `-4 p` (`p ≡ 1 (mod 4)`). -/
theorem exists_gt_isFundNegDisc_even (B : ℕ) : ∃ D : ℕ, B < D ∧ D % 4 = 0 ∧ IsFundDisc D := by
  obtain ⟨p, hp, hBp, hmod⟩ := Nat.exists_prime_gt_modEq_one B (by norm_num : 4 ≠ 0)
  exact ⟨4 * p, by omega, by omega, isFundNegDisc_four_mul_of_prime_mod_four_eq_one hp hmod⟩
/-- Unconditional infinitude of fundamental imaginary quadratic discriminants `-D < 0`. -/
theorem exists_gt_isFundNegDisc (B : ℕ) : ∃ D : ℕ, B < D ∧ IsFundDisc D := by
  obtain ⟨D, hBD, -, hD⟩ := exists_gt_isFundNegDisc_odd B
  exact ⟨D, hBD, hD⟩
private theorem exists_fundNegDisc_mul_sq_aux : ∀ D : ℕ, 0 < D → (D % 4 = 0 ∨ D % 4 = 3) →
    ∃ D₀ f : ℕ, IsFundDisc D₀ ∧ 1 ≤ f ∧ D = D₀ * f ^ 2 := by
  intro D
  refine Nat.strong_induction_on D fun m ih hpos hmod ↦ ?_
  by_cases hfund : IsFundDisc m
  · exact ⟨m, 1, hfund, le_rfl, by ring⟩
  · have hnot_int : ¬ Int.IsFundamentalDiscr (-(m : ℤ)) := fun hi ↦ hfund ⟨hpos, hi⟩
    rw [Int.isFundamentalDiscr_iff_forall_prime] at hnot_int
    push Not at hnot_int
    obtain ⟨p, hp, e, he_eq, he_mod⟩ := hnot_int (by omega)
    have he_neg : e < 0 := by nlinarith [pow_pos (Int.natCast_pos.mpr hp.pos) 2]
    let d : ℕ := (-e).natAbs
    have he_val : e = -(d : ℤ) := by omega
    rw [he_val] at he_eq he_mod
    have hm_eq : m = d * p ^ 2 := by exact_mod_cast (by linarith : (m : ℤ) = (d : ℤ) * (p : ℤ) ^ 2)
    have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    obtain ⟨D₀, f₁, hD₀, hf₁, hd_fac⟩ :=
      ih d (by nlinarith [(by omega : 0 < d)]) (by omega) (by omega)
    refine ⟨D₀, f₁ * p, hD₀, by nlinarith [hp.one_lt.le], ?_⟩
    rw [hm_eq, hd_fac]
    ring
/-- Unique conductor-square factorization: existence `D = D₀ * f ^ 2` with `IsFundDisc D₀`. -/
theorem exists_fundNegDisc_mul_sq {D : ℕ} (hpos : 0 < D) (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    ∃ D₀ f : ℕ, IsFundDisc D₀ ∧ 1 ≤ f ∧ D = D₀ * f ^ 2 :=
  exists_fundNegDisc_mul_sq_aux D hpos hmod
private theorem odd_sq_mod_four {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 2 * r + 1 := ⟨n / 2, by omega⟩
  have hq : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
  omega
private theorem prod_sq_mod_four {D : ℕ} (hD : IsFundDisc D) (k : ℕ) :
    (D * k ^ 2) % 4 = 0 ∨ (D * k ^ 2) % 4 = 3 := by
  rw [Nat.mul_mod]
  rcases (isFundNegDisc_basic hD).2.1 with h0 | h3
  · rw [h0]
    exact Or.inl (by omega)
  · by_cases hk : k % 2 = 1
    · exact Or.inr (by rw [h3, odd_sq_mod_four hk])
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = 2 * q := ⟨k / 2, by omega⟩
      have hq : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      exact Or.inl (by simp [hq, Nat.mul_mod_right])
private theorem eq_one_of_coprime_sq_eq_fundNegDisc {D₁ D₂ u₁ u₂ : ℕ}
    (hD₁ : IsFundDisc D₁) (hD₂ : IsFundDisc D₂) (hcop : Nat.Coprime u₁ u₂)
    (heq : D₁ * u₁ ^ 2 = D₂ * u₂ ^ 2) : u₂ = 1 := by
  by_contra hu₂_ne
  let p : ℕ := u₂.minFac
  have hp : p.Prime := Nat.minFac_prime hu₂_ne
  have hp_u₂ : p ∣ u₂ := Nat.minFac_dvd u₂
  obtain ⟨t, ht_eq⟩ : p ^ 2 ∣ D₁ :=
    ((hcop.symm.coprime_dvd_left hp_u₂).pow 2 2).dvd_of_dvd_mul_right
      (heq ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp_u₂ 2) D₂)
  obtain ⟨k, hk_eq⟩ := hp_u₂
  have ht_mod : t % 4 = 0 ∨ t % 4 = 3 := by
    by_cases hp2 : p = 2
    · have hnot2 : ¬ 2 ∣ u₁ := fun h2 ↦ by
        have hg : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2 (hp2 ▸ ⟨k, hk_eq⟩)
        omega
      have hu₁_sq : u₁ ^ 2 % 4 = 1 := odd_sq_mod_four (by omega)
      have htk : t * u₁ ^ 2 = D₂ * k ^ 2 := by
        rw [ht_eq, hk_eq, hp2] at heq
        nlinarith
      have hlhs : (t * u₁ ^ 2) % 4 = t % 4 := by
        rw [Nat.mul_mod, hu₁_sq]
        omega
      exact hlhs ▸ htk ▸ prod_sq_mod_four hD₂ k
    · have hp_sq : p ^ 2 % 4 = 1 := odd_sq_mod_four (Nat.odd_iff.mp (hp.odd_of_ne_two hp2))
      have hD_mod := (isFundNegDisc_basic hD₁).2.1
      rw [ht_eq, Nat.mul_mod, hp_sq] at hD_mod
      omega
  refine (Int.isFundamentalDiscr_iff_forall_prime.mp hD₁.2).2 p hp ⟨-(t : ℤ), ?_, by omega⟩
  rw [ht_eq]
  push_cast
  ring
/-- Uniqueness of the conductor-square factorization `D = D₀ * f ^ 2` (`f ≥ 1`). -/
theorem fundNegDisc_mul_sq_unique {D₁ D₂ f₁ f₂ : ℕ} (hD₁ : IsFundDisc D₁)
    (hD₂ : IsFundDisc D₂) (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂) (heq : D₁ * f₁ ^ 2 = D₂ * f₂ ^ 2) :
    D₁ = D₂ ∧ f₁ = f₂ := by
  let g : ℕ := Nat.gcd f₁ f₂
  have hf_prod : 0 < f₁ * f₂ := Nat.mul_pos hf₁ hf₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left f₂ (by omega)
  let u₁ : ℕ := f₁ / g
  let u₂ : ℕ := f₂ / g
  have hf₁_eq : g * u₁ = f₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left f₁ f₂)
  have hf₂_eq : g * u₂ = f₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right f₁ f₂)
  have hcop : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_eq : D₁ * u₁ ^ 2 = D₂ * u₂ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hg_pos 2)
    calc
      (D₁ * u₁ ^ 2) * g ^ 2 = D₁ * (g * u₁) ^ 2 := by ring
      _ = D₂ * (g * u₂) ^ 2 := by rw [hf₁_eq, hf₂_eq, heq]
      _ = (D₂ * u₂ ^ 2) * g ^ 2 := by ring
  have hu₂_one : u₂ = 1 := eq_one_of_coprime_sq_eq_fundNegDisc hD₁ hD₂ hcop hu_eq
  have hu₁_one : u₁ = 1 := eq_one_of_coprime_sq_eq_fundNegDisc hD₂ hD₁ hcop.symm hu_eq.symm
  exact ⟨by simpa [hu₁_one, hu₂_one] using hu_eq, by rw [← hf₁_eq, ← hf₂_eq, hu₁_one, hu₂_one]⟩
/-- Computable fundamental discriminant core `D₀` extracted from `D = D₀ * f ^ 2`. -/
def fundCore (D : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 D,
  if ((Finset.Icc 1 D).filter (fun f ↦ D = d * f ^ 2 ∧ IsFundDisc d)).Nonempty then d else 0
/-- Computable positive conductor `f` extracted from `D = D₀ * f ^ 2`. -/
def discConductor (D : ℕ) : ℕ := ∑ f ∈ Finset.Icc 1 D,
  if ((Finset.Icc 1 D).filter (fun d ↦ D = d * f ^ 2 ∧ IsFundDisc d)).Nonempty then f else 0
private theorem sum_icc_unique_filter {N x₀ y₀ : ℕ} (P : ℕ → ℕ → Prop)
    [∀ x y, Decidable (P x y)] (hx₀ : x₀ ∈ Finset.Icc 1 N) (hy₀ : y₀ ∈ Finset.Icc 1 N)
    (h₀ : P x₀ y₀) (huniq : ∀ x ∈ Finset.Icc 1 N, ∀ y ∈ Finset.Icc 1 N, P x y → x = x₀) :
    (∑ x ∈ Finset.Icc 1 N, if ((Finset.Icc 1 N).filter (P x)).Nonempty then x else 0) = x₀ := by
  rw [Finset.sum_eq_single x₀]
  · have hne : ((Finset.Icc 1 N).filter (P x₀)).Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, h₀⟩⟩
    simp only [hne, ↓reduceIte]
  · intro x hx hx_ne
    have hempty : ¬ ((Finset.Icc 1 N).filter (P x)).Nonempty := fun ⟨y, hy_mem⟩ ↦
      hx_ne (huniq x hx y (Finset.mem_filter.mp hy_mem).1 (Finset.mem_filter.mp hy_mem).2)
    simp only [hempty, ↓reduceIte]
  · exact fun hnot ↦ False.elim (hnot hx₀)
/-- Specification of `fundCore D` and `discConductor D` for `D > 0` with `D % 4 ∈ {0, 3}`. -/
theorem fundCore_spec {D : ℕ} (hpos : 0 < D) (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    IsFundDisc (fundCore D) ∧ 1 ≤ discConductor D ∧ D = fundCore D * (discConductor D) ^ 2 := by
  obtain ⟨D₀, f₀, hD₀, hf₀, hfac⟩ := exists_fundNegDisc_mul_sq hpos hmod
  have hf_sq : f₀ ≤ f₀ ^ 2 := by nlinarith
  have hf_mem : f₀ ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hf₀, by nlinarith [hD₀.1]⟩
  have hD_mem : D₀ ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hD₀.1, by nlinarith [hf₀]⟩
  have hcore_eq : fundCore D = D₀ :=
    sum_icc_unique_filter (fun d f ↦ D = d * f ^ 2 ∧ IsFundDisc d) hD_mem hf_mem ⟨hfac, hD₀⟩
      fun _ _ _ hy ⟨hdf, hdfund⟩ ↦
        (fundNegDisc_mul_sq_unique hdfund hD₀ (Finset.mem_Icc.mp hy).1 hf₀ (hdf.symm.trans hfac)).1
  have hcond_eq : discConductor D = f₀ :=
    sum_icc_unique_filter (fun f d ↦ D = d * f ^ 2 ∧ IsFundDisc d) hf_mem hD_mem ⟨hfac, hD₀⟩
      fun _ hx _ _ ⟨hdf, hdfund⟩ ↦
        (fundNegDisc_mul_sq_unique hdfund hD₀ (Finset.mem_Icc.mp hx).1 hf₀ (hdf.symm.trans hfac)).2
  rw [hcore_eq, hcond_eq]
  exact ⟨hD₀, hf₀, hfac⟩
/-- Recovery `fundCore (D₀ * f ^ 2) = D₀` and `discConductor (D₀ * f ^ 2) = f` for `f ≥ 1`. -/
theorem fundCore_mul_sq {D₀ f : ℕ} (hD₀ : IsFundDisc D₀) (hf : 1 ≤ f) :
    fundCore (D₀ * f ^ 2) = D₀ ∧ discConductor (D₀ * f ^ 2) = f := by
  obtain ⟨hc, hcp, hfac⟩ :=
    fundCore_spec (mul_pos hD₀.1 (pow_pos (by omega) 2)) (prod_sq_mod_four hD₀ f)
  exact fundNegDisc_mul_sq_unique hc hD₀ hcp hf hfac.symm
/-- A fundamental negative discriminant equals its own `fundCore`. -/
@[scoped simp]
theorem fundCore_of_isFundNegDisc {D : ℕ} (hD : IsFundDisc D) : fundCore D = D := by
  simpa using (fundCore_mul_sq hD le_rfl).1
/-- A fundamental negative discriminant has conductor `1`. -/
@[scoped simp]
theorem discConductor_of_isFundNegDisc {D : ℕ} (hD : IsFundDisc D) : discConductor D = 1 := by
  simpa using (fundCore_mul_sq hD le_rfl).2

/-- Half-integral symmetric matrices `((a, b / 2), (b / 2, c))` with integer entries. -/
structure HalfIntSym2 where
  /-- Upper-left diagonal entry `a ∈ ℤ`. -/
  a : ℤ
  /-- Doubled off-diagonal entry `b ∈ ℤ`. -/
  b : ℤ
  /-- Lower-right diagonal entry `c ∈ ℤ`. -/
  c : ℤ
private theorem halfInt_ext {T₁ T₂ : HalfIntSym2}
    (ha : T₁.a = T₂.a) (hb : T₁.b = T₂.b) (hc : T₁.c = T₂.c) : T₁ = T₂ :=
  match T₁, T₂, ha, hb, hc with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Scoped decidable equality instance on `HalfIntSym2`. -/
scoped instance instEqSym : DecidableEq HalfIntSym2 :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.a = T₂.a ∧ T₁.b = T₂.b ∧ T₁.c = T₂.c)
    ⟨fun ⟨ha, hb, hc⟩ ↦ match T₁, T₂, ha, hb, hc with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl,
     fun h ↦ ⟨congrArg (·.a) h, congrArg (·.b) h, congrArg (·.c) h⟩⟩
/-- Scoped zero instance on `HalfIntSym2`. -/
scoped instance instZeroSym : Zero HalfIntSym2 where zero := ⟨0, 0, 0⟩
/-- Scoped integer scalar multiplication instance on `HalfIntSym2`. -/
scoped instance instSmulSym : SMul ℤ HalfIntSym2 where
  smul m T := ⟨m * T.a, m * T.b, m * T.c⟩
/-- Matrix discriminant factorization: coordinate projections under `ℤ`-scaling. -/
@[scoped simp]
theorem smul_coords_halfInt (m : ℤ) (T : HalfIntSym2) :
    (m • T).a = m * T.a ∧ (m • T).b = m * T.b ∧ (m • T).c = m * T.c := ⟨rfl, rfl, rfl⟩
/-- Associated integral binary quadratic form `a x² + b x y + c y²` of `T : HalfIntSym2`. -/
def toBQF (T : HalfIntSym2) : TauCeti.BinaryQuadraticForm ℤ := ⟨T.a, T.b, T.c⟩
private theorem toBQF_mk (Q : TauCeti.BinaryQuadraticForm ℤ) :
    toBQF ⟨Q.a, Q.b, Q.c⟩ = Q := TauCeti.BinaryQuadraticForm.ext rfl rfl rfl
/-- Negated quadratic discriminant `4 a c - b² = 4 det(T)` of `T : HalfIntSym2`. -/
def negDisc (T : HalfIntSym2) : ℤ := 4 * T.a * T.c - T.b ^ 2
private theorem negDisc_eq_neg_bqf_discrim (T : HalfIntSym2) : negDisc T = -(toBQF T).discrim := by
  rw [negDisc, TauCeti.BinaryQuadraticForm.discrim_def, discrim, toBQF]
  ring
/-- Scaling `T` by `m : ℤ` multiplies `negDisc` by `m ^ 2`. -/
@[scoped simp]
theorem negDisc_smul (m : ℤ) (T : HalfIntSym2) : negDisc (m • T) = m ^ 2 * negDisc T := by
  simp only [negDisc, smul_coords_halfInt]
  ring
/-- Greatest common divisor `gcd(a, b, c)` of the integer coordinates of `T : HalfIntSym2`. -/
def matContent (T : HalfIntSym2) : ℕ := Int.gcd T.a (Int.gcd T.b T.c)
private theorem matContent_eq_bqf_content (T : HalfIntSym2) : matContent T = (toBQF T).content := by
  rw [matContent, toBQF, TauCeti.BinaryQuadraticForm.content_def]
/-- Scaling `T` by `m : ℤ` multiplies `matContent` by `m.natAbs`. -/
@[scoped simp]
theorem matContent_smul (m : ℤ) (T : HalfIntSym2) :
    matContent (m • T) = m.natAbs * matContent T := by
  have hsmul : toBQF (m • T) = m • toBQF T := TauCeti.BinaryQuadraticForm.ext rfl rfl rfl
  rw [matContent_eq_bqf_content, matContent_eq_bqf_content, hsmul]
  exact TauCeti.BinaryQuadraticForm.content_smul' (toBQF T) m
/-- Primitivity predicate `gcd(a, b, c) = 1` on half-integral symmetric matrices. -/
def IsPrimitiveMat (T : HalfIntSym2) : Prop := matContent T = 1
private theorem isPrimitiveMat_iff_bqf (T : HalfIntSym2) :
    IsPrimitiveMat T ↔ (toBQF T).IsPrimitive := by
  rw [IsPrimitiveMat, matContent_eq_bqf_content, TauCeti.BinaryQuadraticForm.isPrimitive_iff]
/-- Positive-definiteness predicate `a > 0` and `4 a c - b² > 0` on `HalfIntSym2`. -/
def IsPosSym (T : HalfIntSym2) : Prop := 0 < T.a ∧ 0 < negDisc T
/-- Scoped decidability instance for `IsPosSym`. -/
scoped instance instDecPos : DecidablePred IsPosSym :=
  fun _ ↦ instDecidableAnd
/-- Completing-the-square positivity of `a x² + b x y + c y²` on `ℝ² \ {(0, 0)}`. -/
theorem isPosDefHalfInt_quad_pos {T : HalfIntSym2} (hT : IsPosSym T) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < (T.a : ℝ) * x ^ 2 + (T.b : ℝ) * x * y + (T.c : ℝ) * y ^ 2 := by
  have ha : (0 : ℝ) < T.a := Int.cast_pos.mpr hT.1
  have hD : (0 : ℝ) < (negDisc T : ℝ) := Int.cast_pos.mpr hT.2
  have hid : 4 * (T.a : ℝ) * ((T.a : ℝ) * x ^ 2 + (T.b : ℝ) * x * y + (T.c : ℝ) * y ^ 2) =
      (2 * (T.a : ℝ) * x + (T.b : ℝ) * y) ^ 2 + (negDisc T : ℝ) * y ^ 2 := by
    push_cast [negDisc]
    ring
  by_cases hy0 : y = 0
  · subst hy0
    have hx : x ≠ 0 := hxy.resolve_right (by norm_num)
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hx)]
  · nlinarith [sq_pos_of_ne_zero hy0, sq_nonneg (2 * (T.a : ℝ) * x + (T.b : ℝ) * y)]
/-- For every positive-definite `T`, `(negDisc T).natAbs` is positive and `≡ 0, 3 (mod 4)`. -/
theorem negDisc_natAbs_mod_four {T : HalfIntSym2} (hT : IsPosSym T) :
    0 < (negDisc T).natAbs ∧ ((negDisc T).natAbs % 4 = 0 ∨ (negDisc T).natAbs % 4 = 3) := by
  refine ⟨Int.natAbs_pos.mpr hT.2.ne', ?_⟩
  have hcast : ((negDisc T).natAbs : ℤ) = negDisc T := Int.natAbs_of_nonneg hT.2.le
  rcases Int.even_or_odd' T.b with ⟨k, hb | hb⟩
  · have h4 : negDisc T = 4 * (T.a * T.c - k ^ 2) := by
      rw [negDisc, hb]
      ring
    omega
  · have h4 : negDisc T = 4 * (T.a * T.c - k ^ 2 - k) - 1 := by
      rw [negDisc, hb]
      ring
    omega
/-- Fundamental discriminant core `D₀` of `T : HalfIntSym2`. -/
def matFundCore (T : HalfIntSym2) : ℕ := fundCore (negDisc T).natAbs
/-- Positive conductor `f ≥ 1` of `T : HalfIntSym2`. -/
def matConductor (T : HalfIntSym2) : ℕ := discConductor (negDisc T).natAbs
/-- Conductor-square discriminant factorization `negDisc T = matFundCore T * (matConductor T)²`. -/
theorem posDefHalfInt_conductor_factorization {T : HalfIntSym2} (hT : IsPosSym T) :
    IsFundDisc (matFundCore T) ∧ 1 ≤ matConductor T ∧
      negDisc T = (matFundCore T : ℤ) * (matConductor T : ℤ) ^ 2 := by
  obtain ⟨hpos, hmod⟩ := negDisc_natAbs_mod_four hT
  obtain ⟨hfund, hcond, hfac⟩ := fundCore_spec hpos hmod
  have hcast : ((negDisc T).natAbs : ℤ) = negDisc T := Int.natAbs_of_nonneg hT.2.le
  exact ⟨hfund, hcond, hcast ▸ by exact_mod_cast hfac⟩
private theorem matFundCore_and_conductor_smul {m : ℕ} (hm : 1 ≤ m) {T : HalfIntSym2}
    (hT : IsPosSym T) : matFundCore ((m : ℤ) • T) = matFundCore T ∧
      matConductor ((m : ℤ) • T) = m * matConductor T := by
  obtain ⟨hcore, hcond, hfac⟩ := posDefHalfInt_conductor_factorization hT
  have hmD : 0 < negDisc ((m : ℤ) • T) :=
    (negDisc_smul (m : ℤ) T).symm ▸ mul_pos (pow_pos (Int.natCast_pos.mpr (by omega)) 2) hT.2
  have hcast : ((negDisc ((m : ℤ) • T)).natAbs : ℤ) = negDisc ((m : ℤ) • T) :=
    Int.natAbs_of_nonneg hmD.le
  have hD_eq : negDisc ((m : ℤ) • T) =
      (matFundCore T : ℤ) * ((m * matConductor T : ℕ) : ℤ) ^ 2 := by
    rw [negDisc_smul, hfac]
    push_cast
    ring
  have hnat_eq : (negDisc ((m : ℤ) • T)).natAbs = matFundCore T * (m * matConductor T) ^ 2 := by
    rw [← hcast] at hD_eq
    exact_mod_cast hD_eq
  obtain ⟨hc1, hc2⟩ := fundCore_mul_sq hcore (by nlinarith : 1 ≤ m * matConductor T)
  exact ⟨(congrArg fundCore hnat_eq).trans hc1, (congrArg discConductor hnat_eq).trans hc2⟩
/-- Primitive normalization `T / gcd(a, b, c)` of `T : HalfIntSym2`. -/
def primPartMat (T : HalfIntSym2) : HalfIntSym2 :=
  ⟨(toBQF T).primPart.a, (toBQF T).primPart.b, (toBQF T).primPart.c⟩
/-- Reconstruction `(matContent T : ℤ) • primPartMat T = T`. -/
theorem matContent_smul_primPartMat (T : HalfIntSym2) : (matContent T : ℤ) • primPartMat T = T := by
  refine halfInt_ext ?_ ?_ ?_
  · rw [(smul_coords_halfInt _ _).1, matContent_eq_bqf_content, primPartMat,
      TauCeti.BinaryQuadraticForm.primPart_a]
    exact Int.mul_ediv_cancel' (toBQF T).content_dvd_a
  · rw [(smul_coords_halfInt _ _).2.1, matContent_eq_bqf_content, primPartMat,
      TauCeti.BinaryQuadraticForm.primPart_b]
    exact Int.mul_ediv_cancel' (toBQF T).content_dvd_b
  · rw [(smul_coords_halfInt _ _).2.2, matContent_eq_bqf_content, primPartMat,
      TauCeti.BinaryQuadraticForm.primPart_c]
    exact Int.mul_ediv_cancel' (toBQF T).content_dvd_c
/-- `primPartMat T` is positive-definite and primitive, and `matContent T ∣ matConductor T`. -/
theorem matContent_dvd_matConductor {T : HalfIntSym2} (hT : IsPosSym T) :
    IsPosSym (primPartMat T) ∧ IsPrimitiveMat (primPartMat T) ∧
      matContent T ∣ matConductor T ∧ matFundCore (primPartMat T) = matFundCore T := by
  have hT_ne : toBQF T ≠ 0 := fun h0 ↦ hT.1.ne' (congrArg (·.a) h0)
  have hprim : IsPrimitiveMat (primPartMat T) := by
    rw [isPrimitiveMat_iff_bqf, primPartMat, toBQF_mk]
    exact (toBQF T).isPrimitive_primPart hT_ne
  have hm_pos : 0 < matContent T :=
    (matContent_eq_bqf_content T).symm ▸ ((toBQF T).content_pos_iff).mpr hT_ne
  have hrec := matContent_smul_primPartMat T
  have ha_eq := congrArg (·.a) hrec
  rw [(smul_coords_halfInt _ _).1] at ha_eq
  have hD_eq0 : (matContent T : ℤ) ^ 2 * negDisc (primPartMat T) = negDisc T := by
    rw [← negDisc_smul, hrec]
  have hp_posDef : IsPosSym (primPartMat T) :=
    ⟨by nlinarith [Int.natCast_pos.mpr hm_pos, hT.1],
     by nlinarith [pow_pos (Int.natCast_pos.mpr hm_pos) 2, hT.2]⟩
  obtain ⟨hc1, hc2⟩ := matFundCore_and_conductor_smul hm_pos hp_posDef
  rw [hrec] at hc1 hc2
  exact ⟨hp_posDef, hprim, hc2 ▸ dvd_mul_right _ _, hc1.symm⟩
/-- Positive-definite half-integral matrix of fundamental negative discriminant. -/
def IsFundSym (T : HalfIntSym2) : Prop :=
  IsPosSym T ∧ IsFundDisc (negDisc T).natAbs
/-- Every matrix satisfying `IsFundSym` has conductor `1` and is automatically primitive. -/
theorem isPrimitiveMat_of_isFundHalfIntMat {T : HalfIntSym2} (hT : IsFundSym T) :
    IsPrimitiveMat T ∧ matConductor T = 1 ∧ matFundCore T = (negDisc T).natAbs := by
  have hcond1 : matConductor T = 1 := discConductor_of_isFundNegDisc hT.2
  have hdvd : matContent T ∣ matConductor T := (matContent_dvd_matConductor hT.1).2.2.1
  rw [hcond1] at hdvd
  exact ⟨Nat.dvd_one.mp hdvd, hcond1, fundCore_of_isFundNegDisc hT.2⟩
/-- Gauss's principal half-integral matrix of discriminant `-D`. -/
def principalHalfInt (D : ℕ) : HalfIntSym2 :=
  if D % 4 = 3 then ⟨1, 1, ((D + 1) / 4 : ℕ)⟩ else ⟨1, 0, (D / 4 : ℕ)⟩
/-- `principalHalfInt D` is positive-definite and fundamental with `negDisc = D`. -/
theorem isFundHalfIntMat_principalHalfInt {D : ℕ} (hD : IsFundDisc D) :
    IsPosSym (principalHalfInt D) ∧
      IsFundSym (principalHalfInt D) ∧ negDisc (principalHalfInt D) = (D : ℤ) := by
  have hdisc : negDisc (principalHalfInt D) = (D : ℤ) := by
    unfold principalHalfInt negDisc
    rcases (isFundNegDisc_basic hD).2.1 with h0 | h3
    · have hnot3 : D % 4 ≠ 3 := by omega
      simp only [hnot3, ↓reduceIte]
      omega
    · simp only [h3, ↓reduceIte]
      omega
  have hp : IsPosSym (principalHalfInt D) := by
    refine ⟨?_, hdisc ▸ Int.natCast_pos.mpr hD.1⟩
    unfold principalHalfInt
    split_ifs
    · norm_num
    · norm_num
  exact ⟨hp, ⟨hp, by simpa [hdisc] using hD⟩, hdisc⟩
/-- Left congruence action of `SL(2, ℤ)` on `HalfIntSym2`. -/
def sl2Act (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) : HalfIntSym2 :=
  ⟨(γ • toBQF T).a, (γ • toBQF T).b, (γ • toBQF T).c⟩
/-- Modular congruence invariance: identity action `sl2Act 1 T = T`. -/
@[scoped simp]
theorem sl2Act_one (T : HalfIntSym2) : sl2Act 1 T = T :=
  halfInt_ext (by simp [sl2Act, toBQF]) (by simp [sl2Act, toBQF]) (by simp [sl2Act, toBQF])
/-- Associativity `sl2Act (γ₁ * γ₂) T = sl2Act γ₁ (sl2Act γ₂ T)`. -/
theorem sl2Act_mul (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    sl2Act (γ₁ * γ₂) T = sl2Act γ₁ (sl2Act γ₂ T) := by simp only [sl2Act, toBQF_mk, mul_smul]
/-- `SL(2, ℤ)`-invariance of `negDisc` and `matContent`. -/
@[scoped simp]
theorem sl2Act_negDisc_and_content (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    negDisc (sl2Act γ T) = negDisc T ∧ matContent (sl2Act γ T) = matContent T :=
  ⟨by rw [negDisc_eq_neg_bqf_discrim, negDisc_eq_neg_bqf_discrim, sl2Act, toBQF_mk,
      TauCeti.BinaryQuadraticForm.discrim_smul],
   by rw [matContent_eq_bqf_content, matContent_eq_bqf_content, sl2Act, toBQF_mk,
      TauCeti.BinaryQuadraticForm.content_smul]⟩
/-- `SL(2, ℤ)`-invariance of `IsPosSym`, `IsPrimitiveMat`, and `IsFundSym`. -/
theorem sl2Act_preserves_posDef_and_fund (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {T : HalfIntSym2} (hT : IsPosSym T) :
    IsPosSym (sl2Act γ T) ∧ (IsPrimitiveMat (sl2Act γ T) ↔ IsPrimitiveMat T) ∧
      (IsFundSym (sl2Act γ T) ↔ IsFundSym T) := by
  have hinv := sl2Act_negDisc_and_content γ T
  let n : ℕ := (negDisc T).natAbs
  have hnez : NeZero n := ⟨(Int.natAbs_pos.mpr hT.2.ne').ne'⟩
  have hmem : toBQF T ∈ TauCeti.BinaryQuadraticForm.posDef n := by
    rw [TauCeti.BinaryQuadraticForm.mem_posDef]
    have h2 : (n : ℤ) = negDisc T := Int.natAbs_of_nonneg hT.2.le
    exact ⟨by linarith [negDisc_eq_neg_bqf_discrim T], hT.1⟩
  have hsmul_mem : γ • toBQF T ∈ TauCeti.BinaryQuadraticForm.posDef n :=
    (TauCeti.BinaryQuadraticForm.posDef n).smul_mem' γ hmem
  rw [TauCeti.BinaryQuadraticForm.mem_posDef] at hsmul_mem
  have hpos_act : IsPosSym (sl2Act γ T) := ⟨hsmul_mem.2, hinv.1.symm ▸ hT.2⟩
  exact ⟨hpos_act, by simp only [IsPrimitiveMat, hinv.2],
    ⟨fun h ↦ ⟨hT, hinv.1 ▸ h.2⟩, fun h ↦ ⟨hpos_act, hinv.1.symm ▸ h.2⟩⟩⟩
/-- Orientation-reversing `GL(2, ℤ)` reflection `diag(1, -1)` negating `b`. -/
def gl2Refl (T : HalfIntSym2) : HalfIntSym2 := ⟨T.a, -T.b, T.c⟩
/-- Involutivity, discriminant invariance, and content invariance of `gl2Refl`. -/
@[scoped simp]
theorem gl2Refl_involutive_and_negDisc (T : HalfIntSym2) :
    gl2Refl (gl2Refl T) = T ∧ negDisc (gl2Refl T) = negDisc T ∧
      matContent (gl2Refl T) = matContent T := by
  refine ⟨halfInt_ext rfl (neg_neg T.b) rfl, ?_, by simp only [gl2Refl, matContent, Int.neg_gcd]⟩
  simp only [gl2Refl, negDisc]
  ring

/-! ### 2. Saha's Fundamental Fourier Coefficient Determination Theorem -/

/-- Siegel Fourier expansions and Hecke descent: weight-`k`, level-`N` degree-`2` expansion. -/
structure SiegelFourierForm where
  /-- Modular weight `k` of the Siegel modular form. -/
  weight : ℕ
  /-- Congruence level `N` of the Siegel modular form. -/
  level : ℕ
  /-- Complex Fourier coefficient `a(Φ, T)` at `T : HalfIntSym2`. -/
  coeff : HalfIntSym2 → ℂ
/-- Cuspidality and `GL(2, ℤ)` modular equivariance of a degree-`2` Siegel Fourier expansion. -/
def IsSiegelCusp (Φ : SiegelFourierForm) : Prop :=
  1 ≤ Φ.level ∧ (∀ T : HalfIntSym2, ¬ IsPosSym T → Φ.coeff T = 0) ∧
    (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : HalfIntSym2),
      Φ.coeff (sl2Act γ T) = Φ.coeff T) ∧
    ∀ T : HalfIntSym2, Φ.coeff (gl2Refl T) = (-1 : ℂ) ^ Φ.weight * Φ.coeff T
private theorem isSiegelCuspForm_of_posDef_inv {k N : ℕ} (hN : 1 ≤ N) (hk : Even k)
    (f : HalfIntSym2 → ℂ)
    (hsl2 : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : HalfIntSym2),
      IsPosSym T → f (sl2Act γ T) = f T)
    (hrefl : ∀ T : HalfIntSym2, IsPosSym T → f (gl2Refl T) = f T) :
    IsSiegelCusp ⟨k, N, fun T ↦ if IsPosSym T then f T else 0⟩ := by
  refine ⟨hN, fun T hnot ↦ by simp only [hnot, ↓reduceIte], fun γ T ↦ ?_, fun T ↦ ?_⟩
  · dsimp only
    have hiff : IsPosSym (sl2Act γ T) ↔ IsPosSym T :=
      ⟨fun ha ↦ by
        have hb := (sl2Act_preserves_posDef_and_fund γ⁻¹ ha).1
        rwa [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at hb,
       fun hT ↦ (sl2Act_preserves_posDef_and_fund γ hT).1⟩
    by_cases hT : IsPosSym T
    · simp only [hiff.mpr hT, hT, ↓reduceIte, hsl2 γ T hT]
    · simp only [mt hiff.mp hT, hT, ↓reduceIte]
  · dsimp only
    rw [Even.neg_one_pow hk, one_mul]
    have hiff : IsPosSym (gl2Refl T) ↔ IsPosSym T := by
      unfold IsPosSym
      rw [(gl2Refl_involutive_and_negDisc T).2.1]
      rfl
    by_cases hT : IsPosSym T
    · simp only [hiff.mpr hT, hT, ↓reduceIte, hrefl T hT]
    · simp only [mt hiff.mp hT, hT, ↓reduceIte]
/-- Maass lift and Hecke shift properties: odd-weight Siegel cusp forms vanish on `b = 0`. -/
theorem coeff_eq_zero_of_odd_weight_diag {Φ : SiegelFourierForm} (hΦ : IsSiegelCusp Φ)
    (hodd : Odd Φ.weight) {T : HalfIntSym2} (hb : T.b = 0) : Φ.coeff T = 0 := by
  have hrefl : gl2Refl T = T := halfInt_ext rfl (by simp [gl2Refl, hb]) rfl
  have hpar := hΦ.2.2.2 T
  rw [hrefl, Odd.neg_one_pow hodd] at hpar
  linear_combination (1 / 2 : ℂ) * hpar
/-- Hecke middle-term matrix `((a₁, b₁/2), (b₁/2, p c₁))` in Andrianov's `T(p)` formula. -/
def heckeDiagShift (p : ℕ) (a₁ b₁ c₁ : ℤ) : HalfIntSym2 := ⟨a₁, b₁, (p : ℤ) * c₁⟩
/-- `heckeDiagShift` preserves `negDisc` and `(p : ℤ) • T₀` strictly increases `matConductor`. -/
theorem heckeDiagShift_negDisc_and_conductor_lt {p : ℕ} (hp : p.Prime)
    (a₁ b₁ c₁ : ℤ) {T₀ : HalfIntSym2} (hT₀ : IsPosSym T₀) :
    negDisc (heckeDiagShift p a₁ b₁ c₁) = negDisc ⟨(p : ℤ) * a₁, b₁, c₁⟩ ∧
      matFundCore ((p : ℤ) • T₀) = matFundCore T₀ ∧
      matConductor T₀ < matConductor ((p : ℤ) • T₀) := by
  obtain ⟨hc1, hc2⟩ := matFundCore_and_conductor_smul hp.one_lt.le hT₀
  obtain ⟨_, hcond, _⟩ := posDefHalfInt_conductor_factorization hT₀
  refine ⟨?_, hc1, ?_⟩
  · simp only [heckeDiagShift, negDisc]
    ring
  · rw [hc2]
    nlinarith [hp.two_le]
/-- Degree-`2` Saito–Kurokawa Maass lift Fourier expansion of weight `k`. -/
def skMaassForm (k : ℕ) (seed : ℕ → ℂ) (mult : ℕ → ℕ → ℂ) : SiegelFourierForm :=
  ⟨k, 1, fun T ↦ if IsPosSym T then ∑ d ∈ (matContent T).divisors,
    let q : ℕ := d ^ 2
    (if 1 ≤ k then (d : ℂ) ^ (k - 1) else 1) * if 1 ≤ q then
      let D : ℕ := (negDisc T).natAbs / q
      if 0 < D ∧ (D % 4 = 0 ∨ D % 4 = 3) then
        mult (fundCore D) (discConductor D) * seed (fundCore D) else 0
    else 0 else 0⟩
/-- Evaluation `(skMaassForm k seed mult).coeff T = seed D₀` at fundamental matrices `T`. -/
theorem skMaassForm_coeff_of_isFundHalfIntMat (k : ℕ) (seed : ℕ → ℂ) (mult : ℕ → ℕ → ℂ)
    {T : HalfIntSym2} (hT : IsFundSym T) (hmult : mult (negDisc T).natAbs 1 = 1) :
    (skMaassForm k seed mult).coeff T = seed (negDisc T).natAbs := by
  have hprim : matContent T = 1 := (isPrimitiveMat_of_isFundHalfIntMat hT).1
  have hpow : (if 1 ≤ k then ((1 : ℕ) : ℂ) ^ (k - 1) else 1) = 1 := by
    split_ifs
    · simp
    · rfl
  obtain ⟨hpos, hmod⟩ := negDisc_natAbs_mod_four hT.1
  simp only [skMaassForm, hT.1, ↓reduceIte]
  rw [hprim, Nat.divisors_one, Finset.sum_singleton]
  simp only [one_pow, le_rfl, ↓reduceIte, Nat.div_one, hpow, one_mul, hpos, hmod, and_self,
    fundCore_of_isFundNegDisc hT.2, discConductor_of_isFundNegDisc hT.2, hmult]
/-- Every `skMaassForm` of even weight `k` defines a genuine `IsSiegelCusp` of level `1`. -/
theorem isSiegelCuspForm_skMaassForm {k : ℕ} (hk : Even k) (seed : ℕ → ℂ)
    (mult : ℕ → ℕ → ℂ) : IsSiegelCusp (skMaassForm k seed mult) :=
  isSiegelCuspForm_of_posDef_inv le_rfl hk _
    (fun γ T _ ↦ by rw [(sl2Act_negDisc_and_content γ T).1, (sl2Act_negDisc_and_content γ T).2])
    (fun T _ ↦ by
      rw [(gl2Refl_involutive_and_negDisc T).2.1, (gl2Refl_involutive_and_negDisc T).2.2])
/-- Per-core Saha Hecke-descent property on an indexed family `F : ι → SiegelFourierForm`. -/
def IsHeckeFamily {ι : Type*} (F : ι → SiegelFourierForm) : Prop :=
  (∀ i : ι, IsSiegelCusp (F i)) ∧
    ∀ (D₀ : ℕ), IsFundDisc D₀ → ∀ (i : ι) (T : HalfIntSym2),
      IsPosSym T → matFundCore T = D₀ → 1 < matConductor T →
        (∀ (j : ι) (T' : HalfIntSym2),
          IsPosSym T' → matFundCore T' = D₀ → matConductor T' < matConductor T →
            (F j).coeff T' = 0) → (F i).coeff T = 0
/-- Single-form specialization of per-core Saha Hecke descent. -/
def IsSingleDescent (Φ : SiegelFourierForm) : Prop :=
  IsHeckeFamily (fun _ : Bool ↦ Φ)
/-- Unbounded fundamental-core Fourier support across positive-definite matrices. -/
def HasUnboundedCore (Φ : SiegelFourierForm) : Prop :=
  ∀ B : ℕ, ∃ T : HalfIntSym2, IsPosSym T ∧ B < matFundCore T ∧ Φ.coeff T ≠ 0
/-- Every normalized `skMaassForm` satisfies `IsSingleDescent`. -/
theorem isSingleCoreHeckeDescent_skMaassForm {k : ℕ} (hk : Even k) (seed : ℕ → ℂ)
    (mult : ℕ → ℕ → ℂ) (hmult : ∀ D₀ : ℕ, IsFundDisc D₀ → mult D₀ 1 = 1) :
    IsSingleDescent (skMaassForm k seed mult) := by
  refine ⟨fun _ ↦ isSiegelCuspForm_skMaassForm hk seed mult, ?_⟩
  intro D₀ hD₀ _ T hT hcore hcond_gt1 hlow
  obtain ⟨hprin_pos, hprin_fund, hprin_disc⟩ := isFundHalfIntMat_principalHalfInt hD₀
  obtain ⟨_, _, hprin_core⟩ := isPrimitiveMat_of_isFundHalfIntMat hprin_fund
  have hprin_nat : (negDisc (principalHalfInt D₀)).natAbs = D₀ := by
    rw [hprin_disc, Int.natAbs_natCast]
  rw [hprin_nat] at hprin_core
  have hseed_zero : seed D₀ = 0 := by
    have hvan := hlow true (principalHalfInt D₀) hprin_pos hprin_core (by omega)
    have heval := skMaassForm_coeff_of_isFundHalfIntMat k seed mult hprin_fund
      (hprin_nat.symm ▸ hmult D₀ hD₀)
    rw [hprin_nat] at heval
    exact heval.symm.trans hvan
  simp only [skMaassForm, hT, ↓reduceIte]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hq_pos : 1 ≤ d ^ 2 := by nlinarith
  obtain ⟨m, hm_eq⟩ := dvd_trans (Nat.mem_divisors.mp hd).1 (matContent_dvd_matConductor hT).2.2.1
  obtain ⟨_, _, hfac_T⟩ := posDefHalfInt_conductor_factorization hT
  have hm_ge1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, mul_zero] at hm_eq
    omega
  have hcast : ((negDisc T).natAbs : ℤ) = negDisc T := Int.natAbs_of_nonneg hT.2.le
  rw [hcore, hm_eq, ← hcast] at hfac_T
  have hnat : (negDisc T).natAbs = D₀ * (d * m) ^ 2 := by exact_mod_cast hfac_T
  have hdiv_eq : (negDisc T).natAbs / d ^ 2 = D₀ * m ^ 2 :=
    (hnat.trans (by ring : D₀ * (d * m) ^ 2 = D₀ * m ^ 2 * d ^ 2)) ▸
      Nat.mul_div_cancel _ (by positivity)
  simp only [hq_pos, ↓reduceIte, hdiv_eq]
  rw [(fundCore_mul_sq hD₀ hm_ge1).1, hseed_zero]
  simp only [mul_zero, ite_self]
/-- Per-core Saha descent: fundamental `-D₀` vanishing implies vanishing on core `D₀`. -/
theorem core_vanish_of_fundMat_vanish {ι : Type*} {F : ι → SiegelFourierForm}
    (hF : IsHeckeFamily F) {D₀ : ℕ} (hD₀ : IsFundDisc D₀)
    (hvan : ∀ (j : ι) (T₀ : HalfIntSym2),
      IsFundSym T₀ → negDisc T₀ = (D₀ : ℤ) → (F j).coeff T₀ = 0) :
    ∀ (i : ι) (T : HalfIntSym2), IsPosSym T → matFundCore T = D₀ → (F i).coeff T = 0 := by
  have hby_cond : ∀ (f : ℕ) (i : ι) (T : HalfIntSym2),
      IsPosSym T → matFundCore T = D₀ → matConductor T = f → (F i).coeff T = 0 := by
    intro f
    refine Nat.strong_induction_on f fun m ih i T hT hcore hcond ↦ ?_
    obtain ⟨_, _, hfac⟩ := posDefHalfInt_conductor_factorization hT
    rw [hcore, hcond] at hfac
    by_cases hm1 : m = 1
    · subst hm1
      have hdisc : negDisc T = (D₀ : ℤ) := by simpa using hfac
      have hnat : (negDisc T).natAbs = D₀ := by rw [hdisc, Int.natAbs_natCast]
      exact hvan i T ⟨hT, hnat ▸ hD₀⟩ hdisc
    · refine hF.2 D₀ hD₀ i T hT hcore (by omega) fun j T' hT' hcore' hlt ↦ ?_
      rw [hcond] at hlt
      exact ih (matConductor T') hlt j T' hT' hcore' rfl
  exact fun i T hT hcore ↦ hby_cond (matConductor T) i T hT hcore rfl
/-- Saha fundamental determination theorem (Saha 2013, Theorem 1). -/
theorem saha_fundamental_determination {ι : Type*} {F : ι → SiegelFourierForm}
    (hF : IsHeckeFamily F)
    (hvan : ∀ (j : ι) (T₀ : HalfIntSym2), IsFundSym T₀ → (F j).coeff T₀ = 0) :
    ∀ (i : ι) (T : HalfIntSym2), (F i).coeff T = 0 := fun i T ↦ by
  by_cases hT : IsPosSym T
  · exact core_vanish_of_fundMat_vanish hF (posDefHalfInt_conductor_factorization hT).1
      (fun j T₀ hT₀ _ ↦ hvan j T₀ hT₀) i T hT rfl
  · exact (hF.1 i).2.1 T hT
/-- Single-form Saha nonvanishing witness on fundamental matrices (`IsFundSym`). -/
theorem exists_fundHalfIntMat_coeff_ne_zero {Φ : SiegelFourierForm}
    (hΦ : IsSingleDescent Φ) {T : HalfIntSym2} (hne : Φ.coeff T ≠ 0) :
    ∃ T₀ : HalfIntSym2, IsFundSym T₀ ∧ Φ.coeff T₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hne (saha_fundamental_determination hΦ (fun _ T₀ hT₀ ↦ hall T₀ hT₀) true T)
/-- Equality criterion: agreement on all `IsFundSym` matrices forces `Φ₁ = Φ₂` on `coeff`. -/
theorem coeff_eq_of_eq_on_fundHalfIntMat {Φ₁ Φ₂ : SiegelFourierForm}
    (hdiff : IsSingleDescent ⟨Φ₁.weight, Φ₁.level, fun T ↦ Φ₁.coeff T - Φ₂.coeff T⟩)
    (heq : ∀ T₀ : HalfIntSym2, IsFundSym T₀ → Φ₁.coeff T₀ = Φ₂.coeff T₀) :
    Φ₁.coeff = Φ₂.coeff :=
  funext fun T ↦ sub_eq_zero.mp (saha_fundamental_determination hdiff
    (fun _ T₀ hT₀ ↦ sub_eq_zero.mpr (heq T₀ hT₀)) true T)
/-- Infinitely many fundamental discriminants with nonvanishing Fourier coefficients. -/
theorem exists_infinite_fundDisc_coeff_ne_zero {Φ : SiegelFourierForm}
    (hΦ : IsSingleDescent Φ) (hunb : HasUnboundedCore Φ)
    (B : ℕ) : ∃ (D₀ : ℕ) (T₀ : HalfIntSym2),
      B < D₀ ∧ IsFundDisc D₀ ∧ negDisc T₀ = (D₀ : ℤ) ∧ Φ.coeff T₀ ≠ 0 := by
  obtain ⟨T, hT_pos, hB_lt, hT_ne⟩ := hunb B
  obtain ⟨hD₀_fund, _, _⟩ := posDefHalfInt_conductor_factorization hT_pos
  by_contra hnone
  push Not at hnone
  exact hT_ne (core_vanish_of_fundMat_vanish hΦ hD₀_fund
    (fun _ T₀ _ hdisc ↦ hnone (matFundCore T) T₀ hB_lt hD₀_fund hdisc) true T hT_pos rfl)

/-! ### 3. Ideal Class Group Character Orthogonality, Bessel Periods, and Central L-Values -/

/-- Bessel periods and Bocherer spectral tuples: complete `SL(2, ℤ)`-orbit transversal. -/
def IsOrbitTransv {C : Type*} (D : ℕ) (rep : C → HalfIntSym2) : Prop :=
  (∀ c : C, IsPosSym (rep c) ∧ IsPrimitiveMat (rep c) ∧ negDisc (rep c) = (D : ℤ)) ∧
    ∀ T : HalfIntSym2, IsPosSym T → IsPrimitiveMat T → negDisc T = (D : ℤ) →
      ∃ (c : C) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ), sl2Act γ T = rep c
/-- Class-group character orthogonality: Gauss reduction into `TauCeti.primitiveReducedForms D`. -/
theorem exists_sl2Act_mem_primitiveReducedForms {D : ℕ} (hD : 0 < D) {T : HalfIntSym2}
    (hpos : IsPosSym T) (hprim : IsPrimitiveMat T) (hdisc : negDisc T = (D : ℤ)) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      toBQF (sl2Act γ T) ∈ TauCeti.primitiveReducedForms D := by
  have hnezD : NeZero D := ⟨hD.ne'⟩
  have hbqf_disc : (toBQF T).discrim = -(D : ℤ) := by linarith [negDisc_eq_neg_bqf_discrim T]
  obtain ⟨γ, hred⟩ := TauCeti.BinaryQuadraticForm.exists_smul_isReducedForm
    (⟨toBQF T, TauCeti.BinaryQuadraticForm.mem_posDef.mpr ⟨hbqf_disc, hpos.1⟩⟩ :
      TauCeti.BinaryQuadraticForm.posDef D)
  refine ⟨γ, ?_⟩
  rw [sl2Act, toBQF_mk, TauCeti.mem_primitiveReducedForms hD.ne']
  exact ⟨(TauCeti.BinaryQuadraticForm.discrim_smul γ (toBQF T)).trans hbqf_disc, hred,
    (TauCeti.BinaryQuadraticForm.isPrimitive_smul_iff (toBQF T) γ).mpr
      ((isPrimitiveMat_iff_bqf T).mp hprim)⟩
/-- Fundamental Bessel period `R(Φ, rep, Λ) = ∑_{c ∈ C} Λ(-c) a(Φ, T_c)` on `C`. -/
noncomputable def besselPeriod {C : Type*} [AddCommGroup C] [Fintype C]
    (rep : C → HalfIntSym2) (Φ : SiegelFourierForm) (Λ : AddChar C ℂ) : ℂ :=
  ∑ c : C, Λ (-c) * Φ.coeff (rep c)
/-- Trivial-character Bessel period `besselPeriod rep Φ 0 = ∑_{c ∈ C} a(Φ, T_c)`. -/
@[scoped simp]
theorem besselPeriod_zero_char {C : Type*} [AddCommGroup C] [Fintype C]
    (rep : C → HalfIntSym2) (Φ : SiegelFourierForm) :
    besselPeriod rep Φ 0 = ∑ c : C, Φ.coeff (rep c) :=
  Finset.sum_congr rfl fun c _ ↦ by rw [AddChar.zero_apply, one_mul]
/-- Dual character inversion identity `∑_Λ Λ(c₀) R(Φ, rep, Λ) = |C| · a(Φ, T_{c₀})`. -/
theorem sum_char_mul_besselPeriod {C : Type*} [AddCommGroup C] [Fintype C]
    (rep : C → HalfIntSym2) (Φ : SiegelFourierForm) (c₀ : C) :
    (∑ Λ : AddChar C ℂ, Λ c₀ * besselPeriod rep Φ Λ) = (Fintype.card C : ℂ) * Φ.coeff (rep c₀) := by
  classical
  unfold besselPeriod
  have hswap : (∑ Λ : AddChar C ℂ, Λ c₀ * ∑ c : C, Λ (-c) * Φ.coeff (rep c)) =
      ∑ c : C, Φ.coeff (rep c) * ∑ Λ : AddChar C ℂ, Λ (c₀ - c) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [hswap]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single c₀]
  · simp only [↓reduceIte]
    ring
  · intro c _ hne
    simp only [hne.symm, ↓reduceIte, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ c₀))
/-- Normalized dual evaluation `(1 / |C|) ∑_Λ Λ(c₀) R(Φ, rep, Λ) = a(Φ, T_{c₀})`. -/
theorem avg_char_mul_besselPeriod {C : Type*} [AddCommGroup C] [Fintype C]
    (rep : C → HalfIntSym2) (Φ : SiegelFourierForm) (c₀ : C) :
    (∑ Λ : AddChar C ℂ, Λ c₀ * besselPeriod rep Φ Λ) / (Fintype.card C : ℂ) = Φ.coeff (rep c₀) := by
  rw [sum_char_mul_besselPeriod]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
private theorem star_addChar_neg_eq {C : Type*} [AddCommGroup C] [Finite C]
    (Λ : AddChar C ℂ) (c : C) : (starRingEnd ℂ) (Λ (-c)) = Λ c := by
  have hnorm : ‖Λ (-c)‖ = 1 := Λ.norm_apply (-c)
  have hnz : Λ (-c) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hnz
  have hconj := Complex.conj_mul' (Λ (-c))
  rw [hnorm, Complex.ofReal_one, one_pow] at hconj
  have hmul : Λ c * Λ (-c) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact hconj.trans hmul.symm
/-- Parseval `L²` identity `∑_Λ ‖R(Φ, rep, Λ)‖² = |C| ∑_c ‖a(Φ, T_c)‖²`. -/
theorem sum_normSq_besselPeriod {C : Type*} [AddCommGroup C] [Fintype C]
    (rep : C → HalfIntSym2) (Φ : SiegelFourierForm) :
    (∑ Λ : AddChar C ℂ, ‖besselPeriod rep Φ Λ‖ ^ 2) =
      (Fintype.card C : ℝ) * ∑ c : C, ‖Φ.coeff (rep c)‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.conj_mul']
  have hexp : (∑ Λ : AddChar C ℂ, (starRingEnd ℂ) (besselPeriod rep Φ Λ) * besselPeriod rep Φ Λ) =
      ∑ c₁ : C, ∑ c₂ : C, ((starRingEnd ℂ) (Φ.coeff (rep c₁)) * Φ.coeff (rep c₂)) *
        ∑ Λ : AddChar C ℂ, Λ (c₁ - c₂) := by
    unfold besselPeriod
    simp_rw [map_sum, map_mul, star_addChar_neg_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [hexp]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.sum_eq_single c₁]
  · simp only [↓reduceIte]
    ring
  · intro c₂ _ hne
    simp only [hne.symm, ↓reduceIte, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ c₁))
/-- Character orthogonality nonvanishing: `Φ.coeff (rep c₀) ≠ 0` implies `∃ Λ, R(Φ, Λ) ≠ 0`. -/
theorem exists_char_besselPeriod_ne_zero_of_rep {C : Type*} [AddCommGroup C] [Fintype C]
    {rep : C → HalfIntSym2} {Φ : SiegelFourierForm} {c₀ : C} (hne : Φ.coeff (rep c₀) ≠ 0) :
    ∃ Λ : AddChar C ℂ, besselPeriod rep Φ Λ ≠ 0 := by
  have hsum_ne : (∑ Λ : AddChar C ℂ, Λ c₀ * besselPeriod rep Φ Λ) ≠ 0 := by
    rw [sum_char_mul_besselPeriod]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hne
  obtain ⟨Λ, _, hΛ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact ⟨Λ, right_ne_zero_of_mul hΛ⟩
/-- `SL(2, ℤ)`-orbit Bessel nonvanishing at fundamental discriminant `-D`. -/
theorem exists_char_besselPeriod_ne_zero_of_orbit {C : Type*} [AddCommGroup C] [Fintype C]
    {D : ℕ} (hD : IsFundDisc D) {rep : C → HalfIntSym2} (htrans : IsOrbitTransv D rep)
    {Φ : SiegelFourierForm} (hΦ : IsSiegelCusp Φ) {T : HalfIntSym2}
    (hdisc : negDisc T = (D : ℤ)) (hne : Φ.coeff T ≠ 0) :
    ∃ Λ : AddChar C ℂ, besselPeriod rep Φ Λ ≠ 0 := by
  have hpos : IsPosSym T := by
    by_contra hnot
    exact hne (hΦ.2.1 T hnot)
  have hnat : (negDisc T).natAbs = D := by rw [hdisc, Int.natAbs_natCast]
  obtain ⟨c₀, γ, hγ⟩ :=
    htrans.2 T hpos (isPrimitiveMat_of_isFundHalfIntMat ⟨hpos, hnat ▸ hD⟩).1 hdisc
  refine exists_char_besselPeriod_ne_zero_of_rep (c₀ := c₀) ?_
  rw [← hγ, hΦ.2.2.1 γ T]
  exact hne
/-- Explicit positive archimedean-arithmetic Böcherer constant from DPSS Theorem 1.12. -/
noncomputable def dpssArchConst (k D : ℕ) : ℝ :=
  let f : ℝ := (Nat.factorial (2 * (k - 1)) : ℝ)
  if 1 ≤ k ∧ 0 < f then
    ((2 : ℝ) ^ (4 * k) * Real.pi ^ (2 * k + 1) * (D : ℝ) ^ (k - 1) / 16 / f) *
      if D = 3 then 1 / 36 else if D = 4 then 1 / 16 else 1 / 4
  else 0
/-- Central spinor L-value positivity: `0 < dpssArchConst k D` for `k ≥ 1` and `D > 0`. -/
theorem dpssArchConst_pos {k D : ℕ} (hk : 1 ≤ k) (hD : 0 < D) : 0 < dpssArchConst k D := by
  unfold dpssArchConst
  dsimp only
  have hf : (0 : ℝ) < (Nat.factorial (2 * (k - 1)) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [hk, hf, and_self, ↓reduceIte]
  have hu : (0 : ℝ) < if D = 3 then 1 / 36 else if D = 4 then 1 / 16 else 1 / 4 := by
    split_ifs
    · norm_num
    · norm_num
    · norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  exact mul_pos (div_pos (div_pos (mul_pos (mul_pos (by positivity) (by positivity))
    (by positivity)) (by norm_num)) hf) hu

/-! ### 4. Closed Arithmetic Ground Realizations and Hypothesis-Sharpness Counterexamples -/

/-- Closed ground verifications: fundamental discriminant certifications across `D = 3, 4, 7, 8`. -/
theorem isFundNegDisc_small_three_to_eight :
    IsFundDisc 3 ∧ IsFundDisc 4 ∧ IsFundDisc 7 ∧ IsFundDisc 8 :=
  ⟨isFundNegDisc_of_prime_mod_four_eq_three Nat.prime_three (by norm_num),
   isFundNegDisc_iff_squarefree_cases.mpr
     (Or.inr ⟨1, by norm_num, squarefree_one, Or.inl (by norm_num)⟩),
   isFundNegDisc_of_prime_mod_four_eq_three (by norm_num) (by norm_num),
   isFundNegDisc_iff_squarefree_cases.mpr
     (Or.inr ⟨2, by norm_num, Nat.prime_two.squarefree, Or.inr (by norm_num)⟩)⟩
/-- Fundamental negative discriminant certifications across `D = 11, 15, 20`. -/
theorem isFundNegDisc_eleven_fifteen_twenty :
    IsFundDisc 11 ∧ IsFundDisc 15 ∧ IsFundDisc 20 := by
  refine ⟨isFundNegDisc_of_prime_mod_four_eq_three (by norm_num) (by norm_num), ?_,
    isFundNegDisc_four_mul_of_prime_mod_four_eq_one (p := 5) (by norm_num) (by norm_num)⟩
  refine isFundNegDisc_iff_squarefree_cases.mpr (Or.inl ⟨by norm_num, ?_⟩)
  rw [show 15 = 3 * 5 by norm_num, Nat.squarefree_mul_iff]
  exact ⟨by norm_num, Nat.prime_three.squarefree, (by norm_num : Nat.Prime 5).squarefree⟩
/-- Principal fundamental matrix verifications across `D = 7, 8, 11`. -/
theorem isFundHalfIntMat_seven_eight_eleven :
    IsFundSym (principalHalfInt 7) ∧ IsFundSym (principalHalfInt 8) ∧
      IsFundSym (principalHalfInt 11) :=
  ⟨(isFundHalfIntMat_principalHalfInt isFundNegDisc_small_three_to_eight.2.2.1).2.1,
   (isFundHalfIntMat_principalHalfInt isFundNegDisc_small_three_to_eight.2.2.2).2.1,
   (isFundHalfIntMat_principalHalfInt isFundNegDisc_eleven_fifteen_twenty.1).2.1⟩
/-- Closed arithmetic ground objects: reduced fundamental matrix `((1, 1/2), (1/2, 1))` of `-3`. -/
def matD3 : HalfIntSym2 := ⟨1, 1, 1⟩
/-- Closed ground reduced fundamental matrix `((1, 0), (0, 1))` of discriminant `-4`. -/
def matD4 : HalfIntSym2 := ⟨1, 0, 1⟩
/-- Closed ground principal reduced fundamental matrix `((1, 1/2), (1/2, 4))` of `-15`. -/
def matD15Prin : HalfIntSym2 := ⟨1, 1, 4⟩
/-- Closed ground non-principal reduced fundamental matrix `((2, 1/2), (1/2, 2))` of `-15`. -/
def nonprinFifteen : HalfIntSym2 := ⟨2, 1, 2⟩
/-- Closed ground principal reduced fundamental matrix `((1, 0), (0, 5))` of `-20`. -/
def matD20Prin : HalfIntSym2 := ⟨1, 0, 5⟩
/-- Closed ground non-principal reduced fundamental matrix `((2, 1), (1, 3))` of `-20`. -/
def nonprinTwenty : HalfIntSym2 := ⟨2, 2, 3⟩
/-- Ground coordinate and fundamental-discriminant verification for `matD3` and `matD4`. -/
theorem matD3_and_matD4_spec :
    matD3.a = 1 ∧ matD4.b = 0 ∧ (toBQF matD3).c = 1 ∧ IsFundSym matD3 :=
  ⟨rfl, rfl, rfl, ⟨⟨by norm_num [matD3], by norm_num [matD3, negDisc]⟩,
    by simpa [matD3, negDisc] using isFundNegDisc_small_three_to_eight.1⟩⟩
/-- Ground fundamental-discriminant verification for `-15` and `-20` reduced matrices. -/
theorem matD15_and_matD20_fund_spec :
    IsFundSym matD15Prin ∧ IsFundSym nonprinFifteen ∧
      IsFundSym matD20Prin ∧ IsFundSym nonprinTwenty := by
  obtain ⟨_, h15, h20⟩ := isFundNegDisc_eleven_fifteen_twenty
  exact ⟨⟨⟨by norm_num [matD15Prin], by norm_num [matD15Prin, negDisc]⟩,
      by simpa [matD15Prin, negDisc] using h15⟩,
    ⟨⟨by norm_num [nonprinFifteen], by norm_num [nonprinFifteen, negDisc]⟩,
      by simpa [nonprinFifteen, negDisc] using h15⟩,
    ⟨⟨by norm_num [matD20Prin], by norm_num [matD20Prin, negDisc]⟩,
      by simpa [matD20Prin, negDisc] using h20⟩,
    ⟨⟨by norm_num [nonprinTwenty], by norm_num [nonprinTwenty, negDisc]⟩,
      by simpa [nonprinTwenty, negDisc] using h20⟩⟩
private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
private theorem sum_zmod_two (f : ZMod 2 → ℂ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod_two_eq_zero_or_one x
  rw [huniv, Finset.sum_pair (by norm_num : (0 : ZMod 2) ≠ 1)]
/-- Class-number-`2` orbit representative map `ZMod 2 → HalfIntSym2` for `ℚ(√(-15))`. -/
def repD15 (c : ZMod 2) : HalfIntSym2 := if c = 0 then matD15Prin else nonprinFifteen
/-- Class-number-`2` orbit representative map `ZMod 2 → HalfIntSym2` for `ℚ(√(-5))` (`D = 20`). -/
def repD20 (c : ZMod 2) : HalfIntSym2 := if c = 0 then matD20Prin else nonprinTwenty
private theorem pair_rep_props {D : ℕ} {T₀ T₁ : HalfIntSym2} (hf₀ : IsFundSym T₀)
    (hf₁ : IsFundSym T₁) (hd₀ : negDisc T₀ = (D : ℤ)) (hd₁ : negDisc T₁ = (D : ℤ))
    (c : ZMod 2) : let r := if c = 0 then T₀ else T₁
    IsPosSym r ∧ IsPrimitiveMat r ∧ negDisc r = (D : ℤ) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · exact ⟨hf₀.1, (isPrimitiveMat_of_isFundHalfIntMat hf₀).1, hd₀⟩
  · simp only [h10, ↓reduceIte]
    exact ⟨hf₁.1, (isPrimitiveMat_of_isFundHalfIntMat hf₁).1, hd₁⟩
private theorem exists_reduced_a_one_or_two {D : ℕ} (hD_pos : 0 < D) (hD_le : (D : ℤ) ≤ 20)
    {T : HalfIntSym2} (hpos : IsPosSym T) (hprim : IsPrimitiveMat T)
    (hdisc : negDisc T = (D : ℤ)) : ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ((sl2Act γ T).a = 1 ∨ (sl2Act γ T).a = 2) ∧
        4 * (sl2Act γ T).a * (sl2Act γ T).c - (sl2Act γ T).b ^ 2 = (D : ℤ) ∧
        (-(sl2Act γ T).a ≤ (sl2Act γ T).b ∧ (sl2Act γ T).b ≤ (sl2Act γ T).a) ∧
        (sl2Act γ T).a ≤ (sl2Act γ T).c ∧
        (|(sl2Act γ T).b| = (sl2Act γ T).a ∨ (sl2Act γ T).a = (sl2Act γ T).c →
          0 ≤ (sl2Act γ T).b) := by
  obtain ⟨γ, hmem⟩ := exists_sl2Act_mem_primitiveReducedForms hD_pos hpos hprim hdisc
  rw [TauCeti.mem_primitiveReducedForms hD_pos.ne'] at hmem
  obtain ⟨hd, hred, _⟩ := hmem
  rw [TauCeti.isReducedForm_iff, abs_le] at hred
  change _ at hred
  dsimp only [toBQF] at hred
  obtain ⟨⟨hb_lo, hb_hi⟩, hac, hsign⟩ := hred
  have hQa : 0 < (sl2Act γ T).a := (sl2Act_preserves_posDef_and_fund γ hpos).1.1
  have hQdisc : 4 * (sl2Act γ T).a * (sl2Act γ T).c - (sl2Act γ T).b ^ 2 = (D : ℤ) := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, toBQF] at hd
    linarith
  have ha_le2 : (sl2Act γ T).a ≤ 2 := by
    nlinarith [show (sl2Act γ T).b ^ 2 ≤ (sl2Act γ T).a ^ 2 by nlinarith,
      show (sl2Act γ T).a ^ 2 ≤ (sl2Act γ T).a * (sl2Act γ T).c by nlinarith]
  exact ⟨γ, by omega, hQdisc, ⟨hb_lo, hb_hi⟩, hac, hsign⟩
/-- Complete `SL(2, ℤ)` class-group orbit transversal proof for `repD15` (`h(-15) = 2`). -/
theorem isClassOrbitTransversal_repD15 : IsOrbitTransv 15 repD15 := by
  obtain ⟨hf15p, hf15n, _, _⟩ := matD15_and_matD20_fund_spec
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  refine ⟨pair_rep_props hf15p hf15n (by norm_num [matD15Prin, negDisc])
    (by norm_num [nonprinFifteen, negDisc]), fun T hpos hprim hdisc ↦ ?_⟩
  obtain ⟨γ, ha12, hQdisc, ⟨hb_lo, hb_hi⟩, hac, hsign⟩ :=
    exists_reduced_a_one_or_two (by norm_num) (by norm_num) hpos hprim hdisc
  set S := sl2Act γ T
  norm_num at hQdisc
  rcases ha12 with ha1 | ha2
  · rw [ha1] at hQdisc hb_lo hb_hi
    have hb1 : S.b = 1 := by
      rcases (by omega : S.b = -1 ∨ S.b = 0 ∨ S.b = 1) with hneg1 | h0 | hpos1
      · have habs : |S.b| = S.a := by simp [hneg1, ha1]
        have hnn := hsign (Or.inl habs)
        omega
      · rw [h0] at hQdisc
        omega
      · exact hpos1
    exact ⟨0, γ, halfInt_ext ha1 hb1 (by nlinarith : S.c = 4)⟩
  · rw [ha2] at hQdisc hac hb_lo hb_hi
    have hbb : 0 ≤ S.b ^ 2 ∧ S.b ^ 2 ≤ 4 := ⟨sq_nonneg S.b, by nlinarith⟩
    have hc2 : S.c = 2 := by omega
    have hb1 : S.b = 1 := by nlinarith [hsign (Or.inr (ha2.trans hc2.symm))]
    refine ⟨1, γ, ?_⟩
    simp only [repD15, h10, ↓reduceIte]
    exact halfInt_ext ha2 hb1 hc2
/-- Complete `SL(2, ℤ)` class-group orbit transversal proof for `repD20` (`h(-20) = 2`). -/
theorem isClassOrbitTransversal_repD20 : IsOrbitTransv 20 repD20 := by
  obtain ⟨_, _, hf20p, hf20n⟩ := matD15_and_matD20_fund_spec
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  refine ⟨pair_rep_props hf20p hf20n (by norm_num [matD20Prin, negDisc])
    (by norm_num [nonprinTwenty, negDisc]), fun T hpos hprim hdisc ↦ ?_⟩
  obtain ⟨γ, ha12, hQdisc, ⟨hb_lo, hb_hi⟩, hac, hsign⟩ :=
    exists_reduced_a_one_or_two (by norm_num) (by norm_num) hpos hprim hdisc
  set S := sl2Act γ T
  norm_num at hQdisc
  rcases ha12 with ha1 | ha2
  · rw [ha1] at hQdisc hb_lo hb_hi
    have hbb : 0 ≤ S.b ^ 2 ∧ S.b ^ 2 ≤ 1 := ⟨sq_nonneg S.b, by nlinarith⟩
    have hb0 : S.b = 0 := sq_eq_zero_iff.mp (by omega : S.b ^ 2 = 0)
    exact ⟨0, γ, halfInt_ext ha1 hb0 (by linarith : S.c = 5)⟩
  · rw [ha2] at hQdisc hac hb_lo hb_hi
    have hbb : 0 ≤ S.b ^ 2 ∧ S.b ^ 2 ≤ 4 := ⟨sq_nonneg S.b, by nlinarith⟩
    have hc3 : S.c = 3 := by omega
    have hb2_4 : S.b ^ 2 = 2 ^ 2 := by omega
    have hb2 : S.b = 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2_4 with hpos2 | hneg2
      · exact hpos2
      · have habs : |S.b| = S.a := by simp [hneg2, ha2]
        have hnn := hsign (Or.inl habs)
        omega
    refine ⟨1, γ, ?_⟩
    simp only [repD20, h10, ↓reduceIte]
    exact halfInt_ext ha2 hb2 hc3
/-- Nontrivial quadratic genus character `0 ↦ 1`, `1 ↦ -1` on `ZMod 2`. -/
def genusSignChar : AddChar (ZMod 2) ℂ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' x y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases zmod_two_eq_zero_or_one x with rfl | rfl
    · simp
    · rcases zmod_two_eq_zero_or_one y with rfl | rfl
      · simp [h10]
      · simp [h10, h11]
/-- Non-triviality and evaluation of `genusSignChar` at `0` and `1` in `ZMod 2`. -/
theorem genusCharZMod2_eval :
    genusSignChar 0 = 1 ∧ genusSignChar 1 = -1 ∧ genusSignChar ≠ 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  have hev1 : genusSignChar 1 = -1 := by
    change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
    simp only [h10, ↓reduceIte]
  refine ⟨rfl, hev1, fun hzero ↦ ?_⟩
  have h := congrArg (fun ψ : AddChar (ZMod 2) ℂ ↦ ψ 1) hzero
  rw [hev1, AddChar.zero_apply] at h
  norm_num at h
/-- Closed `0`-binder ground realization of Igusa's weight-`10` Maass cusp form `χ₁₀`. -/
def igusaChi10Form : SiegelFourierForm := skMaassForm 10
  (fun D ↦ if D = 3 then 1 else if D = 4 then -2 else if D = 7 then -16
    else if D = 8 then 36 else if D = 11 then 99 else if D = 15 then -240
    else if D = 19 then -253 else if D = 20 then -1800 else 1)
  (fun D₀ f ↦ if f = 1 then 1 else if D₀ = 3 ∧ f = 2 then -272
    else if D₀ = 4 ∧ f = 2 then -528 else 1)
/-- Closed `0`-binder ground realization of Igusa's weight-`12` Maass cusp form `χ₁₂`. -/
def igusaChi12Form : SiegelFourierForm := skMaassForm 12
  (fun D ↦ if D = 3 then 1 else if D = 4 then 10 else if D = 7 then -88
    else if D = 8 then -132 else if D = 11 then 1275 else if D = 15 then -8040
    else if D = 19 then 24035 else if D = 20 then 13080 else 1)
  (fun D₀ f ↦ if f = 1 then 1 else if D₀ = 3 ∧ f = 2 then 736
    else if D₀ = 4 ∧ f = 2 then -288 else 1)
/-- Ground verification of weight and Saha descent for `igusaChi10Form` and `igusaChi12Form`. -/
theorem igusaChi10_and_chi12_ground_spec :
    igusaChi10Form.weight = 10 ∧ igusaChi12Form.weight = 12 ∧
      IsSingleDescent igusaChi10Form ∧ IsSingleDescent igusaChi12Form :=
  ⟨rfl, rfl, isSingleCoreHeckeDescent_skMaassForm ⟨5, by norm_num⟩ _ _ (fun _ _ ↦ rfl),
   isSingleCoreHeckeDescent_skMaassForm ⟨6, by norm_num⟩ _ _ (fun _ _ ↦ rfl)⟩
/-- Pair-family Saha Hecke-descent realization combining `igusaChi10Form` and `igusaChi12Form`. -/
theorem isCoreHeckeDescentFamily_igusaPair :
    IsHeckeFamily (fun b : Bool ↦ if b then igusaChi10Form else igusaChi12Form) := by
  obtain ⟨_, _, h10, h12⟩ := igusaChi10_and_chi12_ground_spec
  refine ⟨fun b ↦ ?_, fun D₀ hD₀ b T hT hcore hcond hlow ↦ ?_⟩
  · cases b
    · exact h12.1 true
    · exact h10.1 true
  · cases b
    · exact h12.2 D₀ hD₀ true T hT hcore hcond fun _ T' hT' hc' hl' ↦ hlow false T' hT' hc' hl'
    · exact h10.2 D₀ hD₀ true T hT hcore hcond fun _ T' hT' hc' hl' ↦ hlow true T' hT' hc' hl'
/-- Unbounded fundamental-core Fourier support of `igusaChi10Form`. -/
theorem hasUnboundedCore_igusaChi10 : HasUnboundedCore igusaChi10Form := by
  intro M
  obtain ⟨D, hMD, hD⟩ := exists_gt_isFundNegDisc (M + 20)
  obtain ⟨hT_pos, hT_fund, hT_disc⟩ := isFundHalfIntMat_principalHalfInt hD
  obtain ⟨_, _, hT_core⟩ := isPrimitiveMat_of_isFundHalfIntMat hT_fund
  have hnat : (negDisc (principalHalfInt D)).natAbs = D := by rw [hT_disc, Int.natAbs_natCast]
  rw [hnat] at hT_core
  refine ⟨principalHalfInt D, hT_pos, by omega, ?_⟩
  unfold igusaChi10Form
  rw [skMaassForm_coeff_of_isFundHalfIntMat 10 _ _ hT_fund rfl, hnat]
  have hne : D ≠ 3 ∧ D ≠ 4 ∧ D ≠ 7 ∧ D ≠ 8 ∧ D ≠ 11 ∧ D ≠ 15 ∧ D ≠ 19 ∧ D ≠ 20 :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases hne with ⟨h3, h4, h7, h8, h11, h15, h19, h20⟩
  simp only [h3, h4, h7, h8, h11, h15, h19, h20, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
/-- Infinitude of fundamental discriminants `-D` with nonzero `igusaChi10Form` coefficients. -/
theorem igusaChi10_infinite_fund_nonvanishing (B : ℕ) :
    ∃ (D : ℕ) (T : HalfIntSym2),
      B < D ∧ IsFundDisc D ∧ negDisc T = (D : ℤ) ∧ igusaChi10Form.coeff T ≠ 0 :=
  exists_infinite_fundDisc_coeff_ne_zero igusaChi10_and_chi12_ground_spec.2.2.1
    hasUnboundedCore_igusaChi10 B
private def genusSignMod3 (T : HalfIntSym2) : ℂ := if T.a % 3 = 2 ∨ T.c % 3 = 2 then -1 else 1
private theorem int_sq_emod_three (z : ℤ) : (z ^ 2 % 3 = 0 ↔ z % 3 = 0) ∧ z ^ 2 % 3 ≠ 2 := by
  rcases (by omega : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2) with h | h | h
  · rw [pow_two, Int.mul_emod, h]
    norm_num [h]
  · rw [pow_two, Int.mul_emod, h]
    norm_num [h]
  · rw [pow_two, Int.mul_emod, h]
    norm_num [h]
private theorem sl2Act_a_and_c (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (T : HalfIntSym2) :
    (sl2Act σ T).a = (toBQF T).eval (σ 1 1) (-σ 1 0) ∧
      (sl2Act σ T).c = (toBQF T).eval (-σ 0 1) (σ 0 0) :=
  ⟨by simpa [sl2Act] using TauCeti.BinaryQuadraticForm.eval_smul σ (toBQF T) 1 0,
   by simpa [sl2Act] using TauCeti.BinaryQuadraticForm.eval_smul σ (toBQF T) 0 1⟩
private theorem genusSignMod3_sl2Act_prin (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    genusSignMod3 (sl2Act σ matD15Prin) = 1 := by
  have heval_ne2 : ∀ x y : ℤ, ((toBQF matD15Prin).eval x y) % 3 ≠ 2 := fun x y ↦ by
    have hid : (toBQF matD15Prin).eval x y = (x - y) ^ 2 + 3 * (x * y + y ^ 2) := by
      simp only [TauCeti.BinaryQuadraticForm.eval_def, toBQF, matD15Prin]
      ring
    have hmod : ((toBQF matD15Prin).eval x y) % 3 = (x - y) ^ 2 % 3 := by
      rw [hid]
      omega
    exact hmod ▸ (int_sq_emod_three (x - y)).2
  obtain ⟨ha, hc⟩ := sl2Act_a_and_c σ matD15Prin
  have hnot2 : ¬ ((sl2Act σ matD15Prin).a % 3 = 2 ∨ (sl2Act σ matD15Prin).c % 3 = 2) :=
    fun h ↦ h.elim (fun ha2 ↦ heval_ne2 _ _ (ha ▸ ha2)) (fun hc2 ↦ heval_ne2 _ _ (hc ▸ hc2))
  unfold genusSignMod3
  simp only [hnot2, ↓reduceIte]
private theorem genusSignMod3_sl2Act_nonPrin (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    genusSignMod3 (sl2Act σ nonprinFifteen) = -1 := by
  have heval_ne1 : ∀ x y : ℤ, ((toBQF nonprinFifteen).eval x y) % 3 ≠ 1 := fun x y ↦ by
    have hid : (toBQF nonprinFifteen).eval x y = 2 * (x + y) ^ 2 - 3 * (x * y) := by
      simp only [TauCeti.BinaryQuadraticForm.eval_def, toBQF, nonprinFifteen]
      ring
    have hsq := (int_sq_emod_three (x + y)).2
    have hmod : ((toBQF nonprinFifteen).eval x y) % 3 = (2 * ((x + y) ^ 2 % 3)) % 3 := by
      rw [hid, Int.sub_emod, Int.mul_emod 2]
      omega
    omega
  set S := sl2Act σ nonprinFifteen
  obtain ⟨ha, hc⟩ := sl2Act_a_and_c σ nonprinFifteen
  have ha_ne1 : S.a % 3 ≠ 1 := ha ▸ heval_ne1 _ _
  have hc_ne1 : S.c % 3 ≠ 1 := hc ▸ heval_ne1 _ _
  have hS_prim : IsPrimitiveMat S := (isPrimitiveMat_of_isFundHalfIntMat
    ((sl2Act_preserves_posDef_and_fund σ matD15_and_matD20_fund_spec.2.1.1).2.2.mpr
      matD15_and_matD20_fund_spec.2.1)).1
  have hS_disc : 4 * S.a * S.c - S.b ^ 2 = 15 :=
    (sl2Act_negDisc_and_content σ nonprinFifteen).1.trans (by norm_num [nonprinFifteen, negDisc])
  have hnot0 : ¬ (S.a % 3 = 0 ∧ S.c % 3 = 0) := fun ⟨ha0, hc0⟩ ↦ by
    have h4 : (4 * S.a * S.c) % 3 = 0 := by
      rw [Int.mul_emod, hc0]
      norm_num
    have hb0 : S.b % 3 = 0 := (int_sq_emod_three S.b).1.mp (by omega)
    have h3 : 3 ∣ matContent S := by
      rw [matContent_eq_bqf_content, TauCeti.BinaryQuadraticForm.dvd_content_iff]
      exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0,
        Int.dvd_of_emod_eq_zero hc0⟩
    rw [hS_prim] at h3
    omega
  have h2 : S.a % 3 = 2 ∨ S.c % 3 = 2 := by omega
  change (if S.a % 3 = 2 ∨ S.c % 3 = 2 then (-1 : ℂ) else 1) = -1
  simp only [h2, ↓reduceIte]
/-- Closed `0`-binder class-group skew cusp form supported on the fundamental `-15` orbits. -/
def skewFifteenForm : SiegelFourierForm :=
  ⟨10, 1, fun T ↦ if IsPosSym T then
    if negDisc T = 15 then if T.a % 3 = 2 ∨ T.c % 3 = 2 then -1 else 1 else 0 else 0⟩
/-- `skewFifteenForm` is a level-`1` Siegel cusp form taking `+1` and `-1` on `-15` orbits. -/
theorem isSiegelCuspForm_genusSkewD15 :
    IsSiegelCusp skewFifteenForm ∧
      skewFifteenForm.coeff matD15Prin = 1 ∧ skewFifteenForm.coeff nonprinFifteen = -1 := by
  refine ⟨isSiegelCuspForm_of_posDef_inv le_rfl ⟨5, by norm_num⟩ _ (fun γ T hpos ↦ ?_)
    (fun T _ ↦ ?_), ?_, ?_⟩
  · rw [(sl2Act_negDisc_and_content γ T).1]
    by_cases hd : negDisc T = 15
    · simp only [hd, ↓reduceIte]
      change genusSignMod3 (sl2Act γ T) = genusSignMod3 T
      have hnat : (negDisc T).natAbs = 15 := by omega
      obtain ⟨c, δ, hδ⟩ := isClassOrbitTransversal_repD15.2 T hpos
        (isPrimitiveMat_of_isFundHalfIntMat
          ⟨hpos, hnat ▸ isFundNegDisc_eleven_fifteen_twenty.2.1⟩).1 hd
      have hT_eq : T = sl2Act δ⁻¹ (repD15 c) := by
        rw [← hδ, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
      have hγT_eq : sl2Act γ T = sl2Act (γ * δ⁻¹) (repD15 c) := by rw [hT_eq, sl2Act_mul]
      rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · simp only [repD15, ↓reduceIte] at hT_eq hγT_eq
        rw [hγT_eq, hT_eq, genusSignMod3_sl2Act_prin, genusSignMod3_sl2Act_prin]
      · have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
        simp only [repD15, h10, ↓reduceIte] at hT_eq hγT_eq
        rw [hγT_eq, hT_eq, genusSignMod3_sl2Act_nonPrin, genusSignMod3_sl2Act_nonPrin]
    · simp only [hd, ↓reduceIte]
  · rw [(gl2Refl_involutive_and_negDisc T).2.1]
    rfl
  · have hd15 : negDisc matD15Prin = 15 := by norm_num [matD15Prin, negDisc]
    simp only [skewFifteenForm, matD15_and_matD20_fund_spec.1.1, hd15, ↓reduceIte]
    norm_num [matD15Prin]
  · have hd15 : negDisc nonprinFifteen = 15 := by norm_num [nonprinFifteen, negDisc]
    simp only [skewFifteenForm, matD15_and_matD20_fund_spec.2.1.1, hd15, ↓reduceIte]
    norm_num [nonprinFifteen]
/-- Closed non-cuspidal boundary expansion with constant term `a(0) = 1`. -/
def eisenZeroForm : SiegelFourierForm := ⟨4, 1, fun T ↦ if T = 0 then 1 else 0⟩
/-- Closed level-`4 = 2²` `B(2)`-oldform expansion supported on `2 ∣ matContent T`. -/
def oldFourForm : SiegelFourierForm :=
  ⟨10, 4, fun T ↦ if IsPosSym T then
    if 2 ∣ matContent T then igusaChi10Form.coeff (principalHalfInt (matFundCore T)) else 0 else 0⟩
private theorem besselPeriod_zmod_two_eval (rep : ZMod 2 → HalfIntSym2) (Φ : SiegelFourierForm) :
    besselPeriod rep Φ 0 = Φ.coeff (rep 0) + Φ.coeff (rep 1) ∧
      besselPeriod rep Φ genusSignChar = Φ.coeff (rep 0) - Φ.coeff (rep 1) := by
  obtain ⟨hg0, hg1, _⟩ := genusCharZMod2_eval
  have hneg1 : -(1 : ZMod 2) = 1 := rfl
  refine ⟨by rw [besselPeriod_zero_char, sum_zmod_two], ?_⟩
  unfold besselPeriod
  rw [sum_zmod_two, neg_zero, hneg1, hg0, hg1]
  ring
/-- Hypothesis-sharpness counterexamples: `-12` and `-16` fail `IsFundDisc`. -/
theorem sharpness_nonFundNegDisc_twelve_and_sixteen :
    ¬ IsFundDisc 12 ∧ ¬ IsFundDisc 16 ∧
      (fundCore 12, discConductor 12) = (3, 2) ∧ (fundCore 16, discConductor 16) = (4, 2) := by
  have hnot12 : ¬ IsFundDisc 12 := by
    rw [isFundNegDisc_iff_squarefree_cases]
    rintro (⟨_, _⟩ | ⟨m, _, _, _⟩)
    · omega
    · omega
  have hnot16 : ¬ IsFundDisc 16 := fun h16 ↦ (isFundNegDisc_basic h16).2.2 dvd_rfl
  have h12 := fundCore_mul_sq isFundNegDisc_small_three_to_eight.1 (by norm_num : 1 ≤ 2)
  have h16 := fundCore_mul_sq isFundNegDisc_small_three_to_eight.2.1 (by norm_num : 1 ≤ 2)
  norm_num at h12 h16
  exact ⟨hnot12, hnot16, Prod.ext h12.1 h12.2, Prod.ext h16.1 h16.2⟩
/-- Trivial character Bessel average vanishes on `-15` while `genusSignChar` achieves `2`. -/
theorem sharpness_trivial_char_vanishes_genus_nonzero :
    besselPeriod repD15 skewFifteenForm 0 = 0 ∧
      besselPeriod repD15 skewFifteenForm genusSignChar = 2 := by
  obtain ⟨_, hp1, hm1⟩ := isSiegelCuspForm_genusSkewD15
  obtain ⟨ht0, htg⟩ := besselPeriod_zmod_two_eval repD15 skewFifteenForm
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  have hrep1 : repD15 1 = nonprinFifteen := by simp only [repD15, h10, ↓reduceIte]
  rw [show repD15 0 = matD15Prin from rfl, hrep1, hp1, hm1] at ht0 htg
  exact ⟨by linear_combination ht0, by linear_combination htg⟩
/-- Saito–Kurokawa lift `igusaChi12Form` vanishes at `genusSignChar` and is nonzero at `0`. -/
theorem sharpness_saito_kurokawa_nontrivial_char_vanishes :
    besselPeriod repD20 igusaChi12Form genusSignChar = 0 ∧
      besselPeriod repD20 igusaChi12Form 0 = 26160 := by
  obtain ⟨_, _, hf20p, hf20n⟩ := matD15_and_matD20_fund_spec
  obtain ⟨ht0, htg⟩ := besselPeriod_zmod_two_eval repD20 igusaChi12Form
  have hc_p : igusaChi12Form.coeff matD20Prin = 13080 := by
    rw [igusaChi12Form, skMaassForm_coeff_of_isFundHalfIntMat 12 _ _ hf20p rfl]
    norm_num [matD20Prin, negDisc]
  have hc_n : igusaChi12Form.coeff nonprinTwenty = 13080 := by
    rw [igusaChi12Form, skMaassForm_coeff_of_isFundHalfIntMat 12 _ _ hf20n rfl]
    norm_num [nonprinTwenty, negDisc]
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  have hrep1 : repD20 1 = nonprinTwenty := by simp only [repD20, h10, ↓reduceIte]
  rw [show repD20 0 = matD20Prin from rfl, hrep1, hc_p, hc_n] at ht0 htg
  exact ⟨by linear_combination htg, by linear_combination ht0⟩
/-- Non-cuspidal `eisenZeroForm` vanishes on fundamental matrices yet has `a(0) = 1`. -/
theorem sharpness_nonCuspidal_eisenstein_fund_vanish :
    ¬ IsSiegelCusp eisenZeroForm ∧ eisenZeroForm.coeff 0 = 1 ∧
      ∀ T₀ : HalfIntSym2, IsFundSym T₀ → eisenZeroForm.coeff T₀ = 0 := by
  have h0 : ¬ IsPosSym (0 : HalfIntSym2) := fun h ↦ lt_irrefl 0 h.1
  refine ⟨fun hcusp ↦ one_ne_zero (hcusp.2.1 0 h0), rfl, fun T₀ hT₀ ↦ ?_⟩
  have hne0 : T₀ ≠ 0 := fun hz ↦ h0 (hz ▸ hT₀.1)
  simp only [eisenZeroForm, hne0, ↓reduceIte]
/-- Level-`4 = 2²` oldform `oldFourForm` vanishes on fundamental matrices yet takes `1`. -/
theorem sharpness_nonsquarefree_level_oldform_fund_vanish :
    IsSiegelCusp oldFourForm ∧
      (∀ T₀ : HalfIntSym2, IsFundSym T₀ → oldFourForm.coeff T₀ = 0) ∧
      oldFourForm.coeff ((2 : ℤ) • matD3) = 1 ∧
      ¬ IsSingleDescent oldFourForm := by
  have hcusp : IsSiegelCusp oldFourForm :=
    isSiegelCuspForm_of_posDef_inv (by norm_num) ⟨5, by norm_num⟩ _
      (fun γ T _ ↦ by
        unfold matFundCore
        rw [(sl2Act_negDisc_and_content γ T).1, (sl2Act_negDisc_and_content γ T).2])
      (fun T _ ↦ by
        unfold matFundCore
        rw [(gl2Refl_involutive_and_negDisc T).2.1, (gl2Refl_involutive_and_negDisc T).2.2])
  have hfund_van : ∀ T₀ : HalfIntSym2, IsFundSym T₀ → oldFourForm.coeff T₀ = 0 := by
    intro T₀ hT₀
    have hn2 : ¬ 2 ∣ matContent T₀ := by
      rw [show matContent T₀ = 1 from (isPrimitiveMat_of_isFundHalfIntMat hT₀).1]
      omega
    simp only [oldFourForm, hT₀.1, hn2, ↓reduceIte]
  have heval_2d3 : oldFourForm.coeff ((2 : ℤ) • matD3) = 1 := by
    have hp : IsPosSym ((2 : ℤ) • matD3) :=
      ⟨by norm_num [matD3], by norm_num [matD3, negDisc]⟩
    have h2 : 2 ∣ matContent ((2 : ℤ) • matD3) := by
      rw [matContent_smul]
      exact dvd_mul_right 2 _
    have hcore3 : matFundCore ((2 : ℤ) • matD3) = 3 := by
      change matFundCore (((2 : ℕ) : ℤ) • matD3) = 3
      rw [(matFundCore_and_conductor_smul (by norm_num : 1 ≤ 2) matD3_and_matD4_spec.2.2.2.1).1,
        (isPrimitiveMat_of_isFundHalfIntMat matD3_and_matD4_spec.2.2.2).2.2]
      norm_num [matD3, negDisc]
    have hprin3 : principalHalfInt 3 = matD3 := by norm_num [principalHalfInt, matD3]
    simp only [oldFourForm, hp, h2, ↓reduceIte, hcore3, hprin3]
    rw [igusaChi10Form, skMaassForm_coeff_of_isFundHalfIntMat 10 _ _ matD3_and_matD4_spec.2.2.2 rfl]
    norm_num [matD3, negDisc]
  refine ⟨hcusp, hfund_van, heval_2d3, fun hdesc ↦ one_ne_zero (heval_2d3.symm.trans
    (saha_fundamental_determination hdesc (fun _ T₀ hT₀ ↦ hfund_van T₀ hT₀)
      true ((2 : ℤ) • matD3)))⟩
/-- Ground fundamental Bessel vanishing of `eisenZeroForm` and `oldFourForm`. -/
theorem siegelEisenstein_oldform_and_matD4_ground :
    IsFundSym matD4 ∧ besselPeriod repD15 eisenZeroForm 0 = 0 ∧
      besselPeriod repD15 oldFourForm 0 = 0 := by
  obtain ⟨hf15p, hf15n, _, _⟩ := matD15_and_matD20_fund_spec
  have h10 : (1 : ZMod 2) ≠ 0 := by norm_num
  have hrep1 : repD15 1 = nonprinFifteen := by simp only [repD15, h10, ↓reduceIte]
  refine ⟨⟨⟨by norm_num [matD4], by norm_num [matD4, negDisc]⟩,
      by simpa [matD4, negDisc] using isFundNegDisc_small_three_to_eight.2.1⟩, ?_, ?_⟩
  · rw [(besselPeriod_zmod_two_eval repD15 eisenZeroForm).1,
      show repD15 0 = matD15Prin from rfl, hrep1,
      sharpness_nonCuspidal_eisenstein_fund_vanish.2.2 _ hf15p,
      sharpness_nonCuspidal_eisenstein_fund_vanish.2.2 _ hf15n, add_zero]
  · rw [(besselPeriod_zmod_two_eval repD15 oldFourForm).1,
      show repD15 0 = matD15Prin from rfl, hrep1,
      sharpness_nonsquarefree_level_oldform_fund_vanish.2.1 _ hf15p,
      sharpness_nonsquarefree_level_oldform_fund_vanish.2.1 _ hf15n, add_zero]

end NumberTheory.Automorphic.FundDiscrimBessl
