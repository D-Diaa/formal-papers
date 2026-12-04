module

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import Mathlib.NumberTheory.Bertrand

/-!
# Quadratic Families of Odd Squarefree Conductors and Katz–Sarnak $n$-Level Densities

Constructs the quadratic Dirichlet character family $\{\chi_{8d}\}$ indexed by odd squarefree
natural numbers $d$, together with its finite conductor windows, growing prime sums, Katz–Sarnak
$n$-level densities, and consequences under standard Lean axioms of
`GeneralizedRiemannHypothesis`.

## Main definitions

- `PaperLib.DirichletCharacter.IsOddSquarefree`,
  `PaperLib.DirichletCharacter.oddSquarefreeUpTo`,
  `PaperLib.DirichletCharacter.oddSquarefreeDyadic`: odd squarefree integers and full/dyadic
  conductor windows.
- `PaperLib.DirichletCharacter.quadraticCharEight`: real primitive even quadratic Dirichlet
  characters $\chi_{8d}$ modulo $8d$ over arbitrary commutative rings.
- `PaperLib.DirichletCharacter.primesUpTo`, `PaperLib.DirichletCharacter.primeSumTerm`,
  `PaperLib.DirichletCharacter.primeSumOfFinset`, `PaperLib.DirichletCharacter.primeSumTrunc`,
  `PaperLib.DirichletCharacter.primeSumTsum`: growing explicit-formula prime sums over primes
  $p \le X^\sigma$ and over all primes.
- `PaperLib.DirichletCharacter.IsAdmissibleZeroTuple`,
  `PaperLib.DirichletCharacter.IsSignedAdmissibleZeroTuple`,
  `PaperLib.DirichletCharacter.admissibleZeroTuples`,
  `PaperLib.DirichletCharacter.katzSarnakNLevelDensity`: admissible zero tuples and Katz–Sarnak
  $n$-level densities.

## Main results

- `PaperLib.DirichletCharacter.oddSquarefreeDyadic_nonempty_iff`,
  `PaperLib.DirichletCharacter.isFundamentalDiscr_eight_mul_iff`: exact characterization of
  nonempty dyadic odd-squarefree windows and fundamental discriminants $8d$.
- `PaperLib.DirichletCharacter.quadraticCharEight_intCast`,
  `PaperLib.DirichletCharacter.quadraticCharEight_prime_eq_legendreSym`,
  `PaperLib.DirichletCharacter.quadraticCharEight_isQuadratic`,
  `PaperLib.DirichletCharacter.quadraticCharEight_even`,
  `PaperLib.DirichletCharacter.conductor_quadraticCharEight`,
  `PaperLib.DirichletCharacter.isPrimitive_quadraticCharEight`,
  `PaperLib.DirichletCharacter.quadraticCharEight_ne_one`: Kronecker/Legendre evaluations,
  quadraticity, even parity, conductor $8d$, primitivity, and non-principality of $\chi_{8d}$.
- `PaperLib.DirichletCharacter.summable_primeSumTerm_of_support_le`,
  `PaperLib.DirichletCharacter.primeSumTsum_eq_primeSumTrunc`,
  `PaperLib.DirichletCharacter.primeSumTrunc_eq_of_le`: compact-support summability, exact
  truncation, and stabilization of prime sums.
- `PaperLib.DirichletCharacter.card_admissibleZeroTuples`,
  `PaperLib.DirichletCharacter.katzSarnakNLevelDensity_zero`,
  `PaperLib.DirichletCharacter.katzSarnakNLevelDensity_one`,
  `PaperLib.DirichletCharacter.katzSarnakNLevelDensity_nonneg`,
  `PaperLib.DirichletCharacter.katzSarnakNLevelDensity_even_neg`,
  `PaperLib.DirichletCharacter.katzSarnakNLevelDensity_const_one`: combinatorial and structural
  identities for $n$-level densities.
- `PaperLib.DirichletCharacter.riemannHypothesis_quadraticCharEight_of_grh`,
  `PaperLib.DirichletCharacter.criticalStrip_zero_eq_half_add_im_mul_I_of_grh`,
  `PaperLib.DirichletCharacter.quadraticCharEight_LFunction_ne_zero_of_half_lt_re_of_grh`,
  `PaperLib.DirichletCharacter.quadraticCharEight_LFunction_pos_of_grh`,
  `PaperLib.DirichletCharacter.quadraticCharEight_LFunction_nonneg_half_of_grh`: critical-line
  zero localization and real-axis positivity under `GeneralizedRiemannHypothesis`.

## References

- N. M. Katz and P. Sarnak, *Random Matrices, Frobenius Eigenvalues, and Monodromy*,
  AMS Colloquium Publications 45 (1999), doi:10.1090/coll/045.
- N. M. Katz and P. Sarnak, *Zeroes of zeta functions and symmetry*, Bull. Amer. Math. Soc. 36
  (1999), 1–26, doi:10.1090/s0273-0979-99-00766-1.
- M. Rubinstein, *Low-lying zeros of L-functions and random matrix theory*, Duke Math. J. 109
  (2001), 147–181, doi:10.1215/s0012-7094-01-10916-2.
- P. Gao, *$n$-Level Density of the Low-lying Zeros of Quadratic Dirichlet $L$-Functions*,
  Int. Math. Res. Not. (2014), 1699–1728, doi:10.1093/imrn/rns261.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Univ. Press (2007), doi:10.1017/cbo9780511618314.
-/

public section

namespace PaperLib.DirichletCharacter

open _root_.DirichletCharacter

private lemma le_floor_iff_of_pos {X : ℝ} {n : ℕ} (hn : 0 < n) :
    n ≤ Nat.floor X ↔ (n : ℝ) ≤ X := by
  refine ⟨fun h ↦ ?_, Nat.le_floor⟩
  have hX : 0 ≤ X := by
    by_contra hlt; have : Nat.floor X = 0 := Nat.floor_of_nonpos (not_le.mp hlt).le; omega
  exact (Nat.le_floor_iff hX).mp h

/-! ### 1. Odd squarefree integers and fundamental discriminants $8d$ -/

section OddSquarefree

/-- A natural number $d$ is **odd and squarefree** if $2 \nmid d$ and no prime square divides $d$.
-/
@[expose] def IsOddSquarefree (d : ℕ) : Prop := _root_.Odd d ∧ Squarefree d

lemma isOddSquarefree_def (d : ℕ) : IsOddSquarefree d = (_root_.Odd d ∧ Squarefree d) := by rfl

@[simp, grind =]
theorem isOddSquarefree_iff (d : ℕ) : IsOddSquarefree d ↔ _root_.Odd d ∧ Squarefree d := by rfl

/-- `IsOddSquarefree` is decidable on `ℕ`. -/
instance instDecidablePredIsOddSquarefree : DecidablePred IsOddSquarefree := fun d ↦
  decidable_of_iff (_root_.Odd d ∧ Squarefree d) (isOddSquarefree_iff d).symm

/-- Every odd squarefree natural number is strictly positive. -/
theorem pos_of_isOddSquarefree {d : ℕ} (hd : IsOddSquarefree d) : 0 < d := hd.1.pos

/-- Every odd squarefree natural number is nonzero. -/
theorem IsOddSquarefree.ne_zero {d : ℕ} (hd : IsOddSquarefree d) : d ≠ 0 :=
  (pos_of_isOddSquarefree hd).ne'

/-- `NeZero` witness for the conductor $8d$ of an odd squarefree natural number $d$. -/
theorem IsOddSquarefree.neZero_eight_mul {d : ℕ} (hd : IsOddSquarefree d) : NeZero (8 * d) :=
  ⟨mul_ne_zero (by norm_num) hd.ne_zero⟩

/-- $1$ is odd and squarefree. -/
theorem IsOddSquarefree.one : IsOddSquarefree 1 := ⟨odd_one, squarefree_one⟩

/-- Every odd squarefree natural number is coprime to $2$. -/
theorem IsOddSquarefree.coprime_two {d : ℕ} (hd : IsOddSquarefree d) : Nat.Coprime 2 d :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.odd_iff.mp hd.1; omega

/-- $2$ does not divide any odd squarefree natural number. -/
theorem IsOddSquarefree.not_dvd_two {d : ℕ} (hd : IsOddSquarefree d) : ¬ 2 ∣ d :=
  Nat.prime_two.coprime_iff_not_dvd.mp hd.coprime_two

/-- Every odd prime is odd and squarefree. -/
theorem isOddSquarefree_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : IsOddSquarefree p :=
  ⟨hp.odd_of_ne_two hp2, hp.squarefree⟩

/-- No even natural number is odd squarefree. -/
theorem not_isOddSquarefree_of_even {d : ℕ} (he : _root_.Even d) : ¬ IsOddSquarefree d :=
  fun hd ↦ (Nat.not_even_iff_odd.mpr hd.1) he

/-- No multiple of a nontrivial square $k^2$ ($k > 1$) is odd squarefree. -/
theorem not_isOddSquarefree_mul_sq {k m : ℕ} (hk : 1 < k) : ¬ IsOddSquarefree (k ^ 2 * m) :=
  fun hd ↦ hk.ne' (Nat.isUnit_iff.mp (hd.2 k ⟨m, by rw [sq, mul_assoc]⟩))

/-- The finite set of all odd squarefree natural numbers $d \le X$. -/
noncomputable def oddSquarefreeUpTo (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor X)).filter IsOddSquarefree

lemma oddSquarefreeUpTo_def (X : ℝ) :
    oddSquarefreeUpTo X = (Finset.Icc 1 (Nat.floor X)).filter IsOddSquarefree := by rfl

@[simp, grind =]
theorem mem_oddSquarefreeUpTo_iff {X : ℝ} {d : ℕ} :
    d ∈ oddSquarefreeUpTo X ↔ IsOddSquarefree d ∧ (d : ℝ) ≤ X := by
  simp only [oddSquarefreeUpTo_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hd1, hfl⟩, hsf⟩ ↦ ⟨hsf, (le_floor_iff_of_pos hd1).mp hfl⟩,
    fun ⟨hsf, hle⟩ ↦ ⟨⟨pos_of_isOddSquarefree hsf, Nat.le_floor hle⟩, hsf⟩⟩

/-- For $X \ge 1$, `oddSquarefreeUpTo X` is nonempty (witnessed by $d = 1$). -/
theorem oddSquarefreeUpTo_nonempty {X : ℝ} (hX : 1 ≤ X) : (oddSquarefreeUpTo X).Nonempty :=
  ⟨1, mem_oddSquarefreeUpTo_iff.mpr ⟨.one, by simpa using hX⟩⟩

/-- `oddSquarefreeUpTo` is monotone in the upper cutoff $X$. -/
theorem oddSquarefreeUpTo_mono {X Y : ℝ} (hXY : X ≤ Y) :
    oddSquarefreeUpTo X ⊆ oddSquarefreeUpTo Y := fun _ hd ↦ by
  rw [mem_oddSquarefreeUpTo_iff] at hd ⊢; exact ⟨hd.1, hd.2.trans hXY⟩

/-- The finite dyadic set of odd squarefree natural numbers $d$ in $(X / 2, X]$. -/
noncomputable def oddSquarefreeDyadic (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor X)).filter (fun d ↦ IsOddSquarefree d ∧ X / 2 < (d : ℝ))

lemma oddSquarefreeDyadic_def (X : ℝ) :
    oddSquarefreeDyadic X =
      (Finset.Icc 1 (Nat.floor X)).filter (fun d ↦ IsOddSquarefree d ∧ X / 2 < (d : ℝ)) := by rfl

@[grind =]
theorem mem_oddSquarefreeDyadic_iff {X : ℝ} {d : ℕ} :
    d ∈ oddSquarefreeDyadic X ↔ IsOddSquarefree d ∧ X / 2 < (d : ℝ) ∧ (d : ℝ) ≤ X := by
  simp only [oddSquarefreeDyadic_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hd1, hfl⟩, hsf, hgt⟩ ↦ ⟨hsf, hgt, (le_floor_iff_of_pos hd1).mp hfl⟩,
    fun ⟨hsf, hgt, hle⟩ ↦ ⟨⟨pos_of_isOddSquarefree hsf, Nat.le_floor hle⟩, hsf, hgt⟩⟩

/-- The dyadic window `oddSquarefreeDyadic X` is a subset of `oddSquarefreeUpTo X`. -/
theorem oddSquarefreeDyadic_subset_upTo (X : ℝ) :
    oddSquarefreeDyadic X ⊆ oddSquarefreeUpTo X := fun _ hd ↦ by
  rw [mem_oddSquarefreeDyadic_iff] at hd; exact mem_oddSquarefreeUpTo_iff.mpr ⟨hd.1, hd.2.2⟩

/-- On $[2, 3)$, the only integer in $(X / 2, X]$ is $2$ (even), so `oddSquarefreeDyadic X = ∅`. -/
theorem oddSquarefreeDyadic_eq_empty_of_two_le_lt_three {X : ℝ} (h2 : 2 ≤ X) (h3 : X < 3) :
    oddSquarefreeDyadic X = ∅ := by
  ext d; simp only [mem_oddSquarefreeDyadic_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hd, hgt, hle⟩
  have : 1 < d := by exact_mod_cast (by linarith : (1 : ℝ) < (d : ℝ))
  have : d < 3 := by exact_mod_cast (by linarith : (d : ℝ) < 3)
  have hd2 : d = 2 := by omega
  exact hd2 ▸ not_isOddSquarefree_of_even even_two <| hd2 ▸ hd

/-- For every $X \ge 3$, `oddSquarefreeDyadic X` is nonempty (using $3$ on $[3, 4)$ and Bertrand's
postulate for $X \ge 4$). -/
theorem oddSquarefreeDyadic_nonempty_of_three_le {X : ℝ} (hX : 3 ≤ X) :
    (oddSquarefreeDyadic X).Nonempty := by
  by_cases h4 : X < 4
  · exact ⟨3, mem_oddSquarefreeDyadic_iff.mpr
      ⟨isOddSquarefree_prime Nat.prime_three (by norm_num), by norm_num; linarith,
        by norm_num; linarith⟩⟩
  · push Not at h4; set m : ℕ := Nat.floor (X / 2)
    have hm2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    refine ⟨p, mem_oddSquarefreeDyadic_iff.mpr ⟨isOddSquarefree_prime hp (by omega), ?_, ?_⟩⟩
    · have := Nat.lt_floor_add_one (X / 2)
      have : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmp
      linarith
    · have : (m : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
      have : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp2m
      linarith

/-- Exact characterization of when the dyadic odd squarefree window $(X / 2, X]$ is nonempty. -/
theorem oddSquarefreeDyadic_nonempty_iff {X : ℝ} :
    (oddSquarefreeDyadic X).Nonempty ↔ (1 ≤ X ∧ X < 2) ∨ 3 ≤ X := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨1, mem_oddSquarefreeDyadic_iff.mpr
    ⟨.one, by norm_num; linarith [h2], by norm_num; linarith [h1]⟩⟩)
    oddSquarefreeDyadic_nonempty_of_three_le⟩
  rw [mem_oddSquarefreeDyadic_iff] at hd
  have h1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast pos_of_isOddSquarefree hd.1
    linarith [hd.2.2]
  by_cases h2 : X < 2
  · exact .inl ⟨h1, h2⟩
  · by_cases h3 : X < 3
    · exact absurd (mem_oddSquarefreeDyadic_iff.mpr hd)
        (by simp [oddSquarefreeDyadic_eq_empty_of_two_le_lt_three (not_lt.mp h2) h3])
    · exact .inr (not_lt.mp h3)

@[simp]
theorem natAbs_eight_mul (d : ℕ) : (8 * (d : ℤ)).natAbs = 8 * d := by
  rw [show (8 * (d : ℤ)) = ((8 * d : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]

/-- Exact characterization: $8d$ is a fundamental discriminant iff $d$ is odd and squarefree. -/
theorem isFundamentalDiscr_eight_mul_iff (d : ℕ) :
    Int.IsFundamentalDiscr (8 * (d : ℤ)) ↔ IsOddSquarefree d := by
  rw [show (8 * (d : ℤ)) = 4 * (2 * (d : ℤ)) by ring, Int.isFundamentalDiscr_four_mul,
    isOddSquarefree_iff]
  refine ⟨fun ⟨hsf, hmod⟩ ↦ ?_, fun ⟨hodd, hsf⟩ ↦ ?_⟩
  · have hsfNat : Squarefree (2 * d) := by
      have := Int.squarefree_natAbs.mpr hsf
      rwa [show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast] at this
    exact ⟨Nat.odd_iff.mpr (by omega), hsfNat.of_mul_right⟩
  · have hsfInt : Squarefree (2 * (d : ℤ)) := by
      rw [← Int.squarefree_natAbs, show (2 * (d : ℤ)) = ((2 * d : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      exact Nat.squarefree_mul_iff.mpr
        ⟨IsOddSquarefree.coprime_two ⟨hodd, hsf⟩, Nat.prime_two.squarefree, hsf⟩
    refine ⟨hsfInt, .inl ?_⟩; obtain ⟨k, rfl⟩ := hodd; omega

/-- If $d$ is odd and squarefree, then $8d$ is a fundamental discriminant. -/
theorem isFundamentalDiscr_eight_mul {d : ℕ} (hd : IsOddSquarefree d) :
    Int.IsFundamentalDiscr (8 * (d : ℤ)) := (isFundamentalDiscr_eight_mul_iff d).mpr hd

end OddSquarefree

/-! ### 2. Real primitive even quadratic Dirichlet characters $\chi_{8d}$ -/

section QuadraticCharEight

private lemma changeLevel_dvd_of_eq_intCast {R : Type*} [CommRing R] {m n : ℕ} (h : m = n)
    (χ : DirichletCharacter R m) (a : ℤ) : changeLevel (dvd_of_eq h) χ a = χ a := by
  subst h; simp [changeLevel_self]

/-- The real even quadratic Dirichlet character $\chi_{8d}$ modulo $8d$ attached to an odd
squarefree $d$, transported from `TauCeti.Multiquadratic.fundamentalDiscriminantCharCast`. -/
noncomputable def quadraticCharEight (R : Type*) [CommRing R] (d : ℕ) (hd : IsOddSquarefree d) :
    DirichletCharacter R (8 * d) :=
  changeLevel (dvd_of_eq (natAbs_eight_mul d))
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast R (8 * (d : ℤ))
      (isFundamentalDiscr_eight_mul hd))

lemma quadraticCharEight_def (R : Type*) [CommRing R] (d : ℕ) (hd : IsOddSquarefree d) :
    quadraticCharEight R d hd = changeLevel (dvd_of_eq (natAbs_eight_mul d))
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast R (8 * (d : ℤ))
        (isFundamentalDiscr_eight_mul hd)) := by rfl

/-- `quadraticCharEight` commutes with arbitrary ring homomorphisms $R \to S$. -/
@[simp]
theorem quadraticCharEight_ringHomComp {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (hd : IsOddSquarefree d) (f : R →+* S) :
    (quadraticCharEight R d hd).ringHomComp f = quadraticCharEight S d hd := by
  refine MulChar.ext' fun a ↦ ?_; obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  simp only [MulChar.ringHomComp_apply, quadraticCharEight_def]
  rw [changeLevel_dvd_of_eq_intCast (natAbs_eight_mul d),
    changeLevel_dvd_of_eq_intCast (natAbs_eight_mul d)]
  exact congrArg (fun ψ : DirichletCharacter S (8 * (d : ℤ)).natAbs ↦ ψ n)
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_ringHomComp
      (isFundamentalDiscr_eight_mul hd) f)

/-- At any integer $n$, $\chi_{8d}(n)$ equals the Kronecker symbol $(8d / n)$ cast to $R$. -/
@[simp]
theorem quadraticCharEight_intCast (R : Type*) [CommRing R] {d : ℕ} (hd : IsOddSquarefree d)
    (n : ℤ) : quadraticCharEight R d hd n = (TauCeti.kroneckerSym (8 * (d : ℤ)) n : R) := by
  rw [quadraticCharEight_def, changeLevel_dvd_of_eq_intCast (natAbs_eight_mul d),
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]

@[simp]
theorem quadraticCharEight_natCast (R : Type*) [CommRing R] {d : ℕ} (hd : IsOddSquarefree d)
    (n : ℕ) : quadraticCharEight R d hd n = (TauCeti.kroneckerSym (8 * (d : ℤ)) n : R) := by
  simpa using quadraticCharEight_intCast R hd (n : ℤ)

/-- At an odd prime $p$, $\chi_{8d}(p)$ equals the Legendre symbol $(8d / p)$ cast to $R$. -/
theorem quadraticCharEight_prime_eq_legendreSym (R : Type*) [CommRing R] {d : ℕ}
    (hd : IsOddSquarefree d) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadraticCharEight R d hd p = (legendreSym p (8 * (d : ℤ)) : R) := by
  rw [quadraticCharEight_natCast, TauCeti.kroneckerSym_eq_legendreSym _ p hp]

/-- The Kronecker symbol $(8d / 2)$ vanishes for every natural number $d$. -/
theorem kroneckerSym_eight_mul_two (d : ℕ) : TauCeti.kroneckerSym (8 * (d : ℤ)) 2 = 0 := by
  rw [TauCeti.kroneckerSym_eq_zero_iff]
  have hg : 2 ∣ (8 * (d : ℤ)).gcd 2 := Int.dvd_gcd ⟨4 * (d : ℤ), by ring⟩ (dvd_refl 2)
  intro h1; rw [h1] at hg; omega

@[simp]
theorem quadraticCharEight_two (R : Type*) [CommRing R] {d : ℕ} (hd : IsOddSquarefree d) :
    quadraticCharEight R d hd 2 = 0 := by
  have h : (quadraticCharEight R d hd) (2 : ℤ) = (TauCeti.kroneckerSym (8 * (d : ℤ)) 2 : R) :=
    quadraticCharEight_intCast R hd 2
  rw [kroneckerSym_eight_mul_two, Int.cast_zero] at h; simpa using h

/-- The character $\chi_{8d}$ is quadratic (takes values in $\{0, 1, -1\}$). -/
theorem quadraticCharEight_isQuadratic (R : Type*) [CommRing R] {d : ℕ} (hd : IsOddSquarefree d) :
    (quadraticCharEight R d hd).IsQuadratic :=
  (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic
    (isFundamentalDiscr_eight_mul hd)).changeLevel _

/-- The character $\chi_{8d}$ is even: $\chi_{8d}(-1) = 1$ (since $8d > 0$). -/
@[simp]
theorem quadraticCharEight_neg_one (R : Type*) [CommRing R] {d : ℕ} (hd : IsOddSquarefree d) :
    quadraticCharEight R d hd (-1) = 1 := by
  have hpos : (0 : ℤ) < 8 * (d : ℤ) := by have := pos_of_isOddSquarefree hd; omega
  rw [quadraticCharEight_def, changeLevel_apply_neg_one,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one,
    Int.sign_eq_one_of_pos hpos, Int.cast_one]

/-- The character $\chi_{8d}$ satisfies `DirichletCharacter.Even`. -/
theorem quadraticCharEight_even (R : Type*) [CommRing R] {d : ℕ} (hd : IsOddSquarefree d) :
    (quadraticCharEight R d hd).Even := quadraticCharEight_neg_one R hd

/-- The complex character $\chi_{8d}$ is purely real-valued. -/
@[simp]
theorem quadraticCharEight_complex_im_eq_zero {d : ℕ} (hd : IsOddSquarefree d)
    (a : ZMod (8 * d)) : (quadraticCharEight ℂ d hd a).im = 0 := by
  have h := congrArg (fun ψ : DirichletCharacter ℂ (8 * d) ↦ ψ a)
    (quadraticCharEight_ringHomComp (R := ℝ) (S := ℂ) d hd Complex.ofRealHom).symm
  rw [h]; exact Complex.ofReal_im _

section CharZero
variable {R : Type*} [CommRing R] [CharZero R]

/-- Over a characteristic-zero commutative ring, $\chi_{8d}$ has exact conductor $8d$. -/
@[simp]
theorem conductor_quadraticCharEight {d : ℕ} (hd : IsOddSquarefree d) :
    (quadraticCharEight R d hd).conductor = 8 * d := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  rw [quadraticCharEight_def, conductor_changeLevel,
    TauCeti.Multiquadratic.conductor_fundamentalDiscriminantCharCast, natAbs_eight_mul]

/-- Over a characteristic-zero commutative ring, $\chi_{8d}$ is primitive modulo $8d$. -/
theorem isPrimitive_quadraticCharEight {d : ℕ} (hd : IsOddSquarefree d) :
    (quadraticCharEight R d hd).IsPrimitive :=
  (isPrimitive_def _).mpr (conductor_quadraticCharEight hd)

/-- Over a characteristic-zero commutative ring, $\chi_{8d}$ is non-principal ($8d \ge 8$). -/
theorem quadraticCharEight_ne_one {d : ℕ} (hd : IsOddSquarefree d) :
    quadraticCharEight R d hd ≠ 1 := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  intro h1; have hc := eq_one_iff_conductor_eq_one.mp h1
  rw [conductor_quadraticCharEight hd] at hc; have := pos_of_isOddSquarefree hd; omega

end CharZero
end QuadraticCharEight

/-! ### 3. Growing prime sums and compact-support truncation -/

section PrimeSums

/-- The finite set of primes $p \le Y$. -/
noncomputable def primesUpTo (Y : ℝ) : Finset ℕ := (Finset.Icc 2 (Nat.floor Y)).filter Nat.Prime

lemma primesUpTo_def (Y : ℝ) :
    primesUpTo Y = (Finset.Icc 2 (Nat.floor Y)).filter Nat.Prime := by rfl

@[simp, grind =]
theorem mem_primesUpTo_iff {Y : ℝ} {p : ℕ} : p ∈ primesUpTo Y ↔ p.Prime ∧ (p : ℝ) ≤ Y := by
  simp only [primesUpTo_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hfl⟩, hpr⟩ ↦ ⟨hpr, (le_floor_iff_of_pos hpr.pos).mp hfl⟩,
    fun ⟨hpr, hle⟩ ↦ ⟨⟨hpr.two_le, Nat.le_floor hle⟩, hpr⟩⟩

/-- Prime summand $(\log p / \sqrt{p}) \cdot (8d / p) \cdot \widehat{f}(\log p / \log X)$. -/
noncomputable def primeSumTerm (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) (p : ℕ) : ℝ :=
  (Real.log p / Real.sqrt p) * (TauCeti.kroneckerSym (8 * (d : ℤ)) p : ℝ) *
    fHat (Real.log p / Real.log X)

lemma primeSumTerm_def (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) (p : ℕ) :
    primeSumTerm fHat d X p = (Real.log p / Real.sqrt p) *
      (TauCeti.kroneckerSym (8 * (d : ℤ)) p : ℝ) * fHat (Real.log p / Real.log X) := by rfl

@[simp]
theorem primeSumTerm_two (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) : primeSumTerm fHat d X 2 = 0 := by
  rw [primeSumTerm_def, show ((2 : ℕ) : ℤ) = 2 by rfl, kroneckerSym_eight_mul_two, Int.cast_zero,
    mul_zero, zero_mul]

/-- For odd squarefree $d$, `primeSumTerm` uses the character value `quadraticCharEight ℝ d hd`. -/
theorem primeSumTerm_eq_quadraticCharEight (fHat : ℝ → ℝ) {d : ℕ} (hd : IsOddSquarefree d)
    (X : ℝ) (p : ℕ) :
    primeSumTerm fHat d X p =
      (Real.log p / Real.sqrt p) * quadraticCharEight ℝ d hd p *
        fHat (Real.log p / Real.log X) := by
  rw [primeSumTerm_def, quadraticCharEight_natCast]

/-- Finite prime sum $\frac{2}{\log X} \sum_{p \in P} \frac{\log p}{\sqrt{p}}
\left(\frac{8d}{p}\right) \widehat{f}\!\left(\frac{\log p}{\log X}\right)$ (matching
$-B_l(d, X)$). -/
noncomputable def primeSumOfFinset (P : Finset ℕ) (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) : ℝ :=
  (2 / Real.log X) * ∑ p ∈ P, primeSumTerm fHat d X p

lemma primeSumOfFinset_def (P : Finset ℕ) (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) :
    primeSumOfFinset P fHat d X = (2 / Real.log X) * ∑ p ∈ P,
      (Real.log p / Real.sqrt p) * (TauCeti.kroneckerSym (8 * (d : ℤ)) p : ℝ) *
        fHat (Real.log p / Real.log X) := by rfl

@[simp]
theorem primeSumOfFinset_empty (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) :
    primeSumOfFinset ∅ fHat d X = 0 := by simp [primeSumOfFinset]

/-- The growing truncated prime sum over all primes $p \le X^\sigma$. -/
noncomputable def primeSumTrunc (σ : ℝ) (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) : ℝ :=
  primeSumOfFinset (primesUpTo (X ^ σ)) fHat d X

lemma primeSumTrunc_def (σ : ℝ) (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) :
    primeSumTrunc σ fHat d X =
      primeSumOfFinset ((Finset.Icc 2 (Nat.floor (X ^ σ))).filter Nat.Prime) fHat d X := by rfl

/-- Full infinite prime sum over `Nat.Primes` (guard with `Summable` or bounded support). -/
noncomputable def primeSumTsum (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) : ℝ :=
  (2 / Real.log X) * ∑' p : Nat.Primes, primeSumTerm fHat d X (p : ℕ)

lemma primeSumTsum_def (fHat : ℝ → ℝ) (d : ℕ) (X : ℝ) :
    primeSumTsum fHat d X = (2 / Real.log X) * ∑' p : Nat.Primes,
      (Real.log (p : ℕ) / Real.sqrt (p : ℕ)) *
        (TauCeti.kroneckerSym (8 * (d : ℤ)) (p : ℕ) : ℝ) *
        fHat (Real.log (p : ℕ) / Real.log X) := by rfl

/-- If $X > 1$ and $\widehat{f}$ vanishes outside $[-s, s]$, `primeSumTerm` vanishes for
$p > X^s$. -/
theorem primeSumTerm_eq_zero_of_lt_prime {fHat : ℝ → ℝ} {s X : ℝ} (hX : 1 < X)
    (hf : ∀ x : ℝ, s < |x| → fHat x = 0) (d : ℕ) {p : ℕ} (hgt : X ^ s < (p : ℝ)) :
    primeSumTerm fHat d X p = 0 := by
  have hXpos : 0 < X := by linarith
  have hlogLt := Real.log_lt_log (Real.rpow_pos_of_pos hXpos s) hgt
  rw [Real.log_rpow hXpos] at hlogLt
  have habs : s < |Real.log (p : ℝ) / Real.log X| :=
    ((lt_div_iff₀ (Real.log_pos hX)).mpr hlogLt).trans_le (le_abs_self _)
  rw [primeSumTerm_def, hf _ habs, mul_zero]

private noncomputable def primesFinsetSubtype (Y : ℝ) : Finset Nat.Primes :=
  (primesUpTo Y).attach.map
    ⟨fun q ↦ ⟨q.1, (mem_primesUpTo_iff.mp q.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma mem_primesFinsetSubtype_iff {Y : ℝ} {p : Nat.Primes} :
    p ∈ primesFinsetSubtype Y ↔ (p : ℝ) ≤ Y := by
  simp only [primesFinsetSubtype, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨fun ⟨⟨q, hq⟩, hqp⟩ ↦ ?_,
    fun hle ↦ ⟨⟨p.1, mem_primesUpTo_iff.mpr ⟨p.2, hle⟩⟩, Subtype.ext rfl⟩⟩
  have hval : q = (p : ℕ) := Subtype.mk.inj hqp
  subst hval; exact (mem_primesUpTo_iff.mp hq).2

/-- Under a bounded support radius $s$ and $X > 1$, the prime series is unconditionally `Summable`.
-/
theorem summable_primeSumTerm_of_support_le {fHat : ℝ → ℝ} {s X : ℝ} (hX : 1 < X)
    (hf : ∀ x : ℝ, s < |x| → fHat x = 0) (d : ℕ) :
    Summable (fun p : Nat.Primes ↦ primeSumTerm fHat d X (p : ℕ)) :=
  summable_of_ne_finset_zero (s := primesFinsetSubtype (X ^ s)) fun p hp ↦
    primeSumTerm_eq_zero_of_lt_prime hX hf d (not_le.mp (by rwa [← mem_primesFinsetSubtype_iff]))

/-- **Exact compact-support truncation identity**: if $X > 1$ and $\widehat{f}$ vanishes outside
$[-s, s]$, `primeSumTsum fHat d X` equals `primeSumTrunc s fHat d X` (primes $p \le X^s$). -/
theorem primeSumTsum_eq_primeSumTrunc {fHat : ℝ → ℝ} {s X : ℝ} (hX : 1 < X)
    (hf : ∀ x : ℝ, s < |x| → fHat x = 0) (d : ℕ) :
    primeSumTsum fHat d X = primeSumTrunc s fHat d X := by
  rw [primeSumTsum, primeSumTrunc, primeSumOfFinset]; congr 1
  rw [tsum_eq_sum (s := primesFinsetSubtype (X ^ s))]
  · rw [primesFinsetSubtype, Finset.sum_map]
    exact Finset.sum_attach (primesUpTo (X ^ s)) (fun q ↦ primeSumTerm fHat d X q)
  · exact fun p hp ↦ primeSumTerm_eq_zero_of_lt_prime hX hf d
      (not_le.mp (by rwa [← mem_primesFinsetSubtype_iff]))

/-- Explicit `Finset` form of `primeSumTsum_eq_primeSumTrunc`. -/
theorem primeSumTsum_eq_primeSumOfFinset {fHat : ℝ → ℝ} {s X : ℝ} (hX : 1 < X)
    (hf : ∀ x : ℝ, s < |x| → fHat x = 0) (d : ℕ) :
    primeSumTsum fHat d X =
      primeSumOfFinset ((Finset.Icc 2 (Nat.floor (X ^ s))).filter Nat.Prime) fHat d X :=
  primeSumTsum_eq_primeSumTrunc hX hf d

/-- Once $\sigma \ge s$, `primeSumTrunc σ` stabilizes at `primeSumTrunc s`. -/
theorem primeSumTrunc_eq_of_le {fHat : ℝ → ℝ} {s σ X : ℝ} (hX : 1 < X) (hσ : s ≤ σ)
    (hf : ∀ x : ℝ, s < |x| → fHat x = 0) (d : ℕ) :
    primeSumTrunc σ fHat d X = primeSumTrunc s fHat d X := by
  have hfσ : ∀ x : ℝ, σ < |x| → fHat x = 0 := fun x hx ↦ hf x (hσ.trans_lt hx)
  rw [← primeSumTsum_eq_primeSumTrunc hX hfσ d, primeSumTsum_eq_primeSumTrunc hX hf d]

end PrimeSums

/-! ### 4. Canonical Katz–Sarnak $n$-level densities -/

section KatzSarnak

/-- An $n$-tuple of zero indices $j : \mathrm{Fin}\, n \to \iota$ is **admissible** if injective. -/
@[expose] def IsAdmissibleZeroTuple {n : ℕ} {ι : Type*} (j : Fin n → ι) : Prop :=
  Function.Injective j

lemma isAdmissibleZeroTuple_def {n : ℕ} {ι : Type*} (j : Fin n → ι) :
    IsAdmissibleZeroTuple j = Function.Injective j := by rfl

@[simp, grind =]
theorem isAdmissibleZeroTuple_iff {n : ℕ} {ι : Type*} (j : Fin n → ι) :
    IsAdmissibleZeroTuple j ↔ Function.Injective j := by rfl

/-- `IsAdmissibleZeroTuple` is decidable when `ι` has decidable equality. -/
instance instDecidablePredIsAdmissibleZeroTuple {n : ℕ} {ι : Type*} [DecidableEq ι] :
    DecidablePred (IsAdmissibleZeroTuple (n := n) (ι := ι)) := fun j ↦
  decidable_of_iff (∀ a b : Fin n, j a = j b → a = b) (isAdmissibleZeroTuple_iff j).symm

/-- Signed admissibility ($j_a \neq \pm j_b$ for $a \neq b$) for symmetric zero indexings. -/
@[expose] def IsSignedAdmissibleZeroTuple {n : ℕ} {ι : Type*} [Neg ι] (j : Fin n → ι) : Prop :=
  ∀ a b : Fin n, a ≠ b → j a ≠ j b ∧ j a ≠ -j b

@[grind =]
theorem isSignedAdmissibleZeroTuple_iff {n : ℕ} {ι : Type*} [Neg ι] (j : Fin n → ι) :
    IsSignedAdmissibleZeroTuple j ↔ ∀ a b : Fin n, a ≠ b → j a ≠ j b ∧ j a ≠ -j b := by rfl

/-- Every signed-admissible zero tuple is admissible (injective). -/
theorem isAdmissibleZeroTuple_of_isSigned {n : ℕ} {ι : Type*} [Neg ι] {j : Fin n → ι}
    (hj : IsSignedAdmissibleZeroTuple j) : IsAdmissibleZeroTuple j := fun a b hab ↦ by
  by_contra hne; exact (hj a b hne).1 hab

/-- On $\mathbb{Z}$, $j$ is signed-admissible iff `Int.natAbs ∘ j` is injective. -/
theorem isSignedAdmissibleZeroTuple_int_iff {n : ℕ} (j : Fin n → ℤ) :
    IsSignedAdmissibleZeroTuple j ↔ Function.Injective (fun a ↦ (j a).natAbs) := by
  refine ⟨fun hj a b hab ↦ ?_, fun hj a b hne ↦
    ⟨fun h ↦ hne (hj (by simp [h])), fun h ↦ hne (hj (by simp [h]))⟩⟩
  by_contra hne
  rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h
  · exact (hj a b hne).1 h
  · exact (hj a b hne).2 h

/-- The finite set of injective $n$-tuples taking values in a finite zero-index set $J$. -/
def admissibleZeroTuples {ι : Type*} [DecidableEq ι] (n : ℕ) (J : Finset ι) : Finset (Fin n → ι) :=
  (Fintype.piFinset fun _ : Fin n ↦ J).filter IsAdmissibleZeroTuple

lemma admissibleZeroTuples_def {ι : Type*} [DecidableEq ι] (n : ℕ) (J : Finset ι) :
    admissibleZeroTuples n J =
      (Fintype.piFinset fun _ : Fin n ↦ J).filter IsAdmissibleZeroTuple := by rfl

@[grind =]
theorem mem_admissibleZeroTuples_iff {ι : Type*} [DecidableEq ι] {n : ℕ} {J : Finset ι}
    {j : Fin n → ι} :
    j ∈ admissibleZeroTuples n J ↔ (∀ i : Fin n, j i ∈ J) ∧ IsAdmissibleZeroTuple j := by
  simp [admissibleZeroTuples_def]

/-- The number of admissible $n$-tuples in a finite set $J$ is $|J|^{\underline{n}}$. -/
theorem card_admissibleZeroTuples {ι : Type*} [DecidableEq ι] (n : ℕ) (J : Finset ι) :
    (admissibleZeroTuples n J).card = J.card.descFactorial n := by
  let e : {j : Fin n → ι // j ∈ admissibleZeroTuples n J} ≃ (Fin n ↪ {x : ι // x ∈ J}) :=
    { toFun := fun j ↦ ⟨fun i ↦ ⟨j.1 i, (mem_admissibleZeroTuples_iff.mp j.2).1 i⟩,
        fun _ _ h ↦ (mem_admissibleZeroTuples_iff.mp j.2).2 (Subtype.mk.inj h)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, mem_admissibleZeroTuples_iff.mpr
        ⟨fun i ↦ (f i).2, fun _ _ h ↦ f.injective (Subtype.ext h)⟩⟩
      left_inv := fun _ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }
  have hc := Fintype.card_congr e
  rwa [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] at hc

/-- **Katz–Sarnak $n$-level density** over a finite family $G$, with zero sets $J(g)$, ordinates
$\gamma(g, t)$, scaling parameter $R > 1$, and test functions $f_1, \dots, f_n$. Guard theorems
with `G.Nonempty` (so $|G| > 0$) and `1 < R` (so $\log R > 0$). -/
noncomputable def katzSarnakNLevelDensity {α ι : Type*} [DecidableEq ι] {n : ℕ}
    (G : Finset α) (J : α → Finset ι) (γ : α → ι → ℝ) (R : ℝ) (f : Fin n → ℝ → ℝ) : ℝ :=
  (G.card : ℝ)⁻¹ * ∑ g ∈ G, ∑ j ∈ admissibleZeroTuples n (J g),
    ∏ i : Fin n, f i ((Real.log R / (2 * Real.pi)) * γ g (j i))

section DensityProps
variable {α ι : Type*} [DecidableEq ι]

lemma katzSarnakNLevelDensity_def {n : ℕ} (G : Finset α) (J : α → Finset ι) (γ : α → ι → ℝ)
    (R : ℝ) (f : Fin n → ℝ → ℝ) :
    katzSarnakNLevelDensity G J γ R f = (G.card : ℝ)⁻¹ * ∑ g ∈ G,
      ∑ j ∈ admissibleZeroTuples n (J g),
        ∏ i : Fin n, f i ((Real.log R / (2 * Real.pi)) * γ g (j i)) := by rfl

/-- For $n = 0$ and a nonempty family $G$, the $0$-level density equals $1$. -/
theorem katzSarnakNLevelDensity_zero {G : Finset α} (hG : G.Nonempty) (J : α → Finset ι)
    (γ : α → ι → ℝ) (R : ℝ) (f : Fin 0 → ℝ → ℝ) : katzSarnakNLevelDensity G J γ R f = 1 := by
  rw [katzSarnakNLevelDensity_def]
  have hcard : (G.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.card_pos.ne'
  have hsum : ∀ g ∈ G, ∑ _j ∈ admissibleZeroTuples 0 (J g), (1 : ℝ) = 1 := fun g _ ↦ by
    rw [Finset.sum_const, card_admissibleZeroTuples, Nat.descFactorial_zero, nsmul_eq_mul,
      Nat.cast_one, mul_one]
  simp only [Finset.univ_eq_empty, Finset.prod_empty]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]

/-- For $n = 1$, the $1$-level density simplifies to a single sum over $t \in J(g)$. -/
theorem katzSarnakNLevelDensity_one (G : Finset α) (J : α → Finset ι) (γ : α → ι → ℝ) (R : ℝ)
    (f : Fin 1 → ℝ → ℝ) :
    katzSarnakNLevelDensity G J γ R f =
      (G.card : ℝ)⁻¹ * ∑ g ∈ G, ∑ t ∈ J g, f 0 ((Real.log R / (2 * Real.pi)) * γ g t) := by
  rw [katzSarnakNLevelDensity_def]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_bij (fun j _ ↦ j 0) ?_ ?_ ?_ ?_
  · exact fun j hj ↦ (mem_admissibleZeroTuples_iff.mp hj).1 0
  · intro _ _ _ _ h; ext i; rw [Fin.eq_zero i]; exact h
  · intro t ht; exact ⟨fun _ ↦ t, mem_admissibleZeroTuples_iff.mpr
      ⟨fun _ ↦ ht, fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩, rfl⟩
  · intro _ _; simp

/-- Nonnegativity of `katzSarnakNLevelDensity` for nonnegative test functions. -/
theorem katzSarnakNLevelDensity_nonneg {n : ℕ} (G : Finset α) (J : α → Finset ι) (γ : α → ι → ℝ)
    (R : ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ i x, 0 ≤ f i x) :
    0 ≤ katzSarnakNLevelDensity G J γ R f := by
  rw [katzSarnakNLevelDensity_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hf i _)

/-- If every test function $f_i$ is even, negating $\gamma$ preserves the density. -/
theorem katzSarnakNLevelDensity_even_neg {n : ℕ} (G : Finset α) (J : α → Finset ι) (γ : α → ι → ℝ)
    (R : ℝ) {f : Fin n → ℝ → ℝ} (hfeven : ∀ i x, f i (-x) = f i x) :
    katzSarnakNLevelDensity G J (fun g t ↦ -γ g t) R f = katzSarnakNLevelDensity G J γ R f := by
  rw [katzSarnakNLevelDensity_def, katzSarnakNLevelDensity_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [mul_neg, hfeven]

/-- On constant test functions $f_i \equiv 1$, the density averages $|J(g)|^{\underline{n}}$. -/
theorem katzSarnakNLevelDensity_const_one {n : ℕ} (G : Finset α) (J : α → Finset ι)
    (γ : α → ι → ℝ) (R : ℝ) :
    katzSarnakNLevelDensity G J γ R (fun (_ : Fin n) _ ↦ 1) =
      (G.card : ℝ)⁻¹ * ∑ g ∈ G, ((J g).card.descFactorial n : ℝ) := by
  rw [katzSarnakNLevelDensity_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [card_admissibleZeroTuples]

end DensityProps
end KatzSarnak

/-! ### 5. Under standard Lean axioms, link with `GeneralizedRiemannHypothesis` -/

section GRHLink
open scoped ComplexOrder

/-- Under `GeneralizedRiemannHypothesis`, every $\chi_{8d}$ satisfies
`DirichletCharacter.RiemannHypothesis`. -/
theorem riemannHypothesis_quadraticCharEight_of_grh (hgrh : GeneralizedRiemannHypothesis)
    {d : ℕ} (hd : IsOddSquarefree d) :
    @DirichletCharacter.RiemannHypothesis (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) :=
  @GeneralizedRiemannHypothesis.dirichlet hgrh (8 * d) hd.neZero_eight_mul
    (quadraticCharEight ℂ d hd)

/-- Under `GeneralizedRiemannHypothesis`, every nontrivial zero of $L(s, \chi_{8d})$ in
$0 < \mathrm{Re}(s) < 1$ satisfies $\mathrm{Re}(s) = 1 / 2$ and $s = 1 / 2 + i \gamma$ with real
$\gamma = \mathrm{Im}(s)$. -/
theorem criticalStrip_zero_eq_half_add_im_mul_I_of_grh (hgrh : GeneralizedRiemannHypothesis)
    {d : ℕ} (hd : IsOddSquarefree d) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hL : @DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) s = 0) :
    s.re = 1 / 2 ∧ s = (1 / 2 : ℂ) + (s.im : ℂ) * Complex.I := by
  have hre : s.re = 1 / 2 := riemannHypothesis_quadraticCharEight_of_grh hgrh hd s hs₀ hs₁ hL
  exact ⟨hre, Complex.ext (by simp [hre]) (by simp)⟩

/-- Under `GeneralizedRiemannHypothesis`, $L(s, \chi_{8d}) \neq 0$ for $\mathrm{Re}(s) > 1/2$. -/
theorem quadraticCharEight_LFunction_ne_zero_of_half_lt_re_of_grh
    (hgrh : GeneralizedRiemannHypothesis) {d : ℕ} (hd : IsOddSquarefree d) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    @DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) s ≠ 0 := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  exact hgrh.LFunction_ne_zero_of_half_lt_re_of_ne_one (quadraticCharEight_ne_one hd) hs

/-- Under `GeneralizedRiemannHypothesis`, $L(\beta, \chi_{8d}) > 0$ for every real $\beta > 1/2$. -/
theorem quadraticCharEight_LFunction_pos_of_grh (hgrh : GeneralizedRiemannHypothesis)
    {d : ℕ} (hd : IsOddSquarefree d) {β : ℝ} (hβ : 1 / 2 < β) :
    0 < @DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) β := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  exact hgrh.LFunction_pos_of_isQuadratic (quadraticCharEight_isQuadratic ℂ hd)
    (quadraticCharEight_ne_one hd) hβ

/-- Under `GeneralizedRiemannHypothesis`, $L(1 / 2, \chi_{8d}) \ge 0$ (in `ComplexOrder`). -/
theorem quadraticCharEight_LFunction_nonneg_half_of_grh (hgrh : GeneralizedRiemannHypothesis)
    {d : ℕ} (hd : IsOddSquarefree d) :
    0 ≤ @DirichletCharacter.LFunction (8 * d) hd.neZero_eight_mul
      (quadraticCharEight ℂ d hd) (1 / 2) := by
  have : NeZero (8 * d) := hd.neZero_eight_mul
  exact (riemannHypothesis_quadraticCharEight_of_grh hgrh hd).LFunction_nonneg_half_of_isQuadratic
    (quadraticCharEight_isQuadratic ℂ hd) (quadraticCharEight_ne_one hd)

end GRHLink

/-! ### 6. Concrete nontrivial and negative witnesses -/

section Witnesses

private lemma kroneckerSym_eight_three : TauCeti.kroneckerSym (8 * (1 : ℤ)) 3 = -1 := by
  change TauCeti.kroneckerSym (8 * 1) ((3 : ℕ) : ℤ) = -1
  rw [mul_one, TauCeti.kroneckerSym_eq_jacobiSym 8 (by decide : _root_.Odd (3 : ℕ)),
    jacobiSym.mod_left, show (8 : ℤ) % (3 : ℕ) = 2 by norm_num,
    jacobiSym.at_two (by decide : _root_.Odd (3 : ℕ))]
  decide

/-- Concrete witness at $d = 1$ ($8d = 8$): $8$ is a fundamental discriminant, and over every
characteristic-zero commutative ring $\chi_8$ has conductor $8$, is primitive, quadratic, even
($\chi_8(-1) = 1$), and satisfies $\chi_8(3) = -1$. -/
private theorem quadraticCharEight_one_witness (R : Type*) [CommRing R] [CharZero R] :
    Int.IsFundamentalDiscr 8 ∧ (quadraticCharEight R 1 .one).conductor = 8 ∧
      (quadraticCharEight R 1 .one).IsPrimitive ∧ (quadraticCharEight R 1 .one).IsQuadratic ∧
      quadraticCharEight R 1 .one (-1) = 1 ∧ quadraticCharEight R 1 .one 3 = -1 := by
  refine ⟨by simpa using isFundamentalDiscr_eight_mul .one, by simp,
    isPrimitive_quadraticCharEight .one, quadraticCharEight_isQuadratic R .one,
    quadraticCharEight_neg_one R .one, ?_⟩
  have h : (quadraticCharEight R 1 .one) (3 : ℕ) = (TauCeti.kroneckerSym (8 * (1 : ℤ)) 3 : R) :=
    quadraticCharEight_natCast R .one 3
  rw [kroneckerSym_eight_three, Int.cast_neg, Int.cast_one] at h; simpa using h

/-- $3$ is odd and squarefree. -/
theorem isOddSquarefree_three : IsOddSquarefree 3 :=
  isOddSquarefree_prime Nat.prime_three (by norm_num)

/-- Concrete witness at $d = 3$ ($8d = 24$): $24$ is a fundamental discriminant, and over every
characteristic-zero commutative ring $\chi_{24}$ has conductor $24$, is primitive, and even. -/
private theorem quadraticCharEight_three_witness (R : Type*) [CommRing R] [CharZero R] :
    Int.IsFundamentalDiscr 24 ∧ (quadraticCharEight R 3 isOddSquarefree_three).conductor = 24 ∧
      (quadraticCharEight R 3 isOddSquarefree_three).IsPrimitive ∧
      quadraticCharEight R 3 isOddSquarefree_three (-1) = 1 :=
  ⟨by simpa using isFundamentalDiscr_eight_mul isOddSquarefree_three, by simp,
    isPrimitive_quadraticCharEight isOddSquarefree_three,
    quadraticCharEight_neg_one R isOddSquarefree_three⟩

/-- Negative witness: $2$ is even, hence not odd squarefree. -/
theorem not_isOddSquarefree_two : ¬ IsOddSquarefree 2 := not_isOddSquarefree_of_even even_two

/-- Negative witness: $9 = 3^2$ is odd but not squarefree. -/
theorem not_isOddSquarefree_nine : ¬ IsOddSquarefree 9 := by
  simpa using not_isOddSquarefree_mul_sq (k := 3) (m := 1) (by norm_num)

/-- Negative witness: $16 = 8 \cdot 2$ is not a fundamental discriminant. -/
theorem not_isFundamentalDiscr_sixteen : ¬ Int.IsFundamentalDiscr 16 := by
  rw [show (16 : ℤ) = 8 * (2 : ℕ) by norm_num, isFundamentalDiscr_eight_mul_iff]
  exact not_isOddSquarefree_two

/-- Negative witness: $72 = 8 \cdot 9$ is not a fundamental discriminant. -/
theorem not_isFundamentalDiscr_seventy_two : ¬ Int.IsFundamentalDiscr 72 := by
  rw [show (72 : ℤ) = 8 * (9 : ℕ) by norm_num, isFundamentalDiscr_eight_mul_iff]
  exact not_isOddSquarefree_nine

/-- Concrete window evaluation: `oddSquarefreeUpTo 3 = {1, 3}`. -/
theorem oddSquarefreeUpTo_three : oddSquarefreeUpTo 3 = {1, 3} := by
  ext d; simp only [mem_oddSquarefreeUpTo_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hd, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := pos_of_isOddSquarefree hd; have : d ≤ 3 := by exact_mod_cast hle
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
    · exact .inl rfl
    · exact absurd hd not_isOddSquarefree_two
    · exact .inr rfl
  · rcases h with rfl | rfl
    · exact ⟨.one, by norm_num⟩
    · exact ⟨isOddSquarefree_three, by norm_num⟩

/-- Concrete dyadic gap witness: `oddSquarefreeDyadic 2 = ∅`. -/
theorem oddSquarefreeDyadic_two : oddSquarefreeDyadic 2 = ∅ :=
  oddSquarefreeDyadic_eq_empty_of_two_le_lt_three le_rfl (by norm_num)

/-- Non-vacuous exact evaluation of `primeSumTsum` at $(d, X) = (1, 4)$ with $\widehat{f} =
\mathbf{1}_{[-1, 1]}$: the only active prime is $p = 3$ with $(8 / 3) = -1$. -/
theorem primeSumTsum_indicator_one_four_eq :
    primeSumTsum (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 4 =
      -(2 / Real.log 4) * (Real.log 3 / Real.sqrt 3) := by
  have hf : ∀ x : ℝ, (1 : ℝ) < |x| →
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x = 0 := fun x hx ↦
    Set.indicator_of_notMem (fun hmem ↦ by linarith [abs_le.mpr (Set.mem_Icc.mp hmem)]) _
  rw [primeSumTsum_eq_primeSumOfFinset (s := 1) (by norm_num) hf 1]
  have hP : (Finset.Icc 2 (Nat.floor ((4 : ℝ) ^ (1 : ℝ)))).filter Nat.Prime = {2, 3} := by
    rw [show Nat.floor ((4 : ℝ) ^ (1 : ℝ)) = 4 by norm_num]; decide
  rw [hP, primeSumOfFinset, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3), primeSumTerm_two, zero_add]
  have hmem : Real.log 3 / Real.log 4 ∈ Set.Icc (-1 : ℝ) 1 := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log 3 / Real.log 4 := div_nonneg (Real.log_nonneg (by norm_num)) hlog4.le
    exact ⟨by linarith, (div_le_one hlog4).mpr (Real.log_le_log (by norm_num) (by norm_num))⟩
  rw [primeSumTerm_def, show ((3 : ℕ) : ℤ) = 3 by rfl, show (8 * (1 : ℕ) : ℤ) = 8 * (1 : ℤ) by ring,
    kroneckerSym_eight_three]
  simp only [Nat.cast_ofNat, Set.indicator_of_mem hmem, Int.cast_neg, Int.cast_one]; ring

/-- Non-vacuity of `primeSumTsum`: strictly negative (hence nonzero) at $(d, X) = (1, 4)$. -/
theorem primeSumTsum_indicator_one_four_neg :
    primeSumTsum (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 1 4 < 0 := by
  rw [primeSumTsum_indicator_one_four_eq]
  have h1 : 0 < 2 / Real.log 4 := div_pos two_pos (Real.log_pos (by norm_num))
  have h2 : 0 < Real.log 3 / Real.sqrt 3 :=
    div_pos (Real.log_pos (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  linarith [mul_pos h1 h2]

/-- Concrete nontrivial witness for `katzSarnakNLevelDensity` on `oddSquarefreeUpTo 3 = {1, 3}` at
$n = 2$ and $R = \exp(2\pi)$: with $3$ zero indices per character, the density equals $6$. -/
private theorem katzSarnakNLevelDensity_witness :
    katzSarnakNLevelDensity (oddSquarefreeUpTo 3)
      (fun _ ↦ ({0, 1, 2} : Finset ℕ)) (fun _ t ↦ (t : ℝ)) (Real.exp (2 * Real.pi))
      (fun (_ : Fin 2) _ ↦ (1 : ℝ)) = 6 := by
  rw [katzSarnakNLevelDensity_const_one, oddSquarefreeUpTo_three]
  norm_num [Nat.descFactorial_succ]

end Witnesses

end PaperLib.DirichletCharacter
