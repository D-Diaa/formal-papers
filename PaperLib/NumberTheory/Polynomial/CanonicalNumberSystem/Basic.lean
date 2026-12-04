module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial Canonical Number Systems: Block Sums, Uniqueness, Shift, Roots, and Power Composition

This module develops the foundational algebraic theory of polynomial canonical number systems over
$\mathbb{Z}[X]$, together with coefficient-restricted block polynomials over arbitrary associative
rings:

1. **Block polynomials over an associative ring**: the coefficient-membership predicate
   `PaperLib.Polynomial.MemCoeffs` over any ring $R$, and the exact coefficient, `degree`,
   `natDegree`, and nonvanishing laws for block sums $\sum_{j=0}^n f_j X^{j d}$ when
   $\deg(f_j) < d$.
2. **Polynomial canonical number systems over $\mathbb{Z}[X]$**: the canonical digit set
   `PaperLib.Polynomial.cnsDigits` $D_p = \{0, \dots, |p(0)| - 1\}$, non-negative
   bounded-coefficient polynomials `PaperLib.Polynomial.MemCNSCoeffs`, finite digit representations
   `PaperLib.Polynomial.HasCNSRep`, canonical polynomial representatives
   `PaperLib.Polynomial.IsCNSPoly` and `PaperLib.Polynomial.cnsPoly`, the set of representable
   integers `PaperLib.Polynomial.cnsRepresentable`, uniqueness of bounded-coefficient
   representatives modulo $p$, and minimal representation length `PaperLib.Polynomial.cnsLen`.
3. **Low-digit shift formulas**: constant-term vanishing of `cnsPoly p (q * p.eval 0)`, length
   lower bound $2 \le \ell_p(q p(0))$ for $q \ne 0$, and preservation of representability, canonical
   polynomials (shifted by $C(r)$), and representation lengths under adding any digit $r \in D_p$.
4. **Simple complex roots criterion**: the complex zero locus `PaperLib.Polynomial.complexRoots`,
   complex separability `PaperLib.Polynomial.HasSimpleComplexRoots`, characterization via root
   multiplicities, and verification of `PaperLib.Polynomial.IsCNSPoly` by evaluation on all
   complex roots of a monic separable base polynomial.
5. **Power composition $p(X^k)$**: invariance of `PaperLib.Polynomial.cnsDigits`, functoriality of
   `PaperLib.Polynomial.IsCNSPoly`, `PaperLib.Polynomial.cnsRepresentable`, and
   `PaperLib.Polynomial.cnsPoly` under $X \mapsto X^k$, the length transformation
   $\ell_{p(X^k)}(z) = k (\ell_p(z) - 1) + 1$, its congruence $\ell_{p(X^k)}(z) \equiv 1 \pmod k$,
   and explicit interleaved-zero digit witnesses.

## Main definitions

- `PaperLib.Polynomial.MemCoeffs`, `PaperLib.Polynomial.cnsDigits`,
  `PaperLib.Polynomial.MemCNSCoeffs`, `PaperLib.Polynomial.HasCNSRep`,
  `PaperLib.Polynomial.IsCNSPoly`, `PaperLib.Polynomial.cnsRepresentable`,
  `PaperLib.Polynomial.cnsPoly`, `PaperLib.Polynomial.cnsLen`,
  `PaperLib.Polynomial.complexRoots`, `PaperLib.Polynomial.HasSimpleComplexRoots`.

## Main results

- `PaperLib.Polynomial.coeff_sum_mul_X_pow`, `PaperLib.Polynomial.memCoeffs_sum_mul_X_pow`,
  `PaperLib.Polynomial.degree_sum_mul_X_pow`, `PaperLib.Polynomial.natDegree_sum_mul_X_pow`,
  `PaperLib.Polynomial.sum_mul_X_pow_ne_zero`.
- `PaperLib.Polynomial.eq_of_memCNSCoeffs_of_dvd_sub`, `PaperLib.Polynomial.IsCNSPoly.unique`,
  `PaperLib.Polynomial.cnsPoly_eq_zero_iff`, `PaperLib.Polynomial.cnsLen_eq_natDegree_add_one`,
  `PaperLib.Polynomial.hasCNSRep_cnsLen_toNat_coeff`,
  `PaperLib.Polynomial.coeff_cnsPoly_cnsLen_sub_one_ne_zero`,
  `PaperLib.Polynomial.HasCNSRep.natCast_eq_coeff_cnsPoly`.
- `PaperLib.Polynomial.two_le_cnsLen_mul_eval_zero`,
  `PaperLib.Polynomial.coeff_zero_cnsPoly_mul_eval_zero`,
  `PaperLib.Polynomial.cnsRepresentable_mul_eval_zero_add`,
  `PaperLib.Polynomial.cnsPoly_mul_eval_zero_add`,
  `PaperLib.Polynomial.cnsLen_mul_eval_zero_add`,
  `PaperLib.Polynomial.exists_hasCNSRep_mul_eval_zero_add`,
  `PaperLib.Polynomial.cnsRepresentable_mul_abs_eval_zero_add`.
- `PaperLib.Polynomial.hasSimpleComplexRoots_iff_rootMultiplicity_le_one`,
  `PaperLib.Polynomial.hasSimpleComplexRoots_iff_rootMultiplicity_eq_one`,
  `PaperLib.Polynomial.isCNSPoly_of_aeval_complexRoots`,
  `PaperLib.Polynomial.cnsRepresentable_of_aeval_complexRoots`,
  `PaperLib.Polynomial.cnsPoly_eq_of_aeval_complexRoots`.
- `PaperLib.Polynomial.Monic.comp_X_pow`, `PaperLib.Polynomial.cnsDigits_comp_X_pow`,
  `PaperLib.Polynomial.isCNSPoly_comp_X_pow`,
  `PaperLib.Polynomial.cnsRepresentable_subset_comp_X_pow`,
  `PaperLib.Polynomial.cnsPoly_comp_X_pow`, `PaperLib.Polynomial.cnsLen_comp_X_pow`,
  `PaperLib.Polynomial.cnsLen_comp_X_pow_modEq`, `PaperLib.Polynomial.HasCNSRep.comp_X_pow`.

## References

- Henri Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in
  Mathematics 138, Springer, 1993, DOI:10.1007/978-3-662-02945-9.
- B. Kovács, *Canonical number systems in algebraic number fields*, Acta Mathematica Academiae
  Scientiarum Hungaricae 37 (1981), 405–407, DOI:10.1007/bf01895142.
- I. Kátai and B. Kovács, *Canonical number systems in imaginary quadratic fields*, Acta
  Mathematica Academiae Scientiarum Hungaricae 37 (1981), 159–164, DOI:10.1007/bf01904880.
-/

public section

open Polynomial

namespace PaperLib.Polynomial

/-! ### Block polynomials over an arbitrary associative ring -/

section BlockPolynomials

variable {R : Type*} [Ring R]

/-- Predicate asserting that every coefficient of `f : R[X]` belongs to `D : Set R`. -/
@[expose]
def MemCoeffs (D : Set R) (f : R[X]) : Prop := ∀ k : ℕ, f.coeff k ∈ D

/-- Definitional formula for `PaperLib.Polynomial.MemCoeffs`. -/
theorem memCoeffs_def (D : Set R) (f : R[X]) : MemCoeffs D f = ∀ k : ℕ, f.coeff k ∈ D := rfl

@[grind =]
theorem memCoeffs_iff {D : Set R} {f : R[X]} : MemCoeffs D f ↔ ∀ k : ℕ, f.coeff k ∈ D := Iff.rfl

/-- The zero polynomial has coefficients in `D` whenever `0 ∈ D`. -/
theorem memCoeffs_zero {D : Set R} (h0 : (0 : R) ∈ D) : MemCoeffs D (0 : R[X]) :=
  fun k ↦ by simpa only [coeff_zero] using h0

/-- A constant polynomial `C a` has coefficients in `D` whenever `0 ∈ D` and `a ∈ D`. -/
theorem memCoeffs_C {D : Set R} {a : R} (h0 : (0 : R) ∈ D) (ha : a ∈ D) :
    MemCoeffs D (C a) := by
  intro k; rw [coeff_C]; split_ifs <;> assumption

/-- Multiplying on the right by `X ^ m` preserves `PaperLib.Polynomial.MemCoeffs D` whenever
`0 ∈ D`. -/
theorem memCoeffs_mul_X_pow {D : Set R} {f : R[X]} (h0 : (0 : R) ∈ D) (hf : MemCoeffs D f)
    (m : ℕ) : MemCoeffs D (f * X ^ m) := by
  intro k; rw [coeff_mul_X_pow']; split_ifs
  · exact hf (k - m)
  · exact h0

private lemma le_sub_mul_of_lt_div {k d j : ℕ} (hj : j < k / d) : d ≤ k - j * d := by
  have h1 : (j + 1) * d ≤ k / d * d := Nat.mul_le_mul_right d hj
  have h2 : (j + 1) * d = j * d + d := by ring
  have h3 : k / d * d ≤ k := Nat.div_mul_le_self k d
  omega

/-- In a block sum $\sum_{j=0}^n f_j X^{j d}$ with $1 \le d$ and $\deg(f_j) < d$ for all
$j \le n$, the $k$-th coefficient equals the $(k \bmod d)$-th coefficient of
$f_{\lfloor k / d \rfloor}$ when $k / d \le n$, and $0$ otherwise. -/
theorem coeff_sum_mul_X_pow {n d : ℕ} (hd : 1 ≤ d) {f : ℕ → R[X]}
    (hdeg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ)) (k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), f j * X ^ (j * d)).coeff k =
      if k / d ≤ n then (f (k / d)).coeff (k % d) else 0 := by
  rw [finsetSum_coeff]
  have hmod : k % d < d := Nat.mod_lt k hd
  have hdiv : k / d * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
  by_cases hqn : k / d ≤ n
  · rw [ite_eq_left hqn, Finset.sum_eq_single (k / d)]
    · rw [coeff_mul_X_pow']
      have hle : k / d * d ≤ k := Nat.div_mul_le_self k d
      have hsub : k - k / d * d = k % d := by omega
      rw [ite_eq_left hle, hsub]
    · intro j hj hne
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_mul_X_pow']
      split_ifs with hjk
      · have hjlt : j < k / d := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hlt
          · exfalso
            have h1 : (k / d + 1) * d ≤ j * d := Nat.mul_le_mul_right d hgt
            have h2 : (k / d + 1) * d = k / d * d + d := by ring
            omega
        exact coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le (hdeg j hjn) (Nat.cast_le.mpr (le_sub_mul_of_lt_div hjlt)))
      · rfl
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hqn)) hmem
  · rw [ite_eq_right hqn]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_mul_X_pow']
    split_ifs with hjk
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (hdeg j hjn) (Nat.cast_le.mpr (le_sub_mul_of_lt_div (by omega))))
    · rfl

/-- If $0 \in D$, $1 \le d$, and each block $f_j$ ($j \le n$) has coefficients in $D$ and degree
strictly less than $d$, then the block sum $\sum_{j=0}^n f_j X^{j d}$ has coefficients in $D$. -/
theorem memCoeffs_sum_mul_X_pow {D : Set R} (h0 : (0 : R) ∈ D) {n d : ℕ} (hd : 1 ≤ d)
    {f : ℕ → R[X]} (hfD : ∀ j ≤ n, MemCoeffs D (f j))
    (hdeg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ)) :
    MemCoeffs D (∑ j ∈ Finset.range (n + 1), f j * X ^ (j * d)) := by
  intro k; rw [coeff_sum_mul_X_pow hd hdeg]; split_ifs with hqn
  · exact hfD (k / d) hqn (k % d)
  · exact h0

/-- Over any associative ring $R$, if $1 \le d$, $\deg(f_j) < d$ for all $j \le n$, and $f_n \ne 0$,
then $\deg\!\left(\sum_{j=0}^n f_j X^{j d}\right) = n d + \deg(f_n)$. -/
theorem degree_sum_mul_X_pow {n d : ℕ} (hd : 1 ≤ d) {f : ℕ → R[X]}
    (hdeg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ)) (hfn : f n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1), f j * X ^ (j * d)).degree = (n * d : ℕ) + (f n).degree := by
  have hfn_deg : (f n).degree = ((f n).natDegree : WithBot ℕ) := degree_eq_natDegree hfn
  have hfn_lt : (f n).natDegree < d := Nat.cast_lt.mp (hfn_deg ▸ hdeg n le_rfl)
  rw [hfn_deg, ← Nat.cast_add]
  refine le_antisymm ?_ ?_
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    rw [Nat.cast_lt] at hk
    rw [coeff_sum_mul_X_pow hd hdeg]
    split_ifs with hqn
    · rcases eq_or_lt_of_le hqn with hqn_eq | hqn_lt
      · rw [hqn_eq]
        have hdiv : d * (k / d) + k % d = k := Nat.div_add_mod k d
        rw [hqn_eq, mul_comm] at hdiv
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · exfalso
        have hmod : k % d < d := Nat.mod_lt k hd
        have hdiv : k / d * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
        have h1 : (k / d + 1) * d ≤ n * d := Nat.mul_le_mul_right d hqn_lt
        have h2 : (k / d + 1) * d = k / d * d + d := by ring
        omega
    · rfl
  · refine le_degree_of_ne_zero ?_
    rw [coeff_sum_mul_X_pow hd hdeg]
    have hdiv_eq : (n * d + (f n).natDegree) / d = n := by
      rw [mul_comm n d, Nat.mul_add_div hd, Nat.div_eq_of_lt hfn_lt, add_zero]
    have hmod_eq : (n * d + (f n).natDegree) % d = (f n).natDegree := by
      rw [mul_comm n d, Nat.mul_add_mod, Nat.mod_eq_of_lt hfn_lt]
    rw [hdiv_eq, ite_eq_left le_rfl, hmod_eq]
    exact leadingCoeff_ne_zero.mpr hfn

/-- Over any associative ring $R$, if $1 \le d$, $\deg(f_j) < d$ for all $j \le n$, and $f_n \ne 0$,
then the block sum $\sum_{j=0}^n f_j X^{j d}$ is nonzero. -/
theorem sum_mul_X_pow_ne_zero {n d : ℕ} (hd : 1 ≤ d) {f : ℕ → R[X]}
    (hdeg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ)) (hfn : f n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1), f j * X ^ (j * d)) ≠ 0 := by
  rw [← degree_ne_bot, degree_sum_mul_X_pow hd hdeg hfn, degree_eq_natDegree hfn, ← Nat.cast_add]
  exact WithBot.coe_ne_bot

/-- Over any associative ring $R$, if $1 \le d$, $\deg(f_j) < d$ for all $j \le n$, and $f_n \ne 0$,
then $\mathrm{natDegree}\!\left(\sum_{j=0}^n f_j X^{j d}\right) = n d + \mathrm{natDegree}(f_n)$. -/
theorem natDegree_sum_mul_X_pow {n d : ℕ} (hd : 1 ≤ d) {f : ℕ → R[X]}
    (hdeg : ∀ j ≤ n, (f j).degree < (d : WithBot ℕ)) (hfn : f n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1), f j * X ^ (j * d)).natDegree = n * d + (f n).natDegree := by
  have h := degree_sum_mul_X_pow hd hdeg hfn
  rwa [degree_eq_natDegree (sum_mul_X_pow_ne_zero hd hdeg hfn), degree_eq_natDegree hfn,
    ← Nat.cast_add, Nat.cast_inj] at h

end BlockPolynomials

/-! ### Polynomial canonical number systems over `ℤ[X]` -/

/-- The canonical digit set $D_p = \{u \in \mathbb{N} \mid u < |p(0)|\}$ associated with an integer
polynomial $p \in \mathbb{Z}[X]$. -/
@[expose]
def cnsDigits (p : ℤ[X]) : Set ℕ := {u : ℕ | u < (p.eval 0).natAbs}

/-- Definitional formula for `PaperLib.Polynomial.cnsDigits`. -/
theorem cnsDigits_def (p : ℤ[X]) : cnsDigits p = {u : ℕ | u < (p.eval 0).natAbs} := rfl

@[simp, grind =]
theorem mem_cnsDigits_iff {p : ℤ[X]} {u : ℕ} : u ∈ cnsDigits p ↔ u < (p.eval 0).natAbs := Iff.rfl

/-- Zero belongs to `cnsDigits p` whenever $1 \le |p(0)|$. -/
theorem zero_mem_cnsDigits {p : ℤ[X]} (hp0 : 1 ≤ (p.eval 0).natAbs) : 0 ∈ cnsDigits p := hp0

/-- Predicate asserting that every coefficient of `g : ℤ[X]` lies in `[0, |p(0)|)`. -/
@[expose]
def MemCNSCoeffs (p g : ℤ[X]) : Prop := ∀ k : ℕ, 0 ≤ g.coeff k ∧ g.coeff k < |p.eval 0|

/-- Definitional formula for `PaperLib.Polynomial.MemCNSCoeffs`. -/
theorem memCNSCoeffs_def (p g : ℤ[X]) :
    MemCNSCoeffs p g = ∀ k : ℕ, 0 ≤ g.coeff k ∧ g.coeff k < |p.eval 0| := rfl

@[grind =]
theorem memCNSCoeffs_iff {p g : ℤ[X]} :
    MemCNSCoeffs p g ↔ ∀ k : ℕ, 0 ≤ g.coeff k ∧ g.coeff k < |p.eval 0| := Iff.rfl

/-- `MemCNSCoeffs p g` holds if and only if every coefficient of `g` lies in the cast image of
`cnsDigits p` inside `ℤ`. -/
theorem memCNSCoeffs_iff_memCoeffs {p g : ℤ[X]} :
    MemCNSCoeffs p g ↔ MemCoeffs ((↑) '' cnsDigits p : Set ℤ) g := by
  rw [memCNSCoeffs_iff, memCoeffs_iff]
  refine forall_congr' fun k ↦ ⟨fun ⟨h0, hlt⟩ ↦ ?_, ?_⟩
  · refine ⟨(g.coeff k).toNat, ?_, Int.toNat_of_nonneg h0⟩
    rwa [mem_cnsDigits_iff, ← Int.ofNat_lt, Int.toNat_of_nonneg h0, Int.natCast_natAbs]
  · rintro ⟨u, hu, hku⟩
    rw [← hku]
    exact ⟨Int.natCast_nonneg u, Int.natCast_natAbs (p.eval 0) ▸ Int.ofNat_lt.mpr hu⟩

/-- The zero polynomial satisfies `MemCNSCoeffs p` whenever $1 \le |p(0)|$. -/
theorem memCNSCoeffs_zero {p : ℤ[X]} (hp0 : 1 ≤ (p.eval 0).natAbs) : MemCNSCoeffs p 0 := by
  intro k; rw [coeff_zero]; exact ⟨le_rfl, Int.natCast_natAbs (p.eval 0) ▸ Nat.cast_pos.mpr hp0⟩

/-- A constant polynomial `C a` satisfies `MemCNSCoeffs p` whenever $0 \le a < |p(0)|$. -/
theorem memCNSCoeffs_C {p : ℤ[X]} {a : ℤ} (ha0 : 0 ≤ a) (ha : a < |p.eval 0|) :
    MemCNSCoeffs p (C a) := by
  intro k; rw [coeff_C]; split_ifs
  · exact ⟨ha0, ha⟩
  · exact ⟨le_rfl, lt_of_le_of_lt ha0 ha⟩

/-- For any digit $u \in D_p$, the constant polynomial $C(u)$ satisfies `MemCNSCoeffs p`. -/
theorem memCNSCoeffs_C_natCast {p : ℤ[X]} {u : ℕ} (hu : u ∈ cnsDigits p) :
    MemCNSCoeffs p (C (u : ℤ)) :=
  memCNSCoeffs_C (Int.natCast_nonneg u) (Int.natCast_natAbs (p.eval 0) ▸ Int.ofNat_lt.mpr hu)

private lemma coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (ℓ : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ j ∈ Finset.range ℓ, C (f j) * X ^ j).coeff k = if k < ℓ then f k else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

/-- A finite digit polynomial $\sum_{j=0}^{\ell - 1} u_j X^j$ satisfies `MemCNSCoeffs p` whenever
$1 \le |p(0)|$ and $u_j \in D_p$ for all $j < \ell$. -/
theorem memCNSCoeffs_sum_range_C_mul_X_pow {p : ℤ[X]} (hp0 : 1 ≤ (p.eval 0).natAbs) {ℓ : ℕ}
    {u : ℕ → ℕ} (hu : ∀ j < ℓ, u j ∈ cnsDigits p) :
    MemCNSCoeffs p (∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j) := by
  intro k; rw [coeff_sum_range_C_mul_X_pow]; split_ifs with hk
  · exact ⟨Int.natCast_nonneg (u k), Int.natCast_natAbs (p.eval 0) ▸ Int.ofNat_lt.mpr (hu k hk)⟩
  · exact ⟨le_rfl, Int.natCast_natAbs (p.eval 0) ▸ Nat.cast_pos.mpr hp0⟩

/-- Predicate asserting that the finite digit word $(u_0, \dots, u_{\ell - 1})$ of positive length
$\ell \ge 1$ is a $p$-canonical representation of $z \in \mathbb{Z}$, i.e., $u_j \in D_p$ for all
$j < \ell$ and $\sum_{j=0}^{\ell - 1} u_j X^j \equiv z \pmod p$. -/
@[expose]
def HasCNSRep (p : ℤ[X]) (z : ℤ) (ℓ : ℕ) (u : ℕ → ℕ) : Prop :=
  1 ≤ ℓ ∧ (∀ j < ℓ, u j ∈ cnsDigits p) ∧ p ∣ ((∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j) - C z)

/-- Definitional formula for `PaperLib.Polynomial.HasCNSRep`. -/
theorem hasCNSRep_def (p : ℤ[X]) (z : ℤ) (ℓ : ℕ) (u : ℕ → ℕ) :
    HasCNSRep p z ℓ u = (1 ≤ ℓ ∧ (∀ j < ℓ, u j ∈ cnsDigits p) ∧
      p ∣ ((∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j) - C z)) := rfl

@[grind =]
theorem hasCNSRep_iff {p : ℤ[X]} {z : ℤ} {ℓ : ℕ} {u : ℕ → ℕ} :
    HasCNSRep p z ℓ u ↔ 1 ≤ ℓ ∧ (∀ j < ℓ, u j ∈ cnsDigits p) ∧
      p ∣ ((∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j) - C z) := Iff.rfl

/-- Predicate asserting that $g \in \mathbb{Z}[X]$ is a $p$-canonical representative polynomial of
$z \in \mathbb{Z}$, meaning `MemCNSCoeffs p g` and $p \mid (g - C(z))$. -/
@[expose]
def IsCNSPoly (p : ℤ[X]) (z : ℤ) (g : ℤ[X]) : Prop := MemCNSCoeffs p g ∧ p ∣ (g - C z)

/-- Definitional formula for `PaperLib.Polynomial.IsCNSPoly`. -/
theorem isCNSPoly_def (p : ℤ[X]) (z : ℤ) (g : ℤ[X]) :
    IsCNSPoly p z g = (MemCNSCoeffs p g ∧ p ∣ (g - C z)) := rfl

@[grind =]
theorem isCNSPoly_iff {p : ℤ[X]} {z : ℤ} {g : ℤ[X]} :
    IsCNSPoly p z g ↔ MemCNSCoeffs p g ∧ p ∣ (g - C z) := Iff.rfl

/-- Every finite representation `HasCNSRep p z ℓ u` yields the canonical representative polynomial
$\sum_{j=0}^{\ell - 1} u_j X^j$. -/
theorem HasCNSRep.isCNSPoly {p : ℤ[X]} {z : ℤ} {ℓ : ℕ} {u : ℕ → ℕ} (h : HasCNSRep p z ℓ u) :
    IsCNSPoly p z (∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j) := by
  have hu0 := h.2.1 0 h.1
  rw [mem_cnsDigits_iff] at hu0
  exact ⟨memCNSCoeffs_sum_range_C_mul_X_pow (by omega) h.2.1, h.2.2⟩

/-- Every canonical polynomial `IsCNSPoly p z g` yields a finite digit representation of length
`g.natDegree + 1` via `j ↦ (g.coeff j).toNat`. -/
theorem IsCNSPoly.hasCNSRep_natDegree_add_one {p g : ℤ[X]} {z : ℤ} (hg : IsCNSPoly p z g) :
    HasCNSRep p z (g.natDegree + 1) (fun j ↦ (g.coeff j).toNat) := by
  refine ⟨Nat.le_add_left 1 _, fun j _ ↦ ?_, ?_⟩
  · have ⟨h0, hlt⟩ := hg.1 j
    rwa [mem_cnsDigits_iff, ← Int.ofNat_lt, Int.toNat_of_nonneg h0, Int.natCast_natAbs]
  · have hsum : (∑ j ∈ Finset.range (g.natDegree + 1), C (((g.coeff j).toNat : ℕ) : ℤ) * X ^ j) =
        g := by
      calc (∑ j ∈ Finset.range (g.natDegree + 1), C (((g.coeff j).toNat : ℕ) : ℤ) * X ^ j)
          = ∑ j ∈ Finset.range (g.natDegree + 1), C (g.coeff j) * X ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Int.toNat_of_nonneg (hg.1 j).1]
        _ = g := (as_sum_range_C_mul_X_pow g).symm
    rw [hsum]; exact hg.2

/-- The set $Z_p \subseteq \mathbb{Z}$ of integers admitting a $p$-canonical representation. -/
@[expose]
def cnsRepresentable (p : ℤ[X]) : Set ℤ := {z : ℤ | ∃ ℓ u, HasCNSRep p z ℓ u}

/-- Definitional formula for `PaperLib.Polynomial.cnsRepresentable`. -/
theorem cnsRepresentable_def (p : ℤ[X]) :
    cnsRepresentable p = {z : ℤ | ∃ ℓ u, HasCNSRep p z ℓ u} := rfl

@[grind =]
theorem mem_cnsRepresentable_iff {p : ℤ[X]} {z : ℤ} :
    z ∈ cnsRepresentable p ↔ ∃ ℓ u, HasCNSRep p z ℓ u := Iff.rfl

/-- An integer $z$ is $p$-canonically representable if and only if it admits a $p$-canonical
representative polynomial $g \in \mathbb{Z}[X]$. -/
theorem mem_cnsRepresentable_iff_exists_isCNSPoly {p : ℤ[X]} {z : ℤ} :
    z ∈ cnsRepresentable p ↔ ∃ g, IsCNSPoly p z g :=
  ⟨fun ⟨ℓ, u, h⟩ ↦ ⟨∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j, h.isCNSPoly⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.natDegree + 1, fun j ↦ (g.coeff j).toNat, hg.hasCNSRep_natDegree_add_one⟩⟩

/-! ### Uniqueness, canonical polynomial `cnsPoly`, and minimal length `cnsLen` -/

private lemma coeff_zero_eq_of_memCNSCoeffs_of_dvd_sub {p g₁ g₂ : ℤ[X]}
    (hg₁ : MemCNSCoeffs p g₁) (hg₂ : MemCNSCoeffs p g₂) (hdvd : p ∣ (g₁ - g₂)) :
    g₁.coeff 0 = g₂.coeff 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have heval : (g₁ - g₂).eval 0 = (p * q).eval 0 := congrArg (eval 0) hq
  rw [eval_sub, eval_mul, ← coeff_zero_eq_eval_zero g₁, ← coeff_zero_eq_eval_zero g₂] at heval
  have hdvd0 : p.eval 0 ∣ (g₁.coeff 0 - g₂.coeff 0) := ⟨q.eval 0, heval⟩
  have ⟨h10, h1lt⟩ := hg₁ 0
  have ⟨h20, h2lt⟩ := hg₂ 0
  have habs : |g₁.coeff 0 - g₂.coeff 0| < |p.eval 0| := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr hdvd0) habs)

private lemma eq_of_memCNSCoeffs_of_dvd_sub_aux :
    ∀ N : ℕ, ∀ {p g₁ g₂ : ℤ[X]}, max g₁.natDegree g₂.natDegree ≤ N →
      MemCNSCoeffs p g₁ → MemCNSCoeffs p g₂ → p ∣ (g₁ - g₂) → g₁ = g₂
  | 0, _, g₁, g₂, hdeg, hg₁, hg₂, hdvd => by
    have hc := coeff_zero_eq_of_memCNSCoeffs_of_dvd_sub hg₁ hg₂ hdvd
    have hd₁ : g₁.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hdeg)
    have hd₂ : g₂.natDegree = 0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans hdeg)
    rw [eq_C_of_natDegree_eq_zero hd₁, eq_C_of_natDegree_eq_zero hd₂, hc]
  | N + 1, p, g₁, g₂, hdeg, hg₁, hg₂, hdvd => by
    have hp0_ne : p.eval 0 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (hg₁ 0).1 (hg₁ 0).2)
    have hc := coeff_zero_eq_of_memCNSCoeffs_of_dvd_sub hg₁ hg₂ hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hsub : g₁ - g₂ = X * (g₁.divX - g₂.divX) := by
      conv_lhs => rw [← X_mul_divX_add g₁, ← X_mul_divX_add g₂, hc]
      ring
    have hq0 : q.coeff 0 = 0 := by
      have heval : (p * q).eval 0 = (X * (g₁.divX - g₂.divX)).eval 0 :=
        congrArg (eval 0) (hq.symm.trans hsub)
      rw [eval_mul, eval_mul, eval_X, zero_mul, mul_eq_zero] at heval
      exact coeff_zero_eq_eval_zero q ▸ heval.resolve_left hp0_ne
    have hq_eq : q = X * q.divX := by
      conv_lhs => rw [← X_mul_divX_add q, hq0, C_0, add_zero]
    have hdvd_divX : p ∣ (g₁.divX - g₂.divX) := by
      refine ⟨q.divX, mul_left_cancel₀ X_ne_zero ?_⟩
      calc X * (g₁.divX - g₂.divX) = g₁ - g₂ := hsub.symm
        _ = p * q := hq
        _ = p * (X * q.divX) := congrArg (p * ·) hq_eq
        _ = X * (p * q.divX) := by ring
    have hg₁_divX : MemCNSCoeffs p g₁.divX := fun k ↦ by simpa only [coeff_divX] using hg₁ (k + 1)
    have hg₂_divX : MemCNSCoeffs p g₂.divX := fun k ↦ by simpa only [coeff_divX] using hg₂ (k + 1)
    have hdeg_divX : max g₁.divX.natDegree g₂.divX.natDegree ≤ N := by
      rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one]
      have h1 : g₁.natDegree ≤ N + 1 := (le_max_left _ _).trans hdeg
      have h2 : g₂.natDegree ≤ N + 1 := (le_max_right _ _).trans hdeg
      omega
    have hdivX_eq :=
      eq_of_memCNSCoeffs_of_dvd_sub_aux N hdeg_divX hg₁_divX hg₂_divX hdvd_divX
    rw [← X_mul_divX_add g₁, ← X_mul_divX_add g₂, hc, hdivX_eq]

/-- Two polynomials satisfying `MemCNSCoeffs p` that are congruent modulo $p$ are equal. -/
theorem eq_of_memCNSCoeffs_of_dvd_sub {p g₁ g₂ : ℤ[X]} (hg₁ : MemCNSCoeffs p g₁)
    (hg₂ : MemCNSCoeffs p g₂) (hdvd : p ∣ (g₁ - g₂)) : g₁ = g₂ :=
  eq_of_memCNSCoeffs_of_dvd_sub_aux (max g₁.natDegree g₂.natDegree) le_rfl hg₁ hg₂ hdvd

/-- An integer $z \in \mathbb{Z}$ admits at most one $p$-canonical representative polynomial. -/
theorem IsCNSPoly.unique {p : ℤ[X]} {z : ℤ} {g₁ g₂ : ℤ[X]} (h₁ : IsCNSPoly p z g₁)
    (h₂ : IsCNSPoly p z g₂) : g₁ = g₂ :=
  eq_of_memCNSCoeffs_of_dvd_sub h₁.1 h₂.1
    (by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁.2 h₂.2)

/-- The unique $p$-canonical representative polynomial of $z \in \mathbb{Z}$ when $z \in Z_p$, and
$0$ otherwise. -/
@[expose]
noncomputable def cnsPoly (p : ℤ[X]) (z : ℤ) : ℤ[X] := by
  classical exact if h : ∃ g, IsCNSPoly p z g then h.choose else 0

/-- Definitional formula for `PaperLib.Polynomial.cnsPoly`. -/
theorem cnsPoly_def (p : ℤ[X]) (z : ℤ) :
    cnsPoly p z = (by classical exact if h : ∃ g, IsCNSPoly p z g then h.choose else 0) := rfl

/-- When $z \in Z_p$, `cnsPoly p z` is a $p$-canonical representative polynomial of $z$. -/
theorem cnsPoly_isCNSPoly {p : ℤ[X]} {z : ℤ} (hz : z ∈ cnsRepresentable p) :
    IsCNSPoly p z (cnsPoly p z) := by
  classical
  have hex : ∃ g, IsCNSPoly p z g := mem_cnsRepresentable_iff_exists_isCNSPoly.mp hz
  rw [cnsPoly_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Any $p$-canonical representative polynomial $g$ of $z$ equals `cnsPoly p z`. -/
theorem IsCNSPoly.cnsPoly_eq {p g : ℤ[X]} {z : ℤ} (hg : IsCNSPoly p z g) : cnsPoly p z = g :=
  (cnsPoly_isCNSPoly (mem_cnsRepresentable_iff_exists_isCNSPoly.mpr ⟨g, hg⟩)).unique hg

/-- For $z \in Z_p$, a polynomial $g$ equals `cnsPoly p z` if and only if `IsCNSPoly p z g`. -/
theorem cnsPoly_eq_iff {p g : ℤ[X]} {z : ℤ} (hz : z ∈ cnsRepresentable p) :
    cnsPoly p z = g ↔ IsCNSPoly p z g :=
  ⟨fun h ↦ h ▸ cnsPoly_isCNSPoly hz, IsCNSPoly.cnsPoly_eq⟩

/-- When $z \notin Z_p$, `cnsPoly p z` defaults to $0$. -/
theorem cnsPoly_of_not_mem {p : ℤ[X]} {z : ℤ} (hz : z ∉ cnsRepresentable p) : cnsPoly p z = 0 := by
  classical
  rw [cnsPoly_def, dite_eq_right (mt mem_cnsRepresentable_iff_exists_isCNSPoly.mpr hz)]

/-- Zero is $p$-canonically representable whenever $1 \le |p(0)|$. -/
theorem zero_mem_cnsRepresentable {p : ℤ[X]} (hp0 : 1 ≤ (p.eval 0).natAbs) :
    (0 : ℤ) ∈ cnsRepresentable p :=
  mem_cnsRepresentable_iff_exists_isCNSPoly.mpr
    ⟨0, memCNSCoeffs_zero hp0, by simp only [map_zero, sub_self, dvd_zero]⟩

@[simp]
theorem cnsPoly_zero (p : ℤ[X]) : cnsPoly p 0 = 0 := by
  by_cases hp0 : 1 ≤ (p.eval 0).natAbs
  · exact IsCNSPoly.cnsPoly_eq ⟨memCNSCoeffs_zero hp0, by simp only [map_zero, sub_self, dvd_zero]⟩
  · refine cnsPoly_of_not_mem fun hz ↦ hp0 ?_
    obtain ⟨g, hg, _⟩ := mem_cnsRepresentable_iff_exists_isCNSPoly.mp hz
    have hpos : 0 < |p.eval 0| := lt_of_le_of_lt (hg 0).1 (hg 0).2
    exact Nat.cast_pos.mp (Int.natCast_natAbs (p.eval 0) ▸ hpos)

/-- Every canonical digit $u \in D_p$ is $p$-canonically representable as an integer. -/
theorem natCast_mem_cnsRepresentable_of_mem_cnsDigits {p : ℤ[X]} {u : ℕ} (hu : u ∈ cnsDigits p) :
    (u : ℤ) ∈ cnsRepresentable p :=
  mem_cnsRepresentable_iff_exists_isCNSPoly.mpr
    ⟨C (u : ℤ), memCNSCoeffs_C_natCast hu, by simp only [sub_self, dvd_zero]⟩

/-- For any digit $u \in D_p$, the canonical representative polynomial of $u$ is $C(u)$. -/
theorem cnsPoly_natCast_of_mem_cnsDigits {p : ℤ[X]} {u : ℕ} (hu : u ∈ cnsDigits p) :
    cnsPoly p u = C (u : ℤ) :=
  IsCNSPoly.cnsPoly_eq ⟨memCNSCoeffs_C_natCast hu, by simp only [sub_self, dvd_zero]⟩

/-- Every monic polynomial $p \in \mathbb{Z}[X]$ with $|p(0)| > 1$ has positive degree
$1 \le \mathrm{natDegree}(p)$. -/
theorem Monic.one_le_natDegree_of_one_lt_natAbs_eval_zero {p : ℤ[X]} (hp : p.Monic)
    (hp0 : 1 < (p.eval 0).natAbs) : 1 ≤ p.natDegree := by
  by_contra hlt
  have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp (Nat.lt_one_iff.mp (not_le.mp hlt))
  rw [hp1, eval_one] at hp0
  exact absurd hp0 (by decide)

/-- For a monic polynomial $p \in \mathbb{Z}[X]$ with $|p(0)| > 1$ and $z \in Z_p$, the canonical
polynomial `cnsPoly p z` vanishes if and only if $z = 0$. -/
theorem cnsPoly_eq_zero_iff {p : ℤ[X]} (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs) {z : ℤ}
    (hz : z ∈ cnsRepresentable p) : cnsPoly p z = 0 ↔ z = 0 := by
  refine ⟨fun hg0 ↦ ?_, fun hz0 ↦ hz0 ▸ cnsPoly_zero p⟩
  by_contra hz0
  have hdvd : p ∣ C z := by
    have h := (cnsPoly_isCNSPoly hz).2
    rwa [hg0, zero_sub, dvd_neg] at h
  have hdeg_le : p.natDegree ≤ (C z).natDegree := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hz0)
  rw [natDegree_C] at hdeg_le
  have hdeg_pos : 1 ≤ p.natDegree := Monic.one_le_natDegree_of_one_lt_natAbs_eval_zero hp hp0
  omega

/-- The minimal length $\ell_p(z)$ of a $p$-canonical representation of $z \in \mathbb{Z}$
(returning $0$ when $z \notin Z_p$). -/
@[expose]
noncomputable def cnsLen (p : ℤ[X]) (z : ℤ) : ℕ := sInf {ℓ : ℕ | ∃ u, HasCNSRep p z ℓ u}

/-- Definitional formula for `PaperLib.Polynomial.cnsLen`. -/
theorem cnsLen_def (p : ℤ[X]) (z : ℤ) :
    cnsLen p z = sInf {ℓ : ℕ | ∃ u, HasCNSRep p z ℓ u} := rfl

/-- When $z \in Z_p$, there exists a $p$-canonical representation of $z$ of minimal length
`cnsLen p z`. -/
theorem exists_hasCNSRep_cnsLen {p : ℤ[X]} {z : ℤ} (hz : z ∈ cnsRepresentable p) :
    ∃ u, HasCNSRep p z (cnsLen p z) u := by
  rw [cnsLen_def]
  obtain ⟨ℓ, u, h⟩ := hz
  have hne : {ℓ : ℕ | ∃ u, HasCNSRep p z ℓ u}.Nonempty := ⟨ℓ, u, h⟩
  exact Nat.sInf_mem hne

/-- Every representable integer $z \in Z_p$ has positive minimal representation length
$1 \le \ell_p(z)$. -/
theorem cnsLen_pos {p : ℤ[X]} {z : ℤ} (hz : z ∈ cnsRepresentable p) : 1 ≤ cnsLen p z :=
  (exists_hasCNSRep_cnsLen hz).choose_spec.1

/-- Any $p$-canonical representation of $z$ of length $\ell$ satisfies $\ell_p(z) \le \ell$. -/
theorem cnsLen_le_of_hasCNSRep {p : ℤ[X]} {z : ℤ} {ℓ : ℕ} {u : ℕ → ℕ} (h : HasCNSRep p z ℓ u) :
    cnsLen p z ≤ ℓ :=
  Nat.sInf_le ⟨u, h⟩

/-- When $z \notin Z_p$, `cnsLen p z` equals $0$. -/
theorem cnsLen_of_not_mem {p : ℤ[X]} {z : ℤ} (hz : z ∉ cnsRepresentable p) : cnsLen p z = 0 := by
  rw [cnsLen_def]
  have hemp : {ℓ : ℕ | ∃ u, HasCNSRep p z ℓ u} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ℓ ⟨u, hu⟩ ↦ hz ⟨ℓ, u, hu⟩
  rw [hemp, Nat.sInf_empty]

/-- Whenever $1 \le |p(0)|$, the minimal representation length of $0$ is $1$. -/
theorem cnsLen_zero {p : ℤ[X]} (hp0 : 1 ≤ (p.eval 0).natAbs) : cnsLen p 0 = 1 := by
  have hrep : HasCNSRep p 0 1 (fun _ ↦ 0) := ⟨le_rfl, fun _ _ ↦ zero_mem_cnsDigits hp0, by simp⟩
  exact le_antisymm (cnsLen_le_of_hasCNSRep hrep) (cnsLen_pos ⟨1, _, hrep⟩)

/-- For any canonical digit $u \in D_p$, the minimal representation length of $u$ is $1$. -/
theorem cnsLen_natCast_of_mem_cnsDigits {p : ℤ[X]} {u : ℕ} (hu : u ∈ cnsDigits p) :
    cnsLen p u = 1 := by
  have hrep : HasCNSRep p u 1 (fun _ ↦ u) := ⟨le_rfl, fun _ _ ↦ hu, by simp⟩
  exact le_antisymm (cnsLen_le_of_hasCNSRep hrep) (cnsLen_pos ⟨1, _, hrep⟩)

/-- Any finite representation `HasCNSRep p z ℓ u` reconstructs `cnsPoly p z` as
$\sum_{j=0}^{\ell - 1} u_j X^j$. -/
theorem HasCNSRep.cnsPoly_eq_sum {p : ℤ[X]} {z : ℤ} {ℓ : ℕ} {u : ℕ → ℕ}
    (h : HasCNSRep p z ℓ u) : cnsPoly p z = ∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j :=
  h.isCNSPoly.cnsPoly_eq

/-- Every finite representation `HasCNSRep p z ℓ u` agrees on $j < \ell$ with the coefficients of
`cnsPoly p z`. -/
theorem HasCNSRep.natCast_eq_coeff_cnsPoly {p : ℤ[X]} {z : ℤ} {ℓ : ℕ} {u : ℕ → ℕ}
    (h : HasCNSRep p z ℓ u) {j : ℕ} (hj : j < ℓ) : (u j : ℤ) = (cnsPoly p z).coeff j := by
  rw [h.cnsPoly_eq_sum, coeff_sum_range_C_mul_X_pow, ite_eq_left hj]

/-- For every representable integer $z \in Z_p$, the minimal length satisfies
$\ell_p(z) = \mathrm{natDegree}(\mathrm{cnsPoly}(p, z)) + 1$. -/
theorem cnsLen_eq_natDegree_add_one {p : ℤ[X]} {z : ℤ} (hz : z ∈ cnsRepresentable p) :
    cnsLen p z = (cnsPoly p z).natDegree + 1 := by
  refine le_antisymm
    (cnsLen_le_of_hasCNSRep (cnsPoly_isCNSPoly hz).hasCNSRep_natDegree_add_one) ?_
  obtain ⟨u, hu⟩ := exists_hasCNSRep_cnsLen hz
  have h1 : 1 ≤ cnsLen p z := hu.1
  have hdeg_le : (cnsPoly p z).natDegree ≤ cnsLen p z - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hu.cnsPoly_eq_sum, coeff_sum_range_C_mul_X_pow, ite_eq_right (by omega)]
  omega

/-- Extracting coefficients `j ↦ ((cnsPoly p z).coeff j).toNat` yields a $p$-canonical
representation of $z \in Z_p$ of minimal length `cnsLen p z`. -/
theorem hasCNSRep_cnsLen_toNat_coeff {p : ℤ[X]} {z : ℤ} (hz : z ∈ cnsRepresentable p) :
    HasCNSRep p z (cnsLen p z) (fun j ↦ ((cnsPoly p z).coeff j).toNat) := by
  rw [cnsLen_eq_natDegree_add_one hz]
  exact (cnsPoly_isCNSPoly hz).hasCNSRep_natDegree_add_one

/-- When $p \in \mathbb{Z}[X]$ is monic with $|p(0)| > 1$, any nonzero representable integer
$z \in Z_p$ has a nonzero leading canonical digit at index $\ell_p(z) - 1$. -/
theorem coeff_cnsPoly_cnsLen_sub_one_ne_zero {p : ℤ[X]} (hp : p.Monic)
    (hp0 : 1 < (p.eval 0).natAbs) {z : ℤ} (hz : z ∈ cnsRepresentable p) (hz0 : z ≠ 0) :
    (cnsPoly p z).coeff (cnsLen p z - 1) ≠ 0 := by
  rw [cnsLen_eq_natDegree_add_one hz, Nat.add_sub_cancel]
  exact leadingCoeff_ne_zero.mpr ((cnsPoly_eq_zero_iff hp hp0 hz).not.mpr hz0)

/-! ### Low-digit shift formulas -/

/-- For any $p \in \mathbb{Z}[X]$ and $q \in \mathbb{Z}$, the constant term of
`cnsPoly p (q * p.eval 0)` vanishes. -/
theorem coeff_zero_cnsPoly_mul_eval_zero (p : ℤ[X]) (q : ℤ) :
    (cnsPoly p (q * p.eval 0)).coeff 0 = 0 := by
  by_cases hqmem : q * p.eval 0 ∈ cnsRepresentable p
  · obtain ⟨hg_mem, r, hr⟩ := cnsPoly_isCNSPoly hqmem
    have heval : (cnsPoly p (q * p.eval 0) - C (q * p.eval 0)).eval 0 = (p * r).eval 0 :=
      congrArg (eval 0) hr
    rw [eval_sub, eval_C, eval_mul, ← coeff_zero_eq_eval_zero (cnsPoly p (q * p.eval 0))] at heval
    have hdvd : p.eval 0 ∣ (cnsPoly p (q * p.eval 0)).coeff 0 := ⟨q + r.eval 0, by linarith⟩
    have ⟨h0, hlt⟩ := hg_mem 0
    have habs : |(cnsPoly p (q * p.eval 0)).coeff 0| < |p.eval 0| := by rwa [abs_of_nonneg h0]
    exact Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr hdvd) habs
  · rw [cnsPoly_of_not_mem hqmem, coeff_zero]

/-- If $p \in \mathbb{Z}[X]$ is monic with $|p(0)| > 1$, $q \ne 0$, and $q p(0) \in Z_p$, then
$2 \le \ell_p(q p(0))$. -/
theorem two_le_cnsLen_mul_eval_zero {p : ℤ[X]} (hp : p.Monic) (hp0 : 1 < (p.eval 0).natAbs)
    {q : ℤ} (hq : q ≠ 0) (hqmem : q * p.eval 0 ∈ cnsRepresentable p) :
    2 ≤ cnsLen p (q * p.eval 0) := by
  rw [cnsLen_eq_natDegree_add_one hqmem]
  suffices hdeg : (cnsPoly p (q * p.eval 0)).natDegree ≠ 0 by omega
  intro hdeg0
  have hg0 : cnsPoly p (q * p.eval 0) = 0 := by
    rw [eq_C_of_natDegree_eq_zero hdeg0, coeff_zero_cnsPoly_mul_eval_zero, C_0]
  have hmul0 : q * p.eval 0 = 0 := (cnsPoly_eq_zero_iff hp hp0 hqmem).mp hg0
  exact mul_ne_zero hq (Int.natAbs_ne_zero.mp (by omega)) hmul0

/-- Adding a canonical digit $r \in D_p$ to a representable multiple $q p(0) \in Z_p$ shifts its
canonical representative polynomial by $C(r)$. -/
theorem isCNSPoly_mul_eval_zero_add {p : ℤ[X]} {q : ℤ}
    (hqmem : q * p.eval 0 ∈ cnsRepresentable p) {r : ℕ} (hr : r ∈ cnsDigits p) :
    IsCNSPoly p (q * p.eval 0 + r) (cnsPoly p (q * p.eval 0) + C (r : ℤ)) := by
  obtain ⟨hg_mem, hdvd⟩ := cnsPoly_isCNSPoly hqmem
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [coeff_add, coeff_C]; split_ifs with hk0
    · rw [hk0, coeff_zero_cnsPoly_mul_eval_zero, zero_add]
      exact ⟨Int.natCast_nonneg r, Int.natCast_natAbs (p.eval 0) ▸ Int.ofNat_lt.mpr hr⟩
    · rw [add_zero]; exact hg_mem k
  · have hsub : cnsPoly p (q * p.eval 0) + C (r : ℤ) - C (q * p.eval 0 + (r : ℤ)) =
        cnsPoly p (q * p.eval 0) - C (q * p.eval 0) := by rw [C_add]; ring
    exact hsub ▸ hdvd

/-- Whenever $q p(0) \in Z_p$ and $r \in D_p$, the shifted integer $q p(0) + r$ belongs to $Z_p$. -/
theorem cnsRepresentable_mul_eval_zero_add {p : ℤ[X]} {q : ℤ}
    (hqmem : q * p.eval 0 ∈ cnsRepresentable p) {r : ℕ} (hr : r ∈ cnsDigits p) :
    q * p.eval 0 + r ∈ cnsRepresentable p :=
  mem_cnsRepresentable_iff_exists_isCNSPoly.mpr ⟨_, isCNSPoly_mul_eval_zero_add hqmem hr⟩

/-- Whenever $q p(0) \in Z_p$ and $r \in D_p$, the canonical polynomial of $q p(0) + r$ equals
`cnsPoly p (q * p.eval 0) + C (r : ℤ)`. -/
theorem cnsPoly_mul_eval_zero_add {p : ℤ[X]} {q : ℤ}
    (hqmem : q * p.eval 0 ∈ cnsRepresentable p) {r : ℕ} (hr : r ∈ cnsDigits p) :
    cnsPoly p (q * p.eval 0 + r) = cnsPoly p (q * p.eval 0) + C (r : ℤ) :=
  (isCNSPoly_mul_eval_zero_add hqmem hr).cnsPoly_eq

/-- Whenever $q p(0) \in Z_p$ and $r \in D_p$, adding $r$ preserves minimal representation length:
$\ell_p(q p(0) + r) = \ell_p(q p(0))$. -/
theorem cnsLen_mul_eval_zero_add {p : ℤ[X]} {q : ℤ}
    (hqmem : q * p.eval 0 ∈ cnsRepresentable p) {r : ℕ} (hr : r ∈ cnsDigits p) :
    cnsLen p (q * p.eval 0 + r) = cnsLen p (q * p.eval 0) := by
  rw [cnsLen_eq_natDegree_add_one (cnsRepresentable_mul_eval_zero_add hqmem hr),
    cnsPoly_mul_eval_zero_add hqmem hr, natDegree_add_C, ← cnsLen_eq_natDegree_add_one hqmem]

/-- For a monic polynomial $p \in \mathbb{Z}[X]$ with $|p(0)| > 1$, $q \ne 0$, and
$q p(0) \in Z_p$, one has $2 \le \ell_p(q p(0))$ and there exists a single digit sequence $v$ with
$v_j \in D_p$ for $1 \le j < \ell_p(q p(0))$ such that updating $v_0 \mapsto r$ yields a
$p$-canonical representation of $q p(0) + r$ of length $\ell_p(q p(0))$ simultaneously for every
$r \in D_p$. -/
theorem exists_hasCNSRep_mul_eval_zero_add {p : ℤ[X]} (hp : p.Monic)
    (hp0 : 1 < (p.eval 0).natAbs) {q : ℤ} (hq : q ≠ 0)
    (hqmem : q * p.eval 0 ∈ cnsRepresentable p) :
    2 ≤ cnsLen p (q * p.eval 0) ∧
      ∃ v : ℕ → ℕ, (∀ j, 1 ≤ j → j < cnsLen p (q * p.eval 0) → v j ∈ cnsDigits p) ∧
        ∀ r ∈ cnsDigits p,
          HasCNSRep p (q * p.eval 0 + r) (cnsLen p (q * p.eval 0)) (Function.update v 0 r) := by
  refine ⟨two_le_cnsLen_mul_eval_zero hp hp0 hq hqmem, ?_⟩
  have hbase := hasCNSRep_cnsLen_toNat_coeff hqmem
  let v : ℕ → ℕ := fun j ↦ ((cnsPoly p (q * p.eval 0)).coeff j).toNat
  refine ⟨v, fun j _ hj ↦ hbase.2.1 j hj, fun r hr ↦ ⟨hbase.1, fun j hj ↦ ?_, ?_⟩⟩
  · rcases eq_or_ne j 0 with rfl | hj0
    · simpa only [Function.update_self] using hr
    · simpa only [Function.update_of_ne hj0] using hbase.2.1 j hj
  · have hpos : 1 ≤ cnsLen p (q * p.eval 0) := hbase.1
    have h0_zero : v 0 = 0 := by
      dsimp only [v]; rw [coeff_zero_cnsPoly_mul_eval_zero, Int.toNat_zero]
    have hsum :
        (∑ j ∈ Finset.range (cnsLen p (q * p.eval 0)),
            C ((Function.update v 0 r j : ℕ) : ℤ) * X ^ j) =
          cnsPoly p (q * p.eval 0) + C (r : ℤ) := by
      calc (∑ j ∈ Finset.range (cnsLen p (q * p.eval 0)),
              C ((Function.update v 0 r j : ℕ) : ℤ) * X ^ j)
          = (∑ j ∈ Finset.range (cnsLen p (q * p.eval 0)), C (v j : ℤ) * X ^ j) + C (r : ℤ) := by
            obtain ⟨m, hm⟩ :=
              Nat.exists_eq_succ_of_ne_zero (by omega : cnsLen p (q * p.eval 0) ≠ 0)
            rw [hm, Finset.sum_range_succ', Finset.sum_range_succ', Function.update_self, h0_zero,
              Nat.cast_zero, C_0, zero_mul, add_zero, pow_zero, mul_one]
            refine congrArg (· + C (r : ℤ)) (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [Function.update_of_ne (Nat.succ_ne_zero j)]
        _ = cnsPoly p (q * p.eval 0) + C (r : ℤ) := by rw [← hbase.cnsPoly_eq_sum]
    exact hsum ▸ (isCNSPoly_mul_eval_zero_add hqmem hr).2

/-- Whenever $q |p(0)| \in Z_p$ and $r \in D_p$, the integer $q |p(0)| + r$ belongs to $Z_p$. -/
theorem cnsRepresentable_mul_abs_eval_zero_add {p : ℤ[X]} {q : ℤ}
    (hqmem : q * |p.eval 0| ∈ cnsRepresentable p) {r : ℕ} (hr : r ∈ cnsDigits p) :
    q * |p.eval 0| + r ∈ cnsRepresentable p := by
  rcases le_or_gt 0 (p.eval 0) with hp_nonneg | hp_neg
  · rw [abs_of_nonneg hp_nonneg] at hqmem ⊢
    exact cnsRepresentable_mul_eval_zero_add hqmem hr
  · have heq : q * |p.eval 0| = (-q) * p.eval 0 := by rw [abs_of_neg hp_neg]; ring
    rw [heq] at hqmem ⊢
    exact cnsRepresentable_mul_eval_zero_add hqmem hr

/-- Whenever $q |p(0)| \in Z_p$ for $q \in \mathbb{N}$ and $r \in D_p$, the natural number
$q |p(0)| + r$ is $p$-canonically representable as an integer. -/
theorem cnsRepresentable_mul_natAbs_eval_zero_add {p : ℤ[X]} {q r : ℕ}
    (hqmem : ((q * (p.eval 0).natAbs : ℕ) : ℤ) ∈ cnsRepresentable p) (hr : r ∈ cnsDigits p) :
    ((q * (p.eval 0).natAbs + r : ℕ) : ℤ) ∈ cnsRepresentable p := by
  push_cast at hqmem ⊢
  exact cnsRepresentable_mul_abs_eval_zero_add hqmem hr

/-! ### Simple complex roots criterion -/

/-- The set $\Omega_p \subseteq \mathbb{C}$ of complex roots of an integer polynomial
$p \in \mathbb{Z}[X]$. -/
@[expose]
def complexRoots (p : ℤ[X]) : Set ℂ := {ρ : ℂ | Polynomial.aeval ρ p = 0}

/-- Definitional formula for `PaperLib.Polynomial.complexRoots`. -/
theorem complexRoots_def (p : ℤ[X]) :
    complexRoots p = {ρ : ℂ | Polynomial.aeval ρ p = 0} := rfl

@[simp, grind =]
theorem mem_complexRoots_iff {p : ℤ[X]} {ρ : ℂ} :
    ρ ∈ complexRoots p ↔ Polynomial.aeval ρ p = 0 := Iff.rfl

private lemma aeval_complex_eq_eval_map (p : ℤ[X]) (ρ : ℂ) :
    Polynomial.aeval ρ p = (p.map (Int.castRingHom ℂ)).eval ρ := by
  rw [aeval_def, eval_map, Subsingleton.elim (algebraMap ℤ ℂ) (Int.castRingHom ℂ)]

/-- Predicate asserting that $p \in \mathbb{Z}[X]$ is separable when mapped into $\mathbb{C}[X]$. -/
@[expose]
def HasSimpleComplexRoots (p : ℤ[X]) : Prop := (p.map (Int.castRingHom ℂ)).Separable

/-- Definitional formula for `PaperLib.Polynomial.HasSimpleComplexRoots`. -/
theorem hasSimpleComplexRoots_def (p : ℤ[X]) :
    HasSimpleComplexRoots p = (p.map (Int.castRingHom ℂ)).Separable := rfl

@[simp, grind =]
theorem hasSimpleComplexRoots_iff {p : ℤ[X]} :
    HasSimpleComplexRoots p ↔ (p.map (Int.castRingHom ℂ)).Separable := Iff.rfl

/-- A nonzero integer polynomial $p$ has simple complex roots if and only if every complex root of
$p$ has multiplicity at most $1$ in $p_{\mathbb{C}}$. -/
theorem hasSimpleComplexRoots_iff_rootMultiplicity_le_one {p : ℤ[X]} (hp : p ≠ 0) :
    HasSimpleComplexRoots p ↔
      ∀ ρ ∈ complexRoots p, rootMultiplicity ρ (p.map (Int.castRingHom ℂ)) ≤ 1 := by
  classical
  have hpC : p.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr hp
  rw [hasSimpleComplexRoots_iff, ← nodup_roots_iff_of_splits hpC (IsAlgClosed.splits _),
    Multiset.nodup_iff_count_le_one]
  refine ⟨fun h ρ _ ↦ by simpa only [count_roots] using h ρ, fun h ρ ↦ ?_⟩
  rw [count_roots]
  by_cases hρ : ρ ∈ complexRoots p
  · exact h ρ hρ
  · rw [mem_complexRoots_iff, aeval_complex_eq_eval_map] at hρ
    rw [rootMultiplicity_eq_zero hρ]
    exact Nat.zero_le 1

/-- An integer polynomial $p$ has simple complex roots if and only if every complex root of $p$ has
multiplicity equal to $1$ in $p_{\mathbb{C}}$. -/
theorem hasSimpleComplexRoots_iff_rootMultiplicity_eq_one {p : ℤ[X]} :
    HasSimpleComplexRoots p ↔
      ∀ ρ ∈ complexRoots p, rootMultiplicity ρ (p.map (Int.castRingHom ℂ)) = 1 := by
  by_cases hp : p = 0
  · subst hp
    rw [hasSimpleComplexRoots_iff, Polynomial.map_zero]
    refine ⟨fun h ↦ absurd h not_separable_zero, fun h ↦ ?_⟩
    have hm := h 0 (by simp)
    rw [rootMultiplicity_zero] at hm
    exact absurd hm zero_ne_one
  · rw [hasSimpleComplexRoots_iff_rootMultiplicity_le_one hp]
    have hpC : p.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr hp
    refine forall₂_congr fun ρ hρ ↦ ?_
    rw [mem_complexRoots_iff, aeval_complex_eq_eval_map] at hρ
    have hpos : 0 < rootMultiplicity ρ (p.map (Int.castRingHom ℂ)) :=
      (rootMultiplicity_pos hpC).mpr hρ
    omega

/-- If $p \in \mathbb{Z}[X]$ is monic with simple complex roots, $g \in \mathbb{Z}[X]$ satisfies
`MemCNSCoeffs p g`, and $g(\rho) = z$ for every complex root $\rho \in \Omega_p$, then $g$ is the
$p$-canonical representative polynomial of $z$. -/
theorem isCNSPoly_of_aeval_complexRoots {p g : ℤ[X]} {z : ℤ} (hp : p.Monic)
    (hsep : HasSimpleComplexRoots p) (hg : MemCNSCoeffs p g)
    (hroot : ∀ ρ ∈ complexRoots p, Polynomial.aeval ρ g = z) : IsCNSPoly p z g := by
  classical
  refine ⟨hg, ?_⟩
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hφ : Function.Injective φ := RingHom.injective_int φ
  have hpC_monic : (p.map φ).Monic := hp.map φ
  have hdvdC : p.map φ ∣ (g - C z).map φ := by
    by_cases hhC : (g - C z).map φ = 0
    · exact hhC ▸ dvd_zero _
    · rw [IsAlgClosed.dvd_iff_roots_le_roots hpC_monic.ne_zero hhC, Multiset.le_iff_count]
      intro ρ
      by_cases hρ : ρ ∈ (p.map φ).roots
      · have hcount_le : (p.map φ).roots.count ρ ≤ 1 := count_roots_le_one hsep ρ
        have hρ_mem : ρ ∈ complexRoots p := by
          rw [mem_complexRoots_iff, aeval_complex_eq_eval_map]
          exact isRoot_of_mem_roots hρ
        have heval_zero : ((g - C z).map φ).IsRoot ρ := by
          rw [IsRoot.def, Polynomial.map_sub, map_C, eval_sub, eval_C, ← aeval_complex_eq_eval_map,
            hroot ρ hρ_mem]
          simp [φ]
        exact hcount_le.trans (Multiset.one_le_count_iff_mem.mpr ((mem_roots hhC).mpr heval_zero))
      · rw [Multiset.count_eq_zero_of_notMem hρ]; exact Nat.zero_le _
  rw [← modByMonic_eq_zero_iff_dvd hp]
  refine Polynomial.map_injective φ hφ ?_
  rw [Polynomial.map_zero, map_modByMonic φ hp]
  exact (modByMonic_eq_zero_iff_dvd hpC_monic).mpr hdvdC

/-- Under the hypotheses of `PaperLib.Polynomial.isCNSPoly_of_aeval_complexRoots`, the integer $z$
belongs to `cnsRepresentable p`. -/
theorem cnsRepresentable_of_aeval_complexRoots {p g : ℤ[X]} {z : ℤ} (hp : p.Monic)
    (hsep : HasSimpleComplexRoots p) (hg : MemCNSCoeffs p g)
    (hroot : ∀ ρ ∈ complexRoots p, Polynomial.aeval ρ g = z) : z ∈ cnsRepresentable p :=
  mem_cnsRepresentable_iff_exists_isCNSPoly.mpr
    ⟨g, isCNSPoly_of_aeval_complexRoots hp hsep hg hroot⟩

/-- Under the hypotheses of `PaperLib.Polynomial.isCNSPoly_of_aeval_complexRoots`, `cnsPoly p z`
equals $g$. -/
theorem cnsPoly_eq_of_aeval_complexRoots {p g : ℤ[X]} {z : ℤ} (hp : p.Monic)
    (hsep : HasSimpleComplexRoots p) (hg : MemCNSCoeffs p g)
    (hroot : ∀ ρ ∈ complexRoots p, Polynomial.aeval ρ g = z) : cnsPoly p z = g :=
  (isCNSPoly_of_aeval_complexRoots hp hsep hg hroot).cnsPoly_eq

/-! ### Non-primitive power composition `p.comp (X ^ k)` -/

/-- Composing a monic polynomial with $X^k$ ($k \ge 1$) over a commutative ring preserves
monicity. -/
theorem Monic.comp_X_pow {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic) {k : ℕ}
    (hk : 1 ≤ k) : (p.comp (X ^ k)).Monic := by
  rw [← expand_eq_comp_X_pow]; exact hp.expand hk

/-- Composing $p \in \mathbb{Z}[X]$ with $X^k$ ($k \ge 1$) preserves the canonical digit set
$D_{p(X^k)} = D_p$. -/
@[simp]
theorem cnsDigits_comp_X_pow (p : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) :
    cnsDigits (p.comp (X ^ k)) = cnsDigits p := by
  simp only [cnsDigits_def, eval_comp, eval_pow, eval_X, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]

/-- Composing both $p$ and $g$ with $X^k$ ($k \ge 1$) preserves
`PaperLib.Polynomial.MemCNSCoeffs`. -/
theorem memCNSCoeffs_comp_X_pow {p g : ℤ[X]} {k : ℕ} (hk : 1 ≤ k) (hg : MemCNSCoeffs p g) :
    MemCNSCoeffs (p.comp (X ^ k)) (g.comp (X ^ k)) := by
  intro m
  rw [eval_comp, eval_pow, eval_X, zero_pow (Nat.one_le_iff_ne_zero.mp hk),
    ← expand_eq_comp_X_pow, coeff_expand hk]
  split_ifs
  · exact hg (m / k)
  · exact ⟨le_rfl, lt_of_le_of_lt (hg 0).1 (hg 0).2⟩

/-- If `IsCNSPoly p z g` and $1 \le k$, then
`IsCNSPoly (p.comp (X ^ k)) z (g.comp (X ^ k))`. -/
theorem isCNSPoly_comp_X_pow {p g : ℤ[X]} {z : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hg : IsCNSPoly p z g) : IsCNSPoly (p.comp (X ^ k)) z (g.comp (X ^ k)) := by
  refine ⟨memCNSCoeffs_comp_X_pow hk hg.1, ?_⟩
  obtain ⟨t, ht⟩ := hg.2
  refine ⟨t.comp (X ^ k), ?_⟩
  simpa only [sub_comp, C_comp, mul_comp] using congrArg (fun f : ℤ[X] ↦ f.comp (X ^ k)) ht

/-- Every $p$-representable integer is also $p(X^k)$-representable for $k \ge 1$. -/
theorem cnsRepresentable_subset_comp_X_pow (p : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) :
    cnsRepresentable p ⊆ cnsRepresentable (p.comp (X ^ k)) := fun _ hz ↦
  let ⟨g, hg⟩ := mem_cnsRepresentable_iff_exists_isCNSPoly.mp hz
  mem_cnsRepresentable_iff_exists_isCNSPoly.mpr ⟨g.comp (X ^ k), isCNSPoly_comp_X_pow hk hg⟩

/-- For $z \in Z_p$ and $k \ge 1$, the $p(X^k)$-canonical polynomial of $z$ is obtained by
composing `cnsPoly p z` with $X^k$. -/
theorem cnsPoly_comp_X_pow (p : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) {z : ℤ}
    (hz : z ∈ cnsRepresentable p) :
    cnsPoly (p.comp (X ^ k)) z = (cnsPoly p z).comp (X ^ k) :=
  (isCNSPoly_comp_X_pow hk (cnsPoly_isCNSPoly hz)).cnsPoly_eq

/-- For $z \in Z_p$ and $k \ge 1$, the minimal representation length with respect to $p(X^k)$
satisfies $\ell_{p(X^k)}(z) = k (\ell_p(z) - 1) + 1$. -/
theorem cnsLen_comp_X_pow (p : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) {z : ℤ}
    (hz : z ∈ cnsRepresentable p) :
    cnsLen (p.comp (X ^ k)) z = k * (cnsLen p z - 1) + 1 := by
  rw [cnsLen_eq_natDegree_add_one (cnsRepresentable_subset_comp_X_pow p hk hz),
    cnsPoly_comp_X_pow p hk hz, ← expand_eq_comp_X_pow, natDegree_expand, mul_comm,
    cnsLen_eq_natDegree_add_one hz, Nat.add_sub_cancel]

/-- For $z \in Z_p$ and $k \ge 1$, the minimal representation length with respect to $p(X^k)$ is
congruent to $1$ modulo $k$. -/
theorem cnsLen_comp_X_pow_modEq (p : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) {z : ℤ}
    (hz : z ∈ cnsRepresentable p) : cnsLen (p.comp (X ^ k)) z ≡ 1 [MOD k] := by
  rw [cnsLen_comp_X_pow p hk hz]
  change (k * (cnsLen p z - 1) + 1) % k = 1 % k
  rw [Nat.mul_add_mod]

/-- Interleaving $k - 1$ zeros between consecutive digits of a representation
`HasCNSRep p z ℓ u` produces an explicit representation
`HasCNSRep (p.comp (X ^ k)) z (k * (ℓ - 1) + 1) ...` for any $k \ge 1$. -/
theorem HasCNSRep.comp_X_pow {p : ℤ[X]} {z : ℤ} {ℓ k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℕ}
    (h : HasCNSRep p z ℓ u) :
    HasCNSRep (p.comp (X ^ k)) z (k * (ℓ - 1) + 1)
      (fun m ↦ if k ∣ m then u (m / k) else 0) := by
  have hℓ : 1 ≤ ℓ := h.1
  have hu0 := h.2.1 0 hℓ
  rw [mem_cnsDigits_iff] at hu0
  have hiff : ∀ q : ℕ, k * q < k * (ℓ - 1) + 1 ↔ q < ℓ := fun q ↦ by
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge
      have h1 : k * ℓ ≤ k * q := Nat.mul_le_mul_left k (not_lt.mp hge)
      have h2 : k * (ℓ - 1) + k = k * ℓ :=
        (mul_add_one k (ℓ - 1)).symm.trans (congrArg (k * ·) (by omega))
      omega
    · have h1 : k * q ≤ k * (ℓ - 1) := Nat.mul_le_mul_left k (by omega)
      omega
  refine ⟨Nat.le_add_left 1 _, fun m hm ↦ ?_, ?_⟩
  · rw [cnsDigits_comp_X_pow p hk]
    dsimp only; split_ifs with hkm
    · obtain ⟨q, rfl⟩ := hkm
      rw [Nat.mul_div_cancel_left q hk]
      exact h.2.1 q ((hiff q).mp hm)
    · exact zero_mem_cnsDigits (by omega)
  · have hpoly :
        (∑ m ∈ Finset.range (k * (ℓ - 1) + 1),
            C ((if k ∣ m then u (m / k) else 0 : ℕ) : ℤ) * X ^ m) =
          (∑ j ∈ Finset.range ℓ, C (u j : ℤ) * X ^ j).comp (X ^ k) := by
      ext m
      rw [coeff_sum_range_C_mul_X_pow, ← expand_eq_comp_X_pow, coeff_expand hk,
        coeff_sum_range_C_mul_X_pow]
      by_cases hkm : k ∣ m
      · obtain ⟨q, rfl⟩ := hkm
        have hdvd : k ∣ k * q := dvd_mul_right k q
        by_cases hq : q < ℓ
        · simp only [(hiff q).mpr hq, ↓reduceIte, hdvd, Nat.mul_div_cancel_left q hk, hq]
        · simp only [mt (hiff q).mp hq, ↓reduceIte, hdvd, Nat.mul_div_cancel_left q hk, hq]
      · simp only [hkm, ↓reduceIte, Nat.cast_zero, ite_self]
    exact hpoly ▸ (isCNSPoly_comp_X_pow hk h.isCNSPoly).2

end PaperLib.Polynomial
