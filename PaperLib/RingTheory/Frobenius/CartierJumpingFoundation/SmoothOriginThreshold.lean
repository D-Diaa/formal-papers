module

public import PaperLib.RingTheory.Frobenius.FThreshold
public import PaperLib.RingTheory.Frobenius.TestIdealScheme
public import PaperLib.RingTheory.FrobeniusSplitting.CartierTrace
public import Mathlib.Algebra.MvPolynomial.PDeriv
import PaperLib.RingTheory.Frobenius.Kunz.Regularity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Smooth-Locus Thresholds, Socle Criterion, and Monomial $F$-Pure Thresholds

This module establishes foundational tools for computing $F$-pure thresholds and $F$-thresholds
of hypersurfaces and monomial ideals in positive characteristic:

1. **Smooth-locus derivation non-vanishing**
   (`Ideal.pow_prime_pow_sub_one_notMem_bracketPow_of_derivation_notMem`): if a derivation `D`
   satisfies `D f ∉ M` at a prime ideal `M`, then `f ^ (p ^ e - 1) ∉ M.bracketPow (p ^ e)` for all
   `e : ℕ`, proved via an iterated Leibniz congruence and Wilson's theorem.
2. **Origin maximal ideal and monomial bracket powers** on `MvPolynomial σ k`
   (`MvPolynomial.originMaximalIdeal`, `MvPolynomial.mem_originMaximalIdeal_iff`,
   `MvPolynomial.isMaximal_originMaximalIdeal`,
   `MvPolynomial.mem_originMaximalIdeal_bracketPow_prime_pow_iff`).
3. **Flatness and finiteness of Frobenius** on `MvPolynomial σ k` over a `p`-perfect commutative
   ring `k` with `[Finite σ]` (`MvPolynomial.flat_frobenius_of_perfect`,
   `MvPolynomial.finite_frobenius_of_perfect`), derived from `MvPolynomial.frobeniusBasis`.
4. **Isolated-origin-singularity equality** (`MvPolynomial.fPureThreshold_eq_fThreshold_origin`):
   for a nonzero polynomial `f` vanishing at the origin whose singular locus meets the maximal
   spectrum only at `originMaximalIdeal σ k`, `(Ideal.span {f}).fPureThreshold p` coincides with
   `Ideal.fThreshold p f (originMaximalIdeal σ k)`.
5. **Socle criterion** (`MvPolynomial.fPureThreshold_eq_div_sub_one_of_socle`): if `f ^ a` lies in
   the socle modulo `originMaximalIdeal.bracketPow p` without lying inside it, then
   `(Ideal.span {f}).fPureThreshold p = a / (p - 1)`.
6. **Exact monomial $F$-pure threshold** (`MvPolynomial.fPureThreshold_monomial`): for any nonzero
   multi-index `d : σ →₀ ℕ`, the $F$-pure threshold of `monomial d 1` equals
   `min_{i ∈ d.support} 1 / d i`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib

namespace Ideal

open _root_.Ideal

private lemma prod_range_sub_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.range n, (n - i) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
    simp only [Nat.succ_sub_succ_eq_sub, ih, mul_comm]

private lemma derivation_iterate_mem_bracketPow_of_cast_eq_zero {K R : Type*} [CommRing K]
    [CommRing R] [Algebra K R] (q : ℕ) (hq0 : (q : R) = 0) (J : Ideal R) (D : Derivation K R R)
    (n : ℕ) {x : R} (hx : x ∈ J.bracketPow q) :
    D^[n] x ∈ J.bracketPow q := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact DifferentialOperator.derivation_apply_mem_bracketPow_of_cast_eq_zero q hq0 J D (ih hx)

private lemma iterate_derivation_mul_pow_sub_one {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] (p : ℕ) (hp : 1 ≤ p) (D : Derivation K R R) (u f : R) :
    ∀ j : ℕ, j ≤ p - 1 →
      D^[j] (u * f ^ (p - 1)) -
        u * (∏ i ∈ Finset.range j, ((p - 1 - i : ℕ) : R)) * f ^ (p - 1 - j) * D f ^ j ∈
        Ideal.span {f ^ (p - j)} := by
  intro j hj
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj_le : j ≤ p - 1 := Nat.le_of_succ_le hj
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (ih hj_le)
    have hDj : D^[j] (u * f ^ (p - 1)) =
        u * (∏ i ∈ Finset.range j, ((p - 1 - i : ℕ) : R)) * f ^ (p - 1 - j) * D f ^ j +
          f ^ (p - j) * a := by
      linear_combination ha
    rw [Function.iterate_succ_apply', hDj, map_add]
    set c : R := ∏ i ∈ Finset.range j, ((p - 1 - i : ℕ) : R)
    have hpj : p - j = (p - (j + 1)) + 1 := by omega
    have hp1j_eq : p - 1 - j = p - (j + 1) := by omega
    have hD_term1 : D (u * c * f ^ (p - 1 - j) * D f ^ j) =
        D (u * c * D f ^ j) * f ^ (p - (j + 1)) +
          u * (c * ((p - 1 - j : ℕ) : R)) * f ^ (p - 1 - (j + 1)) * D f ^ (j + 1) := by
      have hre : u * c * f ^ (p - 1 - j) * D f ^ j = (u * c * D f ^ j) * f ^ (p - 1 - j) := by
        ring
      rw [hre, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      rw [hp1j_eq]
      have hexp : p - (j + 1) - 1 = p - 1 - (j + 1) := by omega
      rw [hexp, pow_succ]
      ring
    have hD_term2 : D (f ^ (p - j) * a) ∈ Ideal.span {f ^ (p - (j + 1))} := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [hpj, pow_succ]
        exact Ideal.mem_span_singleton.mpr ⟨f * D a, by ring⟩
      · have hexp2 : p - j - 1 = p - (j + 1) := by omega
        rw [hexp2]
        exact Ideal.mem_span_singleton.mpr ⟨a * ((p - j : ℕ) : R) * D f, by ring⟩
    rw [hD_term1, Finset.prod_range_succ]
    have hdiff :
        (D (u * c * D f ^ j) * f ^ (p - (j + 1)) +
          u * (c * ((p - 1 - j : ℕ) : R)) * f ^ (p - 1 - (j + 1)) * D f ^ (j + 1) +
          D (f ^ (p - j) * a)) -
          u * (c * ((p - 1 - j : ℕ) : R)) * f ^ (p - 1 - (j + 1)) * D f ^ (j + 1) =
        D (u * c * D f ^ j) * f ^ (p - (j + 1)) + D (f ^ (p - j) * a) := by
      ring
    rw [hdiff]
    exact Ideal.add_mem _
      (Ideal.mem_span_singleton.mpr ⟨D (u * c * D f ^ j), by ring⟩) hD_term2

private lemma wilson_cast_eq_neg_one {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    (((p - 1).factorial : ℕ) : R) = -1 := by
  let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  calc
    (((p - 1).factorial : ℕ) : R) = φ (((p - 1).factorial : ℕ) : ZMod p) := by
      rw [map_natCast]
    _ = φ (-1) := by rw [hw]
    _ = -1 := by rw [map_neg, map_one]

/-- **Smooth-locus derivation non-vanishing**: over a Noetherian commutative ring `R` of prime
characteristic `p` with flat and finite Frobenius, if a `K`-derivation `D` satisfies `D f ∉ M`
for a prime ideal `M`, then `f ^ (p ^ e - 1) ∉ M.bracketPow (p ^ e)` for every `e : ℕ`. -/
theorem pow_prime_pow_sub_one_notMem_bracketPow_of_derivation_notMem {K R : Type*} [CommRing K]
    [CommRing R] [Algebra K R] [IsNoetherianRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (D : Derivation K R R)
    {M : Ideal R} [hM : M.IsPrime] {f : R} (hDf : D f ∉ M) :
    ∀ e : ℕ, f ^ (p ^ e - 1) ∉ M.bracketPow (p ^ e) := by
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  have hp1 : 1 ≤ p := hp.out.one_le
  intro e
  induction e with
  | zero =>
    rw [pow_zero, Nat.sub_self, pow_zero, Ideal.bracketPow_one]
    exact fun h1 ↦ hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
  | succ e ih =>
    intro hmem
    have hfM : f ∈ M := by
      have hle : M.bracketPow (p ^ (e + 1)) ≤ M :=
        M.bracketPow_le (pow_ne_zero (e + 1) hp.out.ne_zero)
      exact hM.mem_of_pow_mem (p ^ (e + 1) - 1) (hle hmem)
    have hnot_le : ¬ (Ideal.span {f ^ (p ^ e - 1)}).frobeniusRoot p e ≤ M := by
      intro hle
      have hbr := (Ideal.le_bracketPow_iff_frobeniusRoot_le p hflat hfin e).mpr hle
      exact ih (hbr (Ideal.mem_span_singleton_self _))
    obtain ⟨u, hu_root, hu_notM⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hexp : p ^ (e + 1) - 1 = (p - 1) * p ^ e + (p ^ e - 1) := by
      have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
      zify [hpe, hp1, Nat.one_le_pow (e + 1) p hp.out.pos]
      rw [pow_succ']
      ring
    have hspan_eq : Ideal.span {f ^ (p ^ (e + 1) - 1)} =
        (Ideal.span {f ^ (p - 1)}).bracketPow (p ^ e) * Ideal.span {f ^ (p ^ e - 1)} := by
      rw [Ideal.span_singleton_bracketPow, Ideal.span_singleton_mul_span_singleton,
        ← pow_mul, ← pow_add, hexp]
    have hbr_le : (Ideal.span {f ^ (p - 1)}).bracketPow (p ^ e) * Ideal.span {f ^ (p ^ e - 1)} ≤
        (M.bracketPow p).bracketPow (p ^ e) := by
      rw [← hspan_eq]
      have hpow_br : (M.bracketPow p).bracketPow (p ^ e) = M.bracketPow (p ^ (e + 1)) := by
        have h1 := Ideal.bracketPow_pow_bracketPow_pow hp0 M 1 e
        simpa [pow_one, Nat.add_comm] using h1
      rw [hpow_br, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
    have hroot_le : Ideal.span {f ^ (p - 1)} * (Ideal.span {f ^ (p ^ e - 1)}).frobeniusRoot p e ≤
        M.bracketPow p := by
      rw [← Ideal.frobeniusRoot_bracketPow_mul p hflat hfin e]
      exact (Ideal.le_bracketPow_iff_frobeniusRoot_le p hflat hfin e).mp hbr_le
    have huf_br : u * f ^ (p - 1) ∈ M.bracketPow p := by
      rw [mul_comm]
      exact hroot_le (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hu_root)
    have hiter_M : D^[p - 1] (u * f ^ (p - 1)) ∈ M :=
      M.bracketPow_le hp.out.ne_zero
        (derivation_iterate_mem_bracketPow_of_cast_eq_zero p hp0 M D (p - 1) huf_br)
    have hleib := iterate_derivation_mul_pow_sub_one p hp1 D u f (p - 1) le_rfl
    have hprod : (∏ i ∈ Finset.range (p - 1), ((p - 1 - i : ℕ) : R)) = -1 := by
      rw [← Nat.cast_prod, prod_range_sub_eq_factorial, wilson_cast_eq_neg_one p]
    have hp_sub : p - (p - 1) = 1 := by omega
    rw [hprod, Nat.sub_self, pow_zero, hp_sub, pow_one] at hleib
    have hsum_M : D^[p - 1] (u * f ^ (p - 1)) + u * D f ^ (p - 1) ∈ M := by
      have hle_span : Ideal.span {f} ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfM)
      have hrew : D^[p - 1] (u * f ^ (p - 1)) + u * D f ^ (p - 1) =
          D^[p - 1] (u * f ^ (p - 1)) - u * (-1) * 1 * D f ^ (p - 1) := by ring
      rw [hrew]
      exact hle_span hleib
    have huDf_M : u * D f ^ (p - 1) ∈ M := by
      have hrew : u * D f ^ (p - 1) =
          (D^[p - 1] (u * f ^ (p - 1)) + u * D f ^ (p - 1)) - D^[p - 1] (u * f ^ (p - 1)) := by
        ring
      rw [hrew]
      exact M.sub_mem hsum_M hiter_M
    rcases hM.mem_or_mem huDf_M with huM | hDf_pow
    · exact hu_notM huM
    · exact hDf (hM.mem_of_pow_mem (p - 1) hDf_pow)

end Ideal

namespace MvPolynomial

open _root_.MvPolynomial

/-! ### Origin maximal ideal and monomial bracket powers -/

/-- The maximal ideal at the origin in `MvPolynomial σ k`, generated by all indeterminates
`MvPolynomial.X i`. -/
noncomputable def originMaximalIdeal (σ k : Type*) [CommSemiring k] : Ideal (MvPolynomial σ k) :=
  Ideal.span (Set.range (X : σ → MvPolynomial σ k))

/-- Definitional unfolding of `MvPolynomial.originMaximalIdeal`. -/
theorem originMaximalIdeal_def (σ k : Type*) [CommSemiring k] :
    originMaximalIdeal σ k = Ideal.span (Set.range (X : σ → MvPolynomial σ k)) := by
  unfold originMaximalIdeal
  rfl

/-- Every indeterminate `X i` belongs to `originMaximalIdeal σ k`. -/
theorem X_mem_originMaximalIdeal {σ k : Type*} [CommSemiring k] (i : σ) :
    (X i : MvPolynomial σ k) ∈ originMaximalIdeal σ k := by
  rw [originMaximalIdeal_def]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- A multivariate polynomial belongs to `originMaximalIdeal σ k` if and only if its constant
coefficient vanishes. -/
@[simp, grind =]
theorem mem_originMaximalIdeal_iff {σ k : Type*} [CommSemiring k] {f : MvPolynomial σ k} :
    f ∈ originMaximalIdeal σ k ↔ f.coeff 0 = 0 := by
  classical
  constructor
  · intro hf
    rw [originMaximalIdeal_def] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx =>
      change (a * x).coeff 0 = 0
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have h0 : p.1 + p.2 = 0 := Finset.mem_antidiagonal.mp hp
      have hp2 : p.2 = 0 := (add_eq_zero.mp h0).2
      rw [hp2, hx, mul_zero]
  · intro hf0
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := by
      intro h0
      subst h0
      exact (mem_support_iff.mp hd) hf0
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
    have hdi : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Nat.sub_add_cancel hdi]
      · simp [Finsupp.single_eq_of_ne hji]
    have hmul : monomial d (f.coeff d) =
        monomial (d - Finsupp.single i 1) (f.coeff d) * X i := by
      rw [X, monomial_mul_monomial, mul_one, hadd]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (X_mem_originMaximalIdeal i)

/-- Over a field `k`, `originMaximalIdeal σ k` is a maximal ideal. -/
theorem isMaximal_originMaximalIdeal {σ k : Type*} [Field k] :
    (originMaximalIdeal σ k).IsMaximal := by
  have hker : originMaximalIdeal σ k = RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) := by
    ext f
    rw [RingHom.mem_ker, constantCoeff_eq, mem_originMaximalIdeal_iff]
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, by simp⟩

/-- In prime characteristic `p`, the `p ^ e`-th bracket power of `originMaximalIdeal σ k` is
generated by the pure powers `X i ^ p ^ e`. -/
theorem originMaximalIdeal_bracketPow_prime_pow {σ k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e : ℕ) :
    (originMaximalIdeal σ k).bracketPow (p ^ e) =
      Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ k) ^ p ^ e) := by
  rw [originMaximalIdeal_def, Ideal.span_bracketPow_pow (CharP.cast_eq_zero _ p)]
  congr 1
  ext y
  simp

/-- A polynomial belongs to `(originMaximalIdeal σ k).bracketPow (p ^ e)` if and only if every
monomial appearing in it has some exponent at least `p ^ e`. -/
theorem mem_originMaximalIdeal_bracketPow_prime_pow_iff {σ k : Type*} [CommRing k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (e : ℕ) {g : MvPolynomial σ k} :
    g ∈ (originMaximalIdeal σ k).bracketPow (p ^ e) ↔
      ∀ d : σ →₀ ℕ, (∀ i : σ, d i < p ^ e) → g.coeff d = 0 := by
  classical
  rw [originMaximalIdeal_bracketPow_prime_pow p e]
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro d hd
      dsimp only
      rw [X_pow_eq_monomial, coeff_monomial]
      split_ifs with hEq
      · exfalso
        have hlt := hd i
        rw [← hEq, Finsupp.single_eq_same] at hlt
        exact lt_irrefl _ hlt
      · rfl
    | zero => intro d _; simp
    | add x y _ _ hx hy => intro d hd; simp [hx d hd, hy d hd]
    | smul a x _ hx =>
      intro d hd
      change (a * x).coeff d = 0
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hadd : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
      have hq2 : ∀ i : σ, q.2 i < p ^ e := fun i ↦ by
        calc q.2 i ≤ q.1 i + q.2 i := Nat.le_add_left _ _
          _ = d i := by rw [← Finsupp.add_apply, hadd]
          _ < p ^ e := hd i
      rw [hx q.2 hq2, mul_zero]
  · intro hzero
    rw [g.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hcoeff_ne : g.coeff d ≠ 0 := mem_support_iff.mp hd
    have hex : ∃ i : σ, p ^ e ≤ d i := by
      by_contra hall
      push Not at hall
      exact hcoeff_ne (hzero d hall)
    obtain ⟨i, hi⟩ := hex
    have hadd : d - Finsupp.single i (p ^ e) + Finsupp.single i (p ^ e) = d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Nat.sub_add_cancel hi]
      · simp [Finsupp.single_eq_of_ne hji]
    have hmul : monomial d (g.coeff d) =
        monomial (d - Finsupp.single i (p ^ e)) (g.coeff d) * X i ^ p ^ e := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hadd]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-! ### Flatness and finiteness of Frobenius over perfect rings -/

private lemma frobenius_eq_algebraMap_comp_toFrobeniusBase {σ k : Type*} [CommRing k] (p : ℕ)
    [Fact p.Prime] [ExpChar k p] [ExpChar (MvPolynomial σ k) p] :
    frobenius (MvPolynomial σ k) p =
      (algebraMap
        (FrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p))
        (MvPolynomial σ k)).comp
        (toFrobeniusBase (MvPolynomial σ k) p
          (mvPolynomial_natCast_eq_zero σ k p)).toRingHom := by
  rw [algebraMap_frobeniusBase_self_eq, RingHom.comp_assoc]
  exact RingHom.ext fun x ↦ by simp [TauCeti.powRingHom_eq_frobenius]

/-- Over a `p`-perfect commutative ring `k` of prime characteristic `p` with `[Finite σ]`, the
Frobenius endomorphism of `MvPolynomial σ k` is flat. -/
theorem flat_frobenius_of_perfect {σ k : Type*} [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Finite σ] :
    (frobenius (MvPolynomial σ k) p).Flat := by
  have _ : ExpChar k p := .prime hp.out
  have _ : ExpChar (MvPolynomial σ k) p := .prime hp.out
  rw [frobenius_eq_algebraMap_comp_toFrobeniusBase p]
  have h1 : (toFrobeniusBase (MvPolynomial σ k) p
      (mvPolynomial_natCast_eq_zero σ k p)).toRingHom.Flat :=
    RingHom.Flat.of_bijective (toFrobeniusBase _ p _).bijective
  have _ : Module.Free
      (FrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p))
      (MvPolynomial σ k) :=
    Module.Free.of_basis (frobeniusBasis (σ := σ) (k := k) (p := p))
  have h2 : (algebraMap
      (FrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p))
      (MvPolynomial σ k)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  exact h1.comp h2

/-- Over a `p`-perfect commutative ring `k` of prime characteristic `p` with `[Finite σ]`, the
Frobenius endomorphism of `MvPolynomial σ k` is finite. -/
theorem finite_frobenius_of_perfect {σ k : Type*} [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] [Finite σ] :
    (frobenius (MvPolynomial σ k) p).Finite := by
  have _ : ExpChar k p := .prime hp.out
  have _ : ExpChar (MvPolynomial σ k) p := .prime hp.out
  rw [frobenius_eq_algebraMap_comp_toFrobeniusBase p]
  have h1 : (toFrobeniusBase (MvPolynomial σ k) p
      (mvPolynomial_natCast_eq_zero σ k p)).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ (toFrobeniusBase _ p _).surjective
  have _ : Finite (σ →₀ Fin p) :=
    Finite.of_equiv (σ → Fin p) Finsupp.equivFunOnFinite.symm
  have _ : Module.Finite
      (FrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p))
      (MvPolynomial σ k) :=
    Module.Finite.of_basis (frobeniusBasis (σ := σ) (k := k) (p := p))
  have h2 : (algebraMap
      (FrobeniusBase (MvPolynomial σ k) p (mvPolynomial_natCast_eq_zero σ k p))
      (MvPolynomial σ k)).Finite :=
    RingHom.finite_algebraMap.mpr inferInstance
  exact h2.comp h1

/-! ### Isolated-origin-singularity equality and socle criterion -/

/-- If a nonzero polynomial `f ∈ originMaximalIdeal σ k` has an isolated singularity at the origin
(meaning every maximal ideal containing `f` and all partial derivatives `pderiv i f` equals
`originMaximalIdeal σ k`), then its $F$-pure threshold equals its $F$-threshold with respect to
`originMaximalIdeal σ k`. -/
theorem fPureThreshold_eq_fThreshold_origin {σ k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [Finite σ] (hflat : (frobenius (MvPolynomial σ k) p).Flat)
    (hfin : (frobenius (MvPolynomial σ k) p).Finite) {f : MvPolynomial σ k} (hf0 : f ≠ 0)
    (hf_mem : f ∈ originMaximalIdeal σ k)
    (hiso : ∀ M : Ideal (MvPolynomial σ k), M.IsMaximal → f ∈ M →
      (∀ i : σ, pderiv i f ∈ M) → M = originMaximalIdeal σ k) :
    (Ideal.span {f}).fPureThreshold p = Ideal.fThreshold p f (originMaximalIdeal σ k) := by
  have _ : Fintype σ := Fintype.ofFinite σ
  have _ : IsNoetherianRing (MvPolynomial σ k) := inferInstance
  have _ : IsRegularRing (MvPolynomial σ k) := IsRegularRing.of_flat_frobenius p hflat
  have hfnzd : f ∈ nonZeroDivisors (MvPolynomial σ k) := mem_nonZeroDivisors_of_ne_zero hf0
  have h𝔪_max : (originMaximalIdeal σ k).IsMaximal := isMaximal_originMaximalIdeal
  have h𝔪_ne : originMaximalIdeal σ k ≠ ⊤ := h𝔪_max.ne_top
  have hf_rad : f ∈ (originMaximalIdeal σ k).radical := Ideal.le_radical hf_mem
  have hspan_ne : Ideal.span {f} ≠ ⊤ := fun htop ↦
    h𝔪_ne (top_le_iff.mp (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_mem)))
  have hann := Ideal.annihilator_span_singleton_eq_bot hfnzd
  refine le_antisymm ?_ ?_
  · have hmem : Ideal.fThreshold p f (originMaximalIdeal σ k) ∈
        (Ideal.span {f}).fJumpingNumbers p :=
      (Ideal.mem_fJumpingNumbers_span_singleton_iff_exists_fThreshold p hfin hfnzd _).mpr
        ⟨originMaximalIdeal σ k, h𝔪_ne, hf_rad, rfl⟩
    rw [Ideal.fPureThreshold_def]
    exact csInf_le ⟨0, fun c hc ↦ hc.1.le⟩ hmem
  · have htop_of_lt : ∀ c : ℝ, c < Ideal.fThreshold p f (originMaximalIdeal σ k) →
        (Ideal.span {f}).testIdeal p c = ⊤ := by
      intro c hc_lt
      by_cases hc0 : c ≤ 0
      · exact (Ideal.span {f}).testIdeal_of_nonpos hp.out.ne_zero hc0
      · push Not at hc0
        rw [Ideal.fThreshold_def] at hc_lt
        obtain ⟨e, he_lt⟩ := (lt_ciSup_iff (Ideal.bddAbove_nuThreshold_div p h𝔪_ne hf_rad)).mp hc_lt
        have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) := by
          exact pow_pos (Nat.cast_pos.mpr hp.out.pos) _
        have hmul_lt : c * (p : ℝ) ^ (e : ℕ) <
            (Ideal.nuThreshold p f (originMaximalIdeal σ k) e : ℝ) :=
          (lt_div_iff₀ hpe_pos).mp he_lt
        let m : ℕ := ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊
        have hm_le_nu : m ≤ Ideal.nuThreshold p f (originMaximalIdeal σ k) e :=
          Nat.ceil_le.mpr hmul_lt.le
        have hnu_lt_pe : Ideal.nuThreshold p f (originMaximalIdeal σ k) e < p ^ (e : ℕ) :=
          (Ideal.nuThreshold_lt_iff p h𝔪_ne hf_rad e (p ^ (e : ℕ))).mpr
            (Ideal.pow_mem_bracketPow hf_mem (p ^ (e : ℕ)))
        have hm_le_sub : m ≤ p ^ (e : ℕ) - 1 :=
          Nat.le_sub_one_of_lt (lt_of_le_of_lt hm_le_nu hnu_lt_pe)
        have hroot_top : ((Ideal.span {f}) ^ m).frobeniusRoot p (e : ℕ) = ⊤ := by
          by_contra hne_top
          obtain ⟨M, hM_max, hle_M⟩ := Ideal.exists_le_maximal _ hne_top
          have _ : M.IsPrime := hM_max.isPrime
          have hbr_M : (Ideal.span {f}) ^ m ≤ M.bracketPow (p ^ (e : ℕ)) :=
            (Ideal.le_bracketPow_iff_frobeniusRoot_le p hflat hfin (e : ℕ)).mpr hle_M
          have hfm_M : f ^ m ∈ M.bracketPow (p ^ (e : ℕ)) :=
            hbr_M (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self f) m)
          by_cases hM_eq : M = originMaximalIdeal σ k
          · subst hM_eq
            exact (Ideal.le_nuThreshold_iff p h𝔪_ne hf_rad e m).mp hm_le_nu hfm_M
          · have hfM : f ∈ M := by
              have hfm_in_M : f ^ m ∈ M :=
                M.bracketPow_le (pow_ne_zero (e : ℕ) hp.out.ne_zero) hfm_M
              exact hM_max.isPrime.mem_of_pow_mem m hfm_in_M
            have hex_i : ∃ i : σ, pderiv i f ∉ M := by
              by_contra hall
              push Not at hall
              exact hM_eq (hiso M hM_max hfM hall)
            obtain ⟨i, hi⟩ := hex_i
            have hnot_br : f ^ (p ^ (e : ℕ) - 1) ∉ M.bracketPow (p ^ (e : ℕ)) :=
              Ideal.pow_prime_pow_sub_one_notMem_bracketPow_of_derivation_notMem
                p hflat hfin (pderiv i) hi (e : ℕ)
            have hmem_sub : f ^ (p ^ (e : ℕ) - 1) ∈ M.bracketPow (p ^ (e : ℕ)) := by
              have hsplit : f ^ (p ^ (e : ℕ) - 1) =
                  f ^ m * f ^ (p ^ (e : ℕ) - 1 - m) := by
                rw [← pow_add, Nat.add_sub_of_le hm_le_sub]
              rw [hsplit]
              exact Ideal.mul_mem_right _ _ hfm_M
            exact hnot_br hmem_sub
        rw [Ideal.testIdeal_def]
        exact top_le_iff.mp (hroot_top ▸ le_iSup
          (fun j : ℕ+ ↦ ((Ideal.span {f}) ^ ⌈c * (p : ℝ) ^ (j : ℕ)⌉₊).frobeniusRoot p (j : ℕ)) e)
    by_contra hlt
    push Not at hlt
    exact (Ideal.fPureThreshold_spec p hflat hfin hann hspan_ne).2.2.1 (htop_of_lt _ hlt)

/-- **Socle criterion for the $F$-pure threshold**: under the isolated-origin-singularity
hypotheses of `fPureThreshold_eq_fThreshold_origin`, if `a : ℕ` satisfies
`f ^ a ∉ (originMaximalIdeal σ k).bracketPow p` and
`Ideal.span {f ^ a} * originMaximalIdeal σ k ≤ (originMaximalIdeal σ k).bracketPow p`, then
`(Ideal.span {f}).fPureThreshold p = a / (p - 1)`. -/
theorem fPureThreshold_eq_div_sub_one_of_socle {σ k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [Finite σ] (hflat : (frobenius (MvPolynomial σ k) p).Flat)
    (hfin : (frobenius (MvPolynomial σ k) p).Finite) {f : MvPolynomial σ k} (hf0 : f ≠ 0)
    (hf_mem : f ∈ originMaximalIdeal σ k)
    (hiso : ∀ M : Ideal (MvPolynomial σ k), M.IsMaximal → f ∈ M →
      (∀ i : σ, pderiv i f ∈ M) → M = originMaximalIdeal σ k)
    {a : ℕ} (hnot : f ^ a ∉ (originMaximalIdeal σ k).bracketPow p)
    (hsocle : Ideal.span {f ^ a} * originMaximalIdeal σ k ≤
      (originMaximalIdeal σ k).bracketPow p) :
    (Ideal.span {f}).fPureThreshold p = (a : ℝ) / ((p : ℝ) - 1) := by
  have _ : Fintype σ := Fintype.ofFinite σ
  have _ : IsNoetherianRing (MvPolynomial σ k) := inferInstance
  have _ : IsRegularRing (MvPolynomial σ k) := IsRegularRing.of_flat_frobenius p hflat
  have hp0 : (p : MvPolynomial σ k) = 0 := CharP.cast_eq_zero _ p
  have hfnzd : f ∈ nonZeroDivisors (MvPolynomial σ k) := mem_nonZeroDivisors_of_ne_zero hf0
  have h𝔪_max : (originMaximalIdeal σ k).IsMaximal := isMaximal_originMaximalIdeal
  have h𝔪_ne : originMaximalIdeal σ k ≠ ⊤ := h𝔪_max.ne_top
  have hf_rad : f ∈ (originMaximalIdeal σ k).radical := Ideal.le_radical hf_mem
  have hnu_f : ¬ IsUnit f := fun hu ↦ h𝔪_ne (Ideal.eq_top_of_isUnit_mem _ hf_mem hu)
  have heq_ft : (Ideal.span {f}).fPureThreshold p =
      Ideal.fThreshold p f (originMaximalIdeal σ k) :=
    fPureThreshold_eq_fThreshold_origin p hflat hfin hf0 hf_mem hiso
  refine le_antisymm ?_ ?_
  · rw [heq_ft, Ideal.fThreshold_def]
    let M : ℕ → ℕ := fun e ↦ a * ∑ j ∈ Finset.range e, p ^ j
    have hpow_mem : ∀ e : ℕ,
        f ^ (M e + 1) ∈ (originMaximalIdeal σ k).bracketPow (p ^ e) := by
      intro e
      induction e with
      | zero =>
        simpa [M, Ideal.bracketPow_one] using hf_mem
      | succ e ih =>
        have hexp : M (e + 1) + 1 = a * p ^ e + (M e + 1) := by
          dsimp only [M]
          rw [Finset.sum_range_succ]
          ring
        have hpow_split : f ^ (M (e + 1) + 1) = (f ^ a) ^ p ^ e * f ^ (M e + 1) := by
          rw [hexp, pow_add, pow_mul]
        rw [hpow_split]
        have h1 : (f ^ a) ^ p ^ e ∈ (Ideal.span {f ^ a}).bracketPow (p ^ e) :=
          Ideal.pow_mem_bracketPow (Ideal.mem_span_singleton_self _) (p ^ e)
        have hmul := Ideal.mul_mem_mul h1 ih
        rw [← Ideal.mul_bracketPow_pow hp0] at hmul
        have hle := Ideal.bracketPow_mono hsocle (p ^ e)
        have hbr : ((originMaximalIdeal σ k).bracketPow p).bracketPow (p ^ e) =
            (originMaximalIdeal σ k).bracketPow (p ^ (e + 1)) := by
          have h := Ideal.bracketPow_pow_bracketPow_pow hp0 (originMaximalIdeal σ k) 1 e
          simpa [pow_one, Nat.add_comm] using h
        exact hbr ▸ hle hmul
    refine ciSup_le fun e ↦ ?_
    have hnu_lt : Ideal.nuThreshold p f (originMaximalIdeal σ k) e < M e + 1 :=
      (Ideal.nuThreshold_lt_iff p h𝔪_ne hf_rad e (M e + 1)).mpr (hpow_mem e)
    have hnu_le : Ideal.nuThreshold p f (originMaximalIdeal σ k) e ≤ M e :=
      Nat.lt_succ_iff.mp hnu_lt
    have hp_real_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) := pow_pos (by linarith) _
    have hgeom : (∑ j ∈ Finset.range (e : ℕ), (p : ℝ) ^ j) * ((p : ℝ) - 1) =
        (p : ℝ) ^ (e : ℕ) - 1 :=
      geom_sum_mul (p : ℝ) (e : ℕ)
    have hM_real : (M e : ℝ) = (a : ℝ) * (((p : ℝ) ^ (e : ℕ) - 1) / ((p : ℝ) - 1)) := by
      dsimp only [M]
      push_cast
      congr 1
      rw [eq_div_iff hp1_pos.ne']
      exact hgeom
    have hnu_real : (Ideal.nuThreshold p f (originMaximalIdeal σ k) e : ℝ) ≤ (M e : ℝ) := by
      exact_mod_cast hnu_le
    rw [div_le_iff₀ hpe_pos]
    calc
      (Ideal.nuThreshold p f (originMaximalIdeal σ k) e : ℝ) ≤ (M e : ℝ) := hnu_real
      _ = (a : ℝ) * (((p : ℝ) ^ (e : ℕ) - 1) / ((p : ℝ) - 1)) := hM_real
      _ ≤ (a : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (e : ℕ) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        gcongr
        linarith
  · have ha_le_nu : a ≤ Ideal.nuThreshold p f (originMaximalIdeal σ k) 1 :=
      (Ideal.le_nuThreshold_iff p h𝔪_ne hf_rad 1 a).mpr (by simpa [pow_one] using hnot)
    have hlt_ft : (Ideal.nuThreshold p f (originMaximalIdeal σ k) 1 : ℝ) / (p : ℝ) ^ 1 <
        Ideal.fThreshold p f (originMaximalIdeal σ k) :=
      Ideal.nuThreshold_div_lt_fThreshold p h𝔪_ne hf_rad hfnzd 1
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ 1 := pow_pos (Nat.cast_pos.mpr hp.out.pos) 1
    have ha_div_lt : (a : ℝ) / (p : ℝ) ^ 1 < (Ideal.span {f}).fPureThreshold p := by
      rw [heq_ft]
      calc (a : ℝ) / (p : ℝ) ^ 1
          ≤ (Ideal.nuThreshold p f (originMaximalIdeal σ k) 1 : ℝ) / (p : ℝ) ^ 1 := by
            gcongr
        _ < Ideal.fThreshold p f (originMaximalIdeal σ k) := hlt_ft
    have hnot_Ioo := Ideal.fPureThreshold_notMem_Ioo p hflat hfin hfnzd hnu_f (e := 1) le_rfl a
    by_contra hlt
    push Not at hlt
    exact hnot_Ioo ⟨ha_div_lt, by simpa [pow_one] using hlt⟩

/-- Variant of `fPureThreshold_eq_div_sub_one_of_socle` checking the socle condition on the
coordinate generators `X i`. -/
theorem fPureThreshold_eq_div_sub_one_of_forall_mul_X {σ k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] [Finite σ] (hflat : (frobenius (MvPolynomial σ k) p).Flat)
    (hfin : (frobenius (MvPolynomial σ k) p).Finite) {f : MvPolynomial σ k} (hf0 : f ≠ 0)
    (hf_mem : f ∈ originMaximalIdeal σ k)
    (hiso : ∀ M : Ideal (MvPolynomial σ k), M.IsMaximal → f ∈ M →
      (∀ i : σ, pderiv i f ∈ M) → M = originMaximalIdeal σ k)
    {a : ℕ} (hnot : f ^ a ∉ (originMaximalIdeal σ k).bracketPow p)
    (hsocle : ∀ i : σ, f ^ a * X i ∈ (originMaximalIdeal σ k).bracketPow p) :
    (Ideal.span {f}).fPureThreshold p = (a : ℝ) / ((p : ℝ) - 1) := by
  refine fPureThreshold_eq_div_sub_one_of_socle p hflat hfin hf0 hf_mem hiso hnot ?_
  rw [originMaximalIdeal_def, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨x, rfl, y, ⟨i, rfl⟩, rfl⟩
  exact hsocle i

/-! ### Exact $F$-pure threshold of a monomial -/

private lemma pow_prime_pow_eq_expand_map {σ k : Type*} [CommRing k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (e : ℕ) (h : MvPolynomial σ k) :
    h ^ (p ^ e) =
      expand (p ^ e) (map (iterateFrobenius k p e) h) := by
  have _ : ExpChar k p := .prime hp.out
  have _ : ExpChar (MvPolynomial σ k) p := .prime hp.out
  change iterateFrobenius (MvPolynomial σ k) p e h =
    ((expand (p ^ e) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k).toRingHom.comp
      (map (iterateFrobenius k p e))) h
  refine RingHom.congr_fun ?_ h
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [iterateFrobenius_def]
  · intro i
    simp [iterateFrobenius_def]

private lemma exists_semilinear_retraction {k : Type*} [Field k] (φ : k →+* k) :
    ∃ ρ : k →+ k, ρ 1 = 1 ∧ ∀ a b : k, ρ (φ a * b) = a * ρ b := by
  let e : k ≃+* φ.fieldRange :=
    RingEquiv.ofBijective φ.rangeRestrictField
      ⟨fun x y h ↦ φ.injective (congrArg Subtype.val h),
        fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hinj : Function.Injective (Algebra.linearMap φ.fieldRange k) := Subtype.val_injective
  obtain ⟨g, hg⟩ :=
    (Algebra.linearMap φ.fieldRange k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨e.symm.toAddMonoidHom.comp g.toAddMonoidHom, ?_, ?_⟩
  · have h1 := LinearMap.congr_fun hg 1
    change e.symm (g 1) = 1
    have h1' : g 1 = 1 := by simpa [Algebra.linearMap_apply] using h1
    rw [h1', map_one]
  · intro a b
    change e.symm (g (φ a * b)) = a * e.symm (g b)
    have hsmul : φ a * b = e a • b := rfl
    rw [hsmul, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]

private lemma one_mem_of_monomial_mem_bracketPow {σ k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (e : ℕ) {r : σ →₀ ℕ} (hr : ∀ i : σ, r i < p ^ e) {J : Ideal (MvPolynomial σ k)}
    (hmem : monomial r (1 : k) ∈ J.bracketPow (p ^ e)) :
    (1 : MvPolynomial σ k) ∈ J := by
  classical
  have _ : ExpChar k p := .prime hp.out
  obtain ⟨ρ, hρ1, hρmul⟩ := exists_semilinear_retraction (iterateFrobenius k p e)
  have hsum_coeff : ∀ (g : MvPolynomial σ k) (d : σ →₀ ℕ),
      (∑ m ∈ g.support, monomial m (ρ (g.coeff m))).coeff d = ρ (g.coeff d) := by
    intro g d
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · push Not at h
      rw [h, map_zero]
  let ρPoly : MvPolynomial σ k →+ MvPolynomial σ k :=
    { toFun := fun g ↦ ∑ m ∈ g.support, monomial m (ρ (g.coeff m))
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by
        ext d
        rw [hsum_coeff (g₁ + g₂) d, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, hsum_coeff, hsum_coeff, map_add] }
  have hρPoly_coeff : ∀ (g : MvPolynomial σ k) (d : σ →₀ ℕ),
      (ρPoly g).coeff d = ρ (g.coeff d) := fun g d ↦ hsum_coeff g d
  have hρPoly_one : ρPoly 1 = 1 := by
    ext d
    rw [hρPoly_coeff, coeff_one]
    split_ifs
    · exact hρ1
    · exact map_zero ρ
  have hρPoly_mul : ∀ (h g : MvPolynomial σ k),
      ρPoly (map (iterateFrobenius k p e) h * g) = h * ρPoly g := by
    intro h g
    ext d
    rw [hρPoly_coeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [coeff_map, hρmul, hρPoly_coeff]
  have hcartier_mem : ∀ x ∈ J.bracketPow (p ^ e),
      ∀ s : MvPolynomial σ k, ρPoly (cartier k (p ^ e) r (s * x)) ∈ J := by
    intro x hx
    rw [Ideal.bracketPow_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro s
      obtain ⟨h, hhJ, rfl⟩ := hy
      have h1 : s * h ^ p ^ e = expand (p ^ e) (map (iterateFrobenius k p e) h) * s := by
        rw [mul_comm, pow_prime_pow_eq_expand_map p e h]
      rw [h1, cartier_expand_mul hr, hρPoly_mul]
      exact Ideal.mul_mem_right _ _ hhJ
    | zero =>
      intro s
      simp [J.zero_mem]
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      intro s
      rw [mul_add, map_add, map_add]
      exact J.add_mem (hx₁ s) (hx₂ s)
    | smul a x₁ _ hx₁ =>
      intro s
      change ρPoly (cartier k (p ^ e) r (s * (a * x₁))) ∈ J
      rw [← mul_assoc]
      exact hx₁ (s * a)
  have hcm : cartier k (p ^ e) r (monomial r (1 : k)) = 1 := by
    ext d
    rw [coeff_cartier, coeff_monomial, coeff_one]
    have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have : p ^ e • d = 0 := by
        have h' := congrArg (· - r) h1
        simp at h'
        exact h'.symm
      exact h2 ((smul_eq_zero.mp this).resolve_left hpe_pos.ne').symm
    · exfalso
      subst h2
      exact h1 (by simp)
    · rfl
  have h1 := hcartier_mem (monomial r 1) hmem 1
  rwa [one_mul, hcm, hρPoly_one] at h1

/-- **Exact $F$-pure threshold of a monomial**: over a field `k` of prime characteristic `p` with
`[Finite σ]` and flat, finite Frobenius, the $F$-pure threshold of `monomial d 1` for any nonzero
`d : σ →₀ ℕ` is `min_{i ∈ d.support} 1 / d i`. -/
theorem fPureThreshold_monomial {σ k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    [Finite σ] (hflat : (frobenius (MvPolynomial σ k) p).Flat)
    (hfin : (frobenius (MvPolynomial σ k) p).Finite) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    (Ideal.span {monomial d (1 : k)}).fPureThreshold p =
      d.support.inf' (Finsupp.support_nonempty_iff.mpr hd) fun i ↦ (1 : ℝ) / (d i : ℝ) := by
  classical
  have _ : Fintype σ := Fintype.ofFinite σ
  have _ : IsNoetherianRing (MvPolynomial σ k) := inferInstance
  let S := d.support
  have hS : S.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  let μ : ℝ := S.inf' hS fun i ↦ (1 : ℝ) / (d i : ℝ)
  have hf0 : monomial d (1 : k) ≠ 0 := by
    intro h0
    have := congrArg (fun g : MvPolynomial σ k ↦ g.coeff d) h0
    simp at this
  have hfnzd : monomial d (1 : k) ∈ nonZeroDivisors (MvPolynomial σ k) :=
    mem_nonZeroDivisors_of_ne_zero hf0
  have hann := Ideal.annihilator_span_singleton_eq_bot hfnzd
  have hspan_ne : Ideal.span {monomial d (1 : k)} ≠ ⊤ := by
    intro htop
    have hmem0 : monomial d (1 : k) ∈ originMaximalIdeal σ k := by
      rw [mem_originMaximalIdeal_iff, coeff_monomial]
      simp [hd]
    exact isMaximal_originMaximalIdeal.ne_top
      (top_le_iff.mp (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem0)))
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hS (fun i ↦ (1 : ℝ) / (d i : ℝ))
    have hdi₀_pos : 0 < d i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀S)
    have hle_X : (Ideal.span {monomial d (1 : k)}).testIdeal p μ ≤ Ideal.span {X i₀} := by
      rw [Ideal.testIdeal_def]
      refine iSup_le fun e ↦ Ideal.frobeniusRoot_le_of_le_bracketPow ?_
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_bracketPow,
        Ideal.span_le, Set.singleton_subset_iff]
      let m : ℕ := ⌈μ * (p : ℝ) ^ (e : ℕ)⌉₊
      have hpe_le : p ^ (e : ℕ) ≤ m * d i₀ := by
        have hdi₀_real : (0 : ℝ) < (d i₀ : ℝ) := Nat.cast_pos.mpr hdi₀_pos
        have h1 : (p : ℝ) ^ (e : ℕ) ≤ (m : ℝ) * (d i₀ : ℝ) := by
          have hceil : μ * (p : ℝ) ^ (e : ℕ) ≤ (m : ℝ) := Nat.le_ceil _
          have hμ : μ = (1 : ℝ) / (d i₀ : ℝ) := hi₀_eq
          rw [hμ] at hceil
          calc (p : ℝ) ^ (e : ℕ)
              = ((1 : ℝ) / (d i₀ : ℝ) * (p : ℝ) ^ (e : ℕ)) * (d i₀ : ℝ) := by
                field_simp
            _ ≤ (m : ℝ) * (d i₀ : ℝ) := by gcongr
        exact_mod_cast h1
      have hpow : (monomial d (1 : k)) ^ m = monomial (m • d) (1 : k) := by
        rw [monomial_pow, one_pow]
      rw [hpow]
      have hadd : m • d - Finsupp.single i₀ (p ^ (e : ℕ)) + Finsupp.single i₀ (p ^ (e : ℕ)) =
          m • d := by
        ext j
        by_cases hji : j = i₀
        · subst hji; simp [Nat.sub_add_cancel hpe_le]
        · simp [Finsupp.single_eq_of_ne hji]
      have hmul : monomial (m • d) (1 : k) =
          monomial (m • d - Finsupp.single i₀ (p ^ (e : ℕ))) (1 : k) * X i₀ ^ p ^ (e : ℕ) := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hadd]
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hX_ne_top : Ideal.span {(X i₀ : MvPolynomial σ k)} ≠ ⊤ := fun htop ↦
      isMaximal_originMaximalIdeal.ne_top
        (top_le_iff.mp (htop ▸ Ideal.span_le.mpr
          (Set.singleton_subset_iff.mpr (X_mem_originMaximalIdeal i₀))))
    have hne_top : (Ideal.span {monomial d (1 : k)}).testIdeal p μ ≠ ⊤ := fun htop ↦
      hX_ne_top (top_le_iff.mp (htop ▸ hle_X))
    exact (Ideal.fPureThreshold_le_iff_testIdeal_ne_top p hflat hfin hann hspan_ne).mpr hne_top
  · have htop_of_lt : ∀ c : ℝ, c < μ → (Ideal.span {monomial d (1 : k)}).testIdeal p c = ⊤ := by
      intro c hc_lt
      by_cases hc0 : c ≤ 0
      · exact (Ideal.span {monomial d (1 : k)}).testIdeal_of_nonpos hp.out.ne_zero hc0
      · push Not at hc0
        let M : ℕ := S.sup' hS d
        have hM_pos : 0 < M := by
          obtain ⟨i₀, hi₀⟩ := hS
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀))
            (Finset.le_sup' d hi₀)
        obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hS d
        have hcM_lt : c * (M : ℝ) < 1 := by
          have hμ_le : μ ≤ (1 : ℝ) / (M : ℝ) := by
            change μ ≤ (1 : ℝ) / ((S.sup' hS d : ℕ) : ℝ)
            rw [hi₀_eq]
            exact Finset.inf'_le (fun i ↦ (1 : ℝ) / (d i : ℝ)) hi₀S
          have hc_lt' : c < (1 : ℝ) / (M : ℝ) := lt_of_lt_of_le hc_lt hμ_le
          have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
          exact (lt_div_iff₀ hM_real).mp hc_lt'
        have hgap : (0 : ℝ) < 1 - c * (M : ℝ) := by linarith
        obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / (1 - c * (M : ℝ)))
        let e : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
        have hpe_gt : (M : ℝ) / (1 - c * (M : ℝ)) < (p : ℝ) ^ (e : ℕ) := by
          have hpow_gt : N < p ^ (e : ℕ) := by
            change N < p ^ (N + 1)
            exact lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self hp.out.one_lt)
          have hpow_real : (N : ℝ) < (p : ℝ) ^ (e : ℕ) := by exact_mod_cast hpow_gt
          exact lt_trans hN hpow_real
        have hpe_ineq : (M : ℝ) < (1 - c * (M : ℝ)) * (p : ℝ) ^ (e : ℕ) := by
          have h := (div_lt_iff₀ hgap).mp hpe_gt
          linarith
        let m : ℕ := ⌈c * (p : ℝ) ^ (e : ℕ)⌉₊
        have hr_lt : ∀ i : σ, (m • d) i < p ^ (e : ℕ) := by
          intro i
          simp only [Finsupp.smul_apply, smul_eq_mul]
          by_cases hdi : d i = 0
          · rw [hdi, mul_zero]
            exact pow_pos hp.out.pos _
          · have hiS : i ∈ S := Finsupp.mem_support_iff.mpr hdi
            have hdi_le : d i ≤ M := Finset.le_sup' d hiS
            have hceil_lt : (m : ℝ) < c * (p : ℝ) ^ (e : ℕ) + 1 :=
              Nat.ceil_lt_add_one (mul_nonneg hc0.le (by positivity))
            have hreal : ((m * d i : ℕ) : ℝ) < ((p ^ (e : ℕ) : ℕ) : ℝ) := by
              push_cast
              have hdi_real : (d i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdi_le
              have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
              nlinarith
            exact_mod_cast hreal
        have hroot_top : ((Ideal.span {monomial d (1 : k)}) ^ m).frobeniusRoot p (e : ℕ) = ⊤ := by
          rw [Ideal.frobeniusRoot_def, eq_top_iff]
          refine le_sInf fun J hJ ↦ ?_
          have hmem : monomial (m • d) (1 : k) ∈ J.bracketPow (p ^ (e : ℕ)) := by
            have hpow : (monomial d (1 : k)) ^ m = monomial (m • d) (1 : k) := by
              rw [monomial_pow, one_pow]
            rw [← hpow]
            exact hJ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m)
          exact top_le_iff.mpr (Ideal.eq_top_of_isUnit_mem J
            (one_mem_of_monomial_mem_bracketPow p (e : ℕ) hr_lt hmem) isUnit_one)
        rw [Ideal.testIdeal_def]
        exact top_le_iff.mp (hroot_top ▸ le_iSup
          (fun j : ℕ+ ↦
            ((Ideal.span {monomial d (1 : k)}) ^ ⌈c * (p : ℝ) ^ (j : ℕ)⌉₊).frobeniusRoot p (j : ℕ))
          e)
    by_contra hlt
    push Not at hlt
    exact (Ideal.fPureThreshold_spec p hflat hfin hann hspan_ne).2.2.1 (htop_of_lt _ hlt)

/-- The $F$-pure threshold of a pure variable power `X i ^ a` (`a ≠ 0`) is `1 / a`. -/
theorem fPureThreshold_X_pow {σ k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [Finite σ]
    (hflat : (frobenius (MvPolynomial σ k) p).Flat)
    (hfin : (frobenius (MvPolynomial σ k) p).Finite) (i : σ) {a : ℕ} (ha : a ≠ 0) :
    (Ideal.span {(X i : MvPolynomial σ k) ^ a}).fPureThreshold p = (1 : ℝ) / (a : ℝ) := by
  have hd : Finsupp.single i a ≠ 0 := Finsupp.single_ne_zero.mpr ha
  rw [X_pow_eq_monomial, fPureThreshold_monomial p hflat hfin hd]
  have hsupp : (Finsupp.single i a).support = {i} := Finsupp.support_single i ha
  simp [hsupp]

/-- The $F$-pure threshold of a two-variable monomial `X i ^ a * X j ^ b` (`i ≠ j`, `a ≠ 0`,
`b ≠ 0`) is `min (1 / a) (1 / b)`. -/
theorem fPureThreshold_X_pow_mul_X_pow {σ k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Finite σ] (hflat : (frobenius (MvPolynomial σ k) p).Flat)
    (hfin : (frobenius (MvPolynomial σ k) p).Finite) {i j : σ} (hij : i ≠ j) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Ideal.span {(X i : MvPolynomial σ k) ^ a * X j ^ b}).fPureThreshold p =
      min ((1 : ℝ) / (a : ℝ)) ((1 : ℝ) / (b : ℝ)) := by
  classical
  let d : σ →₀ ℕ := Finsupp.single i a + Finsupp.single j b
  have hdi : d i = a := by simp [d, Finsupp.single_eq_of_ne hij]
  have hdj : d j = b := by simp [d, Finsupp.single_eq_of_ne hij.symm]
  have hd : d ≠ 0 := fun h0 ↦ ha (by rw [← hdi, h0, Finsupp.zero_apply])
  have hmon : (X i : MvPolynomial σ k) ^ a * X j ^ b = monomial d 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [hmon, fPureThreshold_monomial p hflat hfin hd]
  have hsupp : d.support = {i, j} := by
    ext l
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hl
      by_contra hne
      push Not at hne
      exact hl (by simp [d, Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2])
    · rintro (rfl | rfl)
      · rwa [hdi]
      · rwa [hdj]
  simp [hsupp, hdi, hdj]

end MvPolynomial

end PaperLib

end
