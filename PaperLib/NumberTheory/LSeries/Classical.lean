module

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Classical Arithmetic Generating Functions, Abscissae, and Euler Products

Building on `PaperLib.NumberTheory.ArithmeticFunction.JordanTotient`, this module develops the
arithmetic, combinatorial, and analytic Dirichlet-series theory of the classical multiplicative
arithmetic functions built from divisor powers, Möbius inversion, and prime-factor parity: Jordan's
totient `ArithmeticFunction.jordanTotient` ($J_k = \mathrm{id}_k \ast \mu$), the squarefree
indicator `ArithmeticFunction.sqfree` ($\mu^2$), Dedekind's psi function
`ArithmeticFunction.dedekindPsi` ($\psi = \mathrm{id}_1 \ast \mu^2$), and the positive square
indicator `ArithmeticFunction.isSquareInd` ($\mathbf{1}_{\square}$), alongside
`ArithmeticFunction.pow`, `ArithmeticFunction.sigma`, `ArithmeticFunction.totient`, and
`ArithmeticFunction.liouville`.

## Main declarations

- `ArithmeticFunction.sqfree`, `ArithmeticFunction.dedekindPsi`, `ArithmeticFunction.isSquareInd`
- `ArithmeticFunction.isMultiplicative_sqfree`,
  `ArithmeticFunction.isMultiplicative_dedekindPsi`,
  `ArithmeticFunction.isMultiplicative_isSquareInd`
- `ArithmeticFunction.dedekindPsi_apply_prime_pow`,
  `ArithmeticFunction.sqfree_apply_prime_pow`,
  `ArithmeticFunction.dedekindPsi_eq_mul_prod_primeFactors`,
  `ArithmeticFunction.jordanTotient_eq_card_generating_tuples`
- `ArithmeticFunction.sqfree_mul_liouville`, `ArithmeticFunction.sqfree_mul_isSquareInd`,
  `ArithmeticFunction.dedekindPsi_mul_liouville`
- `ArithmeticFunction.LSeries_pow`, `ArithmeticFunction.LSeries_sigma`,
  `ArithmeticFunction.LSeries_jordanTotient`, `ArithmeticFunction.LSeries_totient`,
  `ArithmeticFunction.LSeries_isSquareInd`, `ArithmeticFunction.LSeries_liouville`,
  `ArithmeticFunction.LSeries_sqfree`, `ArithmeticFunction.LSeries_dedekindPsi`
- `ArithmeticFunction.LSeries_sqfree_two`, `ArithmeticFunction.LSeries_liouville_two`,
  `ArithmeticFunction.LSeries_totient_three`, `ArithmeticFunction.LSeries_dedekindPsi_three`
-/

public section

namespace ArithmeticFunction

open Finset Nat
open scoped Moebius zeta sigma Omega LSeries.notation Topology

/-! ### Definitions of squarefree indicator, Dedekind's psi, and squares -/

section Defs

/-- Divisor-sum formula $J_k(n) = \sum_{d \mid n} d^k\,\mu(n / d)$ for all $k, n \in \mathbb{N}$. -/
theorem jordanTotient_apply (k n : ℕ) :
    (jordanTotient k n : ℤ) = ∑ d ∈ n.divisors, (d : ℤ) ^ k * μ (n / d) := by
  have h := DFunLike.congr_fun (coe_jordanTotient_int_eq_pow_mul_moebius k) n
  rw [natCoe_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (fun d m ↦ (ArithmeticFunction.pow k : ArithmeticFunction ℤ) d * μ m)] at h
  refine h.trans (Finset.sum_congr rfl fun d hd ↦ ?_)
  simp [(Nat.pos_of_mem_divisors hd).ne']

/-- The squarefree indicator $\mathrm{sqfree}(n) = \lvert\mu(n)\rvert^2$ in `ArithmeticFunction
ℕ`. -/
def sqfree : ArithmeticFunction ℕ := ⟨fun n ↦ (μ n).natAbs ^ 2, by simp⟩

/-- `ZeroHom` constructor definition of `ArithmeticFunction.sqfree`. -/
theorem sqfree_def : sqfree = ⟨fun n ↦ (μ n).natAbs ^ 2, by simp⟩ := by rfl

/-- Pointwise evaluation $\mathrm{sqfree}(n) = \lvert\mu(n)\rvert^2$. -/
@[simp, grind =] theorem sqfree_apply (n : ℕ) : sqfree n = (μ n).natAbs ^ 2 := by rfl

/-- Integer-cast evaluation $(\mathrm{sqfree}(n) : \mathbb{Z}) = \mu(n)^2$. -/
theorem intCast_sqfree_apply (n : ℕ) : (sqfree n : ℤ) = μ n ^ 2 := by
  rw [sqfree_apply, Int.natCast_pow, Int.natCast_natAbs, sq_abs]

/-- Complex-cast evaluation $(\mathrm{sqfree}(n) : \mathbb{C}) = \mu(n)^2$. -/
theorem complexCast_sqfree_apply (n : ℕ) : (sqfree n : ℂ) = (μ n : ℂ) ^ 2 := by
  exact_mod_cast intCast_sqfree_apply n

/-- Characterization of `ArithmeticFunction.sqfree` as the `{0, 1}`-indicator of `Squarefree n`. -/
theorem sqfree_eq_ite_squarefree (n : ℕ) : sqfree n = if Squarefree n then 1 else 0 := by
  have h := (intCast_sqfree_apply n).trans moebius_sq
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- Dedekind's psi function $\psi := \mathrm{id}_1 \ast \mathrm{sqfree}$ in `ArithmeticFunction
ℕ`. -/
def dedekindPsi : ArithmeticFunction ℕ := ArithmeticFunction.id * sqfree

/-- Convolution definition of `ArithmeticFunction.dedekindPsi`. -/
theorem dedekindPsi_def : dedekindPsi = ArithmeticFunction.id * sqfree := by rfl

/-- Divisor-sum formula $\psi(n) = \sum_{d \mid n} d\,\mathrm{sqfree}(n / d)$ for all $n$. -/
theorem dedekindPsi_apply (n : ℕ) : dedekindPsi n = ∑ d ∈ n.divisors, d * sqfree (n / d) := by
  rw [dedekindPsi_def, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d m ↦ ArithmeticFunction.id d * sqfree m)]
  rfl

/-- Integer-cast divisor-sum formula $\psi(n) = \sum_{d \mid n} d\,\mu(n / d)^2$. -/
theorem intCast_dedekindPsi_apply (n : ℕ) :
    (dedekindPsi n : ℤ) = ∑ d ∈ n.divisors, (d : ℤ) * μ (n / d) ^ 2 := by
  rw [dedekindPsi_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_mul, intCast_sqfree_apply]

/-- Indicator $\mathbf{1}_{\square}$ of positive squares (`n ≠ 0 ∧ IsSquare n`) in
`ArithmeticFunction ℤ`. -/
def isSquareInd : ArithmeticFunction ℤ := ⟨fun n ↦ if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

/-- `ZeroHom` constructor definition of `ArithmeticFunction.isSquareInd`. -/
theorem isSquareInd_def :
    isSquareInd = ⟨fun n ↦ if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩ := by rfl

/-- Pointwise evaluation of the positive square indicator $\mathbf{1}_{\square}(n)$. -/
@[simp, grind =] theorem isSquareInd_apply (n : ℕ) :
    isSquareInd n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := by rfl

end Defs

/-! ### Multiplicativity, prime-power formulas, generating tuples, and convolution identities -/

section ArithmeticProperties

private lemma isSquareInd_eq_coe_isSquareIndicator :
    isSquareInd = (isSquareIndicator : ArithmeticFunction ℤ) := by
  ext n
  rw [isSquareInd_apply, natCoe_apply, isSquareIndicator_apply]
  by_cases hn : n = 0 <;> by_cases hsq : IsSquare n <;> simp [hn, hsq]

/-- The squarefree indicator `ArithmeticFunction.sqfree` is multiplicative. -/
@[arith_mult] theorem isMultiplicative_sqfree : sqfree.IsMultiplicative :=
  ⟨by simp, fun hmn ↦ by
    rw [sqfree_apply, sqfree_apply, sqfree_apply, isMultiplicative_moebius.map_mul_of_coprime hmn,
      Int.natAbs_mul, mul_pow]⟩

/-- Dedekind's psi function `ArithmeticFunction.dedekindPsi` is multiplicative. -/
@[arith_mult] theorem isMultiplicative_dedekindPsi : dedekindPsi.IsMultiplicative :=
  isMultiplicative_id.mul isMultiplicative_sqfree

/-- The positive square indicator `ArithmeticFunction.isSquareInd` is multiplicative. -/
@[arith_mult] theorem isMultiplicative_isSquareInd : isSquareInd.IsMultiplicative := by
  rw [isSquareInd_eq_coe_isSquareIndicator]
  exact isMultiplicative_isSquareIndicator.natCast

/-- Pointwise evaluation $J_1(n) = \varphi(n)$ for all $n \in \mathbb{N}$. -/
theorem jordanTotient_one_apply (n : ℕ) : jordanTotient 1 n = n.totient := by
  rw [jordanTotient_one_left, totient_apply]

/-- At a prime power $p^e$ ($e \ge 1$), $\mathrm{sqfree}(p^e)$ equals $1$ if $e = 1$ else $0$. -/
theorem sqfree_apply_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    sqfree (p ^ e) = if e = 1 then 1 else 0 := by
  rw [sqfree_apply, moebius_apply_prime_pow hp (by omega)]
  split_ifs <;> simp

/-- At any prime $p$, $\mathrm{sqfree}(p) = 1$. -/
theorem sqfree_apply_prime {p : ℕ} (hp : p.Prime) : sqfree p = 1 := by
  simpa using sqfree_apply_prime_pow hp le_rfl

/-- At a prime power $p^e$ ($e \ge 1$), $\psi(p^e) = p^e + p^{e - 1}$. -/
theorem dedekindPsi_apply_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    dedekindPsi (p ^ e) = p ^ e + p ^ (e - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : e ≠ 0)
  rw [dedekindPsi_apply, Nat.divisors_prime_pow hp]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hdiv1 : p ^ (m + 1) / p ^ (m + 1) = 1 := Nat.div_self (pow_pos hp.pos _)
  have hdiv2 : p ^ (m + 1) / p ^ m = p := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hzero : ∑ x ∈ Finset.range m, p ^ x * sqfree (p ^ (m + 1) / p ^ x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_range] at hx
      rw [Nat.pow_div (by omega) hp.pos, sqfree_apply_prime_pow hp (by omega),
        ite_eq_right (by omega), mul_zero]
  rw [hzero, zero_add, hdiv1, hdiv2, isMultiplicative_sqfree.map_one, sqfree_apply_prime hp]
  simp [Nat.add_comm]

/-- At any prime $p$, $\psi(p) = p + 1$. -/
theorem dedekindPsi_apply_prime {p : ℕ} (hp : p.Prime) : dedekindPsi p = p + 1 := by
  simpa using dedekindPsi_apply_prime_pow hp (e := 1) le_rfl

/-- Over any characteristic-zero semifield $K$, $\psi(n) = n \prod_{p \mid n} (1 + 1 / p)$ ($n \ne
0$). -/
theorem cast_dedekindPsi_eq_mul_prod_primeFactors {K : Type*} [Semifield K] [CharZero K]
    {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : K) = (n : K) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : K)) := by
  have hfac : dedekindPsi n = ∏ p ∈ n.primeFactors, dedekindPsi (p ^ n.factorization p) := by
    rw [isMultiplicative_dedekindPsi.multiplicative_factorization dedekindPsi hn,
      Finsupp.prod, Nat.support_factorization]
  have hnfac : (n : K) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : K) := by
    rw [← Nat.cast_prod]
    exact congrArg Nat.cast (by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (n.prod_factorization_pow_eq_self hn).symm)
  rw [hfac, Nat.cast_prod, hnfac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  rw [dedekindPsi_apply_prime_pow hpp he, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n.factorization p ≠ 0)
  rw [hm, Nat.add_sub_cancel, pow_succ]
  field_simp

/-- Complex prime-factor product formula $\psi(n) = n \prod_{p \mid n} (1 + 1 / p)$ ($n \ne 0$). -/
theorem dedekindPsi_eq_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : ℂ) = (n : ℂ) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℂ)) :=
  cast_dedekindPsi_eq_mul_prod_primeFactors hn

/-- Rational prime-factor product formula $\psi(n) = n \prod_{p \mid n} (1 + 1 / p)$ ($n \ne 0$). -/
theorem ratCast_dedekindPsi_eq_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)) :=
  cast_dedekindPsi_eq_mul_prod_primeFactors hn

/-! #### Generating $k$-tuples in $(\mathbb{Z}/n\mathbb{Z})^k$ via Möbius inversion -/

private lemma natCast_finset_gcd_val_mem_closure {k n : ℕ} [NeZero n] (x : Fin k → ZMod n)
    (s : Finset (Fin k)) :
    ((s.gcd fun i ↦ (x i).val : ℕ) : ZMod n) ∈ AddSubgroup.closure (Set.range x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.gcd_insert]
    have hbez := congrArg (Int.cast : ℤ → ZMod n)
      (Nat.gcd_eq_gcd_ab (x i).val (s.gcd fun j ↦ (x j).val))
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hbez
    rw [ZMod.natCast_zmod_val] at hbez
    change (((x i).val.gcd (s.gcd fun j ↦ (x j).val) : ℕ) : ZMod n) ∈
      AddSubgroup.closure (Set.range x)
    rw [hbez]
    refine AddSubgroup.add_mem _ ?_ ?_
    · rw [mul_comm, ← zsmul_eq_mul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    · rw [mul_comm, ← zsmul_eq_mul]
      exact AddSubgroup.zsmul_mem _ ih _

private lemma closure_range_eq_top_iff_gcd_eq_one {k n : ℕ} [NeZero n] (x : Fin k → ZMod n) :
    AddSubgroup.closure (Set.range x) = ⊤ ↔
      Nat.gcd (Finset.univ.gcd fun i ↦ (x i).val) n = 1 := by
  let g := Nat.gcd (Finset.univ.gcd fun i ↦ (x i).val) n
  constructor
  · intro htop
    have h1 : (1 : ZMod n) ∈ AddSubgroup.closure (Set.range x) := htop ▸ AddSubgroup.mem_top 1
    let f : ZMod n →+ ZMod g := (ZMod.castHom (Nat.gcd_dvd_right _ n) (ZMod g)).toAddMonoidHom
    have hle : AddSubgroup.closure (Set.range x) ≤ f.ker := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, ← ZMod.natCast_zmod_val (x i)]
      change ZMod.castHom (Nat.gcd_dvd_right _ n) (ZMod g) ((x i).val : ZMod n) = 0
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact (Nat.gcd_dvd_left _ n).trans (Finset.gcd_dvd (Finset.mem_univ i))
    have h10 : (1 : ZMod g) = 0 := by
      rw [← map_one (ZMod.castHom (Nat.gcd_dvd_right _ n) (ZMod g))]
      exact AddMonoidHom.mem_ker.mp (hle h1)
    exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 g).mp (by simpa using h10))
  · intro hgcd
    rw [eq_top_iff]
    intro y _
    have hG := natCast_finset_gcd_val_mem_closure x Finset.univ
    have hbez := Nat.gcd_eq_gcd_ab (Finset.univ.gcd fun i ↦ (x i).val) n
    have hgcd' : (Finset.univ.gcd fun i ↦ (x i).val).gcd n = 1 := hgcd
    rw [hgcd', Nat.cast_one] at hbez
    have h1cast : (1 : ZMod n) = ((Finset.univ.gcd fun i ↦ (x i).val : ℕ) : ZMod n) *
        (((Finset.univ.gcd fun i ↦ (x i).val).gcdA n : ℤ) : ZMod n) := by
      simpa [CharP.cast_eq_zero] using congrArg (Int.cast : ℤ → ZMod n) hbez
    have h1mem : (1 : ZMod n) ∈ AddSubgroup.closure (Set.range x) := by
      rw [h1cast, mul_comm, ← zsmul_eq_mul]
      exact AddSubgroup.zsmul_mem _ hG _
    rw [← ZMod.natCast_zmod_val y, ← nsmul_one]
    exact AddSubgroup.nsmul_mem _ h1mem y.val

/-- For $n \ge 1$ (`[NeZero n]`), $J_k(n)$ counts generating $k$-tuples in
$(\mathbb{Z}/n\mathbb{Z})^k$. -/
theorem jordanTotient_eq_card_generating_tuples (k n : ℕ) [NeZero n]
    [DecidablePred fun x : Fin k → ZMod n ↦ AddSubgroup.closure (Set.range x) = ⊤] :
    jordanTotient k n =
      (Finset.univ.filter fun x : Fin k → ZMod n ↦
        AddSubgroup.closure (Set.range x) = ⊤).card := by
  rw [jordanTotient_apply_neZero, jordanTotientFinset_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, jordanTupleGcd_eq_finset_gcd]
  exact (closure_range_eq_top_iff_gcd_eq_one x).symm

/-- `Nat.card` form of `jordanTotient_eq_card_generating_tuples` without `DecidablePred`. -/
theorem jordanTotient_eq_natCard_generating_tuples (k n : ℕ) [NeZero n] :
    jordanTotient k n =
      Nat.card {x : Fin k → ZMod n // AddSubgroup.closure (Set.range x) = ⊤} := by
  classical
  rw [jordanTotient_eq_card_generating_tuples k n, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun x : Fin k → ZMod n ↦
      AddSubgroup.closure (Set.range x) = ⊤) (by simp)]

/-! #### Dirichlet convolution identities in `ArithmeticFunction ℤ` -/

/-- Dirichlet-inverse identity $\mathrm{sqfree} \ast \lambda = 1$ in `ArithmeticFunction ℤ`. -/
theorem sqfree_mul_liouville : (sqfree : ArithmeticFunction ℤ) * liouville = 1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_sqfree.natCast.mul isMultiplicative_liouville) _ isMultiplicative_one]
  intro p i hp
  have hliouv : ∀ k : ℕ, liouville (p ^ k) = (-1 : ℤ) ^ k := fun k ↦ by
    rw [liouville_apply (pow_ne_zero k hp.ne_zero), cardFactors_apply_prime_pow hp]
  rcases i with _ | _ | r
  · simp [liouville_apply_one]
  · rw [pow_one, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ (sqfree : ArithmeticFunction ℤ) a * liouville b),
      hp.divisors, Finset.sum_pair hp.ne_one.symm]
    have hlp : liouville p = -1 := by simpa using hliouv 1
    rw [Nat.div_one, Nat.div_self hp.pos, natCoe_apply, natCoe_apply,
      isMultiplicative_sqfree.map_one, sqfree_apply_prime hp, hlp, liouville_apply_one,
      one_apply_ne hp.ne_one]
    norm_num
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ (sqfree : ArithmeticFunction ℤ) a * liouville b),
      Nat.divisors_prime_pow hp]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ' _ (r + 2), Finset.sum_range_succ' _ (r + 1)]
    have hzero : ∑ k ∈ Finset.range (r + 1), (sqfree : ArithmeticFunction ℤ) (p ^ (k + 1 + 1)) *
        liouville (p ^ (r + 1 + 1) / p ^ (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [natCoe_apply, sqfree_apply_prime_pow hp (by omega), ite_eq_right (by omega),
          Nat.cast_zero, zero_mul]
    have hdiv0 : p ^ (r + 1 + 1) / p ^ 0 = p ^ (r + 2) := by simp
    have hdiv1 : p ^ (r + 1 + 1) / p ^ (0 + 1) = p ^ (r + 1) := Nat.pow_div (by omega) hp.pos
    have hne1 : p ^ (r + 1 + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    rw [hzero, zero_add, hdiv0, hdiv1, pow_zero, zero_add, pow_one, natCoe_apply, natCoe_apply,
      isMultiplicative_sqfree.map_one, sqfree_apply_prime hp, hliouv (r + 2), hliouv (r + 1),
      one_apply_ne hne1]
    push_cast
    rw [pow_succ (-1 : ℤ) (r + 1)]
    ring

/-- Square-core identity $\mathrm{sqfree} \ast \mathbf{1}_{\square} = \zeta$ in
`ArithmeticFunction ℤ`. -/
theorem sqfree_mul_isSquareInd :
    (sqfree : ArithmeticFunction ℤ) * isSquareInd = (ζ : ArithmeticFunction ℤ) := by
  rw [isSquareInd_eq_coe_isSquareIndicator, ← liouville_mul_zeta, ← mul_assoc,
    sqfree_mul_liouville, one_mul]

/-- Convolution identity $\psi \ast \lambda = \mathrm{id}_1$ in `ArithmeticFunction ℤ`. -/
theorem dedekindPsi_mul_liouville : (dedekindPsi : ArithmeticFunction ℤ) * liouville =
      (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
  rw [dedekindPsi_def, natCoe_mul, mul_assoc, sqfree_mul_liouville, mul_one]

end ArithmeticProperties

/-! ### Dirichlet series, abscissae of absolute convergence, and Euler products -/

section LSeriesIdentities

private lemma one_sub_prime_cpow_neg_ne_zero {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  rw [sub_ne_zero, ne_comm]
  intro h
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  rw [h, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_sub_prime_cpow_neg_two_mul (s : ℂ) (p : Nat.Primes) :
    1 - (p : ℂ) ^ (-(2 * s)) = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) := by
  rw [show -(2 * s) = (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
  ring

/-! #### (i) Power sequence `pow k` and divisor-power sum `σ k` -/

private lemma term_pow_eq_term_one_sub (k : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term ↗(pow k) s n = LSeries.term 1 (s - k) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [sub_eq_add_neg, ← TauCeti.LSeries.term_mul_natCast_cpow_neg 1 (-(k : ℂ)) s n]
    simp [hn, Complex.cpow_natCast]

/-- `L(pow k, s)` converges absolutely if and only if $\mathrm{Re}(s) > k + 1$. -/
theorem LSeriesSummable_pow_iff {k : ℕ} {s : ℂ} :
    LSeriesSummable ↗(pow k) s ↔ (k : ℝ) + 1 < s.re := by
  rw [LSeriesSummable, funext (term_pow_eq_term_one_sub k s), ← LSeriesSummable,
    LSeriesSummable_one_iff, Complex.sub_re, Complex.natCast_re]
  constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of `ArithmeticFunction.pow k` is $k + 1$. -/
theorem abscissaOfAbsConv_pow (k : ℕ) : LSeries.abscissaOfAbsConv ↗(pow k) = k + 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_pow_iff, Complex.ofReal_re, Set.Ioi_def,
    EReal.image_coe_Ioi, EReal.coe_add, EReal.coe_natCast, EReal.coe_one]
    using csInf_Ioo (EReal.coe_lt_top ((k : ℝ) + 1))

/-- For $\mathrm{Re}(s) > k + 1$, $L(\mathrm{id}_k, s) = \zeta(s - k)$. -/
theorem LSeries_pow {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries ↗(pow k) s = riemannZeta (s - k) := by
  have hs' : 1 < (s - k).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [LSeries, tsum_congr (term_pow_eq_term_one_sub k s), ← LSeries, LSeries_one_eq_riemannZeta hs']

/-- `L(σ k, s)` converges absolutely if and only if $\mathrm{Re}(s) > k + 1$. -/
theorem LSeriesSummable_sigma_iff {k : ℕ} {s : ℂ} :
    LSeriesSummable ↗(σ k) s ↔ (k : ℝ) + 1 < s.re := by
  refine ⟨fun h ↦ LSeriesSummable_pow_iff.mp (Summable.of_norm <|
      h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le s ?_),
    fun hs ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hle : pow k n ≤ σ k n := by
        rw [pow_apply, ite_eq_right (by simp [hn]), sigma_apply]
        exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ k) (fun _ _ ↦ Nat.zero_le _)
          (Nat.mem_divisors_self n hn)
      simpa only [Complex.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr hle
  · have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul := ArithmeticFunction.LSeriesSummable_mul
      (f := (ζ : ArithmeticFunction ℂ)) (g := (pow k : ArithmeticFunction ℂ))
      (LSeriesSummable_zeta_iff.mpr h1) (LSeriesSummable_pow_iff.mpr hs)
    rwa [← natCoe_mul, zeta_mul_pow_eq_sigma] at hmul

/-- The abscissa of absolute convergence of `σ k` is $k + 1$. -/
theorem abscissaOfAbsConv_sigma (k : ℕ) : LSeries.abscissaOfAbsConv ↗(σ k) = k + 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_sigma_iff, Complex.ofReal_re, Set.Ioi_def,
    EReal.image_coe_Ioi, EReal.coe_add, EReal.coe_natCast, EReal.coe_one]
    using csInf_Ioo (EReal.coe_lt_top ((k : ℝ) + 1))

/-- For $\mathrm{Re}(s) > k + 1$, $L(\sigma_k, s) = \zeta(s)\,\zeta(s - k)$. -/
theorem LSeries_sigma {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries ↗(σ k) s = riemannZeta s * riemannZeta (s - k) := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (ζ : ArithmeticFunction ℂ)) (g := (pow k : ArithmeticFunction ℂ))
    (LSeriesSummable_zeta_iff.mpr h1) (LSeriesSummable_pow_iff.mpr hs)
  rw [← natCoe_mul, zeta_mul_pow_eq_sigma] at hmul
  exact hmul.trans (congr_arg₂ (· * ·) (LSeries_zeta_eq_riemannZeta h1) (LSeries_pow hs))

/-- Euler product (`HasProd`) for `σ k` on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_sigma_eulerProduct_hasProd {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ ((k : ℂ) - s)))⁻¹)
      (LSeries ↗(σ k) s) := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : 1 < (s - k).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [LSeries_sigma hs]
  exact ((riemannZeta_eulerProduct_hasProd h1).mul (riemannZeta_eulerProduct_hasProd h2)).congr_fun
    fun _ ↦ by rw [neg_sub, mul_inv]

/-- Euler product (`∏'`) for `σ k` on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_sigma_eulerProduct_tprod {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    ∏' p : Nat.Primes, ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ ((k : ℂ) - s)))⁻¹ =
      LSeries ↗(σ k) s := (LSeries_sigma_eulerProduct_hasProd hs).tprod_eq

/-! #### (ii) Jordan's totient `jordanTotient k` and Euler's totient `totient` -/

/-- For every $k \in \mathbb{N}$ and $\mathrm{Re}(s) > k + 1$, $L(J_k, s)$ converges absolutely. -/
theorem LSeriesSummable_jordanTotient {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesSummable ↗(jordanTotient k) s := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmul := ArithmeticFunction.LSeriesSummable_mul
    (f := ((pow k : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (g := (μ : ArithmeticFunction ℂ))
    (by simpa using LSeriesSummable_pow_iff.mpr hs) (LSeriesSummable_moebius_iff.mpr h1)
  rw [← intCoe_mul, ← coe_jordanTotient_int_eq_pow_mul_moebius] at hmul
  exact (LSeriesSummable_congr s fun {_} _ ↦ by simp).mp hmul

/-- For $k \ge 1$, $L(J_k, s)$ converges absolutely if and only if $\mathrm{Re}(s) > k + 1$. -/
theorem LSeriesSummable_jordanTotient_iff {k : ℕ} (hk : 1 ≤ k) {s : ℂ} :
    LSeriesSummable ↗(jordanTotient k) s ↔ (k : ℝ) + 1 < s.re := by
  refine ⟨fun hJ ↦ ?_, LSeriesSummable_jordanTotient⟩
  by_contra! hle
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let x : ℝ := max s.re (3 / 2)
  have hx_le : x ≤ (k : ℝ) + 1 := max_le hle (by linarith)
  have hJx : LSeriesSummable ↗(jordanTotient k) x := hJ.of_re_le_re (by simp [x])
  have hzx : LSeriesSummable ↗ζ x := LSeriesSummable_zeta_iff.mpr (by
    rw [Complex.ofReal_re]; exact lt_of_lt_of_le (by norm_num) (le_max_right s.re (3 / 2)))
  have hpow : LSeriesSummable ↗(pow k) x := by
    have hmul := ArithmeticFunction.LSeriesSummable_mul
      (f := (jordanTotient k : ArithmeticFunction ℂ)) (g := (ζ : ArithmeticFunction ℂ)) hJx hzx
    rwa [← natCoe_mul, jordanTotient_mul_zeta] at hmul
  have hgt : (k : ℝ) + 1 < x := by simpa using LSeriesSummable_pow_iff.mp hpow
  linarith

/-- For $k \ge 1$, the abscissa of absolute convergence of Jordan's totient $J_k$ is $k + 1$. -/
theorem abscissaOfAbsConv_jordanTotient {k : ℕ} (hk : 1 ≤ k) :
    LSeries.abscissaOfAbsConv ↗(jordanTotient k) = k + 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_jordanTotient_iff hk, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi, EReal.coe_add, EReal.coe_natCast, EReal.coe_one]
    using csInf_Ioo (EReal.coe_lt_top ((k : ℝ) + 1))

/-- For $\mathrm{Re}(s) > k + 1$, $L(J_k, s) = \zeta(s - k) / \zeta(s)$. -/
theorem LSeries_jordanTotient {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeries ↗(jordanTotient k) s = riemannZeta (s - k) / riemannZeta s := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h1), ← LSeries_zeta_eq_riemannZeta h1]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (jordanTotient k : ArithmeticFunction ℂ)) (g := (ζ : ArithmeticFunction ℂ))
    (LSeriesSummable_jordanTotient hs) (LSeriesSummable_zeta_iff.mpr h1)
  rw [← natCoe_mul, jordanTotient_mul_zeta] at hmul
  exact hmul.symm.trans (LSeries_pow hs)

/-- Euler product (`HasProd`) for Jordan's totient $J_k$ on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_jordanTotient_eulerProduct_hasProd {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ ((k : ℂ) - s)))
      (LSeries ↗(jordanTotient k) s) := by
  have h1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : 1 < (s - k).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [LSeries_jordanTotient hs]
  exact ((riemannZeta_eulerProduct_hasProd h2).div₀ (riemannZeta_eulerProduct_hasProd h1)
    (riemannZeta_ne_zero_of_one_lt_re h1)).congr_fun fun _ ↦ by rw [neg_sub, inv_div_inv]

/-- Euler product (`∏'`) for Jordan's totient $J_k$ on $\mathrm{Re}(s) > k + 1$. -/
theorem LSeries_jordanTotient_eulerProduct_tprod {k : ℕ} {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ ((k : ℂ) - s)) =
      LSeries ↗(jordanTotient k) s := (LSeries_jordanTotient_eulerProduct_hasProd hs).tprod_eq

private lemma coe_totient_eq_coe_jordanTotient_one : (↗totient : ℕ → ℂ) = ↗(jordanTotient 1) := by
  rw [jordanTotient_one_left]

/-- `L(totient, s)` converges absolutely if and only if $\mathrm{Re}(s) > 2$. -/
theorem LSeriesSummable_totient_iff {s : ℂ} : LSeriesSummable ↗totient s ↔ 2 < s.re := by
  rw [coe_totient_eq_coe_jordanTotient_one, LSeriesSummable_jordanTotient_iff le_rfl]; norm_num

/-- The abscissa of absolute convergence of Euler's totient `ArithmeticFunction.totient` is $2$. -/
theorem abscissaOfAbsConv_totient : LSeries.abscissaOfAbsConv ↗totient = 2 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_totient_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi] using
    (csInf_Ioo (EReal.coe_lt_top (2 : ℝ))).trans (by norm_cast)

/-- For $\mathrm{Re}(s) > 2$, $L(\varphi, s) = \zeta(s - 1) / \zeta(s)$. -/
theorem LSeries_totient {s : ℂ} (hs : 2 < s.re) :
    LSeries ↗totient s = riemannZeta (s - 1) / riemannZeta s := by
  rw [coe_totient_eq_coe_jordanTotient_one]
  simpa using LSeries_jordanTotient (k := 1) (by norm_num; linarith)

/-- Euler product (`HasProd`) for Euler's totient $\varphi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_totient_eulerProduct_hasProd {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)))
      (LSeries ↗totient s) := by
  rw [coe_totient_eq_coe_jordanTotient_one]
  simpa using LSeries_jordanTotient_eulerProduct_hasProd (k := 1) (by norm_num; linarith)

/-- Euler product (`∏'`) for Euler's totient $\varphi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_totient_eulerProduct_tprod {s : ℂ} (hs : 2 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)) = LSeries ↗totient s :=
  (LSeries_totient_eulerProduct_hasProd hs).tprod_eq

/-! #### (iii) Squares, Liouville `liouville`, `sqfree` ($\mu^2$), and `dedekindPsi` -/

private lemma term_isSquareInd_sq (s : ℂ) (m : ℕ) :
    LSeries.term ↗isSquareInd s (m ^ 2) = LSeries.term 1 (2 * s) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm, isSquareInd_apply,
      ite_eq_left ⟨hm2, ⟨m, sq m⟩⟩, Int.cast_one, Pi.one_apply, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Nat.cast_ofNat]

private lemma term_isSquareInd_eq_zero_of_notMem_range {s : ℂ} {n : ℕ}
    (hn : n ∉ Set.range (fun m : ℕ ↦ m ^ 2)) : LSeries.term ↗isSquareInd s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.trans (sq m).symm ▸ rfl⟩
    simp [hn0, hnsq]

/-- `L(isSquareInd, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1 / 2$. -/
theorem LSeriesSummable_isSquareInd_iff {s : ℂ} :
    LSeriesSummable ↗isSquareInd s ↔ 1 / 2 < s.re := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [LSeriesSummable,
    ← hinj.summable_iff (fun _ hn ↦ term_isSquareInd_eq_zero_of_notMem_range hn), Function.comp_def]
  simp_rw [term_isSquareInd_sq]
  rw [← LSeriesSummable, LSeriesSummable_one_iff]
  have hre : (2 * s).re = 2 * s.re := by simp
  rw [hre]; constructor <;> intro h <;> linarith

/-- The abscissa of absolute convergence of `ArithmeticFunction.isSquareInd` is $1 / 2$. -/
theorem abscissaOfAbsConv_isSquareInd : LSeries.abscissaOfAbsConv ↗isSquareInd = 1 / 2 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_isSquareInd_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi] using
    (csInf_Ioo (EReal.coe_lt_top (1 / 2 : ℝ))).trans (by rw [EReal.coe_div]; norm_cast)

/-- For $\mathrm{Re}(s) > 1 / 2$, $L(\mathbf{1}_{\square}, s) = \zeta(2 s)$. -/
theorem LSeries_isSquareInd {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeries ↗isSquareInd s = riemannZeta (2 * s) := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  have hsupp : Function.support (LSeries.term ↗isSquareInd s) ⊆ Set.range (fun m : ℕ ↦ m ^ 2) :=
    fun _ hn ↦ by_contra fun hnr ↦ hn (term_isSquareInd_eq_zero_of_notMem_range hnr)
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [LSeries, ← hinj.tsum_eq hsupp]
  simp_rw [term_isSquareInd_sq]
  exact LSeries_one_eq_riemannZeta hs2

/-- `L(liouville, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_liouville_iff {s : ℂ} : LSeriesSummable ↗liouville s ↔ 1 < s.re := by
  have hnorm : ∀ n, ‖LSeries.term ↗liouville s n‖ = ‖LSeries.term 1 s n‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, liouville_apply hn]
  rw [LSeriesSummable, ← summable_norm_iff, funext hnorm, summable_norm_iff,
    ← LSeriesSummable, LSeriesSummable_one_iff]

/-- The abscissa of absolute convergence of `ArithmeticFunction.liouville` is $1$. -/
theorem abscissaOfAbsConv_liouville : LSeries.abscissaOfAbsConv ↗liouville = 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_liouville_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi, EReal.coe_one] using csInf_Ioo (EReal.coe_lt_top (1 : ℝ))

/-- For $\mathrm{Re}(s) > 1$, $L(\lambda, s) = \zeta(2 s) / \zeta(s)$. -/
theorem LSeries_liouville {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗liouville s = riemannZeta (2 * s) / riemannZeta s := by
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs), ← LSeries_zeta_eq_riemannZeta hs]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (liouville : ArithmeticFunction ℂ))
    (g := ((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (LSeriesSummable_liouville_iff.mpr hs)
    (show LSeriesSummable ↗(ζ : ArithmeticFunction ℤ) s from LSeriesSummable_zeta_iff.mpr hs)
  rw [← intCoe_mul, liouville_mul_zeta, ← isSquareInd_eq_coe_isSquareIndicator] at hmul
  exact hmul.symm.trans (LSeries_isSquareInd (by linarith))

/-- Euler product (`HasProd`) for Liouville's function $\lambda$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_liouville_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s))⁻¹) (LSeries ↗liouville s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [LSeries_liouville hs]
  refine ((riemannZeta_eulerProduct_hasProd hs2).div₀ (riemannZeta_eulerProduct_hasProd hs)
    (riemannZeta_ne_zero_of_one_lt_re hs)).congr_fun fun p ↦ ?_
  rw [inv_div_inv, one_sub_prime_cpow_neg_two_mul, div_mul_eq_div_div,
    div_self (one_sub_prime_cpow_neg_ne_zero hs p), one_div]

/-- Euler product (`∏'`) for Liouville's function $\lambda$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_liouville_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s))⁻¹ = LSeries ↗liouville s :=
  (LSeries_liouville_eulerProduct_hasProd hs).tprod_eq

/-- `L(sqfree, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_sqfree_iff {s : ℂ} : LSeriesSummable ↗sqfree s ↔ 1 < s.re := by
  refine ⟨fun hsq ↦ ?_, fun hs ↦ LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs⟩
  · by_contra! hle
    have hsq1 : LSeriesSummable ↗(sqfree : ArithmeticFunction ℤ) 1 :=
      hsq.of_re_le_re (by simpa using hle)
    have hzeta1 : LSeriesSummable ↗(ζ : ArithmeticFunction ℤ) 1 := by
      have hmul := ArithmeticFunction.LSeriesSummable_mul
        (f := ((sqfree : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
        (g := (isSquareInd : ArithmeticFunction ℂ))
        hsq1 (LSeriesSummable_isSquareInd_iff.mpr (by norm_num))
      rwa [← intCoe_mul, sqfree_mul_isSquareInd] at hmul
    have hlt : (1 : ℝ) < (1 : ℂ).re := LSeriesSummable_zeta_iff.mp hzeta1
    norm_num at hlt
  · rw [sqfree_eq_ite_squarefree]; split_ifs <;> simp

/-- The abscissa of absolute convergence of `ArithmeticFunction.sqfree` is $1$. -/
theorem abscissaOfAbsConv_sqfree : LSeries.abscissaOfAbsConv ↗sqfree = 1 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_sqfree_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi, EReal.coe_one] using csInf_Ioo (EReal.coe_lt_top (1 : ℝ))

/-- For $\mathrm{Re}(s) > 1$, $L(\mathrm{sqfree}, s) = \zeta(s) / \zeta(2 s)$. -/
theorem LSeries_sqfree {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗sqfree s = riemannZeta s / riemannZeta (2 * s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs2), ← LSeries_isSquareInd (by linarith)]
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := ((sqfree : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (g := (isSquareInd : ArithmeticFunction ℂ))
    (show LSeriesSummable ↗(sqfree : ArithmeticFunction ℤ) s from LSeriesSummable_sqfree_iff.mpr hs)
    (LSeriesSummable_isSquareInd_iff.mpr (by linarith))
  rw [← intCoe_mul, sqfree_mul_isSquareInd] at hmul
  exact hmul.symm.trans (LSeries_zeta_eq_riemannZeta hs)

/-- Euler product (`HasProd`) for `ArithmeticFunction.sqfree` on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_sqfree_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s)) (LSeries ↗sqfree s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [LSeries_sqfree hs]
  refine ((riemannZeta_eulerProduct_hasProd hs).div₀ (riemannZeta_eulerProduct_hasProd hs2)
    (riemannZeta_ne_zero_of_one_lt_re hs2)).congr_fun fun p ↦ ?_
  rw [inv_div_inv, one_sub_prime_cpow_neg_two_mul,
    mul_div_cancel_left₀ _ (one_sub_prime_cpow_neg_ne_zero hs p)]

/-- Euler product (`∏'`) for `ArithmeticFunction.sqfree` on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_sqfree_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) = LSeries ↗sqfree s :=
  (LSeries_sqfree_eulerProduct_hasProd hs).tprod_eq

private lemma coe_sqfree_eq_moebius_sq : (↗sqfree : ℕ → ℂ) = fun n ↦ (μ n : ℂ) ^ 2 :=
  funext complexCast_sqfree_apply

/-- `L(μ^2, s)` converges absolutely if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_moebius_sq_iff {s : ℂ} :
    LSeriesSummable (fun n ↦ (μ n : ℂ) ^ 2) s ↔ 1 < s.re := by
  rw [← coe_sqfree_eq_moebius_sq, LSeriesSummable_sqfree_iff]

/-- The abscissa of absolute convergence of $n \mapsto \mu(n)^2$ is $1$. -/
theorem abscissaOfAbsConv_moebius_sq : LSeries.abscissaOfAbsConv (fun n ↦ (μ n : ℂ) ^ 2) = 1 := by
  rw [← coe_sqfree_eq_moebius_sq, abscissaOfAbsConv_sqfree]

/-- For $\mathrm{Re}(s) > 1$, $L(\mu^2, s) = \zeta(s) / \zeta(2 s)$. -/
theorem LSeries_moebius_sq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (μ n : ℂ) ^ 2) s = riemannZeta s / riemannZeta (2 * s) := by
  rw [← coe_sqfree_eq_moebius_sq, LSeries_sqfree hs]

/-- Euler product (`HasProd`) for $n \mapsto \mu(n)^2$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_moebius_sq_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s)) (LSeries (fun n ↦ (μ n : ℂ) ^ 2) s) := by
  rw [← coe_sqfree_eq_moebius_sq]; exact LSeries_sqfree_eulerProduct_hasProd hs

/-- Euler product (`∏'`) for $n \mapsto \mu(n)^2$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeries_moebius_sq_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) = LSeries (fun n ↦ (μ n : ℂ) ^ 2) s :=
  (LSeries_moebius_sq_eulerProduct_hasProd hs).tprod_eq

/-- `L(dedekindPsi, s)` converges absolutely if and only if $\mathrm{Re}(s) > 2$. -/
theorem LSeriesSummable_dedekindPsi_iff {s : ℂ} : LSeriesSummable ↗dedekindPsi s ↔ 2 < s.re := by
  refine ⟨fun hpsi ↦ ?_, fun hs ↦ ?_⟩
  · have hpow1 : LSeriesSummable ↗(pow 1) s := Summable.of_norm <|
      hpsi.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ LSeries.norm_term_le s <| by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hle : pow 1 n ≤ dedekindPsi n := by
            rw [pow_apply, ite_eq_right (by simp [hn]), pow_one, dedekindPsi_apply]
            have hterm : n = n * sqfree (n / n) := by
              rw [Nat.div_self (Nat.pos_of_ne_zero hn), isMultiplicative_sqfree.map_one, mul_one]
            exact hterm.trans_le (Finset.single_le_sum (f := fun d : ℕ ↦ d * sqfree (n / d))
              (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn))
          simpa only [Complex.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr hle
    have hgt := LSeriesSummable_pow_iff.mp hpow1
    norm_num at hgt; exact hgt
  · have hmul := ArithmeticFunction.LSeriesSummable_mul
      (f := (pow 1 : ArithmeticFunction ℂ)) (g := (sqfree : ArithmeticFunction ℂ))
      (LSeriesSummable_pow_iff.mpr (by norm_num; linarith))
      (LSeriesSummable_sqfree_iff.mpr (by linarith))
    rwa [← natCoe_mul, pow_one_eq_id, ← dedekindPsi_def] at hmul

/-- The abscissa of absolute convergence of Dedekind's psi function `dedekindPsi` is $2$. -/
theorem abscissaOfAbsConv_dedekindPsi : LSeries.abscissaOfAbsConv ↗dedekindPsi = 2 := by
  simpa only [LSeries.abscissaOfAbsConv, LSeriesSummable_dedekindPsi_iff, Complex.ofReal_re,
    Set.Ioi_def, EReal.image_coe_Ioi] using
    (csInf_Ioo (EReal.coe_lt_top (2 : ℝ))).trans (by norm_cast)

/-- For $\mathrm{Re}(s) > 2$, $L(\psi, s) = \zeta(s)\,\zeta(s - 1) / \zeta(2 s)$. -/
theorem LSeries_dedekindPsi {s : ℂ} (hs : 2 < s.re) :
    LSeries ↗dedekindPsi s = riemannZeta s * riemannZeta (s - 1) / riemannZeta (2 * s) := by
  have hp1 : ((1 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have h1 : 1 < s.re := by linarith
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (pow 1 : ArithmeticFunction ℂ)) (g := (sqfree : ArithmeticFunction ℂ))
    (LSeriesSummable_pow_iff.mpr hp1) (LSeriesSummable_sqfree_iff.mpr h1)
  have hpsi : ((pow 1 : ArithmeticFunction ℂ) * (sqfree : ArithmeticFunction ℂ)) =
      (dedekindPsi : ArithmeticFunction ℂ) := by
    rw [← natCoe_mul, pow_one_eq_id, ← dedekindPsi_def]
  rw [hpsi] at hmul
  exact hmul.trans ((congr_arg₂ (· * ·) (LSeries_pow hp1) (LSeries_sqfree h1)).trans
    (by rw [Nat.cast_one]; ring))

/-- Euler product (`HasProd`) for Dedekind's psi function $\psi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_dedekindPsi_eulerProduct_hasProd {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)))
      (LSeries ↗dedekindPsi s) := by
  have h1 : 1 < s.re := by linarith
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [LSeries_dedekindPsi hs, show riemannZeta s * riemannZeta (s - 1) / riemannZeta (2 * s) =
      (riemannZeta s / riemannZeta (2 * s)) * riemannZeta (s - 1) by ring, ← LSeries_sqfree h1]
  exact ((LSeries_sqfree_eulerProduct_hasProd h1).mul
    (riemannZeta_eulerProduct_hasProd hs1)).congr_fun fun _ ↦ by rw [neg_sub, div_eq_mul_inv]

/-- Euler product (`∏'`) for Dedekind's psi function $\psi$ on $\mathrm{Re}(s) > 2$. -/
theorem LSeries_dedekindPsi_eulerProduct_tprod {s : ℂ} (hs : 2 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)) = LSeries ↗dedekindPsi s :=
  (LSeries_dedekindPsi_eulerProduct_hasProd hs).tprod_eq

end LSeriesIdentities

/-! ### Special values and explicit non-vacuity / boundary separation witnesses -/

section SpecialValuesAndWitnesses
/-- Convergent special value $L(\mathrm{sqfree}, 2) = 15 / \pi^2$. -/
theorem LSeries_sqfree_two : LSeries ↗sqfree 2 = 15 / (Real.pi : ℂ) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_sqfree (by norm_num), show (2 : ℂ) * 2 = 4 by norm_num,
    riemannZeta_two, riemannZeta_four]
  field_simp; ring

/-- Convergent special value $L(\mu^2, 2) = 15 / \pi^2$. -/
theorem LSeries_moebius_sq_two : LSeries (fun n ↦ (μ n : ℂ) ^ 2) 2 = 15 / (Real.pi : ℂ) ^ 2 := by
  rw [← coe_sqfree_eq_moebius_sq, LSeries_sqfree_two]

/-- Convergent special value $L(\lambda, 2) = \pi^2 / 15$. -/
theorem LSeries_liouville_two : LSeries ↗liouville 2 = (Real.pi : ℂ) ^ 2 / 15 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [LSeries_liouville (by norm_num), show (2 : ℂ) * 2 = 4 by norm_num,
    riemannZeta_four, riemannZeta_two]
  field_simp; ring

/-- Convergent special value $L(\varphi, 3) = \zeta(2) / \zeta(3)$. -/
theorem LSeries_totient_three : LSeries ↗totient 3 = riemannZeta 2 / riemannZeta 3 := by
  rw [LSeries_totient (by norm_num), show (3 : ℂ) - 1 = 2 by norm_num]

/-- Convergent special value $L(\psi, 3) = \zeta(3)\,\zeta(2) / \zeta(6)$. -/
theorem LSeries_dedekindPsi_three :
    LSeries ↗dedekindPsi 3 = riemannZeta 3 * riemannZeta 2 / riemannZeta 6 := by
  rw [LSeries_dedekindPsi (by norm_num), show (3 : ℂ) - 1 = 2 by norm_num,
    show (2 : ℂ) * 3 = 6 by norm_num]

/-- Composite positive witness: $6 = 2 \cdot 3$ is squarefree, so $\mathrm{sqfree}(6) = 1$. -/
theorem sqfree_six : sqfree 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, isMultiplicative_sqfree.map_mul_of_coprime (by decide),
    sqfree_apply_prime Nat.prime_two, sqfree_apply_prime Nat.prime_three, mul_one]

/-- Composite negative witness: $4 = 2^2$ is not squarefree, so $\mathrm{sqfree}(4) = 0$. -/
theorem sqfree_four : sqfree 4 = 0 := by
  simpa using sqfree_apply_prime_pow Nat.prime_two (e := 2) (by decide)

/-- Positive witness for `ArithmeticFunction.isSquareInd`: $\mathbf{1}_{\square}(4) = 1$. -/
theorem isSquareInd_four : isSquareInd 4 = 1 := by
  rw [isSquareInd_apply, ite_eq_left ⟨by decide, ⟨2, by decide⟩⟩]

/-- Negative witness for `ArithmeticFunction.isSquareInd`: $\mathbf{1}_{\square}(6) = 0$. -/
theorem isSquareInd_six : isSquareInd 6 = 0 := by
  rw [isSquareInd_apply, ite_eq_right]
  rintro ⟨-, m, hm⟩
  have hle : m < 4 := by nlinarith
  interval_cases m <;> omega

/-- Boundary non-summability witness: $L(\mathrm{sqfree}, 1)$ does not converge absolutely. -/
theorem not_LSeriesSummable_sqfree_one : ¬ LSeriesSummable ↗sqfree 1 := by
  rw [LSeriesSummable_sqfree_iff]; norm_num

/-- Boundary non-summability witness: $L(\psi, 2)$ does not converge absolutely. -/
theorem not_LSeriesSummable_dedekindPsi_two : ¬ LSeriesSummable ↗dedekindPsi 2 := by
  rw [LSeriesSummable_dedekindPsi_iff]; norm_num

end SpecialValuesAndWitnesses

end ArithmeticFunction
