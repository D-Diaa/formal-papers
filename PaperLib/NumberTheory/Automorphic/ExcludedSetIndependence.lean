module

public import PaperLib.NumberTheory.Automorphic.HeckeTwistSeparation
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluded-Set Independence and Bad-Place Local Pinning on $\mathrm{GL}_n$

Rank-$n$ ($n \ge 1$) local Euler denominator polynomials, partial Euler transitions, cofinite
bad-set lattices, single-place functional-equation pinning under the Jacquet–Shalika unitary root
bound, multi-prime finite Euler product unique recovery via prime factorization, global excluded-set
independence, and partial-Euler Hecke twist injectivity, following H. Jacquet and J. A. Shalika
(1981), D. Ramakrishnan (2000), and E. Lapid and O. Offen (2007), under standard Lean axioms.
-/
@[expose] public section
open Complex Finset Filter IsDedekindDomain Polynomial Topology
open scoped NumberField Polynomial
namespace NumberTheory.Automorphic.ExcludedSetIndependence
/-! ### 1. Place Norm Assignments and Concrete Arithmetic Realizations -/
/-- Assignment of residue cardinalities $q_v = 2 + \delta_v \ge 2$ to each place $v \in V$. -/
structure PlaceNormAssignment (V : Type*) where
  /-- Nonnegative excess $\delta_v = q_v - 2 \in \mathbb{N}$ of the residue cardinality. -/
  normOffset : V → ℕ
namespace PlaceNormAssignment
variable {V : Type*} (Q : PlaceNormAssignment V)
/-- Residue field cardinality $q_v = \delta_v + 2 \ge 2$ at place $v$. -/
def norm (v : V) : ℕ := Q.normOffset v + 2
/-- Every nonarchimedean place has residue cardinality at least $2$. -/
theorem two_le_norm (v : V) : 2 ≤ Q.norm v := Nat.le_add_left 2 (Q.normOffset v)
/-- Local uniformizer Satake scale $X_v(s) = q_v^{-s} \in \mathbb{C}$. -/
noncomputable def localScale (v : V) (s : ℂ) : ℂ := (Q.norm v : ℂ) ^ (-s)
/-- Definitional unfolding of `PlaceNormAssignment.localScale`. -/
@[scoped simp] theorem localScale_apply (v : V) (s : ℂ) :
    Q.localScale v s = (Q.norm v : ℂ) ^ (-s) := rfl
/-- Every place norm $q_v$ strictly exceeds $1$. -/
theorem one_lt_norm (v : V) : 1 < Q.norm v := Nat.lt_of_lt_of_le Nat.one_lt_two (Q.two_le_norm v)
private lemma norm_pos (v : V) : 0 < Q.norm v := Nat.zero_lt_of_lt (Q.one_lt_norm v)
/-- The local Satake scale $q_v^{-s}$ never vanishes. -/
theorem localScale_ne_zero (v : V) (s : ℂ) : Q.localScale v s ≠ 0 :=
  mt (Complex.cpow_eq_zero_iff _ _).mp fun h ↦ Nat.cast_ne_zero.mpr (Q.norm_pos v).ne' h.1
/-- Norm of the local uniformizer scale: $\lvert q_v^{-s} \rvert = q_v^{-\mathrm{Re}(s)}$. -/
theorem norm_localScale_eq (v : V) (s : ℂ) : ‖Q.localScale v s‖ = (Q.norm v : ℝ) ^ (-s.re) := by
  rw [localScale_apply, Complex.norm_natCast_cpow_of_pos (Q.norm_pos v), Complex.neg_re]
/-- For $\mathrm{Re}(s) > 0$, the local scale $q_v^{-s}$ lies inside the open unit disc. -/
theorem norm_localScale_lt_one (v : V) {s : ℂ} (hs : 0 < s.re) : ‖Q.localScale v s‖ < 1 := by
  rw [Q.norm_localScale_eq v s]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast Q.one_lt_norm v) (neg_lt_zero.mpr hs)
end PlaceNormAssignment
open scoped PlaceNormAssignment

/-- Canonical place norm assignment $p \mapsto p$ on rational primes `Nat.Primes`. -/
def ratPrimeNormAssignment : PlaceNormAssignment Nat.Primes := ⟨fun p ↦ (p : ℕ) - 2⟩
/-- Pointwise residue cardinality `ratPrimeNormAssignment.norm p = p`. -/
@[scoped simp] theorem ratPrimeNormAssignment_norm (p : Nat.Primes) :
    ratPrimeNormAssignment.norm p = (p : ℕ) := Nat.sub_add_cancel p.2.two_le
/-- Canonical place norm assignment on `HeightOneSpectrum R` of a Dedekind domain $R$. -/
noncomputable def dedekindPrimeNormAssignment (R : Type*) [CommRing R] [IsDedekindDomain R] :
    PlaceNormAssignment (HeightOneSpectrum R) :=
  ⟨fun v ↦ Ideal.absNorm v.asIdeal - 2⟩
/-- Pointwise residue cardinality of `dedekindPrimeNormAssignment R` at `v`. -/
@[scoped simp] theorem dedekindPrimeNormAssignment_norm (R : Type*) [CommRing R]
    [IsDedekindDomain R] [Ring.HasFiniteQuotients R] (v : HeightOneSpectrum R) :
    (dedekindPrimeNormAssignment R).norm v = Ideal.absNorm v.asIdeal :=
  Nat.sub_add_cancel <| Nat.succ_le_of_lt <| Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot, Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top⟩
/-- Canonical place norm assignment on finite places `HeightOneSpectrum (𝓞 F)`. -/
noncomputable def numberFieldPrimeNormAssignment (F : Type*) [Field F] [NumberField F] :
    PlaceNormAssignment (HeightOneSpectrum (𝓞 F)) := dedekindPrimeNormAssignment (𝓞 F)
/-- Canonical closed place norm assignment on finite places `HeightOneSpectrum (𝓞 ℚ)`. -/
noncomputable def ratNumberFieldPrimeNormAssignment :
    PlaceNormAssignment (HeightOneSpectrum (𝓞 ℚ)) := numberFieldPrimeNormAssignment ℚ

/-! ### 2. Rank-$n$ Satake Polynomials, Ramified Factors, and Isobaric Algebra -/

/-- Unramified rank-$n$ Satake Euler denominator polynomial $\prod_i (1 - \alpha_i X)$. -/
noncomputable def satakeEulerPoly {n : ℕ} (α : Fin n → ℂ) : ℂ[X] := ∏ i : Fin n, (1 - C (α i) * X)
/-- Rank-$(n \times m)$ Rankin–Selberg local tensor-product polynomial. -/
noncomputable def rankinSelbergLocalPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) : ℂ[X] :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - C (α i * β j) * X)
/-- Pointwise complex evaluation of `satakeEulerPoly`. -/
theorem eval_satakeEulerPoly {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (satakeEulerPoly α).eval z = ∏ i : Fin n, (1 - α i * z) := by
  simp [satakeEulerPoly, eval_prod]
/-- Constant-term normalization $P_\alpha(0) = 1$. -/
@[scoped simp] theorem eval_zero_satakeEulerPoly {n : ℕ} (α : Fin n → ℂ) :
    (satakeEulerPoly α).eval 0 = 1 := by simp [eval_satakeEulerPoly]
/-- Degree upper bound $\deg(1 - a X) \le 1$. -/
lemma degree_one_sub_linear_le (a : ℂ) : (1 - C a * X).degree ≤ (1 : WithBot ℕ) := by
  rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
  exact (degree_add_le 1 (C (-a) * X)).trans (max_le (by simp) (degree_C_mul_X_le (-a)))
private lemma degree_one_sub_linear_eq {a : ℂ} (ha : a ≠ 0) :
    (1 - C a * X).degree = (1 : WithBot ℕ) := by
  have hc1 : (1 - C a * X).coeff 1 = -a := by simp [coeff_one]
  exact le_antisymm (degree_one_sub_linear_le a) (le_degree_of_ne_zero (hc1 ▸ neg_ne_zero.mpr ha))
/-- Degree upper bound $\deg(P_\alpha) \le n$. -/
theorem degree_satakeEulerPoly_le {n : ℕ} (α : Fin n → ℂ) :
    (satakeEulerPoly α).degree ≤ (n : WithBot ℕ) := by
  induction n with
  | zero => simp [satakeEulerPoly]
  | succ n ih =>
    rw [satakeEulerPoly, Fin.prod_univ_succ]
    exact (degree_mul_le _ _).trans ((add_le_add (degree_one_sub_linear_le (α 0))
      (ih fun i ↦ α i.succ)).trans_eq (by exact_mod_cast Nat.add_comm 1 n))
/-- Exact degree $\deg(P_\alpha) = n$ whenever all Satake parameters $\alpha_i$ are nonzero. -/
theorem degree_satakeEulerPoly_eq_of_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : ∀ i, α i ≠ 0) :
    (satakeEulerPoly α).degree = (n : WithBot ℕ) := by
  induction n with
  | zero => simp [satakeEulerPoly]
  | succ n ih =>
    have hs : satakeEulerPoly α = (1 - C (α 0) * X) * satakeEulerPoly (fun i : Fin n ↦ α i.succ) :=
      Fin.prod_univ_succ fun i ↦ 1 - C (α i) * X
    rw [hs, degree_mul, degree_one_sub_linear_eq (hα 0), ih fun i ↦ hα i.succ]
    exact mod_cast Nat.add_comm 1 n
/-- Exact `natDegree` formula $\deg_{\mathbb{N}}(P_\alpha) = n$ when every $\alpha_i \ne 0$. -/
theorem natDegree_satakeEulerPoly_eq_of_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : ∀ i, α i ≠ 0) :
    natDegree (satakeEulerPoly α) = n :=
  natDegree_eq_of_degree_eq_some (degree_satakeEulerPoly_eq_of_ne_zero hα)
/-- Root characterization: $P_\alpha(z) = 0$ iff $\alpha_i z = 1$ for some $i$. -/
theorem isRoot_satakeEulerPoly_iff {n : ℕ} (α : Fin n → ℂ) (z : ℂ) :
    (satakeEulerPoly α).IsRoot z ↔ ∃ i : Fin n, α i * z = 1 := by
  rw [IsRoot.def, eval_satakeEulerPoly, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, (sub_eq_zero.mp hi).symm⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, mem_univ i, sub_eq_zero.mpr hi.symm⟩⟩
/-- Tempered parameters ($\lvert \alpha_i \rvert \le 1$) prevent zeros on $\lvert z \rvert < 1$. -/
theorem eval_satakeEulerPoly_ne_zero_of_norm_le_one {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i, ‖α i‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) : (satakeEulerPoly α).eval z ≠ 0 := by
  intro hroot
  obtain ⟨i, hi⟩ := (isRoot_satakeEulerPoly_iff α z).mp hroot
  have hnorm : ‖α i‖ * ‖z‖ = 1 := by rw [← norm_mul, hi, norm_one]
  exact ((mul_le_of_le_one_left (norm_nonneg z) (hα i)).trans_lt hz).ne hnorm
/-- Tempered Satake polynomials never vanish at $q_v^{-s}$ for $\mathrm{Re}(s) > 0$. -/
theorem eval_satakeEulerPoly_localScale_ne_zero {V : Type*} (Q : PlaceNormAssignment V) (v : V)
    {n : ℕ} {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    (satakeEulerPoly α).eval (Q.localScale v s) ≠ 0 :=
  eval_satakeEulerPoly_ne_zero_of_norm_le_one hα (Q.norm_localScale_lt_one v hs)
/-- Concatenation `Fin.append` realizes the isobaric direct sum on Satake polynomials. -/
theorem satakeEulerPoly_append {n₁ n₂ : ℕ} (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) :
    satakeEulerPoly (Fin.append α₁ α₂) = satakeEulerPoly α₁ * satakeEulerPoly α₂ := by
  rw [satakeEulerPoly, Fin.prod_univ_add]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ by rw [Fin.append_left])
    (prod_congr rfl fun j _ ↦ by rw [Fin.append_right])
/-- Constant-term normalization $P_{\alpha \times \beta}(0) = 1$. -/
@[scoped simp] lemma eval_zero_rankinSelbergLocalPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (rankinSelbergLocalPoly α β).eval 0 = 1 :=
  (eval_prod Finset.univ _ 0).trans (Finset.prod_eq_one fun i _ ↦
    eval_zero_satakeEulerPoly fun j ↦ α i * β j)
/-- Degree upper bound $\deg(P_{\alpha \times \beta}) \le n m$. -/
lemma degree_rankinSelbergLocalPoly_le {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (rankinSelbergLocalPoly α β).degree ≤ ((n * m : ℕ) : WithBot ℕ) := by
  induction n with
  | zero => simp [rankinSelbergLocalPoly]
  | succ n ih =>
    have hs := ih fun i ↦ α i.succ
    unfold rankinSelbergLocalPoly at hs ⊢
    rw [Fin.prod_univ_succ, show (n + 1) * m = m + n * m by ring, Nat.cast_add]
    exact (degree_mul_le _ _).trans (add_le_add (degree_satakeEulerPoly_le fun j ↦ α 0 * β j) hs)
/-- Symmetry $P_{\alpha \times \beta} = P_{\beta \times \alpha}$ of Rankin–Selberg factors. -/
theorem rankinSelbergLocalPoly_comm {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    rankinSelbergLocalPoly α β = rankinSelbergLocalPoly β α :=
  (Finset.prod_comm).trans (prod_congr rfl fun j _ ↦ prod_congr rfl fun i _ ↦ by
    rw [mul_comm (α i) (β j)])
/-- Left distributivity of `rankinSelbergLocalPoly` over `Fin.append`. -/
theorem rankinSelbergLocalPoly_append_left {n₁ n₂ m : ℕ}
    (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (β : Fin m → ℂ) :
    rankinSelbergLocalPoly (Fin.append α₁ α₂) β =
      rankinSelbergLocalPoly α₁ β * rankinSelbergLocalPoly α₂ β := by
  rw [rankinSelbergLocalPoly, Fin.prod_univ_add]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by rw [Fin.append_left])
    (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by rw [Fin.append_right])
/-- Right distributivity of `rankinSelbergLocalPoly` over `Fin.append`. -/
theorem rankinSelbergLocalPoly_append_right {n m₁ m₂ : ℕ}
    (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ) (β₂ : Fin m₂ → ℂ) :
    rankinSelbergLocalPoly α (Fin.append β₁ β₂) =
      rankinSelbergLocalPoly α β₁ * rankinSelbergLocalPoly α β₂ := by
  rw [rankinSelbergLocalPoly_comm, rankinSelbergLocalPoly_append_left,
    rankinSelbergLocalPoly_comm β₁ α, rankinSelbergLocalPoly_comm β₂ α]
/-- Rank-$n$ local Euler factor parameterized by higher-degree coefficients in $\mathbb{C}^n$. -/
structure LocalEulerFactor (n : ℕ) where
  /-- Higher coefficients `([X^1]P, …, [X^n]P)` of $P_v(X) = 1 + \sum_{i=0}^{n-1} c_i X^{i+1}$. -/
  higherCoeff : Fin n → ℂ

namespace LocalEulerFactor
/-- Underlying complex denominator polynomial $P_v(X) = 1 + \sum_{i=0}^{n-1} c_i X^{i+1}$. -/
noncomputable def poly {n : ℕ} (L : LocalEulerFactor n) : ℂ[X] :=
  1 + ∑ i : Fin n, monomial ((i : ℕ) + 1) (L.higherCoeff i)
private lemma poly_coeff_succ {n : ℕ} (L : LocalEulerFactor n) (i : Fin n) :
    L.poly.coeff ((i : ℕ) + 1) = L.higherCoeff i := by
  have h1 : (1 : ℂ[X]).coeff ((i : ℕ) + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by simp)
  have hsum := map_sum (AddMonoidHom.mk' (fun p : ℂ[X] ↦ p.coeff ((i : ℕ) + 1))
    fun _ _ ↦ coeff_add _ _ _) (fun j : Fin n ↦ monomial ((j : ℕ) + 1) (L.higherCoeff j)) univ
  rw [poly, coeff_add, h1, zero_add]
  refine hsum.trans ((Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ i) h).trans (by simp))
  rw [AddMonoidHom.mk'_apply, coeff_monomial, Finsupp.single_apply,
    ite_eq_right (fun h ↦ hji (Fin.ext (Nat.succ.inj h)))]
/-- Polynomial extensionality for `LocalEulerFactor n`. -/
@[scoped ext] theorem ext {n : ℕ} {L₁ L₂ : LocalEulerFactor n} (h : L₁.poly = L₂.poly) : L₁ = L₂ :=
  congrArg mk (funext fun i ↦ (poly_coeff_succ _ i).symm.trans
    ((congrArg (fun P : ℂ[X] ↦ P.coeff ((i : ℕ) + 1)) h).trans (poly_coeff_succ _ i)))
/-- Constant-term normalization $P_v(0) = 1$. -/
@[scoped simp] theorem eval_zero {n : ℕ} (L : LocalEulerFactor n) : L.poly.eval 0 = 1 := by
  have hsum := map_sum (AddMonoidHom.mk' (eval (0 : ℂ)) fun _ _ ↦ eval_add)
    (fun i : Fin n ↦ monomial ((i : ℕ) + 1) (L.higherCoeff i)) Finset.univ
  rw [poly, eval_add, eval_one]
  refine congrArg (1 + ·) (hsum.trans (Finset.sum_eq_zero fun _ _ ↦ ?_)) |>.trans (add_zero 1)
  rw [AddMonoidHom.mk'_apply, eval_monomial, zero_pow (Nat.succ_ne_zero _), mul_zero]
/-- Rank bound $\deg(P_v) \le n$. -/
theorem degree_le {n : ℕ} (L : LocalEulerFactor n) : L.poly.degree ≤ (n : WithBot ℕ) :=
  (degree_add_le 1 _).trans <| max_le (by simp) <| (degree_sum_le Finset.univ _).trans <|
    Finset.sup_le fun i _ ↦ (degree_monomial_le _ _).trans (WithBot.coe_le_coe.mpr i.is_lt)
private lemma poly_ne_zero {n : ℕ} (L : LocalEulerFactor n) : L.poly ≠ 0 :=
  fun h0 ↦ absurd (h0 ▸ L.eval_zero) (by simp)
/-- Build a `LocalEulerFactor n` from coefficients `[X^1]P, …, [X^n]P` of $P \in \mathbb{C}[X]$. -/
noncomputable def mkPoly {n : ℕ} (P : ℂ[X]) : LocalEulerFactor n := ⟨fun i ↦ P.coeff ((i : ℕ) + 1)⟩
/-- `mkPoly P` recovers `P` whenever $P(0) = 1$ and $\deg(P) \le n$. -/
theorem mkPoly_poly {n : ℕ} {P : ℂ[X]} (h0 : P.eval 0 = 1) (hd : P.degree ≤ (n : WithBot ℕ)) :
    (mkPoly (n := n) P).poly = P := by
  ext k
  cases k with
  | zero => rw [coeff_zero_eq_eval_zero, (mkPoly (n := n) P).eval_zero, coeff_zero_eq_eval_zero, h0]
  | succ m =>
    by_cases hm : m < n
    · exact poly_coeff_succ (mkPoly P) ⟨m, hm⟩
    · have hgt : (n : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Nat.not_lt.mp hm))
      rw [coeff_eq_zero_of_degree_lt (((mkPoly (n := n) P).degree_le).trans_lt hgt),
        coeff_eq_zero_of_degree_lt (hd.trans_lt hgt)]
/-- Local $L$-factor evaluation $L_v(s, P) = P(q_v^{-s})^{-1}$. -/
noncomputable def localLValue {V : Type*} {n : ℕ} (L : LocalEulerFactor n)
    (Q : PlaceNormAssignment V) (v : V) (s : ℂ) : ℂ := (L.poly.eval (Q.localScale v s))⁻¹
/-- Trivial (supercuspidal-type) rank-$n$ local Euler factor $P(X) = 1$. -/
noncomputable def trivial (n : ℕ) : LocalEulerFactor n := mkPoly 1
/-- Underlying polynomial of `LocalEulerFactor.trivial`. -/
@[scoped simp] theorem trivial_poly (n : ℕ) :
    (trivial n).poly = 1 := mkPoly_poly (by simp) (by simp)
/-- Unramified rank-$n$ local Euler factor built from Satake tuple $\alpha$. -/
noncomputable def ofSatake {n : ℕ} (α : Fin n → ℂ) : LocalEulerFactor n :=
  mkPoly (satakeEulerPoly α)
/-- Underlying polynomial of `LocalEulerFactor.ofSatake`. -/
@[scoped simp] theorem ofSatake_poly {n : ℕ} (α : Fin n → ℂ) :
    (ofSatake α).poly = satakeEulerPoly α :=
  mkPoly_poly (eval_zero_satakeEulerPoly α) (degree_satakeEulerPoly_le α)
/-- Isobaric direct sum $L_1 \boxplus L_2$ of local Euler factors of ranks $n_1$ and $n_2$. -/
noncomputable def isobaricSum {n₁ n₂ : ℕ} (L₁ : LocalEulerFactor n₁)
    (L₂ : LocalEulerFactor n₂) : LocalEulerFactor (n₁ + n₂) := mkPoly (L₁.poly * L₂.poly)
/-- Rankin–Selberg tensor-product local Euler factor of rank $n m$. -/
noncomputable def rankinSelberg {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    LocalEulerFactor (n * m) := mkPoly (rankinSelbergLocalPoly α β)
/-- Unramified scalar twist $(u \cdot L)(X) = L(u X)$ by $u \in \mathbb{C}$. -/
noncomputable def scalarTwist {n : ℕ} (u : ℂ) (L : LocalEulerFactor n) : LocalEulerFactor n :=
  mkPoly (L.poly.comp (C u * X))
/-- Underlying polynomial of `LocalEulerFactor.scalarTwist`. -/
@[scoped simp] theorem scalarTwist_poly {n : ℕ} (u : ℂ) (L : LocalEulerFactor n) :
    (L.scalarTwist u).poly = L.poly.comp (C u * X) :=
  mkPoly_poly (by simp [L.eval_zero]) <| degree_le_of_natDegree_le <| natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left _ (natDegree_le_of_degree_le (degree_C_mul_X_le u))).trans <|
      (Nat.mul_one _).le.trans (natDegree_le_of_degree_le L.degree_le)
end LocalEulerFactor
open scoped LocalEulerFactor

/-- Canonical rank-$2$ unitary Satake factor $(1 - X)(1 + X)$ with $\alpha = (1, -1)$. -/
noncomputable def gl2SplitUnitaryFactor : LocalEulerFactor 2 := LocalEulerFactor.ofSatake ![1, -1]
/-- Canonical rank-$3$ unitary Satake factor with $\alpha = (1, i, -i)$. -/
noncomputable def gl3UnitaryCycleFactor : LocalEulerFactor 3 :=
  LocalEulerFactor.ofSatake ![1, Complex.I, -Complex.I]
/-- `gl2SplitUnitaryFactor` has exact polynomial degree $2$. -/
theorem degree_gl2SplitUnitaryFactor : gl2SplitUnitaryFactor.poly.degree = (2 : WithBot ℕ) := by
  rw [gl2SplitUnitaryFactor, LocalEulerFactor.ofSatake_poly]
  refine degree_satakeEulerPoly_eq_of_ne_zero fun i ↦ ?_
  fin_cases i
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero
/-- `gl3UnitaryCycleFactor` has exact polynomial degree $3$. -/
theorem degree_gl3UnitaryCycleFactor : gl3UnitaryCycleFactor.poly.degree = (3 : WithBot ℕ) := by
  rw [gl3UnitaryCycleFactor, LocalEulerFactor.ofSatake_poly]
  refine degree_satakeEulerPoly_eq_of_ne_zero fun i ↦ ?_
  fin_cases i
  · exact one_ne_zero
  · exact Complex.I_ne_zero
  · exact neg_ne_zero.mpr Complex.I_ne_zero

/-! ### 3. Global Partial Euler Families, Transition Ratios, and Cofinite Lattice -/

/-- Global family of rank-$n$ local Euler factors indexed by places $v \in V$. -/
@[scoped ext] structure PartialEulerFamily (V : Type*) (n : ℕ) where
  /-- Assignment of a rank-$n$ local Euler factor to each place $v \in V$. -/
  factor : V → LocalEulerFactor n

namespace PartialEulerFamily
variable {V : Type*} {n : ℕ} (F : PartialEulerFamily V n)
/-- Local Euler denominator polynomial $P_v(X) \in \mathbb{C}[X]$ of `F` at place `v`. -/
noncomputable def polyAt (v : V) : ℂ[X] := (F.factor v).poly
/-- Unfolding of `PartialEulerFamily.polyAt`. -/
@[scoped simp] theorem polyAt_apply (v : V) : F.polyAt v = (F.factor v).poly := rfl
/-- Pointwise global isobaric direct sum $\mathcal{F}_1 \boxplus \mathcal{F}_2$. -/
noncomputable def isobaricSum {n₁ n₂ : ℕ} (F₁ : PartialEulerFamily V n₁)
    (F₂ : PartialEulerFamily V n₂) : PartialEulerFamily V (n₁ + n₂) :=
  ⟨fun v ↦ (F₁.factor v).isobaricSum (F₂.factor v)⟩
/-- Truncated denominator product $D_T^S(s, \mathcal{F})$ outside $S$. -/
noncomputable def finiteDenominatorProd [DecidableEq V] (Q : PlaceNormAssignment V)
    (T S : Finset V) (s : ℂ) : ℂ := ∏ v ∈ T \ S, (F.polyAt v).eval (Q.localScale v s)
/-- Truncated partial Euler product $L_T^S(s, \mathcal{F})$ outside $S$. -/
noncomputable def partialEulerProd [DecidableEq V] (Q : PlaceNormAssignment V)
    (T S : Finset V) (s : ℂ) : ℂ := ∏ v ∈ T \ S, (F.factor v).localLValue Q v s
/-- Finite transition factor $\Delta_{S, S'}(s, \mathcal{F})$ across $S' \setminus S$. -/
noncomputable def transitionFactor [DecidableEq V] (Q : PlaceNormAssignment V)
    (S S' : Finset V) (s : ℂ) : ℂ := ∏ v ∈ S' \ S, (F.polyAt v).eval (Q.localScale v s)
/-- Enlarging $S \subseteq S' \subseteq T$ splits $D_T^S = D_T^{S'} \cdot \Delta_{S, S'}$. -/
theorem finiteDenominatorProd_enlarge [DecidableEq V] (Q : PlaceNormAssignment V)
    {T S S' : Finset V} (hSS' : S ⊆ S') (hS'T : S' ⊆ T) (s : ℂ) :
    F.finiteDenominatorProd Q T S s =
      F.finiteDenominatorProd Q T S' s * F.transitionFactor Q S S' s := by
  have hU : T \ S = (T \ S') ∪ (S' \ S) := Finset.ext fun v ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hT, hS⟩ ↦ if hS' : v ∈ S' then Or.inr ⟨hS', hS⟩ else Or.inl ⟨hT, hS'⟩,
      fun h ↦ h.elim (fun ⟨hT, hS'⟩ ↦ ⟨hT, fun hs ↦ hS' (hSS' hs)⟩)
        (fun ⟨hS', hS⟩ ↦ ⟨hS'T hS', hS⟩)⟩
  have hdisj : Disjoint (T \ S') (S' \ S) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [finiteDenominatorProd, hU, Finset.prod_union hdisj]
  rfl
/-- Unconditional inverse-transition law $L_T^S = L_T^{S'} \cdot \Delta_{S, S'}^{-1}$. -/
theorem partialEulerProd_enlarge_inv [DecidableEq V] (Q : PlaceNormAssignment V)
    {T S S' : Finset V} (hSS' : S ⊆ S') (hS'T : S' ⊆ T) (s : ℂ) :
    F.partialEulerProd Q T S s =
      F.partialEulerProd Q T S' s * (F.transitionFactor Q S S' s)⁻¹ := by
  have hp : ∀ U : Finset V, (∏ v ∈ U, (F.factor v).localLValue Q v s) =
      (∏ v ∈ U, (F.polyAt v).eval (Q.localScale v s))⁻¹ :=
    fun _ ↦ Finset.prod_inv_distrib fun v ↦ (F.polyAt v).eval (Q.localScale v s)
  rw [partialEulerProd, partialEulerProd, hp, hp, ← mul_inv]
  exact congrArg Inv.inv (F.finiteDenominatorProd_enlarge Q hSS' hS'T s)
/-- Transition law $L_T^S \cdot \Delta_{S, S'} = L_T^{S'}$ when nonzero on $S' \setminus S$. -/
theorem partialEulerProd_mul_transitionFactor [DecidableEq V] (Q : PlaceNormAssignment V)
    {T S S' : Finset V} (hSS' : S ⊆ S') (hS'T : S' ⊆ T) (s : ℂ)
    (hne : ∀ v ∈ S' \ S, (F.polyAt v).eval (Q.localScale v s) ≠ 0) :
    F.partialEulerProd Q T S s * F.transitionFactor Q S S' s = F.partialEulerProd Q T S' s := by
  have htr : F.transitionFactor Q S S' s ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  rw [F.partialEulerProd_enlarge_inv Q hSS' hS'T s, mul_assoc, inv_mul_cancel₀ htr, mul_one]
/-- Symmetric cross-transition comparing any two finite excluded sets $S_1, S_2 \subseteq T$. -/
theorem finiteDenominatorProd_cross_transition [DecidableEq V] (Q : PlaceNormAssignment V)
    {T S₁ S₂ : Finset V} (h₁ : S₁ ⊆ T) (h₂ : S₂ ⊆ T) (s : ℂ) :
    F.finiteDenominatorProd Q T S₁ s * F.transitionFactor Q S₂ S₁ s =
      F.finiteDenominatorProd Q T S₂ s * F.transitionFactor Q S₁ S₂ s := by
  have h12 : S₁ ∪ S₂ ⊆ T := Finset.union_subset h₁ h₂
  have he1 := F.finiteDenominatorProd_enlarge Q Finset.subset_union_left h12 s
  have he2 := F.finiteDenominatorProd_enlarge Q Finset.subset_union_right h12 s
  have htr1 : F.transitionFactor Q S₁ (S₁ ∪ S₂) s = F.transitionFactor Q S₁ S₂ s :=
    Finset.prod_congr (Finset.ext fun v ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hn⟩ ↦ ⟨h.resolve_left hn, hn⟩, fun ⟨h, hn⟩ ↦ ⟨Or.inr h, hn⟩⟩) fun _ _ ↦ rfl
  have htr2 : F.transitionFactor Q S₂ (S₁ ∪ S₂) s = F.transitionFactor Q S₂ S₁ s :=
    Finset.prod_congr (Finset.ext fun v ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hn⟩ ↦ ⟨h.resolve_right hn, hn⟩, fun ⟨h, hn⟩ ↦ ⟨Or.inl h, hn⟩⟩) fun _ _ ↦ rfl
  rw [he1, he2, htr1, htr2, mul_right_comm]
end PartialEulerFamily
open scoped PartialEulerFamily

/-- Agreement of two partial Euler families at all places outside a finite bad set $S$. -/
def AgreeOutside {V : Type*} {n : ℕ} (F₁ F₂ : PartialEulerFamily V n) (S : Finset V) : Prop :=
  ∀ v : V, v ∉ S → F₁.factor v = F₂.factor v
/-- Cofinite Euler equivalence: agreement outside *some* finite bad set $S \subseteq V$. -/
def CofiniteEulerEquiv {V : Type*} {n : ℕ} (F₁ F₂ : PartialEulerFamily V n) : Prop :=
  ∃ S : Finset V, AgreeOutside F₁ F₂ S
/-- Minimal bad set inside a witnessing finite set $S$, keeping places where $F_1 \ne F_2$. -/
noncomputable def minimalBadSet {V : Type*} {n : ℕ}
    (F₁ F₂ : PartialEulerFamily V n) (S : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ F₁.factor v ≠ F₂.factor v) (Classical.decPred _) S
/-- Reflexivity producer: every partial Euler family agrees with itself outside any $S$. -/
theorem agreeOutside_refl {V : Type*} {n : ℕ} (F : PartialEulerFamily V n) (S : Finset V) :
    AgreeOutside F F S := fun _ _ ↦ rfl
/-- Enlarging $S \subseteq S'$ preserves `AgreeOutside`. -/
theorem AgreeOutside.mono {V : Type*} {n : ℕ} {F₁ F₂ : PartialEulerFamily V n}
    {S S' : Finset V} (hsub : S ⊆ S') (h : AgreeOutside F₁ F₂ S) : AgreeOutside F₁ F₂ S' :=
  fun v hv ↦ h v fun hvS ↦ hv (hsub hvS)
/-- Union transitivity: agreement outside $S_1$ and $S_2$ gives agreement outside $S_1 \cup S_2$. -/
theorem AgreeOutside.trans_union {V : Type*} [DecidableEq V] {n : ℕ}
    {F₁ F₂ F₃ : PartialEulerFamily V n} {S₁ S₂ : Finset V}
    (h₁ : AgreeOutside F₁ F₂ S₁) (h₂ : AgreeOutside F₂ F₃ S₂) : AgreeOutside F₁ F₃ (S₁ ∪ S₂) :=
  fun v hv ↦ (h₁ v fun h ↦ hv (Finset.mem_union_left S₂ h)).trans
    (h₂ v fun h ↦ hv (Finset.mem_union_right S₁ h))
/-- Intersection law: agreement outside $S_1$ and $S_2$ gives agreement outside $S_1 \cap S_2$. -/
theorem AgreeOutside.inter {V : Type*} [DecidableEq V] {n : ℕ}
    {F₁ F₂ : PartialEulerFamily V n} {S₁ S₂ : Finset V}
    (h₁ : AgreeOutside F₁ F₂ S₁) (h₂ : AgreeOutside F₁ F₂ S₂) : AgreeOutside F₁ F₂ (S₁ ∩ S₂) :=
  fun v hv ↦ if hv1 : v ∈ S₁ then h₂ v fun h2 ↦ hv (Finset.mem_inter.mpr ⟨hv1, h2⟩) else h₁ v hv1
/-- Shrinking law: pinning all places in $S' \setminus S$ shrinks the bad set from $S'$ to $S$. -/
theorem AgreeOutside.shrink {V : Type*} [DecidableEq V] {n : ℕ}
    {F₁ F₂ : PartialEulerFamily V n} {S S' : Finset V}
    (hS' : AgreeOutside F₁ F₂ S') (hpin : ∀ v ∈ S' \ S, F₁.factor v = F₂.factor v) :
    AgreeOutside F₁ F₂ S :=
  fun v hvS ↦ if hvS' : v ∈ S' then hpin v (Finset.mem_sdiff.mpr ⟨hvS', hvS⟩) else hS' v hvS'
/-- Agreement outside $\emptyset$ is equivalent to global equality $F_1 = F_2$. -/
@[scoped simp] theorem agreeOutside_empty_iff {V : Type*} {n : ℕ} {F₁ F₂ : PartialEulerFamily V n} :
    AgreeOutside F₁ F₂ ∅ ↔ F₁ = F₂ :=
  ⟨fun h ↦ PartialEulerFamily.ext (funext fun v ↦ h v (Finset.notMem_empty v)),
   fun h ↦ h ▸ fun _ _ ↦ rfl⟩
/-- `F₁` and `F₂` agree outside `minimalBadSet F₁ F₂ S` whenever they agree outside `S`. -/
theorem agreeOutside_minimalBadSet {V : Type*} {n : ℕ} {F₁ F₂ : PartialEulerFamily V n}
    {S : Finset V} (hS : AgreeOutside F₁ F₂ S) : AgreeOutside F₁ F₂ (minimalBadSet F₁ F₂ S) := by
  classical
  exact fun v hv ↦ if hvS : v ∈ S then Classical.byContradiction fun hne ↦
    hv ((@Finset.mem_filter V _ (Classical.decPred _) S v).mpr ⟨hvS, hne⟩) else hS v hvS
/-- `minimalBadSet F₁ F₂ S` is a subset of every finite set $S''$ outside which $F_1, F_2$ agree. -/
theorem minimalBadSet_subset_of_agreeOutside {V : Type*} {n : ℕ} {F₁ F₂ : PartialEulerFamily V n}
    (S : Finset V) {S'' : Finset V} (hS'' : AgreeOutside F₁ F₂ S'') :
    minimalBadSet F₁ F₂ S ⊆ S'' := fun v hv ↦
  Classical.byContradiction fun hvS'' ↦
    (((@Finset.mem_filter V _ (Classical.decPred _) S v).mp hv).2) (hS'' v hvS'')
/-- `CofiniteEulerEquiv` is an equivalence relation on `PartialEulerFamily V n`. -/
theorem equivalence_cofiniteEulerEquiv {V : Type*} {n : ℕ} :
    Equivalence (CofiniteEulerEquiv (V := V) (n := n)) where
  refl _ := ⟨∅, agreeOutside_empty_iff.mpr rfl⟩
  symm := fun ⟨S, hS⟩ ↦ ⟨S, fun v hv ↦ (hS v hv).symm⟩
  trans := fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ ↦ by classical exact ⟨S₁ ∪ S₂, h₁.trans_union h₂⟩
/-- Canonical rank-$2$ unitary family over `Nat.Primes` using `gl2SplitUnitaryFactor`. -/
noncomputable def gl2SplitRatPrimeFamily : PartialEulerFamily Nat.Primes 2 :=
  ⟨fun _ ↦ gl2SplitUnitaryFactor⟩
/-- Canonical rank-$3$ unitary family over `Nat.Primes` using `gl3UnitaryCycleFactor`. -/
noncomputable def gl3CycleRatPrimeFamily : PartialEulerFamily Nat.Primes 3 :=
  ⟨fun _ ↦ gl3UnitaryCycleFactor⟩
/-- Rank-$n$ trivial isobaric family $(1, \dots, 1)$ over `HeightOneSpectrum (𝓞 F)`. -/
noncomputable def numberFieldTrivialIsobaricFamily (F : Type*) [Field F] (n : ℕ) :
    PartialEulerFamily (HeightOneSpectrum (𝓞 F)) n := ⟨fun _ ↦ LocalEulerFactor.ofSatake fun _ ↦ 1⟩
/-- Rank-$n$ alternating sign unitary family $((-1)^i)_{i < n}$ over `HeightOneSpectrum (𝓞 F)`. -/
noncomputable def numberFieldSignIsobaricFamily (F : Type*) [Field F] (n : ℕ) :
    PartialEulerFamily (HeightOneSpectrum (𝓞 F)) n :=
  ⟨fun _ ↦ LocalEulerFactor.ofSatake fun i ↦ (-1 : ℂ) ^ (i : ℕ)⟩

/-! ### 4. Single-Place Bad-Factor Pinning via the Functional Equation -/

/-- $q$-scaled reversed contragredient polynomial $(\widetilde{P}(q^{-1} X))^{\mathrm{rev}}$. -/
noncomputable def contragredientDualPoly (q : ℕ) (P : ℂ[X]) : ℂ[X] :=
  (P.comp (C ((q : ℂ)⁻¹) * X)).reverse
/-- Jacquet–Shalika $q$-unitary root-separation bound $1 < q \lvert z \rvert^2$ on roots. -/
def IsUnitaryRootBounded (q : ℕ) {n : ℕ} (L : LocalEulerFactor n) : Prop :=
  ∀ z : ℂ, L.poly.IsRoot z → 1 < (q : ℝ) * ‖z‖ ^ 2
/-- Rank-$n$ local $\gamma$–$\varepsilon$ factor $G = (P, \widetilde{P}, c, f)$. -/
@[scoped ext] structure LocalGammaEpsilonFactor (n : ℕ) where
  /-- Direct local Euler denominator factor $P_v(X)$. -/
  direct : LocalEulerFactor n
  /-- Contragredient local Euler denominator factor $\widetilde{P}_v(X)$. -/
  contragredient : LocalEulerFactor n
  /-- Root-number unit $c_v \in \mathbb{C}^\times$ in $\varepsilon_v(s) = c_v q_v^{-f_v s}$. -/
  rootUnit : ℂˣ
  /-- Local conductor exponent $f_v \in \mathbb{N}$. -/
  conductorExp : ℕ

namespace LocalGammaEpsilonFactor
/-- Complex root-number scalar $c_v \in \mathbb{C}^\times \subset \mathbb{C}$ of `G`. -/
def rootNumber {n : ℕ} (G : LocalGammaEpsilonFactor n) : ℂ := (G.rootUnit : ℂ)
/-- Nonvanishing of the local root-number scalar `G.rootNumber`. -/
theorem rootNumber_ne_zero {n : ℕ} (G : LocalGammaEpsilonFactor n) : G.rootNumber ≠ 0 :=
  Units.ne_zero G.rootUnit
/-- $q$-unitary boundedness of both direct and contragredient factors. -/
def IsUnitaryBounded (q : ℕ) {n : ℕ} (G : LocalGammaEpsilonFactor n) : Prop :=
  IsUnitaryRootBounded q G.direct ∧ IsUnitaryRootBounded q G.contragredient
/-- Polynomial equality of local $\gamma$-factors at norm $q$ after clearing $X$-powers. -/
def HasSameGammaFactor (q : ℕ) {n : ℕ} (G₁ G₂ : LocalGammaEpsilonFactor n) : Prop :=
  C G₂.rootNumber * X ^ (G₂.conductorExp + natDegree G₂.contragredient.poly) *
      G₂.direct.poly * contragredientDualPoly q G₁.contragredient.poly =
    C G₁.rootNumber * X ^ (G₁.conductorExp + natDegree G₁.contragredient.poly) *
      G₁.direct.poly * contragredientDualPoly q G₂.contragredient.poly
/-- Reflexivity producer for `LocalGammaEpsilonFactor.HasSameGammaFactor`. -/
theorem hasSameGammaFactor_refl (q : ℕ) {n : ℕ} (G : LocalGammaEpsilonFactor n) :
    HasSameGammaFactor q G G := rfl
/-- Symmetry producer for `LocalGammaEpsilonFactor.HasSameGammaFactor`. -/
theorem hasSameGammaFactor_symm (q : ℕ) {n : ℕ} {G₁ G₂ : LocalGammaEpsilonFactor n}
    (h : HasSameGammaFactor q G₁ G₂) : HasSameGammaFactor q G₂ G₁ := h.symm
/-- Unramified Satake `LocalGammaEpsilonFactor` with conjugate contragredient parameters. -/
noncomputable def unramifiedSatake {n : ℕ} (α : Fin n → ℂ) : LocalGammaEpsilonFactor n :=
  ⟨LocalEulerFactor.ofSatake α, LocalEulerFactor.ofSatake fun i ↦ starRingEnd ℂ (α i), 1, 0⟩
/-- Unramified scalar twist of a `LocalGammaEpsilonFactor` by $u \in \mathbb{C}$. -/
noncomputable def scalarTwist {n : ℕ} (u : ℂ) (G : LocalGammaEpsilonFactor n) :
    LocalGammaEpsilonFactor n :=
  ⟨G.direct.scalarTwist u, G.contragredient.scalarTwist (starRingEnd ℂ u),
    G.rootUnit, G.conductorExp⟩
end LocalGammaEpsilonFactor

/-- Ramified rank-$2$ Steinberg-type `LocalGammaEpsilonFactor` with factor $1 - \frac{1}{2} X$. -/
noncomputable def gl2RamifiedSteinbergFactor : LocalGammaEpsilonFactor 2 :=
  let st : LocalEulerFactor 2 := LocalEulerFactor.mkPoly (1 - C ((2 : ℂ)⁻¹) * X)
  ⟨st, st, -1, 1⟩
/-- Canonical rank-$3$ unitary `LocalGammaEpsilonFactor` built from $(1, i, -i)$. -/
noncomputable def gl3UnitaryGammaEpsilonFactor : LocalGammaEpsilonFactor 3 :=
  LocalGammaEpsilonFactor.unramifiedSatake ![1, Complex.I, -Complex.I]
private lemma comp_C_mul_X_coeff (c : ℂ) (P : ℂ[X]) (k : ℕ) :
    (P.comp (C c * X)).coeff k = c ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => rw [add_comp, coeff_add, hp, hr, coeff_add, mul_add]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    rcases eq_or_ne m k with rfl | hmk
    · simp [mul_comm]
    · simp [hmk.symm]
private lemma natDegree_comp_C_mul_X {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    natDegree (P.comp (C c * X)) = natDegree P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  refine le_antisymm (natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left _ (natDegree_le_of_degree_le (degree_C_mul_X_le c))).trans
      (Nat.mul_one _).le) (le_natDegree_of_ne_zero ?_)
  rw [comp_C_mul_X_coeff]
  exact mul_ne_zero (pow_ne_zero _ hc) (leadingCoeff_ne_zero.mpr hP)
private lemma natDegree_contragredientDualPoly {q : ℕ} (hq : 1 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) : natDegree (contragredientDualPoly q P) = natDegree P := by
  have hq0 : ((q : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hg0 : (P.comp (C ((q : ℂ)⁻¹) * X)).coeff 0 = 1 := by
    rw [comp_C_mul_X_coeff, pow_zero, one_mul, coeff_zero_eq_eval_zero, hP0]
  rw [contragredientDualPoly, reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr (hg0.symm ▸ one_ne_zero)), Nat.sub_zero,
    natDegree_comp_C_mul_X hq0 P]
/-- Whenever $P(0) = 1$, `contragredientDualPoly q P` is monic. -/
theorem monic_contragredientDualPoly (q : ℕ) {P : ℂ[X]} (hP0 : P.eval 0 = 1) :
    (contragredientDualPoly q P).Monic := by
  have hg0 : (P.comp (C ((q : ℂ)⁻¹) * X)).coeff 0 = 1 := by
    rw [comp_C_mul_X_coeff, pow_zero, one_mul, coeff_zero_eq_eval_zero, hP0]
  rw [Monic.def, contragredientDualPoly, reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_eq_zero.mpr (Or.inr (hg0.symm ▸ one_ne_zero)), hg0]
/-- When $q \ge 1$ and $P(0) = 1$, the constant term $(P^{\vee, q})(0)$ is nonzero. -/
theorem eval_zero_contragredientDualPoly_ne_zero {q : ℕ} (hq : 1 ≤ q) {P : ℂ[X]}
    (hP0 : P.eval 0 = 1) : (contragredientDualPoly q P).eval 0 ≠ 0 := by
  have hq0 : ((q : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hPne : P ≠ 0 := fun h ↦ absurd (h ▸ hP0) (by simp)
  rw [contragredientDualPoly, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, leadingCoeff_ne_zero]
  intro hg0
  have hc := congrArg (fun f : ℂ[X] ↦ f.coeff (natDegree P)) hg0
  simp only [comp_C_mul_X_coeff, coeff_zero] at hc
  exact mul_ne_zero (pow_ne_zero _ hq0) (leadingCoeff_ne_zero.mpr hPne) hc
/-- Evaluation formula $(P^{\vee, q})(z) = z^d P(q^{-1} z^{-1})$ for $z \ne 0$. -/
theorem eval_contragredientDualPoly_eq {q : ℕ} (hq : 1 ≤ q) (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    (contragredientDualPoly q P).eval z = z ^ natDegree P * P.eval ((q : ℂ)⁻¹ * z⁻¹) := by
  have hq0 : ((q : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  set g := P.comp (C ((q : ℂ)⁻¹) * X)
  let invZ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have hrev := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ g
  rw [show (⅟(z⁻¹) : ℂ) = z from inv_inv z, eval₂_id, eval₂_id,
    natDegree_comp_C_mul_X hq0 P, inv_pow] at hrev
  have hmul : g.reverse.eval z * (z ^ natDegree P)⁻¹ * z ^ natDegree P = g.reverse.eval z := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), mul_one]
  rw [contragredientDualPoly, ← hmul, hrev, mul_comm]
  simp [g, eval_comp]
/-- Injectivity of $P \mapsto P^{\vee, q}$ on $\{P \in \mathbb{C}[X] : P(0) = 1\}$. -/
theorem contragredientDualPoly_injective {q : ℕ} (hq : 1 ≤ q) {P₁ P₂ : ℂ[X]}
    (h₁ : P₁.eval 0 = 1) (h₂ : P₂.eval 0 = 1)
    (heq : contragredientDualPoly q P₁ = contragredientDualPoly q P₂) : P₁ = P₂ := by
  have hq0 : ((q : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hd : natDegree P₁ = natDegree P₂ := by
    rw [← natDegree_contragredientDualPoly hq h₁, heq, natDegree_contragredientDualPoly hq h₂]
  ext k
  have hrev_k : ∀ P : ℂ[X], (P.comp (C ((q : ℂ)⁻¹) * X)).coeff k =
      (contragredientDualPoly q P).coeff (revAt (natDegree P) k) := fun P ↦ by
    rw [contragredientDualPoly, coeff_reverse, natDegree_comp_C_mul_X hq0 P, revAt_invol]
  have hgcoeff := (hrev_k P₁).trans
    ((congrArg (fun f : ℂ[X] ↦ f.coeff (revAt (natDegree P₁) k)) heq).trans (hd ▸ (hrev_k P₂).symm))
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff] at hgcoeff
  exact mul_left_cancel₀ (pow_ne_zero k hq0) hgcoeff
/-- The trivial local Euler factor $1$ is $q$-unitary root-bounded for every $q$. -/
theorem isUnitaryRootBounded_trivial (q : ℕ) (n : ℕ) :
    IsUnitaryRootBounded q (LocalEulerFactor.trivial n) := fun _ hz ↦ by
  rw [IsRoot.def, LocalEulerFactor.trivial_poly, eval_one] at hz
  exact absurd hz one_ne_zero
/-- Any Satake factor with $\lvert \alpha_i \rvert^2 < q$ is $q$-unitary root-bounded. -/
theorem isUnitaryRootBounded_ofSatake_of_norm_sq_lt {q n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ ^ 2 < (q : ℝ)) :
    IsUnitaryRootBounded q (LocalEulerFactor.ofSatake α) := by
  intro z hz
  rw [IsRoot.def, LocalEulerFactor.ofSatake_poly, ← IsRoot.def] at hz
  obtain ⟨i, hi⟩ := (isRoot_satakeEulerPoly_iff α z).mp hz
  have hprod : ‖α i‖ ^ 2 * ‖z‖ ^ 2 = 1 := by rw [← mul_pow, ← norm_mul, hi, norm_one, one_pow]
  exact hprod.symm.trans_lt (mul_lt_mul_of_pos_right (hα i)
    (sq_pos_of_pos (norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hi))))
/-- Tempered Satake factors ($\lvert \alpha_i \rvert \le 1$) are $q$-unitary bounded ($q \ge 2$). -/
theorem isUnitaryRootBounded_ofSatake_of_norm_le_one {q n : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) : IsUnitaryRootBounded q (LocalEulerFactor.ofSatake α) :=
  isUnitaryRootBounded_ofSatake_of_norm_sq_lt fun i ↦
    (by nlinarith [norm_nonneg (α i), hα i] : ‖α i‖ ^ 2 ≤ 1).trans_lt
      (by exact_mod_cast (by omega : 1 < q))
/-- Producer: `gl2RamifiedSteinbergFactor` is $q$-unitary bounded for all $q \ge 2$. -/
theorem isUnitaryBounded_gl2RamifiedSteinbergFactor {q : ℕ} (hq : 2 ≤ q) :
    LocalGammaEpsilonFactor.IsUnitaryBounded q gl2RamifiedSteinbergFactor := by
  have hst : gl2RamifiedSteinbergFactor.direct.poly = 1 - C ((2 : ℂ)⁻¹) * X :=
    LocalEulerFactor.mkPoly_poly (by simp)
      ((degree_one_sub_linear_le ((2 : ℂ)⁻¹)).trans (by norm_cast))
  have hdir : IsUnitaryRootBounded q gl2RamifiedSteinbergFactor.direct := fun z hz ↦ by
    rw [IsRoot.def, hst] at hz
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hz
    have hz2 : z = 2 := by linear_combination 2 * (sub_eq_zero.mp hz).symm
    rw [hz2, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  exact ⟨hdir, hdir⟩
/-- Producer: `gl3UnitaryGammaEpsilonFactor` is $q$-unitary bounded for all $q \ge 2$. -/
theorem isUnitaryBounded_gl3UnitaryGammaEpsilonFactor {q : ℕ} (hq : 2 ≤ q) :
    LocalGammaEpsilonFactor.IsUnitaryBounded q gl3UnitaryGammaEpsilonFactor := by
  have hα : ∀ i : Fin 3, ‖(![1, Complex.I, -Complex.I] : Fin 3 → ℂ) i‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · simp
    · simp
    · simp
  refine ⟨isUnitaryRootBounded_ofSatake_of_norm_le_one hq hα,
    isUnitaryRootBounded_ofSatake_of_norm_le_one hq fun i ↦ ?_⟩
  rw [RingHomIsometric.norm_map]
  exact hα i
/-- Two polynomials in $\mathbb{C}[X]$ (not both zero) without a common complex root are coprime. -/
theorem isCoprime_of_no_common_root {A B : ℂ[X]} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hroot : ∀ z : ℂ, ¬ (A.IsRoot z ∧ B.IsRoot z)) : IsCoprime A B := by
  by_contra hncop
  have hne : EuclideanDomain.gcd A B ≠ 0 := fun hg0 ↦
    hAB.elim (fun hA ↦ hA (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1)
      (fun hB ↦ hB (EuclideanDomain.gcd_eq_zero_iff.mp hg0).2)
  obtain ⟨z, hz⟩ := Complex.exists_root
    (degree_pos_of_ne_zero_of_nonunit hne (mt EuclideanDomain.gcd_isUnit_iff.mp hncop))
  obtain ⟨⟨kA, hkA⟩, ⟨kB, hkB⟩⟩ := EuclideanDomain.gcd_dvd A B
  exact hroot z ⟨by rw [IsRoot.def, hkA, eval_mul, hz.eq_zero, zero_mul],
    by rw [IsRoot.def, hkB, eval_mul, hz.eq_zero, zero_mul]⟩
/-- Under $q$-unitary boundedness ($q \ge 2$), $L$ and $\widetilde{L}^{\vee, q}$ are coprime. -/
theorem isCoprime_poly_contragredientDualPoly {q n : ℕ} (hq : 2 ≤ q)
    {L L' : LocalEulerFactor n} (hL : IsUnitaryRootBounded q L)
    (hL' : IsUnitaryRootBounded q L') : IsCoprime L.poly (contragredientDualPoly q L'.poly) := by
  refine isCoprime_of_no_common_root (Or.inl L.poly_ne_zero) fun z ⟨hz1, hz2⟩ ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ absurd (h0 ▸ hz1) (by simp [IsRoot.def, L.eval_zero])
  have hrev := eval_contragredientDualPoly_eq (by omega : 1 ≤ q) L'.poly hz0
  rw [hz2.eq_zero] at hrev
  have hbound2 := hL' _ ((mul_eq_zero.mp hrev.symm).resolve_left (pow_ne_zero _ hz0))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hzpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_mul, norm_inv, norm_inv, Complex.norm_natCast] at hbound2
  have hprod : ((q : ℝ) * ‖z‖ ^ 2) * ((q : ℝ) * ((q : ℝ)⁻¹ * ‖z‖⁻¹) ^ 2) = 1 := by
    field_simp [hqpos.ne', hzpos.ne']
  nlinarith [hL z hz1, mul_pos hqpos (sq_pos_of_pos hzpos)]
/-- Mutual divisibility in $\mathbb{C}[X]$ with $P_1(0) = P_2(0) = 1$ forces $P_1 = P_2$. -/
theorem eq_of_dvd_of_dvd_of_eval_zero_eq_one {P₁ P₂ : ℂ[X]}
    (h10 : P₁.eval 0 = 1) (h20 : P₂.eval 0 = 1) (h12 : P₁ ∣ P₂) (h21 : P₂ ∣ P₁) : P₁ = P₂ := by
  have hP1ne : P₁ ≠ 0 := fun h ↦ absurd (h ▸ h10) (by simp)
  rcases h12 with ⟨u, rfl⟩
  rcases h21 with ⟨v, hv⟩
  have huv1 : u * v = 1 := mul_left_cancel₀ hP1ne (by rw [← mul_assoc, ← hv, mul_one])
  have huC : u = C (u.coeff 0) :=
    eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one v huv1))
  rw [eval_mul, h10, one_mul, ← coeff_zero_eq_eval_zero] at h20
  rw [huC, h20, C_1, mul_one]
private lemma not_lt_of_X_pow_mul_eq {A B : ℂ[X]} {e₁ e₂ : ℕ} (hA0 : A.eval 0 ≠ 0)
    (heq : X ^ e₁ * A = X ^ e₂ * B) : ¬ e₁ < e₂ := fun hlt ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [Nat.add_assoc e₁ k 1, pow_add X e₁ (k + 1), mul_assoc] at heq
  have hev := congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero e₁ X_ne_zero) heq)
  rw [eval_mul, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero k), zero_mul] at hev
  exact hA0 hev
private lemma dvd_of_coprime_scalar_eq {P₁ P₂ R₁ R₂ : ℂ[X]} {c₁ c₂ : ℂ} (hc₂ : c₂ ≠ 0)
    (hcop : IsCoprime P₁ R₁) (hpoly : C c₂ * P₂ * R₁ = C c₁ * P₁ * R₂) : P₁ ∣ P₂ := by
  have hdvd : P₁ ∣ (C c₂ * P₂) * R₁ := ⟨C c₁ * R₂, by linear_combination hpoly⟩
  obtain ⟨w, hw⟩ := hcop.dvd_of_dvd_mul_right hdvd
  refine ⟨C c₂⁻¹ * w, ?_⟩
  calc
    P₂ = C c₂⁻¹ * (C c₂ * P₂) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc₂, C_1, one_mul]
    _ = P₁ * (C c₂⁻¹ * w) := by rw [hw, mul_left_comm]
/-- **Jacquet–Shalika Single-Place Coprime Pinning Theorem**: polynomial $\gamma$-equality and
intrinsic coprimality pin $G_1 = G_2$. -/
theorem localGammaEpsilonFactor_eq_of_isCoprime {q n : ℕ} (hq : 1 ≤ q)
    {G₁ G₂ : LocalGammaEpsilonFactor n}
    (hcop₁ : IsCoprime G₁.direct.poly (contragredientDualPoly q G₁.contragredient.poly))
    (hcop₂ : IsCoprime G₂.direct.poly (contragredientDualPoly q G₂.contragredient.poly))
    (hγ : G₁.HasSameGammaFactor q G₂) : G₁ = G₂ := by
  set R₁ := contragredientDualPoly q G₁.contragredient.poly
  set R₂ := contragredientDualPoly q G₂.contragredient.poly
  set e₁ := G₁.conductorExp + natDegree G₁.contragredient.poly
  set e₂ := G₂.conductorExp + natDegree G₂.contragredient.poly
  have hR10 := eval_zero_contragredientDualPoly_ne_zero hq G₁.contragredient.eval_zero
  have hR20 := eval_zero_contragredientDualPoly_ne_zero hq G₂.contragredient.eval_zero
  have hA0 : (C G₂.rootNumber * G₂.direct.poly * R₁).eval 0 ≠ 0 := by
    simpa [G₂.direct.eval_zero] using mul_ne_zero G₂.rootNumber_ne_zero hR10
  have hB0 : (C G₁.rootNumber * G₁.direct.poly * R₂).eval 0 ≠ 0 := by
    simpa [G₁.direct.eval_zero] using mul_ne_zero G₁.rootNumber_ne_zero hR20
  have hrearr : X ^ e₂ * (C G₂.rootNumber * G₂.direct.poly * R₁) =
      X ^ e₁ * (C G₁.rootNumber * G₁.direct.poly * R₂) := by
    unfold LocalGammaEpsilonFactor.HasSameGammaFactor at hγ
    linear_combination hγ
  have hexp : e₂ = e₁ := le_antisymm
    (not_lt.mp (not_lt_of_X_pow_mul_eq hB0 hrearr.symm))
    (not_lt.mp (not_lt_of_X_pow_mul_eq hA0 hrearr))
  rw [hexp] at hrearr
  have hpoly := mul_left_cancel₀ (pow_ne_zero e₁ X_ne_zero) hrearr
  have hPeq := eq_of_dvd_of_dvd_of_eval_zero_eq_one G₁.direct.eval_zero G₂.direct.eval_zero
    (dvd_of_coprime_scalar_eq G₂.rootNumber_ne_zero hcop₁ hpoly)
    (dvd_of_coprime_scalar_eq G₁.rootNumber_ne_zero hcop₂ hpoly.symm)
  have hCR : C G₂.rootNumber * R₁ = C G₁.rootNumber * R₂ :=
    mul_left_cancel₀ G₁.direct.poly_ne_zero (by rw [← hPeq] at hpoly
                                                linear_combination hpoly)
  have hlc := congrArg leadingCoeff hCR
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
    (monic_contragredientDualPoly q G₁.contragredient.eval_zero).leadingCoeff,
    (monic_contragredientDualPoly q G₂.contragredient.eval_zero).leadingCoeff,
    mul_one, mul_one] at hlc
  have hceq : G₁.rootNumber = G₂.rootNumber := hlc.symm
  have hReq : R₁ = R₂ := mul_left_cancel₀ (C_ne_zero.mpr G₂.rootNumber_ne_zero) (hceq ▸ hCR)
  have hPtilde := contragredientDualPoly_injective hq G₁.contragredient.eval_zero
    G₂.contragredient.eval_zero hReq
  have hfeq : G₁.conductorExp = G₂.conductorExp := Nat.add_right_cancel
    (hexp.symm.trans (congrArg (G₂.conductorExp + natDegree ·) hPtilde.symm))
  exact LocalGammaEpsilonFactor.ext (LocalEulerFactor.ext hPeq) (LocalEulerFactor.ext hPtilde)
    (Units.ext hceq) hfeq
/-- **Single-Place Unitary Pinning Theorem**: under $q$-unitary boundedness ($q \ge 2$), equality of
polynomial $\gamma$-factors pins $G_1 = G_2$ identically. -/
theorem localGammaEpsilonFactor_eq_of_isUnitaryBounded {q n : ℕ} (hq : 2 ≤ q)
    {G₁ G₂ : LocalGammaEpsilonFactor n}
    (hu₁ : G₁.IsUnitaryBounded q) (hu₂ : G₂.IsUnitaryBounded q)
    (hγ : G₁.HasSameGammaFactor q G₂) : G₁ = G₂ :=
  localGammaEpsilonFactor_eq_of_isCoprime (by omega)
    (isCoprime_poly_contragredientDualPoly hq hu₁.1 hu₁.2)
    (isCoprime_poly_contragredientDualPoly hq hu₂.1 hu₂.2) hγ
/-- Global corollary for $S = \{v_0\}$: agreement outside $\{v_0\}$ and unitary $\gamma$-equality at
$v_0$ pin $F_1 = F_2$ everywhere on $V$. -/
theorem single_bad_place_pinning {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V) (v₀ : V)
    {F₁ F₂ : PartialEulerFamily V n} {G₁ G₂ : LocalGammaEpsilonFactor n}
    (hF₁ : F₁.factor v₀ = G₁.direct) (hF₂ : F₂.factor v₀ = G₂.direct)
    (hout : AgreeOutside F₁ F₂ {v₀})
    (hu₁ : G₁.IsUnitaryBounded (Q.norm v₀)) (hu₂ : G₂.IsUnitaryBounded (Q.norm v₀))
    (hγ : G₁.HasSameGammaFactor (Q.norm v₀) G₂) : F₁ = F₂ := by
  classical
  have hGeq := localGammaEpsilonFactor_eq_of_isUnitaryBounded (Q.two_le_norm v₀) hu₁ hu₂ hγ
  refine agreeOutside_empty_iff.mp (hout.shrink fun v hv ↦ ?_)
  rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp hv).1, hF₁, hF₂, hGeq]

/-! ### 5. Multi-Prime Finite Euler Product Recovery and Global Excluded-Set Independence -/

/-- Finite multi-prime Dirichlet coefficient $c_{S_0, P}(m)$ on positive $S_0$-smooth integers. -/
noncomputable def finiteEulerDirichletCoeff (S₀ : Finset ℕ) (P : ℕ → ℂ[X]) (m : ℕ) : ℂ :=
  if 1 ≤ m ∧ m.primeFactors ⊆ S₀ then ∏ p ∈ S₀, (P p).coeff (m.factorization p) else 0
/-- Untwisted global functional identity across a finite bad set $S \subseteq V$. -/
def GlobalFunctionalIdentity {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V) (S : Finset V)
    (G₁ G₂ : V → LocalGammaEpsilonFactor n) : Prop := ∀ s : ℂ,
  (∏ v ∈ S, (G₂ v).rootNumber * (Q.localScale v s) ^
      ((G₂ v).conductorExp + natDegree (G₂ v).contragredient.poly) *
    (G₂ v).direct.poly.eval (Q.localScale v s) *
    (contragredientDualPoly (Q.norm v) (G₁ v).contragredient.poly).eval (Q.localScale v s)) =
  (∏ v ∈ S, (G₁ v).rootNumber * (Q.localScale v s) ^
      ((G₁ v).conductorExp + natDegree (G₁ v).contragredient.poly) *
    (G₁ v).direct.poly.eval (Q.localScale v s) *
    (contragredientDualPoly (Q.norm v) (G₂ v).contragredient.poly).eval (Q.localScale v s))
/-- Stabilized twisted functional identity across $S$ for local twist scalars $u$. -/
def StabilizedTwistedFunctionalIdentity {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (S : Finset V) (G₁ G₂ : V → LocalGammaEpsilonFactor n) (u : V → ℂ) : Prop :=
  ∀ v ∈ S, ((G₁ v).scalarTwist (u v)).HasSameGammaFactor (Q.norm v) ((G₂ v).scalarTwist (u v))
/-- Producer: reflexivity of `GlobalFunctionalIdentity`. -/
theorem globalFunctionalIdentity_refl {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (S : Finset V) (G : V → LocalGammaEpsilonFactor n) : GlobalFunctionalIdentity Q S G G :=
  fun _ ↦ rfl
/-- Producer: any two families satisfy `GlobalFunctionalIdentity` across $\emptyset$. -/
theorem globalFunctionalIdentity_empty {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (G₁ G₂ : V → LocalGammaEpsilonFactor n) : GlobalFunctionalIdentity Q ∅ G₁ G₂ :=
  fun _ ↦ by simp
/-- Producer: reflexivity of `StabilizedTwistedFunctionalIdentity`. -/
theorem stabilizedTwistedFunctionalIdentity_refl {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (S : Finset V) (G : V → LocalGammaEpsilonFactor n) (u : V → ℂ) :
    StabilizedTwistedFunctionalIdentity Q S G G u := fun _ _ ↦ rfl
/-- Producer: any two families satisfy `StabilizedTwistedFunctionalIdentity` across $\emptyset$. -/
theorem stabilizedTwistedFunctionalIdentity_empty {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (G₁ G₂ : V → LocalGammaEpsilonFactor n) (u : V → ℂ) :
    StabilizedTwistedFunctionalIdentity Q ∅ G₁ G₂ u :=
  fun _ hv ↦ absurd hv (Finset.notMem_empty _)
/-- Prime-power recovery: at $m = p^k$ ($p \in S_0$), $c_{S_0, P}(p^k) = [X^k](P_p)$. -/
theorem finiteEulerDirichletCoeff_prime_pow {S₀ : Finset ℕ} (hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    {P : ℕ → ℂ[X]} (hP0 : ∀ p ∈ S₀, (P p).eval 0 = 1) {p : ℕ} (hp : p ∈ S₀) (k : ℕ) :
    finiteEulerDirichletCoeff S₀ P (p ^ k) = (P p).coeff k := by
  have hp_prime : Nat.Prime p := hS₀ p hp
  have hcond : 1 ≤ p ^ k ∧ (p ^ k).primeFactors ⊆ S₀ := ⟨Nat.one_le_pow k p hp_prime.pos,
    fun q hq ↦ by
      have hfac : (p ^ k).factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
      exact (hp_prime.eq_of_factorization_pos (right_ne_zero_of_mul hfac)) ▸ hp⟩
  rw [finiteEulerDirichletCoeff, ite_eq_left hcond, ← Finset.mul_prod_erase S₀ _ hp,
    Nat.factorization_pow_self hp_prime]
  suffices hother : ∏ q ∈ S₀.erase p, (P q).coeff ((p ^ k).factorization q) = 1 by
    rw [hother, mul_one]
  refine Finset.prod_eq_one fun q hq ↦ ?_
  obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq
  have hpq0 : p.factorization q = 0 :=
    Classical.byContradiction fun hne ↦ hqp (hp_prime.eq_of_factorization_pos hne).symm
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hpq0, mul_zero,
    coeff_zero_eq_eval_zero, hP0 q hqS]
private lemma natCast_pow_cpow_neg (n k : ℕ) (s : ℂ) :
    ((n ^ k : ℕ) : ℂ) ^ (-s) = ((n : ℂ) ^ (-s)) ^ k :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]) k
private lemma natCast_prod_cpow_neg {α : Type*} (A : Finset α) (f : α → ℕ) (s : ℂ) :
    ((∏ x ∈ A, f x : ℕ) : ℂ) ^ (-s) = ∏ x ∈ A, ((f x : ℕ) : ℂ) ^ (-s) := by
  classical
  exact Finset.induction_on A (by simp) fun a A ha ih ↦ by
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]
private lemma factorization_prod_attach_prime_pow {S₀ : Finset ℕ} (hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    (e : ∀ p ∈ S₀, ℕ) {q : ℕ} (hq : q ∈ S₀) :
    (∏ x ∈ S₀.attach, x.1 ^ e x.1 x.2).factorization q = e q hq := by
  rw [Nat.factorization_prod_apply fun x _ ↦ pow_ne_zero _ (hS₀ x.1 x.2).ne_zero]
  refine (Finset.sum_eq_single ⟨q, hq⟩ (fun x _ hxq ↦ ?_)
    fun hmem ↦ absurd (Finset.mem_attach S₀ ⟨q, hq⟩) hmem).trans
    (Nat.factorization_pow_self (hS₀ q hq))
  have hx0 : x.1.factorization q = 0 := Classical.byContradiction fun hpos ↦
    hxq (Subtype.ext ((hS₀ x.1 x.2).eq_of_factorization_pos hpos))
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hx0, mul_zero]
/-- Exact finite Dirichlet-polynomial expansion of a multi-prime finite Euler product. -/
theorem prod_eval_prime_cpow_eq_sum_dirichlet {S₀ : Finset ℕ} (hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    (P : ℕ → ℂ[X]) {M : ℕ} (hM : (∏ p ∈ S₀, p ^ natDegree (P p)) ≤ M) (s : ℂ) :
    (∏ p ∈ S₀, (P p).eval ((p : ℂ) ^ (-s))) =
      ∑ m ∈ Finset.Icc 1 M, finiteEulerDirichletCoeff S₀ P m * (m : ℂ) ^ (-s) := by
  set D := S₀.sup fun p ↦ natDegree (P p)
  have hdegD : ∀ p ∈ S₀, natDegree (P p) ≤ D :=
    fun p hp ↦ Finset.le_sup (f := fun q ↦ natDegree (P q)) hp
  rw [show (∏ p ∈ S₀, (P p).eval ((p : ℂ) ^ (-s))) = ∏ p ∈ S₀, ∑ k ∈ Finset.range (D + 1),
      (P p).coeff k * ((p : ℂ) ^ (-s)) ^ k from Finset.prod_congr rfl fun p hp ↦
        eval_eq_sum_range' (Nat.lt_succ_of_le (hdegD p hp)) ((p : ℂ) ^ (-s)), Finset.prod_sum]
  let idxSet := S₀.pi fun _ ↦ Finset.range (D + 1)
  let phi : (∀ p ∈ S₀, ℕ) → ℕ := fun e ↦ ∏ x ∈ S₀.attach, x.1 ^ e x.1 x.2
  have hphi_pos : ∀ e, 1 ≤ phi e := fun e ↦
    Finset.one_le_prod fun x _ ↦ Nat.one_le_pow _ _ (hS₀ x.1 x.2).pos
  have hphi_supp : ∀ e, (phi e).primeFactors ⊆ S₀ := fun e q hq ↦ by
    have hfq : (phi e).factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [Nat.factorization_prod_apply fun x _ ↦ pow_ne_zero _ (hS₀ x.1 x.2).ne_zero] at hfq
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfq
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
    exact ((hS₀ x.1 x.2).eq_of_factorization_pos (right_ne_zero_of_mul hx)) ▸ x.2
  let smallSet := idxSet.filter fun e ↦ ∀ p (hp : p ∈ S₀), e p hp ≤ natDegree (P p)
  have htrim : (∑ e ∈ idxSet, ∏ x ∈ S₀.attach, (P x.1).coeff (e x.1 x.2) *
      (((x.1 : ℂ) ^ (-s)) ^ e x.1 x.2)) = ∑ e ∈ smallSet,
        ∏ x ∈ S₀.attach, (P x.1).coeff (e x.1 x.2) * (((x.1 : ℂ) ^ (-s)) ^ e x.1 x.2) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun e he hns ↦ by
      rw [Finset.mem_filter] at hns
      push Not at hns
      obtain ⟨p, hp, hgt⟩ := hns he
      exact Finset.prod_eq_zero (Finset.mem_attach S₀ ⟨p, hp⟩)
        (by rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul])).symm
  rw [htrim]
  have hphi_le : ∀ e ∈ smallSet, phi e ≤ M := fun e he ↦
    (Finset.prod_le_prod fun x _ ↦ Nat.pow_le_pow_right (hS₀ x.1 x.2).pos
      ((Finset.mem_filter.mp he).2 x.1 x.2)).trans
      ((Finset.prod_attach S₀ fun p ↦ p ^ natDegree (P p)).le.trans hM)
  have hphi_inj : Set.InjOn phi smallSet := fun e₁ _ e₂ _ heq ↦ funext fun p ↦ funext fun hp ↦ by
    rw [← factorization_prod_attach_prime_pow hS₀ e₁ hp,
      ← factorization_prod_attach_prime_pow hS₀ e₂ hp]
    exact congrArg (fun n : ℕ ↦ n.factorization p) heq
  have hterm : ∀ e ∈ smallSet,
      (∏ x ∈ S₀.attach, (P x.1).coeff (e x.1 x.2) * (((x.1 : ℂ) ^ (-s)) ^ e x.1 x.2)) =
        finiteEulerDirichletCoeff S₀ P (phi e) * (phi e : ℂ) ^ (-s) := fun e _ ↦ by
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [finiteEulerDirichletCoeff, ite_eq_left ⟨hphi_pos e, hphi_supp e⟩, ← Finset.prod_attach S₀]
      exact Finset.prod_congr rfl fun x _ ↦ by rw [factorization_prod_attach_prime_pow hS₀ e x.2]
    · simp only [phi, natCast_prod_cpow_neg, natCast_pow_cpow_neg]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image
    (f := fun m ↦ finiteEulerDirichletCoeff S₀ P m * (m : ℂ) ^ (-s)) hphi_inj]
  refine Finset.sum_subset (fun m hm ↦ let ⟨e, he, hme⟩ := Finset.mem_image.mp hm
    hme ▸ Finset.mem_Icc.mpr ⟨hphi_pos e, hphi_le e he⟩) fun m hm hnot ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  by_cases hms : m.primeFactors ⊆ S₀
  · by_cases hdegm : ∀ p ∈ S₀, m.factorization p ≤ natDegree (P p)
    · refine False.elim (hnot (Finset.mem_image.mpr ⟨fun p _ ↦ m.factorization p,
        Finset.mem_filter.mpr ⟨Finset.mem_pi.mpr fun p hp ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((hdegm p hp).trans (hdegD p hp))), hdegm⟩, ?_⟩))
      exact (Finset.prod_attach S₀ fun p ↦ p ^ m.factorization p).trans
        (((Finset.prod_subset hms fun p _ hpnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hpnot, pow_zero]).symm).trans
          (Nat.prod_factorization_pow_eq_self (by omega)))
    · push Not at hdegm
      obtain ⟨p, hp, hgt⟩ := hdegm
      rw [finiteEulerDirichletCoeff, ite_eq_left ⟨hm1, hms⟩,
        Finset.prod_eq_zero hp (coeff_eq_zero_of_natDegree_lt hgt), zero_mul]
  · rw [finiteEulerDirichletCoeff, ite_eq_right (not_and_of_not_right _ hms), zero_mul]
/-- Asymptotic coefficient uniqueness for finite Dirichlet polynomials at integers $k \ge K_0$. -/
theorem dirichlet_poly_coeff_unique_of_nat_tail {M K₀ : ℕ} {a b : ℕ → ℂ}
    (heq : ∀ k : ℕ, K₀ ≤ k →
      (∑ m ∈ Finset.Icc 1 M, a m * (m : ℂ) ^ (-(k : ℂ))) =
        ∑ m ∈ Finset.Icc 1 M, b m * (m : ℂ) ^ (-(k : ℂ))) :
    ∀ m ∈ Finset.Icc 1 M, a m = b m := by
  by_contra hne
  push Not at hne
  let bad := (Finset.Icc 1 M).filter fun m ↦ a m ≠ b m
  obtain ⟨mw, hmw, hnew⟩ := hne
  have hbad_ne : bad.Nonempty := ⟨mw, Finset.mem_filter.mpr ⟨hmw, hnew⟩⟩
  set m₀ := bad.min' hbad_ne
  obtain ⟨hm₀_Icc, hm₀_ne⟩ := Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)
  obtain ⟨hm₀_ge, _⟩ := Finset.mem_Icc.mp hm₀_Icc
  have hless_eq : ∀ m ∈ Finset.Icc 1 M, m < m₀ → a m = b m := fun m hm hlt ↦
    Classical.byContradiction fun hne_m ↦
      not_le_of_gt hlt (Finset.min'_le bad m (Finset.mem_filter.mpr ⟨hm, hne_m⟩))
  let d : ℕ → ℂ := fun m ↦ a m - b m
  let tail := Finset.Icc (m₀ + 1) M
  let Csum : ℝ := ∑ m ∈ tail, ‖d m‖
  let r : ℝ := (m₀ : ℝ) / ((m₀ : ℝ) + 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hbound : ∀ k : ℕ, K₀ ≤ k → ‖d m₀‖ ≤ Csum * r ^ k := fun k hk ↦ by
    have hsum0 : ∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(k : ℂ)) = 0 := by
      simpa [d, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using heq k hk
    rw [← Finset.add_sum_erase _ _ hm₀_Icc] at hsum0
    have htail_sub : tail ⊆ (Finset.Icc 1 M).erase m₀ := fun m hm ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩
    have htail_eq : (∑ m ∈ (Finset.Icc 1 M).erase m₀, d m * (m : ℂ) ^ (-(k : ℂ))) =
        ∑ m ∈ tail, d m * (m : ℂ) ^ (-(k : ℂ)) :=
      (Finset.sum_subset htail_sub fun m hm hnt ↦ by
        obtain ⟨hne_m₀, hmI⟩ := Finset.mem_erase.mp hm
        have hlt : m < m₀ := lt_of_le_of_ne (not_lt.mp fun hgt ↦
          hnt (Finset.mem_Icc.mpr ⟨hgt, (Finset.mem_Icc.mp hmI).2⟩)) hne_m₀
        simp [d, hless_eq m hmI hlt]).symm
    rw [htail_eq] at hsum0
    have hm0k : (m₀ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
    have hpow_inv : ∀ n : ℕ, (n : ℂ) ^ (-(k : ℂ)) = ((n : ℂ) ^ k)⁻¹ :=
      fun n ↦ by rw [Complex.cpow_neg, Complex.cpow_natCast]
    have hiso : d m₀ = - ∑ m ∈ tail, d m * ((m₀ : ℂ) / (m : ℂ)) ^ k := by
      have hmul := congrArg (fun z : ℂ ↦ z * (m₀ : ℂ) ^ k) (eq_neg_of_add_eq_zero_left hsum0)
      change d m₀ * (m₀ : ℂ) ^ (-(k : ℂ)) * (m₀ : ℂ) ^ k = _ at hmul
      rw [hpow_inv m₀, mul_assoc, inv_mul_cancel₀ hm0k, mul_one, neg_mul, Finset.sum_mul] at hmul
      refine hmul.trans (congrArg Neg.neg (Finset.sum_congr rfl fun m _ ↦ ?_))
      rw [hpow_inv m, div_pow, div_eq_mul_inv, mul_assoc, mul_comm ((m : ℂ) ^ k)⁻¹]
    rw [hiso, norm_neg]
    refine (norm_sum_le tail _).trans ((Finset.sum_le_sum fun m hm ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left
      (Nat.cast_nonneg m₀) (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hm).1)) k)
      (norm_nonneg _)
  have htend : Tendsto (fun n : ℕ ↦ Csum * r ^ (n + K₀)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_add_atTop_nat K₀)).const_mul Csum
  exact sub_ne_zero.mpr hm₀_ne (norm_le_zero_iff.mp <|
    ge_of_tendsto htend (Eventually.of_forall fun n ↦ hbound (n + K₀) (Nat.le_add_left K₀ n)))
/-- **Multi-Prime Finite Euler Product Unique Recovery (Natural-Tail Version)**. -/
theorem multi_prime_euler_poly_unique_of_nat_tail {S₀ : Finset ℕ} (hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    {P Q : ℕ → ℂ[X]} (hP0 : ∀ p ∈ S₀, (P p).eval 0 = 1) (hQ0 : ∀ p ∈ S₀, (Q p).eval 0 = 1)
    {K₀ : ℕ} (heq : ∀ k : ℕ, K₀ ≤ k →
      (∏ p ∈ S₀, (P p).eval ((p : ℂ) ^ (-(k : ℂ)))) =
        ∏ p ∈ S₀, (Q p).eval ((p : ℂ) ^ (-(k : ℂ)))) : ∀ p ∈ S₀, P p = Q p := fun p hp ↦ by
  ext k
  set M := max (max (∏ q ∈ S₀, q ^ natDegree (P q)) (∏ q ∈ S₀, q ^ natDegree (Q q))) (p ^ k)
  have hMP : (∏ q ∈ S₀, q ^ natDegree (P q)) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMQ : (∏ q ∈ S₀, q ^ natDegree (Q q)) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hsum_eq : ∀ r : ℕ, K₀ ≤ r →
      (∑ m ∈ Finset.Icc 1 M, finiteEulerDirichletCoeff S₀ P m * (m : ℂ) ^ (-(r : ℂ))) =
        ∑ m ∈ Finset.Icc 1 M, finiteEulerDirichletCoeff S₀ Q m * (m : ℂ) ^ (-(r : ℂ)) := fun r hr ↦
    (prod_eval_prime_cpow_eq_sum_dirichlet hS₀ P hMP (r : ℂ)).symm.trans <|
      (heq r hr).trans (prod_eval_prime_cpow_eq_sum_dirichlet hS₀ Q hMQ (r : ℂ))
  have hcoeff := dirichlet_poly_coeff_unique_of_nat_tail hsum_eq (p ^ k)
    (Finset.mem_Icc.mpr ⟨Nat.one_le_pow k p (hS₀ p hp).pos, le_max_right _ _⟩)
  rwa [finiteEulerDirichletCoeff_prime_pow hS₀ hP0 hp k,
    finiteEulerDirichletCoeff_prime_pow hS₀ hQ0 hp k] at hcoeff
/-- **Multi-Prime Finite Euler Product Unique Recovery Theorem**. -/
theorem multi_prime_euler_poly_unique {S₀ : Finset ℕ} (hS₀ : ∀ p ∈ S₀, Nat.Prime p)
    {P Q : ℕ → ℂ[X]} (hP0 : ∀ p ∈ S₀, (P p).eval 0 = 1) (hQ0 : ∀ p ∈ S₀, (Q p).eval 0 = 1)
    (heq : ∀ s : ℂ,
      (∏ p ∈ S₀, (P p).eval ((p : ℂ) ^ (-s))) = ∏ p ∈ S₀, (Q p).eval ((p : ℂ) ^ (-s))) :
    ∀ p ∈ S₀, P p = Q p :=
  multi_prime_euler_poly_unique_of_nat_tail hS₀ hP0 hQ0 (K₀ := 0) fun k _ ↦ heq (k : ℂ)
private lemma poly_eval_inv_pow_tendsto {P : ℂ[X]} (hP0 : P.eval 0 = 1) {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun k : ℕ ↦ P.eval (((q : ℂ)⁻¹) ^ k)) atTop (𝓝 1) := by
  have hr : ‖(q : ℂ)⁻¹‖ < 1 := by
    simpa using inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q) : (1 : ℝ) < q)
  exact hP0 ▸ (P.continuous.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr)
private lemma finset_prod_tendsto_one {α : Type*} (A : Finset α) {f : α → ℕ → ℂ}
    (hf : ∀ x ∈ A, Tendsto (f x) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ ↦ ∏ x ∈ A, f x k) atTop (𝓝 1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    simpa [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a A)).mul
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
private lemma not_lt_conductor_of_tendsto {C₁ C₂ : ℂ} (hC₁ : C₁ ≠ 0) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    {u w : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 1)) (hw : Tendsto w atTop (𝓝 1))
    (heq : ∀ k : ℕ, C₁ * ((N₁ : ℂ)⁻¹) ^ k * u k = C₂ * ((N₂ : ℂ)⁻¹) ^ k * w k) : ¬ N₁ < N₂ := by
  intro hlt
  have hN1c : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℝ := (N₁ : ℝ) / (N₂ : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 :=
    (div_lt_one (by exact_mod_cast (by omega : 0 < N₂))).mpr (by exact_mod_cast hlt)
  have hlim : Tendsto (fun k : ℕ ↦ ‖C₂‖ * r ^ k * ‖w k‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ‖C₂‖).mul hw.norm
  have hlimL : Tendsto (fun k : ℕ ↦ ‖C₁‖ * ‖u k‖) atTop (𝓝 ‖C₁‖) := by
    simpa [mul_one] using hu.norm.const_mul ‖C₁‖
  have hfun_eq : (fun k : ℕ ↦ ‖C₁‖ * ‖u k‖) = fun k : ℕ ↦ ‖C₂‖ * r ^ k * ‖w k‖ := funext fun k ↦ by
    have hk := congrArg (fun z : ℂ ↦ ‖z * (N₁ : ℂ) ^ k‖) (heq k)
    have hL : C₁ * ((N₁ : ℂ)⁻¹) ^ k * u k * (N₁ : ℂ) ^ k = C₁ * u k := by
      rw [mul_right_comm _ (u k), mul_assoc C₁, ← mul_pow, inv_mul_cancel₀ hN1c, one_pow, mul_one]
    have hR : C₂ * ((N₂ : ℂ)⁻¹) ^ k * w k * (N₁ : ℂ) ^ k =
        C₂ * ((N₁ : ℂ) / (N₂ : ℂ)) ^ k * w k := by
      rw [div_eq_mul_inv, mul_pow, mul_comm ((N₁ : ℂ) ^ k)]
      ring
    change ‖C₁ * ((N₁ : ℂ)⁻¹) ^ k * u k * (N₁ : ℂ) ^ k‖ =
      ‖C₂ * ((N₂ : ℂ)⁻¹) ^ k * w k * (N₁ : ℂ) ^ k‖ at hk
    rw [hL, hR, norm_mul, norm_mul, norm_mul, norm_pow, norm_div,
      Complex.norm_natCast, Complex.norm_natCast] at hk
    exact hk
  exact norm_ne_zero_iff.mpr hC₁ (tendsto_nhds_unique (hfun_eq ▸ hlimL) hlim)
private lemma asymptotic_conductor_and_const_eq {C₁ C₂ : ℂ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {u w : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝 1)) (hw : Tendsto w atTop (𝓝 1))
    (heq : ∀ k : ℕ, C₁ * ((N₁ : ℂ)⁻¹) ^ k * u k = C₂ * ((N₂ : ℂ)⁻¹) ^ k * w k) :
    N₁ = N₂ ∧ C₁ = C₂ := by
  have hNeq : N₁ = N₂ := le_antisymm
    (not_lt.mp (not_lt_conductor_of_tendsto hC₂ hN₂ hw hu fun k ↦ (heq k).symm))
    (not_lt.mp (not_lt_conductor_of_tendsto hC₁ hN₁ hu hw heq))
  refine ⟨hNeq, ?_⟩
  subst hNeq
  have hN1c : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcanc : (fun k : ℕ ↦ C₁ * u k) = fun k : ℕ ↦ C₂ * w k := funext fun k ↦ by
    have hk := congrArg (fun z : ℂ ↦ z * (N₁ : ℂ) ^ k) (heq k)
    change C₁ * ((N₁ : ℂ)⁻¹) ^ k * u k * (N₁ : ℂ) ^ k =
      C₂ * ((N₁ : ℂ)⁻¹) ^ k * w k * (N₁ : ℂ) ^ k at hk
    rwa [mul_right_comm _ (u k), mul_assoc C₁, ← mul_pow, inv_mul_cancel₀ hN1c, one_pow, mul_one,
      mul_right_comm _ (w k), mul_assoc C₂, ← mul_pow, inv_mul_cancel₀ hN1c, one_pow, mul_one] at hk
  have ht1 : Tendsto (fun k : ℕ ↦ C₁ * u k) atTop (𝓝 C₁) := by simpa [mul_one] using hu.const_mul C₁
  have ht2 : Tendsto (fun k : ℕ ↦ C₂ * w k) atTop (𝓝 C₂) := by simpa [mul_one] using hw.const_mul C₂
  exact tendsto_nhds_unique (hcanc ▸ ht1) ht2
/-- **Untwisted Multi-Prime Excluded-Set Independence Theorem**. -/
theorem untwisted_excluded_set_independence {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (S : Finset V) {G₁ G₂ : V → LocalGammaEpsilonFactor n}
    (hprime : ∀ v ∈ S, Nat.Prime (Q.norm v)) (hinj : Set.InjOn Q.norm S)
    (hu₁ : ∀ v ∈ S, (G₁ v).IsUnitaryBounded (Q.norm v))
    (hu₂ : ∀ v ∈ S, (G₂ v).IsUnitaryBounded (Q.norm v))
    (hdir_out : AgreeOutside ⟨fun v ↦ (G₁ v).direct⟩ ⟨fun v ↦ (G₂ v).direct⟩ S)
    (hcon_out : AgreeOutside ⟨fun v ↦ (G₁ v).contragredient⟩ ⟨fun v ↦ (G₂ v).contragredient⟩ S)
    (hFE : GlobalFunctionalIdentity Q S G₁ G₂) :
    (∀ v ∈ S, (G₁ v).direct = (G₂ v).direct ∧ (G₁ v).contragredient = (G₂ v).contragredient ∧
      (G₁ v).conductorExp = (G₂ v).conductorExp) ∧
    (⟨fun v ↦ (G₁ v).direct⟩ : PartialEulerFamily V n) = ⟨fun v ↦ (G₂ v).direct⟩ ∧
    (⟨fun v ↦ (G₁ v).contragredient⟩ : PartialEulerFamily V n) =
      ⟨fun v ↦ (G₂ v).contragredient⟩ := by
  classical
  let R₁ : V → ℂ[X] := fun v ↦ contragredientDualPoly (Q.norm v) (G₁ v).contragredient.poly
  let R₂ : V → ℂ[X] := fun v ↦ contragredientDualPoly (Q.norm v) (G₂ v).contragredient.poly
  let e₁ : V → ℕ := fun v ↦ (G₁ v).conductorExp + natDegree (G₁ v).contragredient.poly
  let e₂ : V → ℕ := fun v ↦ (G₂ v).conductorExp + natDegree (G₂ v).contragredient.poly
  have hR10 : ∀ v : V, (R₁ v).eval 0 ≠ 0 := fun v ↦
    eval_zero_contragredientDualPoly_ne_zero (Q.one_lt_norm v).le (G₁ v).contragredient.eval_zero
  have hR20 : ∀ v : V, (R₂ v).eval 0 ≠ 0 := fun v ↦
    eval_zero_contragredientDualPoly_ne_zero (Q.one_lt_norm v).le (G₂ v).contragredient.eval_zero
  let U : V → ℂ[X] := fun v ↦ C ((R₁ v).eval 0)⁻¹ * (G₂ v).direct.poly * R₁ v
  let W : V → ℂ[X] := fun v ↦ C ((R₂ v).eval 0)⁻¹ * (G₁ v).direct.poly * R₂ v
  have hU0 : ∀ v : V, (U v).eval 0 = 1 := fun v ↦ by
    simp only [U, eval_mul, eval_C, (G₂ v).direct.eval_zero, mul_one, inv_mul_cancel₀ (hR10 v)]
  have hW0 : ∀ v : V, (W v).eval 0 = 1 := fun v ↦ by
    simp only [W, eval_mul, eval_C, (G₁ v).direct.eval_zero, mul_one, inv_mul_cancel₀ (hR20 v)]
  let CL : ℂ := ∏ v ∈ S, (G₂ v).rootNumber * (R₁ v).eval 0
  let CR : ℂ := ∏ v ∈ S, (G₁ v).rootNumber * (R₂ v).eval 0
  let NL : ℕ := ∏ v ∈ S, Q.norm v ^ e₂ v
  let NR : ℕ := ∏ v ∈ S, Q.norm v ^ e₁ v
  have hCL : CL ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦
    mul_ne_zero (G₂ v).rootNumber_ne_zero (hR10 v)
  have hCR : CR ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦
    mul_ne_zero (G₁ v).rootNumber_ne_zero (hR20 v)
  have hNL : 1 ≤ NL := Finset.one_le_prod fun v _ ↦ Nat.one_le_pow _ _ (Q.norm_pos v)
  have hNR : 1 ≤ NR := Finset.one_le_prod fun v _ ↦ Nat.one_le_pow _ _ (Q.norm_pos v)
  have hFE_factored : ∀ s : ℂ, CL * (NL : ℂ) ^ (-s) * (∏ v ∈ S, (U v).eval (Q.localScale v s)) =
      CR * (NR : ℂ) ^ (-s) * (∏ v ∈ S, (W v).eval (Q.localScale v s)) := fun s ↦ by
    have hpowS : ∀ e : V → ℕ, ((∏ v ∈ S, Q.norm v ^ e v : ℕ) : ℂ) ^ (-s) =
        ∏ v ∈ S, (Q.localScale v s) ^ e v := fun e ↦ by
      simp only [natCast_prod_cpow_neg, natCast_pow_cpow_neg, PlaceNormAssignment.localScale_apply]
    rw [show (NL : ℂ) ^ (-s) = _ from hpowS e₂, show (NR : ℂ) ^ (-s) = _ from hpowS e₁]
    simp only [CL, CR, ← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun v _ ↦ ?_).trans ((hFE s).trans
      (Finset.prod_congr rfl fun v _ ↦ ?_))
    · simp only [U, e₂, eval_mul, eval_C]
      linear_combination (G₂ v).rootNumber * (Q.localScale v s) ^ e₂ v *
        (G₂ v).direct.poly.eval (Q.localScale v s) * (R₁ v).eval (Q.localScale v s) *
        mul_inv_cancel₀ (hR10 v)
    · simp only [W, e₁, eval_mul, eval_C]
      linear_combination -(G₁ v).rootNumber * (Q.localScale v s) ^ e₁ v *
        (G₁ v).direct.poly.eval (Q.localScale v s) * (R₂ v).eval (Q.localScale v s) *
        mul_inv_cancel₀ (hR20 v)
  have hnat_eq : ∀ k : ℕ, CL * ((NL : ℂ)⁻¹) ^ k *
      (∏ v ∈ S, (U v).eval (((Q.norm v : ℂ)⁻¹) ^ k)) =
        CR * ((NR : ℂ)⁻¹) ^ k * (∏ v ∈ S, (W v).eval (((Q.norm v : ℂ)⁻¹) ^ k)) := fun k ↦ by
    have hpow : ∀ m : ℕ, (m : ℂ) ^ (-(k : ℂ)) = ((m : ℂ)⁻¹) ^ k :=
      fun m ↦ by rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
    simpa [PlaceNormAssignment.localScale_apply, hpow] using hFE_factored (k : ℂ)
  obtain ⟨hN_eq, hC_eq⟩ := asymptotic_conductor_and_const_eq hCL hCR hNL hNR
    (finset_prod_tendsto_one S fun v _ ↦ poly_eval_inv_pow_tendsto (hU0 v) (Q.two_le_norm v))
    (finset_prod_tendsto_one S fun v _ ↦ poly_eval_inv_pow_tendsto (hW0 v) (Q.two_le_norm v))
    hnat_eq
  have hUW_prod : ∀ s : ℂ, (∏ v ∈ S, (U v).eval ((Q.norm v : ℂ) ^ (-s))) =
      ∏ v ∈ S, (W v).eval ((Q.norm v : ℂ) ^ (-s)) := fun s ↦ by
    have hs := hFE_factored s
    rw [← hN_eq, ← hC_eq] at hs
    exact mul_left_cancel₀ (mul_ne_zero hCL <| mt (Complex.cpow_eq_zero_iff (NL : ℂ) (-s)).mp
      fun h ↦ Nat.cast_ne_zero.mpr (by omega) h.1) hs
  let S₀ : Finset ℕ := S.image Q.norm
  have hS₀_prime : ∀ p ∈ S₀, Nat.Prime p := fun _ hp ↦
    let ⟨v, hv, heq⟩ := Finset.mem_image.mp hp
    heq ▸ hprime v hv
  let liftS (F : V → ℂ[X]) (p : ℕ) : ℂ[X] := ∏ w ∈ S.filter (fun w ↦ Q.norm w = p), F w
  have hfilt : ∀ v ∈ S, S.filter (fun w ↦ Q.norm w = Q.norm v) = {v} := fun v hv ↦
    Finset.ext fun w ↦ by
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hw, hq⟩ ↦ hinj hw hv hq, fun h ↦ h.symm ▸ ⟨hv, rfl⟩⟩
  have hlift_at : ∀ (F : V → ℂ[X]), ∀ v ∈ S, liftS F (Q.norm v) = F v :=
    fun F v hv ↦ by simp [liftS, hfilt v hv]
  have hlift0 : ∀ (F : V → ℂ[X]), (∀ v, (F v).eval 0 = 1) → ∀ p ∈ S₀, (liftS F p).eval 0 = 1 :=
    fun F hF0 _ hp ↦ let ⟨v, hv, heq⟩ := Finset.mem_image.mp hp
      heq ▸ (hlift_at F v hv).symm ▸ hF0 v
  have hPUW := multi_prime_euler_poly_unique hS₀_prime (hlift0 U hU0) (hlift0 W hW0) fun s ↦ by
    rw [Finset.prod_image hinj, Finset.prod_image hinj]
    exact (Finset.prod_congr rfl fun v hv ↦ by rw [hlift_at U v hv]).trans
      ((hUW_prod s).trans (Finset.prod_congr rfl fun v hv ↦ by rw [hlift_at W v hv]))
  have hbad : ∀ v ∈ S, (G₁ v).direct = (G₂ v).direct ∧
      (G₁ v).contragredient = (G₂ v).contragredient ∧
      (G₁ v).conductorExp = (G₂ v).conductorExp := by
    intro v hv
    have hUWeq : U v = W v := by
      have hp := hPUW (Q.norm v) (Finset.mem_image_of_mem Q.norm hv)
      rwa [hlift_at U v hv, hlift_at W v hv] at hp
    have hexp_v : e₂ v = e₁ v := by
      have hfacL : ∀ w ∈ S, Q.norm w ^ e₂ w ≠ 0 := fun w _ ↦ pow_ne_zero _ (Q.norm_pos w).ne'
      have hfacR : ∀ w ∈ S, Q.norm w ^ e₁ w ≠ 0 := fun w _ ↦ pow_ne_zero _ (Q.norm_pos w).ne'
      have hfv := congrArg (fun m : ℕ ↦ m.factorization (Q.norm v)) hN_eq
      dsimp only [NL, NR] at hfv
      rw [Nat.factorization_prod_apply hfacL, Nat.factorization_prod_apply hfacR] at hfv
      have hsum : ∀ e : V → ℕ, (∑ w ∈ S, (Q.norm w ^ e w).factorization (Q.norm v)) = e v :=
        fun e ↦ (Finset.sum_eq_single v (fun w hw hwv ↦ by
          have h0 : (Q.norm w).factorization (Q.norm v) = 0 := Classical.byContradiction
            fun hpos ↦ hwv (hinj hw hv ((hprime w hw).eq_of_factorization_pos hpos))
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h0, mul_zero])
          fun hnv ↦ absurd hv hnv).trans (Nat.factorization_pow_self (hprime v hv))
      rwa [hsum, hsum] at hfv
    let G₁' : LocalGammaEpsilonFactor n := ⟨(G₁ v).direct, (G₁ v).contragredient,
      Units.mk0 ((R₂ v).eval 0)⁻¹ (inv_ne_zero (hR20 v)), (G₁ v).conductorExp⟩
    let G₂' : LocalGammaEpsilonFactor n := ⟨(G₂ v).direct, (G₂ v).contragredient,
      Units.mk0 ((R₁ v).eval 0)⁻¹ (inv_ne_zero (hR10 v)), (G₂ v).conductorExp⟩
    have hsame' : G₁'.HasSameGammaFactor (Q.norm v) G₂' := by
      unfold LocalGammaEpsilonFactor.HasSameGammaFactor
      dsimp only [G₁', G₂', LocalGammaEpsilonFactor.rootNumber]
      rw [Units.val_mk0, Units.val_mk0]
      change C ((R₁ v).eval 0)⁻¹ * X ^ e₂ v * (G₂ v).direct.poly * R₁ v =
        C ((R₂ v).eval 0)⁻¹ * X ^ e₁ v * (G₁ v).direct.poly * R₂ v
      have hm := congrArg (fun f : ℂ[X] ↦ X ^ e₁ v * f) hUWeq
      dsimp only [U, W] at hm
      rw [hexp_v]
      linear_combination hm
    have hGeq' := localGammaEpsilonFactor_eq_of_isUnitaryBounded (G₁ := G₁') (G₂ := G₂')
      (Q.two_le_norm v) ⟨(hu₁ v hv).1, (hu₁ v hv).2⟩ ⟨(hu₂ v hv).1, (hu₂ v hv).2⟩ hsame'
    exact ⟨show G₁'.direct = G₂'.direct from congrArg LocalGammaEpsilonFactor.direct hGeq',
      show G₁'.contragredient = G₂'.contragredient from
        congrArg LocalGammaEpsilonFactor.contragredient hGeq',
      show G₁'.conductorExp = G₂'.conductorExp from
        congrArg LocalGammaEpsilonFactor.conductorExp hGeq'⟩
  exact ⟨hbad,
    agreeOutside_empty_iff.mp (hdir_out.shrink fun v hv ↦ (hbad v (Finset.mem_sdiff.mp hv).1).1),
    agreeOutside_empty_iff.mp (hcon_out.shrink fun v hv ↦ (hbad v (Finset.mem_sdiff.mp hv).1).2.1)⟩
/-- Unconditional specialization of untwisted excluded-set independence to `Nat.Primes`. -/
theorem ratPrimes_excluded_set_independence {n : ℕ} (S : Finset Nat.Primes)
    {G₁ G₂ : Nat.Primes → LocalGammaEpsilonFactor n}
    (hu₁ : ∀ p ∈ S, (G₁ p).IsUnitaryBounded (ratPrimeNormAssignment.norm p))
    (hu₂ : ∀ p ∈ S, (G₂ p).IsUnitaryBounded (ratPrimeNormAssignment.norm p))
    (hdir_out : AgreeOutside ⟨fun p ↦ (G₁ p).direct⟩ ⟨fun p ↦ (G₂ p).direct⟩ S)
    (hcon_out : AgreeOutside ⟨fun p ↦ (G₁ p).contragredient⟩ ⟨fun p ↦ (G₂ p).contragredient⟩ S)
    (hFE : GlobalFunctionalIdentity ratPrimeNormAssignment S G₁ G₂) :
    (⟨fun p ↦ (G₁ p).direct⟩ : PartialEulerFamily Nat.Primes n) = ⟨fun p ↦ (G₂ p).direct⟩ ∧
    (⟨fun p ↦ (G₁ p).contragredient⟩ : PartialEulerFamily Nat.Primes n) =
      ⟨fun p ↦ (G₂ p).contragredient⟩ := by
  obtain ⟨_, hd, hc⟩ := untwisted_excluded_set_independence ratPrimeNormAssignment S
    (fun p _ ↦ by simpa using p.prop)
    (fun p₁ _ p₂ _ h ↦ Subtype.ext (by simpa using h)) hu₁ hu₂ hdir_out hcon_out hFE
  exact ⟨hd, hc⟩
/-- Unramified scalar twist $L \mapsto u \cdot L$ is injective whenever $u \ne 0$. -/
theorem scalarTwist_injective {n : ℕ} {u : ℂ} (hu : u ≠ 0) {L₁ L₂ : LocalEulerFactor n}
    (heq : L₁.scalarTwist u = L₂.scalarTwist u) : L₁ = L₂ := by
  ext k
  have hc := congrArg (fun L : LocalEulerFactor n ↦ L.poly.coeff k) heq
  rw [LocalEulerFactor.scalarTwist_poly, LocalEulerFactor.scalarTwist_poly,
    comp_C_mul_X_coeff, comp_C_mul_X_coeff] at hc
  exact mul_left_cancel₀ (pow_ne_zero k hu) hc
private lemma isUnitaryRootBounded_scalarTwist {q n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {L : LocalEulerFactor n} (hL : IsUnitaryRootBounded q L) :
    IsUnitaryRootBounded q (L.scalarTwist u) := by
  intro z hz
  rw [IsRoot.def, LocalEulerFactor.scalarTwist_poly, eval_comp, eval_mul, eval_C, eval_X] at hz
  have hb := hL (u * z) hz
  rwa [norm_mul, hu, one_mul] at hb
private lemma scalarTwist_direct {n : ℕ} (u : ℂ) (G : LocalGammaEpsilonFactor n) :
    (G.scalarTwist u).direct = G.direct.scalarTwist u := rfl
private lemma scalarTwist_contragredient {n : ℕ} (u : ℂ) (G : LocalGammaEpsilonFactor n) :
    (G.scalarTwist u).contragredient = G.contragredient.scalarTwist (starRingEnd ℂ u) := rfl
private lemma scalarTwist_rootUnit {n : ℕ} (u : ℂ) (G : LocalGammaEpsilonFactor n) :
    (G.scalarTwist u).rootUnit = G.rootUnit := rfl
private lemma scalarTwist_conductorExp {n : ℕ} (u : ℂ) (G : LocalGammaEpsilonFactor n) :
    (G.scalarTwist u).conductorExp = G.conductorExp := rfl
private lemma isUnitaryBounded_scalarTwist {q n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {G : LocalGammaEpsilonFactor n} (hG : G.IsUnitaryBounded q) :
    (G.scalarTwist u).IsUnitaryBounded q := by
  have hconj : ‖starRingEnd ℂ u‖ = 1 := by rw [RingHomIsometric.norm_map, hu]
  exact ⟨scalarTwist_direct u G ▸ isUnitaryRootBounded_scalarTwist hu hG.1,
    scalarTwist_contragredient u G ▸ isUnitaryRootBounded_scalarTwist hconj hG.2⟩
/-- **Twisted General-Place Excluded-Set Independence Theorem**. -/
theorem twisted_excluded_set_independence {V : Type*} {n : ℕ} (Q : PlaceNormAssignment V)
    (S : Finset V) {G₁ G₂ : V → LocalGammaEpsilonFactor n} {u : V → ℂ}
    (hu_norm : ∀ v ∈ S, ‖u v‖ = 1)
    (hu₁ : ∀ v ∈ S, (G₁ v).IsUnitaryBounded (Q.norm v))
    (hu₂ : ∀ v ∈ S, (G₂ v).IsUnitaryBounded (Q.norm v))
    (hdir_out : AgreeOutside ⟨fun v ↦ (G₁ v).direct⟩ ⟨fun v ↦ (G₂ v).direct⟩ S)
    (hcon_out : AgreeOutside ⟨fun v ↦ (G₁ v).contragredient⟩ ⟨fun v ↦ (G₂ v).contragredient⟩ S)
    (hFE : StabilizedTwistedFunctionalIdentity Q S G₁ G₂ u) :
    (∀ v ∈ S, G₁ v = G₂ v) ∧
    (⟨fun v ↦ (G₁ v).direct⟩ : PartialEulerFamily V n) = ⟨fun v ↦ (G₂ v).direct⟩ ∧
    (⟨fun v ↦ (G₁ v).contragredient⟩ : PartialEulerFamily V n) =
      ⟨fun v ↦ (G₂ v).contragredient⟩ := by
  classical
  have hGeq : ∀ v ∈ S, G₁ v = G₂ v := fun v hv ↦ by
    have hunorm : ‖u v‖ = 1 := hu_norm v hv
    have hune : u v ≠ 0 := norm_ne_zero_iff.mp (hunorm.symm ▸ one_ne_zero)
    have hcnorm : ‖starRingEnd ℂ (u v)‖ = 1 := by rw [RingHomIsometric.norm_map, hunorm]
    have hconj_ne : starRingEnd ℂ (u v) ≠ 0 := norm_ne_zero_iff.mp (hcnorm.symm ▸ one_ne_zero)
    have htw_eq := localGammaEpsilonFactor_eq_of_isUnitaryBounded (Q.two_le_norm v)
      (isUnitaryBounded_scalarTwist hunorm (hu₁ v hv))
      (isUnitaryBounded_scalarTwist hunorm (hu₂ v hv)) (hFE v hv)
    have hd := congrArg LocalGammaEpsilonFactor.direct htw_eq
    rw [scalarTwist_direct, scalarTwist_direct] at hd
    have hc := congrArg LocalGammaEpsilonFactor.contragredient htw_eq
    rw [scalarTwist_contragredient, scalarTwist_contragredient] at hc
    have hr := congrArg LocalGammaEpsilonFactor.rootUnit htw_eq
    rw [scalarTwist_rootUnit, scalarTwist_rootUnit] at hr
    have hf := congrArg LocalGammaEpsilonFactor.conductorExp htw_eq
    rw [scalarTwist_conductorExp, scalarTwist_conductorExp] at hf
    exact LocalGammaEpsilonFactor.ext (scalarTwist_injective hune hd)
      (scalarTwist_injective hconj_ne hc) hr hf
  exact ⟨hGeq,
    agreeOutside_empty_iff.mp (hdir_out.shrink fun v hv ↦
      congrArg LocalGammaEpsilonFactor.direct (hGeq v (Finset.mem_sdiff.mp hv).1)),
    agreeOutside_empty_iff.mp (hcon_out.shrink fun v hv ↦
      congrArg LocalGammaEpsilonFactor.contragredient (hGeq v (Finset.mem_sdiff.mp hv).1))⟩
/-- Number-field specialization of excluded-set independence over `HeightOneSpectrum (𝓞 F)`. -/
theorem numberField_excluded_set_independence {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {G₁ G₂ : HeightOneSpectrum (𝓞 F) → LocalGammaEpsilonFactor n}
    {u : HeightOneSpectrum (𝓞 F) → ℂ} (hu_norm : ∀ v ∈ S, ‖u v‖ = 1)
    (hu₁ : ∀ v ∈ S, (G₁ v).IsUnitaryBounded ((numberFieldPrimeNormAssignment F).norm v))
    (hu₂ : ∀ v ∈ S, (G₂ v).IsUnitaryBounded ((numberFieldPrimeNormAssignment F).norm v))
    (hdir_out : AgreeOutside ⟨fun v ↦ (G₁ v).direct⟩ ⟨fun v ↦ (G₂ v).direct⟩ S)
    (hcon_out : AgreeOutside ⟨fun v ↦ (G₁ v).contragredient⟩ ⟨fun v ↦ (G₂ v).contragredient⟩ S)
    (hFE : StabilizedTwistedFunctionalIdentity (numberFieldPrimeNormAssignment F) S G₁ G₂ u) :
    (∀ v ∈ S, G₁ v = G₂ v) ∧
    (⟨fun v ↦ (G₁ v).direct⟩ : PartialEulerFamily (HeightOneSpectrum (𝓞 F)) n) =
      ⟨fun v ↦ (G₂ v).direct⟩ ∧
    (⟨fun v ↦ (G₁ v).contragredient⟩ : PartialEulerFamily (HeightOneSpectrum (𝓞 F)) n) =
      ⟨fun v ↦ (G₂ v).contragredient⟩ :=
  twisted_excluded_set_independence (numberFieldPrimeNormAssignment F) S hu_norm hu₁ hu₂
    hdir_out hcon_out hFE

/-! ### 6. Sharpness Counterexamples and Non-Trivial Cofinite Equivalence Producers -/

/-- **Sharpness I**: two unitary Satake families of exact degree $n \ge 1$ agree outside $\{v_0\}$
yet differ at $v_0$. -/
theorem exists_distinct_unitary_families_agreeOutside_singleton {V : Type*} {n : ℕ} (hn : 1 ≤ n)
    (v₀ : V) :
    ∃ F₁ F₂ : PartialEulerFamily V n, AgreeOutside F₁ F₂ {v₀} ∧
      (∀ v : V, (F₁.polyAt v).degree = (n : WithBot ℕ)) ∧
      (∀ v : V, (F₂.polyAt v).degree = (n : WithBot ℕ)) ∧
      F₁.polyAt v₀ ≠ F₂.polyAt v₀ ∧ F₁ ≠ F₂ := by
  classical
  let F₁ : PartialEulerFamily V n := ⟨fun _ ↦ LocalEulerFactor.ofSatake fun _ ↦ 1⟩
  let F₂ : PartialEulerFamily V n := ⟨fun v ↦ if v = v₀ then LocalEulerFactor.ofSatake (fun _ ↦ -1)
    else LocalEulerFactor.ofSatake (fun _ ↦ 1)⟩
  have hpoly_ne : F₁.polyAt v₀ ≠ F₂.polyAt v₀ := by
    intro heq
    have hev := congrArg (eval 1) heq
    simp only [F₁, F₂, PartialEulerFamily.polyAt_apply, ↓reduceIte, LocalEulerFactor.ofSatake_poly,
      eval_satakeEulerPoly] at hev
    have hL : (∏ _i : Fin n, (1 - (1 : ℂ) * 1)) = 0 := by
      rw [Finset.prod_const, Finset.card_fin, mul_one, sub_self, zero_pow (by omega)]
    have hR : (∏ _i : Fin n, (1 - (-1 : ℂ) * 1)) = (2 : ℂ) ^ n := by
      rw [Finset.prod_const, Finset.card_fin]
      norm_num
    rw [hL, hR] at hev
    exact pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0) hev.symm
  refine ⟨F₁, F₂, fun v hv ↦ by simp [F₁, F₂, Finset.notMem_singleton.mp hv],
    fun _ ↦ by simpa [F₁] using degree_satakeEulerPoly_eq_of_ne_zero fun _ ↦ one_ne_zero,
    fun v ↦ ?_, hpoly_ne, fun hF ↦ hpoly_ne (congrArg (fun F ↦ F.polyAt v₀) hF)⟩
  by_cases hv : v = v₀
  · simpa [F₂, hv] using degree_satakeEulerPoly_eq_of_ne_zero fun _ ↦ neg_ne_zero.mpr one_ne_zero
  · simpa [F₂, hv] using degree_satakeEulerPoly_eq_of_ne_zero fun _ ↦ one_ne_zero
/-- Non-equal cofinite Euler equivalence producer on `Nat.Primes` in rank $2$. -/
theorem cofiniteEulerEquiv_gl2_modifiedAtTwo :
    ∃ F₁ F₂ : PartialEulerFamily Nat.Primes 2, CofiniteEulerEquiv F₁ F₂ ∧ F₁ ≠ F₂ := by
  obtain ⟨F₁, F₂, hout, _, _, _, hne⟩ := exists_distinct_unitary_families_agreeOutside_singleton
    (V := Nat.Primes) (n := 2) (by omega) ⟨2, Nat.prime_two⟩
  exact ⟨F₁, F₂, ⟨{⟨2, Nat.prime_two⟩}, hout⟩, hne⟩
/-- Non-equal cofinite Euler equivalence producer on `HeightOneSpectrum (𝓞 F)`. -/
theorem cofiniteEulerEquiv_numberField_modifiedSingleton {F : Type*} [Field F] {n : ℕ}
    (hn : 1 ≤ n) (v₀ : HeightOneSpectrum (𝓞 F)) :
    ∃ F₁ F₂ : PartialEulerFamily (HeightOneSpectrum (𝓞 F)) n,
      CofiniteEulerEquiv F₁ F₂ ∧ F₁ ≠ F₂ := by
  obtain ⟨F₁, F₂, hout, _, _, _, hne⟩ :=
    exists_distinct_unitary_families_agreeOutside_singleton hn v₀
  exact ⟨F₁, F₂, ⟨{v₀}, hout⟩, hne⟩
/-- **Sharpness II(a)**: non-coprime normalized factors with $P_1 Q_2 = P_2 Q_1$, $P_1 \ne P_2$. -/
theorem exists_noncoprime_normalized_mul_eq_ne {n : ℕ} (hn : 1 ≤ n) :
    ∃ P₁ Q₁ P₂ Q₂ : LocalEulerFactor n, ¬ IsCoprime P₁.poly Q₁.poly ∧
      P₁.poly * Q₂.poly = P₂.poly * Q₁.poly ∧ P₁ ≠ P₂ := by
  have hd_m : (1 - (X : ℂ[X])).degree ≤ (n : WithBot ℕ) :=
    (by simpa using degree_one_sub_linear_le 1 : (1 - (X : ℂ[X])).degree ≤ 1).trans (mod_cast hn)
  have hd_p : (1 + (X : ℂ[X])).degree ≤ (n : WithBot ℕ) :=
    (by simpa using degree_one_sub_linear_le (-1) : (1 + (X : ℂ[X])).degree ≤ 1).trans (mod_cast hn)
  let Lminus : LocalEulerFactor n := LocalEulerFactor.mkPoly (1 - X)
  let Lplus : LocalEulerFactor n := LocalEulerFactor.mkPoly (1 + X)
  have hpm : Lminus.poly = 1 - X := LocalEulerFactor.mkPoly_poly (by simp) hd_m
  have hpp : Lplus.poly = 1 + X := LocalEulerFactor.mkPoly_poly (by simp) hd_p
  refine ⟨Lminus, Lminus, Lplus, Lplus, fun hcop ↦ ?_, mul_comm _ _, fun heq ↦ ?_⟩
  · rw [hpm, isCoprime_self, isUnit_iff_degree_eq_zero] at hcop
    have hd1 : (1 - (X : ℂ[X])).degree = 1 := by
      simpa using degree_one_sub_linear_eq (one_ne_zero : (1 : ℂ) ≠ 0)
    exact one_ne_zero (hd1 ▸ hcop)
  · have hev := congrArg (fun L : LocalEulerFactor n ↦ L.poly.eval 1) heq
    rw [hpm, hpp] at hev
    norm_num at hev
private lemma contragredientDualPoly_sq_self {q : ℕ} (hq : 2 ≤ q) {a : ℂ} (ha : a ^ 2 = 1) :
    contragredientDualPoly q ((1 - C (a * (q : ℂ)) * X) ^ 2) = (1 - C a * X) ^ 2 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha0 : a ≠ 0 := fun h ↦ absurd (h ▸ ha) (by norm_num)
  set P := (1 - C (a * (q : ℂ)) * X) ^ 2
  have hdegP : P.degree = (2 : WithBot ℕ) := by
    dsimp only [P]
    rw [sq, degree_mul, degree_one_sub_linear_eq (mul_ne_zero ha0 hq0)]
    rfl
  refine Polynomial.funext fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz
    rw [← coeff_zero_eq_eval_zero, contragredientDualPoly, coeff_zero_reverse]
    have hcomp : P.comp (C ((q : ℂ)⁻¹) * X) = (1 - C a * X) ^ 2 := by
      simp only [P, pow_comp, sub_comp, one_comp, mul_comp, C_comp, X_comp]
      exact congrArg (· ^ 2) (by rw [← mul_assoc, ← C_mul, mul_assoc, mul_inv_cancel₀ hq0, mul_one])
    have hc1 : (1 - C a * X).coeff 1 = -a := by simp [coeff_one]
    have hlc1 : (1 - C a * X).leadingCoeff = -a := by
      rwa [leadingCoeff, natDegree_eq_of_degree_eq_some (degree_one_sub_linear_eq ha0)]
    rw [hcomp, sq, leadingCoeff_mul, hlc1]
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero, sub_zero, mul_one]
    linear_combination ha
  · rw [eval_contragredientDualPoly_eq (by omega : 1 ≤ q) P hz,
      natDegree_eq_of_degree_eq_some hdegP]
    simp only [P, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have hsimp : a * (q : ℂ) * ((q : ℂ)⁻¹ * z⁻¹) = a * z⁻¹ := by
      rw [mul_assoc a, ← mul_assoc (q : ℂ), mul_inv_cancel₀ hq0, one_mul]
    rw [hsimp, ← mul_pow, mul_sub, mul_one, mul_left_comm z a z⁻¹, mul_inv_cancel₀ hz, mul_one]
    linear_combination (1 - z ^ 2) * ha
/-- **Sharpness II(b)**: two non-unitary rank-$n$ ($n \ge 2$) factors with $(c, f) = (1, 0)$ share
the same polynomial $\gamma$-factor at $q \ge 2$ yet differ. -/
theorem exists_nonUnitary_sameGammaFactor_ne {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    ∃ G₁ G₂ : LocalGammaEpsilonFactor n,
      (G₁.rootNumber, G₁.conductorExp) = (1, 0) ∧ (G₂.rootNumber, G₂.conductorExp) = (1, 0) ∧
      G₁.HasSameGammaFactor q G₂ ∧ ¬ G₁.IsUnitaryBounded q ∧
      G₁.direct ≠ G₂.direct ∧ G₁.contragredient ≠ G₂.contragredient := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ∀ a : ℂ, (LocalEulerFactor.mkPoly (n := n) ((1 - C a * X) ^ 2)).poly =
      (1 - C a * X) ^ 2 := fun a ↦ LocalEulerFactor.mkPoly_poly (by simp) <| by
    rw [sq]
    exact (degree_mul_le _ _).trans ((add_le_add (degree_one_sub_linear_le a)
      (degree_one_sub_linear_le a)).trans (mod_cast hn))
  let G₁ : LocalGammaEpsilonFactor n := ⟨LocalEulerFactor.mkPoly ((1 - C 1 * X) ^ 2),
    LocalEulerFactor.mkPoly ((1 - C (1 * (q : ℂ)) * X) ^ 2), 1, 0⟩
  let G₂ : LocalGammaEpsilonFactor n := ⟨LocalEulerFactor.mkPoly ((1 - C (-1) * X) ^ 2),
    LocalEulerFactor.mkPoly ((1 - C ((-1) * (q : ℂ)) * X) ^ 2), 1, 0⟩
  have hdeg2 : ∀ {a : ℂ}, a ≠ 0 → natDegree ((1 - C a * X) ^ 2) = 2 := fun ha ↦
    natDegree_eq_of_degree_eq_some (by rw [sq, degree_mul, degree_one_sub_linear_eq ha]
                                       rfl)
  refine ⟨G₁, G₂, rfl, rfl, ?_, ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · unfold LocalGammaEpsilonFactor.HasSameGammaFactor
    dsimp only [G₁, G₂, LocalGammaEpsilonFactor.rootNumber]
    rw [hsq 1, hsq (1 * (q : ℂ)), hsq (-1), hsq ((-1) * (q : ℂ)),
      hdeg2 (by simpa using hq0), hdeg2 (by simpa using neg_ne_zero.mpr hq0),
      contragredientDualPoly_sq_self hq (one_pow 2),
      contragredientDualPoly_sq_self hq (by norm_num : (-1 : ℂ) ^ 2 = 1)]
    ring
  · rintro ⟨_, hcon1⟩
    have hb := hcon1 ((q : ℂ)⁻¹) (by rw [IsRoot.def, hsq (1 * (q : ℂ))]
                                     simp [mul_inv_cancel₀ hq0])
    rw [norm_inv, Complex.norm_natCast] at hb
    have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [show (q : ℝ) * ((q : ℝ)⁻¹) ^ 2 = (q : ℝ)⁻¹ by field_simp [hqreal.ne']] at hb
    linarith [inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q) : (1 : ℝ) < (q : ℝ))]
  · have hev := congrArg (fun L : LocalEulerFactor n ↦ L.poly.eval 1) heq
    rw [show G₁.direct.poly = _ from hsq 1, show G₂.direct.poly = _ from hsq (-1)] at hev
    norm_num at hev
  · have hev := congrArg (fun L : LocalEulerFactor n ↦ L.poly.eval ((q : ℂ)⁻¹)) heq
    rw [show G₁.contragredient.poly = _ from hsq (1 * (q : ℂ)),
      show G₂.contragredient.poly = _ from hsq ((-1) * (q : ℂ))] at hev
    simp only [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, one_mul, neg_mul,
      mul_inv_cancel₀ hq0] at hev
    norm_num at hev

/-! ### 7. Partial-Euler Hecke Twist Injectivity -/

/-- Exact compatibility between `satakeEulerPoly` and `HeckeTwistSeparation.satakePoly`. -/
theorem satakeEulerPoly_eq_satakePoly {n : ℕ} (α : Fin n → ℂ) :
    satakeEulerPoly α = HeckeTwistSeparation.satakePoly α := rfl
/-- Partial Euler family built from a Satake tuple family $\alpha : V \to \mathbb{C}^n$. -/
noncomputable def satakePartialEulerFamily {V : Type*} {n : ℕ} (α : V → Fin n → ℂ) :
    PartialEulerFamily V n := ⟨fun v ↦ LocalEulerFactor.ofSatake (α v)⟩
/-- `CofiniteEulerEquiv` on `satakePartialEulerFamily` coincides with `CofiniteSatakeEquiv S₀`. -/
theorem cofiniteEulerEquiv_satakePartialEulerFamily_iff {V : Type*} {n : ℕ} (S₀ : Finset V)
    (α β : V → Fin n → ℂ) :
    CofiniteEulerEquiv (satakePartialEulerFamily α) (satakePartialEulerFamily β) ↔
      HeckeTwistSeparation.CofiniteSatakeEquiv S₀ α β := by
  classical
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S₀ ∪ S, Finset.subset_union_left, fun v hv ↦ ?_⟩,
    fun ⟨S, _, hS⟩ ↦ ⟨S, fun v hv ↦ LocalEulerFactor.ext ?_⟩⟩
  · have hfac := congrArg LocalEulerFactor.poly (hS v fun hvS ↦ hv (Finset.mem_union_right S₀ hvS))
    rwa [satakePartialEulerFamily, satakePartialEulerFamily, LocalEulerFactor.ofSatake_poly,
      LocalEulerFactor.ofSatake_poly, satakeEulerPoly_eq_satakePoly,
      satakeEulerPoly_eq_satakePoly] at hfac
  · dsimp only [satakePartialEulerFamily]
    rw [LocalEulerFactor.ofSatake_poly, LocalEulerFactor.ofSatake_poly,
      satakeEulerPoly_eq_satakePoly, satakeEulerPoly_eq_satakePoly]
    exact hS v hv
/-- **Number-Field Partial-Euler Twist Injectivity**: agreement of character-twisted Satake partial
Euler families outside any finite bad set $S$ uniquely determines $\chi$. -/
theorem eq_of_agreeOutside_twistSatake_of_hasDirichletDensity {F G : Type*} [Field F]
    [NumberField F] [Monoid G] {n : ℕ} {frob : HeightOneSpectrum (𝓞 F) → G}
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ}
    (hfrob : ∀ g : G, ∃ δ > 0,
      NumberField.Set.HasDirichletDensity {𝔭 : HeightOneSpectrum (𝓞 F) | frob 𝔭 = g} δ)
    (htr : NumberField.Set.HasDirichletDensity (HeckeTwistSeparation.traceSupport α) 1)
    {χ₁ χ₂ : G →* ℂˣ}
    (hout : AgreeOutside (satakePartialEulerFamily (HeckeTwistSeparation.twistSatake frob χ₁ α))
      (satakePartialEulerFamily (HeckeTwistSeparation.twistSatake frob χ₂ α)) S) : χ₁ = χ₂ :=
  HeckeTwistSeparation.eq_of_cofiniteSatakeEquiv_of_hasDirichletDensity (S₀ := S) hfrob htr
    ((cofiniteEulerEquiv_satakePartialEulerFamily_iff S _ _).mp ⟨S, hout⟩)
/-- **Dirichlet Partial-Euler Twist Injectivity**: agreement of Dirichlet-twisted Satake partial
Euler families outside any finite bad set $S$ uniquely determines $\chi$ modulo $N$. -/
theorem eq_of_agreeOutside_dirichletTwistSatake {N n : ℕ} [NeZero N]
    {S₀ : Finset Nat.Primes} (S : Finset Nat.Primes) {α : Nat.Primes → Fin n → ℂ}
    (htr : ∀ p ∉ S₀, p ∈ HeckeTwistSeparation.traceSupport α) {χ₁ χ₂ : DirichletCharacter ℂ N}
    (hout : AgreeOutside (satakePartialEulerFamily (HeckeTwistSeparation.dirichletTwistSatake χ₁ α))
      (satakePartialEulerFamily (HeckeTwistSeparation.dirichletTwistSatake χ₂ α)) S) : χ₁ = χ₂ :=
  HeckeTwistSeparation.eq_of_cofiniteSatakeEquiv_dirichletTwistSatake htr
    ((cofiniteEulerEquiv_satakePartialEulerFamily_iff S₀ _ _).mp ⟨S, hout⟩)
end NumberTheory.Automorphic.ExcludedSetIndependence
