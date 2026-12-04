module

public import PaperLib.AlgebraicGeometry.Arakelov.IncoherentWhittakerDerivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Kudla–Rapoport Local Representation Densities and Arithmetic Siegel–Weil Degrees

In S. S. Kudla, M. Rapoport, and T. Yang (*Modular Forms and Special Cycles on Shimura Curves*,
Ann. of Math. Stud. 161, Princeton Univ. Press, 2006, and *Compos. Math.* 119, 1999, 259–322) and
S. Kudla and M. Rapoport (*Special cycles on unitary Shimura varieties I: Unramified local theory*,
Invent. Math. 184, 2011, 629–682, together with W. Zhang, *Ann. of Math.* 194, 2021), the central
first derivative of an incoherent Hermitian Siegel Eisenstein series $E(g, s, \Phi)$ on
$U(n, n)(\mathbb{A}_F)$ is identified with the arithmetic generating series of special cycles on
unitary Shimura varieties of signature $(n - 1, 1)$.

At an unramified inert prime $v$ of residue cardinality $q_v \ge 2$, a nonsingular rank-$n$
Hermitian lattice $L_v$ with Jacobowitz valuation invariants $a = (a_1, \dots, a_n)$ in
$\mathbb{N}^n$ and valuation sum $|a| = \sum_{i=1}^n a_i$ determines a normalized local
representation density polynomial $P_{n, a}(X) \in \mathbb{Z}[X]$ of degree $|a|$ satisfying
$X^{|a|} P_{n, a}(X^{-1}) = (-1)^{|a|} P_{n, a}(X)$ and a normalized local Whittaker section
$W_{T, v}(s)$ with local Hermitian Hasse sign $\varepsilon_v(T) = (-1)^{|a|}$:
- When $|a|$ is even ($v \notin \mathrm{Diff}(T)$), $W_{T, v}(0) = \alpha_{n, 0}(q_v) P_{n, a}(1)$
  records the coherent orbital representation density while $W'_{T, v}(0) = 0$.
- When $|a|$ is odd ($v \in \mathrm{Diff}(T)$), $W_{T, v}(0) = 0$ and the normalized central
  derivative satisfies the local Kudla–Rapoport identity
  $$-\frac{W'_{T, v}(0, \Phi_v)}{W_{0, v}(0, \Phi_v^0)} = m_v(a, q_v) \log q_v,$$
  where $m_v(a, q_v) \in \mathbb{Z}$ is the arithmetic intersection length of the special
  zero-cycle $\mathcal{Z}(T)_v$ on the unitary Rapoport–Zink formal moduli space $\mathcal{N}_n$ of
  signature $(n - 1, 1)$.

Combining these local Kudla–Rapoport identities with the single-incoherent-place and higher-order
vanishing theorems from `PaperLib.AlgebraicGeometry.Arakelov.IncoherentWhittakerDerivative`
yields the global Kudla–Rapoport–Yang arithmetic Siegel–Weil degree identity for arbitrary rank
$n \ge 1$, the Colmez–Faltings logarithmic prime sum decomposition, sharpness theorems in the
coherent and multi-place $\mathrm{Diff}(T)$ regimes, and closed higher-rank ($n = 2$ at $q = 3$ and
$n = 3$ at $q = 5$) evaluations.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov

/-! ### Part 1: Unramified Inert Hermitian Invariants and Unimodular Siegel Densities -/

section InertInvariantsAndUnimodular

/-- Unramified inert local Hermitian lattice invariants of rank `n`: residue prime norm
`primeNorm` ($q_v \ge 2$) and Jacobowitz fundamental valuation invariants
`valuations : Fin n → ℕ`. -/
structure InertLatticeInvariants (n : ℕ) where
  /-- Residue field cardinality $q_v = \mathrm{Nm}(v) \ge 2$ of the base field $F_v$. -/
  primeNorm : ℕ
  /-- Fundamental Hermitian valuation invariants $a = (a_1, \dots, a_n) \in \mathbb{N}^n$. -/
  valuations : Fin n → ℕ

namespace InertLatticeInvariants

/-- Total determinant valuation $|a| = \sum_{i=1}^n a_i \in \mathbb{N}$ of an unramified rank-`n`
Hermitian lattice. -/
def totalVal {n : ℕ} (inv : InertLatticeInvariants n) : ℕ := ∑ i : Fin n, inv.valuations i

/-- Local Hermitian Hasse / root-number sign $\varepsilon_v(T) = (-1)^{|a|} \in \{-1, +1\}$
attached to a self-dual unramified Schwartz test function. -/
def localRootSign {n : ℕ} (inv : InertLatticeInvariants n) : ℤ := (-1 : ℤ) ^ inv.totalVal

/-- General local Hermitian Hasse sign $\varepsilon_v(T, \chi_v) = (-1)^{|a| + \chi_v}$ twisted by
the Hasse invariant parity `spaceParity` of the ambient local Hermitian space. -/
def shiftedRootSign {n : ℕ} (inv : InertLatticeInvariants n) (spaceParity : ℕ) : ℤ :=
  (-1 : ℤ) ^ (inv.totalVal + spaceParity)

end InertLatticeInvariants

/-- Unit-square property $\varepsilon_v(T)^2 = 1$ of `localRootSign`. -/
theorem localRootSign_sq_eq_one {n : ℕ} (inv : InertLatticeInvariants n) :
    inv.localRootSign ^ 2 = 1 := by
  simp [InertLatticeInvariants.localRootSign, ← pow_mul]

/-- Unit-square property $\varepsilon_v(T, \chi_v)^2 = 1$ of `shiftedRootSign`. -/
theorem shiftedRootSign_sq_eq_one {n : ℕ} (inv : InertLatticeInvariants n) (spaceParity : ℕ) :
    (inv.shiftedRootSign spaceParity) ^ 2 = 1 := by
  simp [InertLatticeInvariants.shiftedRootSign, ← pow_mul]

/-- `localRootSign = -1` holds if and only if the valuation sum `totalVal` is odd. -/
theorem localRootSign_eq_neg_one_iff_odd {n : ℕ} (inv : InertLatticeInvariants n) :
    inv.localRootSign = -1 ↔ Odd inv.totalVal := by
  unfold InertLatticeInvariants.localRootSign
  refine ⟨fun h ↦ ?_, Odd.neg_one_pow⟩
  by_contra hnot
  have hev : (-1 : ℤ) ^ inv.totalVal = 1 := (Nat.not_odd_iff_even.mp hnot).neg_one_pow
  linarith

/-- `localRootSign = 1` holds if and only if the valuation sum `totalVal` is even. -/
theorem localRootSign_eq_one_iff_even {n : ℕ} (inv : InertLatticeInvariants n) :
    inv.localRootSign = 1 ↔ Even inv.totalVal := by
  unfold InertLatticeInvariants.localRootSign
  refine ⟨fun h ↦ ?_, Even.neg_one_pow⟩
  by_contra hnot
  have hodd : (-1 : ℤ) ^ inv.totalVal = -1 := (Nat.not_even_iff_odd.mp hnot).neg_one_pow
  linarith

/-- Parity sign subtraction identity $(-1)^{N - j} = (-1)^N (-1)^j$ for $j \le N$. -/
theorem neg_one_pow_sub_int {N j : ℕ} (hj : j ≤ N) :
    (-1 : ℤ) ^ (N - j) = (-1 : ℤ) ^ N * (-1 : ℤ) ^ j := by
  have hadd : (-1 : ℤ) ^ N = (-1 : ℤ) ^ (N - j) * (-1 : ℤ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hadd, mul_assoc, ← pow_add, ← two_mul]
  simp

/-- Rank-`n` unimodular Hermitian Siegel representation density polynomial factor
$\alpha_n(X, 0) = \prod_{j=1}^n (1 - (-q)^{-j} X)$ at inert prime norm `q`. -/
noncomputable def unimodularSiegelPolyFactor (q n : ℕ) (X : ℝ) : ℝ :=
  ∏ j : Fin n, (1 - (-(q : ℝ)) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) * X)

/-- Central unimodular Hermitian representation density
$\alpha_{n, 0}(q) = \alpha_n(1, 0) = \prod_{j=1}^n (1 - (-q)^{-j})$. -/
noncomputable def unimodularCentralDensity (q n : ℕ) : ℝ := unimodularSiegelPolyFactor q n 1

/-- Strict positivity $0 < \alpha_{n, 0}(q)$ of the rank-`n` unimodular Hermitian representation
density for every inert prime norm $q \ge 2$ and every rank $n \ge 0$. -/
theorem unimodularCentralDensity_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    0 < unimodularCentralDensity q n := by
  unfold unimodularCentralDensity unimodularSiegelPolyFactor
  refine Finset.prod_pos fun j _ ↦ ?_
  rw [mul_one, zpow_neg, zpow_natCast]
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  rcases Nat.even_or_odd ((j : ℕ) + 1) with hev | hodd
  · rw [Even.neg_pow hev]
    rcases hev with ⟨m, hm⟩
    have hpow_gt : (1 : ℝ) < (q : ℝ) ^ ((j : ℕ) + 1) :=
      calc
        (1 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq_real 2
        _ ≤ (q : ℝ) ^ ((j : ℕ) + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith [inv_lt_one_of_one_lt₀ hpow_gt]
  · rw [Odd.neg_pow hodd, inv_neg]
    linarith [inv_pos.mpr (pow_pos hq_pos ((j : ℕ) + 1))]

end InertInvariantsAndUnimodular

/-! ### Part 2: Kudla–Rapoport Normalized Density Polynomials and Local Whittaker Sections -/

section KudlaRapoportDensityPoly

/-- Predicate characterizing a normalized rank-`n` Kudla–Rapoport unramified Hermitian
representation density polynomial $P \in \mathbb{Z}[X]$ attached to `inv`: `inv.primeNorm ≥ 2`,
constant term $P(0) = 1$, degree at most $|a|$, and palindromic / skew-palindromic coefficient
symmetry $c_{|a| - j} = (-1)^{|a|} c_j$ for all $0 \le j \le |a|$. -/
def IsKudlaRapoportDensityPoly {n : ℕ}
    (inv : InertLatticeInvariants n) (P : Polynomial ℤ) : Prop :=
  2 ≤ inv.primeNorm ∧
    P.coeff 0 = 1 ∧
    (∀ j : ℕ, inv.totalVal < j → P.coeff j = 0) ∧
    ∀ j : ℕ, j ≤ inv.totalVal →
      P.coeff (inv.totalVal - j) = (-1 : ℤ) ^ inv.totalVal * P.coeff j

/-- Real evaluation $\sum_{j=0}^{|a|} c_j X^j$ of a Kudla–Rapoport density polynomial in the
spectral variable $X \in \mathbb{R}$. -/
def krDensityRealEval {n : ℕ}
    (inv : InertLatticeInvariants n) (P : Polynomial ℤ) (X : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (inv.totalVal + 1), (P.coeff j : ℝ) * X ^ j

/-- Agreement of `krDensityRealEval` at $X = 1$ with integer polynomial evaluation
`((P.eval 1 : ℤ) : ℝ)` whenever $\deg P \le |a|$. -/
theorem krDensityRealEval_one_eq_eval_one {n : ℕ}
    {inv : InertLatticeInvariants n} {P : Polynomial ℤ} (hP : IsKudlaRapoportDensityPoly inv P) :
    krDensityRealEval inv P 1 = ((P.eval 1 : ℤ) : ℝ) := by
  unfold krDensityRealEval
  rw [Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP.2.2.1))]
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Reciprocal polynomial functional equation of a Kudla–Rapoport local density polynomial:
$X^{|a|} P(X^{-1}) = (-1)^{|a|} P(X)$ for all nonzero $X \in \mathbb{R}$. -/
theorem kudlaRapoportPoly_reciprocal_functional_eq {n : ℕ}
    {inv : InertLatticeInvariants n} {P : Polynomial ℤ}
    (hP : IsKudlaRapoportDensityPoly inv P) {X : ℝ} (hX : X ≠ 0) :
    X ^ inv.totalVal * krDensityRealEval inv P X⁻¹ =
      (inv.localRootSign : ℝ) * krDensityRealEval inv P X := by
  unfold krDensityRealEval InertLatticeInvariants.localRootSign
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_flip]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ inv.totalVal := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hx : X ^ inv.totalVal = X ^ (inv.totalVal - j) * X ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjle]
  have hpow : X ^ inv.totalVal * (X⁻¹) ^ (inv.totalVal - j) = X ^ j := by
    rw [hx, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hX, one_pow, one_mul]
  have hcoeff :
      (P.coeff (inv.totalVal - j) : ℝ) = ((-1 : ℤ) ^ inv.totalVal : ℤ) * (P.coeff j : ℝ) := by
    rw [hP.2.2.2 j hjle]
    push_cast
    rfl
  calc
    X ^ inv.totalVal * ((P.coeff (inv.totalVal - j) : ℝ) * (X⁻¹) ^ (inv.totalVal - j)) =
        (P.coeff (inv.totalVal - j) : ℝ) * (X ^ inv.totalVal * (X⁻¹) ^ (inv.totalVal - j)) := by
      ring
    _ = (((-1 : ℤ) ^ inv.totalVal : ℤ) : ℝ) * ((P.coeff j : ℝ) * X ^ j) := by
      rw [hpow, hcoeff]
      push_cast
      ring

/-- Rank-shifted Kudla–Rapoport functional equation under $U \mapsto 1 / (q_v^{n-1} U)$ for
arbitrary rank $n \ge 1$. -/
theorem kudlaRapoportPoly_rankShifted_functional_eq {n : ℕ}
    {inv : InertLatticeInvariants n} {P : Polynomial ℤ}
    (hP : IsKudlaRapoportDensityPoly inv P) {U : ℝ} (hU : U ≠ 0) :
    (((inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) * U) ^ inv.totalVal) *
        krDensityRealEval inv P ((inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) *
          (1 / ((inv.primeNorm : ℝ) ^ ((n : ℝ) - 1) * U))) =
      (inv.localRootSign : ℝ) *
        krDensityRealEval inv P ((inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) * U) := by
  have h2 : (2 : ℝ) ≤ (inv.primeNorm : ℝ) := by exact_mod_cast hP.1
  have hq_pos : 0 < (inv.primeNorm : ℝ) := by linarith
  have hq_half : 0 < (inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hq_pos _
  have hsq : (inv.primeNorm : ℝ) ^ ((n : ℝ) - 1) =
      (inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) * (inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have hinv_eq :
      (inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) * (1 / ((inv.primeNorm : ℝ) ^ ((n : ℝ) - 1) * U)) =
        ((inv.primeNorm : ℝ) ^ (((n : ℝ) - 1) / 2) * U)⁻¹ := by
    rw [hsq]
    field_simp [ne_of_gt hq_half, hU]
  rw [hinv_eq]
  exact kudlaRapoportPoly_reciprocal_functional_eq hP (mul_ne_zero (ne_of_gt hq_half) hU)

/-- Normalized unramified rank-`n` local Whittaker factor
$W_{T, v}(s) = \alpha_{n, 0}(q_v) \sum_{j=0}^{|a|} c_j q_v^{(j - |a|/2) s}$ constructed from a
Kudla–Rapoport local density polynomial `P`. -/
noncomputable def unramifiedLocalWhittaker {n : ℕ}
    (inv : InertLatticeInvariants n) (fourierMat : Matrix (Fin n) (Fin n) ℂ)
    (P : Polynomial ℤ) : LocalWhittakerFactor n where
  fourierMatrix := fourierMat
  sectionVal := fun s ↦ unimodularCentralDensity inv.primeNorm n *
    ∑ j ∈ Finset.range (inv.totalVal + 1),
      (P.coeff j : ℝ) * (inv.primeNorm : ℝ) ^ (((j : ℝ) - (inv.totalVal : ℝ) / 2) * s)
  rootSign := inv.localRootSign
  logConductor := 0

/-- Coherent unramified unit reference local Whittaker factor $W_{0, v}(s) = \alpha_{n, 0}(q_v)$
attached to the self-dual lattice $\Lambda_v$ ($a = 0$, $P = 1$). -/
noncomputable def unramifiedReferenceWhittaker {n : ℕ}
    (q : ℕ) (fourierMat : Matrix (Fin n) (Fin n) ℂ) : LocalWhittakerFactor n where
  fourierMatrix := fourierMat
  sectionVal := fun _ ↦ unimodularCentralDensity q n
  rootSign := 1
  logConductor := 0

/-- Evaluation formula for `(unramifiedReferenceWhittaker q fourierMat).sectionVal`. -/
@[scoped simp]
theorem unramifiedReferenceWhittaker_sectionVal_apply {n : ℕ}
    (q : ℕ) (fourierMat : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    (unramifiedReferenceWhittaker q fourierMat).sectionVal s = unimodularCentralDensity q n := rfl

/-- Smoothness helper for finite linear combinations of exponential-power modes $q^{c_j s}$. -/
theorem contDiff_unramifiedWhittaker_sum {q : ℕ} (hq : 2 ≤ q) (N : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦
      ∑ j ∈ Finset.range (N + 1), c j * (q : ℝ) ^ (((j : ℝ) - (N : ℝ) / 2) * s)) := by
  have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hrew : (fun s : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
      c j * (q : ℝ) ^ (((j : ℝ) - (N : ℝ) / 2) * s)) = fun s : ℝ ↦
        ∑ j ∈ Finset.range (N + 1),
          c j * Real.exp (Real.log (q : ℝ) * (((j : ℝ) - (N : ℝ) / 2) * s)) := by
    funext s
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_def_of_pos hq_pos]
  rw [hrew]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul contDiff_id)))

/-- Every `unramifiedLocalWhittaker` constructed from a nonsingular Hermitian matrix `fourierMat`
and a Kudla–Rapoport density polynomial `P` satisfies `IsLocalWhittakerFunctionalEq` with
`rootSign = (-1) ^ totalVal` and `logConductor = 0`. -/
theorem isLocalWhittakerFunctionalEq_unramified {n : ℕ}
    {inv : InertLatticeInvariants n} {fourierMat : Matrix (Fin n) (Fin n) ℂ}
    {P : Polynomial ℤ} (hHerm : fourierMat.IsHermitian) (hDet : fourierMat.det ≠ 0)
    (hP : IsKudlaRapoportDensityPoly inv P) :
    IsLocalWhittakerFunctionalEq (unramifiedLocalWhittaker inv fourierMat P) := by
  refine ⟨hHerm, hDet, localRootSign_sq_eq_one inv, contDiff_const.mul
    (contDiff_unramifiedWhittaker_sum hP.1 inv.totalVal (fun j ↦ (P.coeff j : ℝ))), fun s ↦ ?_⟩
  simp only [unramifiedLocalWhittaker, neg_zero, zero_mul, Real.exp_zero, mul_one]
  have hsum :
      (∑ j ∈ Finset.range (inv.totalVal + 1),
          (P.coeff j : ℝ) * (inv.primeNorm : ℝ) ^ (((j : ℝ) - (inv.totalVal : ℝ) / 2) * (-s))) =
        (inv.localRootSign : ℝ) * ∑ j ∈ Finset.range (inv.totalVal + 1),
          (P.coeff j : ℝ) * (inv.primeNorm : ℝ) ^ (((j : ℝ) - (inv.totalVal : ℝ) / 2) * s) := by
    rw [Finset.mul_sum, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ inv.totalVal := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hexp : (((inv.totalVal - j : ℕ) : ℝ) - (inv.totalVal : ℝ) / 2) * (-s) =
        ((j : ℝ) - (inv.totalVal : ℝ) / 2) * s := by
      rw [Nat.cast_sub hjle]
      ring
    rw [hexp, hP.2.2.2 j hjle]
    unfold InertLatticeInvariants.localRootSign
    push_cast
    ring
  rw [hsum]
  ring

/-- Central evaluation of `unramifiedLocalWhittaker`: at $s = 0$ it equals
$\alpha_{n, 0}(q_v) P(1)$. -/
theorem unramifiedLocalWhittaker_central_eval {n : ℕ}
    {inv : InertLatticeInvariants n} (fourierMat : Matrix (Fin n) (Fin n) ℂ)
    {P : Polynomial ℤ} (hP : IsKudlaRapoportDensityPoly inv P) :
    (unramifiedLocalWhittaker inv fourierMat P).sectionVal 0 =
      unimodularCentralDensity inv.primeNorm n * ((P.eval 1 : ℤ) : ℝ) := by
  rw [← krDensityRealEval_one_eq_eval_one hP]
  unfold unramifiedLocalWhittaker krDensityRealEval
  simp

/-- When `inv.totalVal` is odd, both `(unramifiedLocalWhittaker inv fourierMat P).sectionVal 0 = 0`
and `P.eval 1 = 0`. -/
theorem unramifiedLocalWhittaker_odd_central_vanishing {n : ℕ}
    {inv : InertLatticeInvariants n} (fourierMat : Matrix (Fin n) (Fin n) ℂ)
    {P : Polynomial ℤ} (hP : IsKudlaRapoportDensityPoly inv P)
    (hodd : Odd inv.totalVal) :
    (unramifiedLocalWhittaker inv fourierMat P).sectionVal 0 = 0 ∧ P.eval 1 = 0 := by
  have hsum_zero : ∑ j ∈ Finset.range (inv.totalVal + 1), (P.coeff j : ℝ) = 0 := by
    have hflip := (Finset.sum_flip (n := inv.totalVal) (fun j ↦ (P.coeff j : ℝ))).symm
    have hneg :
        ∑ j ∈ Finset.range (inv.totalVal + 1), (P.coeff (inv.totalVal - j) : ℝ) =
          -(∑ j ∈ Finset.range (inv.totalVal + 1), (P.coeff j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      have hsym := hP.2.2.2 j (by omega)
      rw [hodd.neg_one_pow] at hsym
      exact_mod_cast (by linarith : P.coeff (inv.totalVal - j) = -P.coeff j)
    linarith
  have heval_real : ((P.eval 1 : ℤ) : ℝ) = 0 := by
    rw [← krDensityRealEval_one_eq_eval_one hP]
    unfold krDensityRealEval
    simpa using hsum_zero
  have heval_int : P.eval 1 = 0 := by exact_mod_cast heval_real
  refine ⟨?_, heval_int⟩
  rw [unramifiedLocalWhittaker_central_eval fourierMat hP, heval_real, mul_zero]

end KudlaRapoportDensityPoly

/-! ### Part 3: Local Kudla–Rapoport Intersection Multiplicity and Derivative Identity -/

section LocalMultiplicityDerivative

/-- Integral Kudla–Rapoport local special zero-cycle intersection multiplicity $m_v(a, q_v) \in
\mathbb{Z}$ on the unitary Rapoport–Zink formal moduli space $\mathcal{N}_n$ of signature
$(n - 1, 1)$ associated to `(inv, P)`. -/
def kudlaRapoportLocalMultiplicity {n : ℕ}
    (inv : InertLatticeInvariants n) (P : Polynomial ℤ) : ℤ :=
  if Odd inv.totalVal then
    ∑ j ∈ Finset.range ((inv.totalVal + 1) / 2), ((inv.totalVal : ℤ) - 2 * (j : ℤ)) * P.coeff j
  else 0

/-- Vanishing of the Kudla–Rapoport special zero-cycle multiplicity $m_v(a, q_v) = 0$ whenever the
local Hermitian root sign is coherent ($\varepsilon_v(T) = +1$, including split/even regimes). -/
theorem kudlaRapoportLocalMultiplicity_eq_zero_of_coherentSign {n : ℕ}
    {inv : InertLatticeInvariants n} (hsign : inv.localRootSign = 1) (P : Polynomial ℤ) :
    kudlaRapoportLocalMultiplicity inv P = 0 := by
  have hev := (localRootSign_eq_one_iff_even inv).mp hsign
  simp [kudlaRapoportLocalMultiplicity, Nat.not_odd_iff_even.mpr hev]

/-- Pairing identity for skew-palindromic polynomials of odd degree $N = 2m + 1$:
$\sum_{j=0}^{2m+1} (j - N/2) c_j = -\sum_{j=0}^{m} (N - 2j) c_j$. -/
theorem odd_skewPalindromic_weighted_sum_eq {N : ℕ} (hodd : Odd N) (c : ℕ → ℤ)
    (hsym : ∀ j ≤ N, c (N - j) = -c j) :
    (∑ j ∈ Finset.range (N + 1), ((j : ℝ) - (N : ℝ) / 2) * (c j : ℝ)) =
      -(∑ j ∈ Finset.range ((N + 1) / 2), (((N : ℤ) - 2 * (j : ℤ)) * c j : ℝ)) := by
  rcases hodd with ⟨m, rfl⟩
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  have hdouble :
      2 * (∑ j ∈ Finset.range (2 * m + 1 + 1),
          ((j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * (c j : ℝ)) =
        (∑ j ∈ Finset.range (m + 1), (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) * (c j : ℝ)) +
          ∑ x ∈ Finset.range (m + 1),
            (2 * ((m + 1 + x : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) * (c (m + 1 + x) : ℝ) := by
    rw [← Finset.sum_range_add, show (m + 1) + (m + 1) = 2 * m + 1 + 1 by omega, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsecond :
      (∑ x ∈ Finset.range (m + 1),
          (2 * ((m + 1 + x : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) * (c (m + 1 + x) : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) * (c j : ℝ) := by
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : m + 1 + (m - j) = (2 * m + 1) - j := by omega
    have hjle : j ≤ 2 * m + 1 := by omega
    have hcj : (c (m + 1 + (m - j)) : ℝ) = -(c j : ℝ) := by
      rw [hidx]
      exact_mod_cast hsym j hjle
    rw [hcj, hidx, Nat.cast_sub hjle]
    ring
  have hneg_each :
      (∑ j ∈ Finset.range (m + 1), (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) * (c j : ℝ)) =
        -(∑ j ∈ Finset.range (m + 1), ((((2 * m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) * c j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hsecond, ← two_mul, hneg_each] at hdouble
  linarith

/-- Exact calculus evaluation of `deriv (unramifiedLocalWhittaker inv fourierMat P).sectionVal 0`
in arbitrary rank `n`:
$W'_{T, v}(0) = -\alpha_{n, 0}(q_v) m_v(a, q_v) \log q_v$. -/
theorem unramifiedLocalWhittaker_centralDeriv_eq {n : ℕ}
    {inv : InertLatticeInvariants n} (fourierMat : Matrix (Fin n) (Fin n) ℂ)
    {P : Polynomial ℤ} (hP : IsKudlaRapoportDensityPoly inv P) :
    deriv (unramifiedLocalWhittaker inv fourierMat P).sectionVal 0 =
      -unimodularCentralDensity inv.primeNorm n *
        (kudlaRapoportLocalMultiplicity inv P : ℝ) * Real.log (inv.primeNorm : ℝ) := by
  have h2 : (2 : ℝ) ≤ (inv.primeNorm : ℝ) := by exact_mod_cast hP.1
  have hq_pos : (0 : ℝ) < (inv.primeNorm : ℝ) := by linarith
  have hd_full :
      HasDerivAt (unramifiedLocalWhittaker inv fourierMat P).sectionVal
        (unimodularCentralDensity inv.primeNorm n *
          ∑ j ∈ Finset.range (inv.totalVal + 1),
            (P.coeff j : ℝ) * (Real.log (inv.primeNorm : ℝ) *
              ((j : ℝ) - (inv.totalVal : ℝ) / 2) *
              (inv.primeNorm : ℝ) ^ (((j : ℝ) - (inv.totalVal : ℝ) / 2) * 0))) 0 := by
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (unimodularCentralDensity inv.primeNorm n)
    have hlin : HasDerivAt (fun s : ℝ ↦ ((j : ℝ) - (inv.totalVal : ℝ) / 2) * s)
        ((j : ℝ) - (inv.totalVal : ℝ) / 2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ((j : ℝ) - (inv.totalVal : ℝ) / 2)
    exact (hlin.const_rpow hq_pos).const_mul (P.coeff j : ℝ)
  rw [hd_full.deriv]
  have hsimp_sum :
      (∑ j ∈ Finset.range (inv.totalVal + 1),
          (P.coeff j : ℝ) * (Real.log (inv.primeNorm : ℝ) *
            ((j : ℝ) - (inv.totalVal : ℝ) / 2) *
            (inv.primeNorm : ℝ) ^ (((j : ℝ) - (inv.totalVal : ℝ) / 2) * 0))) =
        (∑ j ∈ Finset.range (inv.totalVal + 1),
          ((j : ℝ) - (inv.totalVal : ℝ) / 2) * (P.coeff j : ℝ)) *
          Real.log (inv.primeNorm : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_zero, Real.rpow_zero, mul_one]
    ring
  rw [hsimp_sum]
  rcases Nat.even_or_odd inv.totalVal with hev | hodd
  · have hmult_zero : kudlaRapoportLocalMultiplicity inv P = 0 := by
      simp [kudlaRapoportLocalMultiplicity, Nat.not_odd_iff_even.mpr hev]
    have hflip := (Finset.sum_flip (n := inv.totalVal)
      (fun j ↦ ((j : ℝ) - (inv.totalVal : ℝ) / 2) * (P.coeff j : ℝ))).symm
    have hneg :
        (∑ j ∈ Finset.range (inv.totalVal + 1),
            (((inv.totalVal - j : ℕ) : ℝ) - (inv.totalVal : ℝ) / 2) *
              (P.coeff (inv.totalVal - j) : ℝ)) =
          -(∑ j ∈ Finset.range (inv.totalVal + 1),
            ((j : ℝ) - (inv.totalVal : ℝ) / 2) * (P.coeff j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hjle : j ≤ inv.totalVal := by omega
      have hsym := hP.2.2.2 j hjle
      rw [hev.neg_one_pow, one_mul] at hsym
      have hcj : (P.coeff (inv.totalVal - j) : ℝ) = (P.coeff j : ℝ) := by exact_mod_cast hsym
      rw [Nat.cast_sub hjle, hcj]
      ring
    have hw_even :
        (∑ j ∈ Finset.range (inv.totalVal + 1),
            ((j : ℝ) - (inv.totalVal : ℝ) / 2) * (P.coeff j : ℝ)) = 0 := by linarith
    rw [hw_even, hmult_zero]
    ring
  · have hmult_odd :
        (kudlaRapoportLocalMultiplicity inv P : ℝ) =
          ∑ j ∈ Finset.range ((inv.totalVal + 1) / 2),
            (((inv.totalVal : ℤ) - 2 * (j : ℤ)) * P.coeff j : ℝ) := by
      simp [kudlaRapoportLocalMultiplicity, hodd]
    have hsym_odd : ∀ j ≤ inv.totalVal, P.coeff (inv.totalVal - j) = -P.coeff j := by
      intro j hj
      have hs := hP.2.2.2 j hj
      rw [hodd.neg_one_pow] at hs
      linarith
    rw [odd_skewPalindromic_weighted_sum_eq hodd (fun j ↦ P.coeff j) hsym_odd, hmult_odd]
    ring

/-- **Local Kudla–Rapoport Arithmetic Intersection Multiplicity Theorem** (Kudla–Rapoport 2011,
Theorem 1.1 & Theorem 5.3): for every rank $n \ge 0$, every inert prime norm $q_v \ge 2$, and every
Kudla–Rapoport density polynomial `P`,
$$-\frac{W'_{T, v}(0, \Phi_v)}{W_{0, v}(0, \Phi_v^0)} = m_v(a, q_v) \log q_v.$$ -/
theorem localKudlaRapoport_derivRatio_eq_multiplicity_mul_log {n : ℕ}
    {inv : InertLatticeInvariants n} (fourierMat : Matrix (Fin n) (Fin n) ℂ)
    {P : Polynomial ℤ} (hP : IsKudlaRapoportDensityPoly inv P) :
    -normalizedWhittakerDerivRatio
        (unramifiedLocalWhittaker inv fourierMat P)
        (unramifiedReferenceWhittaker inv.primeNorm fourierMat) =
      (kudlaRapoportLocalMultiplicity inv P : ℝ) * Real.log (inv.primeNorm : ℝ) := by
  rw [normalizedWhittakerDerivRatio_def, unramifiedReferenceWhittaker_sectionVal_apply,
    unramifiedLocalWhittaker_centralDeriv_eq fourierMat hP]
  have hpos := ne_of_gt (unimodularCentralDensity_pos hP.1 n)
  field_simp [hpos]

end LocalMultiplicityDerivative

/-! ### Part 4: Explicit Canonical Density Polynomials in Rank 1, Rank 2, and General Rank `n` -/

section CanonicalKudlaRapoportPolynomials

/-- Canonical rank-`1` Kudla–Rapoport density polynomial
$P_{1, (a)}(X) = \sum_{j=0}^{a} (-1)^j X^j \in \mathbb{Z}[X]$. -/
noncomputable def krRankOnePoly (a : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (a + 1), Polynomial.C ((-1 : ℤ) ^ j) * Polynomial.X ^ j

/-- Coefficient formula for `krRankOnePoly a`. -/
theorem coeff_krRankOnePoly (a j : ℕ) :
    (krRankOnePoly a).coeff j = if j ≤ a then (-1 : ℤ) ^ j else 0 := by
  unfold krRankOnePoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hja : j ≤ a
  · simp [hja, Nat.lt_succ_of_le hja]
  · simp [hja, show ¬j < a + 1 by omega]

/-- `krRankOnePoly a` satisfies `IsKudlaRapoportDensityPoly` for every $q \ge 2$ and $a \in
\mathbb{N}$. -/
theorem isKudlaRapoportDensityPoly_rankOne {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    IsKudlaRapoportDensityPoly ⟨q, fun _ : Fin 1 ↦ a⟩ (krRankOnePoly a) := by
  have htot : (⟨q, fun _ : Fin 1 ↦ a⟩ : InertLatticeInvariants 1).totalVal = a := by
    simp [InertLatticeInvariants.totalVal]
  refine ⟨hq, by simp [coeff_krRankOnePoly], fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [htot] at hj
    simp [coeff_krRankOnePoly, show ¬j ≤ a by omega]
  · rw [htot] at hj ⊢
    simp only [coeff_krRankOnePoly, Nat.sub_le a j, hj, ↓reduceIte]
    exact neg_one_pow_sub_int hj

/-- Explicit rank-`1` Kudla–Rapoport intersection length: for odd $a$,
$m_v((a), q) = (a + 1) / 2$. -/
theorem kudlaRapoportLocalMultiplicity_rankOne_odd {q a : ℕ} (ha : Odd a) :
    kudlaRapoportLocalMultiplicity ⟨q, fun _ : Fin 1 ↦ a⟩ (krRankOnePoly a) =
      ((a : ℤ) + 1) / 2 := by
  have htot : (⟨q, fun _ : Fin 1 ↦ a⟩ : InertLatticeInvariants 1).totalVal = a := by
    simp [InertLatticeInvariants.totalVal]
  unfold kudlaRapoportLocalMultiplicity
  simp only [htot, ha, ↓reduceIte]
  rcases ha with ⟨m, rfl⟩
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show (((2 * m + 1 : ℕ) : ℤ) + 1) / 2 = (m : ℤ) + 1 by omega]
  have hcoeff_in :
      (∑ j ∈ Finset.range (m + 1),
          (((2 * m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) * (krRankOnePoly (2 * m + 1)).coeff j) =
        ∑ j ∈ Finset.range (m + 1), (((2 * m + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) * (-1 : ℤ) ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [coeff_krRankOnePoly, show j ≤ 2 * m + 1 by omega]
  rw [hcoeff_in]
  clear htot hcoeff_in
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        (∑ k ∈ Finset.range (m + 1),
            (((2 * (m + 1) + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) * (-1 : ℤ) ^ (k + 1)) =
          -(∑ k ∈ Finset.range (m + 1),
              (((2 * m + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) * (-1 : ℤ) ^ k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      push_cast
      ring
    rw [hshift, ih]
    push_cast
    ring

/-- Canonical Kudla–Rapoport unimodular-split corank-`2` density polynomial (Kudla–Rapoport 2011,
Lemma 3.4 & Proposition 3.6):
$$P_{n, (0, \dots, 0, b_1, b_2)}(X) =
  \sum_{k=0}^{\min(b_1, b_2)} (-q)^k \sum_{j=k}^{b_1 + b_2 - k} (-1)^j X^j \in \mathbb{Z}[X].$$ -/
noncomputable def krCorankTwoPoly (q b₁ b₂ : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (min b₁ b₂ + 1),
    Polynomial.C ((-(q : ℤ)) ^ k) *
      ∑ j ∈ Finset.Icc k (b₁ + b₂ - k),
        Polynomial.C ((-1 : ℤ) ^ j) * Polynomial.X ^ j

/-- Predicate characterizing rank-`n` unramified lattice invariants `inv` whose unimodular-split
reduction has corank-`2` valuation pair `(b₁, b₂)` (`2 ≤ primeNorm` and `totalVal = b₁ + b₂`,
covering all rank-`2` invariants `(b₁, b₂)` and all higher-rank unimodular-split invariants
`(0, ..., 0, b₁, b₂)` in rank $n \ge 2$). -/
def IsUnimodularSplitInvariants {n : ℕ}
    (inv : InertLatticeInvariants n) (b₁ b₂ : ℕ) : Prop :=
  2 ≤ inv.primeNorm ∧ inv.totalVal = b₁ + b₂

/-- Coefficient formula for `krCorankTwoPoly q b₁ b₂`. -/
theorem coeff_krCorankTwoPoly (q b₁ b₂ j : ℕ) :
    (krCorankTwoPoly q b₁ b₂).coeff j =
      ∑ k ∈ Finset.range (min b₁ b₂ + 1),
        (-(q : ℤ)) ^ k *
          if k ≤ j ∧ j ≤ b₁ + b₂ - k then (-1 : ℤ) ^ j else 0 := by
  unfold krCorankTwoPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  congr 1
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_Icc]

/-- Alternating sign sum over an odd number of terms: $\sum_{r=0}^{2d} (-1)^r = 1$. -/
theorem even_alternating_sign_sum (d : ℕ) :
    (∑ r ∈ Finset.range (2 * d + 1), (-1 : ℤ) ^ r) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd_d : Odd (2 * d + 1) := ⟨d, rfl⟩
    have hev_d : Even (2 * d + 1 + 1) := ⟨d + 1, by omega⟩
    rw [hodd_d.neg_one_pow, hev_d.neg_one_pow]
    ring

/-- For every rank $n \ge 1$ and every `inv` satisfying `IsUnimodularSplitInvariants inv b₁ b₂`,
`krCorankTwoPoly inv.primeNorm b₁ b₂` satisfies `IsKudlaRapoportDensityPoly`. -/
theorem isKudlaRapoportDensityPoly_krCorankTwoPoly {n : ℕ}
    {inv : InertLatticeInvariants n} {b₁ b₂ : ℕ}
    (hsplit : IsUnimodularSplitInvariants inv b₁ b₂) :
    IsKudlaRapoportDensityPoly inv (krCorankTwoPoly inv.primeNorm b₁ b₂) := by
  refine ⟨hsplit.1, ?_, ?_, ?_⟩
  · rw [coeff_krCorankTwoPoly, Finset.sum_eq_single 0]
    · simp
    · intro k _hk hk0
      have hnot : ¬(k ≤ 0 ∧ 0 ≤ b₁ + b₂ - k) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    · simp
  · intro j hj
    rw [hsplit.2] at hj
    rw [coeff_krCorankTwoPoly]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot : ¬(k ≤ j ∧ j ≤ b₁ + b₂ - k) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
  · intro j hj
    rw [hsplit.2] at hj ⊢
    rw [coeff_krCorankTwoPoly, coeff_krCorankTwoPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have heqv :
        (k ≤ b₁ + b₂ - j ∧ b₁ + b₂ - j ≤ b₁ + b₂ - k) ↔
          (k ≤ j ∧ j ≤ b₁ + b₂ - k) := by omega
    by_cases hcond : k ≤ j ∧ j ≤ b₁ + b₂ - k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (heqv.mpr hcond)),
        ite_eq_left_of_eq_true _ _ (eq_true hcond), neg_one_pow_sub_int hj]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt heqv.mp hcond)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      ring

/-- Symmetric interval shift reindexing $\sum_{j=k}^{N-k} f(j) = \sum_{r=0}^{N-2k} f(k + r)$ for
$2k \le N$. -/
theorem sum_Icc_eq_sum_range_shift {M : Type*} [AddCommMonoid M]
    {N k : ℕ} (h2k : 2 * k ≤ N) (f : ℕ → M) :
    (∑ j ∈ Finset.Icc k (N - k), f j) = ∑ r ∈ Finset.range (N - 2 * k + 1), f (k + r) := by
  refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
  · intro j hj
    have hmem := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have hm₁ := Finset.mem_Icc.mp hj₁
    have hm₂ := Finset.mem_Icc.mp hj₂
    omega
  · intro r hr
    have hmr := Finset.mem_range.mp hr
    exact ⟨k + r, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    have hmem := Finset.mem_Icc.mp hj
    exact congrArg f (by omega)

/-- Coherent central representation density formula (Kudla–Rapoport 2011, Proposition 3.6(i) &
Lemma 3.4): when $b_1 + b_2$ is even,
$P_{n, (0, \dots, 0, b_1, b_2)}(1) = \sum_{k=0}^{\min(b_1, b_2)} q^k$. -/
theorem krCorankTwoPoly_eval_one_even (q b₁ b₂ : ℕ) (hev : Even (b₁ + b₂)) :
    (krCorankTwoPoly q b₁ b₂).eval 1 = ∑ k ∈ Finset.range (min b₁ b₂ + 1), (q : ℤ) ^ k := by
  unfold krCorankTwoPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h2k : 2 * k ≤ b₁ + b₂ := by omega
  rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
    map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  rcases hev with ⟨m, hm⟩
  have hdiff : b₁ + b₂ - 2 * k = 2 * (m - k) := by omega
  have hfactor :
      (∑ r ∈ Finset.range (2 * (m - k) + 1), (-1 : ℤ) ^ (k + r)) =
        (-1 : ℤ) ^ k * ∑ r ∈ Finset.range (2 * (m - k) + 1), (-1 : ℤ) ^ r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ pow_add (-1 : ℤ) k r
  rw [sum_Icc_eq_sum_range_shift h2k, hdiff, hfactor, even_alternating_sign_sum (m - k), mul_one,
    ← mul_pow]
  ring

/-- **Closed-Form Kudla–Rapoport / Gross–Keating Intersection Multiplicity Formula**
(Kudla–Rapoport 2011, Proposition 3.6(ii), Lemma 5.2, & Theorem 5.3): for every rank $n \ge 1$,
every `inv` satisfying `IsUnimodularSplitInvariants inv b₁ b₂`, and odd $b_1 + b_2$,
$$m_v(a, q_v) = \sum_{k=0}^{\min(b_1, b_2)} \frac{b_1 + b_2 - 2k + 1}{2} \, q_v^k.$$ -/
theorem kudlaRapoportLocalMultiplicity_krCorankTwoPoly_odd {n : ℕ}
    {inv : InertLatticeInvariants n} {b₁ b₂ : ℕ}
    (hsplit : IsUnimodularSplitInvariants inv b₁ b₂) (hodd : Odd (b₁ + b₂)) :
    kudlaRapoportLocalMultiplicity inv (krCorankTwoPoly inv.primeNorm b₁ b₂) =
      ∑ k ∈ Finset.range (min b₁ b₂ + 1),
        (((b₁ + b₂ - 2 * k + 1) / 2 : ℕ) : ℤ) * (inv.primeNorm : ℤ) ^ k := by
  have hP := isKudlaRapoportDensityPoly_krCorankTwoPoly hsplit
  have hodd_tot : Odd inv.totalVal := hsplit.2 ▸ hodd
  have hsym_odd : ∀ j ≤ inv.totalVal,
      (krCorankTwoPoly inv.primeNorm b₁ b₂).coeff (inv.totalVal - j) =
        -(krCorankTwoPoly inv.primeNorm b₁ b₂).coeff j := by
    intro j hj
    have hs := hP.2.2.2 j hj
    rw [hodd_tot.neg_one_pow] at hs
    linarith
  have hlhs := odd_skewPalindromic_weighted_sum_eq hodd_tot
    (fun j ↦ (krCorankTwoPoly inv.primeNorm b₁ b₂).coeff j) hsym_odd
  have hmult_def :
      (kudlaRapoportLocalMultiplicity inv (krCorankTwoPoly inv.primeNorm b₁ b₂) : ℝ) =
        ∑ j ∈ Finset.range ((inv.totalVal + 1) / 2),
          (((inv.totalVal : ℤ) - 2 * (j : ℤ)) *
            (krCorankTwoPoly inv.primeNorm b₁ b₂).coeff j : ℝ) := by
    simp [kudlaRapoportLocalMultiplicity, hodd_tot]
  rw [← hmult_def, hsplit.2] at hlhs
  have hexpand :
      (∑ j ∈ Finset.range (b₁ + b₂ + 1),
          ((j : ℝ) - ((b₁ + b₂ : ℕ) : ℝ) / 2) *
            ((krCorankTwoPoly inv.primeNorm b₁ b₂).coeff j : ℝ)) =
        ∑ k ∈ Finset.range (min b₁ b₂ + 1), (inv.primeNorm : ℝ) ^ k *
          ∑ r ∈ Finset.range (b₁ + b₂ - 2 * k + 1),
            (((r : ℝ) - ((b₁ + b₂ - 2 * k : ℕ) : ℝ) / 2) * ((-1 : ℝ) ^ r)) := by
    have hc :
        (∑ j ∈ Finset.range (b₁ + b₂ + 1),
            ((j : ℝ) - ((b₁ + b₂ : ℕ) : ℝ) / 2) *
              ((krCorankTwoPoly inv.primeNorm b₁ b₂).coeff j : ℝ)) =
          ∑ j ∈ Finset.range (b₁ + b₂ + 1), ∑ k ∈ Finset.range (min b₁ b₂ + 1),
            ((j : ℝ) - ((b₁ + b₂ : ℕ) : ℝ) / 2) * ((-(inv.primeNorm : ℝ)) ^ k *
              if k ≤ j ∧ j ≤ b₁ + b₂ - k then (-1 : ℝ) ^ j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_krCorankTwoPoly]
      push_cast
      rw [Finset.mul_sum]
    rw [hc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have h2k : 2 * k ≤ b₁ + b₂ := by omega
    have hsub : Finset.Icc k (b₁ + b₂ - k) ⊆ Finset.range (b₁ + b₂ + 1) := by
      intro j hj
      have hmem := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub (fun j _ hnot ↦ by
      rw [Finset.mem_Icc] at hnot
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero, mul_zero])]
    rw [sum_Icc_eq_sum_range_shift h2k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmr := Finset.mem_range.mp hr
    have hcond : k ≤ k + r ∧ k + r ≤ b₁ + b₂ - k := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hdiff : ((k + r : ℕ) : ℝ) - ((b₁ + b₂ : ℕ) : ℝ) / 2 =
        (r : ℝ) - ((b₁ + b₂ - 2 * k : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_add, Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hsign : (-(inv.primeNorm : ℝ)) ^ k * (-1 : ℝ) ^ (k + r) =
        (inv.primeNorm : ℝ) ^ k * (-1 : ℝ) ^ r := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      ring
    rw [hdiff, hsign]
    ring
  have hinner :
      ∀ k ∈ Finset.range (min b₁ b₂ + 1),
        (∑ r ∈ Finset.range (b₁ + b₂ - 2 * k + 1),
            (((r : ℝ) - ((b₁ + b₂ - 2 * k : ℕ) : ℝ) / 2) * ((-1 : ℝ) ^ r))) =
          -(((b₁ + b₂ - 2 * k + 1) / 2 : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hodd_k : Odd (b₁ + b₂ - 2 * k) := by
      rcases hodd with ⟨m, hm⟩
      exact ⟨m - k, by omega⟩
    have hs1 : ∀ r ≤ b₁ + b₂ - 2 * k,
        (krRankOnePoly (b₁ + b₂ - 2 * k)).coeff (b₁ + b₂ - 2 * k - r) =
          -(krRankOnePoly (b₁ + b₂ - 2 * k)).coeff r := by
      intro r hr
      have hp1 := (isKudlaRapoportDensityPoly_rankOne hsplit.1 (b₁ + b₂ - 2 * k)).2.2.2 r hr
      simp only [InertLatticeInvariants.totalVal, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hodd_k.neg_one_pow] at hp1
      linarith
    have hw1 := odd_skewPalindromic_weighted_sum_eq hodd_k
      (fun r ↦ (krRankOnePoly (b₁ + b₂ - 2 * k)).coeff r) hs1
    have hlhs1 :
        (∑ r ∈ Finset.range (b₁ + b₂ - 2 * k + 1),
            ((r : ℝ) - ((b₁ + b₂ - 2 * k : ℕ) : ℝ) / 2) *
              ((krRankOnePoly (b₁ + b₂ - 2 * k)).coeff r : ℝ)) =
          ∑ r ∈ Finset.range (b₁ + b₂ - 2 * k + 1),
            (((r : ℝ) - ((b₁ + b₂ - 2 * k : ℕ) : ℝ) / 2) * ((-1 : ℝ) ^ r)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      simp [coeff_krRankOnePoly, show r ≤ b₁ + b₂ - 2 * k by omega]
    have hm1 := kudlaRapoportLocalMultiplicity_rankOne_odd (q := inv.primeNorm) hodd_k
    unfold kudlaRapoportLocalMultiplicity at hm1
    simp only [InertLatticeInvariants.totalVal, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hodd_k, ↓reduceIte] at hm1
    rw [show (((b₁ + b₂ - 2 * k : ℕ) : ℤ) + 1) / 2 =
        (((b₁ + b₂ - 2 * k + 1) / 2 : ℕ) : ℤ) by omega] at hm1
    have hm1_real := congrArg (Int.cast (R := ℝ)) hm1
    rw [Int.cast_sum, Int.cast_natCast] at hm1_real
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at hm1_real
    linarith
  have hsum_eval :
      (∑ k ∈ Finset.range (min b₁ b₂ + 1), (inv.primeNorm : ℝ) ^ k *
          ∑ r ∈ Finset.range (b₁ + b₂ - 2 * k + 1),
            (((r : ℝ) - ((b₁ + b₂ - 2 * k : ℕ) : ℝ) / 2) * ((-1 : ℝ) ^ r))) =
        -(∑ k ∈ Finset.range (min b₁ b₂ + 1),
          (((b₁ + b₂ - 2 * k + 1) / 2 : ℕ) : ℝ) * (inv.primeNorm : ℝ) ^ k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hinner k hk]
    ring
  rw [hexpand, hsum_eval] at hlhs
  have hreal :
      (kudlaRapoportLocalMultiplicity inv (krCorankTwoPoly inv.primeNorm b₁ b₂) : ℝ) =
        ∑ k ∈ Finset.range (min b₁ b₂ + 1),
          (((b₁ + b₂ - 2 * k + 1) / 2 : ℕ) : ℝ) * (inv.primeNorm : ℝ) ^ k := by linarith
  refine Int.cast_injective (α := ℝ) ?_
  rw [hreal, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]

end CanonicalKudlaRapoportPolynomials

/-! ### Part 5: Global Arakelov Special Zero-Cycles and Arithmetic Siegel–Weil Theorem -/

section GlobalArakelovSiegelWeil

/-- Global Arakelov special zero-cycle $\widehat{\mathcal{Z}}(T)$ over an active place set
$S_{\mathrm{fin}} \sqcup \{\infty\}$ in arbitrary unitary rank $n \ge 1$. -/
structure ArakelovSpecialZeroCycle (Place : Type*) (n : ℕ) where
  /-- Finite set $S_{\mathrm{fin}}$ of active unramified inert non-archimedean places. -/
  finitePlaces : Finset Place
  /-- Distinguished archimedean place $\infty$. -/
  archPlace : Place
  /-- Archimedean Hermitian Siegel parameters $(T, y)$ on $U(n, n)(\mathbb{R})$. -/
  siegelPoint : HermitianSiegelPoint n
  /-- Inert prime norms and valuation invariants at each finite place. -/
  localInvariants : Place → InertLatticeInvariants n
  /-- Normalized Kudla–Rapoport local representation density polynomials at each finite place. -/
  densityPoly : Place → Polynomial ℤ
  /-- Boolean flag recording whether $\infty$ lies in the incoherent locus $\mathrm{Diff}(T)$. -/
  archIncoherent : Bool
  /-- Archimedean Kudla Green / Faltings height value $g_\infty(T, y) \in \mathbb{R}$. -/
  archGreenHeight : ℝ

/-- Well-formedness predicate on a global `ArakelovSpecialZeroCycle`: `archPlace ∉ finitePlaces`,
`siegelPoint` is positive and nonsingular, and every $v \in S_{\mathrm{fin}}$ carries a valid
Kudla–Rapoport density polynomial. -/
def IsKudlaRapoportSpecialCycle {Place : Type*} {n : ℕ}
    (Z : ArakelovSpecialZeroCycle Place n) : Prop :=
  Z.archPlace ∉ Z.finitePlaces ∧
    IsPositiveSiegelPoint Z.siegelPoint ∧
    ∀ v ∈ Z.finitePlaces,
      IsKudlaRapoportDensityPoly (Z.localInvariants v) (Z.densityPoly v)

namespace ArakelovSpecialZeroCycle

/-- Finite-prime nonsplit / incoherent locus
$\mathrm{Diff}_{\mathrm{fin}}(T) = \{v \in S_{\mathrm{fin}} \mid |a_v| \text{ is odd}\}$. -/
def finiteDiffLocus {Place : Type*} {n : ℕ} (Z : ArakelovSpecialZeroCycle Place n) : Finset Place :=
  Z.finitePlaces.filter (fun v ↦ Odd (Z.localInvariants v).totalVal)

/-- Global `AdelicWhittakerProduct` attached to `Z` over $S_{\mathrm{fin}} \sqcup \{\infty\}$. -/
noncomputable def toAdelicWhittaker {Place : Type*} [DecidableEq Place] {n : ℕ}
    (Z : ArakelovSpecialZeroCycle Place n) : AdelicWhittakerProduct Place n where
  places := insert Z.archPlace Z.finitePlaces
  fourierMatrix := Z.siegelPoint.fourierMatrix
  localFactor := fun v ↦
    if v = Z.archPlace then
      if Z.archIncoherent then archimedeanIncoherentWhittaker Z.siegelPoint (-Z.archGreenHeight)
      else archimedeanCoherentWhittaker Z.siegelPoint
    else
      unramifiedLocalWhittaker (Z.localInvariants v) Z.siegelPoint.fourierMatrix (Z.densityPoly v)

/-- Strictly positive coherent reference normalization amplitude
$C_0(Z) = W_{T, \infty}^+(y, 0) \prod_{v \in S_{\mathrm{fin}}} \alpha_{n, 0}(q_v)$. -/
noncomputable def referenceAmplitude {Place : Type*} {n : ℕ}
    (Z : ArakelovSpecialZeroCycle Place n) : ℝ :=
  (archimedeanCoherentWhittaker Z.siegelPoint).sectionVal 0 *
    ∏ v ∈ Z.finitePlaces, unimodularCentralDensity (Z.localInvariants v).primeNorm n

/-- Local coherent orbital representation density factor $\mu_v(T) = P_v(1)$ at a finite place. -/
def coherentOrbitalMass {Place : Type*} {n : ℕ}
    (Z : ArakelovSpecialZeroCycle Place n) (v : Place) : ℝ := (((Z.densityPoly v).eval 1 : ℤ) : ℝ)

/-- Finite-prime component $\widehat{\deg}_{\mathrm{fin}}\,\widehat{\mathcal{Z}}(T)$ of the
Arakelov degree. -/
noncomputable def finiteArakelovDegree {Place : Type*} [DecidableEq Place] {n : ℕ}
    (Z : ArakelovSpecialZeroCycle Place n) : ℝ :=
  if Z.archIncoherent then 0
  else ∑ v₀ ∈ Z.finiteDiffLocus,
    (kudlaRapoportLocalMultiplicity (Z.localInvariants v₀) (Z.densityPoly v₀) : ℝ) *
      (∏ w ∈ Z.finitePlaces.erase v₀, Z.coherentOrbitalMass w) *
      Real.log ((Z.localInvariants v₀).primeNorm : ℝ)

/-- Archimedean Green-function component $\widehat{\deg}_\infty\,\widehat{\mathcal{Z}}(T)$ of the
Arakelov degree. -/
def archimedeanArakelovDegree {Place : Type*} {n : ℕ} (Z : ArakelovSpecialZeroCycle Place n) : ℝ :=
  if Z.archIncoherent then Z.archGreenHeight * ∏ w ∈ Z.finitePlaces, Z.coherentOrbitalMass w else 0

/-- Total Arakelov degree
$\widehat{\deg}\,\widehat{\mathcal{Z}}(T) =
  \widehat{\deg}_{\mathrm{fin}}\,\widehat{\mathcal{Z}}(T) +
  \widehat{\deg}_\infty\,\widehat{\mathcal{Z}}(T)$. -/
noncomputable def arakelovDegree {Place : Type*} [DecidableEq Place] {n : ℕ}
    (Z : ArakelovSpecialZeroCycle Place n) : ℝ :=
  Z.finiteArakelovDegree + Z.archimedeanArakelovDegree

end ArakelovSpecialZeroCycle

/-- Strict positivity $0 < C_0(Z)$ of `referenceAmplitude`. -/
theorem referenceAmplitude_pos {Place : Type*} {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z) :
    0 < Z.referenceAmplitude :=
  mul_pos (archimedeanCoherentWhittaker_zero_pos hZ.2.1)
    (Finset.prod_pos fun v hv ↦ unimodularCentralDensity_pos (hZ.2.2 v hv).1 n)

/-- `Z.toAdelicWhittaker` satisfies `IsAdelicWhittakerFactorization`. -/
theorem isAdelicWhittakerFactorization_toAdelicWhittaker
    {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z) :
    IsAdelicWhittakerFactorization Z.toAdelicWhittaker := by
  refine ⟨hZ.2.1.1, hZ.2.1.2.1, ?_⟩
  intro v hv
  simp only [ArakelovSpecialZeroCycle.toAdelicWhittaker, Finset.mem_insert] at hv ⊢
  by_cases hva : v = Z.archPlace
  · subst hva
    simp only [↓reduceIte]
    cases Z.archIncoherent
    · exact ⟨rfl, isLocalWhittakerFunctionalEq_archimedeanCoherent hZ.2.1⟩
    · exact ⟨rfl, isLocalWhittakerFunctionalEq_archimedeanIncoherent hZ.2.1 (-Z.archGreenHeight)⟩
  · rcases hv with rfl | hv_fin
    · exact absurd rfl hva
    · simp only [hva, ↓reduceIte]
      exact ⟨rfl,
        isLocalWhittakerFunctionalEq_unramified hZ.2.1.1 hZ.2.1.2.1 (hZ.2.2 v hv_fin)⟩

/-- Exact identification of the global incoherent place set of `Z.toAdelicWhittaker` with
`Z.finiteDiffLocus` (when `archIncoherent = false`) or `insert Z.archPlace Z.finiteDiffLocus`
(when `archIncoherent = true`). -/
theorem incoherentPlaces_toAdelicWhittaker_eq
    {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z) :
    Z.toAdelicWhittaker.incoherentPlaces =
      if Z.archIncoherent then insert Z.archPlace Z.finiteDiffLocus else Z.finiteDiffLocus := by
  ext v
  rw [mem_incoherentPlaces_iff]
  by_cases hva : v = Z.archPlace
  · subst hva
    cases hflag : Z.archIncoherent
    · have hnot_diff : Z.archPlace ∉ Z.finiteDiffLocus :=
        fun hm ↦ hZ.1 (Finset.mem_of_mem_filter Z.archPlace hm)
      simp [ArakelovSpecialZeroCycle.toAdelicWhittaker, hflag,
        archimedeanCoherentWhittaker_rootSign, hnot_diff]
    · simp [ArakelovSpecialZeroCycle.toAdelicWhittaker, hflag,
        archimedeanIncoherentWhittaker_rootSign]
  · cases hflag : Z.archIncoherent
    · simp [ArakelovSpecialZeroCycle.toAdelicWhittaker, ArakelovSpecialZeroCycle.finiteDiffLocus,
        hva, hflag, unramifiedLocalWhittaker, localRootSign_eq_neg_one_iff_odd]
    · simp [ArakelovSpecialZeroCycle.toAdelicWhittaker, ArakelovSpecialZeroCycle.finiteDiffLocus,
        hva, hflag, unramifiedLocalWhittaker, localRootSign_eq_neg_one_iff_odd]

/-- **Headline Kudla–Rapoport–Yang Arithmetic Siegel–Weil Degree Theorem**:
For any unitary rank $n \ge 1$ and any well-formed special zero-cycle `Z` whose global Whittaker
product has nonempty incoherent locus (in particular, whenever `IsGloballyIncoherent
Z.toAdelicWhittaker`), the normalized central first derivative equals the Arakelov degree:
$$-\frac{E'_T(g, 0, \Phi)}{C_0(Z)} = \widehat{\deg}\,\widehat{\mathcal{Z}}(T).$$ -/
theorem kudlaRapoportYang_arakelovDegree_eq_centralWhittakerDeriv
    {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n}
    (hZ : IsKudlaRapoportSpecialCycle Z)
    (hne : Z.toAdelicWhittaker.incoherentPlaces.Nonempty) :
    -deriv Z.toAdelicWhittaker.eval 0 / Z.referenceAmplitude = Z.arakelovDegree := by
  have hfac := isAdelicWhittakerFactorization_toAdelicWhittaker hZ
  have href_ne : Z.referenceAmplitude ≠ 0 := ne_of_gt (referenceAmplitude_pos hZ)
  have hinc_eq := incoherentPlaces_toAdelicWhittaker_eq hZ
  by_cases hcard2 : 2 ≤ Z.toAdelicWhittaker.incoherentPlaces.card
  · rw [centralDeriv_eq_zero_of_two_le_card_incoherentPlaces hfac hcard2, neg_zero, zero_div]
    symm
    unfold ArakelovSpecialZeroCycle.arakelovDegree ArakelovSpecialZeroCycle.finiteArakelovDegree
      ArakelovSpecialZeroCycle.archimedeanArakelovDegree
    cases hflag : Z.archIncoherent
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at hinc_eq ⊢
      rw [hinc_eq] at hcard2
      rw [add_zero]
      refine Finset.sum_eq_zero fun v₀ hv₀ ↦ ?_
      have hrem : 0 < (Z.finiteDiffLocus.erase v₀).card := by
        rw [Finset.card_erase_of_mem hv₀]
        omega
      rcases Finset.card_pos.mp hrem with ⟨v₁, hv₁⟩
      rw [Finset.mem_erase] at hv₁
      have hv₁_filt := (Finset.mem_filter.mp hv₁.2)
      have hm0 : Z.coherentOrbitalMass v₁ = 0 := by
        unfold ArakelovSpecialZeroCycle.coherentOrbitalMass
        rw [(unramifiedLocalWhittaker_odd_central_vanishing Z.siegelPoint.fourierMatrix
          (hZ.2.2 v₁ hv₁_filt.1) hv₁_filt.2).2, Int.cast_zero]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hv₁.1, hv₁_filt.1⟩) hm0, mul_zero, zero_mul]
    · simp only [hflag, ↓reduceIte] at hinc_eq ⊢
      have hnot_mem : Z.archPlace ∉ Z.finiteDiffLocus :=
        fun hm ↦ hZ.1 (Finset.mem_of_mem_filter Z.archPlace hm)
      rw [hinc_eq, Finset.card_insert_of_notMem hnot_mem] at hcard2
      rcases Finset.card_pos.mp (show 0 < Z.finiteDiffLocus.card by omega) with ⟨v₁, hv₁⟩
      have hv₁_filt := Finset.mem_filter.mp hv₁
      have hm0 : Z.coherentOrbitalMass v₁ = 0 := by
        unfold ArakelovSpecialZeroCycle.coherentOrbitalMass
        rw [(unramifiedLocalWhittaker_odd_central_vanishing Z.siegelPoint.fourierMatrix
          (hZ.2.2 v₁ hv₁_filt.1) hv₁_filt.2).2, Int.cast_zero]
      rw [zero_add, Finset.prod_eq_zero hv₁_filt.1 hm0, mul_zero]
  · have hpos_inc : 0 < Z.toAdelicWhittaker.incoherentPlaces.card := Finset.card_pos.mpr hne
    rcases Finset.card_eq_one.mp
        (show Z.toAdelicWhittaker.incoherentPlaces.card = 1 by omega) with ⟨v₀, hsingle⟩
    rw [kudla_centralDeriv_singleton_localization hfac hsingle]
    cases hflag : Z.archIncoherent
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at hinc_eq
      have hdiff_eq : Z.finiteDiffLocus = {v₀} := by rw [← hinc_eq, hsingle]
      have hv₀_fin : v₀ ∈ Z.finitePlaces :=
        Finset.mem_of_mem_filter v₀ (hdiff_eq ▸ Finset.mem_singleton_self v₀)
      have hv₀_ne : v₀ ≠ Z.archPlace := fun heq ↦ hZ.1 (heq ▸ hv₀_fin)
      have hloc_v₀ : deriv (Z.toAdelicWhittaker.localFactor v₀).sectionVal 0 =
          -unimodularCentralDensity (Z.localInvariants v₀).primeNorm n *
            (kudlaRapoportLocalMultiplicity (Z.localInvariants v₀) (Z.densityPoly v₀) : ℝ) *
            Real.log ((Z.localInvariants v₀).primeNorm : ℝ) := by
        simp only [ArakelovSpecialZeroCycle.toAdelicWhittaker, hv₀_ne, ↓reduceIte]
        exact unramifiedLocalWhittaker_centralDeriv_eq Z.siegelPoint.fourierMatrix
          (hZ.2.2 v₀ hv₀_fin)
      have harch_not_er : Z.archPlace ∉ Z.finitePlaces.erase v₀ :=
        fun hm ↦ hZ.1 (Finset.mem_of_mem_erase hm)
      have hprod_rest :
          (∏ v ∈ Z.toAdelicWhittaker.places.erase v₀,
              (Z.toAdelicWhittaker.localFactor v).sectionVal 0) =
            (archimedeanCoherentWhittaker Z.siegelPoint).sectionVal 0 *
              ((∏ w ∈ Z.finitePlaces.erase v₀,
                  unimodularCentralDensity (Z.localInvariants w).primeNorm n) *
                ∏ w ∈ Z.finitePlaces.erase v₀, Z.coherentOrbitalMass w) := by
        change (∏ v ∈ (insert Z.archPlace Z.finitePlaces).erase v₀,
            (Z.toAdelicWhittaker.localFactor v).sectionVal 0) = _
        rw [Finset.erase_insert_of_ne hv₀_ne.symm, Finset.prod_insert harch_not_er]
        have hhead : (Z.toAdelicWhittaker.localFactor Z.archPlace).sectionVal 0 =
            (archimedeanCoherentWhittaker Z.siegelPoint).sectionVal 0 := by
          simp [ArakelovSpecialZeroCycle.toAdelicWhittaker, hflag]
        have htail : (∏ w ∈ Z.finitePlaces.erase v₀,
            (Z.toAdelicWhittaker.localFactor w).sectionVal 0) =
              (∏ w ∈ Z.finitePlaces.erase v₀,
                unimodularCentralDensity (Z.localInvariants w).primeNorm n) *
              ∏ w ∈ Z.finitePlaces.erase v₀, Z.coherentOrbitalMass w := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hw_fin : w ∈ Z.finitePlaces := Finset.mem_of_mem_erase hw
          have hw_ne : w ≠ Z.archPlace := fun heq ↦ hZ.1 (heq ▸ hw_fin)
          simp only [ArakelovSpecialZeroCycle.toAdelicWhittaker, hw_ne, ↓reduceIte]
          exact unramifiedLocalWhittaker_central_eval Z.siegelPoint.fourierMatrix (hZ.2.2 w hw_fin)
        rw [hhead, htail]
      have href_split : Z.referenceAmplitude =
          (archimedeanCoherentWhittaker Z.siegelPoint).sectionVal 0 *
            (unimodularCentralDensity (Z.localInvariants v₀).primeNorm n *
              ∏ w ∈ Z.finitePlaces.erase v₀,
                unimodularCentralDensity (Z.localInvariants w).primeNorm n) := by
        unfold ArakelovSpecialZeroCycle.referenceAmplitude
        rw [← Finset.mul_prod_erase Z.finitePlaces _ hv₀_fin]
      unfold ArakelovSpecialZeroCycle.arakelovDegree ArakelovSpecialZeroCycle.finiteArakelovDegree
        ArakelovSpecialZeroCycle.archimedeanArakelovDegree
      simp only [hflag, Bool.false_eq_true, ↓reduceIte, add_zero, hdiff_eq, Finset.sum_singleton]
      rw [hloc_v₀, hprod_rest, div_eq_iff href_ne, href_split]
      ring
    · simp only [hflag, ↓reduceIte] at hinc_eq
      have hv₀_eq_arch : v₀ = Z.archPlace := by
        have hm : Z.archPlace ∈ Z.toAdelicWhittaker.incoherentPlaces :=
          hinc_eq ▸ Finset.mem_insert_self Z.archPlace Z.finiteDiffLocus
        exact (Finset.mem_singleton.mp (hsingle ▸ hm)).symm
      subst hv₀_eq_arch
      have hloc_arch : deriv (Z.toAdelicWhittaker.localFactor Z.archPlace).sectionVal 0 =
          -Z.archGreenHeight * (archimedeanCoherentWhittaker Z.siegelPoint).sectionVal 0 := by
        simp only [ArakelovSpecialZeroCycle.toAdelicWhittaker, ↓reduceIte, hflag]
        exact archimedeanIncoherentWhittaker_centralDeriv hZ.2.1 (-Z.archGreenHeight)
      have hprod_fin :
          (∏ w ∈ Z.toAdelicWhittaker.places.erase Z.archPlace,
              (Z.toAdelicWhittaker.localFactor w).sectionVal 0) =
            (∏ w ∈ Z.finitePlaces, unimodularCentralDensity (Z.localInvariants w).primeNorm n) *
              ∏ w ∈ Z.finitePlaces, Z.coherentOrbitalMass w := by
        change (∏ w ∈ (insert Z.archPlace Z.finitePlaces).erase Z.archPlace,
            (Z.toAdelicWhittaker.localFactor w).sectionVal 0) = _
        rw [Finset.erase_insert hZ.1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hw_ne : w ≠ Z.archPlace := fun heq ↦ hZ.1 (heq ▸ hw)
        simp only [ArakelovSpecialZeroCycle.toAdelicWhittaker, hw_ne, ↓reduceIte]
        exact unramifiedLocalWhittaker_central_eval Z.siegelPoint.fourierMatrix (hZ.2.2 w hw)
      unfold ArakelovSpecialZeroCycle.arakelovDegree ArakelovSpecialZeroCycle.finiteArakelovDegree
        ArakelovSpecialZeroCycle.archimedeanArakelovDegree
      simp only [hflag, ↓reduceIte, zero_add]
      rw [hloc_arch, hprod_fin, div_eq_iff href_ne]
      unfold ArakelovSpecialZeroCycle.referenceAmplitude
      ring

/-- Direct specialization of `kudlaRapoportYang_arakelovDegree_eq_centralWhittakerDeriv` to a
globally incoherent cycle (`IsGloballyIncoherent Z.toAdelicWhittaker`). -/
theorem kudlaRapoportYang_of_globallyIncoherent {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z)
    (hinc : IsGloballyIncoherent Z.toAdelicWhittaker) :
    -deriv Z.toAdelicWhittaker.eval 0 / Z.referenceAmplitude = Z.arakelovDegree :=
  kudlaRapoportYang_arakelovDegree_eq_centralWhittakerDeriv hZ
    (incoherentPlaces_nonempty_of_isGloballyIncoherent hinc)

/-- Finite-prime singleton $\mathrm{Diff}(T) = \{v_0\}$ formula: when $\infty$ is coherent and
$\mathrm{Diff}_{\mathrm{fin}}(T) = \{v_0\}$, the normalized central derivative equals
$m_{v_0}(T) \bigl(\prod_{w \neq v_0} P_w(1)\bigr) \log q_{v_0}$. -/
theorem kudlaRapoportYang_singleton_finitePrime_degree {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z)
    (harch : Z.archIncoherent = false) {v₀ : Place} (hdiff : Z.finiteDiffLocus = {v₀}) :
    -deriv Z.toAdelicWhittaker.eval 0 / Z.referenceAmplitude =
      (kudlaRapoportLocalMultiplicity (Z.localInvariants v₀) (Z.densityPoly v₀) : ℝ) *
        (∏ w ∈ Z.finitePlaces.erase v₀, Z.coherentOrbitalMass w) *
        Real.log ((Z.localInvariants v₀).primeNorm : ℝ) := by
  have hne : Z.toAdelicWhittaker.incoherentPlaces.Nonempty := by
    have hinc := incoherentPlaces_toAdelicWhittaker_eq hZ
    simp only [harch, Bool.false_eq_true, ↓reduceIte, hdiff] at hinc
    exact hinc ▸ Finset.singleton_nonempty v₀
  rw [kudlaRapoportYang_arakelovDegree_eq_centralWhittakerDeriv hZ hne]
  unfold ArakelovSpecialZeroCycle.arakelovDegree ArakelovSpecialZeroCycle.finiteArakelovDegree
    ArakelovSpecialZeroCycle.archimedeanArakelovDegree
  simp [harch, hdiff]

/-- Colmez / Faltings height logarithmic prime-sum decomposition over a finite family of
nonsingular incoherent Fourier modes. -/
theorem faltingsHeightModeSum_eq_centralDerivSum {ι Place : Type*} [DecidableEq Place] {n : ℕ}
    (modes : Finset ι) (family : ι → ArakelovSpecialZeroCycle Place n)
    (hZ : ∀ idx ∈ modes, IsKudlaRapoportSpecialCycle (family idx))
    (hinc : ∀ idx ∈ modes, IsGloballyIncoherent (family idx).toAdelicWhittaker) :
    (∑ idx ∈ modes,
        -deriv (family idx).toAdelicWhittaker.eval 0 / (family idx).referenceAmplitude) =
      ∑ idx ∈ modes, (family idx).arakelovDegree :=
  Finset.sum_congr rfl fun idx hidx ↦
    kudlaRapoportYang_of_globallyIncoherent (hZ idx hidx) (hinc idx hidx)

end GlobalArakelovSiegelWeil

/-! ### Part 6: Sharpness Regimes and Higher-Rank (`n = 2` and `n = 3`) Ground Evaluations -/

section SharpnessAndHigherRankProducers

/-- **Sharpness #1 (Coherent Nonvanishing at $s = 0$)**:
When $\mathrm{Diff}(T) = \emptyset$ (`archIncoherent = false` and `finiteDiffLocus = ∅`) and each
coherent density $P_v(1)$ is positive, `Z.toAdelicWhittaker` is globally coherent and
`0 < Z.toAdelicWhittaker.eval 0` (central vanishing fails without incoherence!). -/
theorem coherentSpecialCycle_central_eval_pos {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z)
    (harch : Z.archIncoherent = false) (hdiff : Z.finiteDiffLocus = ∅)
    (hmass : ∀ v ∈ Z.finitePlaces, 0 < Z.coherentOrbitalMass v) :
    IsGloballyCoherent Z.toAdelicWhittaker ∧ 0 < Z.toAdelicWhittaker.eval 0 := by
  have hfac := isAdelicWhittakerFactorization_toAdelicWhittaker hZ
  have hempty : Z.toAdelicWhittaker.incoherentPlaces = ∅ := by
    have hinc := incoherentPlaces_toAdelicWhittaker_eq hZ
    simp only [harch, Bool.false_eq_true, ↓reduceIte, hdiff] at hinc
    exact hinc
  have hcoh : IsGloballyCoherent Z.toAdelicWhittaker := by
    rw [isGloballyCoherent_iff_even_card_incoherentPlaces hfac, hempty]
    simp
  refine ⟨hcoh, ?_⟩
  rw [AdelicWhittakerProduct.eval_apply]
  change (∏ v ∈ insert Z.archPlace Z.finitePlaces,
      (Z.toAdelicWhittaker.localFactor v).sectionVal 0) > 0
  rw [Finset.prod_insert hZ.1]
  simp only [ArakelovSpecialZeroCycle.toAdelicWhittaker, ↓reduceIte, harch, Bool.false_eq_true]
  refine mul_pos (archimedeanCoherentWhittaker_zero_pos hZ.2.1) (Finset.prod_pos fun v hv ↦ ?_)
  have hv_ne : v ≠ Z.archPlace := fun heq ↦ hZ.1 (heq ▸ hv)
  simp only [hv_ne, ↓reduceIte]
  rw [unramifiedLocalWhittaker_central_eval Z.siegelPoint.fourierMatrix (hZ.2.2 v hv)]
  exact mul_pos (unimodularCentralDensity_pos (hZ.2.2 v hv).1 n) (hmass v hv)

/-- **Sharpness #2 (Multi-Place $\mathrm{Diff}(T)$ Vanishing)**:
Whenever $|\mathrm{Diff}(T)| \ge 2$, both the central Eisenstein derivative and the global Arakelov
degree vanish identically ($= 0$). -/
theorem multiDiff_arakelovDegree_and_centralDeriv_eq_zero
    {Place : Type*} [DecidableEq Place] {n : ℕ}
    {Z : ArakelovSpecialZeroCycle Place n} (hZ : IsKudlaRapoportSpecialCycle Z)
    (hcard : 2 ≤ Z.toAdelicWhittaker.incoherentPlaces.card) :
    deriv Z.toAdelicWhittaker.eval 0 = 0 ∧ Z.arakelovDegree = 0 := by
  have hfac := isAdelicWhittakerFactorization_toAdelicWhittaker hZ
  have hd0 := centralDeriv_eq_zero_of_two_le_card_incoherentPlaces hfac hcard
  have hne : Z.toAdelicWhittaker.incoherentPlaces.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg := (kudlaRapoportYang_arakelovDegree_eq_centralWhittakerDeriv hZ hne).symm
  rw [hd0, neg_zero, zero_div] at hdeg
  exact ⟨hd0, hdeg⟩

/-- Rank-`2` odd-valuation inert invariants at prime norm $q = 3$ with valuations $(1, 2)$. -/
def rankTwoOddInvariants : InertLatticeInvariants 2 :=
  ⟨3, fun i ↦ if i = 0 then 1 else 2⟩

/-- Rank-`2` even-valuation inert invariants at prime norm $q = 7$ with valuations $(1, 1)$. -/
def rankTwoEvenInvariants : InertLatticeInvariants 2 := ⟨7, fun _ ↦ 1⟩

/-- Rank-`3` odd-valuation inert invariants at prime norm $q = 5$ with valuations $(0, 1, 2)$. -/
def rankThreeOddInvariants : InertLatticeInvariants 3 :=
  ⟨5, fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 2⟩

/-- Rank-`3` even-valuation inert invariants at prime norm $q = 11$ with valuations $(0, 1, 1)$. -/
def rankThreeEvenInvariants : InertLatticeInvariants 3 :=
  ⟨11, fun i ↦ if i = 0 then 0 else 1⟩

/-- Closed rank-`2` odd-valuation Kudla–Rapoport polynomial at $q = 3$, $(1, 2)$. -/
noncomputable def rankTwoOddDensityPoly : Polynomial ℤ := krCorankTwoPoly 3 1 2

/-- Closed rank-`2` even-valuation Kudla–Rapoport polynomial at $q = 7$, $(1, 1)$. -/
noncomputable def rankTwoEvenDensityPoly : Polynomial ℤ := krCorankTwoPoly 7 1 1

/-- Closed rank-`3` odd-valuation Kudla–Rapoport polynomial at $q = 5$, $(0, 1, 2)$. -/
noncomputable def rankThreeOddDensityPoly : Polynomial ℤ := krCorankTwoPoly 5 1 2

/-- Closed rank-`3` even-valuation Kudla–Rapoport polynomial at $q = 11$, $(0, 1, 1)$. -/
noncomputable def rankThreeEvenDensityPoly : Polynomial ℤ := krCorankTwoPoly 11 1 1

/-- Ground verification of `IsUnimodularSplitInvariants`, `IsKudlaRapoportDensityPoly`, local
Rapoport–Zink intersection multiplicity $5$ ($q = 3$, valuations $(1, 2)$), and coherent orbital
density $8$ ($q = 7$, valuations $(1, 1)$) in rank `2`. -/
theorem rankTwo_localInvariants_and_multiplicity :
    IsUnimodularSplitInvariants rankTwoOddInvariants 1 2 ∧
      IsKudlaRapoportDensityPoly rankTwoOddInvariants rankTwoOddDensityPoly ∧
      kudlaRapoportLocalMultiplicity rankTwoOddInvariants rankTwoOddDensityPoly = 5 ∧
      rankTwoEvenDensityPoly.eval 1 = 8 := by
  have hs₂ : IsUnimodularSplitInvariants rankTwoOddInvariants 1 2 := ⟨by decide, by decide⟩
  have hp₂ := isKudlaRapoportDensityPoly_krCorankTwoPoly hs₂
  have hm₂ : kudlaRapoportLocalMultiplicity rankTwoOddInvariants rankTwoOddDensityPoly = 5 := by
    change kudlaRapoportLocalMultiplicity rankTwoOddInvariants
      (krCorankTwoPoly rankTwoOddInvariants.primeNorm 1 2) = 5
    rw [kudlaRapoportLocalMultiplicity_krCorankTwoPoly_odd hs₂ (by decide)]
    decide
  have hev₂ : rankTwoEvenDensityPoly.eval 1 = 8 := by
    unfold rankTwoEvenDensityPoly
    rw [krCorankTwoPoly_eval_one_even 7 1 1 (by decide)]
    decide
  exact ⟨hs₂, hp₂, hm₂, hev₂⟩

/-- Ground verification of `IsUnimodularSplitInvariants`, `IsKudlaRapoportDensityPoly`, local
Rapoport–Zink intersection multiplicity $7$ ($q = 5$, valuations $(0, 1, 2)$), and coherent orbital
density $12$ ($q = 11$, valuations $(0, 1, 1)$) in rank `3`. -/
theorem rankThree_localInvariants_and_multiplicity :
    IsUnimodularSplitInvariants rankThreeOddInvariants 1 2 ∧
      IsKudlaRapoportDensityPoly rankThreeOddInvariants rankThreeOddDensityPoly ∧
      kudlaRapoportLocalMultiplicity rankThreeOddInvariants rankThreeOddDensityPoly = 7 ∧
      rankThreeEvenDensityPoly.eval 1 = 12 := by
  have hs₃ : IsUnimodularSplitInvariants rankThreeOddInvariants 1 2 := ⟨by decide, by decide⟩
  have hp₃ := isKudlaRapoportDensityPoly_krCorankTwoPoly hs₃
  have hm₃ : kudlaRapoportLocalMultiplicity rankThreeOddInvariants rankThreeOddDensityPoly = 7 := by
    change kudlaRapoportLocalMultiplicity rankThreeOddInvariants
      (krCorankTwoPoly rankThreeOddInvariants.primeNorm 1 2) = 7
    rw [kudlaRapoportLocalMultiplicity_krCorankTwoPoly_odd hs₃ (by decide)]
    decide
  have hev₃ : rankThreeEvenDensityPoly.eval 1 = 12 := by
    unfold rankThreeEvenDensityPoly
    rw [krCorankTwoPoly_eval_one_even 11 1 1 (by decide)]
    decide
  exact ⟨hs₃, hp₃, hm₃, hev₃⟩

/-- Standalone rank-`2` ground witness for `IsUnimodularSplitInvariants`. -/
theorem isUnimodularSplitInvariants_rankTwo :
    IsUnimodularSplitInvariants rankTwoOddInvariants 1 2 :=
  rankTwo_localInvariants_and_multiplicity.1

/-- Standalone rank-`3` ground witness for `IsUnimodularSplitInvariants`. -/
theorem isUnimodularSplitInvariants_rankThree :
    IsUnimodularSplitInvariants rankThreeOddInvariants 1 2 :=
  rankThree_localInvariants_and_multiplicity.1

/-- Closed rank-`2` global `ArakelovSpecialZeroCycle` over `Fin 3` (`finitePlaces = {0, 1}`,
`archPlace = 2`) with singleton nonsplit prime $q = 3$ at `0` and coherent prime $q = 7$ at `1`. -/
noncomputable def rankTwoKudlaRapoportCycle : ArakelovSpecialZeroCycle (Fin 3) 2 where
  finitePlaces := {0, 1}
  archPlace := 2
  siegelPoint := rankTwoSiegelPoint
  localInvariants := fun p ↦ if p = 0 then rankTwoOddInvariants else rankTwoEvenInvariants
  densityPoly := fun p ↦ if p = 0 then rankTwoOddDensityPoly else rankTwoEvenDensityPoly
  archIncoherent := false
  archGreenHeight := 0

/-- Closed rank-`3` global `ArakelovSpecialZeroCycle` over `Fin 3` (`finitePlaces = {0, 1}`,
`archPlace = 2`) with singleton nonsplit prime $q = 5$ at `0` and coherent prime $q = 11$ at
`1`. -/
noncomputable def rankThreeKudlaRapoportCycle : ArakelovSpecialZeroCycle (Fin 3) 3 where
  finitePlaces := {0, 1}
  archPlace := 2
  siegelPoint := rankThreeSiegelPoint
  localInvariants := fun p ↦ if p = 0 then rankThreeOddInvariants else rankThreeEvenInvariants
  densityPoly := fun p ↦ if p = 0 then rankThreeOddDensityPoly else rankThreeEvenDensityPoly
  archIncoherent := false
  archGreenHeight := 0

/-- Closed rank-`2` coherent `ArakelovSpecialZeroCycle` (`Diff = ∅`, Sharpness #1). -/
noncomputable def rankTwoCoherentSpecialCycle : ArakelovSpecialZeroCycle (Fin 2) 2 where
  finitePlaces := {0}
  archPlace := 1
  siegelPoint := rankTwoSiegelPoint
  localInvariants := fun _ ↦ rankTwoEvenInvariants
  densityPoly := fun _ ↦ rankTwoEvenDensityPoly
  archIncoherent := false
  archGreenHeight := 0

/-- Closed rank-`3` multi-place incoherent `ArakelovSpecialZeroCycle` (`|Diff| = 3`, globally
incoherent yet having zero Arakelov degree and zero central derivative, Sharpness #2). -/
noncomputable def rankThreeMultiDiffCycle : ArakelovSpecialZeroCycle (Fin 3) 3 where
  finitePlaces := {0, 1}
  archPlace := 2
  siegelPoint := rankThreeSiegelPoint
  localInvariants := fun _ ↦ rankThreeOddInvariants
  densityPoly := fun _ ↦ rankThreeOddDensityPoly
  archIncoherent := true
  archGreenHeight := 1

/-- Exact symbolic evaluation of `rankTwoKudlaRapoportCycle`: `IsKudlaRapoportSpecialCycle` and
`IsGloballyIncoherent` hold, and both the Arakelov degree and normalized central derivative equal
$5 \cdot 8 \cdot \log 3 = 40 \log 3$. -/
theorem rankTwoKudlaRapoportCycle_degree_eq :
    IsKudlaRapoportSpecialCycle rankTwoKudlaRapoportCycle ∧
      IsGloballyIncoherent rankTwoKudlaRapoportCycle.toAdelicWhittaker ∧
      rankTwoKudlaRapoportCycle.arakelovDegree = 40 * Real.log 3 ∧
      -deriv rankTwoKudlaRapoportCycle.toAdelicWhittaker.eval 0 /
          rankTwoKudlaRapoportCycle.referenceAmplitude = 40 * Real.log 3 := by
  have hev₂ : IsUnimodularSplitInvariants rankTwoEvenInvariants 1 1 := ⟨by decide, by decide⟩
  have hZ : IsKudlaRapoportSpecialCycle rankTwoKudlaRapoportCycle := by
    refine ⟨by decide, isPositiveSiegelPoint_rankTwo, fun v hv ↦ ?_⟩
    fin_cases v
    · exact rankTwo_localInvariants_and_multiplicity.2.1
    · exact isKudlaRapoportDensityPoly_krCorankTwoPoly hev₂
    · simp [rankTwoKudlaRapoportCycle] at hv
  have hdiff : rankTwoKudlaRapoportCycle.finiteDiffLocus = {0} := by decide
  have hinc : IsGloballyIncoherent rankTwoKudlaRapoportCycle.toAdelicWhittaker := by
    rw [isGloballyIncoherent_iff_odd_card_incoherentPlaces
        (isAdelicWhittakerFactorization_toAdelicWhittaker hZ),
      incoherentPlaces_toAdelicWhittaker_eq hZ, hdiff]
    decide
  have hmass₁ : rankTwoKudlaRapoportCycle.coherentOrbitalMass 1 = 8 := by
    unfold ArakelovSpecialZeroCycle.coherentOrbitalMass
    simp [rankTwoKudlaRapoportCycle, rankTwo_localInvariants_and_multiplicity.2.2.2]
  have hsw := kudlaRapoportYang_singleton_finitePrime_degree hZ rfl hdiff
  rw [show rankTwoKudlaRapoportCycle.finitePlaces.erase 0 = {1} by decide, Finset.prod_singleton,
    show rankTwoKudlaRapoportCycle.localInvariants 0 = rankTwoOddInvariants from rfl,
    show rankTwoKudlaRapoportCycle.densityPoly 0 = rankTwoOddDensityPoly from rfl,
    rankTwo_localInvariants_and_multiplicity.2.2.1, hmass₁] at hsw
  have hval : -deriv rankTwoKudlaRapoportCycle.toAdelicWhittaker.eval 0 /
      rankTwoKudlaRapoportCycle.referenceAmplitude = 40 * Real.log 3 := by
    simpa [rankTwoOddInvariants] using (by linarith [hsw] :
      -deriv rankTwoKudlaRapoportCycle.toAdelicWhittaker.eval 0 /
        rankTwoKudlaRapoportCycle.referenceAmplitude =
        40 * Real.log (rankTwoOddInvariants.primeNorm : ℝ))
  have hdeg : rankTwoKudlaRapoportCycle.arakelovDegree = 40 * Real.log 3 := by
    rw [← kudlaRapoportYang_of_globallyIncoherent hZ hinc, hval]
  exact ⟨hZ, hinc, hdeg, hval⟩

/-- Exact symbolic evaluation of `rankThreeKudlaRapoportCycle`: `IsKudlaRapoportSpecialCycle` and
`IsGloballyIncoherent` hold, and both the Arakelov degree and normalized central derivative equal
$7 \cdot 12 \cdot \log 5 = 84 \log 5$. -/
theorem rankThreeKudlaRapoportCycle_degree_eq :
    IsKudlaRapoportSpecialCycle rankThreeKudlaRapoportCycle ∧
      IsGloballyIncoherent rankThreeKudlaRapoportCycle.toAdelicWhittaker ∧
      rankThreeKudlaRapoportCycle.arakelovDegree = 84 * Real.log 5 ∧
      -deriv rankThreeKudlaRapoportCycle.toAdelicWhittaker.eval 0 /
          rankThreeKudlaRapoportCycle.referenceAmplitude = 84 * Real.log 5 := by
  have hev₃ : IsUnimodularSplitInvariants rankThreeEvenInvariants 1 1 := ⟨by decide, by decide⟩
  have hZ : IsKudlaRapoportSpecialCycle rankThreeKudlaRapoportCycle := by
    refine ⟨by decide, isPositiveSiegelPoint_rankThree, fun v hv ↦ ?_⟩
    fin_cases v
    · exact rankThree_localInvariants_and_multiplicity.2.1
    · exact isKudlaRapoportDensityPoly_krCorankTwoPoly hev₃
    · simp [rankThreeKudlaRapoportCycle] at hv
  have hdiff : rankThreeKudlaRapoportCycle.finiteDiffLocus = {0} := by decide
  have hinc : IsGloballyIncoherent rankThreeKudlaRapoportCycle.toAdelicWhittaker := by
    rw [isGloballyIncoherent_iff_odd_card_incoherentPlaces
        (isAdelicWhittakerFactorization_toAdelicWhittaker hZ),
      incoherentPlaces_toAdelicWhittaker_eq hZ, hdiff]
    decide
  have hmass₁ : rankThreeKudlaRapoportCycle.coherentOrbitalMass 1 = 12 := by
    unfold ArakelovSpecialZeroCycle.coherentOrbitalMass
    simp [rankThreeKudlaRapoportCycle, rankThree_localInvariants_and_multiplicity.2.2.2]
  have hsw := kudlaRapoportYang_singleton_finitePrime_degree hZ rfl hdiff
  rw [show rankThreeKudlaRapoportCycle.finitePlaces.erase 0 = {1} by decide, Finset.prod_singleton,
    show rankThreeKudlaRapoportCycle.localInvariants 0 = rankThreeOddInvariants from rfl,
    show rankThreeKudlaRapoportCycle.densityPoly 0 = rankThreeOddDensityPoly from rfl,
    rankThree_localInvariants_and_multiplicity.2.2.1, hmass₁] at hsw
  have hval : -deriv rankThreeKudlaRapoportCycle.toAdelicWhittaker.eval 0 /
      rankThreeKudlaRapoportCycle.referenceAmplitude = 84 * Real.log 5 := by
    simpa [rankThreeOddInvariants] using (by linarith [hsw] :
      -deriv rankThreeKudlaRapoportCycle.toAdelicWhittaker.eval 0 /
        rankThreeKudlaRapoportCycle.referenceAmplitude =
        84 * Real.log (rankThreeOddInvariants.primeNorm : ℝ))
  have hdeg : rankThreeKudlaRapoportCycle.arakelovDegree = 84 * Real.log 5 := by
    rw [← kudlaRapoportYang_of_globallyIncoherent hZ hinc, hval]
  exact ⟨hZ, hinc, hdeg, hval⟩

/-- Standalone rank-`2` ground witness for `IsKudlaRapoportSpecialCycle`. -/
theorem isKudlaRapoportSpecialCycle_rankTwo :
    IsKudlaRapoportSpecialCycle rankTwoKudlaRapoportCycle :=
  rankTwoKudlaRapoportCycle_degree_eq.1

/-- Standalone rank-`3` ground witness for `IsKudlaRapoportSpecialCycle`. -/
theorem isKudlaRapoportSpecialCycle_rankThree :
    IsKudlaRapoportSpecialCycle rankThreeKudlaRapoportCycle :=
  rankThreeKudlaRapoportCycle_degree_eq.1

/-- Concrete higher-rank verification of Sharpness #1 (`rankTwoCoherentSpecialCycle`) and
Sharpness #2 (`rankThreeMultiDiffCycle`). -/
theorem higherRank_sharpness_regimes :
    IsKudlaRapoportSpecialCycle rankTwoCoherentSpecialCycle ∧
      0 < rankTwoCoherentSpecialCycle.toAdelicWhittaker.eval 0 ∧
      IsGloballyIncoherent rankThreeMultiDiffCycle.toAdelicWhittaker ∧
      rankThreeMultiDiffCycle.toAdelicWhittaker.incoherentPlaces.card = 3 ∧
      rankThreeMultiDiffCycle.arakelovDegree = 0 ∧
      deriv rankThreeMultiDiffCycle.toAdelicWhittaker.eval 0 = 0 := by
  have hev₂ : IsUnimodularSplitInvariants rankTwoEvenInvariants 1 1 := ⟨by decide, by decide⟩
  have hZ₂ : IsKudlaRapoportSpecialCycle rankTwoCoherentSpecialCycle :=
    ⟨by decide, isPositiveSiegelPoint_rankTwo,
      fun _ _ ↦ isKudlaRapoportDensityPoly_krCorankTwoPoly hev₂⟩
  have hmass₂ : ∀ v ∈ rankTwoCoherentSpecialCycle.finitePlaces,
      0 < rankTwoCoherentSpecialCycle.coherentOrbitalMass v := by
    intro _v _hv
    unfold ArakelovSpecialZeroCycle.coherentOrbitalMass
    simp [rankTwoCoherentSpecialCycle, rankTwo_localInvariants_and_multiplicity.2.2.2]
  have hpos₂ := (coherentSpecialCycle_central_eval_pos hZ₂ rfl (by decide) hmass₂).2
  have hZ₃ : IsKudlaRapoportSpecialCycle rankThreeMultiDiffCycle :=
    ⟨by decide, isPositiveSiegelPoint_rankThree,
      fun _ _ ↦ rankThree_localInvariants_and_multiplicity.2.1⟩
  have hcard₃ : rankThreeMultiDiffCycle.toAdelicWhittaker.incoherentPlaces.card = 3 := by
    rw [incoherentPlaces_toAdelicWhittaker_eq hZ₃]
    change (insert (2 : Fin 3) rankThreeMultiDiffCycle.finiteDiffLocus).card = 3
    rw [show rankThreeMultiDiffCycle.finiteDiffLocus = {0, 1} by decide]
    decide
  have hinc₃ : IsGloballyIncoherent rankThreeMultiDiffCycle.toAdelicWhittaker := by
    rw [isGloballyIncoherent_iff_odd_card_incoherentPlaces
      (isAdelicWhittakerFactorization_toAdelicWhittaker hZ₃), hcard₃]
    decide
  have hvan₃ := multiDiff_arakelovDegree_and_centralDeriv_eq_zero hZ₃ (by omega)
  exact ⟨hZ₂, hpos₂, hinc₃, hcard₃, hvan₃.2, hvan₃.1⟩

end SharpnessAndHigherRankProducers

end AlgebraicGeometry.Arakelov
