module

public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Multilinear Lagrange Interpolation, Approximate Degree, and Linear Programming Duality

This module formalizes real multivariate polynomial evaluation on the Boolean hypercube
$\Omega_\iota = \{0, 1\}^\iota$, multilinear Lagrange basis and interpolating polynomials, the
polynomial $\alpha$-approximate degree $\deg_\alpha(f)$, affine sign-encoding invariance, the
Walsh polynomial bridge to Walsh–Fourier characters on $\Omega_k = \{0, 1\}^{[k]}$, equivalence with
Walsh–Fourier approximate degree, and strong Hahn–Banach linear programming duality:

1. **Real bit encoding and sign bridges**: `Bool.toReal`, negation and idempotence identities, and
   the bridge `boolSign_eq_one_sub_two_mul_toReal` to `CommunicationComplexity.boolSign`.
2. **Multivariate polynomial evaluation and squarefree monomial expansion**: `evalBool`, algebraic
   evaluation simp lemmas, and squarefree support expansion `evalBool_eq_sum_support_prod_toReal`.
3. **Multilinear Lagrange basis and interpolating polynomials**: `lagrangeBasisPoly` and
   `interpPoly` over arbitrary finite index types `[Fintype ι]`, exact Kronecker/pointwise
   evaluation, and total-degree bounds.
4. **Polynomial approximate degree and affine sign invariance**: `approxDegree` over arbitrary
   `ι` (with attainment and affine sign invariance over `[Finite ι]`),
   infimum attainment and antitonicity, affine sign conversion
   $\deg_{2\alpha}(2 f - 1) = \deg_\alpha(f)$, and constant-function / nonconstancy criteria.
5. **Walsh polynomial bridge, Fourier degree equivalence, and strong LP duality**: `walshPoly`,
   bounded Walsh–Fourier degree `hasDegreeLE_evalBool`, equality
   `approxDegree_eq_commApproxDegree` with `CommunicationComplexity.approxDegree`, and strong
   Hahn–Banach dual witness characterizations `succ_le_approxDegree_iff_exists_isDualWitness`,
   `exists_isDualWitness`, and `exists_dual_witness_of_le_approxDegree`.

## Main declarations

- `Bool.toReal`, `BooleanFunction.boolSign_eq_one_sub_two_mul_toReal`: real $\{0, 1\}$ bit encoding
  and affine bridge $\sigma(b) = 1 - 2\,\rho(b)$ to `CommunicationComplexity.boolSign`.
- `BooleanFunction.evalBool`, `BooleanFunction.evalBool_eq_sum_support_prod_toReal`: evaluation of
  real multivariate polynomials on $\iota \to \mathrm{Bool}$ and squarefree monomial expansion.
- `BooleanFunction.lagrangeBasisPoly`, `BooleanFunction.interpPoly`: multilinear Lagrange basis and
  interpolating polynomials on $\Omega_\iota$.
- `BooleanFunction.approxDegree`, `BooleanFunction.isLeast_approxDegree`,
  `BooleanFunction.approxDegree_two_mul_sub_one`, `BooleanFunction.approxDegree_const`: polynomial
  $\alpha$-approximate degree $\deg_\alpha(f)$, attainment, affine sign invariance, and constant
  functions.
- `BooleanFunction.walshPoly`, `BooleanFunction.hasDegreeLE_evalBool`,
  `BooleanFunction.approxDegree_eq_commApproxDegree`,
  `BooleanFunction.succ_le_approxDegree_iff_exists_isDualWitness`,
  `BooleanFunction.exists_isDualWitness`,
  `BooleanFunction.exists_dual_witness_of_le_approxDegree`: multilinear Walsh polynomials,
  equivalence with Walsh–Fourier approximate degree, and strong LP duality on $\Omega_k$.
-/

public section

namespace BooleanFunction

/-! ### Real Bit Encoding and Sign Character Bridges -/

section BooleanEncoding

/-- Canonical inclusion $\rho : \mathrm{Bool} \to \mathbb{R}$ sending `true` to $1$ and `false` to
$0$. -/
@[expose]
def _root_.Bool.toReal (b : Bool) : ℝ := if b then 1 else 0

/-- Conditional-expression representation of `Bool.toReal`. -/
lemma _root_.Bool.toReal_def (b : Bool) : b.toReal = if b then 1 else 0 := rfl

/-- Evaluation of `Bool.toReal` at `true` is $1$. -/
@[simp, grind =]
lemma _root_.Bool.toReal_true : Bool.toReal true = 1 := rfl

/-- Evaluation of `Bool.toReal` at `false` is $0$. -/
@[simp, grind =]
lemma _root_.Bool.toReal_false : Bool.toReal false = 0 := rfl

/-- Negating a Boolean bit sends its real encoding $\rho(b) \in \{0, 1\}$ to $1 - \rho(b)$. -/
@[simp, grind =]
lemma _root_.Bool.toReal_not (b : Bool) : (!b).toReal = 1 - b.toReal := by
  cases b <;> norm_num

/-- Every Boolean real encoding $\rho(b)$ is nonnegative. -/
lemma _root_.Bool.toReal_nonneg (b : Bool) : 0 ≤ b.toReal := by
  cases b <;> norm_num

/-- Every Boolean real encoding $\rho(b)$ is bounded above by $1$. -/
lemma _root_.Bool.toReal_le_one (b : Bool) : b.toReal ≤ 1 := by
  cases b <;> norm_num

/-- Nonzero natural powers of $\rho(b) \in \{0, 1\} \subset \mathbb{R}$ equal $\rho(b)$. -/
lemma _root_.Bool.toReal_pow_eq_toReal (b : Bool) {e : ℕ} (he : e ≠ 0) :
    b.toReal ^ e = b.toReal := by
  cases b <;> simp [he]

/-- The $\pm 1$ sign character `CommunicationComplexity.boolSign` satisfies
$\sigma(b) = 1 - 2\,\rho(b)$. -/
@[simp, grind =]
lemma boolSign_eq_one_sub_two_mul_toReal (b : Bool) :
    CommunicationComplexity.boolSign b = 1 - 2 * b.toReal := by
  cases b <;> norm_num

/-- Exclusive-or (`bne`) corresponds to multiplication under the $\pm 1$ affine encoding
$b \mapsto 1 - 2\,\rho(b)$. -/
lemma _root_.Bool.one_sub_two_mul_toReal_bne (a b : Bool) :
    1 - 2 * (bne a b).toReal = (1 - 2 * a.toReal) * (1 - 2 * b.toReal) := by
  cases a <;> cases b <;> norm_num

/-- Unit-square identity $(1 - 2\,\rho(b))^2 = 1$ for every $b \in \mathrm{Bool}$. -/
@[simp]
lemma _root_.Bool.one_sub_two_mul_toReal_sq (b : Bool) :
    (1 - 2 * b.toReal) ^ 2 = 1 := by
  cases b <;> norm_num

/-- Unit absolute value $|1 - 2\,\rho(b)| = 1$ for every $b \in \mathrm{Bool}$. -/
@[simp]
lemma _root_.Bool.abs_one_sub_two_mul_toReal (b : Bool) :
    |1 - 2 * b.toReal| = 1 := by
  cases b <;> norm_num

/-- Orthogonality scalar identity $1 + (1 - 2\,\rho(a))(1 - 2\,\rho(b)) = 2\,\mathbf{1}_{a = b}$
for $a, b \in \mathrm{Bool}$. -/
lemma _root_.Bool.one_add_mul_one_sub_two_mul_toReal (a b : Bool) :
    1 + (1 - 2 * a.toReal) * (1 - 2 * b.toReal) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num

end BooleanEncoding

/-! ### Multivariate Polynomial Evaluation and Squarefree Monomial Expansion -/

section PolynomialEvaluation

/-- Evaluate a real multivariate polynomial $p \in \mathbb{R}[X_i : i \in \iota]$ at a Boolean
configuration $z : \iota \to \mathrm{Bool}$ via $X_j \mapsto \rho(z_j)$. -/
@[expose]
noncomputable def evalBool {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → Bool) : ℝ :=
  MvPolynomial.eval (fun j ↦ (z j).toReal) p

/-- Explicit `MvPolynomial.eval` representation of `BooleanFunction.evalBool`. -/
lemma evalBool_def {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool p z = MvPolynomial.eval (fun j ↦ (z j).toReal) p := rfl

/-- Evaluating a constant polynomial $c$ at any Boolean configuration $z$ returns $c$. -/
@[simp, grind =]
lemma evalBool_C {ι : Type*} (c : ℝ) (z : ι → Bool) :
    evalBool (MvPolynomial.C c) z = c := by
  simp [evalBool_def]

/-- Evaluating the coordinate indeterminate $X_j$ at $z$ returns the bit encoding $\rho(z_j)$. -/
@[simp, grind =]
lemma evalBool_X {ι : Type*} (j : ι) (z : ι → Bool) :
    evalBool (MvPolynomial.X j) z = (z j).toReal := by
  simp [evalBool_def]

/-- Evaluating the zero polynomial at any Boolean configuration $z$ returns $0$. -/
@[simp, grind =]
lemma evalBool_zero {ι : Type*} (z : ι → Bool) :
    evalBool (0 : MvPolynomial ι ℝ) z = 0 := by
  simp [evalBool_def]

/-- Evaluating the unit polynomial $1$ at any Boolean configuration $z$ returns $1$. -/
@[simp, grind =]
lemma evalBool_one {ι : Type*} (z : ι → Bool) :
    evalBool (1 : MvPolynomial ι ℝ) z = 1 := by
  simp [evalBool_def]

/-- Boolean polynomial evaluation preserves addition: $(p + q)(z) = p(z) + q(z)$. -/
@[simp, grind =]
lemma evalBool_add {ι : Type*} (p q : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (p + q) z = evalBool p z + evalBool q z := by
  simp [evalBool_def]

/-- Boolean polynomial evaluation preserves subtraction: $(p - q)(z) = p(z) - q(z)$. -/
@[simp, grind =]
lemma evalBool_sub {ι : Type*} (p q : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (p - q) z = evalBool p z - evalBool q z := by
  simp [evalBool_def]

/-- Boolean polynomial evaluation preserves multiplication: $(p q)(z) = p(z) q(z)$. -/
@[simp, grind =]
lemma evalBool_mul {ι : Type*} (p q : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (p * q) z = evalBool p z * evalBool q z := by
  simp [evalBool_def]

/-- Boolean polynomial evaluation preserves negation: $(-p)(z) = -p(z)$. -/
@[simp, grind =]
lemma evalBool_neg {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (-p) z = -evalBool p z := by
  simp [evalBool_def]

/-- Boolean polynomial evaluation preserves real scalar multiplication:
$(c \cdot p)(z) = c \, p(z)$. -/
@[simp, grind =]
lemma evalBool_smul {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (c • p) z = c * evalBool p z := by
  simp [evalBool_def, MvPolynomial.smul_eq_C_mul]

/-- Boolean polynomial evaluation distributes over finite sums of polynomials. -/
@[simp, grind =]
lemma evalBool_sum {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (∑ a ∈ s, f a) z = ∑ a ∈ s, evalBool (f a) z := by
  simp [evalBool_def]

/-- Boolean polynomial evaluation distributes over finite products of polynomials. -/
@[simp, grind =]
lemma evalBool_prod {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool (∏ a ∈ s, f a) z = ∏ a ∈ s, evalBool (f a) z := by
  simp [evalBool_def]

/-- On $\iota \to \mathrm{Bool}$, every monomial product
$\prod_{i \in \mathrm{supp}(m)} \rho(z_i)^{m_i}$ collapses to the squarefree product
$\prod_{i \in \mathrm{supp}(m)} \rho(z_i)$. -/
lemma prod_toReal_pow_eq_prod_support {ι : Type*} (m : ι →₀ ℕ) (z : ι → Bool) :
    (∏ i ∈ m.support, (z i).toReal ^ m i) = ∏ i ∈ m.support, (z i).toReal :=
  Finset.prod_congr rfl fun i hi ↦ Bool.toReal_pow_eq_toReal (z i) (Finsupp.mem_support_iff.mp hi)

/-- Squarefree monomial expansion of `BooleanFunction.evalBool`:
$p(z) = \sum_{m \in \mathrm{supp}(p)} p_m \prod_{i \in \mathrm{supp}(m)} \rho(z_i)$. -/
lemma evalBool_eq_sum_support_prod_toReal {ι : Type*} (p : MvPolynomial ι ℝ) (z : ι → Bool) :
    evalBool p z = ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, (z i).toReal := by
  rw [evalBool_def, MvPolynomial.eval_eq]
  exact Finset.sum_congr rfl fun m _ ↦
    congr_arg (p.coeff m * ·) (prod_toReal_pow_eq_prod_support m z)

/-- The support cardinality $|\mathrm{supp}(m)|$ of any monomial $m \in \mathrm{supp}(p)$ is at
most the total degree $\deg(p)$. -/
lemma card_support_le_totalDegree {ι : Type*} {p : MvPolynomial ι ℝ} {m : ι →₀ ℕ}
    (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree := by
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ ∑ i ∈ m.support, m i :=
      Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

private lemma totalDegree_C_add_C_mul_X_le {ι : Type*} (a b : ℝ) (j : ι) :
    (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

end PolynomialEvaluation

/-! ### Multilinear Lagrange Basis and Interpolating Polynomials -/

section LagrangeInterpolation

/-- The multilinear Lagrange basis polynomial $L_x \in \mathbb{R}[X_j : j \in \iota]$ on the
Boolean hypercube $\Omega_\iota$ centered at $x : \iota \to \mathrm{Bool}$. -/
@[expose]
noncomputable def lagrangeBasisPoly {ι : Type*} [Fintype ι] (x : ι → Bool) :
    MvPolynomial ι ℝ :=
  ∏ j : ι, if x j then MvPolynomial.X j else
    (MvPolynomial.C 1 + MvPolynomial.C (-1) * MvPolynomial.X j)

/-- Explicit product formula for `BooleanFunction.lagrangeBasisPoly`. -/
lemma lagrangeBasisPoly_def {ι : Type*} [Fintype ι] (x : ι → Bool) :
    lagrangeBasisPoly x =
      ∏ j : ι, if x j then MvPolynomial.X j else
        (MvPolynomial.C 1 + MvPolynomial.C (-1) * MvPolynomial.X j) := rfl

/-- Evaluating `BooleanFunction.lagrangeBasisPoly` centered at $x$ on $z : \iota \to \mathrm{Bool}$
yields $1$ if $z = x$ and $0$ otherwise. -/
@[simp, grind =]
lemma evalBool_lagrangeBasisPoly {ι : Type*} [Fintype ι] (x z : ι → Bool) :
    evalBool (lagrangeBasisPoly x) z = if z = x then 1 else 0 := by
  rw [lagrangeBasisPoly_def, evalBool_prod]
  have hfactor : ∀ j : ι,
      evalBool (if x j then MvPolynomial.X j else
        MvPolynomial.C 1 + MvPolynomial.C (-1) * MvPolynomial.X j) z =
        if z j = x j then 1 else 0 := by
    intro j
    by_cases hx : x j <;> by_cases hz : z j <;> simp [hx, hz]
  simp_rw [hfactor]
  split_ifs with hzx
  · exact Finset.prod_eq_one fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (congr_fun hzx j) h
  · have hne : ∃ j : ι, z j ≠ x j := by
      by_contra! h
      exact hzx (funext h)
    obtain ⟨j, hj⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Every multilinear Lagrange basis polynomial on $\Omega_\iota$ has total degree at most
$|\iota|$. -/
lemma totalDegree_lagrangeBasisPoly_le {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (lagrangeBasisPoly x).totalDegree ≤ Fintype.card ι := by
  rw [lagrangeBasisPoly_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  calc
    (∑ j : ι, (if x j then MvPolynomial.X j else
        MvPolynomial.C (1 : ℝ) + MvPolynomial.C (-1) * MvPolynomial.X j).totalDegree) ≤
        ∑ _j : ι, 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · simp
      · exact totalDegree_C_add_C_mul_X_le 1 (-1) j
    _ = Fintype.card ι := by simp

/-- On $\Omega_k = \{0, 1\}^{[k]}$, every multilinear Lagrange basis polynomial has total degree at
most $k$. -/
lemma totalDegree_lagrangeBasisPoly_fin_le {k : ℕ} (x : Fin k → Bool) :
    (lagrangeBasisPoly x).totalDegree ≤ k :=
  (totalDegree_lagrangeBasisPoly_le x).trans_eq (Fintype.card_fin k)

/-- The multilinear Lagrange interpolating polynomial $P_f = \sum_{x \in \Omega_\iota} f(x)\,L_x$
of $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
@[expose]
noncomputable def interpPoly {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    MvPolynomial ι ℝ := by
  classical
  exact ∑ x : ι → Bool, MvPolynomial.C (f x) * lagrangeBasisPoly x

/-- Explicit Lagrange sum representation of `BooleanFunction.interpPoly`. -/
lemma interpPoly_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    interpPoly f = by
      classical exact ∑ x : ι → Bool, MvPolynomial.C (f x) * lagrangeBasisPoly x := rfl

/-- The multilinear Lagrange interpolating polynomial `BooleanFunction.interpPoly` of $f$ agrees
with $f$ at every configuration $z \in \Omega_\iota$. -/
@[simp, grind =]
lemma evalBool_interpPoly {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (z : ι → Bool) :
    evalBool (interpPoly f) z = f z := by
  classical
  rw [interpPoly_def, evalBool_sum]
  simp

/-- The multilinear Lagrange interpolating polynomial of $f : \Omega_\iota \to \mathbb{R}$ has
total degree at most $|\iota|$. -/
lemma totalDegree_interpPoly_le {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    (interpPoly f).totalDegree ≤ Fintype.card ι := by
  classical
  rw [interpPoly_def]
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro x _
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by simpa using totalDegree_lagrangeBasisPoly_le x)

/-- On $\Omega_k = \{0, 1\}^{[k]}$, the multilinear Lagrange interpolating polynomial of $f$ has
total degree at most $k$. -/
lemma totalDegree_interpPoly_fin_le {k : ℕ} (f : (Fin k → Bool) → ℝ) :
    (interpPoly f).totalDegree ≤ k :=
  (totalDegree_interpPoly_le f).trans_eq (Fintype.card_fin k)

end LagrangeInterpolation

/-! ### Polynomial Approximate Degree and Affine Sign-Encoding Invariance -/

section ApproximateDegree

/-- The polynomial $\alpha$-approximate degree $\deg_\alpha(f)$ of a real-valued function
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on a Boolean cube $\Omega_\iota$,
defined as the minimum total degree of a polynomial $p \in \mathbb{R}[X_i : i \in \iota]$ with
$|p(z) - f(z)| \le \alpha$ for all $z \in \Omega_\iota$ (with $\inf \emptyset = 0$ on
$\mathbb{N}$). -/
@[expose]
noncomputable def approxDegree {ι : Type*} (α : ℝ) (f : (ι → Bool) → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial ι ℝ, p.totalDegree = d ∧
    ∀ z : ι → Bool, |evalBool p z - f z| ≤ α}

/-- Infimum representation of `BooleanFunction.approxDegree`. -/
lemma approxDegree_def {ι : Type*} (α : ℝ) (f : (ι → Bool) → ℝ) :
    approxDegree α f = sInf {d : ℕ | ∃ p : MvPolynomial ι ℝ, p.totalDegree = d ∧
      ∀ z : ι → Bool, |evalBool p z - f z| ≤ α} := rfl

/-- For $\alpha < 0$, no polynomial approximates $f$ within $\alpha$ on $\Omega_\iota$, so
$\deg_\alpha(f) = 0$ by the convention $\inf \emptyset = 0$ on $\mathbb{N}$. -/
lemma approxDegree_eq_zero_of_lt_zero {ι : Type*} {α : ℝ} (hα : α < 0)
    (f : (ι → Bool) → ℝ) : approxDegree α f = 0 := by
  have hemp : {d : ℕ | ∃ p : MvPolynomial ι ℝ, p.totalDegree = d ∧
      ∀ z : ι → Bool, |evalBool p z - f z| ≤ α} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun p _ hp ↦ hα.not_ge ((abs_nonneg _).trans (hp fun _ ↦ false))
  rw [approxDegree_def, hemp, Nat.sInf_empty]

/-- Any polynomial $p$ approximating $f$ within $\alpha$ on $\Omega_\iota$ satisfies
$\deg_\alpha(f) \le \deg(p)$. -/
lemma approxDegree_le_of_approx {ι : Type*} {α : ℝ} {f : (ι → Bool) → ℝ}
    (p : MvPolynomial ι ℝ) (hp : ∀ z : ι → Bool, |evalBool p z - f z| ≤ α) :
    approxDegree α f ≤ p.totalDegree :=
  Nat.sInf_le ⟨p, rfl, hp⟩

/-- For $\alpha \ge 0$, the set of total degrees of polynomials approximating $f$ within $\alpha$
on a finite Boolean hypercube $\Omega_\iota$ is nonempty, witnessed by
`BooleanFunction.interpPoly`. -/
lemma nonempty_approxDegree_set {ι : Type*} [Finite ι] {α : ℝ} (hα : 0 ≤ α)
    (f : (ι → Bool) → ℝ) :
    {d : ℕ | ∃ p : MvPolynomial ι ℝ, p.totalDegree = d ∧
      ∀ z : ι → Bool, |evalBool p z - f z| ≤ α}.Nonempty := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact ⟨(interpPoly f).totalDegree, interpPoly f, rfl, fun z ↦ by simpa using hα⟩

/-- For $\alpha \ge 0$, the polynomial $\alpha$-approximate degree $\deg_\alpha(f)$ on
$\Omega_\iota$ is at most $|\iota|$. -/
lemma approxDegree_le_card {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (f : (ι → Bool) → ℝ) :
    approxDegree α f ≤ Fintype.card ι :=
  (approxDegree_le_of_approx (interpPoly f) fun z ↦ by simpa using hα).trans
    (totalDegree_interpPoly_le f)

/-- On $\Omega_k = \{0, 1\}^{[k]}$, $\deg_\alpha(f) \le k$ whenever $\alpha \ge 0$. -/
lemma approxDegree_fin_le {k : ℕ} {α : ℝ} (hα : 0 ≤ α) (f : (Fin k → Bool) → ℝ) :
    approxDegree α f ≤ k :=
  (approxDegree_le_card hα f).trans_eq (Fintype.card_fin k)

/-- For $\alpha \ge 0$, $\deg_\alpha(f)$ is the least element of the set of total degrees of
polynomials approximating $f$ within $\alpha$ on a finite Boolean hypercube $\Omega_\iota$. -/
lemma isLeast_approxDegree {ι : Type*} [Finite ι] {α : ℝ} (hα : 0 ≤ α) (f : (ι → Bool) → ℝ) :
    IsLeast {d : ℕ | ∃ p : MvPolynomial ι ℝ, p.totalDegree = d ∧
      ∀ z : ι → Bool, |evalBool p z - f z| ≤ α} (approxDegree α f) :=
  ⟨Nat.sInf_mem (nonempty_approxDegree_set hα f), fun _ hd ↦ Nat.sInf_le hd⟩

/-- For $\alpha \ge 0$, there exists a polynomial $p \in \mathbb{R}[X_i : i \in \iota]$ of exact
total degree $\deg_\alpha(f)$ approximating $f$ within $\alpha$ on a finite Boolean hypercube
$\Omega_\iota$. -/
lemma exists_approx_mvPolynomial_totalDegree_eq {ι : Type*} [Finite ι] {α : ℝ} (hα : 0 ≤ α)
    (f : (ι → Bool) → ℝ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree = approxDegree α f ∧
      ∀ z : ι → Bool, |evalBool p z - f z| ≤ α :=
  (isLeast_approxDegree hα f).1

/-- For $\alpha \ge 0$, $d \le \deg_\alpha(f)$ holds on a finite Boolean hypercube $\Omega_\iota$
if and only if every polynomial approximating $f$ within $\alpha$ on $\Omega_\iota$ has total
degree at least $d$. -/
lemma le_approxDegree_iff {ι : Type*} [Finite ι] {α : ℝ} (hα : 0 ≤ α) (f : (ι → Bool) → ℝ)
    (d : ℕ) :
    d ≤ approxDegree α f ↔
      ∀ p : MvPolynomial ι ℝ,
        (∀ z : ι → Bool, |evalBool p z - f z| ≤ α) → d ≤ p.totalDegree := by
  refine ⟨fun hd p hp ↦ hd.trans (approxDegree_le_of_approx p hp), fun h ↦ ?_⟩
  obtain ⟨p, hdeg, hp⟩ := exists_approx_mvPolynomial_totalDegree_eq hα f
  exact hdeg ▸ h p hp

/-- For $\alpha \ge 0$, $\deg_\alpha(f) \le d$ holds on a finite Boolean hypercube $\Omega_\iota$
if and only if there exists a polynomial of total degree at most $d$ approximating $f$ within
$\alpha$ on $\Omega_\iota$. -/
lemma approxDegree_le_iff {ι : Type*} [Finite ι] {α : ℝ} (hα : 0 ≤ α) (f : (ι → Bool) → ℝ)
    (d : ℕ) :
    approxDegree α f ≤ d ↔
      ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧
        ∀ z : ι → Bool, |evalBool p z - f z| ≤ α := by
  refine ⟨fun hd ↦ ?_, fun ⟨p, hdeg, hp⟩ ↦ (approxDegree_le_of_approx p hp).trans hdeg⟩
  obtain ⟨p, hdeg, hp⟩ := exists_approx_mvPolynomial_totalDegree_eq hα f
  exact ⟨p, hdeg.le.trans hd, hp⟩

/-- Polynomial approximate degree on a finite Boolean hypercube $\Omega_\iota$ is antitone in the
error threshold on $[0, \infty)$: $0 \le \alpha_1 \le \alpha_2 \implies
\deg_{\alpha_2}(f) \le \deg_{\alpha_1}(f)$. -/
lemma approxDegree_anti {ι : Type*} [Finite ι] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (h : α₁ ≤ α₂)
    (f : (ι → Bool) → ℝ) :
    approxDegree α₂ f ≤ approxDegree α₁ f := by
  obtain ⟨p, hdeg, hp⟩ := exists_approx_mvPolynomial_totalDegree_eq hα₁ f
  exact hdeg ▸ approxDegree_le_of_approx p fun z ↦ (hp z).trans h

/-- Affine sign-encoding invariance: for $\alpha \ge 0$ and $f : \Omega_\iota \to \mathbb{R}$ on a
finite Boolean hypercube, $\deg_{2\alpha}(2 f - 1) = \deg_\alpha(f)$. -/
lemma approxDegree_two_mul_sub_one {ι : Type*} [Finite ι] {α : ℝ} (hα : 0 ≤ α)
    (f : (ι → Bool) → ℝ) :
    approxDegree (2 * α) (fun z ↦ 2 * f z - 1) = approxDegree α f := by
  apply le_antisymm
  · obtain ⟨p, hdeg, hp⟩ := exists_approx_mvPolynomial_totalDegree_eq hα f
    let q : MvPolynomial ι ℝ := (2 : ℝ) • p + MvPolynomial.C (-1)
    have hq_approx : ∀ z : ι → Bool, |evalBool q z - (2 * f z - 1)| ≤ 2 * α := fun z ↦ by
      have hEq : evalBool q z - (2 * f z - 1) = 2 * (evalBool p z - f z) := by
        simp only [q, evalBool_add, evalBool_smul, evalBool_C]
        ring
      rw [hEq, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hp z) (by positivity)
    have hq_deg : q.totalDegree ≤ p.totalDegree := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact MvPolynomial.totalDegree_smul_le (2 : ℝ) p
      · rw [MvPolynomial.totalDegree_C]
        exact Nat.zero_le _
    exact (approxDegree_le_of_approx q hq_approx).trans (hdeg ▸ hq_deg)
  · obtain ⟨q, hdeg, hq⟩ :=
      exists_approx_mvPolynomial_totalDegree_eq (α := 2 * α) (by positivity)
        (fun z ↦ 2 * f z - 1)
    let p : MvPolynomial ι ℝ := (2⁻¹ : ℝ) • (q + MvPolynomial.C 1)
    have hp_approx : ∀ z : ι → Bool, |evalBool p z - f z| ≤ α := fun z ↦ by
      have hEq : evalBool p z - f z = 2⁻¹ * (evalBool q z - (2 * f z - 1)) := by
        simp only [p, evalBool_smul, evalBool_add, evalBool_C]
        ring
      rw [hEq, abs_mul, abs_of_pos (by positivity)]
      linarith [hq z]
    have hp_deg : p.totalDegree ≤ q.totalDegree := by
      refine (MvPolynomial.totalDegree_smul_le (2⁻¹ : ℝ) _).trans ?_
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl (by simp))
    exact (approxDegree_le_of_approx p hp_approx).trans (hdeg ▸ hp_deg)

/-- Specialization of affine sign-encoding invariance at error $1/3$ on a finite Boolean hypercube:
$\deg_{1/3}(2 f - 1) = \deg_{1/6}(f)$. -/
theorem approxDegree_one_third_two_mul_sub_one {ι : Type*} [Finite ι] (f : (ι → Bool) → ℝ) :
    approxDegree (1 / 3) (fun z ↦ 2 * f z - 1) = approxDegree (1 / 6) f := by
  have h : (1 / 3 : ℝ) = 2 * (1 / 6) := by norm_num
  rw [h, approxDegree_two_mul_sub_one (by positivity)]

/-- Monotonicity comparison $\deg_{1/3}(f) \le \deg_{1/3}(2 f - 1)$ between $\{0, 1\}$-scale and
$\{\pm 1\}$-scale $(1/3)$-approximate degrees on a finite Boolean hypercube. -/
theorem approxDegree_one_third_le_approxDegree_two_mul_sub_one {ι : Type*} [Finite ι]
    (f : (ι → Bool) → ℝ) :
    approxDegree (1 / 3) f ≤ approxDegree (1 / 3) (fun z ↦ 2 * f z - 1) := by
  rw [approxDegree_one_third_two_mul_sub_one]
  exact approxDegree_anti (by positivity) (by norm_num) f

/-- Every constant function $z \mapsto c$ on $\Omega_\iota$ has $\alpha$-approximate degree $0$
whenever $\alpha \ge 0$. -/
lemma approxDegree_const {ι : Type*} {α : ℝ} (hα : 0 ≤ α) (c : ℝ) :
    approxDegree α (fun _ : ι → Bool ↦ c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (approxDegree_le_of_approx (MvPolynomial.C c) fun z ↦ ?_).trans ?_
  · simpa using hα
  · simp

/-- A Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ identically equal to `false` has real
$\alpha$-approximate degree $0$ for every $\alpha \ge 0$. -/
lemma approxDegree_toReal_eq_zero_of_forall_eq_false {ι : Type*} {α : ℝ} (hα : 0 ≤ α)
    {f : (ι → Bool) → Bool} (hf : ∀ z : ι → Bool, f z = false) :
    approxDegree α (fun z ↦ (f z).toReal) = 0 := by
  have hfun : (fun z : ι → Bool ↦ (f z).toReal) = fun _ ↦ (0 : ℝ) := by
    ext z
    simp [hf z]
  rw [hfun, approxDegree_const hα 0]

/-- A Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ identically equal to `true` has real
$\alpha$-approximate degree $0$ for every $\alpha \ge 0$. -/
lemma approxDegree_toReal_eq_zero_of_forall_eq_true {ι : Type*} {α : ℝ} (hα : 0 ≤ α)
    {f : (ι → Bool) → Bool} (hf : ∀ z : ι → Bool, f z = true) :
    approxDegree α (fun z ↦ (f z).toReal) = 0 := by
  have hfun : (fun z : ι → Bool ↦ (f z).toReal) = fun _ ↦ (1 : ℝ) := by
    ext z
    simp [hf z]
  rw [hfun, approxDegree_const hα 1]

/-- Any Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ with positive $\alpha$-approximate
degree ($\alpha \ge 0$) attains `true` on $\Omega_\iota$. -/
lemma exists_true_of_approxDegree_pos {ι : Type*} {α : ℝ} (hα : 0 ≤ α)
    {f : (ι → Bool) → Bool} (hdeg : 0 < approxDegree α (fun z ↦ (f z).toReal)) :
    ∃ z : ι → Bool, f z = true := by
  by_contra! hfalse
  exact hdeg.ne' (approxDegree_toReal_eq_zero_of_forall_eq_false hα fun z ↦
    Bool.eq_false_iff.mpr (hfalse z))

/-- Any Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ with positive $\alpha$-approximate
degree ($\alpha \ge 0$) attains `false` on $\Omega_\iota$. -/
lemma exists_false_of_approxDegree_pos {ι : Type*} {α : ℝ} (hα : 0 ≤ α)
    {f : (ι → Bool) → Bool} (hdeg : 0 < approxDegree α (fun z ↦ (f z).toReal)) :
    ∃ z : ι → Bool, f z = false := by
  by_contra! htrue
  exact hdeg.ne' (approxDegree_toReal_eq_zero_of_forall_eq_true hα fun z ↦
    Bool.eq_true_of_not_eq_false (htrue z))

/-- Any Boolean function $f : \Omega_\iota \to \mathrm{Bool}$ with positive $\alpha$-approximate
degree ($\alpha \ge 0$) is nonconstant on $\Omega_\iota$. -/
lemma exists_ne_of_approxDegree_pos {ι : Type*} {α : ℝ} (hα : 0 ≤ α)
    {f : (ι → Bool) → Bool} (hdeg : 0 < approxDegree α (fun z ↦ (f z).toReal)) :
    ∃ z₁ z₂ : ι → Bool, f z₁ ≠ f z₂ := by
  obtain ⟨z₁, hz₁⟩ := exists_true_of_approxDegree_pos hα hdeg
  obtain ⟨z₂, hz₂⟩ := exists_false_of_approxDegree_pos hα hdeg
  exact ⟨z₁, z₂, by rw [hz₁, hz₂]; exact Bool.false_ne_true.symm⟩

end ApproximateDegree

/-! ### Walsh Polynomial Bridge, Fourier Degree Equivalence, and Strong LP Duality -/

section WalshFourierDuality

/-- The multilinear Walsh polynomial $W_T := \prod_{j \in T} (1 - 2 X_j) \in
\mathbb{R}[X_0, \dots, X_{k-1}]$ representing the Walsh–Fourier character $\chi_T$ on
$\Omega_k = \{0, 1\}^{[k]}$. -/
@[expose]
noncomputable def walshPoly {k : ℕ} (T : Finset (Fin k)) : MvPolynomial (Fin k) ℝ :=
  ∏ j ∈ T, (MvPolynomial.C 1 + MvPolynomial.C (-2) * MvPolynomial.X j)

/-- Explicit product formula for `BooleanFunction.walshPoly`. -/
lemma walshPoly_def {k : ℕ} (T : Finset (Fin k)) :
    walshPoly T = ∏ j ∈ T, (MvPolynomial.C 1 + MvPolynomial.C (-2) * MvPolynomial.X j) := rfl

/-- The multilinear Walsh polynomial of the empty frequency set is $1$. -/
@[simp, grind =]
lemma walshPoly_empty {k : ℕ} : walshPoly (∅ : Finset (Fin k)) = 1 := rfl

/-- Evaluating `BooleanFunction.walshPoly` on $\Omega_k$ recovers
`CommunicationComplexity.walshChar`. -/
@[simp, grind =]
lemma evalBool_walshPoly {k : ℕ} (T : Finset (Fin k)) (z : Fin k → Bool) :
    evalBool (walshPoly T) z = CommunicationComplexity.walshChar T z := by
  rw [walshPoly_def, CommunicationComplexity.walshChar_eq_prod_boolSign, evalBool_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [evalBool_add, evalBool_C, evalBool_mul, evalBool_X,
    boolSign_eq_one_sub_two_mul_toReal]
  ring

/-- The total degree of `BooleanFunction.walshPoly` at $T$ is at most $|T|$. -/
lemma totalDegree_walshPoly_le {k : ℕ} (T : Finset (Fin k)) :
    (walshPoly T).totalDegree ≤ T.card := by
  rw [walshPoly_def]
  refine (MvPolynomial.totalDegree_finsetProd T _).trans ?_
  refine (Finset.sum_le_card_nsmul T _ 1 fun j _ ↦
    totalDegree_C_add_C_mul_X_le 1 (-2) j).trans ?_
  simp

private lemma hasDegreeLE_sum {k : ℕ} {α : Type*} (s : Finset α) (g : α → (Fin k → Bool) → ℝ)
    (d : ℕ) (hg : ∀ a ∈ s, CommunicationComplexity.HasDegreeLE (g a) d) :
    CommunicationComplexity.HasDegreeLE (fun z ↦ ∑ a ∈ s, g a z) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CommunicationComplexity.hasDegreeLE_const 0 d
  | insert a s ha ih =>
    have hsum : (fun z : Fin k → Bool ↦ ∑ b ∈ insert a s, g b z) =
        g a + fun z ↦ ∑ b ∈ s, g b z := by
      ext z
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Evaluating any real multivariate polynomial $p \in \mathbb{R}[X_0, \dots, X_{k-1}]$ on
$\Omega_k = \{0, 1\}^{[k]}$ yields a function of Walsh–Fourier degree at most $\deg(p)$. -/
theorem hasDegreeLE_evalBool {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    CommunicationComplexity.HasDegreeLE (evalBool p) p.totalDegree := by
  have hprod : ∀ S : Finset (Fin k),
      CommunicationComplexity.HasDegreeLE
        (fun z : Fin k → Bool ↦ ∏ i ∈ S, (z i).toReal) S.card := fun S ↦ by
    have hfun : (fun z : Fin k → Bool ↦ ∏ i ∈ S, (z i).toReal) =
        fun z ↦ ∑ T ∈ S.powerset,
          ((2⁻¹ : ℝ) ^ S.card * (-1 : ℝ) ^ T.card) * CommunicationComplexity.walshChar T z := by
      ext z
      have h1 : ∀ i : Fin k, (z i).toReal =
          2⁻¹ * (-CommunicationComplexity.boolSign (z i) + 1) := fun i ↦ by
        rw [boolSign_eq_one_sub_two_mul_toReal]; ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg,
        CommunicationComplexity.walshChar_eq_prod_boolSign, mul_assoc]
    rw [hfun]
    refine hasDegreeLE_sum S.powerset _ S.card fun T hT ↦ ?_
    exact CommunicationComplexity.HasDegreeLE.smul _
      (CommunicationComplexity.hasDegreeLE_walshChar
        (Finset.card_le_card (Finset.mem_powerset.mp hT)))
  have heval : evalBool p =
      fun z ↦ ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, (z i).toReal := by
    ext z
    exact evalBool_eq_sum_support_prod_toReal p z
  rw [heval]
  refine hasDegreeLE_sum p.support _ p.totalDegree fun m hm ↦ ?_
  exact CommunicationComplexity.HasDegreeLE.smul (p.coeff m)
    ((hprod m.support).mono (card_support_le_totalDegree hm))

private lemma eq_sum_filter_card_le_of_hasDegreeLE {k d : ℕ} {g : (Fin k → Bool) → ℝ}
    (hg : CommunicationComplexity.HasDegreeLE g d) (z : Fin k → Bool) :
    g z = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card ≤ d),
      CommunicationComplexity.fourierCoeff g S * CommunicationComplexity.walshChar S z := by
  rw [CommunicationComplexity.fourier_inversion g z, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun S : Finset (Fin k) ↦ S.card ≤ d)]
  have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ ¬ S.card ≤ d),
      CommunicationComplexity.fourierCoeff g S * CommunicationComplexity.walshChar S z) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      have hgt : d < S.card := lt_of_not_ge (Finset.mem_filter.mp hS).2
      rw [(CommunicationComplexity.fourierCoeff_eq_zero_iff g S).mpr (hg S hgt), zero_mul]
  rw [hzero, add_zero]

/-- On $\Omega_k = \{0, 1\}^{[k]}$, the polynomial $\alpha$-approximate degree
`BooleanFunction.approxDegree` coincides with the Walsh–Fourier $\alpha$-approximate degree
`CommunicationComplexity.approxDegree`. -/
theorem approxDegree_eq_commApproxDegree {k : ℕ} (α : ℝ) (f : (Fin k → Bool) → ℝ) :
    approxDegree α f = CommunicationComplexity.approxDegree α f := by
  by_cases hα : 0 ≤ α
  · apply le_antisymm
    · obtain ⟨g, hg⟩ := (CommunicationComplexity.isLeast_approxDegree hα f).1
      set d := CommunicationComplexity.approxDegree α f
      let s := Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card ≤ d)
      let p : MvPolynomial (Fin k) ℝ :=
        ∑ S ∈ s, MvPolynomial.C (CommunicationComplexity.fourierCoeff g S) * walshPoly S
      have hp_eval : ∀ z : Fin k → Bool, evalBool p z = g z := fun z ↦ by
        simp only [p, evalBool_sum, evalBool_mul, evalBool_C, evalBool_walshPoly]
        exact (eq_sum_filter_card_le_of_hasDegreeLE hg.1 z).symm
      have hp_deg : p.totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_finsetSum s _).trans (Finset.sup_le fun S hS ↦ ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simpa using (totalDegree_walshPoly_le S).trans (Finset.mem_filter.mp hS).2
      exact (approxDegree_le_of_approx p fun z ↦ by
        rw [hp_eval z, abs_sub_comm]; exact hg.abs_sub_le z).trans hp_deg
    · obtain ⟨p, hdeg, hp⟩ := exists_approx_mvPolynomial_totalDegree_eq hα f
      have hEps :
          CommunicationComplexity.IsEpsApproxAtDegree f (evalBool p) p.totalDegree α :=
        (CommunicationComplexity.isEpsApproxAtDegree_iff_forall_abs_sub_le hα).mpr
          ⟨hasDegreeLE_evalBool p, fun z ↦ by rw [abs_sub_comm]; exact hp z⟩
      exact hdeg ▸ CommunicationComplexity.approxDegree_le_of_isEpsApproxAtDegree hEps
  · rw [approxDegree_eq_zero_of_lt_zero (lt_of_not_ge hα),
      CommunicationComplexity.approxDegree_eq_zero_of_lt_zero (lt_of_not_ge hα)]

/-- **Strong Hahn–Banach LP Duality for Polynomial Approximate Degree**: for $\alpha \ge 0$,
$f : \Omega_k \to \mathbb{R}$, and $d \in \mathbb{N}$, we have $d + 1 \le \deg_\alpha(f)$ if and
only if there exists a degree-$d$ dual witness $\psi : \Omega_k \to \mathbb{R}$ at correlation
threshold $\alpha$. -/
theorem succ_le_approxDegree_iff_exists_isDualWitness {k : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (f : (Fin k → Bool) → ℝ) (d : ℕ) :
    d + 1 ≤ approxDegree α f ↔
      ∃ ψ : (Fin k → Bool) → ℝ, CommunicationComplexity.IsDualWitness f ψ d α := by
  rw [approxDegree_eq_commApproxDegree]
  exact CommunicationComplexity.succ_le_approxDegree_iff_exists_isDualWitness hα f d

/-- **Strict Dual Witness Existence**: whenever $\alpha \ge 0$ and $1 \le d \le \deg_\alpha(f)$,
there exists $\psi : \Omega_k \to \mathbb{R}$ satisfying `CommunicationComplexity.IsDualWitness`
at degree $d - 1$ and correlation threshold $\alpha$. -/
theorem exists_isDualWitness {k d : ℕ} {α : ℝ} (hα : 0 ≤ α) {f : (Fin k → Bool) → ℝ}
    (hd1 : 1 ≤ d) (hd : d ≤ approxDegree α f) :
    ∃ ψ : (Fin k → Bool) → ℝ, CommunicationComplexity.IsDualWitness f ψ (d - 1) α := by
  have hd' : (d - 1) + 1 ≤ approxDegree α f := (Nat.sub_add_cancel hd1).symm ▸ hd
  exact (succ_le_approxDegree_iff_exists_isDualWitness hα f (d - 1)).mp hd'

/-- **Dual Witness Existence below Approximate Degree**: whenever $\alpha \ge 0$ and
$1 \le d \le \deg_\alpha(f)$, there exists $\psi : \Omega_k \to \mathbb{R}$ with
$\sum_{z \in \Omega_k} |\psi(z)| = 1$, $\sum_{z \in \Omega_k} \psi(z)\,f(z) \ge \alpha$, and
$\tilde{\psi}(T) = 0$ for all $T \subseteq \{0, \dots, k - 1\}$ with $|T| < d$. -/
theorem exists_dual_witness_of_le_approxDegree {k d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {f : (Fin k → Bool) → ℝ} (hd1 : 1 ≤ d) (hd : d ≤ approxDegree α f) :
    ∃ ψ : (Fin k → Bool) → ℝ,
      (∑ z : Fin k → Bool, |ψ z| = 1) ∧
      (α ≤ ∑ z : Fin k → Bool, ψ z * f z) ∧
      (∀ T : Finset (Fin k), T.card < d → CommunicationComplexity.walshCoeff ψ T = 0) := by
  rw [approxDegree_eq_commApproxDegree] at hd
  exact CommunicationComplexity.exists_dual_witness_of_le_approxDegree hα hd1 hd

end WalshFourierDuality

end BooleanFunction
