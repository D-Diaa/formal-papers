module

public import PaperLib.Dynamics.Polynomial.CompositionRigidity

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Linearly Monomial Polynomials, Depressed Normal Forms, and Linear Intertwiners

Monomial and linearly monomial polynomials, Tschirnhaus depressed normal forms over characteristic
zero fields, field-extension invariance, and finiteness of linear intertwiners
$a \circ F = G \circ b$:
1. `Polynomial.IsMonomialPoly`, `Polynomial.IsMonicMonomialPoly`, `Polynomial.IsLinearlyMonomial`.
2. `Polynomial.depressShift`, `Polynomial.depressConst`, `Polynomial.depressNorm`,
   `Polynomial.isLinearlyMonomial_tfae`, `Polynomial.isLinearlyMonomial_map_iff`.
3. Finiteness of linear intertwiners (`Polynomial.finite_linear_intertwiners*`).
4. `[Nontrivial]` witnesses and sharpness counterexample on $\mathbb{Q}[X]$.

## Main declarations
- `Polynomial.IsMonomialPoly`, `Polynomial.IsMonicMonomialPoly`, `Polynomial.IsLinearlyMonomial`
- `Polynomial.depressShift`, `Polynomial.depressConst`, `Polynomial.depressNorm`
- `Polynomial.isLinearlyMonomial_tfae`,
  `Polynomial.not_isLinearlyMonomial_iff_exists_coeff_depressNorm_ne_zero`,
  `Polynomial.isLinearlyMonomial_map_iff`
- `Polynomial.finite_linear_intertwiners`, `Polynomial.finite_linear_intertwiners_right`,
  `Polynomial.finite_linear_intertwiners_left`, `Polynomial.finite_linear_intertwiners_finsets`,
  `Polynomial.finite_linear_intertwiners_finset`, `Polynomial.finite_linear_intertwiners_family`
- `Polynomial.isLinearlyMonomial_X_sq`, `Polynomial.isLinearlyMonomial_X_add_one_sq`,
  `Polynomial.not_isLinearlyMonomial_X_cube_add_X`, `Polynomial.infinite_linear_intertwiners_X_sq`
-/

@[expose] public section

namespace Polynomial

section MonomialDefinitions

variable {R : Type*} [Semiring R]

/-- A polynomial $p \in R[X]$ is a monomial polynomial if $p = C(c) X^n$ for some $c, n$. -/
def IsMonomialPoly (p : R[X]) : Prop := ∃ c : R, ∃ n : ℕ, p = C c * X ^ n

lemma isMonomialPoly_def (p : R[X]) :
    p.IsMonomialPoly = (∃ c : R, ∃ n : ℕ, p = C c * X ^ n) := rfl

@[simp, grind =] theorem isMonomialPoly_iff (p : R[X]) :
    p.IsMonomialPoly ↔ ∃ c : R, ∃ n : ℕ, p = C c * X ^ n := Iff.rfl

/-- Every polynomial $C(c) X^n$ satisfies `Polynomial.IsMonomialPoly`. -/
theorem isMonomialPoly_C_mul_X_pow (c : R) (n : ℕ) : (C c * X ^ n).IsMonomialPoly := ⟨c, n, rfl⟩

/-- Every monomial power $X^n \in R[X]$ satisfies `Polynomial.IsMonomialPoly`. -/
theorem isMonomialPoly_X_pow (n : ℕ) : (X ^ n : R[X]).IsMonomialPoly := ⟨1, n, by simp⟩

/-- A polynomial $p \in R[X]$ is monomial iff $p = C(\mathrm{lc}(p)) X^{\mathrm{natDegree}(p)}$. -/
theorem isMonomialPoly_iff_eq_C_leadingCoeff_mul_X_pow (p : R[X]) :
    p.IsMonomialPoly ↔ p = C p.leadingCoeff * X ^ p.natDegree := by
  refine ⟨fun ⟨c, n, h⟩ ↦ ?_, fun hp ↦ ⟨p.leadingCoeff, p.natDegree, hp⟩⟩
  subst h
  by_cases hc : c = 0
  · simp [hc]
  · have hdeg := natDegree_C_mul_X_pow n c hc
    have hlc : (C c * X ^ n).leadingCoeff = c := by
      rw [leadingCoeff, hdeg, coeff_C_mul, coeff_X_pow_self, mul_one]
    rw [hdeg, hlc]

/-- A polynomial $p \in R[X]$ is monomial iff all coefficients outside degree
$\mathrm{natDegree}(p)$ vanish. -/
theorem isMonomialPoly_iff_forall_coeff_eq_zero (p : R[X]) :
    p.IsMonomialPoly ↔ ∀ k ≠ p.natDegree, p.coeff k = 0 := by
  rw [isMonomialPoly_iff_eq_C_leadingCoeff_mul_X_pow]
  refine ⟨fun hp k hk ↦ by conv_lhs => rw [hp]; simp [hk], fun h ↦ ?_⟩
  ext k; rw [coeff_C_mul_X_pow]; split_ifs with hk
  · subst hk; rw [coeff_natDegree]
  · exact h k hk

/-- `Polynomial.IsMonomialPoly` is preserved by `Polynomial.map` along any semiring hom. -/
theorem IsMonomialPoly.map {S : Type*} [Semiring S] (f : R →+* S) {p : R[X]}
    (hp : p.IsMonomialPoly) : (p.map f).IsMonomialPoly := by
  rcases hp with ⟨c, n, rfl⟩; exact ⟨f c, n, by simp⟩

/-- Over any nontrivial semiring $R$, $X^2 + 1 \in R[X]$ is not a monomial polynomial. -/
theorem not_isMonomialPoly_X_sq_add_one [Nontrivial R] : ¬ (X ^ 2 + 1 : R[X]).IsMonomialPoly := by
  rw [isMonomialPoly_iff_forall_coeff_eq_zero]; intro h
  have hdeg : (X ^ 2 + 1 : R[X]).natDegree = 2 := by rw [← C_1, natDegree_X_pow_add_C]
  simpa using h 0 (by omega)

/-- Over any nontrivial semiring $R$, there exists a monomial polynomial of degree $\ge 2$. -/
theorem exists_isMonomialPoly [Nontrivial R] : ∃ p : R[X], 2 ≤ p.natDegree ∧ p.IsMonomialPoly :=
  ⟨X ^ 2, by simp, isMonomialPoly_X_pow 2⟩

/-- Over any nontrivial semiring $R$, there exists a non-monomial polynomial. -/
theorem exists_not_isMonomialPoly [Nontrivial R] : ∃ p : R[X], ¬ p.IsMonomialPoly :=
  ⟨X ^ 2 + 1, not_isMonomialPoly_X_sq_add_one⟩

/-- A polynomial $p \in R[X]$ is a monic monomial polynomial if $p = X^n$ for some $n$. -/
def IsMonicMonomialPoly (p : R[X]) : Prop := ∃ n : ℕ, p = X ^ n

lemma isMonicMonomialPoly_def (p : R[X]) : p.IsMonicMonomialPoly = (∃ n : ℕ, p = X ^ n) := rfl

@[simp, grind =] theorem isMonicMonomialPoly_iff (p : R[X]) :
    p.IsMonicMonomialPoly ↔ ∃ n : ℕ, p = X ^ n := Iff.rfl

/-- Every monomial power $X^n \in R[X]$ satisfies `Polynomial.IsMonicMonomialPoly`. -/
theorem isMonicMonomialPoly_X_pow (n : ℕ) : (X ^ n : R[X]).IsMonicMonomialPoly := ⟨n, rfl⟩

/-- Every monic monomial polynomial is a monomial polynomial. -/
theorem IsMonicMonomialPoly.isMonomialPoly {p : R[X]} (hp : p.IsMonicMonomialPoly) :
    p.IsMonomialPoly := by rcases hp with ⟨n, rfl⟩; exact isMonomialPoly_X_pow n

/-- Every monic monomial polynomial is monic. -/
theorem IsMonicMonomialPoly.monic {p : R[X]} (hp : p.IsMonicMonomialPoly) : p.Monic := by
  rcases hp with ⟨n, rfl⟩; exact monic_X_pow n

/-- Over any nontrivial semiring $R$, $0 \in R[X]$ is not a monic monomial polynomial. -/
theorem not_isMonicMonomialPoly_zero [Nontrivial R] : ¬ (0 : R[X]).IsMonicMonomialPoly := by
  rintro ⟨n, hn⟩; simpa using congrArg (fun q : R[X] ↦ q.coeff n) hn

/-- Over any nontrivial semiring $R$, there exists a monic monomial polynomial of degree $\ge 2$. -/
theorem exists_isMonicMonomialPoly [Nontrivial R] :
    ∃ p : R[X], 2 ≤ p.natDegree ∧ p.IsMonicMonomialPoly :=
  ⟨X ^ 2, by simp, isMonicMonomialPoly_X_pow 2⟩

/-- Over any nontrivial semiring $R$, there exists a polynomial that is not a monic monomial. -/
theorem exists_not_isMonicMonomialPoly [Nontrivial R] : ∃ p : R[X], ¬ p.IsMonicMonomialPoly :=
  ⟨0, not_isMonicMonomialPoly_zero⟩

/-- A polynomial $p \in R[X]$ is linearly monomial if $(u \circ p) \circ v$ is a monomial
polynomial for some linear $u, v \in R[X]$ ($\mathrm{natDegree}(u) = \mathrm{natDegree}(v) = 1$). -/
def IsLinearlyMonomial (p : R[X]) : Prop :=
  ∃ u v : R[X], u.natDegree = 1 ∧ v.natDegree = 1 ∧ IsMonomialPoly ((u.comp p).comp v)

lemma isLinearlyMonomial_def (p : R[X]) :
    p.IsLinearlyMonomial =
      (∃ u v : R[X], u.natDegree = 1 ∧ v.natDegree = 1 ∧ IsMonomialPoly ((u.comp p).comp v)) :=
  rfl

@[simp, grind =] theorem isLinearlyMonomial_iff (p : R[X]) :
    p.IsLinearlyMonomial ↔
      ∃ u v : R[X], u.natDegree = 1 ∧ v.natDegree = 1 ∧ IsMonomialPoly ((u.comp p).comp v) :=
  Iff.rfl

/-- Over any nontrivial semiring $R$, every monomial polynomial is linearly monomial. -/
theorem isLinearlyMonomial_of_isMonomialPoly [Nontrivial R] {p : R[X]} (hp : p.IsMonomialPoly) :
    p.IsLinearlyMonomial := ⟨X, X, natDegree_X, natDegree_X, by simpa using hp⟩

/-- Over any nontrivial semiring $R$, every power $X^n \in R[X]$ is linearly monomial. -/
theorem isLinearlyMonomial_X_pow [Nontrivial R] (n : ℕ) : (X ^ n : R[X]).IsLinearlyMonomial :=
  isLinearlyMonomial_of_isMonomialPoly (isMonomialPoly_X_pow n)

/-- `Polynomial.IsLinearlyMonomial` is preserved by `Polynomial.map` along any injective hom. -/
theorem IsLinearlyMonomial.map {S : Type*} [Semiring S] (f : R →+* S) (hf : Function.Injective f)
    {p : R[X]} (hp : p.IsLinearlyMonomial) : (p.map f).IsLinearlyMonomial := by
  rcases hp with ⟨u, v, hu, hv, huv⟩
  exact ⟨u.map f, v.map f, by rwa [natDegree_map_eq_of_injective hf],
    by rwa [natDegree_map_eq_of_injective hf],
    by rw [← Polynomial.map_comp, ← Polynomial.map_comp]; exact huv.map f⟩

end MonomialDefinitions

section LinearCompositionAPI

variable {K : Type*} [Field K]

/-- For $P \in K[X]$ of degree $\ge 1$, $P$ is linearly monomial iff
$(u \circ P) \circ v = C(c) X^{\mathrm{natDegree}(P)}$ for linear $u, v$ and $c \ne 0$. -/
theorem isLinearlyMonomial_iff_exists_C_mul_X_pow_natDegree {P : K[X]} (hP : 1 ≤ P.natDegree) :
    P.IsLinearlyMonomial ↔
      ∃ u v : K[X], ∃ c : K,
        u.natDegree = 1 ∧ v.natDegree = 1 ∧ c ≠ 0 ∧ (u.comp P).comp v = C c * X ^ P.natDegree := by
  refine ⟨?_, fun ⟨u, v, c, hu, hv, _, huv⟩ ↦ ⟨u, v, hu, hv, c, P.natDegree, huv⟩⟩
  rintro ⟨u, v, hu, hv, c, n, huv⟩
  have hdeg : ((u.comp P).comp v).natDegree = P.natDegree := by
    rw [natDegree_comp, hv, mul_one, natDegree_comp, hu, one_mul]
  have hc : c ≠ 0 := by rintro rfl; rw [huv, C_0, zero_mul, natDegree_zero] at hdeg; omega
  exact ⟨u, v, c, hu, hv, hc, ((natDegree_C_mul_X_pow n c hc).symm.trans (huv ▸ hdeg)) ▸ huv⟩

/-- Over a field $K$, $P \in K[X]$ is linearly monomial iff $(u \circ P) \circ v$ is a monic
monomial polynomial for some linear $u, v \in K[X]$. -/
theorem isLinearlyMonomial_iff_exists_isMonicMonomialPoly (P : K[X]) :
    P.IsLinearlyMonomial ↔
      ∃ u v : K[X], u.natDegree = 1 ∧ v.natDegree = 1 ∧
        ((u.comp P).comp v).IsMonicMonomialPoly := by
  refine ⟨?_, fun ⟨u, v, hu, hv, hp⟩ ↦ ⟨u, v, hu, hv, hp.isMonomialPoly⟩⟩
  rintro ⟨u, v, hu, hv, c, n, huv⟩
  by_cases hc : c = 0
  · refine ⟨u + C 1, v, by rw [add_comm, natDegree_C_add, hu], hv, 0, ?_⟩
    have huv0 : (u.comp P).comp v = 0 := by simpa [hc] using huv
    rw [add_comp, C_comp, add_comp, C_comp, huv0, zero_add, C_1, pow_zero]
  · refine ⟨C c⁻¹ * u, v, by rw [natDegree_C_mul (inv_ne_zero hc), hu], hv, n, ?_⟩
    rw [mul_comp, C_comp, mul_comp, C_comp, huv, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hc, C_1, one_mul]

/-- Every polynomial $P \in K[X]$ of degree $\le 1$ over a field $K$ is linearly monomial. -/
theorem isLinearlyMonomial_of_natDegree_le_one {P : K[X]} (hP : P.natDegree ≤ 1) :
    P.IsLinearlyMonomial := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP with h0 | h1
  · exact ⟨X, X, natDegree_X, natDegree_X, P.coeff 0, 0, by
      rw [X_comp, comp_X, pow_zero, mul_one]; exact eq_C_of_natDegree_eq_zero h0⟩
  · exact ⟨P.linearInv, X, natDegree_linearInv h1, natDegree_X, 1, 1, by
      rw [comp_X, linearInv_comp h1, C_1, one_mul, pow_one]⟩

/-- Over a field $K$, $P \in K[X]$ is linearly monomial iff
$P = C(c)(X - C(\beta))^{\mathrm{natDegree}(P)} + C(\alpha)$ for some $\alpha, \beta, c \in K$
with $c \ne 0$. -/
theorem isLinearlyMonomial_iff_exists_shifted_pow (P : K[X]) :
    P.IsLinearlyMonomial ↔
      ∃ α β c : K, c ≠ 0 ∧ P = C c * (X - C β) ^ P.natDegree + C α := by
  constructor
  · intro hP
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
    · refine ⟨P.coeff 0 - 1, 0, 1, one_ne_zero, ?_⟩
      rw [h0, pow_zero, mul_one, ← C_add]; simpa using eq_C_of_natDegree_eq_zero h0
    · obtain ⟨u, v, c, hu, hv, hc, huv⟩ :=
        (isLinearlyMonomial_iff_exists_C_mul_X_pow_natDegree hpos).mp hP
      have hP_eq : P = u.linearInv.comp ((C c * X ^ P.natDegree).comp v.linearInv) := by
        rw [← huv, comp_assoc, comp_linearInv hv, comp_X, ← comp_assoc, linearInv_comp hu, X_comp]
      have hu' := natDegree_linearInv hu; have hv' := natDegree_linearInv hv
      have hu'lc : u.linearInv.leadingCoeff ≠ 0 := ((isLinear_iff _).mpr hu').leadingCoeff_ne_zero
      have hv'lc : v.linearInv.leadingCoeff ≠ 0 := ((isLinear_iff _).mpr hv').leadingCoeff_ne_zero
      let a₁ := u.linearInv.leadingCoeff; let b₁ := u.linearInv.coeff 0
      let a₂ := v.linearInv.leadingCoeff; let b₂ := v.linearInv.coeff 0
      have hv'_form : v.linearInv = C a₂ * (X - C (-b₂ / a₂)) := by
        rw [eq_C_mul_X_add_C_of_natDegree_eq_one hv', mul_sub, ← C_mul, sub_eq_add_neg, ← C_neg,
          show -(a₂ * (-b₂ / a₂)) = b₂ by rw [neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hv'lc]]
      refine ⟨b₁, -b₂ / a₂, a₁ * (c * a₂ ^ P.natDegree),
        mul_ne_zero hu'lc (mul_ne_zero hc (pow_ne_zero _ hv'lc)), ?_⟩
      conv_lhs =>
        rw [hP_eq, eq_C_mul_X_add_C_of_natDegree_eq_one hu', add_comp, mul_comp, C_comp, X_comp,
          C_comp, mul_comp, C_comp, pow_comp, X_comp, hv'_form, mul_pow, ← C_pow,
          ← mul_assoc (C c), ← C_mul, ← mul_assoc, ← C_mul]
  · rintro ⟨α, β, c, hc, hP⟩
    refine ⟨C c⁻¹ * X + C (-c⁻¹ * α), X + C β,
      natDegree_C_mul_X_add_C (inv_ne_zero hc) _, natDegree_X_add_C β, 1, P.natDegree, ?_⟩
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp, add_comp, mul_comp, C_comp, C_comp]
    conv_lhs => rw [hP]
    rw [add_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, C_comp,
      add_sub_cancel_right, mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, ← C_mul,
      add_assoc, ← C_add, neg_mul, add_neg_cancel, C_0, add_zero]

/-- Two-sided composition with linear polynomials preserves `Polynomial.IsLinearlyMonomial`. -/
theorem isLinearlyMonomial_comp_linear_iff {P l₁ l₂ : K[X]}
    (hl₁ : l₁.natDegree = 1) (hl₂ : l₂.natDegree = 1) :
    ((l₁.comp P).comp l₂).IsLinearlyMonomial ↔ P.IsLinearlyMonomial := by
  refine ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ⟨u.comp l₁, l₂.comp v, by rw [natDegree_comp, hu, hl₁, mul_one],
    by rw [natDegree_comp, hl₂, hv, mul_one], by simpa only [comp_assoc] using huv⟩, ?_⟩
  rintro ⟨u, v, hu, hv, huv⟩
  refine ⟨u.comp l₁.linearInv, l₂.linearInv.comp v,
    by rw [natDegree_comp, hu, natDegree_linearInv hl₁, mul_one],
    by rw [natDegree_comp, natDegree_linearInv hl₂, hv, mul_one], ?_⟩
  have hcomp : ((u.comp l₁.linearInv).comp ((l₁.comp P).comp l₂)).comp (l₂.linearInv.comp v) =
      (u.comp P).comp v := by
    simp only [comp_assoc]
    rw [← comp_assoc l₁.linearInv l₁, linearInv_comp hl₁, X_comp,
      ← comp_assoc l₂ l₂.linearInv, comp_linearInv hl₂, X_comp]
  rwa [hcomp]

/-- Left-composition with a linear polynomial preserves `Polynomial.IsLinearlyMonomial`. -/
theorem isLinearlyMonomial_left_comp_iff {P l : K[X]} (hl : l.natDegree = 1) :
    (l.comp P).IsLinearlyMonomial ↔ P.IsLinearlyMonomial := by
  simpa using isLinearlyMonomial_comp_linear_iff (P := P) hl (natDegree_X (R := K))

/-- Right-composition with a linear polynomial preserves `Polynomial.IsLinearlyMonomial`. -/
theorem isLinearlyMonomial_comp_right_iff {P l : K[X]} (hl : l.natDegree = 1) :
    (P.comp l).IsLinearlyMonomial ↔ P.IsLinearlyMonomial := by
  simpa using isLinearlyMonomial_comp_linear_iff (P := P) (natDegree_X (R := K)) hl

end LinearCompositionAPI

section DepressedForm

variable {K : Type*} [Field K]

/-- The Tschirnhaus shift $-P_{d - 1} / (d \cdot \mathrm{lc}(P))$. -/
noncomputable def depressShift (P : K[X]) : K :=
  -P.coeff (P.natDegree - 1) / (P.natDegree * P.leadingCoeff)

lemma depressShift_def (P : K[X]) :
    P.depressShift = -P.coeff (P.natDegree - 1) / (P.natDegree * P.leadingCoeff) := rfl

/-- The constant shift $-P(\mathrm{depressShift}(P))$. -/
noncomputable def depressConst (P : K[X]) : K := -(P.eval P.depressShift)

lemma depressConst_def (P : K[X]) : P.depressConst = -(P.eval P.depressShift) := rfl

/-- The Tschirnhaus depressed normal form
$P(X + \mathrm{depressShift}(P)) + C(\mathrm{depressConst}(P))$. -/
noncomputable def depressNorm (P : K[X]) : K[X] :=
  P.comp (X + C P.depressShift) + C P.depressConst

lemma depressNorm_def (P : K[X]) :
    P.depressNorm = P.comp (X + C P.depressShift) + C P.depressConst := rfl

/-- `Polynomial.depressNorm` preserves the natural degree of every polynomial $P \in K[X]$. -/
@[simp, grind =]
theorem natDegree_depressNorm (P : K[X]) : P.depressNorm.natDegree = P.natDegree := by
  rw [depressNorm_def, natDegree_add_C, natDegree_comp, natDegree_X_add_C, mul_one]

/-- For nonconstant $P \in K[X]$, `Polynomial.depressNorm` preserves leading coeff. -/
theorem leadingCoeff_depressNorm {P : K[X]} (hP : 1 ≤ P.natDegree) :
    P.depressNorm.leadingCoeff = P.leadingCoeff := by
  have hdeg : (P.comp (X + C P.depressShift)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hlt : (C P.depressConst).degree < (P.comp (X + C P.depressShift)).degree :=
    degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (hdeg.symm ▸ hP))
  rw [depressNorm_def, leadingCoeff_add_of_degree_lt' hlt,
    leadingCoeff_comp (natDegree_X_add_C P.depressShift ▸ one_ne_zero),
    (monic_X_add_C _).leadingCoeff, one_pow, mul_one]

/-- The constant coefficient of `Polynomial.depressNorm P` is always zero. -/
@[simp, grind =]
theorem coeff_depressNorm_zero (P : K[X]) : P.depressNorm.coeff 0 = 0 := by
  rw [depressNorm_def, coeff_zero_eq_eval_zero, eval_add, eval_comp, eval_add, eval_X, eval_C,
    zero_add, eval_C, depressConst_def, add_neg_cancel]

/-- Positive-degree coefficients of `Polynomial.depressNorm P` agree with those of
$P(X + \mathrm{depressShift}(P))$. -/
theorem coeff_depressNorm_of_pos {P : K[X]} {n : ℕ} (hn : 0 < n) :
    P.depressNorm.coeff n = (P.comp (X + C P.depressShift)).coeff n := by
  rw [depressNorm_def, coeff_add, coeff_C_of_ne_zero hn.ne', add_zero]

/-- For nonconstant $P \in K[X]$ and $c \in K$, the subleading coefficient of $P(X + c)$ is
$P_{d - 1} + d \cdot \mathrm{lc}(P) \cdot c$. -/
theorem coeff_pred_comp_X_add_C_field {P : K[X]} (hP : 1 ≤ P.natDegree) (c : K) :
    (P.comp (X + C c)).coeff (P.natDegree - 1) =
      P.coeff (P.natDegree - 1) + (P.natDegree : K) * P.leadingCoeff * c := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  let Q : K[X] := C P.leadingCoeff⁻¹ * P
  have hQ_monic : Q.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hQ_coeff := coeff_pred_comp_X_add_C hQ_monic hP (natDegree_C_mul (inv_ne_zero hlc)) c
  have hmul_eq : C P.leadingCoeff⁻¹ * (P.comp (X + C c)) = Q.comp (X + C c) := by
    simp only [Q, mul_comp, C_comp]
  rw [← hmul_eq, coeff_C_mul, show Q.coeff (P.natDegree - 1) =
      P.leadingCoeff⁻¹ * P.coeff (P.natDegree - 1) from coeff_C_mul P] at hQ_coeff
  have hscaled := congrArg (P.leadingCoeff * ·) hQ_coeff
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hlc, one_mul] at hscaled
  linear_combination hscaled

section CharZero

variable [CharZero K]

/-- In characteristic zero, for $\mathrm{natDegree}(P) \ge 2$, the subleading coefficient of
`Polynomial.depressNorm P` vanishes. -/
theorem coeff_depressNorm_natDegree_sub_one {P : K[X]} (hP : 2 ≤ P.natDegree) :
    P.depressNorm.coeff (P.natDegree - 1) = 0 := by
  have hd_ne : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  rw [coeff_depressNorm_of_pos (by omega), coeff_pred_comp_X_add_C_field (by omega),
    depressShift_def, mul_div_cancel₀ _ (mul_ne_zero hd_ne hlc), add_neg_cancel]

/-- Four-way characterization of `Polynomial.IsLinearlyMonomial` for $\mathrm{natDegree}(P) \ge 2$
over a field $K$ of characteristic zero. -/
theorem isLinearlyMonomial_tfae {P : K[X]} (hP : 2 ≤ P.natDegree) :
    List.TFAE [
      P.IsLinearlyMonomial,
      ∃ α β c : K, c ≠ 0 ∧ P = C c * (X - C β) ^ P.natDegree + C α,
      P.depressNorm = C P.leadingCoeff * X ^ P.natDegree,
      ∀ k < P.natDegree, P.depressNorm.coeff k = 0] := by
  have h1 : 1 ≤ P.natDegree := by omega
  have hd_ne : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  tfae_have 1 ↔ 2 := isLinearlyMonomial_iff_exists_shifted_pow P
  tfae_have 2 → 3 := by
    rintro ⟨α, β, c, _, hPeq⟩
    have hcomp : P.comp (X + C β) = C c * X ^ P.natDegree + C α := by
      conv_lhs => rw [hPeq]
      rw [add_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, C_comp,
        add_sub_cancel_right]
    have hcoeff : (P.comp (X + C β)).coeff (P.natDegree - 1) = 0 := by
      simp [hcomp, Nat.ne_of_lt (by omega : P.natDegree - 1 < P.natDegree),
        coeff_C_of_ne_zero (by omega : P.natDegree - 1 ≠ 0)]
    rw [coeff_pred_comp_X_add_C_field h1] at hcoeff
    have hβ : β = P.depressShift := by
      rw [depressShift_def, eq_div_iff (mul_ne_zero hd_ne hlc)]; linear_combination hcoeff
    have heval : P.eval P.depressShift = α := by
      have h0 := congrArg (eval 0) hcomp
      rw [eval_comp, eval_add, eval_X, eval_C, zero_add, hβ] at h0
      simpa [zero_pow (by omega : P.natDegree ≠ 0)] using h0
    have hnorm : P.depressNorm = C c * X ^ P.natDegree := by
      rw [depressNorm_def, ← hβ, hcomp, depressConst_def, heval, C_neg, add_neg_cancel_right]
    have hclc : c = P.leadingCoeff := by
      have hlcn := leadingCoeff_depressNorm h1; rwa [hnorm, leadingCoeff_C_mul_X_pow] at hlcn
    rwa [hclc] at hnorm
  tfae_have 3 → 4 := fun hnorm k hk ↦ by simp [hnorm, hk.ne]
  tfae_have 4 → 3 := by
    intro hzero; ext k; rw [coeff_C_mul_X_pow]; split_ifs with hk
    · subst hk; rw [← natDegree_depressNorm P, coeff_natDegree, leadingCoeff_depressNorm h1]
    · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · exact hzero k hlt
      · exact coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_depressNorm])
  tfae_have 3 → 1 := fun hnorm ↦
    ⟨X + C P.depressConst, X + C P.depressShift, natDegree_X_add_C _, natDegree_X_add_C _,
      P.leadingCoeff, P.natDegree, by
        rw [add_comp, X_comp, C_comp, add_comp, C_comp, ← depressNorm_def, hnorm]⟩
  tfae_finish

/-- In characteristic zero, for $\mathrm{natDegree}(P) \ge 2$, $P$ is linearly monomial iff
`P.depressNorm = C P.leadingCoeff * X ^ P.natDegree`. -/
theorem isLinearlyMonomial_iff_depressNorm_eq {P : K[X]} (hP : 2 ≤ P.natDegree) :
    P.IsLinearlyMonomial ↔ P.depressNorm = C P.leadingCoeff * X ^ P.natDegree :=
  (isLinearlyMonomial_tfae hP).out 1 3

/-- In characteristic zero, for $\mathrm{natDegree}(P) \ge 2$, $P$ is not linearly monomial iff
`P.depressNorm` has a nonzero coefficient of degree $r$ with $1 \le r$ and
$r + 2 \le \mathrm{natDegree}(P)$. -/
theorem not_isLinearlyMonomial_iff_exists_coeff_depressNorm_ne_zero {P : K[X]}
    (hP : 2 ≤ P.natDegree) :
    ¬ P.IsLinearlyMonomial ↔
      ∃ r : ℕ, 1 ≤ r ∧ r + 2 ≤ P.natDegree ∧ P.depressNorm.coeff r ≠ 0 := by
  have hiff : P.IsLinearlyMonomial ↔ ∀ k < P.natDegree, P.depressNorm.coeff k = 0 :=
    (isLinearlyMonomial_tfae hP).out 1 4
  rw [hiff]; push Not
  refine ⟨fun ⟨r, hr_lt, hr_ne⟩ ↦ ?_, fun ⟨r, _, hr_le, hr_ne⟩ ↦ ⟨r, by omega, hr_ne⟩⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact hr_ne (coeff_depressNorm_zero P)
  have hr_pred : r ≠ P.natDegree - 1 := by
    rintro rfl; exact hr_ne (coeff_depressNorm_natDegree_sub_one hP)
  exact ⟨r, Nat.pos_of_ne_zero hr0, by omega, hr_ne⟩

/-- Over a characteristic-zero field $K$, every polynomial of degree $\le 2$ is linearly
monomial. -/
theorem isLinearlyMonomial_of_natDegree_le_two {P : K[X]} (hP : P.natDegree ≤ 2) :
    P.IsLinearlyMonomial := by
  rcases le_or_gt P.natDegree 1 with h1 | h2
  · exact isLinearlyMonomial_of_natDegree_le_one h1
  · by_contra hnot
    obtain ⟨_, _, _, _⟩ :=
      (not_isLinearlyMonomial_iff_exists_coeff_depressNorm_ne_zero h2).mp hnot
    omega

end CharZero

end DepressedForm

section FieldExtensionInvariance

variable {K L : Type*} [Field K] [Field L]

@[simp, grind =]
theorem depressShift_map (f : K →+* L) (P : K[X]) :
    depressShift (P.map f) = f P.depressShift := by
  rw [depressShift_def, depressShift_def, natDegree_map_eq_of_injective f.injective,
    leadingCoeff_map_of_injective f.injective, coeff_map, map_div₀, map_neg, map_mul, map_natCast]

@[simp, grind =]
theorem depressConst_map (f : K →+* L) (P : K[X]) :
    depressConst (P.map f) = f P.depressConst := by
  rw [depressConst_def, depressConst_def, depressShift_map, eval_map, eval₂_hom, map_neg]

@[simp, grind =]
theorem map_depressNorm (f : K →+* L) (P : K[X]) :
    P.depressNorm.map f = depressNorm (P.map f) := by
  rw [depressNorm_def, depressNorm_def, Polynomial.map_add, Polynomial.map_comp,
    Polynomial.map_add, map_X, map_C, map_C, depressShift_map, depressConst_map]

/-- Field-extension invariance of `Polynomial.IsLinearlyMonomial`: for any field homomorphism
$f : K \to+* L$ into a characteristic-zero field $L$, $P.\mathrm{map}(f)$ is linearly monomial iff
$P$ is linearly monomial. -/
theorem isLinearlyMonomial_map_iff [CharZero L] (f : K →+* L) (P : K[X]) :
    (P.map f).IsLinearlyMonomial ↔ P.IsLinearlyMonomial := by
  have : CharZero K := f.charZero
  have hdeg : (P.map f).natDegree = P.natDegree := natDegree_map_eq_of_injective f.injective P
  rcases le_or_gt P.natDegree 1 with hd | hd
  · exact iff_of_true (isLinearlyMonomial_of_natDegree_le_one (hdeg.le.trans hd))
      (isLinearlyMonomial_of_natDegree_le_one hd)
  · rw [isLinearlyMonomial_iff_depressNorm_eq (by omega),
      isLinearlyMonomial_iff_depressNorm_eq hd, ← map_depressNorm,
      leadingCoeff_map_of_injective f.injective, hdeg,
      show C (f P.leadingCoeff) * (X : L[X]) ^ P.natDegree =
        (C P.leadingCoeff * X ^ P.natDegree).map f by simp,
      (Polynomial.map_injective f f.injective).eq_iff]

end FieldExtensionInvariance

section FinitenessOfLinearIntertwiners

variable {K : Type*} [Field K]

private noncomputable def normLeft (F G a : K[X]) : K[X] :=
  C G.depressConst + a.comp (X - C F.depressConst)

private noncomputable def normRight (F G b : K[X]) : K[X] :=
  -C G.depressShift + b.comp (X + C F.depressShift)

private lemma normIntertwiner_comp_depressNorm {F G a b : K[X]} (hab : a.comp F = G.comp b) :
    (normLeft F G a).comp F.depressNorm = G.depressNorm.comp (normRight F G b) := by
  calc (normLeft F G a).comp F.depressNorm
      = C G.depressConst + (a.comp F).comp (X + C F.depressShift) := by
        rw [normLeft, depressNorm_def, add_comp, C_comp, comp_assoc, sub_comp, X_comp, C_comp,
          add_sub_cancel_right, comp_assoc]
    _ = G.depressNorm.comp (normRight F G b) := by
        rw [hab, comp_assoc]
        conv_rhs =>
          rw [depressNorm_def, normRight, add_comp, C_comp, comp_assoc, add_comp, X_comp, C_comp,
            neg_add_cancel_comm, add_comm]

variable [CharZero K]

private lemma param_equations_of_normalized_intertwiner {P Q a₁ b₁ : K[X]}
    (hd : 1 < P.natDegree) (hP0 : P.coeff 0 = 0) (hQ0 : Q.coeff 0 = 0)
    (hPd : P.coeff (P.natDegree - 1) = 0) (hQd : Q.coeff (Q.natDegree - 1) = 0)
    (ha₁ : a₁.natDegree = 1) (hb₁ : b₁.natDegree = 1) (hcomp : a₁.comp P = Q.comp b₁)
    {r : ℕ} (hr : r ≤ P.natDegree) (hPr : P.coeff r ≠ 0) :
    a₁ = C ((Q.leadingCoeff / P.leadingCoeff) * b₁.leadingCoeff ^ P.natDegree) * X ∧
      b₁ = C b₁.leadingCoeff * X ∧
      b₁.leadingCoeff ^ (P.natDegree - r) =
        (P.leadingCoeff * Q.coeff r) / (Q.leadingCoeff * P.coeff r) := by
  have hdeg : P.natDegree = Q.natDegree := by
    have h1 := congrArg natDegree hcomp
    rwa [natDegree_comp, natDegree_comp, ha₁, hb₁, one_mul, mul_one] at h1
  have hPlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  have hQlc_ne : Q.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hdeg ▸ hd))
  have hblc_ne : b₁.leadingCoeff ≠ 0 := ((isLinear_iff b₁).mpr hb₁).leadingCoeff_ne_zero
  have hlhs : (a₁.comp P).coeff (P.natDegree - 1) = 0 := by
    conv_lhs =>
      rw [eq_C_mul_X_add_C_of_natDegree_eq_one ha₁, add_comp, mul_comp, C_comp, X_comp, C_comp]
    rw [coeff_add, coeff_C_mul, hPd, mul_zero, zero_add, coeff_C_of_ne_zero (by omega)]
  have hrhs : (Q.comp b₁).coeff (P.natDegree - 1) =
      (Q.natDegree : K) * Q.leadingCoeff * b₁.coeff 0 * b₁.leadingCoeff ^ (Q.natDegree - 1) := by
    conv_lhs =>
      rw [hdeg, eq_C_mul_X_add_C_of_natDegree_eq_one hb₁,
        show C b₁.leadingCoeff * X + C (b₁.coeff 0) =
          (X + C (b₁.coeff 0)).comp (C b₁.leadingCoeff * X) by rw [add_comp, X_comp, C_comp],
        ← comp_assoc, comp_C_mul_X_coeff, coeff_pred_comp_X_add_C_field (by omega), hQd, zero_add]
  have hb0 : b₁.coeff 0 = 0 :=
    ((mul_eq_zero.mp (hrhs.symm.trans (hcomp ▸ hlhs))).resolve_right
      (pow_ne_zero _ hblc_ne) |> mul_eq_zero.mp).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQlc_ne)
  have hb_simp : b₁ = C b₁.leadingCoeff * X := by
    conv_lhs => rw [eq_C_mul_X_add_C_of_natDegree_eq_one hb₁, hb0, C_0, add_zero]
  have ha0 : a₁.coeff 0 = 0 := by
    have hev := congrArg (eval 0) hcomp
    rwa [eval_comp, eval_comp, ← coeff_zero_eq_eval_zero P, hP0, ← coeff_zero_eq_eval_zero a₁,
      hb_simp, eval_mul, eval_C, eval_X, mul_zero, ← coeff_zero_eq_eval_zero Q, hQ0] at hev
  have ha_simp : a₁ = C a₁.leadingCoeff * X := by
    conv_lhs => rw [eq_C_mul_X_add_C_of_natDegree_eq_one ha₁, ha0, C_0, add_zero]
  have hcoeff_eq : ∀ i, a₁.leadingCoeff * P.coeff i = Q.coeff i * b₁.leadingCoeff ^ i := fun i ↦
    calc a₁.leadingCoeff * P.coeff i
      _ = (a₁.comp P).coeff i := by conv_rhs => rw [ha_simp, mul_comp, C_comp, X_comp, coeff_C_mul]
      _ = (Q.comp b₁).coeff i := by rw [hcomp]
      _ = Q.coeff i * b₁.leadingCoeff ^ i := by conv_lhs => rw [hb_simp, comp_C_mul_X_coeff]
  have hd_eq := hcoeff_eq P.natDegree
  rw [coeff_natDegree, show Q.coeff P.natDegree = Q.leadingCoeff by rw [hdeg, coeff_natDegree]]
    at hd_eq
  have halc_eq :
      a₁.leadingCoeff = (Q.leadingCoeff / P.leadingCoeff) * b₁.leadingCoeff ^ P.natDegree := by
    rw [div_mul_eq_mul_div, eq_div_iff hPlc_ne]; exact hd_eq
  rw [show b₁.leadingCoeff ^ P.natDegree =
      b₁.leadingCoeff ^ (P.natDegree - r) * b₁.leadingCoeff ^ r by
    rw [← pow_add, Nat.sub_add_cancel hr]] at hd_eq
  refine ⟨by conv_lhs => rw [ha_simp, halc_eq], hb_simp, ?_⟩
  rw [eq_div_iff (mul_ne_zero hQlc_ne hPr)]
  apply mul_right_cancel₀ (pow_ne_zero r hblc_ne)
  linear_combination -P.coeff r * hd_eq + P.leadingCoeff * hcoeff_eq r

private noncomputable def intertwinerFromParam (F G : K[X]) (γ : K) : K[X] × K[X] :=
  ((C ((G.leadingCoeff / F.leadingCoeff) * γ ^ F.natDegree) * X).comp (X + C F.depressConst) -
      C G.depressConst,
    (C γ * X).comp (X - C F.depressShift) + C G.depressShift)

/-- **Finiteness of Linear Intertwiners**: over a characteristic-zero field $K$, if $F, G \in K[X]$
with $\mathrm{natDegree}(F) > 1$ and $F$ is not linearly monomial, only finitely many linear pairs
$(a, b) \in K[X] \times K[X]$ satisfy $a \circ F = G \circ b$. -/
theorem finite_linear_intertwiners {F : K[X]} (G : K[X])
    (hFdeg : 1 < F.natDegree) (hF : ¬ F.IsLinearlyMonomial) :
    {(a, b) : K[X] × K[X] |
      a.natDegree = 1 ∧ b.natDegree = 1 ∧ a.comp F = G.comp b}.Finite := by
  classical
  obtain ⟨r, _, hr_le, hPr⟩ :=
    (not_isLinearlyMonomial_iff_exists_coeff_depressNorm_ne_zero hFdeg).mp hF
  let P := F.depressNorm; let Q := G.depressNorm
  let Rpoly : K[X] :=
    X ^ (P.natDegree - r) - C ((P.leadingCoeff * Q.coeff r) / (Q.leadingCoeff * P.coeff r))
  refine ((Rpoly.roots.toFinset.finite_toSet).image (intertwinerFromParam F G)).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  have hdegFG : F.natDegree = G.natDegree := by
    have h1 := congrArg natDegree hab
    rwa [natDegree_comp, natDegree_comp, ha, hb, one_mul, mul_one] at h1
  let a₁ := normLeft F G a; let b₁ := normRight F G b
  have ha₁ : a₁.natDegree = 1 := by
    dsimp only [a₁, normLeft]
    rw [add_comm, natDegree_add_C, natDegree_comp, ha, natDegree_X_sub_C, mul_one]
  have hb₁ : b₁.natDegree = 1 := by
    dsimp only [b₁, normRight]
    rw [add_comm, ← C_neg, natDegree_add_C, natDegree_comp, hb, natDegree_X_add_C, mul_one]
  have ⟨ha₁_eq, hb₁_eq, hpow⟩ := param_equations_of_normalized_intertwiner (P := P) (Q := Q)
    (by simpa [P] using hFdeg) (coeff_depressNorm_zero F) (coeff_depressNorm_zero G)
    (by simpa [P] using coeff_depressNorm_natDegree_sub_one hFdeg)
    (by simpa [Q] using coeff_depressNorm_natDegree_sub_one (hdegFG ▸ hFdeg))
    ha₁ hb₁ (normIntertwiner_comp_depressNorm hab) (by simpa [P] using (by omega : r ≤ F.natDegree))
    hPr
  have hRpoly_ne : Rpoly ≠ 0 := (monic_X_pow_sub_C _ (by
    rw [show P.natDegree = F.natDegree from natDegree_depressNorm F]; omega)).ne_zero
  refine ⟨b₁.leadingCoeff, Multiset.mem_toFinset.mpr (by
    rw [mem_roots hRpoly_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hpow, sub_self]), ?_⟩
  have hlc_eq : Q.leadingCoeff / P.leadingCoeff = G.leadingCoeff / F.leadingCoeff := by
    rw [leadingCoeff_depressNorm (by omega), leadingCoeff_depressNorm (by omega)]
  rw [intertwinerFromParam, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [← natDegree_depressNorm F, ← hlc_eq, ← ha₁_eq]; dsimp only [a₁, normLeft]
    rw [add_comp, C_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X,
      add_sub_cancel_left]
  · rw [← hb₁_eq]; dsimp only [b₁, normRight]
    rw [add_comp, neg_comp, C_comp, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
      neg_add_cancel_comm]

/-- Only finitely many linear $b$ satisfy $a \circ F = G \circ b$ for some linear $a$. -/
theorem finite_linear_intertwiners_right {F : K[X]} (G : K[X])
    (hFdeg : 1 < F.natDegree) (hF : ¬ F.IsLinearlyMonomial) :
    {b : K[X] | b.natDegree = 1 ∧ ∃ a : K[X], a.natDegree = 1 ∧ a.comp F = G.comp b}.Finite :=
  ((finite_linear_intertwiners G hFdeg hF).image Prod.snd).subset
    fun b ⟨hb, a, ha, hab⟩ ↦ ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩

/-- Only finitely many linear $a$ satisfy $a \circ F = G \circ b$ for some linear $b$. -/
theorem finite_linear_intertwiners_left {F : K[X]} (G : K[X])
    (hFdeg : 1 < F.natDegree) (hF : ¬ F.IsLinearlyMonomial) :
    {a : K[X] | a.natDegree = 1 ∧ ∃ b : K[X], b.natDegree = 1 ∧ a.comp F = G.comp b}.Finite :=
  ((finite_linear_intertwiners G hFdeg hF).image Prod.fst).subset
    fun a ⟨ha, b, hb, hab⟩ ↦ ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩

/-- Union of linear intertwiner pairs $a \circ F = G \circ b$ over $F \in \mathcal{F}_1$ and
$G \in \mathcal{F}_2$ for finite sets $\mathcal{F}_1, \mathcal{F}_2 \subset K[X]$, assuming only
that every $F \in \mathcal{F}_1$ has degree $> 1$ and is not linearly monomial (with no hypothesis
on $\mathcal{F}_2$). -/
theorem finite_linear_intertwiners_finsets (ℱ₁ ℱ₂ : Finset K[X])
    (hℱ₁ : ∀ F ∈ ℱ₁, 1 < F.natDegree ∧ ¬ F.IsLinearlyMonomial) :
    (⋃ F ∈ ℱ₁, ⋃ G ∈ ℱ₂,
      {(a, b) : K[X] × K[X] |
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ a.comp F = G.comp b}).Finite :=
  ℱ₁.finite_toSet.biUnion fun F hF ↦
    ℱ₂.finite_toSet.biUnion fun G _ ↦ finite_linear_intertwiners G (hℱ₁ F hF).1 (hℱ₁ F hF).2

/-- Union of linear intertwiner pairs over $F, G \in \mathcal{F}$ for a finite set of nonlinear
non-linearly-monomial polynomials $\mathcal{F} \subset K[X]$ is finite. -/
theorem finite_linear_intertwiners_finset (ℱ : Finset K[X])
    (hℱ : ∀ F ∈ ℱ, 1 < F.natDegree ∧ ¬ F.IsLinearlyMonomial) :
    (⋃ F ∈ ℱ, ⋃ G ∈ ℱ,
      {(a, b) : K[X] × K[X] |
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ a.comp F = G.comp b}).Finite :=
  finite_linear_intertwiners_finsets ℱ ℱ hℱ

/-- Union of linear intertwiner pairs over a finite family $F : \iota \to K[X]$ of nonlinear
non-linearly-monomial polynomials is finite. -/
theorem finite_linear_intertwiners_family {ι : Type*} [Finite ι] (F : ι → K[X])
    (hF : ∀ i, 1 < (F i).natDegree ∧ ¬ (F i).IsLinearlyMonomial) :
    (⋃ i : ι, ⋃ j : ι,
      {(a, b) : K[X] × K[X] |
        a.natDegree = 1 ∧ b.natDegree = 1 ∧ a.comp (F i) = (F j).comp b}).Finite :=
  Set.finite_iUnion fun i ↦
    Set.finite_iUnion fun j ↦ finite_linear_intertwiners (F j) (hF i).1 (hF i).2

end FinitenessOfLinearIntertwiners

section Witnesses

/-- Positive witness over $\mathbb{Q}[X]$: $X^2$ is linearly monomial. -/
theorem isLinearlyMonomial_X_sq : (X ^ 2 : ℚ[X]).IsLinearlyMonomial := isLinearlyMonomial_X_pow 2

/-- Positive witness over $\mathbb{Q}[X]$: $(X + 1)^2$ is linearly monomial. -/
theorem isLinearlyMonomial_X_add_one_sq : ((X + 1 : ℚ[X]) ^ 2).IsLinearlyMonomial := by
  have hcomp : ((X + 1 : ℚ[X]) ^ 2) = (X ^ 2 : ℚ[X]).comp (X + C 1) := by simp
  rw [hcomp, isLinearlyMonomial_comp_right_iff (natDegree_X_add_C 1)]; exact isLinearlyMonomial_X_sq

/-- Negative witness over $\mathbb{Q}[X]$: $X^3 + X$ is not linearly monomial. -/
theorem not_isLinearlyMonomial_X_cube_add_X : ¬ (X ^ 3 + X : ℚ[X]).IsLinearlyMonomial := by
  let P : ℚ[X] := X ^ 3 + X
  have hdeg : P.natDegree = 3 := by
    have hlt : (X : ℚ[X]).degree < (X ^ 3 : ℚ[X]).degree := by simp
    simpa [P] using natDegree_add_eq_left_of_degree_lt hlt
  have hnot : ¬ P.IsLinearlyMonomial := by
    rw [not_isLinearlyMonomial_iff_exists_coeff_depressNorm_ne_zero (by omega)]
    refine ⟨1, le_rfl, by omega, ?_⟩
    have hcoeff2 : P.coeff (P.natDegree - 1) = 0 := by rw [hdeg]; simp [P, coeff_X]
    have hshift : P.depressShift = 0 := by rw [depressShift_def, hcoeff2, neg_zero, zero_div]
    rw [coeff_depressNorm_of_pos (by omega), hshift, C_0, add_zero, comp_X]
    simp [P]
  exact hnot

/-- Over $\mathbb{Q}[X]$, there exists a linearly monomial polynomial of degree $\ge 2$. -/
theorem exists_isLinearlyMonomial : ∃ p : ℚ[X], 2 ≤ p.natDegree ∧ p.IsLinearlyMonomial :=
  ⟨X ^ 2, by simp, isLinearlyMonomial_X_sq⟩

/-- Over $\mathbb{Q}[X]$, there exists a polynomial of degree $> 1$ not linearly monomial. -/
theorem exists_not_isLinearlyMonomial : ∃ p : ℚ[X], 1 < p.natDegree ∧ ¬ p.IsLinearlyMonomial :=
  ⟨X ^ 3 + X, by
    rw [natDegree_add_eq_left_of_degree_lt (by simp : (X : ℚ[X]).degree < (X ^ 3).degree),
      natDegree_X_pow]; omega,
    not_isLinearlyMonomial_X_cube_add_X⟩

/-- Sharpness witness for `Polynomial.finite_linear_intertwiners`: when `IsLinearlyMonomial`
holds ($F = G = X^2 \in \mathbb{Q}[X]$), $a \circ X^2 = X^2 \circ b$ admits infinitely many
linear solutions $(c^2 X, c X)$. -/
theorem infinite_linear_intertwiners_X_sq :
    {(a, b) : ℚ[X] × ℚ[X] |
      a.natDegree = 1 ∧ b.natDegree = 1 ∧ a.comp (X ^ 2) = (X ^ 2).comp b}.Infinite := by
  let f : ℕ → ℚ[X] × ℚ[X] := fun n ↦ (C (((n + 1 : ℕ) : ℚ) ^ 2) * X, C ((n + 1 : ℕ) : ℚ) * X)
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hcoeff := congrArg (fun p : ℚ[X] × ℚ[X] ↦ p.2.coeff 1) hmn
    simp only [f, coeff_C_mul_X] at hcoeff
    exact Nat.cast_injective hcoeff |> Nat.succ.inj
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hc : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact ⟨natDegree_C_mul_X _ (pow_ne_zero 2 hc), natDegree_C_mul_X _ hc,
    by rw [mul_comp, C_comp, X_comp, pow_comp, X_comp, mul_pow, ← C_pow]⟩

end Witnesses

end Polynomial
