module

public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Polynomial Difference Quotients and Krylov Resolvent Calculus

Given a commutative ring $R$, a polynomial $p \in R[X]$, and a scalar $a \in R$, the polynomial
difference quotient is defined by monic Euclidean division of $p(X) - p(a)$ by $X - a$:
\[
  p^{[a]}(X) \coloneqq (p(X) - C(p(a))) /_m (X - C(a)) \in R[X].
\]
Because $a$ is a root of $p(X) - C(p(a))$, the factor identity
$(X - C(a)) \cdot p^{[a]}(X) = p(X) - C(p(a))$ holds unconditionally over any commutative ring
$R$ without integral-domain or field assumptions.

Over any $R$-module $M$ and endomorphism $f \in \mathrm{End}_R(M)$, substituting $f$ yields the
resolvent factorization $(f - a \cdot \mathrm{id}_M) \circ p^{[a]}(f) = p(f) - p(a) \cdot
\mathrm{id}_M$, which turns annihilating polynomials $p(f)(v) = 0$ into explicit eigenvectors
$p^{[a]}(f)(v) \in E_a(f)$ when $p(a) = 0$, and over a field $K$ expresses the resolvent action
$(f - a \cdot \mathrm{id}_V)^{-1}(v) = -p(a)^{-1} p^{[a]}(f)(v) \in K_f(v)$ when $p(a) \neq 0$
and $f - a \cdot \mathrm{id}_V$ is invertible.

## Main definitions

- `PaperLib.Polynomial.diffQuot`, `PaperLib.Polynomial.diffQuot_def`: polynomial difference
  quotient $(p - C(p(a))) /_m (X - C(a))$ over a commutative ring.

## Main results

- `PaperLib.Polynomial.X_sub_C_mul_diffQuot`, `PaperLib.Polynomial.diffQuot_mul_X_sub_C`,
  `PaperLib.Polynomial.eq_diffQuot_of_mul_eq`: exact factorization and uniqueness identities.
- `PaperLib.Polynomial.diffQuot_add`, `PaperLib.Polynomial.diffQuot_sub`,
  `PaperLib.Polynomial.diffQuot_neg`, `PaperLib.Polynomial.diffQuot_smul`,
  `PaperLib.Polynomial.diffQuot_zero`, `PaperLib.Polynomial.diffQuot_one`,
  `PaperLib.Polynomial.diffQuot_C`, `PaperLib.Polynomial.diffQuot_X`,
  `PaperLib.Polynomial.diffQuot_X_sub_C`, `PaperLib.Polynomial.diffQuot_mul`,
  `PaperLib.Polynomial.diffQuot_X_pow`: linearity, Leibniz product rule, and monomial power
  expansion.
- `PaperLib.Polynomial.natDegree_diffQuot_lt`, `PaperLib.Polynomial.degree_diffQuot_lt`,
  `PaperLib.Polynomial.diffQuot_eq_zero_of_natDegree_eq_zero`,
  `PaperLib.Polynomial.Monic.diffQuot`: degree drop and monicity preservation.
- `PaperLib.Module.End.aeval_diffQuot_mul_sub_smul`,
  `PaperLib.Module.End.sub_smul_mul_aeval_diffQuot`,
  `PaperLib.Module.End.apply_sub_smul_aeval_diffQuot_of_aeval_eq_zero`,
  `PaperLib.Module.End.apply_aeval_diffQuot_mem_eigenspace_of_isRoot`,
  `PaperLib.Module.End.inv_sub_smul_apply_eq_diffQuot`,
  `PaperLib.Module.End.inv_sub_smul_apply_mem_krylovSubmodule`,
  `PaperLib.Module.End.inv_sub_smul_apply_mem_krylovSubmodule_of_finiteDimensional`:
  endomorphism resolvent identities, Krylov invariance of resolvents, and eigenvector synthesis.

## References

- S. Lang, *Algebra*, 3rd ed., Springer, 2002, doi:10.1007/978-1-4613-0041-0.
- N. Bourbaki, *Algebra. II. Chapters 4–7*, Springer-Verlag, 1990, ISBN 3-540-19375-8.
- J. Liesen and Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford
  University Press, 2012, doi:10.1093/acprof:oso/9780199655410.001.0001.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The polynomial difference quotient $p^{[a]}(X) \coloneqq (p(X) - C(p(a))) /_m (X - C(a))$
of a univariate polynomial $p \in R[X]$ at a scalar $a \in R$ over a commutative ring $R$. -/
noncomputable def diffQuot (p : R[X]) (a : R) : R[X] :=
  (p - C (p.eval a)) /ₘ (X - C a)

/-- Definitional unfolding of `PaperLib.Polynomial.diffQuot`. -/
theorem diffQuot_def (p : R[X]) (a : R) :
    diffQuot p a = (p - C (p.eval a)) /ₘ (X - C a) := by rfl

/-- Left factorization identity: $(X - C(a)) \cdot p^{[a]}(X) = p(X) - C(p(a))$. -/
theorem X_sub_C_mul_diffQuot (p : R[X]) (a : R) :
    (X - C a) * diffQuot p a = p - C (p.eval a) := by
  rw [diffQuot_def, mul_divByMonic_eq_iff_isRoot]
  simp [IsRoot]

/-- Right factorization identity: $p^{[a]}(X) \cdot (X - C(a)) = p(X) - C(p(a))$. -/
theorem diffQuot_mul_X_sub_C (p : R[X]) (a : R) :
    diffQuot p a * (X - C a) = p - C (p.eval a) := by
  rw [mul_comm, X_sub_C_mul_diffQuot]

/-- Uniqueness of the difference quotient: if $(X - C(a)) q = p - C(p(a))$ in $R[X]$, then
$q = p^{[a]}$. -/
theorem eq_diffQuot_of_mul_eq {p q : R[X]} {a : R}
    (hq : (X - C a) * q = p - C (p.eval a)) : q = diffQuot p a := by
  rw [diffQuot_def, ← hq, mul_divByMonic_cancel_left q (monic_X_sub_C a)]

/-- The difference quotient of $0$ is $0$. -/
@[simp]
theorem diffQuot_zero (a : R) : diffQuot (0 : R[X]) a = 0 := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  simp

/-- The difference quotient of $1$ is $0$. -/
@[simp]
theorem diffQuot_one (a : R) : diffQuot (1 : R[X]) a = 0 := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  simp

/-- The difference quotient of a constant polynomial $C(r)$ is $0$. -/
@[simp]
theorem diffQuot_C (r a : R) : diffQuot (C r) a = 0 := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  simp

/-- The difference quotient of $X$ at $a$ is $1$. -/
@[simp]
theorem diffQuot_X (a : R) : diffQuot (X : R[X]) a = 1 := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  simp

/-- The difference quotient of $X - C(b)$ at $a$ is $1$. -/
theorem diffQuot_X_sub_C (b a : R) : diffQuot (X - C b) a = 1 := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  simp only [eval_sub, eval_X, eval_C, map_sub, mul_one]
  ring

/-- Additivity of the polynomial difference quotient. -/
@[simp]
theorem diffQuot_add (p q : R[X]) (a : R) :
    diffQuot (p + q) a = diffQuot p a + diffQuot q a := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  rw [mul_add, X_sub_C_mul_diffQuot, X_sub_C_mul_diffQuot, eval_add, map_add]
  ring

/-- Subtractivity of the polynomial difference quotient. -/
@[simp]
theorem diffQuot_sub (p q : R[X]) (a : R) :
    diffQuot (p - q) a = diffQuot p a - diffQuot q a := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  rw [mul_sub, X_sub_C_mul_diffQuot, X_sub_C_mul_diffQuot, eval_sub, map_sub]
  ring

/-- Negation commutes with the polynomial difference quotient. -/
@[simp]
theorem diffQuot_neg (p : R[X]) (a : R) : diffQuot (-p) a = -(diffQuot p a) := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  rw [mul_neg, X_sub_C_mul_diffQuot, eval_neg, map_neg]
  ring

/-- Scalar multiplication commutes with the polynomial difference quotient. -/
@[simp]
theorem diffQuot_smul {S : Type*} [SMulZeroClass S R] [IsScalarTower S R R]
    (s : S) (p : R[X]) (a : R) : diffQuot (s • p) a = s • diffQuot p a := by
  have hs (q : R[X]) : s • q = (s • (1 : R)) • q := by
    ext n
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    conv_lhs => rw [← one_mul (q.coeff n), ← smul_mul_assoc]
  have heval : (s • p).eval a = (s • (1 : R)) * p.eval a := by
    rw [hs p, smul_eq_C_mul, eval_mul, eval_C]
  rw [diffQuot_def, diffQuot_def, heval, hs p, hs ((p - C (p.eval a)) /ₘ (X - C a)),
    ← smul_eq_mul, ← smul_C, ← smul_sub, smul_divByMonic]

/-- Skew-Leibniz product rule for the polynomial difference quotient:
$(u v)^{[a]} = u^{[a]} v + C(u(a)) v^{[a]}$. -/
theorem diffQuot_mul (u v : R[X]) (a : R) :
    diffQuot (u * v) a = diffQuot u a * v + C (u.eval a) * diffQuot v a := by
  symm
  refine eq_diffQuot_of_mul_eq ?_
  calc
    (X - C a) * (diffQuot u a * v + C (u.eval a) * diffQuot v a)
      = ((X - C a) * diffQuot u a) * v + C (u.eval a) * ((X - C a) * diffQuot v a) := by ring
    _ = (u - C (u.eval a)) * v + C (u.eval a) * (v - C (v.eval a)) := by
        rw [X_sub_C_mul_diffQuot, X_sub_C_mul_diffQuot]
    _ = u * v - C ((u * v).eval a) := by
        rw [eval_mul, map_mul]
        ring

/-- Explicit expansion of the difference quotient of a monomial power $X^n$:
$(X^n)^{[a]} = \sum_{j=0}^{n-1} C(a^{n - 1 - j}) X^j$. -/
theorem diffQuot_X_pow (n : ℕ) (a : R) :
    diffQuot (X ^ n : R[X]) a = ∑ j ∈ Finset.range n, C (a ^ (n - 1 - j)) * X ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, diffQuot_mul, diffQuot_X, mul_one, ih, eval_pow, eval_X,
      Finset.sum_range_succ']
    simp only [Nat.succ_sub_one, Nat.sub_zero, pow_zero, mul_one]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← pow_succ, show n - (j + 1) = n - 1 - j by omega]

/-- If $p \in R[X]$ has positive natural degree, then $p^{[a]}$ has strictly smaller natural
degree. -/
theorem natDegree_diffQuot_lt {p : R[X]} (hp : 0 < p.natDegree) (a : R) :
    (diffQuot p a).natDegree < p.natDegree := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hN : Nontrivial R := Nontrivial.of_polynomial_ne hp_ne
  have hC : (C (p.eval a)).natDegree < p.natDegree := by simpa [natDegree_C] using hp
  rw [diffQuot_def, natDegree_divByMonic _ (monic_X_sub_C a),
    natDegree_sub_eq_left_of_natDegree_lt hC, natDegree_X_sub_C]
  omega

/-- For any nonzero polynomial $p \in R[X]$, $\deg(p^{[a]}) < \deg(p)$. -/
theorem degree_diffQuot_lt {p : R[X]} (hp : p ≠ 0) (a : R) :
    (diffQuot p a).degree < p.degree := by
  have hbot : ⊥ < p.degree := bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hp)
  by_cases hdeg : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, diffQuot_C, degree_zero]
    rwa [← eq_C_of_natDegree_eq_zero hdeg]
  · have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
    by_cases hq : diffQuot p a = 0
    · rw [hq, degree_zero]
      exact hbot
    · rw [degree_eq_natDegree hq, degree_eq_natDegree hp]
      exact Nat.cast_lt.mpr (natDegree_diffQuot_lt hp_pos a)

/-- Any polynomial of natural degree $0$ has zero difference quotient. -/
theorem diffQuot_eq_zero_of_natDegree_eq_zero {p : R[X]} (hp : p.natDegree = 0) (a : R) :
    diffQuot p a = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp, diffQuot_C]

/-- The difference quotient of a monic polynomial of positive natural degree is monic. -/
theorem Monic.diffQuot {p : R[X]} (hp : p.Monic) (hdeg : 0 < p.natDegree) (a : R) :
    (diffQuot p a).Monic := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hN : Nontrivial R := Nontrivial.of_polynomial_ne hp_ne
  have hC : (C (p.eval a)).natDegree < p.natDegree := by simpa [natDegree_C] using hdeg
  have hsub_ne : p - C (p.eval a) ≠ 0 := fun h ↦ by
    have hnd := congrArg natDegree h
    rw [natDegree_sub_eq_left_of_natDegree_lt hC, natDegree_zero] at hnd
    omega
  have hsub_deg : (X - C a).degree ≤ (p - C (p.eval a)).degree := by
    rw [degree_X_sub_C, degree_eq_natDegree hsub_ne, natDegree_sub_eq_left_of_natDegree_lt hC]
    exact Nat.cast_le.mpr hdeg
  have hsub_mon : (p - C (p.eval a)).Monic :=
    hp.sub_of_left (by
      rw [degree_eq_natDegree hp_ne]
      exact (degree_C_le).trans_lt (Nat.cast_lt.mpr hdeg))
  rw [Monic, diffQuot_def, leadingCoeff_divByMonic_of_monic (monic_X_sub_C a) hsub_deg,
    hsub_mon.leadingCoeff]

end CommRing

end PaperLib.Polynomial

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End
open _root_.Polynomial
open PaperLib.Polynomial

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Operator difference-quotient identity on the right:
$p^{[a]}(f) \circ (f - a \cdot \mathrm{id}_M) = p(f) - p(a) \cdot \mathrm{id}_M$. -/
theorem aeval_diffQuot_mul_sub_smul (f : End R M) (p : R[X]) (a : R) :
    aeval f (diffQuot p a) * (f - a • (1 : End R M)) = aeval f p - p.eval a • (1 : End R M) := by
  have hX : aeval f (X - C a) = f - a • (1 : End R M) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← hX, ← map_mul, diffQuot_mul_X_sub_C, map_sub, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- Operator difference-quotient identity on the left:
$(f - a \cdot \mathrm{id}_M) \circ p^{[a]}(f) = p(f) - p(a) \cdot \mathrm{id}_M$. -/
theorem sub_smul_mul_aeval_diffQuot (f : End R M) (p : R[X]) (a : R) :
    (f - a • (1 : End R M)) * aeval f (diffQuot p a) = aeval f p - p.eval a • (1 : End R M) := by
  have hX : aeval f (X - C a) = f - a • (1 : End R M) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [← hX, ← map_mul, X_sub_C_mul_diffQuot, map_sub, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- Evaluating $(f - a \cdot \mathrm{id}_M)$ on $p^{[a]}(f)(v)$ when $p(f)(v) = 0$ yields
$-(p(a) \cdot v)$. -/
theorem apply_sub_smul_aeval_diffQuot_of_aeval_eq_zero {f : End R M} {p : R[X]} {v : M}
    (hp : aeval f p v = 0) (a : R) :
    (f - a • (1 : End R M)) (aeval f (diffQuot p a) v) = -(p.eval a • v) := by
  have h := LinearMap.congr_fun (sub_smul_mul_aeval_diffQuot f p a) v
  simpa [hp] using h

/-- If $p(f)(v) = 0$ and $a \in R$ is a root of $p$, then $p^{[a]}(f)(v)$ belongs to the
$a$-eigenspace of $f$. -/
theorem apply_aeval_diffQuot_mem_eigenspace_of_isRoot {f : End R M} {p : R[X]} {v : M}
    (hp : aeval f p v = 0) {a : R} (ha : p.IsRoot a) :
    aeval f (diffQuot p a) v ∈ f.eigenspace a := by
  rw [eigenspace_def, LinearMap.mem_ker, apply_sub_smul_aeval_diffQuot_of_aeval_eq_zero hp a,
    ha.eq_zero, zero_smul, neg_zero]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, if $f - a \cdot \mathrm{id}_V$ is a unit and $p(f)(v) = 0$ with
$p(a) \neq 0$, then $(f - a \cdot \mathrm{id}_V)^{-1}(v) = -p(a)^{-1} \cdot p^{[a]}(f)(v)$. -/
theorem inv_sub_smul_apply_eq_diffQuot {f : End K V} {a : K}
    (hf : IsUnit (f - a • (1 : End K V))) {p : K[X]} {v : V}
    (hp : aeval f p v = 0) (ha : p.eval a ≠ 0) :
    Ring.inverse (f - a • (1 : End K V)) v = -(p.eval a)⁻¹ • aeval f (diffQuot p a) v := by
  have hstep : (f - a • (1 : End K V)) (-(p.eval a)⁻¹ • aeval f (diffQuot p a) v) = v := by
    rw [map_smul, apply_sub_smul_aeval_diffQuot_of_aeval_eq_zero hp a, neg_smul, smul_neg,
      neg_neg, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hleft := LinearMap.congr_fun (Ring.inverse_mul_cancel (f - a • (1 : End K V)) hf)
    (-(p.eval a)⁻¹ • aeval f (diffQuot p a) v)
  change Ring.inverse (f - a • (1 : End K V))
    ((f - a • (1 : End K V)) (-(p.eval a)⁻¹ • aeval f (diffQuot p a) v)) = _ at hleft
  rw [hstep, one_apply_eq_self] at hleft
  exact hleft

/-- Over a field $K$, if $f - a \cdot \mathrm{id}_V$ is a unit and $p(f)(v) = 0$ with
$p(a) \neq 0$, then $(f - a \cdot \mathrm{id}_V)^{-1}(v)$ lies in the Krylov submodule
$K_f(v)$. -/
theorem inv_sub_smul_apply_mem_krylovSubmodule {f : End K V} {a : K}
    (hf : IsUnit (f - a • (1 : End K V))) {p : K[X]} {v : V}
    (hp : aeval f p v = 0) (ha : p.eval a ≠ 0) :
    Ring.inverse (f - a • (1 : End K V)) v ∈ f.krylovSubmodule v := by
  rw [inv_sub_smul_apply_eq_diffQuot hf hp ha]
  exact Submodule.smul_mem _ _ (mem_krylovSubmodule_iff_exists_aeval.mpr ⟨diffQuot p a, rfl⟩)

/-- Over a finite-dimensional vector space $V$ over a field $K$, if $f - a \cdot \mathrm{id}_V$
is a unit, then $(f - a \cdot \mathrm{id}_V)^{-1}(v)$ lies in the Krylov submodule $K_f(v)$ for
every $v \in V$. -/
theorem inv_sub_smul_apply_mem_krylovSubmodule_of_finiteDimensional [FiniteDimensional K V]
    {f : End K V} {a : K} (hf : IsUnit (f - a • (1 : End K V))) (v : V) :
    Ring.inverse (f - a • (1 : End K V)) v ∈ f.krylovSubmodule v := by
  have ha : (minpoly K f).eval a ≠ 0 := by
    intro hroot
    have heig : f.HasEigenvalue a := hasEigenvalue_of_isRoot hroot
    have hker : LinearMap.ker (f - a • (1 : End K V)) ≠ ⊥ := by
      rwa [← eigenspace_def, ← hasEigenvalue_iff]
    exact hker ((LinearMap.isUnit_iff_ker_eq_bot _).mp hf)
  exact inv_sub_smul_apply_mem_krylovSubmodule hf
    (by rw [minpoly.aeval, LinearMap.zero_apply]) ha

end Field

end PaperLib.Module.End
