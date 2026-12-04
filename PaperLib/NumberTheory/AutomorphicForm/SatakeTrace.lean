module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Iwahori–Hecke Projectors, Satake Polynomials, and Petersson–Kuznetsov Traces

Algebraic and spectral foundations for Iwahori–Hecke projectors, complete homogeneous Satake
polynomials, local unramified inverse Euler factors, and Petersson–Kuznetsov spectral traces:
* **Iwahori–Hecke projectors**: quadratic polynomial $H_q(T) = (T - q)(T + 1)$, factors
  $e_+(T) = T + 1$ and $e_-(q, T) = T - q$, normalized projectors $p_+(u, T)$ and $p_-(q, u, T)$,
  explicit unit inverse $q^{-1}(T - (q - 1))$, and orthogonal eigen-idempotents over any ring $R$;
* **Satake polynomials and Euler factors**: $h_m(\alpha, \beta)$, Hecke recurrences, Satake trace
  $t(\alpha) = \alpha + \alpha^{-1}$, local inverse Euler factors ($\zeta$, $\mathrm{GL}_2$,
  twisted $\mathrm{GL}_2$, $\mathrm{Sym}^2$, $\mathrm{Sym}^3$, Rankin–Selberg, $\mathrm{GL}_m$),
  truncated Satake generating series, and Clebsch–Gordan factorizations;
* **Petersson–Kuznetsov traces**: Chebyshev specialization (`Polynomial.Chebyshev.S`), archimedean
  $|S_m(2\cos\theta)| \le m + 1$ bounds, balance predicate, Sato–Tate moments, and Kuznetsov–Zagier
  Fubini reciprocity.

## Main declarations

- `AutomorphicForm.iwahoriQuad`, `AutomorphicForm.iwahoriSphericalFactor`,
  `AutomorphicForm.iwahoriSignFactor`, `AutomorphicForm.iwahoriSphericalProj`,
  `AutomorphicForm.iwahoriSignProj`, `AutomorphicForm.iwahoriUnitOfQuadEqZero`
- `AutomorphicForm.iwahoriQuad_eq_zero_iff`,
  `AutomorphicForm.iwahoriSphericalProj_add_iwahoriSignProj`,
  `AutomorphicForm.iwahoriSphericalProj_sq`, `AutomorphicForm.iwahoriSignProj_sq`,
  `AutomorphicForm.iwahoriSphericalProj_mul_iwahoriSignProj`,
  `AutomorphicForm.iwahoriSignProj_mul_iwahoriSphericalProj`,
  `AutomorphicForm.mul_iwahoriSphericalProj`, `AutomorphicForm.mul_iwahoriSignProj`
- `AutomorphicForm.completeSatakePoly`, `AutomorphicForm.sub_mul_completeSatakePoly`,
  `AutomorphicForm.completeSatakePoly_add_two`, `AutomorphicForm.satakeTrace`
- `AutomorphicForm.invZetaFactor`, `AutomorphicForm.invGL2Factor`,
  `AutomorphicForm.invGL2TwistFactor`, `AutomorphicForm.invSym2Factor`,
  `AutomorphicForm.invSym3Factor`, `AutomorphicForm.invRankinSelbergFactor`,
  `AutomorphicForm.invGLnFactor`, `AutomorphicForm.invGL2Factor_mul_sum_completeSatakePoly`
- `AutomorphicForm.completeSatakePoly_eq_eval_chebyshev_S_of_mul_eq_one`,
  `AutomorphicForm.abs_eval_chebyshev_S_two_mul_cos_le`,
  `AutomorphicForm.peterssonChebyshevTrace`,
  `AutomorphicForm.abs_peterssonChebyshevTrace_two_mul_cos_le`,
  `AutomorphicForm.SatisfiesPeterssonKuznetsovBalance`,
  `AutomorphicForm.satoTateMoment_eq_delta_add_div`,
  `AutomorphicForm.kuznetsovZagierTransform`, `AutomorphicForm.kuznetsovZagierLinearMap`,
  `AutomorphicForm.sum_mul_kuznetsovZagierTransform`
-/

@[expose] public section

namespace AutomorphicForm

/-! ### 1. Iwahori–Hecke Quadratic Relations and Orthogonal Idempotents -/

section IwahoriHecke

variable {R : Type*} [Ring R]

/-- The Iwahori–Hecke quadratic polynomial $H_q(T) := (T - q)(T + 1) \in R$ over a ring $R$ at
residue parameter $q \in R$ and Hecke element $T \in R$. -/
def iwahoriQuad (q T : R) : R := (T - q) * (T + 1)

/-- Unfolding formula for `AutomorphicForm.iwahoriQuad`. -/
lemma iwahoriQuad_def (q T : R) : iwahoriQuad q T = (T - q) * (T + 1) := rfl

/-- The unnormalized spherical factor $e_+(T) := T + 1 \in R$ over a ring $R$. -/
def iwahoriSphericalFactor (T : R) : R := T + 1

/-- Unfolding formula for `AutomorphicForm.iwahoriSphericalFactor`. -/
lemma iwahoriSphericalFactor_def (T : R) : iwahoriSphericalFactor T = T + 1 := rfl

/-- Evaluation of the spherical factor at $T = 0$: $e_+(0) = 1$. -/
@[simp, grind =]
lemma iwahoriSphericalFactor_zero : iwahoriSphericalFactor (0 : R) = 1 := by
  simp [iwahoriSphericalFactor]

/-- Evaluation of the spherical factor at $T = -1$: $e_+(-1) = 0$. -/
@[simp, grind =]
lemma iwahoriSphericalFactor_neg_one : iwahoriSphericalFactor (-1 : R) = 0 := by
  simp [iwahoriSphericalFactor]

/-- The unnormalized sign factor $e_-(q, T) := T - q \in R$ over a ring $R$. -/
def iwahoriSignFactor (q T : R) : R := T - q

/-- Unfolding formula for `AutomorphicForm.iwahoriSignFactor`. -/
lemma iwahoriSignFactor_def (q T : R) : iwahoriSignFactor q T = T - q := rfl

/-- Evaluation of the sign factor at $T = q$: $e_-(q, q) = 0$. -/
@[simp, grind =]
lemma iwahoriSignFactor_self (q : R) : iwahoriSignFactor q q = 0 := by simp [iwahoriSignFactor]

/-- Evaluation of the sign factor at $q = 0$: $e_-(0, T) = T$. -/
@[simp, grind =]
lemma iwahoriSignFactor_zero_left (T : R) : iwahoriSignFactor 0 T = T := by simp [iwahoriSignFactor]

/-- Given a unit $u \in R^\times$ representing $q + 1$, the normalized spherical projector is
$p_+(u, T) := u^{-1}(T + 1) \in R$. -/
def iwahoriSphericalProj (u : Rˣ) (T : R) : R := ↑u⁻¹ * (T + 1)

/-- Unfolding formula for `AutomorphicForm.iwahoriSphericalProj`. -/
lemma iwahoriSphericalProj_def (u : Rˣ) (T : R) : iwahoriSphericalProj u T = ↑u⁻¹ * (T + 1) := rfl

/-- Evaluation of the normalized spherical projector at $T = -1$: $p_+(u, -1) = 0$. -/
@[simp, grind =]
lemma iwahoriSphericalProj_neg_one (u : Rˣ) : iwahoriSphericalProj u (-1) = 0 := by
  simp [iwahoriSphericalProj]

/-- Evaluation of the normalized spherical projector at $u = 1$: $p_+(1, T) = T + 1$. -/
@[simp, grind =]
lemma iwahoriSphericalProj_one_left (T : R) : iwahoriSphericalProj 1 T = T + 1 := by
  simp [iwahoriSphericalProj]

/-- Given a parameter $q \in R$ and a unit $u \in R^\times$ representing $q + 1$, the normalized
sign projector is $p_-(q, u, T) := -u^{-1}(T - q) \in R$. -/
def iwahoriSignProj (q : R) (u : Rˣ) (T : R) : R := -↑u⁻¹ * (T - q)

/-- Unfolding formula for `AutomorphicForm.iwahoriSignProj`. -/
lemma iwahoriSignProj_def (q : R) (u : Rˣ) (T : R) :
    iwahoriSignProj q u T = -↑u⁻¹ * (T - q) := rfl

/-- Evaluation of the normalized sign projector at $T = q$: $p_-(q, u, q) = 0$. -/
@[simp, grind =]
lemma iwahoriSignProj_self (q : R) (u : Rˣ) : iwahoriSignProj q u q = 0 := by
  simp [iwahoriSignProj]

/-- Evaluation of the normalized sign projector at $u = 1$: $p_-(q, 1, T) = -(T - q)$. -/
@[simp, grind =]
lemma iwahoriSignProj_one_left (q T : R) : iwahoriSignProj q 1 T = -(T - q) := by
  simp [iwahoriSignProj]

/-- At $T = q$, the Iwahori–Hecke quadratic polynomial vanishes: $H_q(q) = 0$. -/
@[simp, grind =]
theorem iwahoriQuad_self (q : R) : iwahoriQuad q q = 0 := by simp [iwahoriQuad]

/-- At $T = -1$, the Iwahori–Hecke quadratic polynomial vanishes: $H_q(-1) = 0$. -/
@[simp, grind =]
theorem iwahoriQuad_neg_one (q : R) : iwahoriQuad q (-1) = 0 := by simp [iwahoriQuad]

/-- Factorization of the Iwahori–Hecke quadratic polynomial into the sign and spherical factors:
$H_q(T) = e_-(q, T)\,e_+(T)$. -/
theorem iwahoriQuad_eq_mul_factors (q T : R) :
    iwahoriQuad q T = iwahoriSignFactor q T * iwahoriSphericalFactor T := rfl

/-- Expanded polynomial form $H_q(T) = T^2 - (q - 1)T - q$ over any ring $R$. -/
theorem iwahoriQuad_eq_sub_sub (q T : R) : iwahoriQuad q T = T ^ 2 - (q - 1) * T - q := by
  simp only [iwahoriQuad, sub_mul, mul_add, mul_one, one_mul, sq]; abel

/-- Equivalence between $H_q(T) = 0$ and the quadratic Hecke relation $T^2 = (q - 1)T + q$ over
any ring $R$. -/
theorem iwahoriQuad_eq_zero_iff (q T : R) : iwahoriQuad q T = 0 ↔ T ^ 2 = (q - 1) * T + q := by
  rw [iwahoriQuad_eq_sub_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- Two-sided unit in $R^\times$ constructed from an element $T \in R$ satisfying $H_q(T) = 0$ and
commuting with a unit $q \in R^\times$, with explicit inverse $q^{-1}(T - (q - 1))$. -/
def iwahoriUnitOfQuadEqZero (q : Rˣ) (T : R) (hq : Commute (q : R) T)
    (h : iwahoriQuad (q : R) T = 0) : Rˣ where
  val := T
  inv := ↑q⁻¹ * (T - ((q : R) - 1))
  val_inv := by
    have key : T * (T - ((q : R) - 1)) = iwahoriQuad (q : R) T + (q : R) := by
      simp only [iwahoriQuad, sub_mul, mul_sub, mul_add, mul_one, hq.eq]; abel
    rw [← mul_assoc, ← hq.units_inv_left.eq, mul_assoc, key, h, zero_add, q.inv_mul]
  inv_val := by
    have key : (T - ((q : R) - 1)) * T = iwahoriQuad (q : R) T + (q : R) := by
      simp only [iwahoriQuad, sub_mul, mul_add, mul_one, one_mul]; abel
    rw [mul_assoc, key, h, zero_add, q.inv_mul]

/-- The underlying ring element of `AutomorphicForm.iwahoriUnitOfQuadEqZero` is $T$. -/
@[simp, grind =]
lemma val_iwahoriUnitOfQuadEqZero (q : Rˣ) (T : R) (hq : Commute (q : R) T)
    (h : iwahoriQuad (q : R) T = 0) : ((iwahoriUnitOfQuadEqZero q T hq h : Rˣ) : R) = T := rfl

/-- The inverse of `AutomorphicForm.iwahoriUnitOfQuadEqZero` is $q^{-1}(T - (q - 1))$. -/
@[simp, grind =]
lemma val_inv_iwahoriUnitOfQuadEqZero (q : Rˣ) (T : R) (hq : Commute (q : R) T)
    (h : iwahoriQuad (q : R) T = 0) :
    (↑(iwahoriUnitOfQuadEqZero q T hq h)⁻¹ : R) = ↑q⁻¹ * (T - ((q : R) - 1)) := rfl

/-- Any element $T \in R$ commuting with a unit $q$ and satisfying $H_q(T) = 0$ is a two-sided unit
in $R$. -/
theorem isUnit_of_iwahoriQuad_eq_zero {q T : R} (hq : Commute q T) (h : iwahoriQuad q T = 0)
    (hu : IsUnit q) : IsUnit T := by
  rcases hu with ⟨q₀, rfl⟩; exact ⟨iwahoriUnitOfQuadEqZero q₀ T hq h, rfl⟩

/-- Partition of unity $p_+(u, T) + p_-(q, u, T) = 1$ whenever $u \in R^\times$ satisfies
$u = q + 1$. -/
theorem iwahoriSphericalProj_add_iwahoriSignProj {q : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (T : R) :
    iwahoriSphericalProj u T + iwahoriSignProj q u T = 1 := by
  have hsub : (T + 1) - (T - q) = (u : R) := by rw [hu]; abel
  calc
    iwahoriSphericalProj u T + iwahoriSignProj q u T
      = ↑u⁻¹ * ((T + 1) - (T - q)) := by
          rw [iwahoriSphericalProj, iwahoriSignProj, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    _ = ↑u⁻¹ * (u : R) := by rw [hsub]
    _ = 1 := u.inv_mul

private lemma commute_inv_of_eq_add_one {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) : Commute (↑u⁻¹ : R) T := by
  have huT : Commute (u : R) T := by rw [hu]; exact hq.add_left (Commute.one_left T)
  exact huT.units_inv_left

private lemma add_one_mul_sub_eq_iwahoriQuad {q T : R} (hq : Commute q T) :
    (T + 1) * (T - q) = iwahoriQuad q T := by
  simp only [iwahoriQuad, add_mul, sub_mul, mul_sub, mul_add, mul_one, one_mul, hq.eq]; abel

/-- Mutual orthogonality $p_+(u, T)\,p_-(q, u, T) = 0$ when $u = q + 1$, $q T = T q$, and
$H_q(T) = 0$. -/
theorem iwahoriSphericalProj_mul_iwahoriSignProj {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) (h : iwahoriQuad q T = 0) :
    iwahoriSphericalProj u T * iwahoriSignProj q u T = 0 := by
  have huinv : Commute (↑u⁻¹ : R) (T + 1) :=
    (commute_inv_of_eq_add_one hu hq).add_right (Commute.one_right _)
  calc
    iwahoriSphericalProj u T * iwahoriSignProj q u T
      = -(↑u⁻¹ * ((T + 1) * ↑u⁻¹) * (T - q)) := by
          simp only [iwahoriSphericalProj, iwahoriSignProj, mul_neg, neg_mul, mul_assoc]
    _ = -(↑u⁻¹ * ↑u⁻¹ * ((T + 1) * (T - q))) := by rw [← huinv.eq]; simp only [mul_assoc]
    _ = 0 := by rw [add_one_mul_sub_eq_iwahoriQuad hq, h, mul_zero, neg_zero]

/-- Mutual orthogonality $p_-(q, u, T)\,p_+(u, T) = 0$ when $u = q + 1$, $q T = T q$, and
$H_q(T) = 0$. -/
theorem iwahoriSignProj_mul_iwahoriSphericalProj {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) (h : iwahoriQuad q T = 0) :
    iwahoriSignProj q u T * iwahoriSphericalProj u T = 0 := by
  have huq : Commute (u : R) q := by rw [hu]; exact (Commute.refl q).add_left (Commute.one_left q)
  have huinv : Commute (↑u⁻¹ : R) (T - q) :=
    (commute_inv_of_eq_add_one hu hq).sub_right huq.units_inv_left
  calc
    iwahoriSignProj q u T * iwahoriSphericalProj u T
      = -(↑u⁻¹ * ((T - q) * ↑u⁻¹) * (T + 1)) := by
          simp only [iwahoriSphericalProj, iwahoriSignProj, neg_mul, mul_assoc]
    _ = -(↑u⁻¹ * ↑u⁻¹ * iwahoriQuad q T) := by rw [← huinv.eq]; simp only [iwahoriQuad, mul_assoc]
    _ = 0 := by rw [h, mul_zero, neg_zero]

/-- Idempotence $p_+(u, T)^2 = p_+(u, T)$ of the normalized spherical projector when $u = q + 1$,
$q T = T q$, and $H_q(T) = 0$. -/
theorem iwahoriSphericalProj_sq {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) (h : iwahoriQuad q T = 0) :
    iwahoriSphericalProj u T ^ 2 = iwahoriSphericalProj u T := by
  calc
    iwahoriSphericalProj u T ^ 2
      = iwahoriSphericalProj u T * (iwahoriSphericalProj u T + iwahoriSignProj q u T) -
          iwahoriSphericalProj u T * iwahoriSignProj q u T := by
            rw [sq, mul_add, add_sub_cancel_right]
    _ = iwahoriSphericalProj u T := by
          rw [iwahoriSphericalProj_add_iwahoriSignProj hu T,
            iwahoriSphericalProj_mul_iwahoriSignProj hu hq h, mul_one, sub_zero]

/-- Idempotence $p_-(q, u, T)^2 = p_-(q, u, T)$ of the normalized sign projector when $u = q + 1$,
$q T = T q$, and $H_q(T) = 0$. -/
theorem iwahoriSignProj_sq {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) (h : iwahoriQuad q T = 0) :
    iwahoriSignProj q u T ^ 2 = iwahoriSignProj q u T := by
  calc
    iwahoriSignProj q u T ^ 2
      = iwahoriSignProj q u T * (iwahoriSphericalProj u T + iwahoriSignProj q u T) -
          iwahoriSignProj q u T * iwahoriSphericalProj u T := by
            rw [sq, mul_add, add_sub_cancel_left]
    _ = iwahoriSignProj q u T := by
          rw [iwahoriSphericalProj_add_iwahoriSignProj hu T,
            iwahoriSignProj_mul_iwahoriSphericalProj hu hq h, mul_one, sub_zero]

/-- Spherical eigen-projector relation $T\,p_+(u, T) = q\,p_+(u, T)$ when $u = q + 1$,
$q T = T q$, and $H_q(T) = 0$. -/
theorem mul_iwahoriSphericalProj {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) (h : iwahoriQuad q T = 0) :
    T * iwahoriSphericalProj u T = q * iwahoriSphericalProj u T := by
  have huinvT : Commute (↑u⁻¹ : R) T := commute_inv_of_eq_add_one hu hq
  have huinvq : Commute (↑u⁻¹ : R) q := by
    have huq : Commute (u : R) q := by
      rw [hu]; exact (Commute.refl q).add_left (Commute.one_left q)
    exact huq.units_inv_left
  have hTT : T * (T + 1) = iwahoriQuad q T + q * (T + 1) := by
    simp only [iwahoriQuad, sub_mul, mul_add, mul_one]; abel
  calc
    T * iwahoriSphericalProj u T
      = ↑u⁻¹ * (T * (T + 1)) := by rw [iwahoriSphericalProj, ← mul_assoc, ← huinvT.eq, mul_assoc]
    _ = ↑u⁻¹ * (q * (T + 1)) := by rw [hTT, h, zero_add]
    _ = q * iwahoriSphericalProj u T := by
          rw [iwahoriSphericalProj, ← mul_assoc, huinvq.eq, mul_assoc]

/-- Sign eigen-projector relation $T\,p_-(q, u, T) = -p_-(q, u, T)$ when $u = q + 1$,
$q T = T q$, and $H_q(T) = 0$. -/
theorem mul_iwahoriSignProj {q T : R} {u : Rˣ}
    (hu : (u : R) = q + 1) (hq : Commute q T) (h : iwahoriQuad q T = 0) :
    T * iwahoriSignProj q u T = -iwahoriSignProj q u T := by
  have huinvT : Commute (↑u⁻¹ : R) T := commute_inv_of_eq_add_one hu hq
  have hTT : T * (T - q) = (T + 1) * (T - q) - (T - q) := by
    simp only [add_mul, one_mul, add_sub_cancel_right]
  calc
    T * iwahoriSignProj q u T
      = -(↑u⁻¹ * (T * (T - q))) := by
          rw [iwahoriSignProj, neg_mul, mul_neg, ← mul_assoc, ← huinvT.eq, mul_assoc]
    _ = -(↑u⁻¹ * (-(T - q))) := by rw [hTT, add_one_mul_sub_eq_iwahoriQuad hq, h, zero_sub]
    _ = -iwahoriSignProj q u T := by rw [iwahoriSignProj, mul_neg, neg_mul, neg_neg]

end IwahoriHecke

/-! ### 2. Complete Homogeneous Satake Polynomials and Local Inverse Euler Factors -/

section SatakeSemiring

variable {R : Type*} [Semiring R]

/-- For a semiring $R$, Satake parameters $\alpha, \beta \in R$, and degree $m \in \mathbb{N}$,
the $m$-th complete homogeneous Satake polynomial is
$h_m(\alpha, \beta) := \sum_{j=0}^m \alpha^j \beta^{m - j} \in R$. -/
def completeSatakePoly (m : ℕ) (α β : R) : R :=
  ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)

/-- Unfolding formula for `AutomorphicForm.completeSatakePoly`. -/
lemma completeSatakePoly_def (m : ℕ) (α β : R) :
    completeSatakePoly m α β = ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := rfl

/-- At degree $m = 0$, $h_0(\alpha, \beta) = 1$. -/
@[simp, grind =]
theorem completeSatakePoly_zero (α β : R) : completeSatakePoly 0 α β = 1 := by
  simp [completeSatakePoly]

/-- At degree $m = 1$, $h_1(\alpha, \beta) = \alpha + \beta$. -/
@[simp, grind =]
theorem completeSatakePoly_one (α β : R) : completeSatakePoly 1 α β = α + β := by
  simp only [completeSatakePoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, one_mul, tsub_self, pow_one, mul_one]
  exact add_comm β α

/-- Diagonal evaluation $h_m(\alpha, \alpha) = (m + 1)\alpha^m$ over any semiring $R$. -/
theorem completeSatakePoly_self (m : ℕ) (α : R) :
    completeSatakePoly m α α = (m + 1 : R) * α ^ m := by
  simpa [completeSatakePoly] using geom_sum₂_self α (m + 1)

/-- For a semiring $R$ and a unit $\alpha \in R^\times$, the unramified $\mathrm{GL}_2$ Satake
trace is $t(\alpha) := \alpha + \alpha^{-1} \in R$. -/
def satakeTrace (α : Rˣ) : R := (α : R) + ((α⁻¹ : Rˣ) : R)

/-- Unfolding formula for `AutomorphicForm.satakeTrace`. -/
lemma satakeTrace_def (α : Rˣ) : satakeTrace α = (α : R) + ((α⁻¹ : Rˣ) : R) := rfl

/-- At $\alpha = 1$, the Satake trace evaluates to $2$. -/
@[simp, grind =]
lemma satakeTrace_one : satakeTrace (1 : Rˣ) = 2 := by
  rw [satakeTrace_def, inv_one, Units.val_one, one_add_one_eq_two]

/-- Weyl inversion invariance $t(\alpha^{-1}) = t(\alpha)$ over any semiring $R$. -/
@[simp, grind =]
theorem satakeTrace_inv (α : Rˣ) : satakeTrace α⁻¹ = satakeTrace α := by
  rw [satakeTrace_def, satakeTrace_def, inv_inv, add_comm]

/-- The Satake trace $t(\alpha)$ coincides with $h_1(\alpha, \alpha^{-1})$. -/
theorem satakeTrace_eq_completeSatakePoly_one (α : Rˣ) :
    satakeTrace α = completeSatakePoly 1 (α : R) ((α⁻¹ : Rˣ) : R) :=
  (completeSatakePoly_one (α : R) ((α⁻¹ : Rˣ) : R)).symm

end SatakeSemiring

section SatakeCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Weyl symmetry $h_m(\alpha, \beta) = h_m(\beta, \alpha)$ over any commutative semiring $R$. -/
theorem completeSatakePoly_comm (m : ℕ) (α β : R) :
    completeSatakePoly m α β = completeSatakePoly m β α := by
  simpa [completeSatakePoly] using geom_sum₂_comm α β (m + 1)

/-- First-order right recurrence $h_{m+1}(\alpha, \beta) = \beta\,h_m(\alpha, \beta) +
\alpha^{m+1}$ over a commutative semiring $R$. -/
theorem completeSatakePoly_succ_right (m : ℕ) (α β : R) :
    completeSatakePoly (m + 1) α β = β * completeSatakePoly m α β + α ^ (m + 1) := by
  simp only [completeSatakePoly]
  rw [Finset.sum_range_succ, tsub_self, pow_zero, mul_one, Finset.mul_sum]
  refine congrArg (· + α ^ (m + 1)) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ']; ring

/-- First-order left recurrence $h_{m+1}(\alpha, \beta) = \alpha\,h_m(\alpha, \beta) +
\beta^{m+1}$ over a commutative semiring $R$. -/
theorem completeSatakePoly_succ_left (m : ℕ) (α β : R) :
    completeSatakePoly (m + 1) α β = α * completeSatakePoly m α β + β ^ (m + 1) := by
  rw [completeSatakePoly_comm (m + 1) α β, completeSatakePoly_succ_right m β α,
    completeSatakePoly_comm m β α]

/-- Degree-$2$ expansion $h_2(\alpha, \beta) = \alpha^2 + \alpha\beta + \beta^2$. -/
theorem completeSatakePoly_two (α β : R) :
    completeSatakePoly 2 α β = α ^ 2 + α * β + β ^ 2 := by
  rw [completeSatakePoly_succ_left 1 α β, completeSatakePoly_one]; ring

/-- Degree-$m$ homogeneity $h_m(c\alpha, c\beta) = c^m h_m(\alpha, \beta)$. -/
theorem completeSatakePoly_mul_scale (m : ℕ) (c α β : R) :
    completeSatakePoly m (c * α) (c * β) = c ^ m * completeSatakePoly m α β := by
  induction m with
  | zero => simp
  | succ m ih => rw [completeSatakePoly_succ_left, completeSatakePoly_succ_left, ih, mul_pow]; ring

end SatakeCommSemiring

section ZetaFactorRing

variable {R : Type*} [Ring R]

/-- The degree-$1$ Riemann zeta unramified inverse Euler factor $L_\zeta^{-1}(X) := 1 - X \in R$. -/
def invZetaFactor (X : R) : R := 1 - X

/-- Unfolding formula for `AutomorphicForm.invZetaFactor`. -/
lemma invZetaFactor_def (X : R) : invZetaFactor X = 1 - X := rfl

/-- Evaluation of the zeta inverse Euler factor at $X = 0$: $L_\zeta^{-1}(0) = 1$. -/
@[simp, grind =]
lemma invZetaFactor_zero : invZetaFactor (0 : R) = 1 := by simp [invZetaFactor]

/-- Evaluation of the zeta inverse Euler factor at $X = 1$: $L_\zeta^{-1}(1) = 0$. -/
@[simp, grind =]
lemma invZetaFactor_one : invZetaFactor (1 : R) = 0 := by simp [invZetaFactor]

end ZetaFactorRing

section SatakeEulerCommRing

variable {R : Type*} [CommRing R]

/-- Difference identity $(\alpha - \beta)\,h_m(\alpha, \beta) = \alpha^{m+1} - \beta^{m+1}$ over
any commutative ring $R$. -/
theorem sub_mul_completeSatakePoly (m : ℕ) (α β : R) :
    (α - β) * completeSatakePoly m α β = α ^ (m + 1) - β ^ (m + 1) := by
  simpa [completeSatakePoly] using (Commute.all α β).mul_geom_sum₂ (m + 1)

/-- Two-step Hecke recurrence
$h_{m+2}(\alpha, \beta) = (\alpha + \beta)h_{m+1}(\alpha, \beta) - \alpha\beta h_m(\alpha, \beta)$
over any commutative ring $R$. -/
theorem completeSatakePoly_add_two (m : ℕ) (α β : R) :
    completeSatakePoly (m + 2) α β =
      (α + β) * completeSatakePoly (m + 1) α β - α * β * completeSatakePoly m α β := by
  linear_combination completeSatakePoly_succ_left (m + 1) α β -
    β * completeSatakePoly_succ_left m α β

/-- Truncated bivariate generating series multiplied by $(1 - \alpha X)(1 - \beta X)$. -/
theorem mul_sum_completeSatakePoly (M : ℕ) (α β X : R) :
    (1 - α * X) * (1 - β * X) *
        (∑ m ∈ Finset.range (M + 1), completeSatakePoly m α β * X ^ m) =
      1 - completeSatakePoly (M + 1) α β * X ^ (M + 1) +
        α * β * completeSatakePoly M α β * X ^ (M + 2) := by
  induction M with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, completeSatakePoly_zero, pow_zero,
      mul_one, zero_add, completeSatakePoly_one, pow_one]; ring
  | succ M ih =>
    have hM : M + 1 + 1 = M + 2 := rfl
    rw [Finset.sum_range_succ, mul_add, ih, hM, completeSatakePoly_add_two M α β]; ring

/-- The degree-$2$ unramified $\mathrm{GL}_2$ inverse Euler factor
$L_{\mathrm{GL}_2}^{-1}(\alpha, X) := (1 - \alpha X)(1 - \alpha^{-1} X) \in R$ for
$\alpha \in R^\times$ and $X \in R$. -/
def invGL2Factor (α : Rˣ) (X : R) : R :=
  (1 - (α : R) * X) * (1 - ((α⁻¹ : Rˣ) : R) * X)

/-- Unfolding formula for `AutomorphicForm.invGL2Factor`. -/
lemma invGL2Factor_def (α : Rˣ) (X : R) :
    invGL2Factor α X = (1 - (α : R) * X) * (1 - ((α⁻¹ : Rˣ) : R) * X) := rfl

/-- Evaluation of the $\mathrm{GL}_2$ inverse Euler factor at $X = 0$. -/
@[simp, grind =]
lemma invGL2Factor_zero (α : Rˣ) : invGL2Factor α 0 = 1 := by simp [invGL2Factor]

/-- Weyl inversion invariance $L_{\mathrm{GL}_2}^{-1}(\alpha^{-1}, X) =
L_{\mathrm{GL}_2}^{-1}(\alpha, X)$. -/
@[simp, grind =]
theorem invGL2Factor_inv (α : Rˣ) (X : R) : invGL2Factor α⁻¹ X = invGL2Factor α X := by
  simp only [invGL2Factor, inv_inv, mul_comm]

/-- At $\alpha = 1$, $L_{\mathrm{GL}_2}^{-1}(1, X) = L_\zeta^{-1}(X)^2$. -/
theorem invGL2Factor_one_left (X : R) : invGL2Factor (1 : Rˣ) X = invZetaFactor X ^ 2 := by
  simp [invGL2Factor, invZetaFactor, sq]

/-- Polynomial Satake-trace expansion $L_{\mathrm{GL}_2}^{-1}(\alpha, X) = 1 - t(\alpha) X + X^2$.
-/
theorem invGL2Factor_eq_one_sub_satakeTrace_mul_add_sq (α : Rˣ) (X : R) :
    invGL2Factor α X = 1 - satakeTrace α * X + X ^ 2 := by
  have hmul : (α : R) * ((α⁻¹ : Rˣ) : R) = 1 := Units.mul_inv α
  simp only [invGL2Factor, satakeTrace]; linear_combination X ^ 2 * hmul

/-- Truncated geometric Satake series identity:
$L_{\mathrm{GL}_2}^{-1}(\alpha, X) \sum_{m=0}^M h_m(\alpha, \alpha^{-1}) X^m =
1 - h_{M+1}(\alpha, \alpha^{-1}) X^{M+1} + h_M(\alpha, \alpha^{-1}) X^{M+2}$. -/
theorem invGL2Factor_mul_sum_completeSatakePoly (M : ℕ) (α : Rˣ) (X : R) :
    invGL2Factor α X *
        (∑ m ∈ Finset.range (M + 1),
          completeSatakePoly m (α : R) ((α⁻¹ : Rˣ) : R) * X ^ m) =
      1 - completeSatakePoly (M + 1) (α : R) ((α⁻¹ : Rˣ) : R) * X ^ (M + 1) +
        completeSatakePoly M (α : R) ((α⁻¹ : Rˣ) : R) * X ^ (M + 2) := by
  simpa [invGL2Factor] using mul_sum_completeSatakePoly M (α : R) ((α⁻¹ : Rˣ) : R) X

/-- The character-twisted unramified $\mathrm{GL}_2$ inverse Euler factor
$L_{\mathrm{GL}_2, \chi}^{-1}(\alpha, X) := (1 - \chi\alpha X)(1 - \chi\alpha^{-1} X) \in R$. -/
def invGL2TwistFactor (α : Rˣ) (χ X : R) : R :=
  (1 - χ * (α : R) * X) * (1 - χ * ((α⁻¹ : Rˣ) : R) * X)

/-- Unfolding formula for `AutomorphicForm.invGL2TwistFactor`. -/
lemma invGL2TwistFactor_def (α : Rˣ) (χ X : R) :
    invGL2TwistFactor α χ X = (1 - χ * (α : R) * X) * (1 - χ * ((α⁻¹ : Rˣ) : R) * X) := rfl

/-- Rescaling identity $L_{\mathrm{GL}_2, \chi}^{-1}(\alpha, X) =
L_{\mathrm{GL}_2}^{-1}(\alpha, \chi X)$. -/
theorem invGL2TwistFactor_eq_invGL2Factor (α : Rˣ) (χ X : R) :
    invGL2TwistFactor α χ X = invGL2Factor α (χ * X) := by
  simp only [invGL2TwistFactor, invGL2Factor]; ring

/-- Evaluation of the twisted $\mathrm{GL}_2$ inverse Euler factor at $X = 0$. -/
@[simp, grind =]
lemma invGL2TwistFactor_zero_right (α : Rˣ) (χ : R) : invGL2TwistFactor α χ 0 = 1 := by
  rw [invGL2TwistFactor_eq_invGL2Factor, mul_zero, invGL2Factor_zero]

/-- Evaluation of the twisted $\mathrm{GL}_2$ inverse Euler factor at $\chi = 0$. -/
@[simp, grind =]
lemma invGL2TwistFactor_zero_mid (α : Rˣ) (X : R) : invGL2TwistFactor α 0 X = 1 := by
  rw [invGL2TwistFactor_eq_invGL2Factor, zero_mul, invGL2Factor_zero]

/-- Evaluation of the twisted $\mathrm{GL}_2$ inverse Euler factor at $\chi = 1$. -/
@[simp, grind =]
lemma invGL2TwistFactor_one_mid (α : Rˣ) (X : R) :
    invGL2TwistFactor α 1 X = invGL2Factor α X := by rw [invGL2TwistFactor_eq_invGL2Factor, one_mul]

/-- Weyl inversion invariance $L_{\mathrm{GL}_2, \chi}^{-1}(\alpha^{-1}, X) =
L_{\mathrm{GL}_2, \chi}^{-1}(\alpha, X)$. -/
@[simp, grind =]
theorem invGL2TwistFactor_inv (α : Rˣ) (χ X : R) :
    invGL2TwistFactor α⁻¹ χ X = invGL2TwistFactor α χ X := by
  rw [invGL2TwistFactor_eq_invGL2Factor, invGL2TwistFactor_eq_invGL2Factor, invGL2Factor_inv]

/-- Quadratic base-change factorization ($\chi = -1$):
$L_{\mathrm{GL}_2}^{-1}(\alpha, X)\,L_{\mathrm{GL}_2, -1}^{-1}(\alpha, X) =
L_{\mathrm{GL}_2}^{-1}(\alpha^2, X^2)$. -/
theorem invGL2Factor_mul_invGL2TwistFactor_neg_one (α : Rˣ) (X : R) :
    invGL2Factor α X * invGL2TwistFactor α (-1) X = invGL2Factor (α ^ 2) (X ^ 2) := by
  simp only [invGL2Factor, invGL2TwistFactor, ← inv_pow, Units.val_pow_eq_pow_val]; ring

/-- The degree-$3$ adjoint symmetric-square inverse Euler factor
$L_{\mathrm{Sym}^2}^{-1}(\alpha, X) := (1 - \alpha^2 X)(1 - X)(1 - \alpha^{-2} X) \in R$. -/
def invSym2Factor (α : Rˣ) (X : R) : R :=
  (1 - ((α ^ 2 : Rˣ) : R) * X) * (1 - X) * (1 - ((α⁻¹ ^ 2 : Rˣ) : R) * X)

/-- Unfolding formula for `AutomorphicForm.invSym2Factor`. -/
lemma invSym2Factor_def (α : Rˣ) (X : R) :
    invSym2Factor α X =
      (1 - ((α ^ 2 : Rˣ) : R) * X) * (1 - X) * (1 - ((α⁻¹ ^ 2 : Rˣ) : R) * X) := rfl

/-- Evaluation of the $\mathrm{Sym}^2$ inverse Euler factor at $X = 0$. -/
@[simp, grind =]
lemma invSym2Factor_zero (α : Rˣ) : invSym2Factor α 0 = 1 := by simp [invSym2Factor]

/-- Symmetric-square factorization:
$L_{\mathrm{Sym}^2}^{-1}(\alpha, X) = L_\zeta^{-1}(X)\,L_{\mathrm{GL}_2}^{-1}(\alpha^2, X)$. -/
theorem invSym2Factor_eq_invZetaFactor_mul_invGL2Factor_sq (α : Rˣ) (X : R) :
    invSym2Factor α X = invZetaFactor X * invGL2Factor (α ^ 2) X := by
  simp only [invSym2Factor, invZetaFactor, invGL2Factor, inv_pow]; ring

/-- Weyl inversion invariance $L_{\mathrm{Sym}^2}^{-1}(\alpha^{-1}, X) =
L_{\mathrm{Sym}^2}^{-1}(\alpha, X)$. -/
@[simp, grind =]
theorem invSym2Factor_inv (α : Rˣ) (X : R) : invSym2Factor α⁻¹ X = invSym2Factor α X := by
  rw [invSym2Factor_eq_invZetaFactor_mul_invGL2Factor_sq,
    invSym2Factor_eq_invZetaFactor_mul_invGL2Factor_sq, inv_pow, invGL2Factor_inv]

/-- The degree-$4$ symmetric-cube inverse Euler factor
$L_{\mathrm{Sym}^3}^{-1}(\alpha, X) :=
(1 - \alpha^3 X)(1 - \alpha X)(1 - \alpha^{-1} X)(1 - \alpha^{-3} X) \in R$. -/
def invSym3Factor (α : Rˣ) (X : R) : R :=
  (1 - ((α ^ 3 : Rˣ) : R) * X) * (1 - (α : R) * X) *
    (1 - ((α⁻¹ : Rˣ) : R) * X) * (1 - ((α⁻¹ ^ 3 : Rˣ) : R) * X)

/-- Unfolding formula for `AutomorphicForm.invSym3Factor`. -/
lemma invSym3Factor_def (α : Rˣ) (X : R) :
    invSym3Factor α X =
      (1 - ((α ^ 3 : Rˣ) : R) * X) * (1 - (α : R) * X) *
        (1 - ((α⁻¹ : Rˣ) : R) * X) * (1 - ((α⁻¹ ^ 3 : Rˣ) : R) * X) := rfl

/-- Evaluation of the $\mathrm{Sym}^3$ inverse Euler factor at $X = 0$. -/
@[simp, grind =]
lemma invSym3Factor_zero (α : Rˣ) : invSym3Factor α 0 = 1 := by simp [invSym3Factor]

/-- Symmetric-cube factorization:
$L_{\mathrm{Sym}^3}^{-1}(\alpha, X) =
L_{\mathrm{GL}_2}^{-1}(\alpha, X)\,L_{\mathrm{GL}_2}^{-1}(\alpha^3, X)$. -/
theorem invSym3Factor_eq_invGL2Factor_mul_invGL2Factor_cube (α : Rˣ) (X : R) :
    invSym3Factor α X = invGL2Factor α X * invGL2Factor (α ^ 3) X := by
  simp only [invSym3Factor, invGL2Factor, inv_pow]; ring

/-- Weyl inversion invariance $L_{\mathrm{Sym}^3}^{-1}(\alpha^{-1}, X) =
L_{\mathrm{Sym}^3}^{-1}(\alpha, X)$. -/
@[simp, grind =]
theorem invSym3Factor_inv (α : Rˣ) (X : R) : invSym3Factor α⁻¹ X = invSym3Factor α X := by
  rw [invSym3Factor_eq_invGL2Factor_mul_invGL2Factor_cube,
    invSym3Factor_eq_invGL2Factor_mul_invGL2Factor_cube, inv_pow, invGL2Factor_inv,
    invGL2Factor_inv]

/-- The degree-$4$ $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin–Selberg inverse Euler factor
$L_{\mathrm{RS}}^{-1}(\alpha, \beta, X) :=
(1 - \alpha\beta X)(1 - \alpha\beta^{-1} X)(1 - \alpha^{-1}\beta X)(1 - \alpha^{-1}\beta^{-1} X)$.
-/
def invRankinSelbergFactor (α β : Rˣ) (X : R) : R :=
  (1 - (α : R) * (β : R) * X) * (1 - (α : R) * ((β⁻¹ : Rˣ) : R) * X) *
    (1 - ((α⁻¹ : Rˣ) : R) * (β : R) * X) * (1 - ((α⁻¹ : Rˣ) : R) * ((β⁻¹ : Rˣ) : R) * X)

/-- Unfolding formula for `AutomorphicForm.invRankinSelbergFactor`. -/
lemma invRankinSelbergFactor_def (α β : Rˣ) (X : R) :
    invRankinSelbergFactor α β X =
      (1 - (α : R) * (β : R) * X) * (1 - (α : R) * ((β⁻¹ : Rˣ) : R) * X) *
        (1 - ((α⁻¹ : Rˣ) : R) * (β : R) * X) *
        (1 - ((α⁻¹ : Rˣ) : R) * ((β⁻¹ : Rˣ) : R) * X) := rfl

/-- Evaluation of the Rankin–Selberg inverse Euler factor at $X = 0$. -/
@[simp, grind =]
lemma invRankinSelbergFactor_zero (α β : Rˣ) : invRankinSelbergFactor α β 0 = 1 := by
  simp [invRankinSelbergFactor]

/-- Product decomposition $L_{\mathrm{RS}}^{-1}(\alpha, \beta, X) =
L_{\mathrm{GL}_2}^{-1}(\alpha\beta, X)\,L_{\mathrm{GL}_2}^{-1}(\alpha\beta^{-1}, X)$. -/
theorem invRankinSelbergFactor_eq_mul_invGL2Factor (α β : Rˣ) (X : R) :
    invRankinSelbergFactor α β X = invGL2Factor (α * β) X * invGL2Factor (α * β⁻¹) X := by
  simp only [invRankinSelbergFactor, invGL2Factor, mul_inv, inv_inv, Units.val_mul]; ring

/-- Symmetry $L_{\mathrm{RS}}^{-1}(\alpha, \beta, X) = L_{\mathrm{RS}}^{-1}(\beta, \alpha, X)$. -/
theorem invRankinSelbergFactor_comm (α β : Rˣ) (X : R) :
    invRankinSelbergFactor α β X = invRankinSelbergFactor β α X := by
  simp only [invRankinSelbergFactor]; ring

/-- Left Weyl inversion invariance $L_{\mathrm{RS}}^{-1}(\alpha^{-1}, \beta, X) =
L_{\mathrm{RS}}^{-1}(\alpha, \beta, X)$. -/
@[simp, grind =]
theorem invRankinSelbergFactor_inv_left (α β : Rˣ) (X : R) :
    invRankinSelbergFactor α⁻¹ β X = invRankinSelbergFactor α β X := by
  simp only [invRankinSelbergFactor, inv_inv]; ring

/-- Right Weyl inversion invariance $L_{\mathrm{RS}}^{-1}(\alpha, \beta^{-1}, X) =
L_{\mathrm{RS}}^{-1}(\alpha, \beta, X)$. -/
@[simp, grind =]
theorem invRankinSelbergFactor_inv_right (α β : Rˣ) (X : R) :
    invRankinSelbergFactor α β⁻¹ X = invRankinSelbergFactor α β X := by
  rw [invRankinSelbergFactor_comm, invRankinSelbergFactor_inv_left, invRankinSelbergFactor_comm]

/-- Clebsch–Gordan Rankin–Selberg self-convolution factorization:
$L_{\mathrm{RS}}^{-1}(\alpha, \alpha, X) = L_\zeta^{-1}(X)\,L_{\mathrm{Sym}^2}^{-1}(\alpha, X)$. -/
theorem invRankinSelbergFactor_self_eq_invZetaFactor_mul_invSym2Factor (α : Rˣ) (X : R) :
    invRankinSelbergFactor α α X = invZetaFactor X * invSym2Factor α X := by
  rw [invRankinSelbergFactor_eq_mul_invGL2Factor, mul_inv_cancel, ← sq,
    invGL2Factor_one_left, invSym2Factor_eq_invZetaFactor_mul_invGL2Factor_sq, sq]; ring

/-- The degree-$m$ unramified $\mathrm{GL}_m$ inverse Euler factor
$L_{\mathrm{GL}_m}^{-1}(\underline{\alpha}, X) := \prod_{i=0}^{m-1} (1 - \alpha_i X) \in R$ for an
$m$-tuple $\underline{\alpha} : \mathrm{Fin}\,m \to R$ and $X \in R$. -/
def invGLnFactor {m : ℕ} (α : Fin m → R) (X : R) : R := ∏ i : Fin m, (1 - α i * X)

/-- Unfolding formula for `AutomorphicForm.invGLnFactor`. -/
lemma invGLnFactor_def {m : ℕ} (α : Fin m → R) (X : R) :
    invGLnFactor α X = ∏ i : Fin m, (1 - α i * X) := rfl

/-- Evaluation of the $\mathrm{GL}_m$ inverse Euler factor at $X = 0$. -/
@[simp, grind =]
lemma invGLnFactor_zero {m : ℕ} (α : Fin m → R) : invGLnFactor α 0 = 1 := by simp [invGLnFactor]

/-- Evaluation of the $\mathrm{GL}_0$ inverse Euler factor: empty product equals $1$. -/
@[simp, grind =]
lemma invGLnFactor_fin_zero (α : Fin 0 → R) (X : R) : invGLnFactor α X = 1 := by simp [invGLnFactor]

/-- Evaluation of the $\mathrm{GL}_1$ inverse Euler factor on a singleton tuple. -/
@[simp, grind =]
theorem invGLnFactor_fin_one (α₀ X : R) : invGLnFactor ![α₀] X = 1 - α₀ * X := by
  simp [invGLnFactor]

/-- Evaluation of the $\mathrm{GL}_2$ inverse Euler factor on a pair tuple. -/
@[simp, grind =]
theorem invGLnFactor_fin_two (α₀ α₁ X : R) :
    invGLnFactor ![α₀, α₁] X = (1 - α₀ * X) * (1 - α₁ * X) := by
  simp [invGLnFactor, Fin.prod_univ_two]

/-- For $m = 1$ and $\alpha_0 = 1$, `AutomorphicForm.invGLnFactor` recovers
`AutomorphicForm.invZetaFactor`. -/
theorem invGLnFactor_one_eq_invZetaFactor (X : R) : invGLnFactor ![1] X = invZetaFactor X := by
  simp [invZetaFactor]

/-- For $m = 2$ and unit Satake pair $(\alpha, \alpha^{-1})$, `AutomorphicForm.invGLnFactor`
recovers `AutomorphicForm.invGL2Factor`. -/
theorem invGLnFactor_two_eq_invGL2Factor (α : Rˣ) (X : R) :
    invGLnFactor ![(α : R), ((α⁻¹ : Rˣ) : R)] X = invGL2Factor α X := by
  rw [invGLnFactor_fin_two, invGL2Factor_def]

end SatakeEulerCommRing

/-! ### 3. Petersson–Kuznetsov Spectral Traces and Kuznetsov–Zagier Reciprocity -/

section PeterssonKuznetsov

variable {R ι : Type*} [CommRing R]

/-- Satake–Chebyshev specialization: for $\alpha, \beta \in R$ satisfying $\alpha \beta = 1$ and
every $m \in \mathbb{N}$, $h_m(\alpha, \beta) = S_m(\alpha + \beta)$, where $S_m$ is Mathlib's
$m$-th Chebyshev polynomial of the second kind (`Polynomial.Chebyshev.S`). -/
theorem completeSatakePoly_eq_eval_chebyshev_S_of_mul_eq_one (m : ℕ) {α β : R} (h : α * β = 1) :
    completeSatakePoly m α β = (Polynomial.Chebyshev.S R m).eval (α + β) := by
  refine Nat.twoStepInduction (by simp) (by simp) (fun m ih0 ih1 ↦ ?_) m
  push_cast
  rw [completeSatakePoly_add_two, h, one_mul, Polynomial.Chebyshev.S_add_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih0, ih1]
  push_cast; rfl

/-- Trigonometric step identity $S_{m+1}(2\cos\theta) = \cos((m+1)\theta) +
(\cos\theta)\,S_m(2\cos\theta)$ for $\theta \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem chebyshev_S_add_one_two_mul_cos (θ : ℝ) (m : ℕ) :
    (Polynomial.Chebyshev.S ℝ (m + 1 : ℕ)).eval (2 * Real.cos θ) =
      Real.cos (((m : ℝ) + 1) * θ) +
        Real.cos θ * (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) := by
  refine Nat.rec (by simp; ring) (fun m ih ↦ ?_) m
  simp only [Nat.succ_eq_add_one]
  have h_sin := Polynomial.Chebyshev.S_two_mul_real_cos θ m
  rw [Int.cast_natCast] at h_sin
  have h_arg : (((m + 1 : ℕ) : ℝ) + 1) * θ = ((m : ℝ) + 1) * θ + θ := by push_cast; ring
  have h_cos : Real.cos ((((m + 1 : ℕ) : ℝ) + 1) * θ) =
      Real.cos (((m : ℝ) + 1) * θ) * Real.cos θ -
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin θ := by rw [h_arg, Real.cos_add]
  have hm2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
  have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
  have h_rec : (Polynomial.Chebyshev.S ℝ (m + 1 + 1 : ℕ)).eval (2 * Real.cos θ) =
      2 * Real.cos θ * (Polynomial.Chebyshev.S ℝ (m + 1 : ℕ)).eval (2 * Real.cos θ) -
        (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) := by
    rw [hm2, hm1, Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
  rw [h_rec, h_cos, ← h_sin]
  linear_combination (norm := ring_nf)
    Real.cos θ * ih + (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) * Real.cos_sq_add_sin_sq θ

/-- Archimedean Ramanujan–Petersson Chebyshev bound: for every $\theta \in \mathbb{R}$ and
$m \in \mathbb{N}$, $|S_m(2\cos\theta)| \le m + 1$. -/
theorem abs_eval_chebyshev_S_two_mul_cos_le (θ : ℝ) (m : ℕ) :
    |(Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ)| ≤ m + 1 := by
  refine Nat.rec (by simp) (fun m ih ↦ ?_) m
  simp only [Nat.succ_eq_add_one]
  rw [chebyshev_S_add_one_two_mul_cos]
  have h_tri := abs_add_le (Real.cos (((m : ℝ) + 1) * θ))
    (Real.cos θ * (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ))
  have h_mul : |Real.cos θ * (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ)| ≤ m + 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one θ) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  push_cast; linarith [Real.abs_cos_le_one (((m : ℝ) + 1) * θ)]

/-- The $m$-th Petersson–Kuznetsov Chebyshev spectral trace
$\mathrm{Tr}_{\mathrm{PK}}(F, w, \lambda, m) := \sum_{f \in F} w(f)\,S_m(\lambda(f)) \in R$
of a finite eigenform family $F$ with harmonic weights $w : \iota \to R$ and normalized Hecke
eigenvalues $\lambda : \iota \to R$. -/
noncomputable def peterssonChebyshevTrace (F : Finset ι) (w eig : ι → R) (m : ℕ) : R :=
  ∑ f ∈ F, w f * (Polynomial.Chebyshev.S R m).eval (eig f)

/-- Unfolding formula for `AutomorphicForm.peterssonChebyshevTrace`. -/
lemma peterssonChebyshevTrace_def (F : Finset ι) (w eig : ι → R) (m : ℕ) :
    peterssonChebyshevTrace F w eig m =
      ∑ f ∈ F, w f * (Polynomial.Chebyshev.S R m).eval (eig f) := rfl

/-- The Petersson–Kuznetsov Chebyshev trace over the empty family vanishes. -/
@[simp, grind =]
theorem peterssonChebyshevTrace_empty (w eig : ι → R) (m : ℕ) :
    peterssonChebyshevTrace ∅ w eig m = 0 := by simp [peterssonChebyshevTrace]

/-- The Petersson–Kuznetsov Chebyshev trace over a singleton family $\{f\}$. -/
@[simp, grind =]
theorem peterssonChebyshevTrace_singleton (f : ι) (w eig : ι → R) (m : ℕ) :
    peterssonChebyshevTrace {f} w eig m = w f * (Polynomial.Chebyshev.S R m).eval (eig f) := by
  simp [peterssonChebyshevTrace]

/-- The Petersson–Kuznetsov Chebyshev trace vanishes for the zero weight function. -/
@[simp, grind =]
theorem peterssonChebyshevTrace_zero_left (F : Finset ι) (eig : ι → R) (m : ℕ) :
    peterssonChebyshevTrace F (0 : ι → R) eig m = 0 := by simp [peterssonChebyshevTrace]

/-- At degree $m = 0$, the Petersson–Kuznetsov Chebyshev trace is the total weight $\sum_{f \in F}
w(f)$. -/
@[simp, grind =]
theorem peterssonChebyshevTrace_zero (F : Finset ι) (w eig : ι → R) :
    peterssonChebyshevTrace F w eig 0 = ∑ f ∈ F, w f := by simp [peterssonChebyshevTrace]

/-- At degree $m = 1$, the Petersson–Kuznetsov Chebyshev trace is $\sum_{f \in F} w(f)\lambda(f)$.
-/
@[simp, grind =]
theorem peterssonChebyshevTrace_one (F : Finset ι) (w eig : ι → R) :
    peterssonChebyshevTrace F w eig 1 = ∑ f ∈ F, w f * eig f := by simp [peterssonChebyshevTrace]

/-- Additivity of `AutomorphicForm.peterssonChebyshevTrace` in the weight function $w$. -/
theorem peterssonChebyshevTrace_add_left (F : Finset ι) (w₁ w₂ eig : ι → R) (m : ℕ) :
    peterssonChebyshevTrace F (w₁ + w₂) eig m =
      peterssonChebyshevTrace F w₁ eig m + peterssonChebyshevTrace F w₂ eig m := by
  simp only [peterssonChebyshevTrace, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Two-step Hecke recurrence for `AutomorphicForm.peterssonChebyshevTrace`. -/
theorem peterssonChebyshevTrace_add_two (F : Finset ι) (w eig : ι → R) (m : ℕ) :
    peterssonChebyshevTrace F w eig (m + 2) =
      (∑ f ∈ F, w f * eig f * (Polynomial.Chebyshev.S R (m + 1 : ℕ)).eval (eig f)) -
        peterssonChebyshevTrace F w eig m := by
  simp only [peterssonChebyshevTrace, Nat.cast_add, Nat.cast_ofNat, Polynomial.Chebyshev.S_add_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, mul_sub, Finset.sum_sub_distrib]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring)

/-- Archimedean Petersson–Kuznetsov trace bound: for nonnegative real weights $w(f) \ge 0$ on $F$
and tempered parameters $\theta : \iota \to \mathbb{R}$,
$|\mathrm{Tr}_{\mathrm{PK}}(F, w, 2\cos\theta, m)| \le (m + 1) \sum_{f \in F} w(f)$. -/
theorem abs_peterssonChebyshevTrace_two_mul_cos_le {F : Finset ι} {w θ : ι → ℝ}
    (hw : ∀ f ∈ F, 0 ≤ w f) (m : ℕ) :
    |peterssonChebyshevTrace F w (fun f ↦ 2 * Real.cos (θ f)) m| ≤
      ((m : ℝ) + 1) * ∑ f ∈ F, w f := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun f ↦ w f * ((m : ℝ) + 1)) fun f hf ↦ ?_).trans_eq ?_)
  · rw [abs_mul, abs_of_nonneg (hw f hf)]
    exact mul_le_mul_of_nonneg_left (abs_eval_chebyshev_S_two_mul_cos_le (θ f) m) (hw f hf)
  · rw [← Finset.sum_mul, mul_comm]

end PeterssonKuznetsov

section PeterssonKuznetsovBalance

variable {ι M : Type*}

/-- Predicate asserting Petersson–Kuznetsov spectral-geometric balance
$\sum_{f \in F} w(f) = \delta + \mathcal{K}$ in an additive commutative monoid $M$. -/
def SatisfiesPeterssonKuznetsovBalance [AddCommMonoid M] (F : Finset ι)
    (w : ι → M) (deltaTerm kloostermanSum : M) : Prop :=
  ∑ f ∈ F, w f = deltaTerm + kloostermanSum

/-- Unfolding characterization of `AutomorphicForm.SatisfiesPeterssonKuznetsovBalance`. -/
@[simp, grind =]
lemma satisfiesPeterssonKuznetsovBalance_iff [AddCommMonoid M] (F : Finset ι)
    (w : ι → M) (deltaTerm kloostermanSum : M) :
    SatisfiesPeterssonKuznetsovBalance F w deltaTerm kloostermanSum ↔
      ∑ f ∈ F, w f = deltaTerm + kloostermanSum := Iff.rfl

/-- Spectral positivity partial-sum bound under
`AutomorphicForm.SatisfiesPeterssonKuznetsovBalance`. -/
theorem SatisfiesPeterssonKuznetsovBalance.sum_subset_le [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] {F T : Finset ι} {w : ι → M}
    {deltaTerm kloostermanSum : M}
    (hbal : SatisfiesPeterssonKuznetsovBalance F w deltaTerm kloostermanSum)
    (hsub : T ⊆ F) (hw : ∀ f ∈ F, f ∉ T → 0 ≤ w f) :
    ∑ f ∈ T, w f ≤ deltaTerm + kloostermanSum :=
  hbal ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub hw

/-- Positive non-vacuity witness for `AutomorphicForm.SatisfiesPeterssonKuznetsovBalance` on
$\mathbb{Z}$. -/
theorem exists_satisfiesPeterssonKuznetsovBalance :
    ∃ w : ℤ → ℤ, SatisfiesPeterssonKuznetsovBalance ({0, 1} : Finset ℤ) w 1 2 :=
  ⟨fun n ↦ n + 1, by rw [satisfiesPeterssonKuznetsovBalance_iff]; decide⟩

/-- Negative non-tautology witness for `AutomorphicForm.SatisfiesPeterssonKuznetsovBalance` on
$\mathbb{Z}$. -/
theorem exists_not_satisfiesPeterssonKuznetsovBalance :
    ∃ w : ℤ → ℤ, ¬ SatisfiesPeterssonKuznetsovBalance ({0, 1} : Finset ℤ) w 1 2 :=
  ⟨fun _ ↦ 0, by rw [satisfiesPeterssonKuznetsovBalance_iff]; decide⟩

/-- Normalized Sato–Tate moment identity over a linearly ordered field $K$: if $F$ is nonempty,
$w(f) > 0$ for all $f \in F$, and
$\mathrm{Tr}_{\mathrm{PK}}(F, w, \lambda, m) = \delta_{m,0} \sum_{f \in F} w(f) + \mathcal{K}_m$,
then $\mathrm{Tr}_{\mathrm{PK}}(F, w, \lambda, m) / \sum_{f \in F} w(f) =
\delta_{m,0} + \mathcal{K}_m / \sum_{f \in F} w(f)$. -/
theorem satoTateMoment_eq_delta_add_div {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {F : Finset ι} (hF : F.Nonempty) {w : ι → K}
    (hw : ∀ f ∈ F, 0 < w f) (eig : ι → K) (kloosterman : K) (m : ℕ)
    (hbal : SatisfiesPeterssonKuznetsovBalance F
      (fun f ↦ w f * (Polynomial.Chebyshev.S K m).eval (eig f))
      (if m = 0 then ∑ f ∈ F, w f else 0) kloosterman) :
    peterssonChebyshevTrace F w eig m / ∑ f ∈ F, w f =
      (if m = 0 then 1 else 0) + kloosterman / ∑ f ∈ F, w f := by
  have hW : ∑ f ∈ F, w f ≠ 0 := (Finset.sum_pos hw hF).ne'
  have htr : peterssonChebyshevTrace F w eig m = _ := hbal
  rw [htr, add_div]; split_ifs <;> simp [hW]

end PeterssonKuznetsovBalance

section KuznetsovZagier

variable {R I_Kuz I_Zag : Type*}

/-- Discrete Kuznetsov–Zagier kernel transform $(\mathcal{T}_K w)(z) :=
\sum_{c \in S_{\mathrm{Kuz}}} K(z, c)\,w(c)$ over a semiring $R$. -/
def kuznetsovZagierTransform [Semiring R] (S_Kuz : Finset I_Kuz) (kernel : I_Zag → I_Kuz → R)
    (w : I_Kuz → R) (z : I_Zag) : R :=
  ∑ c ∈ S_Kuz, kernel z c * w c

/-- Unfolding formula for `AutomorphicForm.kuznetsovZagierTransform`. -/
lemma kuznetsovZagierTransform_def [Semiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) (w : I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierTransform S_Kuz kernel w z = ∑ c ∈ S_Kuz, kernel z c * w c := rfl

/-- The Kuznetsov–Zagier kernel transform over the empty support vanishes. -/
@[simp, grind =]
theorem kuznetsovZagierTransform_empty [Semiring R] (kernel : I_Zag → I_Kuz → R)
    (w : I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierTransform ∅ kernel w z = 0 := by simp [kuznetsovZagierTransform]

/-- Evaluation of the Kuznetsov–Zagier kernel transform on a singleton support $\{c\}$. -/
@[simp, grind =]
theorem kuznetsovZagierTransform_singleton [Semiring R] (c : I_Kuz)
    (kernel : I_Zag → I_Kuz → R) (w : I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierTransform {c} kernel w z = kernel z c * w c := by simp [kuznetsovZagierTransform]

/-- The Kuznetsov–Zagier kernel transform sends the zero weight function to $0$. -/
@[simp, grind =]
theorem kuznetsovZagierTransform_zero [Semiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierTransform S_Kuz kernel 0 z = 0 := by simp [kuznetsovZagierTransform]

/-- Additivity of `AutomorphicForm.kuznetsovZagierTransform` in the weight function $w$. -/
theorem kuznetsovZagierTransform_add [Semiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) (w₁ w₂ : I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierTransform S_Kuz kernel (w₁ + w₂) z =
      kuznetsovZagierTransform S_Kuz kernel w₁ z +
        kuznetsovZagierTransform S_Kuz kernel w₂ z := by
  simp only [kuznetsovZagierTransform, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `AutomorphicForm.kuznetsovZagierTransform` in the weight function $w$. -/
theorem kuznetsovZagierTransform_smul [CommSemiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) (r : R) (w : I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierTransform S_Kuz kernel (r • w) z =
      r * kuznetsovZagierTransform S_Kuz kernel w z := by
  simp only [kuznetsovZagierTransform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bundled $R$-linear map $(I_{\mathrm{Kuz}} \to R) \toₗ[R] (I_{\mathrm{Zag}} \to R)$ induced by
`AutomorphicForm.kuznetsovZagierTransform` over a commutative semiring $R$. -/
def kuznetsovZagierLinearMap [CommSemiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) : (I_Kuz → R) →ₗ[R] (I_Zag → R) where
  toFun w := kuznetsovZagierTransform S_Kuz kernel w
  map_add' w₁ w₂ := funext (kuznetsovZagierTransform_add S_Kuz kernel w₁ w₂)
  map_smul' r w := funext (kuznetsovZagierTransform_smul S_Kuz kernel r w)

/-- Unfolding formula for `AutomorphicForm.kuznetsovZagierLinearMap`. -/
lemma kuznetsovZagierLinearMap_def [CommSemiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) :
    kuznetsovZagierLinearMap S_Kuz kernel =
      ⟨⟨fun w ↦ kuznetsovZagierTransform S_Kuz kernel w,
        fun w₁ w₂ ↦ funext (kuznetsovZagierTransform_add S_Kuz kernel w₁ w₂)⟩,
        fun r w ↦ funext (kuznetsovZagierTransform_smul S_Kuz kernel r w)⟩ := rfl

/-- Pointwise evaluation of `AutomorphicForm.kuznetsovZagierLinearMap` recovers
`AutomorphicForm.kuznetsovZagierTransform`. -/
@[simp, grind =]
lemma kuznetsovZagierLinearMap_apply [CommSemiring R] (S_Kuz : Finset I_Kuz)
    (kernel : I_Zag → I_Kuz → R) (w : I_Kuz → R) (z : I_Zag) :
    kuznetsovZagierLinearMap S_Kuz kernel w z = kuznetsovZagierTransform S_Kuz kernel w z := rfl

/-- Kuznetsov–Zagier Fubini reciprocity:
$\sum_{z \in S_{\mathrm{Zag}}} O(z)(\mathcal{T}_K w)(z) =
\sum_{c \in S_{\mathrm{Kuz}}} w(c) \sum_{z \in S_{\mathrm{Zag}}} O(z)\,K(z, c)$. -/
theorem sum_mul_kuznetsovZagierTransform [CommSemiring R] (S_Zag : Finset I_Zag)
    (S_Kuz : Finset I_Kuz) (kernel : I_Zag → I_Kuz → R) (orbZag : I_Zag → R) (w : I_Kuz → R) :
    (∑ z ∈ S_Zag, orbZag z * kuznetsovZagierTransform S_Kuz kernel w z) =
      ∑ c ∈ S_Kuz, w c * ∑ z ∈ S_Zag, orbZag z * kernel z c := by
  simp only [kuznetsovZagierTransform, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end KuznetsovZagier

end AutomorphicForm
