module

public import Mathlib.Analysis.Quaternion

/-!
# Gordon–Motzkin Product Evaluation and Cauchy Root Bounds over Division Rings

For a univariate polynomial $p(X) = \sum_{k=0}^{n} a_k X^k \in R[X]$ over a possibly
noncommutative ring $R$, standard right evaluation `Polynomial.eval x p` maps $p$ to
$\sum_{k=0}^{n} a_k x^k$. Because $x$ need not commute with coefficients of a right factor,
`Polynomial.eval x` is not a ring homomorphism when $R$ is noncommutative. This module develops:

1. **Right linear division and Gordon–Motzkin product evaluation**:
   - Multiplicativity `(f * g).eval x = f.eval x * g.eval x` whenever all coefficients of $g$
     commute with $x$ (`PaperLib.Polynomial.eval_mul_of_commute_coeff`), together with right
     evaluation of $f \cdot (c - X)$ for commuting or central scalars
     (`PaperLib.Polynomial.eval_mul_C_sub_X`,
     `PaperLib.Polynomial.eval_mul_C_algebraMap_sub_X`).
   - Monic linear right division $p = q \cdot (X - C x) + C (p.\mathrm{eval}\ x)$ over any ring
     (`PaperLib.Polynomial.exists_eq_mul_X_sub_C_add_C_eval`), the right factor criterion
     `PaperLib.Polynomial.exists_eq_mul_X_sub_C_iff_isRoot`, and right-annihilation of products
     when $g(x) = 0$ (`PaperLib.Polynomial.eval_mul_of_eval_eq_zero`,
     `PaperLib.Polynomial.isRoot_mul_of_isRoot_right`).
   - Conjugation formula $(f \cdot C c).\mathrm{eval}\ x = f.\mathrm{eval}(c x c^{-1}) \cdot c$ for
     $c \neq 0$ over a division ring (`PaperLib.Polynomial.eval_mul_C_eq_eval_conj_mul`), the
     **Gordon–Motzkin product evaluation theorem**
     `PaperLib.Polynomial.eval_mul_of_eval_ne_zero`, the root criterion
     `PaperLib.Polynomial.isRoot_mul_iff_gordonMotzkin`, and an explicit quaternionic witness
     `PaperLib.Polynomial.exists_quat_isRoot_left_not_isRoot_mul` showing that a root of $f$ need
     not be a root of $f \cdot g$ in $\mathbb{H}[X]$.
2. **Cauchy's strict and monic root bounds over normed division rings**:
   - Uniform-bound and supremum forms of Cauchy's strict root bound
     $\|x\| < 1 + \max_{0 \le j < n} \|a_j\| / \|a_n\|$ for roots of degree-$n$ polynomials over
     any normed division ring (`PaperLib.Polynomial.norm_lt_one_add_of_isRoot_of_le`,
     `PaperLib.Polynomial.norm_lt_one_add_sup_of_isRoot`), along with strict and non-strict
     specializations to monic polynomials
     (`PaperLib.Polynomial.norm_lt_one_add_sup_of_monic_isRoot`,
     `PaperLib.Polynomial.norm_le_one_add_sup_of_monic_isRoot`).

## Main declarations

- Re-exported from `Mathlib`: `Polynomial.eval_mul_C_of_commute`, `Polynomial.eval_mul_X_sub_C`.
- `PaperLib.Polynomial.eval_mul_of_commute_coeff`,
  `PaperLib.Polynomial.exists_eq_mul_X_sub_C_add_C_eval`,
  `PaperLib.Polynomial.exists_eq_mul_X_sub_C_iff_isRoot`,
  `PaperLib.Polynomial.eval_mul_C_sub_X`,
  `PaperLib.Polynomial.eval_mul_C_algebraMap_sub_X`,
  `PaperLib.Polynomial.eval_mul_of_eval_eq_zero`,
  `PaperLib.Polynomial.isRoot_mul_of_isRoot_right`.
- `PaperLib.Polynomial.eval_mul_C_eq_eval_conj_mul`,
  `PaperLib.Polynomial.eval_mul_of_eval_ne_zero`,
  `PaperLib.Polynomial.isRoot_mul_iff_gordonMotzkin`,
  `PaperLib.Polynomial.exists_quat_isRoot_left_not_isRoot_mul`.
- `PaperLib.Polynomial.norm_lt_one_add_of_isRoot_of_le`,
  `PaperLib.Polynomial.norm_lt_one_add_sup_of_isRoot`,
  `PaperLib.Polynomial.norm_lt_one_add_sup_of_monic_isRoot`,
  `PaperLib.Polynomial.norm_le_one_add_sup_of_monic_isRoot`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Right Linear Division and Gordon–Motzkin Product Evaluation -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Over a possibly noncommutative semiring `R`, right evaluation is multiplicative on `f * g` at
`x` whenever every coefficient of the right factor `g` commutes with `x`. -/
theorem eval_mul_of_commute_coeff {f g : R[X]} {x : R} (hg : ∀ k, Commute (g.coeff k) x) :
    (f * g).eval x = f.eval x * g.eval x :=
  eval₂_mul_noncomm (RingHom.id R) x fun k ↦ hg k

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- **Right linear division** over a possibly noncommutative ring `R`: every polynomial `p : R[X]`
decomposes as `q * (X - C x) + C (p.eval x)` for some quotient `q : R[X]`. -/
theorem exists_eq_mul_X_sub_C_add_C_eval (p : R[X]) (x : R) :
    ∃ q : R[X], p = q * (X - C x) + C (p.eval x) := by
  induction p using _root_.Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁⟩
    rcases ih₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    rw [eval_add, map_add, add_mul]
    conv_lhs => rw [hq₁, hq₂]
    abel
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨q * X + C (a * x ^ n), ?_⟩
      have hcomm : X * (X - C x) = (X - C x) * X := by
        rw [mul_sub, sub_mul, X_mul_C]
      have hstep : monomial (n + 1) a = monomial n a * X := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_succ, mul_assoc]
      rw [eval_monomial, pow_succ, ← mul_assoc, hstep, hq, eval_monomial, add_mul, add_mul,
        mul_assoc q X (X - C x), hcomm, ← mul_assoc q (X - C x) X, mul_sub (C (a * x ^ n)) X (C x),
        ← C_mul]
      abel

/-- Over any ring `R`, `X - C x` is a right factor of `p` if and only if `x` is a right root of
`p`. -/
theorem exists_eq_mul_X_sub_C_iff_isRoot {p : R[X]} {x : R} :
    (∃ q : R[X], p = q * (X - C x)) ↔ p.IsRoot x := by
  rw [IsRoot.def]
  constructor
  · rintro ⟨q, rfl⟩
    exact eval_mul_X_sub_C x
  · intro hx
    rcases exists_eq_mul_X_sub_C_add_C_eval p x with ⟨q, hq⟩
    exact ⟨q, by simpa [hx] using hq⟩

/-- Over a ring `R`, right-multiplying `f` by `C c - X` multiplies the evaluation at `x` on the
right by `c - x` whenever `c` commutes with `x`. -/
theorem eval_mul_C_sub_X {c x : R} (hcx : Commute c x) (f : R[X]) :
    (f * (C c - X)).eval x = f.eval x * (c - x) := by
  rw [mul_sub, eval_sub, eval_mul_C_of_commute hcx, eval_mul_X, mul_sub]

/-- Over a ring `R`, if `g.eval x = 0`, then `(f * g).eval x = 0` for every left factor `f`. -/
theorem eval_mul_of_eval_eq_zero (f : R[X]) {g : R[X]} {x : R} (hg : g.eval x = 0) :
    (f * g).eval x = 0 := by
  rcases exists_eq_mul_X_sub_C_add_C_eval g x with ⟨q, hq⟩
  rw [hg, C_0, add_zero] at hq
  rw [hq, ← mul_assoc, eval_mul_X_sub_C]

/-- Over a ring `R`, any right root of `g` remains a right root of `f * g`. -/
theorem isRoot_mul_of_isRoot_right (f : R[X]) {g : R[X]} {x : R} (hg : g.IsRoot x) :
    (f * g).IsRoot x :=
  eval_mul_of_eval_eq_zero f hg

end Ring

section Algebra

/-- Over an algebra `R` over a commutative semiring `K`, right-multiplying `f` by
`C (algebraMap K R r) - X` multiplies the evaluation at `x` on the right by
`algebraMap K R r - x`. -/
theorem eval_mul_C_algebraMap_sub_X {K R : Type*} [CommSemiring K] [Ring R] [Algebra K R]
    (r : K) (f : R[X]) (x : R) :
    (f * (C (algebraMap K R r) - X)).eval x = f.eval x * (algebraMap K R r - x) :=
  eval_mul_C_sub_X (Algebra.commutes r x) f

end Algebra

section DivisionRing

variable {D : Type*} [DivisionRing D]

/-- Over a division ring `D`, right-multiplying `f` by a nonzero constant polynomial `C c`
evaluates at `x` by conjugating the argument to `c * x * c⁻¹` and multiplying on the right by
`c`. -/
theorem eval_mul_C_eq_eval_conj_mul (f : D[X]) {c : D} (hc : c ≠ 0) (x : D) :
    (f * C c).eval x = f.eval (c * x * c⁻¹) * c := by
  have hsc : SemiconjBy c x (c * x * c⁻¹) := by
    change c * x = c * x * c⁻¹ * c
    rw [inv_mul_cancel_right₀ hc]
  induction f using _root_.Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, eval_add, ih₁, ih₂, eval_add, add_mul]
  | monomial n a =>
    rw [monomial_mul_C, eval_monomial, eval_monomial, mul_assoc a _ c, ← (hsc.pow_right n).eq,
      ← mul_assoc]

/-- **Gordon–Motzkin product evaluation theorem**: over a division ring `D`, if `g.eval x ≠ 0`,
then `(f * g).eval x = f.eval (g.eval x * x * (g.eval x)⁻¹) * g.eval x`. -/
theorem eval_mul_of_eval_ne_zero (f : D[X]) {g : D[X]} {x : D} (hg : g.eval x ≠ 0) :
    (f * g).eval x = f.eval (g.eval x * x * (g.eval x)⁻¹) * g.eval x := by
  rcases exists_eq_mul_X_sub_C_add_C_eval g x with ⟨q, hq⟩
  conv_lhs => rw [hq]
  rw [mul_add, ← mul_assoc, eval_add, eval_mul_X_sub_C, zero_add, eval_mul_C_eq_eval_conj_mul f hg]

/-- **Gordon–Motzkin root theorem**: over a division ring `D`, `x` is a right root of `f * g` if
and only if either `x` is a right root of `g`, or `g.eval x ≠ 0` and the conjugate
`g.eval x * x * (g.eval x)⁻¹` is a right root of `f`. -/
theorem isRoot_mul_iff_gordonMotzkin {f g : D[X]} {x : D} :
    (f * g).IsRoot x ↔ g.IsRoot x ∨ (g.eval x ≠ 0 ∧ f.IsRoot (g.eval x * x * (g.eval x)⁻¹)) := by
  simp only [IsRoot.def]
  rcases eq_or_ne (g.eval x) 0 with hg | hg
  · simp [hg, eval_mul_of_eval_eq_zero f hg]
  · simp [hg, eval_mul_of_eval_ne_zero f hg]

end DivisionRing

section Quaternion

open scoped Quaternion

/-- Over the real quaternions `ℍ`, a right root of the left factor `f` need not be a right root of
the product `f * g`: for `f = X - C i`, `g = C j`, and `x = i`, one has `f.IsRoot x` whereas
`(f * g).eval x = -2k ≠ 0`. -/
theorem exists_quat_isRoot_left_not_isRoot_mul :
    ∃ (f g : _root_.Polynomial ℍ) (x : ℍ), f.IsRoot x ∧ ¬ (f * g).IsRoot x := by
  let qi : ℍ := ⟨0, 1, 0, 0⟩
  let qj : ℍ := ⟨0, 0, 1, 0⟩
  refine ⟨X - C qi, C qj, qi, ?_, ?_⟩
  · simp [IsRoot.def]
  · rw [IsRoot.def, sub_mul, X_mul_C, ← C_mul, eval_sub, eval_C_mul, eval_X, eval_C]
    intro h
    have hk : (qj * qi - qi * qj).imK = (0 : ℍ).imK := congrArg QuaternionAlgebra.imK h
    norm_num [qi, qj] at hk

end Quaternion

/-! ### 2. Cauchy's Strict and Monic Root Bounds over Normed Division Rings -/

section CauchyBound

variable {D : Type*} [NormedDivisionRing D]

private lemma geom_sum_mul_sub_one (r : ℝ) :
    ∀ n : ℕ, (∑ j ∈ Finset.range n, r ^ j) * (r - 1) = r ^ n - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one r n]
    ring

/-- **Cauchy's strict root bound (uniform-majorant form)**: if `p : D[X]` over a normed division
ring `D` has degree `n ≥ 1` and `‖p.coeff j‖ / ‖p.coeff n‖ ≤ M` for all `j < n` with `0 ≤ M`, then
every right root `x` of `p` satisfies `‖x‖ < 1 + M`. -/
theorem norm_lt_one_add_of_isRoot_of_le {n : ℕ} (hn : 1 ≤ n) {p : D[X]} (hdeg : p.degree = n)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j < n, ‖p.coeff j‖ / ‖p.coeff n‖ ≤ M)
    {x : D} (hx : p.IsRoot x) : ‖x‖ < 1 + M := by
  rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
  · linarith
  have hnat : p.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
  have hp0 : p ≠ 0 := by
    rw [← degree_ne_bot, hdeg]
    exact WithBot.coe_ne_bot
  have hlead_ne : p.coeff n ≠ 0 := by
    rw [← hnat, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp0
  have hlead_pos : 0 < ‖p.coeff n‖ := norm_pos_iff.mpr hlead_ne
  have heval : p.coeff n * x ^ n = -∑ j ∈ Finset.range n, p.coeff j * x ^ j := by
    have h0 : p.eval x = 0 := hx
    rw [eval_eq_sum_range, hnat, Finset.sum_range_succ, add_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow_le : ‖x‖ ^ n ≤ M * ∑ j ∈ Finset.range n, ‖x‖ ^ j := by
    have hnorm : ‖p.coeff n‖ * ‖x‖ ^ n ≤ ∑ j ∈ Finset.range n, ‖p.coeff j‖ * ‖x‖ ^ j := by
      calc
        ‖p.coeff n‖ * ‖x‖ ^ n = ‖p.coeff n * x ^ n‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ j ∈ Finset.range n, p.coeff j * x ^ j‖ := by rw [heval, norm_neg]
        _ ≤ ∑ j ∈ Finset.range n, ‖p.coeff j * x ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range n, ‖p.coeff j‖ * ‖x‖ ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_pow]
    calc
      ‖x‖ ^ n = (‖p.coeff n‖ * ‖x‖ ^ n) / ‖p.coeff n‖ := by
        rw [mul_div_cancel_left₀ _ hlead_pos.ne']
      _ ≤ (∑ j ∈ Finset.range n, ‖p.coeff j‖ * ‖x‖ ^ j) / ‖p.coeff n‖ := by gcongr
      _ = ∑ j ∈ Finset.range n, (‖p.coeff j‖ / ‖p.coeff n‖) * ‖x‖ ^ j := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ ≤ ∑ j ∈ Finset.range n, M * ‖x‖ ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        gcongr
        exact hM j (Finset.mem_range.mp hj)
      _ = M * ∑ j ∈ Finset.range n, ‖x‖ ^ j := (Finset.mul_sum _ _ _).symm
  have hpow_ge_one : 1 ≤ ‖x‖ ^ n := one_le_pow₀ hx1
  have hsum_pos : 0 < ∑ j ∈ Finset.range n, ‖x‖ ^ j := by
    refine Finset.sum_pos (fun j _ ↦ pow_pos (by linarith) j) ?_
    exact Finset.nonempty_range_iff.mpr (by omega)
  have hM_pos : 0 < M := by
    by_contra! hM_le
    have hnonpos : M * ∑ j ∈ Finset.range n, ‖x‖ ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM_le hsum_pos.le
    linarith
  rcases eq_or_lt_of_le hx1 with hx_eq | hx_gt
  · linarith
  · have hmul : ‖x‖ ^ n * (‖x‖ - 1) < M * ‖x‖ ^ n := by
      calc
        ‖x‖ ^ n * (‖x‖ - 1) ≤ (M * ∑ j ∈ Finset.range n, ‖x‖ ^ j) * (‖x‖ - 1) := by gcongr
        _ = M * ((∑ j ∈ Finset.range n, ‖x‖ ^ j) * (‖x‖ - 1)) := by ring
        _ = M * (‖x‖ ^ n - 1) := by rw [geom_sum_mul_sub_one]
        _ = M * ‖x‖ ^ n - M := by ring
        _ < M * ‖x‖ ^ n := by linarith
    have hxn_pos : 0 < ‖x‖ ^ n := by positivity
    have hsub_lt : ‖x‖ - 1 < M := by
      nlinarith
    linarith

/-- **Cauchy's strict root bound**: if `p : D[X]` over a normed division ring `D` has degree
`n ≥ 1`, then every right root `x` of `p` satisfies
`‖x‖ < 1 + max_{0 ≤ j < n} ‖p.coeff j‖ / ‖p.coeff n‖`. -/
theorem norm_lt_one_add_sup_of_isRoot {n : ℕ} (hn : 1 ≤ n) {p : D[X]} (hdeg : p.degree = n)
    {x : D} (hx : p.IsRoot x) :
    ‖x‖ < 1 + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ ‖p.coeff j‖ / ‖p.coeff n‖) := by
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hM0 : 0 ≤ (Finset.range n).sup' hne (fun j ↦ ‖p.coeff j‖ / ‖p.coeff n‖) :=
    (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (Finset.le_sup' (fun j ↦ ‖p.coeff j‖ / ‖p.coeff n‖) h0_mem)
  refine norm_lt_one_add_of_isRoot_of_le hn hdeg hM0 (fun j hj ↦ ?_) hx
  exact Finset.le_sup' (fun k ↦ ‖p.coeff k‖ / ‖p.coeff n‖) (Finset.mem_range.mpr hj)

/-- **Cauchy's strict root bound for monic polynomials**: if `p : D[X]` over a normed division
ring `D` is monic of natural degree `n ≥ 1`, then every right root `x` of `p` satisfies
`‖x‖ < 1 + max_{0 ≤ j < n} ‖p.coeff j‖`. -/
theorem norm_lt_one_add_sup_of_monic_isRoot {n : ℕ} (hn : 1 ≤ n) {p : D[X]} (hmon : p.Monic)
    (hdeg : p.natDegree = n) {x : D} (hx : p.IsRoot x) :
    ‖x‖ < 1 + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ ‖p.coeff j‖) := by
  have hdeg' : p.degree = n := by rw [degree_eq_natDegree hmon.ne_zero, hdeg]
  have hcoeff : ‖p.coeff n‖ = 1 := by rw [← hdeg, hmon.coeff_natDegree, norm_one]
  have hlt := norm_lt_one_add_sup_of_isRoot hn hdeg' hx
  simpa only [hcoeff, div_one] using hlt

/-- **Cauchy's root bound for monic polynomials**: if `p : D[X]` over a normed division ring `D` is
monic of natural degree `n ≥ 1`, then every right root `x` of `p` satisfies
`‖x‖ ≤ 1 + max_{0 ≤ j < n} ‖p.coeff j‖`. -/
theorem norm_le_one_add_sup_of_monic_isRoot {n : ℕ} (hn : 1 ≤ n) {p : D[X]} (hmon : p.Monic)
    (hdeg : p.natDegree = n) {x : D} (hx : p.IsRoot x) :
    ‖x‖ ≤ 1 + (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ ‖p.coeff j‖) :=
  (norm_lt_one_add_sup_of_monic_isRoot hn hmon hdeg hx).le

end CauchyBound

end PaperLib.Polynomial
