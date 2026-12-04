module

public import PaperLib.Analysis.QCalculus.Bessel
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGamma
public import TauCeti.Analysis.Complex.GrowthOrder

/-!
# Complex Second Jackson $q$-Bessel Function and Extended Pole-Free $q$-Gamma

Foundational development extending `QCalculus.qGamma` and `QCalculus.jacksonQBessel2` to
$\mathbb{C}$:

1. **Complex branch-cut powers and pole-free $q$-Gamma extension**: exact identities
   `(z ^ (1 / 2 : ℂ)) ^ c = z ^ (c / 2)` for all $z \ne 0$ and
   `((r : ℂ) * w) ^ c = (r : ℂ) ^ c * w ^ c` for $r > 0$, together with nonvanishing and the
   $q$-functional equation of `QCalculus.qGamma` everywhere outside the poles
   $\{z \in \mathbb{C} : \exists m \in \mathbb{N},\; q^z q^m = 1\}$.
2. **Complex second Jackson $q$-Bessel function**: the entire normalized kernel `qBessel2Entire`,
   `complexQBessel2`, termwise infinite series representation, compatibility with
   `jacksonQBessel2`, entirety and zero growth order `TauCeti.OrderLE (qBessel2Entire ν q) 0`, and
   the exact ${}_0\phi_1$ bridge identity connecting $\Gamma_q(\alpha)$ and $J_{\alpha-1}^{(2)}$.
3. **Non-vacuity witness**: explicit nonvanishing benchmark `complexQBessel2_one_half_ne_zero`.

## Main declarations

* `QCalculus.cpow_half_cpow`, `QCalculus.ofReal_pos_mul_cpow`.
* `QCalculus.cpow_mul_pow_ne_one_of_re_add_ne_zero`, `QCalculus.qPochhammerInf_cpow_ne_zero_of_ne`,
  `QCalculus.qGamma_ne_zero_of_ne`, `QCalculus.qGamma_add_one_of_ne`,
  `QCalculus.qGamma_add_nat_div_of_ne`, `QCalculus.qGamma_ofReal_ne_zero`,
  `QCalculus.qGamma_ofReal_add_nat_div`.
* `QCalculus.qBessel2Entire`, `QCalculus.qBessel2Entire_def`,
  `QCalculus.qBessel2Entire_zero_right`, `QCalculus.complexQBessel2`,
  `QCalculus.complexQBessel2_def`, `QCalculus.complexQBessel2_zero`,
  `QCalculus.complexQBessel2_eq_tsum`, `QCalculus.complexQBessel2_ofReal_eq`,
  `QCalculus.differentiable_phi01`, `QCalculus.differentiable_qBessel2Entire`,
  `QCalculus.analyticOnNhd_complexQBessel2`, `QCalculus.orderLE_zero_phi01`,
  `QCalculus.orderLE_zero_qBessel2Entire`, `QCalculus.qGamma_mul_qBessel2Entire_eq_phi01`,
  `QCalculus.qGamma_mul_cpow_mul_complexQBessel2`.
* `QCalculus.complexQBessel2_one_half_ne_zero`.
-/

@[expose] public section

namespace QCalculus

open Complex Filter Finset Metric Topology Asymptotics

/-! ### Complex branch-cut power laws and extended pole-free `qGamma` -/

section ComplexPowersAndQGamma

/-- Exact branch-cut power identity `(z ^ (1 / 2 : ℂ)) ^ c = z ^ (c / 2)` for all `z ≠ 0`,
including negative real numbers. -/
theorem cpow_half_cpow {z : ℂ} (hz : z ≠ 0) (c : ℂ) : (z ^ (1 / 2 : ℂ)) ^ c = z ^ (c / 2) := by
  have h12 : z ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
  have him : (Complex.log z * (1 / 2 : ℂ)).im = Complex.arg z / 2 := by
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him0 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [Complex.mul_im, hre, him0, mul_zero, zero_add, Complex.log_im]; ring
  have him_gt : -Real.pi < (Complex.log z * (1 / 2 : ℂ)).im := by
    rw [him]; linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  have him_le : (Complex.log z * (1 / 2 : ℂ)).im ≤ Real.pi := by
    rw [him]; linarith [Complex.arg_le_pi z, Real.pi_pos]
  calc (z ^ (1 / 2 : ℂ)) ^ c
      = Complex.exp (Complex.log (z ^ (1 / 2 : ℂ)) * c) := Complex.cpow_def_of_ne_zero h12 c
    _ = Complex.exp (Complex.log (Complex.exp (Complex.log z * (1 / 2 : ℂ))) * c) := by
          rw [Complex.cpow_def_of_ne_zero hz]
    _ = Complex.exp ((Complex.log z * (1 / 2 : ℂ)) * c) := by
          rw [Complex.log_exp him_gt him_le]
    _ = Complex.exp (Complex.log z * (c / 2)) := by congr 1; ring
    _ = z ^ (c / 2) := (Complex.cpow_def_of_ne_zero hz (c / 2)).symm

/-- Scaling a complex power by a positive real number: `((r : ℂ) * w) ^ c = (r : ℂ) ^ c * w ^ c`
for `0 < r` and arbitrary `w, c : ℂ`. -/
theorem ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) (w c : ℂ) :
    ((r : ℂ) * w) ^ c = (r : ℂ) ^ c * w ^ c := by
  by_cases hw : w = 0
  · subst hw; rw [mul_zero]
    by_cases hc : c = 0
    · subst hc; simp
    · simp [Complex.zero_cpow hc]
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hrw : (r : ℂ) * w ≠ 0 := mul_ne_zero hrC hw
    rw [Complex.cpow_def_of_ne_zero hrw, Complex.cpow_def_of_ne_zero hrC,
      Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr hw, Complex.ofReal_log hr.le,
      add_mul, Complex.exp_add]

/-- Norm-based criterion ensuring `(q : ℂ) ^ z * (q : ℂ) ^ m ≠ 1` for all `m : ℕ` when `0 < q < 1`
and `z.re + m ≠ 0`. -/
theorem cpow_mul_pow_ne_one_of_re_add_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ m : ℕ, z.re + (m : ℝ) ≠ 0) (m : ℕ) :
    (q : ℂ) ^ z * (q : ℂ) ^ m ≠ 1 := by
  intro h
  have hnorm : ‖(q : ℂ) ^ z * (q : ℂ) ^ m‖ = q ^ (z.re + (m : ℝ)) := by
    rw [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hq0,
      Complex.norm_of_nonneg hq0.le, ← Real.rpow_natCast q m, ← Real.rpow_add hq0]
  have h1 : q ^ (z.re + (m : ℝ)) = 1 := by rw [← hnorm, h, norm_one]
  have hlog : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne
  have h0 := congrArg Real.log h1
  rw [Real.log_rpow hq0, Real.log_one] at h0
  exact hz m ((mul_eq_zero.mp h0).resolve_right hlog)

private lemma norm_ofReal_lt_one' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

/-- Nonvanishing of `TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)` away from the poles
`(q : ℂ) ^ z * (q : ℂ) ^ m = 1`. -/
theorem qPochhammerInf_cpow_ne_zero_of_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ m : ℕ, (q : ℂ) ^ z * (q : ℂ) ^ m ≠ 1) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero (norm_ofReal_lt_one' hq0 hq1) hz

/-- Nonvanishing of `QCalculus.qGamma q z` for `0 < q < 1` at any pole-free point `z : ℂ`. -/
theorem qGamma_ne_zero_of_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ m : ℕ, (q : ℂ) ^ z * (q : ℂ) ^ m ≠ 1) : qGamma q z ≠ 0 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have h1q : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  rw [qGamma_def]
  refine div_ne_zero (mul_ne_zero ?_ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
    (qPochhammerInf_cpow_ne_zero_of_ne hq0 hq1 hz)
  rw [Complex.cpow_def_of_ne_zero h1q]; exact Complex.exp_ne_zero _

/-- Functional equation `Γ_q(z + 1) = ((1 - q^z) / (1 - q)) * Γ_q(z)` extended to any pole-free
`z : ℂ` with `0 < q < 1`. -/
theorem qGamma_add_one_of_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ m : ℕ, (q : ℂ) ^ z * (q : ℂ) ^ m ≠ 1) :
    qGamma q (z + 1) = ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ))) * qGamma q z := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have h1q' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q
  have hpow : ((1 - q : ℝ) : ℂ) ^ (1 - (z + 1)) = ((1 - q : ℝ) : ℂ) ^ (1 - z) / (1 - (q : ℂ)) := by
    rw [show (1 : ℂ) - (z + 1) = (1 - z) - 1 by ring, Complex.cpow_sub _ _ h1q, Complex.cpow_one]
    push_cast; rfl
  have hqz : (q : ℂ) ^ (z + 1) = (q : ℂ) ^ z * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have h1qz : 1 - (q : ℂ) ^ z ≠ 0 := sub_ne_zero.mpr (by simpa using (hz 0).symm)
  have hz1 : ∀ m : ℕ, (q : ℂ) ^ (z + 1) * (q : ℂ) ^ m ≠ 1 := fun m ↦ by
    rw [hqz, mul_assoc, ← pow_succ']; exact hz (m + 1)
  have hpoch1 : TauCeti.qPochhammerInf ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) ≠ 0 := by
    rw [← hqz]; exact qPochhammerInf_cpow_ne_zero_of_ne hq0 hq1 hz1
  rw [qGamma_def, qGamma_def, hpow, hqz, TauCeti.qPochhammerInf_eq_mul_shift hq ((q : ℂ) ^ z)]
  field_simp [h1q', h1qz, hpoch1]

/-- Finite Pochhammer ratio `Γ_q(z + k) / Γ_q(z) = (q^z; q)_k / (1 - q)^k` for `k : ℕ` and any
pole-free `z : ℂ` with `0 < q < 1`. -/
theorem qGamma_add_nat_div_of_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ∀ m : ℕ, (q : ℂ) ^ z * (q : ℂ) ^ m ≠ 1) (k : ℕ) :
    qGamma q (z + (k : ℂ)) / qGamma q z =
      TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) k / (1 - (q : ℂ)) ^ k := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq1).ne'
  have hgz : qGamma q z ≠ 0 := qGamma_ne_zero_of_ne hq0 hq1 hz
  induction k with
  | zero => simp [div_self hgz]
  | succ k ih =>
    have hzk : ∀ m : ℕ, (q : ℂ) ^ (z + (k : ℂ)) * (q : ℂ) ^ m ≠ 1 := fun m ↦ by
      rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast, mul_assoc, ← pow_add]
      exact hz (k + m)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, qGamma_add_one_of_ne hq0 hq1 hzk,
      mul_div_assoc, ih, Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast,
      TauCeti.qPochhammer_succ, pow_succ]
    field_simp [h1q]

/-- Nonvanishing of `QCalculus.qGamma q (α : ℂ)` for `0 < q < 1` and `α ∈ ℝ \ ℤ₋`. -/
theorem qGamma_ofReal_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℝ}
    (hα : ∀ m : ℕ, α + (m : ℝ) ≠ 0) : qGamma q (α : ℂ) ≠ 0 :=
  qGamma_ne_zero_of_ne hq0 hq1 (cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1 (by simpa using hα))

/-- Finite Pochhammer ratio `Γ_q(α + k) / Γ_q(α) = (q^α; q)_k / (1 - q)^k` for `α ∈ ℝ \ ℤ₋`. -/
theorem qGamma_ofReal_add_nat_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℝ}
    (hα : ∀ m : ℕ, α + (m : ℝ) ≠ 0) (k : ℕ) :
    qGamma q ((α : ℂ) + (k : ℂ)) / qGamma q (α : ℂ) =
      TauCeti.qPochhammer ((q : ℂ) ^ (α : ℂ)) (q : ℂ) k / (1 - (q : ℂ)) ^ k :=
  qGamma_add_nat_div_of_ne hq0 hq1
    (cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1 (by simpa using hα)) k

end ComplexPowersAndQGamma

/-! ### Complex second Jackson $q$-Bessel function, holomorphicity, and order zero -/

section ComplexQBessel2

/-- Entire analytic kernel of Jackson's second $q$-Bessel function:
$\frac{(q^{\nu+1}; q)_\infty}{(q; q)_\infty} {}_0\phi_1(-; q^{\nu+1}; q, -q^{\nu+1} z^2 / 4)$. -/
noncomputable def qBessel2Entire (ν q z : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
    phi01 (q ^ (ν + 1)) q (-(q ^ (ν + 1) * z ^ 2 / 4))

/-- Unfolding identity for `QCalculus.qBessel2Entire`. -/
theorem qBessel2Entire_def (ν q z : ℂ) : qBessel2Entire ν q z =
    (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
      phi01 (q ^ (ν + 1)) q (-(q ^ (ν + 1) * z ^ 2 / 4)) := rfl

/-- Evaluation at `z = 0`: `qBessel2Entire ν q 0 = (q^(ν+1); q)_∞ / (q; q)_∞`. -/
@[simp, grind =]
theorem qBessel2Entire_zero_right (ν q : ℂ) :
    qBessel2Entire ν q 0 = TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q := by
  have h0 : phi01 (q ^ (ν + 1)) q 0 = 1 := by
    rw [phi01_eq_tsum, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp
  rw [qBessel2Entire_def, show -(q ^ (ν + 1) * (0 : ℂ) ^ 2 / 4) = 0 by ring, h0, mul_one]

/-- Jackson's complex second $q$-Bessel function
$$J_\nu^{(2)}(z; q) = \frac{(q^{\nu + 1}; q)_\infty}{(q; q)_\infty} \left(\frac{z}{2}\right)^\nu
  {}_0\phi_1\!\left(\begin{matrix} - \\ q^{\nu+1} \end{matrix}; q, -\frac{q^{\nu+1} z^2}{4}\right)$$
for `ν q z : ℂ`. -/
noncomputable def complexQBessel2 (ν q z : ℂ) : ℂ :=
  (z / 2) ^ ν * qBessel2Entire ν q z

/-- Defining formula for `QCalculus.complexQBessel2`. -/
theorem complexQBessel2_def (ν q z : ℂ) :
    complexQBessel2 ν q z = (z / 2) ^ ν * qBessel2Entire ν q z := rfl

/-- Evaluation at `z = 0` for `QCalculus.complexQBessel2`: `1` at `ν = 0` (when `(q; q)_∞ ≠ 0`),
and `0` for `ν ≠ 0`. -/
@[simp, grind =]
theorem complexQBessel2_zero (ν q : ℂ) :
    complexQBessel2 ν q 0 =
      (if ν = 0 then (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf q q) else 0) := by
  rw [complexQBessel2_def, zero_div, qBessel2Entire_zero_right]
  by_cases hν : ν = 0
  · subst hν; simp
  · simp [hν, Complex.zero_cpow]

/-- Explicit series expansion of `QCalculus.complexQBessel2` away from the branch point `z = 0`. -/
theorem complexQBessel2_eq_tsum (ν q : ℂ) {z : ℂ} (hz : z ≠ 0) :
    complexQBessel2 ν q z =
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        ∑' k : ℕ, ((-1 : ℂ) ^ k * q ^ (k * (k - 1)) * (q ^ (ν + 1)) ^ k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (ν + 1)) q k)) *
          (z / 2) ^ ((2 * k : ℂ) + ν) := by
  have hz2 : z / 2 ≠ 0 := by simp [hz]
  rw [complexQBessel2_def, qBessel2Entire_def, phi01_eq_tsum, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hpow : (z / 2) ^ ν * ((z / 2) ^ 2) ^ k = (z / 2) ^ ((2 * k : ℂ) + ν) := by
    rw [← pow_mul, ← Complex.cpow_natCast (z / 2) (2 * k), ← Complex.cpow_add _ _ hz2]
    congr 1; push_cast; ring
  have harg : (-(q ^ (ν + 1) * z ^ 2 / 4)) ^ k =
      (-1 : ℂ) ^ k * (q ^ (ν + 1)) ^ k * ((z / 2) ^ 2) ^ k := by
    rw [show -(q ^ (ν + 1) * z ^ 2 / 4) = (-1 : ℂ) * q ^ (ν + 1) * (z / 2) ^ 2 by ring,
      mul_pow, mul_pow]
  rw [harg, ← hpow]; ring

private lemma ofReal_qPochhammerInf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have htR := ((Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)).congr
    fun n ↦ by simpa [Complex.ofRealHom] using TauCeti.map_qPochhammer Complex.ofRealHom a q n
  exact tendsto_nhds_unique htR (TauCeti.tendsto_qPochhammer hqc (a : ℂ))

/-- Compatibility between `QCalculus.complexQBessel2` and `QCalculus.jacksonQBessel2` on positive
reals for `0 < q < 1`. -/
theorem complexQBessel2_ofReal_eq (ν : ℝ) {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : 0 < z) :
    complexQBessel2 (ν : ℂ) (q : ℂ) (z : ℂ) = (jacksonQBessel2 ν q z : ℂ) := by
  rw [complexQBessel2_def, qBessel2Entire_def, jacksonQBessel2_eq_phi01 ν hq0 hz]
  have hq_exp : (q : ℂ) ^ ((ν : ℂ) + 1) = ((q ^ (ν + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow hq0.le (ν + 1)]
  have hz2 : ((z : ℂ) / 2) ^ (ν : ℂ) = (((z / 2) ^ ν : ℝ) : ℂ) := by
    have h := (Complex.ofReal_cpow (half_pos hz).le ν).symm
    push_cast at h
    exact h
  have hmap : ∀ (a : ℝ) (k : ℕ),
      ((TauCeti.qPochhammer a q k : ℝ) : ℂ) = TauCeti.qPochhammer (a : ℂ) (q : ℂ) k :=
    fun a k ↦ by simpa [Complex.ofRealHom] using TauCeti.map_qPochhammer Complex.ofRealHom a q k
  have hphi : ((phi01 (q ^ (ν + 1)) q (-(q ^ (ν + 1) * z ^ 2 / 4)) : ℝ) : ℂ) =
      phi01 ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ)
        (-((q : ℂ) ^ ((ν : ℂ) + 1) * (z : ℂ) ^ 2 / 4)) := by
    rw [phi01_eq_tsum, phi01_eq_tsum, hq_exp, Complex.ofReal_tsum _]
    refine tsum_congr fun k ↦ ?_
    push_cast
    rw [hmap q k, hmap (q ^ (ν + 1)) k]
  have hinf1 : ((TauCeti.qPochhammerInf (q ^ (ν + 1)) q : ℝ) : ℂ) =
      TauCeti.qPochhammerInf ((q : ℂ) ^ ((ν : ℂ) + 1)) (q : ℂ) := by
    rw [hq_exp, ofReal_qPochhammerInf hq0.le hq1 (q ^ (ν + 1))]
  have hinf2 : ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) :=
    ofReal_qPochhammerInf hq0.le hq1 q
  push_cast
  rw [hz2, hphi, hinf1, hinf2]
  ring

private lemma exists_phi01_coeff_bound {b q : ℂ} (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      ‖q ^ (k * (k - 1)) / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)‖ ≤
        C * ‖q‖ ^ (k * (k - 1)) := by
  have hpos : ∀ k : ℕ, 0 < ‖TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k‖ := fun k ↦ by
    rw [norm_pos_iff]
    exact mul_ne_zero (qPochhammer_self_ne_zero_of_norm_lt_one hq k)
      (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hb j)
  set L := TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf b q
  have hL : L ≠ 0 := mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (TauCeti.qPochhammerInf_ne_zero hq hb)
  have ht : Tendsto (fun k : ℕ ↦ ‖TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k‖)
      atTop (𝓝 ‖L‖) :=
    ((TauCeti.tendsto_qPochhammer hq q).mul (TauCeti.tendsto_qPochhammer hq b)).norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.eventually (le_mem_nhds (half_lt_self (norm_pos_iff.mpr hL))))
  let m0 := Finset.inf' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ ‖TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k‖
  have hm0 : 0 < m0 :=
    (Finset.lt_inf'_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩).mpr fun k _ ↦ hpos k
  let c0 := min (‖L‖ / 2) m0
  have hc0 : 0 < c0 := lt_min (half_pos (norm_pos_iff.mpr hL)) hm0
  refine ⟨c0⁻¹, inv_pos.mpr hc0, fun k ↦ ?_⟩
  rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm (‖q‖ ^ (k * (k - 1)))]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ hc0 ?_) (pow_nonneg (norm_nonneg _) _)
  rcases le_or_gt N k with hk | hk
  · exact (min_le_left _ _).trans (hN k hk)
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))

private lemma summable_qPow_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ r ^ (k * (k - 1)) * R ^ k := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hkn : k * (k - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    simp [zero_pow hkn]
  · have hlim : Tendsto (fun n : ℕ ↦ r ^ n * R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const R
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine Summable.of_norm_bounded_eventually (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    rw [Nat.cofinite_eq_atTop]
    refine eventually_atTop.mpr ⟨K + 1, fun k hk ↦ ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hR k))]
    have hstep : r ^ (k - 1) * R ≤ 1 / 2 := by
      have hle : r ^ (k - 1) ≤ r ^ K := pow_le_pow_of_le_one hr0 hr1.le (by omega)
      exact (mul_le_mul_of_nonneg_right hle hR).trans (hK K le_rfl)
    calc r ^ (k * (k - 1)) * R ^ k
        = (r ^ (k - 1) * R) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k (k - 1)]
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 _) hR) hstep k

/-- Entire differentiability of $z \mapsto {}_0\phi_1(-; b; q, z)$ for $\lVert q \rVert < 1$ when
$b q^k \ne 1$ for all $k \in \mathbb{N}$. -/
theorem differentiable_phi01 {b q : ℂ} (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Differentiable ℂ (fun z ↦ phi01 b q z) := by
  intro z0
  obtain ⟨C, hC0, hC⟩ := exists_phi01_coeff_bound hq hb
  set R : ℝ := ‖z0‖ + 1
  have hR0 : 0 ≤ R := by positivity
  have hu : Summable fun k : ℕ ↦ C * (‖q‖ ^ (k * (k - 1)) * R ^ k) :=
    (summable_qPow_mul_pow (norm_nonneg q) hq hR0).mul_left C
  have hdiff : DifferentiableOn ℂ (fun z ↦ phi01 b q z) (Metric.ball (0 : ℂ) R) := by
    have heq : (fun z ↦ phi01 b q z) = fun z ↦
        ∑' k : ℕ, (q ^ (k * (k - 1)) / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) *
          z ^ k := funext fun z ↦ phi01_eq_tsum b q z
    rw [heq]
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ (by fun_prop : Differentiable ℂ _).differentiableOn) isOpen_ball fun k w hw ↦ ?_
    have hwr : ‖w‖ ≤ R := (dist_zero_right w).symm.trans_le (Metric.mem_ball.mp hw).le
    rw [norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul (hC k) (pow_le_pow_left₀ (norm_nonneg _) hwr k)
      (pow_nonneg (norm_nonneg _) k) (mul_nonneg hC0.le (pow_nonneg (norm_nonneg _) _))
  exact hdiff.differentiableAt (isOpen_ball.mem_nhds (by simp [R, Metric.mem_ball]))

/-- Entire differentiability of `z ↦ qBessel2Entire ν q z` when `‖q‖ < 1` and
`q ^ (ν + 1) * q ^ k ≠ 1` for all `k : ℕ`. -/
theorem differentiable_qBessel2Entire (ν : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hν : ∀ k : ℕ, q ^ (ν + 1) * q ^ k ≠ 1) :
    Differentiable ℂ (qBessel2Entire ν q) := by
  have hfun : qBessel2Entire ν q = fun z ↦
      (TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q) *
        phi01 (q ^ (ν + 1)) q (-(q ^ (ν + 1) * z ^ 2 / 4)) := funext (qBessel2Entire_def ν q)
  rw [hfun]
  have hcomp : Differentiable ℂ (fun z : ℂ ↦ -(q ^ (ν + 1) * z ^ 2 / 4)) := by fun_prop
  exact ((differentiable_phi01 hq hν).comp hcomp).const_mul _

/-- Analyticity of `z ↦ complexQBessel2 ν q z` on `Complex.slitPlane` when `‖q‖ < 1` and
`q ^ (ν + 1) * q ^ k ≠ 1` for all `k : ℕ`. -/
theorem analyticOnNhd_complexQBessel2 (ν : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hν : ∀ k : ℕ, q ^ (ν + 1) * q ^ k ≠ 1) :
    AnalyticOnNhd ℂ (complexQBessel2 ν q) Complex.slitPlane := by
  have hpow_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (w / 2) ^ ν) Complex.slitPlane := fun w hw ↦ by
    have hw2 : w / 2 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (by
      rcases Complex.mem_slitPlane_iff.mp hw with hre | him
      · left; simpa using half_pos hre
      · right; simpa using him)
    exact ((hasDerivAt_id w).div_const 2 |>.cpow_const hw2).differentiableAt.differentiableWithinAt
  have hpow_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ (w / 2) ^ ν) Complex.slitPlane :=
    hpow_diff.analyticOnNhd Complex.isOpen_slitPlane
  intro z hz
  have hfun : complexQBessel2 ν q = fun w ↦ (w / 2) ^ ν * qBessel2Entire ν q w :=
    funext (complexQBessel2_def ν q)
  rw [hfun]
  exact (hpow_an z hz).mul ((differentiable_qBessel2Entire ν hq hν).analyticAt z)

private lemma nat_mul_pred_le_sq_quad (k : ℕ) :
    (k : ℝ) ^ 2 / 2 - (k : ℝ) / 2 ≤ (k * (k - 1) : ℕ) := by
  rcases k with _ | k
  · norm_num
  · rw [Nat.add_sub_cancel]; push_cast; nlinarith

private lemma isLittleO_const_rpow_atTop' (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun _ : ℝ ↦ c) =o[atTop] fun r : ℝ ↦ r ^ s := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact False.elim ((Real.rpow_pos_of_pos hr s).ne' h0))]
  simpa using tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hs)

private lemma isLittleO_rpow_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun r : ℝ ↦ r ^ a) =o[atTop] fun r : ℝ ↦ r ^ b := by
  refine Asymptotics.isLittleO_of_tendsto'
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
      exact False.elim ((Real.rpow_pos_of_pos hr b).ne' h0)) ?_
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← Real.rpow_sub hr, neg_sub]

private lemma norm_phi01_zero_le_exp_pow (b : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖phi01 b 0 z‖ ≤ K * Real.exp (‖z‖ ^ ε) := by
  have hphi : ∀ z : ℂ, phi01 b 0 z = 1 + (1 / (1 - b)) * z := fun z ↦ by
    rw [phi01_eq_tsum, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hk2 : k * (k - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      simp [zero_pow hk2]
  have hlim : Tendsto (fun r : ℝ ↦ (1 + r) / Real.exp (r ^ ε)) atTop (𝓝 0) := by
    have h1 : (fun r : ℝ ↦ 1 + r) =o[atTop] fun r : ℝ ↦ Real.exp (r ^ ε) := by
      have hadd : (fun r : ℝ ↦ 1 + r) =O[atTop] fun r : ℝ ↦ r ^ (1 : ℝ) := by
        refine IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        rw [Real.norm_of_nonneg (by linarith), Real.rpow_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hexp : (fun r : ℝ ↦ r ^ (1 : ℝ)) =o[atTop] fun r : ℝ ↦ Real.exp (r ^ ε) := by
        refine ((isLittleO_rpow_exp_atTop (1 / ε)).comp_tendsto
          (tendsto_rpow_atTop hε)).congr' ?_ .rfl
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        rw [Function.comp_apply, ← Real.rpow_mul hr, mul_one_div_cancel hε.ne']
      exact hadd.trans_isLittleO hexp
    exact h1.tendsto_div_nhds_zero
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds one_pos))
  set M := max (1 + max R₀ 0) 1
  refine ⟨max 1 ‖1 / (1 - b)‖ * M, by positivity, fun z ↦ ?_⟩
  have hzlin : ‖phi01 b 0 z‖ ≤ max 1 ‖1 / (1 - b)‖ * (1 + ‖z‖) := by
    set M₀ : ℝ := max 1 ‖1 / (1 - b)‖
    have h1M : (1 : ℝ) ≤ M₀ := le_max_left _ _
    have hbM : ‖1 / (1 - b)‖ ≤ M₀ := le_max_right _ _
    rw [hphi z]
    calc ‖1 + (1 / (1 - b)) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / (1 - b)) * z‖ := norm_add_le _ _
      _ = 1 + ‖1 / (1 - b)‖ * ‖z‖ := by rw [norm_one, norm_mul]
      _ ≤ M₀ * 1 + M₀ * ‖z‖ :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_right hbM (norm_nonneg _))
      _ = M₀ * (1 + ‖z‖) := by ring
  have hmain : 1 + ‖z‖ ≤ M * Real.exp (‖z‖ ^ ε) := by
    have h1M : (1 : ℝ) ≤ M := le_max_right _ _
    rcases le_or_gt (max R₀ 0) ‖z‖ with hle | hlt
    · have h1 := hR₀ ‖z‖ (le_trans (le_max_left _ _) hle)
      rw [div_le_one (Real.exp_pos _)] at h1
      exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1M)
    · calc 1 + ‖z‖ ≤ 1 + max R₀ 0 := by linarith
        _ ≤ M := le_max_left _ _
        _ ≤ M * Real.exp (‖z‖ ^ ε) := le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _))
  exact (hzlin.trans (mul_le_mul_of_nonneg_left hmain
    (by positivity : 0 ≤ max 1 ‖1 / (1 - b)‖))).trans_eq (mul_assoc _ _ _).symm

private lemma norm_phi01_le_exp_pow {b q : ℂ} (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, b * q ^ k ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖phi01 b q z‖ ≤ K * Real.exp (‖z‖ ^ ε) := by
  rcases eq_or_lt_of_le (norm_nonneg q) with hq0 | hq_pos
  · have hq0' : q = 0 := norm_eq_zero.mp hq0.symm
    subst hq0'
    exact norm_phi01_zero_le_exp_pow b hε
  · obtain ⟨C, hC0, hC⟩ := exists_phi01_coeff_bound hq hb
    set a : ℝ := -Real.log ‖q‖
    have ha : 0 < a := neg_pos.mpr (Real.log_neg hq_pos hq)
    set S : ℝ := ∑' k : ℕ, Real.exp (-a / 4) ^ k
    have hsumS : Summable fun k : ℕ ↦ Real.exp (-a / 4) ^ k :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hS0 : 0 < S := hsumS.tsum_pos (fun k ↦ pow_nonneg (Real.exp_pos _).le k) 0 (by simp)
    have hlog_as : (fun r : ℝ ↦ (Real.log r + a / 2) ^ 2 / a) =o[atTop] fun r : ℝ ↦ r ^ ε := by
      have hlog1 : (fun r : ℝ ↦ Real.log r + a / 2) =o[atTop] fun r : ℝ ↦ r ^ (ε / 2) :=
        (isLittleO_log_rpow_atTop (half_pos hε)).add
          (isLittleO_const_rpow_atTop' (a / 2) (half_pos hε))
      have hsq : (fun r : ℝ ↦ (Real.log r + a / 2) ^ 2) =o[atTop] fun r : ℝ ↦ r ^ ε := by
        refine (hlog1.mul hlog1).congr' (Eventually.of_forall fun r ↦ (sq _).symm) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [← Real.rpow_add hr]; ring_nf
      exact (hsq.const_mul_left a⁻¹).congr_left fun r ↦ by ring
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlog_as.bound one_pos)
    set R₀ : ℝ := max R₁ 1
    set K₀ : ℝ := ∑' k : ℕ, C * (‖q‖ ^ (k * (k - 1)) * R₀ ^ k)
    have hsumK₀ : Summable fun k : ℕ ↦ C * (‖q‖ ^ (k * (k - 1)) * R₀ ^ k) :=
      (summable_qPow_mul_pow (norm_nonneg q) hq (by positivity)).mul_left C
    have hK₀0 : 0 ≤ K₀ := tsum_nonneg fun k ↦ by positivity
    refine ⟨max (C * S) (max K₀ 1), by positivity, fun z ↦ ?_⟩
    rcases le_or_gt R₀ ‖z‖ with hle | hlt
    · have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hle
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
      set L := Real.log ‖z‖ + a / 2
      have hL_def : L = Real.log ‖z‖ + a / 2 := rfl
      have hterm : ∀ k : ℕ, ‖(q ^ (k * (k - 1)) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k‖ ≤
            C * Real.exp (L ^ 2 / a) * Real.exp (-a / 4) ^ k := fun k ↦ by
        have hqpow : ‖q‖ ^ (k * (k - 1)) ≤ Real.exp (-a * ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2)) := by
          rw [← Real.exp_log hq_pos, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hqle := nat_mul_pred_le_sq_quad k
          nlinarith [show a = -Real.log ‖q‖ from rfl]
        have hzpow : ‖z‖ ^ k = Real.exp ((k : ℝ) * Real.log ‖z‖) := by
          conv_lhs => rw [← Real.exp_log hz0]
          rw [← Real.exp_nat_mul]
        have hkk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          norm_cast; exact Nat.le_self_pow two_ne_zero k
        have hexp_le : -a * ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) + (k : ℝ) * Real.log ‖z‖ ≤
            L ^ 2 / a + (k : ℝ) * (-a / 4) := by
          have hsq0 : 0 ≤ (a / 4) * ((k : ℝ) - 2 * L / a) ^ 2 :=
            mul_nonneg (by positivity) (sq_nonneg _)
          have hquad : (k : ℝ) * L - (a / 4) * (k : ℝ) ^ 2 ≤ L ^ 2 / a := by
            have hid : L ^ 2 / a - ((k : ℝ) * L - (a / 4) * (k : ℝ) ^ 2) =
                (a / 4) * ((k : ℝ) - 2 * L / a) ^ 2 := by field_simp; ring
            linarith
          have ha_k : -(a / 4) * (k : ℝ) ^ 2 ≤ (k : ℝ) * (-a / 4) := by nlinarith
          have hid2 : -a * ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) + (k : ℝ) * Real.log ‖z‖ =
              ((k : ℝ) * L - (a / 4) * (k : ℝ) ^ 2) + (-(a / 4) * (k : ℝ) ^ 2) := by
            rw [hL_def]; ring
          linarith
        calc ‖(q ^ (k * (k - 1)) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k‖
            ≤ C * (‖q‖ ^ (k * (k - 1)) * ‖z‖ ^ k) := by
              rw [norm_mul, norm_pow, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hC k) (by positivity)
          _ ≤ C * (Real.exp (-a * ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2)) *
                Real.exp ((k : ℝ) * Real.log ‖z‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hqpow hzpow.le (by positivity) (Real.exp_pos _).le) hC0.le
          _ = C * Real.exp (-a * ((k : ℝ) ^ 2 / 2 - (k : ℝ) / 2) + (k : ℝ) * Real.log ‖z‖) := by
              rw [← Real.exp_add]
          _ ≤ C * Real.exp (L ^ 2 / a + (k : ℝ) * (-a / 4)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC0.le
          _ = C * Real.exp (L ^ 2 / a) * Real.exp (-a / 4) ^ k := by
              rw [Real.exp_add, Real.exp_nat_mul]; ring
      have hsum_term : Summable fun k : ℕ ↦ ‖(q ^ (k * (k - 1)) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k‖ :=
        (hsumS.mul_left (C * Real.exp (L ^ 2 / a))).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) hterm
      have hphi_le : ‖phi01 b q z‖ ≤ C * Real.exp (L ^ 2 / a) * S := by
        rw [phi01_eq_tsum]
        calc ‖∑' k : ℕ, _‖ ≤ ∑' k : ℕ, ‖(q ^ (k * (k - 1)) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k‖ :=
              norm_tsum_le_tsum_norm hsum_term
          _ ≤ ∑' k : ℕ, (C * Real.exp (L ^ 2 / a)) * Real.exp (-a / 4) ^ k :=
              hsum_term.tsum_le_tsum hterm (hsumS.mul_left _)
          _ = C * Real.exp (L ^ 2 / a) * S := tsum_mul_left
      have hboundR := hR₁ ‖z‖ (le_trans (le_max_left _ _) hle)
      have hL2 : L ^ 2 / a ≤ ‖z‖ ^ ε := by
        have hnn1 : 0 ≤ (Real.log ‖z‖ + a / 2) ^ 2 / a := by positivity
        have hnn2 : 0 ≤ ‖z‖ ^ ε := Real.rpow_nonneg (norm_nonneg _) _
        rw [Real.norm_of_nonneg hnn1, one_mul, Real.norm_of_nonneg hnn2] at hboundR
        exact hboundR
      calc ‖phi01 b q z‖ ≤ (C * S) * Real.exp (L ^ 2 / a) := by linarith [hphi_le]
        _ ≤ max (C * S) (max K₀ 1) * Real.exp (‖z‖ ^ ε) :=
            mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hL2) (Real.exp_pos _).le
              (by positivity)
    · have hsum_z : Summable fun k : ℕ ↦ ‖(q ^ (k * (k - 1)) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) * z ^ k‖ :=
        ((summable_qPow_mul_pow (norm_nonneg q) hq (norm_nonneg z)).mul_left C).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [norm_mul, norm_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hC k) (by positivity)
      have hphi_le : ‖phi01 b q z‖ ≤ K₀ := by
        rw [phi01_eq_tsum]
        refine (norm_tsum_le_tsum_norm hsum_z).trans (hsum_z.tsum_le_tsum (fun k ↦ ?_) hsumK₀)
        rw [norm_mul, norm_pow]
        exact (mul_le_mul (hC k) (pow_le_pow_left₀ (norm_nonneg _) hlt.le k)
          (pow_nonneg (norm_nonneg _) k) (by positivity)).trans_eq (by ring)
      calc ‖phi01 b q z‖ ≤ K₀ := hphi_le
        _ ≤ max (C * S) (max K₀ 1) := (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ max (C * S) (max K₀ 1) * Real.exp (‖z‖ ^ ε) := le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _))

/-- Zero-order entire growth `TauCeti.OrderLE (fun z ↦ phi01 b q z) 0` for `‖q‖ < 1` when
`b * q ^ k ≠ 1` for all `k : ℕ`. -/
theorem orderLE_zero_phi01 {b q : ℂ} (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    TauCeti.OrderLE (fun z ↦ phi01 b q z) 0 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  obtain ⟨K, _, hK⟩ := norm_phi01_le_exp_pow hq hb hA'
  refine IsBigO.of_bound K (Eventually.of_forall fun z ↦ ?_)
  simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hK z

/-- Zero-order entire growth `TauCeti.OrderLE (qBessel2Entire ν q) 0` when `‖q‖ < 1` and
`q ^ (ν + 1) * q ^ k ≠ 1` for all `k : ℕ`. -/
theorem orderLE_zero_qBessel2Entire (ν : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hν : ∀ k : ℕ, q ^ (ν + 1) * q ^ k ≠ 1) :
    TauCeti.OrderLE (qBessel2Entire ν q) 0 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have hε : 0 < A' / 3 := by linarith
  obtain ⟨K, hK0, hK⟩ := norm_phi01_le_exp_pow hq hν hε
  set c : ℂ := -(q ^ (ν + 1) / 4)
  set C₀ : ℝ := ‖TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q‖ * K
  have hlim : Tendsto (fun r : ℝ ↦ r ^ A' - ‖c‖ ^ (A' / 3) * r ^ (2 * (A' / 3))) atTop atTop := by
    have hr : (fun r : ℝ ↦ ‖c‖ ^ (A' / 3) * r ^ (2 * (A' / 3))) =o[atTop] fun r : ℝ ↦ r ^ A' :=
      ((isLittleO_rpow_rpow_of_lt (by linarith : 2 * (A' / 3) < A')).const_mul_left _)
    have hsub : Tendsto (fun r : ℝ ↦ 1 - ‖c‖ ^ (A' / 3) * r ^ (2 * (A' / 3)) / r ^ A')
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.tendsto_div_nhds_zero)
    have hmul := (tendsto_rpow_atTop hA').atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hsub
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0
    have hrp : r ^ A' ≠ 0 := (Real.rpow_pos_of_pos hr0 A').ne'
    field_simp
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 0)
  refine IsBigO.of_bound C₀ (eventually_cobounded_le_norm (max R₀ 1) |>.mono fun z hz ↦ ?_)
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hnorm_arg : ‖-(q ^ (ν + 1) * z ^ 2 / 4)‖ = ‖c‖ * ‖z‖ ^ 2 := by
    rw [show -(q ^ (ν + 1) * z ^ 2 / 4) = c * z ^ 2 by ring, norm_mul, norm_pow]
  have hpow : ‖-(q ^ (ν + 1) * z ^ 2 / 4)‖ ^ (A' / 3) ≤ ‖z‖ ^ A' := by
    rw [hnorm_arg, Real.mul_rpow (norm_nonneg c) (sq_nonneg ‖z‖),
      ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz0]
    have hsub : 0 ≤ ‖z‖ ^ A' - ‖c‖ ^ (A' / 3) * ‖z‖ ^ (2 * (A' / 3)) :=
      hR₀ ‖z‖ (le_trans (le_max_left _ _) hz)
    linarith [show (2 : ℕ) * (A' / 3) = 2 * (A' / 3) by norm_num]
  have hPhi := hK (-(q ^ (ν + 1) * z ^ 2 / 4))
  rw [qBessel2Entire_def, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q‖ *
        ‖phi01 (q ^ (ν + 1)) q (-(q ^ (ν + 1) * z ^ 2 / 4))‖
      ≤ ‖TauCeti.qPochhammerInf (q ^ (ν + 1)) q / TauCeti.qPochhammerInf q q‖ *
          (K * Real.exp (‖-(q ^ (ν + 1) * z ^ 2 / 4)‖ ^ (A' / 3))) :=
          mul_le_mul_of_nonneg_left hPhi (norm_nonneg _)
    _ ≤ C₀ * Real.exp (‖z‖ ^ A') := by
          dsimp only [C₀]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) hK0.le) (norm_nonneg _)

/-- Entire ${}_0\phi_1$ representation via `qBessel2Entire` valid everywhere on $\mathbb{C}$:
for $0 < q < 1$, $\alpha \in \mathbb{R} \setminus \mathbb{Z}_-$, and any $w \in \mathbb{C}$,
$\Gamma_q(\alpha) (1 - q)^{\alpha - 1} \mathrm{qBessel2Entire}(\alpha - 1, q, 2 w (1 - q)) =
  {}_0\phi_1(-; q^\alpha; q, -w^2 (q - 1)^2 q^\alpha)$. -/
theorem qGamma_mul_qBessel2Entire_eq_phi01 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℝ}
    (hα : ∀ m : ℕ, α + (m : ℝ) ≠ 0) (w : ℂ) :
    qGamma q (α : ℂ) * ((1 - q : ℝ) : ℂ) ^ ((α : ℂ) - 1) *
        qBessel2Entire ((α : ℂ) - 1) (q : ℂ) (2 * w * ((1 - q : ℝ) : ℂ)) =
      phi01 ((q : ℂ) ^ (α : ℂ)) (q : ℂ)
        (-(w ^ 2) * (((1 - q : ℝ) : ℂ) ^ 2) * (q : ℂ) ^ (α : ℂ)) := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one' hq0 hq1
  have h1q : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hpoch : TauCeti.qPochhammerInf ((q : ℂ) ^ (α : ℂ)) (q : ℂ) ≠ 0 :=
    qPochhammerInf_cpow_ne_zero_of_ne hq0 hq1
      (cpow_mul_pow_ne_one_of_re_add_ne_zero hq0 hq1 (by simpa using hα))
  have hqq : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hpow1 : ((1 - q : ℝ) : ℂ) ^ (1 - (α : ℂ)) * ((1 - q : ℝ) : ℂ) ^ ((α : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ h1q, show (1 - (α : ℂ)) + ((α : ℂ) - 1) = 0 by ring,
      Complex.cpow_zero]
  rw [qGamma_def, qBessel2Entire_def]
  simp only [show ((α : ℂ) - 1 + 1) = (α : ℂ) by ring,
    show -(q ^ (α : ℂ) * (2 * w * ((1 - q : ℝ) : ℂ)) ^ 2 / 4) =
      -(w ^ 2) * (((1 - q : ℝ) : ℂ) ^ 2) * (q : ℂ) ^ (α : ℂ) by ring]
  calc ((((1 - q : ℝ) : ℂ) ^ (1 - (α : ℂ)) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
          TauCeti.qPochhammerInf ((q : ℂ) ^ (α : ℂ)) (q : ℂ)) *
        ((1 - q : ℝ) : ℂ) ^ ((α : ℂ) - 1)) *
      ((TauCeti.qPochhammerInf ((q : ℂ) ^ (α : ℂ)) (q : ℂ) /
          TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) *
        phi01 ((q : ℂ) ^ (α : ℂ)) (q : ℂ) (-(w ^ 2) * ((1 - q : ℝ) : ℂ) ^ 2 * (q : ℂ) ^ (α : ℂ)))
      = (((1 - q : ℝ) : ℂ) ^ (1 - (α : ℂ)) * ((1 - q : ℝ) : ℂ) ^ ((α : ℂ) - 1)) *
          (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) / TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) *
          (TauCeti.qPochhammerInf ((q : ℂ) ^ (α : ℂ)) (q : ℂ) /
            TauCeti.qPochhammerInf ((q : ℂ) ^ (α : ℂ)) (q : ℂ)) *
          phi01 ((q : ℂ) ^ (α : ℂ)) (q : ℂ)
            (-(w ^ 2) * ((1 - q : ℝ) : ℂ) ^ 2 * (q : ℂ) ^ (α : ℂ)) := by ring
    _ = phi01 ((q : ℂ) ^ (α : ℂ)) (q : ℂ)
          (-(w ^ 2) * ((1 - q : ℝ) : ℂ) ^ 2 * (q : ℂ) ^ (α : ℂ)) := by
        rw [hpow1, div_self hqq, div_self hpoch]; ring

/-- Complex Bessel–${}_0\phi_1$ bridge identity: for $0 < q < 1$,
$\alpha \in \mathbb{R} \setminus \mathbb{Z}_-$, and $z \in \mathbb{C} \setminus \{0\}$,
$\Gamma_q(\alpha) z^{(1-\alpha)/2} J_{\alpha-1}^{(2)}(2 z^{1/2} (1 - q); q) =
  {}_0\phi_1(-; q^\alpha; q, -z (q - 1)^2 q^\alpha)$. -/
theorem qGamma_mul_cpow_mul_complexQBessel2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℝ}
    (hα : ∀ m : ℕ, α + (m : ℝ) ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    qGamma q (α : ℂ) * z ^ ((1 - (α : ℂ)) / 2) *
        complexQBessel2 ((α : ℂ) - 1) (q : ℂ) (2 * z ^ (1 / 2 : ℂ) * ((1 - q : ℝ) : ℂ)) =
      phi01 ((q : ℂ) ^ (α : ℂ)) (q : ℂ) (-z * (((1 - q : ℝ) : ℂ) ^ 2) * (q : ℂ) ^ (α : ℂ)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hzpow : z ^ ((1 - (α : ℂ)) / 2) * (z ^ (1 / 2 : ℂ)) ^ ((α : ℂ) - 1) = 1 := by
    rw [cpow_half_cpow hz, ← Complex.cpow_add _ _ hz,
      show (1 - (α : ℂ)) / 2 + ((α : ℂ) - 1) / 2 = 0 by ring, Complex.cpow_zero]
  have hw2 : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [← Complex.cpow_two, cpow_half_cpow hz, show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  rw [complexQBessel2_def,
    show 2 * z ^ (1 / 2 : ℂ) * ((1 - q : ℝ) : ℂ) / 2 = ((1 - q : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) by ring,
    ofReal_pos_mul_cpow h1q, show 2 * z ^ (1 / 2 : ℂ) * ((1 - q : ℝ) : ℂ) =
      2 * z ^ (1 / 2 : ℂ) * ((1 - q : ℝ) : ℂ) from rfl]
  calc qGamma q (α : ℂ) * z ^ ((1 - (α : ℂ)) / 2) *
        (((1 - q : ℝ) : ℂ) ^ ((α : ℂ) - 1) * (z ^ (1 / 2 : ℂ)) ^ ((α : ℂ) - 1) *
          qBessel2Entire ((α : ℂ) - 1) (q : ℂ) (2 * z ^ (1 / 2 : ℂ) * ((1 - q : ℝ) : ℂ)))
      = (z ^ ((1 - (α : ℂ)) / 2) * (z ^ (1 / 2 : ℂ)) ^ ((α : ℂ) - 1)) *
          (qGamma q (α : ℂ) * ((1 - q : ℝ) : ℂ) ^ ((α : ℂ) - 1) *
            qBessel2Entire ((α : ℂ) - 1) (q : ℂ)
              (2 * z ^ (1 / 2 : ℂ) * ((1 - q : ℝ) : ℂ))) := by ring
    _ = phi01 ((q : ℂ) ^ (α : ℂ)) (q : ℂ) (-z * ((1 - q : ℝ) : ℂ) ^ 2 * (q : ℂ) ^ (α : ℂ)) := by
        rw [hzpow, one_mul, qGamma_mul_qBessel2Entire_eq_phi01 hq0 hq1 hα (z ^ (1 / 2 : ℂ)), hw2]

end ComplexQBessel2

/-! ### Non-vacuity witness -/

section Witnesses

/-- Nonvanishing benchmark witness: $J_0^{(2)}(1 / 2; 1 / 2) \ne 0$. -/
theorem complexQBessel2_one_half_ne_zero :
    complexQBessel2 (0 : ℂ) (1 / 2 : ℂ) (1 / 2 : ℂ) ≠ 0 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hqr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hinf_ne : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqr hqr
  have hphi : jacksonQBessel2 0 (1 / 2) (1 / 2) = phi01 (1 / 2 : ℝ) (1 / 2) (-1 / 32) := by
    rw [jacksonQBessel2_eq_phi01 0 hq0 (by norm_num)]
    have h01 : (1 / 2 : ℝ) ^ ((0 : ℝ) + 1) = 1 / 2 := by norm_num
    have h0 : ((1 / 2 : ℝ) / 2) ^ (0 : ℝ) = 1 := by norm_num
    rw [h01, h0, div_self hinf_ne, one_mul, one_mul]
    congr 1; norm_num
  have hq_ge : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, pow_succ]
      have hfac : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
      exact mul_le_mul ih hfac (by norm_num)
        (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) k).le
  let term : ℕ → ℝ := fun k ↦ ((1 / 2 : ℝ) ^ (k * (k - 1)) /
    (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k * TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k)) *
      (-1 / 32 : ℝ) ^ k
  have hsum : Summable term := by
    have hb : ∀ (j : Fin 1) (k : ℕ), (![(1 / 2 : ℝ)] : Fin 1 → ℝ) j * (1 / 2 : ℝ) ^ k ≠ 1 :=
      fun j k ↦ by
        fin_cases j
        have hlt : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k < 1 :=
          (mul_le_of_le_one_right (by norm_num)
            (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by norm_num)
        simpa using hlt.ne
    refine (summable_norm_basicHypergeomTerm_of_le (r := 0) (s := 1) (by omega) ![]
      (b := ![1 / 2]) hqr hb (-1 / 32 : ℝ)).of_norm.congr fun k ↦ ?_
    rw [basicHypergeomTerm_def, Fin.prod_univ_zero, Fin.prod_univ_one]
    have hcho : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hexp : ((1 : ℤ) + (1 : ℕ) - (0 : ℕ)) = (2 : ℤ) := rfl
    have hsq : ((-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ k.choose 2) ^ (2 : ℤ) =
        (1 / 2 : ℝ) ^ (k * (k - 1)) := by
      rw [zpow_two, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul, ← pow_add, ← two_mul, hcho]
    simp only [term, hexp, Matrix.cons_val_zero]; rw [hsq]; ring
  have hterm : ∀ k : ℕ, ‖term k‖ ≤ (1 / 8 : ℝ) ^ k := fun k ↦ by
    have hpos : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k :=
      TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) k
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg (by norm_num) _),
      abs_of_pos (mul_pos hpos hpos), abs_pow, show |(-1 / 32 : ℝ)| = 1 / 32 by norm_num]
    have hden_ge : (1 / 4 : ℝ) ^ k ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k *
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k := by
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]
      exact mul_le_mul (hq_ge k) (hq_ge k) (by positivity) (by positivity)
    have hq1_le : (1 / 2 : ℝ) ^ (k * (k - 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (1 / 2 : ℝ) ^ (k * (k - 1)) /
          (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k *
            TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k) * (1 / 32 : ℝ) ^ k
        ≤ 1 / (1 / 4 : ℝ) ^ k * (1 / 32 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (div_le_div₀ zero_le_one hq1_le (by positivity) hden_ge)
            (by positivity)
      _ = (1 / 8 : ℝ) ^ k := by
          rw [one_div, ← inv_pow, show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num, ← mul_pow]
          norm_num
  have htail_le : ‖∑' m : ℕ, term (m + 1)‖ ≤ 1 / 7 := by
    have hsum_s : Summable fun m : ℕ ↦ ‖term (m + 1)‖ := ((summable_nat_add_iff 1).mpr hsum).norm
    have hg : Summable fun m : ℕ ↦ (1 / 8 : ℝ) ^ (m + 1) := by
      simpa only [pow_succ'] using
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left _
    have hgeo : ∑' m : ℕ, (1 / 8 : ℝ) ^ (m + 1) = 1 / 7 := by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) < 1)]
      norm_num
    calc ‖∑' m : ℕ, term (m + 1)‖ ≤ ∑' m : ℕ, ‖term (m + 1)‖ := norm_tsum_le_tsum_norm hsum_s
      _ ≤ ∑' m : ℕ, (1 / 8 : ℝ) ^ (m + 1) := hsum_s.tsum_le_tsum (fun m ↦ hterm (m + 1)) hg
      _ = 1 / 7 := hgeo
  have hphi_ne : phi01 (1 / 2 : ℝ) (1 / 2) (-1 / 32) ≠ 0 := by
    rw [phi01_eq_tsum, show (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k * (k - 1)) /
        (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k * TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k)) *
          (-1 / 32 : ℝ) ^ k) = term from rfl, hsum.tsum_eq_zero_add]
    have h0 : term 0 = 1 := by simp [term]
    rw [h0]
    intro hzero
    have hs1 : ∑' m : ℕ, term (m + 1) = -1 := eq_neg_of_add_eq_zero_right hzero
    rw [hs1, norm_neg, norm_one] at htail_le
    norm_num at htail_le
  have hreal := complexQBessel2_ofReal_eq 0 hq0 hq1 (by norm_num : (0 : ℝ) < 1 / 2)
  push_cast at hreal
  rw [hreal, Complex.ofReal_ne_zero, hphi]
  exact hphi_ne

end Witnesses

end QCalculus
