module

public import PaperLib.Probability.Malliavin.Rademacher.Divergence

/-!
# Walsh Chaos and Pseudo-Inverse Ornstein–Uhlenbeck Identities on Rademacher Sequences

Discrete Walsh–Rademacher chaos basis functions `radCentered` and `radZeroOne`, multilinear
products `radWalshProd`, exact discrete Malliavin gradients and Ornstein–Uhlenbeck pseudo-inverse
evaluations on finite-order Walsh chaos monomials, `L²` orthogonality, coordinate-factorization
expectation identities, a.e. congruence of centered `rademacherPseudoInvOU` and
`rademacherSteinWeight`, and exact `L²` variance expansion of finite-support divergences
`rademacherDiv` for coordinate-adapted processes.

## Main definitions

* `PaperLib.Probability.radCentered`: centered Rademacher edge increment
  `√(p k * (1 - p k)) * rademacherStdCoord p k x`.
* `PaperLib.Probability.radZeroOne`: `{0, 1}`-valued Rademacher coordinate indicator
  `p k + radCentered p k x`.
* `PaperLib.Probability.radWalshProd`: multilinear Walsh product `∏ k ∈ T, radCentered p k x`.

## Main results

* `PaperLib.Probability.prod_radZeroOne_eq_sum`: Walsh expansion of coordinate indicator products.
* `PaperLib.Probability.rademacherGrad_radWalshProd`: exact discrete Malliavin gradient on
  Walsh chaos monomials.
* `PaperLib.Probability.integral_radWalshProd`,
  `PaperLib.Probability.integral_radWalshProd_mul_radWalshProd`: centering and exact `L²`
  orthogonality of `radWalshProd`.
* `PaperLib.Probability.rademacherPseudoInvOU_radWalshProd_ae_eq`:
  `L⁻¹(radWalshProd p T) =ᵐ[μ] -(#T)⁻¹ * radWalshProd p T` for nonempty `T`.
* `PaperLib.Probability.integral_prod_of_dependsOn_coord`,
  `PaperLib.Probability.integral_mul_eq_mul_integral_of_disjoint_dependsOn`: product and
  disjoint-support factorization under `rademacherSeqLaw p`.
* `PaperLib.Probability.integral_rademacherDiv_sq_eq`: second-moment identity for divergences of
  coordinate-adapted finitely supported processes.

## References

* N. Privault (2008), *Stochastic Analysis in Discrete and Continuous Settings*, Springer
  Lecture Notes in Mathematics 1982, Ch. 1, doi:10.1007/978-3-642-02380-4.
* P. Eichelsbacher, B. Rednoß, C. Thäle, and G. Zheng (2023), *Ann. Inst. H. Poincaré Probab.
  Stat.* 59(1), 271–302, doi:10.1214/21-AIHP1242.
-/

public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.Probability

/-! ### 1. Definitions, Coordinate Updates, and Almost-Everywhere Bounds -/

/-- Centered Rademacher coordinate increment `√(p k * (1 - p k)) * rademacherStdCoord p k x`,
equal almost everywhere under `rademacherSeqLaw p` to `(if x k = 1 then 1 else 0) - p k`. -/
def radCentered (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  Real.sqrt (p k * (1 - p k)) * rademacherStdCoord p k x

/-- `{0, 1}`-valued Rademacher coordinate polynomial `p k + radCentered p k x`, equal almost
everywhere under `rademacherSeqLaw p` to `if x k = 1 then 1 else 0`. -/
def radZeroOne (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  p k + radCentered p k x

/-- Multilinear Walsh chaos monomial `∏ k ∈ T, radCentered p k x` indexed by `T : Finset ℕ`. -/
def radWalshProd (p : ℕ → ℝ) (T : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∏ k ∈ T, radCentered p k x

/-- Pointwise evaluation of `PaperLib.Probability.radCentered`. -/
theorem radCentered_apply (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) :
    radCentered p k x = Real.sqrt (p k * (1 - p k)) * rademacherStdCoord p k x := by rfl

/-- Pointwise evaluation of `PaperLib.Probability.radZeroOne`. -/
theorem radZeroOne_apply (p : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) :
    radZeroOne p k x = p k + radCentered p k x := by rfl

/-- Pointwise evaluation of `PaperLib.Probability.radWalshProd`. -/
theorem radWalshProd_apply (p : ℕ → ℝ) (T : Finset ℕ) (x : ℕ → ℝ) :
    radWalshProd p T x = ∏ k ∈ T, radCentered p k x := by rfl

private lemma radCentered_eq_one_sub_of_eq_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1)
    {x : ℕ → ℝ} (hx : x k = 1) : radCentered p k x = 1 - p k := by
  have hpos : 0 < p k * (1 - p k) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [radCentered, rademacherStdCoord_apply, hx, show (1 - p k) * p k = p k * (1 - p k) from
    mul_comm _ _]
  field_simp [hne]; ring

private lemma radCentered_eq_neg_of_eq_neg_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1)
    {x : ℕ → ℝ} (hx : x k = -1) : radCentered p k x = -p k := by
  have hpos : 0 < p k * (1 - p k) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [radCentered, rademacherStdCoord_apply, hx, show (1 - p k) * p k = p k * (1 - p k) from
    mul_comm _ _]
  field_simp [hne]; ring

/-- Updating coordinate `k` to `1` evaluates `radCentered p k` to `1 - p k`. -/
theorem radCentered_update_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1) (x : ℕ → ℝ) :
    radCentered p k (Function.update x k 1) = 1 - p k :=
  radCentered_eq_one_sub_of_eq_one hp (Function.update_self k 1 x)

/-- Updating coordinate `k` to `-1` evaluates `radCentered p k` to `-p k`. -/
theorem radCentered_update_neg_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1) (x : ℕ → ℝ) :
    radCentered p k (Function.update x k (-1)) = -p k :=
  radCentered_eq_neg_of_eq_neg_one hp (Function.update_self k (-1) x)

/-- Updating a distinct coordinate `j ≠ k` leaves `radCentered p k` unchanged. -/
theorem radCentered_update_ne (p : ℕ → ℝ) {k j : ℕ} (h : k ≠ j) (x : ℕ → ℝ) (c : ℝ) :
    radCentered p k (Function.update x j c) = radCentered p k x := by
  rw [radCentered, radCentered, rademacherStdCoord_update_ne p h]

/-- Updating coordinate `k` to `1` evaluates `radZeroOne p k` to `1`. -/
theorem radZeroOne_update_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1) (x : ℕ → ℝ) :
    radZeroOne p k (Function.update x k 1) = 1 := by
  rw [radZeroOne, radCentered_update_one hp x]; ring

/-- Updating coordinate `k` to `-1` evaluates `radZeroOne p k` to `0`. -/
theorem radZeroOne_update_neg_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1) (x : ℕ → ℝ) :
    radZeroOne p k (Function.update x k (-1)) = 0 := by
  rw [radZeroOne, radCentered_update_neg_one hp x]; ring

/-- Updating a distinct coordinate `j ≠ k` leaves `radZeroOne p k` unchanged. -/
theorem radZeroOne_update_ne (p : ℕ → ℝ) {k j : ℕ} (h : k ≠ j) (x : ℕ → ℝ) (c : ℝ) :
    radZeroOne p k (Function.update x j c) = radZeroOne p k x := by
  rw [radZeroOne, radZeroOne, radCentered_update_ne p h]

/-- On `{1, -1}` at coordinate `k`, `radZeroOne p k x` equals `if x k = 1 then 1 else 0`. -/
theorem radZeroOne_eq_ite {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1) {x : ℕ → ℝ}
    (hx : x k = 1 ∨ x k = -1) : radZeroOne p k x = if x k = 1 then 1 else 0 := by
  rcases hx with h1 | hm1
  · rw [radZeroOne, radCentered_eq_one_sub_of_eq_one hp h1]; simp only [h1, ↓reduceIte]; ring
  · rw [radZeroOne, radCentered_eq_neg_of_eq_neg_one hp hm1,
      ite_eq_right_iff.mpr (by intro h; linarith)]; ring

/-- On `{1, -1}` at coordinate `k`, `|radCentered p k x| ≤ 1`. -/
theorem abs_radCentered_le_one {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1) {x : ℕ → ℝ}
    (hx : x k = 1 ∨ x k = -1) : |radCentered p k x| ≤ 1 := by
  rcases hx with h1 | hm1
  · rw [radCentered_eq_one_sub_of_eq_one hp h1, abs_of_pos (sub_pos.mpr hp.2)]
    linarith [hp.1]
  · rw [radCentered_eq_neg_of_eq_neg_one hp hm1, abs_neg, abs_of_pos hp.1]
    exact hp.2.le

/-- Almost everywhere under `rademacherSeqLaw p`, `|radCentered p k x| ≤ 1`. -/
theorem abs_radCentered_le_one_ae {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) :
    ∀ᵐ x ∂(rademacherSeqLaw p), |radCentered p k x| ≤ 1 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k] with x hx
  exact abs_radCentered_le_one (hp k) hx

/-- Almost everywhere under `rademacherSeqLaw p`, `|radWalshProd p T x| ≤ 1`. -/
theorem abs_radWalshProd_le_one_ae {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (T : Finset ℕ) :
    ∀ᵐ x ∂(rademacherSeqLaw p), |radWalshProd p T x| ≤ 1 := by
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ, |radCentered p k x| ≤ 1 :=
    ae_all_iff.mpr fun k ↦ abs_radCentered_le_one_ae hp k
  filter_upwards [hall] with x hx
  rw [radWalshProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ hx k

/-- Almost everywhere under `rademacherSeqLaw p`,
`radZeroOne p k` equals `if x k = 1 then 1 else 0`. -/
theorem radZeroOne_ae_eq_ite {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) :
    radZeroOne p k =ᵐ[rademacherSeqLaw p] fun x ↦ if x k = 1 then 1 else 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc k] with x hx
  exact radZeroOne_eq_ite (hp k) hx

/-! ### 2. Measurability, `L^q` Membership, and Walsh Combinatorics -/

/-- `radCentered p k` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_radCentered (p : ℕ → ℝ) (k : ℕ) : Measurable (radCentered p k) := by
  unfold radCentered; fun_prop

/-- `radZeroOne p k` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_radZeroOne (p : ℕ → ℝ) (k : ℕ) : Measurable (radZeroOne p k) := by
  unfold radZeroOne; fun_prop

/-- `radWalshProd p T` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_radWalshProd (p : ℕ → ℝ) (T : Finset ℕ) : Measurable (radWalshProd p T) := by
  unfold radWalshProd; fun_prop

/-- `radCentered p k` belongs to `L^q(rademacherSeqLaw p)` for every `q : ℝ≥0∞`. -/
theorem memLp_radCentered {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) (q : ℝ≥0∞) :
    MemLp (radCentered p k) q (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  refine MemLp.of_bound (measurable_radCentered p k).aestronglyMeasurable 1 ?_
  filter_upwards [abs_radCentered_le_one_ae hp k] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- `radZeroOne p k` belongs to `L^q(rademacherSeqLaw p)` for every `q : ℝ≥0∞`. -/
theorem memLp_radZeroOne {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) (q : ℝ≥0∞) :
    MemLp (radZeroOne p k) q (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  exact (memLp_const (p k)).add (memLp_radCentered hp k q)

/-- `radWalshProd p T` belongs to `L^q(rademacherSeqLaw p)` for every `q : ℝ≥0∞`. -/
theorem memLp_radWalshProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (T : Finset ℕ) (q : ℝ≥0∞) :
    MemLp (radWalshProd p T) q (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  refine MemLp.of_bound (measurable_radWalshProd p T).aestronglyMeasurable 1 ?_
  filter_upwards [abs_radWalshProd_le_one_ae hp T] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- The empty Walsh product evaluates identically to `1`. -/
@[simp]
theorem radWalshProd_empty (p : ℕ → ℝ) (x : ℕ → ℝ) : radWalshProd p ∅ x = 1 := by
  simp [radWalshProd]

/-- Inserting a fresh index `a ∉ T` multiplies `radWalshProd p T` by `radCentered p a`. -/
theorem radWalshProd_insert (p : ℕ → ℝ) {a : ℕ} {T : Finset ℕ} (ha : a ∉ T) (x : ℕ → ℝ) :
    radWalshProd p (insert a T) x = radCentered p a x * radWalshProd p T x := by
  simp [radWalshProd, Finset.prod_insert ha]

/-- Updating a coordinate `k ∉ T` leaves `radWalshProd p T` unchanged. -/
theorem radWalshProd_update_of_notMem (p : ℕ → ℝ) {k : ℕ} {T : Finset ℕ} (hk : k ∉ T)
    (x : ℕ → ℝ) (c : ℝ) : radWalshProd p T (Function.update x k c) = radWalshProd p T x :=
  Finset.prod_congr rfl fun j hj ↦ radCentered_update_ne p (fun h ↦ hk (by subst h; exact hj)) x c

/-- Updating a coordinate `k ∈ T` to `1` factors out `1 - p k` from `radWalshProd p T`. -/
theorem radWalshProd_update_one_of_mem {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1)
    {T : Finset ℕ} (hk : k ∈ T) (x : ℕ → ℝ) :
    radWalshProd p T (Function.update x k 1) = (1 - p k) * radWalshProd p (T.erase k) x := by
  rw [radWalshProd, ← Finset.mul_prod_erase T _ hk, radCentered_update_one hp x]
  exact congrArg ((1 - p k) * ·)
    (radWalshProd_update_of_notMem p (Finset.notMem_erase k T) x 1)

/-- Updating a coordinate `k ∈ T` to `-1` factors out `-p k` from `radWalshProd p T`. -/
theorem radWalshProd_update_neg_one_of_mem {p : ℕ → ℝ} {k : ℕ} (hp : p k ∈ Set.Ioo 0 1)
    {T : Finset ℕ} (hk : k ∈ T) (x : ℕ → ℝ) :
    radWalshProd p T (Function.update x k (-1)) = (-p k) * radWalshProd p (T.erase k) x := by
  rw [radWalshProd, ← Finset.mul_prod_erase T _ hk, radCentered_update_neg_one hp x]
  exact congrArg ((-p k) * ·)
    (radWalshProd_update_of_notMem p (Finset.notMem_erase k T) x (-1))

/-- Multilinear Walsh expansion of a finite product of `{0, 1}` coordinate indicators. -/
theorem prod_radZeroOne_eq_sum (p : ℕ → ℝ) (S : Finset ℕ) (x : ℕ → ℝ) :
    ∏ k ∈ S, radZeroOne p k x = ∑ T ∈ S.powerset, (∏ k ∈ S \ T, p k) * radWalshProd p T x := by
  have hrad : (∏ k ∈ S, radZeroOne p k x) = ∏ k ∈ S, (radCentered p k x + p k) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [radZeroOne, add_comm]
  rw [hrad, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [mul_comm, radWalshProd]

/-- On `{1, -1}^S`, `∏ k ∈ S, radZeroOne p k x` equals the all-ones indicator. -/
theorem prod_radZeroOne_eq_ite {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (S : Finset ℕ)
    {x : ℕ → ℝ} (hx : ∀ k ∈ S, x k = 1 ∨ x k = -1) :
    ∏ k ∈ S, radZeroOne p k x = if ∀ k ∈ S, x k = 1 then 1 else 0 := by
  by_cases hall : ∀ k ∈ S, x k = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
    exact Finset.prod_eq_one fun k hk ↦ by
      rw [radZeroOne_eq_ite (hp k) (hx k hk)]
      simp only [hall k hk, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
    push Not at hall
    rcases hall with ⟨k, hk, hne⟩
    refine Finset.prod_eq_zero hk ?_
    rw [radZeroOne_eq_ite (hp k) (hx k hk)]
    simp only [hne, ↓reduceIte]

/-! ### 3. Malliavin Gradients, Expectations, Orthogonality, and `L⁻¹` -/

/-- Exact discrete Malliavin gradient of a Walsh chaos monomial `radWalshProd p T`. -/
theorem rademacherGrad_radWalshProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    (T : Finset ℕ) (x : ℕ → ℝ) :
    rademacherGrad p k (radWalshProd p T) x =
      if k ∈ T then Real.sqrt (p k * (1 - p k)) * radWalshProd p (T.erase k) x else 0 := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  by_cases hk : k ∈ T
  · simp only [hk, ↓reduceIte, radWalshProd_update_one_of_mem (hp k) hk x,
      radWalshProd_update_neg_one_of_mem (hp k) hk x]
    ring
  · simp only [hk, ↓reduceIte, radWalshProd_update_of_notMem p hk x 1,
      radWalshProd_update_of_notMem p hk x (-1), sub_self, mul_zero]

/-- Centered Rademacher increments have mean zero under `rademacherSeqLaw p`. -/
theorem integral_radCentered_eq_zero {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) :
    ∫ x, radCentered p k x ∂(rademacherSeqLaw p) = 0 := by
  simp_rw [radCentered]
  rw [integral_const_mul, integral_rademacherStdCoord_eq_zero hp k, mul_zero]

/-- Centered Rademacher increments have variance `p k * (1 - p k)` under `rademacherSeqLaw p`. -/
theorem integral_radCentered_sq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) :
    ∫ x, (radCentered p k x) ^ 2 ∂(rademacherSeqLaw p) = p k * (1 - p k) := by
  have hsq : (fun x ↦ (radCentered p k x) ^ 2) =
      fun x ↦ (p k * (1 - p k)) * (rademacherStdCoord p k x) ^ 2 := by
    ext x
    rw [radCentered, mul_pow, Real.sq_sqrt (mul_nonneg (hp k).1.le (sub_nonneg.mpr (hp k).2.le))]
  rw [hsq, integral_const_mul, integral_rademacherStdCoord_sq_eq_one hp k, mul_one]

/-- Expectation of a Walsh chaos monomial: `1` for `T = ∅` and `0` otherwise. -/
theorem integral_radWalshProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (T : Finset ℕ) :
    ∫ x, radWalshProd p T x ∂(rademacherSeqLaw p) = if T = ∅ then 1 else 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  by_cases hT : T = ∅
  · subst hT; simp [probReal_univ]
  · simp only [hT, ↓reduceIte]
    rcases Finset.nonempty_iff_ne_empty.mpr hT with ⟨k, hk⟩
    rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k
      ((memLp_radWalshProd hp T 1).integrable le_rfl)]
    simp_rw [radWalshProd_update_one_of_mem (hp k) hk, radWalshProd_update_neg_one_of_mem (hp k) hk]
    rw [integral_const_mul, integral_const_mul]; ring

private lemma integral_radWalshProd_mul_radWalshProd_of_mem_notMem {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {A B : Finset ℕ} {a : ℕ} (haA : a ∈ A) (haB : a ∉ B) :
    ∫ x, radWalshProd p A x * radWalshProd p B x ∂(rademacherSeqLaw p) = 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hint : Integrable (fun x ↦ radWalshProd p A x * radWalshProd p B x) (rademacherSeqLaw p) :=
    (memLp_radWalshProd hp A 2).integrable_mul (memLp_radWalshProd hp B 2)
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc a hint]
  simp_rw [radWalshProd_update_one_of_mem (hp a) haA,
    radWalshProd_update_neg_one_of_mem (hp a) haA, radWalshProd_update_of_notMem p haB, mul_assoc]
  rw [integral_const_mul, integral_const_mul]; ring

private lemma integral_radWalshProd_mul_self {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (A : Finset ℕ) :
    ∫ x, radWalshProd p A x * radWalshProd p A x ∂(rademacherSeqLaw p) =
      ∏ k ∈ A, p k * (1 - p k) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  induction A using Finset.induction_on with
  | empty => simp [probReal_univ]
  | insert a s ha ih =>
    have ha_in : a ∈ insert a s := Finset.mem_insert_self a s
    have her : (insert a s).erase a = s := Finset.erase_insert ha
    have hint : Integrable (fun x ↦ radWalshProd p (insert a s) x * radWalshProd p (insert a s) x)
        (rademacherSeqLaw p) :=
      (memLp_radWalshProd hp _ 2).integrable_mul (memLp_radWalshProd hp _ 2)
    rw [integral_rademacherSeqMeasure_eq_add_update hpIcc a hint]
    simp_rw [radWalshProd_update_one_of_mem (hp a) ha_in,
      radWalshProd_update_neg_one_of_mem (hp a) ha_in, her,
      show ∀ c d : ℝ, (c * d) * (c * d) = (c * c) * (d * d) from fun _ _ ↦ by ring]
    rw [integral_const_mul, integral_const_mul, ih, Finset.prod_insert ha]
    ring

/-- Exact `L²(rademacherSeqLaw p)` orthogonality of Walsh chaos monomials. -/
theorem integral_radWalshProd_mul_radWalshProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (A B : Finset ℕ) :
    ∫ x, radWalshProd p A x * radWalshProd p B x ∂(rademacherSeqLaw p) =
      if A = B then ∏ k ∈ A, p k * (1 - p k) else 0 := by
  by_cases hAB : A = B
  · subst hAB; simp only [↓reduceIte]; exact integral_radWalshProd_mul_self hp A
  · simp only [hAB, ↓reduceIte]
    by_cases hsub : A ⊆ B
    · have hss : ¬B ⊆ A := fun hba ↦ hAB (Finset.Subset.antisymm hsub hba)
      rcases Finset.not_subset.mp hss with ⟨a, haB, haA⟩
      have hcomm : (fun x ↦ radWalshProd p A x * radWalshProd p B x) =
          fun x ↦ radWalshProd p B x * radWalshProd p A x := funext fun x ↦ mul_comm _ _
      rw [hcomm]
      exact integral_radWalshProd_mul_radWalshProd_of_mem_notMem hp haB haA
    · rcases Finset.not_subset.mp hsub with ⟨a, haA, haB⟩
      exact integral_radWalshProd_mul_radWalshProd_of_mem_notMem hp haA haB

/-- Every Walsh chaos monomial belongs to `InRademacherSobolev p`. -/
theorem inRademacherSobolev_radWalshProd {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (T : Finset ℕ) : InRademacherSobolev p (radWalshProd p T) := by
  refine (inRademacherSobolev_iff p (radWalshProd p T)).mpr
    ⟨memLp_radWalshProd hp T 2, summable_of_ne_finset_zero (s := T) fun k hk ↦ ?_⟩
  have hzero : (fun x ↦ (rademacherGrad p k (radWalshProd p T) x) ^ 2) = fun _ ↦ 0 := by
    ext x
    rw [rademacherGrad_radWalshProd hp k T x]
    simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hzero, integral_zero]

/-- Exact pseudo-inverse Ornstein–Uhlenbeck action on a nonempty Walsh chaos monomial:
`L⁻¹(radWalshProd p T) =ᵐ[rademacherSeqLaw p] -(#T)⁻¹ * radWalshProd p T`. -/
theorem rademacherPseudoInvOU_radWalshProd_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {T : Finset ℕ} (hT : T.Nonempty) :
    rademacherPseudoInvOU p (radWalshProd p T) =ᵐ[rademacherSeqLaw p]
      fun x ↦ -((T.card : ℝ)⁻¹) * radWalshProd p T x := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  have hF_mem : MemLp (radWalshProd p T) 2 μ := memLp_radWalshProd hp T 2
  have hF_mean : ∫ x, radWalshProd p T x ∂μ = 0 := by
    rw [integral_radWalshProd hp T]
    simp only [hT.ne_empty, ↓reduceIte]
  let c : ℝ := -((T.card : ℝ)⁻¹)
  let H : (ℕ → ℝ) → ℝ := fun x ↦ c * radWalshProd p T x
  have hH_sob : InRademacherSobolev p H := (inRademacherSobolev_radWalshProd hp T).const_mul c
  have hH_mean : ∫ x, H x ∂μ = 0 := by rw [integral_const_mul, hF_mean, mul_zero]
  refine rademacherPseudoInvOU_ae_eq_of_duality hp hF_mem hF_mean hH_sob hH_mean fun G hG ↦ ?_
  have hG_mem : MemLp G 2 μ := ((inRademacherSobolev_iff p G).mp hG).1
  have htsum : ∑' k : ℕ, ∫ x, rademacherGrad p k G x * (-rademacherGrad p k H x) ∂μ =
      ∑ k ∈ T, ∫ x, rademacherGrad p k G x * (-rademacherGrad p k H x) ∂μ := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hzero : (fun x ↦ rademacherGrad p k G x * (-rademacherGrad p k H x)) = 0 := by
      ext x
      rw [show rademacherGrad p k H x = c * rademacherGrad p k (radWalshProd p T) x from
        rademacherGrad_const_mul p k c _ x, rademacherGrad_radWalshProd hp k T x]
      simp only [hk, ↓reduceIte, mul_zero, neg_zero]
      rfl
    rw [hzero]; simp
  have hcoord {k : ℕ} (hk : k ∈ T) :
      ∫ x, rademacherGrad p k G x *
          (Real.sqrt (p k * (1 - p k)) * radWalshProd p (T.erase k) x) ∂μ =
        ∫ x, G x * radWalshProd p T x ∂μ := by
    have hint : Integrable (fun x ↦ G x * radWalshProd p T x) μ := hG_mem.integrable_mul hF_mem
    have hpos : Integrable (fun x ↦ p k * (1 - p k) *
        (rademacherFlipPos k G x * radWalshProd p (T.erase k) x)) μ :=
      ((memLp_rademacherFlipPos hp k hG_mem).integrable_mul
        (memLp_radWalshProd hp (T.erase k) 2)).const_mul _
    have hneg : Integrable (fun x ↦ (1 - p k) * (-p k) *
        (rademacherFlipNeg k G x * radWalshProd p (T.erase k) x)) μ :=
      ((memLp_rademacherFlipNeg hp k hG_mem).integrable_mul
        (memLp_radWalshProd hp (T.erase k) 2)).const_mul _
    rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
    simp_rw [← rademacherFlipPos_apply k G, ← rademacherFlipNeg_apply k G,
      radWalshProd_update_one_of_mem (hp k) hk, radWalshProd_update_neg_one_of_mem (hp k) hk]
    have h1 : (fun x ↦ rademacherFlipPos k G x * ((1 - p k) * radWalshProd p (T.erase k) x)) =
        fun x ↦ (1 - p k) * (rademacherFlipPos k G x * radWalshProd p (T.erase k) x) :=
      funext fun _ ↦ by ring
    have h2 : (fun x ↦ rademacherFlipNeg k G x * ((-p k) * radWalshProd p (T.erase k) x)) =
        fun x ↦ (-p k) * (rademacherFlipNeg k G x * radWalshProd p (T.erase k) x) :=
      funext fun _ ↦ by ring
    rw [h1, h2, integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul, ← integral_add hpos hneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [rademacherGrad_apply]
    have hsq : Real.sqrt (p k * (1 - p k)) * Real.sqrt (p k * (1 - p k)) = p k * (1 - p k) :=
      Real.mul_self_sqrt (mul_nonneg (hp k).1.le (sub_nonneg.mpr (hp k).2.le))
    calc Real.sqrt (p k * (1 - p k)) * (rademacherFlipPos k G x - rademacherFlipNeg k G x) *
          (Real.sqrt (p k * (1 - p k)) * radWalshProd p (T.erase k) x)
        = (Real.sqrt (p k * (1 - p k)) * Real.sqrt (p k * (1 - p k))) *
            (rademacherFlipPos k G x - rademacherFlipNeg k G x) * radWalshProd p (T.erase k) x := by
          ring
      _ = p k * (1 - p k) * (rademacherFlipPos k G x - rademacherFlipNeg k G x) *
            radWalshProd p (T.erase k) x := by rw [hsq]
      _ = p k * (1 - p k) * (rademacherFlipPos k G x * radWalshProd p (T.erase k) x) +
            (1 - p k) * (-p k) * (rademacherFlipNeg k G x * radWalshProd p (T.erase k) x) := by
          ring
  rw [htsum]
  have hsum_term : ∑ k ∈ T, ∫ x, rademacherGrad p k G x * (-rademacherGrad p k H x) ∂μ =
      ∑ k ∈ T, (T.card : ℝ)⁻¹ * ∫ x, G x * radWalshProd p T x ∂μ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have heq : (fun x ↦ rademacherGrad p k G x * (-rademacherGrad p k H x)) =
        fun x ↦ (T.card : ℝ)⁻¹ * (rademacherGrad p k G x *
          (Real.sqrt (p k * (1 - p k)) * radWalshProd p (T.erase k) x)) := by
      ext x
      rw [show rademacherGrad p k H x = c * rademacherGrad p k (radWalshProd p T) x from
        rademacherGrad_const_mul p k c _ x, rademacherGrad_radWalshProd hp k T x]
      simp only [c, hk, ↓reduceIte]; ring
    rw [heq, integral_const_mul, hcoord hk]
  rw [hsum_term, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hT.card_pos.ne'), one_mul]

/-- Almost-everywhere congruence of `rademacherPseudoInvOU` for centered `L²` observables. -/
theorem rademacherPseudoInvOU_congr_ae_of_integral_eq_zero {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F G : (ℕ → ℝ) → ℝ} (hFG : F =ᵐ[rademacherSeqLaw p] G)
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) :
    rademacherPseudoInvOU p F =ᵐ[rademacherSeqLaw p] rademacherPseudoInvOU p G := by
  have hG : MemLp G 2 (rademacherSeqLaw p) := hF.ae_eq hFG
  have hmeanG : ∫ x, G x ∂(rademacherSeqLaw p) = 0 := (integral_congr_ae hFG.symm).trans hmean
  refine (rademacherPseudoInvOU_ae_eq_of_duality hp hG hmeanG
    (inRademacherSobolev_rademacherPseudoInvOU hp hF)
    (integral_rademacherPseudoInvOU_eq_zero hp hF) fun H hH ↦ ?_).symm
  have hint_eq : ∫ x, H x * G x ∂(rademacherSeqLaw p) = ∫ x, H x * F x ∂(rademacherSeqLaw p) :=
    integral_congr_ae (hFG.symm.mono fun x hx ↦ congrArg (H x * ·) hx)
  exact hint_eq.trans (integral_mul_eq_tsum_rademacherPseudoInvOU hp hF hmean hH)

/-- Scalar multiplication linearity of `rademacherPseudoInvOU` for centered `L²` observables. -/
theorem rademacherPseudoInvOU_const_mul_ae_eq_of_integral_eq_zero {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (c : ℝ) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) :
    rademacherPseudoInvOU p (fun x ↦ c * F x) =ᵐ[rademacherSeqLaw p]
      fun x ↦ c * rademacherPseudoInvOU p F x := by
  have hcF : MemLp (fun x ↦ c * F x) 2 (rademacherSeqLaw p) := hF.const_mul c
  have hmean_c : ∫ x, c * F x ∂(rademacherSeqLaw p) = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hH_sob : InRademacherSobolev p (fun x ↦ c * rademacherPseudoInvOU p F x) :=
    (inRademacherSobolev_rademacherPseudoInvOU hp hF).const_mul c
  have hH_mean : ∫ x, c * rademacherPseudoInvOU p F x ∂(rademacherSeqLaw p) = 0 := by
    rw [integral_const_mul, integral_rademacherPseudoInvOU_eq_zero hp hF, mul_zero]
  refine rademacherPseudoInvOU_ae_eq_of_duality hp hcF hmean_c hH_sob hH_mean fun G hG ↦ ?_
  have hlhs : ∫ x, G x * (c * F x) ∂(rademacherSeqLaw p) =
      c * ∫ x, G x * F x ∂(rademacherSeqLaw p) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hlhs, integral_mul_eq_tsum_rademacherPseudoInvOU hp hF hmean hG, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hterm : (fun x ↦ rademacherGrad p k G x *
        (-rademacherGrad p k (fun y ↦ c * rademacherPseudoInvOU p F y) x)) =
      fun x ↦ c * (rademacherGrad p k G x * (-rademacherGrad p k (rademacherPseudoInvOU p F) x))
        := by
    ext x; rw [rademacherGrad_const_mul]; ring
  rw [hterm, integral_const_mul]

/-- Additivity of `rademacherPseudoInvOU` for centered `L²` observables. -/
theorem rademacherPseudoInvOU_add_ae_eq_of_integral_eq_zero {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F₁ F₂ : (ℕ → ℝ) → ℝ}
    (hF₁ : MemLp F₁ 2 (rademacherSeqLaw p)) (hmean₁ : ∫ x, F₁ x ∂(rademacherSeqLaw p) = 0)
    (hF₂ : MemLp F₂ 2 (rademacherSeqLaw p)) (hmean₂ : ∫ x, F₂ x ∂(rademacherSeqLaw p) = 0) :
    rademacherPseudoInvOU p (fun x ↦ F₁ x + F₂ x) =ᵐ[rademacherSeqLaw p]
      fun x ↦ rademacherPseudoInvOU p F₁ x + rademacherPseudoInvOU p F₂ x := by
  let μ := rademacherSeqLaw p
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  have hF : MemLp (fun x ↦ F₁ x + F₂ x) 2 μ := hF₁.add hF₂
  have hmean : ∫ x, (F₁ x + F₂ x) ∂μ = 0 := by
    rw [integral_add (hF₁.integrable one_le_two) (hF₂.integrable one_le_two), hmean₁, hmean₂,
      add_zero]
  have hL₁ := inRademacherSobolev_rademacherPseudoInvOU hp hF₁
  have hL₂ := inRademacherSobolev_rademacherPseudoInvOU hp hF₂
  have hL₁_mem : MemLp (rademacherPseudoInvOU p F₁) 2 μ := ((inRademacherSobolev_iff p _).mp hL₁).1
  have hL₂_mem : MemLp (rademacherPseudoInvOU p F₂) 2 μ := ((inRademacherSobolev_iff p _).mp hL₂).1
  have hH_sob : InRademacherSobolev p
      (fun x ↦ rademacherPseudoInvOU p F₁ x + rademacherPseudoInvOU p F₂ x) := hL₁.add hp hL₂
  have hH_mean : ∫ x, (rademacherPseudoInvOU p F₁ x + rademacherPseudoInvOU p F₂ x) ∂μ = 0 := by
    rw [integral_add (hL₁_mem.integrable one_le_two) (hL₂_mem.integrable one_le_two),
      integral_rademacherPseudoInvOU_eq_zero hp hF₁,
      integral_rademacherPseudoInvOU_eq_zero hp hF₂, add_zero]
  refine rademacherPseudoInvOU_ae_eq_of_duality hp hF hmean hH_sob hH_mean fun G hG ↦ ?_
  have hG_mem : MemLp G 2 μ := ((inRademacherSobolev_iff p G).mp hG).1
  have hlhs : ∫ x, G x * (F₁ x + F₂ x) ∂μ =
      (∫ x, G x * F₁ x ∂μ) + ∫ x, G x * F₂ x ∂μ := by
    simp_rw [mul_add]
    exact integral_add (hG_mem.integrable_mul hF₁) (hG_mem.integrable_mul hF₂)
  have hs1 := summable_integral_rademacherGrad_mul_neg_rademacherPseudoInvOU hp hF₁ hG
  have hs2 := summable_integral_rademacherGrad_mul_neg_rademacherPseudoInvOU hp hF₂ hG
  rw [hlhs, integral_mul_eq_tsum_rademacherPseudoInvOU hp hF₁ hmean₁ hG,
    integral_mul_eq_tsum_rademacherPseudoInvOU hp hF₂ hmean₂ hG, ← hs1.tsum_add hs2]
  refine tsum_congr fun k ↦ ?_
  have hi1 : Integrable (fun x ↦
      rademacherGrad p k G x * (-rademacherGrad p k (rademacherPseudoInvOU p F₁) x)) μ :=
    (memLp_rademacherGrad hp k hG_mem).integrable_mul (memLp_rademacherGrad hp k hL₁_mem).neg
  have hi2 : Integrable (fun x ↦
      rademacherGrad p k G x * (-rademacherGrad p k (rademacherPseudoInvOU p F₂) x)) μ :=
    (memLp_rademacherGrad hp k hG_mem).integrable_mul (memLp_rademacherGrad hp k hL₂_mem).neg
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [rademacherGrad_add]; ring

private lemma rademacherPseudoInvOU_zero_ae_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    rademacherPseudoInvOU p (fun _ ↦ 0) =ᵐ[rademacherSeqLaw p] fun _ ↦ 0 := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have _ := isProbabilityMeasure_rademacherSeqMeasure hpIcc
  refine rademacherPseudoInvOU_ae_eq_of_duality hp (memLp_const (0 : ℝ)) (by simp)
    (InRademacherSobolev.const hpIcc 0) (by simp) fun G _ ↦ ?_
  simp

/-- Finite-sum linearity of `rademacherPseudoInvOU` for centered `L²` observables. -/
theorem rademacherPseudoInvOU_sum_ae_eq_of_integral_eq_zero {ι : Type*} {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (s : Finset ι) (F : ι → (ℕ → ℝ) → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 (rademacherSeqLaw p))
    (hmean : ∀ i ∈ s, ∫ x, F i x ∂(rademacherSeqLaw p) = 0) :
    rademacherPseudoInvOU p (fun x ↦ ∑ i ∈ s, F i x) =ᵐ[rademacherSeqLaw p]
      fun x ↦ ∑ i ∈ s, rademacherPseudoInvOU p (F i) x := by
  classical
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  induction s using Finset.induction_on with
  | empty =>
    simpa [Finset.sum_empty] using rademacherPseudoInvOU_zero_ae_eq hp
  | insert a t ha ih =>
    have ha_mem : MemLp (F a) 2 (rademacherSeqLaw p) := hF a (Finset.mem_insert_self a t)
    have ha_mean : ∫ x, F a x ∂(rademacherSeqLaw p) = 0 := hmean a (Finset.mem_insert_self a t)
    have ht_mem : MemLp (fun x ↦ ∑ i ∈ t, F i x) 2 (rademacherSeqLaw p) :=
      MeasureTheory.memLp_finsetSum t fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have ht_mean : ∫ x, (∑ i ∈ t, F i x) ∂(rademacherSeqLaw p) = 0 := by
      rw [MeasureTheory.integral_finsetSum t fun i hi ↦
        (hF i (Finset.mem_insert_of_mem hi)).integrable one_le_two]
      exact Finset.sum_eq_zero fun i hi ↦ hmean i (Finset.mem_insert_of_mem hi)
    have hsum_step : (fun x ↦ ∑ i ∈ insert a t, F i x) =
        fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    have hadd := rademacherPseudoInvOU_add_ae_eq_of_integral_eq_zero hp ha_mem ha_mean ht_mem
      ht_mean
    have ih' := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hmean i (Finset.mem_insert_of_mem hi))
    rw [hsum_step]
    filter_upwards [hadd, ih'] with x h1 h2
    rw [h1, h2, Finset.sum_insert ha]

/-! ### 4. Stein-Weight Congruence, Factorization, and Divergence `L²` Identity -/

/-- Almost-everywhere congruence of `rademacherSteinWeight` on centered Sobolev observables. -/
theorem rademacherSteinWeight_congr_ae_of_integral_eq_zero {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F G : (ℕ → ℝ) → ℝ} (hFG : F =ᵐ[rademacherSeqLaw p] G)
    (hF : InRademacherSobolev p F) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) :
    rademacherSteinWeight p F =ᵐ[rademacherSeqLaw p] rademacherSteinWeight p G := by
  have hF_mem : MemLp F 2 (rademacherSeqLaw p) := ((inRademacherSobolev_iff p F).mp hF).1
  have hL := rademacherPseudoInvOU_congr_ae_of_integral_eq_zero hp hFG hF_mem hmean
  have hgradF : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ,
      rademacherGrad p k F x = rademacherGrad p k G x :=
    ae_all_iff.mpr fun k ↦ rademacherGrad_ae_eq hp k hFG
  have hgradL : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ,
      rademacherGrad p k (rademacherPseudoInvOU p F) x =
        rademacherGrad p k (rademacherPseudoInvOU p G) x :=
    ae_all_iff.mpr fun k ↦ rademacherGrad_ae_eq hp k hL
  filter_upwards [hgradF, hgradL] with x h1 h2
  rw [rademacherSteinWeight_apply, rademacherSteinWeight_apply]
  refine tsum_congr fun k ↦ ?_
  rw [h1 k, h2 k]

private lemma integrable_of_dependsOn_coord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {f : (ℕ → ℝ) → ℝ} {k : ℕ} (hf_meas : Measurable f)
    (hf_dep : ∀ x y, x k = y k → f x = f y) : Integrable f (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  let B : ℝ := max |f (fun _ ↦ 1)| |f (fun _ ↦ -1)|
  refine (MemLp.of_bound (p := ⊤) hf_meas.aestronglyMeasurable B ?_).integrable le_top
  filter_upwards [ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k] with x hx
  rw [Real.norm_eq_abs]
  rcases hx with h1 | hm1
  · rw [hf_dep x (fun _ ↦ 1) h1]; exact le_max_left _ _
  · rw [hf_dep x (fun _ ↦ -1) hm1]; exact le_max_right _ _

/-- Integrability of a finite product of measurable single-coordinate observables under
`rademacherSeqLaw p`. -/
theorem integrable_prod_of_dependsOn_coord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (S : Finset ℕ) {f : ℕ → (ℕ → ℝ) → ℝ} (hf_meas : ∀ k ∈ S, Measurable (f k))
    (hf_dep : ∀ k ∈ S, ∀ x y, x k = y k → f k x = f k y) :
    Integrable (fun x ↦ ∏ k ∈ S, f k x) (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  let M : ℕ → ℝ := fun k ↦ max |f k (fun _ ↦ 1)| |f k (fun _ ↦ -1)|
  have hm : Measurable (fun x ↦ ∏ k ∈ S, f k x) := Finset.measurable_prod S hf_meas
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ, x k = 1 ∨ x k = -1 :=
    ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k
  refine (MemLp.of_bound (p := ⊤) hm.aestronglyMeasurable (∏ k ∈ S, M k) ?_).integrable le_top
  filter_upwards [hall] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ ?_
  rcases hx k with h1 | hm1
  · rw [hf_dep k hk x (fun _ ↦ 1) h1]; exact le_max_left _ _
  · rw [hf_dep k hk x (fun _ ↦ -1) hm1]; exact le_max_right _ _

/-- Coordinatewise factorization of the expectation of a finite product of measurable
single-coordinate observables under `rademacherSeqLaw p`. -/
theorem integral_prod_of_dependsOn_coord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (S : Finset ℕ) {f : ℕ → (ℕ → ℝ) → ℝ} (hf_meas : ∀ k ∈ S, Measurable (f k))
    (hf_dep : ∀ k ∈ S, ∀ x y, x k = y k → f k x = f k y) :
    ∫ x, (∏ k ∈ S, f k x) ∂(rademacherSeqLaw p) = ∏ k ∈ S, ∫ x, f k x ∂(rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  induction S using Finset.induction_on with
  | empty => simp [probReal_univ]
  | insert a s ha ih =>
    have ha_meas : Measurable (f a) := hf_meas a (Finset.mem_insert_self a s)
    have ha_dep : ∀ x y, x a = y a → f a x = f a y := hf_dep a (Finset.mem_insert_self a s)
    have hs_meas : ∀ k ∈ s, Measurable (f k) := fun k hk ↦ hf_meas k (Finset.mem_insert_of_mem hk)
    have hs_dep : ∀ k ∈ s, ∀ x y, x k = y k → f k x = f k y :=
      fun k hk ↦ hf_dep k (Finset.mem_insert_of_mem hk)
    have hint_ins := integrable_prod_of_dependsOn_coord hp (insert a s) hf_meas hf_dep
    have hint_a := integrable_of_dependsOn_coord hp ha_meas ha_dep
    have hprod_eq : (fun x ↦ ∏ k ∈ insert a s, f k x) =
        fun x ↦ f a x * ∏ k ∈ s, f k x := by
      ext x; exact Finset.prod_insert ha
    have hup_s (c : ℝ) (x : ℕ → ℝ) :
        (∏ k ∈ s, f k (Function.update x a c)) = ∏ k ∈ s, f k x := by
      refine Finset.prod_congr rfl fun k hk ↦ hs_dep k hk _ _ ?_
      have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
      exact Function.update_of_ne hka c x
    have hup_a (c : ℝ) (x : ℕ → ℝ) : f a (Function.update x a c) = f a (fun _ ↦ c) :=
      ha_dep _ _ (Function.update_self a c x)
    rw [hprod_eq, integral_rademacherSeqMeasure_eq_add_update hp a (hprod_eq ▸ hint_ins)]
    simp_rw [hup_a, hup_s, integral_const_mul]
    have ha_int : ∫ x, f a x ∂(rademacherSeqLaw p) =
        p a * f a (fun _ ↦ 1) + (1 - p a) * f a (fun _ ↦ -1) := by
      rw [integral_rademacherSeqMeasure_eq_add_update hp a hint_a]
      simp_rw [hup_a, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [Finset.prod_insert ha, ha_int, ih hs_meas hs_dep]; ring

private lemma integrable_of_dependsOn_finset {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {S : Finset ℕ} {F : (ℕ → ℝ) → ℝ} (hF_meas : Measurable F)
    (hF_dep : ∀ x y, (∀ k ∈ S, x k = y k) → F x = F y) :
    Integrable F (rademacherSeqLaw p) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  let B : ℝ := ∑ T ∈ S.powerset, |F (fun k ↦ if k ∈ T then (1 : ℝ) else -1)|
  have hall : ∀ᵐ x ∂(rademacherSeqLaw p), ∀ k : ℕ, x k = 1 ∨ x k = -1 :=
    ae_all_iff.mpr fun k ↦ ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hp k
  refine (MemLp.of_bound (p := ⊤) hF_meas.aestronglyMeasurable B ?_).integrable le_top
  filter_upwards [hall] with x hx
  let T : Finset ℕ := S.filter (fun k ↦ x k = 1)
  have hT : T ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hFx : F x = F (fun k ↦ if k ∈ T then (1 : ℝ) else -1) := by
    refine hF_dep x _ fun k hk ↦ ?_
    by_cases hkT : k ∈ T
    · simp only [hkT, ↓reduceIte]; exact (Finset.mem_filter.mp hkT).2
    · simp only [hkT, ↓reduceIte]
      rcases hx k with h1 | hm1
      · exfalso; exact hkT (Finset.mem_filter.mpr ⟨hk, h1⟩)
      · exact hm1
  rw [Real.norm_eq_abs, hFx]
  exact Finset.single_le_sum (f := fun U ↦ |F (fun k ↦ if k ∈ U then (1 : ℝ) else -1)|)
    (fun _ _ ↦ abs_nonneg _) hT

/-- Expectation factorization for measurable observables depending on disjoint finite sets of
coordinates under `rademacherSeqLaw p`. -/
theorem integral_mul_eq_mul_integral_of_disjoint_dependsOn {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    {F G : (ℕ → ℝ) → ℝ} (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_dep : ∀ x y, (∀ k ∈ S₁, x k = y k) → F x = F y)
    (hG_dep : ∀ x y, (∀ k ∈ S₂, x k = y k) → G x = G y) :
    ∫ x, F x * G x ∂(rademacherSeqLaw p) =
      (∫ x, F x ∂(rademacherSeqLaw p)) * (∫ x, G x ∂(rademacherSeqLaw p)) := by
  have _ := isProbabilityMeasure_rademacherSeqMeasure hp
  have hintG : Integrable G (rademacherSeqLaw p) := integrable_of_dependsOn_finset hp hG_meas hG_dep
  induction S₁ using Finset.induction_on generalizing F with
  | empty =>
    have hconst : F = fun _ ↦ F 0 := funext fun x ↦ hF_dep x 0 fun _ hk ↦ (notMem_empty _ hk).elim
    rw [hconst, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  | insert a s ha ih =>
    have ha_nmem : a ∉ S₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have hdisj_s : Disjoint s S₂ := Finset.disjoint_left.mpr fun k hk ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hk)
    have hG_up (c : ℝ) (x : ℕ → ℝ) : G (Function.update x a c) = G x :=
      hG_dep _ _ fun k hk ↦ Function.update_of_ne (fun h ↦ ha_nmem (by subst h; exact hk)) c x
    have hintF : Integrable F (rademacherSeqLaw p) :=
      integrable_of_dependsOn_finset hp hF_meas hF_dep
    have hintFG : Integrable (fun x ↦ F x * G x) (rademacherSeqLaw p) :=
      integrable_of_dependsOn_finset (S := insert a s ∪ S₂) hp (hF_meas.mul hG_meas)
        fun x y hxy ↦ by
          rw [hF_dep x y fun k hk ↦ hxy k (Finset.mem_union_left _ hk),
            hG_dep x y fun k hk ↦ hxy k (Finset.mem_union_right _ hk)]
    have hstep (c : ℝ) :
        ∫ x, F (Function.update x a c) * G x ∂(rademacherSeqLaw p) =
          (∫ x, F (Function.update x a c) ∂(rademacherSeqLaw p)) *
            (∫ x, G x ∂(rademacherSeqLaw p)) := by
      refine ih hdisj_s (hF_meas.comp (measurable_pi_iff.mpr fun i ↦ by
        by_cases hi : i = a
        · subst hi; simp only [Function.update_self]; exact measurable_const
        · simp only [Function.update_of_ne hi]; exact measurable_pi_apply i)) fun x y hxy ↦ ?_
      refine hF_dep _ _ fun k hk ↦ ?_
      rcases Finset.mem_insert.mp hk with rfl | hks
      · simp
      · have hka : k ≠ a := fun h ↦ ha (h ▸ hks)
        simp [hka, hxy k hks]
    rw [integral_rademacherSeqMeasure_eq_add_update hp a hintFG]
    simp_rw [hG_up, hstep]
    rw [integral_rademacherSeqMeasure_eq_add_update hp a hintF]; ring

private lemma ae_abs_rademacherStdCoord_le {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ) :
    ∀ᵐ x ∂(rademacherSeqLaw p),
      |rademacherStdCoord p k x| ≤ (Real.sqrt (p k * (1 - p k)))⁻¹ := by
  have hpos : 0 < Real.sqrt (p k * (1 - p k)) :=
    Real.sqrt_pos.mpr (mul_pos (hp k).1 (sub_pos.mpr (hp k).2))
  filter_upwards [abs_radCentered_le_one_ae hp k] with x hx
  have heq : rademacherStdCoord p k x = (Real.sqrt (p k * (1 - p k)))⁻¹ * radCentered p k x := by
    rw [radCentered, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hpos.le)).trans_eq (mul_one _)

private lemma memLp_mul_rademacherStdCoord {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (k : ℕ)
    {v : (ℕ → ℝ) → ℝ} (hv : MemLp v 2 (rademacherSeqLaw p)) :
    MemLp (fun x ↦ v x * rademacherStdCoord p k x) 2 (rademacherSeqLaw p) := by
  refine MemLp.of_le_mul (c := (Real.sqrt (p k * (1 - p k)))⁻¹) hv
    (hv.aestronglyMeasurable.mul (measurable_rademacherStdCoord p k).aestronglyMeasurable) ?_
  filter_upwards [ae_abs_rademacherStdCoord_le hp k] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma integral_adapted_mul_stdCoord_sq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (k : ℕ) {v : (ℕ → ℝ) → ℝ} (hv : MemLp v 2 (rademacherSeqLaw p))
    (hadapt : ∀ x c, v (Function.update x k c) = v x) :
    ∫ x, (v x * rademacherStdCoord p k x) * (v x * rademacherStdCoord p k x)
        ∂(rademacherSeqLaw p) =
      ∫ x, (v x) ^ 2 ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hvY := memLp_mul_rademacherStdCoord hp k hv
  have hint : Integrable (fun x ↦
      (v x * rademacherStdCoord p k x) * (v x * rademacherStdCoord p k x)) μ :=
    hvY.integrable_mul hvY
  rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint]
  let c1 : ℝ := (1 - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))
  let c2 : ℝ := (-1 - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))
  have hup (c : ℝ) (y : ℝ) (hc : rademacherStdCoord p k (Function.update (0 : ℕ → ℝ) k c) = y) :
      (fun x ↦ (v (Function.update x k c) * rademacherStdCoord p k (Function.update x k c)) *
          (v (Function.update x k c) * rademacherStdCoord p k (Function.update x k c))) =
        fun x ↦ y ^ 2 * (v x) ^ 2 := by
    ext x
    rw [hadapt x c]
    have hY : rademacherStdCoord p k (Function.update x k c) = y := by
      rw [← hc]; simp [rademacherStdCoord_apply]
    rw [hY]; ring
  have hc1 : rademacherStdCoord p k (Function.update (0 : ℕ → ℝ) k 1) = c1 := by
    simp [rademacherStdCoord_apply, c1]
  have hc2 : rademacherStdCoord p k (Function.update (0 : ℕ → ℝ) k (-1)) = c2 := by
    simp [rademacherStdCoord_apply, c2]
  rw [hup 1 c1 hc1, hup (-1) c2 hc2, integral_const_mul, integral_const_mul]
  have hpos : 0 < (1 - p k) * p k := mul_pos (sub_pos.mpr (hp k).2) (hp k).1
  have hsq : (2 * Real.sqrt ((1 - p k) * p k)) ^ 2 = 4 * ((1 - p k) * p k) := by
    rw [mul_pow, Real.sq_sqrt hpos.le]; ring
  have hcoeff : p k * c1 ^ 2 + (1 - p k) * c2 ^ 2 = 1 := by
    dsimp only [c1, c2]
    rw [div_pow, div_pow, hsq, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (div_eq_one_iff_eq (mul_pos (by norm_num) hpos).ne').mpr (by ring)
  calc p k * (c1 ^ 2 * ∫ x, (v x) ^ 2 ∂μ) + (1 - p k) * (c2 ^ 2 * ∫ x, (v x) ^ 2 ∂μ)
      = (p k * c1 ^ 2 + (1 - p k) * c2 ^ 2) * ∫ x, (v x) ^ 2 ∂μ := by ring
    _ = ∫ x, (v x) ^ 2 ∂μ := by rw [hcoeff, one_mul]

private lemma integral_adapted_mul_stdCoord_offdiag {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {k l : ℕ} (hkl : k ≠ l) {v w : (ℕ → ℝ) → ℝ}
    (hv : MemLp v 2 (rademacherSeqLaw p)) (hw : MemLp w 2 (rademacherSeqLaw p))
    (hv_adapt : ∀ x c, v (Function.update x k c) = v x)
    (hw_adapt : ∀ x c, w (Function.update x l c) = w x) :
    ∫ x, (v x * rademacherStdCoord p k x) * (w x * rademacherStdCoord p l x)
        ∂(rademacherSeqLaw p) =
      ∫ x, rademacherGrad p l v x * rademacherGrad p k w x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hvY := memLp_mul_rademacherStdCoord hp l hv
  have hv_k := memLp_mul_rademacherStdCoord hp k hv
  have hw_l := memLp_mul_rademacherStdCoord hp l hw
  have h1 : ∫ x, (v x * rademacherStdCoord p k x) * (w x * rademacherStdCoord p l x) ∂μ =
      ∫ x, (v x * rademacherStdCoord p l x) * rademacherGrad p k w x ∂μ := by
    have hint0 : Integrable
        (fun x ↦ (v x * rademacherStdCoord p k x) * (w x * rademacherStdCoord p l x)) μ :=
      hv_k.integrable_mul hw_l
    rw [integral_rademacherSeqMeasure_eq_add_update hpIcc k hint0]
    let c1 : ℝ := (1 - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))
    let c2 : ℝ := (-1 - p k + (1 - p k)) / (2 * Real.sqrt ((1 - p k) * p k))
    have hpos : 0 < p k * (1 - p k) := mul_pos (hp k).1 (sub_pos.mpr (hp k).2)
    have hne : Real.sqrt (p k * (1 - p k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (p k * (1 - p k)) ^ 2 = p k * (1 - p k) := Real.sq_sqrt hpos.le
    have hpc1 : p k * c1 = Real.sqrt (p k * (1 - p k)) := by
      dsimp only [c1]; rw [show (1 - p k) * p k = p k * (1 - p k) from mul_comm _ _]
      field_simp [hne]; rw [hsq]; ring
    have hpc2 : (1 - p k) * c2 = -Real.sqrt (p k * (1 - p k)) := by
      dsimp only [c2]; rw [show (1 - p k) * p k = p k * (1 - p k) from mul_comm _ _]
      field_simp [hne]; rw [hsq]; ring
    have ha1 : (fun x ↦ (v (Function.update x k 1) *
          rademacherStdCoord p k (Function.update x k 1)) *
          (w (Function.update x k 1) * rademacherStdCoord p l (Function.update x k 1))) =
        fun x ↦ c1 * ((v x * rademacherStdCoord p l x) * rademacherFlipPos k w x) := by
      ext x
      rw [hv_adapt x 1, rademacherStdCoord_update_ne p hkl.symm, ← rademacherFlipPos_apply k w]
      have hYk : rademacherStdCoord p k (Function.update x k 1) = c1 := by
        simp [rademacherStdCoord_apply, c1]
      rw [hYk]; ring
    have ha2 : (fun x ↦ (v (Function.update x k (-1)) *
          rademacherStdCoord p k (Function.update x k (-1))) *
          (w (Function.update x k (-1)) * rademacherStdCoord p l (Function.update x k (-1)))) =
        fun x ↦ c2 * ((v x * rademacherStdCoord p l x) * rademacherFlipNeg k w x) := by
      ext x
      rw [hv_adapt x (-1), rademacherStdCoord_update_ne p hkl.symm, ← rademacherFlipNeg_apply k w]
      have hYk : rademacherStdCoord p k (Function.update x k (-1)) = c2 := by
        simp [rademacherStdCoord_apply, c2]
      rw [hYk]; ring
    have hi1 : Integrable (fun x ↦
        (p k * c1) * (v x * rademacherStdCoord p l x * rademacherFlipPos k w x)) μ :=
      (hvY.integrable_mul (memLp_rademacherFlipPos hp k hw)).const_mul (p k * c1)
    have hi2 : Integrable (fun x ↦
        ((1 - p k) * c2) * (v x * rademacherStdCoord p l x * rademacherFlipNeg k w x)) μ :=
      (hvY.integrable_mul (memLp_rademacherFlipNeg hp k hw)).const_mul ((1 - p k) * c2)
    rw [ha1, ha2, integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hpc1, hpc2, rademacherGrad_apply]; ring
  have hint1 : Integrable (fun x ↦ (v x * rademacherStdCoord p l x) * rademacherGrad p k w x) μ :=
    hvY.integrable_mul (memLp_rademacherGrad hp k hw)
  rw [h1, integral_rademacherSeqMeasure_eq_add_update hpIcc l hint1]
  let d1 : ℝ := (1 - p l + (1 - p l)) / (2 * Real.sqrt ((1 - p l) * p l))
  let d2 : ℝ := (-1 - p l + (1 - p l)) / (2 * Real.sqrt ((1 - p l) * p l))
  have hpos : 0 < p l * (1 - p l) := mul_pos (hp l).1 (sub_pos.mpr (hp l).2)
  have hne : Real.sqrt (p l * (1 - p l)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (p l * (1 - p l)) ^ 2 = p l * (1 - p l) := Real.sq_sqrt hpos.le
  have hpd1 : p l * d1 = Real.sqrt (p l * (1 - p l)) := by
    dsimp only [d1]; rw [show (1 - p l) * p l = p l * (1 - p l) from mul_comm _ _]
    field_simp [hne]; rw [hsq]; ring
  have hpd2 : (1 - p l) * d2 = -Real.sqrt (p l * (1 - p l)) := by
    dsimp only [d2]; rw [show (1 - p l) * p l = p l * (1 - p l) from mul_comm _ _]
    field_simp [hne]; rw [hsq]; ring
  have hgrad_inv (c : ℝ) (x : ℕ → ℝ) :
      rademacherGrad p k w (Function.update x l c) = rademacherGrad p k w x := by
    simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
      Function.update_comm hkl.symm, hw_adapt]
  have hb1 : (fun x ↦ (v (Function.update x l 1) *
        rademacherStdCoord p l (Function.update x l 1)) *
        rademacherGrad p k w (Function.update x l 1)) =
      fun x ↦ d1 * (rademacherFlipPos l v x * rademacherGrad p k w x) := by
    ext x
    rw [hgrad_inv 1 x, ← rademacherFlipPos_apply l v]
    have hYl : rademacherStdCoord p l (Function.update x l 1) = d1 := by
      simp [rademacherStdCoord_apply, d1]
    rw [hYl]; ring
  have hb2 : (fun x ↦ (v (Function.update x l (-1)) *
        rademacherStdCoord p l (Function.update x l (-1))) *
        rademacherGrad p k w (Function.update x l (-1))) =
      fun x ↦ d2 * (rademacherFlipNeg l v x * rademacherGrad p k w x) := by
    ext x
    rw [hgrad_inv (-1) x, ← rademacherFlipNeg_apply l v]
    have hYl : rademacherStdCoord p l (Function.update x l (-1)) = d2 := by
      simp [rademacherStdCoord_apply, d2]
    rw [hYl]; ring
  have hj1 : Integrable (fun x ↦
      (p l * d1) * (rademacherFlipPos l v x * rademacherGrad p k w x)) μ :=
    ((memLp_rademacherFlipPos hp l hv).integrable_mul
      (memLp_rademacherGrad hp k hw)).const_mul (p l * d1)
  have hj2 : Integrable (fun x ↦
      ((1 - p l) * d2) * (rademacherFlipNeg l v x * rademacherGrad p k w x)) μ :=
    ((memLp_rademacherFlipNeg hp l hv).integrable_mul
      (memLp_rademacherGrad hp k hw)).const_mul ((1 - p l) * d2)
  rw [hb1, hb2, integral_const_mul, integral_const_mul, ← mul_assoc, ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hj1 hj2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [hpd1, hpd2, rademacherGrad_apply, rademacherGrad_apply]; ring

/-- Second-moment identity for the discrete Rademacher divergence of a finitely supported
coordinate-adapted process:
`∫ (δ u)² dμ_p = ∑ k ∈ S, ∫ u_k² dμ_p + ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ (D_l u_k)(D_k u_l) dμ_p`. -/
theorem integral_rademacherDiv_sq_eq {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    {S : Finset ℕ} {u : ℕ → (ℕ → ℝ) → ℝ} (hsupp : ∀ k ∉ S, u k = 0)
    (hu : ∀ k ∈ S, MemLp (u k) 2 (rademacherSeqLaw p))
    (hadapt : ∀ k ∈ S, ∀ x c, u k (Function.update x k c) = u k x) :
    ∫ x, (rademacherDiv p u x) ^ 2 ∂(rademacherSeqLaw p) =
      (∑ k ∈ S, ∫ x, (u k x) ^ 2 ∂(rademacherSeqLaw p)) +
        ∑ k ∈ S, ∑ l ∈ S.erase k,
          ∫ x, rademacherGrad p l (u k) x * rademacherGrad p k (u l) x ∂(rademacherSeqLaw p) := by
  let μ := rademacherSeqLaw p
  let v : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ u k x * rademacherStdCoord p k x
  have hv_mem : ∀ k ∈ S, MemLp (v k) 2 μ := fun k hk ↦ memLp_mul_rademacherStdCoord hp k (hu k hk)
  have hdiv_ae : rademacherDiv p u =ᵐ[μ] fun x ↦ ∑ k ∈ S, v k x := by
    filter_upwards [rademacherDiv_ae_eq_sum_of_support_subset_finset hp hsupp hu] with x hx
    rw [hx]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [rademacherFlipPos_apply, rademacherFlipNeg_apply, hadapt k hk x 1, hadapt k hk x (-1)]
    dsimp only [v]; ring
  have hsq_ae : (fun x ↦ (rademacherDiv p u x) ^ 2) =ᵐ[μ]
      fun x ↦ ∑ k ∈ S, ∑ l ∈ S, v k x * v l x := by
    filter_upwards [hdiv_ae] with x hx
    rw [hx, sq, Finset.sum_mul_sum]
  have hint_prod (k) (hk : k ∈ S) (l) (hl : l ∈ S) : Integrable (fun x ↦ v k x * v l x) μ :=
    (hv_mem k hk).integrable_mul (hv_mem l hl)
  have hint_inner (k) (hk : k ∈ S) : Integrable (fun x ↦ ∑ l ∈ S, v k x * v l x) μ :=
    MeasureTheory.integrable_finsetSum S fun l hl ↦ hint_prod k hk l hl
  rw [integral_congr_ae hsq_ae, MeasureTheory.integral_finsetSum S hint_inner]
  have hsplit : ∑ k ∈ S, ∫ x, (∑ l ∈ S, v k x * v l x) ∂μ =
      (∑ k ∈ S, ∫ x, v k x * v k x ∂μ) +
        ∑ k ∈ S, ∑ l ∈ S.erase k, ∫ x, v k x * v l x ∂μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [MeasureTheory.integral_finsetSum S fun l hl ↦ hint_prod k hk l hl,
      ← Finset.add_sum_erase S (fun l ↦ ∫ x, v k x * v l x ∂μ) hk]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦
      integral_adapted_mul_stdCoord_sq hp k (hu k hk) (hadapt k hk)
  · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have hlS : l ∈ S := Finset.mem_of_mem_erase hl
    exact integral_adapted_mul_stdCoord_offdiag hp hkl (hu k hk) (hu l hlS)
      (hadapt k hk) (hadapt l hlS)

/-! ### 5. Sanity Examples -/

example :
    let p : ℕ → ℝ := fun _ ↦ 1 / 2
    let T : Finset ℕ := {0, 1}
    (rademacherPseudoInvOU p (radWalshProd p T) =ᵐ[rademacherSeqLaw p]
        fun x ↦ -((2 : ℝ)⁻¹) * radWalshProd p T x) ∧
      ∫ x, radWalshProd p T x * radWalshProd p T x ∂(rademacherSeqLaw p) = 1 / 16 := by
  have hp : ∀ i : ℕ, (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hT : ({0, 1} : Finset ℕ).Nonempty := ⟨0, by simp⟩
  have hcard : (({0, 1} : Finset ℕ).card : ℝ) = 2 := by simp
  refine ⟨?_, ?_⟩
  · simpa [hcard] using rademacherPseudoInvOU_radWalshProd_ae_eq hp hT
  · rw [integral_radWalshProd_mul_radWalshProd hp {0, 1} {0, 1}]
    simp only [↓reduceIte]
    norm_num

end PaperLib.Probability

end
