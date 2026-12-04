module

public import PaperLib.Analysis.Analytic.WeightedPowerSeries.Polydisk
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Weierstrass Division, Preparation, Sharpness Obstruction, and Algebraic Descent

Extends `PaperLib.Analysis.Analytic.WeightedPowerSeries.Polydisk` with $t$-truncation and shift
decompositions, quantitative shift-norm bounds, the Grauert–Remmert Weierstrass division and
preparation theorems in weighted bivariate germ algebras and the classical convergent germ ring
$\mathcal{O}_{\mathbb{C}^{n+1}, 0}$, a sharpness obstruction showing failure of Weierstrass
division for super-exponentially decaying weight families (including factorial weights), and
algebraic Noetherianity and faithful flatness descent criteria.

## Main declarations

* **$t$-truncation and shift bounds**: `PaperLib.PowerSeries.tTrunc`,
  `PaperLib.PowerSeries.tShift`, `PaperLib.PowerSeries.tTrunc_eq_sum_monomial`,
  `PaperLib.PowerSeries.eq_tTrunc_add_X_pow_mul_tShift`,
  `PaperLib.PowerSeries.HasBivariateWeightedL1.tTrunc`,
  `PaperLib.PowerSeries.HasBivariateWeightedL1.tShift_of_le_mul`,
  `PaperLib.PowerSeries.bivariateWeightedNorm_tShift_le_of_le_mul`,
  `PaperLib.PowerSeries.exists_iterated_shift_bound`,
  `PaperLib.PowerSeries.tShift_mem_bivariateInductiveSubalgebra`.
* **Weierstrass division, preparation, and sharpness**:
  `PaperLib.PowerSeries.IsTRegularOfOrder`,
  `PaperLib.PowerSeries.weierstrass_division_unique`,
  `PaperLib.PowerSeries.weierstrass_division_of_shift_bound`,
  `PaperLib.PowerSeries.weierstrass_preparation_of_shift_bound`,
  `PaperLib.PowerSeries.geomWeight`,
  `PaperLib.PowerSeries.convergentBivariateSubalgebra`,
  `PaperLib.PowerSeries.exists_unit_bivariateGermSubalgebra_geomWeight`,
  `PaperLib.PowerSeries.weierstrass_division_convergent`,
  `PaperLib.PowerSeries.weierstrass_preparation_convergent`,
  `PaperLib.PowerSeries.not_weierstrass_division_of_tendsto_root_zero`,
  `PaperLib.PowerSeries.not_weierstrass_division_factorialWeight`.
* **Algebraic Noetherianity and faithful flatness descent**:
  `PaperLib.PowerSeries.isNoetherianRing_of_quotient_span_isNoetherianRing`,
  `PaperLib.PowerSeries.moduleFinite_quotient_span_of_weierstrass_division`,
  `PaperLib.PowerSeries.isNoetherianRing_of_quotient_span_finite`,
  `PaperLib.PowerSeries.isNoetherianRing_of_faithfullyFlat`,
  `PaperLib.PowerSeries.faithfullyFlat_of_faithfullyFlat_of_isScalarTower`.

## References

* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Springer, 1984.
* R. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, AMS, 2009.
* S. Grabiner, *Weighted Shifts and Banach Algebras of Power Series*,
  Amer. J. Math. **97** (1975), no. 1, 16–42.
-/

public section

noncomputable section

open Filter Topology TensorProduct

namespace PaperLib.PowerSeries

private theorem unit_val_mul_inv {R : Type*} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ R}
    {u : Aˣ} {x : R} (hu : (u : A).1 = x) : x * (↑u⁻¹ : A).1 = 1 :=
  hu ▸ congrArg Subtype.val u.mul_inv

private theorem unit_inv_mul_val {R : Type*} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ R}
    {u : Aˣ} {x : R} (hu : (u : A).1 = x) : (↑u⁻¹ : A).1 * x = 1 :=
  hu ▸ congrArg Subtype.val u.inv_mul

private theorem half_div_mul_le_half {a K : ℝ} (ha : a ≤ 1 / (2 * (K + 1))) (hK : 0 ≤ K) :
    a * K ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_right ha hK).trans
    (by rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) two_pos]; linarith)

/-! ### `t`-truncation, shift decomposition, and shift-norm bounds -/

section TruncShift

section Algebraic
variable {R : Type*} [Semiring R]

/-- The degree-`< b` truncation `∑_{j < b} (coeff j f) X ^ j` of a formal power series. -/
@[expose]
def tTrunc (b : ℕ) (f : _root_.PowerSeries R) : _root_.PowerSeries R :=
  _root_.PowerSeries.mk fun j ↦ if j < b then _root_.PowerSeries.coeff j f else 0

/-- The `b`-fold shift `∑_j (coeff (j + b) f) X ^ j` of a formal power series. -/
@[expose]
def tShift (b : ℕ) (f : _root_.PowerSeries R) : _root_.PowerSeries R :=
  _root_.PowerSeries.mk fun j ↦ _root_.PowerSeries.coeff (j + b) f

@[simp] theorem coeff_tTrunc (b : ℕ) (f : _root_.PowerSeries R) (j : ℕ) :
    _root_.PowerSeries.coeff j (tTrunc b f) =
      if j < b then _root_.PowerSeries.coeff j f else 0 := by
  simp [tTrunc]

@[simp] theorem coeff_tShift (b : ℕ) (f : _root_.PowerSeries R) (j : ℕ) :
    _root_.PowerSeries.coeff j (tShift b f) = _root_.PowerSeries.coeff (j + b) f := by simp [tShift]

@[simp] theorem tShift_zero (b : ℕ) : tShift b (0 : _root_.PowerSeries R) = 0 := by
  apply _root_.PowerSeries.ext; intro j; simp

theorem tShift_add (b : ℕ) (f g : _root_.PowerSeries R) :
    tShift b (f + g) = tShift b f + tShift b g := by apply _root_.PowerSeries.ext; intro j; simp

@[simp] theorem tShift_X_pow_mul (b : ℕ) (f : _root_.PowerSeries R) :
    tShift b (_root_.PowerSeries.X ^ b * f) = f := by
  apply _root_.PowerSeries.ext; intro j
  rw [coeff_tShift, _root_.PowerSeries.coeff_X_pow_mul' f b (j + b),
    ite_eq_left (Nat.le_add_left b j), Nat.add_sub_cancel]

/-- Expressing `tTrunc b f` as an explicit finite sum of monomials of degree `< b`. -/
theorem tTrunc_eq_sum_monomial (b : ℕ) (f : _root_.PowerSeries R) :
    tTrunc b f = ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (_root_.PowerSeries.coeff j.1 f) := by
  apply _root_.PowerSeries.ext; intro k; rw [coeff_tTrunc, map_sum]
  by_cases hk : k < b
  · rw [ite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩
      (fun j _ hne ↦ by simp [_root_.PowerSeries.coeff_monomial,
        (show k ≠ j.1 from fun h ↦ hne (Fin.ext h.symm))])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp
  · rw [ite_eq_right hk]
    exact (Finset.sum_eq_zero fun j _ ↦ by
      simp [_root_.PowerSeries.coeff_monomial, (show k ≠ j.1 from fun h ↦ hk (h ▸ j.2))]).symm

/-- Exact Weierstrass $t$-decomposition `f = tTrunc b f + X ^ b * tShift b f`. -/
theorem eq_tTrunc_add_X_pow_mul_tShift (b : ℕ) (f : _root_.PowerSeries R) :
    f = tTrunc b f + _root_.PowerSeries.X ^ b * tShift b f := by
  apply _root_.PowerSeries.ext; intro k
  rw [map_add, coeff_tTrunc, _root_.PowerSeries.coeff_X_pow_mul' (tShift b f) b k]
  by_cases hk : k < b
  · rw [ite_eq_left hk, ite_eq_right (not_le_of_gt hk), add_zero]
  · have hle : b ≤ k := le_of_not_gt hk
    rw [ite_eq_right hk, zero_add, ite_eq_left hle, coeff_tShift, Nat.sub_add_cancel hle]

end Algebraic

section NormBounds
variable {n : ℕ}

theorem HasBivariateWeightedL1.tTrunc {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) (b : ℕ)
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (hf : HasBivariateWeightedL1 w r f) :
    HasBivariateWeightedL1 w r (tTrunc b f) :=
  ⟨fun j ↦ by rw [coeff_tTrunc]; split_ifs; exacts [hf.1 j, hasPolydiskL1_zero r],
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw j))
      (fun j ↦ by rw [coeff_tTrunc]; split_ifs
                  · exact le_rfl
                  · simp [mul_nonneg (polydiskL1Norm_nonneg hr _) (hw j)]) hf.2⟩

/-- Shift-norm membership under `w₁ j ≤ C * w₂ (j + b)`. -/
theorem HasBivariateWeightedL1.tShift_of_le_mul {w₁ w₂ : ℕ → ℝ} {r : Fin n → ℝ} {C : ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hr : ∀ i, 0 ≤ r i) {b : ℕ}
    (hle : ∀ j, w₁ j ≤ C * w₂ (j + b)) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w₂ r f) : HasBivariateWeightedL1 w₁ r (tShift b f) :=
  ⟨fun j ↦ by simpa using hf.1 (j + b),
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw₁ j))
      (fun j ↦ by rw [coeff_tShift]
                  exact (mul_le_mul_of_nonneg_left (hle j)
                    (polydiskL1Norm_nonneg hr _)).trans_eq (by ring))
      (((summable_nat_add_iff b).mpr hf.2).mul_left C)⟩

/-- Exact quantitative shift-norm bound under `w₁ j ≤ C * w₂ (j + b)` (`0 ≤ C`). -/
theorem bivariateWeightedNorm_tShift_le_of_le_mul {w₁ w₂ : ℕ → ℝ} {r : Fin n → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw₁ : ∀ j, 0 ≤ w₁ j) (hw₂ : ∀ j, 0 ≤ w₂ j) (hr : ∀ i, 0 ≤ r i) {b : ℕ}
    (hle : ∀ j, w₁ j ≤ C * w₂ (j + b)) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w₂ r f) :
    bivariateWeightedNorm w₁ r (tShift b f) ≤ C * bivariateWeightedNorm w₂ r f := by
  have htsum_le : (∑' j, polydiskL1Norm r (_root_.PowerSeries.coeff (j + b) f) * w₂ (j + b)) ≤
      bivariateWeightedNorm w₂ r f := by
    have hsplit := hf.2.sum_add_tsum_nat_add b
    have hhead : 0 ≤ ∑ j ∈ Finset.range b, polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w₂ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw₂ j)
    rw [bivariateWeightedNorm_def]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htsum_le hC)
  rw [bivariateWeightedNorm_def, ← tsum_mul_left]
  exact (hf.tShift_of_le_mul hw₁ hr hle).2.tsum_le_tsum (fun j ↦ by
    rw [coeff_tShift]
    exact (mul_le_mul_of_nonneg_left (hle j) (polydiskL1Norm_nonneg hr _)).trans_eq (by ring))
    (((summable_nat_add_iff b).mpr hf.2).mul_left C)

/-- Iterated `b`-step shift domination from 1-step shift domination across decreasing levels. -/
theorem exists_iterated_shift_bound {w : ℝ → ℕ → ℝ} {S h : ℝ}
    (hmono : ∀ a c, h < a → a ≤ c → c < S → ∀ j, w a j ≤ w c j)
    (hshift : ∀ a c, h < a → a < c → c < S → ∃ C > 0, ∀ j, w a j ≤ C * w c (j + 1))
    (b : ℕ) {a c : ℝ} (ha : h < a) (hac : a < c) (hc : c < S) :
    ∃ C > 0, ∀ j, w a j ≤ C * w c (j + b) := by
  induction b generalizing a with
  | zero => exact ⟨1, one_pos, fun j ↦ by simpa using hmono a c ha hac.le hc j⟩
  | succ b ih =>
    obtain ⟨C₁, hC₁, hle₁⟩ := hshift a ((a + c) / 2) ha (by linarith) (by linarith)
    obtain ⟨C₂, hC₂, hle₂⟩ := ih (a := (a + c) / 2) (by linarith) (by linarith)
    exact ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun j ↦
      ((hle₁ j).trans (mul_le_mul_of_nonneg_left (hle₂ (j + 1)) hC₁.le)).trans_eq (by
        rw [← mul_assoc, show j + 1 + b = j + (b + 1) by omega])⟩

/-- Under 1-step decreasing-level shift domination, `tShift b` preserves
`bivariateInductiveSubalgebra`. -/
theorem tShift_mem_bivariateInductiveSubalgebra {w : ℝ → ℕ → ℝ} {S : ℝ}
    {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
    {hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j} {h : ℝ} {hh : h ∈ Set.Ico 0 S}
    (hshift : ∀ a c, h < a → a < c → c < S → ∃ C > 0, ∀ j, w a j ≤ C * w c (j + 1))
    (b : ℕ) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : f ∈ bivariateInductiveSubalgebra n w S hw hmono h hh) :
    tShift b f ∈ bivariateInductiveSubalgebra n w S hw hmono h hh := by
  obtain ⟨k, hk, ρ, hρ, hfk⟩ := hf
  have ha0 : (h + k) / 2 ∈ Set.Ioo 0 S :=
    ⟨lt_of_le_of_lt hh.1 (by linarith [hk.1]), lt_trans (by linarith [hk.1]) hk.2⟩
  obtain ⟨C, _, hCle⟩ := exists_iterated_shift_bound
    (fun x y hx hxy hy j ↦ hmono x y (lt_of_le_of_lt hh.1 hx) hxy hy j)
    hshift b (a := (h + k) / 2) (by linarith [hk.1]) (by linarith [hk.1]) hk.2
  exact ⟨(h + k) / 2, ⟨by linarith [hk.1], lt_trans (by linarith [hk.1]) hk.2⟩, ρ, hρ,
    hfk.tShift_of_le_mul (hw _ ha0).w_nonneg (fun _ ↦ hρ.le) hCle⟩

end NormBounds

end TruncShift

/-! ### `t`-regularity, Grauert–Remmert Weierstrass division & preparation, and sharpness -/

section WeierstrassDivision
variable {n : ℕ}

/-- A bivariate formal power series `g` is `$t$-regular of order $b$` at the origin if
`g_j(0) = 0` for `j < b` and `g_b(0) ≠ 0`. -/
@[expose]
def IsTRegularOfOrder (b : ℕ) (g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) : Prop :=
  (∀ j < b, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j g) = 0) ∧
    MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff b g) ≠ 0

theorem isTRegularOfOrder_def (b : ℕ) (g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :
    IsTRegularOfOrder b g ↔
      (∀ j < b, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j g) = 0) ∧
        MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff b g) ≠ 0 := Iff.rfl

theorem isTRegularOfOrder_iff {b : ℕ} {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} :
    IsTRegularOfOrder b g ↔
      (∀ j < b, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j g) = 0) ∧
        MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff b g) ≠ 0 := Iff.rfl

/-- Formal uniqueness of Weierstrass division in `PowerSeries (MvPowerSeries (Fin n) ℂ)`. -/
theorem weierstrass_division_unique {b : ℕ} {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg : IsTRegularOfOrder b g) {q₁ q₂ : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    {r₁ r₂ : Fin b → MvPowerSeries (Fin n) ℂ}
    (hEq : q₁ * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r₁ j) =
      q₂ * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r₂ j)) : q₁ = q₂ ∧ r₁ = r₂ := by
  let q := q₁ - q₂; let r : Fin b → MvPowerSeries (Fin n) ℂ := fun j ↦ r₁ j - r₂ j
  have hzero : q * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r j) = 0 := by
    rw [show (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r j)) =
      (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r₁ j)) -
        (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r₂ j)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ map_sub _ _ _]
    dsimp [q]; linear_combination hEq
  have hdeg : ∀ d : ℕ, ∀ α : Fin n →₀ ℕ, (∑ i : Fin n, α i) = d →
      (∀ m, MvPowerSeries.coeff α (_root_.PowerSeries.coeff m q) = 0) ∧
        (∀ j : Fin b, MvPowerSeries.coeff α (r j) = 0) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro α hα
      have hqg : ∀ k, MvPowerSeries.coeff α (_root_.PowerSeries.coeff k (q * g)) =
          ∑ kl ∈ Finset.antidiagonal k, MvPowerSeries.coeff α (_root_.PowerSeries.coeff kl.1 q) *
            MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff kl.2 g) := fun k ↦ by
        rw [_root_.PowerSeries.coeff_mul, map_sum]; refine Finset.sum_congr rfl fun kl _ ↦ ?_
        rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (α, 0) (fun pq hpq hne ↦ by
          have hpq_eq := Finset.mem_antidiagonal.mp hpq
          have hq2 : pq.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by simpa [h0] using hpq_eq) h0)
          have hlt : ∑ i : Fin n, pq.1 i < d := by
            rw [← hα]
            have hadd : ∑ i : Fin n, α i = (∑ i : Fin n, pq.1 i) + (∑ i : Fin n, pq.2 i) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [← hpq_eq, Finsupp.coe_add, Pi.add_apply]
            have hpos : 0 < ∑ i : Fin n, pq.2 i := by
              by_contra h0; push Not at h0
              exact hq2 (Finsupp.ext fun i ↦
                Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp h0) i (Finset.mem_univ i))
            omega
          rw [(ih _ hlt pq.1 rfl).1 kl.1, zero_mul])
          (fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero α))).elim),
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hcs : ∀ k, MvPowerSeries.coeff α (_root_.PowerSeries.coeff k (q * g)) +
          MvPowerSeries.coeff α
            (_root_.PowerSeries.coeff k (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r j))) = 0 :=
              fun k ↦ by
        simpa [map_add] using
          congrArg (fun p ↦ MvPowerSeries.coeff α (_root_.PowerSeries.coeff k p)) hzero
      have hq_zero : ∀ m, MvPowerSeries.coeff α (_root_.PowerSeries.coeff m q) = 0 := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          have hk := hcs (m + b)
          have hr0 : _root_.PowerSeries.coeff (m + b)
              (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r j)) = 0 := by
            rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
              rw [_root_.PowerSeries.coeff_monomial, ite_eq_right (by omega)]
          rw [hr0, map_zero, add_zero, hqg (m + b), Finset.sum_eq_single (m, b)
            (fun kl hkl hne ↦ by
              have := Finset.mem_antidiagonal.mp hkl
              by_cases hlt : kl.1 < m
              · rw [ihm kl.1 hlt, zero_mul]
              · have : kl.1 ≠ m := fun h1 ↦ hne (Prod.ext h1 (by omega))
                rw [hg.1 kl.2 (by omega), mul_zero])
            (fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr rfl)).elim)] at hk
          exact (mul_eq_zero.mp hk).resolve_right hg.2
      refine ⟨hq_zero, fun j ↦ ?_⟩
      have hqg0 : MvPowerSeries.coeff α (_root_.PowerSeries.coeff j.1 (q * g)) = 0 := by
        rw [hqg j.1]; exact Finset.sum_eq_zero fun kl _ ↦ by rw [hq_zero kl.1, zero_mul]
      have hrj : _root_.PowerSeries.coeff j.1 (∑ i : Fin b, _root_.PowerSeries.monomial i.1 (r i)) =
        r j := by
        rw [map_sum, Finset.sum_eq_single j (fun i _ hne ↦ by
            simp [_root_.PowerSeries.coeff_monomial,
              (show j.1 ≠ i.1 from fun h ↦ hne (Fin.ext h.symm))])
          (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)]; simp
      simpa [hqg0, hrj] using hcs j.1
  exact ⟨sub_eq_zero.mp (_root_.PowerSeries.ext fun m ↦ by
      ext α; exact (hdeg (∑ i : Fin n, α i) α rfl).1 m),
    funext fun j ↦ sub_eq_zero.mp (by ext α; exact (hdeg (∑ i : Fin n, α i) α rfl).2 j)⟩

private theorem weierstrass_preparation_unique {b : ℕ}
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (hg_reg : IsTRegularOfOrder b g)
    {A : Subalgebra ℂ (_root_.PowerSeries (MvPowerSeries (Fin n) ℂ))}
    {u₁ u₂ : Aˣ} {c₁ c₂ : Fin b → polydiskGermSubalgebra n}
    (h1 : g = u₁.1.1 * (_root_.PowerSeries.X ^ b +
      ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c₁ j).1))
    (h2 : g = u₂.1.1 * (_root_.PowerSeries.X ^ b +
      ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c₂ j).1)) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  have hdiv : ∀ (u : Aˣ) (c : Fin b → polydiskGermSubalgebra n),
      g = u.1.1 * (_root_.PowerSeries.X ^ b +
        ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1) →
      (_root_.PowerSeries.X ^ b : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) =
        (↑u⁻¹ : A).1 * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (-(c j).1) :=
          fun u c hf ↦ by
    rw [show (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (-(c j).1)) =
      -(∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ map_neg _ _]
    have hmul : (↑u⁻¹ : A).1 * g =
        _root_.PowerSeries.X ^ b + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1 := by
      rw [hf, ← mul_assoc, unit_inv_mul_val (u := u) rfl, one_mul]
    linear_combination -hmul
  have ⟨huinv, hnegc⟩ :=
    weierstrass_division_unique hg_reg ((hdiv u₁ c₁ h1).symm.trans (hdiv u₂ c₂ h2))
  exact ⟨by have h := Units.ext (Subtype.ext huinv); rw [← inv_inv u₁, h, inv_inv],
    funext fun j ↦ Subtype.ext (by have hj := congrFun hnegc j; linear_combination -hj)⟩

/-- **Grauert–Remmert Weierstrass Division Theorem** in `bivariateGermSubalgebra n w hw`. -/
theorem weierstrass_division_of_shift_bound {w : ℕ → ℝ} {hw : IsSubmultiplicativeWeight w}
    {b : ℕ} {C : ℝ} (hC : 0 < C) (hshift : ∀ j, w j ≤ C * w (j + b))
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg_mem : g ∈ bivariateGermSubalgebra n w hw) (hg_reg : IsTRegularOfOrder b g)
    (hg_unit : IsUnit (⟨tShift b g, by
      obtain ⟨ρ, hρ, hgr⟩ := hg_mem
      exact ⟨ρ, hρ, hgr.tShift_of_le_mul hw.w_nonneg (fun _ ↦ hρ.le) hshift⟩⟩ :
        bivariateGermSubalgebra n w hw))
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (hf_mem : f ∈ bivariateGermSubalgebra n w hw)
      :
    ∃! qr : bivariateGermSubalgebra n w hw × (Fin b → polydiskGermSubalgebra n),
      f = qr.1.1 * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (qr.2 j).1 := by
  obtain ⟨ρf, hρf, hf_r⟩ := hf_mem; obtain ⟨ρg, hρg, hg_r⟩ := hg_mem; obtain ⟨u, hu⟩ := hg_unit
  let gInv := (↑u⁻¹ : bivariateGermSubalgebra n w hw).1
  have hgInv_mul : tShift b g * gInv = 1 := unit_val_mul_inv (congrArg Subtype.val hu)
  obtain ⟨ρu, hρu, hu_r⟩ := (↑u⁻¹ : bivariateGermSubalgebra n w hw).2
  set ρ₀ := min (min ρf ρg) ρu; have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρf hρg) hρu
  have hf₀ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ₀.le
    (le_trans (min_le_left _ _) (min_le_left _ _)) hf_r
  have hg₀ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ₀.le
    (le_trans (min_le_left _ _) (min_le_right _ _)) hg_r
  have hu₀ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ₀.le (min_le_right _ _) hu_r
  let gHat := tTrunc b g; have hgHat₀ := hg₀.tTrunc hw.w_nonneg (fun _ ↦ hρ₀.le) b
  have hgHat_zero : ∀ j, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j gHat) = 0 :=
    fun j ↦ by
    dsimp [gHat]; rw [coeff_tTrunc]; split_ifs with hjb
    · exact hg_reg.1 j hjb
    · simp
  set K := bivariateWeightedNorm w (fun _ ↦ ρ₀) gHat * bivariateWeightedNorm w (fun _ ↦ ρ₀) gInv * C
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg
    (bivariateWeightedNorm_nonneg hw.w_nonneg (fun _ ↦ hρ₀.le) _)
    (bivariateWeightedNorm_nonneg hw.w_nonneg (fun _ ↦ hρ₀.le) _)) hC.le
  set s := min 1 (1 / (2 * (K + 1)))
  have hs_pos : 0 < s := lt_min one_pos (by positivity); have hs_le1 : s ≤ 1 := min_le_left _ _
  set ρ := s * ρ₀; have hρ_pos : 0 < ρ := mul_pos hs_pos hρ₀
  have hρ_le : ρ ≤ ρ₀ := by simpa using mul_le_mul_of_nonneg_right hs_le1 hρ₀.le
  have hhr : ∀ _ : Fin n, 0 < ρ := fun _ ↦ hρ_pos
  have hf_ρ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ_pos.le hρ_le hf₀
  have hgHat_ρ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ_pos.le hρ_le hgHat₀
  have hu_ρ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ_pos.le hρ_le hu₀
  let B := BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr
  let bF : B := ⟨f, hf_ρ⟩
  let bK : B := ⟨-(gHat * gInv), (hgHat_ρ.mul hw (fun _ ↦ hρ_pos.le) hu_ρ).neg⟩
  let T : B →+ B :=
    { toFun := fun v ↦
        bK * ⟨tShift b v.1, v.2.tShift_of_le_mul hw.w_nonneg (fun _ ↦ hρ_pos.le) hshift⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by
        change (-(gHat * gInv)) * tShift b (x.1 + y.1) =
          (-(gHat * gInv)) * tShift b x.1 + (-(gHat * gInv)) * tShift b y.1
        rw [tShift_add, mul_add]) }
  have hbK_bound : ‖bK‖ * C ≤ 1 / 2 := by
    have h1 := bivariateWeightedNorm_mul_le hw (fun _ ↦ hρ_pos.le) hgHat_ρ hu_ρ
    have h2 := bivariateWeightedNorm_scale_le_of_forall_constantCoeff_eq_zero
      hw.w_nonneg (fun _ ↦ hρ₀.le) hs_pos.le hs_le1 hgHat₀ hgHat_zero
    have h3 : bivariateWeightedNorm w (fun _ ↦ ρ) gInv ≤
        bivariateWeightedNorm w (fun _ ↦ ρ₀) gInv := by
      simpa using bivariateWeightedNorm_mono hw.w_nonneg (fun _ ↦ hρ_pos.le) (C := 1)
        (fun _ ↦ by simp) (fun _ ↦ hρ_le) hu₀
    have hmul12 : bivariateWeightedNorm w (fun _ ↦ ρ) gHat *
        bivariateWeightedNorm w (fun _ ↦ ρ) gInv ≤
        (s * bivariateWeightedNorm w (fun _ ↦ ρ₀) gHat) *
          bivariateWeightedNorm w (fun _ ↦ ρ₀) gInv :=
      mul_le_mul h2 h3 (bivariateWeightedNorm_nonneg hw.w_nonneg (fun _ ↦ hρ_pos.le) _)
        (mul_nonneg hs_pos.le (bivariateWeightedNorm_nonneg hw.w_nonneg (fun _ ↦ hρ₀.le) _))
    change bivariateWeightedNorm w (fun _ ↦ ρ) (-(gHat * gInv)) * C ≤ 1 / 2
    rw [bivariateWeightedNorm_neg]
    exact ((mul_le_mul_of_nonneg_right h1 hC.le).trans
      ((mul_le_mul_of_nonneg_right hmul12 hC.le).trans_eq (by dsimp [K]; ring))).trans
      (half_div_mul_le_half (min_le_right _ _) hK0)
  have hT_norm : ∀ v : B, ‖T v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := fun v ↦
    calc ‖T v‖ ≤ ‖bK‖ *
            ‖(⟨tShift b v.1, v.2.tShift_of_le_mul hw.w_nonneg (fun _ ↦ hρ_pos.le) hshift⟩ : B)‖ :=
          norm_mul_le _ _
      _ ≤ ‖bK‖ * (C * ‖v‖) := mul_le_mul_of_nonneg_left
          (bivariateWeightedNorm_tShift_le_of_le_mul hC.le hw.w_nonneg hw.w_nonneg
            (fun _ ↦ hρ_pos.le) hshift v.2) (norm_nonneg _)
      _ = (‖bK‖ * C) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hbK_bound (norm_nonneg v)
  have hT_cont : Continuous T :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun y hy ↦ by
        rw [dist_eq_norm, ← map_sub]; have := hT_norm (y - x)
        have : ‖y - x‖ < ε := by rwa [← dist_eq_norm]
        linarith [norm_nonneg (y - x)]⟩
  let seq : ℕ → B := fun k ↦ T^[k] bF
  have hseq_norm : ∀ k : ℕ, ‖seq k‖ ≤ (1 / 2 : ℝ) ^ k * ‖bF‖ := fun k ↦ by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [show seq (k + 1) = T (seq k) from Function.iterate_succ_apply' T k bF]
      exact ((hT_norm (seq k)).trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq
        (by rw [pow_succ']; ring)
  have hsum_seq : Summable seq := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hseq_norm
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right ‖bF‖)).of_norm
  let v : B := ∑' k, seq k
  have hTv : T v = v - bF := by
    have hsum_add : HasSum (fun k ↦ seq (k + 1)) (v - bF) := by
      simpa [v, seq] using (hasSum_nat_add_iff' 1 (f := seq)).mpr hsum_seq.hasSum
    have hsum_T : HasSum (fun k ↦ seq (k + 1)) (T v) := by
      have h1 := hsum_seq.hasSum.map T hT_cont
      rwa [show (T ∘ seq) = fun k ↦ seq (k + 1) from
        funext fun k ↦ (Function.iterate_succ_apply' T k bF).symm] at h1
    exact hsum_T.unique hsum_add
  have hv_eq : f = v.1 + (gHat * gInv) * tShift b v.1 := by
    have hval := congrArg Subtype.val hTv
    change -(gHat * gInv) * tShift b v.1 = v.1 - f at hval; linear_combination hval
  let q := gInv * tShift b v.1
  let r : Fin b → polydiskGermSubalgebra n :=
    fun j ↦ ⟨_root_.PowerSeries.coeff j.1 v.1, ⟨ρ, hρ_pos, v.2.1 j.1⟩⟩
  have hdiv : f = q * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r j).1 := by
    have hqg : q * g = (gHat * gInv) * tShift b v.1 + _root_.PowerSeries.X ^ b * tShift b v.1 := by
      calc q * g = (gInv * tShift b v.1) * (gHat + _root_.PowerSeries.X ^ b * tShift b g) := by
            rw [← eq_tTrunc_add_X_pow_mul_tShift b g]
        _ = (gHat * gInv) * tShift b v.1 +
              _root_.PowerSeries.X ^ b * ((tShift b g * gInv) * tShift b v.1) := by ring
        _ = _ := by rw [hgInv_mul, one_mul]
    rw [hv_eq, hqg, ← tTrunc_eq_sum_monomial]
    nth_rw 1 [eq_tTrunc_add_X_pow_mul_tShift b v.1]; ring
  refine ⟨(⟨q, ⟨ρ, hρ_pos, hu_ρ.mul hw (fun _ ↦ hρ_pos.le)
    (v.2.tShift_of_le_mul hw.w_nonneg (fun _ ↦ hρ_pos.le) hshift)⟩⟩, r), hdiv, ?_⟩
  rintro ⟨q', r'⟩ hdiv'
  have ⟨hq_eq, hr_eq⟩ := weierstrass_division_unique hg_reg (hdiv'.symm.trans hdiv)
  exact Prod.ext (Subtype.ext hq_eq) (funext fun j ↦ Subtype.ext (congrFun hr_eq j))

/-- **Weierstrass Preparation Theorem** in `bivariateGermSubalgebra n w hw`. -/
theorem weierstrass_preparation_of_shift_bound {w : ℕ → ℝ} {hw : IsSubmultiplicativeWeight w}
    {b : ℕ} {C : ℝ} (hC : 0 < C) (hshift : ∀ j, w j ≤ C * w (j + b))
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg_mem : g ∈ bivariateGermSubalgebra n w hw) (hg_reg : IsTRegularOfOrder b g)
    (hg_unit : IsUnit (⟨tShift b g, by
      obtain ⟨ρ, hρ, hgr⟩ := hg_mem
      exact ⟨ρ, hρ, hgr.tShift_of_le_mul hw.w_nonneg (fun _ ↦ hρ.le) hshift⟩⟩ :
        bivariateGermSubalgebra n w hw)) :
    ∃! up : (bivariateGermSubalgebra n w hw)ˣ × (Fin b → polydiskGermSubalgebra n),
      (∀ j : Fin b, MvPowerSeries.constantCoeff (up.2 j).1 = 0) ∧
        g = up.1.1.1 * (_root_.PowerSeries.X ^ b +
          ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (up.2 j).1) := by
  obtain ⟨⟨q, r⟩, hdiv, _⟩ := weierstrass_division_of_shift_bound hC hshift hg_mem hg_reg hg_unit
    (⟨1, one_pos, hasBivariateWeightedL1_X_pow w _ b⟩ :
      (_root_.PowerSeries.X ^ b : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) ∈
        bivariateGermSubalgebra n w hw)
  let c : Fin b → polydiskGermSubalgebra n := fun j ↦ -r j
  let p := _root_.PowerSeries.X ^ b + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1
  have hqg_eq_p : q.1 * g = p := by
    dsimp [p]
    rw [show (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1) =
      -(∑ j : Fin b, _root_.PowerSeries.monomial j.1 (r j).1) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change _root_.PowerSeries.monomial j.1 (-(r j).1) = _; rw [map_neg]]
    linear_combination -hdiv
  have hc0 : ∀ j : Fin b, MvPowerSeries.constantCoeff (c j).1 = 0 := fun j ↦ by
    have hcoeff :=
      congrArg (fun f ↦ MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j.1 f)) hqg_eq_p
    have hlhs : MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j.1 (q.1 * g)) = 0 := by
      rw [_root_.PowerSeries.coeff_mul, map_sum]
      exact Finset.sum_eq_zero fun kl hkl ↦ by
        have := Finset.mem_antidiagonal.mp hkl; rw [map_mul, hg_reg.1 kl.2 (by omega), mul_zero]
    have hrhs : MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j.1 p) =
        MvPowerSeries.constantCoeff (c j).1 := by
      dsimp [p]; rw [map_add, _root_.PowerSeries.coeff_X_pow, ite_eq_right (ne_of_lt j.2), zero_add,
        map_sum, Finset.sum_eq_single j (fun i _ hne ↦ by simp [_root_.PowerSeries.coeff_monomial,
          (show j.1 ≠ i.1 from fun h ↦ hne (Fin.ext h.symm))])
          (fun hnot ↦ (hnot (Finset.mem_univ j)).elim)]; simp
    exact hrhs.symm.trans (hcoeff.symm.trans hlhs)
  have hshift_p : tShift b p = 1 := by
    dsimp [p]; rw [tShift_add, show tShift b (_root_.PowerSeries.X ^ b : _root_.PowerSeries _) =
      1 by
      simpa using tShift_X_pow_mul b (1 : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)),
      show tShift b (∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1) = 0 by
        apply _root_.PowerSeries.ext; intro k; rw [coeff_tShift, map_sum, map_zero]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [_root_.PowerSeries.coeff_monomial, ite_eq_right (by omega)], add_zero]
  have hq_shift : q.1 * tShift b g = 1 - tShift b (q.1 * tTrunc b g) := by
    have h1 : tShift b (q.1 * g) = tShift b (q.1 * tTrunc b g) + q.1 * tShift b g := by
      rw [show q.1 * g = q.1 * tTrunc b g + _root_.PowerSeries.X ^ b * (q.1 * tShift b g) by
        nth_rw 1 [eq_tTrunc_add_X_pow_mul_tShift b g]; ring, tShift_add, tShift_X_pow_mul]
    rw [hqg_eq_p, hshift_p] at h1; linear_combination h1.symm
  have hq_unit : IsUnit q := by
    obtain ⟨ρq, hρq, hq_r⟩ := q.2; obtain ⟨ρg, hρg, hg_r⟩ := hg_mem
    set ρ₀ := min ρq ρg; have hρ₀ : 0 < ρ₀ := lt_min hρq hρg
    let err := tShift b (q.1 * tTrunc b g)
    have herr₀ : HasBivariateWeightedL1 w (fun _ ↦ ρ₀) err :=
      ((hasBivariateWeightedL1_shrink hw.w_nonneg hρ₀.le (min_le_left _ _) hq_r).mul hw
        (fun _ ↦ hρ₀.le) ((hasBivariateWeightedL1_shrink hw.w_nonneg hρ₀.le (min_le_right _ _)
          hg_r).tTrunc hw.w_nonneg (fun _ ↦ hρ₀.le) b)).tShift_of_le_mul
        hw.w_nonneg (fun _ ↦ hρ₀.le) hshift
    have herr0 : ∀ j, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j err) = 0 := fun j ↦ by
      dsimp [err]; rw [coeff_tShift, _root_.PowerSeries.coeff_mul, map_sum]
      refine Finset.sum_eq_zero fun kl _ ↦ ?_
      rw [map_mul, coeff_tTrunc]; split_ifs with hlt
      · rw [hg_reg.1 kl.2 hlt, mul_zero]
      · simp
    obtain ⟨ρ, hρ, _, v, hv_mem, hv_mul⟩ := exists_inv_one_sub_of_vanish_x0 hw hρ₀ herr₀ herr0
    exact isUnit_of_mul_isUnit_left (isUnit_iff_exists_inv.mpr ⟨⟨v, ⟨ρ, hρ, hv_mem⟩⟩,
      Subtype.ext (by change (q.1 * tShift b g) * v = 1; rw [hq_shift, hv_mul])⟩ :
      IsUnit (q * ⟨tShift b g,
        ⟨ρg, hρg, hg_r.tShift_of_le_mul hw.w_nonneg (fun _ ↦ hρg.le) hshift⟩⟩))
  obtain ⟨uq, huq⟩ := hq_unit
  have hfac : g = (↑uq⁻¹ : bivariateGermSubalgebra n w hw).1 * p := by
    calc g = ((↑uq⁻¹ : bivariateGermSubalgebra n w hw).1 * q.1) * g := by
          rw [unit_inv_mul_val (congrArg Subtype.val huq), one_mul]
      _ = (↑uq⁻¹ : bivariateGermSubalgebra n w hw).1 * p := by rw [mul_assoc, hqg_eq_p]
  refine ⟨(uq⁻¹, c), ⟨hc0, hfac⟩, fun ⟨u', c'⟩ ⟨_, hfac'⟩ ↦ ?_⟩
  have ⟨hu, hc⟩ := weierstrass_preparation_unique hg_reg hfac' hfac; exact Prod.ext hu hc

/-! ### Classical convergent polydisk specialization -/

/-- The geometric weight sequence `geomWeight τ j = τ ^ j`. -/
@[expose]
def geomWeight (τ : ℝ) (j : ℕ) : ℝ := τ ^ j

theorem geomWeight_def (τ : ℝ) (j : ℕ) : geomWeight τ j = τ ^ j := rfl

theorem isSubmultiplicativeWeight_geomWeight {τ : ℝ} (hτ : 0 < τ) :
    IsSubmultiplicativeWeight (geomWeight τ) :=
  ⟨by simp [geomWeight], fun j ↦ pow_pos hτ j, fun i j ↦ by simp [geomWeight, pow_add]⟩

theorem geomWeight_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    geomWeight a j ≤ geomWeight b j := pow_le_pow_left₀ ha.le hab j

theorem geomWeight_le_shift {τ : ℝ} (hτ : 0 < τ) (b j : ℕ) :
    geomWeight τ j ≤ (τ⁻¹ ^ b) * geomWeight τ (j + b) := by
  simp only [geomWeight, pow_add]
  rw [mul_comm (τ ^ j), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, one_mul]

/-- The classical convergent bivariate germ algebra `𝒪_{ℂ^{n+1}, 0}`. -/
abbrev convergentBivariateSubalgebra (n : ℕ) :
    Subalgebra ℂ (_root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :=
  bivariateInductiveSubalgebra n geomWeight 1
    (fun _ hk ↦ isSubmultiplicativeWeight_geomWeight hk.1)
    (fun _ _ ha hab _ j ↦ geomWeight_mono ha hab j) 0 ⟨le_rfl, zero_lt_one⟩

/-- In `convergentBivariateSubalgebra n`, every element with nonzero constant term at `(0, 0)`
is invertible inside `bivariateGermSubalgebra n (geomWeight τ)` for some `τ ∈ (0, 1)`. -/
theorem exists_unit_bivariateGermSubalgebra_geomWeight
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg_mem : g ∈ convergentBivariateSubalgebra n)
    (hg0 : MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff g) ≠ 0) :
    ∃ τ : ℝ, ∃ hτ : τ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ hmem : g ∈ bivariateGermSubalgebra n (geomWeight τ)
        (isSubmultiplicativeWeight_geomWeight hτ.1),
      IsUnit (⟨g, hmem⟩ :
        bivariateGermSubalgebra n (geomWeight τ) (isSubmultiplicativeWeight_geomWeight hτ.1)) := by
  obtain ⟨τ₀, hτ₀, ρ₀, hρ₀, hg₀⟩ := hg_mem; let hw₀ := isSubmultiplicativeWeight_geomWeight hτ₀.1
  set c : ℂ := MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff g); let δ :=
    c⁻¹ • g - 1
  have hδ₀ := (hg₀.smul c⁻¹).sub hw₀.w_nonneg (fun _ ↦ hρ₀.le) (hasBivariateWeightedL1_one _ _)
  have hδ_const : MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff 0 δ) = 0 := by
    rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply]; dsimp [δ]
    rw [map_sub, map_sub, _root_.PowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_smul,
      smul_eq_mul, show MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff g) =
        c from rfl,
      inv_mul_cancel₀ hg0, map_one, map_one, sub_self]
  set M := bivariateWeightedNorm (geomWeight τ₀) (fun _ ↦ ρ₀) δ
  have hM0 : 0 ≤ M := bivariateWeightedNorm_nonneg hw₀.w_nonneg (fun _ ↦ hρ₀.le) _
  set s := min (1 / 2) (1 / (2 * (M + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  set τ := s * τ₀; set ρ := s * ρ₀
  have hτ_le : τ ≤ τ₀ := by simpa using mul_le_mul_of_nonneg_right hs_le1 hτ₀.1.le
  have hρ_le : ρ ≤ ρ₀ := by simpa using mul_le_mul_of_nonneg_right hs_le1 hρ₀.le
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hs_pos hτ₀.1, lt_of_le_of_lt hτ_le hτ₀.2⟩
  have hρ_pos : 0 < ρ := mul_pos hs_pos hρ₀
  let hw := isSubmultiplicativeWeight_geomWeight hτ.1
  have hhr : ∀ _ : Fin n, 0 < ρ := fun _ ↦ hρ_pos
  have hg_τ := hasBivariateWeightedL1_mono_le hw.w_nonneg (fun _ ↦ hρ_pos.le)
    (geomWeight_mono hτ.1 hτ_le) (fun _ ↦ hρ_le) hg₀
  have hδ_τ := hasBivariateWeightedL1_mono_le hw.w_nonneg (fun _ ↦ hρ_pos.le)
    (geomWeight_mono hτ.1 hτ_le) (fun _ ↦ hρ_le) hδ₀
  have hδ_lt : ‖(1 : BivariateWeightedPowerSeries (geomWeight τ) (fun _ ↦ ρ) hw hhr) -
      ⟨1 + δ, (hasBivariateWeightedL1_one _ _).add hw.w_nonneg (fun _ ↦ hρ_pos.le) hδ_τ⟩‖ < 1 := by
    change bivariateWeightedNorm (geomWeight τ) (fun _ ↦ ρ) (1 - (1 + δ)) < 1
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, bivariateWeightedNorm_neg]
    have hle : bivariateWeightedNorm (geomWeight τ) (fun _ ↦ ρ) δ ≤ s * M := by
      rw [bivariateWeightedNorm_def, show M = ∑' j,
        polydiskL1Norm (fun _ ↦ ρ₀) (_root_.PowerSeries.coeff j δ) * geomWeight τ₀ j from
          bivariateWeightedNorm_def _ _ _, ← tsum_mul_left]
      refine hδ_τ.2.tsum_le_tsum (fun j ↦ ?_) (hδ₀.2.mul_left s)
      cases j with
      | zero =>
        simp only [geomWeight, pow_zero, mul_one]
        exact polydiskL1Norm_scale_le_of_constantCoeff_eq_zero (fun _ ↦ hρ₀.le)
          hs_pos.le hs_le1 (hδ₀.1 0) hδ_const
      | succ j =>
        have hpow : (s * τ₀) ^ (j + 1) ≤ s * τ₀ ^ (j + 1) := by
          rw [mul_pow]; simpa using mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hs_pos.le hs_le1 (by omega : 1 ≤ j + 1))
            (pow_nonneg hτ₀.1.le (j + 1))
        exact (mul_le_mul (polydiskL1Norm_mono (fun _ ↦ hρ_pos.le) (fun _ ↦ hρ_le)
          (hδ₀.1 (j + 1))) hpow (hw.w_nonneg (j + 1))
          (polydiskL1Norm_nonneg (fun _ ↦ hρ₀.le) _)).trans_eq (by dsimp [geomWeight]; ring)
    exact (hle.trans (half_div_mul_le_half (min_le_right _ _) hM0)).trans_lt (by norm_num)
  obtain ⟨u, hu⟩ := BivariateWeightedPowerSeries.isUnit_of_norm_sub_one_lt_one hδ_lt
  refine ⟨τ, hτ, ⟨ρ, hρ_pos, hg_τ⟩, isUnit_iff_exists_inv.mpr
    ⟨⟨c⁻¹ • (↑u⁻¹ : BivariateWeightedPowerSeries _ _ hw hhr).1,
      ⟨ρ, hρ_pos, (↑u⁻¹ : BivariateWeightedPowerSeries _ _ hw hhr).2.smul c⁻¹⟩⟩, Subtype.ext ?_⟩⟩
  have hg_eq : g = c • (1 + δ) := by
    dsimp [δ]; rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hg0, one_smul]
  change g * (c⁻¹ • (↑u⁻¹ : BivariateWeightedPowerSeries _ _ hw hhr).1) = 1
  rw [hg_eq, smul_mul_smul_comm, mul_inv_cancel₀ hg0, one_smul,
    unit_val_mul_inv (congrArg Subtype.val hu)]

private theorem exists_geom_level_unit_tShift {b : ℕ} {τCap : ℝ} (hCap : τCap ∈ Set.Ioo (0 : ℝ) 1)
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg_mem : g ∈ convergentBivariateSubalgebra n) (hg_reg : IsTRegularOfOrder b g) :
    ∃ τ : ℝ, ∃ hτ : τ ∈ Set.Ioo (0 : ℝ) 1, τ ≤ τCap ∧
      ∃ hmem : g ∈ bivariateGermSubalgebra n (geomWeight τ)
        (isSubmultiplicativeWeight_geomWeight hτ.1),
      IsUnit (⟨tShift b g, by
        obtain ⟨ρ, hρ, hr⟩ := hmem
        exact ⟨ρ, hρ, hr.tShift_of_le_mul (isSubmultiplicativeWeight_geomWeight hτ.1).w_nonneg
          (fun _ ↦ hρ.le) (geomWeight_le_shift hτ.1 b)⟩⟩ :
        bivariateGermSubalgebra n (geomWeight τ) (isSubmultiplicativeWeight_geomWeight hτ.1)) := by
  obtain ⟨τg, hτg, ρg, hρg, hgr⟩ := hg_mem
  have hshift_const : MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff (tShift b g)) ≠
    0 := by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_tShift, zero_add]
    exact hg_reg.2
  obtain ⟨τ₁, hτ₁, _, ⟨u, hu⟩⟩ := exists_unit_bivariateGermSubalgebra_geomWeight
    ⟨τg, hτg, ρg, hρg, hgr.tShift_of_le_mul (isSubmultiplicativeWeight_geomWeight hτg.1).w_nonneg
      (fun _ ↦ hρg.le) (geomWeight_le_shift hτg.1 b)⟩ hshift_const
  set τ := min (min τ₁ τg) τCap
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (lt_min hτ₁.1 hτg.1) hCap.1,
    lt_of_le_of_lt (min_le_right _ _) hCap.2⟩
  let hw := isSubmultiplicativeWeight_geomWeight hτ.1
  obtain ⟨ρu, hρu, hu_r⟩ := (↑u⁻¹ : bivariateGermSubalgebra n (geomWeight τ₁) _).2
  exact ⟨τ, hτ, min_le_right _ _, ⟨ρg, hρg, hasBivariateWeightedL1_mono_le hw.w_nonneg
    (fun _ ↦ hρg.le) (geomWeight_mono hτ.1 (le_trans (min_le_left _ _) (min_le_right _ _)))
    (fun _ ↦ le_rfl) hgr⟩, isUnit_iff_exists_inv.mpr
    ⟨⟨(↑u⁻¹ : bivariateGermSubalgebra n (geomWeight τ₁) _).1, ⟨ρu, hρu,
      hasBivariateWeightedL1_mono_le hw.w_nonneg (fun _ ↦ hρu.le)
        (geomWeight_mono hτ.1 (le_trans (min_le_left _ _) (min_le_left _ _)))
        (fun _ ↦ le_rfl) hu_r⟩⟩, Subtype.ext (unit_val_mul_inv (congrArg Subtype.val hu))⟩⟩

/-- **Classical Convergent Weierstrass Division Theorem** in `convergentBivariateSubalgebra n`. -/
theorem weierstrass_division_convergent {b : ℕ}
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg_mem : g ∈ convergentBivariateSubalgebra n) (hg_reg : IsTRegularOfOrder b g)
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
      (hf_mem : f ∈ convergentBivariateSubalgebra n) :
    ∃! qr : convergentBivariateSubalgebra n × (Fin b → polydiskGermSubalgebra n),
      f = qr.1.1 * g + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (qr.2 j).1 := by
  obtain ⟨τf, hτf, ρf, hρf, hfr⟩ := hf_mem
  obtain ⟨τ, hτ, hτ_le, hg_τ, hshift_unit⟩ := exists_geom_level_unit_tShift hτf hg_mem hg_reg
  let hw := isSubmultiplicativeWeight_geomWeight hτ.1
  obtain ⟨⟨q, r⟩, hdiv, _⟩ := weierstrass_division_of_shift_bound (pow_pos (inv_pos.mpr hτ.1) b)
    (geomWeight_le_shift hτ.1 b) hg_τ hg_reg hshift_unit
    ⟨ρf, hρf, hasBivariateWeightedL1_mono_le hw.w_nonneg (fun _ ↦ hρf.le)
      (geomWeight_mono hτ.1 hτ_le) (fun _ ↦ le_rfl) hfr⟩
  refine ⟨(⟨q.1, by obtain ⟨ρq, hρq, hqr⟩ := q.2; exact ⟨τ, hτ, ρq, hρq, hqr⟩⟩, r), hdiv, ?_⟩
  rintro ⟨q', r'⟩ hdiv'
  have ⟨hq_eq, hr_eq⟩ := weierstrass_division_unique hg_reg (hdiv'.symm.trans hdiv)
  exact Prod.ext (Subtype.ext hq_eq) (funext fun j ↦ Subtype.ext (congrFun hr_eq j))

/-- **Classical Convergent Weierstrass Preparation Theorem** in
`convergentBivariateSubalgebra n`. -/
theorem weierstrass_preparation_convergent {b : ℕ}
    {g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hg_mem : g ∈ convergentBivariateSubalgebra n) (hg_reg : IsTRegularOfOrder b g) :
    ∃! up : (convergentBivariateSubalgebra n)ˣ × (Fin b → polydiskGermSubalgebra n),
      (∀ j : Fin b, MvPowerSeries.constantCoeff (up.2 j).1 = 0) ∧
        g = up.1.1.1 * (_root_.PowerSeries.X ^ b +
          ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (up.2 j).1) := by
  obtain ⟨τ, hτ, _, hg_τ, hshift_unit⟩ :=
    exists_geom_level_unit_tShift (τCap := 1 / 2) ⟨by norm_num, by norm_num⟩ hg_mem hg_reg
  let hw := isSubmultiplicativeWeight_geomWeight hτ.1
  obtain ⟨⟨u, c⟩, ⟨hc0, hfac⟩, _⟩ := weierstrass_preparation_of_shift_bound
    (pow_pos (inv_pos.mpr hτ.1) b) (geomWeight_le_shift hτ.1 b) hg_τ hg_reg hshift_unit
  let uConv : (convergentBivariateSubalgebra n)ˣ :=
    ⟨⟨u.1.1, by obtain ⟨ρ, hρ, hr⟩ := u.1.2; exact ⟨τ, hτ, ρ, hρ, hr⟩⟩,
      ⟨(↑u⁻¹ : bivariateGermSubalgebra n (geomWeight τ) hw).1, by
        obtain ⟨ρ, hρ, hr⟩ := (↑u⁻¹ : bivariateGermSubalgebra n (geomWeight τ) hw).2
        exact ⟨τ, hτ, ρ, hρ, hr⟩⟩,
      Subtype.ext (by change u.1.1 * (↑u⁻¹ : bivariateGermSubalgebra n (geomWeight τ) hw).1 = 1
                      exact congrArg Subtype.val u.mul_inv),
      Subtype.ext (by change (↑u⁻¹ : bivariateGermSubalgebra n (geomWeight τ) hw).1 * u.1.1 = 1
                      exact congrArg Subtype.val u.inv_mul)⟩
  have hfac_c : g = uConv.1.1 *
      (_root_.PowerSeries.X ^ b + ∑ j : Fin b, _root_.PowerSeries.monomial j.1 (c j).1) := hfac
  refine ⟨(uConv, c), ⟨hc0, hfac_c⟩, fun ⟨u', c'⟩ ⟨_, hfac'⟩ ↦ ?_⟩
  have ⟨hu, hc⟩ := weierstrass_preparation_unique (A := convergentBivariateSubalgebra n)
    hg_reg hfac' hfac_c
  exact Prod.ext hu hc

/-! ### Sharpness obstruction for super-exponentially decaying weight families -/

private theorem coeff_remainder_of_div_X_sub_X0 {hn : 0 < n} {a : ℕ → ℂ}
    {q : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} {r : MvPowerSeries (Fin n) ℂ}
    (hdiv : _root_.PowerSeries.mk (fun m ↦ MvPowerSeries.C (a m)) =
      q * (_root_.PowerSeries.X - _root_.PowerSeries.C (MvPowerSeries.X ⟨0, hn⟩)) +
        _root_.PowerSeries.C r) :
    ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single ⟨0, hn⟩ k) r = a k := by
  let x₀ : MvPowerSeries (Fin n) ℂ := MvPowerSeries.X ⟨0, hn⟩
  have hstep : ∀ N : ℕ,
      r = (∑ m ∈ Finset.range (N + 1), MvPowerSeries.C (a m) * x₀ ^ m) +
        x₀ ^ (N + 1) * _root_.PowerSeries.coeff N q := fun N ↦ by
    induction N with
    | zero =>
      have h0 := congrArg (_root_.PowerSeries.coeff 0) hdiv
      simp only [_root_.PowerSeries.coeff_mk, mul_sub, map_sub, map_add,
        _root_.PowerSeries.coeff_zero_C] at h0
      rw [mul_comm q _root_.PowerSeries.X, _root_.PowerSeries.coeff_zero_X_mul,
        _root_.PowerSeries.coeff_mul_C,
        zero_sub] at h0
      rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one]
      change r = MvPowerSeries.C (a 0) + MvPowerSeries.X ⟨0, hn⟩ * _root_.PowerSeries.coeff 0 q
      linear_combination -h0
    | succ N ih =>
      have hN := congrArg (_root_.PowerSeries.coeff (N + 1)) hdiv
      simp only [_root_.PowerSeries.coeff_mk, mul_sub, map_sub, map_add] at hN
      rw [mul_comm q _root_.PowerSeries.X, _root_.PowerSeries.coeff_succ_X_mul,
        _root_.PowerSeries.coeff_mul_C,
        _root_.PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero N), add_zero] at hN
      have hqN : _root_.PowerSeries.coeff N q =
          MvPowerSeries.C (a (N + 1)) + _root_.PowerSeries.coeff (N + 1) q * x₀ := by
        linear_combination -hN
      rw [Finset.sum_range_succ (n := N + 1), ih, hqN, mul_add, pow_succ]; ring
  intro k; rw [hstep k, map_add, map_sum]
  have htail : MvPowerSeries.coeff (Finsupp.single ⟨0, hn⟩ k)
      (x₀ ^ (k + 1) * _root_.PowerSeries.coeff k q) = 0 := by
    dsimp [x₀]; rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, ite_eq_right]
    intro hle; have h0 := hle ⟨0, hn⟩; simp at h0
  rw [htail, add_zero, Finset.sum_eq_single k
    (fun m _ hne ↦ by
      dsimp [x₀]; rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
      intro hEq
      exact hne ((by simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f ⟨0, hn⟩) hEq : k = m).symm))
    (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim)]
  dsimp [x₀]; rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]

/-- **Sharpness obstruction for Weierstrass division under super-exponential weight decay**:
whenever `n ≥ 1` and a level `k₀ ∈ (h, S)` satisfies `(w k₀ m) ^ (1 / m) → 0`, the `$t$-regular`
element `g = X - C (MvPowerSeries.X 0)` of order `1` lies in `bivariateInductiveSubalgebra`,
yet there exists `f ∈ bivariateInductiveSubalgebra` admitting **no** Weierstrass division
`f = q * g + C r` with `r ∈ polydiskGermSubalgebra n`. -/
theorem not_weierstrass_division_of_tendsto_root_zero {hn : 0 < n} {w : ℝ → ℕ → ℝ} {S : ℝ}
    {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
    {hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j}
    {h : ℝ} {hh : h ∈ Set.Ico 0 S} {k₀ : ℝ} (hk₀ : k₀ ∈ Set.Ioo h S)
    (hroot : Tendsto (fun m : ℕ ↦ (w k₀ m) ^ (1 / (m : ℝ))) atTop (𝓝 0)) :
    let g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ) :=
      _root_.PowerSeries.X - _root_.PowerSeries.C (MvPowerSeries.X ⟨0, hn⟩)
    g ∈ bivariateInductiveSubalgebra n w S hw hmono h hh ∧
      IsTRegularOfOrder 1 g ∧
      ∃ f ∈ bivariateInductiveSubalgebra n w S hw hmono h hh,
        ∀ (q : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) (r : polydiskGermSubalgebra n),
          f ≠ q * g + _root_.PowerSeries.C r.1 := by
  let hwk₀ := hw k₀ ⟨lt_of_le_of_lt hh.1 hk₀.1, hk₀.2⟩
  let a : ℕ → ℂ := fun m ↦ (((((m + 1 : ℕ) : ℝ) ^ 2 * w k₀ m)⁻¹ : ℝ) : ℂ)
  let f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ) :=
    _root_.PowerSeries.mk fun m ↦ MvPowerSeries.C (a m)
  have ha_norm : ∀ m, ‖a m‖ = (((m + 1 : ℕ) : ℝ) ^ 2 * w k₀ m)⁻¹ := fun m ↦ by
    dsimp [a]; rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mul_pos (by positivity) (hwk₀.w_pos m)))]
  refine ⟨⟨k₀, hk₀, 1, one_pos, (hasBivariateWeightedL1_X _ _).sub hwk₀.w_nonneg
      (fun _ ↦ zero_le_one) (hasBivariateWeightedL1_C _ (hasPolydiskL1_X _ _))⟩,
    ⟨fun j hj ↦ by have := Nat.lt_one_iff.mp hj; subst this; simp [MvPowerSeries.constantCoeff_X],
      by simp [_root_.PowerSeries.coeff_X]⟩, f, ⟨k₀, hk₀, 1, one_pos, fun m ↦ by simp [f], by
      rw [show (fun m : ℕ ↦ polydiskL1Norm (fun _ : Fin n ↦ (1 : ℝ))
        (_root_.PowerSeries.coeff m f) *
        w k₀ m) = fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) from funext fun m ↦ by
        rw [_root_.PowerSeries.coeff_mk, polydiskL1Norm_C, ha_norm m]
        field_simp [(hwk₀.w_pos m).ne', (by positivity : ((m + 1 : ℕ) : ℝ) ^ 2 ≠ 0)]]
      exact (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))⟩,
    fun q r hdiv ↦ ?_⟩
  obtain ⟨ρ, hρ, hr_sum⟩ := r.2; have hcoeff := coeff_remainder_of_div_X_sub_X0 hdiv
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hroot) (ρ / 2) (half_pos hρ)
  have hbound : ∀ m ≥ max N 1, (2 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      polydiskL1Norm (fun _ ↦ ρ) r.1 := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
    have hw_lt : (w k₀ m) ^ (1 / (m : ℝ)) < ρ / 2 := by
      have hd := hN m (le_trans (le_max_left _ _) hm)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hwk₀.w_nonneg m) _)] at hd
    have hw_pow : w k₀ m ≤ (ρ / 2) ^ m := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (hwk₀.w_nonneg m) _) hw_lt.le m
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (hwk₀.w_nonneg m),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h1
    have hterm := norm_coeff_mul_polydiskWeight_le (fun _ ↦ hρ.le) hr_sum
      (Finsupp.single ⟨0, hn⟩ m)
    rw [hcoeff m, polydiskWeight_single, ha_norm m] at hterm; refine le_trans ?_ hterm
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (mul_pos (by positivity) (hwk₀.w_pos m))]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw_pow (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2))
      (by positivity : 0 ≤ (2 : ℝ) ^ m)
    have hsimp : (2 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ 2 * (ρ / 2) ^ m) =
        ρ ^ m * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_pow]; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
    linarith
  have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
    have h3 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      rw [show (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m) =
          fun m : ℕ ↦ 2 * (((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (m + 1)) from funext fun m ↦ by
        rw [pow_succ]; ring]
      simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
    exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h3
        (Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (by positivity)))).congr fun m ↦ by
      dsimp only [Pi.inv_apply]; rw [inv_div]
  obtain ⟨m, hm1, hm2⟩ := ((eventually_ge_atTop (max N 1)).and
    (htend.eventually_gt_atTop (polydiskL1Norm (fun _ ↦ ρ) r.1))).exists
  linarith [hbound m hm1]

/-- Concrete factorial-weight sharpness witness for `n ≥ 1` and `h ∈ [0, 1)`. -/
theorem not_weierstrass_division_factorialWeight {hn : 0 < n} {h : ℝ}
    (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    let g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ) :=
      _root_.PowerSeries.X - _root_.PowerSeries.C (MvPowerSeries.X ⟨0, hn⟩)
    ∃ f ∈ bivariateInductiveSubalgebra n factorialWeight 1
        (fun _ hk ↦ isSubmultiplicativeWeight_factorialWeight hk.1)
        (fun _ _ ha hab _ j ↦ factorialWeight_mono ha hab j) h hh,
      ∀ (q : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) (r : polydiskGermSubalgebra n),
        f ≠ q * g + _root_.PowerSeries.C r.1 :=
  (not_weierstrass_division_of_tendsto_root_zero (hn := hn) (k₀ := (h + 1) / 2)
    ⟨by linarith [hh.2], by linarith [hh.2]⟩
    (tendsto_rpow_inv_factorialWeight_zero (lt_of_le_of_lt hh.1 (by linarith [hh.2])))).2.2

end WeierstrassDivision

/-! ### Algebraic Noetherianity and faithful flatness transfer -/

section AlgebraicDescent

/-- A commutative ring `A` is Noetherian whenever every nonzero principal quotient
`A ⧸ Ideal.span {g}` is Noetherian. -/
theorem isNoetherianRing_of_quotient_span_isNoetherianRing {A : Type*} [CommRing A]
    (hquot : ∀ g : A, g ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {g})) : IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]; intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact Submodule.fg_bot
  · obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have : IsNoetherianRing (A ⧸ Ideal.span {g}) := hquot g hg0
    let π := Ideal.Quotient.mk (Ideal.span ({g} : Set A))
    obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing (I.map π)
    have hmem : ∀ x ∈ s, ∃ a ∈ I, π a = x := fun x hx ↦ by
      have hx_map : x ∈ I.map π := hs ▸ Ideal.subset_span hx
      rwa [Ideal.map_eq_submodule_map] at hx_map
    choose lift hliftI hlift_eq using hmem; classical
    let t : Finset A := insert g (s.attach.image fun x ↦ lift x.1 x.2)
    have hmem_t : ∀ a, a ∈ (t : Set A) ↔ a = g ∨ ∃ x, ∃ hx : x ∈ s, lift x hx = a := fun a ↦ by
      simp [t]
    refine ⟨t, le_antisymm (Ideal.span_le.mpr fun a ha ↦ ?_) fun a haI ↦ ?_⟩
    · rcases (hmem_t a).mp ha with rfl | ⟨x, hx, rfl⟩; exacts [hgI, hliftI x hx]
    · have hspan_eq : Ideal.span (s : Set (A ⧸ Ideal.span {g})) =
          (Ideal.span (t : Set A)).map π := by
        rw [Ideal.map_span]
        refine le_antisymm (Ideal.span_le.mpr fun x hx ↦
          Ideal.subset_span ⟨lift x hx, (hmem_t _).mpr (Or.inr ⟨x, hx, rfl⟩), hlift_eq x hx⟩)
          (Ideal.span_le.mpr ?_)
        rintro _ ⟨b, hb, rfl⟩
        rcases (hmem_t b).mp hb with hbg | ⟨x, hx, rfl⟩
        · rw [hbg, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))]
          exact zero_mem _
        · rw [hlift_eq x hx]; exact Ideal.subset_span hx
      have hπa : π a ∈ (Ideal.span (t : Set A)).map π := by
        rw [← hspan_eq, hs]; exact Ideal.mem_map_of_mem π haI
      rw [Ideal.map_eq_submodule_map] at hπa; obtain ⟨b, hb, hba⟩ := hπa
      have hba' : π b = π a := hba
      have hsub_mem : a - b ∈ Ideal.span (t : Set A) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Finset.mem_insert_self g _))
          (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
              change π a - π b = 0; rw [hba', sub_self])
      rw [show a = (a - b) + b by abel]; exact add_mem hsub_mem hb

/-- Weierstrass division implies finite generation of `A ⧸ Ideal.span {g}` over `R`. -/
theorem moduleFinite_quotient_span_of_weierstrass_division {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {t g : A} {b : ℕ}
    (hdiv : ∀ f : A, ∃ (q : A) (r : Fin b → R),
      f = q * g + ∑ j : Fin b, algebraMap R A (r j) * t ^ j.1) :
    Module.Finite R (A ⧸ Ideal.span {g}) := by
  classical
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨Finset.univ.image (fun j : Fin b ↦ Ideal.Quotient.mk (Ideal.span {g}) (t ^ j.1)),
      Finset.finite_toSet _, eq_top_iff.mpr fun x _ ↦ ?_⟩)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨q, r, hf⟩ := hdiv f
  have hmk : Ideal.Quotient.mk (Ideal.span {g}) f =
      ∑ j : Fin b, r j • Ideal.Quotient.mk (Ideal.span {g}) (t ^ j.1) := by
    rw [hf, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g)),
      mul_zero, zero_add, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Algebra.smul_def]; rfl
  rw [hmk]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (r j)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))

/-- Noetherianity transfer from finite principal quotients over a Noetherian base ring `R`. -/
theorem isNoetherianRing_of_quotient_span_finite {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsNoetherianRing R]
    (hfin : ∀ g : A, g ≠ 0 → Module.Finite R (A ⧸ Ideal.span {g})) : IsNoetherianRing A :=
  isNoetherianRing_of_quotient_span_isNoetherianRing fun g hg ↦ by
    have : Module.Finite R (A ⧸ Ideal.span {g}) := hfin g hg
    exact IsNoetherianRing.of_finite R (A ⧸ Ideal.span {g})

/-- Faithfully flat descent of Noetherianity: if `S` is a faithfully flat Noetherian `R`-algebra,
then `R` is Noetherian. -/
theorem isNoetherianRing_of_faithfullyFlat (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsNoetherianRing S] : IsNoetherianRing R := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  exact RelHomClass.wellFounded
    ({ toFun := Ideal.map (algebraMap R S)
       map_rel' := fun {I J} hgt ↦ lt_of_le_of_ne (Ideal.map_mono hgt.le) fun hEq ↦
         hgt.ne (Ideal.map_injective_of_faithfullyFlat hEq) } :
      RelHom ((· > ·) : Ideal R → Ideal R → Prop) ((· > ·) : Ideal S → Ideal S → Prop))
    (IsNoetherian.wellFoundedGT (R := S) (M := S))

/-- Descent of faithful flatness along a common faithfully flat extension (Serre / Matsumura):
for commutative algebras `R → S → T` with `IsScalarTower R S T`, if `T` is faithfully flat over
both `R` and `S`, then `S` is faithfully flat over `R`. -/
theorem faithfullyFlat_of_faithfullyFlat_of_isScalarTower (R S T : Type*)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Module.FaithfullyFlat R T] [Module.FaithfullyFlat S T] :
    Module.FaithfullyFlat R S := by
  have hflat : Module.Flat R S := by
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf; change Function.Injective (LinearMap.baseChange S f)
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective S T]
    let eN : T ⊗[S] (S ⊗[R] N) ≃ₗ[T] T ⊗[R] N := AlgebraTensorModule.cancelBaseChange R S T T N
    let eN' : T ⊗[S] (S ⊗[R] N') ≃ₗ[T] T ⊗[R] N' := AlgebraTensorModule.cancelBaseChange R S T T N'
    have hcomp : (eN' : T ⊗[S] (S ⊗[R] N') → T ⊗[R] N') ∘ ((LinearMap.baseChange S f).lTensor T) =
        (f.lTensor T) ∘ eN := funext fun x ↦ by
      change eN' ((LinearMap.baseChange S f).lTensor T x) = (f.lTensor T) (eN x)
      induction x using TensorProduct.inductionOn with
      | tmul t sn =>
        induction sn using TensorProduct.inductionOn with
        | tmul s m => simp [eN, eN', AlgebraTensorModule.cancelBaseChange]
        | add sn₁ sn₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    have hinj := (Module.Flat.lTensor_preserves_injective_linearMap f hf).comp eN.injective
    rw [← hcomp] at hinj; exact Function.Injective.of_comp hinj
  refine ⟨fun m hm htop ↦ ?_⟩
  have hmap_S : m.map (algebraMap R S) = ⊤ := by
    rwa [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at htop
  have hmap_T : m.map (algebraMap R T) = ⊤ := by
    rw [IsScalarTower.algebraMap_eq R S T, ← Ideal.map_map, hmap_S, Ideal.map_top]
  exact Module.FaithfullyFlat.submodule_ne_top (R := R) (M := T) hm
    (by rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff]; exact hmap_T)

end AlgebraicDescent

end PaperLib.PowerSeries
