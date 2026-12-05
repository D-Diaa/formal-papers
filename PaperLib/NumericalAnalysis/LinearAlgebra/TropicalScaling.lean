module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Dist

/-!
# Tropical Roots, Dominance Regions, and Midpoint Scaling

For $a : \mathrm{Fin}(d + 1) \to \mathbb{R}$, this module develops the tropical polynomial
$T_a(r) = \max_{0 \le k \le d} a_k r^k$, coefficient weight sum $S_a(r) = \sum_{k=0}^d a_k r^k$,
upper convex hull chain of $(k, \log a_k)$, tropical roots and multiplicities, reversal symmetry,
dominance intervals, midpoint scaling with geometric coefficient decay, single-root normalization,
and a concrete degree-five witness.
-/

@[expose] public section

namespace TropicalScaling

/-! ### 1. Tropical Polynomial, Coefficient Weight Sum, Reversal, and Scaling -/

section TropicalPolyBasic
variable {d : ℕ} {a : Fin (d + 1) → ℝ}

/-- The tropical polynomial $T_a(r) = \max_{0 \le k \le d} a_k r^k$ of `a : Fin (d + 1) → ℝ`. -/
def tropicalPoly (a : Fin (d + 1) → ℝ) (r : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (d + 1) ↦ a k * r ^ k.1

theorem tropicalPoly_def (a : Fin (d + 1) → ℝ) (r : ℝ) :
    tropicalPoly a r = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ a k * r ^ k.1) := rfl

/-- Every monomial term $a_k r^k$ is bounded above by $T_a(r)$. -/
theorem le_tropicalPoly (a : Fin (d + 1) → ℝ) (r : ℝ) (k : Fin (d + 1)) :
    a k * r ^ k.1 ≤ tropicalPoly a r :=
  Finset.le_sup' (f := fun k : Fin (d + 1) ↦ a k * r ^ k.1) (Finset.mem_univ k)

@[grind =] theorem tropicalPoly_le_iff {r c : ℝ} :
    tropicalPoly a r ≤ c ↔ ∀ k : Fin (d + 1), a k * r ^ k.1 ≤ c := by simp [tropicalPoly_def]

/-- The maximum defining `tropicalPoly a r` is attained at some index `k : Fin (d + 1)`. -/
theorem exists_eq_tropicalPoly (a : Fin (d + 1) → ℝ) (r : ℝ) :
    ∃ k : Fin (d + 1), a k * r ^ k.1 = tropicalPoly a r :=
  let ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ a k * r ^ k.1)
  ⟨k, hk.symm⟩

/-- If $a_0 \ge 0$, then $T_a(r) \ge 0$ for every $r \in \mathbb{R}$. -/
theorem tropicalPoly_nonneg (ha0 : 0 ≤ a 0) (r : ℝ) : 0 ≤ tropicalPoly a r :=
  le_trans ha0 (by simpa using le_tropicalPoly a r 0)

/-- If $a_0 > 0$, then $T_a(r) > 0$ for every $r \in \mathbb{R}$. -/
theorem tropicalPoly_pos (ha0 : 0 < a 0) (r : ℝ) : 0 < tropicalPoly a r :=
  lt_of_lt_of_le ha0 (by simpa using le_tropicalPoly a r 0)

/-- The coefficient weight sum $S_a(r) = \sum_{k=0}^d a_k r^k$. -/
def coeffWeightSum (a : Fin (d + 1) → ℝ) (r : ℝ) : ℝ := ∑ k : Fin (d + 1), a k * r ^ k.1

theorem coeffWeightSum_def (a : Fin (d + 1) → ℝ) (r : ℝ) :
    coeffWeightSum a r = ∑ k : Fin (d + 1), a k * r ^ k.1 := rfl

/-- For nonnegative coefficients and $r \ge 0$, $S_a(r) \ge 0$. -/
theorem coeffWeightSum_nonneg (ha : ∀ k, 0 ≤ a k) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ coeffWeightSum a r := Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (pow_nonneg hr k.1)

/-- For nonnegative coefficients with $a_0 > 0$ and $r \ge 0$, $S_a(r) > 0$. -/
theorem coeffWeightSum_pos (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0) {r : ℝ} (hr : 0 ≤ r) :
    0 < coeffWeightSum a r :=
  lt_of_lt_of_le ha0 (by
    simpa [coeffWeightSum_def] using Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (ha k) (pow_nonneg hr k.1)) (Finset.mem_univ (0 : Fin (d + 1))))

/-- For nonnegative coefficients and $r \ge 0$, $T_a(r) \le S_a(r)$. -/
theorem tropicalPoly_le_coeffWeightSum (ha : ∀ k, 0 ≤ a k) {r : ℝ} (hr : 0 ≤ r) :
    tropicalPoly a r ≤ coeffWeightSum a r :=
  tropicalPoly_le_iff.mpr fun k ↦
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha j) (pow_nonneg hr j.1)) (Finset.mem_univ k)

/-- Unconditional upper bound $S_a(r) \le (d + 1) T_a(r)$. -/
theorem coeffWeightSum_le_mul_tropicalPoly (a : Fin (d + 1) → ℝ) (r : ℝ) :
    coeffWeightSum a r ≤ (d + 1 : ℝ) * tropicalPoly a r :=
  le_trans (Finset.sum_le_sum fun k _ ↦ le_tropicalPoly a r k)
    (by simp [Finset.sum_const, nsmul_eq_mul])

/-- The log-tropical polynomial $\phi_a(u) = \log T_a(e^u)$. -/
noncomputable def logTropicalPoly (a : Fin (d + 1) → ℝ) (u : ℝ) : ℝ :=
  Real.log (tropicalPoly a (Real.exp u))

theorem logTropicalPoly_def (a : Fin (d + 1) → ℝ) (u : ℝ) :
    logTropicalPoly a u = Real.log (tropicalPoly a (Real.exp u)) := rfl

/-- Each positive coefficient $a_k > 0$ satisfies $\log a_k + k u \le \phi_a(u)$. -/
theorem log_add_mul_le_logTropicalPoly {k : Fin (d + 1)} (hak : 0 < a k) (u : ℝ) :
    Real.log (a k) + (k.1 : ℝ) * u ≤ logTropicalPoly a u := by
  have hle := Real.log_le_log (mul_pos hak (pow_pos (Real.exp_pos u) k.1))
    (le_tropicalPoly a (Real.exp u) k)
  rwa [Real.log_mul hak.ne' (pow_pos (Real.exp_pos u) k.1).ne', Real.log_pow, Real.log_exp] at hle

/-- The log-tropical polynomial equals the maximum of $\log a_k + k u$ over $a_k > 0$. -/
theorem logTropicalPoly_eq_sup'_pos (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0) (u : ℝ) :
    let s := Finset.univ.filter fun k : Fin (d + 1) ↦ 0 < a k
    logTropicalPoly a u = s.sup' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ha0⟩⟩
      fun k ↦ Real.log (a k) + (k.1 : ℝ) * u := by
  intro s; refine le_antisymm ?_ (Finset.sup'_le _ _ fun k hk ↦
    log_add_mul_le_logTropicalPoly (Finset.mem_filter.mp hk).2 u)
  obtain ⟨k, hk⟩ := exists_eq_tropicalPoly a (Real.exp u)
  have hak : 0 < a k := (ha k).lt_of_ne' fun h0 ↦ by
    have hpos : 0 < a k * Real.exp u ^ k.1 := hk.symm ▸ tropicalPoly_pos ha0 _; simp [h0] at hpos
  rw [logTropicalPoly_def, ← hk, Real.log_mul hak.ne' (pow_pos (Real.exp_pos u) k.1).ne',
    Real.log_pow, Real.log_exp]
  exact Finset.le_sup' (f := fun k : Fin (d + 1) ↦ Real.log (a k) + (k.1 : ℝ) * u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak⟩)

/-- The reversed coefficient sequence $(\mathrm{rev}\, a)_k = a_{d - k}$. -/
def revSeq (a : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := fun k ↦ a k.rev

theorem revSeq_def (a : Fin (d + 1) → ℝ) : revSeq a = fun k ↦ a k.rev := rfl

@[simp, grind =] theorem revSeq_apply (a : Fin (d + 1) → ℝ) (k : Fin (d + 1)) :
    revSeq a k = a k.rev := rfl

@[simp, grind =] theorem revSeq_revSeq (a : Fin (d + 1) → ℝ) : revSeq (revSeq a) = a := by
  ext k; simp [revSeq_apply]

private lemma pow_eq_pow_mul_inv_pow_rev {r : ℝ} (hr : r ≠ 0) (k : Fin (d + 1)) :
    r ^ k.1 = r ^ d * (r⁻¹) ^ k.rev.1 := by
  rw [show r ^ d = r ^ k.1 * r ^ k.rev.1 by rw [← pow_add, Fin.val_rev]; congr 1; omega,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, mul_one]

/-- Tropical reversal identity: $T_{\mathrm{rev}\, a}(r) = r^d T_a(r^{-1})$ for $r > 0$. -/
theorem tropicalPoly_revSeq (a : Fin (d + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    tropicalPoly (revSeq a) r = r ^ d * tropicalPoly a r⁻¹ := by
  refine le_antisymm (tropicalPoly_le_iff.mpr fun k ↦ ?_) ?_
  · rw [revSeq_apply, pow_eq_pow_mul_inv_pow_rev hr.ne' k, ← mul_assoc, mul_comm (a k.rev),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_tropicalPoly a r⁻¹ k.rev) (pow_nonneg hr.le d)
  · obtain ⟨k, hk⟩ := exists_eq_tropicalPoly a r⁻¹
    have hle := le_tropicalPoly (revSeq a) r k.rev
    rw [revSeq_apply, Fin.rev_rev, pow_eq_pow_mul_inv_pow_rev hr.ne' k.rev, Fin.rev_rev] at hle
    rw [← hk]; linarith

/-- Weight-sum reversal identity: $S_{\mathrm{rev}\, a}(r) = r^d S_a(r^{-1})$ for $r \ne 0$. -/
theorem coeffWeightSum_revSeq (a : Fin (d + 1) → ℝ) {r : ℝ} (hr : r ≠ 0) :
    coeffWeightSum (revSeq a) r = r ^ d * coeffWeightSum a r⁻¹ := by
  rw [coeffWeightSum_def, coeffWeightSum_def, Finset.mul_sum]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
    simp only [Fin.revPerm_apply, revSeq_apply]; rw [pow_eq_pow_mul_inv_pow_rev hr k]; ring

/-- Scaled coefficient sequence $(\mathrm{scale}(\delta, \gamma, a))_k = \delta a_k \gamma^k$. -/
def scaleSeq (a : Fin (d + 1) → ℝ) (δ γ : ℝ) : Fin (d + 1) → ℝ := fun k ↦ δ * a k * γ ^ k.1

theorem scaleSeq_def (a : Fin (d + 1) → ℝ) (δ γ : ℝ) :
    scaleSeq a δ γ = fun k ↦ δ * a k * γ ^ k.1 := rfl

@[simp, grind =] theorem scaleSeq_apply (a : Fin (d + 1) → ℝ) (δ γ : ℝ) (k : Fin (d + 1)) :
    scaleSeq a δ γ k = δ * a k * γ ^ k.1 := rfl

/-- Scaling identity for the tropical polynomial when $\delta \ge 0$. -/
theorem tropicalPoly_scaleSeq (a : Fin (d + 1) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ r : ℝ) :
    tropicalPoly (scaleSeq a δ γ) r = δ * tropicalPoly a (γ * r) := by
  refine le_antisymm (tropicalPoly_le_iff.mpr fun k ↦ ?_) ?_
  · have hmul := mul_le_mul_of_nonneg_left (le_tropicalPoly a (γ * r) k) hδ
    rw [mul_pow] at hmul; rw [scaleSeq_apply]; linarith
  · obtain ⟨k, hk⟩ := exists_eq_tropicalPoly a (γ * r)
    have hle := le_tropicalPoly (scaleSeq a δ γ) r k
    rw [scaleSeq_apply] at hle; rw [← hk, mul_pow]; linarith

/-- Scaling identity for the coefficient weight sum. -/
theorem coeffWeightSum_scaleSeq (a : Fin (d + 1) → ℝ) (δ γ r : ℝ) :
    coeffWeightSum (scaleSeq a δ γ) r = δ * coeffWeightSum a (γ * r) := by
  rw [coeffWeightSum_def, coeffWeightSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [scaleSeq_apply, mul_pow]; ring

end TropicalPolyBasic

/-! ### 2. Tropical Root Ratios, Hull Slopes, and Upper Convex Hull Chains -/

section HullChain
variable {d : ℕ} {a : Fin (d + 1) → ℝ}

/-- The pairwise tropical root ratio $(a_i / a_j)^{1 / (j - i)}$. -/
noncomputable def tropicalRootRatio (a : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) : ℝ :=
  (a i / a j) ^ (1 / ((j.1 : ℝ) - (i.1 : ℝ)))

theorem tropicalRootRatio_def (a : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) :
    tropicalRootRatio a i j = (a i / a j) ^ (1 / ((j.1 : ℝ) - (i.1 : ℝ))) := rfl

/-- The tropical root ratio is strictly positive whenever $a_i > 0$ and $a_j > 0$. -/
theorem tropicalRootRatio_pos {i j : Fin (d + 1)} (hi : 0 < a i) (hj : 0 < a j) :
    0 < tropicalRootRatio a i j := Real.rpow_pos_of_pos (div_pos hi hj) _

/-- The secant slope $(\log a_j - \log a_i) / (j - i)$. -/
noncomputable def hullSlope (a : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) : ℝ :=
  (Real.log (a j) - Real.log (a i)) / ((j.1 : ℝ) - (i.1 : ℝ))

theorem hullSlope_def (a : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) :
    hullSlope a i j = (Real.log (a j) - Real.log (a i)) / ((j.1 : ℝ) - (i.1 : ℝ)) := rfl

/-- Exponential-slope identity: $\exp(-\sigma_{i,j}) = \alpha_{i,j}$ for $a_i, a_j > 0$. -/
theorem exp_neg_hullSlope {i j : Fin (d + 1)} (hi : 0 < a i) (hj : 0 < a j) :
    Real.exp (-hullSlope a i j) = tropicalRootRatio a i j := by
  rw [tropicalRootRatio_def, hullSlope_def, Real.rpow_def_of_pos (div_pos hi hj),
    Real.log_div hi.ne' hj.ne']; congr 1; ring

/-- Logarithmic form of `tropicalRootRatio`: $\log \alpha_{i,j} = -\sigma_{i,j}$. -/
theorem log_tropicalRootRatio {i j : Fin (d + 1)} (hi : 0 < a i) (hj : 0 < a j) :
    Real.log (tropicalRootRatio a i j) = -hullSlope a i j := by
  rw [← exp_neg_hullSlope hi hj, Real.log_exp]

private lemma sub_nat_pos {i j : Fin (d + 1)} (hij : i < j) :
    (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hij)

private lemma log_mul_pow {c r : ℝ} {k : ℕ} (hc : 0 < c) (hr : 0 < r) :
    Real.log (c * r ^ k) = Real.log c + (k : ℝ) * Real.log r := by
  rw [Real.log_mul hc.ne' (pow_pos hr k).ne', Real.log_pow]

/-- Equality of monomial terms at `tropicalRootRatio`: $a_i \alpha_{i,j}^i = a_j \alpha_{i,j}^j$. -/
theorem mul_pow_tropicalRootRatio_eq {i j : Fin (d + 1)} (hi : 0 < a i) (hj : 0 < a j)
    (hij : i < j) :
    a i * (tropicalRootRatio a i j) ^ i.1 = a j * (tropicalRootRatio a i j) ^ j.1 := by
  have hα := tropicalRootRatio_pos hi hj
  refine Real.log_injOn_pos (mul_pos hi (pow_pos hα _)) (mul_pos hj (pow_pos hα _)) ?_
  rw [log_mul_pow hi hα, log_mul_pow hj hα, log_tropicalRootRatio hi hj, hullSlope_def]
  field_simp [(sub_nat_pos hij).ne']; ring

/-- Monomial comparison vs. `tropicalRootRatio`: $a_i r^i \le a_j r^j \iff \alpha_{i,j} \le r$. -/
theorem mul_pow_le_mul_pow_iff_tropicalRootRatio_le {i j : Fin (d + 1)} (hi : 0 < a i)
    (hj : 0 < a j) (hij : i < j) {r : ℝ} (hr : 0 < r) :
    a i * r ^ i.1 ≤ a j * r ^ j.1 ↔ tropicalRootRatio a i j ≤ r := by
  rw [← Real.log_le_log_iff (mul_pos hi (pow_pos hr _)) (mul_pos hj (pow_pos hr _)),
    ← Real.log_le_log_iff (tropicalRootRatio_pos hi hj) hr, log_mul_pow hi hr, log_mul_pow hj hr,
    log_tropicalRootRatio hi hj, hullSlope_def, ← neg_div, div_le_iff₀ (sub_nat_pos hij)]
  constructor <;> intro h <;> linarith

/-- Monomial comparison vs. `tropicalRootRatio`: $a_j r^j \le a_i r^i \iff r \le \alpha_{i,j}$. -/
theorem mul_pow_le_mul_pow_iff_le_tropicalRootRatio {i j : Fin (d + 1)} (hi : 0 < a i)
    (hj : 0 < a j) (hij : i < j) {r : ℝ} (hr : 0 < r) :
    a j * r ^ j.1 ≤ a i * r ^ i.1 ↔ r ≤ tropicalRootRatio a i j := by
  rw [← Real.log_le_log_iff (mul_pos hj (pow_pos hr _)) (mul_pos hi (pow_pos hr _)),
    ← Real.log_le_log_iff hr (tropicalRootRatio_pos hi hj), log_mul_pow hi hr, log_mul_pow hj hr,
    log_tropicalRootRatio hi hj, hullSlope_def, ← neg_div, le_div_iff₀ (sub_nat_pos hij)]
  constructor <;> intro h <;> linarith

/-- Strict comparison of tropical root ratios is equivalent to reversed comparison of slopes. -/
theorem tropicalRootRatio_lt_iff_hullSlope_lt {i₁ j₁ i₂ j₂ : Fin (d + 1)} (hi₁ : 0 < a i₁)
    (hj₁ : 0 < a j₁) (hi₂ : 0 < a i₂) (hj₂ : 0 < a j₂) :
    tropicalRootRatio a i₁ j₁ < tropicalRootRatio a i₂ j₂ ↔
      hullSlope a i₂ j₂ < hullSlope a i₁ j₁ := by
  rw [← Real.log_lt_log_iff (tropicalRootRatio_pos hi₁ hj₁) (tropicalRootRatio_pos hi₂ hj₂),
    log_tropicalRootRatio hi₁ hj₁, log_tropicalRootRatio hi₂ hj₂, neg_lt_neg_iff]

/-- Equivalence between the multiplicative upper-envelope inequality and the logarithmic
supporting-line inequality at `tropicalRootRatio a i j`. -/
theorem mul_pow_tropicalRootRatio_le_iff_log_le {i j k : Fin (d + 1)} (hi : 0 < a i)
    (hj : 0 < a j) (hk : 0 < a k) :
    a k * (tropicalRootRatio a i j) ^ k.1 ≤ a i * (tropicalRootRatio a i j) ^ i.1 ↔
      Real.log (a k) ≤ Real.log (a i) + hullSlope a i j * ((k.1 : ℝ) - (i.1 : ℝ)) := by
  have hα := tropicalRootRatio_pos hi hj
  rw [← Real.log_le_log_iff (mul_pos hk (pow_pos hα _)) (mul_pos hi (pow_pos hα _)),
    log_mul_pow hk hα, log_mul_pow hi hα, log_tropicalRootRatio hi hj]
  constructor <;> intro h <;> linarith

/-- Equality version of `mul_pow_tropicalRootRatio_le_iff_log_le`. -/
theorem mul_pow_tropicalRootRatio_eq_iff_log_eq {i j k : Fin (d + 1)} (hi : 0 < a i)
    (hj : 0 < a j) (hk : 0 < a k) :
    a k * (tropicalRootRatio a i j) ^ k.1 = a i * (tropicalRootRatio a i j) ^ i.1 ↔
      Real.log (a k) = Real.log (a i) + hullSlope a i j * ((k.1 : ℝ) - (i.1 : ℝ)) := by
  have hα := tropicalRootRatio_pos hi hj
  rw [← Real.log_injOn_pos.eq_iff (mul_pos hk (pow_pos hα _)) (mul_pos hi (pow_pos hα _)),
    log_mul_pow hk hα, log_mul_pow hi hα, log_tropicalRootRatio hi hj]
  constructor <;> intro h <;> linarith

/-- Reversal inverts tropical root ratios. -/
theorem tropicalRootRatio_revSeq (a : Fin (d + 1) → ℝ) {i j : Fin (d + 1)} (hi : 0 < a i)
    (hj : 0 < a j) :
    tropicalRootRatio (revSeq a) j.rev i.rev = (tropicalRootRatio a i j)⁻¹ := by
  rw [tropicalRootRatio_def, tropicalRootRatio_def, revSeq_apply, revSeq_apply, Fin.rev_rev,
    Fin.rev_rev, Fin.val_rev, Fin.val_rev]; simp only [Nat.add_sub_add_right]
  rw [show ((d - i.1 : ℕ) : ℝ) - ((d - j.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) by
      rw [Nat.cast_sub (Nat.le_of_lt_succ i.2), Nat.cast_sub (Nat.le_of_lt_succ j.2)]; ring,
    ← Real.inv_rpow (div_pos hi hj).le, inv_div]

private lemma mul_pow_le_scale {c M r₁ r₂ : ℝ} {k m : ℕ} (hc : 0 ≤ c) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hpow : (r₂ / r₁) ^ k ≤ (r₂ / r₁) ^ m) (h : c * r₁ ^ k ≤ M * r₁ ^ m) :
    c * r₂ ^ k ≤ M * r₂ ^ m := by
  have hf : ∀ n, r₂ ^ n = r₁ ^ n * (r₂ / r₁) ^ n := fun _ ↦ by
    rw [← mul_pow, mul_div_cancel₀ _ hr₁.ne']
  rw [hf k, hf m, ← mul_assoc, ← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg (div_nonneg hr₂.le hr₁.le) k))
    (mul_le_mul_of_nonneg_left hpow (le_trans (mul_nonneg hc (pow_nonneg hr₁.le k)) h))

private lemma mul_pow_lt_scale {c M r₁ r₂ : ℝ} {k m : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hM : 0 < M) (hpow : (r₂ / r₁) ^ k ≤ (r₂ / r₁) ^ m) (h : c * r₁ ^ k < M * r₁ ^ m) :
    c * r₂ ^ k < M * r₂ ^ m := by
  have hf : ∀ n, r₂ ^ n = r₁ ^ n * (r₂ / r₁) ^ n := fun _ ↦ by
    rw [← mul_pow, mul_div_cancel₀ _ hr₁.ne']
  rw [hf k, hf m, ← mul_assoc, ← mul_assoc]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h (pow_pos (div_pos hr₂ hr₁) k))
    (mul_le_mul_of_nonneg_left hpow (mul_pos hM (pow_pos hr₁ m)).le)

/-- Predicate asserting that `v : List (Fin (d + 1))` is the strictly increasing vertex list of
the upper convex hull of $\{(k, \log a_k) : a_k > 0\}$. -/
def IsUpperHullChain (a : Fin (d + 1) → ℝ) (v : List (Fin (d + 1))) : Prop :=
  2 ≤ v.length ∧ v.head? = some 0 ∧ v.getLast? = some (Fin.last d) ∧ v.IsChain (· < ·) ∧
  (∀ k ∈ v, 0 < a k) ∧
  (∀ (i : ℕ) (h : i + 2 < v.length),
    tropicalRootRatio a v[i] v[i + 1] < tropicalRootRatio a v[i + 1] v[i + 2]) ∧
  (∀ (i : ℕ) (h : i + 1 < v.length) (k : Fin (d + 1)),
    a k * (tropicalRootRatio a v[i] v[i + 1]) ^ k.1 ≤
      a v[i] * (tropicalRootRatio a v[i] v[i + 1]) ^ (v[i]).1)

theorem isUpperHullChain_def (a : Fin (d + 1) → ℝ) (v : List (Fin (d + 1))) :
    IsUpperHullChain a v ↔
      2 ≤ v.length ∧ v.head? = some 0 ∧ v.getLast? = some (Fin.last d) ∧ v.IsChain (· < ·) ∧
      (∀ k ∈ v, 0 < a k) ∧
      (∀ (i : ℕ) (h : i + 2 < v.length),
        tropicalRootRatio a v[i] v[i + 1] < tropicalRootRatio a v[i + 1] v[i + 2]) ∧
      (∀ (i : ℕ) (h : i + 1 < v.length) (k : Fin (d + 1)),
        a k * (tropicalRootRatio a v[i] v[i + 1]) ^ k.1 ≤
          a v[i] * (tropicalRootRatio a v[i] v[i + 1]) ^ (v[i]).1) := Iff.rfl

/-- Strict monotonicity of indexed vertices in an upper hull chain. -/
theorem IsUpperHullChain.getElem_lt_getElem {v : List (Fin (d + 1))} (hv : IsUpperHullChain a v)
    {i j : ℕ} (hi : i < v.length) (hj : j < v.length) (hij : i < j) : v[i] < v[j] :=
  List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hv.2.2.2.1) i j hi hj hij

/-- The initial vertex of an upper hull chain is `0`. -/
theorem IsUpperHullChain.getElem_zero {v : List (Fin (d + 1))} (hv : IsUpperHullChain a v) :
    v[0]'(by have := hv.1; omega) = 0 := by
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hv.2.1; simp [ht]

/-- The final vertex of an upper hull chain is `Fin.last d`. -/
theorem IsUpperHullChain.getElem_last {v : List (Fin (d + 1))} (hv : IsUpperHullChain a v) :
    v[v.length - 1]'(by have := hv.1; omega) = Fin.last d := by
  have hne : v ≠ [] := fun h ↦ by have := hv.1; simp [h] at this
  have h := hv.2.2.1; rw [List.getLast?_eq_some_getLast hne] at h
  simpa [List.getLast_eq_getElem] using Option.some.inj h

/-- Positivity of $a_{v_i}$ for every vertex index $i$ of an upper hull chain. -/
theorem IsUpperHullChain.pos_getElem {v : List (Fin (d + 1))} (hv : IsUpperHullChain a v) {i : ℕ}
    (hi : i < v.length) : 0 < a v[i] := hv.2.2.2.2.1 v[i] (List.getElem_mem hi)

/-- Logarithmic supporting-line characterization of `IsUpperHullChain` for nonnegative `a`. -/
theorem isUpperHullChain_iff_log_hull (ha : ∀ k, 0 ≤ a k) (v : List (Fin (d + 1))) :
    IsUpperHullChain a v ↔
      2 ≤ v.length ∧ v.head? = some 0 ∧ v.getLast? = some (Fin.last d) ∧ v.IsChain (· < ·) ∧
      (∀ k ∈ v, 0 < a k) ∧
      (∀ (i : ℕ) (h : i + 2 < v.length),
        hullSlope a v[i + 1] v[i + 2] < hullSlope a v[i] v[i + 1]) ∧
      (∀ (i : ℕ) (h : i + 1 < v.length) (k : Fin (d + 1)), 0 < a k →
        Real.log (a k) ≤
          Real.log (a v[i]) + hullSlope a v[i] v[i + 1] * ((k.1 : ℝ) - (v[i]).1)) := by
  refine ⟨fun hv ↦ ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun i h ↦
      (tropicalRootRatio_lt_iff_hullSlope_lt (hv.pos_getElem (by omega)) (hv.pos_getElem (by omega))
        (hv.pos_getElem (by omega)) (hv.pos_getElem h)).mp (hv.2.2.2.2.2.1 i h), fun i h k hk ↦
      (mul_pow_tropicalRootRatio_le_iff_log_le (hv.pos_getElem (by omega)) (hv.pos_getElem h) hk).mp
        (hv.2.2.2.2.2.2 i h k)⟩,
    fun ⟨hlen, hhead, hlast, hchain, hpos, hslope, henv⟩ ↦
      ⟨hlen, hhead, hlast, hchain, hpos, fun i h ↦
        (tropicalRootRatio_lt_iff_hullSlope_lt (hpos _ (List.getElem_mem (by omega)))
          (hpos _ (List.getElem_mem (by omega))) (hpos _ (List.getElem_mem (by omega)))
          (hpos _ (List.getElem_mem h))).mpr (hslope i h), fun i h k ↦ ?_⟩⟩
  have hi := hpos v[i] (List.getElem_mem (by omega)); have hi1 := hpos v[i + 1] (List.getElem_mem h)
  rcases (ha k).eq_or_lt with h0 | hk
  · rw [← h0, zero_mul]; exact mul_nonneg hi.le (pow_nonneg (tropicalRootRatio_pos hi hi1).le _)
  · exact (mul_pow_tropicalRootRatio_le_iff_log_le hi hi1 hk).mpr (henv i h k hk)

private lemma hullSlope_mediant (a : Fin (d + 1) → ℝ) {u v w : Fin (d + 1)}
    (huv : u < v) (hvw : v < w) :
    ((w.1 : ℝ) - (u.1 : ℝ)) * hullSlope a u w =
      ((v.1 : ℝ) - (u.1 : ℝ)) * hullSlope a u v + ((w.1 : ℝ) - (v.1 : ℝ)) * hullSlope a v w := by
  simp only [hullSlope_def]
  field_simp [(sub_nat_pos (lt_trans huv hvw)).ne', (sub_nat_pos huv).ne', (sub_nat_pos hvw).ne']
  ring

private noncomputable def greedyNextVertex (a : Fin (d + 1) → ℝ) (cur : Fin (d + 1)) :
    Fin (d + 1) := by
  classical
  let s := Finset.univ.filter fun j : Fin (d + 1) ↦ cur < j ∧ 0 < a j
  exact if hs : s.Nonempty then
    let t := s.filter fun j ↦ hullSlope a cur j = s.sup' hs (hullSlope a cur)
    if ht : t.Nonempty then t.max' ht else Fin.last d
  else Fin.last d

private lemma greedyNextVertex_spec (had : 0 < a (Fin.last d)) {cur : Fin (d + 1)}
    (hcur : cur < Fin.last d) :
    cur < greedyNextVertex a cur ∧ 0 < a (greedyNextVertex a cur) ∧
    (∀ j, cur < j → 0 < a j → hullSlope a cur j ≤ hullSlope a cur (greedyNextVertex a cur)) ∧
    (∀ j, greedyNextVertex a cur < j → 0 < a j →
      hullSlope a cur j < hullSlope a cur (greedyNextVertex a cur)) := by
  classical
  set s := Finset.univ.filter fun j : Fin (d + 1) ↦ cur < j ∧ 0 < a j
  have hs : s.Nonempty := ⟨Fin.last d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcur, had⟩⟩
  set t := s.filter fun j ↦ hullSlope a cur j = s.sup' hs (hullSlope a cur)
  obtain ⟨j₀, hj₀, hM⟩ := Finset.exists_mem_eq_sup' hs (hullSlope a cur)
  have ht : t.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hM.symm⟩⟩
  rw [show greedyNextVertex a cur = t.max' ht by
    simp only [greedyNextVertex, s, t, hs, ht, ↓reduceDIte]]
  obtain ⟨hms, hseq⟩ := Finset.mem_filter.mp (Finset.max'_mem t ht)
  obtain ⟨_, hlt, hpos⟩ := Finset.mem_filter.mp hms
  refine ⟨hlt, hpos, fun j hj haj ↦ hseq ▸ Finset.le_sup' (f := hullSlope a cur)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, haj⟩), fun j hj haj ↦ ?_⟩
  have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hlt hj, haj⟩
  exact hseq ▸ lt_of_le_of_ne (Finset.le_sup' (f := hullSlope a cur) hjs) fun heq ↦
    not_lt_of_ge (Finset.le_max' t j (Finset.mem_filter.mpr ⟨hjs, heq⟩)) hj

private noncomputable def buildGreedyHull (a : Fin (d + 1) → ℝ) (had : 0 < a (Fin.last d))
    (cur : Fin (d + 1)) : List (Fin (d + 1)) :=
  if cur < Fin.last d then cur :: buildGreedyHull a had (greedyNextVertex a cur) else [cur]
termination_by d - cur.1
decreasing_by
  exact Nat.sub_lt_sub_left (by assumption) (greedyNextVertex_spec had (by assumption)).1

private lemma buildGreedyHull_props (had : 0 < a (Fin.last d)) (cur : Fin (d + 1))
    (hcur_pos : 0 < a cur) :
    (buildGreedyHull a had cur).head? = some cur ∧
    (buildGreedyHull a had cur).getLast? = some (Fin.last d) ∧
    (buildGreedyHull a had cur).IsChain (· < ·) ∧
    (∀ k ∈ buildGreedyHull a had cur, 0 < a k) ∧
    (∀ (i : ℕ) (h : i + 1 < (buildGreedyHull a had cur).length),
      (buildGreedyHull a had cur)[i + 1] = greedyNextVertex a (buildGreedyHull a had cur)[i]) := by
  by_cases h : cur < Fin.last d
  · have hspec := greedyNextVertex_spec had h; set nxt := greedyNextVertex a cur
    have ih := buildGreedyHull_props had nxt hspec.2.1
    simp only [show buildGreedyHull a had cur = cur :: buildGreedyHull a had nxt by
      rw [buildGreedyHull]; simp [h, nxt]]
    rcases List.head?_eq_some_iff.mp ih.1 with ⟨rest, hr⟩
    refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil (by simp [hr])]; exact ih.2.1,
      by rw [hr]; exact List.IsChain.cons_cons hspec.1 (hr ▸ ih.2.2.1),
      fun k hk ↦ (List.mem_cons.mp hk).elim (· ▸ hcur_pos) (ih.2.2.2.1 k), fun i hi ↦ ?_⟩
    cases i with
    | zero => simp [hr, nxt]
    | succ i' => exact ih.2.2.2.2 i' (by simpa using hi)
  · simp only [show buildGreedyHull a had cur = [cur] by rw [buildGreedyHull]; simp [h]]
    exact ⟨rfl, by simp [le_antisymm (Fin.le_last cur) (not_lt.mp h)], List.IsChain.singleton cur,
      fun k hk ↦ (List.mem_singleton.mp hk) ▸ hcur_pos, fun _ hi ↦ by simp at hi⟩
termination_by d - cur.1
decreasing_by exact Nat.sub_lt_sub_left h (greedyNextVertex_spec had h).1

private lemma isUpperHullChain_step_spec {v : List (Fin (d + 1))} (hv : IsUpperHullChain a v)
    {m : ℕ} (hm : m + 1 < v.length) :
    (∀ k, v[m] < k → 0 < a k → hullSlope a v[m] k ≤ hullSlope a v[m] v[m + 1]) ∧
    (∀ k, v[m + 1] < k → 0 < a k → hullSlope a v[m] k < hullSlope a v[m] v[m + 1]) := by
  refine ⟨fun k hk hak ↦ ?_, fun k hk hak ↦ ?_⟩
  · have := (mul_pow_tropicalRootRatio_le_iff_log_le (hv.pos_getElem (by omega))
      (hv.pos_getElem hm) hak).mp (hv.2.2.2.2.2.2 m hm k)
    rw [hullSlope_def, div_le_iff₀ (sub_nat_pos hk)]; linarith
  · have hm2 : m + 2 < v.length := by
      by_contra hge
      have hlast : v[m + 1] = Fin.last d := by
        simpa [show m + 1 = v.length - 1 by omega] using hv.getElem_last
      exact not_lt_of_ge (Fin.le_last k) (hlast ▸ hk)
    have hsl := (tropicalRootRatio_lt_iff_hullSlope_lt (hv.pos_getElem (by omega))
      (hv.pos_getElem hm) (hv.pos_getElem hm) (hv.pos_getElem hm2)).mp (hv.2.2.2.2.2.1 m hm2)
    have := (mul_pow_tropicalRootRatio_le_iff_log_le (hv.pos_getElem hm) (hv.pos_getElem hm2)
      hak).mp (hv.2.2.2.2.2.2 (m + 1) hm2 k)
    have hvu := hv.getElem_lt_getElem (i := m) (j := m + 1) (by omega) hm (by omega)
    have : Real.log (a v[m + 1]) - Real.log (a v[m]) =
        hullSlope a v[m] v[m + 1] * ((v[m + 1].1 : ℝ) - (v[m].1 : ℝ)) := by
      rw [hullSlope_def, div_mul_cancel₀ _ (sub_nat_pos hvu).ne']
    have := mul_lt_mul_of_pos_right hsl (sub_nat_pos hk)
    rw [hullSlope_def, div_lt_iff₀ (sub_nat_pos (lt_trans hvu hk))]; linarith

/-- Uniqueness of the upper convex hull chain. -/
theorem isUpperHullChain_unique {v w : List (Fin (d + 1))} (hv : IsUpperHullChain a v)
    (hw : IsUpperHullChain a w) : v = w := by
  have hstep : ∀ {u₁ u₂ : List (Fin (d + 1))}, IsUpperHullChain a u₁ → IsUpperHullChain a u₂ →
      ∀ m (hm1 : m + 1 < u₁.length) (hm2 : m + 1 < u₂.length),
        u₁[m]'(by omega) = u₂[m]'(by omega) → ¬ u₁[m + 1] < u₂[m + 1] :=
    fun {u₁ u₂} hu₁ hu₂ m hm1 hm2 hm hlt ↦ by
      have h1 := (isUpperHullChain_step_spec hu₁ hm1).2 u₂[m + 1] hlt (hu₂.pos_getElem hm2)
      have h2 := (isUpperHullChain_step_spec hu₂ hm2).1 u₁[m + 1]
        (hm ▸ hu₁.getElem_lt_getElem (by omega) hm1 (by omega)) (hu₁.pos_getElem hm1)
      rw [← hm] at h2; exact not_lt_of_ge h2 h1
  have heq : ∀ n (hnv : n < v.length) (hnw : n < w.length), v[n] = w[n] := fun n ↦ by
    induction n with
    | zero => intro _ _; rw [hv.getElem_zero, hw.getElem_zero]
    | succ m ih =>
      intro hmv hmw; have hm := ih (by omega) (by omega)
      exact le_antisymm (not_lt.mp (hstep hw hv m hmw hmv hm.symm))
        (not_lt.mp (hstep hv hw m hmv hmw hm))
  have hne : ∀ {u₁ u₂ : List (Fin (d + 1))}, IsUpperHullChain a u₁ → IsUpperHullChain a u₂ →
      (∀ n (h1 : n < u₁.length) (h2 : n < u₂.length), u₁[n] = u₂[n]) → ¬ u₁.length < u₂.length :=
    fun {u₁ u₂} hu₁ hu₂ he hlt ↦ by
      have := hu₁.1; have := hu₂.1
      have h2 := hu₂.getElem_lt_getElem (i := u₁.length - 1) (j := u₂.length - 1)
        (by omega) (by omega) (by omega)
      rw [← he (u₁.length - 1) (by omega) (by omega), hu₁.getElem_last, hu₂.getElem_last] at h2
      exact lt_irrefl _ h2
  exact List.ext_getElem (le_antisymm (not_lt.mp (hne hw hv fun n h1 h2 ↦ (heq n h2 h1).symm))
    (not_lt.mp (hne hv hw heq))) heq

private lemma isUpperHullChain_buildGreedyHull (hd : 1 ≤ d) (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0)
    (had : 0 < a (Fin.last d)) : IsUpperHullChain a (buildGreedyHull a had 0) := by
  have hp := buildGreedyHull_props had 0 ha0; set v := buildGreedyHull a had 0 with hv_def
  rcases List.head?_eq_some_iff.mp (by simpa [← hv_def] using hp.1) with ⟨t, ht⟩
  have hne : v ≠ [] := by simp [ht]
  have hlen : 2 ≤ v.length := by
    by_contra hlt
    have h1 : v.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    have h0 : x = 0 := Option.some.inj (by simpa [← hv_def, hx] using hp.1)
    have hd' : x = Fin.last d := Option.some.inj (by simpa [← hv_def, hx] using hp.2.1)
    have : (0 : ℕ) = d := by simpa using congrArg Fin.val (h0.symm.trans hd')
    omega
  have hget_lt : ∀ {i j : ℕ} (hi : i < v.length) (hj : j < v.length), i < j → v[i] < v[j] :=
    fun hi hj hij ↦
      List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hp.2.2.1) _ _ hi hj hij
  have hget_last : v[v.length - 1]'(by omega) = Fin.last d := by
    have h := hp.2.1; rw [← hv_def, List.getLast?_eq_some_getLast hne] at h
    simpa [List.getLast_eq_getElem] using Option.some.inj h
  have hget_zero : v[0]'(by omega) = 0 := by simp [ht]
  have hnext : ∀ (i : ℕ) (h : i + 1 < v.length), v[i + 1] = greedyNextVertex a v[i] := by
    simpa [← hv_def] using hp.2.2.2.2
  have hlt_last : ∀ (i : ℕ) (h : i + 1 < v.length), v[i] < Fin.last d := fun i h ↦
    hget_last ▸ hget_lt (i := i) (j := v.length - 1) (by omega) (by omega) (by omega)
  have hslope_dec : ∀ (i : ℕ) (h : i + 2 < v.length),
      hullSlope a v[i + 1] v[i + 2] < hullSlope a v[i] v[i + 1] := fun i h ↦ by
    have hspec := greedyNextVertex_spec had (hlt_last i (by omega)); have hnxt := hnext i (by omega)
    have hv01 := hget_lt (i := i) (j := i + 1) (by omega) (by omega) (by omega)
    have hv12 := hget_lt (i := i + 1) (j := i + 2) (by omega) h (by omega)
    have : hullSlope a v[i] v[i + 2] < hullSlope a v[i] v[i + 1] := by
      rw [hnxt]; exact hspec.2.2.2 v[i + 2] (hnxt ▸ hv12) (hp.2.2.2.1 _ (List.getElem_mem h))
    have := hullSlope_mediant a hv01 hv12; have := sub_nat_pos hv01; have := sub_nat_pos hv12
    nlinarith
  have henv : ∀ (i : ℕ) (hi : i + 1 < v.length) (k : Fin (d + 1)), 0 < a k →
      Real.log (a k) ≤ Real.log (a v[i]) + hullSlope a v[i] v[i + 1] * ((k.1 : ℝ) - (v[i]).1) := by
    intro i; induction i with
    | zero =>
      intro hi k hak; rcases (Fin.zero_le k).eq_or_lt with rfl | hgt
      · simp [hget_zero]
      · have hgt' : v[0] < k := by rwa [hget_zero]
        have hle : hullSlope a v[0] k ≤ hullSlope a v[0] v[1] := by
          rw [hnext 0 hi]; exact (greedyNextVertex_spec had (hlt_last 0 hi)).2.2.1 k hgt' hak
        rw [hullSlope_def, div_le_iff₀ (sub_nat_pos hgt')] at hle; linarith
    | succ m ih =>
      intro hm k hak; rcases lt_trichotomy k v[m + 1] with hlt | heq | hgt
      · have := ih (by omega) k hak
        have hvm := hget_lt (i := m) (j := m + 1) (by omega) (by omega) (by omega)
        have : Real.log (a v[m + 1]) - Real.log (a v[m]) =
            hullSlope a v[m] v[m + 1] * ((v[m + 1].1 : ℝ) - (v[m].1 : ℝ)) := by
          rw [hullSlope_def, div_mul_cancel₀ _ (sub_nat_pos hvm).ne']
        have := mul_le_mul_of_nonneg_right (hslope_dec m hm).le (sub_nat_pos hlt).le; linarith
      · rw [heq]; linarith
      · have hle : hullSlope a v[m + 1] k ≤ hullSlope a v[m + 1] v[m + 2] := by
          rw [hnext (m + 1) hm]
          exact (greedyNextVertex_spec had (hlt_last (m + 1) hm)).2.2.1 k hgt hak
        rw [hullSlope_def, div_le_iff₀ (sub_nat_pos hgt)] at hle; linarith
  exact (isUpperHullChain_iff_log_hull ha v).mpr
    ⟨hlen, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hslope_dec, henv⟩

/-- Existence and uniqueness of the upper convex hull chain for $d \ge 1$, nonnegative `a`,
$a_0 > 0$, and $a_d > 0$. -/
theorem existsUnique_isUpperHullChain (hd : 1 ≤ d) (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0)
    (had : 0 < a (Fin.last d)) : ∃! v, IsUpperHullChain a v :=
  ⟨buildGreedyHull a had 0, isUpperHullChain_buildGreedyHull hd ha ha0 had,
    fun _ hw ↦ isUpperHullChain_unique hw (isUpperHullChain_buildGreedyHull hd ha ha0 had)⟩

/-- Canonical list of upper convex hull vertex indices (empty if no hull chain exists). -/
noncomputable def upperHullVertices (a : Fin (d + 1) → ℝ) : List (Fin (d + 1)) := by
  classical exact if h : ∃ v, IsUpperHullChain a v then h.choose else []

/-- If `v` is an upper hull chain for `a`, then `upperHullVertices a = v`. -/
theorem upperHullVertices_eq_of_isUpperHullChain {v : List (Fin (d + 1))}
    (hv : IsUpperHullChain a v) : upperHullVertices a = v := by
  classical have hex : ∃ w, IsUpperHullChain a w := ⟨v, hv⟩
  rw [show upperHullVertices a = hex.choose by simp [upperHullVertices, hex]]
  exact isUpperHullChain_unique hex.choose_spec hv

/-- The number of distinct tropical roots $s = |v| - 1$. -/
noncomputable def tropicalRootCount (a : Fin (d + 1) → ℝ) : ℕ := (upperHullVertices a).length - 1

theorem tropicalRootCount_def (a : Fin (d + 1) → ℝ) :
    tropicalRootCount a = (upperHullVertices a).length - 1 := rfl

/-- The strictly increasing list of distinct tropical roots $\alpha_1 < \dots < \alpha_s$. -/
noncomputable def tropicalRoots (a : Fin (d + 1) → ℝ) : List ℝ :=
  List.zipWith (tropicalRootRatio a) (upperHullVertices a) (upperHullVertices a).tail

theorem tropicalRoots_def (a : Fin (d + 1) → ℝ) : tropicalRoots a =
    List.zipWith (tropicalRootRatio a) (upperHullVertices a) (upperHullVertices a).tail := rfl

@[simp, grind =] theorem length_tropicalRoots (a : Fin (d + 1) → ℝ) :
    (tropicalRoots a).length = tropicalRootCount a := by
  rw [tropicalRoots_def, tropicalRootCount_def, List.length_zipWith, List.length_tail]; omega

/-- Indexing formula for `tropicalRoots a`. -/
theorem tropicalRoots_getElem (a : Fin (d + 1) → ℝ) {i : ℕ} (hi : i < (tropicalRoots a).length) :
    (tropicalRoots a)[i] = tropicalRootRatio a
      ((upperHullVertices a)[i]'(by rw [length_tropicalRoots, tropicalRootCount_def] at hi; omega))
      ((upperHullVertices a)[i + 1]'(by
        rw [length_tropicalRoots, tropicalRootCount_def] at hi; omega)) := by
  simp [tropicalRoots_def, List.getElem_zipWith]

/-- The list of tropical root multiplicities $m_i = v_i - v_{i - 1}$. -/
noncomputable def tropicalMultiplicities (a : Fin (d + 1) → ℝ) : List ℕ :=
  List.zipWith (fun i j ↦ j.1 - i.1) (upperHullVertices a) (upperHullVertices a).tail

theorem tropicalMultiplicities_def (a : Fin (d + 1) → ℝ) : tropicalMultiplicities a =
    List.zipWith (fun i j ↦ j.1 - i.1) (upperHullVertices a) (upperHullVertices a).tail := rfl

@[simp, grind =] theorem length_tropicalMultiplicities (a : Fin (d + 1) → ℝ) :
    (tropicalMultiplicities a).length = tropicalRootCount a := by
  rw [tropicalMultiplicities_def, tropicalRootCount_def, List.length_zipWith, List.length_tail]
  omega

/-- Indexing formula for `tropicalMultiplicities a`. -/
theorem tropicalMultiplicities_getElem (a : Fin (d + 1) → ℝ) {i : ℕ}
    (hi : i < (tropicalMultiplicities a).length) : (tropicalMultiplicities a)[i] =
      ((upperHullVertices a)[i + 1]'(by
        rw [length_tropicalMultiplicities, tropicalRootCount_def] at hi; omega)).1 -
      ((upperHullVertices a)[i]'(by
        rw [length_tropicalMultiplicities, tropicalRootCount_def] at hi; omega)).1 := by
  simp [tropicalMultiplicities_def, List.getElem_zipWith]

private lemma sum_zipWith_sub_tail :
    ∀ (l : List (Fin (d + 1))) (hne : l ≠ []), l.IsChain (· < ·) →
      (List.zipWith (fun i j ↦ j.1 - i.1) l l.tail).sum + (l.head hne).1 = (l.getLast hne).1
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp
  | x :: y :: rest, _, hch => by
    have hxy : x < y := List.IsChain.rel hch; have hxy' : x.1 < y.1 := hxy
    have ih := sum_zipWith_sub_tail (y :: rest) (List.cons_ne_nil y rest) (List.IsChain.tail hch)
    simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons, List.head_cons,
      List.getLast_cons (List.cons_ne_nil y rest)] at ih ⊢; omega

/-- Reversal symmetry of upper convex hull chains. -/
theorem isUpperHullChain_revSeq {v : List (Fin (d + 1))} (hv : IsUpperHullChain a v) :
    IsUpperHullChain (revSeq a) (v.reverse.map Fin.rev) := by
  have hratio : ∀ (i : ℕ) (h : i + 1 < (v.reverse.map Fin.rev).length),
      tropicalRootRatio (revSeq a) (v.reverse.map Fin.rev)[i] (v.reverse.map Fin.rev)[i + 1] =
        (tropicalRootRatio a (v[v.length - 2 - i]'(by simp at h; omega))
          (v[v.length - 1 - i]'(by simp at h; omega)))⁻¹ := fun i h ↦ by
    have hi : i + 1 < v.length := by simpa using h
    simp only [List.getElem_map, List.getElem_reverse,
      show v.length - 1 - (i + 1) = v.length - 2 - i by omega]
    exact tropicalRootRatio_revSeq a (hv.pos_getElem (by omega)) (hv.pos_getElem (by omega))
  refine ⟨by simpa using hv.1, by rw [List.head?_map, List.head?_reverse, hv.2.2.1]; simp,
    by rw [List.getLast?_map, List.getLast?_reverse, hv.2.1]; simp,
    by rw [List.isChain_iff_pairwise, List.pairwise_map, List.pairwise_reverse]
       exact (List.isChain_iff_pairwise.mp hv.2.2.2.1).imp fun h ↦ Fin.rev_lt_rev.mpr h,
    fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      rw [revSeq_apply, Fin.rev_rev]; exact hv.2.2.2.2.1 m (List.mem_reverse.mp hm), ?_, ?_⟩
  · intro i h; have hi : i + 2 < v.length := by simpa using h
    rw [hratio i (by omega), hratio (i + 1) h]
    have hlt := hv.2.2.2.2.2.1 (v.length - 3 - i) (by omega)
    simp only [show v.length - 3 - i + 1 = v.length - 2 - i by omega,
      show v.length - 3 - i + 2 = v.length - 1 - i by omega,
      show v.length - 2 - (i + 1) = v.length - 3 - i by omega,
      show v.length - 1 - (i + 1) = v.length - 2 - i by omega] at hlt ⊢
    exact inv_strictAnti₀ (tropicalRootRatio_pos (hv.pos_getElem (by omega))
      (hv.pos_getElem (by omega))) hlt
  · intro i h k; have hi : i + 1 < v.length := by simpa using h
    rw [hratio i h]; set j := v.length - 2 - i; have hj1 : j + 1 = v.length - 1 - i := by omega
    set α := tropicalRootRatio a (v[j]'(by omega)) (v[j + 1]'(by omega))
    have hα := tropicalRootRatio_pos (hv.pos_getElem (i := j) (by omega))
      (hv.pos_getElem (i := j + 1) (by omega))
    have henv := hv.2.2.2.2.2.2 j (by omega) k.rev
    rw [mul_pow_tropicalRootRatio_eq (hv.pos_getElem (i := j) (by omega))
      (hv.pos_getElem (i := j + 1) (by omega))
      (hv.getElem_lt_getElem (i := j) (j := j + 1) (by omega) (by omega) (by omega))] at henv
    simp only [List.getElem_map, List.getElem_reverse, revSeq_apply, Fin.rev_rev, ← hj1]
    rw [show (α⁻¹) ^ k.1 = (α⁻¹) ^ d * α ^ k.rev.1 by
        simpa using pow_eq_pow_mul_inv_pow_rev (inv_ne_zero hα.ne') k,
      show (α⁻¹) ^ (v[j + 1]'(by omega)).rev.1 = (α⁻¹) ^ d * α ^ (v[j + 1]'(by omega)).1 by
        simpa using pow_eq_pow_mul_inv_pow_rev (inv_ne_zero hα.ne') (v[j + 1]'(by omega)).rev]
    have := mul_le_mul_of_nonneg_left henv (pow_nonneg (inv_nonneg.mpr hα.le) d); linarith

end HullChain

section CanonicalHull
variable {d : ℕ} {a : Fin (d + 1) → ℝ}
variable (hd : 1 ≤ d) (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0) (had : 0 < a (Fin.last d))
include hd ha ha0 had

/-- `upperHullVertices a` is an upper convex hull chain. -/
theorem isUpperHullChain_upperHullVertices : IsUpperHullChain a (upperHullVertices a) := by
  obtain ⟨v, hv, _⟩ := existsUnique_isUpperHullChain hd ha ha0 had
  rwa [upperHullVertices_eq_of_isUpperHullChain hv]

/-- There is at least one tropical root. -/
theorem one_le_tropicalRootCount : 1 ≤ tropicalRootCount a := by
  have := (isUpperHullChain_upperHullVertices hd ha ha0 had).1; rw [tropicalRootCount_def]; omega

/-- Length of `upperHullVertices a` in terms of `tropicalRootCount a`. -/
theorem length_upperHullVertices : (upperHullVertices a).length = tropicalRootCount a + 1 := by
  have := (isUpperHullChain_upperHullVertices hd ha ha0 had).1; rw [tropicalRootCount_def]; omega

/-- Every tropical root is strictly positive. -/
theorem tropicalRoots_pos {i : ℕ} (hi : i < (tropicalRoots a).length) :
    0 < (tropicalRoots a)[i] := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  rw [tropicalRoots_getElem a hi]; rw [length_tropicalRoots, tropicalRootCount_def] at hi
  exact tropicalRootRatio_pos (hv.pos_getElem (by omega)) (hv.pos_getElem (by omega))

/-- The tropical roots are strictly increasing. -/
theorem tropicalRoots_strictMono {i j : ℕ} (hi : i < (tropicalRoots a).length)
    (hj : j < (tropicalRoots a).length) (hij : i < j) :
    (tropicalRoots a)[i] < (tropicalRoots a)[j] := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hstep : ∀ k (hk : k + 1 < (tropicalRoots a).length),
      (tropicalRoots a)[k] < (tropicalRoots a)[k + 1] := fun k hk ↦ by
    rw [tropicalRoots_getElem a (by omega), tropicalRoots_getElem a hk]
    exact hv.2.2.2.2.2.1 k (by rw [length_tropicalRoots, tropicalRootCount_def] at hk; omega)
  exact Nat.le_induction (fun h ↦ hstep i h)
    (fun m _ ih hmj ↦ lt_trans (ih (by omega)) (hstep m hmj)) j (Nat.succ_le_of_lt hij) hj

/-- The tropical root multiplicities sum to the degree $d$. -/
theorem sum_tropicalMultiplicities : (tropicalMultiplicities a).sum = d := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hne : upperHullVertices a ≠ [] := fun h ↦ by have := hv.1; simp [h] at this
  have hsum := sum_zipWith_sub_tail (upperHullVertices a) hne hv.2.2.2.1
  have hhead : (upperHullVertices a).head hne = 0 :=
    Option.some.inj (by have h := hv.2.1; rwa [List.head?_eq_some_head hne] at h)
  have hlast : (upperHullVertices a).getLast hne = Fin.last d :=
    Option.some.inj (by have h := hv.2.2.1; rwa [List.getLast?_eq_some_getLast hne] at h)
  rw [tropicalMultiplicities_def]; rw [hhead, hlast] at hsum; simpa using hsum

private lemma hull_segment_endpoint_eq {i : ℕ} (hi : i < tropicalRootCount a) :
    have hlen := length_upperHullVertices hd ha ha0 had
    a ((upperHullVertices a)[i]'(by omega)) *
      ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; exact hi)) ^
        ((upperHullVertices a)[i]'(by omega)).1 =
    a ((upperHullVertices a)[i + 1]'(by omega)) *
      ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; exact hi)) ^
        ((upperHullVertices a)[i + 1]'(by omega)).1 := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  rw [tropicalRoots_getElem a (by rw [length_tropicalRoots]; exact hi)]
  exact mul_pow_tropicalRootRatio_eq (hv.pos_getElem (by omega)) (hv.pos_getElem (by omega))
    (hv.getElem_lt_getElem (by omega) (by omega) (by omega))

/-- On $(0, \alpha_1]$, the constant term $a_0$ dominates $T_a(r)$. -/
theorem tropicalPoly_eq_zero_of_le_first {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ (tropicalRoots a)[0]'(by
      rw [length_tropicalRoots]; exact one_le_tropicalRootCount hd ha ha0 had)) :
    tropicalPoly a r = a 0 := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have h0lt : 0 < (tropicalRoots a).length := by
    rw [length_tropicalRoots]; exact one_le_tropicalRootCount hd ha ha0 had
  have hα0 := tropicalRoots_pos hd ha ha0 had h0lt
  refine le_antisymm (tropicalPoly_le_iff.mpr fun k ↦ ?_) (by simpa using le_tropicalPoly a r 0)
  have henv := hv.2.2.2.2.2.2 0 (by have := hv.1; omega) k
  rw [hv.getElem_zero] at henv; rw [tropicalRoots_getElem a h0lt, hv.getElem_zero] at hr hα0
  simpa using mul_pow_le_scale (ha k) hα0 hr0
    (pow_le_pow_of_le_one (div_nonneg hr0.le hα0.le) ((div_le_one hα0).mpr hr) (Nat.zero_le _)) henv

/-- Between consecutive tropical roots $\alpha_i \le r \le \alpha_{i+1}$, the common interior
hull vertex term $a_{v_{i+1}} r^{v_{i+1}}$ dominates $T_a(r)$. -/
theorem tropicalPoly_eq_vertex_of_mem_Icc {i : ℕ} (hi : i + 1 < tropicalRootCount a) {r : ℝ}
    (hr1 : (tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega) ≤ r)
    (hr2 : r ≤ (tropicalRoots a)[i + 1]'(by rw [length_tropicalRoots]; omega)) :
    tropicalPoly a r =
      a ((upperHullVertices a)[i + 1]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)) *
        r ^ ((upperHullVertices a)[i + 1]'(by
          rw [length_upperHullVertices hd ha ha0 had]; omega)).1 := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  set j := (upperHullVertices a)[i + 1]'(by omega)
  have hα1 := tropicalRoots_pos hd ha ha0 had (i := i) (by rw [length_tropicalRoots]; omega)
  have hα2 := tropicalRoots_pos hd ha ha0 had (i := i + 1) (by rw [length_tropicalRoots]; omega)
  have hrpos := lt_of_lt_of_le hα1 hr1
  refine le_antisymm (tropicalPoly_le_iff.mpr fun k ↦ ?_) (le_tropicalPoly a r j)
  rcases le_total k j with hkj | hjk
  · have henv := hv.2.2.2.2.2.2 i (by omega) k
    rw [← tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega),
      hull_segment_endpoint_eq hd ha ha0 had (by omega)] at henv
    exact mul_pow_le_scale (ha k) hα1 hrpos (pow_le_pow_right₀ ((one_le_div hα1).mpr hr1) hkj) henv
  · have henv := hv.2.2.2.2.2.2 (i + 1) (by omega) k
    rw [← tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)] at henv
    exact mul_pow_le_scale (ha k) hα2 hrpos
      (pow_le_pow_of_le_one (div_nonneg hrpos.le hα2.le) ((div_le_one hα2).mpr hr2) hjk) henv

/-- For $r \ge \alpha_s$, the leading term $a_d r^d$ dominates $T_a(r)$. -/
theorem tropicalPoly_eq_last_of_last_le {r : ℝ}
    (hr : (tropicalRoots a)[tropicalRootCount a - 1]'(by
      rw [length_tropicalRoots]; have := one_le_tropicalRootCount hd ha ha0 had; omega) ≤ r) :
    tropicalPoly a r = a (Fin.last d) * r ^ d := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hs := one_le_tropicalRootCount hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had; set s := tropicalRootCount a
  have hα := tropicalRoots_pos hd ha ha0 had (i := s - 1) (by rw [length_tropicalRoots]; omega)
  refine le_antisymm (tropicalPoly_le_iff.mpr fun k ↦ ?_)
    (by simpa [Fin.val_last] using le_tropicalPoly a r (Fin.last d))
  have henv := hv.2.2.2.2.2.2 (s - 1) (by omega) k
  rw [← tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega),
    hull_segment_endpoint_eq hd ha ha0 had (by omega)] at henv
  have hlast : (upperHullVertices a)[s - 1 + 1]'(by omega) = Fin.last d := by
    simpa [show s - 1 + 1 = (upperHullVertices a).length - 1 by omega] using hv.getElem_last
  exact mul_pow_le_scale (ha k) hα (lt_of_lt_of_le hα hr)
    (pow_le_pow_right₀ ((one_le_div hα).mpr hr) (Nat.le_of_lt_succ k.2))
    (by simpa [hlast, Fin.val_last] using henv)

/-- Reversal symmetry of `upperHullVertices`. -/
theorem upperHullVertices_revSeq :
    upperHullVertices (revSeq a) = (upperHullVertices a).reverse.map Fin.rev :=
  upperHullVertices_eq_of_isUpperHullChain
    (isUpperHullChain_revSeq (isUpperHullChain_upperHullVertices hd ha ha0 had))

/-- Reversal preserves `tropicalRootCount`. -/
theorem tropicalRootCount_revSeq : tropicalRootCount (revSeq a) = tropicalRootCount a := by
  simp [tropicalRootCount_def, upperHullVertices_revSeq hd ha ha0 had]

/-- Reversal inverts and reverses `tropicalRoots`. -/
theorem tropicalRoots_revSeq :
    tropicalRoots (revSeq a) = (tropicalRoots a).reverse.map Inv.inv := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlv := length_upperHullVertices hd ha ha0 had
  refine List.ext_getElem (by simp [tropicalRootCount_revSeq hd ha ha0 had]) fun i hi1 _ ↦ ?_
  have hs : i < tropicalRootCount a := by
    rwa [length_tropicalRoots, tropicalRootCount_revSeq hd ha ha0 had] at hi1
  rw [tropicalRoots_getElem (revSeq a) hi1, List.getElem_map, List.getElem_reverse,
    tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)]
  simp only [upperHullVertices_revSeq hd ha ha0 had, List.getElem_map, List.getElem_reverse,
    length_tropicalRoots, show (upperHullVertices a).length - 1 - (i + 1) =
      tropicalRootCount a - 1 - i by omega,
    show (upperHullVertices a).length - 1 - i = tropicalRootCount a - 1 - i + 1 by omega]
  exact tropicalRootRatio_revSeq a (hv.pos_getElem (by omega)) (hv.pos_getElem (by omega))

/-- Reversal reverses `tropicalMultiplicities`. -/
theorem tropicalMultiplicities_revSeq :
    tropicalMultiplicities (revSeq a) = (tropicalMultiplicities a).reverse := by
  have hlv := length_upperHullVertices hd ha ha0 had
  refine List.ext_getElem (by simp [tropicalRootCount_revSeq hd ha ha0 had]) fun i hi1 _ ↦ ?_
  have hs : i < tropicalRootCount a := by
    rwa [length_tropicalMultiplicities, tropicalRootCount_revSeq hd ha ha0 had] at hi1
  rw [tropicalMultiplicities_getElem (revSeq a) hi1, List.getElem_reverse,
    tropicalMultiplicities_getElem a (by rw [length_tropicalMultiplicities]; omega)]
  simp only [upperHullVertices_revSeq hd ha ha0 had, List.getElem_map, List.getElem_reverse,
    length_tropicalMultiplicities, Fin.val_rev, Nat.add_sub_add_right,
    show (upperHullVertices a).length - 1 - (i + 1) = tropicalRootCount a - 1 - i by omega,
    show (upperHullVertices a).length - 1 - i = tropicalRootCount a - 1 - i + 1 by omega]
  have := ((upperHullVertices a)[tropicalRootCount a - 1 - i]'(by omega)).isLt
  have := ((upperHullVertices a)[tropicalRootCount a - 1 - i + 1]'(by omega)).isLt; omega

end CanonicalHull

/-! ### 3. Dominance Intervals and Hull Characterization -/

section Dominance
variable {d : ℕ} {a : Fin (d + 1) → ℝ}

/-- The dominance interval $I_j(a) = \{r > 0 : a_j r^j = T_a(r)\}$ of index `j`. -/
def dominanceInterval (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : Set ℝ :=
  {r : ℝ | 0 < r ∧ a j * r ^ j.1 = tropicalPoly a r}

theorem dominanceInterval_def (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    dominanceInterval a j = {r : ℝ | 0 < r ∧ a j * r ^ j.1 = tropicalPoly a r} := rfl

@[simp, grind =] theorem mem_dominanceInterval_iff {j : Fin (d + 1)} {r : ℝ} :
    r ∈ dominanceInterval a j ↔ 0 < r ∧ a j * r ^ j.1 = tropicalPoly a r := Iff.rfl

/-- Lower dominance endpoint $\ell_j = \max_{k < j,\, a_k > 0} (a_k / a_j)^{1 / (j - k)}$. -/
noncomputable def dominanceLower (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ := by
  classical let s := Finset.univ.filter fun k : Fin (d + 1) ↦ k < j ∧ 0 < a k
  exact if h : s.Nonempty then s.sup' h fun k ↦ tropicalRootRatio a k j else 0

/-- Upper dominance endpoint $h_j = \min_{k > j,\, a_k > 0} (a_j / a_k)^{1 / (k - j)}$. -/
noncomputable def dominanceUpper (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ := by
  classical let s := Finset.univ.filter fun k : Fin (d + 1) ↦ j < k ∧ 0 < a k
  exact if h : s.Nonempty then s.inf' h fun k ↦ tropicalRootRatio a j k else 0

/-- For $j > 0$ with $a_0, a_j > 0$, $\ell_j > 0$. -/
theorem dominanceLower_pos {j : Fin (d + 1)} (hj0 : 0 < j.1) (ha0 : 0 < a 0) (haj : 0 < a j) :
    0 < dominanceLower a j := by
  classical set s := Finset.univ.filter fun k : Fin (d + 1) ↦ k < j ∧ 0 < a k
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, ha0⟩⟩
  simp only [dominanceLower, s, hs, ↓reduceDIte, Finset.lt_sup'_iff]
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, ha0⟩, tropicalRootRatio_pos ha0 haj⟩

/-- Upper-bound characterization of `dominanceLower`. -/
theorem dominanceLower_le_iff {j : Fin (d + 1)} (hj0 : 0 < j.1) (ha0 : 0 < a 0) {r : ℝ} :
    dominanceLower a j ≤ r ↔ ∀ k < j, 0 < a k → tropicalRootRatio a k j ≤ r := by
  classical set s := Finset.univ.filter fun k : Fin (d + 1) ↦ k < j ∧ 0 < a k
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, ha0⟩⟩
  simp [dominanceLower, s, hs, Finset.sup'_le_iff]

/-- For $j < d$ with $a_j, a_d > 0$, $h_j > 0$. -/
theorem dominanceUpper_pos {j : Fin (d + 1)} (hjd : j.1 < d) (had : 0 < a (Fin.last d))
    (haj : 0 < a j) : 0 < dominanceUpper a j := by
  classical set s := Finset.univ.filter fun k : Fin (d + 1) ↦ j < k ∧ 0 < a k
  have hs : s.Nonempty := ⟨Fin.last d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjd, had⟩⟩
  simp only [dominanceUpper, s, hs, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun k hk ↦ tropicalRootRatio_pos haj (Finset.mem_filter.mp hk).2.2

/-- Lower-bound characterization of `dominanceUpper`. -/
theorem le_dominanceUpper_iff {j : Fin (d + 1)} (hjd : j.1 < d) (had : 0 < a (Fin.last d))
    {r : ℝ} : r ≤ dominanceUpper a j ↔ ∀ k, j < k → 0 < a k → r ≤ tropicalRootRatio a j k := by
  classical set s := Finset.univ.filter fun k : Fin (d + 1) ↦ j < k ∧ 0 < a k
  have hs : s.Nonempty := ⟨Fin.last d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjd, had⟩⟩
  simp [dominanceUpper, s, hs, Finset.le_inf'_iff]

/-- For every interior index $1 \le j \le d - 1$ with $a_j > 0$,
$I_j(a) = [\ell_j(a), h_j(a)]$. -/
theorem dominanceInterval_eq_Icc (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0) (had : 0 < a (Fin.last d))
    {j : Fin (d + 1)} (hj0 : 0 < j.1) (hjd : j.1 < d) (haj : 0 < a j) :
    dominanceInterval a j = Set.Icc (dominanceLower a j) (dominanceUpper a j) := by
  ext r; simp only [mem_dominanceInterval_iff, Set.mem_Icc]
  refine ⟨fun ⟨hr, heq⟩ ↦ ⟨(dominanceLower_le_iff hj0 ha0).mpr fun k hkj hak ↦
      (mul_pow_le_mul_pow_iff_tropicalRootRatio_le hak haj hkj hr).mp
        (heq ▸ le_tropicalPoly a r k),
    (le_dominanceUpper_iff hjd had).mpr fun k hjk hak ↦
      (mul_pow_le_mul_pow_iff_le_tropicalRootRatio haj hak hjk hr).mp
        (heq ▸ le_tropicalPoly a r k)⟩, fun ⟨hl, hu⟩ ↦ ?_⟩
  have hr := lt_of_lt_of_le (dominanceLower_pos hj0 ha0 haj) hl
  refine ⟨hr, le_antisymm (le_tropicalPoly a r j) (tropicalPoly_le_iff.mpr fun k ↦ ?_)⟩
  rcases (ha k).eq_or_lt with h0 | hak
  · rw [← h0, zero_mul]; exact mul_nonneg haj.le (pow_nonneg hr.le _)
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact (mul_pow_le_mul_pow_iff_tropicalRootRatio_le hak haj hkj hr).mpr
        ((dominanceLower_le_iff hj0 ha0).mp hl k hkj hak)
    · exact le_rfl
    · exact (mul_pow_le_mul_pow_iff_le_tropicalRootRatio haj hak hjk hr).mpr
        ((le_dominanceUpper_iff hjd had).mp hu k hjk hak)

end Dominance

section DominanceHull
variable {d : ℕ} {a : Fin (d + 1) → ℝ}
variable (hd : 1 ≤ d) (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0) (had : 0 < a (Fin.last d))
include hd ha ha0 had

private lemma interior_vertex_bounds {i : ℕ} (hi0 : 1 ≤ i) (his : i < tropicalRootCount a) :
    let j := (upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)
    (0 : Fin (d + 1)) < j ∧ j < Fin.last d ∧ 0 < a j := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  exact ⟨hv.getElem_zero ▸ hv.getElem_lt_getElem (i := 0) (j := i) (by omega) (by omega) (by omega),
    hv.getElem_last ▸ hv.getElem_lt_getElem (i := i) (j := (upperHullVertices a).length - 1)
      (by omega) (by omega) (by omega), hv.pos_getElem (by omega)⟩

private lemma getElem_upperHullVertices_last :
    (upperHullVertices a)[tropicalRootCount a]'(by
      rw [length_upperHullVertices hd ha ha0 had]; omega) = Fin.last d := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  simpa [show tropicalRootCount a = (upperHullVertices a).length - 1 by omega] using hv.getElem_last

/-- The dominance interval of index `0` is $(0, \alpha_1]$. -/
theorem dominanceInterval_zero :
    dominanceInterval a 0 = Set.Ioc (0 : ℝ) ((tropicalRoots a)[0]'(by
      rw [length_tropicalRoots]; exact one_le_tropicalRootCount hd ha ha0 had)) := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hs := one_le_tropicalRootCount hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  ext r; simp only [mem_dominanceInterval_iff, Set.mem_Ioc, Fin.val_zero, pow_zero, mul_one]
  refine ⟨fun ⟨hr, heq⟩ ↦ ⟨hr, ?_⟩,
    fun ⟨hr0, hr1⟩ ↦ ⟨hr0, (tropicalPoly_eq_zero_of_le_first hd ha ha0 had hr0 hr1).symm⟩⟩
  rw [tropicalRoots_getElem a (by rw [length_tropicalRoots]; exact hs), hv.getElem_zero]
  have hlt : (0 : Fin (d + 1)) < (upperHullVertices a)[1]'(by omega) :=
    hv.getElem_zero ▸ hv.getElem_lt_getElem (i := 0) (j := 1) (by omega) (by omega) (by omega)
  exact (mul_pow_le_mul_pow_iff_le_tropicalRootRatio ha0 (hv.pos_getElem (by omega)) hlt hr).mp
    (by simpa using heq ▸ le_tropicalPoly a r ((upperHullVertices a)[1]'(by omega)))

/-- The dominance interval of index `Fin.last d` is $[\alpha_s, \infty)$. -/
theorem dominanceInterval_last :
    dominanceInterval a (Fin.last d) = Set.Ici ((tropicalRoots a)[tropicalRootCount a - 1]'(by
      rw [length_tropicalRoots]; have := one_le_tropicalRootCount hd ha ha0 had; omega)) := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hs := one_le_tropicalRootCount hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  have hlast : (upperHullVertices a)[tropicalRootCount a - 1 + 1]'(by omega) = Fin.last d := by
    simpa [show tropicalRootCount a - 1 + 1 = tropicalRootCount a by omega] using
      getElem_upperHullVertices_last hd ha ha0 had
  ext r; simp only [mem_dominanceInterval_iff, Set.mem_Ici, Fin.val_last]
  refine ⟨fun ⟨hr, heq⟩ ↦ ?_, fun hr ↦
    ⟨lt_of_lt_of_le (tropicalRoots_pos hd ha ha0 had (i := tropicalRootCount a - 1)
      (by rw [length_tropicalRoots]; omega)) hr,
     (tropicalPoly_eq_last_of_last_le hd ha ha0 had hr).symm⟩⟩
  rw [tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)]; simp only [hlast]
  have hlt : (upperHullVertices a)[tropicalRootCount a - 1]'(by omega) < Fin.last d :=
    hlast ▸ hv.getElem_lt_getElem (i := tropicalRootCount a - 1)
      (j := tropicalRootCount a - 1 + 1) (by omega) (by omega) (by omega)
  exact (mul_pow_le_mul_pow_iff_tropicalRootRatio_le (hv.pos_getElem (by omega)) had hlt hr).mp
    (by simpa [Fin.val_last] using heq ▸
      le_tropicalPoly a r ((upperHullVertices a)[tropicalRootCount a - 1]'(by omega)))

/-- For an interior hull vertex $v_i$ ($1 \le i < s$), its dominance interval is
$[\alpha_i, \alpha_{i+1}]$. -/
theorem dominanceInterval_upperHullVertex {i : ℕ} (hi0 : 1 ≤ i) (his : i < tropicalRootCount a) :
    dominanceInterval a ((upperHullVertices a)[i]'(by
      rw [length_upperHullVertices hd ha ha0 had]; omega)) =
      Set.Icc ((tropicalRoots a)[i - 1]'(by rw [length_tropicalRoots]; omega))
        ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)) := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had; have h1 : i - 1 + 1 = i := by omega
  ext r; simp only [mem_dominanceInterval_iff, Set.mem_Icc]
  refine ⟨fun ⟨hr, heq⟩ ↦ ⟨?_, ?_⟩, fun ⟨hr1, hr2⟩ ↦
    ⟨lt_of_lt_of_le (tropicalRoots_pos hd ha ha0 had (i := i - 1)
      (by rw [length_tropicalRoots]; omega)) hr1,
     by simpa [h1] using (tropicalPoly_eq_vertex_of_mem_Icc hd ha ha0 had (i := i - 1) (by omega)
       hr1 (by simpa [h1] using hr2)).symm⟩⟩
  · rw [tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)]; simp only [h1]
    exact (mul_pow_le_mul_pow_iff_tropicalRootRatio_le (hv.pos_getElem (by omega))
      (hv.pos_getElem (by omega)) (hv.getElem_lt_getElem (by omega) (by omega) (by omega)) hr).mp
      (heq ▸ le_tropicalPoly a r ((upperHullVertices a)[i - 1]'(by omega)))
  · rw [tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)]
    exact (mul_pow_le_mul_pow_iff_le_tropicalRootRatio (hv.pos_getElem (by omega))
      (hv.pos_getElem (by omega)) (hv.getElem_lt_getElem (by omega) (by omega) (by omega)) hr).mp
      (heq ▸ le_tropicalPoly a r ((upperHullVertices a)[i + 1]'(by omega)))

/-- For an interior hull vertex $v_i$ ($1 \le i < s$), $\ell_{v_i} = \alpha_i$ and
$h_{v_i} = \alpha_{i+1}$. -/
theorem dominanceLower_and_upper_upperHullVertex {i : ℕ} (hi0 : 1 ≤ i)
    (his : i < tropicalRootCount a) :
    let j := (upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)
    dominanceLower a j = (tropicalRoots a)[i - 1]'(by rw [length_tropicalRoots]; omega) ∧
    dominanceUpper a j = (tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega) := by
  intro j; obtain ⟨hj0, hjd, haj⟩ := interior_vertex_bounds hd ha ha0 had hi0 his
  have heq : Set.Icc (dominanceLower a j) (dominanceUpper a j) =
      Set.Icc ((tropicalRoots a)[i - 1]'(by rw [length_tropicalRoots]; omega))
        ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)) := by
    rw [← dominanceInterval_eq_Icc ha ha0 had hj0 hjd haj,
      dominanceInterval_upperHullVertex hd ha ha0 had hi0 his]
  have hαlt := tropicalRoots_strictMono hd ha ha0 had (i := i - 1) (j := i)
    (by rw [length_tropicalRoots]; omega) (by rw [length_tropicalRoots]; omega) (by omega)
  exact ((Set.Icc_eq_Icc_iff hαlt.le).mp heq.symm).imp Eq.symm Eq.symm

/-- If $v_i < j < v_{i+1}$ and $a_j \alpha_i^j = a_{v_i} \alpha_i^{v_i}$, then
$I_j(a) = \{\alpha_i\}$. -/
theorem dominanceInterval_eq_singleton_of_on_segment {i : ℕ} (his : i < tropicalRootCount a)
    {j : Fin (d + 1)}
    (hj1 : (upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega) < j)
    (hj2 : j < (upperHullVertices a)[i + 1]'(by
      rw [length_upperHullVertices hd ha ha0 had]; omega))
    (hon : a j * ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)) ^ j.1 =
      a ((upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)) *
        ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)) ^
          ((upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)).1) :
    dominanceInterval a j = {(tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)} := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  set α := (tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)
  have hα := tropicalRoots_pos hd ha ha0 had (i := i) (by rw [length_tropicalRoots]; omega)
  have hvi := hv.pos_getElem (i := i) (by omega)
  have hvi1 := hv.pos_getElem (i := i + 1) (by omega)
  have haj : 0 < a j := (ha j).lt_of_ne' fun h0 ↦ by
    have hpos : 0 < a j * α ^ j.1 := hon.symm ▸ mul_pos hvi (pow_pos hα _); simp [h0] at hpos
  have hon2 := hon.trans (hull_segment_endpoint_eq hd ha ha0 had his)
  ext r; simp only [mem_dominanceInterval_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hr, heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hα, le_antisymm (le_tropicalPoly a α j)
    (tropicalPoly_le_iff.mpr fun k ↦ by
      rw [hon]; simpa [α, tropicalRoots_getElem a _] using hv.2.2.2.2.2.2 i (by omega) k)⟩⟩
  have := (mul_pow_le_mul_pow_iff_tropicalRootRatio_le hvi haj hj1 hr).mp
    (heq ▸ le_tropicalPoly a r ((upperHullVertices a)[i]'(by omega)))
  have := (mul_pow_le_mul_pow_iff_le_tropicalRootRatio haj hvi1 hj2 hr).mp
    (heq ▸ le_tropicalPoly a r ((upperHullVertices a)[i + 1]'(by omega)))
  have := (mul_pow_le_mul_pow_iff_le_tropicalRootRatio hvi haj hj1 hα).mp hon.le
  have := (mul_pow_le_mul_pow_iff_tropicalRootRatio_le haj hvi1 hj2 hα).mp hon2.le; linarith

/-- If $v_i < j < v_{i+1}$ and $a_j \alpha_i^j < a_{v_i} \alpha_i^{v_i}$, then
$I_j(a) = \emptyset$. -/
theorem dominanceInterval_eq_empty_of_below_hull {i : ℕ} (his : i < tropicalRootCount a)
    {j : Fin (d + 1)}
    (hj1 : (upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega) < j)
    (hj2 : j < (upperHullVertices a)[i + 1]'(by
      rw [length_upperHullVertices hd ha ha0 had]; omega))
    (hbelow : a j * ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)) ^ j.1 <
      a ((upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)) *
        ((tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)) ^
          ((upperHullVertices a)[i]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)).1) :
    dominanceInterval a j = ∅ := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  set α := (tropicalRoots a)[i]'(by rw [length_tropicalRoots]; omega)
  have hα := tropicalRoots_pos hd ha ha0 had (i := i) (by rw [length_tropicalRoots]; omega)
  ext r; simp only [mem_dominanceInterval_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hr heq; rcases le_total r α with hle | hge
  · exact not_lt_of_ge (heq ▸ le_tropicalPoly a r ((upperHullVertices a)[i]'(by omega)))
      (mul_pow_lt_scale hα hr (hv.pos_getElem (by omega))
        (pow_le_pow_of_le_one (div_nonneg hr.le hα.le) ((div_le_one hα).mpr hle) hj1.le) hbelow)
  · exact not_lt_of_ge (heq ▸ le_tropicalPoly a r ((upperHullVertices a)[i + 1]'(by omega)))
      (mul_pow_lt_scale hα hr (hv.pos_getElem (by omega))
        (pow_le_pow_right₀ ((one_le_div hα).mpr hge) hj2.le)
        (by rwa [hull_segment_endpoint_eq hd ha ha0 had his] at hbelow))

/-- The dominance intervals of the upper hull vertices cover $(0, \infty)$. -/
theorem iUnion_dominanceInterval_upperHullVertices :
    (⋃ j ∈ upperHullVertices a, dominanceInterval a j) = Set.Ioi 0 := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hs := one_le_tropicalRootCount hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had
  ext r; simp only [Set.mem_iUnion, mem_dominanceInterval_iff, Set.mem_Ioi, exists_prop]
  refine ⟨fun ⟨_, _, hr, _⟩ ↦ hr, fun hr ↦ ?_⟩
  by_cases h0 : r ≤ (tropicalRoots a)[0]'(by rw [length_tropicalRoots]; omega)
  · exact ⟨0, hv.getElem_zero ▸ List.getElem_mem (by omega), hr,
      by simpa using (tropicalPoly_eq_zero_of_le_first hd ha ha0 had hr h0).symm⟩
  · push Not at h0
    by_cases hlast : (tropicalRoots a)[tropicalRootCount a - 1]'(by
        rw [length_tropicalRoots]; omega) ≤ r
    · exact ⟨Fin.last d, hv.getElem_last ▸ List.getElem_mem (by omega), hr,
        by simpa [Fin.val_last] using (tropicalPoly_eq_last_of_last_le hd ha ha0 had hlast).symm⟩
    · push Not at hlast; classical
      have hex : ∃ i, ∃ hi : i < tropicalRootCount a,
          r ≤ (tropicalRoots a)[i]'(by rw [length_tropicalRoots]; exact hi) :=
        ⟨tropicalRootCount a - 1, by omega, hlast.le⟩
      set i := Nat.find hex; obtain ⟨hi, hri⟩ := Nat.find_spec hex
      have hi0 : 1 ≤ i := by
        by_contra h
        have hi' : Nat.find hex = 0 := by omega
        exact not_lt_of_ge (by simpa [hi'] using hri) h0
      have hprev : (tropicalRoots a)[i - 1]'(by rw [length_tropicalRoots]; omega) < r := by
        have h := Nat.find_min hex (m := i - 1) (by omega); push Not at h; exact h (by omega)
      refine ⟨(upperHullVertices a)[i]'(by omega), List.getElem_mem (by omega), ?_⟩
      rw [← mem_dominanceInterval_iff, dominanceInterval_upperHullVertex hd ha ha0 had hi0 hi]
      exact ⟨hprev.le, hri⟩

end DominanceHull

/-! ### 4. Midpoint Scaling, Geometric Coefficient Decay, and Single-Root Scaling -/

section MidpointScaling
variable {d : ℕ} {a : Fin (d + 1) → ℝ}

/-- The midpoint scale $\gamma_j = \sqrt{\ell_j h_j}$ for index `j`. -/
noncomputable def midpointScale (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  Real.sqrt (dominanceLower a j * dominanceUpper a j)

theorem midpointScale_def (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    midpointScale a j = Real.sqrt (dominanceLower a j * dominanceUpper a j) := rfl

/-- The dominance half-width $U_j = \sqrt{h_j / \ell_j}$ for index `j`. -/
noncomputable def dominanceHalfWidth (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  Real.sqrt (dominanceUpper a j / dominanceLower a j)

theorem dominanceHalfWidth_def (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    dominanceHalfWidth a j = Real.sqrt (dominanceUpper a j / dominanceLower a j) := rfl

/-- The midpoint-scaled coefficient sequence $b^{(j)}_k = a_k \gamma_j^k / (a_j \gamma_j^j)$. -/
noncomputable def midpointScaledSeq (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : Fin (d + 1) → ℝ :=
  fun k ↦ a k * (midpointScale a j) ^ k.1 / (a j * (midpointScale a j) ^ j.1)

theorem midpointScaledSeq_def (a : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    midpointScaledSeq a j =
      fun k ↦ a k * (midpointScale a j) ^ k.1 / (a j * (midpointScale a j) ^ j.1) := rfl

@[simp, grind =] theorem midpointScaledSeq_apply (a : Fin (d + 1) → ℝ) (j k : Fin (d + 1)) :
    midpointScaledSeq a j k =
      a k * (midpointScale a j) ^ k.1 / (a j * (midpointScale a j) ^ j.1) := rfl

/-- Positivity of `midpointScale`. -/
theorem midpointScale_pos {j : Fin (d + 1)} (hl : 0 < dominanceLower a j)
    (hu : 0 < dominanceUpper a j) : 0 < midpointScale a j := Real.sqrt_pos.mpr (mul_pos hl hu)

/-- Positivity of `dominanceHalfWidth`. -/
theorem dominanceHalfWidth_pos {j : Fin (d + 1)} (hl : 0 < dominanceLower a j)
    (hu : 0 < dominanceUpper a j) : 0 < dominanceHalfWidth a j := Real.sqrt_pos.mpr (div_pos hu hl)

/-- Strict lower bound $1 < U_j$ whenever $0 < \ell_j < h_j$. -/
theorem one_lt_dominanceHalfWidth {j : Fin (d + 1)} (hl : 0 < dominanceLower a j)
    (hlu : dominanceLower a j < dominanceUpper a j) : 1 < dominanceHalfWidth a j := by
  rw [dominanceHalfWidth_def, Real.lt_sqrt zero_le_one, one_pow, one_lt_div hl]; exact hlu

/-- Exact lower endpoint recovery: $\gamma_j / U_j = \ell_j$. -/
theorem midpointScale_div_halfWidth_eq_lower {j : Fin (d + 1)} (hl : 0 < dominanceLower a j)
    (hu : 0 < dominanceUpper a j) :
    midpointScale a j / dominanceHalfWidth a j = dominanceLower a j := by
  rw [midpointScale_def, dominanceHalfWidth_def, ← Real.sqrt_div (mul_pos hl hu).le,
    show dominanceLower a j * dominanceUpper a j / (dominanceUpper a j / dominanceLower a j) =
      dominanceLower a j * dominanceLower a j by field_simp [hl.ne', hu.ne'],
    Real.sqrt_mul_self hl.le]

/-- Exact upper endpoint recovery: $\gamma_j U_j = h_j$. -/
theorem midpointScale_mul_halfWidth_eq_upper {j : Fin (d + 1)} (hl : 0 < dominanceLower a j)
    (hu : 0 < dominanceUpper a j) :
    midpointScale a j * dominanceHalfWidth a j = dominanceUpper a j := by
  rw [midpointScale_def, dominanceHalfWidth_def, ← Real.sqrt_mul (mul_pos hl hu).le,
    show dominanceLower a j * dominanceUpper a j * (dominanceUpper a j / dominanceLower a j) =
      dominanceUpper a j * dominanceUpper a j by field_simp [hl.ne'], Real.sqrt_mul_self hu.le]

/-- Nonnegativity of `midpointScaledSeq`. -/
theorem midpointScaledSeq_nonneg (ha : ∀ k, 0 ≤ a k) {j : Fin (d + 1)} (haj : 0 < a j)
    (k : Fin (d + 1)) : 0 ≤ midpointScaledSeq a j k :=
  div_nonneg (mul_nonneg (ha k) (pow_nonneg (Real.sqrt_nonneg _) _))
    (mul_nonneg haj.le (pow_nonneg (Real.sqrt_nonneg _) _))

/-- Normalization at the dominant index: `midpointScaledSeq a j j = 1`. -/
theorem midpointScaledSeq_self {j : Fin (d + 1)} (haj : 0 < a j) (hl : 0 < dominanceLower a j)
    (hu : 0 < dominanceUpper a j) : midpointScaledSeq a j j = 1 :=
  div_self (mul_pos haj (pow_pos (midpointScale_pos hl hu) _)).ne'

private lemma midpointScaledSeq_eq_mul_inv_pow_of_lt {j k : Fin (d + 1)} (haj : 0 < a j)
    (hl : 0 < dominanceLower a j) (hu : 0 < dominanceUpper a j) (hkj : k < j) :
    midpointScaledSeq a j k =
      (a k * (dominanceLower a j) ^ k.1 / (a j * (dominanceLower a j) ^ j.1)) *
        (dominanceHalfWidth a j)⁻¹ ^ (j.1 - k.1) := by
  have hU := dominanceHalfWidth_pos hl hu
  have hγ : midpointScale a j = dominanceLower a j * dominanceHalfWidth a j := by
    rw [← midpointScale_div_halfWidth_eq_lower hl hu, div_mul_cancel₀ _ hU.ne']
  rw [midpointScaledSeq_apply, hγ, mul_pow, mul_pow, inv_pow,
    show (dominanceHalfWidth a j) ^ j.1 =
      (dominanceHalfWidth a j) ^ k.1 * (dominanceHalfWidth a j) ^ (j.1 - k.1) by
      rw [← pow_add, Nat.add_sub_of_le hkj.le]]
  field_simp [haj.ne', (pow_pos hl j.1).ne', (pow_pos hU k.1).ne', (pow_pos hU (j.1 - k.1)).ne']

private lemma midpointScaledSeq_eq_mul_inv_pow_of_gt {j k : Fin (d + 1)} (haj : 0 < a j)
    (hl : 0 < dominanceLower a j) (hu : 0 < dominanceUpper a j) (hjk : j < k) :
    midpointScaledSeq a j k =
      (a k * (dominanceUpper a j) ^ k.1 / (a j * (dominanceUpper a j) ^ j.1)) *
        (dominanceHalfWidth a j)⁻¹ ^ (k.1 - j.1) := by
  have hU := dominanceHalfWidth_pos hl hu
  have hγ : midpointScale a j = dominanceUpper a j * (dominanceHalfWidth a j)⁻¹ := by
    rw [← midpointScale_mul_halfWidth_eq_upper hl hu, mul_inv_cancel_right₀ hU.ne']
  rw [midpointScaledSeq_apply, hγ, mul_pow, mul_pow,
    show (dominanceHalfWidth a j)⁻¹ ^ k.1 =
      (dominanceHalfWidth a j)⁻¹ ^ j.1 * (dominanceHalfWidth a j)⁻¹ ^ (k.1 - j.1) by
      rw [← pow_add, Nat.add_sub_of_le hjk.le]]
  field_simp [haj.ne', (pow_pos hu j.1).ne', (pow_pos (inv_pos.mpr hU) j.1).ne']

/-- Geometric coefficient decay under midpoint scaling:
`midpointScaledSeq a j k ≤ (dominanceHalfWidth a j)⁻¹ ^ Nat.dist k.1 j.1`. -/
theorem midpointScaledSeq_le_inv_pow_dist (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0)
    (had : 0 < a (Fin.last d)) {j : Fin (d + 1)} (hj0 : 0 < j.1) (hjd : j.1 < d) (haj : 0 < a j)
    (hlh : dominanceLower a j ≤ dominanceUpper a j) (k : Fin (d + 1)) :
    midpointScaledSeq a j k ≤ (dominanceHalfWidth a j)⁻¹ ^ Nat.dist k.1 j.1 := by
  have hl := dominanceLower_pos hj0 ha0 haj; have hu := dominanceUpper_pos hjd had haj
  have hU := dominanceHalfWidth_pos hl hu
  have hdom := dominanceInterval_eq_Icc ha ha0 had hj0 hjd haj
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · rw [Nat.dist_eq_sub_of_le hkj.le, midpointScaledSeq_eq_mul_inv_pow_of_lt haj hl hu hkj]
    have hmem : dominanceLower a j ∈ dominanceInterval a j := hdom ▸ ⟨le_rfl, hlh⟩
    simpa using mul_le_mul_of_nonneg_right ((div_le_one (mul_pos haj (pow_pos hl _))).mpr
      ((mem_dominanceInterval_iff.mp hmem).2 ▸ le_tropicalPoly a (dominanceLower a j) k))
      (pow_nonneg (inv_nonneg.mpr hU.le) _)
  · rw [Nat.dist_self, pow_zero, midpointScaledSeq_self haj hl hu]
  · rw [Nat.dist_eq_sub_of_le_right hjk.le, midpointScaledSeq_eq_mul_inv_pow_of_gt haj hl hu hjk]
    have hmem : dominanceUpper a j ∈ dominanceInterval a j := hdom ▸ ⟨hlh, le_rfl⟩
    simpa using mul_le_mul_of_nonneg_right ((div_le_one (mul_pos haj (pow_pos hu _))).mpr
      ((mem_dominanceInterval_iff.mp hmem).2 ▸ le_tropicalPoly a (dominanceUpper a j) k))
      (pow_nonneg (inv_nonneg.mpr hU.le) _)

/-- On $[U_j^{-1}, U_j]$, the tropical polynomial of `midpointScaledSeq a j` equals $r^j$. -/
theorem tropicalPoly_midpointScaledSeq (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0)
    (had : 0 < a (Fin.last d)) {j : Fin (d + 1)} (hj0 : 0 < j.1) (hjd : j.1 < d) (haj : 0 < a j)
    {r : ℝ} (hr : r ∈ Set.Icc (dominanceHalfWidth a j)⁻¹ (dominanceHalfWidth a j)) :
    tropicalPoly (midpointScaledSeq a j) r = r ^ j.1 := by
  have hl := dominanceLower_pos hj0 ha0 haj; have hu := dominanceUpper_pos hjd had haj
  have hγ := midpointScale_pos hl hu
  have hscale : midpointScaledSeq a j =
      scaleSeq a (a j * (midpointScale a j) ^ j.1)⁻¹ (midpointScale a j) := by
    ext k; simp [midpointScaledSeq_apply, scaleSeq_apply, div_eq_inv_mul, mul_assoc]
  have hγr : midpointScale a j * r ∈ dominanceInterval a j := by
    rw [dominanceInterval_eq_Icc ha ha0 had hj0 hjd haj]
    exact ⟨by rw [← midpointScale_div_halfWidth_eq_lower hl hu, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hr.1 hγ.le,
           by rw [← midpointScale_mul_halfWidth_eq_upper hl hu]
              exact mul_le_mul_of_nonneg_left hr.2 hγ.le⟩
  rw [hscale, tropicalPoly_scaleSeq a (inv_nonneg.mpr (mul_pos haj (pow_pos hγ _)).le),
    ← (mem_dominanceInterval_iff.mp hγr).2, mul_pow]
  field_simp [haj.ne', (pow_pos hγ j.1).ne']

/-- Two-sided weight-sum sandwich on $[U_j^{-1}, U_j]$ for the midpoint-scaled sequence. -/
theorem coeffWeightSum_midpointScaledSeq_bounds (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0)
    (had : 0 < a (Fin.last d)) {j : Fin (d + 1)} (hj0 : 0 < j.1) (hjd : j.1 < d) (haj : 0 < a j)
    {r : ℝ} (hr : r ∈ Set.Icc (dominanceHalfWidth a j)⁻¹ (dominanceHalfWidth a j)) :
    r ^ j.1 ≤ coeffWeightSum (midpointScaledSeq a j) r ∧
      coeffWeightSum (midpointScaledSeq a j) r ≤ (d + 1 : ℝ) * r ^ j.1 := by
  have hr0 : 0 ≤ r := le_trans (inv_nonneg.mpr (dominanceHalfWidth_pos
    (dominanceLower_pos hj0 ha0 haj) (dominanceUpper_pos hjd had haj)).le) hr.1
  have htrop := tropicalPoly_midpointScaledSeq ha ha0 had hj0 hjd haj hr
  exact ⟨htrop ▸ tropicalPoly_le_coeffWeightSum (midpointScaledSeq_nonneg ha haj) hr0,
    htrop ▸ coeffWeightSum_le_mul_tropicalPoly _ r⟩

end MidpointScaling

section MidpointHull
variable {d : ℕ} {a : Fin (d + 1) → ℝ}
variable (hd : 1 ≤ d) (ha : ∀ k, 0 ≤ a k) (ha0 : 0 < a 0) (had : 0 < a (Fin.last d))
include hd ha ha0 had

/-- Exact endpoint decay at $k = d$ for the last interior hull vertex $j = v_{s - 1}$
($s \ge 2$). -/
theorem midpointScaledSeq_last_eq_of_last_interior_vertex (hs : 2 ≤ tropicalRootCount a) :
    let j := (upperHullVertices a)[tropicalRootCount a - 1]'(by
      rw [length_upperHullVertices hd ha ha0 had]; omega)
    midpointScaledSeq a j (Fin.last d) = (dominanceHalfWidth a j)⁻¹ ^ (d - j.1) := by
  have hlen := length_upperHullVertices hd ha ha0 had; intro j; set i := tropicalRootCount a - 1
  obtain ⟨hj0, hjd, haj⟩ := interior_vertex_bounds hd ha ha0 had (i := i) (by omega) (by omega)
  have hl := dominanceLower_pos hj0 ha0 haj; have hu := dominanceUpper_pos hjd had haj
  have hlu := dominanceLower_and_upper_upperHullVertex hd ha ha0 had (i := i) (by omega) (by omega)
  have hlast : (upperHullVertices a)[i + 1]'(by omega) = Fin.last d := by
    simpa [show i + 1 = tropicalRootCount a by omega] using
      getElem_upperHullVertices_last hd ha ha0 had
  have hu_eq : dominanceUpper a j = tropicalRootRatio a j (Fin.last d) := by
    rw [hlu.2, tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)]
    simp only [hlast, j, i]
  rw [midpointScaledSeq_eq_mul_inv_pow_of_gt haj hl hu hjd, Fin.val_last,
    show a (Fin.last d) * (dominanceUpper a j) ^ d = a j * (dominanceUpper a j) ^ j.1 by
      rw [hu_eq]; simpa [Fin.val_last] using (mul_pow_tropicalRootRatio_eq haj had hjd).symm,
    div_self (mul_pos haj (pow_pos hu _)).ne', one_mul]

/-- Exact endpoint decay at $k = 0$ for the first interior hull vertex $j = v_1$ ($s \ge 2$). -/
theorem midpointScaledSeq_zero_eq_of_first_interior_vertex (hs : 2 ≤ tropicalRootCount a) :
    let j := (upperHullVertices a)[1]'(by rw [length_upperHullVertices hd ha ha0 had]; omega)
    midpointScaledSeq a j 0 = (dominanceHalfWidth a j)⁻¹ ^ j.1 := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had; intro j
  obtain ⟨hj0, hjd, haj⟩ := interior_vertex_bounds hd ha ha0 had (i := 1) (by omega) (by omega)
  have hl := dominanceLower_pos hj0 ha0 haj; have hu := dominanceUpper_pos hjd had haj
  have hlu := dominanceLower_and_upper_upperHullVertex hd ha ha0 had (i := 1) (by omega) (by omega)
  have hl_eq : dominanceLower a j = tropicalRootRatio a 0 j := by
    rw [hlu.1, tropicalRoots_getElem a (by rw [length_tropicalRoots]; omega)]
    simp only [Nat.sub_self, zero_add, hv.getElem_zero, j]
  rw [midpointScaledSeq_eq_mul_inv_pow_of_lt haj hl hu hj0, Fin.val_zero, Nat.sub_zero,
    show a 0 * (dominanceLower a j) ^ 0 = a j * (dominanceLower a j) ^ j.1 by
      rw [hl_eq]; simpa [Fin.val_zero] using mul_pow_tropicalRootRatio_eq ha0 haj hj0,
    div_self (mul_pos haj (pow_pos hl _)).ne', one_mul]

/-- Single-root scaling when `tropicalRootCount a = 1`: with $\alpha = \alpha_1$ and
$b_k = a_k \alpha^k / a_0$, one has $b_0 = 1$, $b_d = 1$, $0 \le b_k \le 1$, $T_b(r) = 1$ on
$(0, 1]$, and $T_b(r) = r^d$ on $[1, \infty)$. -/
theorem singleRootScaling_bounds (hs : tropicalRootCount a = 1) :
    let α := (tropicalRoots a)[0]'(by rw [length_tropicalRoots, hs]; omega)
    let b : Fin (d + 1) → ℝ := fun k ↦ a k * α ^ k.1 / a 0
    b 0 = 1 ∧ b (Fin.last d) = 1 ∧ (∀ k, 0 ≤ b k ∧ b k ≤ 1) ∧
    (∀ r, 0 < r → r ≤ 1 → tropicalPoly b r = 1) ∧
    (∀ r, 1 ≤ r → tropicalPoly b r = r ^ d) := by
  have hv := isUpperHullChain_upperHullVertices hd ha ha0 had
  have hlen := length_upperHullVertices hd ha ha0 had; intro α b
  have hα := tropicalRoots_pos hd ha ha0 had (i := 0) (by rw [length_tropicalRoots, hs]; omega)
  have hlast : (upperHullVertices a)[1]'(by omega) = Fin.last d := by
    simpa [hs] using getElem_upperHullVertices_last hd ha ha0 had
  have hα_eq : α = tropicalRootRatio a 0 (Fin.last d) := by
    change (tropicalRoots a)[0]'(by rw [length_tropicalRoots, hs]; omega) = _
    rw [tropicalRoots_getElem a (by rw [length_tropicalRoots, hs]; omega), hv.getElem_zero, hlast]
  have hb_scale : b = scaleSeq a (a 0)⁻¹ α := by
    ext k; simp only [b, scaleSeq_apply, div_eq_inv_mul]; ring
  have heq_end : a (Fin.last d) * α ^ d = a 0 := by
    simpa [hα_eq, Fin.val_last] using (mul_pow_tropicalRootRatio_eq ha0 had
      (by change 0 < d; omega : (0 : Fin (d + 1)) < _)).symm
  refine ⟨by simp [b, ha0.ne'], by simp [b, heq_end, ha0.ne'], fun k ↦
      ⟨div_nonneg (mul_nonneg (ha k) (pow_nonneg hα.le _)) ha0.le, (div_le_one ha0).mpr (by
        have henv := hv.2.2.2.2.2.2 0 (by omega) k; rw [hv.getElem_zero, hlast] at henv
        simpa [hα_eq] using henv)⟩,
    fun r hr0 hr1 ↦ by
      rw [hb_scale, tropicalPoly_scaleSeq a (inv_nonneg.mpr ha0.le),
        tropicalPoly_eq_zero_of_le_first hd ha ha0 had (mul_pos hα hr0) (by nlinarith),
        inv_mul_cancel₀ ha0.ne'],
    fun r hr1 ↦ by
      rw [hb_scale, tropicalPoly_scaleSeq a (inv_nonneg.mpr ha0.le),
        tropicalPoly_eq_last_of_last_le hd ha ha0 had (by
          simpa [show tropicalRootCount a - 1 = 0 by omega] using
            mul_le_mul_of_nonneg_left hr1 hα.le),
        mul_pow, show (a 0)⁻¹ * (a (Fin.last d) * (α ^ d * r ^ d)) =
          (a 0)⁻¹ * (a (Fin.last d) * α ^ d) * r ^ d by ring, heq_end, inv_mul_cancel₀ ha0.ne',
        one_mul]⟩

end MidpointHull

/-! ### 5. Concrete Degree-Five Witness -/

section ConcreteWitness

/-- The concrete degree-five coefficient sequence $(1, 10, 10^4, 10^5, 10^6, 10^4)$. -/
def exampleDeg5Seq : Fin 6 → ℝ := ![1, 10, 10 ^ 4, 10 ^ 5, 10 ^ 6, 10 ^ 4]

theorem exampleDeg5Seq_def :
    exampleDeg5Seq = ![1, 10, 10 ^ 4, 10 ^ 5, 10 ^ 6, 10 ^ 4] := rfl

private lemma exampleDeg5Seq_nonneg : ∀ k : Fin 6, 0 ≤ exampleDeg5Seq k := fun k ↦ by
  fin_cases k <;> simp [exampleDeg5Seq]

private lemma exampleDeg5_ratios :
    tropicalRootRatio exampleDeg5Seq 0 2 = 1 / 100 ∧
    tropicalRootRatio exampleDeg5Seq 2 4 = 1 / 10 ∧
    tropicalRootRatio exampleDeg5Seq 4 5 = 100 := by
  have hsq : ∀ {i j : Fin 6} {c : ℝ}, 0 ≤ c → exampleDeg5Seq i / exampleDeg5Seq j = c ^ (2 : ℝ) →
      (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) = 1 / 2 → tropicalRootRatio exampleDeg5Seq i j = c :=
    fun hc hq he ↦ by rw [tropicalRootRatio_def, hq, he, ← Real.rpow_mul hc]; norm_num
  refine ⟨hsq (by norm_num) (by simp [exampleDeg5Seq]; norm_num) (by norm_num),
    hsq (by norm_num) (by simp [exampleDeg5Seq]; norm_num) (by norm_num), ?_⟩
  rw [tropicalRootRatio_def,
    show exampleDeg5Seq 4 / exampleDeg5Seq 5 = 100 by simp [exampleDeg5Seq]; norm_num,
    show (1 : ℝ) / (((5 : Fin 6).1 : ℝ) - ((4 : Fin 6).1 : ℝ)) = 1 by norm_num, Real.rpow_one]

/-- The list `[0, 2, 4, 5]` is an upper convex hull chain for `exampleDeg5Seq`. -/
theorem isUpperHullChain_exampleDeg5Seq :
    IsUpperHullChain exampleDeg5Seq ([0, 2, 4, 5] : List (Fin 6)) := by
  obtain ⟨h02, h24, h45⟩ := exampleDeg5_ratios
  refine ⟨by decide, rfl, rfl, by decide, fun k hk ↦ ?_, fun i h ↦ ?_, fun i h k ↦ ?_⟩
  · fin_cases k <;> simp_all [exampleDeg5Seq]
  · rcases (by simp at h; omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, h02, h24, h45] <;> norm_num
  · rcases (by simp at h; omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      (simp only [List.getElem_cons_zero, List.getElem_cons_succ, h02, h24, h45];
       fin_cases k <;> simp [exampleDeg5Seq] <;> norm_num)

/-- The upper convex hull vertices of `exampleDeg5Seq` are `[0, 2, 4, 5]`. -/
theorem upperHullVertices_exampleDeg5Seq :
    upperHullVertices exampleDeg5Seq = ([0, 2, 4, 5] : List (Fin 6)) :=
  upperHullVertices_eq_of_isUpperHullChain isUpperHullChain_exampleDeg5Seq

/-- The tropical roots of `exampleDeg5Seq` are `[1 / 100, 1 / 10, 100]`. -/
theorem tropicalRoots_exampleDeg5Seq :
    tropicalRoots exampleDeg5Seq = [1 / 100, 1 / 10, 100] := by
  obtain ⟨h02, h24, h45⟩ := exampleDeg5_ratios
  simp [tropicalRoots_def, upperHullVertices_exampleDeg5Seq, h02, h24, h45]

/-- The tropical root multiplicities of `exampleDeg5Seq` are `[2, 2, 1]`. -/
theorem tropicalMultiplicities_exampleDeg5Seq :
    tropicalMultiplicities exampleDeg5Seq = [2, 2, 1] := by
  simp [tropicalMultiplicities_def, upperHullVertices_exampleDeg5Seq]

/-- In `exampleDeg5Seq`, index `1` lies strictly below the hull, so $I_1 = \emptyset$. -/
theorem dominanceInterval_exampleDeg5Seq_one : dominanceInterval exampleDeg5Seq 1 = ∅ :=
  dominanceInterval_eq_empty_of_below_hull (by omega) exampleDeg5Seq_nonneg
    (by simp [exampleDeg5Seq]) (by simp [exampleDeg5Seq]) (i := 0)
    (by simp [tropicalRootCount_def, upperHullVertices_exampleDeg5Seq])
    (by simp [upperHullVertices_exampleDeg5Seq]) (by simp [upperHullVertices_exampleDeg5Seq]) (by
      simp only [upperHullVertices_exampleDeg5Seq, tropicalRoots_exampleDeg5Seq]
      simp [exampleDeg5Seq]; norm_num)

/-- In `exampleDeg5Seq`, index `3` lies inside the second hull segment, so $I_3 = \{1/10\}$. -/
theorem dominanceInterval_exampleDeg5Seq_three :
    dominanceInterval exampleDeg5Seq 3 = {1 / 10} := by
  simpa [tropicalRoots_exampleDeg5Seq] using
    dominanceInterval_eq_singleton_of_on_segment (by omega) exampleDeg5Seq_nonneg
      (by simp [exampleDeg5Seq]) (by simp [exampleDeg5Seq]) (i := 1)
      (by simp [tropicalRootCount_def, upperHullVertices_exampleDeg5Seq]) (j := 3)
      (by simp [upperHullVertices_exampleDeg5Seq]) (by simp [upperHullVertices_exampleDeg5Seq]) (by
        simp only [upperHullVertices_exampleDeg5Seq, tropicalRoots_exampleDeg5Seq]
        simp [exampleDeg5Seq]; norm_num)

/-- Non-tautology witness: `[0, 5]` is not an upper convex hull chain for `exampleDeg5Seq`. -/
theorem not_isUpperHullChain_exampleDeg5Seq_trivial :
    ¬ IsUpperHullChain exampleDeg5Seq ([0, 5] : List (Fin 6)) := fun h ↦ by
  have heq := isUpperHullChain_unique h isUpperHullChain_exampleDeg5Seq; simp at heq

end ConcreteWitness

end TropicalScaling
