module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.KoszulPushforward
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ThetaIntegral
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Non-Vanishing of the Brill–Noether Determinant Integral

This file proves the non-vanishing of the top-degree Brill–Noether integral on `C^n`
and deduces the existence of a positive twist `ℓ : ℕ` where the twisted Koszul pushforward
class has nonzero integral.

## Main Results

- `ePoly`, `monomFact`, `expPoly`, `homEval`: polynomial encoding of the Macdonald formula
  classes in `EvenCohom g n`.
- `det_bnPolyMatrix_eq_bordered`: reduces the `r × r` determinant
  `det_{i,j} ePoly (s - r - 1) (s + j - i)` via two unit upper triangular Pascal matrices and a
  unit bidiagonal border to an `(r + 1) × (r + 1)` determinant of monomials `monomFact`.
- `integral_brillNoetherDet_mul_sumPt_ne_zero`: proves
  `∫ (brillNoetherDet g n r s * eSumPt g n ^ (n - r * s)) ≠ 0` by evaluating the resulting
  rational determinant via `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`.
- `exists_koszulPush_eval_ne_zero`: deduces that for `1 ≤ r`, `1 ≤ s`, `(r + 1) * s ≤ g`,
  and `n = g - s`, there exists `ℓ : ℕ` such that
  `∫ (koszulPush r (n - r + s) (expNilp ∘ chernRoot g n r) * todd g n * expNilp (ℓ • eSumPt)) ≠ 0`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherFormula

open EvenCohom

/-! ### 1. Polynomial Encoding of Macdonald Classes -/

/-- Macdonald coefficient polynomial `e_k(β) = ∑_{j=0}^k descBinom (β - j) (k - j) / j! · X^j`
for `k ≥ 0`, and `0` for `k < 0`. -/
noncomputable def ePoly (β : ℚ) (k : ℤ) : Polynomial ℚ :=
  if 0 ≤ k then
    ∑ j ∈ Finset.range (k.toNat + 1),
      Polynomial.monomial j (descBinom (β - (j : ℚ)) (k.toNat - j) * ((j.factorial : ℚ)⁻¹))
  else 0

/-- Scaled monomial `X^m / m!` for `m ≥ 0`, and `0` for `m < 0`. -/
noncomputable def monomFact (m : ℤ) : Polynomial ℚ :=
  if 0 ≤ m then Polynomial.monomial m.toNat ((m.toNat.factorial : ℚ)⁻¹) else 0

/-- Truncated exponential polynomial `∑_{m=0}^g X^m / m!`. -/
noncomputable def expPoly (g : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (g + 1), Polynomial.monomial m ((m.factorial : ℚ)⁻¹)

/-- Reciprocal factorial `1 / m!` for `m ≥ 0`, and `0` for `m < 0`. -/
def invFact (m : ℤ) : ℚ :=
  if 0 ≤ m then ((m.toNat.factorial : ℚ)⁻¹) else 0

/-- Homogeneous evaluation of a rational polynomial `p` at `(θ, X)` of total degree `d` in
`EvenCohom g n`. -/
noncomputable def homEval (g n d : ℕ) (p : Polynomial ℚ) : EvenCohom g n :=
  ∑ j ∈ Finset.range (d + 1), (p.coeff j) • (eTheta g n ^ j * eSumPt g n ^ (d - j))

@[simp]
lemma ePoly_of_neg (β : ℚ) {k : ℤ} (hk : k < 0) : ePoly β k = 0 := by
  unfold ePoly
  exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hk h).elim

@[simp]
lemma monomFact_of_neg {m : ℤ} (hm : m < 0) : monomFact m = 0 := by
  unfold monomFact
  exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hm h).elim

@[simp]
lemma invFact_of_neg {m : ℤ} (hm : m < 0) : invFact m = 0 := by
  unfold invFact
  exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hm h).elim

lemma invFact_of_nonneg {m : ℤ} (hm : 0 ≤ m) : invFact m = ((m.toNat.factorial : ℚ)⁻¹) := by
  unfold invFact
  exact ite_eq_left_iff.mpr fun h => (h hm).elim

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma ePoly_coeff (β : ℚ) (k : ℤ) (j : ℕ) :
    (ePoly β k).coeff j =
      if 0 ≤ k ∧ j ≤ k.toNat then
        descBinom (β - (j : ℚ)) (k.toNat - j) * ((j.factorial : ℚ)⁻¹)
      else 0 := by
  unfold ePoly
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left_iff.mpr fun h => (h hk).elim, poly_sum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hj : j ≤ k.toNat
    · rw [ite_eq_left_iff.mpr fun h => (h ⟨hk, hj⟩).elim, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
    · rw [ite_eq_right_iff.mpr fun h => (hj h.2).elim]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≤ k.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : i ≠ j := by omega
      simp [hne]
  · rw [ite_eq_right_iff.mpr fun h => (hk h).elim, Polynomial.coeff_zero,
      ite_eq_right_iff.mpr fun h => (hk h.1).elim]

lemma monomFact_coeff (m : ℤ) (j : ℕ) :
    (monomFact m).coeff j =
      if 0 ≤ m ∧ m.toNat = j then ((m.toNat.factorial : ℚ)⁻¹) else 0 := by
  unfold monomFact
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left_iff.mpr fun h => (h hm).elim, Polynomial.coeff_monomial]
    by_cases hmj : m.toNat = j
    · simp [hm, hmj]
    · simp [hm, hmj]
  · rw [ite_eq_right_iff.mpr fun h => (hm h).elim, Polynomial.coeff_zero,
      ite_eq_right_iff.mpr fun h => (hm h.1).elim]

lemma expPoly_coeff (g j : ℕ) :
    (expPoly g).coeff j = if j ≤ g then ((j.factorial : ℚ)⁻¹) else 0 := by
  unfold expPoly
  rw [poly_sum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hj : j ≤ g
  · rw [ite_eq_left_iff.mpr fun h => (h hj).elim, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · rw [ite_eq_right_iff.mpr fun h => (hj h).elim]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hig : i ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : i ≠ j := by omega
    simp [hne]

/-- Unconditional Pascal recurrence `e_k(β + 1) = e_k(β) + e_{k - 1}(β)`. -/
lemma ePoly_add_one (β : ℚ) (k : ℤ) :
    ePoly (β + 1) k = ePoly β k + ePoly β (k - 1) := by
  ext j
  rw [Polynomial.coeff_add, ePoly_coeff, ePoly_coeff, ePoly_coeff]
  by_cases hk : 0 ≤ k
  · by_cases hk0 : k = 0
    · subst hk0
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]
    · have hk1 : 0 ≤ k - 1 := by omega
      have hto : (k - 1).toNat = k.toNat - 1 := by omega
      by_cases hjk : j ≤ k.toNat
      · by_cases hjeq : j = k.toNat
        · subst hjeq
          have hnot : ¬ (k.toNat ≤ (k - 1).toNat) := by omega
          rw [ite_eq_left_iff.mpr fun h => (h ⟨hk, le_rfl⟩).elim,
            ite_eq_left_iff.mpr fun h => (h ⟨hk, le_rfl⟩).elim,
            ite_eq_right_iff.mpr fun h => (hnot h.2).elim, add_zero, Nat.sub_self,
            descBinom_zero, descBinom_zero]
        · have hj1 : j ≤ (k - 1).toNat := by omega
          have hsub : k.toNat - j = ((k - 1).toNat - j) + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h => (h ⟨hk, hjk⟩).elim,
            ite_eq_left_iff.mpr fun h => (h ⟨hk, hjk⟩).elim,
            ite_eq_left_iff.mpr fun h => (h ⟨hk1, hj1⟩).elim, hsub, ← add_mul]
          congr 1
          have harg : β + 1 - (j : ℚ) = (β - (j : ℚ)) + 1 := by ring
          rw [harg, descBinom_add_one]
      · have hnot1 : ¬ (j ≤ (k - 1).toNat) := by omega
        rw [ite_eq_right_iff.mpr fun h => (hjk h.2).elim,
          ite_eq_right_iff.mpr fun h => (hjk h.2).elim,
          ite_eq_right_iff.mpr fun h => (hnot1 h.2).elim, add_zero]
  · have hnot1 : ¬ (0 ≤ k - 1) := by omega
    rw [ite_eq_right_iff.mpr fun h => (hk h.1).elim,
      ite_eq_right_iff.mpr fun h => (hk h.1).elim,
      ite_eq_right_iff.mpr fun h => (hnot1 h.1).elim, add_zero]

/-- Iterated Pascal recurrence `e_k(β + m) = ∑_{t=0}^m C(m, t) · e_{k - t}(β)`. -/
lemma ePoly_add_nat (β : ℚ) (m : ℕ) : ∀ k : ℤ,
    ePoly (β + (m : ℚ)) k =
      ∑ t ∈ Finset.range (m + 1), ((m.choose t : ℚ) • ePoly β (k - (t : ℤ))) := by
  induction m with
  | zero =>
    intro k
    simp
  | succ m ih =>
    intro k
    have hshift : β + ((m + 1 : ℕ) : ℚ) = (β + (m : ℚ)) + 1 := by push_cast; ring
    rw [hshift, ePoly_add_one, ih k, ih (k - 1)]
    have h1 : ∑ t ∈ Finset.range (m + 1), ((m.choose t : ℚ) • ePoly β (k - (t : ℤ))) =
        ∑ t ∈ Finset.range (m + 2), ((m.choose t : ℚ) • ePoly β (k - (t : ℤ))) := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_smul, add_zero]
    have h2 : ∑ t ∈ Finset.range (m + 1), ((m.choose t : ℚ) • ePoly β (k - 1 - (t : ℤ))) =
        ∑ t ∈ Finset.range (m + 2),
          (if t = 0 then (0 : Polynomial ℚ)
           else (m.choose (t - 1) : ℚ) • ePoly β (k - (t : ℤ))) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 2
      omega
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases t with
    | zero => simp
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul,
        Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add, add_comm]

/-- Specialization `e_k(k - 2) = monomFact k - monomFact (k - 1)` for all `k : ℤ`. -/
lemma ePoly_sub_two (k : ℤ) :
    ePoly ((k : ℚ) - 2) k = monomFact k - monomFact (k - 1) := by
  ext j
  rw [Polynomial.coeff_sub, ePoly_coeff, monomFact_coeff, monomFact_coeff]
  by_cases hk : 0 ≤ k
  · have hkn : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk
    by_cases hjk : j ≤ k.toNat
    · rw [ite_eq_left_iff.mpr fun h => (h ⟨hk, hjk⟩).elim]
      by_cases hjeq : j = k.toNat
      · subst hjeq
        have hnot : ¬ (0 ≤ k - 1 ∧ (k - 1).toNat = k.toNat) := by omega
        rw [ite_eq_left_iff.mpr fun h => (h ⟨hk, rfl⟩).elim,
          ite_eq_right_iff.mpr fun h => (hnot h).elim, sub_zero, Nat.sub_self, descBinom_zero,
          one_mul]
      · by_cases hj1 : j + 1 = k.toNat
        · have hk1 : 0 ≤ k - 1 := by omega
          have hto1 : (k - 1).toNat = j := by omega
          have hne : k.toNat ≠ j := by omega
          have hsub : k.toNat - j = 1 := by omega
          have harg : (k : ℚ) - 2 - (j : ℚ) = -1 := by
            have hjq : (j : ℚ) + 1 = (k : ℚ) := by
              rw [← hkn]; exact_mod_cast hj1
            linarith
          rw [ite_eq_right_iff.mpr fun h => (hne h.2).elim,
            ite_eq_left_iff.mpr fun h => (h ⟨hk1, hto1⟩).elim, zero_sub, hsub, harg, descBinom_succ,
            descBinom_zero, Nat.cast_zero, sub_zero, one_mul, Nat.cast_one, div_one, neg_one_mul,
            hto1]
        · have hj2 : j + 2 ≤ k.toNat := by omega
          have hne1 : k.toNat ≠ j := by omega
          have hne2 : ¬ (0 ≤ k - 1 ∧ (k - 1).toNat = j) := by omega
          rw [ite_eq_right_iff.mpr fun h => (hne1 h.2).elim,
            ite_eq_right_iff.mpr fun h => (hne2 h).elim, sub_zero]
          set m : ℕ := k.toNat - 2 - j
          have harg : (k : ℚ) - 2 - (j : ℚ) = (m : ℚ) := by
            have hnat : m + 2 + j = k.toNat := by omega
            have hq : (m : ℚ) + 2 + (j : ℚ) = (k : ℚ) := by
              rw [← hkn]; exact_mod_cast hnat
            linarith
          rw [harg, descBinom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · have hne1 : k.toNat ≠ j := by omega
      have hne2 : ¬ (0 ≤ k - 1 ∧ (k - 1).toNat = j) := by omega
      rw [ite_eq_right_iff.mpr fun h => (hjk h.2).elim,
        ite_eq_right_iff.mpr fun h => (hne1 h.2).elim,
        ite_eq_right_iff.mpr fun h => (hne2 h).elim, sub_zero]
  · have hnot1 : ¬ (0 ≤ k - 1) := by omega
    rw [ite_eq_right_iff.mpr fun h => (hk h.1).elim,
      ite_eq_right_iff.mpr fun h => (hk h.1).elim,
      ite_eq_right_iff.mpr fun h => (hnot1 h.1).elim, sub_zero]

/-! ### 2. Compatibility with `homEval`, `brillNoetherDet`, and `integral` -/

lemma homEval_zero (g n d : ℕ) : homEval g n d 0 = 0 := by
  unfold homEval
  simp

lemma homEval_add (g n d : ℕ) (p q : Polynomial ℚ) :
    homEval g n d (p + q) = homEval g n d p + homEval g n d q := by
  unfold homEval
  simp_rw [Polynomial.coeff_add, add_smul]
  rw [Finset.sum_add_distrib]

lemma homEval_smul (g n d : ℕ) (c : ℚ) (p : Polynomial ℚ) :
    homEval g n d (c • p) = c • homEval g n d p := by
  unfold homEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_smul]

lemma homEval_sum {ι : Type*} (g n d : ℕ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    homEval g n d (∑ i ∈ s, f i) = ∑ i ∈ s, homEval g n d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [homEval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, homEval_add, ih]

lemma homEval_mul (g n d₁ d₂ : ℕ) {p q : Polynomial ℚ}
    (hp : ∀ j, d₁ < j → p.coeff j = 0) (hq : ∀ j, d₂ < j → q.coeff j = 0) :
    homEval g n d₁ p * homEval g n d₂ q = homEval g n (d₁ + d₂) (p * q) := by
  unfold homEval
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ j₁ ∈ Finset.range (d₁ + 1), ∀ j₂ ∈ Finset.range (d₂ + 1),
      (p.coeff j₁ • (eTheta g n ^ j₁ * eSumPt g n ^ (d₁ - j₁))) *
        (q.coeff j₂ • (eTheta g n ^ j₂ * eSumPt g n ^ (d₂ - j₂))) =
      (p.coeff j₁ * q.coeff j₂) •
        (eTheta g n ^ (j₁ + j₂) * eSumPt g n ^ (d₁ + d₂ - (j₁ + j₂))) := by
    intro j₁ hj₁ j₂ hj₂
    have h1 : j₁ ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h2 : j₂ ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    rw [smul_mul_smul_comm]
    congr 1
    have hsub : (d₁ - j₁) + (d₂ - j₂) = d₁ + d₂ - (j₁ + j₂) := by omega
    calc
      eTheta g n ^ j₁ * eSumPt g n ^ (d₁ - j₁) * (eTheta g n ^ j₂ * eSumPt g n ^ (d₂ - j₂))
          = (eTheta g n ^ j₁ * eTheta g n ^ j₂) *
              (eSumPt g n ^ (d₁ - j₁) * eSumPt g n ^ (d₂ - j₂)) := by ring
      _ = eTheta g n ^ (j₁ + j₂) * eSumPt g n ^ (d₁ + d₂ - (j₁ + j₂)) := by
            rw [← pow_add, ← pow_add, hsub]
  rw [Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun j₂ hj₂ => hterm j₁ hj₁ j₂ hj₂]
  rw [← Finset.sum_product']
  have hfiber : ∀ j ∈ Finset.range (d₁ + d₂ + 1),
      ((p * q).coeff j) • (eTheta g n ^ j * eSumPt g n ^ (d₁ + d₂ - j)) =
      ∑ x ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x => x.1 + x.2 = j),
        (p.coeff x.1 * q.coeff x.2) •
          (eTheta g n ^ (x.1 + x.2) * eSumPt g n ^ (d₁ + d₂ - (x.1 + x.2))) := by
    intro j hj
    rw [Polynomial.coeff_mul, Finset.sum_smul]
    have hsub :
        (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x => x.1 + x.2 = j) ⊆
        Finset.antidiagonal j := by
      intro x hx
      rw [Finset.mem_antidiagonal]
      exact (Finset.mem_filter.mp hx).2
    symm
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]]
    apply Finset.sum_subset hsub
    intro x hx hnot
    have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hxsum, and_true,
      not_and, not_lt] at hnot
    by_cases h1 : x.1 < d₁ + 1
    · have h2 : d₂ < x.2 := by have := hnot h1; omega
      rw [hq x.2 h2, mul_zero, zero_smul]
    · have h1' : d₁ < x.1 := by omega
      rw [hp x.1 h1', zero_mul, zero_smul]
  rw [Finset.sum_congr rfl hfiber,
    ← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)]
  intro x hx
  simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
  omega

lemma homEval_mul_eSumPt_pow (g n d ρ : ℕ) {p : Polynomial ℚ}
    (hp : ∀ j, d < j → p.coeff j = 0) :
    homEval g n d p * eSumPt g n ^ ρ = homEval g n (d + ρ) p := by
  have h1 : eSumPt g n ^ ρ = homEval g n ρ 1 := by
    unfold homEval
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Polynomial.coeff_one, hj]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ ρ))).elim
  rw [h1, homEval_mul g n d ρ hp (fun j hj => by
    rw [Polynomial.coeff_one]
    exact ite_eq_right_iff.mpr fun h => ((by omega : j ≠ 0) h).elim), mul_one]

/-- Top-degree integral of `homEval g n n p` expressed via `(p * expPoly g).coeff g`. -/
lemma integral_homEval {g n : ℕ} (hng : n ≤ g) {p : Polynomial ℚ}
    (hp : ∀ j, n < j → p.coeff j = 0) :
    integral (homEval g n n p) =
      (n.factorial : ℚ) * (g.factorial : ℚ) * (p * expPoly g).coeff g := by
  unfold homEval
  rw [integral_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      integral (p.coeff j • (eTheta g n ^ j * eSumPt g n ^ (n - j))) =
      (n.factorial : ℚ) * (g.factorial : ℚ) *
        (p.coeff j * (((g - j).factorial : ℚ)⁻¹)) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjg : j ≤ g := le_trans hjn hng
    have hmul := integral_theta_pow_sumPt_pow g n j hjn
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hgjf : ((g - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (g - j))
    have hbase : integral (eTheta g n ^ j * eSumPt g n ^ (n - j)) =
        (n.factorial : ℚ) * (j.factorial : ℚ) * (g.choose j : ℚ) := by
      rw [integral_smul] at hmul
      have h := congrArg ((j.factorial : ℚ) * ·) hmul
      field_simp at h
      linarith
    have hch : (g.choose j : ℚ) * (j.factorial : ℚ) * ((g - j).factorial : ℚ) =
        (g.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjg
    rw [integral_smul, hbase]
    field_simp
    calc
      p.coeff j * (j.factorial : ℚ) * (g.choose j : ℚ) * ((g - j).factorial : ℚ)
          = p.coeff j * ((g.choose j : ℚ) * (j.factorial : ℚ) * ((g - j).factorial : ℚ)) := by
            ring
      _ = p.coeff j * (g.factorial : ℚ) := by rw [hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j m => p.coeff j * (expPoly g).coeff m)]
  have hsplit : Finset.range (g + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (g + 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (g + 1)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ j ∈ Finset.Ico (n + 1) (g + 1), p.coeff j * (expPoly g).coeff (g - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnj : n < j := (Finset.mem_Ico.mp hj).1
    rw [hp j hnj, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [expPoly_coeff, ite_eq_left_iff.mpr fun h => (h (by omega)).elim]

/-- The Brill–Noether `r × r` polynomial matrix with entries `ePoly (s - r - 1) (s + j - i)`. -/
noncomputable def bnPolyMatrix (r s : ℕ) : Matrix (Fin r) (Fin r) (Polynomial ℚ) :=
  Matrix.of fun i j : Fin r =>
    ePoly ((s : ℚ) - (r : ℚ) - 1) ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))

lemma hSym_chernRoot_eq_homEval {g n r s : ℕ} (hs : s ≤ g) (hn : n = g - s) (k : ℕ) :
    hSym (chernRoot g n r) k = homEval g n k (ePoly ((s : ℚ) - (r : ℚ) - 1) (k : ℤ)) := by
  rw [hSym_chernRoot]
  unfold homEval
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ePoly_coeff,
    ite_eq_left_iff.mpr fun h => (h ⟨Int.natCast_nonneg k, by simpa using hjk⟩).elim,
    Int.toNat_natCast]
  have hgn : (g : ℚ) - (n : ℚ) = (s : ℚ) := by
    rw [hn, Nat.cast_sub hs]; ring
  have harg : (g : ℚ) - 1 - (r : ℚ) - (n : ℚ) - (j : ℚ) =
      ((s : ℚ) - (r : ℚ) - 1) - (j : ℚ) := by linarith
  rw [harg]

lemma bnPolyMatrix_det_coeff_zero (r s : ℕ) {j : ℕ} (hj : r * s < j) :
    (bnPolyMatrix r s).det.coeff j = 0 := by
  rw [Matrix.det_apply, poly_sum_coeff]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  suffices h : (∏ i : Fin r, bnPolyMatrix r s (σ i) i).coeff j = 0 by rw [h, mul_zero]
  by_cases hall : ∀ i : Fin r, 0 ≤ (s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)
  · have hdeg : ∀ (S : Finset (Fin r)) (t : ℕ),
        (∑ i ∈ S, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat) < t →
        (∏ i ∈ S, bnPolyMatrix r s (σ i) i).coeff t = 0 := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro t ht
        simp only [Finset.sum_empty] at ht
        rw [Finset.prod_empty, Polynomial.coeff_one,
          ite_eq_right_iff.mpr fun h => ((by omega : t ≠ 0) h).elim]
      | insert a S ha ih =>
        intro t ht
        rw [Finset.sum_insert ha] at ht
        rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpt : p.1 + p.2 = t := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : ((s : ℤ) + (a.1 : ℤ) - ((σ a).1 : ℤ)).toNat < p.1
        · change (ePoly _ _).coeff p.1 * _ = 0
          rw [ePoly_coeff, ite_eq_right_iff.mpr fun h => (not_le_of_gt hp1 h.2).elim, zero_mul]
        · rw [ih p.2 (by omega), mul_zero]
    have hsum : ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat = r * s := by
      have hz : ((∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℕ) : ℤ) =
          (r : ℤ) * (s : ℤ) := by
        rw [Nat.cast_sum]
        have heq : ∑ i : Fin r, (((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℤ) =
            ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)) :=
          Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hall i)
        rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp σ (fun i : Fin r => (i.1 : ℤ)), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp
      exact_mod_cast hz
    exact hdeg Finset.univ j (by omega)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have h0 : ∏ i : Fin r, bnPolyMatrix r s (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      change ePoly _ _ = 0
      exact ePoly_of_neg _ hi₀
    rw [h0, Polynomial.coeff_zero]

/-- Identification of `brillNoetherDet g n r s` with
`homEval g n (r * s) (bnPolyMatrix r s).det`. -/
lemma brillNoetherDet_eq_homEval {g n r s : ℕ} (hs : s ≤ g) (hn : n = g - s) :
    brillNoetherDet g n r s = homEval g n (r * s) (bnPolyMatrix r s).det := by
  unfold brillNoetherDet
  rw [Matrix.det_apply, Matrix.det_apply, homEval_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    homEval_smul]
  congr 1
  by_cases hall : ∀ i : Fin r, 0 ≤ (s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)
  · have hprod : ∀ S : Finset (Fin r),
        ∏ i ∈ S,
          (if 0 ≤ (s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ) then
            hSym (chernRoot g n r) ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat
          else 0) =
        homEval g n (∑ i ∈ S, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat)
          (∏ i ∈ S, bnPolyMatrix r s (σ i) i) ∧
        (∀ j, (∑ i ∈ S, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat) < j →
          (∏ i ∈ S, bnPolyMatrix r s (σ i) i).coeff j = 0) := by
      intro S
      induction S using Finset.induction with
      | empty =>
        refine ⟨?_, ?_⟩
        · simp only [Finset.prod_empty, Finset.sum_empty]
          unfold homEval
          simp
        · intro j hj
          simp only [Finset.sum_empty] at hj
          rw [Finset.prod_empty, Polynomial.coeff_one,
            ite_eq_right_iff.mpr fun h => ((by omega : j ≠ 0) h).elim]
      | insert a S ha ih =>
        have hda : ∀ j, ((s : ℤ) + (a.1 : ℤ) - ((σ a).1 : ℤ)).toNat < j →
            (bnPolyMatrix r s (σ a) a).coeff j = 0 := by
          intro j hj
          change (ePoly _ _).coeff j = 0
          rw [ePoly_coeff, ite_eq_right_iff.mpr fun h => (not_le_of_gt hj h.2).elim]
        have ha_eq : (if 0 ≤ (s : ℤ) + (a.1 : ℤ) - ((σ a).1 : ℤ) then
              hSym (chernRoot g n r) ((s : ℤ) + (a.1 : ℤ) - ((σ a).1 : ℤ)).toNat
            else 0) =
            homEval g n ((s : ℤ) + (a.1 : ℤ) - ((σ a).1 : ℤ)).toNat
              (bnPolyMatrix r s (σ a) a) := by
          rw [ite_eq_left_iff.mpr fun h => (h (hall a)).elim, hSym_chernRoot_eq_homEval hs hn]
          congr 1
          change ePoly _ _ = ePoly _ _
          rw [Int.toNat_of_nonneg (hall a)]
        refine ⟨?_, ?_⟩
        · rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
            ha_eq, ih.1, homEval_mul g n _ _ hda ih.2]
        · intro j hj
          rw [Finset.sum_insert ha] at hj
          rw [Finset.prod_insert ha, Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hpt : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : ((s : ℤ) + (a.1 : ℤ) - ((σ a).1 : ℤ)).toNat < p.1
          · rw [hda p.1 hp1, zero_mul]
          · rw [ih.2 p.2 (by omega), mul_zero]
    have hsum : ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat = r * s := by
      have hz : ((∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℕ) : ℤ) =
          (r : ℤ) * (s : ℤ) := by
        rw [Nat.cast_sum]
        have heq : ∑ i : Fin r, (((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℤ) =
            ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)) :=
          Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hall i)
        rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp σ (fun i : Fin r => (i.1 : ℤ)), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp
      exact_mod_cast hz
    have hfin := (hprod Finset.univ).1
    rw [hsum] at hfin
    simpa only [Matrix.of_apply] using hfin
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hL : ∏ i : Fin r,
        (Matrix.of fun a j : Fin r =>
          if 0 ≤ (s : ℤ) + (j.1 : ℤ) - (a.1 : ℤ) then
            hSym (chernRoot g n r) ((s : ℤ) + (j.1 : ℤ) - (a.1 : ℤ)).toNat
          else 0) (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hi₀ h).elim
    have hR : ∏ i : Fin r, bnPolyMatrix r s (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      change ePoly _ _ = 0
      exact ePoly_of_neg _ hi₀
    rw [hL, hR, homEval_zero]

/-! ### 3. Determinant Reduction to the Bordered Monomial Matrix -/

/-- The `(r + 1) × (r + 1)` bordered polynomial matrix with row `0` all ones and row `i + 1`
given by `monomFact (s + j - 1 - i)`. -/
noncomputable def borderedMatrix (r s : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial ℚ) :=
  Matrix.of fun k j : Fin (r + 1) =>
    if k = 0 then 1 else monomFact ((s : ℤ) + (j.1 : ℤ) - (k.1 : ℤ))

/-- Determinant reduction `(bnPolyMatrix r s).det = (borderedMatrix r s).det`. -/
lemma det_bnPolyMatrix_eq_bordered (r s : ℕ) :
    (bnPolyMatrix r s).det = (borderedMatrix r s).det := by
  let R : Matrix (Fin r) (Fin r) (Polynomial ℚ) :=
    Matrix.of fun a j =>
      if a ≤ j then Polynomial.C ((j.1.choose (j.1 - a.1) : ℚ)) else 0
  let L : Matrix (Fin r) (Fin r) (Polynomial ℚ) :=
    Matrix.of fun i b =>
      if i ≤ b then Polynomial.C (((r - 1 - i.1).choose (b.1 - i.1) : ℚ)) else 0
  have hR_ut : R.IsUpperTriangular := by
    intro a j hja
    have hnot : ¬ (a ≤ j) := not_le_of_gt hja
    simp [R, hnot]
  have hL_ut : L.IsUpperTriangular := by
    intro i b hbi
    have hnot : ¬ (i ≤ b) := not_le_of_gt hbi
    simp [L, hnot]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hR_ut]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [R]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_ut]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L]
  let M1 : Matrix (Fin r) (Fin r) (Polynomial ℚ) :=
    Matrix.of fun i j =>
      ePoly ((s : ℚ) - (r : ℚ) - 1 + (j.1 : ℚ)) ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))
  have hMR : bnPolyMatrix r s * R = M1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    simp only [bnPolyMatrix, R, M1, Matrix.of_apply, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ePoly_add_nat]
    refine Finset.sum_bij (fun a _ => j.1 - a.1) ?_ ?_ ?_ ?_
    · intro a ha
      have haj : a.1 ≤ j.1 := (Finset.mem_filter.mp ha).2
      exact Finset.mem_range.mpr (by omega)
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁.1 ≤ j.1 := (Finset.mem_filter.mp ha₁).2
      have h2 : a₂.1 ≤ j.1 := (Finset.mem_filter.mp ha₂).2
      exact Fin.ext (by omega)
    · intro t ht
      have htj : t ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      refine ⟨⟨j.1 - t, by have := j.2; omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    · intro a ha
      have haj : a.1 ≤ j.1 := (Finset.mem_filter.mp ha).2
      rw [mul_comm, ← Polynomial.smul_eq_C_mul]
      congr 2
      omega
  let M2 : Matrix (Fin r) (Fin r) (Polynomial ℚ) :=
    Matrix.of fun i j =>
      monomFact ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)) -
        monomFact ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) - 1)
  have hLM1 : L * M1 = M2 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    simp only [L, M1, M2, Matrix.of_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← ePoly_sub_two]
    have hshift : (((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℚ) - 2 =
        ((s : ℚ) - (r : ℚ) - 1 + (j.1 : ℚ)) + ((r - 1 - i.1 : ℕ) : ℚ) := by
      have hi : i.1 ≤ r - 1 := by have := i.2; omega
      have h1 : 1 ≤ r := by have := i.2; omega
      push_cast
      rw [Nat.cast_sub hi, Nat.cast_sub h1, Nat.cast_one]
      ring
    rw [hshift, ePoly_add_nat]
    refine Finset.sum_bij (fun b _ => b.1 - i.1) ?_ ?_ ?_ ?_
    · intro b hb
      have hib : i.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
      have hb' := b.2
      exact Finset.mem_range.mpr (by omega)
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : i.1 ≤ b₁.1 := (Finset.mem_filter.mp hb₁).2
      have h2 : i.1 ≤ b₂.1 := (Finset.mem_filter.mp hb₂).2
      exact Fin.ext (by omega)
    · intro t ht
      have ht' : t ≤ r - 1 - i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hi' := i.2
      refine ⟨⟨i.1 + t, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    · intro b hb
      have hib : i.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
      rw [← Polynomial.smul_eq_C_mul]
      congr 2
      omega
  have hM2_det : (bnPolyMatrix r s).det = M2.det := by
    calc
      (bnPolyMatrix r s).det
          = L.det * ((bnPolyMatrix r s).det * R.det) := by rw [hL_det, hR_det, mul_one, one_mul]
      _ = (L * (bnPolyMatrix r s * R)).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = M2.det := by rw [hMR, hLM1]
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial ℚ) :=
    Matrix.of fun a j =>
      if a = j then 1 else if a.1 + 1 = j.1 then -1 else 0
  have hD_ut : D.IsUpperTriangular := by
    intro a j hja
    have hne1 : a ≠ j := ne_of_gt hja
    have hne2 : a.1 + 1 ≠ j.1 := by have : j.1 < a.1 := hja; omega
    simp [D, hne1, hne2]
  have hD_det : D.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hD_ut]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [D]
  have hBD_zero : ∀ j : Fin (r + 1),
      (borderedMatrix r s * D) 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply]
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp [borderedMatrix, D]
      · intro a _ ha
        simp [D, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ j' =>
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      have hpair : ({j'.succ, j'.castSucc} : Finset (Fin (r + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
        have hne : j'.castSucc ≠ j'.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [borderedMatrix, D, hne]
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have hne2 : a.1 ≠ j'.1 := by
          intro heq
          apply ha.2
          exact Fin.ext heq
        simp [D, ha.1, hne2]
  have hBD_sub : (borderedMatrix r s * D).submatrix Fin.succ Fin.succ = M2 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    have hpair : ({j.succ, j.castSucc} : Finset (Fin (r + 1))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
      have hne : j.castSucc ≠ j.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [borderedMatrix, D, M2, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, hne,
        Fin.val_castSucc, Fin.val_succ, mul_one, mul_neg, ← sub_eq_add_neg]
      congr 2 <;> omega
    · intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have hne2 : a.1 ≠ j.1 := by
        intro heq
        apply ha.2
        exact Fin.ext heq
      simp [D, ha.1, hne2]
  have hBD_det : (borderedMatrix r s * D).det = M2.det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · rw [hBD_zero 0, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      exact congrArg Matrix.det hBD_sub
    · intro j _ hj
      rw [hBD_zero j, ite_eq_right_iff.mpr fun h => (hj h).elim, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hM2_det, ← hBD_det, Matrix.det_mul, hD_det, mul_one]

/-! ### 4. Evaluation of `(borderedMatrix r s).det * expPoly g` at Degree `g` -/

/-- The `(r + 1) × (r + 1)` rational factorial matrix whose determinant equals
`((borderedMatrix r s).det * expPoly g).coeff g`. -/
def bnRatMatrix (r s ρ : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
  Matrix.of fun k j : Fin (r + 1) =>
    if k = 0 then invFact ((s : ℤ) + (ρ : ℤ) + (j.1 : ℤ))
    else invFact ((s : ℤ) + (j.1 : ℤ) - (k.1 : ℤ))

private lemma prod_monomFact_eval (r s : ℕ) (σ : Equiv.Perm (Fin (r + 1)))
    (hall : ∀ k : Fin (r + 1), σ k ≠ 0 → 0 ≤ (s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)) :
    (∏ k : Fin (r + 1), borderedMatrix r s (σ k) k) =
      Polynomial.monomial
        (∑ k ∈ Finset.univ.erase (σ.symm 0),
          ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)).toNat)
        (∏ k ∈ Finset.univ.erase (σ.symm 0),
          invFact ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ))) := by
  have hmem : σ.symm 0 ∈ (Finset.univ : Finset (Fin (r + 1))) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem]
  have h0 : borderedMatrix r s (σ (σ.symm 0)) (σ.symm 0) = 1 := by
    simp [borderedMatrix]
  rw [h0, one_mul]
  have hgen : ∀ S : Finset (Fin (r + 1)), σ.symm 0 ∉ S →
      (∏ k ∈ S, borderedMatrix r s (σ k) k) =
        Polynomial.monomial
          (∑ k ∈ S, ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)).toNat)
          (∏ k ∈ S, invFact ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ))) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simp
    | insert a S ha ih =>
      intro hnot
      have hne0 : σ a ≠ 0 := by
        intro h; apply hnot
        have : a = σ.symm 0 := by rw [← h, Equiv.symm_apply_apply]
        subst this; exact Finset.mem_insert_self _ _
      have hnotS : σ.symm 0 ∉ S := fun h => hnot (Finset.mem_insert_of_mem h)
      have ha_nonneg := hall a hne0
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih hnotS]
      simp only [borderedMatrix, Matrix.of_apply, ite_eq_right_iff.mpr fun h => (hne0 h).elim]
      unfold monomFact
      rw [ite_eq_left_iff.mpr fun h => (h ha_nonneg).elim, invFact_of_nonneg ha_nonneg,
        Polynomial.monomial_mul_monomial]
  exact hgen (Finset.univ.erase (σ.symm 0)) (Finset.notMem_erase _ _)

/-- Coefficient extraction
`((borderedMatrix r s).det * expPoly g).coeff g = (bnRatMatrix r s ρ).det`. -/
lemma coeff_bordered_mul_expPoly_eq_det {g r s ρ : ℕ} (hg : (r + 1) * s + ρ = g) :
    ((borderedMatrix r s).det * expPoly g).coeff g = (bnRatMatrix r s ρ).det := by
  rw [Matrix.det_apply, Finset.sum_mul, poly_sum_coeff, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  by_cases hall : ∀ k : Fin (r + 1), σ k ≠ 0 → 0 ≤ (s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)
  · rw [prod_monomFact_eval r s σ hall]
    set k₀ : Fin (r + 1) := σ.symm 0
    set D : ℕ := ∑ k ∈ Finset.univ.erase k₀, ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)).toNat
    have hD_int : (D : ℤ) = (r : ℤ) * (s : ℤ) - (k₀.1 : ℤ) := by
      have h1 : (D : ℤ) = ∑ k ∈ Finset.univ.erase k₀, ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : σ k ≠ 0 := by
          intro h
          have hk_eq : k = k₀ := by
            change k = σ.symm 0
            rw [← h, Equiv.symm_apply_apply]
          exact (Finset.ne_of_mem_erase hk) hk_eq
        exact Int.toNat_of_nonneg (hall k hne)
      have htot : ∑ k : Fin (r + 1), ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ)) =
          ((r + 1 : ℕ) : ℤ) * (s : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp σ (fun k : Fin (r + 1) => (k.1 : ℤ)), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp
      have hk0_term : (s : ℤ) + (k₀.1 : ℤ) - ((σ k₀).1 : ℤ) = (s : ℤ) + (k₀.1 : ℤ) := by
        simp [k₀]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hk0_term] at htot
      push_cast at htot
      linarith
    have hmul : (r + 1) * s = r * s + s := by ring
    have hDg : D ≤ g := by omega
    have hgD : g - D = s + ρ + k₀.1 := by omega
    have hcoeff :
        (Polynomial.monomial D
            (∏ k ∈ Finset.univ.erase k₀, invFact ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ))) *
          expPoly g).coeff g =
        (∏ k ∈ Finset.univ.erase k₀, invFact ((s : ℤ) + (k.1 : ℤ) - ((σ k).1 : ℤ))) *
          (expPoly g).coeff (g - D) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h => (h hDg).elim]
    rw [hcoeff, expPoly_coeff, ite_eq_left_iff.mpr fun h => (h (by omega)).elim]
    have hmem : k₀ ∈ (Finset.univ : Finset (Fin (r + 1))) := Finset.mem_univ k₀
    rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
    congr 1
    · have hk0_eq : σ k₀ = 0 := Equiv.apply_symm_apply σ 0
      simp only [bnRatMatrix, Matrix.of_apply, hk0_eq, ↓reduceIte]
      rw [invFact_of_nonneg (by omega), hgD]
      have hto : ((s : ℤ) + (ρ : ℤ) + (k₀.1 : ℤ)).toNat = s + ρ + k₀.1 := by omega
      rw [hto]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hne : σ k ≠ 0 := by
        intro h
        have hk_eq : k = k₀ := by
          change k = σ.symm 0
          rw [← h, Equiv.symm_apply_apply]
        exact (Finset.ne_of_mem_erase hk) hk_eq
      simp [bnRatMatrix, hne]
  · push Not at hall
    obtain ⟨k₁, hne1, hneg1⟩ := hall
    have hL : ∏ k : Fin (r + 1), borderedMatrix r s (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
      simp [borderedMatrix, hne1, monomFact_of_neg hneg1]
    have hR : ∏ k : Fin (r + 1), bnRatMatrix r s ρ (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
      simp [bnRatMatrix, hne1, invFact_of_neg hneg1]
    rw [hL, zero_mul, Polynomial.coeff_zero, hR]

/-! ### 5. Non-Vanishing via Vandermonde Determinant -/

private lemma desc_prod_eq_factorial_div {a r j : ℕ} (hj : j ≤ r) :
    ((a + (r - j)).factorial : ℚ) * ((a.factorial : ℚ)⁻¹) =
      ∏ t ∈ Finset.Ico (j + 1) (r + 1), ((a : ℚ) - (j : ℚ) + (t : ℚ)) := by
  have hind : ∀ d : ℕ, ((a + d).factorial : ℚ) * ((a.factorial : ℚ)⁻¹) =
      ∏ u ∈ Finset.range d, ((a : ℚ) + (u : ℚ) + 1) := by
    intro d
    induction d with
    | zero =>
      have haf : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      simp [haf]
    | succ d ih =>
      calc
        ((a + (d + 1)).factorial : ℚ) * ((a.factorial : ℚ)⁻¹)
            = (((a + d + 1 : ℕ) : ℚ) * ((a + d).factorial : ℚ)) * ((a.factorial : ℚ)⁻¹) := by
              rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul]
        _ = (((a + d).factorial : ℚ) * ((a.factorial : ℚ)⁻¹)) * ((a + d + 1 : ℕ) : ℚ) := by ring
        _ = (∏ u ∈ Finset.range d, ((a : ℚ) + (u : ℚ) + 1)) * ((a + d + 1 : ℕ) : ℚ) := by rw [ih]
        _ = ∏ u ∈ Finset.range (d + 1), ((a : ℚ) + (u : ℚ) + 1) := by
              rw [Finset.prod_range_succ]; congr 1; push_cast; ring
  rw [hind (r - j)]
  refine Finset.prod_bij (fun u _ => u + j + 1) ?_ ?_ ?_ ?_
  · intro u hu
    have hu' := Finset.mem_range.mp hu
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro u₁ _ u₂ _ h; omega
  · intro t ht
    have ht' := Finset.mem_Ico.mp ht
    exact ⟨t - j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro u _
    push_cast; ring

/-- Non-vanishing of `(bnRatMatrix r s ρ).det` for `1 ≤ s`. -/
lemma det_bnRatMatrix_ne_zero {r s ρ : ℕ} (hs : 1 ≤ s) :
    (bnRatMatrix r s ρ).det ≠ 0 := by
  let b : Fin (r + 1) → ℤ := fun k =>
    if k = 0 then (s : ℤ) + (ρ : ℤ) else (s : ℤ) - (k.1 : ℤ)
  have hb_entry : ∀ k j : Fin (r + 1),
      bnRatMatrix r s ρ k j = invFact (b k + (j.1 : ℤ)) := by
    intro k j
    simp only [bnRatMatrix, Matrix.of_apply, b]
    split_ifs
    · rfl
    · congr 1; omega
  have hb_add_r : ∀ k : Fin (r + 1), 0 ≤ b k + (r : ℤ) := by
    intro k
    have hk := k.2
    simp only [b]
    split_ifs <;> omega
  have hb_inj : Function.Injective (fun k : Fin (r + 1) => (b k : ℚ)) := by
    intro k₁ k₂ h
    have hz : b k₁ = b k₂ := Int.cast_injective h
    simp only [b] at hz
    split_ifs at hz with h1 h2 h2
    · rw [h1, h2]
    · have hk2 : 1 ≤ k₂.1 := Nat.pos_of_ne_zero (fun hc => h2 (Fin.ext hc))
      omega
    · have hk1 : 1 ≤ k₁.1 := Nat.pos_of_ne_zero (fun hc => h1 (Fin.ext hc))
      omega
    · exact Fin.ext (by omega)
  let m : Fin (r + 1) → ℕ := fun k => (b k + (r : ℤ)).toNat
  have hm_cast : ∀ k, (m k : ℤ) = b k + (r : ℤ) := fun k => Int.toNat_of_nonneg (hb_add_r k)
  let P : Fin (r + 1) → Polynomial ℚ := fun j =>
    ∏ t ∈ Finset.Ico (j.1 + 1) (r + 1), (Polynomial.X + Polynomial.C (t : ℚ))
  have hP_eval : ∀ k j : Fin (r + 1),
      ((m k).factorial : ℚ) * bnRatMatrix r s ρ k j = (P j).eval (b k : ℚ) := by
    intro k j
    rw [hb_entry]
    have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
    have hPeval : (P j).eval (b k : ℚ) =
        ∏ t ∈ Finset.Ico (j.1 + 1) (r + 1), ((b k : ℚ) + (t : ℚ)) := by
      simp [P, Polynomial.eval_prod]
    rw [hPeval]
    by_cases hnonneg : 0 ≤ b k + (j.1 : ℤ)
    · rw [invFact_of_nonneg hnonneg]
      set a : ℕ := (b k + (j.1 : ℤ)).toNat
      have ha : (a : ℤ) = b k + (j.1 : ℤ) := Int.toNat_of_nonneg hnonneg
      have hmk : m k = a + (r - j.1) := by
        have := hm_cast k; omega
      rw [hmk, desc_prod_eq_factorial_div hjr]
      refine Finset.prod_congr rfl fun t _ => ?_
      have haq : (a : ℚ) = (b k : ℚ) + (j.1 : ℚ) := by exact_mod_cast ha
      linarith
    · rw [invFact_of_neg (not_le.mp hnonneg), mul_zero]
      symm
      set t₀ : ℕ := (-b k).toNat
      have ht0_int : (t₀ : ℤ) = -b k := Int.toNat_of_nonneg (by omega)
      have ht0_mem : t₀ ∈ Finset.Ico (j.1 + 1) (r + 1) := by
        have := hb_add_r k
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine Finset.prod_eq_zero ht0_mem ?_
      have ht0q : (t₀ : ℚ) = -(b k : ℚ) := by exact_mod_cast ht0_int
      linarith
  have hP_monic : ∀ j : Fin (r + 1), (P j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C (t : ℚ)
  have hP_deg : ∀ j : Fin (r + 1), (P j).natDegree = r - j.1 := by
    intro j
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic (Finset.Ico (j.1 + 1) (r + 1))
      (fun t : ℕ => Polynomial.X + Polynomial.C (t : ℚ))
      (fun t _ => Polynomial.monic_X_add_C (t : ℚ))]
    simp_rw [Polynomial.natDegree_X_add_C]
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
    omega
  let Q : Fin (r + 1) → Polynomial ℚ := fun j => P (Fin.rev j)
  have hQ_monic : ∀ j : Fin (r + 1), (Q j).Monic := fun j => hP_monic (Fin.rev j)
  have hQ_deg : ∀ j : Fin (r + 1), (Q j).natDegree = j.1 := by
    intro j
    rw [hP_deg (Fin.rev j), Fin.val_rev]
    have := j.2
    omega
  let M' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun k j => ((m k).factorial : ℚ) * bnRatMatrix r s ρ k j
  have hM'_det : M'.det = (∏ k : Fin (r + 1), ((m k).factorial : ℚ)) * (bnRatMatrix r s ρ).det := by
    have htr : M'.transpose =
        Matrix.of fun j k => ((m k).factorial : ℚ) * (bnRatMatrix r s ρ).transpose j k := by
      refine Matrix.ext fun j k => ?_
      simp [M']
    rw [← Matrix.det_transpose M', htr, Matrix.det_mul_row, Matrix.det_transpose]
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
    Matrix.of fun k j => (Q j).eval (b k : ℚ)
  have hN_eq : N = (M'.transpose.submatrix (Fin.revPerm (n := r + 1)) id).transpose := by
    refine Matrix.ext fun k j => ?_
    simp [N, M', Q, hP_eval]
  have hN_det : N.det = (((Equiv.Perm.sign (Fin.revPerm (n := r + 1)) : ℤ) : ℚ)) * M'.det := by
    rw [hN_eq, Matrix.det_transpose, Matrix.det_permute (Fin.revPerm (n := r + 1)) M'.transpose,
      Matrix.det_transpose]
  have hN_vand : N.det = (Matrix.vandermonde fun k => (b k : ℚ)).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun k => (b k : ℚ)) Q hQ_deg
      hQ_monic).symm
  have hN_ne : N.det ≠ 0 := by
    rw [hN_vand]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hb_inj
  have hM'_ne : M'.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hN_det
    exact hN_ne hN_det
  intro h0
  rw [h0, mul_zero] at hM'_det
  exact hM'_ne hM'_det

/-! ### 6. Main Non-Vanishing Theorems -/

/-- Non-vanishing of the top-degree Brill–Noether determinantal integral on `C^n`. -/
theorem integral_brillNoetherDet_mul_sumPt_ne_zero {g n r s : ℕ}
    (hs : 1 ≤ s) (hbn : (r + 1) * s ≤ g) (hn : n = g - s) :
    integral (brillNoetherDet g n r s * eSumPt g n ^ (n - r * s)) ≠ 0 := by
  have hsg : s ≤ g := by
    have : 1 * s ≤ (r + 1) * s := Nat.mul_le_mul_right s (Nat.succ_pos r)
    omega
  have hng : n ≤ g := by omega
  have hrs_le : r * s ≤ n := by
    have : r * s + s = (r + 1) * s := by ring
    omega
  set ρ : ℕ := n - r * s
  have hsum : r * s + ρ = n := by omega
  have hg : (r + 1) * s + ρ = g := by
    have : (r + 1) * s = r * s + s := by ring
    omega
  rw [brillNoetherDet_eq_homEval hsg hn,
    homEval_mul_eSumPt_pow g n (r * s) ρ (fun j hj => bnPolyMatrix_det_coeff_zero r s hj),
    hsum, integral_homEval hng (fun j hj => bnPolyMatrix_det_coeff_zero r s (by omega)),
    det_bnPolyMatrix_eq_bordered, coeff_bordered_mul_expPoly_eq_det hg]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (det_bnRatMatrix_ne_zero hs)
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g)

private lemma todd_sub_one_hasMinDeg (g n : ℕ) : (todd g n - 1).HasMinDeg 2 := by
  classical
  have hprod : ∀ S : Finset (Fin n),
      ((∏ a ∈ S, (1 + (1 - (g : ℚ)) • ePt (g := g) a)) - 1).HasMinDeg 2 := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, sub_self]
      exact HasMinDeg.zero 2
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      have hdecomp :
          (1 + (1 - (g : ℚ)) • ePt (g := g) a) *
              (∏ b ∈ S, (1 + (1 - (g : ℚ)) • ePt (g := g) b)) - 1 =
          ((∏ b ∈ S, (1 + (1 - (g : ℚ)) • ePt (g := g) b)) - 1) +
            ((1 - (g : ℚ)) • ePt (g := g) a) *
              (∏ b ∈ S, (1 + (1 - (g : ℚ)) • ePt (g := g) b)) := by ring
      rw [hdecomp]
      refine ih.add ?_
      have h1 : ((1 - (g : ℚ)) • ePt (g := g) a).HasMinDeg 2 :=
        (hasMinDeg_ePt a).smul _
      have h0 : (∏ b ∈ S, (1 + (1 - (g : ℚ)) • ePt (g := g) b)).HasMinDeg 0 :=
        fun u _ => Nat.zero_le _
      simpa using h1.mul h0
  exact hprod Finset.univ

private lemma exists_nat_eval_ne_zero {F : Polynomial ℚ} (hF : F ≠ 0) :
    ∃ ℓ : ℕ, F.eval (ℓ : ℚ) ≠ 0 := by
  by_contra hall
  push Not at hall
  let S : Finset ℚ := (Finset.range (F.roots.card + 1)).image (Nat.cast : ℕ → ℚ)
  have hS_sub : S ⊆ F.roots.toFinset := by
    intro x hx
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF]
    exact hall ℓ
  have hcard1 : S.card = F.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : S.card ≤ F.roots.toFinset.card := Finset.card_le_card hS_sub
  have hcard3 : F.roots.toFinset.card ≤ F.roots.card := Multiset.toFinset_card_le F.roots
  omega

/-- Existence of a positive twist `ℓ : ℕ` where the twisted Koszul pushforward integral on `C^n`
does not vanish. -/
theorem exists_koszulPush_eval_ne_zero {g n r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hbn : (r + 1) * s ≤ g) (hn : n = g - s) :
    ∃ ℓ : ℕ,
      integral
        (koszulPush r (n - r + s) (fun a => expNilp (chernRoot g n r a)) *
          todd g n * expNilp ((ℓ : ℚ) • eSumPt g n)) ≠ 0 := by
  have hrs_le : r * s ≤ n := by
    have : r * s + s = (r + 1) * s := by ring
    omega
  have hrn : r ≤ n := le_trans (Nat.le_mul_of_pos_right r hs) hrs_le
  have hn1 : 1 ≤ n := le_trans hr hrn
  set K : EvenCohom g n := koszulPush r (n - r + s) (fun a => expNilp (chernRoot g n r a))
  set ρ : ℕ := n - r * s
  have hρn : ρ ≤ n := by omega
  have hK := koszulPush_sub_brillNoetherDet_hasMinDeg (g := g) (s := s) hn1 hrn
  have hdiff : (K * todd g n - brillNoetherDet g n r s).HasMinDeg (2 * r * s + 2) := by
    have hdecomp : K * todd g n - brillNoetherDet g n r s =
        K * (todd g n - 1) + (K - brillNoetherDet g n r s) := by ring
    rw [hdecomp]
    exact (hK.1.mul (todd_sub_one_hasMinDeg g n)).add hK.2
  have htop_eq : K * todd g n * eSumPt g n ^ ρ = brillNoetherDet g n r s * eSumPt g n ^ ρ := by
    apply sub_eq_zero.mp
    rw [← sub_mul]
    have hdeg := hdiff.mul (hasMinDeg_eSumPt.pow ρ)
    have hgt : 2 * n < 2 * r * s + 2 + ρ * 2 := by
      rw [mul_assoc]; omega
    exact eq_zero_of_hasMinDeg_gt hgt hdeg
  let F : Polynomial ℚ :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.monomial k (((k.factorial : ℚ)⁻¹) * integral (K * todd g n * eSumPt g n ^ k))
  have hF_eval : ∀ ℓ : ℕ,
      F.eval (ℓ : ℚ) = integral (K * todd g n * expNilp ((ℓ : ℚ) • eSumPt g n)) := by
    intro ℓ
    change (Polynomial.evalRingHom (ℓ : ℚ)) F = _
    unfold F
    rw [map_sum]
    have hexp : expNilp ((ℓ : ℚ) • eSumPt g n) =
        ∑ k ∈ Finset.range (n + 1),
          (((k.factorial : ℚ)⁻¹) * (ℓ : ℚ) ^ k) • eSumPt g n ^ k := by
      rw [expNilp_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow, smul_smul]
    rw [hexp, Finset.mul_sum, integral_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (Polynomial.monomial k _).eval (ℓ : ℚ) = _
    rw [Polynomial.eval_monomial, mul_smul_comm, integral_smul]
    ring
  have hF_coeff_ρ : F.coeff ρ =
      ((ρ.factorial : ℚ)⁻¹) * integral (brillNoetherDet g n r s * eSumPt g n ^ ρ) := by
    unfold F
    rw [poly_sum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single ρ]
    · simp [htop_eq]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hρn))).elim
  have hF_ne : F ≠ 0 := by
    intro h0
    have hcoeff0 : F.coeff ρ = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hF_coeff_ρ] at hcoeff0
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ρ)))
      (integral_brillNoetherDet_mul_sumPt_ne_zero hs hbn hn) hcoeff0
  obtain ⟨ℓ, hℓ⟩ := exists_nat_eval_ne_zero hF_ne
  exact ⟨ℓ, by rwa [← hF_eval ℓ]⟩

end AlgebraicGeometry.BrillNoetherFormula

end
