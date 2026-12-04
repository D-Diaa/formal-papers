module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rademacher Signed and Spread Zero-Sum Counts over Prime Fields

Quantitative enumeration and combinatorial tail bounds for $2k$-tuples of Rademacher signs
and coordinate indices whose signed linear combination vanishes in `ZMod p`:

1. **Unrestricted signed zero-sum count (`rademacherSignedSumCount`)**: exact count of pairs
   $(\varepsilon, \mathrm{idx}) \in \{\pm 1\}^{2k} \times \{1, \dots, n\}^{2k}$ satisfying
   $\sum_{r=1}^{2k} \varepsilon_r a_{\mathrm{idx}(r)} = 0$ in `ZMod p`, trivial upper bound
   `rademacherSignedSumCount_le`, and normalization at $k = 0$
   (`rademacherSignedSumCount_zero_k`).
2. **Spread signed zero-sum count (`rademacherSpreadSumCount`)**: restriction to tuples whose
   coordinate tuple hits at least $(1 + \beta) k$ distinct indices, comparison
   `rademacherSpreadSumCount_le_signed`, normalization `rademacherSpreadSumCount_zero_k`, and
   the combinatorial spread tail bound `rademacherSignedSumCount_le_spread`.

## Main declarations

* `ProbabilityTheory.rademacherSignedSumCount`, `ProbabilityTheory.rademacherSignedSumCount_def`,
  `ProbabilityTheory.rademacherSignedSumCount_le`,
  `ProbabilityTheory.rademacherSignedSumCount_zero_k`.
* `ProbabilityTheory.rademacherSpreadSumCount`, `ProbabilityTheory.rademacherSpreadSumCount_def`,
  `ProbabilityTheory.rademacherSpreadSumCount_le_signed`,
  `ProbabilityTheory.rademacherSpreadSumCount_zero_k`,
  `ProbabilityTheory.rademacherSignedSumCount_le_spread`.
-/

public section
noncomputable section

namespace ProbabilityTheory

/-! ### Rademacher signed and spread zero-sum counts in `ZMod p` -/

section RademacherCounts

/-- Number of pairs `(ε, idx) : (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)` whose signed
sum `∑ r, (±1) * a (idx r)` equals `0` in `ZMod p`. -/
def rademacherSignedSumCount (p n k : ℕ) (a : Fin n → ZMod p) : ℕ :=
  ((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n))).filter fun x ↦
    ∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0).card

/-- Definitional expansion of `ProbabilityTheory.rademacherSignedSumCount`. -/
theorem rademacherSignedSumCount_def (p n k : ℕ) (a : Fin n → ZMod p) :
    rademacherSignedSumCount p n k a =
      ((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n))).filter fun x ↦
        ∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0).card := by rfl

/-- Total count bound `rademacherSignedSumCount p n k a ≤ 2 ^ (2 * k) * n ^ (2 * k)`. -/
theorem rademacherSignedSumCount_le (p n k : ℕ) (a : Fin n → ZMod p) :
    rademacherSignedSumCount p n k a ≤ 2 ^ (2 * k) * n ^ (2 * k) := by
  rw [rademacherSignedSumCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- At `k = 0`, the unique empty tuple has zero sum, so `rademacherSignedSumCount p n 0 a = 1`. -/
theorem rademacherSignedSumCount_zero_k (p n : ℕ) (a : Fin n → ZMod p) :
    rademacherSignedSumCount p n 0 a = 1 := by
  rw [rademacherSignedSumCount_def]
  have h :
      ((Finset.univ : Finset ((Fin (2 * 0) → Bool) × (Fin (2 * 0) → Fin n))).filter fun x ↦
        ∑ r : Fin (2 * 0), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0) =
      Finset.univ := by
    ext x; simp
  rw [h]; simp

/-- Number of pairs `(ε, idx) : (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)` whose signed
sum vanishes in `ZMod p` and whose coordinate tuple `idx` hits at least `(1 + β) * k` distinct
indices in `Fin n`. -/
def rademacherSpreadSumCount (p n k : ℕ) (β : ℝ) (a : Fin n → ZMod p) : ℕ :=
  ((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n))).filter fun x ↦
    (∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0) ∧
      (1 + β) * (k : ℝ) ≤ ((Finset.univ.image x.2).card : ℝ)).card

/-- Definitional expansion of `ProbabilityTheory.rademacherSpreadSumCount`. -/
theorem rademacherSpreadSumCount_def (p n k : ℕ) (β : ℝ) (a : Fin n → ZMod p) :
    rademacherSpreadSumCount p n k β a =
      ((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n))).filter fun x ↦
        (∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0) ∧
          (1 + β) * (k : ℝ) ≤ ((Finset.univ.image x.2).card : ℝ)).card := by rfl

/-- The spread count never exceeds the unrestricted signed zero-sum count. -/
theorem rademacherSpreadSumCount_le_signed (p n k : ℕ) (β : ℝ) (a : Fin n → ZMod p) :
    rademacherSpreadSumCount p n k β a ≤ rademacherSignedSumCount p n k a := by
  rw [rademacherSpreadSumCount_def, rademacherSignedSumCount_def]
  exact Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1

/-- At `k = 0`, `rademacherSpreadSumCount p n 0 β a = 1`. -/
theorem rademacherSpreadSumCount_zero_k (p n : ℕ) (β : ℝ) (a : Fin n → ZMod p) :
    rademacherSpreadSumCount p n 0 β a = 1 := by
  rw [rademacherSpreadSumCount_def]
  have h :
      ((Finset.univ : Finset ((Fin (2 * 0) → Bool) × (Fin (2 * 0) → Fin n))).filter fun x ↦
        (∑ r : Fin (2 * 0), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0) ∧
          (1 + β) * ((0 : ℕ) : ℝ) ≤ ((Finset.univ.image x.2).card : ℝ)) =
      Finset.univ := by
    ext x; simp
  rw [h]; simp

private lemma geom_half_sum_le_two (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h_eq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

private lemma sum_range_inv_sqrt_two_le :
    ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / Real.sqrt 2) ^ j ≤ 7 / 2
  | 0 => by simp; norm_num
  | 1 => by simp; norm_num
  | N + 2 => by
    have ih := sum_range_inv_sqrt_two_le N
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [one_div_pow, Real.sq_sqrt zero_le_two]
    have hpull : ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ (k + 1 + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k + 1 + 1 = 2 + k by omega, pow_add, hsq]
    have hsqrt2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]; linarith
    rw [hpull]; simp only [pow_zero]; linarith

private lemma two_pow_pred_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, hj => by omega
  | 1, _ => by norm_num
  | j + 2, _ => by
    have ih := two_pow_pred_le_factorial (j + 1) (by omega)
    rw [Nat.factorial_succ, show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_mul_factorial_le_pow (n m : ℕ) :
    (n.choose m : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
  have hnat : n.choose m * m.factorial ≤ n ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n m
  exact_mod_cast hnat

private lemma one_add_inv_pow_le_three {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [add_comm 1 (1 / (m : ℝ)), add_pow]
  have hterm (j : ℕ) (_ : j ∈ Finset.range (m + 1)) :
      (1 / (m : ℝ)) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ) ≤
        if j = 0 then 1 else (1 / 2 : ℝ) ^ (j - 1) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h)), one_pow, mul_one,
        one_div_pow, one_div_mul_eq_div]
      have hjfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have h1 : (m.choose j : ℝ) / (m : ℝ) ^ j ≤ 1 / (j.factorial : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hm_pos j) hjfac_pos, one_mul]
        exact choose_mul_factorial_le_pow m j
      have h2 : (2 : ℝ) ^ (j - 1) ≤ (j.factorial : ℝ) := by
        exact_mod_cast two_pow_pred_le_factorial j (by omega)
      exact h1.trans (by
        rw [one_div_pow]; exact one_div_le_one_div_of_le (pow_pos zero_lt_two _) h2)
  calc ∑ j ∈ Finset.range (m + 1),
        (1 / (m : ℝ)) ^ j * (1 : ℝ) ^ (m - j) * (m.choose j : ℝ)
      ≤ ∑ j ∈ Finset.range (m + 1), if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1) :=
        Finset.sum_le_sum hterm
    _ = 1 + ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 2 : ℝ) ^ (j - 1) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega)]; simp only [↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by simp only [Finset.mem_Ico] at hj; omega
        simp [hj0]
    _ = 1 + ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
        congr 1; refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
          (fun i hi ↦ ⟨i + 1, Finset.mem_Ico.mpr
            ⟨by omega, by simp only [Finset.mem_range] at hi; omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
    _ ≤ 3 := by linarith [geom_half_sum_le_two m]

private lemma pow_self_le_three_pow_mul_factorial :
    ∀ m : ℕ, (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * (m.factorial : ℝ)
  | 0 => by norm_num
  | m + 1 => by
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · have hm : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have ih := pow_self_le_three_pow_mul_factorial m
      have hstep : ((m + 1 : ℕ) : ℝ) ^ m ≤ 3 * (m : ℝ) ^ m := by
        have heq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
          push_cast; field_simp [hm_pos.ne']
        rw [heq, mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three hm) (pow_nonneg hm_pos.le m)
      calc ((m + 1 : ℕ) : ℝ) ^ (m + 1)
          = ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m := pow_succ' _ _
        _ ≤ ((m + 1 : ℕ) : ℝ) * (3 * (m : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ ≤ ((m + 1 : ℕ) : ℝ) * (3 * ((3 : ℝ) ^ m * (m.factorial : ℝ))) := by gcongr
        _ = (3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

private lemma choose_cast_le_three_mul_div_pow {n m : ℕ} (hm : 1 ≤ m) :
    (n.choose m : ℝ) ≤ (3 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmul : (n.choose m : ℝ) * (m : ℝ) ^ m ≤ (3 * (n : ℝ)) ^ m := by
    calc (n.choose m : ℝ) * (m : ℝ) ^ m
        ≤ (n.choose m : ℝ) * ((3 : ℝ) ^ m * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (pow_self_le_three_pow_mul_factorial m) (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ m * ((n.choose m : ℝ) * (m.factorial : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ m * (n : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (choose_mul_factorial_le_pow n m) (pow_nonneg (by norm_num) m)
      _ = (3 * (n : ℝ)) ^ m := (mul_pow 3 (n : ℝ) m).symm
  rw [div_pow]; exact (le_div_iff₀ (pow_pos hm_pos m)).mpr hmul

private lemma card_tuple_image_le_bound (n k m : ℕ) (hmn : m ≤ n) :
    ((Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n))).filter fun x ↦
      (Finset.univ.image x.2).card ≤ m).card ≤ 4 ^ k * n.choose m * m ^ (2 * k) := by
  let S_all :=
    (Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n))).filter fun x ↦
      (Finset.univ.image x.2).card ≤ m
  let fiber (U : Finset (Fin n)) : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)) :=
    Finset.univ.filter fun x ↦ Finset.univ.image x.2 ⊆ U
  have hsub : S_all ⊆ ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion fiber := by
    intro x hx; simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_superset_card_eq hx (by simpa using hmn)
    exact Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUcard⟩,
      by simp [fiber, hUsub]⟩
  have hfiber_card (U : Finset (Fin n))
      (hU : U ∈ (Finset.univ : Finset (Fin n)).powersetCard m) :
      (fiber U).card ≤ 4 ^ k * m ^ (2 * k) := by
    have hUcard : U.card = m := (Finset.mem_powersetCard.mp hU).2
    let e : ((Fin (2 * k) → Bool) × (Fin (2 * k) → U)) →
        ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)) := fun y ↦ (y.1, fun r ↦ (y.2 r).1)
    have he_inj : Function.Injective e := fun y₁ y₂ h ↦ by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext h1 (funext fun r ↦ Subtype.ext (congrFun h2 r))
    have hfiber_sub : fiber U ⊆ Finset.univ.image e := by
      intro x hx
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_subset_iff] at hx
      exact Finset.mem_image.mpr
        ⟨(x.1, fun r ↦ ⟨x.2 r, hx r trivial⟩), Finset.mem_univ _, rfl⟩
    calc (fiber U).card ≤ (Finset.univ.image e).card := Finset.card_le_card hfiber_sub
      _ = (Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → U))).card :=
          Finset.card_image_of_injective _ he_inj
      _ = 4 ^ k * m ^ (2 * k) := by simp [hUcard, pow_mul]
  calc S_all.card ≤ (((Finset.univ : Finset (Fin n)).powersetCard m).biUnion fiber).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (fiber U).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard m, 4 ^ k * m ^ (2 * k) :=
        Finset.sum_le_sum hfiber_card
    _ = 4 ^ k * n.choose m * m ^ (2 * k) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; ring

/-- Combinatorial spread bound: up to an additive error `(40 * k ^ (1 - β) * n ^ (1 + β)) ^ k`,
every signed zero-sum tuple in `rademacherSignedSumCount p n k a` is counted in
`rademacherSpreadSumCount p n k β a`. -/
theorem rademacherSignedSumCount_le_spread {p n k : ℕ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hk : k ≤ n / 2) (a : Fin n → ZMod p) :
    (rademacherSignedSumCount p n k a : ℝ) ≤
      (rademacherSpreadSumCount p n k β a : ℝ) +
        (40 * (k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [rademacherSignedSumCount_zero_k, rademacherSpreadSumCount_zero_k]; norm_num
  · have hk1 : 1 ≤ k := by omega
    have h2kn : 2 * k ≤ n := by omega
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let m : ℕ := ⌊(1 + β) * (k : ℝ)⌋₊
    have hm_le_real : (m : ℝ) ≤ (1 + β) * (k : ℝ) := Nat.floor_le (by positivity)
    have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_le_2k : m ≤ 2 * k := Nat.floor_le_of_le (by push_cast; nlinarith)
    let U := (Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)))
    let S_all := U.filter fun x ↦
      ∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0
    let S_spread := U.filter fun x ↦
      (∑ r : Fin (2 * k), (if x.1 r then (1 : ZMod p) else -1) * a (x.2 r) = 0) ∧
        (1 + β) * (k : ℝ) ≤ ((Finset.univ.image x.2).card : ℝ)
    let S_small := U.filter fun x ↦ (Finset.univ.image x.2).card ≤ m
    have hpart : S_all ⊆ S_spread ∪ S_small := by
      intro x hx; simp only [S_all, Finset.mem_filter] at hx
      by_cases hsp : (1 + β) * (k : ℝ) ≤ ((Finset.univ.image x.2).card : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2, hsp⟩)
      · push Not at hsp
        have hlt : (((Finset.univ.image x.2).card : ℕ) : ℝ) < (m : ℝ) + 1 :=
          hsp.trans (Nat.lt_floor_add_one _)
        have hcard_le : (Finset.univ.image x.2).card ≤ m := by
          have : (Finset.univ.image x.2).card < m + 1 := by exact_mod_cast hlt
          omega
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_le⟩)
    have hcard_nat : S_all.card ≤ S_spread.card + 4 ^ k * n.choose m * m ^ (2 * k) :=
      (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (card_tuple_image_le_bound n k m (hm_le_2k.trans h2kn)) _))
    have hcard_real : (rademacherSignedSumCount p n k a : ℝ) ≤
        (rademacherSpreadSumCount p n k β a : ℝ) +
          (4 : ℝ) ^ k * (n.choose m : ℝ) * (m : ℝ) ^ (2 * k) := by
      change (S_all.card : ℝ) ≤ (S_spread.card : ℝ) + _
      exact_mod_cast hcard_nat
    have hchoose := choose_cast_le_three_mul_div_pow (n := n) hm1
    have hsplit_pow : (m : ℝ) ^ (2 * k) = (m : ℝ) ^ m * (m : ℝ) ^ (2 * k - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le_2k]
    have h3k : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show m ≤ 3 * k by omega)
    have hconst_part : (3 : ℝ) ^ m * (m : ℝ) ^ (2 * k - m) ≤
        (9 : ℝ) ^ k * (k : ℝ) ^ (2 * k - m) := by
      calc (3 : ℝ) ^ m * (m : ℝ) ^ (2 * k - m)
          ≤ (3 : ℝ) ^ m * (3 * (k : ℝ)) ^ (2 * k - m) := by gcongr
        _ = (3 : ℝ) ^ (m + (2 * k - m)) * (k : ℝ) ^ (2 * k - m) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ = (9 : ℝ) ^ k * (k : ℝ) ^ (2 * k - m) := by
            rw [Nat.add_sub_of_le hm_le_2k, pow_mul]; norm_num
    have hnk_ge_one : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, one_mul]; exact_mod_cast (show k ≤ n by omega)
    have hnk_pow : (k : ℝ) ^ (2 * k - m) * (n : ℝ) ^ m ≤
        ((k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k := by
      have h1 : (k : ℝ) ^ (2 * k - m) * (n : ℝ) ^ m =
          (k : ℝ) ^ (2 * k) * ((n : ℝ) / (k : ℝ)) ^ (m : ℝ) := by
        rw [Real.div_rpow hn_pos.le hk_pos.le, Real.rpow_natCast, Real.rpow_natCast,
          show (k : ℝ) ^ (2 * k) = (k : ℝ) ^ (2 * k - m) * (k : ℝ) ^ m by
            rw [← pow_add, Nat.sub_add_cancel hm_le_2k]]
        field_simp [hk_pos.ne']
      have h2 := Real.rpow_le_rpow_of_exponent_le hnk_ge_one hm_le_real
      have h3 : (k : ℝ) ^ (2 * k) * ((n : ℝ) / (k : ℝ)) ^ ((1 + β) * (k : ℝ)) =
          ((k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k := by
        rw [Real.div_rpow hn_pos.le hk_pos.le, mul_pow,
          ← Real.rpow_natCast ((k : ℝ) ^ (1 - β)) k,
          ← Real.rpow_natCast ((n : ℝ) ^ (1 + β)) k,
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast (k : ℝ) (2 * k)]
        have hsub : (k : ℝ) ^ ((2 * k : ℕ) : ℝ) / (k : ℝ) ^ ((1 + β) * (k : ℝ)) =
            (k : ℝ) ^ ((1 - β) * (k : ℝ)) := by
          rw [← Real.rpow_sub hk_pos]; congr 1; push_cast; ring
        calc (k : ℝ) ^ ((2 * k : ℕ) : ℝ) *
              ((n : ℝ) ^ ((1 + β) * (k : ℝ)) / (k : ℝ) ^ ((1 + β) * (k : ℝ)))
            = ((k : ℝ) ^ ((2 * k : ℕ) : ℝ) / (k : ℝ) ^ ((1 + β) * (k : ℝ))) *
                (n : ℝ) ^ ((1 + β) * (k : ℝ)) := by ring
          _ = (k : ℝ) ^ ((1 - β) * (k : ℝ)) * (n : ℝ) ^ ((1 + β) * (k : ℝ)) := by rw [hsub]
      rw [h1, ← h3]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hk_pos.le _)
    have htail : (4 : ℝ) ^ k * (n.choose m : ℝ) * (m : ℝ) ^ (2 * k) ≤
        (40 * (k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k := by
      calc (4 : ℝ) ^ k * (n.choose m : ℝ) * (m : ℝ) ^ (2 * k)
          ≤ (4 : ℝ) ^ k * (3 * (n : ℝ) / (m : ℝ)) ^ m * (m : ℝ) ^ (2 * k) := by gcongr
        _ = (4 : ℝ) ^ k * ((3 : ℝ) ^ m * (m : ℝ) ^ (2 * k - m)) * (n : ℝ) ^ m := by
            rw [div_pow, mul_pow, hsplit_pow]; field_simp [hm_pos.ne']
        _ ≤ (4 : ℝ) ^ k * ((9 : ℝ) ^ k * (k : ℝ) ^ (2 * k - m)) * (n : ℝ) ^ m := by gcongr
        _ = ((4 : ℝ) ^ k * (9 : ℝ) ^ k) * ((k : ℝ) ^ (2 * k - m) * (n : ℝ) ^ m) := by ring
        _ ≤ (40 : ℝ) ^ k * ((k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k := by
            rw [← mul_pow]; gcongr; norm_num
        _ = (40 * (k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k := by rw [← mul_pow]; ring
    linarith

end RademacherCounts

end ProbabilityTheory
