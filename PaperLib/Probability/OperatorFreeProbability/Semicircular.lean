module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import PaperLib.Probability.OperatorFreeProbability.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Operator-Valued Semicircular Elements, Functional Equation, and Scalar Distributions

Operator-valued semicircular elements over a unital C⋆-algebra `B`, the noncrossing pair-partition
recursion `opValSemicircularMoment`, the Helton–Rashidi Far–Speicher Cauchy functional equation
`b * G b = 1 + (D + η (G b)) * G b`, scalar pushforward probability distributions, and centered
imaginary-axis positivity.

## Main declarations

* `ProbabilityTheory.opValSemicircularMoment`, `ProbabilityTheory.opValSemicircularMoment_zero`,
  `ProbabilityTheory.opValSemicircularMoment_one`,
  `ProbabilityTheory.opValSemicircularMoment_succ`,
  `ProbabilityTheory.opValSemicircularMoment_of_even`,
  `ProbabilityTheory.opValSemicircularMoment_two_mul`,
  `ProbabilityTheory.opValSemicircularMoment_three`.
* `ProbabilityTheory.IsOpValSemicircular`, `ProbabilityTheory.isOpValSemicircular_iff`,
  `ProbabilityTheory.IsOpValSemicircular.apply_self`,
  `ProbabilityTheory.IsOpValSemicircular.apply_mul_self`,
  `ProbabilityTheory.IsOpValSemicircular.centered_moment_two_mul`,
  `ProbabilityTheory.IsOpValSemicircular.centered_pow_two_mul_add_one`,
  `ProbabilityTheory.IsOpValSemicircular.mul_opValCauchyTransform_eq`.
* `ProbabilityTheory.existsUnique_scalarDistribution`, `ProbabilityTheory.scalarDistribution`,
  `ProbabilityTheory.scalarDistribution_def`,
  `ProbabilityTheory.isProbabilityMeasure_scalarDistribution`,
  `ProbabilityTheory.cauchyTransform_scalarDistribution`,
  `ProbabilityTheory.eq_scalarDistribution_of_cauchyTransform`,
  `ProbabilityTheory.nonneg_im_inv_opValCauchyTransform_sub_of_centered`.
-/

public section

open scoped CStarAlgebra ComplexOrder Topology
open Filter Metric Set
open PaperLib.ProbabilityTheory

namespace ProbabilityTheory

/-! ### Operator-valued semicircular moments and Cauchy functional equation -/

section SemicircularDef

variable {B : Type*} [Semiring B] [Algebra ℂ B]

/-- Recursive `(n + 1)`-th centered operator-valued semicircular moment functional
`W_η(n; b₀, …, b_{n-1})` determined by covariance `η : B →ₗ[ℂ] B` via noncrossing pair
partitions. -/
def opValSemicircularMoment (η : B →ₗ[ℂ] B) : (n : ℕ) → (Fin n → B) → B
  | 0, _ => 0
  | n + 1, b =>
    ∑ j : Fin (n + 1),
      let inner : B := match j with
        | ⟨0, _⟩ => b 0
        | ⟨r + 1, hj⟩ =>
          b 0 * opValSemicircularMoment η r (fun i : Fin r ↦ b ⟨i.1 + 1, by omega⟩) *
            b ⟨r + 1, hj⟩
      if hjn : j.1 = n then η inner
      else η inner * b ⟨j.1 + 1, by omega⟩ * opValSemicircularMoment η (n - 1 - j.1)
        (fun i : Fin (n - 1 - j.1) ↦ b ⟨j.1 + 2 + i.1, by omega⟩)
termination_by n => n

/-- The zeroth (first-order) centered semicircular moment vanishes. -/
@[simp] theorem opValSemicircularMoment_zero (η : B →ₗ[ℂ] B) (b : Fin 0 → B) :
    opValSemicircularMoment η 0 b = 0 := by simp [opValSemicircularMoment]

/-- The first (second-order) centered semicircular moment evaluates to `η (b 0)`. -/
@[simp] theorem opValSemicircularMoment_one (η : B →ₗ[ℂ] B) (b : Fin 1 → B) :
    opValSemicircularMoment η 1 b = η (b 0) := by
  rw [opValSemicircularMoment, Fin.sum_univ_one]
  simp

/-- Recursive noncrossing pair-partition expansion for `opValSemicircularMoment` at `n + 1`. -/
theorem opValSemicircularMoment_succ (η : B →ₗ[ℂ] B) (n : ℕ) (b : Fin (n + 1) → B) :
    opValSemicircularMoment η (n + 1) b =
      ∑ j : Fin (n + 1),
        let inner : B := match j with
          | ⟨0, _⟩ => b 0
          | ⟨r + 1, hj⟩ =>
            b 0 * opValSemicircularMoment η r (fun i : Fin r ↦ b ⟨i.1 + 1, by omega⟩) *
              b ⟨r + 1, hj⟩
        if hjn : j.1 = n then η inner
        else η inner * b ⟨j.1 + 1, by omega⟩ * opValSemicircularMoment η (n - 1 - j.1)
          (fun i : Fin (n - 1 - j.1) ↦ b ⟨j.1 + 2 + i.1, by omega⟩) := by
  rw [opValSemicircularMoment]; rfl

/-- Every even-indexed (odd-order) centered semicircular moment vanishes. -/
theorem opValSemicircularMoment_of_even (η : B →ₗ[ℂ] B) :
    ∀ (n : ℕ) (b : Fin n → B), Even n → opValSemicircularMoment η n b = 0
  | 0, b, _ => opValSemicircularMoment_zero η b
  | n + 1, b, h => by
    rw [opValSemicircularMoment_succ]
    refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
    have hev : (n + 1) % 2 = 0 := Nat.even_iff.mp h
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hne : j ≠ n := by omega
      have heven : Even (n - 1 - j) := Nat.even_iff.mpr (by omega)
      split_ifs with hjn
      · exact absurd hjn hne
      · simp [opValSemicircularMoment_of_even η (n - 1 - j) _ heven]
    · rcases j with _ | r
      · omega
      · have heven : Even r := Nat.even_iff.mpr (by omega)
        simp [opValSemicircularMoment_of_even η r _ heven]
termination_by n => n

/-- Every `(2 * k)`-indexed (odd-order) centered semicircular moment vanishes. -/
theorem opValSemicircularMoment_two_mul (η : B →ₗ[ℂ] B) (k : ℕ) (b : Fin (2 * k) → B) :
    opValSemicircularMoment η (2 * k) b = 0 :=
  opValSemicircularMoment_of_even η (2 * k) b (even_two_mul k)

/-- Fourth-order (`n = 3`) centered semicircular moment in a noncommutative algebra:
`W_η(3; b₀, b₁, b₂) = η (b 0) * b 1 * η (b 2) + η (b 0 * η (b 1) * b 2)`. -/
theorem opValSemicircularMoment_three (η : B →ₗ[ℂ] B) (b : Fin 3 → B) :
    opValSemicircularMoment η 3 b = η (b 0) * b 1 * η (b 2) + η (b 0 * η (b 1) * b 2) := by
  rw [opValSemicircularMoment_succ, Fin.sum_univ_three]
  simp

end SemicircularDef

section IsOpValSemicircularDef

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]

/-- An element `s : A` is *operator-valued semicircular* over `(ι, E)` with mean `D : B` and
covariance `η : B →ₗ[ℂ] B` if `s` and `D` are self-adjoint and the centered moments of `s - ι D`
satisfy the noncrossing pair-partition recursion `opValSemicircularMoment η`. -/
structure IsOpValSemicircular (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (s : A) (D : B)
    (η : B →ₗ[ℂ] B) : Prop where
  /-- The semicircular element `s` is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint s
  /-- The first moment `D` is self-adjoint. -/
  isSelfAdjoint_mean : IsSelfAdjoint D
  /-- Centered moments match `opValSemicircularMoment η`. -/
  centered_moment (n : ℕ) (b : Fin n → B) :
    opValMoment ι.toAlgHom E (s - ι D) n b = opValSemicircularMoment η n b

/-- Characterization of `ProbabilityTheory.IsOpValSemicircular`. -/
@[simp, grind =] theorem isOpValSemicircular_iff (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (s : A) (D : B)
    (η : B →ₗ[ℂ] B) :
    IsOpValSemicircular ι E s D η ↔
      IsSelfAdjoint s ∧ IsSelfAdjoint D ∧
        ∀ (n : ℕ) (b : Fin n → B),
          opValMoment ι.toAlgHom E (s - ι D) n b = opValSemicircularMoment η n b :=
  ⟨fun h ↦ ⟨h.isSelfAdjoint, h.isSelfAdjoint_mean, h.centered_moment⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsOpValSemicircular

variable {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {s : A} {D : B} {η : B →ₗ[ℂ] B}

/-- The first moment of an operator-valued semicircular element equals `D`. -/
theorem apply_self [IsBimoduleExpectation ι.toAlgHom E] (hs : IsOpValSemicircular ι E s D η) :
    E s = D := by
  have h0 := hs.centered_moment 0 (fun i ↦ i.elim0)
  rw [opValMoment_zero, opValSemicircularMoment_zero, map_sub] at h0
  change E s - E (ι.toAlgHom D) = 0 at h0
  rwa [IsBimoduleExpectation.map_inclusion (ι := ι.toAlgHom) (E := E), sub_eq_zero] at h0

/-- The centered second moment `E (s * ι b * s) - D * b * D` equals `η b`. -/
theorem apply_mul_self [IsBimoduleExpectation ι.toAlgHom E]
    (hs : IsOpValSemicircular ι E s D η) (b : B) :
    E (s * ι b * s) - D * b * D = η b := by
  have h1 := hs.centered_moment 1 (fun _ ↦ b)
  rw [opValMoment_one, opValSemicircularMoment_one] at h1
  have hexp : (s - ι.toAlgHom D) * ι.toAlgHom b * (s - ι.toAlgHom D) =
      s * ι.toAlgHom b * s - s * ι.toAlgHom (b * D) -
        ι.toAlgHom (D * b) * s + ι.toAlgHom (D * b * D) := by simp only [map_mul]; noncomm_ring
  change E ((s - ι.toAlgHom D) * ι.toAlgHom b * (s - ι.toAlgHom D)) = η b at h1
  rw [hexp, map_add, map_sub, map_sub, IsBimoduleExpectation.map_mul_right (ι := ι.toAlgHom),
    IsBimoduleExpectation.map_mul_left (ι := ι.toAlgHom),
    IsBimoduleExpectation.map_inclusion (ι := ι.toAlgHom), hs.apply_self] at h1
  rwa [show E (s * ι.toAlgHom b * s) - D * (b * D) - D * b * D + D * b * D =
      E (s * ι.toAlgHom b * s) - D * b * D by simp only [mul_assoc]; abel] at h1

/-- All odd-order centered moments `opValMoment ι E (s - ι D) (2 * k) (fun _ ↦ 1)` vanish. -/
theorem centered_moment_two_mul (hs : IsOpValSemicircular ι E s D η) (k : ℕ) :
    opValMoment ι.toAlgHom E (s - ι D) (2 * k) (fun _ ↦ 1) = 0 := by
  rw [hs.centered_moment, opValSemicircularMoment_two_mul]

/-- All odd-power expectations `E ((s - ι D) ^ (2 * k + 1))` vanish. -/
theorem centered_pow_two_mul_add_one
    (hs : IsOpValSemicircular ι E s D η) (k : ℕ) :
    E ((s - ι D) ^ (2 * k + 1)) = 0 := by
  have h := hs.centered_moment_two_mul k
  rwa [opValMoment_def, show (s - ι D) *
      (List.ofFn fun _ : Fin (2 * k) ↦ ι.toAlgHom (1 : B) * (s - ι D)).prod =
      (s - ι D) ^ (2 * k + 1) by
    simp only [map_one, one_mul, List.ofFn_const, List.prod_replicate, ← pow_succ']] at h

end IsOpValSemicircular

end IsOpValSemicircularDef

section CauchyHelpers

private lemma ringInverse_eq_of_mul_eq_one_sc {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (h : a * b = 1) : Ring.inverse a = b := by
  rw [← one_mul b, ← Ring.inverse_mul_cancel a ha, mul_assoc, h, mul_one]

private lemma norm_one_le_one_sc (R : Type*) [CStarAlgebra R] : ‖(1 : R)‖ ≤ 1 := by
  by_cases hN : Nontrivial R
  · exact norm_one.le
  · simp [(not_nontrivial_iff_subsingleton.mp hN).elim (1 : R) 0]

private lemma norm_pow_le_sc {R : Type*} [CStarAlgebra R] (x : R) : ∀ m : ℕ, ‖x ^ m‖ ≤ ‖x‖ ^ m
  | 0 => by simpa using norm_one_le_one_sc R
  | m + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le_sc x m) (norm_nonneg x))

private lemma inv_imag_smul_one_eq {R : Type*} [CStarAlgebra R] {r : ℝ} (hr : 0 < r) :
    Ring.inverse ((r : ℂ) • Complex.I • (1 : R)) = (-(r⁻¹ : ℝ) : ℂ) • Complex.I • (1 : R) ∧
      ‖Ring.inverse ((r : ℂ) • Complex.I • (1 : R))‖ ≤ r⁻¹ := by
  have h1 :
      ((r : ℂ) • Complex.I • (1 : R)) * ((-(r⁻¹ : ℝ) : ℂ) • Complex.I • (1 : R)) = 1 := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I, one_mul, neg_one_smul, smul_neg,
      ← neg_smul]; simp [hr.ne']
  have h2 :
      ((-(r⁻¹ : ℝ) : ℂ) • Complex.I • (1 : R)) * ((r : ℂ) • Complex.I • (1 : R)) = 1 := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I, one_mul, neg_one_smul, smul_neg,
      ← neg_smul]; simp [hr.ne']
  have hu : IsUnit ((r : ℂ) • Complex.I • (1 : R)) := ⟨⟨_, _, h1, h2⟩, rfl⟩
  have hinv := ringInverse_eq_of_mul_eq_one_sc hu h1
  refine ⟨hinv, ?_⟩
  rw [hinv, norm_smul, norm_smul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) (norm_one_le_one_sc R)

private lemma differentiableAt_ringInverse_of_isUnit {B : Type*} [CStarAlgebra B] {x : B}
    (hx : IsUnit x) : DifferentiableAt ℂ Ring.inverse x :=
  (DifferentiableOn.inverse differentiableOn_id fun _ h ↦ h).differentiableAt
    (Units.isOpen.mem_nhds hx)

end CauchyHelpers

section SemicircularCauchyEq

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma centered_opValCauchyTransform_eq_of_small {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsOperatorConditionalExpectation ι E] {s₀ : A} {η : B →ₗ[ℂ] B} (hη : Continuous η)
    (hmom : ∀ (n : ℕ) (b : Fin n → B),
      opValMoment ι.toAlgHom E s₀ n b = opValSemicircularMoment η n b)
    {w : B} (hw : IsUnit w) (hsmall : ‖Ring.inverse w‖ * ‖s₀‖ < 1) :
    w * opValCauchyTransform ι E s₀ w =
      1 + η (opValCauchyTransform ι E s₀ w) * opValCauchyTransform ι E s₀ w := by
  set c : B := Ring.inverse w
  set G : B := opValCauchyTransform ι E s₀ w
  let S : ℕ → B := fun m ↦ E ((s₀ * ι c) ^ m)
  have hS_sum : HasSum (fun m : ℕ ↦ c * S m) G := hasSum_opValCauchyTransform s₀ hw hsmall
  have hS0 : S 0 = 1 := by simp [S, IsBimoduleExpectation.map_one (ι := ι.toAlgHom)]
  have hS_succ (m : ℕ) : S (m + 1) = opValSemicircularMoment η m (fun _ ↦ c) * c := by
    have hword : (s₀ * ι c) ^ (m + 1) =
        (s₀ * (List.ofFn fun _ : Fin m ↦ ι c * s₀).prod) * ι c := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', ih, List.ofFn_succ, List.prod_cons]; simp only [mul_assoc]
    dsimp only [S]
    rw [hword]
    change E ((s₀ * (List.ofFn fun _ : Fin m ↦ ι.toAlgHom c * s₀).prod) * ι.toAlgHom c) = _
    rw [IsBimoduleExpectation.map_mul_right (ι := ι.toAlgHom), ← opValMoment_def, hmom]
  have hS_rec (n : ℕ) :
      S (n + 2) = ∑ p ∈ Finset.range (n + 1), η (c * S p) * c * S (n - p) := by
    rw [hS_succ (n + 1), opValSemicircularMoment_succ, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
    dsimp only
    by_cases hpn : p = n
    · subst hpn
      rw [dite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rcases p with _ | r <;> simp [hS0, hS_succ, mul_assoc]
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hpn,
        show n - p = (n - 1 - p) + 1 by omega, hS_succ (n - 1 - p)]
      rcases p with _ | r
      · dsimp only; rw [Nat.sub_zero, hS0]; noncomm_ring
      · dsimp only; rw [hS_succ r]; noncomm_ring
  have h_norm_summable : Summable (fun m : ℕ ↦ ‖c * S m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hsmall).mul_left ‖c‖)
    calc ‖c * S m‖ ≤ ‖c‖ * ‖S m‖ := norm_mul_le _ _
      _ ≤ ‖c‖ * ‖(s₀ * ι c) ^ m‖ := mul_le_mul_of_nonneg_left
          (IsOperatorConditionalExpectation.norm_map_le ι E _) (norm_nonneg c)
      _ ≤ ‖c‖ * (‖Ring.inverse w‖ * ‖s₀‖) ^ m := by
          refine mul_le_mul_of_nonneg_left ((norm_pow_le_sc _ _).trans ?_) (norm_nonneg c)
          gcongr
          calc ‖s₀ * ι c‖ ≤ ‖s₀‖ * ‖ι c‖ := norm_mul_le _ _
            _ ≤ ‖s₀‖ * ‖c‖ := mul_le_mul_of_nonneg_left
                (NonUnitalStarAlgHom.norm_apply_le ι.toNonUnitalStarAlgHom c) (norm_nonneg s₀)
            _ = ‖Ring.inverse w‖ * ‖s₀‖ := mul_comm _ _
  let ηCLM : B →L[ℂ] B := { η with cont := hη }
  have hη_norm_summable : Summable (fun p : ℕ ↦ ‖c * η (c * S p)‖) :=
    ((h_norm_summable.mul_left ‖ηCLM‖).mul_left ‖c‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦
        (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_left (ηCLM.le_opNorm _) (norm_nonneg c)
  have hcauchy : HasSum
      (fun n : ℕ ↦ ∑ p ∈ Finset.range (n + 1), c * η (c * S p) * (c * S (n - p)))
      ((c * η G) * G) := by
    have h := hasSum_sum_range_mul_of_summable_norm hη_norm_summable h_norm_summable
    have h1 : (∑' p : ℕ, c * η (c * S p)) = c * η G :=
      ((hS_sum.map ηCLM ηCLM.continuous).mul_left c).tsum_eq
    rwa [h1, hS_sum.tsum_eq] at h
  have hshift := (hasSum_nat_add_iff' 2).mpr hS_sum
  rw [Finset.sum_range_succ, Finset.sum_range_one, hS0, show S 1 = 0 by simp [hS_succ 0],
    mul_one, mul_zero, add_zero] at hshift
  have hterm_eq : (fun n : ℕ ↦ c * S (n + 2)) =
      fun n : ℕ ↦ ∑ p ∈ Finset.range (n + 1), c * η (c * S p) * (c * S (n - p)) := by
    funext n; rw [hS_rec n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by noncomm_ring
  rw [hterm_eq] at hshift
  have hG_eq : G - c = (c * η G) * G := hshift.unique hcauchy
  calc w * G = w * (c + (G - c)) := by rw [add_sub_cancel]
    _ = (w * c) + ((w * c) * η G) * G := by rw [mul_add, hG_eq]; simp only [mul_assoc]
    _ = 1 + η G * G := by rw [Ring.mul_inverse_cancel w hw, one_mul]

/-- **Functional equation for operator-valued semicircular Cauchy transforms**: if `s` is
operator-valued semicircular over `(ι, E)` with mean `D` and continuous covariance `η`, then
`G = opValCauchyTransform ι E s` satisfies `b * G b = 1 + (D + η (G b)) * G b` for all
`b ∈ upperHalfSpace B`. -/
theorem IsOpValSemicircular.mul_opValCauchyTransform_eq {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsOperatorConditionalExpectation ι E] {s : A} {D : B} {η : B →ₗ[ℂ] B}
    (hs : IsOpValSemicircular ι E s D η) (hη : Continuous η)
    {b : B} (hb : b ∈ upperHalfSpace B) :
    b * opValCauchyTransform ι E s b = 1 + (D + η (opValCauchyTransform ι E s b)) *
      opValCauchyTransform ι E s b := by
  set s₀ : A := s - ι D
  have hG_shift (x : B) :
      opValCauchyTransform ι E s x = opValCauchyTransform ι E s₀ (x - D) := by
    dsimp only [s₀]; rw [opValCauchyTransform_def, opValCauchyTransform_def, map_sub]
    congr 2; abel
  let ηCLM : B →L[ℂ] B := { η with cont := hη }
  let lhs : B → B := fun x ↦ x * opValCauchyTransform ι E s x
  let rhs : B → B := fun x ↦ 1 + (D + ηCLM (opValCauchyTransform ι E s x)) *
    opValCauchyTransform ι E s x
  have hG_diff := differentiableOn_opValCauchyTransform ι E hs.isSelfAdjoint
  have hlhs_diff : DifferentiableOn ℂ lhs (upperHalfSpace B) := differentiableOn_id.mul hG_diff
  have hrhs_diff : DifferentiableOn ℂ rhs (upperHalfSpace B) := (differentiableOn_const 1).add
    (((differentiableOn_const D).add (ηCLM.differentiable.comp_differentiableOn hG_diff)).mul
      hG_diff)
  set R : ℝ := max 1 (‖s₀‖ + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set b₀ : B := D + (R : ℂ) • Complex.I • (1 : B)
  have hb₀_sub : b₀ - D = (R : ℂ) • Complex.I • (1 : B) := add_sub_cancel_left D _
  have hb₀_mem : b₀ ∈ upperHalfSpace B := by
    rw [show b₀ = (R : ℂ) • Complex.I • (1 : B) + D by rw [add_comm]]
    have hRI : (R : ℂ) • Complex.I • (1 : B) ∈ upperHalfSpace B := by
      rw [← mul_smul]; exact complex_smul_one_mem_upperHalfSpace (by simpa using hR)
    simpa [sub_eq_add_neg] using sub_selfAdjoint_mem_upperHalfSpace hRI hs.isSelfAdjoint_mean.neg
  have h_eq_near : ∀ᶠ x in 𝓝 b₀, lhs x = rhs x := by
    have hcont_sub : Continuous (fun x : B ↦ x - D) := continuous_id.sub continuous_const
    have h_inv_cont : ContinuousAt (fun x : B ↦ Ring.inverse (x - D)) b₀ :=
      ContinuousAt.comp (g := Ring.inverse) (f := fun x : B ↦ x - D)
        (differentiableAt_ringInverse_of_isUnit (mem_upperHalfSpace_isUnit
          (sub_selfAdjoint_mem_upperHalfSpace hb₀_mem hs.isSelfAdjoint_mean))).continuousAt
        hcont_sub.continuousAt
    have h_norm_lt : ‖Ring.inverse (b₀ - D)‖ * ‖s₀‖ < 1 := by
      have hle := (inv_imag_smul_one_eq (R := B) hR).2; rw [← hb₀_sub] at hle
      calc ‖Ring.inverse (b₀ - D)‖ * ‖s₀‖ ≤ R⁻¹ * ‖s₀‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < 1 := by rw [inv_mul_lt_iff₀ hR]; linarith [le_max_right (1 : ℝ) (‖s₀‖ + 1)]
    filter_upwards [(h_inv_cont.norm.mul continuousAt_const).eventually (gt_mem_nhds h_norm_lt),
      (isOpen_upperHalfSpace.preimage hcont_sub).mem_nhds
        (sub_selfAdjoint_mem_upperHalfSpace hb₀_mem hs.isSelfAdjoint_mean)] with x hx_small hx_uhp
    have hce := centered_opValCauchyTransform_eq_of_small hη hs.centered_moment
      (mem_upperHalfSpace_isUnit hx_uhp) hx_small
    have hsub_mul (y : B) : x * y = (x - D) * y + D * y := by noncomm_ring
    dsimp only [lhs, rhs, ηCLM, ContinuousLinearMap.coe_mk']
    dsimp only [s₀] at hG_shift ⊢; dsimp only at hce
    rw [hG_shift x, hsub_mul, hce]; noncomm_ring
  let γ : ℂ → B := fun z ↦ ((1 - z) : ℂ) • b₀ + z • b
  have hγ_diff : Differentiable ℂ γ :=
    ((differentiable_const 1).sub differentiable_id |>.smul_const b₀).add
      (differentiable_id.smul_const b)
  let U : Set ℂ := {z : ℂ | γ z ∈ upperHalfSpace B}
  have hU_open : IsOpen U := isOpen_upperHalfSpace.preimage hγ_diff.continuous
  have h0U : (0 : ℂ) ∈ U := by simpa [U, γ] using hb₀_mem
  have hseg : Icc (0 : ℝ) 1 ⊆ (fun t : ℝ ↦ (t : ℂ)) ⁻¹' U := by
    rintro t ⟨ht0, ht1⟩
    change ((1 - (t : ℂ)) : ℂ) • b₀ + (t : ℂ) • b ∈ upperHalfSpace B
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      Complex.coe_smul, Complex.coe_smul]
    exact convex_upperHalfSpace hb₀_mem hb (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  let V : Set ℂ := connectedComponentIn U 0
  have h1V : (1 : ℂ) ∈ V := by
    have hpre : IsPreconnected ((fun t : ℝ ↦ (t : ℂ)) '' Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one |>.image _
        Complex.continuous_ofReal.continuousOn).isPreconnected
    exact (hpre.subset_connectedComponentIn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one, by simp⟩
      (Set.image_subset_iff.mpr hseg)) ⟨(1 : ℝ), right_mem_Icc.mpr zero_le_one, by simp⟩
  have hlhs_an : AnalyticOnNhd ℂ (lhs ∘ γ) V :=
    ((hlhs_diff.comp hγ_diff.differentiableOn (fun _ hz ↦ hz)).analyticOnNhd hU_open).mono
      (connectedComponentIn_subset (F := U) (x := (0 : ℂ)))
  have hrhs_an : AnalyticOnNhd ℂ (rhs ∘ γ) V :=
    ((hrhs_diff.comp hγ_diff.differentiableOn (fun _ hz ↦ hz)).analyticOnNhd hU_open).mono
      (connectedComponentIn_subset (F := U) (x := (0 : ℂ)))
  have hcont0 : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 b₀) :=
    (show γ 0 = b₀ by simp [γ]) ▸ hγ_diff.continuous.continuousAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (lhs ∘ γ) z = (rhs ∘ γ) z :=
    ((hcont0.eventually h_eq_near).filter_mono nhdsWithin_le_nhds).frequently
  simpa [γ, lhs, rhs, ηCLM] using
    hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
      isPreconnected_connectedComponentIn (mem_connectedComponentIn h0U) hfreq h1V

end SemicircularCauchyEq

/-! ### Scalar distribution and centered imaginary-axis positivity -/

section ScalarDistAndPositivity

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private noncomputable def stateToCLM (φ : B →ₗ[ℂ] ℂ) (hφ1 : φ 1 = 1)
    (hφ_pos : ∀ b : B, 0 ≤ b → 0 ≤ φ b) : B →L[ℂ] ℂ :=
  φ.mkContinuous 2 fun b ↦ by
    have hsa_bound : ∀ h : B, IsSelfAdjoint h → ‖φ h‖ ≤ ‖h‖ := fun h hh ↦ by
      have h1 := hφ_pos _ (sub_nonneg.mpr (by
        simpa [Algebra.algebraMap_eq_smul_one] using hh.le_algebraMap_norm_self))
      have h2 := hφ_pos _ (sub_nonneg.mpr (by
        simpa [Algebra.algebraMap_eq_smul_one] using hh.neg_algebraMap_norm_le_self))
      rw [sub_neg_eq_add] at h2
      have hsmul : φ (‖h‖ • (1 : B)) = (‖h‖ : ℂ) := by
        rw [← Complex.coe_smul ‖h‖ (1 : B), map_smul, hφ1, smul_eq_mul, mul_one]
      rw [map_sub, hsmul, Complex.nonneg_iff] at h1
      rw [map_add, hsmul, Complex.nonneg_iff] at h2
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re] at h1 h2
      have him : (φ h).im = 0 := by linarith [h1.2, h2.2]
      have hre : φ h = ((φ h).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h2.1], by linarith [h1.1]⟩
    have hsplit : b = (realPart b : B) + Complex.I • (imaginaryPart b : B) :=
      (realPart_add_I_smul_imaginaryPart b).symm
    have hre_norm : ‖(realPart b : B)‖ ≤ ‖b‖ := by
      rw [realPart_apply_coe, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (2 : ℝ)⁻¹ * ‖b + star b‖
          ≤ (2 : ℝ)⁻¹ * (‖b‖ + ‖star b‖) := by gcongr; exact norm_add_le _ _
        _ = ‖b‖ := by rw [norm_star]; ring
    have him_norm : ‖(imaginaryPart b : B)‖ ≤ ‖b‖ := by
      rw [imaginaryPart_apply_coe, norm_smul, norm_neg, Complex.norm_I, one_mul,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (2 : ℝ)⁻¹ * ‖b - star b‖
          ≤ (2 : ℝ)⁻¹ * (‖b‖ + ‖star b‖) := by gcongr; exact norm_sub_le _ _
        _ = ‖b‖ := by rw [norm_star]; ring
    calc ‖φ b‖ = ‖φ (realPart b : B) + Complex.I * φ (imaginaryPart b : B)‖ := by
          conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
      _ ≤ ‖φ (realPart b : B)‖ + ‖Complex.I * φ (imaginaryPart b : B)‖ := norm_add_le _ _
      _ ≤ ‖(realPart b : B)‖ + ‖(imaginaryPart b : B)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (hsa_bound _ (realPart b).2) (hsa_bound _ (imaginaryPart b).2)
      _ ≤ 2 * ‖b‖ := by linarith

/-- Existence and uniqueness of the scalar pushforward probability measure `μ_{φ, a}` on `ℝ`
whose Cauchy transform on `ℂ⁺` matches `ξ ↦ φ (opValCauchyTransform ι E a (ξ • 1))`. -/
theorem existsUnique_scalarDistribution (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] (φ : B →ₗ[ℂ] ℂ) (hφ1 : φ 1 = 1)
    (hφ_pos : ∀ b : B, 0 ≤ b → 0 ≤ φ b) {a : A} (ha : IsSelfAdjoint a) :
    ∃! μ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ ξ : ℂ, 0 < ξ.im → cauchyTransform μ ξ = φ (opValCauchyTransform ι E a (ξ • 1)) := by
  let φCLM : B →L[ℂ] ℂ := stateToCLM φ hφ1 hφ_pos
  let g : ℂ → ℂ := fun ξ ↦ φCLM (opValCauchyTransform ι E a (ξ • (1 : B)))
  refine existsUnique_isProbabilityMeasure_cauchyTransform_eq ?_ ?_ ?_
  · refine φCLM.differentiable.comp_differentiableOn
      ((differentiableOn_opValCauchyTransform ι E ha).comp
        (differentiable_id.smul_const (1 : B)).differentiableOn
        fun _ hξ ↦ complex_smul_one_mem_upperHalfSpace hξ)
  · intro ξ hξ
    have hlow := opValCauchyTransform_mem_lowerHalfSpace (ι := ι) (E := E) ha
      (complex_smul_one_mem_upperHalfSpace hξ)
    have hneg_im : 0 ≤ (imaginaryPart (-opValCauchyTransform ι E a (ξ • (1 : B))) : B) := by
      obtain ⟨δ, hδ, hle⟩ := mem_upperHalfSpace_iff.mp (neg_mem_upperHalfSpace_iff.mpr hlow)
      exact (smul_nonneg hδ.le zero_le_one).trans hle
    have hnonneg := hφ_pos _ hneg_im
    simp only [map_neg, AddSubgroup.coe_neg, neg_nonneg, Complex.nonpos_iff] at hnonneg
    have hre_real : (φ (realPart (opValCauchyTransform ι E a (ξ • (1 : B))) : B)).im = 0 := by
      have h1 := hφ_pos _ (sub_nonneg.mpr (by
        simpa [Algebra.algebraMap_eq_smul_one] using
          (realPart (opValCauchyTransform ι E a (ξ • (1 : B)))).2.le_algebraMap_norm_self))
      rw [map_sub, ← Complex.coe_smul _ (1 : B), map_smul, hφ1, smul_eq_mul, mul_one,
        Complex.nonneg_iff] at h1
      simp only [Complex.sub_im, Complex.ofReal_im] at h1; linarith [h1.2]
    have hsplit : opValCauchyTransform ι E a (ξ • (1 : B)) =
        (realPart (opValCauchyTransform ι E a (ξ • (1 : B))) : B) +
          Complex.I • (imaginaryPart (opValCauchyTransform ι E a (ξ • (1 : B))) : B) :=
      (realPart_add_I_smul_imaginaryPart _).symm
    have hg_im : (φ (opValCauchyTransform ι E a (ξ • (1 : B)))).im =
        (φ (imaginaryPart (opValCauchyTransform ι E a (ξ • (1 : B))) : B)).re := by
      conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
      simp [hre_real, hnonneg.2]
    linarith [hnonneg.1]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ y : ℝ in atTop,
        ‖((y : ℂ) * Complex.I) * g ((y : ℂ) * Complex.I) - 1‖ ≤ 2 * (‖a‖ * y⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      set z : ℂ := (y : ℂ) * Complex.I
      have hz1_mem : z • (1 : B) ∈ upperHalfSpace B :=
        complex_smul_one_mem_upperHalfSpace (by simpa [z] using hy)
      have hsub_mem : ι (z • (1 : B)) - a ∈ upperHalfSpace A :=
        sub_selfAdjoint_mem_upperHalfSpace (starAlgHom_map_mem_upperHalfSpace ι hz1_mem) ha
      have hsub_im : y • (1 : A) ≤ (imaginaryPart (ι (z • (1 : B)) - a) : A) := by
        rw [map_sub, AddSubgroup.coe_sub, ha.imaginaryPart, ZeroMemClass.coe_zero, sub_zero,
          ← _root_.map_imaginaryPart ι (z • (1 : B)),
          show (imaginaryPart (z • (1 : B)) : B) = y • (1 : B) by
            simp [z, imaginaryPart_smul, (IsSelfAdjoint.one B).imaginaryPart],
          ← Complex.coe_smul y (1 : B), map_smul, map_one, Complex.coe_smul]
      have hres_norm := (mem_upperHalfSpace_isUnit_and_norm_inv_le hy hsub_im).2.1
      have hres_id : ι (z • (1 : B)) * Ring.inverse (ι (z • (1 : B)) - a) =
          1 + a * Ring.inverse (ι (z • (1 : B)) - a) := by
        have h1 := Ring.mul_inverse_cancel _ (mem_upperHalfSpace_isUnit hsub_mem)
        calc ι (z • (1 : B)) * Ring.inverse (ι (z • (1 : B)) - a)
            = (ι (z • (1 : B)) - a) * Ring.inverse (ι (z • (1 : B)) - a) +
                a * Ring.inverse (ι (z • (1 : B)) - a) := by noncomm_ring
          _ = 1 + a * Ring.inverse (ι (z • (1 : B)) - a) := by rw [h1]
      have hE_id : z • opValCauchyTransform ι E a (z • (1 : B)) =
          1 + E (a * Ring.inverse (ι (z • (1 : B)) - a)) := by
        have h2 := congrArg E hres_id
        change E (ι.toAlgHom (z • (1 : B)) * Ring.inverse (ι (z • (1 : B)) - a)) = _ at h2
        rwa [IsBimoduleExpectation.map_mul_left (ι := ι.toAlgHom), smul_mul_assoc, one_mul,
          map_add, IsBimoduleExpectation.map_one (ι := ι.toAlgHom),
          ← opValCauchyTransform_def] at h2
      have hg_diff_eq : z * g z - 1 = φCLM (E (a * Ring.inverse (ι (z • (1 : B)) - a))) := by
        have h3 := congrArg φCLM hE_id
        dsimp only [g, z] at h3 ⊢; rw [map_smul, smul_eq_mul, map_add] at h3
        have hφ1' : φCLM 1 = 1 := hφ1; rw [hφ1'] at h3; linear_combination h3
      rw [hg_diff_eq]
      calc ‖φCLM (E (a * Ring.inverse (ι (z • (1 : B)) - a)))‖
          ≤ ‖φCLM‖ * ‖E (a * Ring.inverse (ι (z • (1 : B)) - a))‖ := φCLM.le_opNorm _
        _ ≤ 2 * ‖a * Ring.inverse (ι (z • (1 : B)) - a)‖ := mul_le_mul
            (LinearMap.mkContinuous_norm_le φ (by positivity) _)
            (IsOperatorConditionalExpectation.norm_map_le ι E _) (norm_nonneg _) (by positivity)
        _ ≤ 2 * (‖a‖ * y⁻¹) := mul_le_mul_of_nonneg_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hres_norm (norm_nonneg a)))
            (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_inv_atTop_zero.const_mul ‖a‖).const_mul 2

/-- The scalar pushforward probability distribution `μ_{φ, a}` on `ℝ` of a self-adjoint element
`a : A` under `(ι, E)` and a state `φ : B →ₗ[ℂ] ℂ`, uniquely characterized by
`cauchyTransform μ ξ = φ (opValCauchyTransform ι E a (ξ • 1))` on `ℂ⁺`. -/
noncomputable def scalarDistribution (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] (φ : B →ₗ[ℂ] ℂ) (a : A) :
    MeasureTheory.Measure ℝ :=
  @dite _ (φ 1 = 1 ∧ (∀ b : B, 0 ≤ b → 0 ≤ φ b) ∧ IsSelfAdjoint a) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_scalarDistribution ι E φ h.1 h.2.1 h.2.2).exists)
    (fun _ ↦ MeasureTheory.Measure.dirac 0)

/-- Definitional unfolding of `ProbabilityTheory.scalarDistribution`. -/
theorem scalarDistribution_def (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] (φ : B →ₗ[ℂ] ℂ) (a : A) :
    scalarDistribution ι E φ a =
      @dite _ (φ 1 = 1 ∧ (∀ b : B, 0 ≤ b → 0 ≤ φ b) ∧ IsSelfAdjoint a)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_scalarDistribution ι E φ h.1 h.2.1 h.2.2).exists)
        (fun _ ↦ MeasureTheory.Measure.dirac 0) := by rfl

/-- `scalarDistribution ι E φ a` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_scalarDistribution (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] {φ : B →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1)
    (hφ_pos : ∀ b : B, 0 ≤ b → 0 ≤ φ b) {a : A} (ha : IsSelfAdjoint a) :
    MeasureTheory.IsProbabilityMeasure (scalarDistribution ι E φ a) := by
  rw [scalarDistribution_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_scalarDistribution ι E φ h.1 h.2.1 h.2.2).exists).1
  · exact absurd ⟨hφ1, hφ_pos, ha⟩ h

/-- Cauchy transform identity for `scalarDistribution`:
`cauchyTransform (scalarDistribution ι E φ a) ξ = φ (opValCauchyTransform ι E a (ξ • 1))`
for all `ξ : ℂ` with `0 < ξ.im`. -/
theorem cauchyTransform_scalarDistribution (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] {φ : B →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1)
    (hφ_pos : ∀ b : B, 0 ≤ b → 0 ≤ φ b) {a : A} (ha : IsSelfAdjoint a)
    {ξ : ℂ} (hξ : 0 < ξ.im) :
    cauchyTransform (scalarDistribution ι E φ a) ξ = φ (opValCauchyTransform ι E a (ξ • 1)) := by
  rw [scalarDistribution_def]
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_scalarDistribution ι E φ h.1 h.2.1 h.2.2).exists).2 ξ hξ
  · exact absurd ⟨hφ1, hφ_pos, ha⟩ h

/-- Uniqueness of `scalarDistribution`: any Borel probability measure on `ℝ` whose Cauchy
transform on `ℂ⁺` matches `ξ ↦ φ (opValCauchyTransform ι E a (ξ • 1))` equals
`scalarDistribution ι E φ a`. -/
theorem eq_scalarDistribution_of_cauchyTransform (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] {φ : B →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1)
    (hφ_pos : ∀ b : B, 0 ≤ b → 0 ≤ φ b) {a : A} (ha : IsSelfAdjoint a)
    {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ∀ ξ : ℂ, 0 < ξ.im →
      cauchyTransform μ ξ = φ (opValCauchyTransform ι E a (ξ • 1))) :
    μ = scalarDistribution ι E φ a := by
  have : MeasureTheory.IsProbabilityMeasure (scalarDistribution ι E φ a) :=
    isProbabilityMeasure_scalarDistribution ι E hφ1 hφ_pos ha
  exact Measure.ext_of_cauchyTransform fun ξ hξ ↦ by
    rw [hμ ξ hξ, cauchyTransform_scalarDistribution ι E hφ1 hφ_pos ha hξ]

/-- **Centered imaginary-axis positivity**: if `s` is self-adjoint with vanishing odd moments
`∀ m, E (s ^ (2 * m + 1)) = 0`, `η : B →ₗ[ℂ] B` preserves nonnegativity, and
`G = opValCauchyTransform ι E s` solves `b * G b = 1 + η (G b) * G b` on `upperHalfSpace B`,
then for every `y : ℝ` with `‖s‖ < y`,
`0 ≤ (-Complex.I) • (Ring.inverse (G ((y : ℂ) • Complex.I • 1)) - (y : ℂ) • Complex.I • 1)`. -/
theorem nonneg_im_inv_opValCauchyTransform_sub_of_centered
    {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsOperatorConditionalExpectation ι E]
    {s : A} (hs : IsSelfAdjoint s) (hodd : ∀ m : ℕ, E (s ^ (2 * m + 1)) = 0)
    {η : B →ₗ[ℂ] B} (hη_pos : ∀ x : B, 0 ≤ x → 0 ≤ η x)
    (hG_eq : ∀ b ∈ upperHalfSpace B,
      b * opValCauchyTransform ι E s b =
        1 + η (opValCauchyTransform ι E s b) * opValCauchyTransform ι E s b)
    {y : ℝ} (hy : ‖s‖ < y) :
    0 ≤ (-Complex.I) •
      (Ring.inverse (opValCauchyTransform ι E s ((y : ℂ) • Complex.I • (1 : B))) -
        (y : ℂ) • Complex.I • (1 : B)) := by
  have hy_pos : 0 < y := lt_of_le_of_lt (norm_nonneg s) hy
  set by_el : B := (y : ℂ) • Complex.I • (1 : B)
  have hby_uhp : by_el ∈ upperHalfSpace B := by
    dsimp only [by_el]; rw [← mul_smul]
    exact complex_smul_one_mem_upperHalfSpace (by simpa using hy_pos)
  set G : B := opValCauchyTransform ι E s by_el
  have hG_low : G ∈ lowerHalfSpace B := opValCauchyTransform_mem_lowerHalfSpace hs hby_uhp
  have hG_unit : IsUnit G := mem_lowerHalfSpace_isUnit hG_low
  obtain ⟨hby_inv, hby_inv_norm⟩ := inv_imag_smul_one_eq (R := B) hy_pos
  have hsmall : ‖Ring.inverse by_el‖ * ‖s‖ < 1 :=
    (mul_le_mul_of_nonneg_right hby_inv_norm (norm_nonneg _)).trans_lt
      (by rw [inv_mul_lt_iff₀ hy_pos]; linarith)
  have hsum :=
    hasSum_opValCauchyTransform (ι := ι) (E := E) s (mem_upperHalfSpace_isUnit hby_uhp) hsmall
  have hstar_G : star G = -G := by
    have hterm_skew : ∀ n : ℕ,
        star (Ring.inverse by_el * E ((s * ι (Ring.inverse by_el)) ^ n)) =
          -(Ring.inverse by_el * E ((s * ι (Ring.inverse by_el)) ^ n)) := fun n ↦ by
      have hι_inv : ι (Ring.inverse by_el) = (-(y⁻¹ : ℝ) : ℂ) • Complex.I • (1 : A) := by
        rw [hby_inv, map_smul, map_smul, map_one]
      have hterm_eq : Ring.inverse by_el * E ((s * ι (Ring.inverse by_el)) ^ n) =
          (((-(y⁻¹ : ℝ) : ℂ) * Complex.I) ^ (n + 1)) • E (s ^ n) := by
        rw [hι_inv, mul_smul_comm, mul_smul_comm, mul_one, smul_pow, smul_pow, map_smul, map_smul,
          hby_inv, ← mul_smul, smul_mul_assoc, one_mul, smul_smul, smul_smul]
        congr 1; rw [mul_pow, pow_succ']; ring
      rw [hterm_eq]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hsa_sn : IsSelfAdjoint (E (s ^ (2 * m))) := by
          rw [IsSelfAdjoint, ← IsOperatorConditionalExpectation.map_star ι E,
            (hs.pow (2 * m)).star_eq]
        have hsc_skew : star (((-(y⁻¹ : ℝ) : ℂ) * Complex.I) ^ (2 * m + 1)) =
            -(((-(y⁻¹ : ℝ) : ℂ) * Complex.I) ^ (2 * m + 1)) := by
          rw [star_pow, star_mul, Complex.star_def, Complex.conj_I, map_neg, Complex.conj_ofReal,
            show (-Complex.I) * (-(y⁻¹ : ℝ) : ℂ) = -((-(y⁻¹ : ℝ) : ℂ) * Complex.I) by ring,
            Odd.neg_pow ⟨m, rfl⟩]
        rw [star_smul, hsc_skew, hsa_sn.star_eq, neg_smul]
      · simp [hodd m]
    have hsum_star := hsum.map (starAddEquiv : B ≃+ B) continuous_star
    rw [show (starAddEquiv : B ≃+ B) ∘
        (fun n : ℕ ↦ Ring.inverse by_el * E ((s * ι (Ring.inverse by_el)) ^ n)) =
        fun n : ℕ ↦ -(Ring.inverse by_el * E ((s * ι (Ring.inverse by_el)) ^ n)) from
      funext hterm_skew] at hsum_star
    exact hsum_star.unique hsum.neg
  have hIm_neg_G : (imaginaryPart (-G) : B) = Complex.I • G := by
    rw [map_neg, AddSubgroup.coe_neg, imaginaryPart_apply_coe, hstar_G, sub_neg_eq_add,
      ← two_smul ℂ G, ← Complex.coe_smul (2 : ℝ)⁻¹]; simp only [smul_smul]; norm_num
  have hIG_nonneg : 0 ≤ Complex.I • G := by
    rw [← hIm_neg_G]
    obtain ⟨δ, hδ, hle⟩ := mem_upperHalfSpace_iff.mp (neg_mem_upperHalfSpace_iff.mpr hG_low)
    exact (smul_nonneg hδ.le zero_le_one).trans hle
  have hinv_sub : (-Complex.I) • (Ring.inverse G - by_el) = η (Complex.I • G) := by
    have hleft : (by_el - η G) * G = 1 := by rw [sub_mul, hG_eq by_el hby_uhp]; abel
    obtain ⟨u, hu⟩ := hG_unit; rw [← hu] at hleft ⊢
    have hright : (u : B) * (by_el - η (u : B)) = 1 := by
      rw [show by_el - η (u : B) = (↑u⁻¹ : B) by
        calc by_el - η (u : B) = ((by_el - η (u : B)) * (u : B)) * (↑u⁻¹ : B) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
          _ = (↑u⁻¹ : B) := by rw [hleft, one_mul], Units.mul_inv]
    rw [ringInverse_eq_of_mul_eq_one_sc ⟨u, rfl⟩ hright, sub_sub_cancel_left, smul_neg, neg_smul,
      neg_neg, ← map_smul]
  exact hinv_sub ▸ hη_pos _ hIG_nonneg

end ScalarDistAndPositivity

end ProbabilityTheory

end
