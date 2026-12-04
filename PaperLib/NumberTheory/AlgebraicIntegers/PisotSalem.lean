module

public import TauCeti.NumberTheory.Height.House
public import TauCeti.NumberTheory.Pisot.Basic

/-!
# Perron, Pisot, and Salem Numbers and Kronecker's Root-of-Unity Theorem

This module develops the Galois-conjugate hierarchy of Perron, Pisot, and Salem numbers via the
complex root set `(minpoly ℚ β).rootSet ℂ` on top of `TauCeti.IsPisot` and `TauCeti.house`, builds
explicit quadratic Pisot/Perron and quartic Salem algebraic integer witnesses, proves reciprocal
divisibility and the sharp degree lower bound `4 ≤ natDegree` for Salem numbers, and establishes
Kronecker's root-of-unity theorem together with its `TauCeti.house` and bounded-power-orbit
characterizations.

## Main declarations

* `Real.HasConjugatesLtSelf`, `Real.HasConjugatesLtOne`, `Real.HasConjugatesLeOne`: Galois-conjugate
  modulus bounds `< β`, `< 1`, and `≤ 1` on `(minpoly ℚ β).rootSet ℂ` for algebraic integers
  `β : ℝ`.
* `Real.IsPerron`: Perron numbers `β > 1` strictly dominating all other complex Galois conjugates.
* `Real.IsSalem`: Salem numbers `β > 1` with all other complex Galois conjugates in the closed unit
  disk and at least one conjugate on the unit circle.
* `TauCeti.isPisot_iff_hasConjugatesLtOne`, `TauCeti.isPisot_iff_rootSet_minpoly_rat`,
  `TauCeti.IsPisot.isPerron`, `TauCeti.IsPisot.not_isSalem`: bridges between `TauCeti.IsPisot`,
  `Real.HasConjugatesLtOne`, `Real.IsPerron`, and `Real.IsSalem`.
* `salemQuarticPoly`, `salemBeta1`, `Real.isSalem_salemBeta1`: explicit degree-`4` Salem number
  arising as the dominant real root of `X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1`.
* `Real.IsSalem.minpoly_rat_dvd_reverse`, `Real.IsSalem.inv_mem_rootSet_minpoly`,
  `Real.IsSalem.four_le_natDegree_minpoly`, `Real.IsSalem.four_le_natDegree_minpoly_int`:
  reciprocal symmetry and degree lower bound `≥ 4` for Salem numbers.
* `IsIntegral.forall_mem_rootSet_minpoly_norm_le_one_iff`,
  `IsIntegral.forall_mem_rootSet_minpoly_norm_eq_one_iff`, `IsIntegral.house_le_one_iff`,
  `IsIntegral.tfae_forall_mem_rootSet_minpoly_norm_le_one`: Kronecker's root-of-unity theorem, its
  `TauCeti.house ≤ 1` formulation, and its 4-way equivalence with bounded conjugate power orbits.
-/

@[expose] public section

open Polynomial

section GaloisConjugates

/-- The rational minimal polynomial of `β : ℝ` coincides with that of `(β : ℂ)`. -/
@[simp, grind =] theorem minpoly_rat_ofReal (β : ℝ) : minpoly ℚ (β : ℂ) = minpoly ℚ β :=
  minpoly.algHom_eq ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) Complex.ofReal_injective β

/-- For an algebraic integer `α` in a characteristic-zero field `K`, the complex root sets of
`minpoly ℚ α` and `minpoly ℤ α` coincide. -/
theorem IsIntegral.rootSet_minpoly_rat_eq {K : Type*} [Field K] [CharZero K] {α : K}
    (hα : IsIntegral ℤ α) : (minpoly ℚ α).rootSet ℂ = (minpoly ℤ α).rootSet ℂ := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, rootSet_map]

/-- For an algebraic integer `α` in a characteristic-zero field `K`, `minpoly ℚ α` and `minpoly ℤ α`
have equal degree. -/
theorem IsIntegral.natDegree_minpoly_rat_eq {K : Type*} [Field K] [CharZero K] {α : K}
    (hα : IsIntegral ℤ α) : (minpoly ℚ α).natDegree = (minpoly ℤ α).natDegree := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, (minpoly.monic hα).natDegree_map]

/-- For any `α` in a characteristic-zero field `K`, `(minpoly ℚ α).rootSet ℂ` is closed under
complex conjugation `starRingEnd ℂ`. -/
theorem starRingEnd_mem_rootSet_minpoly {K : Type*} [Field K] [CharZero K] {α : K} {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ α).rootSet ℂ) : starRingEnd ℂ γ ∈ (minpoly ℚ α).rootSet ℂ :=
  rootSet_mapsTo (Complex.conjAe.restrictScalars ℚ).toAlgHom hγ

/-- Every `α : ℂ` algebraic over `ℚ` belongs to `(minpoly ℚ α).rootSet ℂ`. -/
theorem self_mem_rootSet_minpoly {α : ℂ} (hα : IsAlgebraic ℚ α) : α ∈ (minpoly ℚ α).rootSet ℂ :=
  (mem_rootSet_of_ne (minpoly.ne_zero hα.isIntegral)).mpr (minpoly.aeval ℚ α)

/-- For `β : ℝ` algebraic over `ℚ`, `(β : ℂ)` belongs to `(minpoly ℚ β).rootSet ℂ`. -/
theorem ofReal_mem_rootSet_minpoly {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    (β : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := by
  rw [← minpoly_rat_ofReal]
  exact self_mem_rootSet_minpoly (hβ.algHom ((Algebra.ofId ℝ ℂ).restrictScalars ℚ))

end GaloisConjugates

namespace Real

/-- A real number `β` has *conjugates strictly smaller than itself* if `IsIntegral ℤ β` and every
`γ ∈ (minpoly ℚ β).rootSet ℂ` with `γ ≠ (β : ℂ)` satisfies `‖γ‖ < β`. -/
def HasConjugatesLtSelf (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ < β

/-- Unfolding characterization of `Real.HasConjugatesLtSelf`. -/
@[simp, grind =] theorem hasConjugatesLtSelf_iff {β : ℝ} :
    β.HasConjugatesLtSelf ↔
      IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ < β := Iff.rfl

/-- Every `β : ℝ` satisfying `Real.HasConjugatesLtSelf` is integral over `ℤ`. -/
theorem HasConjugatesLtSelf.isIntegral {β : ℝ} (h : β.HasConjugatesLtSelf) : IsIntegral ℤ β := h.1

/-- Every complex Galois conjugate `γ ≠ β` of `β` with `β.HasConjugatesLtSelf` has `‖γ‖ < β`. -/
theorem HasConjugatesLtSelf.norm_lt_self {β : ℝ} (h : β.HasConjugatesLtSelf) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ < β := h.2 γ hγ hne

/-- A real number `β` has *conjugates strictly inside the open unit disk* if `IsIntegral ℤ β` and
every `γ ∈ (minpoly ℚ β).rootSet ℂ` with `γ ≠ (β : ℂ)` satisfies `‖γ‖ < 1`. -/
def HasConjugatesLtOne (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ < 1

/-- Unfolding characterization of `Real.HasConjugatesLtOne`. -/
@[simp, grind =] theorem hasConjugatesLtOne_iff {β : ℝ} :
    β.HasConjugatesLtOne ↔
      IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ < 1 := Iff.rfl

/-- Every `β : ℝ` satisfying `Real.HasConjugatesLtOne` is integral over `ℤ`. -/
theorem HasConjugatesLtOne.isIntegral {β : ℝ} (h : β.HasConjugatesLtOne) : IsIntegral ℤ β := h.1

/-- Every complex Galois conjugate `γ ≠ β` of `β` with `β.HasConjugatesLtOne` has `‖γ‖ < 1`. -/
theorem HasConjugatesLtOne.norm_lt_one {β : ℝ} (h : β.HasConjugatesLtOne) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ < 1 := h.2 γ hγ hne

/-- A real number `β` has *conjugates in the closed unit disk* if `IsIntegral ℤ β` and every
`γ ∈ (minpoly ℚ β).rootSet ℂ` with `γ ≠ (β : ℂ)` satisfies `‖γ‖ ≤ 1`. -/
def HasConjugatesLeOne (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1

/-- Unfolding characterization of `Real.HasConjugatesLeOne`. -/
@[simp, grind =] theorem hasConjugatesLeOne_iff {β : ℝ} :
    β.HasConjugatesLeOne ↔
      IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1 := Iff.rfl

/-- Every `β : ℝ` satisfying `Real.HasConjugatesLeOne` is integral over `ℤ`. -/
theorem HasConjugatesLeOne.isIntegral {β : ℝ} (h : β.HasConjugatesLeOne) : IsIntegral ℤ β := h.1

/-- Every complex Galois conjugate `γ ≠ β` of `β` with `β.HasConjugatesLeOne` has `‖γ‖ ≤ 1`. -/
theorem HasConjugatesLeOne.norm_le_one {β : ℝ} (h : β.HasConjugatesLeOne) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ ≤ 1 := h.2 γ hγ hne

/-- Having conjugates in the open unit disk implies having conjugates in the closed unit disk. -/
theorem HasConjugatesLtOne.hasConjugatesLeOne {β : ℝ} (h : β.HasConjugatesLtOne) :
    β.HasConjugatesLeOne := ⟨h.isIntegral, fun _ hγ hne ↦ (h.norm_lt_one hγ hne).le⟩

/-- A real number `β` is a *Perron number* if `1 < β` and `β.HasConjugatesLtSelf`. -/
def IsPerron (β : ℝ) : Prop := 1 < β ∧ β.HasConjugatesLtSelf

/-- Definitional characterization of `Real.IsPerron` in terms of `Real.HasConjugatesLtSelf`. -/
theorem isPerron_def {β : ℝ} : β.IsPerron ↔ 1 < β ∧ β.HasConjugatesLtSelf := Iff.rfl

/-- Explicit Galois-conjugate characterization of `Real.IsPerron`. -/
@[simp, grind =] theorem isPerron_iff {β : ℝ} :
    β.IsPerron ↔
      1 < β ∧ IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ < β := by
  simp [IsPerron]

/-- Every Perron number is strictly greater than `1`. -/
theorem IsPerron.one_lt {β : ℝ} (h : β.IsPerron) : 1 < β := h.1

/-- Every Perron number is strictly positive. -/
theorem IsPerron.pos {β : ℝ} (h : β.IsPerron) : 0 < β := zero_lt_one.trans h.one_lt

/-- Every Perron number satisfies `Real.HasConjugatesLtSelf`. -/
theorem IsPerron.hasConjugatesLtSelf {β : ℝ} (h : β.IsPerron) : β.HasConjugatesLtSelf := h.2

/-- Every Perron number is integral over `ℤ`. -/
theorem IsPerron.isIntegral {β : ℝ} (h : β.IsPerron) : IsIntegral ℤ β :=
  h.hasConjugatesLtSelf.isIntegral

/-- Every complex Galois conjugate `γ ≠ β` of a Perron number `β` satisfies `‖γ‖ < β`. -/
theorem IsPerron.norm_lt_self {β : ℝ} (h : β.IsPerron) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ < β :=
  h.hasConjugatesLtSelf.norm_lt_self hγ hne

/-- A real number `β` is a *Salem number* if `1 < β`, `β.HasConjugatesLeOne`, and at least one
complex Galois conjugate lies on the unit circle `‖γ‖ = 1`. -/
def IsSalem (β : ℝ) : Prop :=
  1 < β ∧ β.HasConjugatesLeOne ∧ ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1

/-- Definitional characterization of `Real.IsSalem` in terms of `Real.HasConjugatesLeOne`. -/
theorem isSalem_def {β : ℝ} :
    β.IsSalem ↔ 1 < β ∧ β.HasConjugatesLeOne ∧ ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 := Iff.rfl

/-- Explicit Galois-conjugate characterization of `Real.IsSalem`. -/
@[simp, grind =] theorem isSalem_iff {β : ℝ} :
    β.IsSalem ↔
      1 < β ∧ (IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ ≤ 1) ∧
        ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 := by simp [IsSalem]

/-- Every Salem number is strictly greater than `1`. -/
theorem IsSalem.one_lt {β : ℝ} (h : β.IsSalem) : 1 < β := h.1

/-- Every Salem number is strictly positive. -/
theorem IsSalem.pos {β : ℝ} (h : β.IsSalem) : 0 < β := zero_lt_one.trans h.one_lt

/-- Every Salem number satisfies `Real.HasConjugatesLeOne`. -/
theorem IsSalem.hasConjugatesLeOne {β : ℝ} (h : β.IsSalem) : β.HasConjugatesLeOne := h.2.1

/-- Every Salem number is integral over `ℤ`. -/
theorem IsSalem.isIntegral {β : ℝ} (h : β.IsSalem) : IsIntegral ℤ β :=
  h.hasConjugatesLeOne.isIntegral

/-- Every complex Galois conjugate `γ ≠ β` of a Salem number `β` satisfies `‖γ‖ ≤ 1`. -/
theorem IsSalem.norm_le_one {β : ℝ} (h : β.IsSalem) {γ : ℂ}
    (hγ : γ ∈ (minpoly ℚ β).rootSet ℂ) (hne : γ ≠ (β : ℂ)) : ‖γ‖ ≤ 1 :=
  h.hasConjugatesLeOne.norm_le_one hγ hne

/-- Every Salem number `β` has at least one complex Galois conjugate on the unit circle. -/
theorem IsSalem.exists_norm_eq_one {β : ℝ} (h : β.IsSalem) :
    ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 := h.2.2

/-- Every Salem number is a Perron number. -/
theorem IsSalem.isPerron {β : ℝ} (h : β.IsSalem) : β.IsPerron :=
  ⟨h.one_lt, h.isIntegral, fun _ hγ hne ↦ (h.norm_le_one hγ hne).trans_lt h.one_lt⟩

end Real

namespace TauCeti

/-- A real number `β` is a Pisot number (`TauCeti.IsPisot β`) if and only if `1 < β`, `β` is
integral over `ℤ`, and every `γ ∈ (minpoly ℚ β).rootSet ℂ` with `γ ≠ (β : ℂ)` satisfies
`‖γ‖ < 1`. -/
theorem isPisot_iff_rootSet_minpoly_rat {β : ℝ} :
    IsPisot β ↔
      1 < β ∧ IsIntegral ℤ β ∧ ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ‖γ‖ < 1 := by
  rw [isPisot_iff_minpoly_rat]
  refine ⟨fun ⟨hint, h1, h⟩ ↦ ⟨h1, hint, fun γ hγ hne ↦ h γ ?_ hne⟩,
    fun ⟨h1, hint, h⟩ ↦ ⟨hint, h1, fun γ hγ hne ↦ h γ ?_ hne⟩⟩
  · rwa [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hγ
  · rwa [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]

/-- A real number `β` is a Pisot number (`TauCeti.IsPisot β`) iff `1 < β` and
`β.HasConjugatesLtOne`. -/
theorem isPisot_iff_hasConjugatesLtOne {β : ℝ} :
    IsPisot β ↔ 1 < β ∧ β.HasConjugatesLtOne :=
  isPisot_iff_rootSet_minpoly_rat

/-- Every Pisot number satisfies `Real.HasConjugatesLtOne`. -/
theorem IsPisot.hasConjugatesLtOne {β : ℝ} (h : IsPisot β) : β.HasConjugatesLtOne :=
  (isPisot_iff_hasConjugatesLtOne.mp h).2

/-- Every Pisot number is a Perron number. -/
theorem IsPisot.isPerron {β : ℝ} (h : IsPisot β) : β.IsPerron :=
  ⟨h.one_lt, h.isIntegral, fun _ hγ hne ↦ (h.hasConjugatesLtOne.norm_lt_one hγ hne).trans h.one_lt⟩

/-- No Pisot number is a Salem number. -/
theorem IsPisot.not_isSalem {β : ℝ} (h : IsPisot β) : ¬ β.IsSalem := by
  intro hs
  obtain ⟨γ, hγ, hnorm⟩ := hs.exists_norm_eq_one
  by_cases hne : γ = (β : ℂ)
  · rw [hne, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans h.one_lt)] at hnorm
    exact h.one_lt.ne' hnorm
  · exact (h.hasConjugatesLtOne.norm_lt_one hγ hne).ne hnorm

/-- The real number `1` is not a Pisot number. -/
theorem not_isPisot_one : ¬ IsPisot 1 := fun h ↦ lt_irrefl 1 h.one_lt

end TauCeti

namespace Real

/-- Every integer `n ≥ 2` is a Perron number. -/
theorem isPerron_intCast {n : ℤ} (hn : 2 ≤ n) : (n : ℝ).IsPerron :=
  (TauCeti.isPisot_intCast_iff.mpr hn).isPerron

/-- The real number `2` is a Perron number. -/
theorem isPerron_two : (2 : ℝ).IsPerron := (TauCeti.isPisot_ofNat 2).isPerron

/-- The real number `1` is not a Perron number. -/
theorem not_isPerron_one : ¬ (1 : ℝ).IsPerron := fun h ↦ lt_irrefl 1 h.one_lt

/-- The real number `1` is not a Salem number. -/
theorem not_isSalem_one : ¬ (1 : ℝ).IsSalem := fun h ↦ lt_irrefl 1 h.one_lt

/-- No integer `n ≥ 2` is a Salem number. -/
theorem not_isSalem_intCast {n : ℤ} (hn : 2 ≤ n) : ¬ (n : ℝ).IsSalem :=
  (TauCeti.isPisot_intCast_iff.mpr hn).not_isSalem

/-- The real number `2` is not a Salem number. -/
theorem not_isSalem_two : ¬ (2 : ℝ).IsSalem := (TauCeti.isPisot_ofNat 2).not_isSalem

end Real

section QuadraticUnits

/-- If `p : ℤ[X]` is monic, its rational cast is irreducible in `ℚ[X]`, and `β : ℝ` is a root of
`p`, then `minpoly ℤ β = p`. -/
theorem minpoly_int_eq_of_irreducible_rat {p : ℤ[X]} {β : ℝ} (hp_monic : p.Monic)
    (hp_irr : Irreducible (p.map (algebraMap ℤ ℚ))) (h_aeval : aeval β p = 0) :
    minpoly ℤ β = p := by
  have hint : IsIntegral ℤ β := ⟨p, hp_monic, h_aeval⟩
  have h_rat : aeval β (p.map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, h_aeval]
  have hmin_rat : minpoly ℚ β = p.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hp_irr h_rat (hp_monic.map (algebraMap ℤ ℚ))).symm
  have h_eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  rw [hmin_rat] at h_eq
  exact Polynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h_eq.symm

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 :=
  (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Shifting by `X - 1` preserves irreducibility in `ℤ[X]`. -/
theorem irreducible_comp_X_sub_one {p : ℤ[X]} (hp : Irreducible p) :
    Irreducible (p.comp (X - 1)) := by
  let e : ℤ[X] ≃+* ℤ[X] :=
    { toFun := fun q ↦ q.comp (X - 1)
      invFun := fun q ↦ q.comp (X + 1)
      left_inv := fun q ↦ by simp [comp_assoc]
      right_inv := fun q ↦ by simp [comp_assoc]
      map_mul' := fun q r ↦ by simp [mul_comp]
      map_add' := fun q r ↦ by simp [add_comp] }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hp

private lemma irreducible_sq_sub_two_mul_sub_one_rat :
    Irreducible ((X ^ 2 - 2 * X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hm0 : (X ^ 2 - 2 : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 - 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  have heis : (X ^ 2 - 2 : ℤ[X]).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨by rw [hm0.leadingCoeff, Ideal.mem_span_singleton]; norm_num, ?_,
      by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp⟩
    intro n hn; rw [hdeg] at hn; rw [Ideal.mem_span_singleton]; interval_cases n <;> simp
  have hirr0 := heis.irreducible
    (by rw [Ideal.span_singleton_prime (by norm_num)]; exact Int.prime_two) hm0.isPrimitive
    (by omega)
  have hcomp : (X ^ 2 - 2 : ℤ[X]).comp (X - 1) = X ^ 2 - 2 * X - 1 := by
    simp only [sub_comp, pow_comp, X_comp, ofNat_comp]; ring
  have hm1 : (X ^ 2 - 2 * X - 1 : ℤ[X]).Monic := by monicity!
  exact hm1.irreducible_iff_irreducible_map_fraction_map.mp
    (hcomp ▸ irreducible_comp_X_sub_one hirr0)

private lemma isIntegral_and_minpoly_of_sub_one_sq_eq_two {β : ℝ} (h : (β - 1) ^ 2 = 2) :
    IsIntegral ℤ β ∧ minpoly ℤ β = X ^ 2 - 2 * X - 1 := by
  have haeval : aeval β (X ^ 2 - 2 * X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]; linarith
  exact ⟨⟨_, by monicity!, haeval⟩, minpoly_int_eq_of_irreducible_rat (by monicity!)
    irreducible_sq_sub_two_mul_sub_one_rat haeval⟩

/-- The minimal polynomial of `1 + Real.sqrt 2` over `ℤ` is `X ^ 2 - 2 * X - 1`. -/
theorem minpoly_int_one_add_sqrt_two : minpoly ℤ (1 + Real.sqrt 2) = X ^ 2 - 2 * X - 1 :=
  (isIntegral_and_minpoly_of_sub_one_sq_eq_two (by ring_nf; exact Real.sq_sqrt zero_le_two)).2

/-- The minimal polynomial of `1 - Real.sqrt 2` over `ℤ` is `X ^ 2 - 2 * X - 1`. -/
theorem minpoly_int_one_sub_sqrt_two : minpoly ℤ (1 - Real.sqrt 2) = X ^ 2 - 2 * X - 1 :=
  (isIntegral_and_minpoly_of_sub_one_sq_eq_two (by ring_nf; exact Real.sq_sqrt zero_le_two)).2

private lemma isIntegral_one_add_sqrt_two : IsIntegral ℤ (1 + Real.sqrt 2) :=
  (isIntegral_and_minpoly_of_sub_one_sq_eq_two (by ring_nf; exact Real.sq_sqrt zero_le_two)).1

private lemma sq_sub_two_mul_sub_one_map_complex :
    (X ^ 2 - 2 * X - 1 : ℤ[X]).map (algebraMap ℤ ℂ) =
      (X - C ((1 + Real.sqrt 2 : ℝ) : ℂ)) * (X - C ((1 - Real.sqrt 2 : ℝ) : ℂ)) := by
  have hsq : C ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← map_pow]; norm_cast; rw [Real.sq_sqrt (by norm_num)]; simp [Polynomial.C_ofNat]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.map_one, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, map_add, map_sub, map_one]
  linear_combination hsq

/-- The Galois conjugate `1 - Real.sqrt 2` belongs to `(minpoly ℚ (1 + Real.sqrt 2)).rootSet ℂ`. -/
theorem conjugate_mem_rootSet_minpoly_one_add_sqrt_two :
    ((1 - Real.sqrt 2 : ℝ) : ℂ) ∈ (minpoly ℚ (1 + Real.sqrt 2)).rootSet ℂ := by
  rw [isIntegral_one_add_sqrt_two.rootSet_minpoly_rat_eq, minpoly_int_one_add_sqrt_two,
    Monic.mem_rootSet (by monicity!), ← eval_map_algebraMap, sq_sub_two_mul_sub_one_map_complex]
  simp

/-- The Galois conjugate `1 + Real.sqrt 2` belongs to `(minpoly ℚ (1 - Real.sqrt 2)).rootSet ℂ`. -/
theorem conjugate_mem_rootSet_minpoly_one_sub_sqrt_two :
    ((1 + Real.sqrt 2 : ℝ) : ℂ) ∈ (minpoly ℚ (1 - Real.sqrt 2)).rootSet ℂ := by
  have hint : IsIntegral ℤ (1 - Real.sqrt 2) :=
    (isIntegral_and_minpoly_of_sub_one_sq_eq_two (by ring_nf; exact Real.sq_sqrt zero_le_two)).1
  rw [hint.rootSet_minpoly_rat_eq, minpoly_int_one_sub_sqrt_two, Monic.mem_rootSet (by monicity!),
    ← eval_map_algebraMap, sq_sub_two_mul_sub_one_map_complex]
  simp

namespace Real

/-- The quadratic unit `1 + Real.sqrt 2` satisfies `Real.HasConjugatesLtOne`. -/
theorem hasConjugatesLtOne_one_add_sqrt_two : (1 + Real.sqrt 2).HasConjugatesLtOne := by
  refine ⟨isIntegral_one_add_sqrt_two, fun γ hγ hne ↦ ?_⟩
  rw [isIntegral_one_add_sqrt_two.rootSet_minpoly_rat_eq, minpoly_int_one_add_sqrt_two,
    Monic.mem_rootSet (by monicity!), ← eval_map_algebraMap,
    sq_sub_two_mul_sub_one_map_complex] at hγ
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hγ
  rcases hγ with rfl | rfl
  · exact (hne rfl).elim
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [sqrt_two_lt_two], by linarith [Real.one_lt_sqrt_two]⟩

/-- The quadratic unit `1 + Real.sqrt 2` satisfies `Real.HasConjugatesLeOne`. -/
theorem hasConjugatesLeOne_one_add_sqrt_two : (1 + Real.sqrt 2).HasConjugatesLeOne :=
  hasConjugatesLtOne_one_add_sqrt_two.hasConjugatesLeOne

end Real

/-- The quadratic unit `1 + Real.sqrt 2` is a degree-`2` Pisot number. -/
theorem TauCeti.isPisot_one_add_sqrt_two : TauCeti.IsPisot (1 + Real.sqrt 2) :=
  TauCeti.isPisot_iff_hasConjugatesLtOne.mpr
    ⟨by linarith [Real.one_lt_sqrt_two], Real.hasConjugatesLtOne_one_add_sqrt_two⟩

namespace Real

/-- The quadratic unit `1 + Real.sqrt 2` is a degree-`2` Perron number. -/
theorem isPerron_one_add_sqrt_two : (1 + Real.sqrt 2).IsPerron :=
  TauCeti.isPisot_one_add_sqrt_two.isPerron

/-- The quadratic unit `1 + Real.sqrt 2` satisfies `Real.HasConjugatesLtSelf`. -/
theorem hasConjugatesLtSelf_one_add_sqrt_two : (1 + Real.sqrt 2).HasConjugatesLtSelf :=
  isPerron_one_add_sqrt_two.hasConjugatesLtSelf

/-- The quadratic unit `1 - Real.sqrt 2` does not satisfy `Real.HasConjugatesLeOne`. -/
theorem not_hasConjugatesLeOne_one_sub_sqrt_two : ¬ (1 - Real.sqrt 2).HasConjugatesLeOne := by
  intro h
  have hle := h.norm_le_one conjugate_mem_rootSet_minpoly_one_sub_sqrt_two
    (by exact_mod_cast (by linarith [Real.one_lt_sqrt_two] : 1 + Real.sqrt 2 ≠ 1 - Real.sqrt 2))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.one_lt_sqrt_two])] at hle
  linarith [Real.one_lt_sqrt_two]

/-- The quadratic unit `1 - Real.sqrt 2` does not satisfy `Real.HasConjugatesLtSelf`. -/
theorem not_hasConjugatesLtSelf_one_sub_sqrt_two : ¬ (1 - Real.sqrt 2).HasConjugatesLtSelf :=
  fun h ↦ not_hasConjugatesLeOne_one_sub_sqrt_two ⟨h.isIntegral,
    fun _ hγ hne ↦ (h.norm_lt_self hγ hne).le.trans (by linarith [Real.one_lt_sqrt_two])⟩

/-- The quadratic unit `1 - Real.sqrt 2` does not satisfy `Real.HasConjugatesLtOne`. -/
theorem not_hasConjugatesLtOne_one_sub_sqrt_two : ¬ (1 - Real.sqrt 2).HasConjugatesLtOne :=
  fun h ↦ not_hasConjugatesLeOne_one_sub_sqrt_two h.hasConjugatesLeOne

end Real

end QuadraticUnits

section SalemDegreeBound

/-- The Eisenstein shifted quartic polynomial `Q(Y) = Y ^ 4 - 2 * Y ^ 2 - 4 * Y - 2` in `ℤ[X]`. -/
noncomputable def salemShiftedPoly : ℤ[X] := X ^ 4 - 2 * X ^ 2 - 4 * X - 2

/-- Definitional expansion of `salemShiftedPoly`. -/
theorem salemShiftedPoly_def : salemShiftedPoly = X ^ 4 - 2 * X ^ 2 - 4 * X - 2 := rfl

/-- The reciprocal Salem quartic `P(X) = X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1` in `ℤ[X]`. -/
noncomputable def salemQuarticPoly : ℤ[X] := X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1

/-- Definitional expansion of `salemQuarticPoly`. -/
theorem salemQuarticPoly_def :
    salemQuarticPoly = X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1 := rfl

private lemma monic_salemShiftedPoly : salemShiftedPoly.Monic := by
  rw [salemShiftedPoly_def]; monicity!

/-- The shifted quartic `salemShiftedPoly` has natural degree `4`. -/
@[simp] theorem natDegree_salemShiftedPoly : salemShiftedPoly.natDegree = 4 := by
  rw [salemShiftedPoly_def]; compute_degree!

private lemma monic_salemQuarticPoly : salemQuarticPoly.Monic := by
  rw [salemQuarticPoly_def]; monicity!

/-- The reciprocal quartic `salemQuarticPoly` has natural degree `4`. -/
@[simp] theorem natDegree_salemQuarticPoly : salemQuarticPoly.natDegree = 4 := by
  rw [salemQuarticPoly_def]; compute_degree!

/-- Under the shift `X ↦ X - 1`, `salemQuarticPoly` equals `salemShiftedPoly.comp (X - 1)`. -/
theorem salemQuarticPoly_eq_comp : salemQuarticPoly = salemShiftedPoly.comp (X - 1) := by
  rw [salemQuarticPoly_def, salemShiftedPoly_def]
  simp only [sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring

/-- The shifted quartic `salemShiftedPoly` is Eisenstein at `2`, hence irreducible in `ℤ[X]`. -/
theorem irreducible_salemShiftedPoly : Irreducible salemShiftedPoly := by
  have heis : salemShiftedPoly.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    refine ⟨by rw [monic_salemShiftedPoly.leadingCoeff, Ideal.mem_span_singleton]; norm_num, ?_, ?_⟩
    · intro n hn
      rw [natDegree_salemShiftedPoly] at hn
      rw [Ideal.mem_span_singleton, salemShiftedPoly_def]
      interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_ofNat_mul]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, salemShiftedPoly_def]
      simp [coeff_X_pow, coeff_X]
  exact heis.irreducible (by rw [Ideal.span_singleton_prime (by norm_num)]; exact Int.prime_two)
    monic_salemShiftedPoly.isPrimitive (by simp)

/-- The reciprocal quartic polynomial `salemQuarticPoly` is irreducible in `ℤ[X]`. -/
theorem irreducible_salemQuarticPoly_int : Irreducible salemQuarticPoly :=
  salemQuarticPoly_eq_comp ▸ irreducible_comp_X_sub_one irreducible_salemShiftedPoly

/-- The rational image of `salemQuarticPoly` is irreducible in `ℚ[X]`. -/
theorem irreducible_salemQuarticPoly_rat : Irreducible (salemQuarticPoly.map (algebraMap ℤ ℚ)) :=
  monic_salemQuarticPoly.irreducible_iff_irreducible_map_fraction_map.mp
    irreducible_salemQuarticPoly_int

/-- The reciprocal trace `y₁ = 2 + Real.sqrt 2` of `salemQuarticPoly`. -/
noncomputable def salemY1 : ℝ := 2 + Real.sqrt 2

/-- Definitional expansion of `salemY1`. -/
theorem salemY1_def : salemY1 = 2 + Real.sqrt 2 := rfl

/-- The reciprocal trace `y₂ = 2 - Real.sqrt 2` of `salemQuarticPoly`. -/
noncomputable def salemY2 : ℝ := 2 - Real.sqrt 2

/-- Definitional expansion of `salemY2`. -/
theorem salemY2_def : salemY2 = 2 - Real.sqrt 2 := rfl

/-- The dominant real root `(salemY1 + Real.sqrt (salemY1 ^ 2 - 4)) / 2` of `salemQuarticPoly`. -/
noncomputable def salemBeta1 : ℝ := (salemY1 + Real.sqrt (salemY1 ^ 2 - 4)) / 2

/-- Definitional expansion of `salemBeta1`. -/
theorem salemBeta1_def : salemBeta1 = (salemY1 + Real.sqrt (salemY1 ^ 2 - 4)) / 2 := rfl

/-- The reciprocal real root `(salemY1 - Real.sqrt (salemY1 ^ 2 - 4)) / 2` of `salemQuarticPoly`. -/
noncomputable def salemBeta2 : ℝ := (salemY1 - Real.sqrt (salemY1 ^ 2 - 4)) / 2

/-- Definitional expansion of `salemBeta2`. -/
theorem salemBeta2_def : salemBeta2 = (salemY1 - Real.sqrt (salemY1 ^ 2 - 4)) / 2 := rfl

/-- The upper unit-circle root `(salemY2 + i * Real.sqrt (4 - salemY2 ^ 2)) / 2` of
`salemQuarticPoly`. -/
noncomputable def salemGamma1 : ℂ :=
  ((salemY2 / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - salemY2 ^ 2) / 2 : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `salemGamma1`. -/
theorem salemGamma1_def :
    salemGamma1 =
      ((salemY2 / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - salemY2 ^ 2) / 2 : ℝ) : ℂ) * Complex.I := rfl

/-- The lower unit-circle root `(salemY2 - i * Real.sqrt (4 - salemY2 ^ 2)) / 2` of
`salemQuarticPoly`. -/
noncomputable def salemGamma2 : ℂ :=
  ((salemY2 / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - salemY2 ^ 2) / 2 : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `salemGamma2`. -/
theorem salemGamma2_def :
    salemGamma2 =
      ((salemY2 / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - salemY2 ^ 2) / 2 : ℝ) : ℂ) * Complex.I := rfl

private lemma four_sub_salemY2_sq_nonneg : 0 ≤ 4 - salemY2 ^ 2 := by
  rw [salemY2_def]; nlinarith [Real.one_lt_sqrt_two, sqrt_two_lt_two]

/-- The dominant real root `salemBeta1` is strictly greater than `1`. -/
theorem one_lt_salemBeta1 : 1 < salemBeta1 := by
  rw [salemBeta1_def, salemY1_def]
  linarith [Real.one_lt_sqrt_two, Real.sqrt_nonneg ((2 + Real.sqrt 2) ^ 2 - 4)]

/-- The real roots `salemBeta1` and `salemBeta2` are multiplicative inverses. -/
@[simp] theorem salemBeta1_mul_salemBeta2 : salemBeta1 * salemBeta2 = 1 := by
  have hnn : 0 ≤ salemY1 ^ 2 - 4 := by rw [salemY1_def]; nlinarith [Real.one_lt_sqrt_two]
  rw [salemBeta1_def, salemBeta2_def,
    show (salemY1 + Real.sqrt (salemY1 ^ 2 - 4)) / 2 *
        ((salemY1 - Real.sqrt (salemY1 ^ 2 - 4)) / 2) =
        (salemY1 ^ 2 - Real.sqrt (salemY1 ^ 2 - 4) ^ 2) / 4 by ring,
    Real.sq_sqrt hnn]; ring

/-- The real conjugate `salemBeta2` equals `salemBeta1⁻¹`. -/
theorem salemBeta2_eq_inv : salemBeta2 = salemBeta1⁻¹ :=
  eq_inv_of_mul_eq_one_right salemBeta1_mul_salemBeta2

/-- The reciprocal real conjugate `salemBeta2` lies strictly between `0` and `1`. -/
theorem salemBeta2_mem_Ioo : salemBeta2 ∈ Set.Ioo 0 1 := by
  have hpos : 0 < salemBeta2 := by nlinarith [one_lt_salemBeta1, salemBeta1_mul_salemBeta2]
  exact ⟨hpos, by nlinarith [one_lt_salemBeta1, hpos, salemBeta1_mul_salemBeta2]⟩

/-- The unit-circle roots `salemGamma1` and `salemGamma2` are multiplicative inverses. -/
@[simp] theorem salemGamma1_mul_salemGamma2 : salemGamma1 * salemGamma2 = 1 := by
  have hsq : (Real.sqrt (4 - salemY2 ^ 2) : ℂ) ^ 2 = ((4 - salemY2 ^ 2 : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt four_sub_salemY2_sq_nonneg
  rw [salemGamma1_def, salemGamma2_def]
  calc (((salemY2 / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - salemY2 ^ 2) / 2 : ℝ) : ℂ) * Complex.I) *
        (((salemY2 / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - salemY2 ^ 2) / 2 : ℝ) : ℂ) * Complex.I) =
        ((salemY2 : ℂ) ^ 2 - (Real.sqrt (4 - salemY2 ^ 2) : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by
          push_cast; ring
    _ = 1 := by rw [Complex.I_sq, hsq]; push_cast; ring

/-- The root `salemGamma1` lies on the complex unit circle `‖salemGamma1‖ = 1`. -/
@[simp] theorem norm_salemGamma1 : ‖salemGamma1‖ = 1 := by
  have hsq : ‖salemGamma1‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [salemGamma1_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    rw [show salemY2 / 2 * (salemY2 / 2) +
        Real.sqrt (4 - salemY2 ^ 2) / 2 * (Real.sqrt (4 - salemY2 ^ 2) / 2) =
        (salemY2 ^ 2 + Real.sqrt (4 - salemY2 ^ 2) ^ 2) / 4 by ring,
      Real.sq_sqrt four_sub_salemY2_sq_nonneg]; ring
  nlinarith [norm_nonneg salemGamma1]

/-- The root `salemGamma2` lies on the complex unit circle `‖salemGamma2‖ = 1`. -/
@[simp] theorem norm_salemGamma2 : ‖salemGamma2‖ = 1 := by
  have hprod : ‖salemGamma1‖ * ‖salemGamma2‖ = 1 := by
    rw [← norm_mul, salemGamma1_mul_salemGamma2, norm_one]
  simpa using hprod

private lemma salemQuarticPoly_map_complex_eq_mul :
    salemQuarticPoly.map (algebraMap ℤ ℂ) =
      (X - C (salemBeta1 : ℂ)) * (X - C (salemBeta2 : ℂ)) *
        (X - C salemGamma1) * (X - C salemGamma2) := by
  have hy_sum : salemY1 + salemY2 = 4 := by rw [salemY1_def, salemY2_def]; ring
  have hy_mul : salemY1 * salemY2 = 2 := by
    rw [salemY1_def, salemY2_def]
    calc (2 + Real.sqrt 2) * (2 - Real.sqrt 2) = 4 - Real.sqrt 2 ^ 2 := by ring
      _ = 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hb_sum : salemBeta1 + salemBeta2 = salemY1 := by rw [salemBeta1_def, salemBeta2_def]; ring
  have hquad_b : (X - C (salemBeta1 : ℂ)) * (X - C (salemBeta2 : ℂ)) =
      X ^ 2 - C (salemY1 : ℂ) * X + 1 := by
    have hb1 : (1 : ℂ[X]) = C ((salemBeta1 * salemBeta2 : ℝ) : ℂ) := by
      rw [salemBeta1_mul_salemBeta2]; simp
    rw [← hb_sum, hb1]; simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring
  have hg_sum : salemGamma1 + salemGamma2 = (salemY2 : ℂ) := by
    rw [salemGamma1_def, salemGamma2_def]; push_cast; ring
  have hquad_g : (X - C salemGamma1) * (X - C salemGamma2) = X ^ 2 - C (salemY2 : ℂ) * X + 1 := by
    have hg1 : (1 : ℂ[X]) = C (salemGamma1 * salemGamma2) := by
      rw [salemGamma1_mul_salemGamma2, map_one]
    rw [← hg_sum, hg1]; simp only [map_add, map_mul]; ring
  have hmap : salemQuarticPoly.map (algebraMap ℤ ℂ) =
      X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1 := by rw [salemQuarticPoly_def]; simp
  rw [hmap, mul_assoc ((X - C (salemBeta1 : ℂ)) * (X - C (salemBeta2 : ℂ))), hquad_b, hquad_g]
  calc (X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1 : ℂ[X]) =
        X ^ 4 - C ((salemY1 + salemY2 : ℝ) : ℂ) * X ^ 3 +
          (C ((salemY1 * salemY2 : ℝ) : ℂ) + 2) * X ^ 2 -
          C ((salemY1 + salemY2 : ℝ) : ℂ) * X + 1 := by
        rw [hy_sum, hy_mul]; push_cast; simp only [Polynomial.C_ofNat]; ring
    _ = (X ^ 2 - C (salemY1 : ℂ) * X + 1) * (X ^ 2 - C (salemY2 : ℂ) * X + 1) := by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring

private lemma aeval_salemBeta1_salemQuarticPoly : aeval salemBeta1 salemQuarticPoly = 0 := by
  refine (algebraMap ℝ ℂ).injective ?_
  rw [← aeval_algebraMap_apply ℂ salemBeta1 salemQuarticPoly, ← eval_map_algebraMap,
    salemQuarticPoly_map_complex_eq_mul, map_zero]; simp

private lemma isIntegral_salemBeta1 : IsIntegral ℤ salemBeta1 :=
  ⟨salemQuarticPoly, monic_salemQuarticPoly, aeval_salemBeta1_salemQuarticPoly⟩

/-- The minimal polynomial of `salemBeta1` over `ℤ` is `salemQuarticPoly`. -/
@[simp] theorem minpoly_int_salemBeta1 : minpoly ℤ salemBeta1 = salemQuarticPoly :=
  minpoly_int_eq_of_irreducible_rat monic_salemQuarticPoly irreducible_salemQuarticPoly_rat
    aeval_salemBeta1_salemQuarticPoly

/-- The complex Galois conjugates of `salemBeta1` are `salemBeta1`, `salemBeta2`, `salemGamma1`,
and `salemGamma2`. -/
theorem rootSet_minpoly_salemBeta1 :
    (minpoly ℚ salemBeta1).rootSet ℂ =
      {(salemBeta1 : ℂ), (salemBeta2 : ℂ), salemGamma1, salemGamma2} := by
  ext γ
  rw [isIntegral_salemBeta1.rootSet_minpoly_rat_eq, minpoly_int_salemBeta1,
    Monic.mem_rootSet monic_salemQuarticPoly, ← eval_map_algebraMap,
    salemQuarticPoly_map_complex_eq_mul]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]; tauto

namespace Real

/-- The dominant real root `salemBeta1` has all other complex Galois conjugates in the closed unit
disk (`Real.HasConjugatesLeOne`). -/
theorem hasConjugatesLeOne_salemBeta1 : salemBeta1.HasConjugatesLeOne := by
  refine ⟨isIntegral_salemBeta1, fun γ hγ hne ↦ ?_⟩
  rw [rootSet_minpoly_salemBeta1, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hγ
  rcases hγ with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos salemBeta2_mem_Ioo.1]
    exact salemBeta2_mem_Ioo.2.le
  · exact norm_salemGamma1.le
  · exact norm_salemGamma2.le

/-- The dominant real root `salemBeta1` of `X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1` is a
degree-`4` Salem number. -/
theorem isSalem_salemBeta1 : salemBeta1.IsSalem := by
  refine ⟨one_lt_salemBeta1, hasConjugatesLeOne_salemBeta1, salemGamma1, ?_, norm_salemGamma1⟩
  rw [rootSet_minpoly_salemBeta1]; simp

variable {β : ℝ}

/-- No rational number `q ≤ 1` is a complex Galois conjugate of a Salem number. -/
theorem IsSalem.ne_of_mem_rootSet_minpoly_of_le_one (hβ : β.IsSalem) {z : ℂ}
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) {q : ℚ} (hq : (q : ℝ) ≤ 1) : z ≠ (q : ℂ) := by
  rintro rfl
  have hq_rat : eval q (minpoly ℚ β) = 0 := (algebraMap ℚ ℂ).injective <| by
    rw [map_zero, ← aeval_eq_zero_of_mem_rootSet hz]
    simpa using (aeval_algebraMap_apply ℂ q (minpoly ℚ β)).symm
  have hβq : aeval β (X - C q) = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero
    ((irreducible_X_sub_C q).dvd_symm (minpoly.irreducible hβ.isIntegral.tower_top)
      (dvd_iff_isRoot.mpr hq_rat)) (minpoly.aeval ℚ β)
  rw [map_sub, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at hβq; linarith [hβ.one_lt]

/-- Every complex Galois conjugate `z ∈ (minpoly ℚ β).rootSet ℂ` of a Salem number `β` is
nonzero. -/
theorem IsSalem.ne_zero_of_mem_rootSet_minpoly (hβ : β.IsSalem) {z : ℂ}
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) : z ≠ 0 := by
  simpa using hβ.ne_of_mem_rootSet_minpoly_of_le_one hz (q := 0) (by norm_num)

/-- The minimal polynomial `minpoly ℚ β` of a Salem number `β` divides its reciprocal polynomial
`(minpoly ℚ β).reverse`. -/
theorem IsSalem.minpoly_rat_dvd_reverse (hβ : β.IsSalem) :
    minpoly ℚ β ∣ (minpoly ℚ β).reverse := by
  obtain ⟨γ, hγ, hnorm⟩ := hβ.exists_norm_eq_one
  have hγ_ne : γ ≠ 0 := hβ.ne_zero_of_mem_rootSet_minpoly hγ
  have hconj_eq_inv : starRingEnd ℂ γ = γ⁻¹ := mul_left_cancel₀ hγ_ne <| by
    rw [mul_inv_cancel₀ hγ_ne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hinv_eval : aeval γ⁻¹ (minpoly ℚ β) = 0 :=
    hconj_eq_inv ▸ aeval_eq_zero_of_mem_rootSet (starRingEnd_mem_rootSet_minpoly hγ)
  have hrev_eval : aeval γ (minpoly ℚ β).reverse = 0 := by
    have : Invertible γ⁻¹ := invertibleOfNonzero (inv_ne_zero hγ_ne)
    rw [aeval_def, ← inv_inv γ, ← invOf_eq_inv γ⁻¹, eval₂_reverse_eq_zero_iff]
    simpa [aeval_def] using hinv_eval
  have hmin_γ : minpoly ℚ γ = minpoly ℚ β :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hβ.isIntegral.tower_top)
      (aeval_eq_zero_of_mem_rootSet hγ) (minpoly.monic hβ.isIntegral.tower_top)).symm
  have hdvd := minpoly.dvd ℚ γ hrev_eval; rwa [hmin_γ] at hdvd

/-- For a Salem number `β`, the inverse `z⁻¹` of any complex Galois conjugate
`z ∈ (minpoly ℚ β).rootSet ℂ` also belongs to `(minpoly ℚ β).rootSet ℂ`. -/
theorem IsSalem.inv_mem_rootSet_minpoly (hβ : β.IsSalem) {z : ℂ}
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) : z⁻¹ ∈ (minpoly ℚ β).rootSet ℂ := by
  have hz_ne : z ≠ 0 := hβ.ne_zero_of_mem_rootSet_minpoly hz
  have hrev_eval : aeval z (minpoly ℚ β).reverse = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hβ.minpoly_rat_dvd_reverse (aeval_eq_zero_of_mem_rootSet hz)
  rw [mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral.tower_top)]
  have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz_ne)
  rw [aeval_def, ← eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹, invOf_eq_inv, inv_inv]
  simpa [aeval_def] using hrev_eval

/-- For a Salem number `β`, any complex Galois conjugate `z` of `β` with `‖z‖ < 1` equals
`(β : ℂ)⁻¹`. -/
theorem IsSalem.eq_inv_of_mem_rootSet_minpoly_of_norm_lt_one (hβ : β.IsSalem) {z : ℂ}
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) (hlt : ‖z‖ < 1) : z = (β : ℂ)⁻¹ := by
  by_contra hne
  have hle : ‖z⁻¹‖ ≤ 1 :=
    hβ.norm_le_one (hβ.inv_mem_rootSet_minpoly hz) fun h ↦ hne (inv_eq_iff_eq_inv.mp h)
  rw [norm_inv] at hle
  exact (not_le_of_gt hlt)
    ((inv_le_one₀ (norm_pos_iff.mpr (hβ.ne_zero_of_mem_rootSet_minpoly hz))).mp hle)

/-- For a Salem number `β`, `(β : ℂ)⁻¹` is the unique complex Galois conjugate of `β` inside the
open unit disk `‖z‖ < 1`. -/
theorem IsSalem.mem_rootSet_minpoly_and_norm_lt_one_iff (hβ : β.IsSalem) {z : ℂ} :
    z ∈ (minpoly ℚ β).rootSet ℂ ∧ ‖z‖ < 1 ↔ z = (β : ℂ)⁻¹ := by
  refine ⟨fun ⟨hz, hlt⟩ ↦ hβ.eq_inv_of_mem_rootSet_minpoly_of_norm_lt_one hz hlt, ?_⟩
  rintro rfl
  refine ⟨hβ.inv_mem_rootSet_minpoly
    (ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic), ?_⟩
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]
  exact inv_lt_one_of_one_lt₀ hβ.one_lt

/-- For a Salem number `β`, every complex Galois conjugate `z ≠ (β : ℂ)⁻¹` of `β` has modulus
`1 ≤ ‖z‖`. -/
theorem IsSalem.one_le_norm_of_mem_rootSet_minpoly_of_ne_inv (hβ : β.IsSalem) {z : ℂ}
    (hz : z ∈ (minpoly ℚ β).rootSet ℂ) (hne : z ≠ (β : ℂ)⁻¹) : 1 ≤ ‖z‖ := by
  by_contra! hlt; exact hne (hβ.eq_inv_of_mem_rootSet_minpoly_of_norm_lt_one hz hlt)

/-- Every Salem number `β` has algebraic degree `4 ≤ (minpoly ℚ β).natDegree`. -/
theorem IsSalem.four_le_natDegree_minpoly (hβ : β.IsSalem) :
    4 ≤ (minpoly ℚ β).natDegree := by
  classical
  obtain ⟨γ, hγ, hnorm⟩ := hβ.exists_norm_eq_one
  have hβ_root : (β : ℂ) ∈ (minpoly ℚ β).rootSet ℂ :=
    ofReal_mem_rootSet_minpoly hβ.isIntegral.tower_top.isAlgebraic
  have hβ_inv_root := hβ.inv_mem_rootSet_minpoly hβ_root
  have hγ_inv_root := hβ.inv_mem_rootSet_minpoly hγ
  have hβ_norm : 1 < ‖(β : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]; exact hβ.one_lt
  have hβ_inv_norm : ‖(β : ℂ)⁻¹‖ < 1 := (norm_inv (β : ℂ)).symm ▸ inv_lt_one_of_one_lt₀ hβ_norm
  have hγ_inv_norm : ‖γ⁻¹‖ = 1 := by rw [norm_inv, hnorm, inv_one]
  have hne_norm {w z : ℂ} (h : ‖w‖ ≠ ‖z‖) : w ≠ z := mt (congr_arg Norm.norm) h
  have hne_34 : γ ≠ γ⁻¹ := fun h ↦ by
    have hsq : γ ^ 2 = 1 := by
      rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ (hβ.ne_zero_of_mem_rootSet_minpoly hγ)
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hγ (q := 1) (by norm_num) (by simpa using h1)
    · exact hβ.ne_of_mem_rootSet_minpoly_of_le_one hγ (q := -1) (by norm_num) (by simpa using hm1)
  let S : Finset ℂ := {(β : ℂ), (β : ℂ)⁻¹, γ, γ⁻¹}
  have hS_sub : S ⊆ ((minpoly ℚ β).aroots ℂ).toFinset := fun z hz ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [← Finset.mem_coe, ← rootSet_def]; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hS_card : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hne_norm (by linarith : ‖(β : ℂ)‖ ≠ ‖(β : ℂ)⁻¹‖),
        hne_norm (by linarith : ‖(β : ℂ)‖ ≠ ‖γ‖), hne_norm (by linarith : ‖(β : ℂ)‖ ≠ ‖γ⁻¹‖)]),
      Finset.card_insert_of_notMem (by simp [hne_norm (by linarith : ‖(β : ℂ)⁻¹‖ ≠ ‖γ‖),
        hne_norm (by linarith : ‖(β : ℂ)⁻¹‖ ≠ ‖γ⁻¹‖)]),
      Finset.card_insert_of_notMem (by simp [hne_34]), Finset.card_singleton]
  calc 4 = S.card := hS_card.symm
    _ ≤ ((minpoly ℚ β).aroots ℂ).toFinset.card := Finset.card_le_card hS_sub
    _ ≤ ((minpoly ℚ β).aroots ℂ).card := Multiset.toFinset_card_le _
    _ ≤ ((minpoly ℚ β).map (algebraMap ℚ ℂ)).natDegree := card_roots' _
    _ = (minpoly ℚ β).natDegree := (minpoly.monic hβ.isIntegral.tower_top).natDegree_map _

/-- Every Salem number `β` satisfies `4 ≤ (minpoly ℤ β).natDegree`. -/
theorem IsSalem.four_le_natDegree_minpoly_int (hβ : β.IsSalem) :
    4 ≤ (minpoly ℤ β).natDegree := by
  simpa [hβ.isIntegral.natDegree_minpoly_rat_eq] using hβ.four_le_natDegree_minpoly

end Real

end SalemDegreeBound

section Kronecker

/-- **Kronecker's theorem via the house**: an algebraic integer `α` in a characteristic-zero field
`K` satisfies `TauCeti.house α ≤ 1` if and only if either `α = 0` or `α` has finite multiplicative
order (`IsOfFinOrder α`). -/
theorem IsIntegral.house_le_one_iff {K : Type*} [Field K] [CharZero K] {α : K}
    (hint : IsIntegral ℤ α) :
    TauCeti.house α ≤ 1 ↔ α = 0 ∨ IsOfFinOrder α := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h0 : α = 0
    · exact Or.inl h0
    · refine Or.inr (isOfFinOrder_iff_pow_eq_one.mpr ?_)
      exact (TauCeti.house_eq_one_iff hint).mp (le_antisymm h (TauCeti.one_le_house hint h0))
  · rintro (rfl | hfin)
    · simp
    · exact ((TauCeti.house_eq_one_iff hint).mpr (isOfFinOrder_iff_pow_eq_one.mp hfin)).le

/-- **Kronecker's closed-unit-disk characterization (over `ℚ`)**: an algebraic integer `α` in a
characteristic-zero field `K` has all complex Galois conjugates in the closed unit disk if and only
if `α = 0` or `α` has finite multiplicative order (`IsOfFinOrder α`). -/
theorem IsIntegral.forall_mem_rootSet_minpoly_norm_le_one_iff {K : Type*} [Field K]
    [CharZero K] {α : K} (hint : IsIntegral ℤ α) :
    (∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ‖γ‖ ≤ 1) ↔ α = 0 ∨ IsOfFinOrder α := by
  rw [← TauCeti.house_le_iff zero_le_one, hint.house_le_one_iff]

/-- **Kronecker's root-of-unity theorem**: if `α` is an algebraic integer in a characteristic-zero
field `K` such that every complex Galois conjugate `γ ∈ (minpoly ℚ α).rootSet ℂ` satisfies
`‖γ‖ ≤ 1`, then either `α = 0` or `α` has finite multiplicative order (`IsOfFinOrder α`). -/
theorem IsIntegral.eq_zero_or_isOfFinOrder_of_norm_rootSet_le_one {K : Type*} [Field K]
    [CharZero K] {α : K} (hint : IsIntegral ℤ α)
    (hroots : ∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ‖γ‖ ≤ 1) :
    α = 0 ∨ IsOfFinOrder α :=
  hint.forall_mem_rootSet_minpoly_norm_le_one_iff.mp hroots

/-- **Kronecker's closed-unit-disk characterization (over `ℤ`)**: an algebraic integer `α` in a
characteristic-zero field `K` has all complex roots of `minpoly ℤ α` in the closed unit disk if and
only if `α = 0` or `α` has finite multiplicative order (`IsOfFinOrder α`). -/
theorem IsIntegral.forall_mem_rootSet_minpoly_int_norm_le_one_iff {K : Type*} [Field K]
    [CharZero K] {α : K} (hint : IsIntegral ℤ α) :
    (∀ γ ∈ (minpoly ℤ α).rootSet ℂ, ‖γ‖ ≤ 1) ↔ α = 0 ∨ IsOfFinOrder α := by
  rw [← hint.rootSet_minpoly_rat_eq, hint.forall_mem_rootSet_minpoly_norm_le_one_iff]

private lemma norm_eq_one_of_mem_rootSet_of_isOfFinOrder {K : Type*} [Field K] [CharZero K]
    {α : K} (hfin : IsOfFinOrder α) {γ : ℂ} (hγ : γ ∈ (minpoly ℚ α).rootSet ℂ) : ‖γ‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hdvd : minpoly ℚ α ∣ X ^ n - 1 := minpoly.dvd ℚ α (by simp [hpow])
  have hγ_pow : γ ^ n = 1 := by
    simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero hdvd
      (aeval_eq_zero_of_mem_rootSet hγ)
  exact (pow_left_inj₀ (norm_nonneg γ) zero_le_one hn.ne').mp
    (by rw [← norm_pow, hγ_pow, norm_one, one_pow])

/-- **Kronecker's unit-circle characterization**: an algebraic integer `α` in a characteristic-zero
field `K` has all complex Galois conjugates on the unit circle `‖γ‖ = 1` if and only if `α` has
finite multiplicative order (`IsOfFinOrder α`). -/
theorem IsIntegral.forall_mem_rootSet_minpoly_norm_eq_one_iff {K : Type*} [Field K]
    [CharZero K] {α : K} (hint : IsIntegral ℤ α) :
    (∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ‖γ‖ = 1) ↔ IsOfFinOrder α := by
  refine ⟨fun hroots ↦ (hint.eq_zero_or_isOfFinOrder_of_norm_rootSet_le_one
    fun γ hγ ↦ (hroots γ hγ).le).resolve_left ?_,
    fun hfin _ hγ ↦ norm_eq_one_of_mem_rootSet_of_isOfFinOrder hfin hγ⟩
  rintro rfl
  have h0 : (0 : ℂ) ∈ (minpoly ℚ (0 : K)).rootSet ℂ := by
    rw [minpoly.zero, mem_rootSet_of_ne X_ne_zero, aeval_X]
  simpa using hroots 0 h0

/-- If `1 < ‖μ‖` and `‖μ‖ ^ n * ‖c‖ ≤ C` for all `n : ℕ`, then `c = 0`. -/
theorem Complex.eq_zero_of_one_lt_norm_of_pow_mul_norm_le {μ c : ℂ} (hμ : 1 < ‖μ‖) {C : ℝ}
    (hbound : ∀ n : ℕ, ‖μ‖ ^ n * ‖c‖ ≤ C) : c = 0 := by
  by_contra hc
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hδ : 0 < (‖μ‖ - 1) * ‖c‖ := mul_pos (sub_pos.mpr hμ) hc_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ((‖μ‖ - 1) * ‖c‖))
  have h1 : C < (n : ℝ) * ((‖μ‖ - 1) * ‖c‖) := (div_lt_iff₀ hδ).mp hn
  have h2 : (1 + (n : ℝ) * (‖μ‖ - 1)) * ‖c‖ ≤ ‖μ‖ ^ n * ‖c‖ :=
    mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow (by linarith) n) hc_pos.le
  linarith [hbound n]

/-- **Kronecker's bounded-power-orbit characterization**: an algebraic integer `α` in a
characteristic-zero field `K` has bounded forward power orbits for all complex Galois conjugates if
and only if `α = 0` or `IsOfFinOrder α`. -/
theorem IsIntegral.forall_mem_rootSet_minpoly_exists_pow_norm_le_iff {K : Type*} [Field K]
    [CharZero K] {α : K} (hint : IsIntegral ℤ α) :
    (∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ∃ B : ℝ, ∀ n : ℕ, ‖γ ^ n‖ ≤ B) ↔ α = 0 ∨ IsOfFinOrder α := by
  rw [← hint.forall_mem_rootSet_minpoly_norm_le_one_iff]
  refine ⟨fun h γ hγ ↦ ?_, fun h γ hγ ↦ ⟨1, fun n ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg γ) (h γ hγ)⟩⟩
  by_contra! hgt
  obtain ⟨B, hB⟩ := h γ hγ
  refine one_ne_zero (Complex.eq_zero_of_one_lt_norm_of_pow_mul_norm_le hgt (C := B) fun n ↦ ?_)
  rw [norm_one, mul_one, ← norm_pow]; exact hB n

/-- Bundled 4-way equivalence (`List.TFAE`) for Kronecker's theorem on an algebraic integer `α` in
a characteristic-zero field `K`, uniting conjugate modulus bounds `‖γ‖ ≤ 1`, `TauCeti.house α ≤ 1`,
bounded conjugate power orbits, and `α = 0 ∨ IsOfFinOrder α`. -/
theorem IsIntegral.tfae_forall_mem_rootSet_minpoly_norm_le_one {K : Type*} [Field K]
    [CharZero K] {α : K} (hint : IsIntegral ℤ α) :
    List.TFAE [∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ‖γ‖ ≤ 1,
      TauCeti.house α ≤ 1,
      ∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ∃ B : ℝ, ∀ n : ℕ, ‖γ ^ n‖ ≤ B,
      α = 0 ∨ IsOfFinOrder α] := by
  tfae_have 1 ↔ 4 := hint.forall_mem_rootSet_minpoly_norm_le_one_iff
  tfae_have 2 ↔ 4 := hint.house_le_one_iff
  tfae_have 3 ↔ 4 := hint.forall_mem_rootSet_minpoly_exists_pow_norm_le_iff
  tfae_finish

/-- The complex number `2 : ℂ` does not have finite multiplicative order. -/
theorem not_isOfFinOrder_two_complex : ¬ IsOfFinOrder (2 : ℂ) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have hnorm : ‖(2 : ℂ) ^ n‖ = 1 := by rw [hpow, norm_one]
  rw [norm_pow, Complex.norm_ofNat] at hnorm
  linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn.ne']

end Kronecker
