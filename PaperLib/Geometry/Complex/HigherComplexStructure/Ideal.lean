module

public import PaperLib.AlgebraicGeometry.HilbertScheme.PunctualPlane
public import Mathlib.Analysis.Complex.Basic

/-!
# Higher Beltrami Differentials, Cotangent Conjugation, and Ideal Reality Condition

This module formalizes higher Beltrami differentials, compatibility, antilinear cotangent
conjugation on `ℂ[p, p̄]`, and the direct-sum reality condition `I ⊔ conjIdeal I = maxIdealOrigin ℂ`
for generic zero-fiber ideals `AlgebraicGeometry.genericZeroFiberIdeal ℂ n μ`:

- `Complex.HigherBeltramiDiff`, `Complex.IsCompatibleBeltrami`: tuples `(μ_0, μ_1, …, μ_{n-1})`
  with `μ_0 = 0` and `|μ_1|^2 < 1`.
- `Complex.cotangentConj`, `Complex.conjIdeal`: the involutive ring automorphism of `ℂ[p, p̄]`
  conjugating complex scalars and swapping `p ↔ p̄`, and its action on ideals.
- `Complex.IsHigherComplexIdeal`,
  `Complex.genericZeroFiberIdeal_sup_conjIdeal_eq_maxIdealOrigin_iff`,
  `Complex.isHigherComplexIdeal_genericZeroFiberIdeal`: characterization of `I_μ + Ī_μ = (p, p̄)`
  via `|μ_1|^2 ≠ 1` for `n ≥ 2`.
- `Complex.exists_compatible_higherComplexStructure_two`,
  `Complex.not_isHigherComplexIdeal_genericZeroFiberIdeal_two_one`,
  `Complex.exists_incompatible_beltrami_two`: explicit order-`2` witnesses.
-/

public section

namespace Complex

open AlgebraicGeometry
open scoped BigOperators

/-! ### Higher Beltrami differentials and compatibility -/

/-- A tuple of higher Beltrami differentials `(μ_0, μ_1, …, μ_{n-1})` at a point, where `μ_0 = 0`
and `μ_k` (`1 ≤ k < n`) parameterizes the coefficient of `p^k` in the zero-fiber ideal
`⟨p^n, -p̄ + ∑_{k=1}^{n-1} μ_k p^k⟩`. -/
public abbrev HigherBeltramiDiff (n : ℕ) := Fin n → ℂ

/-- A tuple of higher Beltrami differentials `μ : Fin n → ℂ` is compatible if `μ 0 = 0` (when
`0 < n`) and the classical Beltrami coefficient `μ 1` satisfies `|μ 1|^2 < 1` (when `1 < n`). -/
def IsCompatibleBeltrami (n : ℕ) (μ : HigherBeltramiDiff n) : Prop :=
  (∀ h0 : 0 < n, μ ⟨0, h0⟩ = 0) ∧ (∀ h1 : 1 < n, Complex.normSq (μ ⟨1, h1⟩) < 1)

/-- Unfolding equation for `IsCompatibleBeltrami`. -/
theorem isCompatibleBeltrami_def (n : ℕ) (μ : HigherBeltramiDiff n) :
    IsCompatibleBeltrami n μ ↔
      (∀ h0 : 0 < n, μ ⟨0, h0⟩ = 0) ∧ (∀ h1 : 1 < n, Complex.normSq (μ ⟨1, h1⟩) < 1) :=
  Iff.rfl

/-- Characterization of `IsCompatibleBeltrami`. -/
@[simp]
theorem isCompatibleBeltrami_iff (n : ℕ) (μ : HigherBeltramiDiff n) :
    IsCompatibleBeltrami n μ ↔
      (∀ h0 : 0 < n, μ ⟨0, h0⟩ = 0) ∧ (∀ h1 : 1 < n, Complex.normSq (μ ⟨1, h1⟩) < 1) :=
  Iff.rfl

/-- The zeroth component of a compatible higher Beltrami differential vanishes. -/
theorem IsCompatibleBeltrami.zero_apply {n : ℕ} {μ : HigherBeltramiDiff n}
    (h : IsCompatibleBeltrami n μ) (h0 : 0 < n) : μ ⟨0, h0⟩ = 0 :=
  h.1 h0

/-- The classical Beltrami component `μ 1` of a compatible higher Beltrami differential has
squared modulus strictly less than `1`. -/
theorem IsCompatibleBeltrami.normSq_one_lt {n : ℕ} {μ : HigherBeltramiDiff n}
    (h : IsCompatibleBeltrami n μ) (h1 : 1 < n) : Complex.normSq (μ ⟨1, h1⟩) < 1 :=
  h.2 h1

/-- The classical Beltrami component `μ 1` of a compatible higher Beltrami differential has
norm strictly less than `1`. -/
theorem IsCompatibleBeltrami.norm_one_lt {n : ℕ} {μ : HigherBeltramiDiff n}
    (h : IsCompatibleBeltrami n μ) (h1 : 1 < n) : ‖μ ⟨1, h1⟩‖ < 1 := by
  have hsq : ‖μ ⟨1, h1⟩‖ ^ 2 < 1 ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using h.2 h1
  nlinarith [norm_nonneg (μ ⟨1, h1⟩)]

/-- The zero Beltrami tuple is compatible in every order `n`. -/
theorem isCompatibleBeltrami_zero (n : ℕ) : IsCompatibleBeltrami n 0 := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
  simp

/-! ### Antilinear cotangent conjugation and ideal reality condition -/

private theorem cotangentConj_involutive (P : PlanePoly ℂ) :
    (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1))
      (MvPolynomial.map (starRingEnd ℂ)
        ((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1))
          (MvPolynomial.map (starRingEnd ℂ) P))) = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.monomial_eq]
    simp only [map_mul, MvPolynomial.map_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      Finsupp.prod, map_prod, map_pow, MvPolynomial.map_X, MvPolynomial.rename_X,
      Equiv.swap_apply_self, starRingEnd_apply, star_star]
  | add P Q ihP ihQ =>
    rw [map_add, map_add, map_add, map_add, ihP, ihQ]

/-- Complex conjugation on the complexified cotangent polynomial algebra `ℂ[p, p̄]`, acting
antilinearly on scalars (`c ↦ star c`) and exchanging `p ↔ p̄`. -/
@[expose] noncomputable def cotangentConj : PlanePoly ℂ ≃+* PlanePoly ℂ :=
  let hom : PlanePoly ℂ →+* PlanePoly ℂ :=
    (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp
      (MvPolynomial.map (starRingEnd ℂ))
  { toFun := hom
    invFun := hom
    left_inv := by exact cotangentConj_involutive
    right_inv := by exact cotangentConj_involutive
    map_add' := hom.map_add
    map_mul' := hom.map_mul }

/-- Unfolding equation for `cotangentConj`. -/
theorem cotangentConj_def (P : PlanePoly ℂ) :
    cotangentConj P =
      MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
        (MvPolynomial.map (starRingEnd ℂ) P) :=
  rfl

/-- `cotangentConj` conjugates scalar constants. -/
@[simp]
theorem cotangentConj_C (c : ℂ) :
    cotangentConj (MvPolynomial.C c) = MvPolynomial.C (star c) := by
  simp [cotangentConj_def]

/-- `cotangentConj` maps `p = planeX ℂ` to `p̄ = planeY ℂ`. -/
@[simp]
theorem cotangentConj_planeX : cotangentConj (planeX ℂ) = planeY ℂ := by
  rw [cotangentConj_def, planeX_def, planeY_def]
  simp

/-- `cotangentConj` maps `p̄ = planeY ℂ` to `p = planeX ℂ`. -/
@[simp]
theorem cotangentConj_planeY : cotangentConj (planeY ℂ) = planeX ℂ := by
  rw [cotangentConj_def, planeX_def, planeY_def]
  simp

/-- `cotangentConj` is self-inverse. -/
@[simp]
theorem cotangentConj_symm : cotangentConj.symm = cotangentConj := by
  ext P
  rfl

/-- Applying `cotangentConj` twice yields the identity. -/
@[simp]
theorem cotangentConj_cotangentConj (P : PlanePoly ℂ) :
    cotangentConj (cotangentConj P) = P :=
  cotangentConj_involutive P

/-- The conjugate ideal `Ī` of an ideal `I ⊆ ℂ[p, p̄]` under `cotangentConj`. -/
noncomputable def conjIdeal (I : Ideal (PlanePoly ℂ)) : Ideal (PlanePoly ℂ) :=
  Ideal.map cotangentConj I

/-- Unfolding equation for `conjIdeal`. -/
theorem conjIdeal_def (I : Ideal (PlanePoly ℂ)) :
    conjIdeal I = Ideal.map cotangentConj I := by
  unfold conjIdeal; rfl

/-- Membership characterization for `conjIdeal`. -/
@[simp]
theorem mem_conjIdeal_iff (I : Ideal (PlanePoly ℂ)) (P : PlanePoly ℂ) :
    P ∈ conjIdeal I ↔ cotangentConj P ∈ I := by
  rw [conjIdeal_def]
  constructor
  · intro h
    rw [Ideal.mem_map_iff_of_surjective cotangentConj cotangentConj.surjective] at h
    rcases h with ⟨Q, hQ, rfl⟩
    simpa using hQ
  · intro h
    rw [Ideal.mem_map_iff_of_surjective cotangentConj cotangentConj.surjective]
    exact ⟨cotangentConj P, h, cotangentConj_cotangentConj P⟩

/-- Conjugating an ideal twice recovers the original ideal. -/
@[simp]
theorem conjIdeal_conjIdeal (I : Ideal (PlanePoly ℂ)) :
    conjIdeal (conjIdeal I) = I := by
  ext P
  simp

/-- The maximal ideal `(p, p̄)` at the origin is self-conjugate. -/
@[simp]
theorem conjIdeal_maxIdealOrigin :
    conjIdeal (maxIdealOrigin ℂ) = maxIdealOrigin ℂ := by
  rw [conjIdeal_def, maxIdealOrigin_def, Ideal.map_span]
  congr 1
  ext P
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨planeY ℂ, Or.inr rfl, cotangentConj_planeY⟩
    · exact ⟨planeX ℂ, Or.inl rfl, cotangentConj_planeX⟩

/-- Explicit generators for the conjugate of a generic zero-fiber ideal:
`conjIdeal ⟨p^n, -p̄ + ∑_{i > 0} μ_i p^i⟩ = ⟨p̄^n, -p + ∑_{i > 0} μ̄_i p̄^i⟩`. -/
theorem conjIdeal_genericZeroFiberIdeal (n : ℕ) (μ : HigherBeltramiDiff n) :
    conjIdeal (genericZeroFiberIdeal ℂ n μ) =
      Ideal.span
        {planeY ℂ ^ n,
         -planeX ℂ +
           ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (star (μ i)) * planeY ℂ ^ i.1 else 0} := by
  rw [conjIdeal_def, genericZeroFiberIdeal_def, Ideal.map_span]
  congr 1
  have h1 : cotangentConj (planeX ℂ ^ n) = planeY ℂ ^ n := by simp
  have h2 :
      cotangentConj (-planeY ℂ +
          ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0) =
        -planeX ℂ +
          ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (star (μ i)) * planeY ℂ ^ i.1 else 0 := by
    rw [map_add, map_neg, cotangentConj_planeY, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  ext P
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, rfl | rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨planeX ℂ ^ n, Or.inl rfl, h1⟩
    · exact ⟨-planeY ℂ +
        ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0,
        Or.inr rfl, h2⟩

/-- Pointwise higher complex structure ideal of order `n`: an ideal `I ∈ Hilb^n_0(ℂ^2)`
satisfying the direct-sum reality condition `I + Ī = (p, p̄)`. -/
def IsHigherComplexIdeal (n : ℕ) (I : Ideal (PlanePoly ℂ)) : Prop :=
  IsPunctualPlaneIdeal ℂ n I ∧ IsSupportedAtOrigin ℂ I ∧ I ⊔ conjIdeal I = maxIdealOrigin ℂ

/-- Unfolding equation for `IsHigherComplexIdeal`. -/
theorem isHigherComplexIdeal_def (n : ℕ) (I : Ideal (PlanePoly ℂ)) :
    IsHigherComplexIdeal n I ↔
      IsPunctualPlaneIdeal ℂ n I ∧ IsSupportedAtOrigin ℂ I ∧
        I ⊔ conjIdeal I = maxIdealOrigin ℂ :=
  Iff.rfl

/-- Characterization of `IsHigherComplexIdeal`. -/
@[simp]
theorem isHigherComplexIdeal_iff (n : ℕ) (I : Ideal (PlanePoly ℂ)) :
    IsHigherComplexIdeal n I ↔
      IsPunctualPlaneIdeal ℂ n I ∧ IsSupportedAtOrigin ℂ I ∧
        I ⊔ conjIdeal I = maxIdealOrigin ℂ :=
  Iff.rfl

/-- Every generic zero-fiber ideal `I_μ` of order `n ≥ 1` satisfies `I_μ + Ī_μ ≤ (p, p̄)`. -/
theorem genericZeroFiberIdeal_sup_conjIdeal_le_maxIdealOrigin
    {n : ℕ} (hn : 1 ≤ n) (μ : HigherBeltramiDiff n) :
    genericZeroFiberIdeal ℂ n μ ⊔ conjIdeal (genericZeroFiberIdeal ℂ n μ) ≤
      maxIdealOrigin ℂ := by
  have hle : genericZeroFiberIdeal ℂ n μ ≤ maxIdealOrigin ℂ := by
    rw [genericZeroFiberIdeal_def, Ideal.span_le]
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · rw [SetLike.mem_coe, mem_maxIdealOrigin_iff, map_pow, planeX_def,
        MvPolynomial.constantCoeff_X, zero_pow (Nat.ne_of_gt hn)]
    · rw [SetLike.mem_coe, mem_maxIdealOrigin_iff, map_add, map_neg, planeY_def,
        MvPolynomial.constantCoeff_X, neg_zero, zero_add, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · rw [map_mul, map_pow, planeX_def, MvPolynomial.constantCoeff_X,
          zero_pow (Nat.ne_of_gt hi), mul_zero]
      · simp
  refine sup_le hle ?_
  intro P hP
  rw [mem_conjIdeal_iff] at hP
  have hP' := hle hP
  rw [← conjIdeal_maxIdealOrigin, mem_conjIdeal_iff]
  simpa using hP'

private theorem maxIdealOrigin_pow_two_mul_le_span_pows (n : ℕ) :
    (maxIdealOrigin ℂ) ^ (2 * n) ≤ Ideal.span {planeX ℂ ^ n, planeY ℂ ^ n} := by
  rcases n with _ | d
  · simp
  · have hmem : ∀ m : Fin 2 →₀ ℕ, (2 * (d + 1) ≤ m 0 + m 1) →
        (MvPolynomial.monomial m (1 : ℂ)) ∈
          Ideal.span {planeX ℂ ^ (d + 1), planeY ℂ ^ (d + 1)} := by
      intro m hm
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_two]
      by_cases h0 : d + 1 ≤ m 0
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h0
        have hpow : MvPolynomial.X 0 ^ m 0 = planeX ℂ ^ (d + 1) * planeX ℂ ^ r := by
          rw [hr, pow_add, planeX_def]
        rw [hpow, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · have h1 : d + 1 ≤ m 1 := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
        have hpow : MvPolynomial.X 1 ^ m 1 = planeY ℂ ^ (d + 1) * planeY ℂ ^ r := by
          rw [hr, pow_add, planeY_def]
        rw [hpow, mul_left_comm]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hpow_le : ∀ k : ℕ, ∀ P ∈ (maxIdealOrigin ℂ) ^ k,
        ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < k → P.coeff m = 0 := by
      intro k
      induction k with
      | zero =>
        intro P _ m hm
        omega
      | succ k ih =>
        rw [pow_succ]
        intro P hP
        refine Submodule.mul_induction_on hP ?_ ?_
        · intro Q hQ R hR m hm
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          rw [Finset.mem_antidiagonal] at huv
          by_cases hR0 : uv.2 0 + uv.2 1 < 1
          · have hu0 : uv.2 0 = 0 := by omega
            have hu1 : uv.2 1 = 0 := by omega
            have hu : uv.2 = 0 := by
              ext j; fin_cases j <;> simp [hu0, hu1]
            have hR0' : MvPolynomial.constantCoeff R = 0 :=
              (mem_maxIdealOrigin_iff ℂ R).mp hR
            rw [hu, ← MvPolynomial.constantCoeff_eq, hR0', mul_zero]
          · have hQ0 : uv.1 0 + uv.1 1 < k := by
              have hsum : uv.1 0 + uv.1 1 + (uv.2 0 + uv.2 1) = m 0 + m 1 := by
                rw [← huv]; simp; omega
              omega
            rw [ih Q hQ uv.1 hQ0, zero_mul]
        · intro P₁ P₂ ih₁ ih₂ m hm
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁ m hm, ih₂ m hm, add_zero]
    intro P hP
    rw [P.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hge : 2 * (d + 1) ≤ m 0 + m 1 := by
      by_contra hlt
      push Not at hlt
      exact MvPolynomial.mem_support_iff.mp hm (hpow_le _ P hP m hlt)
    have hmon : MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (hmem m hge)

/-- Reality condition equivalence: for `n ≥ 2`, the sum `I_μ + Ī_μ` equals the maximal ideal
`(p, p̄)` if and only if `|μ_1|^2 ≠ 1`. -/
theorem genericZeroFiberIdeal_sup_conjIdeal_eq_maxIdealOrigin_iff
    {n : ℕ} (hn : 2 ≤ n) (μ : HigherBeltramiDiff n) :
    genericZeroFiberIdeal ℂ n μ ⊔ conjIdeal (genericZeroFiberIdeal ℂ n μ) =
      maxIdealOrigin ℂ ↔
      Complex.normSq (μ ⟨1, by omega⟩) ≠ 1 := by
  set I := genericZeroFiberIdeal ℂ n μ
  set J := I ⊔ conjIdeal I
  set u : ℂ := μ ⟨1, by omega⟩
  constructor
  · intro heq hnorm1
    let constCoeffLinear : PlanePoly ℂ →ₗ[ℂ] ℂ :=
      { toFun := MvPolynomial.constantCoeff
        map_add' := map_add _
        map_smul' := fun c P ↦ by simp }
    let ell : PlanePoly ℂ →ₗ[ℂ] ℂ :=
      constCoeffLinear.comp
        ((MvPolynomial.pderiv (R := ℂ) (0 : Fin 2)).toLinearMap +
          u • (MvPolynomial.pderiv (R := ℂ) (1 : Fin 2)).toLinearMap)
    have hell_X : ell (planeX ℂ) = 1 := by
      simp [ell, constCoeffLinear, planeX_def]
    have hell_Y : ell (planeY ℂ) = u := by
      simp [ell, constCoeffLinear, planeY_def]
    have hell_mul : ∀ Q R : PlanePoly ℂ,
        ell (Q * R) = MvPolynomial.constantCoeff Q * ell R +
          ell Q * MvPolynomial.constantCoeff R := by
      intro Q R
      dsimp [ell, constCoeffLinear]
      simp only [Derivation.leibniz, map_add, map_mul, MvPolynomial.constantCoeff_smul,
        smul_eq_mul]
      ring
    have hell_X_pow : ∀ k : ℕ, 2 ≤ k → ell (planeX ℂ ^ k) = 0 := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_add, pow_two, hell_mul, hell_mul, planeX_def,
        MvPolynomial.constantCoeff_X]
      simp
    have hell_Y_pow : ∀ k : ℕ, 2 ≤ k → ell (planeY ℂ ^ k) = 0 := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_add, pow_two, hell_mul, hell_mul, planeY_def,
        MvPolynomial.constantCoeff_X]
      simp
    have hell_I : ∀ P ∈ I, ell P = 0 := by
      intro P hP
      change P ∈ genericZeroFiberIdeal ℂ n μ at hP
      rw [genericZeroFiberIdeal_def] at hP
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun Q a ha_mem ha ↦ ?_) hP
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact hell_X_pow n hn
        · rw [map_add, map_neg, hell_Y, map_sum]
          have hsplit :
              (∑ i : Fin n, ell (if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0)) =
                ell (MvPolynomial.C (μ ⟨1, by omega⟩) * planeX ℂ ^ 1) := by
            rw [Finset.sum_eq_single ⟨1, by omega⟩]
            · simp
            · intro i _ hi
              split_ifs with hipos
              · have hi2 : 2 ≤ i.1 := by
                  have hne1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
                  omega
                rw [← MvPolynomial.smul_eq_C_mul, map_smul, hell_X_pow i.1 hi2, smul_zero]
              · simp
            · intro h
              exact absurd (Finset.mem_univ _) h
          rw [hsplit, pow_one, ← MvPolynomial.smul_eq_C_mul, map_smul, hell_X, smul_eq_mul,
            mul_one, neg_add_cancel]
      · rw [smul_eq_mul, hell_mul, ha, mul_zero, zero_add]
        have ha0 : MvPolynomial.constantCoeff a = 0 := by
          rw [← mem_maxIdealOrigin_iff]
          apply genericZeroFiberIdeal_sup_conjIdeal_le_maxIdealOrigin (by omega : 1 ≤ n) μ
          apply Ideal.mem_sup_left
          rw [genericZeroFiberIdeal_def]
          exact ha_mem
        simp [ha0]
    have hell_conjI : ∀ P ∈ conjIdeal I, ell P = 0 := by
      intro P hP
      rw [mem_conjIdeal_iff] at hP
      have hP' : cotangentConj P ∈ genericZeroFiberIdeal ℂ n μ := hP
      rw [genericZeroFiberIdeal_def] at hP'
      have hconj_eq : P = cotangentConj (cotangentConj P) := (cotangentConj_cotangentConj P).symm
      rw [hconj_eq]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
        (fun Q a ha_mem ha ↦ ?_) hP'
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · rw [map_pow, cotangentConj_planeX]
          exact hell_Y_pow n hn
        · rw [map_add, map_neg, cotangentConj_planeY, map_add, map_neg, hell_X, map_sum, map_sum]
          have hsplit :
              (∑ i : Fin n, ell (cotangentConj
                (if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0))) =
                ell (cotangentConj (MvPolynomial.C (μ ⟨1, by omega⟩) * planeX ℂ ^ 1)) := by
            rw [Finset.sum_eq_single ⟨1, by omega⟩]
            · simp
            · intro i _ hi
              split_ifs with hipos
              · have hi2 : 2 ≤ i.1 := by
                  have hne1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
                  omega
                rw [map_mul, cotangentConj_C, map_pow, cotangentConj_planeX,
                  ← MvPolynomial.smul_eq_C_mul, map_smul, hell_Y_pow i.1 hi2, smul_zero]
              · simp
            · intro h
              exact absurd (Finset.mem_univ _) h
          rw [hsplit, map_mul, cotangentConj_C, pow_one, cotangentConj_planeX,
            ← MvPolynomial.smul_eq_C_mul, map_smul, hell_Y, smul_eq_mul]
          have hnormC : (star u * u : ℂ) = (Complex.normSq u : ℂ) := by
            rw [mul_comm]
            exact Complex.mul_conj u
          rw [hnormC, hnorm1, Complex.ofReal_one, neg_add_cancel]
      · rw [smul_eq_mul, map_mul, hell_mul, ha, mul_zero, zero_add]
        have ha0 : MvPolynomial.constantCoeff (cotangentConj a) = 0 := by
          rw [← mem_maxIdealOrigin_iff]
          apply genericZeroFiberIdeal_sup_conjIdeal_le_maxIdealOrigin (by omega : 1 ≤ n) μ
          apply Ideal.mem_sup_right
          rw [mem_conjIdeal_iff, cotangentConj_cotangentConj]
          change a ∈ genericZeroFiberIdeal ℂ n μ
          rw [genericZeroFiberIdeal_def]
          exact ha_mem
        simp [ha0]
    have hX_mem : planeX ℂ ∈ J := by
      rw [heq]
      exact planeX_mem_maxIdealOrigin ℂ
    have hell_X0 : ell (planeX ℂ) = 0 := by
      rw [Submodule.mem_sup] at hX_mem
      rcases hX_mem with ⟨a, ha, b, hb, hab⟩
      rw [← hab, map_add, hell_I a ha, hell_conjI b hb, add_zero]
    rw [hell_X] at hell_X0
    exact one_ne_zero hell_X0
  · intro hnorm_ne
    apply le_antisymm
      (genericZeroFiberIdeal_sup_conjIdeal_le_maxIdealOrigin (by omega : 1 ≤ n) μ)
    let K : Ideal (PlanePoly ℂ) := J ⊔ (maxIdealOrigin ℂ) ^ 2
    have hpow_m2 : ∀ k : ℕ, 2 ≤ k → planeX ℂ ^ k ∈ (maxIdealOrigin ℂ) ^ 2 := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_add, pow_two (planeX ℂ), pow_succ, pow_succ, pow_zero, one_mul]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (planeX_mem_maxIdealOrigin ℂ) (planeX_mem_maxIdealOrigin ℂ))
    have hpow_ym2 : ∀ k : ℕ, 2 ≤ k → planeY ℂ ^ k ∈ (maxIdealOrigin ℂ) ^ 2 := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_add, pow_two (planeY ℂ), pow_succ, pow_succ, pow_zero, one_mul]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (planeY_mem_maxIdealOrigin ℂ) (planeY_mem_maxIdealOrigin ℂ))
    have hg1_mem : -planeY ℂ + MvPolynomial.C u * planeX ℂ ∈ K := by
      have hgen : -planeY ℂ +
          ∑ i : Fin n, (if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0) ∈ K := by
        apply Ideal.mem_sup_left
        apply Ideal.mem_sup_left
        change _ ∈ genericZeroFiberIdeal ℂ n μ
        rw [genericZeroFiberIdeal_def]
        exact Ideal.subset_span (by simp)
      have htail :
          (∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0) -
            MvPolynomial.C u * planeX ℂ ∈ K := by
        apply Ideal.mem_sup_right
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin n))]
        simp only [Nat.zero_lt_one, ↓reduceIte, pow_one, add_sub_cancel_left, u]
        refine Ideal.sum_mem _ fun i hi ↦ ?_
        split_ifs with hipos
        · have hi2 : 2 ≤ i.1 := by
            have hne1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            omega
          exact Ideal.mul_mem_left _ _ (hpow_m2 i.1 hi2)
        · exact Ideal.zero_mem _
      have heq1 : -planeY ℂ + MvPolynomial.C u * planeX ℂ =
          (-planeY ℂ +
            ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0) -
          ((∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (μ i) * planeX ℂ ^ i.1 else 0) -
            MvPolynomial.C u * planeX ℂ) := by ring
      rw [heq1]
      exact K.sub_mem hgen htail
    have hg2_mem : -planeX ℂ + MvPolynomial.C (star u) * planeY ℂ ∈ K := by
      have hgen : -planeX ℂ +
          ∑ i : Fin n,
            (if 0 < i.1 then MvPolynomial.C (star (μ i)) * planeY ℂ ^ i.1 else 0) ∈ K := by
        apply Ideal.mem_sup_left
        apply Ideal.mem_sup_right
        rw [conjIdeal_genericZeroFiberIdeal]
        exact Ideal.subset_span (by simp)
      have htail :
          (∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (star (μ i)) * planeY ℂ ^ i.1 else 0) -
            MvPolynomial.C (star u) * planeY ℂ ∈ K := by
        apply Ideal.mem_sup_right
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin n))]
        simp only [Nat.zero_lt_one, ↓reduceIte, pow_one, add_sub_cancel_left, u]
        refine Ideal.sum_mem _ fun i hi ↦ ?_
        split_ifs with hipos
        · have hi2 : 2 ≤ i.1 := by
            have hne1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            omega
          exact Ideal.mul_mem_left _ _ (hpow_ym2 i.1 hi2)
        · exact Ideal.zero_mem _
      have heq2 : -planeX ℂ + MvPolynomial.C (star u) * planeY ℂ =
          (-planeX ℂ +
            ∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (star (μ i)) * planeY ℂ ^ i.1 else 0) -
          ((∑ i : Fin n, if 0 < i.1 then MvPolynomial.C (star (μ i)) * planeY ℂ ^ i.1 else 0) -
            MvPolynomial.C (star u) * planeY ℂ) := by ring
      rw [heq2]
      exact K.sub_mem hgen htail
    have hcomb : MvPolynomial.C (star u * u - 1) * planeX ℂ ∈ K := by
      have hlin : MvPolynomial.C (star u * u - 1) * planeX ℂ =
          MvPolynomial.C (star u) * (-planeY ℂ + MvPolynomial.C u * planeX ℂ) +
            (-planeX ℂ + MvPolynomial.C (star u) * planeY ℂ) := by
        rw [map_sub, map_mul, map_one]
        ring
      rw [hlin]
      exact K.add_mem (K.mul_mem_left _ hg1_mem) hg2_mem
    have hcoeff_ne : star u * u - 1 ≠ 0 := by
      intro h0
      have h1 : (Complex.normSq u : ℂ) = 1 := by
        rw [← Complex.mul_conj u, mul_comm]
        exact sub_eq_zero.mp h0
      exact hnorm_ne (Complex.ofReal_injective h1)
    have hX_K : planeX ℂ ∈ K := by
      have hmul := K.mul_mem_left (MvPolynomial.C (star u * u - 1)⁻¹) hcomb
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoeff_ne, map_one, one_mul] at hmul
    have hY_K : planeY ℂ ∈ K := by
      have hy_eq : planeY ℂ =
          MvPolynomial.C u * planeX ℂ - (-planeY ℂ + MvPolynomial.C u * planeX ℂ) := by ring
      rw [hy_eq]
      exact K.sub_mem (K.mul_mem_left _ hX_K) hg1_mem
    have hm_le_K : maxIdealOrigin ℂ ≤ K := by
      rw [maxIdealOrigin_def, Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact hX_K
      · exact hY_K
    have hm_le_pow : ∀ k : ℕ, maxIdealOrigin ℂ ≤ J ⊔ (maxIdealOrigin ℂ) ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        refine ih.trans (sup_le le_sup_left ?_)
        calc
          (maxIdealOrigin ℂ) ^ (k + 1) =
              (maxIdealOrigin ℂ) ^ k * maxIdealOrigin ℂ := pow_succ _ _
          _ ≤ (maxIdealOrigin ℂ) ^ k * (J ⊔ (maxIdealOrigin ℂ) ^ 2) :=
              Ideal.mul_mono_right hm_le_K
          _ = (maxIdealOrigin ℂ) ^ k * J ⊔ (maxIdealOrigin ℂ) ^ k * (maxIdealOrigin ℂ) ^ 2 :=
              Ideal.mul_sup _ _ _
          _ ≤ J ⊔ (maxIdealOrigin ℂ) ^ (k + 2) := by
              refine sup_le ?_ ?_
              · intro x hx
                apply Ideal.mem_sup_left
                refine Submodule.mul_induction_on hx ?_ ?_
                · intro a _ b hb
                  exact J.mul_mem_left a hb
                · intro a b ha hb
                  exact J.add_mem ha hb
              · rw [← pow_add]
                exact le_sup_right
    have hspan_le_J : Ideal.span {planeX ℂ ^ n, planeY ℂ ^ n} ≤ J := by
      rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · apply Ideal.mem_sup_left
        change planeX ℂ ^ n ∈ genericZeroFiberIdeal ℂ n μ
        rw [genericZeroFiberIdeal_def]
        exact Ideal.subset_span (by simp)
      · apply Ideal.mem_sup_right
        rw [conjIdeal_genericZeroFiberIdeal]
        exact Ideal.subset_span (by simp)
    calc
      maxIdealOrigin ℂ ≤ J ⊔ (maxIdealOrigin ℂ) ^ (2 * n - 1 + 1) := hm_le_pow (2 * n - 1)
      _ = J ⊔ (maxIdealOrigin ℂ) ^ (2 * n) := by congr 2; omega
      _ ≤ J ⊔ Ideal.span {planeX ℂ ^ n, planeY ℂ ^ n} :=
          sup_le le_sup_left ((maxIdealOrigin_pow_two_mul_le_span_pows n).trans le_sup_right)
      _ ≤ J := sup_le le_rfl hspan_le_J

/-- Every compatible higher Beltrami differential `μ` of order `n ≥ 2` defines a pointwise
higher complex structure ideal `genericZeroFiberIdeal ℂ n μ`. -/
theorem isHigherComplexIdeal_genericZeroFiberIdeal
    {n : ℕ} (hn : 2 ≤ n) {μ : HigherBeltramiDiff n} (hμ : IsCompatibleBeltrami n μ) :
    IsHigherComplexIdeal n (genericZeroFiberIdeal ℂ n μ) := by
  refine ⟨isPunctualPlaneIdeal_genericZeroFiberIdeal ℂ n μ,
    isSupportedAtOrigin_genericZeroFiberIdeal ℂ n μ, ?_⟩
  rw [genericZeroFiberIdeal_sup_conjIdeal_eq_maxIdealOrigin_iff hn μ]
  exact ne_of_lt (hμ.normSq_one_lt (by omega))

/-! ### Positive and negative non-vacuity witnesses -/

/-- Positive 0-axiom witness: for `n = 2`, the tuple `μ = ![0, (1 / 2 : ℂ)]` is compatible and
generates a genuine pointwise higher complex structure ideal `genericZeroFiberIdeal ℂ 2 μ`. -/
theorem exists_compatible_higherComplexStructure_two :
    ∃ μ : HigherBeltramiDiff 2,
      IsCompatibleBeltrami 2 μ ∧ IsHigherComplexIdeal 2 (genericZeroFiberIdeal ℂ 2 μ) := by
  refine ⟨![0, (1 / 2 : ℂ)], ?_, ?_⟩
  · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have : (⟨0, h0⟩ : Fin 2) = 0 := rfl
      simp [this]
    · have : (⟨1, h1⟩ : Fin 2) = 1 := rfl
      rw [this]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_div, map_inv₀,
        Complex.normSq_ofNat]
      norm_num
  · refine isHigherComplexIdeal_genericZeroFiberIdeal (le_refl 2) ?_
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have : (⟨0, h0⟩ : Fin 2) = 0 := rfl
      simp [this]
    · have : (⟨1, h1⟩ : Fin 2) = 1 := rfl
      rw [this]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_div, map_inv₀,
        Complex.normSq_ofNat]
      norm_num

/-- Negative 0-axiom sharpness witness: the unimodular Beltrami differential `![0, 1]` fails
both compatibility (`|μ_1|^2 < 1`) and the direct-sum reality condition `I + Ī = (p, p̄)`. -/
theorem not_isHigherComplexIdeal_genericZeroFiberIdeal_two_one :
    ¬ IsCompatibleBeltrami 2 (![0, 1] : HigherBeltramiDiff 2) ∧
      ¬ IsHigherComplexIdeal 2 (genericZeroFiberIdeal ℂ 2 ![0, 1]) := by
  constructor
  · intro h
    have hlt := h.normSq_one_lt (by decide : 1 < 2)
    simp at hlt
  · intro h
    rw [isHigherComplexIdeal_iff,
      genericZeroFiberIdeal_sup_conjIdeal_eq_maxIdealOrigin_iff (le_refl 2)] at h
    exact h.2.2 (by simp)

/-- Existential negative sharpness witness in order `n = 2`. -/
theorem exists_incompatible_beltrami_two :
    ∃ μ : HigherBeltramiDiff 2,
      ¬ IsCompatibleBeltrami 2 μ ∧ ¬ IsHigherComplexIdeal 2 (genericZeroFiberIdeal ℂ 2 μ) :=
  ⟨![0, 1], not_isHigherComplexIdeal_genericZeroFiberIdeal_two_one⟩

end Complex
