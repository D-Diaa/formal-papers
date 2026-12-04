module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Partial Traces and Local Conditional Expectations on Quasi-Local Spin Algebras

This module defines the normalized partial trace `CStarAlgebra.matrixPartialTrace` on finite-subset
spin matrix algebras and extends it via discrete Weyl-unitary twirling to the norm-one conditional
expectation `CStarAlgebra.spinFinsetExpectation` onto each local $*$-subalgebra
`CStarAlgebra.localSubalgebra d (J : Set Γ)` of `CStarAlgebra.QuasiLocalSiteAlgebra d`.

## Main declarations

- `CStarAlgebra.matrixPartialTrace`: normalized partial trace between finite-subset matrix algebras
  for `J₁ ⊆ J₂`, together with contractive, positivity, $*$-preserving, bimodule, and normalized
  trace compatibility properties.
- `CStarAlgebra.spinFinsetExpectation`: continuous linear conditional expectation
  `QuasiLocalSiteAlgebra d →L[ℂ] QuasiLocalSiteAlgebra d` onto `localSubalgebra d (J : Set Γ)`.
- `CStarAlgebra.isConditionalExpectation_localSubalgebra_spinFinsetExpectation`: conditional
  expectation characterization in the sense of `StarSubalgebra.IsConditionalExpectation`.
- `CStarAlgebra.norm_spinFinsetExpectation_sub_le`,
  `CStarAlgebra.spinFinsetExpectation_eq_self_of_commute`: quantitative Weyl-averaging commutator
  bound and fixed-point characterization for operators commuting with the complement `(J : Set Γ)ᶜ`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open scoped ComplexOrder Matrix TensorProduct

namespace CStarAlgebra

section PartialTraceAndExpectation

variable {Γ : Type*} (d : Γ → ℕ+)

private instance instNonemptySpinConfig (J : Finset Γ) : Nonempty (SpinConfig d J) :=
  ⟨fun i ↦ ⟨0, (d i).pos⟩⟩

private instance instNonemptySpinConfigRest [DecidableEq Γ] (J₁ J₂ : Finset Γ) :
    Nonempty (SpinConfigRest d J₁ J₂) :=
  ⟨fun j ↦ ⟨0, (d j).pos⟩⟩

private noncomputable def weylPhase (D k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (D : ℂ))

private noncomputable def weylUnitary (D : ℕ) (a b : Fin D) :
    CStarMatrix (Fin D) (Fin D) ℂ :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if i = j + a then weylPhase D (b.1 * j.1) else 0

private lemma weylUnitary_apply (D : ℕ) (a b i j : Fin D) :
    weylUnitary D a b i j = if i = j + a then weylPhase D (b.1 * j.1) else 0 := rfl

private lemma star_weylPhase (D k : ℕ) : star (weylPhase D k) * weylPhase D k = 1 := by
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (D : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnorm : ‖weylPhase D k‖ = 1 := by
    dsimp [weylPhase]; rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num

private lemma weylUnitary_mem_unitary (D : ℕ) [NeZero D] (a b : Fin D) :
    weylUnitary D a b ∈ unitary (CStarMatrix (Fin D) (Fin D) ℂ) := by
  rw [Unitary.mem_iff]
  refine ⟨CStarMatrix.ext fun j₁ j₂ ↦ ?_, CStarMatrix.ext fun i₁ i₂ ↦ ?_⟩
  · rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
    simp_rw [CStarMatrix.star_apply, weylUnitary_apply]
    rw [Finset.sum_eq_single (j₁ + a)]
    · by_cases h : j₁ = j₂
      · subst h; simp only [↓reduceIte]; exact star_weylPhase D (b.1 * j₁.1)
      · have hne : ¬ (j₁ + a = j₂ + a) := fun heq ↦ h (add_right_cancel heq)
        simp only [h, ↓reduceIte, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), mul_zero]
    · intro i _ hi
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hi), star_zero, zero_mul]
    · simp
  · rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
    simp_rw [CStarMatrix.star_apply, weylUnitary_apply]
    rw [Finset.sum_eq_single (i₁ - a)]
    · have hsum : i₁ = i₁ - a + a := (sub_add_cancel i₁ a).symm
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hsum hne)]
      by_cases h : i₁ = i₂
      · subst h
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hsum hne),
          ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), mul_comm]
        exact star_weylPhase D (b.1 * (i₁ - a).1)
      · have hne : ¬ (i₂ = i₁ - a + a) := by rw [sub_add_cancel]; exact Ne.symm h
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne),
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), star_zero, mul_zero]
    · intro j _ hj
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (eq_sub_of_add_eq heq.symm) hj), zero_mul]
    · simp

private lemma sum_weyl_phase (D : ℕ) [NeZero D] (j₁ j₂ : Fin D) :
    (∑ b : Fin D, weylPhase D (b.1 * j₁.1) * star (weylPhase D (b.1 * j₂.1))) =
      if j₁ = j₂ then (D : ℂ) else 0 := by
  let ζ : ℂ := weylPhase D 1
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hζD : ζ ^ D = 1 := by
    dsimp [ζ, weylPhase]; rw [← Complex.exp_nat_mul]
    have harg : (D : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (D : ℂ)) =
        2 * Real.pi * Complex.I := by
      rw [Nat.cast_one]; field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_eq (b : Fin D) :
      weylPhase D (b.1 * j₁.1) * star (weylPhase D (b.1 * j₂.1)) =
        (ζ ^ j₁.1 * (starRingEnd ℂ ζ) ^ j₂.1) ^ b.1 := by
    have hpow (j : ℕ) : weylPhase D (b.1 * j) = (ζ ^ j) ^ b.1 := by
      dsimp [ζ, weylPhase]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow j₁.1, hpow j₂.1, Complex.star_def, map_pow, map_pow, ← mul_pow]
  simp_rw [hω_eq]
  let ω : ℂ := ζ ^ j₁.1 * (starRingEnd ℂ ζ) ^ j₂.1
  change (∑ b : Fin D, ω ^ b.1) = if j₁ = j₂ then (D : ℂ) else 0
  by_cases h : j₁ = j₂
  · subst h
    have hconj : ζ * starRingEnd ℂ ζ = 1 := by
      have h1 := star_weylPhase D 1
      rw [mul_comm] at h1
      exact h1
    have hω : ω = 1 := by dsimp [ω]; rw [← mul_pow, hconj, one_pow]
    simp [hω]
  · simp only [h, ↓reduceIte]
    have hωD : ω ^ D = 1 := by
      dsimp [ω]
      rw [mul_pow, ← pow_mul, mul_comm j₁.1 D, pow_mul, hζD, one_pow, one_mul,
        ← pow_mul, mul_comm j₂.1 D, pow_mul, ← map_pow, hζD, map_one, one_pow]
    have hω_ne : ω ≠ 1 := by
      intro h1
      have hstarζ :
          starRingEnd ℂ ζ = Complex.exp (-(2 * Real.pi * Complex.I / (D : ℂ))) := by
        dsimp [ζ, weylPhase]
        rw [← Complex.exp_conj, map_div₀, map_mul, map_mul, map_mul, Nat.cast_one, map_one,
          map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
        congr 1; ring
      have hω_exp : ω = Complex.exp (((((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (D : ℝ) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I)) := by
        dsimp [ω]
        rw [hstarζ]
        dsimp [ζ, weylPhase]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hω_exp, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' := congrArg Complex.re (mul_right_cancel₀ h2pi hk)
      simp only [Complex.ofReal_re, Complex.intCast_re] at hk'
      have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
      have hkd : (j₁.1 : ℝ) - (j₂.1 : ℝ) = (k : ℝ) * D := (div_eq_iff hDpos.ne').mp hk'
      have hk_abs : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by
        rw [one_mul]; conv_lhs => rw [← abs_of_pos hDpos, ← abs_mul, ← hkd]
        rw [abs_lt]
        have hj1 : (j₁.1 : ℝ) < D := Nat.cast_lt.mpr j₁.isLt
        have hj2 : (j₂.1 : ℝ) < D := Nat.cast_lt.mpr j₂.isLt
        constructor <;>
          linarith [Nat.cast_nonneg (α := ℝ) j₁.1, Nat.cast_nonneg (α := ℝ) j₂.1])
        hDpos.le
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
      rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hkd
      exact h (Fin.ext (by exact_mod_cast hkd))
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ ω ^ n) D, geom_sum_eq hω_ne, hωD, sub_self, zero_div]

private lemma cstarMatrix_sum_apply {n α : Type*} (s : Finset α)
    (g : α → CStarMatrix n n ℂ) (i j : n) :
    (∑ x ∈ s, g x) i j = ∑ x ∈ s, g x i j := Matrix.sum_apply i j s g

private lemma cstarMatrix_smul_apply {n : Type*} (c : ℂ) (M : CStarMatrix n n ℂ) (i j : n) :
    (c • M) i j = c * M i j := rfl

private lemma sum_weylUnitary_mul_star (D : ℕ) [NeZero D] (N : CStarMatrix (Fin D) (Fin D) ℂ) :
    (∑ a : Fin D, ∑ b : Fin D, weylUnitary D a b * N * star (weylUnitary D a b)) =
      ((D : ℂ) * (CStarMatrix.ofMatrix.symm N).trace) •
        (1 : CStarMatrix (Fin D) (Fin D) ℂ) := by
  refine CStarMatrix.ext fun i₁ i₂ ↦ ?_
  simp only [cstarMatrix_sum_apply, cstarMatrix_smul_apply, CStarMatrix.one_apply]
  have hterm (a b : Fin D) :
      (weylUnitary D a b * N * star (weylUnitary D a b)) i₁ i₂ =
        (weylPhase D (b.1 * (i₁ - a).1) * star (weylPhase D (b.1 * (i₂ - a).1))) *
          N (i₁ - a) (i₂ - a) := by
    rw [CStarMatrix.mul_apply]
    simp_rw [CStarMatrix.mul_apply, CStarMatrix.star_apply, weylUnitary_apply]
    rw [Finset.sum_eq_single (i₂ - a)]
    · have h₂ : i₂ = i₂ - a + a := (sub_add_cancel i₂ a).symm
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h₂ hne), Finset.sum_eq_single (i₁ - a)]
      · have h₁ : i₁ = i₁ - a + a := (sub_add_cancel i₁ a).symm
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h₁ hne)]; ring
      · intro j₁ _ hj₁
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (eq_sub_of_add_eq heq.symm) hj₁), zero_mul]
      · simp
    · intro j₂ _ hj₂
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (eq_sub_of_add_eq heq.symm) hj₂),
        star_zero, mul_zero]
    · simp
  simp_rw [hterm, ← Finset.sum_mul, sum_weyl_phase]
  by_cases h : i₁ = i₂
  · subst h; simp only [↓reduceIte, mul_one, ← Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv (Equiv.subLeft i₁) (fun a ↦ N (i₁ - a) (i₁ - a)) (fun r ↦ N r r)
      (fun _ ↦ rfl)
  · have hne : ∀ a : Fin D, ¬ (i₁ - a = i₂ - a) := fun a heq ↦
      h (by simpa using congrArg (· + a) heq)
    simp [h, hne]

/-- Partial trace normalized conditional expectation map between finite-subset matrix algebras
`CStarMatrix (SpinConfig d J₂) ... →ₗ[ℂ] CStarMatrix (SpinConfig d J₁) ...` for `J₁ ⊆ J₂`. -/
noncomputable def matrixPartialTrace [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ →ₗ[ℂ]
      CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun σ₁ τ₁ ↦
    (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ)⁻¹ *
      ∑ r : SpinConfigRest d J₁ J₂,
        M ((splitSpinConfigEquiv d h).symm (σ₁, r)) ((splitSpinConfigEquiv d h).symm (τ₁, r))
  map_add' M N := CStarMatrix.ext fun σ₁ τ₁ ↦ by
    change _ * ∑ r, (M _ _ + N _ _) = _ * ∑ r, M _ _ + _ * ∑ r, N _ _
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' c M := CStarMatrix.ext fun σ₁ τ₁ ↦ by
    simp only [RingHom.id_apply]
    change _ * ∑ r : SpinConfigRest d J₁ J₂, c * M _ _ = c * (_ * ∑ r, M _ _)
    rw [← Finset.mul_sum]; ring

/-- Defining formula for `CStarAlgebra.matrixPartialTrace`. -/
theorem matrixPartialTrace_def [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ) :
    matrixPartialTrace d h M = CStarMatrix.ofMatrix (Matrix.of fun σ₁ τ₁ ↦
      (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ)⁻¹ *
        ∑ r : SpinConfigRest d J₁ J₂,
          M ((splitSpinConfigEquiv d h).symm (σ₁, r))
            ((splitSpinConfigEquiv d h).symm (τ₁, r))) := (rfl)

/-- Entrywise evaluation of `CStarAlgebra.matrixPartialTrace`. -/
@[simp]
theorem matrixPartialTrace_apply [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ) (σ₁ τ₁ : SpinConfig d J₁) :
    matrixPartialTrace d h M σ₁ τ₁ =
      (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ)⁻¹ *
        ∑ r : SpinConfigRest d J₁ J₂,
          M ((splitSpinConfigEquiv d h).symm (σ₁, r))
            ((splitSpinConfigEquiv d h).symm (τ₁, r)) := (rfl)

/-- `CStarAlgebra.matrixPartialTrace` preserves the identity matrix. -/
@[simp]
theorem matrixPartialTrace_one [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂) :
    matrixPartialTrace d h 1 = 1 := by
  refine CStarMatrix.ext fun σ₁ τ₁ ↦ ?_
  rw [matrixPartialTrace_apply, CStarMatrix.one_apply]
  have h1 (r : SpinConfigRest d J₁ J₂) :
      (1 : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ)
        ((splitSpinConfigEquiv d h).symm (σ₁, r)) ((splitSpinConfigEquiv d h).symm (τ₁, r)) =
        if σ₁ = τ₁ then 1 else 0 := by
    rw [CStarMatrix.one_apply]
    have hiff : (splitSpinConfigEquiv d h).symm (σ₁, r) =
        (splitSpinConfigEquiv d h).symm (τ₁, r) ↔ σ₁ = τ₁ := by
      simp
    by_cases hσ : σ₁ = τ₁ <;> [simp [hσ]; simp [hσ, mt hiff.mp hσ]]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs <;> [rw [mul_one, inv_mul_cancel₀ hc]; simp]

/-- `CStarAlgebra.matrixPartialTrace` is a left inverse to `finsetMatrixTransition`. -/
@[simp]
theorem matrixPartialTrace_finsetMatrixTransition [DecidableEq Γ] {J₁ J₂ : Finset Γ}
    (h : J₁ ⊆ J₂) (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    matrixPartialTrace d h (finsetMatrixTransition d h M) = M := by
  refine CStarMatrix.ext fun σ₁ τ₁ ↦ ?_
  rw [matrixPartialTrace_apply]
  simp only [finsetMatrixTransition_apply, Equiv.apply_symm_apply, ↓reduceIte]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private lemma matrixPartialTrace_self [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    matrixPartialTrace d Finset.Subset.rfl M = M := by
  refine CStarMatrix.ext fun σ τ ↦ ?_
  rw [matrixPartialTrace_apply]
  let _ : IsEmpty ↥(J \ J) :=
    ⟨fun j ↦ (Finset.mem_sdiff.mp j.2).2 (Finset.mem_sdiff.mp j.2).1⟩
  let _ : Unique (SpinConfigRest d J J) := Pi.uniqueOfIsEmpty _
  rw [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
  have heq (s : SpinConfig d J) (r : SpinConfigRest d J J) :
      (splitSpinConfigEquiv d Finset.Subset.rfl).symm (s, r) = s := by
    ext j; simp [j.2]
  exact congrArg₂ M (heq σ _) (heq τ _)

private instance instNeZeroCardSpinConfigRest [DecidableEq Γ] (J K : Finset Γ) :
    NeZero (Fintype.card (SpinConfigRest d J K)) := ⟨Fintype.card_ne_zero⟩

private lemma starAlgHom_mem_unitary {A B : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [Semiring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) {u : A} (hu : u ∈ unitary A) :
    f u ∈ unitary B := by
  rw [Unitary.mem_iff] at hu ⊢
  exact ⟨by rw [← map_star, ← map_mul, hu.1, map_one],
    by rw [← map_star, ← map_mul, hu.2, map_one]⟩

private noncomputable def restWeylUnitary [DecidableEq Γ] {J K : Finset Γ}
    (p : Fin (Fintype.card (SpinConfigRest d J K)) ×
      Fin (Fintype.card (SpinConfigRest d J K))) :
    CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ :=
  finsetMatrixTransition d (Finset.sdiff_subset : K \ J ⊆ K)
    (CStarMatrix.reindexₐ ℂ ℂ (Fintype.equivFin (SpinConfigRest d J K)).symm
      (weylUnitary _ p.1 p.2))

private lemma restWeylUnitary_mem_unitary [DecidableEq Γ] {J K : Finset Γ}
    (p : Fin (Fintype.card (SpinConfigRest d J K)) ×
      Fin (Fintype.card (SpinConfigRest d J K))) :
    restWeylUnitary d p ∈ unitary (CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ) :=
  starAlgHom_mem_unitary (finsetMatrixTransition d (Finset.sdiff_subset : K \ J ⊆ K))
    (starAlgHom_mem_unitary
      (CStarMatrix.reindexₐ ℂ ℂ (Fintype.equivFin (SpinConfigRest d J K)).symm).toStarAlgHom
      (weylUnitary_mem_unitary _ p.1 p.2))

private lemma finsetEmbed_restWeylUnitary_mem [DecidableEq Γ] {J K : Finset Γ}
    (p : Fin (Fintype.card (SpinConfigRest d J K)) ×
      Fin (Fintype.card (SpinConfigRest d J K))) :
    finsetEmbed d K (restWeylUnitary d p) ∈ localSubalgebra d (J : Set Γ)ᶜ := by
  let eR := Fintype.equivFin (SpinConfigRest d J K)
  have h1 : finsetEmbed d K (restWeylUnitary d p) =
      finsetEmbed d (K \ J) (CStarMatrix.reindexₐ ℂ ℂ eR.symm (weylUnitary _ p.1 p.2)) :=
    finsetEmbed_finsetMatrixTransition d (Finset.sdiff_subset : K \ J ⊆ K) _
  rw [h1]
  have hmem : finsetEmbed d (K \ J)
      (CStarMatrix.reindexₐ ℂ ℂ eR.symm (weylUnitary _ p.1 p.2)) ∈
        localSubalgebra d ((K \ J : Finset Γ) : Set Γ) := by
    rw [localSubalgebra_finset]; exact Set.mem_range_self _
  exact localSubalgebra_mono d (fun x hx ↦ (Finset.mem_sdiff.mp hx).2) hmem

private lemma finsetMatrixTransition_matrixPartialTrace [DecidableEq Γ] {J K : Finset Γ}
    (h : J ⊆ K) (M : CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ) :
    finsetMatrixTransition d h (matrixPartialTrace d h M) =
      ((Fintype.card (SpinConfigRest d J K) : ℂ) ^ 2)⁻¹ •
        ∑ p : Fin (Fintype.card (SpinConfigRest d J K)) ×
            Fin (Fintype.card (SpinConfigRest d J K)),
          restWeylUnitary d p * M * star (restWeylUnitary d p) := by
  let D := Fintype.card (SpinConfigRest d J K)
  let eR : SpinConfigRest d J K ≃ Fin D := Fintype.equivFin (SpinConfigRest d J K)
  have hsplit_sdiff (σ τ : SpinConfig d K) :
      ((splitSpinConfigEquiv d (Finset.sdiff_subset : K \ J ⊆ K) σ).2 =
        (splitSpinConfigEquiv d (Finset.sdiff_subset : K \ J ⊆ K) τ).2) ↔
      ((splitSpinConfigEquiv d h σ).1 = (splitSpinConfigEquiv d h τ).1) := by
    simp only [splitSpinConfigEquiv_apply, funext_iff]
    refine ⟨fun h2 i ↦ h2 ⟨i.1, Finset.mem_sdiff.mpr
        ⟨h i.2, fun hj ↦ (Finset.mem_sdiff.mp hj).2 i.2⟩⟩, fun h1 j ↦ ?_⟩
    have hjJ : (j : Γ) ∈ J := by
      by_contra hc
      exact (Finset.mem_sdiff.mp j.2).2
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp j.2).1, hc⟩)
    exact h1 ⟨j.1, hjJ⟩
  have hweyl_entry (p : Fin D × Fin D) (σ τ : SpinConfig d K) :
      restWeylUnitary d p σ τ =
        if (splitSpinConfigEquiv d h σ).1 = (splitSpinConfigEquiv d h τ).1 then
          weylUnitary D p.1 p.2 (eR (splitSpinConfigEquiv d h σ).2)
            (eR (splitSpinConfigEquiv d h τ).2)
        else 0 := by
    dsimp [restWeylUnitary]
    rw [finsetMatrixTransition_apply]
    simp_rw [hsplit_sdiff]
    split_ifs with heq
    · rw [CStarMatrix.reindexₐ_apply]
      simp only [splitSpinConfigEquiv_apply]; rfl
    · rfl
  have hsum_fst (σ₀ : SpinConfig d J) (F : SpinConfig d K → ℂ) :
      (∑ x : SpinConfig d K, if σ₀ = (splitSpinConfigEquiv d h x).1 then F x else 0) =
        ∑ s : SpinConfigRest d J K, F ((splitSpinConfigEquiv d h).symm (σ₀, s)) := by
    rw [Fintype.sum_equiv (splitSpinConfigEquiv d h) _
      (fun q ↦ if σ₀ = q.1 then F ((splitSpinConfigEquiv d h).symm q) else 0)
      (fun x ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type, Finset.sum_eq_single σ₀]
    · simp
    · intro q₁ _ hq₁
      refine Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hq₁
    · simp
  refine CStarMatrix.ext fun σ τ ↦ ?_
  rw [finsetMatrixTransition_apply, cstarMatrix_smul_apply, cstarMatrix_sum_apply]
  let σ₁ := (splitSpinConfigEquiv d h σ).1
  let r₁ := (splitSpinConfigEquiv d h σ).2
  let τ₁ := (splitSpinConfigEquiv d h τ).1
  let r₂ := (splitSpinConfigEquiv d h τ).2
  let N : CStarMatrix (Fin D) (Fin D) ℂ := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    M ((splitSpinConfigEquiv d h).symm (σ₁, eR.symm i))
      ((splitSpinConfigEquiv d h).symm (τ₁, eR.symm j))
  have hterm (p : Fin D × Fin D) :
      (restWeylUnitary d p * M * star (restWeylUnitary d p)) σ τ =
        (weylUnitary D p.1 p.2 * N * star (weylUnitary D p.1 p.2)) (eR r₁) (eR r₂) := by
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply]
    simp_rw [CStarMatrix.mul_apply, CStarMatrix.star_apply, hweyl_entry, apply_ite star, star_zero,
      mul_ite, mul_zero]
    rw [hsum_fst τ₁]
    refine Fintype.sum_equiv eR _
      (fun j₂ ↦ (∑ j₁, weylUnitary D p.1 p.2 (eR r₁) j₁ * N j₁ j₂) *
        star (weylUnitary D p.1 p.2 (eR r₂) j₂)) fun s₂ ↦ ?_
    simp only [Equiv.apply_symm_apply]; congr 1
    simp_rw [ite_mul, zero_mul]; rw [hsum_fst σ₁]
    refine Fintype.sum_equiv eR _ _ fun s₁ ↦ ?_
    simp only [Equiv.apply_symm_apply]; congr 1
    change M ((splitSpinConfigEquiv d h).symm (σ₁, s₁))
        ((splitSpinConfigEquiv d h).symm (τ₁, s₂)) =
      M ((splitSpinConfigEquiv d h).symm (σ₁, eR.symm (eR s₁)))
        ((splitSpinConfigEquiv d h).symm (τ₁, eR.symm (eR s₂)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp_rw [hterm, Fintype.sum_prod_type]
  have hsum := congrArg (fun X : CStarMatrix (Fin D) (Fin D) ℂ ↦ X (eR r₁) (eR r₂))
    (sum_weylUnitary_mul_star D N)
  simp only [cstarMatrix_sum_apply, cstarMatrix_smul_apply, CStarMatrix.one_apply] at hsum
  rw [hsum]; simp only [eR.apply_eq_iff_eq]
  split_ifs with hr
  · rw [matrixPartialTrace_apply]
    have htr : (CStarMatrix.ofMatrix.symm N).trace =
        ∑ r : SpinConfigRest d J K,
          M ((splitSpinConfigEquiv d h).symm (σ₁, r))
            ((splitSpinConfigEquiv d h).symm (τ₁, r)) :=
      Fintype.sum_equiv eR.symm (fun i ↦ N i i) _ (fun _ ↦ rfl)
    rw [htr]; have hc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    dsimp only [D, σ₁, τ₁]; field_simp
  · simp

/-- `CStarAlgebra.matrixPartialTrace` is contractive. -/
theorem norm_matrixPartialTrace_le [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ) :
    ‖matrixPartialTrace d h M‖ ≤ ‖M‖ := by
  let D := Fintype.card (SpinConfigRest d J₁ J₂)
  have hDpos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  rw [← (finsetMatrixTransition_isometry d h).norm_map_of_map_zero (map_zero _),
    finsetMatrixTransition_matrixPartialTrace, norm_smul, norm_inv, norm_pow,
    Complex.norm_natCast]
  have hterm (p : Fin D × Fin D) :
      ‖restWeylUnitary d p * M * star (restWeylUnitary d p)‖ = ‖M‖ :=
    (CStarRing.norm_mul_mem_unitary _
      (Unitary.star_mem (restWeylUnitary_mem_unitary d p))).trans
      (CStarRing.norm_mem_unitary_mul M (restWeylUnitary_mem_unitary d p))
  calc ((D : ℝ) ^ 2)⁻¹ *
      ‖∑ p : Fin D × Fin D, restWeylUnitary d p * M * star (restWeylUnitary d p)‖
    _ ≤ ((D : ℝ) ^ 2)⁻¹ *
        ∑ p : Fin D × Fin D, ‖restWeylUnitary d p * M * star (restWeylUnitary d p)‖ := by
      gcongr; exact norm_sum_le _ _
    _ = ((D : ℝ) ^ 2)⁻¹ * ((D : ℝ) ^ 2 * ‖M‖) := by
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ← pow_two]
    _ = ‖M‖ := inv_mul_cancel_left₀ hDpos.ne' ‖M‖

/-- `CStarAlgebra.matrixPartialTrace` preserves positivity. -/
theorem matrixPartialTrace_nonneg [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    {M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ} (hM : 0 ≤ M) :
    0 ≤ matrixPartialTrace d h M := by
  rw [← NonUnitalStarAlgHom.map_le_map_iff (finsetMatrixTransition d h)
    (finsetMatrixTransition_injective d h), map_zero, finsetMatrixTransition_matrixPartialTrace]
  let D := Fintype.card (SpinConfigRest d J₁ J₂)
  let c : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ := ((D : ℂ)⁻¹ : ℂ) • 1
  have hc : star c = c := by simp [c, star_smul]
  have hsmul : ((D : ℂ) ^ 2)⁻¹ • ∑ p : Fin D × Fin D,
      restWeylUnitary d p * M * star (restWeylUnitary d p) =
      c * (∑ p : Fin D × Fin D, restWeylUnitary d p * M * star (restWeylUnitary d p)) * star c := by
    rw [hc]; simp only [c, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    congr 1; ring
  rw [hsmul]
  exact star_right_conjugate_nonneg
    (Finset.sum_nonneg fun p _ ↦ star_right_conjugate_nonneg hM (restWeylUnitary d p)) c

/-- `CStarAlgebra.matrixPartialTrace` commutes with `*`. -/
theorem matrixPartialTrace_star [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ) :
    matrixPartialTrace d h (star M) = star (matrixPartialTrace d h M) := by
  refine CStarMatrix.ext fun σ₁ τ₁ ↦ ?_
  rw [matrixPartialTrace_apply, CStarMatrix.star_apply, matrixPartialTrace_apply]
  simp [CStarMatrix.star_apply]

/-- `CStarAlgebra.matrixPartialTrace` satisfies the bimodule property for
`finsetMatrixTransition`. -/
theorem matrixPartialTrace_mul_mul [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (A : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ)
    (M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ)
    (B : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    matrixPartialTrace d h (finsetMatrixTransition d h A * M * finsetMatrixTransition d h B) =
      A * matrixPartialTrace d h M * B := by
  refine finsetMatrixTransition_injective d h ?_
  rw [map_mul (finsetMatrixTransition d h), map_mul (finsetMatrixTransition d h),
    finsetMatrixTransition_matrixPartialTrace, finsetMatrixTransition_matrixPartialTrace]
  have hcomm (p : Fin (Fintype.card (SpinConfigRest d J₁ J₂)) ×
      Fin (Fintype.card (SpinConfigRest d J₁ J₂)))
      (X : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
      Commute (restWeylUnitary d p) (finsetMatrixTransition d h X) := by
    refine finsetEmbed_injective d J₂ ?_
    rw [map_mul, map_mul, finsetEmbed_finsetMatrixTransition]
    refine (commute_localSubalgebra_of_disjoint d
      (disjoint_compl_left : Disjoint (J₁ : Set Γ)ᶜ (J₁ : Set Γ))
      (finsetEmbed_restWeylUnitary_mem d p) ?_).eq
    rw [localSubalgebra_finset]; exact Set.mem_range_self X
  have hterm (p : Fin (Fintype.card (SpinConfigRest d J₁ J₂)) ×
      Fin (Fintype.card (SpinConfigRest d J₁ J₂))) :
      restWeylUnitary d p * (finsetMatrixTransition d h A * M * finsetMatrixTransition d h B) *
          star (restWeylUnitary d p) =
        finsetMatrixTransition d h A * (restWeylUnitary d p * M * star (restWeylUnitary d p)) *
          finsetMatrixTransition d h B := by
    have h1 := (hcomm p A).eq
    have hs := congrArg star (hcomm p (star B)).eq
    simp only [map_star, star_mul, star_star] at hs
    calc restWeylUnitary d p *
          (finsetMatrixTransition d h A * M * finsetMatrixTransition d h B) *
          star (restWeylUnitary d p)
      _ = (restWeylUnitary d p * finsetMatrixTransition d h A) * M *
            (finsetMatrixTransition d h B * star (restWeylUnitary d p)) := by
          simp only [mul_assoc]
      _ = (finsetMatrixTransition d h A * restWeylUnitary d p) * M *
            (star (restWeylUnitary d p) * finsetMatrixTransition d h B) := by rw [h1, hs]
      _ = finsetMatrixTransition d h A *
            (restWeylUnitary d p * M * star (restWeylUnitary d p)) *
            finsetMatrixTransition d h B := by simp only [mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc, ← mul_smul_comm]

/-- `CStarAlgebra.matrixPartialTrace` preserves the normalized matrix trace. -/
theorem trace_matrixPartialTrace [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₂) (SpinConfig d J₂) ℂ) :
    (Fintype.card (SpinConfig d J₁) : ℂ)⁻¹ *
        (CStarMatrix.ofMatrix.symm (matrixPartialTrace d h M)).trace =
      (Fintype.card (SpinConfig d J₂) : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := by
  have htr : (CStarMatrix.ofMatrix.symm (matrixPartialTrace d h M)).trace =
      (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := by
    change (∑ σ₁ : SpinConfig d J₁, matrixPartialTrace d h M σ₁ σ₁) =
      (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ)⁻¹ * ∑ σ : SpinConfig d J₂, M σ σ
    simp_rw [matrixPartialTrace_apply, ← Finset.mul_sum]; congr 1
    let f : SpinConfig d J₁ × SpinConfigRest d J₁ J₂ → ℂ := fun p ↦
      M ((splitSpinConfigEquiv d h).symm p) ((splitSpinConfigEquiv d h).symm p)
    have hsum_eq : (∑ i : SpinConfig d J₁, ∑ r : SpinConfigRest d J₁ J₂, f (i, r)) =
        ∑ p : SpinConfig d J₁ × SpinConfigRest d J₁ J₂, f p :=
      (Fintype.sum_prod_type f).symm
    change (∑ i : SpinConfig d J₁, ∑ r : SpinConfigRest d J₁ J₂, f (i, r)) = _
    rw [hsum_eq]
    exact (Fintype.sum_equiv (splitSpinConfigEquiv d h) (fun σ ↦ M σ σ) f
      fun σ ↦ by dsimp only [f]; rw [Equiv.symm_apply_apply]).symm
  have hcard : Fintype.card (SpinConfig d J₂) =
      Fintype.card (SpinConfig d J₁) * Fintype.card (SpinConfigRest d J₁ J₂) := by
    rw [Fintype.card_congr (splitSpinConfigEquiv d h), Fintype.card_prod]
  have hc₁ : (Fintype.card (SpinConfig d J₁) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcR : (Fintype.card (SpinConfigRest d J₁ J₂) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [htr, hcard, Nat.cast_mul]; field_simp

private lemma matrixPartialTrace_finsetMatrixTransition_of_subset [DecidableEq Γ]
    {J K₁ K₂ : Finset Γ} (h₁ : J ⊆ K₁) (h₂ : J ⊆ K₂) (h₁₂ : K₁ ⊆ K₂)
    (M : CStarMatrix (SpinConfig d K₁) (SpinConfig d K₁) ℂ) :
    matrixPartialTrace d h₂ (finsetMatrixTransition d h₁₂ M) = matrixPartialTrace d h₁ M := by
  let eR : SpinConfigRest d J K₂ ≃ SpinConfigRest d J K₁ × SpinConfigRest d K₁ K₂ :=
    { toFun := fun r ↦
        (fun j ↦ r ⟨j.1, Finset.sdiff_subset_sdiff h₁₂ Finset.Subset.rfl j.2⟩,
          fun k ↦ r ⟨k.1, Finset.sdiff_subset_sdiff Finset.Subset.rfl h₁ k.2⟩)
      invFun := fun p j ↦
        if hj : (j : Γ) ∈ K₁ then
          p.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨hj, (Finset.mem_sdiff.mp j.2).2⟩⟩
        else p.2 ⟨j.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp j.2).1, hj⟩⟩
      left_inv := fun r ↦ funext fun j ↦ by by_cases hj : (j : Γ) ∈ K₁ <;> simp [hj]
      right_inv := fun p ↦ Prod.ext
        (funext fun j ↦ by simp [(Finset.mem_sdiff.mp j.2).1])
        (funext fun j ↦ by simp [(Finset.mem_sdiff.mp j.2).2]) }
  have hcard : Fintype.card (SpinConfigRest d J K₂) =
      Fintype.card (SpinConfigRest d J K₁) * Fintype.card (SpinConfigRest d K₁ K₂) := by
    rw [Fintype.card_congr eR, Fintype.card_prod]
  refine CStarMatrix.ext fun σ₁ τ₁ ↦ ?_
  rw [matrixPartialTrace_apply, matrixPartialTrace_apply]
  have hpair (σ' : SpinConfig d J) (p : SpinConfigRest d J K₁ × SpinConfigRest d K₁ K₂) :
      splitSpinConfigEquiv d h₁₂ ((splitSpinConfigEquiv d h₂).symm (σ', eR.symm p)) =
        ((splitSpinConfigEquiv d h₁).symm (σ', p.1), p.2) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [splitSpinConfigEquiv_apply, splitSpinConfigEquiv_symm_apply]
      by_cases hi : (i : Γ) ∈ J <;> simp [hi, i.2, eR]
    · simp only [splitSpinConfigEquiv_apply, splitSpinConfigEquiv_symm_apply]
      have hiJ : (i : Γ) ∉ J := fun hJ ↦ (Finset.mem_sdiff.mp i.2).2 (h₁ hJ)
      simp [hiJ, (Finset.mem_sdiff.mp i.2).2, eR]
  have hsum :
      (∑ r : SpinConfigRest d J K₂,
        finsetMatrixTransition d h₁₂ M ((splitSpinConfigEquiv d h₂).symm (σ₁, r))
          ((splitSpinConfigEquiv d h₂).symm (τ₁, r))) =
        (Fintype.card (SpinConfigRest d K₁ K₂) : ℂ) *
          ∑ r₁ : SpinConfigRest d J K₁,
            M ((splitSpinConfigEquiv d h₁).symm (σ₁, r₁))
              ((splitSpinConfigEquiv d h₁).symm (τ₁, r₁)) := by
    rw [Fintype.sum_equiv eR _ (fun p ↦ finsetMatrixTransition d h₁₂ M
      ((splitSpinConfigEquiv d h₂).symm (σ₁, eR.symm p))
      ((splitSpinConfigEquiv d h₂).symm (τ₁, eR.symm p))) (fun r ↦ by rw [Equiv.symm_apply_apply]),
      Fintype.sum_prod_type]
    simp only [finsetMatrixTransition_apply, hpair, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, hcard, Nat.cast_mul]
  have hc₁ : (Fintype.card (SpinConfigRest d J K₁) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc₂ : (Fintype.card (SpinConfigRest d K₁ K₂) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

private noncomputable def strictExpectationFun [DecidableEq Γ] (J : Finset Γ) :
    StrictSpinAlgebra d → StrictSpinAlgebra d :=
  _root_.DirectLimit.lift
    (fun _ _ h ↦ PaperLib.PiTensorProduct.finsetTransition ℂ (LocalSpinMat d) h)
    (fun K x ↦ strictOfFinset d J (matrixPartialTrace d Finset.subset_union_left
      (finsetMatrixTransition d Finset.subset_union_right (finsetMatrixEquiv d K x))))
    (fun {K₁ K₂} h₁₂ x ↦ by
      congr 1
      have hU : J ∪ K₁ ⊆ J ∪ K₂ := Finset.union_subset_union_right h₁₂
      rw [finsetMatrixEquiv_finsetTransition, finsetMatrixTransition_trans,
        ← finsetMatrixTransition_trans d Finset.subset_union_right hU]
      exact (matrixPartialTrace_finsetMatrixTransition_of_subset d
        Finset.subset_union_left Finset.subset_union_left hU _).symm)

private lemma strictExpectationFun_strictOfFinset [DecidableEq Γ] (J K : Finset Γ)
    (M : CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ) :
    strictExpectationFun d J (strictOfFinset d K M) =
      strictOfFinset d J (matrixPartialTrace d Finset.subset_union_left
        (finsetMatrixTransition d Finset.subset_union_right M)) := by
  let x := (finsetMatrixEquiv d K).symm M
  let z : StrictSpinAlgebra d := PaperLib.InfiniteTensorAlgebra.ofFinset ℂ (LocalSpinMat d) K x
  have h1 : strictExpectationFun d J z =
      strictOfFinset d J (matrixPartialTrace d Finset.subset_union_left
        (finsetMatrixTransition d Finset.subset_union_right (finsetMatrixEquiv d K x))) := rfl
  rw [strictOfFinset_apply]
  change strictExpectationFun d J z = _
  rw [h1]; dsimp only [x]; rw [AlgEquiv.apply_symm_apply]

private noncomputable def strictExpectationLinear [DecidableEq Γ] (J : Finset Γ) :
    StrictSpinAlgebra d →ₗ[ℂ] QuasiLocalSiteAlgebra d where
  toFun z := strictEmbed d (strictExpectationFun d J z)
  map_add' x y := by
    classical
    obtain ⟨K, hK⟩ := exists_mem_range_strictOfFinset d {x, y}
    obtain ⟨M₁, hM₁⟩ := hK x (Finset.mem_insert_self _ _)
    obtain ⟨M₂, hM₂⟩ := hK y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    change strictOfFinset d K M₁ = x at hM₁
    change strictOfFinset d K M₂ = y at hM₂
    subst hM₁; subst hM₂
    rw [← map_add (strictOfFinset d K), strictExpectationFun_strictOfFinset,
      strictExpectationFun_strictOfFinset, strictExpectationFun_strictOfFinset,
      map_add, map_add, map_add, map_add]
  map_smul' c x := by
    refine strictSpinAlgebra_induction_on d
      (C := fun y ↦ strictEmbed d (strictExpectationFun d J (c • y)) =
        (RingHom.id ℂ) c • strictEmbed d (strictExpectationFun d J y)) x fun K M ↦ ?_
    rw [← map_smul, strictExpectationFun_strictOfFinset, strictExpectationFun_strictOfFinset,
      RingHom.id_apply, map_smul, map_smul, map_smul, map_smul]

/-- Conditional expectation `QuasiLocalSiteAlgebra d →L[ℂ] QuasiLocalSiteAlgebra d` onto the
local subalgebra `localSubalgebra d (J : Set Γ)` via partial trace over `Γ \ J`. -/
noncomputable def spinFinsetExpectation [DecidableEq Γ] (J : Finset Γ) :
    QuasiLocalSiteAlgebra d →L[ℂ] QuasiLocalSiteAlgebra d :=
  (strictExpectationLinear d J).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap

private lemma strictExpectation_norm_le [DecidableEq Γ] (J : Finset Γ)
    (z : StrictSpinAlgebra d) :
    ‖strictExpectationLinear d J z‖ ≤ 1 * ‖(strictEmbed d).toAlgHom.toLinearMap z‖ := by
  refine strictSpinAlgebra_induction_on d
    (C := fun y ↦ ‖strictExpectationLinear d J y‖ ≤ 1 * ‖(strictEmbed d).toAlgHom.toLinearMap y‖)
    z fun K M ↦ ?_
  change ‖strictEmbed d (strictExpectationFun d J (strictOfFinset d K M))‖ ≤
    1 * ‖strictEmbed d (strictOfFinset d K M)‖
  rw [one_mul, strictExpectationFun_strictOfFinset, norm_strictEmbed, norm_strictEmbed,
    norm_strictOfFinset, norm_strictOfFinset]
  exact (norm_matrixPartialTrace_le d _ _).trans
    ((finsetMatrixTransition_isometry d _).norm_map_of_map_zero (map_zero _) _).le

/-- Action of `CStarAlgebra.spinFinsetExpectation` on `finsetEmbed d K M` for any finite `K`. -/
theorem spinFinsetExpectation_finsetEmbed [DecidableEq Γ] (J K : Finset Γ)
    (M : CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ) :
    spinFinsetExpectation d J (finsetEmbed d K M) =
      finsetEmbed d J (matrixPartialTrace d Finset.subset_union_left
        (finsetMatrixTransition d Finset.subset_union_right M)) := by
  rw [finsetEmbed_apply]
  change (strictExpectationLinear d J).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap
    ((strictEmbed d).toAlgHom.toLinearMap (strictOfFinset d K M)) = _
  rw [LinearMap.extendOfNorm_eq (denseRange_strictEmbed d) ⟨1, strictExpectation_norm_le d J⟩]
  dsimp [strictExpectationLinear]
  rw [strictExpectationFun_strictOfFinset, ← finsetEmbed_apply]

/-- Action of `CStarAlgebra.spinFinsetExpectation` on `finsetEmbed d K M` when `J ⊆ K`. -/
theorem spinFinsetExpectation_finsetEmbed_of_subset [DecidableEq Γ] {J K : Finset Γ} (h : J ⊆ K)
    (M : CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ) :
    spinFinsetExpectation d J (finsetEmbed d K M) = finsetEmbed d J (matrixPartialTrace d h M) := by
  rw [spinFinsetExpectation_finsetEmbed]
  congr 1
  exact matrixPartialTrace_finsetMatrixTransition_of_subset d h Finset.subset_union_left
    Finset.subset_union_right M

/-- `CStarAlgebra.spinFinsetExpectation` fixes `finsetEmbed d J M`. -/
@[simp]
theorem spinFinsetExpectation_finsetEmbed_self [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    spinFinsetExpectation d J (finsetEmbed d J M) = finsetEmbed d J M := by
  rw [spinFinsetExpectation_finsetEmbed_of_subset d Finset.Subset.rfl M, matrixPartialTrace_self]

/-- `CStarAlgebra.spinFinsetExpectation` is contractive on vectors. -/
theorem norm_spinFinsetExpectation_apply_le [DecidableEq Γ] (J : Finset Γ)
    (x : QuasiLocalSiteAlgebra d) : ‖spinFinsetExpectation d J x‖ ≤ ‖x‖ :=
  (LinearMap.norm_extendOfNorm_apply_le (denseRange_strictEmbed d) 1
    (strictExpectation_norm_le d J) x).trans_eq (one_mul _)

/-- `CStarAlgebra.spinFinsetExpectation` has operator norm at most `1`. -/
theorem opNorm_spinFinsetExpectation_le [DecidableEq Γ] (J : Finset Γ) :
    ‖spinFinsetExpectation d J‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_strictEmbed d) zero_le_one
    (strictExpectation_norm_le d J)

/-- `CStarAlgebra.spinFinsetExpectation` is unital. -/
@[simp]
theorem spinFinsetExpectation_one [DecidableEq Γ] (J : Finset Γ) :
    spinFinsetExpectation d J 1 = 1 := by
  rw [← map_one (finsetEmbed d J), spinFinsetExpectation_finsetEmbed_self, map_one]

/-- The image of `CStarAlgebra.spinFinsetExpectation d J` lies in
`localSubalgebra d (J : Set Γ)`. -/
theorem spinFinsetExpectation_mem_localSubalgebra [DecidableEq Γ] (J : Finset Γ)
    (x : QuasiLocalSiteAlgebra d) :
    spinFinsetExpectation d J x ∈ localSubalgebra d (J : Set Γ) := by
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun y ↦ spinFinsetExpectation d J y ∈ localSubalgebra d (J : Set Γ)) x
    ((isClosed_localSubalgebra d (J : Set Γ)).preimage (spinFinsetExpectation d J).continuous)
    fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ spinFinsetExpectation d J (strictEmbed d w) ∈ localSubalgebra d (J : Set Γ)) z
    fun K M ↦ ?_
  rw [← finsetEmbed_apply, spinFinsetExpectation_finsetEmbed, localSubalgebra_finset]
  exact Set.mem_range_self _

/-- `CStarAlgebra.spinFinsetExpectation` commutes with `*`. -/
theorem spinFinsetExpectation_star [DecidableEq Γ] (J : Finset Γ) (x : QuasiLocalSiteAlgebra d) :
    spinFinsetExpectation d J (star x) = star (spinFinsetExpectation d J x) := by
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun y ↦ spinFinsetExpectation d J (star y) = star (spinFinsetExpectation d J y)) x
    (isClosed_eq ((spinFinsetExpectation d J).continuous.comp continuous_star)
      (continuous_star.comp (spinFinsetExpectation d J).continuous)) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ spinFinsetExpectation d J (star (strictEmbed d w)) =
      star (spinFinsetExpectation d J (strictEmbed d w))) z fun K M ↦ ?_
  rw [← finsetEmbed_apply, ← map_star (finsetEmbed d K), spinFinsetExpectation_finsetEmbed,
    spinFinsetExpectation_finsetEmbed, ← map_star (finsetEmbed d J), ← matrixPartialTrace_star,
    ← map_star (finsetMatrixTransition d _)]

/-- `CStarAlgebra.spinFinsetExpectation` satisfies the bimodule property over
`localSubalgebra d (J : Set Γ)`. -/
theorem spinFinsetExpectation_mul_mul [DecidableEq Γ] (J : Finset Γ)
    {a b : QuasiLocalSiteAlgebra d} (ha : a ∈ localSubalgebra d (J : Set Γ))
    (x : QuasiLocalSiteAlgebra d) (hb : b ∈ localSubalgebra d (J : Set Γ)) :
    spinFinsetExpectation d J (a * x * b) = a * spinFinsetExpectation d J x * b := by
  rw [localSubalgebra_finset] at ha hb
  obtain ⟨A, rfl⟩ := ha; obtain ⟨B, rfl⟩ := hb
  change spinFinsetExpectation d J (finsetEmbed d J A * x * finsetEmbed d J B) =
    finsetEmbed d J A * spinFinsetExpectation d J x * finsetEmbed d J B
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun y ↦ spinFinsetExpectation d J (finsetEmbed d J A * y * finsetEmbed d J B) =
      finsetEmbed d J A * spinFinsetExpectation d J y * finsetEmbed d J B) x
    (isClosed_eq ((spinFinsetExpectation d J).continuous.comp
      ((continuous_mul_const _).comp (continuous_const_mul _)))
      ((continuous_mul_const _).comp ((continuous_const_mul _).comp
        (spinFinsetExpectation d J).continuous))) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ spinFinsetExpectation d J
      (finsetEmbed d J A * strictEmbed d w * finsetEmbed d J B) =
      finsetEmbed d J A * spinFinsetExpectation d J (strictEmbed d w) * finsetEmbed d J B) z
    fun K M ↦ ?_
  rw [← finsetEmbed_apply, ← finsetEmbed_finsetMatrixTransition d Finset.subset_union_left A,
    ← finsetEmbed_finsetMatrixTransition d Finset.subset_union_right M,
    ← finsetEmbed_finsetMatrixTransition d Finset.subset_union_left B,
    ← map_mul, ← map_mul, spinFinsetExpectation_finsetEmbed_of_subset d Finset.subset_union_left,
    spinFinsetExpectation_finsetEmbed_of_subset d Finset.subset_union_left,
    matrixPartialTrace_mul_mul, map_mul, map_mul,
    finsetEmbed_finsetMatrixTransition d Finset.subset_union_left A,
    finsetEmbed_finsetMatrixTransition d Finset.subset_union_left B]

/-- `CStarAlgebra.spinFinsetExpectation` fixes `localSubalgebra d (J : Set Γ)`. -/
theorem spinFinsetExpectation_eq_self [DecidableEq Γ] (J : Finset Γ)
    {a : QuasiLocalSiteAlgebra d} (ha : a ∈ localSubalgebra d (J : Set Γ)) :
    spinFinsetExpectation d J a = a := by
  simpa using spinFinsetExpectation_mul_mul d J ha 1 (one_mem _)

/-- `CStarAlgebra.spinFinsetExpectation` preserves positivity. -/
theorem spinFinsetExpectation_nonneg [DecidableEq Γ] (J : Finset Γ)
    {x : QuasiLocalSiteAlgebra d} (hx : 0 ≤ x) : 0 ≤ spinFinsetExpectation d J x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ 0 ≤ spinFinsetExpectation d J (star u * u)) y
    (CStarAlgebra.isClosed_nonneg.preimage
      ((spinFinsetExpectation d J).continuous.comp (continuous_star.mul continuous_id))) fun z ↦ ?_
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ 0 ≤ spinFinsetExpectation d J (star (strictEmbed d w) * strictEmbed d w)) z
    fun K M ↦ ?_
  rw [← finsetEmbed_apply, ← map_star, ← map_mul, spinFinsetExpectation_finsetEmbed]
  have hpos : 0 ≤ matrixPartialTrace d (Finset.subset_union_left : J ⊆ J ∪ K)
      (finsetMatrixTransition d Finset.subset_union_right (star M * M)) := by
    refine matrixPartialTrace_nonneg d Finset.subset_union_left ?_
    rw [map_mul, map_star]; exact star_mul_self_nonneg _
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos
  rw [hB, map_mul, map_star]; exact star_mul_self_nonneg _

/-- `CStarAlgebra.spinFinsetExpectation d J` is a conditional expectation onto
`localSubalgebra d (J : Set Γ)` in the sense of `StarSubalgebra.IsConditionalExpectation`. -/
theorem isConditionalExpectation_localSubalgebra_spinFinsetExpectation [DecidableEq Γ]
    (J : Finset Γ) :
    (localSubalgebra d (J : Set Γ)).IsConditionalExpectation
      (spinFinsetExpectation d J).toLinearMap :=
  (StarSubalgebra.isConditionalExpectation_iff _ _).mpr
    ⟨spinFinsetExpectation_one d J, spinFinsetExpectation_mem_localSubalgebra d J,
      spinFinsetExpectation_star d J, fun _ ha x _ hb ↦ spinFinsetExpectation_mul_mul d J ha x hb⟩

/-- Any element approximately commuting with unitaries outside `J` is approximated by its local
conditional expectation `spinFinsetExpectation d J x`. -/
theorem norm_spinFinsetExpectation_sub_le [DecidableEq Γ] (J : Finset Γ)
    {x : QuasiLocalSiteAlgebra d} {ε : ℝ}
    (hcomm : ∀ u ∈ localSubalgebra d (J : Set Γ)ᶜ, u ∈ unitary (QuasiLocalSiteAlgebra d) →
      ‖u * x - x * u‖ ≤ ε) :
    ‖spinFinsetExpectation d J x - x‖ ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hδ : 0 < η / 4 := by positivity
  obtain ⟨y, hy, hyx⟩ := (dense_iUnion_range_finsetEmbed d).exists_dist_lt x hδ
  rw [dist_eq_norm, norm_sub_rev] at hyx
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hy
  obtain ⟨K₀, M₀, hy⟩ := hy
  change finsetEmbed d K₀ M₀ = y at hy
  subst hy
  let K : Finset Γ := J ∪ K₀
  let M := finsetMatrixTransition d (Finset.subset_union_right : K₀ ⊆ K) M₀
  let y' := finsetEmbed d K M
  have hy' : y' = finsetEmbed d K₀ M₀ :=
    finsetEmbed_finsetMatrixTransition d Finset.subset_union_right M₀
  have hy'x : ‖y' - x‖ < η / 4 := hy'.symm ▸ hyx
  have hJK : J ⊆ K := Finset.subset_union_left
  let D := Fintype.card (SpinConfigRest d J K)
  have hDpos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  let u (p : Fin D × Fin D) : QuasiLocalSiteAlgebra d := finsetEmbed d K (restWeylUnitary d p)
  have hu_mem (p : Fin D × Fin D) : u p ∈ localSubalgebra d (J : Set Γ)ᶜ :=
    finsetEmbed_restWeylUnitary_mem d p
  have hu_unit (p : Fin D × Fin D) : u p ∈ unitary (QuasiLocalSiteAlgebra d) :=
    starAlgHom_mem_unitary (finsetEmbed d K) (restWeylUnitary_mem_unitary d p)
  have hu_norm (p : Fin D × Fin D) : ‖u p‖ = 1 := by
    have h2 : ‖u p‖ * ‖u p‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, (Unitary.mem_iff.mp (hu_unit p)).1, norm_one]
    exact (mul_self_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg (u p)])
  have hE_twirl : spinFinsetExpectation d J y' - y' =
      ((D : ℂ) ^ 2)⁻¹ • ∑ p : Fin D × Fin D, (u p * y' - y' * u p) * star (u p) := by
    rw [spinFinsetExpectation_finsetEmbed_of_subset d hJK,
      ← finsetEmbed_finsetMatrixTransition d hJK (matrixPartialTrace d hJK M),
      finsetMatrixTransition_matrixPartialTrace, map_smul, map_sum]
    have hcard : (Fintype.card (Fin D × Fin D) : ℂ) = (D : ℂ) ^ 2 := by simp [pow_two]
    have hy_sum : y' = ((D : ℂ) ^ 2)⁻¹ • ∑ _ : Fin D × Fin D, y' := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hcard, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast hDpos.ne'), one_smul]
    conv_lhs => rhs; rw [hy_sum]
    rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, map_mul, map_star]
    have hunit : u p * star (u p) = 1 := (Unitary.mem_iff.mp (hu_unit p)).2
    calc u p * y' * star (u p) - y'
      _ = u p * y' * star (u p) - y' * (u p * star (u p)) := by rw [hunit, mul_one]
      _ = (u p * y' - y' * u p) * star (u p) := by noncomm_ring
  have hterm (p : Fin D × Fin D) : ‖(u p * y' - y' * u p) * star (u p)‖ ≤ ε + 2 * (η / 4) := by
    have hcomm_p := hcomm (u p) (hu_mem p) (hu_unit p)
    have hid :
        u p * y' - y' * u p = (u p * x - x * u p) + u p * (y' - x) + (x - y') * u p := by
      noncomm_ring
    calc ‖(u p * y' - y' * u p) * star (u p)‖
      _ ≤ ‖u p * y' - y' * u p‖ * ‖star (u p)‖ := norm_mul_le _ _
      _ = ‖u p * y' - y' * u p‖ := by rw [norm_star, hu_norm, mul_one]
      _ ≤ ‖u p * x - x * u p‖ + ‖u p * (y' - x)‖ + ‖(x - y') * u p‖ := by
        rw [hid]
        calc ‖(u p * x - x * u p) + u p * (y' - x) + (x - y') * u p‖
          _ ≤ ‖(u p * x - x * u p) + u p * (y' - x)‖ + ‖(x - y') * u p‖ := norm_add_le _ _
          _ ≤ ‖u p * x - x * u p‖ + ‖u p * (y' - x)‖ + ‖(x - y') * u p‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ ε + ‖u p‖ * ‖y' - x‖ + ‖x - y'‖ * ‖u p‖ :=
        add_le_add (add_le_add hcomm_p (norm_mul_le _ _)) (norm_mul_le _ _)
      _ = ε + 2 * ‖y' - x‖ := by rw [hu_norm, one_mul, mul_one, norm_sub_rev x y']; ring
      _ ≤ ε + 2 * (η / 4) := by linarith
  have hy'_err : ‖spinFinsetExpectation d J y' - y'‖ ≤ ε + 2 * (η / 4) := by
    rw [hE_twirl, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((D : ℝ) ^ 2)⁻¹ * ‖∑ p : Fin D × Fin D, (u p * y' - y' * u p) * star (u p)‖
      _ ≤ ((D : ℝ) ^ 2)⁻¹ * ∑ p : Fin D × Fin D, ‖(u p * y' - y' * u p) * star (u p)‖ := by
        gcongr; exact norm_sum_le _ _
      _ ≤ ((D : ℝ) ^ 2)⁻¹ * ∑ _ : Fin D × Fin D, (ε + 2 * (η / 4)) := by
        gcongr; exact hterm _
      _ = ε + 2 * (η / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, ← pow_two, inv_mul_cancel_left₀ hDpos.ne']
  have hEx_err : ‖spinFinsetExpectation d J x - spinFinsetExpectation d J y'‖ ≤ ‖y' - x‖ := by
    rw [← map_sub]
    exact (norm_spinFinsetExpectation_apply_le d J (x - y')).trans_eq (norm_sub_rev x y')
  calc ‖spinFinsetExpectation d J x - x‖
    _ = ‖(spinFinsetExpectation d J x - spinFinsetExpectation d J y') +
        (spinFinsetExpectation d J y' - y') + (y' - x)‖ := by congr 1; abel
    _ ≤ ‖spinFinsetExpectation d J x - spinFinsetExpectation d J y'‖ +
        ‖spinFinsetExpectation d J y' - y'‖ + ‖y' - x‖ := by
      refine (norm_add_le _ _).trans ?_
      gcongr; exact norm_add_le _ _
    _ ≤ ‖y' - x‖ + (ε + 2 * (η / 4)) + ‖y' - x‖ :=
      add_le_add (add_le_add hEx_err hy'_err) le_rfl
    _ ≤ ε + η := by linarith

/-- `CStarAlgebra.spinFinsetExpectation` is idempotent. -/
@[simp]
theorem spinFinsetExpectation_idem [DecidableEq Γ] (J : Finset Γ) (x : QuasiLocalSiteAlgebra d) :
    spinFinsetExpectation d J (spinFinsetExpectation d J x) = spinFinsetExpectation d J x :=
  spinFinsetExpectation_eq_self d J (spinFinsetExpectation_mem_localSubalgebra d J x)

/-- On every finite algebra `localSubalgebra d K` containing `J`, `spinFinsetExpectation d J` is
realized as a finite average of unitary conjugations from `localSubalgebra d (K \ J)`. -/
theorem exists_unitary_spinFinsetExpectation_eq_average [DecidableEq Γ] {J K : Finset Γ}
    (hJK : J ⊆ K) :
    ∃ (n : ℕ) (_ : NeZero n) (u : Fin n → unitary (QuasiLocalSiteAlgebra d)),
      (∀ p, (u p : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d ((K \ J : Finset Γ) : Set Γ)) ∧
        ∀ x ∈ localSubalgebra d (K : Set Γ),
          spinFinsetExpectation d J x =
            (n : ℂ)⁻¹ • ∑ p : Fin n,
              (u p : QuasiLocalSiteAlgebra d) * x * star (u p : QuasiLocalSiteAlgebra d) := by
  let D := Fintype.card (SpinConfigRest d J K)
  have hne : NeZero (D * D) := ⟨Nat.mul_ne_zero (NeZero.ne D) (NeZero.ne D)⟩
  let uFin : Fin (D * D) → unitary (QuasiLocalSiteAlgebra d) := fun idx ↦
    let p := finProdFinEquiv.symm idx
    ⟨finsetEmbed d K (restWeylUnitary d p),
      starAlgHom_mem_unitary (finsetEmbed d K) (restWeylUnitary_mem_unitary d p)⟩
  refine ⟨D * D, hne, uFin, fun idx ↦ ?_, fun x hx ↦ ?_⟩
  · let p := finProdFinEquiv.symm idx
    let eR := Fintype.equivFin (SpinConfigRest d J K)
    change finsetEmbed d K (restWeylUnitary d p) ∈ localSubalgebra d ((K \ J : Finset Γ) : Set Γ)
    have h1 : finsetEmbed d K (restWeylUnitary d p) =
        finsetEmbed d (K \ J) (CStarMatrix.reindexₐ ℂ ℂ eR.symm (weylUnitary _ p.1 p.2)) :=
      finsetEmbed_finsetMatrixTransition d (Finset.sdiff_subset : K \ J ⊆ K) _
    rw [h1, localSubalgebra_finset]
    exact Set.mem_range_self _
  · rw [localSubalgebra_finset] at hx
    obtain ⟨M, hM⟩ := hx
    change finsetEmbed d K M = x at hM
    subst hM
    rw [spinFinsetExpectation_finsetEmbed_of_subset d hJK,
      ← finsetEmbed_finsetMatrixTransition d hJK (matrixPartialTrace d hJK M),
      finsetMatrixTransition_matrixPartialTrace, map_smul, map_sum]
    have hsum :
        (∑ p : Fin D × Fin D,
          finsetEmbed d K (restWeylUnitary d p * M * star (restWeylUnitary d p))) =
        ∑ idx : Fin (D * D),
          (uFin idx : QuasiLocalSiteAlgebra d) * finsetEmbed d K M *
            star (uFin idx : QuasiLocalSiteAlgebra d) := by
      rw [← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [map_mul, map_mul, map_star]
    rw [hsum]
    congr 1
    simp [D, pow_two]

/-- An element commuting with `localSubalgebra d (J : Set Γ)ᶜ` is fixed by
`spinFinsetExpectation d J`. -/
theorem spinFinsetExpectation_eq_self_of_commute [DecidableEq Γ] (J : Finset Γ)
    {x : QuasiLocalSiteAlgebra d} (hcomm : ∀ u ∈ localSubalgebra d (J : Set Γ)ᶜ, Commute u x) :
    spinFinsetExpectation d J x = x := by
  have hle : ‖spinFinsetExpectation d J x - x‖ ≤ 0 :=
    norm_spinFinsetExpectation_sub_le d J fun u hu _ ↦ by
      rw [sub_eq_zero.mpr (hcomm u hu).eq, norm_zero]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end PartialTraceAndExpectation

end CStarAlgebra
