module

public import PaperLib.NumberTheory.DiophantineApproximation.Vojta.Basic
public import TauCeti.NumberTheory.Height.Polynomial.Basic

import PaperLib.NumberTheory.Height.SubspaceCovering
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.Polynomial.Factor
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime

/-!
# Bounded-Degree Point Counting on $\mathbb{P}^1(\overline{k})$

This module proves canonical finiteness, two-sided polynomial growth bounds in the multiplicative
Weil height, and exponential lower bounds in the logarithmic Weil height for points of bounded
relative degree over a number field $k$ on $\mathbb{P}^1(\overline{k})$.

## Main declarations
* `PaperLib.NumberField.projLineBoundedDegMulSet`, `PaperLib.NumberField.projLineBoundedDegLogSet`,
  `PaperLib.NumberField.projLineBoundedDegMulCount`,
  `PaperLib.NumberField.projLineBoundedDegLogCount`.
* `PaperLib.NumberField.finite_setOf_finrank_le_and_absMulHeight₁_le`,
  `PaperLib.NumberField.finite_setOf_finrank_le_and_absLogHeight₁_le`,
  `PaperLib.NumberField.finite_projLineBoundedDegMulSet`,
  `PaperLib.NumberField.finite_projLineBoundedDegLogSet`.
* `PaperLib.NumberField.mulHeight_minpoly_le_two_mul_absMulHeight₁_pow`,
  `PaperLib.NumberField.absMulHeight1_pow_le_two_pow_mul_mulHeight_minpoly`.
* `PaperLib.NumberField.exists_absMulHeight₁_count_upper_bound`,
  `PaperLib.NumberField.exists_projLineBoundedDegMulCount_upper_bound`,
  `PaperLib.NumberField.exists_absMulHeight₁_count_lower_bound`,
  `PaperLib.NumberField.exists_projLineBoundedDegMulCount_lower_bound`,
  `PaperLib.NumberField.exists_absMulHeight₁_count_bounds`,
  `PaperLib.NumberField.exists_projLineBoundedDegMulCount_bounds`.
* `PaperLib.NumberField.floor_exp_le_ncard_absLogHeight₁_le`,
  `PaperLib.NumberField.exp_le_ncard_absLogHeight₁_le`,
  `PaperLib.NumberField.floor_exp_le_projLineBoundedDegLogCount`,
  `PaperLib.NumberField.exp_le_projLineBoundedDegLogCount`,
  `PaperLib.NumberField.not_exists_poly_bound_absLogHeight₁_count`,
  `PaperLib.NumberField.not_exists_poly_bound_projLineBoundedDegLogCount`,
  `PaperLib.NumberField.projLineBoundedDegMulCount_rat_one_one`.

## References
* W. M. Schmidt, *Northcott's theorem on heights. I. A general estimate*, Monatsh. Math. 115
  (1993), 169–181.
* D. Masser and J. D. Vaaler, *Counting algebraic numbers with large height. II*, Trans. Amer.
  Math. Soc. 359 (2007), 427–445.
* S.-I. Ih, *Algebraic points on the projective line*, J. Korean Math. Soc. 45 (2008), 1635–1646.
-/
public section
open scoped IntermediateField LinearAlgebra.Projectivization NumberField nonZeroDivisors
open Height IsDedekindDomain Module NumberField Polynomial Real
namespace PaperLib.NumberField
/-! ### Part 1: Bounded-degree point sets and counting functions on $\mathbb{P}^1(\overline{k})$ -/

section BoundedDegDefs

variable (k : Type*) [Field k] [CharZero k]

private instance instFiniteDimensionalAdjoinAlgebraicClosure (α : AlgebraicClosure k) :
    FiniteDimensional k k⟮α⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)

/-- The set of points in $\mathbb{P}^1(\overline{k}) \simeq \mathrm{Option}(\overline{k})$ of
relative degree at most `r` over `k` and multiplicative Weil height at most `T`. -/
def projLineBoundedDegMulSet (r : ℕ) (T : ℝ) : Set (Option (AlgebraicClosure k)) :=
  {p | Option.casesOn p (1 ≤ r ∧ 1 ≤ T)
    fun α ↦ Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}

/-- Defining equation for `PaperLib.NumberField.projLineBoundedDegMulSet`. -/
theorem projLineBoundedDegMulSet_def (r : ℕ) (T : ℝ) :
    projLineBoundedDegMulSet k r T =
      {p | Option.casesOn p (1 ≤ r ∧ 1 ≤ T)
        fun α ↦ Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T} := by rw [projLineBoundedDegMulSet]

/-- The set of points in $\mathbb{P}^1(\overline{k}) \simeq \mathrm{Option}(\overline{k})$ of
relative degree at most `r` over `k` and logarithmic Weil height at most `T`. -/
def projLineBoundedDegLogSet (r : ℕ) (T : ℝ) : Set (Option (AlgebraicClosure k)) :=
  {p | Option.casesOn p (1 ≤ r ∧ 0 ≤ T)
    fun α ↦ Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}

/-- Defining equation for `PaperLib.NumberField.projLineBoundedDegLogSet`. -/
theorem projLineBoundedDegLogSet_def (r : ℕ) (T : ℝ) :
    projLineBoundedDegLogSet k r T =
      {p | Option.casesOn p (1 ≤ r ∧ 0 ≤ T)
        fun α ↦ Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T} := by rw [projLineBoundedDegLogSet]

/-- Counting function $N_{\mathrm{mul}}(\mathbb{P}^1_{\overline{k}}; r; T)$ for points on
$\mathbb{P}^1(\overline{k})$ of relative degree at most `r` over `k` and multiplicative Weil
height at most `T`. -/
noncomputable def projLineBoundedDegMulCount (r : ℕ) (T : ℝ) : ℕ :=
  (projLineBoundedDegMulSet k r T).ncard

/-- Defining equation for `PaperLib.NumberField.projLineBoundedDegMulCount`. -/
theorem projLineBoundedDegMulCount_def (r : ℕ) (T : ℝ) :
    projLineBoundedDegMulCount k r T = (projLineBoundedDegMulSet k r T).ncard := by
  rw [projLineBoundedDegMulCount]

/-- Counting function $N_{\mathrm{log}}(\mathbb{P}^1_{\overline{k}}; r; T)$ for points on
$\mathbb{P}^1(\overline{k})$ of relative degree at most `r` over `k` and logarithmic Weil height
at most `T`. -/
noncomputable def projLineBoundedDegLogCount (r : ℕ) (T : ℝ) : ℕ :=
  (projLineBoundedDegLogSet k r T).ncard

/-- Defining equation for `PaperLib.NumberField.projLineBoundedDegLogCount`. -/
theorem projLineBoundedDegLogCount_def (r : ℕ) (T : ℝ) :
    projLineBoundedDegLogCount k r T = (projLineBoundedDegLogSet k r T).ncard := by
  rw [projLineBoundedDegLogCount]

variable {k}

@[simp, grind =] theorem none_mem_projLineBoundedDegMulSet {r : ℕ} {T : ℝ} :
    none ∈ projLineBoundedDegMulSet k r T ↔ 1 ≤ r ∧ 1 ≤ T := by
  rw [projLineBoundedDegMulSet_def]; rfl

@[simp, grind =] theorem some_mem_projLineBoundedDegMulSet {α : AlgebraicClosure k} {r : ℕ}
    {T : ℝ} : some α ∈ projLineBoundedDegMulSet k r T ↔
      Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T := by
  rw [projLineBoundedDegMulSet_def]; rfl

@[simp, grind =] theorem none_mem_projLineBoundedDegLogSet {r : ℕ} {T : ℝ} :
    none ∈ projLineBoundedDegLogSet k r T ↔ 1 ≤ r ∧ 0 ≤ T := by
  rw [projLineBoundedDegLogSet_def]; rfl

@[simp, grind =] theorem some_mem_projLineBoundedDegLogSet {α : AlgebraicClosure k} {r : ℕ}
    {T : ℝ} : some α ∈ projLineBoundedDegLogSet k r T ↔
      Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T := by
  rw [projLineBoundedDegLogSet_def]; rfl

@[simp] theorem projLineBoundedDegMulSet_zero (T : ℝ) : projLineBoundedDegMulSet k 0 T = ∅ := by
  ext (_ | α); · simp
  · simp [not_le_of_gt (Module.finrank_pos (R := k) (M := k⟮α⟯))]

/-- When `T < 1`, no point on $\mathbb{P}^1(\overline{k})$ has multiplicative Weil height `≤ T`. -/
theorem projLineBoundedDegMulSet_eq_empty_of_lt_one {r : ℕ} {T : ℝ} (hT : T < 1) :
    projLineBoundedDegMulSet k r T = ∅ := by
  ext (_ | α); · simp [not_le_of_gt hT]
  · simp only [some_mem_projLineBoundedDegMulSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hht; linarith [one_le_absMulHeight₁ α]

/-- Monotonicity of `projLineBoundedDegMulSet` in both the degree bound and the height bound. -/
theorem projLineBoundedDegMulSet_mono {r₁ r₂ : ℕ} {T₁ T₂ : ℝ} (hr : r₁ ≤ r₂) (hT : T₁ ≤ T₂) :
    projLineBoundedDegMulSet k r₁ T₁ ⊆ projLineBoundedDegMulSet k r₂ T₂ := by
  rintro (_ | α) ⟨h1, h2⟩ <;> exact ⟨h1.trans hr, h2.trans hT⟩

/-- Exact correspondence `projLineBoundedDegLogSet k r T = projLineBoundedDegMulSet k r (exp T)`. -/
theorem projLineBoundedDegLogSet_eq_mulSet_exp (r : ℕ) (T : ℝ) :
    projLineBoundedDegLogSet k r T = projLineBoundedDegMulSet k r (Real.exp T) := by
  ext (_ | α); · simp [Real.one_le_exp_iff]
  · simp only [some_mem_projLineBoundedDegLogSet, some_mem_projLineBoundedDegMulSet, absLogHeight₁,
      Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_absMulHeight₁ α))]

@[simp] theorem projLineBoundedDegLogSet_zero (T : ℝ) : projLineBoundedDegLogSet k 0 T = ∅ := by
  rw [projLineBoundedDegLogSet_eq_mulSet_exp, projLineBoundedDegMulSet_zero]

/-- When `T < 0`, no point on $\mathbb{P}^1(\overline{k})$ has logarithmic Weil height `≤ T`. -/
theorem projLineBoundedDegLogSet_eq_empty_of_neg {r : ℕ} {T : ℝ} (hT : T < 0) :
    projLineBoundedDegLogSet k r T = ∅ := by
  rw [projLineBoundedDegLogSet_eq_mulSet_exp]
  exact projLineBoundedDegMulSet_eq_empty_of_lt_one (Real.exp_lt_one_iff.mpr hT)

/-- Monotonicity of `projLineBoundedDegLogSet` in both the degree bound and the height bound. -/
theorem projLineBoundedDegLogSet_mono {r₁ r₂ : ℕ} {T₁ T₂ : ℝ} (hr : r₁ ≤ r₂) (hT : T₁ ≤ T₂) :
    projLineBoundedDegLogSet k r₁ T₁ ⊆ projLineBoundedDegLogSet k r₂ T₂ := by
  rw [projLineBoundedDegLogSet_eq_mulSet_exp, projLineBoundedDegLogSet_eq_mulSet_exp]
  exact projLineBoundedDegMulSet_mono hr (Real.exp_le_exp.mpr hT)

@[simp] theorem projLineBoundedDegMulCount_zero (T : ℝ) :
    projLineBoundedDegMulCount k 0 T = 0 := by simp [projLineBoundedDegMulCount_def]

/-- When `T < 1`, the multiplicative bounded-degree count vanishes. -/
theorem projLineBoundedDegMulCount_eq_zero_of_lt_one {r : ℕ} {T : ℝ} (hT : T < 1) :
    projLineBoundedDegMulCount k r T = 0 := by
  rw [projLineBoundedDegMulCount_def, projLineBoundedDegMulSet_eq_empty_of_lt_one hT,
    Set.ncard_empty]

@[simp] theorem projLineBoundedDegLogCount_eq_mulCount_exp (r : ℕ) (T : ℝ) :
    projLineBoundedDegLogCount k r T = projLineBoundedDegMulCount k r (Real.exp T) := by
  rw [projLineBoundedDegLogCount_def, projLineBoundedDegMulCount_def,
    projLineBoundedDegLogSet_eq_mulSet_exp]

/-- At relative degree bound `r = 0`, `projLineBoundedDegLogCount` vanishes. -/
theorem projLineBoundedDegLogCount_zero (T : ℝ) :
    projLineBoundedDegLogCount k 0 T = 0 := by simp

/-- When `T < 0`, the logarithmic bounded-degree count vanishes. -/
theorem projLineBoundedDegLogCount_eq_zero_of_neg {r : ℕ} {T : ℝ} (hT : T < 0) :
    projLineBoundedDegLogCount k r T = 0 := by
  rw [projLineBoundedDegLogCount_eq_mulCount_exp]
  exact projLineBoundedDegMulCount_eq_zero_of_lt_one (Real.exp_lt_one_iff.mpr hT)

end BoundedDegDefs

/-! ### Part 2: Northcott finiteness over `k` and affine-projective count decomposition -/

section Finiteness

variable (k : Type*) [Field k] [NumberField k]

/-- **Northcott finiteness over `k` (multiplicative height)**: in `AlgebraicClosure k`, there are
only finitely many elements `α` of relative degree `[k(α) : k] ≤ r` and `absMulHeight₁ α ≤ T`. -/
theorem finite_setOf_finrank_le_and_absMulHeight₁_le (r : ℕ) (T : ℝ) :
    {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.Finite := by
  refine (TauCeti.finite_setOf_absMulHeight₁_le (Module.finrank ℚ k * r) T).subset ?_
  rintro α ⟨hdeg, hht⟩
  have : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.trans ℚ k (AlgebraicClosure k)
  have hα_alg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  refine ⟨hα_alg, ?_, hht⟩
  have : FiniteDimensional ℚ k⟮α⟯ := Module.Finite.trans (R := ℚ) k k⟮α⟯
  let ι : ℚ⟮α⟯ →ₐ[ℚ] k⟮α⟯ :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx := x.2; rw [IntermediateField.mem_adjoin_simple_iff] at hx ⊢
        obtain ⟨p, s, hp⟩ := hx
        exact ⟨p.map (algebraMap ℚ k), s.map (algebraMap ℚ k),
          by simpa [Polynomial.aeval_map_algebraMap] using hp⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ by ext; simp }
  calc (minpoly ℚ α).natDegree
      = Module.finrank ℚ ℚ⟮α⟯ := (IntermediateField.adjoin.finrank hα_alg.isIntegral).symm
    _ ≤ Module.finrank ℚ k⟮α⟯ :=
        LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
    _ = Module.finrank ℚ k * Module.finrank k k⟮α⟯ := (Module.finrank_mul_finrank ℚ k k⟮α⟯).symm
    _ ≤ Module.finrank ℚ k * r := Nat.mul_le_mul_left _ hdeg

/-- **Northcott finiteness over `k` (logarithmic height)**: in `AlgebraicClosure k`, there are
only finitely many elements `α` of relative degree `[k(α) : k] ≤ r` and `absLogHeight₁ α ≤ T`. -/
theorem finite_setOf_finrank_le_and_absLogHeight₁_le (r : ℕ) (T : ℝ) :
    {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}.Finite :=
  (finite_setOf_finrank_le_and_absMulHeight₁_le k r (Real.exp T)).subset fun α ⟨hdeg, hht⟩ ↦
    ⟨hdeg, (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_absMulHeight₁ α))).mp hht⟩

/-- Finiteness of `projLineBoundedDegMulSet k r T` over any number field `k`. -/
theorem finite_projLineBoundedDegMulSet (r : ℕ) (T : ℝ) :
    (projLineBoundedDegMulSet k r T).Finite := by
  refine ((finite_setOf_finrank_le_and_absMulHeight₁_le k r T).image some |>.insert none).subset ?_
  rintro (_ | α) hp
  · exact Set.mem_insert none _
  · exact Set.mem_insert_of_mem none ⟨α, hp, rfl⟩

/-- Finiteness of `projLineBoundedDegLogSet k r T` over any number field `k`. -/
theorem finite_projLineBoundedDegLogSet (r : ℕ) (T : ℝ) :
    (projLineBoundedDegLogSet k r T).Finite := by
  rw [projLineBoundedDegLogSet_eq_mulSet_exp]
  exact finite_projLineBoundedDegMulSet k r (Real.exp T)

variable {k}

/-- For `1 ≤ r` and `1 ≤ T`, `projLineBoundedDegMulCount k r T` equals the affine bounded-degree
count plus `1` (accounting for the point at infinity `none`). -/
theorem projLineBoundedDegMulCount_eq_ncard_add_one {r : ℕ} {T : ℝ} (hr : 1 ≤ r) (hT : 1 ≤ T) :
    projLineBoundedDegMulCount k r T =
      {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.ncard + 1 := by
  set A := {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}
  have heq : projLineBoundedDegMulSet k r T = insert none (some '' A) := by
    ext p; rcases p with _ | α
    · simp [hr, hT]
    · simp [A]
  rw [projLineBoundedDegMulCount_def, heq,
    Set.ncard_insert_of_notMem (by simp) ((finite_setOf_finrank_le_and_absMulHeight₁_le k r T).image
      some), Set.ncard_image_of_injective A (Option.some_injective (AlgebraicClosure k))]

/-- For `1 ≤ r` and `0 ≤ T`, `projLineBoundedDegLogCount k r T` equals the affine bounded-degree
logarithmic-height count plus `1`. -/
theorem projLineBoundedDegLogCount_eq_ncard_add_one {r : ℕ} {T : ℝ} (hr : 1 ≤ r) (hT : 0 ≤ T) :
    projLineBoundedDegLogCount k r T =
      {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}.ncard + 1 := by
  rw [projLineBoundedDegLogCount_eq_mulCount_exp,
    projLineBoundedDegMulCount_eq_ncard_add_one hr (Real.one_le_exp hT)]
  congr 2; ext α
  simp only [Set.mem_ofPred_eq, absLogHeight₁,
    Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_absMulHeight₁ α))]

/-- Monotonicity of `projLineBoundedDegMulCount` over a number field `k`. -/
theorem projLineBoundedDegMulCount_mono {r₁ r₂ : ℕ} {T₁ T₂ : ℝ} (hr : r₁ ≤ r₂) (hT : T₁ ≤ T₂) :
    projLineBoundedDegMulCount k r₁ T₁ ≤ projLineBoundedDegMulCount k r₂ T₂ :=
  Set.ncard_le_ncard (projLineBoundedDegMulSet_mono hr hT) (finite_projLineBoundedDegMulSet k r₂ T₂)

/-- Monotonicity of `projLineBoundedDegLogCount` over a number field `k`. -/
theorem projLineBoundedDegLogCount_mono {r₁ r₂ : ℕ} {T₁ T₂ : ℝ} (hr : r₁ ≤ r₂) (hT : T₁ ≤ T₂) :
    projLineBoundedDegLogCount k r₁ T₁ ≤ projLineBoundedDegLogCount k r₂ T₂ :=
  Set.ncard_le_ncard (projLineBoundedDegLogSet_mono hr hT) (finite_projLineBoundedDegLogSet k r₂ T₂)

end Finiteness

/-! ### Part 3: Minimal polynomial height vs. absolute Weil height -/

section MinpolyHeight

variable {k : Type*} [Field k] [NumberField k]

private lemma absMulHeight₁_eq_of_minpoly_over_eq {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [CharZero E₁] [CharZero E₂] [Algebra k E₁] [Algebra k E₂] {α : E₁} {β : E₂}
    (hα : IsIntegral k α) (hβ : IsIntegral k β) (hmp : minpoly k α = minpoly k β) :
    absMulHeight₁ α = absMulHeight₁ β := by
  let e : k⟮α⟯ ≃ₐ[k] k⟮β⟯ :=
    (IntermediateField.adjoinRootEquivAdjoin k hα).symm.trans <|
      (AdjoinRoot.algEquivOfEq k _ _ hmp).trans (IntermediateField.adjoinRootEquivAdjoin k hβ)
  have he : e (IntermediateField.AdjoinSimple.gen k α) =
      IntermediateField.AdjoinSimple.gen k β := by
    simp [e, IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen,
      AdjoinRoot.algEquivOfEq_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  have h1 : absMulHeight₁ α = absMulHeight₁ (IntermediateField.AdjoinSimple.gen k α) := by
    have hmap := absMulHeight₁_map (algebraMap k⟮α⟯ E₁) (IntermediateField.AdjoinSimple.gen k α)
    rwa [IntermediateField.AdjoinSimple.algebraMap_gen] at hmap
  have h2 : absMulHeight₁ β = absMulHeight₁ (IntermediateField.AdjoinSimple.gen k β) := by
    have hmap := absMulHeight₁_map (algebraMap k⟮β⟯ E₂) (IntermediateField.AdjoinSimple.gen k β)
    rwa [IntermediateField.AdjoinSimple.algebraMap_gen] at hmap
  have h3 : absMulHeight₁ (IntermediateField.AdjoinSimple.gen k β) =
      absMulHeight₁ (IntermediateField.AdjoinSimple.gen k α) := by
    rw [← he]; exact absMulHeight₁_map e.toRingHom (IntermediateField.AdjoinSimple.gen k α)
  rw [h1, h2, h3]

private lemma mulHeight_prod_X_sub_C_le {L : Type*} [Field L] [NumberField L] (s : Finset L) :
    (∏ β ∈ s, (X - C β)).mulHeight ≤
      (2 : ℝ) ^ (Module.finrank ℚ L * s.card) * ∏ β ∈ s, (X - C β).mulHeight := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hstep := Polynomial.mulHeight_mul_le (X - C a) (∏ β ∈ s, (X - C β))
    have hmin_le : ((min (X - C a).natDegree (∏ β ∈ s, (X - C β)).natDegree + 1 : ℕ) : ℝ) ≤ 2 := by
      have : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
      exact_mod_cast (by omega :
        min (X - C a).natDegree (∏ β ∈ s, (X - C β)).natDegree + 1 ≤ 2)
    have hpow_le : ((min (X - C a).natDegree (∏ β ∈ s, (X - C β)).natDegree + 1 : ℕ) : ℝ) ^
        Height.totalWeight L ≤ (2 : ℝ) ^ Module.finrank ℚ L := by
      rw [totalWeight_eq_finrank]; exact pow_le_pow_left₀ (by positivity) hmin_le _
    have h1_pos : 0 < (X - C a).mulHeight := Polynomial.mulHeight_pos _
    have h2_pos : 0 < (∏ β ∈ s, (X - C β)).mulHeight := Polynomial.mulHeight_pos _
    calc ((X - C a) * ∏ β ∈ s, (X - C β)).mulHeight
        ≤ (2 : ℝ) ^ Module.finrank ℚ L * (X - C a).mulHeight *
            (∏ β ∈ s, (X - C β)).mulHeight :=
          hstep.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_le h1_pos.le) h2_pos.le)
      _ ≤ (2 : ℝ) ^ Module.finrank ℚ L * (X - C a).mulHeight *
            ((2 : ℝ) ^ (Module.finrank ℚ L * s.card) * ∏ β ∈ s, (X - C β).mulHeight) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 : ℝ) ^ (Module.finrank ℚ L * (s.card + 1)) *
            ((X - C a).mulHeight * ∏ β ∈ s, (X - C β).mulHeight) := by
          rw [mul_add, mul_one, pow_add]; ring

private lemma mulHeight_map_algebraMap_eq_pow {L : Type*} [Field L] [NumberField L] [Algebra k L]
    (p : k[X]) :
    (p.map (algebraMap k L)).mulHeight = p.mulHeight ^ Module.finrank k L := by
  let n : ℕ := p.natDegree + 1; have hn : p.natDegree < n := Nat.lt_succ_self _
  rw [Polynomial.mulHeight_eq_coeff_of_natDegree_lt p hn,
    Polynomial.mulHeight_eq_coeff_of_natDegree_lt _ (lt_of_le_of_lt Polynomial.natDegree_map_le hn),
    show (fun i : Fin n ↦ (p.map (algebraMap k L)).coeff i) =
      algebraMap k L ∘ fun i : Fin n ↦ p.coeff i from funext fun _ ↦ Polynomial.coeff_map _ _,
    NumberField.mulHeight_algebraMap]

private lemma exists_minpoly_splitting_prod_roots (α : AlgebraicClosure k) :
    ∃ s : Finset (minpoly k α).SplittingField,
      (minpoly k α).map (algebraMap k (minpoly k α).SplittingField) = ∏ β ∈ s, (X - C β) ∧
        s.card = Module.finrank k k⟮α⟯ ∧
        ∀ β ∈ s, (X - C β).mulHeight =
          absMulHeight₁ α ^ Module.finrank ℚ (minpoly k α).SplittingField := by
  classical
  set p := minpoly k α; set L := p.SplittingField
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hp_mon : p.Monic := minpoly.monic hα_int
  have hp_irr : Irreducible p := minpoly.irreducible hα_int
  have hs_split : (p.map (algebraMap k L)).Splits := SplittingField.splits p
  have hnodup : (p.map (algebraMap k L)).roots.Nodup :=
    Polynomial.nodup_roots hp_irr.separable.map
  let s : Finset L := (p.map (algebraMap k L)).roots.toFinset
  have hprod : p.map (algebraMap k L) = ∏ β ∈ s, (X - C β) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    simpa using hs_split.eq_prod_roots_of_monic (hp_mon.map (algebraMap k L))
  have hcard : s.card = Module.finrank k k⟮α⟯ := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hs_split.natDegree_eq_card_roots,
      hp_mon.natDegree_map, (IntermediateField.adjoin.finrank hα_int).symm]
  refine ⟨s, hprod, hcard, fun β hβ ↦ ?_⟩
  have hroot : Polynomial.aeval β p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots (hp_mon.map _).ne_zero).mp (Multiset.mem_toFinset.mp hβ)
  have hmp : p = minpoly k β := minpoly.eq_of_irreducible_of_monic hp_irr hroot hp_mon
  have hht_eq : absMulHeight₁ β = absMulHeight₁ α :=
    (absMulHeight₁_eq_of_minpoly_over_eq hα_int (Algebra.IsIntegral.isIntegral β) hmp).symm
  rw [Polynomial.mulHeight_X_sub_C, ← hht_eq, absMulHeight₁_eq_rpow β,
    Real.rpow_inv_natCast_pow (mulHeight₁_nonneg β) Module.finrank_pos.ne']

/-- The relative coefficient height of `minpoly k α` over `k` is bounded by
`(2 * absMulHeight₁ α) ^ ([k : ℚ] * [k(α) : k])`. -/
theorem mulHeight_minpoly_le_two_mul_absMulHeight₁_pow (α : AlgebraicClosure k) :
    (minpoly k α).mulHeight ≤
      (2 * absMulHeight₁ α) ^ (Module.finrank ℚ k * Module.finrank k k⟮α⟯) := by
  set p := minpoly k α; set L := p.SplittingField
  set d := Module.finrank k k⟮α⟯; set m := Module.finrank ℚ k; set N := Module.finrank k L
  have hN_pos : 0 < N := Module.finrank_pos
  have hα_pos : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
  have hmN : Module.finrank ℚ L = m * N := (Module.finrank_mul_finrank ℚ k L).symm
  obtain ⟨s, hprod, hcard, hfactor_ht⟩ := exists_minpoly_splitting_prod_roots α
  have hL_le : (p.map (algebraMap k L)).mulHeight ≤
      (2 : ℝ) ^ (Module.finrank ℚ L * d) * absMulHeight₁ α ^ (Module.finrank ℚ L * d) := by
    rw [hprod]
    calc (∏ β ∈ s, (X - C β)).mulHeight
        ≤ (2 : ℝ) ^ (Module.finrank ℚ L * s.card) * ∏ β ∈ s, (X - C β).mulHeight :=
          mulHeight_prod_X_sub_C_le s
      _ = (2 : ℝ) ^ (Module.finrank ℚ L * d) * ∏ _β ∈ s, absMulHeight₁ α ^ Module.finrank ℚ L := by
          rw [hcard]
          exact congrArg ((2 : ℝ) ^ (Module.finrank ℚ L * d) * ·) (Finset.prod_congr rfl hfactor_ht)
      _ = (2 : ℝ) ^ (Module.finrank ℚ L * d) * absMulHeight₁ α ^ (Module.finrank ℚ L * d) := by
          rw [Finset.prod_const, hcard, ← pow_mul]
  rw [mulHeight_map_algebraMap_eq_pow p, hmN] at hL_le
  have hpow : p.mulHeight ^ N ≤ ((2 * absMulHeight₁ α) ^ (m * d)) ^ N :=
    hL_le.trans_eq (by rw [← mul_pow, show m * N * d = m * d * N by ring, pow_mul])
  exact le_of_pow_le_pow_left₀ hN_pos.ne' (by positivity) hpow

/-- Reverse Gelfond bound relating `absMulHeight₁ α` to the coefficient height of `minpoly k α`
over `k`: `absMulHeight₁ α ^ ([k : ℚ] * [k(α) : k]) ≤ 2 ^ ([k : ℚ] * [k(α) : k]) * H_k(p_α)`. -/
theorem absMulHeight1_pow_le_two_pow_mul_mulHeight_minpoly (α : AlgebraicClosure k) :
    absMulHeight₁ α ^ (Module.finrank ℚ k * Module.finrank k k⟮α⟯) ≤
      (2 : ℝ) ^ (Module.finrank ℚ k * Module.finrank k k⟮α⟯) * (minpoly k α).mulHeight := by
  set p := minpoly k α; set L := p.SplittingField
  set d := Module.finrank k k⟮α⟯; set m := Module.finrank ℚ k; set N := Module.finrank k L
  have hN_pos : 0 < N := Module.finrank_pos
  have hp_pos : 0 < p.mulHeight := Polynomial.mulHeight_pos p
  have hmN : Module.finrank ℚ L = m * N := (Module.finrank_mul_finrank ℚ k L).symm
  obtain ⟨s, hprod, hcard, hfactor_ht⟩ := exists_minpoly_splitting_prod_roots α
  have hdegL : (∏ β ∈ s, (X - C β)).natDegree = d := by
    rw [← hprod, (minpoly.monic (Algebra.IsIntegral.isIntegral α)).natDegree_map,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)).symm]
  have hgelf := Polynomial.prod_mulHeight_le_two_pow_mul_mulHeight_prod s (fun β : L ↦ X - C β)
    (fun β _ ↦ Polynomial.X_sub_C_ne_zero β)
  rw [hdegL, ← hprod, mulHeight_map_algebraMap_eq_pow p,
    Finset.prod_congr rfl hfactor_ht, Finset.prod_const, hcard, ← pow_mul, hmN] at hgelf
  have hpow : (absMulHeight₁ α ^ (m * d)) ^ N ≤ ((2 : ℝ) ^ (m * d) * p.mulHeight) ^ N := by
    calc (absMulHeight₁ α ^ (m * d)) ^ N
        = absMulHeight₁ α ^ (m * N * d) := by rw [← pow_mul, show m * d * N = m * N * d by ring]
      _ ≤ (2 : ℝ) ^ (m * N * d) * p.mulHeight ^ N := hgelf
      _ = ((2 : ℝ) ^ (m * d) * p.mulHeight) ^ N := by
          rw [mul_pow, ← pow_mul, show m * d * N = m * N * d by ring]
  exact le_of_pow_le_pow_left₀ hN_pos.ne' (by positivity) hpow

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`NumberField.absMulHeight1_pow_le_two_pow_mul_mulHeight_minpoly`. -/
theorem absMulHeight₁_pow_le_two_pow_mul_mulHeight_minpoly (α : AlgebraicClosure k) :
    absMulHeight₁ α ^ (Module.finrank ℚ k * Module.finrank k k⟮α⟯) ≤
      (2 : ℝ) ^ (Module.finrank ℚ k * Module.finrank k k⟮α⟯) * (minpoly k α).mulHeight :=
  absMulHeight1_pow_le_two_pow_mul_mulHeight_minpoly α

end MinpolyHeight

/-! ### Part 4: Polynomial upper bound (`≤ C₂ * T ^ (m * r * (r + 1))`) -/

section UpperBound

variable (k : Type*) [Field k] [NumberField k]

private lemma monic_coeff_tuple_ne_zero {F : Type*} [Field F] {r : ℕ} {f : F[X]}
    (hf_mon : f.Monic) (hf_deg : f.natDegree ≤ r) :
    (fun i : Fin (r + 1) ↦ f.coeff i) ≠ 0 := fun h0 ↦
  one_ne_zero (hf_mon.coeff_natDegree ▸ congrFun h0 ⟨f.natDegree, Nat.lt_succ_of_le hf_deg⟩)

private lemma monic_eq_of_proj_coeff_eq {F : Type*} [Field F] {r : ℕ} {f₁ f₂ : F[X]}
    (h₁_mon : f₁.Monic) (h₂_mon : f₂.Monic) (h₁_deg : f₁.natDegree ≤ r) (h₂_deg : f₂.natDegree ≤ r)
    (heq : Projectivization.mk F (fun i : Fin (r + 1) ↦ f₁.coeff i)
        (monic_coeff_tuple_ne_zero h₁_mon h₁_deg) =
      Projectivization.mk F (fun i : Fin (r + 1) ↦ f₂.coeff i)
        (monic_coeff_tuple_ne_zero h₂_mon h₂_deg)) : f₁ = f₂ := by
  rw [Projectivization.mk_eq_mk_iff'] at heq; obtain ⟨c, hc⟩ := heq
  have hc_ne : c ≠ 0 := fun hc0 ↦ monic_coeff_tuple_ne_zero h₁_mon h₁_deg
    (by rw [← hc, hc0, zero_smul])
  have hcoeff (n : ℕ) (hn : n ≤ r) : c * f₂.coeff n = f₁.coeff n :=
    congrFun hc ⟨n, Nat.lt_succ_of_le hn⟩
  have hdeg_eq : f₁.natDegree = f₂.natDegree := by
    rcases lt_trichotomy f₁.natDegree f₂.natDegree with hlt | heq_d | hgt
    · exfalso; have h := hcoeff f₂.natDegree h₂_deg
      rw [h₂_mon.coeff_natDegree, mul_one, Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at h
      exact hc_ne h
    · exact heq_d
    · exfalso; have h := hcoeff f₁.natDegree h₁_deg
      rw [h₁_mon.coeff_natDegree, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero] at h
      exact one_ne_zero h.symm
  have hc1 : c = 1 := by
    have h := hcoeff f₁.natDegree h₁_deg
    rwa [hdeg_eq, h₂_mon.coeff_natDegree, mul_one, ← hdeg_eq, h₁_mon.coeff_natDegree] at h
  ext n; by_cases hn : n ≤ r
  · have h := hcoeff n hn; rw [hc1, one_mul] at h; exact h.symm
  · push Not at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₁_deg.trans_lt hn),
      Polynomial.coeff_eq_zero_of_natDegree_lt (h₂_deg.trans_lt hn)]

/-- **Polynomial upper bound on bounded-degree algebraic numbers**: for every number field `k` and
`r ≥ 1`, there exists `C₂ > 0` such that
`#{α ∈ k̄ | [k(α) : k] ≤ r, H(α) ≤ T} ≤ C₂ * T ^ ([k : ℚ] * r * (r + 1))` for all `T ≥ 1`. -/
theorem exists_absMulHeight₁_count_upper_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ T : ℝ, 1 ≤ T →
      ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.ncard : ℝ) ≤
        C₂ * T ^ (Module.finrank ℚ k * r * (r + 1)) := by
  classical
  set m : ℕ := Module.finrank ℚ k
  obtain ⟨C_sch, hC_sch, hsch⟩ := exists_ncard_proj_mulHeight_le_bound k r
  refine ⟨(r : ℝ) * C_sch * 2 ^ (m * r * (r + 1)), by positivity, fun T hT ↦ ?_⟩
  set A := {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}
  have hAfin_set : A.Finite := finite_setOf_finrank_le_and_absMulHeight₁_le k r T
  set Afin := hAfin_set.toFinset; set B : ℝ := (2 * T) ^ (m * r)
  have hB_ge1 : 1 ≤ B := one_le_pow₀ (by linarith)
  set P : Set (ℙ k (Fin (r + 1) → k)) := {q | q.mulHeight ≤ B}
  have hPfin_set : P.Finite := Northcott.finite_le (h := Projectivization.mulHeight) B
  let defaultProj : ℙ k (Fin (r + 1) → k) := Projectivization.mk k
    (fun i : Fin (r + 1) ↦ (1 : k[X]).coeff i)
    (monic_coeff_tuple_ne_zero Polynomial.monic_one (by simp))
  let φ : AlgebraicClosure k → ℙ k (Fin (r + 1) → k) := fun α ↦
    if hdeg : (minpoly k α).natDegree ≤ r then Projectivization.mk k
      (fun i : Fin (r + 1) ↦ (minpoly k α).coeff i)
      (monic_coeff_tuple_ne_zero (minpoly.monic (Algebra.IsIntegral.isIntegral α)) hdeg)
    else defaultProj
  have hdeg_of_mem (α : AlgebraicClosure k) (hα : α ∈ Afin) : (minpoly k α).natDegree ≤ r := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    exact (hAfin_set.mem_toFinset.mp hα).1
  have hφ_mem (α : AlgebraicClosure k) (hα : α ∈ Afin) : φ α ∈ P := by
    have hdeg := hdeg_of_mem α hα; have hht := (hAfin_set.mem_toFinset.mp hα).2
    have hα_pos : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
    change (φ α).mulHeight ≤ B
    have hφ_eq : φ α = Projectivization.mk k (fun i : Fin (r + 1) ↦ (minpoly k α).coeff i)
        (monic_coeff_tuple_ne_zero (minpoly.monic (Algebra.IsIntegral.isIntegral α)) hdeg) := by
      simp only [φ, hdeg, ↓reduceDIte]
    rw [hφ_eq, Projectivization.mulHeight_mk,
      ← Polynomial.mulHeight_eq_coeff_of_natDegree_lt (minpoly k α) (Nat.lt_succ_of_le hdeg)]
    exact (mulHeight_minpoly_le_two_mul_absMulHeight₁_pow α).trans
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left m (hAfin_set.mem_toFinset.mp hα).1)))
  have hfiber (q : ℙ k (Fin (r + 1) → k)) (hq : q ∈ Afin.image φ) :
      (Afin.filter fun α ↦ φ α = q).card ≤ r := by
    obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hq; have hdeg₀ := hdeg_of_mem α₀ hα₀
    have hmon₀ : (minpoly k α₀).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α₀)
    have hsub : Afin.filter (fun α ↦ φ α = φ α₀) ⊆
        ((minpoly k α₀).aroots (AlgebraicClosure k)).toFinset := fun α hα ↦ by
      obtain ⟨hαA, hφα⟩ := Finset.mem_filter.mp hα; have hdeg := hdeg_of_mem α hαA
      have hmon : (minpoly k α).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
      simp only [φ, hdeg, hdeg₀, ↓reduceDIte] at hφα
      rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨hmon₀.ne_zero, monic_eq_of_proj_coeff_eq hmon hmon₀ hdeg hdeg₀ hφα ▸ minpoly.aeval k α⟩
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (IsAlgClosed.card_aroots_eq_natDegree.trans_le hdeg₀))
  have himg_le : (Afin.image φ).card ≤ P.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun q hq ↦ by
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hq; exact hφ_mem α hα) hPfin_set
  rw [Set.ncard_eq_toFinset_card A hAfin_set]
  calc (Afin.card : ℝ) ≤ (r : ℝ) * ((Afin.image φ).card : ℝ) := by
        exact_mod_cast Finset.card_le_mul_card_image Afin r hfiber
    _ ≤ (r : ℝ) * (P.ncard : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast himg_le) (Nat.cast_nonneg r)
    _ ≤ (r : ℝ) * (C_sch * B ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left (hsch B hB_ge1) (Nat.cast_nonneg r)
    _ = (r : ℝ) * C_sch * 2 ^ (m * r * (r + 1)) * T ^ (m * r * (r + 1)) := by
        dsimp only [B]; rw [← pow_mul, mul_pow]; ring

/-- **Polynomial upper bound on $\mathbb{P}^1(\overline{k})$**: for every number field `k` and
`r ≥ 1`, there exists `C₂ > 0` such that
`(projLineBoundedDegMulCount k r T : ℝ) ≤ C₂ * T ^ ([k : ℚ] * r * (r + 1))` for all `T ≥ 1`. -/
theorem exists_projLineBoundedDegMulCount_upper_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ T : ℝ, 1 ≤ T →
      (projLineBoundedDegMulCount k r T : ℝ) ≤
        C₂ * T ^ (Module.finrank ℚ k * r * (r + 1)) := by
  obtain ⟨C₀, hC₀, hup⟩ := exists_absMulHeight₁_count_upper_bound k hr
  refine ⟨C₀ + 1, by positivity, fun T hT ↦ ?_⟩
  rw [projLineBoundedDegMulCount_eq_ncard_add_one hr hT, Nat.cast_add, Nat.cast_one]
  linarith [hup T hT, (one_le_pow₀ hT : (1 : ℝ) ≤ T ^ (Module.finrank ℚ k * r * (r + 1)))]

end UpperBound

section LowerBound

private lemma natCast_absNorm_mem_ideal {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} : (I.absNorm : 𝓞 K) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
  exact card_nsmul_eq_zero' (x := (1 : 𝓞 K ⧸ I))

private lemma coeff_sum_monomial_fin {R : Type*} [Semiring R] {r : ℕ}
    (v : Fin (r + 1) → R) (n : ℕ) :
    (∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (v j)).coeff n =
      if hn : n < r + 1 then v ⟨n, hn⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]; by_cases hn : n < r + 1
  · simp only [hn, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨n, hn⟩]; · simp
    · intro j _ hj; rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne' fun hval ↦ hj (Fin.ext hval)
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · simp only [hn, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne' fun hval ↦ hn (hval ▸ j.isLt)

private lemma lower_iSup_infinitePlace_of_house_le_tuple {K : Type*} [Field K] [NumberField K]
    {r : ℕ} {y : Fin (r + 1) → 𝓞 K} (hy : y ≠ 0) {C : ℝ} (hC : 1 ≤ C)
    (hhouse : ∀ i, NumberField.house (y i : K) ≤
      C * Height.mulHeight (fun j ↦ (y j : K)) ^ (Module.finrank ℚ K : ℝ)⁻¹)
    (w : InfinitePlace K) :
    C ^ (-(Module.finrank ℚ K : ℝ)) *
        Height.mulHeight (fun j ↦ (y j : K)) ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤
      ⨆ i, w (y i : K) := by
  classical
  set d : ℕ := Module.finrank ℚ K; have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set H : ℝ := Height.mulHeight (fun j ↦ (y j : K)); have hH_pos : 0 < H := Height.mulHeight_pos _
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC
  have hspan_ne : Ideal.span (Set.range y) ≠ ⊥ := fun hbot ↦ hy <| funext fun i ↦
    Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_range_self i))
  have hN_ge : (1 : ℝ) ≤ (Ideal.span (Set.range y)).absNorm := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨Ideal.span (Set.range y), mem_nonZeroDivisors_iff_ne_zero.mpr hspan_ne⟩
  have hprod_ge : H ≤ ∏ w' : InfinitePlace K, (⨆ i, w' (y i : K)) ^ w'.mult := by
    rw [← NumberField.mulHeight_mul_absNorm_span_range y]
    exact le_mul_of_one_le_right hH_pos.le hN_ge
  set B : ℝ := C * H ^ (d : ℝ)⁻¹; have hB_pos : 0 < B := by positivity
  have hw_le (w' : InfinitePlace K) : ⨆ i, w' (y i : K) ≤ B := ciSup_le fun i ↦ by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (NumberField.norm_embedding_le_house (y i : K) w'.embedding).trans (hhouse i)
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun w' : InfinitePlace K ↦ (⨆ i, w' (y i : K)) ^ w'.mult) (Finset.mem_univ w)
  have hsum_erase : ∑ w' ∈ Finset.univ.erase w, w'.mult = d - w.mult := by
    have h := Finset.add_sum_erase Finset.univ (fun w' : InfinitePlace K ↦ w'.mult)
      (Finset.mem_univ w)
    rw [InfinitePlace.sum_mult_eq] at h; omega
  have hmw_le_d : w.mult ≤ d := by
    dsimp only [d]; rw [← InfinitePlace.sum_mult_eq]
    exact Finset.single_le_sum (f := fun w' : InfinitePlace K ↦ w'.mult)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
  have herase_le : ∏ w' ∈ Finset.univ.erase w, (⨆ i, w' (y i : K)) ^ w'.mult ≤ B ^ (d - w.mult) :=
    (Finset.prod_le_prod₀ (fun w' _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w' _) _)
      fun w' _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w' _) (hw_le w') _).trans_eq
      (by rw [Finset.prod_pow_eq_pow_sum, hsum_erase])
  have hmw_ge1 : (1 : ℝ) ≤ (w.mult : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero w.mult_ne_zero
  have hsup_nn : 0 ≤ ⨆ i, w (y i : K) := Real.iSup_nonneg_of_nonnegHomClass w _
  have hkey : H ≤ (⨆ i, w (y i : K)) ^ w.mult * B ^ (d - w.mult) :=
    (hprod_ge.trans_eq hsplit.symm).trans (by gcongr)
  have hpow_le : (C ^ (-(d : ℝ)) * H ^ (d : ℝ)⁻¹) ^ w.mult ≤ (⨆ i, w (y i : K)) ^ w.mult := by
    have hBd : B ^ (d - w.mult) = C ^ (d - w.mult) * H ^ (((d - w.mult : ℕ) : ℝ) / (d : ℝ)) := by
      dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast (H ^ (d : ℝ)⁻¹) (d - w.mult),
        ← Real.rpow_mul hH_pos.le, inv_mul_eq_div]
    have hH_split : H ^ ((w.mult : ℝ) / d) * H ^ (((d - w.mult : ℕ) : ℝ) / d) = H := by
      rw [← Real.rpow_add hH_pos, ← add_div, Nat.cast_sub hmw_le_d, add_sub_cancel,
        div_self hd_ne, Real.rpow_one]
    have hC_step : C ^ (-(d : ℝ) * (w.mult : ℝ)) * C ^ (d - w.mult) ≤ 1 := by
      rw [← Real.rpow_natCast C (d - w.mult), ← Real.rpow_add hC_pos]
      have hd_sub : ((d - w.mult : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d w.mult
      exact Real.rpow_le_one_of_one_le_of_nonpos hC
        (by linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hmw_ge1])
    have hmul_le : (C ^ (-(d : ℝ)) * H ^ (d : ℝ)⁻¹) ^ w.mult * B ^ (d - w.mult) ≤ H := by
      rw [mul_pow, ← Real.rpow_natCast (C ^ (-(d : ℝ))) w.mult, ← Real.rpow_mul hC_pos.le,
        ← Real.rpow_natCast (H ^ (d : ℝ)⁻¹) w.mult, ← Real.rpow_mul hH_pos.le,
        inv_mul_eq_div, hBd]
      calc C ^ (-(d : ℝ) * (w.mult : ℝ)) * H ^ ((w.mult : ℝ) / d) *
              (C ^ (d - w.mult) * H ^ (((d - w.mult : ℕ) : ℝ) / d))
          = (C ^ (-(d : ℝ) * (w.mult : ℝ)) * C ^ (d - w.mult)) *
              (H ^ ((w.mult : ℝ) / d) * H ^ (((d - w.mult : ℕ) : ℝ) / d)) := by ring
        _ = (C ^ (-(d : ℝ) * (w.mult : ℝ)) * C ^ (d - w.mult)) * H := by rw [hH_split]
        _ ≤ H := (mul_le_mul_of_nonneg_right hC_step hH_pos.le).trans_eq (one_mul H)
    exact le_of_mul_le_mul_right (hmul_le.trans hkey) (pow_pos hB_pos _)
  exact le_of_pow_le_pow_left₀ w.mult_ne_zero hsup_nn hpow_le

private lemma exists_lower_ncard_coset_house_le (K : Type*) [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (γ : 𝓞 K) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      c * R ^ Module.finrank ℚ K ≤
        (({x : 𝓞 K | x - γ ∈ I ∧ NumberField.house (x : K) ≤ R}).ncard : ℝ) := by
  set d : ℕ := Module.finrank ℚ K
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
  let b : Module.Basis (Fin d) ℤ (𝓞 K) :=
    (Module.Free.chooseBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq hcard_idx)
  set N : ℕ := I.absNorm
  have hN_pos : 0 < N := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  have hN_mem : (N : 𝓞 K) ∈ I := natCast_absNorm_mem_ideal
  let M₀ : ℝ := 1 + (N : ℝ) * ∑ j : Fin d, NumberField.house (b j : K)
  have hM₀_ge : 1 ≤ M₀ := by
    have : 0 ≤ ∑ j : Fin d, NumberField.house (b j : K) :=
      Finset.sum_nonneg fun j _ ↦ NumberField.house_nonneg (b j : K)
    have : 0 ≤ (N : ℝ) * ∑ j : Fin d, NumberField.house (b j : K) := by positivity
    linarith
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos hM₀_ge
  let Hγ : ℝ := NumberField.house (γ : K); let R₀ : ℝ := max (2 * Hγ) (2 * M₀)
  have hR₀_ge : 1 ≤ R₀ := by linarith [le_max_right (2 * Hγ) (2 * M₀)]
  refine ⟨(2 * M₀)⁻¹ ^ d, by positivity, R₀, hR₀_ge, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (hR₀_ge.trans hR)
  have hHγ_le : 2 * Hγ ≤ R := (le_max_left _ _).trans hR
  let q : ℕ := ⌊(R / 2) / M₀⌋₊
  have hq_lt : (R / 2) / M₀ < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_le : (q : ℝ) ≤ (R / 2) / M₀ := Nat.floor_le (by positivity)
  let φ : (Fin d → Fin (q + 1)) → 𝓞 K := fun v ↦ γ + (N : 𝓞 K) * ∑ j : Fin d, (v j : ℤ) • b j
  have hφ_inj : Function.Injective φ := fun v₁ v₂ heq ↦ by
    have hsum_eq : ∑ j : Fin d, (v₁ j : ℤ) • b j = ∑ j : Fin d, (v₂ j : ℤ) • b j :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne') (add_left_cancel heq)
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
    have hzero : ∑ j : Fin d, ((v₁ j : ℤ) - (v₂ j : ℤ)) • b j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hsum_eq
    funext j; have hj := hlin (fun j ↦ (v₁ j : ℤ) - (v₂ j : ℤ)) hzero j; exact Fin.ext (by omega)
  have hφ_mem (v : Fin d → Fin (q + 1)) :
      φ v - γ ∈ I ∧ NumberField.house (φ v : K) ≤ R := by
    refine ⟨by simp only [φ, add_sub_cancel_left]; exact I.mul_mem_right _ hN_mem, ?_⟩
    rw [NumberField.house, pi_norm_le_iff_of_nonneg hR_pos.le]; intro σ
    have hval : σ (φ v : K) =
        σ (γ : K) + (N : ℂ) * ∑ j : Fin d, ((v j : ℕ) : ℂ) * σ (b j : K) := by
      simp [φ, map_add, map_mul, map_sum, zsmul_eq_mul]
    have hsum_norm : ‖∑ j : Fin d, ((v j : ℕ) : ℂ) * σ (b j : K)‖ ≤
        (q : ℝ) * ∑ j : Fin d, NumberField.house (b j : K) := by
      calc ‖∑ j : Fin d, ((v j : ℕ) : ℂ) * σ (b j : K)‖
          ≤ ∑ j : Fin d, ‖((v j : ℕ) : ℂ) * σ (b j : K)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, (q : ℝ) * NumberField.house (b j : K) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_natCast]
              exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (v j).isLt)
                (NumberField.norm_embedding_le_house (b j : K) σ)
                (norm_nonneg _) (Nat.cast_nonneg q)
        _ = (q : ℝ) * ∑ j : Fin d, NumberField.house (b j : K) := (Finset.mul_sum _ _ _).symm
    calc ‖canonicalEmbedding K (φ v : K) σ‖
        = ‖σ (γ : K) + (N : ℂ) * ∑ j : Fin d, ((v j : ℕ) : ℂ) * σ (b j : K)‖ := by rw [← hval]; rfl
      _ ≤ ‖σ (γ : K)‖ + ‖(N : ℂ)‖ * ‖∑ j : Fin d, ((v j : ℕ) : ℂ) * σ (b j : K)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ Hγ + (N : ℝ) * ((q : ℝ) * ∑ j : Fin d, NumberField.house (b j : K)) := by
          rw [Complex.norm_natCast]
          exact add_le_add (NumberField.norm_embedding_le_house (γ : K) σ)
            (mul_le_mul_of_nonneg_left hsum_norm (Nat.cast_nonneg N))
      _ = Hγ + (q : ℝ) * ((N : ℝ) * ∑ j : Fin d, NumberField.house (b j : K)) := by ring
      _ ≤ Hγ + (q : ℝ) * M₀ := by gcongr; dsimp only [M₀]; linarith
      _ ≤ Hγ + ((R / 2) / M₀) * M₀ := by gcongr
      _ = Hγ + R / 2 := by rw [div_mul_cancel₀ _ hM₀_pos.ne']
      _ ≤ R := by linarith
  have hfin : {x : 𝓞 K | x - γ ∈ I ∧ NumberField.house (x : K) ≤ R}.Finite :=
    (RingOfIntegers.finite_house_le K R).subset fun _ hx ↦ hx.2
  have hcard_le : (q + 1) ^ d ≤ {x : 𝓞 K | x - γ ∈ I ∧ NumberField.house (x : K) ≤ R}.ncard := by
    calc (q + 1) ^ d = (Set.univ : Set (Fin d → Fin (q + 1))).ncard := by
          rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      _ = (φ '' Set.univ).ncard := (Set.ncard_image_of_injective _ hφ_inj).symm
      _ ≤ {x : 𝓞 K | x - γ ∈ I ∧ NumberField.house (x : K) ≤ R}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨v, -, rfl⟩; exact hφ_mem v) hfin
  calc (2 * M₀)⁻¹ ^ d * R ^ d = ((R / 2) / M₀) ^ d := by rw [div_div, div_eq_inv_mul, mul_pow]
    _ ≤ ((q : ℝ) + 1) ^ d := pow_le_pow_left₀ (by positivity) hq_lt.le d
    _ = (((q + 1) ^ d : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (({x : 𝓞 K | x - γ ∈ I ∧ NumberField.house (x : K) ≤ R}).ncard : ℝ) := by
        exact_mod_cast hcard_le

private lemma projSpace_fiber_card_le {K : Type*} [Field K] [NumberField K] {r : ℕ}
    [DecidableEq (ℙ K (Fin (r + 1) → K))] {Ch C₁ C_rep B : ℝ} {M : ℕ}
    (hC₁_ge : 1 ≤ C₁) (hC_rep_le : C_rep ≤ C₁) (hM1 : 1 ≤ M) (hB_pos : 0 < B)
    (hhouse_hi : ∀ R : ℝ, 1 ≤ R →
      (({β : 𝓞 K | NumberField.house (β : K) ≤ R}).ncard : ℝ) ≤ Ch * R ^ Module.finrank ℚ K)
    (hrep : ∀ x : Fin (r + 1) → K, x ≠ 0 → ∃ y : Fin (r + 1) → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ i, (y i : K) = c * x i) ∧
      (∀ i, NumberField.house (y i : K) ≤
        C_rep * Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹) ∧
      (Ideal.span (Set.range y)).absNorm ≤ M)
    {Afin : Finset (Fin (r + 1) → 𝓞 K)}
    (hAfin_house : ∀ v ∈ Afin, ∀ i : Fin (r + 1),
      NumberField.house (v i : K) ≤ B ^ (Module.finrank ℚ K : ℝ)⁻¹)
    (hAfin_ne : ∀ v ∈ Afin, v ≠ 0) (projOf : (Fin (r + 1) → 𝓞 K) → ℙ K (Fin (r + 1) → K))
    (hprojOf : ∀ (v : Fin (r + 1) → 𝓞 K) (hv : (fun i ↦ (v i : K)) ≠ 0),
      projOf v = Projectivization.mk K (fun i ↦ (v i : K)) hv)
    {p : ℙ K (Fin (r + 1) → K)} (hpB : p.mulHeight ≤ B) :
    let d := Module.finrank ℚ K
    ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤
      Ch * ((M : ℝ) * C₁ ^ d) ^ d * B / p.mulHeight := by
  set d : ℕ := Module.finrank ℚ K; have hd_pos : 0 < d := Module.finrank_pos
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁_ge
  have hC₂_ge : 1 ≤ (M : ℝ) * C₁ ^ d :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM1) (one_le_pow₀ hC₁_ge)
  obtain ⟨y, ⟨c, hc0, hyc⟩, hy_house, hy_norm⟩ := hrep p.rep p.rep_ne_zero
  have hy_ne : y ≠ 0 := fun h0 ↦ p.rep_ne_zero <| funext fun i ↦ by
    have hi := hyc i
    rw [h0, Pi.zero_apply, RingOfIntegers.coe_eq_algebraMap, map_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hc0
  have hyK_eq : (fun i ↦ (y i : K)) = c • p.rep := funext hyc
  have hy_ht : Height.mulHeight (fun i ↦ (y i : K)) = p.mulHeight := by
    rw [hyK_eq, Height.mulHeight_smul_eq_mulHeight p.rep hc0,
      ← Projectivization.mulHeight_mk p.rep_ne_zero, p.mk_rep]
  have hI_ne : Ideal.span (Set.range y) ≠ ⊥ := fun hbot ↦ hy_ne <| funext fun i ↦
    Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_range_self i))
  set N : ℕ := (Ideal.span (Set.range y)).absNorm
  have hN_pos : 0 < N := Ideal.absNorm_pos_of_nonZeroDivisors
    ⟨Ideal.span (Set.range y), mem_nonZeroDivisors_iff_ne_zero.mpr hI_ne⟩
  obtain ⟨s_lin, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (natCast_absNorm_mem_ideal (I := Ideal.span (Set.range y)))
  let zMap : (Fin (r + 1) → 𝓞 K) → 𝓞 K := fun v ↦ ∑ i : Fin (r + 1), s_lin i * v i
  have hratio (v : Fin (r + 1) → 𝓞 K) (hv : v ∈ Afin.filter fun v ↦ projOf v = p) :
      ∃ t : K, t ≠ 0 ∧ (∀ i, (v i : K) = t * (y i : K)) ∧ (zMap v : K) = t * (N : K) := by
    obtain ⟨hvA, hvp⟩ := Finset.mem_filter.mp hv
    have hvK : (fun i ↦ (v i : K)) ≠ 0 :=
      mt RingOfIntegers.coe_tuple_eq_zero_iff.mp (hAfin_ne v hvA)
    have hmk_eq : Projectivization.mk K (fun i ↦ (v i : K)) hvK = p := by rwa [hprojOf v hvK] at hvp
    have hyK_ne : (fun i ↦ (y i : K)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hy_ne
    have hp_eq_y : p = Projectivization.mk K (fun i ↦ (y i : K)) hyK_ne := by
      rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨c⁻¹, by rw [hyK_eq, inv_smul_smul₀ hc0]⟩
    rw [hp_eq_y, Projectivization.mk_eq_mk_iff'] at hmk_eq; obtain ⟨u, hu⟩ := hmk_eq
    have hvu (i : Fin (r + 1)) : (v i : K) = u * (y i : K) := (congrFun hu i).symm
    refine ⟨u, fun h0 ↦ hvK (by rw [← hu, h0, zero_smul]), hvu, ?_⟩
    have hhr : (N : K) = ∑ i : Fin (r + 1), (s_lin i : K) * (y i : K) := by
      simpa [map_sum, smul_eq_mul, map_mul] using (congrArg (algebraMap (𝓞 K) K) hr).symm
    calc (zMap v : K) = ∑ i : Fin (r + 1), (s_lin i : K) * (u * (y i : K)) := by
          simp only [zMap, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap, hvu]
      _ = u * ∑ i : Fin (r + 1), (s_lin i : K) * (y i : K) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = u * (N : K) := by rw [← hhr]
  have hz_inj : Set.InjOn zMap (Afin.filter fun v ↦ projOf v = p : Set (Fin (r + 1) → 𝓞 K)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨t₁, -, hv₁_eq, hz₁⟩ := hratio v₁ hv₁; obtain ⟨t₂, -, hv₂_eq, hz₂⟩ := hratio v₂ hv₂
    have ht_eq : t₁ = t₂ :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne') (by rw [← hz₁, ← hz₂, heq])
    funext i; exact RingOfIntegers.coe_injective (by
      rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        hv₁_eq i, hv₂_eq i, ht_eq])
  set Rz : ℝ := (M : ℝ) * C₁ ^ d * (B / p.mulHeight) ^ (d : ℝ)⁻¹
  have hRz_ge : 1 ≤ Rz := one_le_mul_of_one_le_of_one_le hC₂_ge
    (Real.one_le_rpow ((one_le_div p.mulHeight_pos).mpr hpB) (by positivity))
  have hz_mem (v : Fin (r + 1) → 𝓞 K) (hv : v ∈ Afin.filter fun v ↦ projOf v = p) :
      NumberField.house (zMap v : K) ≤ Rz := by
    obtain ⟨t, -, hv_eq, hz_eq⟩ := hratio v hv
    rw [NumberField.house, pi_norm_le_iff_of_nonneg (by positivity)]; intro σ
    let w : InfinitePlace K := InfinitePlace.mk σ
    have hlo_w : C₁ ^ (-(d : ℝ)) * p.mulHeight ^ (d : ℝ)⁻¹ ≤ ⨆ i, w (y i : K) := by
      rw [← hy_ht]; refine lower_iSup_infinitePlace_of_house_le_tuple hy_ne hC₁_ge (fun i ↦ ?_) w
      rw [hy_ht]; exact (hy_house i).trans (by
        rw [← Projectivization.mulHeight_mk p.rep_ne_zero, p.mk_rep]
        exact mul_le_mul_of_nonneg_right hC_rep_le (Real.rpow_nonneg p.mulHeight_pos.le _))
    have hhi_w : w t * (⨆ i, w (y i : K)) ≤ B ^ (d : ℝ)⁻¹ := by
      rw [Real.mul_iSup_of_nonneg (apply_nonneg w t)]; refine ciSup_le fun i ↦ ?_
      rw [← map_mul, ← hv_eq i, ← InfinitePlace.norm_embedding_eq]
      exact (NumberField.norm_embedding_le_house (v i : K) w.embedding).trans
        (hAfin_house v (Finset.mem_filter.mp hv).1 i)
    have hwt_le : w t ≤ C₁ ^ d * (B / p.mulHeight) ^ (d : ℝ)⁻¹ := by
      refine ((le_div_iff₀ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_left hlo_w (apply_nonneg w t)).trans hhi_w)).trans_eq ?_
      rw [Real.div_rpow hB_pos.le p.mulHeight_pos.le, Real.rpow_neg hC₁_pos.le, Real.rpow_natCast]
      field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos p.mulHeight_pos _).ne']
    calc ‖canonicalEmbedding K (zMap v : K) σ‖
        = w t * (N : ℝ) := by
          change w (zMap v : K) = _; rw [hz_eq, map_mul, InfinitePlace.map_natCast]
      _ ≤ (C₁ ^ d * (B / p.mulHeight) ^ (d : ℝ)⁻¹) * (M : ℝ) :=
          mul_le_mul hwt_le (by exact_mod_cast hy_norm) (Nat.cast_nonneg N) (by positivity)
      _ = Rz := by dsimp only [Rz]; ring
  have hcard_z : (Afin.filter fun v ↦ projOf v = p).card ≤
      ({β : 𝓞 K | NumberField.house (β : K) ≤ Rz}).ncard := by
    rw [← Set.ncard_coe_finset, ← hz_inj.ncard_image]
    exact Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hz_mem v hv)
      (RingOfIntegers.finite_house_le K Rz)
  calc ((Afin.filter fun v ↦ projOf v = p).card : ℝ)
      ≤ (({β : 𝓞 K | NumberField.house (β : K) ≤ Rz}).ncard : ℝ) := by exact_mod_cast hcard_z
    _ ≤ Ch * Rz ^ d := hhouse_hi Rz hRz_ge
    _ = Ch * ((M : ℝ) * C₁ ^ d) ^ d * B / p.mulHeight := by
        rw [mul_pow, Real.rpow_inv_natCast_pow (div_nonneg hB_pos.le p.mulHeight_pos.le)
          hd_pos.ne']; ring

private lemma projSpace_dyadic_lo_sum_le {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (hr : 1 ≤ r) {C_sch C₃ δ B : ℝ} (hC_sch : 0 < C_sch) (hC₃ : 0 < C₃) (hδ : 0 < δ)
    (hδ_le1 : δ ≤ 1) (hB : 0 < B) (hδB_ge1 : 1 ≤ δ * B)
    (hsch : ∀ S : ℝ, 1 ≤ S →
      (({p : ℙ K (Fin (r + 1) → K) | p.mulHeight ≤ S}).ncard : ℝ) ≤ C_sch * S ^ (r + 1))
    {Pfin Plo : Finset (ℙ K (Fin (r + 1) → K))}
    (hPlo : ∀ p ∈ Plo, p ∈ Pfin ∧ p.mulHeight ≤ δ * B)
    {f : ℙ K (Fin (r + 1) → K) → ℕ} (hfiber : ∀ p ∈ Pfin, (f p : ℝ) ≤ C₃ * B / p.mulHeight) :
    ∑ p ∈ Plo, (f p : ℝ) ≤ 2 ^ (2 * r + 1) * C_sch * C₃ * δ * B ^ (r + 1) := by
  classical
  let K₀ : ℕ := Nat.log 2 ⌊δ * B⌋₊
  have h2K₀_le : (2 : ℝ) ^ K₀ ≤ δ * B :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hδB_ge1).ne' :
      (2 : ℝ) ^ K₀ ≤ (⌊δ * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  let shell (n : ℕ) : Finset (ℙ K (Fin (r + 1) → K)) :=
    Pfin.filter fun p ↦ (2 : ℝ) ^ n ≤ p.mulHeight ∧ p.mulHeight < (2 : ℝ) ^ (n + 1)
  have hshell_disj : Set.PairwiseDisjoint (Finset.range (K₀ + 1) : Set ℕ) shell := by
    intro n₁ _ n₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.2, h2.1, (pow_le_pow_right₀ (by norm_num) hlt : (2 : ℝ) ^ (n₁ + 1) ≤ 2 ^ n₂)]
    · linarith [h2.2, h1.1, (pow_le_pow_right₀ (by norm_num) hgt : (2 : ℝ) ^ (n₂ + 1) ≤ 2 ^ n₁)]
  have hPlo_sub : Plo ⊆ (Finset.range (K₀ + 1)).biUnion shell := by
    intro p hp; obtain ⟨hpP, hpδ⟩ := hPlo p hp; let n : ℕ := Nat.log 2 ⌊p.mulHeight⌋₊
    have hn_le : (2 : ℝ) ^ n ≤ p.mulHeight :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr p.one_le_mulHeight).ne' :
        (2 : ℝ) ^ n ≤ (⌊p.mulHeight⌋₊ : ℝ)).trans (Nat.floor_le p.mulHeight_pos.le)
    have hn_lt : p.mulHeight < (2 : ℝ) ^ (n + 1) := (Nat.lt_floor_add_one _).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊p.mulHeight⌋₊)
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (Nat.floor_mono hpδ))), Finset.mem_filter.mpr ⟨hpP, hn_le, hn_lt⟩⟩
  set q : ℝ := (2 : ℝ) ^ r
  have hq_ge2 : 2 ≤ q := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr : (2 : ℝ) ^ 1 ≤ 2 ^ r)
  have hshell_bound (n : ℕ) :
      ∑ p ∈ shell n, (f p : ℝ) ≤ 2 ^ (r + 1) * C_sch * C₃ * B * q ^ n := by
    have hshell_card : (shell n).card ≤
        ({p : ℙ K (Fin (r + 1) → K) | p.mulHeight ≤ (2 : ℝ) ^ (n + 1)}).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.le)
        (Northcott.finite_le (h := Projectivization.mulHeight) _)
    have hcard_le : ((shell n).card : ℝ) ≤ C_sch * ((2 : ℝ) ^ (n + 1)) ^ (r + 1) :=
      (Nat.cast_le.mpr hshell_card).trans (hsch ((2 : ℝ) ^ (n + 1)) (one_le_pow₀ (by norm_num)))
    calc ∑ p ∈ shell n, (f p : ℝ)
        ≤ ∑ _p ∈ shell n, (C₃ * B / (2 : ℝ) ^ n) := Finset.sum_le_sum fun p hp ↦
          (hfiber p (Finset.mem_filter.mp hp).1).trans (div_le_div_of_nonneg_left
            (by positivity) (by positivity) (Finset.mem_filter.mp hp).2.1)
      _ = ((shell n).card : ℝ) * (C₃ * B / (2 : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_sch * ((2 : ℝ) ^ (n + 1)) ^ (r + 1)) * (C₃ * B / (2 : ℝ) ^ n) := by gcongr
      _ = 2 ^ (r + 1) * C_sch * C₃ * B * q ^ n := by
          dsimp only [q]; have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          have hexp : ((2 : ℝ) ^ (n + 1)) ^ (r + 1) =
              2 ^ (r + 1) * (2 ^ r) ^ n * 2 ^ n := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            exact congrArg ((2 : ℝ) ^ ·) (by ring)
          rw [hexp]; field_simp [h2ne]
  have hgeom : ∑ n ∈ Finset.range (K₀ + 1), q ^ n ≤ q * (δ * B ^ r) := by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range (K₀ + 1), q ^ n :=
      Finset.sum_nonneg fun n _ ↦ by positivity
    have h1 : ∑ n ∈ Finset.range (K₀ + 1), q ^ n ≤
        (q - 1) * ∑ n ∈ Finset.range (K₀ + 1), q ^ n :=
      le_mul_of_one_le_left hsum_nn (by linarith)
    have h2 : (q - 1) * ∑ n ∈ Finset.range (K₀ + 1), q ^ n = q ^ (K₀ + 1) - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hqK₀ : q ^ K₀ ≤ δ * B ^ r := by
      calc q ^ K₀ = ((2 : ℝ) ^ K₀) ^ r := by dsimp only [q]; rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (δ * B) ^ r := pow_le_pow_left₀ (by positivity) h2K₀_le r
        _ = δ ^ r * B ^ r := mul_pow δ B r
        _ ≤ δ * B ^ r := mul_le_mul_of_nonneg_right
            (pow_le_of_le_one hδ.le hδ_le1 (by omega : r ≠ 0)) (by positivity)
    calc ∑ n ∈ Finset.range (K₀ + 1), q ^ n
        ≤ q ^ (K₀ + 1) - 1 := h1.trans_eq h2
      _ ≤ q * q ^ K₀ := by rw [pow_succ']; linarith
      _ ≤ q * (δ * B ^ r) := mul_le_mul_of_nonneg_left hqK₀ (by positivity)
  calc ∑ p ∈ Plo, (f p : ℝ)
      ≤ ∑ p ∈ (Finset.range (K₀ + 1)).biUnion shell, (f p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hPlo_sub fun _ _ _ ↦ Nat.cast_nonneg _
    _ = ∑ n ∈ Finset.range (K₀ + 1), ∑ p ∈ shell n, (f p : ℝ) := Finset.sum_biUnion hshell_disj
    _ ≤ ∑ n ∈ Finset.range (K₀ + 1), (2 ^ (r + 1) * C_sch * C₃ * B * q ^ n) :=
        Finset.sum_le_sum fun n _ ↦ hshell_bound n
    _ = (2 ^ (r + 1) * C_sch * C₃ * B) * ∑ n ∈ Finset.range (K₀ + 1), q ^ n :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 ^ (r + 1) * C_sch * C₃ * B) * (q * (δ * B ^ r)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 ^ (2 * r + 1) * C_sch * C₃ * δ * B ^ (r + 1) := by
        dsimp only [q]
        have h2pow : (2 : ℝ) ^ (r + 1) * 2 ^ r = 2 ^ (2 * r + 1) := by
          rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
        have hBpow : B * B ^ r = B ^ (r + 1) := (pow_succ' B r).symm
        calc (2 ^ (r + 1) * C_sch * C₃ * B) * (2 ^ r * (δ * B ^ r))
            = (2 ^ (r + 1) * 2 ^ r) * C_sch * C₃ * δ * (B * B ^ r) := by ring
          _ = 2 ^ (2 * r + 1) * C_sch * C₃ * δ * B ^ (r + 1) := by rw [h2pow, hBpow]

private lemma irreducible_and_natDegree_of_eisenstein_coset {k : Type*} [Field k] [NumberField k]
    {r : ℕ} (hr : 1 ≤ r) (𝔭 : HeightOneSpectrum (𝓞 k)) {ϖ : 𝓞 k}
    (hϖ : 𝔭.intValuation ϖ = WithZero.exp (-1 : ℤ)) (a : Fin (r + 1) → 𝓞 k)
    (ha : ∀ j : Fin (r + 1),
      a j - (if (j : ℕ) = r then 1 else if (j : ℕ) = 0 then ϖ else 0) ∈ 𝔭.asIdeal ^ 2) :
    let P : k[X] := ∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (a j : k)
    P.natDegree = r ∧ Irreducible P ∧ a ⟨r, Nat.lt_succ_self r⟩ ≠ 0 := by
  classical
  let R_loc := Localization.AtPrime 𝔭.asIdeal; let 𝔪 := IsLocalRing.maximalIdeal R_loc
  have hI_le : 𝔭.asIdeal ^ 2 ≤ 𝔭.asIdeal := Ideal.pow_le_self (by norm_num)
  let jr : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩; let j0 : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩
  have har_notMem : a jr ∉ 𝔭.asIdeal := fun hmem ↦ by
    have hsub : a jr - 1 ∈ 𝔭.asIdeal := hI_le (by simpa [jr] using ha jr)
    have h1 : (1 : 𝓞 k) ∈ 𝔭.asIdeal := by
      have h := 𝔭.asIdeal.sub_mem hmem hsub; rwa [sub_sub_cancel] at h
    exact 𝔭.isPrime.ne_top (𝔭.asIdeal.eq_top_iff_one.mpr h1)
  have har_ne : a jr ≠ 0 := fun h0 ↦ har_notMem (h0 ▸ 𝔭.asIdeal.zero_mem)
  let P_int : (𝓞 k)[X] := ∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (a j)
  let P_loc : R_loc[X] := P_int.map (algebraMap (𝓞 k) R_loc)
  have hcoeff_loc (n : ℕ) : P_loc.coeff n =
      if hn : n < r + 1 then algebraMap (𝓞 k) R_loc (a ⟨n, hn⟩) else 0 := by
    rw [Polynomial.coeff_map, coeff_sum_monomial_fin a n]; split_ifs <;> simp
  have har_loc_notMem : algebraMap (𝓞 k) R_loc (a jr) ∉ 𝔪 := by
    rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭.asIdeal]
  have har_loc_unit : IsUnit (algebraMap (𝓞 k) R_loc (a jr)) :=
    IsLocalRing.notMem_maximalIdeal.mp har_loc_notMem
  have hdeg_loc : P_loc.natDegree = r := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [hcoeff_loc n]; exact dite_eq_right_iff.mpr fun hn' ↦ absurd hn' (by omega))
    (Polynomial.le_natDegree_of_ne_zero (by simpa [hcoeff_loc r, jr] using har_loc_unit.ne_zero))
  have hprim_loc : P_loc.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]; intro d ⟨q, hq⟩
    have hd_coeff : d ∣ P_loc.coeff r := ⟨q.coeff r, by rw [hq, Polynomial.coeff_C_mul]⟩
    have hcr : P_loc.coeff r = algebraMap (𝓞 k) R_loc (a jr) := by simp [hcoeff_loc r, jr]
    exact isUnit_of_dvd_unit (hcr ▸ hd_coeff) har_loc_unit
  have hϖ_mem : ϖ ∈ 𝔭.asIdeal := by rw [← 𝔭.intValuation_lt_one_iff_mem, hϖ]; decide
  have heis : P_loc.IsEisensteinAt 𝔪 := by
    refine ⟨by simpa [Polynomial.leadingCoeff, hdeg_loc, hcoeff_loc r, jr] using har_loc_notMem,
      fun {n} hn ↦ ?_, ?_⟩
    · rw [hdeg_loc] at hn; have hn' : n < r + 1 := by omega
      rw [hcoeff_loc n, dite_eq_left_of_eq_true (eq_true hn'),
        IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭.asIdeal]
      have hsub := hI_le (ha ⟨n, hn'⟩)
      have hc_mem : (if n = r then (1 : 𝓞 k) else if n = 0 then ϖ else 0) ∈ 𝔭.asIdeal := by
        simp only [hn.ne, ↓reduceIte]; by_cases hn0 : n = 0 <;> simp [hn0, hϖ_mem]
      simpa using 𝔭.asIdeal.add_mem hsub hc_mem
    · rw [hcoeff_loc 0, dite_eq_left_of_eq_true (eq_true (Nat.succ_pos r))]
      have hr0 : (0 : ℕ) ≠ r := by omega
      have ha0_sub : a j0 - ϖ ∈ 𝔭.asIdeal ^ 2 := by simpa [j0, hr0] using ha j0
      have hlt_val : 𝔭.intValuation (a j0 - ϖ) < 𝔭.intValuation ϖ := by
        rw [hϖ]; exact lt_of_le_of_lt ((𝔭.intValuation_le_pow_iff_mem _ 2).mpr ha0_sub) (by decide)
      have hval_a0 : 𝔭.intValuation (a j0) = WithZero.exp (-1 : ℤ) := by
        rw [show a j0 = (a j0 - ϖ) + ϖ by ring, Valuation.map_add_eq_of_lt_right _ hlt_val, hϖ]
      have hirr_a0 : Irreducible (algebraMap (𝓞 k) R_loc (a j0)) :=
        𝔭.irreducible_algebraMap_localizationAtPrime hval_a0
      have hmax_eq : 𝔪 = Ideal.span {algebraMap (𝓞 k) R_loc (a j0)} :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr_a0
      intro hmem2
      rw [hmax_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem2
      obtain ⟨u, hu⟩ := hmem2
      exact hirr_a0.not_isUnit (IsUnit.of_mul_eq_one u
        (mul_left_cancel₀ hirr_a0.ne_zero (by rw [mul_one, ← mul_assoc, ← sq, ← hu])))
  have hirr_loc : Irreducible P_loc :=
    heis.irreducible (IsLocalRing.maximalIdeal.isMaximal R_loc).isPrime hprim_loc (hdeg_loc ▸ hr)
  have hirr_map : Irreducible (P_loc.map (algebraMap R_loc k)) :=
    (hprim_loc.irreducible_iff_irreducible_map_fraction_map (K := k)).mp hirr_loc
  have hP_eq : P_loc.map (algebraMap R_loc k) =
      ∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (a j : k) := by
    ext n; rw [Polynomial.coeff_map, hcoeff_loc n, coeff_sum_monomial_fin]
    split_ifs with hn
    · exact (IsScalarTower.algebraMap_apply (𝓞 k) R_loc k (a ⟨n, hn⟩)).symm
    · simp
  have hdeg_k : (∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (a j : k)).natDegree = r := by
    rw [← hP_eq, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R_loc k),
      hdeg_loc]
  exact ⟨hdeg_k, hP_eq ▸ hirr_map, har_ne⟩

private lemma exists_eisenstein_proj_finset (k : Type*) [Field k] [NumberField k]
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ c_proj : ℝ, 0 < c_proj ∧ ∃ B_min : ℝ, 1 ≤ B_min ∧ ∀ B : ℝ, B_min ≤ B →
      ∃ Pimg : Finset (ℙ k (Fin (r + 1) → k)),
        c_proj * B ^ (r + 1) ≤ (Pimg.card : ℝ) ∧
        ∀ p ∈ Pimg, ∃ v : Fin (r + 1) → 𝓞 k,
          (∃ hv : (fun i ↦ (v i : k)) ≠ 0,
            Projectivization.mk k (fun i ↦ (v i : k)) hv = p) ∧
          (∀ i, NumberField.house (v i : k) ≤ B ^ (Module.finrank ℚ k : ℝ)⁻¹) ∧
          (∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (v j : k)).natDegree = r ∧
          Irreducible (∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (v j : k)) := by
  classical
  set m : ℕ := Module.finrank ℚ k; have hm_pos : 0 < m := Module.finrank_pos
  obtain ⟨𝔭⟩ : Nonempty (HeightOneSpectrum (𝓞 k)) := inferInstance
  obtain ⟨ϖ, hϖ⟩ := 𝔭.intValuation_exists_uniformizer; set I : Ideal (𝓞 k) := 𝔭.asIdeal ^ 2
  have hϖ_ne : ϖ ≠ 0 := fun h0 ↦ absurd ((map_zero 𝔭.intValuation).symm.trans (h0 ▸ hϖ)) (by decide)
  have hϖ_mem : ϖ ∈ 𝔭.asIdeal := by rw [← 𝔭.intValuation_lt_one_iff_mem, hϖ]; decide
  have hI_ne : I ≠ ⊥ := fun hbot ↦ pow_ne_zero 2 hϖ_ne
    (Ideal.mem_bot.mp (hbot ▸ Ideal.pow_mem_pow hϖ_mem 2))
  let center (j : Fin (r + 1)) : 𝓞 k :=
    if (j : ℕ) = r then 1 else if (j : ℕ) = 0 then ϖ else 0
  choose c_j hc_j R_j hR_j hbound_j using
    fun j : Fin (r + 1) ↦ exists_lower_ncard_coset_house_le k hI_ne (center j)
  let c_lo : ℝ := Finset.univ.inf' Finset.univ_nonempty c_j
  have hc_lo_pos : 0 < c_lo := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hc_j j
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty R_j
  have hR₀_ge1 : 1 ≤ R₀ := (hR_j ⟨0, Nat.succ_pos r⟩).trans
    (Finset.le_sup' R_j (Finset.mem_univ _))
  obtain ⟨Ch, hCh, hhouse_hi⟩ := RingOfIntegers.exists_ncard_house_le_bound k
  obtain ⟨C_rep, hC_rep, M, hM1, hrep⟩ := exists_balanced_integral_rep k r
  obtain ⟨C_sch, hC_sch, hsch⟩ := exists_ncard_proj_mulHeight_le_bound k r
  set C₁ : ℝ := max 1 C_rep; have hC₁_ge : 1 ≤ C₁ := le_max_left _ _
  set C₃ : ℝ := Ch * ((M : ℝ) * C₁ ^ m) ^ m; have hC₃_pos : 0 < C₃ := by positivity
  set c₁ : ℝ := c_lo ^ (r + 1); have hc₁_pos : 0 < c₁ := by positivity
  set δ : ℝ := min 1 (c₁ / (2 ^ (2 * r + 2) * C_sch * C₃))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  set B_min : ℝ := max (R₀ ^ m) δ⁻¹
  have hB_min_ge1 : 1 ≤ B_min := (one_le_pow₀ hR₀_ge1).trans (le_max_left _ _)
  set c_proj : ℝ := c₁ * δ / (2 * C₃)
  refine ⟨c_proj, by positivity, B_min, hB_min_ge1, fun B hB_ge ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (hB_min_ge1.trans hB_ge)
  set R : ℝ := B ^ (m : ℝ)⁻¹; have hR_pos : 0 < R := Real.rpow_pos_of_pos hB_pos _
  have hRm : R ^ m = B := Real.rpow_inv_natCast_pow hB_pos.le hm_pos.ne'
  have hR_ge : R₀ ≤ R := le_of_pow_le_pow_left₀ hm_pos.ne' hR_pos.le
    (hRm.symm ▸ (le_max_left _ _).trans hB_ge)
  let Sj (j : Fin (r + 1)) : Set (𝓞 k) :=
    {x : 𝓞 k | x - center j ∈ I ∧ NumberField.house (x : k) ≤ R}
  have hSj_fin (j : Fin (r + 1)) : (Sj j).Finite :=
    (RingOfIntegers.finite_house_le k R).subset fun _ hx ↦ hx.2
  let Sfin (j : Fin (r + 1)) : Finset (𝓞 k) := (hSj_fin j).toFinset
  have hSfin_card (j : Fin (r + 1)) : c_lo * B ≤ ((Sfin j).card : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card (Sj j) (hSj_fin j), ← hRm]
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le c_j (Finset.mem_univ j))
      (by positivity)).trans (hbound_j j R ((Finset.le_sup' R_j (Finset.mem_univ j)).trans hR_ge))
  set Afin : Finset (Fin (r + 1) → 𝓞 k) := Fintype.piFinset Sfin
  have hAfin_card : c₁ * B ^ (r + 1) ≤ (Afin.card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc c₁ * B ^ (r + 1) = ∏ _j : Fin (r + 1), (c_lo * B) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      _ ≤ ∏ j : Fin (r + 1), ((Sfin j).card : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hSfin_card j
  have hAfin_coset (v : Fin (r + 1) → 𝓞 k) (hv : v ∈ Afin) (j : Fin (r + 1)) :
      v j - center j ∈ I ∧ NumberField.house (v j : k) ≤ R :=
    (hSj_fin j).mem_toFinset.mp (Fintype.mem_piFinset.mp hv j)
  have hAfin_ne (v : Fin (r + 1) → 𝓞 k) (hv : v ∈ Afin) : v ≠ 0 := by
    obtain ⟨_, _, hvr_ne⟩ :=
      irreducible_and_natDegree_of_eisenstein_coset hr 𝔭 hϖ v fun j ↦ (hAfin_coset v hv j).1
    exact fun h0 ↦ hvr_ne (by simp [h0])
  let defaultP : ℙ k (Fin (r + 1) → k) :=
    Projectivization.mk k (fun i : Fin (r + 1) ↦ (1 : k[X]).coeff i)
      (monic_coeff_tuple_ne_zero Polynomial.monic_one (by simp))
  let projOf : (Fin (r + 1) → 𝓞 k) → ℙ k (Fin (r + 1) → k) := fun v ↦
    if hv : (fun i ↦ (v i : k)) ≠ 0 then Projectivization.mk k (fun i ↦ (v i : k)) hv else defaultP
  have hprojOf_eq (v : Fin (r + 1) → 𝓞 k) (hv : (fun i ↦ (v i : k)) ≠ 0) :
      projOf v = Projectivization.mk k (fun i ↦ (v i : k)) hv :=
    dite_eq_left_of_eq_true (eq_true hv)
  set P : Set (ℙ k (Fin (r + 1) → k)) := {p | p.mulHeight ≤ B}
  have hPfin_set : P.Finite := Northcott.finite_le (h := Projectivization.mulHeight) B
  set Pfin : Finset (ℙ k (Fin (r + 1) → k)) := hPfin_set.toFinset
  have hproj_mem (v : Fin (r + 1) → 𝓞 k) (hv : v ∈ Afin) : projOf v ∈ Pfin := by
    have hv0 : v ≠ 0 := hAfin_ne v hv
    have hvK : (fun i ↦ (v i : k)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp hv0
    rw [Set.Finite.mem_toFinset]; change (projOf v).mulHeight ≤ B
    rw [hprojOf_eq v hvK, Projectivization.mulHeight_mk, ← hRm]
    exact NumberField.mulHeight_le_pow_finrank_of_forall_le hv0 fun i w ↦ by
      rw [← InfinitePlace.norm_embedding_eq]
      exact (NumberField.norm_embedding_le_house (v i : k) w.embedding).trans
        (hAfin_coset v hv i).2
  have hfiber (p : ℙ k (Fin (r + 1) → k)) (hp : p ∈ Pfin) :
      ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤ C₃ * B / p.mulHeight :=
    projSpace_fiber_card_le hC₁_ge (le_max_right 1 C_rep) hM1 hB_pos hhouse_hi hrep
      (fun v hv i ↦ (hAfin_coset v hv i).2) hAfin_ne projOf hprojOf_eq
      ((Set.Finite.mem_toFinset hPfin_set).mp hp)
  set Pimg : Finset (ℙ k (Fin (r + 1) → k)) := Afin.image projOf
  have hPimg_sub : Pimg ⊆ Pfin := fun p hp ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp; exact hproj_mem v hv
  have hsum_fibers : (Afin.card : ℝ) =
      ∑ p ∈ Pimg, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise fun v hv ↦ Finset.mem_image_of_mem projOf hv
  set Plo := Pimg.filter fun p ↦ p.mulHeight ≤ δ * B
  set Phi := Pimg.filter fun p ↦ ¬ (p.mulHeight ≤ δ * B)
  have hsum_split : ∑ p ∈ Pimg, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) =
      ∑ p ∈ Plo, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) +
      ∑ p ∈ Phi, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Pimg (fun p ↦ p.mulHeight ≤ δ * B) _).symm
  have hhi_sum : ∑ p ∈ Phi, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤
      (C₃ / δ) * (Pimg.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ Phi, (C₃ / δ) := Finset.sum_le_sum fun p hp ↦ by
          have hp_gt : δ * B < p.mulHeight := lt_of_not_ge (Finset.mem_filter.mp hp).2
          calc ((Afin.filter fun v ↦ projOf v = p).card : ℝ)
              ≤ C₃ * B / p.mulHeight := hfiber p (hPimg_sub (Finset.mem_filter.mp hp).1)
            _ ≤ C₃ * B / (δ * B) := div_le_div_of_nonneg_left (by positivity)
                (mul_pos hδ_pos hB_pos) hp_gt.le
            _ = C₃ / δ := by field_simp [hδ_pos.ne', hB_pos.ne']
      _ = (Phi.card : ℝ) * (C₃ / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Pimg.card : ℝ) * (C₃ / δ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
      _ = (C₃ / δ) * (Pimg.card : ℝ) := mul_comm _ _
  have hδB_ge1 : 1 ≤ δ * B := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hB_ge) hδ_pos.le
    rwa [mul_inv_cancel₀ hδ_pos.ne'] at this
  have hlo_sum : ∑ p ∈ Plo, ((Afin.filter fun v ↦ projOf v = p).card : ℝ) ≤
      (c₁ / 2) * B ^ (r + 1) := by
    refine (projSpace_dyadic_lo_sum_le hr hC_sch hC₃_pos hδ_pos (min_le_left _ _) hB_pos hδB_ge1
      hsch (fun p hp ↦ ⟨hPimg_sub (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
      hfiber).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (c₁ / (2 ^ (2 * r + 2) * C_sch * C₃)))
      (by positivity : (0 : ℝ) ≤ 2 ^ (2 * r + 1) * C_sch * C₃)
    have h2 : (2 : ℝ) ^ (2 * r + 1) * C_sch * C₃ *
        (c₁ / (2 ^ (2 * r + 2) * C_sch * C₃)) = c₁ / 2 := by
      rw [show (2 : ℝ) ^ (2 * r + 2) = 2 * 2 ^ (2 * r + 1) from pow_succ' 2 (2 * r + 1)]
      have h2ne : (2 : ℝ) ^ (2 * r + 1) ≠ 0 := by positivity
      field_simp [h2ne, hC_sch.ne', hC₃_pos.ne']
    linarith
  have hPimg_card : c_proj * B ^ (r + 1) ≤ (Pimg.card : ℝ) := by
    have hmid : (c₁ / 2) * B ^ (r + 1) ≤ (C₃ / δ) * (Pimg.card : ℝ) := by
      linarith [hAfin_card, hsum_fibers, hsum_split, hlo_sum, hhi_sum]
    have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ δ / C₃)
    have hleft : δ / C₃ * (c₁ / 2 * B ^ (r + 1)) = c_proj * B ^ (r + 1) := by
      dsimp only [c_proj]; field_simp [hC₃_pos.ne']
    have hright : δ / C₃ * (C₃ / δ * (Pimg.card : ℝ)) = (Pimg.card : ℝ) := by
      field_simp [hC₃_pos.ne', hδ_pos.ne']
    linarith
  refine ⟨Pimg, hPimg_card, fun p hp ↦ ?_⟩
  obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hp
  have hvK : (fun i ↦ (v i : k)) ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mp (hAfin_ne v hvA)
  obtain ⟨hdeg_v, hirr_v, _⟩ :=
    irreducible_and_natDegree_of_eisenstein_coset hr 𝔭 hϖ v fun j ↦ (hAfin_coset v hvA j).1
  exact ⟨v, ⟨hvK, (hprojOf_eq v hvK).symm⟩, fun i ↦ (hAfin_coset v hvA i).2, hdeg_v, hirr_v⟩

private lemma exists_large_absMulHeight₁_count_lower_bound (k : Type*) [Field k] [NumberField k]
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * T ^ (Module.finrank ℚ k * r * (r + 1)) ≤
        ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.ncard : ℝ) := by
  classical
  set m : ℕ := Module.finrank ℚ k; have hm_pos : 0 < m := Module.finrank_pos
  obtain ⟨c_proj, hc_proj, B_min, hB_min_ge1, heis_fin⟩ := exists_eisenstein_proj_finset k hr
  set T₀ : ℝ := 2 * B_min ^ ((m * r : ℕ) : ℝ)⁻¹
  have hT₀_ge2 : 2 ≤ T₀ := by
    have : 1 ≤ B_min ^ ((m * r : ℕ) : ℝ)⁻¹ := Real.one_le_rpow hB_min_ge1 (by positivity)
    linarith
  refine ⟨c_proj / 2 ^ (m * r * (r + 1)), by positivity, T₀, by linarith, fun T hT ↦ ?_⟩
  set B : ℝ := (T / 2) ^ (m * r)
  have hB_ge : B_min ≤ B := by
    have hdiv : B_min ^ ((m * r : ℕ) : ℝ)⁻¹ ≤ T / 2 := by dsimp only [T₀] at hT; linarith
    have hpow := pow_le_pow_left₀ (by positivity) hdiv (m * r)
    rwa [Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos hm_pos hr).ne'] at hpow
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (hB_min_ge1.trans hB_ge)
  have hBm_pow : (B ^ (m : ℝ)⁻¹) ^ m = B := Real.rpow_inv_natCast_pow hB_pos.le hm_pos.ne'
  obtain ⟨Pimg, hPimg_card, hPimg_spec⟩ := heis_fin B hB_ge
  let polyOf (v : Fin (r + 1) → 𝓞 k) : k[X] :=
    ∑ j : Fin (r + 1), Polynomial.monomial (j : ℕ) (v j : k)
  have hroot_exists (p : ℙ k (Fin (r + 1) → k)) :
      ∃ α : AlgebraicClosure k,
        p ∈ Pimg → Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T ∧
          ∃ v : Fin (r + 1) → 𝓞 k,
            (∃ hv : (fun i ↦ (v i : k)) ≠ 0,
              Projectivization.mk k (fun i ↦ (v i : k)) hv = p) ∧
            (polyOf v).leadingCoeff ≠ 0 ∧
            minpoly k α = C (polyOf v).leadingCoeff⁻¹ * polyOf v := by
    by_cases hp : p ∈ Pimg
    · obtain ⟨v, ⟨hvK, hvp⟩, hv_house, hdeg_P, hirr_P⟩ := hPimg_spec p hp
      set Pv : k[X] := polyOf v
      have hlead_ne : Pv.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr_P.ne_zero
      let fv : k[X] := C Pv.leadingCoeff⁻¹ * Pv
      have hfv_mon : fv.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlead_ne]
      have hfv_deg : fv.natDegree = r := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hlead_ne), hdeg_P]
      have hfv_irr : Irreducible fv := by
        let u : k[X]ˣ := Units.map Polynomial.C.toMonoidHom
          (Units.mk0 Pv.leadingCoeff⁻¹ (inv_ne_zero hlead_ne))
        have hassoc : Associated Pv fv := ⟨u, by simp [u, fv, mul_comm]⟩
        exact hassoc.irreducible hirr_P
      have hfv_deg_ne0 : fv.degree ≠ 0 :=
        (Polynomial.natDegree_pos_iff_degree_pos.mp (hfv_deg ▸ hr)).ne'
      obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k) fv hfv_deg_ne0
      have hmp : minpoly k α = fv :=
        (minpoly.eq_of_irreducible_of_monic hfv_irr hα_root hfv_mon).symm
      have hfinrank_α : Module.finrank k k⟮α⟯ = r := by
        rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmp, hfv_deg]
      have hPv_coeff : (fun i : Fin (r + 1) ↦ Pv.coeff (i : ℕ)) =
          fun i : Fin (r + 1) ↦ (v i : k) := funext fun i ↦ by
        change (polyOf v).coeff (i : ℕ) = (v i : k)
        rw [coeff_sum_monomial_fin (fun j : Fin (r + 1) ↦ (v j : k)) (i : ℕ),
          dite_eq_left_of_eq_true (eq_true i.isLt)]
      have hv_ne : v ≠ 0 := mt RingOfIntegers.coe_tuple_eq_zero_iff.mpr hvK
      have hPv_deg_lt : Pv.natDegree < r + 1 := by
        change (polyOf v).natDegree < r + 1; rw [hdeg_P]; exact Nat.lt_succ_self r
      have hfv_ht : fv.mulHeight ≤ B := by
        rw [Polynomial.mulHeight_C_mul Pv (inv_ne_zero hlead_ne),
          Polynomial.mulHeight_eq_coeff_of_natDegree_lt Pv hPv_deg_lt, hPv_coeff, ← hBm_pow]
        exact NumberField.mulHeight_le_pow_finrank_of_forall_le hv_ne fun i w ↦ by
          rw [← InfinitePlace.norm_embedding_eq]
          exact (NumberField.norm_embedding_le_house (v i : k) w.embedding).trans (hv_house i)
      have hα_ht : absMulHeight₁ α ≤ T := by
        have hpow := absMulHeight1_pow_le_two_pow_mul_mulHeight_minpoly α
        rw [hfinrank_α, hmp] at hpow
        have hpow2 : absMulHeight₁ α ^ (m * r) ≤ T ^ (m * r) := by
          calc absMulHeight₁ α ^ (m * r) ≤ (2 : ℝ) ^ (m * r) * fv.mulHeight := hpow
            _ ≤ (2 : ℝ) ^ (m * r) * B := mul_le_mul_of_nonneg_left hfv_ht (by positivity)
            _ = T ^ (m * r) := by
                dsimp only [B]; rw [← mul_pow]; exact congrArg (· ^ (m * r)) (by ring)
        exact le_of_pow_le_pow_left₀ (Nat.mul_pos hm_pos hr).ne' (by linarith) hpow2
      exact ⟨α, fun _ ↦ ⟨hfinrank_α.le, hα_ht, v, ⟨hvK, hvp⟩, hlead_ne, hmp⟩⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose rootMap hrootMap using hroot_exists
  have hroot_inj : Set.InjOn rootMap (Pimg : Set (ℙ k (Fin (r + 1) → k))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨-, -, v₁, ⟨hv₁K, hvp₁⟩, hc₁_ne, hmp₁⟩ := hrootMap p₁ hp₁
    obtain ⟨-, -, v₂, ⟨hv₂K, hvp₂⟩, _, hmp₂⟩ := hrootMap p₂ hp₂
    have hf_eq : C (polyOf v₁).leadingCoeff⁻¹ * polyOf v₁ =
        C (polyOf v₂).leadingCoeff⁻¹ * polyOf v₂ := by rw [← hmp₁, heq, hmp₂]
    rw [← hvp₁, ← hvp₂, Projectivization.mk_eq_mk_iff']
    refine ⟨(polyOf v₁).leadingCoeff * (polyOf v₂).leadingCoeff⁻¹, funext fun i ↦ ?_⟩
    have hi := congrArg (fun q : k[X] ↦ q.coeff (i : ℕ)) hf_eq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      coeff_sum_monomial_fin (fun j : Fin (r + 1) ↦ (v₁ j : k)) (i : ℕ),
      coeff_sum_monomial_fin (fun j : Fin (r + 1) ↦ (v₂ j : k)) (i : ℕ),
      dite_eq_left_of_eq_true (eq_true i.isLt), dite_eq_left_of_eq_true (eq_true i.isLt)] at hi
    calc (polyOf v₁).leadingCoeff * (polyOf v₂).leadingCoeff⁻¹ * (v₂ i : k)
        = (polyOf v₁).leadingCoeff * ((polyOf v₂).leadingCoeff⁻¹ * (v₂ i : k)) := mul_assoc _ _ _
      _ = (polyOf v₁).leadingCoeff * ((polyOf v₁).leadingCoeff⁻¹ * (v₁ i : k)) := by rw [← hi]
      _ = (v₁ i : k) := mul_inv_cancel_left₀ hc₁_ne _
  set Target := {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}
  have hcard_le : Pimg.card ≤ Target.ncard := by
    rw [← Set.ncard_coe_finset, ← hroot_inj.ncard_image]
    exact Set.ncard_le_ncard
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(hrootMap p hp).1, (hrootMap p hp).2.1⟩)
      (finite_setOf_finrank_le_and_absMulHeight₁_le k r T)
  calc c_proj / 2 ^ (m * r * (r + 1)) * T ^ (m * r * (r + 1))
      = c_proj * B ^ (r + 1) := by dsimp only [B]; rw [← pow_mul, div_pow]; ring
    _ ≤ (Pimg.card : ℝ) := hPimg_card
    _ ≤ (Target.ncard : ℝ) := by exact_mod_cast hcard_le

variable (k : Type*) [Field k] [NumberField k]

/-- **Polynomial lower bound on bounded-degree algebraic numbers**: for every number field `k` and
every `r ≥ 1`, there exists `C₁ > 0` such that for all `T ≥ 1`, at least
`C₁ * T ^ ([k : ℚ] * r * (r + 1))` elements `α : AlgebraicClosure k` satisfy
`[k(α) : k] ≤ r` and `absMulHeight₁ α ≤ T`. -/
theorem exists_absMulHeight₁_count_lower_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T : ℝ, 1 ≤ T →
      C₁ * T ^ (Module.finrank ℚ k * r * (r + 1)) ≤
        ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.ncard : ℝ) := by
  set N : ℕ := Module.finrank ℚ k * r * (r + 1)
  obtain ⟨c₀, hc₀, T₀, hT₀, hlarge⟩ := exists_large_absMulHeight₁_count_lower_bound k hr
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le one_pos hT₀; set C₁ : ℝ := min c₀ (1 / T₀ ^ N)
  refine ⟨C₁, lt_min hc₀ (by positivity), fun T hT ↦ ?_⟩
  by_cases hTT₀ : T₀ ≤ T
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hlarge T hTT₀)
  · push Not at hTT₀
    have h0_mem : (0 : AlgebraicClosure k) ∈
        {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T} := by
      refine ⟨?_, by rw [absMulHeight₁_zero]; exact hT⟩
      rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨0, map_zero _⟩,
        IntermediateField.finrank_bot]
      exact hr
    have hpos : 1 ≤
        ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (finite_setOf_finrank_le_and_absMulHeight₁_le k r T)).mpr
        ⟨0, h0_mem⟩)
    calc C₁ * T ^ N ≤ (1 / T₀ ^ N) * T ^ N :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (1 / T₀ ^ N) * T₀ ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTT₀.le N) (by positivity)
      _ = 1 := one_div_mul_cancel (pow_ne_zero N hT₀_pos.ne')
      _ ≤ _ := by exact_mod_cast hpos

/-- **Polynomial lower bound on $\mathbb{P}^1(\overline{k})$**: for every number field `k` and
every `r ≥ 1`, there exists `C₁ > 0` such that for all `T ≥ 1`,
`C₁ * T ^ ([k : ℚ] * r * (r + 1)) ≤ (projLineBoundedDegMulCount k r T : ℝ)`. -/
theorem exists_projLineBoundedDegMulCount_lower_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T : ℝ, 1 ≤ T →
      C₁ * T ^ (Module.finrank ℚ k * r * (r + 1)) ≤
        (projLineBoundedDegMulCount k r T : ℝ) := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_absMulHeight₁_count_lower_bound k hr
  refine ⟨C₁, hC₁, fun T hT ↦ (hlo T hT).trans ?_⟩
  rw [projLineBoundedDegMulCount_eq_ncard_add_one hr hT, Nat.cast_add, Nat.cast_one]; linarith

/-- **Two-sided polynomial growth bounds (affine form)**: for every number field `k` of degree
`m = [k : ℚ]` and `r ≥ 1`, there exist `C₁, C₂ > 0` such that for all `T ≥ 1`,
`C₁ * T ^ (m * r * (r + 1)) ≤ #{α ∈ k̄ | [k(α) : k] ≤ r, H(α) ≤ T} ≤ C₂ * T ^ (m * r * (r + 1))`. -/
theorem exists_absMulHeight₁_count_bounds {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ T : ℝ, 1 ≤ T →
      C₁ * T ^ (Module.finrank ℚ k * r * (r + 1)) ≤
        ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.ncard : ℝ) ∧
      ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absMulHeight₁ α ≤ T}.ncard : ℝ) ≤
        C₂ * T ^ (Module.finrank ℚ k * r * (r + 1)) := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_absMulHeight₁_count_lower_bound k hr
  obtain ⟨C₂, hC₂, hup⟩ := exists_absMulHeight₁_count_upper_bound k hr
  exact ⟨C₁, C₂, hC₁, hC₂, fun T hT ↦ ⟨hlo T hT, hup T hT⟩⟩

/-- **Two-sided polynomial growth bounds on $\mathbb{P}^1(\overline{k})$**: for every number field
`k` of degree `m = [k : ℚ]` and every `r ≥ 1`, there exist positive constants `C₁, C₂ > 0` such
that for all `T ≥ 1`,
`C₁ * T ^ (m * r * (r + 1)) ≤ projLineBoundedDegMulCount k r T ≤ C₂ * T ^ (m * r * (r + 1))`. -/
theorem exists_projLineBoundedDegMulCount_bounds {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ T : ℝ, 1 ≤ T →
      C₁ * T ^ (Module.finrank ℚ k * r * (r + 1)) ≤ (projLineBoundedDegMulCount k r T : ℝ) ∧
      (projLineBoundedDegMulCount k r T : ℝ) ≤ C₂ * T ^ (Module.finrank ℚ k * r * (r + 1)) := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_projLineBoundedDegMulCount_lower_bound k hr
  obtain ⟨C₂, hC₂, hup⟩ := exists_projLineBoundedDegMulCount_upper_bound k hr
  exact ⟨C₁, C₂, hC₁, hC₂, fun T hT ↦ ⟨hlo T hT, hup T hT⟩⟩

end LowerBound

/-! ### Part 6: Exponential growth in logarithmic height and concrete `ℚ` benchmark -/

section LogarithmicGrowth

variable (k : Type*) [Field k] [NumberField k]

/-- For every `r ≥ 1` and `T ≥ 0`, the natural numbers `0, 1, ..., ⌊e^T⌋` in `AlgebraicClosure k`
all have relative degree `1 ≤ r` over `k` and logarithmic Weil height at most `T`. -/
theorem exp_le_ncard_absLogHeight₁_le {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp T ≤
      ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}.ncard : ℝ) := by
  let N : ℕ := ⌊Real.exp T⌋₊
  set S := {α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}
  have hSfin : S.Finite := finite_setOf_finrank_le_and_absLogHeight₁_le k r T
  let φ : ℕ → AlgebraicClosure k := fun n ↦ (n : AlgebraicClosure k)
  have hmaps : (φ '' (Finset.range (N + 1) : Set ℕ)) ⊆ S := by
    rintro _ ⟨n, hn, rfl⟩
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hn))
    refine ⟨by rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨(n : k), map_natCast _ n⟩,
      IntermediateField.finrank_bot]; exact hr, ?_⟩
    rw [absLogHeight₁_natCast]; rcases n.eq_zero_or_pos with rfl | hn_pos
    · simpa using hT
    · exact (Real.log_le_log (by positivity) ((Nat.cast_le.mpr hn_le).trans
        (Nat.floor_le (Real.exp_pos T).le))).trans_eq (Real.log_exp T)
  have hcard : N + 1 ≤ S.ncard := by
    calc N + 1 = (Finset.range (N + 1) : Set ℕ).ncard := by
          rw [Set.ncard_coe_finset, Finset.card_range]
      _ = (φ '' (Finset.range (N + 1) : Set ℕ)).ncard :=
          (Set.ncard_image_of_injective _ Nat.cast_injective).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hmaps hSfin
  calc Real.exp T ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one (Real.exp T)).le
    _ = ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (S.ncard : ℝ) := by exact_mod_cast hcard

/-- Integer-floor form of the exponential lower bound for `absLogHeight₁ α ≤ T`. -/
theorem floor_exp_le_ncard_absLogHeight₁_le {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    (⌊Real.exp T⌋₊ : ℝ) ≤
      ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}.ncard : ℝ) :=
  (Nat.floor_le (Real.exp_pos T).le).trans (exp_le_ncard_absLogHeight₁_le k hr hT)

/-- Exponential lower bound for `projLineBoundedDegLogCount k r T`. -/
theorem exp_le_projLineBoundedDegLogCount {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp T ≤ (projLineBoundedDegLogCount k r T : ℝ) := by
  rw [projLineBoundedDegLogCount_eq_ncard_add_one hr hT, Nat.cast_add, Nat.cast_one]
  linarith [exp_le_ncard_absLogHeight₁_le k hr hT]

/-- Integer-floor exponential lower bound for `projLineBoundedDegLogCount k r T`. -/
theorem floor_exp_le_projLineBoundedDegLogCount {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    (⌊Real.exp T⌋₊ : ℝ) ≤ (projLineBoundedDegLogCount k r T : ℝ) :=
  (Nat.floor_le (Real.exp_pos T).le).trans (exp_le_projLineBoundedDegLogCount k hr hT)

/-- **Non-polynomial growth in logarithmic height (affine form)**: for every number field `k`,
`r ≥ 1`, and `D : ℕ`, no constant `C` bounds `#{α ∈ k̄ | [k(α) : k] ≤ r, h(α) ≤ T}` by `C * T ^ D`
for all `T ≥ 1`. -/
theorem not_exists_poly_bound_absLogHeight₁_count {r : ℕ} (hr : 1 ≤ r) (D : ℕ) :
    ¬ ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ({α : AlgebraicClosure k | Module.finrank k k⟮α⟯ ≤ r ∧ absLogHeight₁ α ≤ T}.ncard : ℝ) ≤
        C * T ^ D := by
  rintro ⟨C, hC⟩
  let M : ℝ := max 0 C + 1; let F : ℝ := ((D + 1).factorial : ℝ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos (D + 1))
  let T : ℝ := max 1 (M * F); have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT1; have hT_ge : M * F ≤ T := le_max_right _ _
  have hexp_le : T ^ (D + 1) / F ≤ C * T ^ D :=
    (Real.pow_div_factorial_le_exp (x := T) hT_pos.le (D + 1)).trans
      ((exp_le_ncard_absLogHeight₁_le k hr hT_pos.le).trans (hC T hT1))
  have hmul : T ^ (D + 1) ≤ max 0 C * F * T ^ D := by
    have h1 : T ^ (D + 1) ≤ C * T ^ D * F := (div_le_iff₀ hF_pos).mp hexp_le
    have h2 : C * T ^ D * F ≤ max 0 C * T ^ D * F := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)) hF_pos.le
    linarith
  have hTD_pos : 0 < T ^ D := pow_pos hT_pos D
  have hstrict : max 0 C * F * T ^ D < T ^ (D + 1) := by
    calc max 0 C * F * T ^ D
        < (max 0 C + 1) * F * T ^ D := by have : 0 < F * T ^ D := mul_pos hF_pos hTD_pos; nlinarith
      _ ≤ T * T ^ D := mul_le_mul_of_nonneg_right hT_ge hTD_pos.le
      _ = T ^ (D + 1) := (pow_succ' T D).symm
  linarith

/-- **Non-polynomial growth in logarithmic height on $\mathbb{P}^1(\overline{k})$**: for every
number field `k`, `r ≥ 1`, and `D : ℕ`, `projLineBoundedDegLogCount k r T` cannot be bounded by
`C * T ^ D` for all `T ≥ 1`. -/
theorem not_exists_poly_bound_projLineBoundedDegLogCount {r : ℕ} (hr : 1 ≤ r) (D : ℕ) :
    ¬ ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → (projLineBoundedDegLogCount k r T : ℝ) ≤ C * T ^ D := by
  rintro ⟨C, hC⟩; refine not_exists_poly_bound_absLogHeight₁_count k hr D ⟨C, fun T hT ↦ ?_⟩
  have h := hC T hT
  rw [projLineBoundedDegLogCount_eq_ncard_add_one hr (zero_le_one.trans hT), Nat.cast_add,
    Nat.cast_one] at h
  linarith

/-- Exact benchmark over `ℚ` at `r = 1`, `T = 1`: `projLineBoundedDegMulCount ℚ 1 1 = 4`. -/
theorem projLineBoundedDegMulCount_rat_one_one : projLineBoundedDegMulCount ℚ 1 1 = 4 := by
  classical
  rw [projLineBoundedDegMulCount_eq_ncard_add_one le_rfl le_rfl]
  have hset : {α : AlgebraicClosure ℚ | Module.finrank ℚ ℚ⟮α⟯ ≤ 1 ∧ absMulHeight₁ α ≤ 1} =
      (({0, 1, -1} : Finset (AlgebraicClosure ℚ)) : Set (AlgebraicClosure ℚ)) := by
    ext α; simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdeg, hht⟩
      obtain ⟨q, hq_map⟩ := IntermediateField.adjoin_simple_eq_bot_iff.mp
        (IntermediateField.finrank_eq_one_iff.mp (le_antisymm hdeg Module.finrank_pos))
      have hα_eq : α = (q : AlgebraicClosure ℚ) := by simpa using hq_map.symm
      rw [hα_eq] at hht ⊢
      have hq_ht : mulHeight₁ q ≤ 1 := by rwa [absMulHeight₁_ratCast] at hht
      rw [Rat.mulHeight₁_eq_max] at hq_ht
      have hmax : max q.num.natAbs q.den ≤ 1 := by exact_mod_cast hq_ht
      have hnum : q.num.natAbs ≤ 1 := (le_max_left _ _).trans hmax
      have hden : q.den = 1 := le_antisymm ((le_max_right _ _).trans hmax) q.den_pos
      have hq_eq : q = (q.num : ℚ) := q.num_div_den.symm.trans (by rw [hden, Nat.cast_one, div_one])
      rcases (by omega : q.num = 0 ∨ q.num = 1 ∨ q.num = -1) with hn0 | hn1 | hnm1
      · left; rw [hq_eq, hn0]; simp
      · right; left; rw [hq_eq, hn1]; simp
      · right; right; rw [hq_eq, hnm1]; simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨by rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨(0 : ℚ), map_zero _⟩,
          IntermediateField.finrank_bot], by simp⟩
      · exact ⟨by rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨(1 : ℚ), map_one _⟩,
          IntermediateField.finrank_bot], by simp⟩
      · exact ⟨by rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨(-1 : ℚ), by simp⟩,
          IntermediateField.finrank_bot], by simp⟩
  rw [hset, Set.ncard_coe_finset]
  have h01 : (0 : AlgebraicClosure ℚ) ≠ 1 := zero_ne_one
  have h0m1 : (0 : AlgebraicClosure ℚ) ≠ -1 := by norm_num
  have h1m1 : (1 : AlgebraicClosure ℚ) ≠ -1 := by norm_num
  rw [Finset.card_insert_of_notMem (by simp [h01, h0m1]),
    Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
end LogarithmicGrowth
end PaperLib.NumberField
end
