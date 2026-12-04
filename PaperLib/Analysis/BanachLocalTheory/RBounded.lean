module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# R-Boundedness of Operator Families and Square-Function Equivalence on `L^p`

This module introduces canonical Rademacher boundedness (`R`-boundedness) of families of bounded
linear operators between seminormed spaces, establishes its foundational structural calculus and
Kahane--Khintchine invariance, and proves the square-function characterization of `R`-boundedness
on scalar `L^p` spaces (`1 ≤ p < ∞`) together with the countable `L^p(μ, ℓ^2)` operator criterion.

## Main declarations

- `TauCeti.IsRBoundedWith`, `TauCeti.IsRBounded`, `TauCeti.isRBoundedWith_def`,
  `TauCeti.isRBounded_def`, `TauCeti.isRBoundedWith_iff`, `TauCeti.isRBounded_iff`: canonical
  `R`-boundedness predicates defined via first Rademacher moments `R_1`.
- `TauCeti.IsRBoundedWith.rademacherMoment_one_le`, `TauCeti.isRBoundedWith_of_forall_fintype`,
  `TauCeti.isRBounded_empty`, `TauCeti.IsRBounded.mono`, `TauCeti.IsRBounded.comp`,
  `TauCeti.isRBounded_range_iff`, `TauCeti.IsRBounded.of_indexed`: finite-index invariance,
  subset monotonicity, composition closure, and indexed-family characterizations.
- `TauCeti.IsRBoundedWith.opNorm_le`, `TauCeti.IsRBounded.uniformBounded`,
  `TauCeti.isRBoundedWith_singleton`, `TauCeti.IsRBounded.singleton`: uniform operator norm bounds
  and singleton `R`-boundedness.
- `TauCeti.rademacherMoment_one_subtype_le`, `TauCeti.rademacherMoment_one_smul_real_le`,
  `TauCeti.rademacherMoment_one_smul_le`, `TauCeti.IsRBoundedWith.union`,
  `TauCeti.IsRBounded.union`: Rademacher sub-sum contraction, Kahane scalar contraction over `ℝ`
  and `ℂ`, and finite-union stability.
- `TauCeti.IsRBoundedWith.rademacherMoment_le`, `TauCeti.isRBoundedWith_of_rademacherMoment_le`,
  `TauCeti.isRBounded_iff_rademacherMoment`, `TauCeti.isRBounded_iff_rademacherSecondMoment`:
  Kahane--Khintchine equivalence of `R`-boundedness across all finite moments `1 ≤ p < ∞`.
- `TauCeti.isRBoundedWith_of_innerProductSpace`, `TauCeti.IsRBounded.of_hilbert`,
  `TauCeti.isRBounded_iff_uniformBounded_of_hilbert`: equivalence of `R`-boundedness and uniform
  norm boundedness between inner product spaces.
- `TauCeti.eLpNorm_norm_toLp_two_eq_eLpNorm_sqrt_sum_sq`,
  `TauCeti.eLpNorm_sqrt_sum_sq_eq_lintegral`, `TauCeti.eLpNorm_sqrt_sum_sq_lt_top`,
  `TauCeti.ofReal_rademacherMoment_rpow_lp_eq_lintegral`,
  `TauCeti.rademacherMoment_lp_bounds_eLpNorm`, `TauCeti.rademacherMoment_one_lp_bounds_eLpNorm`,
  `TauCeti.rademacherMoment_one_lp_bounds_toReal`: two-sided Khintchine--Kahane equivalence between
  Rademacher moments in `Lp 𝕜 p μ` (`1 ≤ p < ∞`) and `L^p` square-function norms.
- `TauCeti.isRBounded_lp_iff_squareFunction`, `TauCeti.isRBounded_lp_iff_toLp_two`,
  `TauCeti.isRBounded_lp_iff_lintegral`: two-way square-function characterizations of
  `R`-boundedness on `Lp 𝕜 p μ` (`1 ≤ p < ∞`).
- `TauCeti.lpFinEmbed`, `TauCeti.lpFinEmbedLp`, `TauCeti.isRBounded_of_lp_two_bound`,
  `TauCeti.isRBounded_of_seq_lp_two_op`: finite-tuple embedding into `Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p μ`
  and sufficient criteria deducing `R`-boundedness from vector-valued `L^p(μ, ℓ^2)` operator bounds.
- `TauCeti.isRBoundedWith_smul_id`, `TauCeti.isRBounded_smul_id`,
  `TauCeti.not_isRBounded_nat_smul_id`: active positive and negative `[Nontrivial]` witnesses.
-/

public section

noncomputable section

open Finset MeasureTheory
open PaperLib.BanachLocalTheory
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Canonical R-boundedness predicate and basic structural API -/

section Basic

variable {𝕜 E F G : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F]
  [SeminormedAddCommGroup G] [Module 𝕜 G]

/-- A set `T` of continuous `𝕜`-linear operators `E →L[𝕜] F` is *`R`-bounded with constant `C`*
if `0 ≤ C` and every finite tuple `S₁, …, Sₙ ∈ T` and `x₁, …, xₙ ∈ E` satisfies
`R_1(S_k x_k) ≤ C * R_1(x_k)`, where `R_1` is the first Rademacher moment. -/
def IsRBoundedWith (C : ℝ) (T : Set (E →L[𝕜] F)) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → E →L[𝕜] F) (x : Fin n → E),
    (∀ k, S k ∈ T) →
      rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) ≤ C * rademacherMomentKhintchine 1 x

/-- A set `T` of continuous `𝕜`-linear operators `E →L[𝕜] F` is *`R`-bounded* if it is
`R`-bounded with some nonnegative real constant `C`. -/
def IsRBounded (T : Set (E →L[𝕜] F)) : Prop :=
  ∃ C : ℝ, IsRBoundedWith C T

/-- Defining formula for `IsRBoundedWith`. -/
theorem isRBoundedWith_def (C : ℝ) (T : Set (E →L[𝕜] F)) :
    IsRBoundedWith C T =
      (0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → E →L[𝕜] F) (x : Fin n → E),
        (∀ k, S k ∈ T) →
          rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) ≤ C * rademacherMomentKhintchine 1 x) :=
  (rfl)

/-- Defining formula for `IsRBounded`. -/
theorem isRBounded_def (T : Set (E →L[𝕜] F)) :
    IsRBounded T = ∃ C : ℝ, IsRBoundedWith C T :=
  (rfl)

/-- Equivalence characterization of `IsRBoundedWith`. -/
theorem isRBoundedWith_iff {C : ℝ} {T : Set (E →L[𝕜] F)} :
    IsRBoundedWith C T ↔
      0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → E →L[𝕜] F) (x : Fin n → E),
        (∀ k, S k ∈ T) →
          rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) ≤ C * rademacherMomentKhintchine 1 x :=
  Iff.rfl

/-- Equivalence characterization of `IsRBounded`. -/
theorem isRBounded_iff {T : Set (E →L[𝕜] F)} :
    IsRBounded T ↔ ∃ C : ℝ, IsRBoundedWith C T :=
  Iff.rfl

/-- An `R`-boundedness constant is nonnegative. -/
theorem IsRBoundedWith.nonneg {C : ℝ} {T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T) : 0 ≤ C :=
  h.1

/-- An `R`-bounded family with an explicit constant is `R`-bounded. -/
theorem IsRBoundedWith.isRBounded {C : ℝ} {T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T) :
    IsRBounded T :=
  ⟨C, h⟩

/-- Increasing the constant preserves `IsRBoundedWith`. -/
theorem IsRBoundedWith.mono_const {C C' : ℝ} {T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T)
    (hC : C ≤ C') : IsRBoundedWith C' T :=
  ⟨h.1.trans hC, fun n S x hS ↦
    (h.2 n S x hS).trans (mul_le_mul_of_nonneg_right hC (rademacherMoment_nonneg_khintchine 1 x))⟩

/-- Any subset of an `R`-bounded family with constant `C` is `R`-bounded with constant `C`. -/
theorem IsRBoundedWith.mono {C : ℝ} {S T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T)
    (hST : S ⊆ T) : IsRBoundedWith C S :=
  ⟨h.1, fun n U x hU ↦ h.2 n U x fun k ↦ hST (hU k)⟩

/-- Any subset of an `R`-bounded family is `R`-bounded. -/
theorem IsRBounded.mono {S T : Set (E →L[𝕜] F)} (h : IsRBounded T) (hST : S ⊆ T) :
    IsRBounded S :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.mono hST⟩

/-- The defining `R`-boundedness inequality holds for families indexed by any finite type. -/
theorem IsRBoundedWith.rademacherMoment_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ} {T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T) (S : ι → E →L[𝕜] F) (x : ι → E)
    (hS : ∀ k, S k ∈ T) :
    rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) ≤ C * rademacherMomentKhintchine 1 x := by
  let e := Fintype.equivFin ι
  have hbound := h.2 (Fintype.card ι) (S ∘ e.symm) (x ∘ e.symm) fun k ↦ hS (e.symm k)
  have h1 : rademacherMomentKhintchine 1 (fun k ↦ (S ∘ e.symm) k ((x ∘ e.symm) k)) =
      rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) :=
    rademacherMoment_comp_equiv_khintchine 1 e.symm (fun k ↦ S k (x k))
  have h2 : rademacherMomentKhintchine 1 (x ∘ e.symm) = rademacherMomentKhintchine 1 x :=
    rademacherMoment_comp_equiv_khintchine 1 e.symm x
  rwa [h1, h2] at hbound

/-- Conversely, verifying the `R`-boundedness inequality over all finite index types establishes
`IsRBoundedWith`. -/
theorem isRBoundedWith_of_forall_fintype {C : ℝ} {T : Set (E →L[𝕜] F)} (hC : 0 ≤ C)
    (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ι → E →L[𝕜] F) (x : ι → E),
      (∀ k, S k ∈ T) →
        rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) ≤ C * rademacherMomentKhintchine 1 x) :
    IsRBoundedWith C T :=
  ⟨hC, fun n S x hS ↦ h (Fin n) S x hS⟩

/-- The empty operator family is `R`-bounded with constant `0`. -/
theorem isRBoundedWith_empty : IsRBoundedWith 0 (∅ : Set (E →L[𝕜] F)) := by
  refine ⟨le_rfl, fun n S x hS ↦ ?_⟩
  cases n with
  | zero => simp
  | succ m => exact (hS 0).elim

/-- The empty operator family is `R`-bounded. -/
@[simp]
theorem isRBounded_empty : IsRBounded (∅ : Set (E →L[𝕜] F)) :=
  isRBoundedWith_empty.isRBounded

/-- Composition of two `R`-bounded families with constants `C₁` and `C₂` is `R`-bounded with
constant `C₁ * C₂`. -/
theorem IsRBoundedWith.comp {C₁ C₂ : ℝ} {T₁ : Set (F →L[𝕜] G)} {T₂ : Set (E →L[𝕜] F)}
    (h₁ : IsRBoundedWith C₁ T₁) (h₂ : IsRBoundedWith C₂ T₂) :
    IsRBoundedWith (C₁ * C₂) (Set.image2 ContinuousLinearMap.comp T₁ T₂) := by
  classical
  refine ⟨mul_nonneg h₁.1 h₂.1, fun n S x hS ↦ ?_⟩
  choose A hA B hB hAB using hS
  have hfun : (fun k ↦ S k (x k)) = fun k ↦ A k (B k (x k)) := funext fun k ↦ by
    rw [← hAB k]; rfl
  rw [hfun]
  calc rademacherMomentKhintchine 1 (fun k ↦ A k (B k (x k)))
      ≤ C₁ * rademacherMomentKhintchine 1 (fun k ↦ B k (x k)) := h₁.2 n A (fun k ↦ B k (x k)) hA
    _ ≤ C₁ * (C₂ * rademacherMomentKhintchine 1 x) := mul_le_mul_of_nonneg_left (h₂.2 n B x hB) h₁.1
    _ = C₁ * C₂ * rademacherMomentKhintchine 1 x := (mul_assoc _ _ _).symm

/-- Composition of two `R`-bounded families is `R`-bounded. -/
theorem IsRBounded.comp {T₁ : Set (F →L[𝕜] G)} {T₂ : Set (E →L[𝕜] F)}
    (h₁ : IsRBounded T₁) (h₂ : IsRBounded T₂) :
    IsRBounded (Set.image2 ContinuousLinearMap.comp T₁ T₂) :=
  let ⟨_, hC₁⟩ := h₁
  let ⟨_, hC₂⟩ := h₂
  (hC₁.comp hC₂).isRBounded

/-- Characterization of `IsRBoundedWith` for an indexed family `Set.range T`. -/
theorem isRBoundedWith_range_iff {ι : Type*} {C : ℝ} (T : ι → E →L[𝕜] F) :
    IsRBoundedWith C (Set.range T) ↔
      0 ≤ C ∧ ∀ (n : ℕ) (idx : Fin n → ι) (x : Fin n → E),
        rademacherMomentKhintchine 1 (fun k ↦ T (idx k) (x k)) ≤
          C * rademacherMomentKhintchine 1 x := by
  constructor
  · rintro ⟨hC, h⟩
    exact ⟨hC, fun n idx x ↦ h n (fun k ↦ T (idx k)) x fun k ↦ ⟨idx k, rfl⟩⟩
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun n S x hS ↦ ?_⟩
    choose idx hidx using hS
    simpa only [← hidx] using h n idx x

/-- Characterization of `IsRBounded` for an indexed family `Set.range T`. -/
theorem isRBounded_range_iff {ι : Type*} (T : ι → E →L[𝕜] F) :
    IsRBounded (Set.range T) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (idx : Fin n → ι) (x : Fin n → E),
        rademacherMomentKhintchine 1 (fun k ↦ T (idx k) (x k)) ≤
          C * rademacherMomentKhintchine 1 x := by
  simp only [isRBounded_iff, isRBoundedWith_range_iff]

/-- Helper for establishing `IsRBounded (Set.range T)` directly on an indexed family `T`. -/
theorem IsRBounded.of_indexed {ι : Type*} (T : ι → E →L[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (idx : Fin n → ι) (x : Fin n → E),
      rademacherMomentKhintchine 1 (fun k ↦ T (idx k) (x k)) ≤ C * rademacherMomentKhintchine 1 x) :
    IsRBounded (Set.range T) :=
  (isRBounded_range_iff T).2 ⟨C, hC, h⟩

end Basic

/-! ### Section 2: Uniform operator norm bounds and singletons -/

section NormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma rademacherMoment_one_fin_one {M : Type*} [SeminormedAddCommGroup M] (v : M) :
    rademacherMomentKhintchine 1 (fun _ : Fin 1 ↦ v) = ‖v‖ := by
  rw [rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
  simp_rw [Real.rpow_one, Fin.sum_univ_one, norm_units_zsmul]
  rw [expect_const univ_nonempty]

/-- Every operator in an `R`-bounded family with constant `C` has operator norm at most `C`. -/
theorem IsRBoundedWith.opNorm_le {C : ℝ} {T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T)
    {A : E →L[𝕜] F} (hA : A ∈ T) : ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound A h.1 fun v ↦ ?_
  have h1 := h.2 1 (fun _ ↦ A) (fun _ ↦ v) (fun _ ↦ hA)
  simpa only [rademacherMoment_one_fin_one] using h1

/-- Every `R`-bounded family of continuous linear operators is uniformly norm-bounded. -/
theorem IsRBounded.uniformBounded {T : Set (E →L[𝕜] F)} (h : IsRBounded T) :
    ∃ M : ℝ, ∀ A ∈ T, ‖A‖ ≤ M :=
  let ⟨C, hC⟩ := h
  ⟨C, fun _ hA ↦ hC.opNorm_le hA⟩

/-- Every singleton operator family `{A}` is `R`-bounded with constant `‖A‖`. -/
theorem isRBoundedWith_singleton (A : E →L[𝕜] F) : IsRBoundedWith ‖A‖ {A} := by
  refine ⟨norm_nonneg A, fun n S x hS ↦ ?_⟩
  have hfun : (fun k ↦ S k (x k)) = fun k ↦ A (x k) := funext fun k ↦ by
    rw [Set.mem_singleton_iff.1 (hS k)]
  rw [hfun]
  exact rademacherMoment_map_le_khintchine zero_lt_one A (norm_nonneg A) A.le_opNorm x

/-- Every singleton operator family `{A}` is `R`-bounded. -/
@[simp]
theorem IsRBounded.singleton (A : E →L[𝕜] F) : IsRBounded {A} :=
  (isRBoundedWith_singleton A).isRBounded

end NormedField

/-! ### Section 3: Rademacher contraction, unions, Kahane `L^p` equivalence, and Hilbert spaces -/

section RademacherContraction

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rademacher sub-sum contraction.** Restricting a finite family to a subset of indices cannot
increase its first Rademacher moment. -/
theorem rademacherMoment_one_subtype_le (p : ι → Prop) [DecidablePred p] (x : ι → E) :
    rademacherMomentKhintchine 1 (fun i : {i // p i} ↦ x i) ≤ rademacherMomentKhintchine 1 x := by
  let flip : ι → ℤˣ := fun i ↦ if p i then 1 else -1
  let σ : (ι → ℤˣ) ≃ (ι → ℤˣ) := Equiv.mulLeft flip
  have hsum (ε : ι → ℤˣ) :
      (∑ i : ι, ε i • x i) + ∑ i : ι, σ ε i • x i =
        (2 : ℤ) • ∑ i : ι, if p i then ε i • x i else 0 := by
    rw [← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : p i
    · simp [σ, flip, hi, two_zsmul]
    · simp [σ, flip, hi, Units.smul_def]
  have hpt (ε : ι → ℤˣ) :
      2 * ‖∑ i : ι, if p i then ε i • x i else 0‖ ≤
        ‖∑ i : ι, ε i • x i‖ + ‖∑ i : ι, σ ε i • x i‖ := by
    have h2 : ‖(2 : ℤ) • ∑ i : ι, if p i then ε i • x i else 0‖ =
        2 * ‖∑ i : ι, if p i then ε i • x i else 0‖ := by
      rw [norm_zsmul ℝ]; norm_num
    rw [← h2, ← hsum ε]
    exact norm_add_le _ _
  have hσ_exp :
      (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, σ ε i • x i‖) = 𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ε i • x i‖ :=
    Fintype.expect_equiv σ (fun ε ↦ ‖∑ i : ι, σ ε i • x i‖) (fun ε ↦ ‖∑ i : ι, ε i • x i‖)
      fun _ ↦ rfl
  have hexp_le :
      (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, if p i then ε i • x i else 0‖) ≤
        𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ε i • x i‖ := by
    have havg := expect_le_expect (s := univ) fun ε (_ : ε ∈ univ) ↦ hpt ε
    rw [← mul_expect, expect_add_distrib, hσ_exp] at havg
    linarith
  let eSplit : ({i // p i} ⊕ {i // ¬ p i}) ≃ ι := Equiv.sumCompl p
  let eSign : (({i // p i} → ℤˣ) × ({i // ¬ p i} → ℤˣ)) ≃ (ι → ℤˣ) :=
    (Equiv.sumArrowEquivProdArrow {i // p i} {i // ¬ p i} ℤˣ).symm.trans
      (eSplit.arrowCongr (Equiv.refl ℤˣ))
  have hsub_eq :
      (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, if p i then ε i • x i else 0‖) =
        𝔼 ε₁ : {i // p i} → ℤˣ, ‖∑ i : {i // p i}, ε₁ i • x i‖ := by
    rw [← Fintype.expect_equiv eSign (fun q ↦ ‖∑ i : {i // p i}, q.1 i • x i‖)
      (fun ε ↦ ‖∑ i : ι, if p i then ε i • x i else 0‖) fun ⟨ε₁, ε₂⟩ ↦ ?_]
    · rw [← univ_product_univ, expect_product]
      simp_rw [expect_const univ_nonempty]
    · congr 1
      rw [← eSplit.sum_comp, Fintype.sum_sum_type]
      have hleft :
          (∑ i : {i // p i},
            if p (eSplit (Sum.inl i)) then
              eSign (ε₁, ε₂) (eSplit (Sum.inl i)) • x (eSplit (Sum.inl i))
            else 0) = ∑ i : {i // p i}, ε₁ i • x i :=
        sum_congr rfl fun i _ ↦ by
          simp [eSign, eSplit, i.2]
      have hright :
          (∑ i : {i // ¬ p i},
            if p (eSplit (Sum.inr i)) then
              eSign (ε₁, ε₂) (eSplit (Sum.inr i)) • x (eSplit (Sum.inr i))
            else 0) = 0 :=
        sum_eq_zero fun i _ ↦ by simp [eSplit, i.2]
      rw [hleft, hright, add_zero]
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine, inv_one, Real.rpow_one,
    Real.rpow_one]
  simp_rw [Real.rpow_one]
  linarith [hsub_eq, hexp_le]

private lemma sum_prod_one_add_units_mul {n : ℕ} (a : Fin n → ℝ) :
    ∑ η : Fin n → ℤˣ, ∏ k : Fin n, (1 + (η k : ℝ) * a k) / 2 = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let e : ℤˣ × (Fin m → ℤˣ) ≃ (Fin (m + 1) → ℤˣ) := Fin.consEquiv fun _ ↦ ℤˣ
    rw [← e.sum_comp, ← univ_product_univ, sum_product]
    simp_rw [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← mul_sum,
      ih (fun k ↦ a k.succ), mul_one]
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    rw [univ_units_int, sum_pair hne]
    norm_num; ring

private lemma sum_prod_one_add_units_mul_coord {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    ∑ η : Fin n → ℤˣ, (∏ k : Fin n, (1 + (η k : ℝ) * a k) / 2) * (η j : ℝ) = a j := by
  induction n with
  | zero => exact j.elim0
  | succ m ih =>
    let e : ℤˣ × (Fin m → ℤˣ) ≃ (Fin (m + 1) → ℤˣ) := Fin.consEquiv fun _ ↦ ℤˣ
    rw [← e.sum_comp, ← univ_product_univ, sum_product]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp_rw [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      have hfac (δ : ℤˣ) :
          ∑ ε : Fin m → ℤˣ,
            ((1 + (δ : ℝ) * a 0) / 2 * ∏ k : Fin m, (1 + (ε k : ℝ) * a k.succ) / 2) * (δ : ℝ) =
          (1 + (δ : ℝ) * a 0) / 2 * (δ : ℝ) *
            ∑ ε : Fin m → ℤˣ, ∏ k : Fin m, (1 + (ε k : ℝ) * a k.succ) / 2 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hfac, sum_prod_one_add_units_mul, mul_one]
      have hne : (1 : ℤˣ) ≠ -1 := by decide
      rw [univ_units_int, sum_pair hne]
      norm_num; ring
    · simp_rw [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc,
        ← mul_sum, ih (fun k ↦ a k.succ) j']
      have hne : (1 : ℤˣ) ≠ -1 := by decide
      rw [univ_units_int, sum_pair hne]
      norm_num; ring

/-- **Real Kahane contraction principle.** Scaling a finite family `x` in a real seminormed space
by real coefficients `|a k| ≤ M` multiplies its first Rademacher moment by at most `M`. -/
theorem rademacherMoment_one_smul_real_le {M : ℝ} (hM : 0 ≤ M) (a : ι → ℝ)
    (ha : ∀ k, |a k| ≤ M) (x : ι → E) :
    rademacherMomentKhintchine 1 (fun k ↦ a k • x k) ≤ M * rademacherMomentKhintchine 1 x := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hzero : (fun k ↦ a k • x k) = 0 := funext fun k ↦ by
      have : a k = 0 := abs_nonpos_iff.1 (ha k)
      simp [this]
    rw [hzero, rademacherMoment_zero_khintchine zero_lt_one, zero_mul]
  · let e := Fintype.equivFin ι
    set n := Fintype.card ι
    set b : Fin n → ℝ := fun k ↦ a (e.symm k) / M
    set y : Fin n → E := x ∘ e.symm
    have hb : ∀ k, |b k| ≤ 1 := fun k ↦ by
      rw [abs_div, abs_of_pos hMpos]
      exact (div_le_one hMpos).2 (ha (e.symm k))
    let w : (Fin n → ℤˣ) → ℝ := fun η ↦ ∏ k : Fin n, (1 + (η k : ℝ) * b k) / 2
    have hw_nn (η : Fin n → ℤˣ) : 0 ≤ w η := by
      refine prod_nonneg fun k _ ↦ div_nonneg ?_ zero_le_two
      have h1 : -(1 : ℝ) ≤ (η k : ℝ) * b k := by
        have habs : |(η k : ℝ) * b k| ≤ 1 := by
          rw [abs_mul]
          rcases Int.units_eq_one_or (η k) with h | h <;> simp [h, hb k]
        exact neg_le_of_abs_le habs
      linarith
    have hw_sum : ∑ η : Fin n → ℤˣ, w η = 1 := sum_prod_one_add_units_mul b
    have hvec (ε : Fin n → ℤˣ) :
        ∑ k : Fin n, ε k • b k • y k =
          ∑ η : Fin n → ℤˣ, w η • ∑ k : Fin n, (ε k * η k) • y k := by
      simp_rw [smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      have hinner (η : Fin n → ℤˣ) :
          w η • (ε k * η k) • y k = (w η * (η k : ℝ)) • (ε k • y k) := by
        rw [mul_comm (ε k) (η k), mul_smul, smul_comm (w η) (η k), Units.smul_def,
          ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
      simp_rw [hinner]
      rw [← sum_smul, sum_prod_one_add_units_mul_coord b k, smul_comm]
    have hpt (ε : Fin n → ℤˣ) :
        ‖∑ k : Fin n, ε k • b k • y k‖ ≤
          ∑ η : Fin n → ℤˣ, w η * ‖∑ k : Fin n, (ε k * η k) • y k‖ := by
      rw [hvec ε]
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun η _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hw_nn η)]
    have hexp :
        rademacherMomentKhintchine 1 (fun k ↦ b k • y k) ≤ rademacherMomentKhintchine 1 y := by
      rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine, inv_one, Real.rpow_one,
    Real.rpow_one]
      simp_rw [Real.rpow_one]
      calc (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • b k • y k‖)
          ≤ 𝔼 ε : Fin n → ℤˣ, ∑ η : Fin n → ℤˣ, w η * ‖∑ k : Fin n, (ε k * η k) • y k‖ :=
            expect_le_expect fun ε _ ↦ hpt ε
        _ = ∑ η : Fin n → ℤˣ, w η * (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, (ε k * η k) • y k‖) := by
            rw [expect_sum_comm]
            exact sum_congr rfl fun η _ ↦ (mul_expect _ _ _).symm
        _ = ∑ η : Fin n → ℤˣ, w η * (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • y k‖) := by
            refine sum_congr rfl fun η _ ↦ congrArg (w η * ·) ?_
            exact Fintype.expect_equiv (Equiv.mulRight η)
              (fun ε ↦ ‖∑ k : Fin n, (ε k * η k) • y k‖)
              (fun ε ↦ ‖∑ k : Fin n, ε k • y k‖) fun _ ↦ rfl
        _ = (∑ η : Fin n → ℤˣ, w η) * (𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • y k‖) :=
            (sum_mul _ _ _).symm
        _ = 𝔼 ε : Fin n → ℤˣ, ‖∑ k : Fin n, ε k • y k‖ := by rw [hw_sum, one_mul]
    have hcomp :
        rademacherMomentKhintchine 1 (fun k ↦ a k • x k) =
          M * rademacherMomentKhintchine 1 (fun k ↦ b k • y k) := by
      have hscale : (fun k : Fin n ↦ a (e.symm k) • x (e.symm k)) =
          fun k ↦ M • (b k • y k) := funext fun k ↦ by
        simp [b, y, smul_smul, mul_div_cancel₀ _ hMpos.ne']
      rw [← rademacherMoment_comp_equiv_khintchine 1 e.symm (fun k ↦ a k • x k)]
      change rademacherMomentKhintchine 1 (fun k ↦ a (e.symm k) • x (e.symm k)) = _
      rw [hscale, rademacherMoment_smul_khintchine zero_lt_one M, Real.norm_of_nonneg hM]
    rw [hcomp, ← rademacherMoment_comp_equiv_khintchine 1 e.symm x]
    exact mul_le_mul_of_nonneg_left hexp hM

end RademacherContraction

section RCLikeProperties

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Kahane scalar contraction principle over `ℝ` or `ℂ`.** Scaling a finite family `x` in a
seminormed space over `𝕜` (`ℝ` or `ℂ`) by scalars `‖c k‖ ≤ M` multiplies its first Rademacher
moment by at most `2 * M`. -/
theorem rademacherMoment_one_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ} (hM : 0 ≤ M) (c : ι → 𝕜) (hc : ∀ k, ‖c k‖ ≤ M) (x : ι → E) :
    rademacherMomentKhintchine 1 (fun k ↦ c k • x k) ≤ 2 * M * rademacherMomentKhintchine 1 x := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have hreal_smul (r : ℝ) (v : E) : (r : 𝕜) • v = r • v := by
    rw [← RCLike.algebraMap_eq_ofReal]
    rfl
  have htri :
      rademacherMomentKhintchine 1 (fun k ↦ c k • x k) ≤
        rademacherMomentKhintchine 1 (fun k ↦ (RCLike.re (c k) : ℝ) • x k) +
          rademacherMomentKhintchine 1
            (fun k ↦ (RCLike.im (c k) : ℝ) • ((RCLike.I : 𝕜) • x k)) := by
    rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine,
      rademacherMoment_def_khintchine, inv_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    rw [← expect_add_distrib]
    refine expect_le_expect fun ε _ ↦ ?_
    have hsplit :
        ∑ k, ε k • c k • x k =
          (∑ k, ε k • (RCLike.re (c k) : ℝ) • x k) +
            ∑ k, ε k • (RCLike.im (c k) : ℝ) • ((RCLike.I : 𝕜) • x k) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← smul_add]
      congr 1
      calc c k • x k
          = ((RCLike.re (c k) : 𝕜) + (RCLike.im (c k) : 𝕜) * RCLike.I) • x k := by
            rw [RCLike.re_add_im]
        _ = (RCLike.re (c k) : 𝕜) • x k + ((RCLike.im (c k) : 𝕜) * RCLike.I) • x k :=
            add_smul _ _ _
        _ = (RCLike.re (c k) : ℝ) • x k +
              (RCLike.im (c k) : ℝ) • ((RCLike.I : 𝕜) • x k) := by
            rw [mul_smul, hreal_smul, hreal_smul]
    rw [hsplit]
    exact norm_add_le _ _
  have hre : rademacherMomentKhintchine 1 (fun k ↦ (RCLike.re (c k) : ℝ) • x k) ≤
      M * rademacherMomentKhintchine 1 x :=
    rademacherMoment_one_smul_real_le hM (fun k ↦ RCLike.re (c k))
      (fun k ↦ (RCLike.abs_re_le_norm (c k)).trans (hc k)) x
  have him : rademacherMomentKhintchine 1 (fun k ↦ (RCLike.im (c k) : ℝ) • ((RCLike.I : 𝕜) • x k)) ≤
      M * rademacherMomentKhintchine 1 x := by
    calc rademacherMomentKhintchine 1 (fun k ↦ (RCLike.im (c k) : ℝ) • ((RCLike.I : 𝕜) • x k))
        ≤ M * rademacherMomentKhintchine 1 (fun k ↦ (RCLike.I : 𝕜) • x k) :=
          rademacherMoment_one_smul_real_le hM (fun k ↦ RCLike.im (c k))
            (fun k ↦ (RCLike.abs_im_le_norm (c k)).trans (hc k)) (fun k ↦ (RCLike.I : 𝕜) • x k)
      _ = M * (‖(RCLike.I : 𝕜)‖ * rademacherMomentKhintchine 1 x) := by
          rw [rademacherMoment_smul_khintchine zero_lt_one (RCLike.I : 𝕜) x]
      _ ≤ M * (1 * rademacherMomentKhintchine 1 x) := by
          gcongr
          · exact rademacherMoment_nonneg_khintchine 1 x
          · rw [RCLike.norm_I]
            split_ifs <;> norm_num
      _ = M * rademacherMomentKhintchine 1 x := by rw [one_mul]
  linarith

/-- The union of two `R`-bounded families with constants `C₁` and `C₂` is `R`-bounded with
constant `C₁ + C₂`. -/
theorem IsRBoundedWith.union {C₁ C₂ : ℝ} {T₁ T₂ : Set (E →L[𝕜] F)}
    (h₁ : IsRBoundedWith C₁ T₁) (h₂ : IsRBoundedWith C₂ T₂) :
    IsRBoundedWith (C₁ + C₂) (T₁ ∪ T₂) := by
  classical
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  refine ⟨add_nonneg h₁.1 h₂.1, fun n S x hS ↦ ?_⟩
  let p : Fin n → Prop := fun k ↦ S k ∈ T₁
  let A := {k : Fin n // p k}
  let B := {k : Fin n // ¬ p k}
  let eSplit : (A ⊕ B) ≃ Fin n := Equiv.sumCompl p
  let eSign : ((A → ℤˣ) × (B → ℤˣ)) ≃ (Fin n → ℤˣ) :=
    (Equiv.sumArrowEquivProdArrow A B ℤˣ).symm.trans (eSplit.arrowCongr (Equiv.refl ℤˣ))
  have hsplit :
      rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) ≤
        rademacherMomentKhintchine 1 (fun k : A ↦ S k (x k)) +
          rademacherMomentKhintchine 1 (fun k : B ↦ S k (x k)) := by
    rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine,
      rademacherMoment_def_khintchine, inv_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    simp_rw [Real.rpow_one]
    rw [← Fintype.expect_equiv eSign
      (fun q ↦ ‖∑ k : Fin n, eSign q k • S k (x k)‖)
      (fun ε ↦ ‖∑ k : Fin n, ε k • S k (x k)‖) fun _ ↦ rfl]
    have hpt : ∀ q : (A → ℤˣ) × (B → ℤˣ),
        ‖∑ k : Fin n, eSign q k • S k (x k)‖ ≤
          ‖∑ k : A, q.1 k • S k (x k)‖ + ‖∑ k : B, q.2 k • S k (x k)‖ := by
      rintro ⟨ε₁, ε₂⟩
      have heq : ∑ k : Fin n, eSign (ε₁, ε₂) k • S k (x k) =
          (∑ k : A, ε₁ k • S k (x k)) + ∑ k : B, ε₂ k • S k (x k) := by
        rw [← eSplit.sum_comp, Fintype.sum_sum_type]
        simp only [eSign, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply, Equiv.symm_apply_apply,
          Equiv.sumArrowEquivProdArrow_symm_apply_inl,
          Equiv.sumArrowEquivProdArrow_symm_apply_inr, eSplit]
        rfl
      rw [heq]
      exact norm_add_le _ _
    have hle1 : (𝔼 q : (A → ℤˣ) × (B → ℤˣ), ‖∑ k : Fin n, eSign q k • S k (x k)‖) ≤
        (𝔼 q : (A → ℤˣ) × (B → ℤˣ), ‖∑ k : A, q.1 k • S k (x k)‖) +
          𝔼 q : (A → ℤˣ) × (B → ℤˣ), ‖∑ k : B, q.2 k • S k (x k)‖ := by
      rw [← expect_add_distrib]
      exact expect_le_expect fun q _ ↦ hpt q
    have hfst : (𝔼 q : (A → ℤˣ) × (B → ℤˣ), ‖∑ k : A, q.1 k • S k (x k)‖) =
        𝔼 ε₁ : A → ℤˣ, ‖∑ k : A, ε₁ k • S k (x k)‖ := by
      rw [← univ_product_univ, expect_product]
      simp_rw [expect_const univ_nonempty]
    have hsnd : (𝔼 q : (A → ℤˣ) × (B → ℤˣ), ‖∑ k : B, q.2 k • S k (x k)‖) =
        𝔼 ε₂ : B → ℤˣ, ‖∑ k : B, ε₂ k • S k (x k)‖ := by
      rw [← univ_product_univ, expect_product, expect_comm]
      simp_rw [expect_const univ_nonempty]
    linarith
  have h1 : rademacherMomentKhintchine 1 (fun k : A ↦ S k (x k)) ≤
      C₁ * rademacherMomentKhintchine 1 x :=
    (h₁.rademacherMoment_one_le (fun k : A ↦ S k) (fun k : A ↦ x k) fun k ↦ k.2).trans
      (mul_le_mul_of_nonneg_left (rademacherMoment_one_subtype_le p x) h₁.1)
  have h2 : rademacherMomentKhintchine 1 (fun k : B ↦ S k (x k)) ≤
      C₂ * rademacherMomentKhintchine 1 x :=
    (h₂.rademacherMoment_one_le (fun k : B ↦ S k) (fun k : B ↦ x k)
      fun k ↦ (hS k.1).resolve_left k.2).trans
      (mul_le_mul_of_nonneg_left (rademacherMoment_one_subtype_le (fun k ↦ ¬ p k) x) h₂.1)
  linarith

/-- The union of two `R`-bounded operator families is `R`-bounded. -/
theorem IsRBounded.union {T₁ T₂ : Set (E →L[𝕜] F)} (h₁ : IsRBounded T₁) (h₂ : IsRBounded T₂) :
    IsRBounded (T₁ ∪ T₂) :=
  let ⟨_, hC₁⟩ := h₁
  let ⟨_, hC₂⟩ := h₂
  (hC₁.union hC₂).isRBounded

private lemma rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    {p : ℝ} (hp : 1 ≤ p) (y : ι → M) :
    rademacherMomentKhintchine p y ≤ khintchineUpperConst p * rademacherSecondMoment y := by
  have hk := (kahane_rademacherMoment_bounds hp y).2
  refine hk.trans_eq ?_
  congr 1
  rw [khintchineUpperConst_def]
  split_ifs with hp2
  · have hceil : ⌈p / 2⌉₊ = 1 := le_antisymm (Nat.ceil_le.2 (by linarith))
      (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
    rw [hceil]; norm_num
  · push Not at hp2
    have hm : (1 : ℝ) ≤ ⌈p / 2⌉₊ :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
    rw [max_eq_right (by linarith : (1 : ℝ) ≤ 2 * (⌈p / 2⌉₊ : ℝ) - 1)]

private lemma rademacherMoment_le_sqrt_two_mul_rademacherMoment_one
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup M] [NormedSpace ℝ M]
    {p : ℝ} (hp : 1 ≤ p) (y : ι → M) :
    rademacherMomentKhintchine p y ≤
      khintchineUpperConst p * √2 * rademacherMomentKhintchine 1 y := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hR2 : rademacherSecondMoment y ≤ √2 * rademacherMomentKhintchine 1 y := by
    have hlo := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one y
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hsqrt2, mul_comm] at hlo
    exact hlo
  calc rademacherMomentKhintchine p y
      ≤ khintchineUpperConst p * rademacherSecondMoment y :=
        rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment hp y
    _ ≤ khintchineUpperConst p * (√2 * rademacherMomentKhintchine 1 y) :=
        mul_le_mul_of_nonneg_left hR2 (khintchineUpperConst_pos p).le
    _ = khintchineUpperConst p * √2 * rademacherMomentKhintchine 1 y := (mul_assoc _ _ _).symm

/-- **Kahane `L^p` propagation of `R`-boundedness.** An `R`-bounded family with constant `C`
satisfies the `p`-th Rademacher moment bound for every finite exponent `p ≥ 1` and every finite
index type `ι`, with explicit constant `khintchineUpperConst p * √2 * C`. -/
theorem IsRBoundedWith.rademacherMoment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C p : ℝ} {T : Set (E →L[𝕜] F)} (h : IsRBoundedWith C T) (hp : 1 ≤ p)
    (S : ι → E →L[𝕜] F) (x : ι → E) (hS : ∀ k, S k ∈ T) :
    rademacherMomentKhintchine p (fun k ↦ S k (x k)) ≤
      khintchineUpperConst p * √2 * C * rademacherMomentKhintchine p x := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hKnn : 0 ≤ khintchineUpperConst p * √2 :=
    mul_nonneg (khintchineUpperConst_pos p).le (Real.sqrt_nonneg 2)
  calc rademacherMomentKhintchine p (fun k ↦ S k (x k))
      ≤ khintchineUpperConst p * √2 * rademacherMomentKhintchine 1 (fun k ↦ S k (x k)) :=
        rademacherMoment_le_sqrt_two_mul_rademacherMoment_one hp _
    _ ≤ khintchineUpperConst p * √2 * (C * rademacherMomentKhintchine 1 x) :=
        mul_le_mul_of_nonneg_left (h.rademacherMoment_one_le S x hS) hKnn
    _ ≤ khintchineUpperConst p * √2 * (C * rademacherMomentKhintchine p x) := by
        gcongr
        · exact h.1
        · exact rademacherMoment_mono zero_lt_one hp x
    _ = khintchineUpperConst p * √2 * C * rademacherMomentKhintchine p x := (mul_assoc _ _ _).symm

/-- Conversely, a `p`-th Rademacher moment bound (`p ≥ 1`) with constant `C` implies
`IsRBoundedWith (C * (khintchineUpperConst p * √2)) T`. -/
theorem isRBoundedWith_of_rademacherMoment_le {C p : ℝ} {T : Set (E →L[𝕜] F)}
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (S : Fin n → E →L[𝕜] F) (x : Fin n → E),
      (∀ k, S k ∈ T) →
        rademacherMomentKhintchine p (fun k ↦ S k (x k)) ≤ C * rademacherMomentKhintchine p x) :
    IsRBoundedWith (C * (khintchineUpperConst p * √2)) T := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  refine ⟨mul_nonneg hC (mul_nonneg (khintchineUpperConst_pos p).le (Real.sqrt_nonneg 2)),
    fun n S x hS ↦ ?_⟩
  calc rademacherMomentKhintchine 1 (fun k ↦ S k (x k))
      ≤ rademacherMomentKhintchine p (fun k ↦ S k (x k)) := rademacherMoment_mono zero_lt_one hp _
    _ ≤ C * rademacherMomentKhintchine p x := h n S x hS
    _ ≤ C * (khintchineUpperConst p * √2 * rademacherMomentKhintchine 1 x) :=
        mul_le_mul_of_nonneg_left (rademacherMoment_le_sqrt_two_mul_rademacherMoment_one hp x) hC
    _ = C * (khintchineUpperConst p * √2) * rademacherMomentKhintchine 1 x := (mul_assoc _ _ _).symm

/-- **Kahane equivalence of `R`-boundedness across all `1 ≤ p < ∞`.** A family `T` is `R`-bounded
if and only if it satisfies the `p`-th Rademacher moment inequality for any fixed `p ≥ 1`. -/
theorem isRBounded_iff_rademacherMoment {p : ℝ} (hp : 1 ≤ p) {T : Set (E →L[𝕜] F)} :
    IsRBounded T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → E →L[𝕜] F) (x : Fin n → E),
        (∀ k, S k ∈ T) →
          rademacherMomentKhintchine p (fun k ↦ S k (x k)) ≤
            C * rademacherMomentKhintchine p x := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨khintchineUpperConst p * √2 * C,
      mul_nonneg (mul_nonneg (khintchineUpperConst_pos p).le (Real.sqrt_nonneg 2)) hC.1,
      fun n S x hS ↦ hC.rademacherMoment_le hp S x hS⟩
  · rintro ⟨C, hC, h⟩
    exact (isRBoundedWith_of_rademacherMoment_le hp hC h).isRBounded

/-- **`L^2` Rademacher characterization of `R`-boundedness.** A family `T` is `R`-bounded if and
only if it satisfies the Rademacher second-moment inequality. -/
theorem isRBounded_iff_rademacherSecondMoment {T : Set (E →L[𝕜] F)} :
    IsRBounded T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → E →L[𝕜] F) (x : Fin n → E),
        (∀ k, S k ∈ T) →
          rademacherSecondMoment (fun k ↦ S k (x k)) ≤ C * rademacherSecondMoment x := by
  simpa only [rademacherMoment_two_eq_rademacherSecondMoment] using
    isRBounded_iff_rademacherMoment (p := 2) (by norm_num) (T := T)

end RCLikeProperties

section Hilbert

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Every uniformly norm-bounded operator family `T` between inner product spaces
(`∀ A ∈ T, ‖A‖ ≤ M`) is `R`-bounded with explicit constant `√2 * M`. -/
theorem isRBoundedWith_of_innerProductSpace {M : ℝ} (hM : 0 ≤ M) {T : Set (H₁ →L[𝕜] H₂)}
    (hT : ∀ A ∈ T, ‖A‖ ≤ M) : IsRBoundedWith (√2 * M) T := by
  let : NormedSpace ℝ H₁ := .restrictScalars ℝ 𝕜 H₁
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨mul_nonneg hsqrt2.le hM, fun n S x hS ↦ ?_⟩
  have hL2 :
      ‖WithLp.toLp 2 (fun k ↦ S k (x k))‖ ≤ M * ‖WithLp.toLp 2 x‖ := by
    refine (sq_le_sq₀ (PiLp.norm_nonneg' _)
      (mul_nonneg hM (PiLp.norm_nonneg' _))).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    have hk : ‖S k (x k)‖ ≤ M * ‖x k‖ :=
      (S k).le_opNorm (x k) |>.trans (mul_le_mul_of_nonneg_right (hT (S k) (hS k)) (norm_nonneg _))
    simpa only [PiLp.toLp_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hk 2
  have hR2 : rademacherSecondMoment x ≤ √2 * rademacherMomentKhintchine 1 x := by
    have hlo := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one x
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hsqrt2, mul_comm] at hlo
    exact hlo
  calc rademacherMomentKhintchine 1 (fun k ↦ S k (x k))
      ≤ rademacherSecondMoment (fun k ↦ S k (x k)) :=
        rademacherMoment_one_le_rademacherSecondMoment _
    _ = ‖WithLp.toLp 2 (fun k ↦ S k (x k))‖ :=
        rademacherSecondMoment_eq_norm_toLp_two 𝕜 _
    _ ≤ M * ‖WithLp.toLp 2 x‖ := hL2
    _ = M * rademacherSecondMoment x := by rw [rademacherSecondMoment_eq_norm_toLp_two 𝕜]
    _ ≤ M * (√2 * rademacherMomentKhintchine 1 x) := mul_le_mul_of_nonneg_left hR2 hM
    _ = √2 * M * rademacherMomentKhintchine 1 x := by ring

/-- Every norm-bounded family of operators between inner product (in particular, Hilbert) spaces
is `R`-bounded. -/
theorem IsRBounded.of_hilbert {T : Set (H₁ →L[𝕜] H₂)} (hT : ∃ M : ℝ, ∀ A ∈ T, ‖A‖ ≤ M) :
    IsRBounded T := by
  rcases hT with ⟨M, hM⟩
  exact (isRBoundedWith_of_innerProductSpace (le_max_right M 0) fun A hA ↦
    (hM A hA).trans (le_max_left M 0)).isRBounded

/-- Between inner product (in particular, Hilbert) spaces, `R`-boundedness is equivalent to
uniform operator-norm boundedness. -/
theorem isRBounded_iff_uniformBounded_of_hilbert {T : Set (H₁ →L[𝕜] H₂)} :
    IsRBounded T ↔ ∃ M : ℝ, ∀ A ∈ T, ‖A‖ ≤ M :=
  ⟨IsRBounded.uniformBounded, IsRBounded.of_hilbert⟩

end Hilbert

/-! ### Section 4: Square-function equivalence on `Lp 𝕜 p μ` (`1 ≤ p < ∞`) -/

section LpSquareFunctionBasic

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞}

private lemma coeFn_units_smul_lp (u : ℤˣ) (f : Lp 𝕜 p μ) :
    ⇑(u • f) =ᵐ[μ] fun x ↦ u • (f : α → 𝕜) x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · filter_upwards with x; simp
  · filter_upwards [Lp.coeFn_neg f] with x hx
    simpa [Units.smul_def] using hx

private lemma coeFn_sum_units_smul_lp {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (f : ι → Lp 𝕜 p μ) :
    ⇑(∑ k, ε k • f k) =ᵐ[μ] fun x ↦ ∑ k, ε k • (f k : α → 𝕜) x := by
  have hterms : ∀ k : ι, ⇑(ε k • f k) =ᵐ[μ] fun x ↦ ε k • (f k : α → 𝕜) x :=
    fun k ↦ coeFn_units_smul_lp (ε k) (f k)
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun k ↦ ε k • f k),
    ae_all_iff.2 hterms] with x hx htx
  rw [hx]
  exact sum_congr rfl fun k _ ↦ htx k

private lemma stronglyMeasurable_sqrt_sum_sq {ι : Type*} [Fintype ι] (f : ι → Lp 𝕜 p μ) :
    StronglyMeasurable (fun x ↦ Real.sqrt (∑ k : ι, ‖(f k : α → 𝕜) x‖ ^ 2)) := by
  refine Real.continuous_sqrt.comp_stronglyMeasurable ?_
  exact Finset.stronglyMeasurable_fun_sum univ fun k _ ↦
    ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable (Lp.stronglyMeasurable (f k))

/-- The `eLpNorm` of the pointwise `PiLp 2` norm of a finite `Lp` tuple coincides with the
`eLpNorm` of its explicit real square function. -/
theorem eLpNorm_norm_toLp_two_eq_eLpNorm_sqrt_sum_sq {ι : Type*} [Fintype ι]
    (f : ι → Lp 𝕜 p μ) :
    eLpNorm (fun x ↦ ‖WithLp.toLp 2 (fun k ↦ (f k : α → 𝕜) x)‖) p μ =
      eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
  congr 1
  ext x
  exact PiLp.norm_eq_of_L2 (WithLp.toLp 2 fun k ↦ (f k : α → 𝕜) x)

/-- Embeds a finite tuple `f : Fin n → Lp 𝕜 p μ` pointwise into `lp (fun _ : ℕ ↦ 𝕜) 2` by placing
`(f k : α → 𝕜) x` in coordinate `k < n` and `0` in all coordinates `m ≥ n`. -/
def lpFinEmbed {n : ℕ} (f : Fin n → Lp 𝕜 p μ) (x : α) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ∑ k : Fin n, lp.single 2 (k : ℕ) ((f k : α → 𝕜) x)

/-- Defining formula for `lpFinEmbed`. -/
theorem lpFinEmbed_def {n : ℕ} (f : Fin n → Lp 𝕜 p μ) (x : α) :
    lpFinEmbed f x = ∑ k : Fin n, lp.single 2 (k : ℕ) ((f k : α → 𝕜) x) :=
  (rfl)

/-- Coordinate evaluation of `lpFinEmbed`. -/
@[simp]
theorem lpFinEmbed_apply {n : ℕ} (f : Fin n → Lp 𝕜 p μ) (x : α) (m : ℕ) :
    lpFinEmbed f x m = if h : m < n then (f ⟨m, h⟩ : α → 𝕜) x else 0 := by
  rw [lpFinEmbed_def, lp.coeFn_sum, Finset.sum_apply]
  by_cases hm : m < n
  · rw [dite_eq_left hm, Finset.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · exact lp.single_apply_self 2 m _
    · intro k _ hk
      exact lp.single_apply_ne 2 (k : ℕ) _ fun hval ↦ hk (Fin.ext hval.symm)
    · exact fun h ↦ (h (mem_univ _)).elim
  · rw [dite_eq_right hm]
    refine sum_eq_zero fun k _ ↦ lp.single_apply_ne 2 (k : ℕ) _ ?_
    omega

/-- Pointwise `ℓ^2` norm of `lpFinEmbed f x` equals the square function `√(∑ k, ‖f k x‖ ^ 2)`. -/
@[simp]
theorem norm_lpFinEmbed {n : ℕ} (f : Fin n → Lp 𝕜 p μ) (x : α) :
    ‖lpFinEmbed f x‖ = Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖lpFinEmbed f x‖ ^ 2 = ∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2 := by
    let g : ℕ → 𝕜 := fun m ↦ if h : m < n then (f ⟨m, h⟩ : α → 𝕜) x else 0
    have hsum_eq : lpFinEmbed f x = ∑ m ∈ range n, lp.single 2 m (g m) := by
      rw [lpFinEmbed_def, ← Fin.sum_univ_eq_sum_range (fun m ↦ lp.single 2 m (g m)) n]
      refine sum_congr rfl fun k _ ↦ ?_
      simp [g, k.2]
    have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) h2 g (range n)
    rw [← hsum_eq] at hnorm
    have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2r] at hnorm
    simp_rw [Real.rpow_two] at hnorm
    rw [hnorm, ← Fin.sum_univ_eq_sum_range (fun m ↦ ‖g m‖ ^ 2) n]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [g, k.2]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- `lpFinEmbed f` is strongly measurable. -/
theorem stronglyMeasurable_lpFinEmbed {n : ℕ} (f : Fin n → Lp 𝕜 p μ) :
    StronglyMeasurable (lpFinEmbed f) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact Finset.stronglyMeasurable_fun_sum univ fun (k : Fin n) _ ↦
    (lp.isometry_single (E := fun _ : ℕ ↦ 𝕜) (p := 2) (k : ℕ)).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable (f k))

/-- The `L^p` norm of the square function of any finite tuple in `Lp 𝕜 p μ` is finite. -/
theorem eLpNorm_sqrt_sum_sq_lt_top {ι : Type*} [Fintype ι] (f : ι → Lp 𝕜 p μ) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ < ∞ := by
  have hsum_mem : MemLp (fun x ↦ ∑ k : ι, ‖(f k : α → 𝕜) x‖) p μ :=
    memLp_finsetSum univ fun k _ ↦ (Lp.memLp (f k)).norm
  have hle : ∀ x : α, ‖Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)‖ ≤ ‖∑ k, ‖(f k : α → 𝕜) x‖‖ := by
    intro x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  exact (hsum_mem.mono (stronglyMeasurable_sqrt_sum_sq f).aestronglyMeasurable
    (Filter.Eventually.of_forall hle)).eLpNorm_lt_top

/-- `lpFinEmbed f` belongs to `MemLp · p μ`. -/
theorem memLp_lpFinEmbed {n : ℕ} (f : Fin n → Lp 𝕜 p μ) :
    MemLp (lpFinEmbed f) p μ := by
  have hmeas : AEStronglyMeasurable (lpFinEmbed f) μ :=
    (stronglyMeasurable_lpFinEmbed f).aestronglyMeasurable
  rw [memLp_iff, ← eLpNorm_norm (lpFinEmbed f) hmeas]
  simpa only [norm_lpFinEmbed] using eLpNorm_sqrt_sum_sq_lt_top f

/-- Canonical embedding of a finite tuple `f : Fin n → Lp 𝕜 p μ` into the Bochner space
`Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p μ`. -/
def lpFinEmbedLp {n : ℕ} (f : Fin n → Lp 𝕜 p μ) : Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p μ :=
  (memLp_lpFinEmbed f).toLp (lpFinEmbed f)

/-- Defining formula for `lpFinEmbedLp`. -/
theorem lpFinEmbedLp_def {n : ℕ} (f : Fin n → Lp 𝕜 p μ) :
    lpFinEmbedLp f = (memLp_lpFinEmbed f).toLp (lpFinEmbed f) :=
  (rfl)

/-- Almost-everywhere representative of `lpFinEmbedLp f`. -/
theorem lpFinEmbedLp_coeFn {n : ℕ} (f : Fin n → Lp 𝕜 p μ) :
    ⇑(lpFinEmbedLp f) =ᵐ[μ] lpFinEmbed f :=
  MemLp.coeFn_toLp (memLp_lpFinEmbed f)

/-- The `eLpNorm` of `lpFinEmbedLp f` equals the `L^p` square-function norm of `f`. -/
@[simp]
theorem eLpNorm_lpFinEmbedLp {n : ℕ} (f : Fin n → Lp 𝕜 p μ) :
    eLpNorm (lpFinEmbedLp f) p μ =
      eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
  calc eLpNorm (lpFinEmbedLp f) p μ
      = eLpNorm (lpFinEmbed f) p μ := eLpNorm_congr_ae (lpFinEmbedLp_coeFn f)
    _ = eLpNorm (fun x ↦ ‖lpFinEmbed f x‖) p μ :=
        (eLpNorm_norm (lpFinEmbed f) (stronglyMeasurable_lpFinEmbed f).aestronglyMeasurable).symm
    _ = eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
        simp_rw [norm_lpFinEmbed]

/-- The `Lp` norm of `lpFinEmbedLp f` equals the real `L^p` square-function norm of `f`. -/
theorem norm_lpFinEmbedLp {n : ℕ} (f : Fin n → Lp 𝕜 p μ) :
    ‖lpFinEmbedLp f‖ =
      (eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal := by
  rw [Lp.norm_def, eLpNorm_lpFinEmbedLp]

end LpSquareFunctionBasic

section LpSquareFunction

variable {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Exact Lebesgue-integral formula for the `L^p` norm (`1 ≤ p < ∞`) of the square function
`x ↦ √(∑ k, ‖f k x‖ ^ 2)` of a finite tuple `f : ι → Lp 𝕜 p μ`. -/
theorem eLpNorm_sqrt_sum_sq_eq_lintegral {ι : Type*} [Fintype ι]
    (hp : p ≠ ∞) (f : ι → Lp 𝕜 p μ) :
    eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ =
      (∫⁻ x, (∑ k, ‖(f k : α → 𝕜) x‖ₑ ^ (2 : ℕ)) ^ (p.toReal / 2) ∂μ) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    (stronglyMeasurable_sqrt_sum_sq f).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hsum_nn : 0 ≤ ∑ k : ι, ‖(f k : α → 𝕜) x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt_enorm :
      ‖Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)‖ₑ =
        (∑ k, ‖(f k : α → 𝕜) x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsqrt_enorm, ← ENNReal.rpow_mul, one_div_mul_eq_div]

/-- **Exact integral representation of `p`-th Rademacher moments in `Lp 𝕜 p μ`.** For `1 ≤ p < ∞`
and any finite tuple `f : ι → Lp 𝕜 p μ`, raising `rademacherMomentKhintchine p.toReal f` to the
`p.toReal`-th power commutes the finite Rademacher expectation with the Lebesgue integral over
`μ`. -/
theorem ofReal_rademacherMoment_rpow_lp_eq_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : p ≠ ∞) (f : ι → Lp 𝕜 p μ) :
    ENNReal.ofReal (rademacherMomentKhintchine p.toReal f) ^ p.toReal =
      ∫⁻ x, ENNReal.ofReal
        (rademacherMomentKhintchine p.toReal (fun k ↦ (f k : α → 𝕜) x)) ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq_ge1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hq_pos : 0 < p.toReal := zero_lt_one.trans_le hq_ge1
  set q := p.toReal
  set N : ℕ := Fintype.card (ι → ℤˣ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  have hN_ne_zero : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hterm (ε : ι → ℤˣ) :
      ENNReal.ofReal (‖∑ k, ε k • f k‖ ^ q) =
        ∫⁻ x, ‖∑ k, ε k • (f k : α → 𝕜) x‖ₑ ^ q ∂μ := by
    set g : Lp 𝕜 p μ := ∑ k, ε k • f k
    have hg_enorm : ENNReal.ofReal ‖g‖ = eLpNorm g p μ := by
      rw [ofReal_norm, Lp.eNorm_def]
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hq_pos.le, hg_enorm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable g),
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_sum_units_smul_lp ε f] with x hx
    rw [hx]
  have hmeas (ε : ι → ℤˣ) :
      AEMeasurable (fun x ↦ ‖∑ k, ε k • (f k : α → 𝕜) x‖ₑ ^ q) μ := by
    have hsm : StronglyMeasurable (fun x ↦ ∑ k, ε k • (f k : α → 𝕜) x) :=
      Finset.stronglyMeasurable_fun_sum univ fun k _ ↦
        (continuous_const_smul (ε k)).comp_stronglyMeasurable (Lp.stronglyMeasurable (f k))
    exact hsm.eNorm.aemeasurable.pow_const q
  rw [ENNReal.ofReal_rpow_of_nonneg (rademacherMoment_nonneg_khintchine q f) hq_pos.le,
    rademacherMoment_rpow_khintchine hq_pos.ne', Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  simp_rw [hterm]
  rw [← lintegral_finsetSum' univ fun ε _ ↦ hmeas ε,
    ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hN_ne_zero)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (rademacherMoment_nonneg_khintchine q _) hq_pos.le,
    rademacherMoment_rpow_khintchine hq_pos.ne', Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _,
    ENNReal.div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun ε _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]

/-- **Two-sided `p`-th Rademacher moment vs square-function equivalence on `Lp 𝕜 p μ`.**
For `1 ≤ p < ∞` and any finite tuple `f : ι → Lp 𝕜 p μ`, `rademacherMomentKhintchine p.toReal f` is
equivalent to the `L^p` square-function norm with the universal scalar Khintchine constants
`khintchineLowerConst p.toReal` and `khintchineUpperConst p.toReal`. -/
theorem rademacherMoment_lp_bounds_eLpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : p ≠ ∞) (f : ι → Lp 𝕜 p μ) :
    ENNReal.ofReal (khintchineLowerConst p.toReal) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ ≤
      ENNReal.ofReal (rademacherMomentKhintchine p.toReal f) ∧
    ENNReal.ofReal (rademacherMomentKhintchine p.toReal f) ≤
      ENNReal.ofReal (khintchineUpperConst p.toReal) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq_ge1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hq_pos : 0 < p.toReal := zero_lt_one.trans_le hq_ge1
  set q := p.toReal
  set S := eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ
  have hS_pow : S ^ q = ∫⁻ x, ‖WithLp.toLp 2 (fun k ↦ (f k : α → 𝕜) x)‖ₑ ^ q ∂μ := by
    dsimp only [S]
    rw [← eLpNorm_norm_toLp_two_eq_eLpNorm_sqrt_sum_sq f,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        (by
          have heq : (fun x ↦ ‖WithLp.toLp 2 (fun k ↦ (f k : α → 𝕜) x)‖) =
              fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2) := funext fun x ↦
            PiLp.norm_eq_of_L2 (WithLp.toLp 2 fun k ↦ (f k : α → 𝕜) x)
          rw [heq]
          exact (stronglyMeasurable_sqrt_sum_sq f).aestronglyMeasurable),
      ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_norm]
  have hR_pow := ofReal_rademacherMoment_rpow_lp_eq_lintegral hp f
  have hlower :
      (ENNReal.ofReal (khintchineLowerConst q) * S) ^ q ≤
        ENNReal.ofReal (rademacherMomentKhintchine q f) ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, hS_pow, hR_pow,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ofReal_norm,
      ← ENNReal.ofReal_mul (khintchineLowerConst_pos q).le]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal
        (khintchineLowerConst_mul_norm_toLp_two_le_rademacherMoment hq_ge1 _))
      hq_pos.le
  have hupper :
      ENNReal.ofReal (rademacherMomentKhintchine q f) ^ q ≤
        (ENNReal.ofReal (khintchineUpperConst q) * S) ^ q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, hS_pow, hR_pow,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ofReal_norm,
      ← ENNReal.ofReal_mul (khintchineUpperConst_pos q).le]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal
        (rademacherMoment_le_khintchineUpperConst_mul_norm_toLp_two hq_ge1 _))
      hq_pos.le
  exact ⟨(ENNReal.rpow_le_rpow_iff hq_pos).1 hlower, (ENNReal.rpow_le_rpow_iff hq_pos).1 hupper⟩

/-- **Two-sided first Rademacher moment vs square-function equivalence on `Lp 𝕜 p μ`.**
For `1 ≤ p < ∞` and any finite tuple `f : ι → Lp 𝕜 p μ`, `rademacherMomentKhintchine 1 f` is
equivalent up to explicit positive constants depending only on `p` to
`eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ`. -/
theorem rademacherMoment_one_lp_bounds_eLpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : p ≠ ∞) (f : ι → Lp 𝕜 p μ) :
    ENNReal.ofReal (khintchineLowerConst p.toReal / (khintchineUpperConst p.toReal * √2)) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ ≤
      ENNReal.ofReal (rademacherMomentKhintchine 1 f) ∧
    ENNReal.ofReal (rademacherMomentKhintchine 1 f) ≤
      ENNReal.ofReal (khintchineUpperConst p.toReal) *
        eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
  have hq_ge1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hbounds := rademacherMoment_lp_bounds_eLpNorm hp f
  have hKpos : 0 < khintchineUpperConst p.toReal * √2 :=
    mul_pos (khintchineUpperConst_pos _) (Real.sqrt_pos.2 two_pos)
  constructor
  · have hkah : ENNReal.ofReal (rademacherMomentKhintchine p.toReal f) ≤
        ENNReal.ofReal (khintchineUpperConst p.toReal * √2) *
          ENNReal.ofReal (rademacherMomentKhintchine 1 f) := by
      rw [← ENNReal.ofReal_mul hKpos.le]
      exact ENNReal.ofReal_le_ofReal
        (rademacherMoment_le_sqrt_two_mul_rademacherMoment_one hq_ge1 f)
    have hstep := hbounds.1.trans hkah
    rw [ENNReal.ofReal_div_of_pos hKpos, ENNReal.div_eq_inv_mul, mul_assoc]
    calc (ENNReal.ofReal (khintchineUpperConst p.toReal * √2))⁻¹ *
            (ENNReal.ofReal (khintchineLowerConst p.toReal) *
              eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ)
        ≤ (ENNReal.ofReal (khintchineUpperConst p.toReal * √2))⁻¹ *
            (ENNReal.ofReal (khintchineUpperConst p.toReal * √2) *
              ENNReal.ofReal (rademacherMomentKhintchine 1 f)) := by gcongr
      _ = ENNReal.ofReal (rademacherMomentKhintchine 1 f) := by
          rw [← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hKpos).ne' ENNReal.ofReal_ne_top, one_mul]
  · exact (ENNReal.ofReal_le_ofReal (rademacherMoment_mono zero_lt_one hq_ge1 f)).trans hbounds.2

/-- Real-valued version of `rademacherMoment_one_lp_bounds_eLpNorm`. -/
theorem rademacherMoment_one_lp_bounds_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : p ≠ ∞) (f : ι → Lp 𝕜 p μ) :
    (khintchineLowerConst p.toReal / (khintchineUpperConst p.toReal * √2)) *
        (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal ≤
      rademacherMomentKhintchine 1 f ∧
    rademacherMomentKhintchine 1 f ≤
      khintchineUpperConst p.toReal *
        (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal := by
  have hS_ne_top : eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ ≠ ∞ :=
    (eLpNorm_sqrt_sum_sq_lt_top f).ne
  have hKpos : 0 < khintchineUpperConst p.toReal * √2 :=
    mul_pos (khintchineUpperConst_pos _) (Real.sqrt_pos.2 two_pos)
  have hA_nn : 0 ≤ khintchineLowerConst p.toReal / (khintchineUpperConst p.toReal * √2) :=
    div_nonneg (khintchineLowerConst_pos _).le hKpos.le
  have hB_nn : 0 ≤ khintchineUpperConst p.toReal := (khintchineUpperConst_pos _).le
  obtain ⟨hlo, hhi⟩ := rademacherMoment_one_lp_bounds_eLpNorm hp f
  constructor
  · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA_nn,
      ENNReal.toReal_ofReal (rademacherMoment_nonneg_khintchine 1 f)] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_ne_top) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_nn,
      ENNReal.toReal_ofReal (rademacherMoment_nonneg_khintchine 1 f)] at this

/-- **Square-function characterization of `R`-boundedness on `Lp` (`1 ≤ p < ∞`).** A family
`𝒯 : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν)` is `R`-bounded if and only if there exists `C ≥ 0` such that
every finite tuple `S_1, …, S_n ∈ 𝒯` and `f_1, …, f_n ∈ Lp 𝕜 p μ` satisfies
`‖(∑ k, |S_k f_k|^2)^(1/2)‖_{L^p(ν)} ≤ C * ‖(∑ k, |f_k|^2)^(1/2)‖_{L^p(μ)}`. -/
theorem isRBounded_lp_iff_squareFunction (hp : p ≠ ∞)
    {𝒯 : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν)} :
    IsRBounded 𝒯 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν) (f : Fin n → Lp 𝕜 p μ),
        (∀ k, S k ∈ 𝒯) →
          eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν ≤
            ENNReal.ofReal C * eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
  set A : ℝ := khintchineLowerConst p.toReal / (khintchineUpperConst p.toReal * √2)
  set B : ℝ := khintchineUpperConst p.toReal
  have hA_pos : 0 < A :=
    div_pos (khintchineLowerConst_pos _)
      (mul_pos (khintchineUpperConst_pos _) (Real.sqrt_pos.2 two_pos))
  have hB_pos : 0 < B := khintchineUpperConst_pos _
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C * B / A, div_nonneg (mul_nonneg hC.1 hB_pos.le) hA_pos.le, fun n S f hS ↦ ?_⟩
    obtain ⟨hlo_S, _⟩ := rademacherMoment_one_lp_bounds_eLpNorm hp (fun k ↦ S k (f k))
    obtain ⟨_, hhi_f⟩ := rademacherMoment_one_lp_bounds_eLpNorm hp f
    have hR := ENNReal.ofReal_le_ofReal (hC.2 n S f hS)
    rw [ENNReal.ofReal_mul hC.1] at hR
    have hcomb :
        ENNReal.ofReal A * eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν ≤
          ENNReal.ofReal (C * B) *
            eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
      calc ENNReal.ofReal A *
              eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν
          ≤ ENNReal.ofReal (rademacherMomentKhintchine 1 (fun k ↦ S k (f k))) := hlo_S
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (rademacherMomentKhintchine 1 f) := hR
        _ ≤ ENNReal.ofReal C *
              (ENNReal.ofReal B *
                eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ) := by
            gcongr
        _ = ENNReal.ofReal (C * B) *
              eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
            rw [← mul_assoc, ENNReal.ofReal_mul hC.1]
    have hA_ne_zero : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.2 hA_pos).ne'
    calc eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν
        = (ENNReal.ofReal A)⁻¹ *
            (ENNReal.ofReal A *
              eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hA_ne_zero ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal A)⁻¹ *
            (ENNReal.ofReal (C * B) *
              eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ) := by gcongr
      _ = ENNReal.ofReal (C * B / A) *
            eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
          rw [← mul_assoc, ENNReal.ofReal_div_of_pos hA_pos, ENNReal.div_eq_inv_mul]
  · rintro ⟨C, hC, hsq⟩
    refine ⟨B * C / A, by positivity, fun n S f hS ↦ ?_⟩
    obtain ⟨_, hhi_S⟩ := rademacherMoment_one_lp_bounds_toReal hp (fun k ↦ S k (f k))
    obtain ⟨hlo_f, _⟩ := rademacherMoment_one_lp_bounds_toReal hp f
    have hSf_ne_top :
        eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ ≠ ∞ :=
      (eLpNorm_sqrt_sum_sq_lt_top f).ne
    have htoReal :
        (eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν).toReal ≤
          C * (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSf_ne_top)
        (hsq n S f hS)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at h
    calc rademacherMomentKhintchine 1 (fun k ↦ S k (f k))
        ≤ B * (eLpNorm (fun y ↦ Real.sqrt (∑ k, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν).toReal := hhi_S
      _ ≤ B * (C * (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal) :=
          mul_le_mul_of_nonneg_left htoReal hB_pos.le
      _ = (B * C / A) *
            (A * (eLpNorm (fun x ↦ Real.sqrt (∑ k, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ).toReal) := by
          field_simp [hA_pos.ne']
      _ ≤ (B * C / A) * rademacherMomentKhintchine 1 f :=
          mul_le_mul_of_nonneg_left hlo_f (by positivity)

/-- `PiLp 2` norm formulation of `isRBounded_lp_iff_squareFunction`. -/
theorem isRBounded_lp_iff_toLp_two (hp : p ≠ ∞)
    {𝒯 : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν)} :
    IsRBounded 𝒯 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν) (f : Fin n → Lp 𝕜 p μ),
        (∀ k, S k ∈ 𝒯) →
          eLpNorm (fun y ↦ ‖WithLp.toLp 2 (fun k ↦ (S k (f k) : β → 𝕜) y)‖) p ν ≤
            ENNReal.ofReal C *
              eLpNorm (fun x ↦ ‖WithLp.toLp 2 (fun k ↦ (f k : α → 𝕜) x)‖) p μ := by
  simpa only [eLpNorm_norm_toLp_two_eq_eLpNorm_sqrt_sum_sq] using
    isRBounded_lp_iff_squareFunction hp (𝒯 := 𝒯)

/-- Explicit `ENNReal` Lebesgue-integral formulation of `isRBounded_lp_iff_squareFunction`. -/
theorem isRBounded_lp_iff_lintegral (hp : p ≠ ∞)
    {𝒯 : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν)} :
    IsRBounded 𝒯 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Fin n → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν) (f : Fin n → Lp 𝕜 p μ),
        (∀ k, S k ∈ 𝒯) →
          (∫⁻ y, (∑ k, ‖(S k (f k) : β → 𝕜) y‖ₑ ^ (2 : ℕ)) ^ (p.toReal / 2) ∂ν) ^ (1 / p.toReal) ≤
            ENNReal.ofReal C *
              (∫⁻ x, (∑ k, ‖(f k : α → 𝕜) x‖ₑ ^ (2 : ℕ)) ^ (p.toReal / 2) ∂μ) ^ (1 / p.toReal) := by
  simpa only [eLpNorm_sqrt_sum_sq_eq_lintegral hp] using
    isRBounded_lp_iff_squareFunction hp (𝒯 := 𝒯)

/-! ### Section 5: Countable `L^p(μ, ℓ^2)` operator criteria for `R`-boundedness -/

/-- **Direct `Lp (lp 2)` norm criterion for `R`-boundedness.** If every finite tuple
`S_1, …, S_n ∈ 𝒯` satisfies `‖lpFinEmbedLp (fun k ↦ S k (f k))‖ ≤ C * ‖lpFinEmbedLp f‖` in
`Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p`, then `𝒯` is `R`-bounded. -/
theorem isRBounded_of_lp_two_bound (hp : p ≠ ∞) {𝒯 : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν)}
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (S : Fin n → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν) (f : Fin n → Lp 𝕜 p μ),
      (∀ k, S k ∈ 𝒯) → ‖lpFinEmbedLp (fun k ↦ S k (f k))‖ ≤ C * ‖lpFinEmbedLp f‖) :
    IsRBounded 𝒯 := by
  refine (isRBounded_lp_iff_squareFunction hp).2 ⟨C, hC, fun n S f hS ↦ ?_⟩
  rw [← eLpNorm_lpFinEmbedLp (fun k ↦ S k (f k)), ← eLpNorm_lpFinEmbedLp f,
    ← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hbound n S f hS)

/-- **Countable `L^p(μ, ℓ^2)` diagonal operator criterion for `R`-boundedness.**
If for every countable sequence `S : ℕ → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν` taking values in `𝒯`, there
exists a bounded operator `T : Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p μ →L[𝕜] Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p ν`
of norm at most `C` whose first `n` coordinates agree almost everywhere with `S k (f k)` on every
embedded finite tuple `lpFinEmbedLp f`, then `𝒯` is `R`-bounded. -/
theorem isRBounded_of_seq_lp_two_op (hp : p ≠ ∞) {𝒯 : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν)}
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (S : ℕ → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν), (∀ k, S k ∈ 𝒯) →
      ∃ T : Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p μ →L[𝕜] Lp (lp (fun _ : ℕ ↦ 𝕜) 2) p ν,
        ‖T‖ ≤ C ∧ ∀ (n : ℕ) (f : Fin n → Lp 𝕜 p μ) (k : Fin n),
          (fun y ↦ (T (lpFinEmbedLp f) : β → lp (fun _ : ℕ ↦ 𝕜) 2) y (k : ℕ)) =ᵐ[ν]
            (S (k : ℕ) (f k) : β → 𝕜)) :
    IsRBounded 𝒯 := by
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · exact isRBounded_empty
  · refine (isRBounded_lp_iff_squareFunction hp).2 ⟨C, hC, fun n S f hS ↦ ?_⟩
    let S' : ℕ → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν := fun k ↦ if h : k < n then S ⟨k, h⟩ else A₀
    have hS' : ∀ k, S' k ∈ 𝒯 := fun k ↦ by
      dsimp [S']
      split_ifs with h
      · exact hS ⟨k, h⟩
      · exact hA₀
    obtain ⟨T, hTnorm, hTcoord⟩ := hbound S' hS'
    have hae_le : ∀ᵐ y ∂ν,
        ‖Real.sqrt (∑ k : Fin n, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)‖ ≤
          ‖(T (lpFinEmbedLp f) : β → lp (fun _ : ℕ ↦ 𝕜) 2) y‖ := by
      have hall := ae_all_iff.2 fun k : Fin n ↦ hTcoord n f k
      filter_upwards [hall] with y hy
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      set v : lp (fun _ : ℕ ↦ 𝕜) 2 := (T (lpFinEmbedLp f) : β → lp (fun _ : ℕ ↦ 𝕜) 2) y
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have htsum : ‖v‖ ^ 2 = ∑' m : ℕ, ‖v m‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum h2 v
        have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
        rw [h2r] at h
        simpa only [Real.rpow_two] using h
      have hsamm : Summable (fun m : ℕ ↦ ‖v m‖ ^ 2) := by
        have h := lp.memℓp v
        rw [memℓp_gen_iff h2] at h
        have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
        rw [h2r] at h
        simpa only [Real.rpow_two] using h
      rw [htsum]
      calc ∑ k : Fin n, ‖(S k (f k) : β → 𝕜) y‖ ^ 2
          = ∑ k : Fin n, ‖v (k : ℕ)‖ ^ 2 := by
            refine sum_congr rfl fun k _ ↦ ?_
            have hk : v (k : ℕ) = (S k (f k) : β → 𝕜) y := by
              have h := hy k
              simp only [S', k.2, ↓reduceDIte, Fin.eta] at h
              exact h
            rw [hk]
        _ = ∑ m ∈ range n, ‖v m‖ ^ 2 := Fin.sum_univ_eq_sum_range (fun m ↦ ‖v m‖ ^ 2) n
        _ ≤ ∑' m : ℕ, ‖v m‖ ^ 2 := hsamm.sum_le_tsum (range n) fun m _ ↦ sq_nonneg _
    have heLp_le :
        eLpNorm (fun y ↦ Real.sqrt (∑ k : Fin n, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν ≤
          eLpNorm (T (lpFinEmbedLp f)) p ν :=
      eLpNorm_mono_ae (stronglyMeasurable_sqrt_sum_sq _).aestronglyMeasurable hae_le
    calc eLpNorm (fun y ↦ Real.sqrt (∑ k : Fin n, ‖(S k (f k) : β → 𝕜) y‖ ^ 2)) p ν
        ≤ eLpNorm (T (lpFinEmbedLp f)) p ν := heLp_le
      _ = ENNReal.ofReal ‖T (lpFinEmbedLp f)‖ := by rw [ofReal_norm, Lp.eNorm_def]
      _ ≤ ENNReal.ofReal (C * ‖lpFinEmbedLp f‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact (T.le_opNorm (lpFinEmbedLp f)).trans
            (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _))
      _ = ENNReal.ofReal C * eLpNorm (lpFinEmbedLp f) p μ := by
          rw [ENNReal.ofReal_mul hC, ofReal_norm, Lp.eNorm_def]
      _ = ENNReal.ofReal C *
            eLpNorm (fun x ↦ Real.sqrt (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ ^ 2)) p μ := by
          rw [eLpNorm_lpFinEmbedLp]

end LpSquareFunction

/-! ### Section 6: Active positive and negative `[Nontrivial]` witnesses -/

section Witnesses

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Positive witness (bounded scalar multipliers).** For any `M ≥ 0`, the family
`{c • id | ‖c‖ ≤ M}` of scalar multiples of the identity operator on any normed space over `ℝ` or
`ℂ` is `R`-bounded with constant `2 * M`. -/
theorem isRBoundedWith_smul_id {M : ℝ} (hM : 0 ≤ M) :
    IsRBoundedWith (2 * M)
      {T : E →L[𝕜] E | ∃ c : 𝕜, ‖c‖ ≤ M ∧ T = c • ContinuousLinearMap.id 𝕜 E} := by
  refine ⟨by positivity, fun n S x hS ↦ ?_⟩
  choose c hc hSc using hS
  have hfun : (fun k ↦ S k (x k)) = fun k ↦ c k • x k := funext fun k ↦ by
    rw [hSc k]; rfl
  rw [hfun]
  exact rademacherMoment_one_smul_le hM c hc x

/-- The unit ball of scalar multiples `{c • id | ‖c‖ ≤ 1}` on any normed space over `ℝ` or `ℂ` is
`R`-bounded. -/
theorem isRBounded_smul_id :
    IsRBounded {T : E →L[𝕜] E | ∃ c : 𝕜, ‖c‖ ≤ 1 ∧ T = c • ContinuousLinearMap.id 𝕜 E} :=
  (isRBoundedWith_smul_id zero_le_one).isRBounded

/-- **Negative witness (unbounded natural-number multipliers).** On every `[Nontrivial]` normed
space `E` over `ℝ` or `ℂ`, the family `{n • id | n : ℕ}` fails to be `R`-bounded. -/
theorem not_isRBounded_nat_smul_id [Nontrivial E] :
    ¬ IsRBounded {T : E →L[𝕜] E | ∃ n : ℕ, T = (n : 𝕜) • ContinuousLinearMap.id 𝕜 E} := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : ((n : 𝕜) • ContinuousLinearMap.id 𝕜 E) ∈
      {T : E →L[𝕜] E | ∃ m : ℕ, T = (m : 𝕜) • ContinuousLinearMap.id 𝕜 E} := ⟨n, rfl⟩
  have hle := hC.opNorm_le hmem
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, RCLike.norm_natCast] at hle
  linarith

end Witnesses

end TauCeti

end
