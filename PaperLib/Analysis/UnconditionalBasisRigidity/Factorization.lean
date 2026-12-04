module

public import PaperLib.Analysis.BallCovering.BasisConstants
public import TauCeti.Analysis.Normed.Module.Bases.Perturbation.Ambient

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Factorization Property, Small Perturbations, and Complemented Block Projections

This module develops operator factorization through diagonal-preserving operators on Schauder
bases, Andrew's perturbation constant, the ambient small-perturbation complementation lemma, and
quantitative projections onto complemented block basic sequences:
1. **Operator factorization (`ContinuousLinearMap.FactorsThrough`)**: factorization of the identity
   operator `id_X = S ∘ T ∘ R` through a bounded linear operator `T : X →L[𝕜] Y`, closure under
   left- and right-invertible compositions, large-diagonal and diagonal operators relative to a
   classical Schauder basis (`SchauderBasis.HasLargeDiagonal`, `SchauderBasis.IsDiagonalOperator`),
   and the basis factorization property (`SchauderBasis.HasFactorizationProperty`).
2. **Perturbability of Schauder bases (`SchauderBasis.IsPerturbable`)**: Andrew's criterion that
   small perturbations of a Schauder basis admit a closed isomorphic copy inside the range of the
   perturbing operator, together with `SchauderBasis.perturbationConstant`.
3. **Ambient small-perturbation complementation**: `SchauderBasis.isCompl_range_ambientPerturbation`
   shows that when a basic sequence in a complemented Banach subspace `E` of `X` undergoes a
   summably small perturbation `y : ℕ → X` controlled by the projection norm onto `E`, the closed
   linear span of `y` is both isomorphic to `E` and topologically complemented in `X`.
4. **Complemented block-basis projection (`SchauderBasis.exists_proj_blockBasis`)**: given a
   biorthogonal pair `(b, b^*)` of primal and dual block sequences with respect to a Schauder
   basis `e` of basis constant at most `λ` whose finite linear combinations are dominated by
   `√C` against `e` and `e^*`, the canonical block-basis expansion defines a bounded linear
   projection onto `closure(span(b))` of operator norm at most `λ C`.

## Main declarations

- `ContinuousLinearMap.FactorsThrough`, `ContinuousLinearMap.factorsThrough_def`,
  `ContinuousLinearMap.factorsThrough_iff`, `ContinuousLinearMap.factorsThrough_id`,
  `ContinuousLinearMap.FactorsThrough.comp_left`, `ContinuousLinearMap.FactorsThrough.comp_right`
- `SchauderBasis.HasLargeDiagonal`, `SchauderBasis.hasLargeDiagonal_def`,
  `SchauderBasis.hasLargeDiagonal_iff`, `SchauderBasis.hasLargeDiagonal_id`,
  `SchauderBasis.IsDiagonalOperator`, `SchauderBasis.isDiagonalOperator_def`,
  `SchauderBasis.isDiagonalOperator_iff`, `SchauderBasis.isDiagonalOperator_id`,
  `SchauderBasis.isDiagonalOperator_zero`, `SchauderBasis.IsDiagonalOperator.apply_basis`,
  `SchauderBasis.HasFactorizationProperty`, `SchauderBasis.hasFactorizationProperty_def`,
  `SchauderBasis.hasFactorizationProperty_iff`, `SchauderBasis.HasFactorizationProperty.map`
- `SchauderBasis.IsPerturbable`, `SchauderBasis.isPerturbable_def`,
  `SchauderBasis.isPerturbable_iff`, `SchauderBasis.IsPerturbable.pos`,
  `SchauderBasis.IsPerturbable.mono`, `SchauderBasis.perturbationConstant`,
  `SchauderBasis.perturbationConstant_def`, `SchauderBasis.perturbationConstant_nonneg`
- `SchauderBasis.isCompl_range_ambientPerturbation`,
  `SchauderBasis.isCompl_range_ambientPerturbation_of_closedComplemented`
- `SchauderBasis.exists_proj_blockBasis`
-/

public section

open Filter Function Set Topology

/-! ### Identity factorization through bounded linear operators -/

namespace ContinuousLinearMap

section Factorization

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- The identity operator on `X` **factors through** a continuous linear map `T : X →L[𝕜] Y` if
there exist continuous linear maps `R : X →L[𝕜] X` and `S : Y →L[𝕜] X` such that
`ContinuousLinearMap.id 𝕜 X = S.comp (T.comp R)`. -/
def FactorsThrough (T : X →L[𝕜] Y) : Prop :=
  ∃ (R : X →L[𝕜] X) (S : Y →L[𝕜] X), ContinuousLinearMap.id 𝕜 X = S.comp (T.comp R)

/-- Definitional unfolding of `ContinuousLinearMap.FactorsThrough`. -/
theorem factorsThrough_def (T : X →L[𝕜] Y) :
    T.FactorsThrough =
      ∃ (R : X →L[𝕜] X) (S : Y →L[𝕜] X), ContinuousLinearMap.id 𝕜 X = S.comp (T.comp R) := by
  rfl

/-- Characterization of `ContinuousLinearMap.FactorsThrough` via left and right factor maps. -/
@[simp, grind =] theorem factorsThrough_iff {T : X →L[𝕜] Y} :
    T.FactorsThrough ↔
      ∃ (R : X →L[𝕜] X) (S : Y →L[𝕜] X), ContinuousLinearMap.id 𝕜 X = S.comp (T.comp R) := by
  rfl

/-- The identity operator `ContinuousLinearMap.id 𝕜 X` factors through itself. -/
theorem factorsThrough_id : (ContinuousLinearMap.id 𝕜 X).FactorsThrough :=
  ⟨ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.id 𝕜 X, by simp⟩

/-- Postcomposing `T : X →L[𝕜] Y` with a left-invertible operator `A : Y →L[𝕜] Z` preserves
`FactorsThrough`. -/
theorem FactorsThrough.comp_left {T : X →L[𝕜] Y} (h : T.FactorsThrough)
    {A : Y →L[𝕜] Z} {L : Z →L[𝕜] Y} (hLA : L.comp A = ContinuousLinearMap.id 𝕜 Y) :
    (A.comp T).FactorsThrough := by
  obtain ⟨R, S, hRS⟩ := h
  refine ⟨R, S.comp L, ?_⟩
  ext x
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have h2 : L (A (T (R x))) = T (R x) := by
    simpa using DFunLike.congr_fun hLA (T (R x))
  have h3 : S (T (R x)) = x := by
    simpa using (DFunLike.congr_fun hRS x).symm
  rw [h2, h3]

/-- Precomposing `T : X →L[𝕜] Y` with a topological linear isomorphism `e : Z ≃L[𝕜] X` preserves
`FactorsThrough` on the domain `Z`. -/
theorem FactorsThrough.comp_right {T : X →L[𝕜] Y} (h : T.FactorsThrough)
    (e : Z ≃L[𝕜] X) :
    (T.comp (e : Z →L[𝕜] X)).FactorsThrough := by
  obtain ⟨R, S, hRS⟩ := h
  refine ⟨(e.symm : X →L[𝕜] Z).comp (R.comp (e : Z →L[𝕜] X)),
    (e.symm : X →L[𝕜] Z).comp S, ?_⟩
  ext z
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have h1 : S (T (R (e z))) = e z := by
    simpa using (DFunLike.congr_fun hRS (e z)).symm
  rw [e.apply_symm_apply, h1, e.symm_apply_apply]

end Factorization

end ContinuousLinearMap

/-! ### Large diagonals, diagonal operators, factorization property, and perturbability -/

namespace SchauderBasis

section DiagonalAndPerturbable

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An operator `T : X →L[𝕜] X` has a **large diagonal** with respect to a Schauder basis
`b : SchauderBasis 𝕜 X` if `inf_k ‖b.coord k (T (b k))‖ > 0`. -/
def HasLargeDiagonal (b : SchauderBasis 𝕜 X) (T : X →L[𝕜] X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ ‖b.coord k (T (b k))‖

/-- Definitional unfolding of `SchauderBasis.HasLargeDiagonal`. -/
theorem hasLargeDiagonal_def (b : SchauderBasis 𝕜 X) (T : X →L[𝕜] X) :
    b.HasLargeDiagonal T = ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ ‖b.coord k (T (b k))‖ := by
  rfl

/-- Characterization of `SchauderBasis.HasLargeDiagonal` by a uniform positive lower bound on
diagonal matrix entries. -/
@[simp, grind =] theorem hasLargeDiagonal_iff {b : SchauderBasis 𝕜 X} {T : X →L[𝕜] X} :
    b.HasLargeDiagonal T ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ ‖b.coord k (T (b k))‖ := by
  rfl

/-- The identity operator has a large diagonal with respect to every Schauder basis. -/
theorem hasLargeDiagonal_id (b : SchauderBasis 𝕜 X) :
    b.HasLargeDiagonal (ContinuousLinearMap.id 𝕜 X) :=
  ⟨1, zero_lt_one, fun k ↦ by simp [b.ortho]⟩

/-- An operator `T : X →L[𝕜] X` is **diagonal** with respect to a Schauder basis
`b : SchauderBasis 𝕜 X` if `b.coord m (T (b k)) = 0` whenever `k ≠ m`. -/
def IsDiagonalOperator (b : SchauderBasis 𝕜 X) (T : X →L[𝕜] X) : Prop :=
  ∀ k m : ℕ, k ≠ m → b.coord m (T (b k)) = 0

/-- Definitional unfolding of `SchauderBasis.IsDiagonalOperator`. -/
theorem isDiagonalOperator_def (b : SchauderBasis 𝕜 X) (T : X →L[𝕜] X) :
    b.IsDiagonalOperator T = ∀ k m : ℕ, k ≠ m → b.coord m (T (b k)) = 0 := by
  rfl

/-- Characterization of `SchauderBasis.IsDiagonalOperator` by vanishing off-diagonal entries. -/
@[simp, grind =] theorem isDiagonalOperator_iff {b : SchauderBasis 𝕜 X} {T : X →L[𝕜] X} :
    b.IsDiagonalOperator T ↔ ∀ k m : ℕ, k ≠ m → b.coord m (T (b k)) = 0 := by
  rfl

/-- The identity operator is diagonal with respect to every Schauder basis. -/
theorem isDiagonalOperator_id (b : SchauderBasis 𝕜 X) :
    b.IsDiagonalOperator (ContinuousLinearMap.id 𝕜 X) :=
  fun k m hkm ↦ by simp [b.ortho, hkm]

/-- The zero operator is diagonal with respect to every Schauder basis. -/
theorem isDiagonalOperator_zero (b : SchauderBasis 𝕜 X) :
    b.IsDiagonalOperator 0 :=
  fun _ _ _ ↦ by simp

/-- A diagonal operator acts on each basis vector `b k` as scalar multiplication by its `k`-th
diagonal entry `b.coord k (T (b k))`. -/
theorem IsDiagonalOperator.apply_basis {b : SchauderBasis 𝕜 X} {T : X →L[𝕜] X}
    (hT : b.IsDiagonalOperator T) (k : ℕ) :
    T (b k) = b.coord k (T (b k)) • b k := by
  have h1 : HasSum (fun m ↦ b.coord m (T (b k)) • b m) (T (b k))
      (SummationFilter.conditional ℕ) :=
    b.expansion (T (b k))
  have h2 : HasSum (fun m ↦ b.coord m (b.coord k (T (b k)) • b k) • b m)
      (b.coord k (T (b k)) • b k) (SummationFilter.conditional ℕ) :=
    b.expansion (b.coord k (T (b k)) • b k)
  have heq : (fun m ↦ b.coord m (T (b k)) • b m) =
      (fun m ↦ b.coord m (b.coord k (T (b k)) • b k) • b m) := by
    ext m
    by_cases hkm : k = m
    · subst hkm; simp [b.ortho]
    · simp [hT k m hkm, b.ortho, Ne.symm hkm]
  rw [heq] at h1
  exact h1.unique h2

/-- A Schauder basis `b : SchauderBasis 𝕜 X` has the **factorization property** (Laustsen–Lechner–
Müller, 2018) if the identity on `X` factors through every operator `T : X →L[𝕜] X` with a
large diagonal relative to `b`. -/
def HasFactorizationProperty (b : SchauderBasis 𝕜 X) : Prop :=
  ∀ T : X →L[𝕜] X, b.HasLargeDiagonal T → T.FactorsThrough

/-- Definitional unfolding of `SchauderBasis.HasFactorizationProperty`. -/
theorem hasFactorizationProperty_def (b : SchauderBasis 𝕜 X) :
    b.HasFactorizationProperty =
      ∀ T : X →L[𝕜] X, b.HasLargeDiagonal T → T.FactorsThrough := by
  rfl

/-- Characterization of `SchauderBasis.HasFactorizationProperty`. -/
@[simp, grind =] theorem hasFactorizationProperty_iff {b : SchauderBasis 𝕜 X} :
    b.HasFactorizationProperty ↔
      ∀ T : X →L[𝕜] X, b.HasLargeDiagonal T → T.FactorsThrough := by
  rfl

/-- Transporting a Schauder basis along a topological linear isomorphism preserves the
factorization property. -/
theorem HasFactorizationProperty.map {b : SchauderBasis 𝕜 X}
    (hb : b.HasFactorizationProperty) (e : X ≃L[𝕜] Y) :
    HasFactorizationProperty (b.map e) := by
  intro T ⟨δ, hδ, hdiag⟩
  let T₀ : X →L[𝕜] X := (e.symm : Y →L[𝕜] X).comp (T.comp (e : X →L[𝕜] Y))
  have hdiag₀ : b.HasLargeDiagonal T₀ :=
    ⟨δ, hδ, fun k ↦ by simpa [T₀, GeneralSchauderBasis.map_apply] using hdiag k⟩
  obtain ⟨R₀, S₀, hRS₀⟩ := hb T₀ hdiag₀
  refine ⟨(e : X →L[𝕜] Y).comp (R₀.comp (e.symm : Y →L[𝕜] X)),
    (e : X →L[𝕜] Y).comp (S₀.comp (e.symm : Y →L[𝕜] X)), ?_⟩
  ext y
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have h1 : S₀ (e.symm (T (e (R₀ (e.symm y))))) = e.symm y := by
    simpa [T₀] using (DFunLike.congr_fun hRS₀ (e.symm y)).symm
  rw [h1, e.apply_symm_apply]

/-- A Schauder basis `b : SchauderBasis 𝕜 X` is **`C`-perturbable** (Andrew, 1979, Definition 1.1)
if `0 < C` and whenever `δ > 0` and `T : X →L[𝕜] X` satisfies `‖T (b n) - b n‖ < C - δ` for all
`n : ℕ`, there exists a closed subspace `Y ≤ X` isomorphic to `X` and contained in `Set.range T`. -/
def IsPerturbable (b : SchauderBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ T : X →L[𝕜] X, (∀ n : ℕ, ‖T (b n) - b n‖ < C - δ) →
    ∃ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) ∧ Nonempty (X ≃L[𝕜] Y) ∧
      (Y : Set X) ⊆ Set.range T

/-- Definitional unfolding of `SchauderBasis.IsPerturbable`. -/
theorem isPerturbable_def (b : SchauderBasis 𝕜 X) (C : ℝ) :
    b.IsPerturbable C =
      (0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ T : X →L[𝕜] X, (∀ n : ℕ, ‖T (b n) - b n‖ < C - δ) →
        ∃ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) ∧ Nonempty (X ≃L[𝕜] Y) ∧
          (Y : Set X) ⊆ Set.range T) := by
  rfl

/-- Characterization of `SchauderBasis.IsPerturbable`. -/
@[simp, grind =] theorem isPerturbable_iff {b : SchauderBasis 𝕜 X} {C : ℝ} :
    b.IsPerturbable C ↔
      0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ T : X →L[𝕜] X, (∀ n : ℕ, ‖T (b n) - b n‖ < C - δ) →
        ∃ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) ∧ Nonempty (X ≃L[𝕜] Y) ∧
          (Y : Set X) ⊆ Set.range T := by
  rfl

/-- Any perturbability radius `C` is strictly positive. -/
theorem IsPerturbable.pos {b : SchauderBasis 𝕜 X} {C : ℝ} (h : b.IsPerturbable C) : 0 < C :=
  h.1

/-- Perturbability is downward-monotone on `(0, ∞)`. -/
theorem IsPerturbable.mono {b : SchauderBasis 𝕜 X} {C₁ C₂ : ℝ}
    (h₂ : b.IsPerturbable C₂) (h₁ : 0 < C₁) (hle : C₁ ≤ C₂) :
    b.IsPerturbable C₁ :=
  ⟨h₁, fun δ hδ T hT ↦ h₂.2 δ hδ T fun n ↦ (hT n).trans_le (sub_le_sub_right hle δ)⟩

/-- Andrew's **perturbation constant** `P(b)` of a Schauder basis `b : SchauderBasis 𝕜 X`, defined
as the supremum of all radii `C` for which `b` is `C`-perturbable. -/
noncomputable def perturbationConstant (b : SchauderBasis 𝕜 X) : ℝ :=
  sSup {C : ℝ | b.IsPerturbable C}

/-- Definitional unfolding of `SchauderBasis.perturbationConstant`. -/
theorem perturbationConstant_def (b : SchauderBasis 𝕜 X) :
    b.perturbationConstant = sSup {C : ℝ | b.IsPerturbable C} := by
  rfl

/-- Andrew's perturbation constant is nonnegative. -/
theorem perturbationConstant_nonneg (b : SchauderBasis 𝕜 X) :
    0 ≤ b.perturbationConstant :=
  Real.sSup_nonneg fun _ h ↦ h.1.le

end DiagonalAndPerturbable

/-! ### Ambient small-perturbation complementation lemma -/

section SmallPerturbation

variable {𝕜 E X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Small Perturbation Lemma** (Fabian–Habala–Hájek–Montesinos–Zizler, 2011, Theorem 4.23):
if `b : SchauderBasis 𝕜 E` is embedded isometrically via `j : E →ₗᵢ[𝕜] X` with a bounded left
inverse `P : X →L[𝕜] E` (`∀ e : E, P (j e) = e`), and `y : ℕ → X` is a small perturbation
satisfying `Summable (fun n ↦ ‖b.coord n‖ * ‖y n - j (b n)‖)`,
`∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖ < 1`, and `‖P‖ * ∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖ < 1`,
then `(Submodule.span 𝕜 (Set.range y)).topologicalClosure` is isomorphic to `E` (via
`b.ambientSmallPerturbationEquiv j y hs hθ`) and topologically complemented in `X`. -/
theorem isCompl_range_ambientPerturbation
    (b : SchauderBasis 𝕜 E) (j : E →ₗᵢ[𝕜] X) (y : ℕ → X)
    (hs : Summable (fun n ↦ ‖b.coord n‖ * ‖y n - j (b n)‖))
    (hθ : (∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) < 1)
    (P : X →L[𝕜] E) (hPj : ∀ e : E, P (j e) = e)
    (hPθ : ‖P‖ * (∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) < 1) :
    (Submodule.span 𝕜 (Set.range y)).topologicalClosure.ClosedComplemented := by
  let T : E →L[𝕜] X := b.ambientPerturbationMap j y
  let D : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - P.comp T
  have hD_norm : ‖D‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg P) (tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      fun e ↦ ?_) hPθ
    have hDe : D e = P (j e - T e) := by
      simp [D, T, map_sub, hPj e]
    rw [hDe]
    calc ‖P (j e - T e)‖ ≤ ‖P‖ * ‖j e - T e‖ := P.le_opNorm _
      _ = ‖P‖ * ‖T e - j e‖ := by rw [norm_sub_rev]
      _ ≤ ‖P‖ * ((∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) * ‖e‖) :=
          mul_le_mul_of_nonneg_left ((T - j.toContinuousLinearMap).le_of_opNorm_le
            (b.norm_ambientPerturbationMap_sub_le j y hs) e) (norm_nonneg P)
      _ = ‖P‖ * (∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) * ‖e‖ := by ring
  let U : E →L[𝕜] E := ↑(Units.oneSub D hD_norm)⁻¹
  have hUPT : U.comp (P.comp T) = ContinuousLinearMap.id 𝕜 E := by
    have h1 : (Units.oneSub D hD_norm : E →L[𝕜] E) = P.comp T := by
      simp only [Units.val_oneSub, D]
      exact sub_sub_self (ContinuousLinearMap.id 𝕜 E) (P.comp T)
    have h2 : (↑(Units.oneSub D hD_norm)⁻¹ : E →L[𝕜] E) *
        (Units.oneSub D hD_norm : E →L[𝕜] E) = 1 :=
      Units.inv_mul (Units.oneSub D hD_norm)
    rw [h1] at h2
    exact h2
  let Y : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  let φ : E ≃L[𝕜] Y := b.ambientSmallPerturbationEquiv j y hs hθ
  refine ⟨(φ : E →L[𝕜] Y).comp (U.comp P), fun z ↦ ?_⟩
  let e : E := φ.symm z
  have hz : (z : X) = T e := by
    rw [← φ.apply_symm_apply z]
    exact b.coe_ambientSmallPerturbationEquiv_apply j y hs hθ (φ.symm z)
  have hU : U (P (T e)) = e := by
    simpa using DFunLike.congr_fun hUPT e
  simp only [ContinuousLinearMap.comp_apply, hz, hU, ContinuousLinearEquiv.coe_coe, e,
    φ.apply_symm_apply]

/-- Corollary of `isCompl_range_ambientPerturbation` phrased directly in terms of a continuous
linear retraction `P₀ : X →L[𝕜] LinearMap.range j.toLinearMap` onto the range of `j`. -/
theorem isCompl_range_ambientPerturbation_of_closedComplemented
    (b : SchauderBasis 𝕜 E) (j : E →ₗᵢ[𝕜] X) (y : ℕ → X)
    (hs : Summable (fun n ↦ ‖b.coord n‖ * ‖y n - j (b n)‖))
    (hθ : (∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) < 1)
    (P₀ : X →L[𝕜] LinearMap.range j.toLinearMap)
    (hP₀ : ∀ z : LinearMap.range j.toLinearMap, P₀ z = z)
    (hP₀θ : ‖P₀‖ * (∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) < 1) :
    (Submodule.span 𝕜 (Set.range y)).topologicalClosure.ClosedComplemented := by
  let jLin : E ≃ₗ[𝕜] LinearMap.range j.toLinearMap :=
    LinearEquiv.ofInjective j.toLinearMap j.injective
  let jInv : LinearMap.range j.toLinearMap →L[𝕜] E :=
    LinearMap.mkContinuous jLin.symm.toLinearMap 1 fun z ↦ by
      have hz : j (jLin.symm z) = (z : X) := congrArg Subtype.val (jLin.apply_symm_apply z)
      calc ‖jLin.symm.toLinearMap z‖ = ‖j (jLin.symm z)‖ := (j.norm_map _).symm
        _ = ‖(z : X)‖ := by rw [hz]
        _ ≤ 1 * ‖z‖ := by rw [one_mul, Submodule.norm_coe]
  let P : X →L[𝕜] E := jInv.comp P₀
  have hPj : ∀ e : E, P (j e) = e := fun e ↦ by
    have hmem : j e ∈ LinearMap.range j.toLinearMap := ⟨e, rfl⟩
    have h1 : P₀ (j e) = ⟨j e, hmem⟩ := hP₀ ⟨j e, hmem⟩
    have h2 : jLin.symm ⟨j e, hmem⟩ = e := jLin.symm_apply_apply e
    simp [P, jInv, h1, h2]
  have hjInv : ‖jInv‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hP_norm : ‖P‖ ≤ ‖P₀‖ :=
    (ContinuousLinearMap.opNorm_comp_le jInv P₀).trans
      (mul_le_of_le_one_left (norm_nonneg P₀) hjInv)
  have hPθ : ‖P‖ * (∑' n, ‖b.coord n‖ * ‖y n - j (b n)‖) < 1 :=
    (mul_le_mul_of_nonneg_right hP_norm
      (tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt hP₀θ
  exact b.isCompl_range_ambientPerturbation j y hs hθ P hPj hPθ

end SmallPerturbation

/-! ### Complemented projection onto dominated block basic sequences -/

section BlockBasisProjection

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma partialSum_blockBasis_norm_le
    (e : SchauderBasis 𝕜 X) {lam C : ℝ}
    (he_proj : ∀ n : ℕ, ‖e.proj n‖ ≤ lam)
    (b : ℕ → X) (bStar : ℕ → StrongDual 𝕜 X) (hC : 1 ≤ C)
    (hb_dom : ∀ (N : ℕ) (ξ : ℕ → 𝕜),
      ‖∑ j ∈ Finset.range N, ξ j • b j‖ ≤ Real.sqrt C * ‖∑ j ∈ Finset.range N, ξ j • e j‖)
    (hbStar_dom : ∀ (N : ℕ) (ξ : ℕ → 𝕜),
      ‖∑ j ∈ Finset.range N, ξ j • bStar j‖ ≤
        Real.sqrt C * ‖∑ j ∈ Finset.range N, ξ j • e.coord j‖)
    (N : ℕ) (x : X) :
    ‖∑ j ∈ Finset.range N, bStar j x • b j‖ ≤ lam * C * ‖x‖ := by
  let z : X := ∑ j ∈ Finset.range N, bStar j x • e j
  obtain ⟨φ, hφ_norm, hφz⟩ := exists_dual_vector'' 𝕜 z
  let ψ : StrongDual 𝕜 X := ∑ j ∈ Finset.range N, φ (e j) • bStar j
  have hφz_eq : φ z = ψ x := by
    simp only [z, ψ, map_sum, map_smul, smul_eq_mul, _root_.sum_apply, _root_.smul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hz_norm : ‖z‖ ≤ ‖ψ‖ * ‖x‖ := by
    have hnorm : ‖φ z‖ = ‖z‖ := by
      rw [hφz, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z)]
    rw [← hnorm, hφz_eq]
    exact ψ.le_opNorm x
  have hψ_comp : ∑ j ∈ Finset.range N, φ (e j) • e.coord j = φ.comp (e.proj N) :=
    (e.comp_proj_eq_sum φ N).symm
  have hψ_norm : ‖ψ‖ ≤ Real.sqrt C * lam := by
    refine (hbStar_dom N (fun j ↦ φ (e j))).trans ?_
    rw [hψ_comp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg C)
    calc ‖φ.comp (e.proj N)‖ ≤ ‖φ‖ * ‖e.proj N‖ := ContinuousLinearMap.opNorm_comp_le φ (e.proj N)
      _ ≤ 1 * lam := mul_le_mul hφ_norm (he_proj N) (norm_nonneg _) zero_le_one
      _ = lam := one_mul lam
  calc ‖∑ j ∈ Finset.range N, bStar j x • b j‖
      ≤ Real.sqrt C * ‖z‖ := hb_dom N (fun j ↦ bStar j x)
    _ ≤ Real.sqrt C * (‖ψ‖ * ‖x‖) := mul_le_mul_of_nonneg_left hz_norm (Real.sqrt_nonneg C)
    _ ≤ Real.sqrt C * ((Real.sqrt C * lam) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg x))
          (Real.sqrt_nonneg C)
    _ = (Real.sqrt C * Real.sqrt C) * lam * ‖x‖ := by ring
    _ = C * lam * ‖x‖ := by rw [Real.mul_self_sqrt (zero_le_one.trans hC)]
    _ = lam * C * ‖x‖ := by ring

omit [CompleteSpace X] in
private lemma blockDual_apply_basis_eq_zero_of_lt
    (e : SchauderBasis 𝕜 X) (bStar : ℕ → StrongDual 𝕜 X)
    (hbStar_block :
      NormedSpace.IsBlockSequence (𝕜 := 𝕜) (fun n ↦ (e.coord n : StrongDual 𝕜 X)) bStar)
    {k n : ℕ} (hkn : k < n) :
    bStar n (e k) = 0 := by
  rw [NormedSpace.isBlockSequence_iff] at hbStar_block
  obtain ⟨q, _, hq_mono, hqb⟩ := hbStar_block
  have hk_lt_qn : k < q n := lt_of_lt_of_le hkn (hq_mono.id_le n)
  have hker : Submodule.span 𝕜
      ((fun i ↦ (e.coord i : StrongDual 𝕜 X)) '' {i | q n ≤ i ∧ i < q (n + 1)}) ≤
      LinearMap.ker ((ContinuousLinearMap.apply 𝕜 𝕜 (e k)) : StrongDual 𝕜 X →ₗ[𝕜] 𝕜) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, ⟨hqni, _⟩, rfl⟩
    change e.coord i (e k) = 0
    have hik : i ≠ k := Nat.ne_of_gt (lt_of_lt_of_le hk_lt_qn hqni)
    simp [e.ortho, hik]
  exact hker (hqb n)

omit [CompleteSpace X] in
private lemma proj_apply_of_isBlockSequence
    (e : SchauderBasis 𝕜 X) {b : ℕ → X}
    (hb_block : NormedSpace.IsBlockSequence (𝕜 := 𝕜) e b) :
    ∃ q : ℕ → ℕ, q 0 = 0 ∧ StrictMono q ∧ ∀ k : ℕ, e.proj (q (k + 1)) (b k) = b k := by
  rw [NormedSpace.isBlockSequence_iff] at hb_block
  obtain ⟨q, hq0, hq_mono, hqb⟩ := hb_block
  refine ⟨q, hq0, hq_mono, fun k ↦ ?_⟩
  have hfix : Submodule.span 𝕜 ((e : ℕ → X) '' {i | q k ≤ i ∧ i < q (k + 1)}) ≤
      LinearMap.eqLocus (e.proj (q (k + 1))).toLinearMap LinearMap.id := by
    rw [Submodule.span_le]
    rintro _ ⟨i, ⟨_, hi_lt⟩, rfl⟩
    change e.proj (q (k + 1)) (e i) = e i
    simp [e.proj_apply_basis_mem, hi_lt]
  exact hfix (hqb k)

/-- **Complemented Block-Basis Projection** (Lechner–Motakis–Müller–Schlumprecht, 2020,
Proposition 3.7): let `e : SchauderBasis 𝕜 X` be a Schauder basis of a Banach space `X` over
`𝕜 ∈ {ℝ, ℂ}` with `‖e.proj n‖ ≤ lam` (`1 ≤ lam`), and let `b : ℕ → X`,
`bStar : ℕ → StrongDual 𝕜 X` be biorthogonal block sequences of `e` and `e.coord` respectively
whose finite linear combinations are bounded by `Real.sqrt C` (`1 ≤ C`) against `e` and
`e.coord`. Then onto `Y := (Submodule.span 𝕜 (Set.range b)).topologicalClosure` there exists a
continuous linear projection `P : X →L[𝕜] Y` (`∀ y : Y, P y = y`) of operator norm
`‖P‖ ≤ lam * C` such that `P x` is the conditional sum of `bStar n x • b n` for every `x : X`. -/
theorem exists_proj_blockBasis
    (e : SchauderBasis 𝕜 X) {lam C : ℝ} (hlam : 1 ≤ lam) (hC : 1 ≤ C)
    (he_proj : ∀ n : ℕ, ‖e.proj n‖ ≤ lam)
    (b : ℕ → X) (bStar : ℕ → StrongDual 𝕜 X)
    (hbiorth : ∀ m n : ℕ, bStar m (b n) = if m = n then 1 else 0)
    (hb_block : NormedSpace.IsBlockSequence (𝕜 := 𝕜) e b)
    (hbStar_block :
      NormedSpace.IsBlockSequence (𝕜 := 𝕜) (fun n ↦ (e.coord n : StrongDual 𝕜 X)) bStar)
    (hb_dom : ∀ (N : ℕ) (ξ : ℕ → 𝕜),
      ‖∑ j ∈ Finset.range N, ξ j • b j‖ ≤ Real.sqrt C * ‖∑ j ∈ Finset.range N, ξ j • e j‖)
    (hbStar_dom : ∀ (N : ℕ) (ξ : ℕ → 𝕜),
      ‖∑ j ∈ Finset.range N, ξ j • bStar j‖ ≤
        Real.sqrt C * ‖∑ j ∈ Finset.range N, ξ j • e.coord j‖) :
    let Y : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range b)).topologicalClosure
    ∃ P : X →L[𝕜] Y, (∀ y : Y, P y = y) ∧
      (∀ x : X, HasSum (fun n ↦ bStar n x • b n) (P x : X) (SummationFilter.conditional ℕ)) ∧
      ‖P‖ ≤ lam * C := by
  intro Y
  obtain ⟨q, _, _, hq_proj⟩ := proj_apply_of_isBlockSequence e hb_block
  let S : ℕ → X →L[𝕜] X := fun N ↦ ∑ j ∈ Finset.range N, (bStar j).smulRight (b j)
  have hS_apply (N : ℕ) (x : X) : S N x = ∑ j ∈ Finset.range N, bStar j x • b j := by
    simp [S, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hS_norm (N : ℕ) : ‖S N‖ ≤ lam * C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [hS_apply]
    exact partialSum_blockBasis_norm_le e he_proj b bStar hC hb_dom hbStar_dom N x
  have hS_conv_basis (k : ℕ) : ∃ y : X, Tendsto (fun N ↦ S N (e k)) atTop (𝓝 y) := by
    refine ⟨∑ j ∈ Finset.range (k + 1), bStar j (e k) • b j, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    rw [hS_apply, ← Finset.sum_subset (Finset.range_mono hN)]
    intro j _ hj_not
    have hkj : k < j := by simp only [Finset.mem_range] at hj_not; omega
    simp [blockDual_apply_basis_eq_zero_of_lt e bStar hbStar_block hkj]
  have hS_conv_span : ∀ u ∈ Submodule.span 𝕜 (Set.range e),
      ∃ y : X, Tendsto (fun N ↦ S N u) atTop (𝓝 y) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨k, rfl⟩ := h
      exact hS_conv_basis k
    | zero =>
      exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨yu, hyu⟩ := hu
      obtain ⟨yv, hyv⟩ := hv
      exact ⟨yu + yv, by simpa only [map_add] using hyu.add hyv⟩
    | smul a u _ hu =>
      obtain ⟨yu, hyu⟩ := hu
      exact ⟨a • yu, by simpa only [map_smul] using hyu.const_smul a⟩
  have hS_cauchy (x : X) : CauchySeq (fun N ↦ S N x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hM_pos : 0 < lam * C := by positivity
    obtain ⟨u, hu_mem, hxu⟩ := Metric.mem_closure_iff.mp (e.dense_span x)
      (ε / (3 * (lam * C))) (by positivity)
    rw [dist_eq_norm] at hxu
    obtain ⟨yu, hyu⟩ := hS_conv_span u hu_mem
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hyu.cauchySeq (ε / 3) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have h1 : ‖S m (x - u)‖ ≤ (lam * C) * ‖x - u‖ :=
      ((S m).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hS_norm m) (norm_nonneg _))
    have h2 : ‖S n (u - x)‖ ≤ (lam * C) * ‖u - x‖ :=
      ((S n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hS_norm n) (norm_nonneg _))
    have h3 : ‖S m u - S n u‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ m hm n hn
    have hsplit : S m x - S n x = S m (x - u) + (S m u - S n u) + S n (u - x) := by
      simp only [map_sub]
      abel
    rw [dist_eq_norm, hsplit]
    have hxu' : ‖u - x‖ < ε / (3 * (lam * C)) := by rwa [norm_sub_rev]
    calc ‖S m (x - u) + (S m u - S n u) + S n (u - x)‖
        ≤ ‖S m (x - u) + (S m u - S n u)‖ + ‖S n (u - x)‖ := norm_add_le _ _
      _ ≤ ‖S m (x - u)‖ + ‖S m u - S n u‖ + ‖S n (u - x)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (lam * C) * ‖x - u‖ + ‖S m u - S n u‖ + (lam * C) * ‖u - x‖ := by linarith
      _ < (lam * C) * (ε / (3 * (lam * C))) + ε / 3 + (lam * C) * (ε / (3 * (lam * C))) := by
          gcongr
      _ = ε := by field_simp; ring
  have hS_lim (x : X) : ∃ y : X, Tendsto (fun N ↦ S N x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hS_cauchy x)
  choose P₀_fun hP₀_tendsto using hS_lim
  let P₀ : X →L[𝕜] X := LinearMap.mkContinuous
    { toFun := P₀_fun
      map_add' := fun x y ↦ tendsto_nhds_unique (hP₀_tendsto (x + y))
        (by simpa only [map_add] using (hP₀_tendsto x).add (hP₀_tendsto y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hP₀_tendsto (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hP₀_tendsto x).const_smul c) }
    (lam * C)
    (fun x ↦ le_of_tendsto_of_tendsto (hP₀_tendsto x).norm tendsto_const_nhds
      (Eventually.of_forall fun N ↦ ((S N).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hS_norm N) (norm_nonneg x))))
  have hP₀_mem (x : X) : P₀ x ∈ Y := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hP₀_tendsto x)
      (Eventually.of_forall fun N ↦ Submodule.le_topologicalClosure _ ?_)
    rw [hS_apply]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hP₀_basis (k : ℕ) : P₀ (b k) = b k := by
    rw [← hq_proj k]
    refine tendsto_nhds_unique (hP₀_tendsto (e.proj (q (k + 1)) (b k)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with N hNk
    rw [hS_apply, hq_proj k, Finset.sum_eq_single k]
    · simp [hbiorth k k]
    · intro j _ hjk
      simp [hbiorth j k, hjk]
    · intro hk_not
      exact (hk_not (Finset.mem_range.mpr hNk)).elim
  have hP₀_fix : ∀ x ∈ Y, P₀ x = x := by
    have hclosed : IsClosed {x : X | P₀ x = x} := isClosed_eq P₀.continuous continuous_id
    have hspan : Submodule.span 𝕜 (Set.range b) ≤
        { carrier := {x : X | P₀ x = x}
          add_mem' := fun {u v} hu hv ↦ by
            change P₀ u = u at hu
            change P₀ v = v at hv
            change P₀ (u + v) = u + v
            simp [map_add, hu, hv]
          zero_mem' := by simp
          smul_mem' := fun c {u} hu ↦ by
            change P₀ u = u at hu
            change P₀ (c • u) = c • u
            simp [map_smul, hu] } := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hP₀_basis k
    exact Submodule.topologicalClosure_minimal _ hspan hclosed
  have hP₀_norm : ‖P₀‖ ≤ lam * C := LinearMap.mkContinuous_norm_le _ (by positivity) _
  refine ⟨P₀.codRestrict Y hP₀_mem, fun y ↦ Subtype.ext (hP₀_fix y.1 y.2), fun x ↦ ?_, ?_⟩
  · rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact (hP₀_tendsto x).congr fun N ↦ by simp [hS_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    exact (P₀.le_opNorm x).trans (mul_le_mul_of_nonneg_right hP₀_norm (norm_nonneg x))

end BlockBasisProjection

end SchauderBasis
