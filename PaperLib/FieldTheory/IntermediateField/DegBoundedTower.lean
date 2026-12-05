module

public import PaperLib.FieldTheory.IntermediateField.RadicalTower

import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Degree-Bounded Intermediate Field Towers, Solvability, and Extensions

Building on `PaperLib.FieldTheory.IntermediateField.RadicalTower`, this module develops
intermediate field extensions obtained by adjoining roots of polynomials of bounded degree `≤ k`:

1. Single degree-`k`-bounded steps `IntermediateField.IsDegBoundedStep` (with monic, minimal
   polynomial, integral, degree-`0`, and degree-`1` characterizations), finite chains
   `IntermediateField.IsDegBoundedTowerChain`, inductive towers
   `IntermediateField.IsDegBoundedTower`, degree-`k`-bounded solvability
   `IntermediateField.IsDegBoundedSolvable`, and standalone extensions
   `Algebra.IsDegBoundedExtension`.
2. Degree monotonicity, chain equivalence, and bridges from quadratic steps/towers (`k ≥ 2`) and
   radical steps/towers (`n ≤ k` and arbitrary finite radical towers).
3. Transitivity, two-sided compositum stability, finite-supremum closure, homomorphism
   functoriality (`.map`, `comap_val`, `fieldRange`), scalar restriction/extension equivalences,
   finite-dimensionality, prime-divisor degree bounds (`p ≤ k`), homomorphism transport into
   algebraically closed fields, and root adjunction in `[IsAlgClosed E]`.
4. Concrete `[Nontrivial]` separating witnesses over `ℚ` inside `AlgebraicClosure ℚ` (`ℚ⟮2^{1/2} +
   2^{1/3}⟯` is `IsDegBoundedTower 3`, not `IsDegBoundedTower 1`, and not `IsDegBoundedSolvable 2`)
   and positive/negative witnesses in univariate rational function fields `RatFunc F`.

## Main declarations

- `Algebra.IsDegBoundedExtension`, `Algebra.isDegBoundedExtension_def`,
  `Algebra.isDegBoundedExtension_iff`, `Algebra.IsDegBoundedExtension.mono_deg`,
  `Algebra.IsQuadraticTowerExtension.toIsDegBoundedExtension`,
  `Algebra.IsQuadraticTowerExtension.isDegBoundedExtension`,
  `Algebra.IsRadicalExtension.exists_isDegBoundedExtension`.
- `IntermediateField.IsDegBoundedStep`, `IntermediateField.isDegBoundedStep_def`,
  `IntermediateField.isDegBoundedStep_iff`, `IntermediateField.isDegBoundedStep_iff_monic`,
  `IntermediateField.isDegBoundedStep_iff_minpoly`, `IntermediateField.IsDegBoundedTowerChain`,
  `IntermediateField.IsDegBoundedTower`,
  `IntermediateField.isDegBoundedTower_iff_exists_isDegBoundedTowerChain`,
  `IntermediateField.isDegBoundedTower_one_iff`, `IntermediateField.IsDegBoundedSolvable`,
  `IntermediateField.isDegBoundedSolvable_iff`, `IntermediateField.isDegBoundedSolvable_iff_of_le`.
- `IntermediateField.IsQuadraticStep.isDegBoundedStep`,
  `IntermediateField.IsQuadraticTower.isDegBoundedTower`,
  `IntermediateField.IsRadicalStep.isDegBoundedStep`,
  `IntermediateField.IsRadicalTower.exists_isDegBoundedTower`.
- `IntermediateField.IsDegBoundedTower.trans`, `IntermediateField.IsDegBoundedTower.sup_left`,
  `IntermediateField.IsDegBoundedTower.sup_right`, `IntermediateField.IsDegBoundedTower.sup`,
  `IntermediateField.IsDegBoundedTower.sup_finsetSup`, `IntermediateField.IsDegBoundedTower.map`,
  `IntermediateField.IsDegBoundedTower.comap_val`,
  `IntermediateField.isDegBoundedTower_restrictScalars_iff`,
  `IntermediateField.isDegBoundedSolvable_restrictScalars_iff`,
  `IntermediateField.IsDegBoundedTower.finiteDimensional`,
  `IntermediateField.IsDegBoundedTower.finiteDimensional_of_bot`,
  `IntermediateField.IsDegBoundedTower.prime_dvd_finrank_le`,
  `IntermediateField.IsDegBoundedSolvable.of_algHom`,
  `IntermediateField.IsDegBoundedTower.exists_aeval_eq_zero_and_snoc`.
- `IntermediateField.nontrivial_intermediateField_algebraicClosure_rat`,
  `IntermediateField.exists_sqrt_cbrt_add_isDegBoundedTower_three_not_one_rat`,
  `IntermediateField.isDegBoundedTower_ratFunc_adjoin_X_sq_top`,
  `IntermediateField.not_isDegBoundedSolvable_top_ratFunc`.
-/

@[expose] public section

namespace IntermediateField

open Polynomial

/-! ### Degree-bounded steps, inductive towers, chains, and solvability -/

section Definitions

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `IsDegBoundedStep k K L x` states that `x : E` is a root of a polynomial `P : K[X]` with
`1 ≤ P.natDegree ≤ k` and `L = K ⊔ F⟮x⟯`. -/
def IsDegBoundedStep (k : ℕ) (K L : IntermediateField F E) (x : E) : Prop :=
  ∃ P : K[X], 1 ≤ P.natDegree ∧ P.natDegree ≤ k ∧ Polynomial.aeval x P = 0 ∧ L = K ⊔ F⟮x⟯

/-- Propositional unfolding equation for `IntermediateField.IsDegBoundedStep`. -/
lemma isDegBoundedStep_def (k : ℕ) (K L : IntermediateField F E) (x : E) :
    IsDegBoundedStep k K L x = (∃ P : K[X],
      1 ≤ P.natDegree ∧ P.natDegree ≤ k ∧ Polynomial.aeval x P = 0 ∧ L = K ⊔ F⟮x⟯) := rfl

/-- Unfolding equivalence for `IntermediateField.IsDegBoundedStep`. -/
@[simp, grind =] lemma isDegBoundedStep_iff {k : ℕ} {K L : IntermediateField F E} {x : E} :
    IsDegBoundedStep k K L x ↔ ∃ P : K[X],
      1 ≤ P.natDegree ∧ P.natDegree ≤ k ∧ Polynomial.aeval x P = 0 ∧ L = K ⊔ F⟮x⟯ := Iff.rfl

private lemma exists_monic_natDegree_aeval_eq_zero {K : IntermediateField F E} {x : E}
    {P : K[X]} (hP1 : 1 ≤ P.natDegree) (hx : Polynomial.aeval x P = 0) :
    ∃ Q : K[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ Polynomial.aeval x Q = 0 := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP1
  refine ⟨P * C P.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hP0,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hP0)), ?_⟩
  rw [map_mul, hx, zero_mul]

/-- Characterization of `IsDegBoundedStep` using a monic polynomial over `K`. -/
theorem isDegBoundedStep_iff_monic {k : ℕ} {K L : IntermediateField F E} {x : E} :
    IsDegBoundedStep k K L x ↔ ∃ P : K[X], P.Monic ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ k ∧
      Polynomial.aeval x P = 0 ∧ L = K ⊔ F⟮x⟯ := by
  refine ⟨fun ⟨P, h1, hk, hx, hL⟩ ↦ ?_, fun ⟨P, _, h1, hk, hx, hL⟩ ↦ ⟨P, h1, hk, hx, hL⟩⟩
  obtain ⟨Q, hQm, hQd, hQx⟩ := exists_monic_natDegree_aeval_eq_zero h1 hx
  exact ⟨Q, hQm, hQd ▸ h1, hQd ▸ hk, hQx, hL⟩

/-- In a degree-bounded step `IsDegBoundedStep k K L x`, `K ≤ L`. -/
theorem IsDegBoundedStep.le {k : ℕ} {K L : IntermediateField F E} {x : E}
    (h : IsDegBoundedStep k K L x) : K ≤ L := by obtain ⟨_, _, _, _, rfl⟩ := h; exact le_sup_left

/-- In a degree-bounded step `IsDegBoundedStep k K L x`, `x` is integral over `K`. -/
theorem IsDegBoundedStep.isIntegral {k : ℕ} {K L : IntermediateField F E} {x : E}
    (h : IsDegBoundedStep k K L x) : IsIntegral K x := by
  obtain ⟨P, hPm, _, _, hx, _⟩ := isDegBoundedStep_iff_monic.mp h; exact ⟨P, hPm, hx⟩

/-- In a degree-bounded step `IsDegBoundedStep k K L x`, `(minpoly K x).natDegree ≤ k`. -/
theorem IsDegBoundedStep.natDegree_minpoly_le {k : ℕ} {K L : IntermediateField F E} {x : E}
    (h : IsDegBoundedStep k K L x) : (minpoly K x).natDegree ≤ k := by
  obtain ⟨P, h1, hk, hx, _⟩ := h
  exact (natDegree_le_of_dvd (minpoly.dvd K x hx) (fun h0 ↦ by simp [h0] at h1)).trans hk

/-- Minimal-polynomial characterization of `IntermediateField.IsDegBoundedStep`. -/
theorem isDegBoundedStep_iff_minpoly {k : ℕ} {K L : IntermediateField F E} {x : E} :
    IsDegBoundedStep k K L x ↔
      IsIntegral K x ∧ (minpoly K x).natDegree ≤ k ∧ L = K ⊔ F⟮x⟯ :=
  ⟨fun h ↦ ⟨h.isIntegral, h.natDegree_minpoly_le, by obtain ⟨_, _, _, _, hL⟩ := h; exact hL⟩,
   fun ⟨hint, hk, hL⟩ ↦ ⟨minpoly K x, minpoly.natDegree_pos hint, hk, minpoly.aeval K x, hL⟩⟩

/-- Every degree-`k`-bounded step `L = K ⊔ F⟮x⟯` has relative degree `[L : K] ≤ k`. -/
theorem IsDegBoundedStep.finrank_le {k : ℕ} {K L : IntermediateField F E} {x : E}
    (h : IsDegBoundedStep k K L x) :
    Module.finrank K ↥(IntermediateField.extendScalars h.le) ≤ k := by
  have hint := h.isIntegral; have hdeg := h.natDegree_minpoly_le
  obtain ⟨_, _, _, _, rfl⟩ := h
  have heq : IntermediateField.extendScalars (le_sup_left : K ≤ K ⊔ F⟮x⟯) = K⟮x⟯ :=
    restrictScalars_injective F (by
      rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
  rw [heq, adjoin.finrank hint]; exact hdeg

/-- Degree monotonicity for `IntermediateField.IsDegBoundedStep`. -/
theorem IsDegBoundedStep.mono_deg {k₁ k₂ : ℕ} {K L : IntermediateField F E} {x : E}
    (hk : k₁ ≤ k₂) (h : IsDegBoundedStep k₁ K L x) : IsDegBoundedStep k₂ K L x :=
  let ⟨P, h1, hk1, hx, hL⟩ := h; ⟨P, h1, hk1.trans hk, hx, hL⟩

/-- No degree-`0`-bounded steps exist. -/
theorem not_isDegBoundedStep_zero (K L : IntermediateField F E) (x : E) :
    ¬ IsDegBoundedStep 0 K L x := by rintro ⟨_, h1, h0, _⟩; omega

private lemma mem_of_aeval_eq_zero_of_natDegree_eq_one {K : IntermediateField F E} {x : E}
    {P : K[X]} (hP : P.natDegree = 1) (hx : Polynomial.aeval x P = 0) : x ∈ K := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hP
  simp only [map_add, map_mul, aeval_C, aeval_X] at hx
  have haE : algebraMap K E a ≠ 0 := (_root_.map_ne_zero (algebraMap K E)).mpr ha
  have hx1 : algebraMap K E a * x = algebraMap K E (-b) := by rw [map_neg]; linear_combination hx
  have hx2 : x = algebraMap K E (-b * a⁻¹) := by
    apply mul_left_cancel₀ haE
    rw [hx1, map_mul, mul_left_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  exact hx2 ▸ (-b * a⁻¹).2

/-- A degree-`1`-bounded step over `K` with generator `x` holds iff `x ∈ K` and `L = K`. -/
theorem isDegBoundedStep_one_iff {K L : IntermediateField F E} {x : E} :
    IsDegBoundedStep 1 K L x ↔ x ∈ K ∧ L = K := by
  refine ⟨fun ⟨_, h1, hk, hx, hL⟩ ↦ ?_, fun ⟨hxK, hL⟩ ↦ ?_⟩
  · have hxK : x ∈ K := mem_of_aeval_eq_zero_of_natDegree_eq_one (by omega) hx
    exact ⟨hxK, hL.trans (sup_eq_left.mpr (adjoin_simple_le_iff.mpr hxK))⟩
  · refine ⟨X - C ⟨x, hxK⟩, by rw [natDegree_X_sub_C], by rw [natDegree_X_sub_C], by simp,
      hL.trans (sup_eq_left.mpr (adjoin_simple_le_iff.mpr hxK)).symm⟩

/-- Adjoining a root `x : E` of `P : K[X]` with `1 ≤ P.natDegree ≤ k` forms a degree-`k`-bounded
step `K ⊔ F⟮x⟯` over `K`. -/
theorem isDegBoundedStep_sup_adjoin_simple_of_natDegree_le {k : ℕ} {K : IntermediateField F E}
    {x : E} {P : K[X]} (hP1 : 1 ≤ P.natDegree) (hPk : P.natDegree ≤ k)
    (hx : Polynomial.aeval x P = 0) : IsDegBoundedStep k K (K ⊔ F⟮x⟯) x := ⟨P, hP1, hPk, hx, rfl⟩

/-- `IsDegBoundedTower k K M` builds `M` from `K` by steps `N ↦ N ⊔ F⟮x⟯` where `x` is a root
of a polynomial `P : N[X]` with `1 ≤ P.natDegree ≤ k`. -/
inductive IsDegBoundedTower (k : ℕ) (K : IntermediateField F E) : IntermediateField F E → Prop
  | refl : IsDegBoundedTower k K K
  | step {N : IntermediateField F E} (x : E) (hN : IsDegBoundedTower k K N)
      (hx : ∃ P : N[X], 1 ≤ P.natDegree ∧ P.natDegree ≤ k ∧ Polynomial.aeval x P = 0) :
      IsDegBoundedTower k K (N ⊔ F⟮x⟯)

/-- `IsDegBoundedTowerChain k K L M` states that `M 0 = K`, `M (Fin.last t) = L`, and each
`M i.succ` is a degree-`k`-bounded step over `M i.castSucc`. -/
def IsDegBoundedTowerChain (k : ℕ) {t : ℕ} (K L : IntermediateField F E)
    (M : Fin (t + 1) → IntermediateField F E) : Prop :=
  M 0 = K ∧ M (Fin.last t) = L ∧
    ∀ i : Fin t, ∃ x : E, IsDegBoundedStep k (M i.castSucc) (M i.succ) x

/-- Propositional unfolding equation for `IntermediateField.IsDegBoundedTowerChain`. -/
lemma isDegBoundedTowerChain_def (k : ℕ) {t : ℕ} (K L : IntermediateField F E)
    (M : Fin (t + 1) → IntermediateField F E) :
    IsDegBoundedTowerChain k K L M = (M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ x : E, IsDegBoundedStep k (M i.castSucc) (M i.succ) x) := rfl

/-- Unfolding equivalence for `IntermediateField.IsDegBoundedTowerChain`. -/
@[simp, grind =] lemma isDegBoundedTowerChain_iff {k t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} :
    IsDegBoundedTowerChain k K L M ↔ M 0 = K ∧ M (Fin.last t) = L ∧
      ∀ i : Fin t, ∃ x : E, IsDegBoundedStep k (M i.castSucc) (M i.succ) x := Iff.rfl

/-- Degree monotonicity for `IntermediateField.IsDegBoundedTowerChain`. -/
theorem IsDegBoundedTowerChain.mono_deg {k₁ k₂ t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (hk : k₁ ≤ k₂)
    (h : IsDegBoundedTowerChain k₁ K L M) : IsDegBoundedTowerChain k₂ K L M :=
  ⟨h.1, h.2.1, fun i ↦ let ⟨x, hx⟩ := h.2.2 i; ⟨x, hx.mono_deg hk⟩⟩

/-- `L` is degree-`k`-bounded solvable over `K` if `L ≤ M` for some degree-`k`-bounded tower `M`
over `K`. -/
def IsDegBoundedSolvable (k : ℕ) (K L : IntermediateField F E) : Prop :=
  ∃ M : IntermediateField F E, L ≤ M ∧ IsDegBoundedTower k K M

/-- Propositional unfolding equation for `IntermediateField.IsDegBoundedSolvable`. -/
lemma isDegBoundedSolvable_def (k : ℕ) (K L : IntermediateField F E) :
    IsDegBoundedSolvable k K L = (∃ M : IntermediateField F E, L ≤ M ∧ IsDegBoundedTower k K M) :=
  rfl

/-- Unfolding equivalence for `IntermediateField.IsDegBoundedSolvable`. -/
@[simp, grind =] lemma isDegBoundedSolvable_iff (k : ℕ) (K L : IntermediateField F E) :
    IsDegBoundedSolvable k K L ↔ ∃ M : IntermediateField F E, L ≤ M ∧ IsDegBoundedTower k K M :=
  Iff.rfl

end Definitions

end IntermediateField

namespace Algebra

/-- `E / F` is a degree-`k`-bounded extension if `IsDegBoundedTower k ⊥ ⊤` in
`IntermediateField F E`. -/
class IsDegBoundedExtension (k : ℕ) (F E : Type*) [Field F] [Field E] [Algebra F E] : Prop where
  /-- `⊤` is a degree-`k`-bounded tower over `⊥` inside `IntermediateField F E`. -/
  isDegBoundedTower_bot_top : IntermediateField.IsDegBoundedTower k (⊥ : IntermediateField F E) ⊤

/-- Propositional unfolding equation for `Algebra.IsDegBoundedExtension`. -/
lemma isDegBoundedExtension_def (k : ℕ) (F E : Type*) [Field F] [Field E] [Algebra F E] :
    IsDegBoundedExtension k F E =
      IntermediateField.IsDegBoundedTower k (⊥ : IntermediateField F E) ⊤ :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `Algebra.IsDegBoundedExtension`. -/
@[simp, grind =] lemma isDegBoundedExtension_iff {k : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] : IsDegBoundedExtension k F E ↔
      IntermediateField.IsDegBoundedTower k (⊥ : IntermediateField F E) ⊤ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

end Algebra

namespace IntermediateField

open Polynomial

/-! ### Basic tower API, chain equivalence, and bridges from quadratic/radical towers -/

section TowersAndBridges

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Reflexivity of `IntermediateField.IsDegBoundedTower`. -/
@[simp] lemma IsDegBoundedTower.self (k : ℕ) (K : IntermediateField F E) :
    IsDegBoundedTower k K K := .refl

/-- Every degree-`k`-bounded tower over `K` contains `K`. -/
theorem IsDegBoundedTower.le {k : ℕ} {K M : IntermediateField F E}
    (h : IsDegBoundedTower k K M) : K ≤ M := by
  induction h with | refl => exact le_rfl | step _ _ _ ih => exact ih.trans le_sup_left

/-- Degree monotonicity for `IntermediateField.IsDegBoundedTower`. -/
theorem IsDegBoundedTower.mono_deg {k₁ k₂ : ℕ} {K M : IntermediateField F E}
    (hk : k₁ ≤ k₂) (h : IsDegBoundedTower k₁ K M) : IsDegBoundedTower k₂ K M := by
  induction h with
  | refl => exact .refl
  | step x _ hx ih => rcases hx with ⟨P, h1, hk1, hae⟩; exact .step x ih ⟨P, h1, hk1.trans hk, hae⟩

/-- Appending a single degree-`k`-bounded root step `P(x) = 0` (`1 ≤ P.natDegree ≤ k`) to a
tower `L` over `K`. -/
theorem IsDegBoundedTower.snoc {k : ℕ} {K L : IntermediateField F E}
    (h : IsDegBoundedTower k K L) {x : E} {P : L[X]} (hP1 : 1 ≤ P.natDegree)
    (hPk : P.natDegree ≤ k) (hx : Polynomial.aeval x P = 0) :
    IsDegBoundedTower k K (L ⊔ F⟮x⟯) := .step x h ⟨P, hP1, hPk, hx⟩

/-- Appending a single `IsDegBoundedStep k L M x` to a tower `IsDegBoundedTower k K L`. -/
theorem IsDegBoundedTower.snoc_step {k : ℕ} {K L M : IntermediateField F E}
    (h : IsDegBoundedTower k K L) {x : E} (hstep : IsDegBoundedStep k L M x) :
    IsDegBoundedTower k K M := by rcases hstep with ⟨P, h1, hk, hx, rfl⟩; exact h.snoc h1 hk hx

private lemma natDegree_pos_of_ne_zero_of_aeval_eq_zero {L : IntermediateField F E} {x : E}
    {P : L[X]} (hP0 : P ≠ 0) (hx : Polynomial.aeval x P = 0) : 1 ≤ P.natDegree := by
  by_contra hlt
  have hdeg0 : P.natDegree = 0 := by omega
  have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP0 (by rw [eq_C_of_natDegree_eq_zero hdeg0, hc, C_0])
  rw [eq_C_of_natDegree_eq_zero hdeg0, aeval_C] at hx
  exact ((_root_.map_ne_zero (algebraMap L E)).mpr hc0) hx

/-- Appending a root `x : E` of a nonzero polynomial `P : L[X]` with `P.natDegree ≤ k` to a
degree-`k`-bounded tower `L` over `K`. -/
theorem IsDegBoundedTower.adjoin_root_of_natDegree_le {k : ℕ} {K L : IntermediateField F E}
    (h : IsDegBoundedTower k K L) {x : E} {P : L[X]} (hP0 : P ≠ 0) (hPk : P.natDegree ≤ k)
    (hx : Polynomial.aeval x P = 0) : IsDegBoundedTower k K (L ⊔ F⟮x⟯) :=
  h.snoc (natDegree_pos_of_ne_zero_of_aeval_eq_zero hP0 hx) hPk hx

/-- Single-step degree-`k`-bounded tower `K ⊔ F⟮x⟯` over `K` from a nonzero `P : K[X]` of degree
at most `k`. -/
theorem isDegBoundedTower_sup_adjoin_simple_of_natDegree_le {k : ℕ} (K : IntermediateField F E)
    {x : E} {P : K[X]} (hP0 : P ≠ 0) (hPk : P.natDegree ≤ k) (hx : Polynomial.aeval x P = 0) :
    IsDegBoundedTower k K (K ⊔ F⟮x⟯) :=
  IsDegBoundedTower.refl.adjoin_root_of_natDegree_le hP0 hPk hx

/-- Adjoining a root `x : E` of a nonzero polynomial `P : F[X]` with `P.natDegree ≤ k` produces a
degree-`k`-bounded tower `F⟮x⟯` over `⊥`. -/
theorem isDegBoundedTower_bot_adjoin_simple_of_natDegree_le {k : ℕ} {x : E} {P : F[X]}
    (hP0 : P ≠ 0) (hPk : P.natDegree ≤ k) (hx : Polynomial.aeval x P = 0) :
    IsDegBoundedTower k (⊥ : IntermediateField F E) F⟮x⟯ := by
  let P' : (⊥ : IntermediateField F E)[X] := P.map (algebraMap F (⊥ : IntermediateField F E))
  have hx' : Polynomial.aeval x P' = 0 := by simpa [P', aeval_map_algebraMap] using hx
  simpa [bot_sup_eq] using isDegBoundedTower_sup_adjoin_simple_of_natDegree_le
    (⊥ : IntermediateField F E) (Polynomial.map_ne_zero hP0) ((natDegree_map_le).trans hPk) hx'

/-- Appending a radical step `x ^ n ∈ L` with `0 < n ≤ k` to a degree-`k`-bounded tower. -/
theorem IsDegBoundedTower.snoc_of_pow_mem {k : ℕ} {K L : IntermediateField F E}
    (h : IsDegBoundedTower k K L) {x : E} {n : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hx : x ^ n ∈ L) :
    IsDegBoundedTower k K (L ⊔ F⟮x⟯) :=
  h.snoc (P := X ^ n - C ⟨x ^ n, hx⟩) (by rw [natDegree_X_pow_sub_C]; exact hn)
    (by rw [natDegree_X_pow_sub_C]; exact hnk) (by simp)

private lemma exists_snoc_degBoundedChain (k : ℕ)
    {K N L : IntermediateField F E} {t : ℕ} {M : Fin (t + 1) → IntermediateField F E}
    (h0 : M 0 = K) (hlast : M (Fin.last t) = N)
    (hstep : ∀ i : Fin t, ∃ x : E, IsDegBoundedStep k (M i.castSucc) (M i.succ) x)
    (hNL : ∃ x : E, IsDegBoundedStep k N L x) :
    IsDegBoundedTowerChain k K L (Fin.snoc (α := fun _ ↦ IntermediateField F E) M L) := by
  refine ⟨by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using h0, Fin.snoc_last _ _,
    fun i ↦ ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hstep j
  · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast] using hNL

private lemma degBoundedTower_of_chain (k : ℕ) :
    ∀ {t : ℕ} {K L : IntermediateField F E} (M : Fin (t + 1) → IntermediateField F E),
      IsDegBoundedTowerChain k K L M → IsDegBoundedTower k K L
  | 0, _, _, M, ⟨h0, hlast, _⟩ => by
    have h0' : (Fin.last 0 : Fin 1) = 0 := rfl; rw [← hlast, h0', h0]; exact .refl
  | t + 1, _, _, M, ⟨h0, hlast, hstep⟩ => by
    have ih := degBoundedTower_of_chain k (fun j : Fin (t + 1) ↦ M j.castSucc)
      ⟨h0, rfl, fun j ↦ hstep j.castSucc⟩
    have hlast' : Fin.last (t + 1) = (Fin.last t).succ := rfl
    rw [← hlast, hlast']; exact ih.snoc_step (hstep (Fin.last t)).choose_spec

/-- `IsDegBoundedTower k K L` holds iff there exists a finite degree-`k`-bounded tower chain from
`K` to `L`. -/
theorem isDegBoundedTower_iff_exists_isDegBoundedTowerChain {k : ℕ} {K L : IntermediateField F E} :
    IsDegBoundedTower k K L ↔
      ∃ (t : ℕ) (M : Fin (t + 1) → IntermediateField F E), IsDegBoundedTowerChain k K L M := by
  refine ⟨fun h ↦ ?_, fun ⟨t, M, hM⟩ ↦ degBoundedTower_of_chain k M hM⟩
  induction h with
  | refl => exact ⟨0, fun _ ↦ K, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | @step N x _ hx ih =>
    rcases ih with ⟨t, M, h0, hlast, hstep⟩; rcases hx with ⟨P, h1, hk, hae⟩
    exact ⟨t + 1, Fin.snoc M (N ⊔ F⟮x⟯),
      exists_snoc_degBoundedChain k h0 hlast hstep ⟨x, P, h1, hk, hae, rfl⟩⟩

/-- Every degree-`k`-bounded tower chain from `K` to `L` satisfies `K ≤ L`. -/
theorem IsDegBoundedTowerChain.le {k t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (h : IsDegBoundedTowerChain k K L M) : K ≤ L :=
  (isDegBoundedTower_iff_exists_isDegBoundedTowerChain.mpr ⟨t, M, h⟩).le

/-- `IsDegBoundedTower 0 K M` holds iff `M = K`. -/
@[simp] theorem isDegBoundedTower_zero_iff {K M : IntermediateField F E} :
    IsDegBoundedTower 0 K M ↔ M = K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h with | refl => rfl | step _ _ hx _ => rcases hx with ⟨_, h1, h0, _⟩; omega

/-- `IsDegBoundedTower 1 K M` holds iff `M = K`. -/
@[simp] theorem isDegBoundedTower_one_iff {K M : IntermediateField F E} :
    IsDegBoundedTower 1 K M ↔ M = K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h with
  | refl => rfl
  | @step N x _ hx ih =>
    rcases hx with ⟨_, h1, hk, hae⟩
    rw [sup_eq_left.mpr (adjoin_simple_le_iff.mpr
      (mem_of_aeval_eq_zero_of_natDegree_eq_one (by omega) hae)), ih]

/-- `IsDegBoundedSolvable 1 K L` holds iff `L ≤ K`. -/
theorem isDegBoundedSolvable_one_iff {K L : IntermediateField F E} :
    IsDegBoundedSolvable 1 K L ↔ L ≤ K := by
  simp only [isDegBoundedSolvable_iff, isDegBoundedTower_one_iff]
  exact ⟨fun ⟨_, hLM, hMK⟩ ↦ hMK ▸ hLM, fun hLK ↦ ⟨K, hLK, rfl⟩⟩

/-- Every degree-`k`-bounded tower over `K` is degree-`k`-bounded solvable over `K`. -/
theorem IsDegBoundedTower.isDegBoundedSolvable {k : ℕ} {K M : IntermediateField F E}
    (h : IsDegBoundedTower k K M) : IsDegBoundedSolvable k K M := ⟨M, le_rfl, h⟩

/-- Every intermediate field `K` of `E / F` is degree-`k`-bounded solvable over itself. -/
theorem isDegBoundedSolvable_refl (k : ℕ) (K : IntermediateField F E) :
    IsDegBoundedSolvable k K K := (IsDegBoundedTower.self k K).isDegBoundedSolvable

/-- Degree monotonicity for `IntermediateField.IsDegBoundedSolvable`. -/
theorem IsDegBoundedSolvable.mono_deg {k₁ k₂ : ℕ} {K L : IntermediateField F E}
    (hk : k₁ ≤ k₂) (h : IsDegBoundedSolvable k₁ K L) : IsDegBoundedSolvable k₂ K L :=
  let ⟨M, hLM, hKM⟩ := h; ⟨M, hLM, hKM.mono_deg hk⟩

/-- Downward monotonicity of `IsDegBoundedSolvable` in the target field. -/
theorem IsDegBoundedSolvable.mono_right {k : ℕ} {K L₁ L₂ : IntermediateField F E}
    (h₂ : IsDegBoundedSolvable k K L₂) (hL : L₁ ≤ L₂) : IsDegBoundedSolvable k K L₁ :=
  let ⟨M, hLM, hKM⟩ := h₂; ⟨M, hL.trans hLM, hKM⟩

/-- Every radical step `IsRadicalStep K L x n` with `n ≤ k` is a degree-`k`-bounded step. -/
theorem IsRadicalStep.isDegBoundedStep {k : ℕ} {K L : IntermediateField F E} {x : E} {n : ℕ}
    (hnk : n ≤ k) (h : IsRadicalStep K L x n) : IsDegBoundedStep k K L x := by
  rcases isRadicalStep_iff.mp h with ⟨hn, hx, rfl⟩
  exact ⟨X ^ n - C ⟨x ^ n, hx⟩, by rw [natDegree_X_pow_sub_C]; exact hn,
    by rw [natDegree_X_pow_sub_C]; exact hnk, by simp, rfl⟩

/-- Every quadratic step `IsQuadraticStep K L x` is a degree-`k`-bounded step for `2 ≤ k`. -/
theorem IsQuadraticStep.isDegBoundedStep {k : ℕ} (hk : 2 ≤ k) {K L : IntermediateField F E}
    {x : E} (h : IsQuadraticStep K L x) : IsDegBoundedStep k K L x :=
  h.isRadicalStep.isDegBoundedStep hk

/-- Every quadratic tower chain is a degree-`k`-bounded tower chain for `2 ≤ k`. -/
theorem IsQuadraticTowerChain.isDegBoundedTowerChain {k t : ℕ} (hk : 2 ≤ k)
    {K L : IntermediateField F E} {M : Fin (t + 1) → IntermediateField F E}
    (h : IsQuadraticTowerChain K L M) : IsDegBoundedTowerChain k K L M := by
  rcases isQuadraticTowerChain_iff.mp h with ⟨h0, hlast, hstep⟩
  exact ⟨h0, hlast, fun i ↦ let ⟨x, hx⟩ := hstep i; ⟨x, hx.isDegBoundedStep hk⟩⟩

/-- Any finite chain whose transitions are radical steps of exponent `≤ k` is a
degree-`k`-bounded tower chain. -/
theorem isDegBoundedTowerChain_of_forall_isRadicalStep_le {k t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (h0 : M 0 = K) (hlast : M (Fin.last t) = L)
    (hstep : ∀ i : Fin t, ∃ x : E, ∃ n : ℕ, n ≤ k ∧ IsRadicalStep (M i.castSucc) (M i.succ) x n) :
    IsDegBoundedTowerChain k K L M :=
  ⟨h0, hlast, fun i ↦ let ⟨x, _, hnk, hx⟩ := hstep i; ⟨x, hx.isDegBoundedStep hnk⟩⟩

/-- Any endpoint of a finite radical tower chain with step exponents `≤ k` is a
degree-`k`-bounded tower. -/
theorem isDegBoundedTower_of_forall_isRadicalStep_le {k t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (h0 : M 0 = K) (hlast : M (Fin.last t) = L)
    (hstep : ∀ i : Fin t, ∃ x : E, ∃ n : ℕ, n ≤ k ∧ IsRadicalStep (M i.castSucc) (M i.succ) x n) :
    IsDegBoundedTower k K L :=
  isDegBoundedTower_iff_exists_isDegBoundedTowerChain.mpr
    ⟨t, M, isDegBoundedTowerChain_of_forall_isRadicalStep_le h0 hlast hstep⟩

/-- Every quadratic tower `IsQuadraticTower K M` is a degree-`k`-bounded tower for `2 ≤ k`. -/
theorem IsQuadraticTower.isDegBoundedTower {k : ℕ} (hk : 2 ≤ k) {K M : IntermediateField F E}
    (h : IsQuadraticTower K M) : IsDegBoundedTower k K M := by
  induction h with | refl => exact .refl | step x hx _ ih => exact ih.snoc_of_pow_mem two_pos hk hx

/-- Every quadratically solvable intermediate field is degree-`k`-bounded solvable for `2 ≤ k`. -/
theorem IsQuadraticallySolvable.isDegBoundedSolvable {k : ℕ} (hk : 2 ≤ k)
    {K L : IntermediateField F E} (h : IsQuadraticallySolvable K L) : IsDegBoundedSolvable k K L :=
  let ⟨M, hLM, hKM⟩ := h; ⟨M, hLM, hKM.isDegBoundedTower hk⟩

/-- Every radical tower `IsRadicalTower K M` is degree-`k`-bounded for some `k : ℕ`. -/
theorem IsRadicalTower.exists_isDegBoundedTower {K M : IntermediateField F E}
    (h : IsRadicalTower K M) : ∃ k : ℕ, IsDegBoundedTower k K M := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | @step _ x n hn hx _ ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    exact ⟨max k₀ n, (hk₀.mono_deg (le_max_left _ _)).snoc_of_pow_mem hn (le_max_right _ _) hx⟩

/-- Every radically solvable intermediate field is degree-`k`-bounded solvable for some `k : ℕ`. -/
theorem IsRadicallySolvable.exists_isDegBoundedSolvable {K L : IntermediateField F E}
    (h : IsRadicallySolvable K L) : ∃ k : ℕ, IsDegBoundedSolvable k K L := by
  rcases isRadicallySolvable_iff _ _ |>.mp h with ⟨M, hLM, hKM⟩
  obtain ⟨k, hk⟩ := hKM.exists_isDegBoundedTower; exact ⟨k, M, hLM, hk⟩

end TowersAndBridges

end IntermediateField

namespace Algebra

/-- Degree monotonicity for `Algebra.IsDegBoundedExtension`. -/
theorem IsDegBoundedExtension.mono_deg {k₁ k₂ : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hk : k₁ ≤ k₂) (h : IsDegBoundedExtension k₁ F E) : IsDegBoundedExtension k₂ F E :=
  ⟨h.isDegBoundedTower_bot_top.mono_deg hk⟩

/-- Every standalone quadratic tower extension is a standalone degree-`2`-bounded extension. -/
instance IsQuadraticTowerExtension.toIsDegBoundedExtension
    (F E : Type*) [Field F] [Field E] [Algebra F E] [h : IsQuadraticTowerExtension F E] :
    IsDegBoundedExtension 2 F E :=
  ⟨h.isQuadraticTower_bot_top.isDegBoundedTower le_rfl⟩

/-- Every standalone quadratic tower extension is a standalone degree-`k`-bounded extension for any
`2 ≤ k`. -/
theorem IsQuadraticTowerExtension.isDegBoundedExtension {k : ℕ} (hk : 2 ≤ k)
    (F E : Type*) [Field F] [Field E] [Algebra F E] [h : IsQuadraticTowerExtension F E] :
    IsDegBoundedExtension k F E :=
  ⟨h.isQuadraticTower_bot_top.isDegBoundedTower hk⟩

/-- Every standalone radical extension is a standalone degree-`k`-bounded extension for some `k`. -/
theorem IsRadicalExtension.exists_isDegBoundedExtension (F E : Type*) [Field F] [Field E]
    [Algebra F E] [h : IsRadicalExtension F E] : ∃ k : ℕ, IsDegBoundedExtension k F E :=
  let ⟨k, hk⟩ := h.isRadicalTower_bot_top.exists_isDegBoundedTower; ⟨k, ⟨hk⟩⟩

end Algebra

namespace IntermediateField

open Polynomial

/-! ### Transitivity and two-sided compositum stability -/

section TransitivityAndCompositum

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma aeval_map_ringHom {A B : Type*} [Field A] [Field B] [Algebra A E] [Algebra B E]
    {x : E} {P : A[X]} (f : A →+* B) (hf : ∀ a : A, algebraMap B E (f a) = algebraMap A E a)
    (hx : Polynomial.aeval x P = 0) : Polynomial.aeval x (P.map f) = 0 := by
  have hcomp : (algebraMap B E).comp f = algebraMap A E := RingHom.ext hf
  simpa only [aeval_def, eval₂_map, hcomp] using hx

/-- Transitivity of degree-`k`-bounded towers along `K`, `L`, and `M`. -/
theorem IsDegBoundedTower.trans {k : ℕ} {K L M : IntermediateField F E}
    (hKL : IsDegBoundedTower k K L) (hLM : IsDegBoundedTower k L M) :
    IsDegBoundedTower k K M := by
  induction hLM with | refl => exact hKL | step x _ hx ih => exact .step x ih hx

/-- Left compositum stability: `IsDegBoundedTower k K L` implies
`IsDegBoundedTower k (M ⊔ K) (M ⊔ L)`. -/
theorem IsDegBoundedTower.sup_left {k : ℕ} {K L : IntermediateField F E}
    (M : IntermediateField F E) (h : IsDegBoundedTower k K L) :
    IsDegBoundedTower k (M ⊔ K) (M ⊔ L) := by
  induction h with
  | refl => exact .refl
  | @step N x _ hx ih =>
    rcases hx with ⟨P, h1, hk, hae⟩; rw [← sup_assoc]
    refine ih.snoc (P := P.map (inclusion (le_sup_right : N ≤ M ⊔ N)).toRingHom)
      (by rw [natDegree_map]; exact h1) (by rw [natDegree_map]; exact hk)
      (aeval_map_ringHom _ (fun _ ↦ rfl) hae)

/-- Right compositum stability for `IsDegBoundedTower`. -/
theorem IsDegBoundedTower.sup_right {k : ℕ} {K L : IntermediateField F E}
    (M : IntermediateField F E) (h : IsDegBoundedTower k K L) :
    IsDegBoundedTower k (K ⊔ M) (L ⊔ M) := by rw [sup_comm K M, sup_comm L M]; exact h.sup_left M

/-- Binary compositum closure of `IsDegBoundedTower`. -/
theorem IsDegBoundedTower.sup {k : ℕ} {K M₁ M₂ : IntermediateField F E}
    (h₁ : IsDegBoundedTower k K M₁) (h₂ : IsDegBoundedTower k K M₂) :
    IsDegBoundedTower k K (M₁ ⊔ M₂) := by
  have h := h₂.sup_left M₁; rw [sup_eq_left.mpr h₁.le] at h; exact h₁.trans h

/-- Finite supremum closure of `IsDegBoundedTower`. -/
theorem IsDegBoundedTower.sup_finsetSup {k : ℕ} {ι : Type*} (s : Finset ι)
    (K : IntermediateField F E) {f : ι → IntermediateField F E}
    (hf : ∀ i ∈ s, IsDegBoundedTower k K (f i)) : IsDegBoundedTower k K (K ⊔ s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have heq : K ⊔ (insert a s).sup f = f a ⊔ (K ⊔ s.sup f) := by
      rw [Finset.sup_insert, ← sup_assoc, sup_comm K (f a),
        ← sup_eq_left.mpr (hf a (Finset.mem_insert_self a s)).le, sup_assoc]
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Enlarging the base field from `K` to `L ≥ K` preserves `IsDegBoundedSolvable`. -/
theorem IsDegBoundedSolvable.of_le_right {k : ℕ} {K L M : IntermediateField F E}
    (hKL : K ≤ L) (hKM : IsDegBoundedSolvable k K M) : IsDegBoundedSolvable k L M := by
  rcases isDegBoundedSolvable_iff k K M |>.mp hKM with ⟨N, hMN, hKN⟩
  have hLN := hKN.sup_left L; rw [sup_eq_left.mpr hKL] at hLN
  exact isDegBoundedSolvable_iff k L M |>.mpr ⟨L ⊔ N, hMN.trans le_sup_right, hLN⟩

/-- Transitivity of `IsDegBoundedSolvable` along intermediate fields. -/
theorem IsDegBoundedSolvable.trans {k : ℕ} {K L M : IntermediateField F E}
    (hKL : IsDegBoundedSolvable k K L) (hLM : IsDegBoundedSolvable k L M) :
    IsDegBoundedSolvable k K M := by
  rcases isDegBoundedSolvable_iff k K L |>.mp hKL with ⟨N₁, hLN₁, hKN₁⟩
  rcases isDegBoundedSolvable_iff k L M |>.mp hLM with ⟨N₂, hMN₂, hLN₂⟩
  have hN := hLN₂.sup_left N₁; rw [sup_eq_left.mpr hLN₁] at hN
  exact isDegBoundedSolvable_iff k K M |>.mpr ⟨N₁ ⊔ N₂, hMN₂.trans le_sup_right, hKN₁.trans hN⟩

/-- For `K ≤ L ≤ M`, `IsDegBoundedSolvable k K M` iff both `L / K` and `M / L` are
degree-`k`-bounded solvable. -/
theorem isDegBoundedSolvable_iff_of_le {k : ℕ} {K L M : IntermediateField F E}
    (hKL : K ≤ L) (hLM : L ≤ M) :
    IsDegBoundedSolvable k K M ↔ IsDegBoundedSolvable k K L ∧ IsDegBoundedSolvable k L M :=
  ⟨fun h ↦ ⟨h.mono_right hLM, h.of_le_right hKL⟩, fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩

end TransitivityAndCompositum

/-! ### Homomorphism functoriality, subfield pullback, and scalar restriction/extension -/

private def coeSetRingHom (E : Type*) {A B : Type*} [Field E] [Field A] [Field B]
    [Algebra A E] [Algebra B E] (f : A → B)
    (hf : ∀ a, algebraMap B E (f a) = algebraMap A E a) : A →+* B where
  toFun := f
  map_one' := (algebraMap B E).injective (by rw [hf, map_one, map_one])
  map_mul' a b := (algebraMap B E).injective (by rw [hf, map_mul, map_mul, hf, hf])
  map_zero' := (algebraMap B E).injective (by rw [hf, map_zero, map_zero])
  map_add' a b := (algebraMap B E).injective (by rw [hf, map_add, map_add, hf, hf])

section MapComapAndScalars

variable {F E E' : Type*} [Field F] [Field E] [Field E'] [Algebra F E] [Algebra F E']

private lemma aeval_map_equivMap {N : IntermediateField F E} (f : E →ₐ[F] E') {x : E}
    {P : N[X]} (hx : Polynomial.aeval x P = 0) :
    Polynomial.aeval (f x) (P.map (N.equivMap f).toRingHom) = 0 := by
  have hcomp : (algebraMap ↥(N.map f) E').comp (N.equivMap f).toRingHom =
      f.toRingHom.comp (algebraMap N E) := RingHom.ext fun _ ↦ rfl
  rw [aeval_def, eval₂_map, hcomp]
  exact (Polynomial.hom_eval₂ P (algebraMap N E) f.toRingHom x).symm.trans
    (by rw [← aeval_def, hx, map_zero])

/-- Image of a degree-`k`-bounded step under an `F`-algebra homomorphism `f : E →ₐ[F] E'`. -/
theorem IsDegBoundedStep.map {k : ℕ} {K L : IntermediateField F E} {x : E}
    (h : IsDegBoundedStep k K L x) (f : E →ₐ[F] E') :
    IsDegBoundedStep k (K.map f) (L.map f) (f x) := by
  rcases h with ⟨P, h1, hk, hae, rfl⟩
  rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]
  exact ⟨P.map (K.equivMap f).toRingHom, by rw [natDegree_map]; exact h1,
    by rw [natDegree_map]; exact hk, aeval_map_equivMap f hae, rfl⟩

/-- Image of a degree-`k`-bounded tower under an `F`-algebra homomorphism `f : E →ₐ[F] E'`. -/
theorem IsDegBoundedTower.map {k : ℕ} {K L : IntermediateField F E}
    (h : IsDegBoundedTower k K L) (f : E →ₐ[F] E') : IsDegBoundedTower k (K.map f) (L.map f) := by
  induction h with
  | refl => exact .refl
  | @step N x _ hx ih =>
    rcases hx with ⟨P, h1, hk, hae⟩
    rw [IntermediateField.map_sup, IntermediateField.adjoin_map, Set.image_singleton]
    exact ih.snoc (P := P.map (N.equivMap f).toRingHom) (by rw [natDegree_map]; exact h1)
      (by rw [natDegree_map]; exact hk) (aeval_map_equivMap f hae)

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `IsDegBoundedTower`. -/
theorem isDegBoundedTower_map_iff_of_algEquiv {k : ℕ} {K L : IntermediateField F E}
    (e : E ≃ₐ[F] E') :
    IsDegBoundedTower k (K.map e.toAlgHom) (L.map e.toAlgHom) ↔ IsDegBoundedTower k K L :=
  ⟨fun h ↦ by
    simpa only [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id]
      using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

/-- Image of a degree-`k`-bounded solvable intermediate field under an `F`-algebra homomorphism. -/
theorem IsDegBoundedSolvable.map {k : ℕ} {K L : IntermediateField F E}
    (h : IsDegBoundedSolvable k K L) (f : E →ₐ[F] E') :
    IsDegBoundedSolvable k (K.map f) (L.map f) := by
  rcases isDegBoundedSolvable_iff k K L |>.mp h with ⟨M, hLM, hKM⟩
  exact isDegBoundedSolvable_iff k _ _ |>.mpr ⟨M.map f, map_mono f hLM, hKM.map f⟩

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `IsDegBoundedSolvable`. -/
theorem isDegBoundedSolvable_map_iff_of_algEquiv {k : ℕ} {K L : IntermediateField F E}
    (e : E ≃ₐ[F] E') :
    IsDegBoundedSolvable k (K.map e.toAlgHom) (L.map e.toAlgHom) ↔ IsDegBoundedSolvable k K L :=
  ⟨fun h ↦ by
    simpa only [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id]
      using h.map e.symm.toAlgHom, fun h ↦ h.map e.toAlgHom⟩

private lemma comap_val_self_eq_top (M : IntermediateField F E) :
    M.comap M.val = (⊤ : IntermediateField F M) := by ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ y.2⟩

private lemma comap_val_bot_eq_bot (M : IntermediateField F E) :
    (⊥ : IntermediateField F E).comap M.val = ⊥ :=
  map_injective M.val (by rw [map_val_comap_val_eq_of_le bot_le, IntermediateField.map_bot])

/-- If `M` is a degree-`k`-bounded tower over `K` in `E`, then `⊤ : IntermediateField F M` is a
degree-`k`-bounded tower over `K.comap M.val` inside `M`. -/
theorem IsDegBoundedTower.comap_val {k : ℕ} {K M : IntermediateField F E}
    (h : IsDegBoundedTower k K M) :
    IsDegBoundedTower k (K.comap M.val) (⊤ : IntermediateField F M) := by
  suffices ∀ {N : IntermediateField F E}, IsDegBoundedTower k K N → N ≤ M →
      IsDegBoundedTower k (K.comap M.val) (N.comap M.val) from
    comap_val_self_eq_top M ▸ this h le_rfl
  intro N hN
  induction hN with
  | refl => exact fun _ ↦ .refl
  | @step P x _ hx ih =>
    intro hPM
    have hP_le : P ≤ M := le_sup_left.trans hPM
    have hxM : x ∈ M := hPM (le_sup_right (a := P) (b := F⟮x⟯) (mem_adjoin_simple_self F x))
    let φ : P →+* ↥(P.comap M.val) :=
      { toFun := fun y ↦ ⟨⟨y.1, hP_le y.2⟩, y.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    rcases hx with ⟨Q, hQ1, hQk, hQae⟩
    rw [comap_val_sup_adjoin_singleton hP_le hxM]
    refine (ih hP_le).snoc (P := Q.map φ) (by rw [natDegree_map]; exact hQ1)
      (by rw [natDegree_map]; exact hQk) ?_
    apply M.val.injective
    have hcomp : (M.val.toRingHom.comp (algebraMap ↥(P.comap M.val) M)).comp φ =
        algebraMap P E := RingHom.ext fun _ ↦ rfl
    rw [map_zero, aeval_def, eval₂_map, Polynomial.hom_eval₂, ← RingHom.comp_assoc, hcomp,
      ← aeval_def]
    exact hQae

/-- `IsDegBoundedTower k ⊥ M` in `E / F` implies `IsDegBoundedTower k ⊥ ⊤` in `M / F`. -/
theorem isDegBoundedTower_top_of_bot {k : ℕ} {M : IntermediateField F E}
    (h : IsDegBoundedTower k (⊥ : IntermediateField F E) M) :
    IsDegBoundedTower k (⊥ : IntermediateField F M) (⊤ : IntermediateField F M) :=
  comap_val_bot_eq_bot M ▸ h.comap_val

/-- `Algebra.IsDegBoundedExtension k F M` holds iff `M` is a degree-`k`-bounded tower over `⊥`
inside `E`. -/
theorem algebra_isDegBoundedExtension_iff_isDegBoundedTower_bot {k : ℕ}
    (M : IntermediateField F E) :
    Algebra.IsDegBoundedExtension k F M ↔ IsDegBoundedTower k (⊥ : IntermediateField F E) M := by
  rw [Algebra.isDegBoundedExtension_iff]
  refine ⟨fun h ↦ ?_, isDegBoundedTower_top_of_bot⟩
  rw [← M.fieldRange_val, AlgHom.fieldRange_eq_map]
  simpa only [IntermediateField.map_bot] using h.map M.val

/-- Image of a degree-`k`-bounded tower over `⊥` under `φ : M →ₐ[F] E'`. -/
theorem IsDegBoundedTower.fieldRange {k : ℕ} {M : IntermediateField F E}
    (h : IsDegBoundedTower k (⊥ : IntermediateField F E) M) (φ : M →ₐ[F] E') :
    IsDegBoundedTower k (⊥ : IntermediateField F E') φ.fieldRange := by
  rw [AlgHom.fieldRange_eq_map]
  simpa only [IntermediateField.map_bot] using (isDegBoundedTower_top_of_bot h).map φ

/-- Restricting scalars from `K` to `F` preserves `IsDegBoundedTower`. -/
theorem IsDegBoundedTower.restrictScalars {k : ℕ} {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} (h : IsDegBoundedTower k M₁ M₂) :
    IsDegBoundedTower k (M₁.restrictScalars F) (M₂.restrictScalars F) := by
  induction h with
  | refl => exact .refl
  | @step N x _ hx ih =>
    rcases hx with ⟨P, h1, hk, hae⟩
    let φ : N →+* ↥(N.restrictScalars F) := coeSetRingHom E (fun y ↦ ⟨y.1, y.2⟩) (fun _ ↦ rfl)
    rw [restrictScalars_sup_adjoin]
    exact ih.snoc (P := P.map φ) (by rw [natDegree_map]; exact h1)
      (by rw [natDegree_map]; exact hk) (aeval_map_ringHom φ (fun _ ↦ rfl) hae)

private lemma extendScalars_sup_adjoin_simple {K N : IntermediateField F E} (hKN : K ≤ N) (x : E) :
    IntermediateField.extendScalars (hKN.trans (le_sup_left (b := F⟮x⟯))) =
      IntermediateField.extendScalars hKN ⊔ K⟮x⟯ :=
  restrictScalars_injective F (by
    rw [extendScalars_restrictScalars, restrictScalars_sup_adjoin, extendScalars_restrictScalars])

/-- Extending scalars from `F` to `K ≤ L₁` preserves `IsDegBoundedTower`. -/
theorem IsDegBoundedTower.extendScalars {k : ℕ} {K L₁ L₂ : IntermediateField F E}
    (h₁ : K ≤ L₁) (h : IsDegBoundedTower k L₁ L₂) :
    IsDegBoundedTower k (IntermediateField.extendScalars h₁)
      (IntermediateField.extendScalars (h₁.trans h.le)) := by
  induction h with
  | refl => exact .refl
  | @step N x hN hx ih =>
    rcases hx with ⟨P, h1, hk, hae⟩
    let φ : N →+* ↥(IntermediateField.extendScalars (h₁.trans hN.le)) :=
      coeSetRingHom E (fun y ↦ ⟨y.1, y.2⟩) (fun _ ↦ rfl)
    rw [extendScalars_sup_adjoin_simple (h₁.trans hN.le) x]
    exact ih.snoc (P := P.map φ) (by rw [natDegree_map]; exact h1)
      (by rw [natDegree_map]; exact hk) (aeval_map_ringHom φ (fun _ ↦ rfl) hae)

/-- Scalar restriction from `K` to `F` preserves and reflects `IsDegBoundedTower`. -/
theorem isDegBoundedTower_restrictScalars_iff {k : ℕ} {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsDegBoundedTower k (M₁.restrictScalars F) (M₂.restrictScalars F) ↔
      IsDegBoundedTower k M₁ M₂ :=
  ⟨fun h ↦ h.extendScalars (le_restrictScalars K M₁), fun h ↦ h.restrictScalars⟩

/-- Scalar restriction from `K` to `F` preserves and reflects `IsDegBoundedSolvable`. -/
theorem isDegBoundedSolvable_restrictScalars_iff {k : ℕ} {K : IntermediateField F E}
    {M₁ M₂ : IntermediateField K E} :
    IsDegBoundedSolvable k (M₁.restrictScalars F) (M₂.restrictScalars F) ↔
      IsDegBoundedSolvable k M₁ M₂ := by
  simp only [isDegBoundedSolvable_iff]
  exact ⟨fun ⟨_, hN, hM₁N⟩ ↦
    ⟨IntermediateField.extendScalars ((le_restrictScalars K M₁).trans hM₁N.le), hN,
      hM₁N.extendScalars (le_restrictScalars K M₁)⟩,
   fun ⟨N, hN, hM₁N⟩ ↦ ⟨N.restrictScalars F, hN, hM₁N.restrictScalars⟩⟩

end MapComapAndScalars

/-! ### Finite-dimensionality, degree bounds, homomorphism transport, and `IsAlgClosed` -/

section DegreeBoundsAndTransport

variable {F E E' : Type*} [Field F] [Field E] [Field E'] [Algebra F E] [Algebra F E']

/-- Every degree-`k`-bounded tower over `⊥ : IntermediateField F E` is finite-dimensional over
`F`. -/
theorem IsDegBoundedTower.finiteDimensional_of_bot {k : ℕ} {M : IntermediateField F E}
    (h : IsDegBoundedTower k (⊥ : IntermediateField F E) M) : FiniteDimensional F M := by
  induction h with
  | refl => infer_instance
  | @step N x _ hx ih =>
    rcases hx with ⟨P, h1, _, hae⟩
    obtain ⟨Q, hQm, _, hQae⟩ := exists_monic_natDegree_aeval_eq_zero h1 hae
    have : FiniteDimensional N ↥N⟮x⟯ := adjoin.finiteDimensional ⟨Q, hQm, hQae⟩
    have : FiniteDimensional F ↥(N⟮x⟯.restrictScalars F) := FiniteDimensional.trans F N ↥N⟮x⟯
    rwa [restrictScalars_adjoin_eq_sup] at this

/-- Every degree-`k`-bounded tower `M` over `K` is finite-dimensional over `K`. -/
theorem IsDegBoundedTower.finiteDimensional {k : ℕ} {K M : IntermediateField F E}
    (h : IsDegBoundedTower k K M) :
    FiniteDimensional K ↥(IntermediateField.extendScalars h.le) :=
  (extendScalars_self K ▸ h.extendScalars (le_refl K)).finiteDimensional_of_bot

/-- Every intermediate field `L` degree-`k`-bounded solvable over `⊥` is finite-dimensional over
`F`. -/
theorem IsDegBoundedSolvable.finiteDimensional_of_bot {k : ℕ} {L : IntermediateField F E}
    (h : IsDegBoundedSolvable k (⊥ : IntermediateField F E) L) : FiniteDimensional F L := by
  rcases isDegBoundedSolvable_iff k ⊥ L |>.mp h with ⟨M, hLM, hM⟩
  have : FiniteDimensional F M := hM.finiteDimensional_of_bot
  exact .of_injective (inclusion hLM).toLinearMap (inclusion hLM).injective

/-- Every intermediate field `L` (`K ≤ L`) degree-`k`-bounded solvable over `K` is
finite-dimensional over `K`. -/
theorem IsDegBoundedSolvable.finiteDimensional {k : ℕ} {K L : IntermediateField F E}
    (hKL : K ≤ L) (h : IsDegBoundedSolvable k K L) :
    FiniteDimensional K ↥(IntermediateField.extendScalars hKL) := by
  have h' : IsDegBoundedSolvable k (⊥ : IntermediateField K E)
      (IntermediateField.extendScalars hKL) := by
    rwa [← isDegBoundedSolvable_restrictScalars_iff (F := F), restrictScalars_bot_eq_self,
      extendScalars_restrictScalars]
  exact h'.finiteDimensional_of_bot

private lemma finrank_step_le_of_tower {A B : Type*} [Field A] [Field B] [Algebra A B] {k : ℕ}
    {N : IntermediateField A B} {x : B} (h1 : IsDegBoundedTower k (⊥ : IntermediateField A B) N)
    (hx : ∃ P : N[X], 1 ≤ P.natDegree ∧ P.natDegree ≤ k ∧ Polynomial.aeval x P = 0) :
    Module.finrank A ↥(N ⊔ A⟮x⟯) = Module.finrank A N * Module.finrank N ↥N⟮x⟯ ∧
      1 ≤ Module.finrank N ↥N⟮x⟯ ∧ Module.finrank N ↥N⟮x⟯ ≤ k := by
  rcases hx with ⟨P, hP1, hPk, hae⟩
  obtain ⟨Q, hQm, _, hQae⟩ := exists_monic_natDegree_aeval_eq_zero hP1 hae
  have hint : IsIntegral N x := ⟨Q, hQm, hQae⟩
  have : FiniteDimensional A N := h1.finiteDimensional_of_bot
  have : FiniteDimensional N ↥N⟮x⟯ := adjoin.finiteDimensional hint
  have hmul : Module.finrank A ↥(N⟮x⟯.restrictScalars A) =
      Module.finrank A N * Module.finrank N ↥N⟮x⟯ :=
    (Module.finrank_mul_finrank A N ↥N⟮x⟯).symm
  rw [restrictScalars_adjoin_eq_sup] at hmul
  have hdeg : Module.finrank N ↥N⟮x⟯ ≤ k := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd N x hae) (fun h0 ↦ by simp [h0] at hP1)).trans hPk
  exact ⟨hmul, Module.finrank_pos, hdeg⟩

/-- A degree-`k`-bounded tower chain of length `t` from `K` to `L` satisfies `[L : K] ≤ k ^ t`. -/
theorem IsDegBoundedTowerChain.finrank_le {k t : ℕ} {K L : IntermediateField F E}
    {M : Fin (t + 1) → IntermediateField F E} (h : IsDegBoundedTowerChain k K L M) :
    Module.finrank K ↥(IntermediateField.extendScalars h.le) ≤ k ^ t := by
  suffices ∀ {u : ℕ} {A B : IntermediateField F E} (N : Fin (u + 1) → IntermediateField F E)
      (hN : IsDegBoundedTowerChain k A B N),
      Module.finrank A ↥(IntermediateField.extendScalars hN.le) ≤ k ^ u from this M h
  intro u A B N hN
  induction u generalizing B with
  | zero =>
    have hAB : B = A := by
      have h0' : (Fin.last 0 : Fin 1) = 0 := rfl; rw [← hN.2.1, h0', hN.1]
    subst hAB; rw [extendScalars_self, IntermediateField.finrank_bot, pow_zero]
  | succ u ih =>
    let N' : Fin (u + 1) → IntermediateField F E := fun j ↦ N j.castSucc
    have hN' : IsDegBoundedTowerChain k A (N' (Fin.last u)) N' :=
      ⟨hN.1, rfl, fun j ↦ hN.2.2 j.castSucc⟩
    have hstep : ∃ x : E, IsDegBoundedStep k (N' (Fin.last u)) B x := by
      have hlast' : Fin.last (u + 1) = (Fin.last u).succ := rfl
      change ∃ x : E, IsDegBoundedStep k (N (Fin.last u).castSucc) B x
      rw [← hN.2.1, hlast']; exact hN.2.2 (Fin.last u)
    rcases hstep with ⟨x, hstep⟩
    have hfin1 : FiniteDimensional A ↥(IntermediateField.extendScalars hN'.le) :=
      (isDegBoundedTower_iff_exists_isDegBoundedTowerChain.mpr ⟨u, N', hN'⟩).finiteDimensional
    let A1 := IntermediateField.extendScalars hN'.le
    let A2 := IntermediateField.extendScalars (hN'.le.trans hstep.le)
    let : Algebra A1 A2 := (inclusion hstep.le).toRingHom.toAlgebra
    have : IsScalarTower A A1 A2 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional A1 A2 := (IsDegBoundedTower.refl.snoc_step hstep).finiteDimensional
    calc Module.finrank A ↥(IntermediateField.extendScalars hN.le) = Module.finrank A A2 := rfl
      _ = Module.finrank A A1 * Module.finrank A1 A2 := (Module.finrank_mul_finrank A A1 A2).symm
      _ ≤ k ^ u * k := Nat.mul_le_mul (ih N' hN') hstep.finrank_le
      _ = k ^ (u + 1) := (pow_succ k u).symm

private lemma prime_dvd_finrank_le_of_bot {A B : Type*} [Field A] [Field B] [Algebra A B] {k : ℕ}
    {M : IntermediateField A B} (h : IsDegBoundedTower k (⊥ : IntermediateField A B) M)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Module.finrank A M) : p ≤ k := by
  induction h with
  | refl => rw [IntermediateField.finrank_bot] at hdvd; exact absurd hdvd hp.not_dvd_one
  | @step N x hN hx ih =>
    obtain ⟨hmul, hpos, hle⟩ := finrank_step_le_of_tower hN hx; rw [hmul] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ih h1
    · exact (Nat.le_of_dvd hpos h2).trans hle

/-- Every prime divisor `p` of `[M : K]` for a degree-`k`-bounded tower `M` over `K` satisfies
`p ≤ k`. -/
theorem IsDegBoundedTower.prime_dvd_finrank_le {k : ℕ} {K M : IntermediateField F E}
    (h : IsDegBoundedTower k K M) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Module.finrank K ↥(IntermediateField.extendScalars h.le)) : p ≤ k :=
  prime_dvd_finrank_le_of_bot (extendScalars_self K ▸ h.extendScalars (le_refl K)) hp hdvd

/-- Every prime divisor `p` of `[L : K]` for a degree-`k`-bounded solvable intermediate field `L`
over `K ≤ L` satisfies `p ≤ k`. -/
theorem IsDegBoundedSolvable.prime_dvd_finrank_le {k : ℕ} {K L : IntermediateField F E}
    (hKL : K ≤ L) (h : IsDegBoundedSolvable k K L) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Module.finrank K ↥(IntermediateField.extendScalars hKL)) : p ≤ k := by
  rcases isDegBoundedSolvable_iff k K L |>.mp h with ⟨M, hLM, hKM⟩
  have hfinL : FiniteDimensional K ↥(IntermediateField.extendScalars hKL) :=
    h.finiteDimensional hKL
  have hfinM : FiniteDimensional K ↥(IntermediateField.extendScalars hKM.le) :=
    hKM.finiteDimensional
  let L' := IntermediateField.extendScalars hKL
  let M' := IntermediateField.extendScalars hKM.le
  let : Algebra L' M' := (inclusion hLM).toRingHom.toAlgebra
  have : IsScalarTower K L' M' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional L' M' := FiniteDimensional.right K L' M'
  exact hKM.prime_dvd_finrank_le hp
    (hdvd.trans ⟨Module.finrank L' M', (Module.finrank_mul_finrank K L' M').symm⟩)

/-- Transport of `IsDegBoundedSolvable` along `f : L₁ →ₐ[F] E'` into `[IsAlgClosed E']`
mapping `K₁` onto `K₂` and `L₁` onto `L₂`. -/
theorem IsDegBoundedSolvable.of_algHom [IsAlgClosed E'] {k : ℕ}
    {K₁ L₁ : IntermediateField F E} {K₂ L₂ : IntermediateField F E'}
    (hKL₁ : K₁ ≤ L₁) (f : L₁ →ₐ[F] E')
    (hK : (K₁.comap L₁.val).map f = K₂) (hL : (⊤ : IntermediateField F L₁).map f = L₂)
    (h : IsDegBoundedSolvable k K₁ L₁) : IsDegBoundedSolvable k K₂ L₂ := by
  rcases isDegBoundedSolvable_iff k K₁ L₁ |>.mp h with ⟨M, hLM, hKM⟩
  have : FiniteDimensional K₁ ↥(IntermediateField.extendScalars (hKL₁.trans hLM)) :=
    hKM.finiteDimensional
  obtain ⟨ψ, hψ⟩ := exists_algHom_extend_of_finiteDimensional hKL₁ hLM f
  have hK_eq : (K₁.comap M.val).map ψ = K₂ := by
    rw [← hK]; ext z; simp only [IntermediateField.mem_map]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨⟨y.1, hKL₁ hy⟩, hy, hyz.symm ▸ (hψ ⟨y.1, hKL₁ hy⟩).symm⟩,
      fun ⟨y, hy, hyz⟩ ↦ ⟨⟨y.1, hLM y.2⟩, hy, hyz.symm ▸ hψ y⟩⟩
  have hL_le : L₂ ≤ (⊤ : IntermediateField F M).map ψ := by
    rw [← hL]; rintro _ ⟨y, _, rfl⟩; exact ⟨⟨y.1, hLM y.2⟩, trivial, hψ y⟩
  exact isDegBoundedSolvable_iff k K₂ L₂ |>.mpr
    ⟨(⊤ : IntermediateField F M).map ψ, hL_le, hK_eq ▸ hKM.comap_val.map ψ⟩

/-- Inside `[IsAlgClosed E]`, any polynomial `P : K[X]` with `1 ≤ P.natDegree ≤ k` has a root
`x : E` forming a degree-`k`-bounded step `K ⊔ F⟮x⟯` over `K`. -/
theorem exists_aeval_eq_zero_and_isDegBoundedStep [IsAlgClosed E] {k : ℕ}
    (K : IntermediateField F E) {P : K[X]} (hP1 : 1 ≤ P.natDegree) (hPk : P.natDegree ≤ k) :
    ∃ x : E, Polynomial.aeval x P = 0 ∧ IsDegBoundedStep k K (K ⊔ F⟮x⟯) x := by
  have hdeg0 : P.degree ≠ 0 := fun h ↦ by
    have := natDegree_eq_zero_iff_degree_le_zero.mpr h.le; omega
  obtain ⟨x, hx⟩ :=
    IsAlgClosed.exists_aeval_eq_zero_of_injective E (algebraMap K E).injective P hdeg0
  exact ⟨x, hx, P, hP1, hPk, hx, rfl⟩

/-- Inside `[IsAlgClosed E]`, if `N` is a degree-`k`-bounded tower over `K` and `P : N[X]` satisfies
`1 ≤ P.natDegree ≤ k`, then there exists `x : E` with `Polynomial.aeval x P = 0` such that
`N ⊔ F⟮x⟯` is a degree-`k`-bounded tower over `K`. -/
theorem IsDegBoundedTower.exists_aeval_eq_zero_and_snoc [IsAlgClosed E] {k : ℕ}
    {K N : IntermediateField F E} (hN : IsDegBoundedTower k K N) {P : N[X]}
    (hP1 : 1 ≤ P.natDegree) (hPk : P.natDegree ≤ k) :
    ∃ x : E, Polynomial.aeval x P = 0 ∧ IsDegBoundedTower k K (N ⊔ F⟮x⟯) := by
  obtain ⟨x, hx, hstep⟩ := exists_aeval_eq_zero_and_isDegBoundedStep N hP1 hPk
  exact ⟨x, hx, hN.snoc_step hstep⟩

end DegreeBoundsAndTransport

/-! ### Concrete algebraic-closure and rational-function-field witnesses -/

section Witnesses

private lemma not_exists_rat_sq_eq_two : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp
    (⟨q, by push_cast; linear_combination -hq⟩ : IsSquare ((2 : ℤ) : ℚ))
  exact (by decide : ∀ z : ZMod 3, z * z ≠ 2) (k : ZMod 3)
    (by simpa using (congr_arg (Int.cast : ℤ → ZMod 3) hk).symm)

private lemma not_exists_rat_cube_eq_two : ¬ ∃ q : ℚ, q ^ 3 = 2 := by
  rintro ⟨q, hq⟩
  have hnum : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [← Rat.num_div_den q, div_pow, div_eq_iff (pow_ne_zero 3 hden0)] at hq; exact hq
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  obtain ⟨m, hm⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩
  have hm3 : q.den ^ 3 = 2 * (2 * m ^ 3) := by rw [hm, mul_pow] at hnat; omega
  have hdvd2 : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * m ^ 3, hm3⟩
  have hcop : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨m, hm⟩ hdvd2
  rw [q.reduced] at hcop; omega

/-- The intermediate-field lattice `IntermediateField ℚ (AlgebraicClosure ℚ)` is nontrivial. -/
theorem nontrivial_intermediateField_algebraicClosure_rat :
    Nontrivial (IntermediateField ℚ (AlgebraicClosure ℚ)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  refine ⟨⟨⊥, ℚ⟮r⟯, fun hbot ↦ ?_⟩⟩
  obtain ⟨q, hq⟩ := mem_bot.mp (hbot.symm ▸ mem_adjoin_simple_self ℚ r)
  exact not_exists_rat_sq_eq_two ⟨q, (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    (by rw [map_pow, hq, hr]; norm_num)⟩

private lemma finrank_adjoin_cbrt_two_eq_three (r₃ : AlgebraicClosure ℚ) (hr₃ : r₃ ^ 3 = 2) :
    Module.finrank ℚ ↥ℚ⟮r₃⟯ = 3 := by
  have hint : IsIntegral ℚ r₃ := ⟨X ^ 3 - C 2, monic_X_pow_sub_C 2 (by decide), by simp [hr₃]⟩
  rw [adjoin.finrank hint]
  have hpos : 1 ≤ (minpoly ℚ r₃).natDegree := minpoly.natDegree_pos hint
  have hdvd_poly : minpoly ℚ r₃ ∣ X ^ 3 - C (2 : ℚ) := minpoly.dvd ℚ r₃ (by simp [hr₃])
  have hP0 : (X ^ 3 - C (2 : ℚ) : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by decide) 2
  have hle : (minpoly ℚ r₃).natDegree ≤ 3 := by
    simpa [natDegree_X_pow_sub_C] using natDegree_le_of_dvd hdvd_poly hP0
  by_contra hne3
  rcases show (minpoly ℚ r₃).natDegree = 1 ∨ (minpoly ℚ r₃).natDegree = 2 by omega with
      hd1 | hd2
  · obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hd1
    have hq' := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_poly hq
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq'
    exact not_exists_rat_cube_eq_two ⟨q, hq'⟩
  · rcases hdvd_poly with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h0 ↦ by subst h0; rw [mul_zero] at hQ; exact hP0 hQ
    have hdegQ : Q.natDegree = 1 := by
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [natDegree_X_pow_sub_C, natDegree_mul (minpoly.ne_zero hint) hQ0, hd2] at hdeg; omega
    obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hdegQ
    have hq' : (X ^ 3 - C (2 : ℚ)).eval q = 0 := by rw [hQ, eval_mul, hq, mul_zero]
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq'
    exact not_exists_rat_cube_eq_two ⟨q, hq'⟩

private lemma adjoin_sqrt_cbrt_add_eq_sup {r₂ r₃ : AlgebraicClosure ℚ} (hr₂ : r₂ ^ 2 = 2)
    (hr₃ : r₃ ^ 3 = 2) :
    ℚ⟮r₂ + r₃⟯ = (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ⊔ ℚ⟮r₂⟯ ⊔ ℚ⟮r₃⟯ := by
  let α := r₂ + r₃
  refine le_antisymm ?_ ?_
  · rw [adjoin_simple_le_iff]
    exact add_mem ((le_sup_left : _ ≤ _ ⊔ ℚ⟮r₃⟯) ((le_sup_right : _ ≤ ⊥ ⊔ ℚ⟮r₂⟯)
      (mem_adjoin_simple_self ℚ r₂))) ((le_sup_right : _ ≤ _ ⊔ ℚ⟮r₃⟯)
      (mem_adjoin_simple_self ℚ r₃))
  · have hr3_eq : (α - r₂) ^ 3 = 2 := by simp [α, hr₃]
    have hlin_id : (3 * α ^ 2 + 2) * r₂ = α ^ 3 + 6 * α - 2 := by
      linear_combination (3 * α - r₂) * hr₂ - hr3_eq
    have hα_ne : 3 * α ^ 2 + 2 ≠ 0 := by
      intro h0
      have hlin0 : (0 : AlgebraicClosure ℚ) = α ^ 3 + 6 * α - 2 := by rwa [h0, zero_mul] at hlin_id
      have hα2 : α ^ 2 = -2 / 3 := by linear_combination h0 / 3
      have hα_val : 16 * α = 6 := by linear_combination -3 * hlin0 - 3 * α * hα2
      have hα_eq : α = 3 / 8 := by linear_combination hα_val / 16
      rw [hα_eq] at h0; norm_num at h0
    have hr2_eq : r₂ = (α ^ 3 + 6 * α - 2) / (3 * α ^ 2 + 2) :=
      (eq_div_iff hα_ne).mpr (by rw [mul_comm]; exact hlin_id)
    have hr2_mem : r₂ ∈ ℚ⟮α⟯ := by
      have hα_mem := mem_adjoin_simple_self ℚ α; rw [hr2_eq]
      exact div_mem (sub_mem (add_mem (pow_mem hα_mem 3) (mul_mem (ofNat_mem _ 6) hα_mem))
        (ofNat_mem _ 2)) (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hα_mem 2)) (ofNat_mem _ 2))
    have hr3_mem : r₃ ∈ ℚ⟮α⟯ := by
      rw [show r₃ = α - r₂ by simp [α]]; exact sub_mem (mem_adjoin_simple_self ℚ α) hr2_mem
    exact sup_le (sup_le bot_le (adjoin_simple_le_iff.mpr hr2_mem))
      (adjoin_simple_le_iff.mpr hr3_mem)

/-- Concrete positive/negative witness over `ℚ` inside `AlgebraicClosure ℚ`: for `r₂ ^ 2 = 2` and
`r₃ ^ 3 = 2`, the simple intermediate field `ℚ⟮r₂ + r₃⟯` is strictly larger than `⊥`, is a
degree-`3`-bounded tower over `⊥` (and standalone degree-`3`-bounded extension of `ℚ`), is not a
degree-`1`-bounded tower over `⊥`, and is not even degree-`2`-bounded solvable over `⊥`. -/
theorem exists_sqrt_cbrt_add_isDegBoundedTower_three_not_one_rat :
    ∃ r₂ r₃ : AlgebraicClosure ℚ, r₂ ^ 2 = 2 ∧ r₃ ^ 3 = 2 ∧
      (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) < ℚ⟮r₂ + r₃⟯ ∧
      IsDegBoundedTower 3 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ℚ⟮r₂ + r₃⟯ ∧
      Algebra.IsDegBoundedExtension 3 ℚ ↥ℚ⟮r₂ + r₃⟯ ∧
      ¬ IsDegBoundedTower 1 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ℚ⟮r₂ + r₃⟯ ∧
      ¬ IsDegBoundedSolvable 2 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ℚ⟮r₂ + r₃⟯ := by
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  obtain ⟨r₃, hr₃⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) (by decide : 0 < 3)
  have htower : IsDegBoundedTower 3 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ℚ⟮r₂ + r₃⟯ := by
    rw [adjoin_sqrt_cbrt_add_eq_sup hr₂ hr₃]
    have ht1 : IsDegBoundedTower 3 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (⊥ ⊔ ℚ⟮r₂⟯) :=
      IsDegBoundedTower.refl.snoc_of_pow_mem two_pos (by decide) (hr₂ ▸ ofNat_mem ⊥ 2)
    exact ht1.snoc_of_pow_mem (by decide : 0 < 3) le_rfl
      (hr₃ ▸ (le_sup_left : _ ≤ ⊥ ⊔ ℚ⟮r₂⟯) (ofNat_mem ⊥ 2))
  have hle3 : ℚ⟮r₃⟯ ≤ ℚ⟮r₂ + r₃⟯ := by
    rw [adjoin_sqrt_cbrt_add_eq_sup hr₂ hr₃]; exact le_sup_right
  have hfin3 : Module.finrank ℚ ↥ℚ⟮r₃⟯ = 3 := finrank_adjoin_cbrt_two_eq_three r₃ hr₃
  have hlt : (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) < ℚ⟮r₂ + r₃⟯ := by
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have hfin := congrArg (fun M : IntermediateField ℚ (AlgebraicClosure ℚ) ↦ Module.finrank ℚ M)
      (le_antisymm (hbot ▸ hle3) bot_le)
    rw [IntermediateField.finrank_bot, hfin3] at hfin; omega
  have hnot1 :
      ¬ IsDegBoundedTower 1 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ℚ⟮r₂ + r₃⟯ := by
    rw [isDegBoundedTower_one_iff]; exact hlt.ne'
  have hnot2 :
      ¬ IsDegBoundedSolvable 2 (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ℚ⟮r₂ + r₃⟯ := by
    intro hsolv; have hsolv3 := hsolv.mono_right hle3
    let e : ↥(IntermediateField.extendScalars (bot_le : ⊥ ≤ ℚ⟮r₃⟯)) ≃ₗ[ℚ] ↥ℚ⟮r₃⟯ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hdvd : 3 ∣ Module.finrank ↥(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        ↥(IntermediateField.extendScalars (bot_le : ⊥ ≤ ℚ⟮r₃⟯)) := by
      have hmul := Module.finrank_mul_finrank ℚ ↥(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        ↥(IntermediateField.extendScalars (bot_le : ⊥ ≤ ℚ⟮r₃⟯))
      rw [IntermediateField.finrank_bot, one_mul, e.finrank_eq, hfin3] at hmul; rw [hmul]
    have hle2 := hsolv3.prime_dvd_finrank_le bot_le Nat.prime_three hdvd; omega
  exact ⟨r₂, r₃, hr₂, hr₃, hlt, htower,
    (algebra_isDegBoundedExtension_iff_isDegBoundedTower_bot _).mpr htower, hnot1, hnot2⟩

/-- In `RatFunc F`, `⊤` is a degree-`k`-bounded tower over `F⟮X ^ 2⟯` for every `k ≥ 2`. -/
theorem isDegBoundedTower_ratFunc_adjoin_X_sq_top (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k) :
    IsDegBoundedTower k F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (⊤ : IntermediateField F (RatFunc F)) :=
  (isQuadraticTower_ratFunc_adjoin_X_sq_top).isDegBoundedTower hk

/-- Over any field `F`, `RatFunc F` is a standalone degree-`k`-bounded extension of `F⟮X ^ 2⟯`
for every `k ≥ 2`. -/
theorem isDegBoundedExtension_ratFunc_adjoin_X_sq (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k) :
    Algebra.IsDegBoundedExtension k ↥F⟮(RatFunc.X : RatFunc F) ^ 2⟯ (RatFunc F) :=
  Algebra.IsQuadraticTowerExtension.isDegBoundedExtension hk _ _

/-- Negative transcendental witness: `RatFunc F` is not degree-`k`-bounded solvable over `⊥` for
any `k : ℕ`. -/
theorem not_isDegBoundedSolvable_top_ratFunc (F : Type*) [Field F] (k : ℕ) :
    ¬ IsDegBoundedSolvable k (⊥ : IntermediateField F (RatFunc F)) ⊤ := by
  intro hsolv
  have : FiniteDimensional F (⊤ : IntermediateField F (RatFunc F)) := hsolv.finiteDimensional_of_bot
  have : FiniteDimensional F (RatFunc F) := topEquiv.toLinearEquiv.finiteDimensional
  exact RatFunc.transcendental_X (K := F) (Algebra.IsAlgebraic.isAlgebraic RatFunc.X)

/-- Negative transcendental witness: `⊤` is not a degree-`k`-bounded tower over `⊥` in
`RatFunc F`. -/
theorem not_isDegBoundedTower_top_ratFunc (F : Type*) [Field F] (k : ℕ) :
    ¬ IsDegBoundedTower k (⊥ : IntermediateField F (RatFunc F)) ⊤ :=
  fun h ↦ not_isDegBoundedSolvable_top_ratFunc F k h.isDegBoundedSolvable

/-- Over any field `F` (e.g. `ℚ`), `RatFunc F` is not a standalone degree-`k`-bounded extension
for any `k : ℕ`. -/
theorem not_isDegBoundedExtension_ratFunc (F : Type*) [Field F] (k : ℕ) :
    ¬ Algebra.IsDegBoundedExtension k F (RatFunc F) :=
  fun h ↦ not_isDegBoundedTower_top_ratFunc F k h.isDegBoundedTower_bot_top

end Witnesses

end IntermediateField
