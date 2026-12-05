module

public import PaperLib.Algebra.Polynomial.QuadraticPair
public import PaperLib.Algebra.TwoDimAlgebra.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Ideal Systems, Simplicity, and Left Quasiunits of Two-Dimensional Algebras

Coordinate polynomial systems for one-sided and two-sided ideals, ideal-cardinality spectra,
four-case coordinate simplicity, and left-quasiunit coordinate residuals for two-dimensional
non-associative algebras (`TwoDimAlgebra.StructMatrix`, `StructMatrix.Alg`), together with
abstract two-dimensional cardinality bounds via `TwoDimAlgebra.exists_algEquiv_structMatrix`.

## Main declarations

- Left ideals: `evalLeftQuad1`, `evalLeftQuad2`, `leftIdealSlopeSet`,
  `leftIdealSlopeSet_eq_quadPairRootSet`, `IsLeftIdealEigenEq`,
  `mkVec_mul_mkVec_eq_smul_iff_isLeftIdealEigenEq`, `isLeftIdealSubmodule_spanE2_iff`,
  `isLeftIdealSubmodule_spanVec_iff`, `nontrivialLeftIdeals_alg_eq_of_spanE2`,
  `nontrivialLeftIdeals_alg_eq_of_not_spanE2`, `encard_nontrivialLeftIdeals_alg_eq_of_spanE2`,
  `encard_nontrivialLeftIdeals_alg_eq_of_not_spanE2`, `encard_leftIdealSlopeSet_eq_*`,
  `encard_nontrivialLeftIdeals_alg_mem`,
  `TwoDimAlgebra.encard_nontrivialLeftIdeals_mem_of_finrank_eq_two`
- Right ideals: `evalRightQuad1`, `evalRightQuad2`, `rightIdealSlopeSet`,
  `rightIdealSlopeSet_eq_quadPairRootSet`, `IsRightIdealEigenEq`,
  `mkVec_mul_mkVec_eq_smul_iff_isRightIdealEigenEq`, `isRightIdealSubmodule_spanE2_iff`,
  `isRightIdealSubmodule_spanVec_iff`, `nontrivialRightIdeals_alg_eq_of_spanE2`,
  `nontrivialRightIdeals_alg_eq_of_not_spanE2`, `encard_nontrivialRightIdeals_alg_eq_of_spanE2`,
  `encard_nontrivialRightIdeals_alg_eq_of_not_spanE2`, `encard_rightIdealSlopeSet_eq_*`,
  `encard_nontrivialRightIdeals_alg_mem`,
  `TwoDimAlgebra.encard_nontrivialRightIdeals_mem_of_finrank_eq_two`
- Two-sided ideals and simplicity: `twoSidedIdealSlopeSet`,
  `isTwoSidedIdealSubmodule_spanE2_iff`, `isTwoSidedIdealSubmodule_spanVec_iff`,
  `evalLeftQuad1_sub_evalRightQuad1`, `nontrivialTwoSidedIdeals_alg_eq_of_spanE2`,
  `nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2`,
  `encard_nontrivialTwoSidedIdeals_alg_eq_of_spanE2`,
  `encard_nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2`,
  `nontrivialTwoSidedIdeals_alg_eq_left_of_comm`,
  `mem_twoSidedIdealSlopeSet_iff_of_alpha2_ne_alpha3`, `isSimple_alg_iff`,
  `encard_nontrivialTwoSidedIdeals_alg_mem_of_isNonZeroMul`,
  `TwoDimAlgebra.encard_nontrivialTwoSidedIdeals_mem_of_finrank_eq_two`
- Left quasiunits: `seqRes1` through `seqRes8`, `IsLeftQuasiunitCoords`,
  `leftQuasiunitDefect_fst`, `leftQuasiunitDefect_snd`, `isLeftQuasiunit_mkVec_iff`
-/

@[expose] public section

namespace TwoDimAlgebra

namespace StructMatrix

private lemma or_five_tail_reorder {P₁ P₂ P₃ A B C D E G : Prop} :
    P₁ ∨ P₂ ∨ P₃ ∨ (A ∧ B ∧ C ∧ D ∧ E) ∨ (A ∧ B ∧ C ∧ G) ↔
      P₁ ∨ P₂ ∨ P₃ ∨ (B ∧ A ∧ C ∧ E ∧ D) ∨ (B ∧ A ∧ C ∧ G) := by tauto

private lemma or_two_tail_reorder {P₁ A B C D E : Prop} :
    P₁ ∨ (A ∧ B ∧ C ∧ D ∧ E) ↔ P₁ ∨ (B ∧ A ∧ C ∧ D ∧ E) := by tauto

private lemma and_six_reorder {A B C D E G : Prop} :
    A ∧ B ∧ C ∧ D ∧ E ∧ G ↔ E ∧ D ∧ G ∧ B ∧ A ∧ C := by tauto

private lemma mul_left_mid_comm {R : Type*} [CommRing R] (a b c : R) :
    (a * b) * c = c * b * a := by ring

private lemma mul_left_double_comm {R : Type*} [CommRing R] (a b c : R) :
    2 * a * b * c = 2 * a * c * b := by ring

private lemma mul_four_sq_comm {R : Type*} [CommRing R] (a c : R) :
    4 * a ^ 2 * c = 4 * c * a ^ 2 := by ring

private lemma mul_insep_mid_comm {R : Type*} [CommRing R] (a c b : R) :
    a * c * b ^ 2 = c * a * b ^ 2 := by ring

private lemma sq_mul_sq_comm {R : Type*} [CommRing R] (a c : R) :
    a ^ 2 * c ^ 2 = c ^ 2 * a ^ 2 := by ring

private lemma encard_quadRootSet_zero_le_one {F : Type*} [Field F] {b c : F}
    (h : ¬ (b = 0 ∧ c = 0)) : (Polynomial.quadRootSet 0 b c).encard ≤ 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [Polynomial.quadRootSet_zero_zero_of_ne_zero fun hc ↦ h ⟨rfl, hc⟩]; simp
  · rw [Polynomial.quadRootSet_zero_of_ne_zero hb c]; simp

private lemma encard_quadPairRootSet_zero_zero_le_one {F : Type*} [Field F] {b₁ c₁ b₂ c₂ : F}
    (h : ¬ (b₁ = 0 ∧ c₁ = 0 ∧ b₂ = 0 ∧ c₂ = 0)) :
    (Polynomial.quadPairRootSet 0 b₁ c₁ 0 b₂ c₂).encard ≤ 1 := by
  rw [Polynomial.quadPairRootSet_eq_inter]
  by_cases h1 : b₁ = 0 ∧ c₁ = 0
  · exact (Set.encard_le_encard Set.inter_subset_right).trans
      (encard_quadRootSet_zero_le_one fun h2 ↦ h ⟨h1.1, h1.2, h2.1, h2.2⟩)
  · exact (Set.encard_le_encard Set.inter_subset_left).trans (encard_quadRootSet_zero_le_one h1)

private lemma mem_zero_one_two_of_le_two {n : ℕ∞} (hn : n ≤ 2) : n ∈ ({0, 1, 2} : Set ℕ∞) := by
  match n with
  | ⊤ => exact absurd hn (by decide)
  | (k : ℕ) => have hk : k ≤ 2 := Nat.cast_le.mp hn; interval_cases k <;> simp

private lemma mem_zero_one_two_top_of_le_two {n : ℕ∞} (hn : n ≤ 2) :
    n ∈ ({0, 1, 2, ⊤} : Set ℕ∞) := by
  rcases mem_zero_one_two_of_le_two hn with rfl | rfl | rfl <;> simp

private lemma encard_slope_or_option_mem {F : Type*} [Field F] [Infinite F]
    {a₁ b₁ c₁ a₂ b₂ c₂ : F} {n : ℕ∞}
    (hnot : ¬ (a₂ = 0 ∧ a₁ = 0) → n = (Polynomial.quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard)
    (hzero : a₂ = 0 → a₁ = 0 → n = (Polynomial.quadPairRootSet a₁ b₁ c₁ a₂ b₂ c₂).encard + 1) :
    n ∈ ({0, 1, 2, ⊤} : Set ℕ∞) := by
  by_cases ha : a₂ = 0 ∧ a₁ = 0
  · rcases ha with ⟨rfl, rfl⟩
    rw [hzero rfl rfl]
    by_cases hall : b₁ = 0 ∧ c₁ = 0 ∧ b₂ = 0 ∧ c₂ = 0
    · rcases hall with ⟨rfl, rfl, rfl, rfl⟩
      have htop : (Polynomial.quadPairRootSet (0 : F) 0 0 0 0 0).encard = ⊤ :=
        (Polynomial.encard_quadPairRootSet_eq_top_iff 0 0 0 0 0 0).mpr
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp [htop]
    · exact mem_zero_one_two_top_of_le_two
        (add_le_add_left (encard_quadPairRootSet_zero_zero_le_one hall) 1)
  · rw [hnot ha]
    exact mem_zero_one_two_top_of_le_two <|
      Polynomial.encard_quadPairRootSet_le_two_of_not_all_zero fun ⟨h1, _, _, h2, _, _⟩ ↦
        ha ⟨h2, h1⟩

private lemma nontrivialSubmodules_eq_of_spanE2 {F : Type*} [Field F] (M : StructMatrix F)
    (P : Submodule F M.Alg → Prop) (S : Set F)
    (hE2 : P M.spanE2) (hVec : ∀ y : F, P (M.spanVec y) ↔ y ∈ S) :
    {I : Submodule F M.Alg | P I ∧ I ≠ ⊥ ∧ I ≠ ⊤} = insert M.spanE2 (M.spanVec '' S) := by
  ext I
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
  refine ⟨fun ⟨hP, hb, ht⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases M.eq_spanE2_or_spanVec_of_finrank_eq_one
        (M.finrank_eq_one_of_ne_bot_of_ne_top hb ht) with rfl | ⟨y, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, (hVec y).mp hP, rfl⟩
  · rcases h with rfl | ⟨y, hy, rfl⟩
    · exact ⟨hE2, M.spanE2_ne_bot, M.spanE2_ne_top⟩
    · exact ⟨(hVec y).mpr hy, M.spanVec_ne_bot y, M.spanVec_ne_top y⟩

private lemma nontrivialSubmodules_eq_of_not_spanE2 {F : Type*} [Field F] (M : StructMatrix F)
    (P : Submodule F M.Alg → Prop) (S : Set F)
    (hE2 : ¬ P M.spanE2) (hVec : ∀ y : F, P (M.spanVec y) ↔ y ∈ S) :
    {I : Submodule F M.Alg | P I ∧ I ≠ ⊥ ∧ I ≠ ⊤} = M.spanVec '' S := by
  ext I
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hP, hb, ht⟩ ↦ ?_, fun ⟨y, hy, hEq⟩ ↦ hEq ▸
    ⟨(hVec y).mpr hy, M.spanVec_ne_bot y, M.spanVec_ne_top y⟩⟩
  rcases M.eq_spanE2_or_spanVec_of_finrank_eq_one
      (M.finrank_eq_one_of_ne_bot_of_ne_top hb ht) with rfl | ⟨y, rfl⟩
  · exact absurd hP hE2
  · exact ⟨y, (hVec y).mp hP, rfl⟩

/-! ### Left ideals -/

section LeftIdealsCommRing

variable {R : Type*} [CommRing R]

/-- First left-ideal quadratic polynomial `l₁(y) = y ^ 2 * α₄ + y * (α₃ - β₄) - β₃`. -/
def evalLeftQuad1 (M : StructMatrix R) (y : R) : R :=
  y ^ 2 * M.α₄ + y * (M.α₃ - M.β₄) - M.β₃

/-- Second left-ideal quadratic polynomial `l₂(y) = y ^ 2 * α₂ + y * (α₁ - β₂) - β₁`. -/
def evalLeftQuad2 (M : StructMatrix R) (y : R) : R :=
  y ^ 2 * M.α₂ + y * (M.α₁ - M.β₂) - M.β₁

/-- Solution set `{y | l₁(y) = 0 ∧ l₂(y) = 0}` of the left-ideal paired quadratic system. -/
def leftIdealSlopeSet (M : StructMatrix R) : Set R :=
  {y | M.evalLeftQuad1 y = 0 ∧ M.evalLeftQuad2 y = 0}

/-- Definitional unfolding of `evalLeftQuad1`. -/
theorem evalLeftQuad1_def (M : StructMatrix R) (y : R) :
    M.evalLeftQuad1 y = y ^ 2 * M.α₄ + y * (M.α₃ - M.β₄) - M.β₃ := rfl

/-- Definitional unfolding of `evalLeftQuad2`. -/
theorem evalLeftQuad2_def (M : StructMatrix R) (y : R) :
    M.evalLeftQuad2 y = y ^ 2 * M.α₂ + y * (M.α₁ - M.β₂) - M.β₁ := rfl

/-- Definitional unfolding of `leftIdealSlopeSet`. -/
theorem leftIdealSlopeSet_def (M : StructMatrix R) :
    M.leftIdealSlopeSet = {y | M.evalLeftQuad1 y = 0 ∧ M.evalLeftQuad2 y = 0} := rfl

/-- Membership characterization for `leftIdealSlopeSet`. -/
@[simp, grind =] theorem mem_leftIdealSlopeSet_iff (M : StructMatrix R) {y : R} :
    y ∈ M.leftIdealSlopeSet ↔ M.evalLeftQuad1 y = 0 ∧ M.evalLeftQuad2 y = 0 := Iff.rfl

/-- `leftIdealSlopeSet` equals `Polynomial.quadPairRootSet` at
`(α₄, α₃ - β₄, -β₃, α₂, α₁ - β₂, -β₁)`. -/
theorem leftIdealSlopeSet_eq_quadPairRootSet (M : StructMatrix R) :
    M.leftIdealSlopeSet =
      Polynomial.quadPairRootSet M.α₄ (M.α₃ - M.β₄) (-M.β₃) M.α₂ (M.α₁ - M.β₂) (-M.β₁) := by
  ext y
  rw [mem_leftIdealSlopeSet_iff, Polynomial.mem_quadPairRootSet_iff,
    evalLeftQuad1_def, evalLeftQuad2_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Coordinate bilinear eigenvalue system encoding
`(s e₁ + t e₂) * (x e₁ + y e₂) = l • (x e₁ + y e₂)` in `M.Alg`. -/
def IsLeftIdealEigenEq (M : StructMatrix R) (x y s t l : R) : Prop :=
  -(x * l) + s * x * M.α₁ + s * y * M.α₂ + t * x * M.α₃ + t * y * M.α₄ = 0 ∧
    -(y * l) + s * x * M.β₁ + s * y * M.β₂ + t * x * M.β₃ + t * y * M.β₄ = 0

/-- Definitional unfolding of `IsLeftIdealEigenEq`. -/
theorem isLeftIdealEigenEq_def (M : StructMatrix R) (x y s t l : R) :
    M.IsLeftIdealEigenEq x y s t l =
      (-(x * l) + s * x * M.α₁ + s * y * M.α₂ + t * x * M.α₃ + t * y * M.α₄ = 0 ∧
        -(y * l) + s * x * M.β₁ + s * y * M.β₂ + t * x * M.β₃ + t * y * M.β₄ = 0) := rfl

/-- Characterization of `IsLeftIdealEigenEq`. -/
@[simp, grind =] theorem isLeftIdealEigenEq_iff (M : StructMatrix R) (x y s t l : R) :
    M.IsLeftIdealEigenEq x y s t l ↔
      -(x * l) + s * x * M.α₁ + s * y * M.α₂ + t * x * M.α₃ + t * y * M.α₄ = 0 ∧
        -(y * l) + s * x * M.β₁ + s * y * M.β₂ + t * x * M.β₃ + t * y * M.β₄ = 0 := Iff.rfl

/-- `(s e₁ + t e₂) * (x e₁ + y e₂) = l • (x e₁ + y e₂)` in `M.Alg` iff
`IsLeftIdealEigenEq M x y s t l` holds. -/
theorem mkVec_mul_mkVec_eq_smul_iff_isLeftIdealEigenEq (M : StructMatrix R) (x y s t l : R) :
    M.mkVec s t * M.mkVec x y = l • M.mkVec x y ↔ M.IsLeftIdealEigenEq x y s t l := by
  rw [Alg.ext_iff, isLeftIdealEigenEq_iff]
  simp only [mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- At `(x, y) = (0, 1)`, `IsLeftIdealEigenEq` reduces to
`s * α₂ + t * α₄ = 0` and `-l + s * β₂ + t * β₄ = 0`. -/
theorem isLeftIdealEigenEq_zero_one_iff (M : StructMatrix R) (s t l : R) :
    M.IsLeftIdealEigenEq 0 1 s t l ↔
      s * M.α₂ + t * M.α₄ = 0 ∧ -l + s * M.β₂ + t * M.β₄ = 0 := by
  rw [isLeftIdealEigenEq_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- At `(x, y) = (0, 1)`, `IsLeftIdealEigenEq` admits a scalar `l` for all `s, t` iff
`α₂ = 0 ∧ α₄ = 0`. -/
theorem forall_exists_isLeftIdealEigenEq_zero_one_iff (M : StructMatrix R) :
    (∀ s t : R, ∃ l : R, M.IsLeftIdealEigenEq 0 1 s t l) ↔ M.α₂ = 0 ∧ M.α₄ = 0 := by
  simp_rw [isLeftIdealEigenEq_zero_one_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h2, h4⟩ s t ↦ ⟨s * M.β₂ + t * M.β₄, by simp [h2, h4]⟩⟩
  rcases h 1 0 with ⟨_, h10, _⟩; rcases h 0 1 with ⟨_, h01, _⟩
  exact ⟨by linear_combination h10, by linear_combination h01⟩

/-- At `x = 1`, `IsLeftIdealEigenEq` is equivalent to
`l = s * (α₁ + y * α₂) + t * (α₃ + y * α₄)` and `s * l₂(y) + t * l₁(y) = 0`. -/
theorem isLeftIdealEigenEq_one_iff (M : StructMatrix R) (y s t l : R) :
    M.IsLeftIdealEigenEq 1 y s t l ↔
      l = s * (M.α₁ + y * M.α₂) + t * (M.α₃ + y * M.α₄) ∧
        s * M.evalLeftQuad2 y + t * M.evalLeftQuad1 y = 0 := by
  rw [isLeftIdealEigenEq_iff, evalLeftQuad1_def, evalLeftQuad2_def]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination -h0, by linear_combination y * h0 - h1⟩,
    fun ⟨hl, hq⟩ ↦ ⟨by linear_combination -hl, by linear_combination -y * hl - hq⟩⟩

/-- At `(1, y)`, `IsLeftIdealEigenEq` admits a scalar `l` for all `s, t` iff
`y ∈ M.leftIdealSlopeSet`. -/
theorem forall_exists_isLeftIdealEigenEq_one_iff (M : StructMatrix R) (y : R) :
    (∀ s t : R, ∃ l : R, M.IsLeftIdealEigenEq 1 y s t l) ↔ y ∈ M.leftIdealSlopeSet := by
  simp_rw [isLeftIdealEigenEq_one_iff, exists_eq_left, mem_leftIdealSlopeSet_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 1, by simpa using h 1 0⟩, fun ⟨hq1, hq2⟩ s t ↦ ?_⟩
  rw [hq1, hq2, mul_zero, mul_zero, add_zero]

/-- The vertical line `R · e₂` is a left ideal submodule of `M.Alg` iff `α₂ = 0 ∧ α₄ = 0`. -/
theorem isLeftIdealSubmodule_spanE2_iff (M : StructMatrix R) :
    NonAssocAlgebra.IsLeftIdealSubmodule R M.spanE2 ↔ M.α₂ = 0 ∧ M.α₄ = 0 := by
  rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h2, h4⟩ a x hx ↦ ?_⟩
  · have h1 := (M.mem_spanE2_iff (M.e₁ * M.e₂)).mp (h M.e₁ M.e₂ (by simp))
    have h2 := (M.mem_spanE2_iff (M.e₂ * M.e₂)).mp (h M.e₂ M.e₂ (by simp))
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rw [M.mem_spanE2_iff] at hx ⊢; simp [hx, h2, h4]

/-- The sloped line `R · (1, y)` is a left ideal submodule of `M.Alg` iff
`y ∈ M.leftIdealSlopeSet`. -/
theorem isLeftIdealSubmodule_spanVec_iff (M : StructMatrix R) (y : R) :
    NonAssocAlgebra.IsLeftIdealSubmodule R (M.spanVec y) ↔ y ∈ M.leftIdealSlopeSet := by
  rw [NonAssocAlgebra.isLeftIdealSubmodule_iff, mem_leftIdealSlopeSet_iff,
    evalLeftQuad1_def, evalLeftQuad2_def]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ a x hx ↦ ?_⟩
  · have he₁ := (M.mem_spanVec_iff y (M.e₁ * M.mkVec 1 y)).mp (h M.e₁ (M.mkVec 1 y) (by simp))
    have he₂ := (M.mem_spanVec_iff y (M.e₂ * M.mkVec 1 y)).mp (h M.e₂ (M.mkVec 1 y) (by simp))
    simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd, mkVec_fst, mkVec_snd] at he₁ he₂
    exact ⟨by linear_combination -he₂, by linear_combination -he₁⟩
  · rw [M.mem_spanVec_iff] at hx ⊢
    simp only [mul_fst, mul_snd, hx]
    linear_combination -((a.fst * h2 + a.snd * h1) * x.fst)

end LeftIdealsCommRing

section LeftIdealsField

variable {F : Type*} [Field F]

/-- Exact description of `nontrivialLeftIdeals F M.Alg` when `α₂ = 0` and `α₄ = 0`. -/
theorem nontrivialLeftIdeals_alg_eq_of_spanE2 (M : StructMatrix F) (h2 : M.α₂ = 0) (h4 : M.α₄ = 0) :
    NonAssocAlgebra.nontrivialLeftIdeals F M.Alg =
      insert M.spanE2 (M.spanVec '' M.leftIdealSlopeSet) :=
  nontrivialSubmodules_eq_of_spanE2 M (NonAssocAlgebra.IsLeftIdealSubmodule F) M.leftIdealSlopeSet
    (M.isLeftIdealSubmodule_spanE2_iff.mpr ⟨h2, h4⟩) M.isLeftIdealSubmodule_spanVec_iff

/-- Exact description of `nontrivialLeftIdeals F M.Alg` when `¬ (α₂ = 0 ∧ α₄ = 0)`. -/
theorem nontrivialLeftIdeals_alg_eq_of_not_spanE2 (M : StructMatrix F)
    (h : ¬ (M.α₂ = 0 ∧ M.α₄ = 0)) :
    NonAssocAlgebra.nontrivialLeftIdeals F M.Alg = M.spanVec '' M.leftIdealSlopeSet :=
  nontrivialSubmodules_eq_of_not_spanE2 M (NonAssocAlgebra.IsLeftIdealSubmodule F)
    M.leftIdealSlopeSet (fun hE2 ↦ h (M.isLeftIdealSubmodule_spanE2_iff.mp hE2))
    M.isLeftIdealSubmodule_spanVec_iff

/-- Extended cardinality of `nontrivialLeftIdeals F M.Alg` when `α₂ = 0` and `α₄ = 0`. -/
theorem encard_nontrivialLeftIdeals_alg_eq_of_spanE2 (M : StructMatrix F)
    (h2 : M.α₂ = 0) (h4 : M.α₄ = 0) :
    (NonAssocAlgebra.nontrivialLeftIdeals F M.Alg).encard = M.leftIdealSlopeSet.encard + 1 := by
  rw [M.nontrivialLeftIdeals_alg_eq_of_spanE2 h2 h4,
    Set.encard_insert_of_notMem (by rintro ⟨y, _, hy⟩; exact M.spanE2_ne_spanVec y hy.symm),
    M.spanVec_injective.encard_image]

/-- Extended cardinality of `nontrivialLeftIdeals F M.Alg` when `¬ (α₂ = 0 ∧ α₄ = 0)`. -/
theorem encard_nontrivialLeftIdeals_alg_eq_of_not_spanE2 (M : StructMatrix F)
    (h : ¬ (M.α₂ = 0 ∧ M.α₄ = 0)) :
    (NonAssocAlgebra.nontrivialLeftIdeals F M.Alg).encard = M.leftIdealSlopeSet.encard := by
  rw [M.nontrivialLeftIdeals_alg_eq_of_not_spanE2 h, M.spanVec_injective.encard_image]

/-- Linear-remainder decomposition of `evalLeftQuad2` modulo `evalLeftQuad1` when `α₄ ≠ 0`. -/
theorem evalLeftQuad2_eq_div_mul_evalLeftQuad1 (M : StructMatrix F) (hα₄ : M.α₄ ≠ 0) (y : F) :
    M.evalLeftQuad2 y =
      (M.α₂ / M.α₄) * M.evalLeftQuad1 y +
        ((M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄)) / M.α₄) * y -
        (M.α₄ * M.β₁ - M.α₂ * M.β₃) / M.α₄ := by
  rw [evalLeftQuad1_def, evalLeftQuad2_def]; field_simp [hα₄]; ring

private lemma evalQuad_leftQuad1_eq (M : StructMatrix F) (y : F) :
    Polynomial.evalQuad M.α₄ (M.α₃ - M.β₄) (-M.β₃) y = M.evalLeftQuad1 y := by
  rw [Polynomial.evalQuad_apply, evalLeftQuad1_def]; ring

/-- Over a quadratically closed field, `leftIdealSlopeSet` has extended cardinality `⊤` iff all
six coefficients of the left-ideal quadratic pair vanish. -/
theorem encard_leftIdealSlopeSet_eq_top_iff_of_quadClosed (hq : IsQuadClosedField F)
    (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = ⊤ ↔
      M.α₁ - M.β₂ = 0 ∧ M.α₂ = 0 ∧ M.β₁ = 0 ∧ M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_eq_top_iff_of_quadClosed hq, neg_eq_zero, neg_eq_zero]
  exact and_six_reorder

/-- Over a quadratically closed field with `2 ≠ 0`, `leftIdealSlopeSet` has extended cardinality `0`
iff one of the six elimination conditions holds. -/
theorem encard_leftIdealSlopeSet_eq_zero_iff_of_two_ne_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) ≠ 0) (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = 0 ↔
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ = 0 ∧ M.β₃ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₂ * M.β₃ ^ 2 + M.β₃ * (M.α₁ - M.β₂) * (M.α₃ - M.β₄) -
          M.β₁ * (M.α₃ - M.β₄) ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₃ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₃ = 0 ∧
        M.α₂ * (M.α₃ - M.β₄) ^ 2 - 2 * M.α₄ * (M.α₁ - M.β₂) * (M.α₃ - M.β₄) -
          4 * M.β₁ * M.α₄ ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₃ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₃ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) ≠ 0 ∧
        M.evalLeftQuad1 ((M.α₄ * M.β₁ - M.α₂ * M.β₃) /
          (M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄))) ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₃ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₃ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₂ * M.β₃ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ = 0 ∧ M.β₃ = 0 ∧ M.α₂ = 0 ∧ M.α₁ - M.β₂ = 0 ∧ M.β₁ ≠ 0) := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_zero_iff_of_two_ne_zero hq h2,
    evalQuad_leftQuad1_eq, mul_left_mid_comm (M.α₃ - M.β₄) (M.α₁ - M.β₂) M.β₃,
    mul_left_double_comm M.α₄ (M.α₃ - M.β₄) (M.α₁ - M.β₂), mul_four_sq_comm M.α₄ M.β₁]

/-- Over a quadratically closed field with `2 ≠ 0`, `leftIdealSlopeSet` has extended cardinality `1`
iff one of the five unique-root conditions holds. -/
theorem encard_leftIdealSlopeSet_eq_one_iff_of_two_ne_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) ≠ 0) (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = 1 ↔
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₂ * M.β₃ ^ 2 + M.β₃ * (M.α₁ - M.β₂) * (M.α₃ - M.β₄) -
          M.β₁ * (M.α₃ - M.β₄) ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₃ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₃ = 0 ∧
        M.α₂ * (M.α₃ - M.β₄) ^ 2 - 2 * M.α₄ * (M.α₁ - M.β₂) * (M.α₃ - M.β₄) -
          4 * M.β₁ * M.α₄ ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₃ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₃ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) ≠ 0 ∧
        M.evalLeftQuad1 ((M.α₄ * M.β₁ - M.α₂ * M.β₃) /
          (M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄))) = 0) ∨
      (M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 ∧
        (M.α₁ - M.β₂) ^ 2 + 4 * M.α₂ * M.β₁ = 0 ∧ M.α₂ ≠ 0) ∨
      (M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 ∧ M.α₂ = 0 ∧ M.α₁ - M.β₂ ≠ 0) := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_one_iff_of_two_ne_zero hq h2,
    evalQuad_leftQuad1_eq, mul_left_mid_comm (M.α₃ - M.β₄) (M.α₁ - M.β₂) M.β₃,
    mul_left_double_comm M.α₄ (M.α₃ - M.β₄) (M.α₁ - M.β₂), mul_four_sq_comm M.α₄ M.β₁]
  exact or_five_tail_reorder

/-- Over a quadratically closed field with `2 ≠ 0`, `leftIdealSlopeSet` has extended cardinality `2`
iff one of the two distinct-root conditions holds. -/
theorem encard_leftIdealSlopeSet_eq_two_iff_of_two_ne_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) ≠ 0) (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = 2 ↔
      (M.α₄ ≠ 0 ∧ (M.α₃ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₃ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₂ * M.β₃ = 0) ∨
      (M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 ∧ M.α₂ ≠ 0 ∧
        (M.α₁ - M.β₂) ^ 2 + 4 * M.α₂ * M.β₁ ≠ 0) := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_two_iff_of_two_ne_zero hq h2]
  exact or_two_tail_reorder

/-- Over a quadratically closed field with `2 = 0`, `leftIdealSlopeSet` has extended cardinality `0`
iff one of the six characteristic-`2` elimination conditions holds. -/
theorem encard_leftIdealSlopeSet_eq_zero_iff_of_two_eq_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = 0 ↔
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ = 0 ∧ M.β₃ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₂ * M.β₃ ^ 2 + M.β₃ * (M.α₁ - M.β₂) * (M.α₃ - M.β₄) -
          M.β₁ * (M.α₃ - M.β₄) ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₃ - M.β₄ = 0 ∧
        M.α₂ ^ 2 * M.β₃ ^ 2 + M.β₃ * M.α₄ * (M.α₁ - M.β₂) ^ 2 - M.β₁ ^ 2 * M.α₄ ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) ≠ 0 ∧
        M.evalLeftQuad1 ((M.α₄ * M.β₁ - M.α₂ * M.β₃) /
          (M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄))) ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₂ * M.β₃ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ = 0 ∧ M.β₃ = 0 ∧ M.α₂ = 0 ∧ M.α₁ - M.β₂ = 0 ∧ M.β₁ ≠ 0) := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_zero_iff_of_two_eq_zero hq h2,
    evalQuad_leftQuad1_eq, mul_left_mid_comm (M.α₃ - M.β₄) (M.α₁ - M.β₂) M.β₃,
    mul_insep_mid_comm M.α₄ M.β₃ (M.α₁ - M.β₂), sq_mul_sq_comm M.α₄ M.β₁]

/-- Over a quadratically closed field with `2 = 0`, `leftIdealSlopeSet` has extended cardinality `1`
iff one of the five characteristic-`2` unique-root conditions holds. -/
theorem encard_leftIdealSlopeSet_eq_one_iff_of_two_eq_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = 1 ↔
      (M.α₄ = 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₂ * M.β₃ ^ 2 + M.β₃ * (M.α₁ - M.β₂) * (M.α₃ - M.β₄) -
          M.β₁ * (M.α₃ - M.β₄) ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₃ - M.β₄ = 0 ∧
        M.α₂ ^ 2 * M.β₃ ^ 2 + M.β₃ * M.α₄ * (M.α₁ - M.β₂) ^ 2 - M.β₁ ^ 2 * M.α₄ ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) ≠ 0 ∧
        M.evalLeftQuad1 ((M.α₄ * M.β₁ - M.α₂ * M.β₃) /
          (M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄))) = 0) ∨
      (M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 ∧ M.α₁ - M.β₂ = 0 ∧ M.α₂ ≠ 0) ∨
      (M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 ∧ M.α₂ = 0 ∧ M.α₁ - M.β₂ ≠ 0) := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_one_iff_of_two_eq_zero hq h2,
    evalQuad_leftQuad1_eq, mul_left_mid_comm (M.α₃ - M.β₄) (M.α₁ - M.β₂) M.β₃,
    mul_insep_mid_comm M.α₄ M.β₃ (M.α₁ - M.β₂), sq_mul_sq_comm M.α₄ M.β₁]
  exact or_five_tail_reorder

/-- Over a quadratically closed field with `2 = 0`, `leftIdealSlopeSet` has extended cardinality `2`
iff one of the two characteristic-`2` distinct-root conditions holds. -/
theorem encard_leftIdealSlopeSet_eq_two_iff_of_two_eq_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) :
    M.leftIdealSlopeSet.encard = 2 ↔
      (M.α₄ ≠ 0 ∧ M.α₃ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₂) - M.α₂ * (M.α₃ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₂ * M.β₃ = 0) ∨
      (M.α₃ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₃ = 0 ∧ M.α₂ ≠ 0 ∧ M.α₁ - M.β₂ ≠ 0) := by
  rw [M.leftIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_two_iff_of_two_eq_zero hq h2]
  exact or_two_tail_reorder

/-- Over any infinite field `F`, the extended cardinality of proper nonzero left ideals of `M.Alg`
lies in `{0, 1, 2, ⊤}`. -/
theorem encard_nontrivialLeftIdeals_alg_mem [Infinite F] (M : StructMatrix F) :
    (NonAssocAlgebra.nontrivialLeftIdeals F M.Alg).encard ∈ ({0, 1, 2, ⊤} : Set ℕ∞) :=
  encard_slope_or_option_mem
    (fun h ↦ (M.encard_nontrivialLeftIdeals_alg_eq_of_not_spanE2 h).trans
      (congrArg Set.encard M.leftIdealSlopeSet_eq_quadPairRootSet))
    (fun h2 h4 ↦ (M.encard_nontrivialLeftIdeals_alg_eq_of_spanE2 h2 h4).trans
      (congrArg (fun k ↦ k + 1) (congrArg Set.encard M.leftIdealSlopeSet_eq_quadPairRootSet)))

end LeftIdealsField

/-! ### Right ideals -/

section RightIdealsCommRing

variable {R : Type*} [CommRing R]

/-- First right-ideal quadratic polynomial `r₁(y) = y ^ 2 * α₄ + y * (α₂ - β₄) - β₂`. -/
def evalRightQuad1 (M : StructMatrix R) (y : R) : R :=
  y ^ 2 * M.α₄ + y * (M.α₂ - M.β₄) - M.β₂

/-- Second right-ideal quadratic polynomial `r₂(y) = y ^ 2 * α₃ + y * (α₁ - β₃) - β₁`. -/
def evalRightQuad2 (M : StructMatrix R) (y : R) : R :=
  y ^ 2 * M.α₃ + y * (M.α₁ - M.β₃) - M.β₁

/-- Solution set `{y | r₁(y) = 0 ∧ r₂(y) = 0}` of the right-ideal paired quadratic system. -/
def rightIdealSlopeSet (M : StructMatrix R) : Set R :=
  {y | M.evalRightQuad1 y = 0 ∧ M.evalRightQuad2 y = 0}

/-- Definitional unfolding of `evalRightQuad1`. -/
theorem evalRightQuad1_def (M : StructMatrix R) (y : R) :
    M.evalRightQuad1 y = y ^ 2 * M.α₄ + y * (M.α₂ - M.β₄) - M.β₂ := rfl

/-- Definitional unfolding of `evalRightQuad2`. -/
theorem evalRightQuad2_def (M : StructMatrix R) (y : R) :
    M.evalRightQuad2 y = y ^ 2 * M.α₃ + y * (M.α₁ - M.β₃) - M.β₁ := rfl

/-- Definitional unfolding of `rightIdealSlopeSet`. -/
theorem rightIdealSlopeSet_def (M : StructMatrix R) :
    M.rightIdealSlopeSet = {y | M.evalRightQuad1 y = 0 ∧ M.evalRightQuad2 y = 0} := rfl

/-- Membership characterization for `rightIdealSlopeSet`. -/
@[simp, grind =] theorem mem_rightIdealSlopeSet_iff (M : StructMatrix R) {y : R} :
    y ∈ M.rightIdealSlopeSet ↔ M.evalRightQuad1 y = 0 ∧ M.evalRightQuad2 y = 0 := Iff.rfl

/-- `rightIdealSlopeSet` equals `Polynomial.quadPairRootSet` at
`(α₄, α₂ - β₄, -β₂, α₃, α₁ - β₃, -β₁)`. -/
theorem rightIdealSlopeSet_eq_quadPairRootSet (M : StructMatrix R) :
    M.rightIdealSlopeSet =
      Polynomial.quadPairRootSet M.α₄ (M.α₂ - M.β₄) (-M.β₂) M.α₃ (M.α₁ - M.β₃) (-M.β₁) := by
  ext y
  rw [mem_rightIdealSlopeSet_iff, Polynomial.mem_quadPairRootSet_iff,
    evalRightQuad1_def, evalRightQuad2_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Coordinate bilinear eigenvalue system encoding
`(x e₁ + y e₂) * (s e₁ + t e₂) = l • (x e₁ + y e₂)` in `M.Alg`. -/
def IsRightIdealEigenEq (M : StructMatrix R) (x y s t l : R) : Prop :=
  -(x * l) + s * x * M.α₁ + x * t * M.α₂ + y * s * M.α₃ + t * y * M.α₄ = 0 ∧
    -(y * l) + s * x * M.β₁ + x * t * M.β₂ + y * s * M.β₃ + t * y * M.β₄ = 0

/-- Definitional unfolding of `IsRightIdealEigenEq`. -/
theorem isRightIdealEigenEq_def (M : StructMatrix R) (x y s t l : R) :
    M.IsRightIdealEigenEq x y s t l =
      (-(x * l) + s * x * M.α₁ + x * t * M.α₂ + y * s * M.α₃ + t * y * M.α₄ = 0 ∧
        -(y * l) + s * x * M.β₁ + x * t * M.β₂ + y * s * M.β₃ + t * y * M.β₄ = 0) := rfl

/-- Characterization of `IsRightIdealEigenEq`. -/
@[simp, grind =] theorem isRightIdealEigenEq_iff (M : StructMatrix R) (x y s t l : R) :
    M.IsRightIdealEigenEq x y s t l ↔
      -(x * l) + s * x * M.α₁ + x * t * M.α₂ + y * s * M.α₃ + t * y * M.α₄ = 0 ∧
        -(y * l) + s * x * M.β₁ + x * t * M.β₂ + y * s * M.β₃ + t * y * M.β₄ = 0 := Iff.rfl

/-- `(x e₁ + y e₂) * (s e₁ + t e₂) = l • (x e₁ + y e₂)` in `M.Alg` iff
`IsRightIdealEigenEq M x y s t l` holds. -/
theorem mkVec_mul_mkVec_eq_smul_iff_isRightIdealEigenEq (M : StructMatrix R) (x y s t l : R) :
    M.mkVec x y * M.mkVec s t = l • M.mkVec x y ↔ M.IsRightIdealEigenEq x y s t l := by
  rw [Alg.ext_iff, isRightIdealEigenEq_iff]
  simp only [mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- At `(x, y) = (0, 1)`, `IsRightIdealEigenEq` reduces to
`s * α₃ + t * α₄ = 0` and `-l + s * β₃ + t * β₄ = 0`. -/
theorem isRightIdealEigenEq_zero_one_iff (M : StructMatrix R) (s t l : R) :
    M.IsRightIdealEigenEq 0 1 s t l ↔
      s * M.α₃ + t * M.α₄ = 0 ∧ -l + s * M.β₃ + t * M.β₄ = 0 := by
  rw [isRightIdealEigenEq_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- At `(x, y) = (0, 1)`, `IsRightIdealEigenEq` admits a scalar `l` for all `s, t` iff
`α₃ = 0 ∧ α₄ = 0`. -/
theorem forall_exists_isRightIdealEigenEq_zero_one_iff (M : StructMatrix R) :
    (∀ s t : R, ∃ l : R, M.IsRightIdealEigenEq 0 1 s t l) ↔ M.α₃ = 0 ∧ M.α₄ = 0 := by
  simp_rw [isRightIdealEigenEq_zero_one_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h3, h4⟩ s t ↦ ⟨s * M.β₃ + t * M.β₄, by simp [h3, h4]⟩⟩
  rcases h 1 0 with ⟨_, h10, _⟩; rcases h 0 1 with ⟨_, h01, _⟩
  exact ⟨by linear_combination h10, by linear_combination h01⟩

/-- At `x = 1`, `IsRightIdealEigenEq` is equivalent to
`l = s * (α₁ + y * α₃) + t * (α₂ + y * α₄)` and `s * r₂(y) + t * r₁(y) = 0`. -/
theorem isRightIdealEigenEq_one_iff (M : StructMatrix R) (y s t l : R) :
    M.IsRightIdealEigenEq 1 y s t l ↔
      l = s * (M.α₁ + y * M.α₃) + t * (M.α₂ + y * M.α₄) ∧
        s * M.evalRightQuad2 y + t * M.evalRightQuad1 y = 0 := by
  rw [isRightIdealEigenEq_iff, evalRightQuad1_def, evalRightQuad2_def]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination -h0, by linear_combination y * h0 - h1⟩,
    fun ⟨hl, hq⟩ ↦ ⟨by linear_combination -hl, by linear_combination -y * hl - hq⟩⟩

/-- At `(1, y)`, `IsRightIdealEigenEq` admits a scalar `l` for all `s, t` iff
`y ∈ M.rightIdealSlopeSet`. -/
theorem forall_exists_isRightIdealEigenEq_one_iff (M : StructMatrix R) (y : R) :
    (∀ s t : R, ∃ l : R, M.IsRightIdealEigenEq 1 y s t l) ↔ y ∈ M.rightIdealSlopeSet := by
  simp_rw [isRightIdealEigenEq_one_iff, exists_eq_left, mem_rightIdealSlopeSet_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 1, by simpa using h 1 0⟩, fun ⟨hq1, hq2⟩ s t ↦ ?_⟩
  rw [hq1, hq2, mul_zero, mul_zero, add_zero]

/-- The vertical line `R · e₂` is a right ideal submodule of `M.Alg` iff `α₃ = 0 ∧ α₄ = 0`. -/
theorem isRightIdealSubmodule_spanE2_iff (M : StructMatrix R) :
    NonAssocAlgebra.IsRightIdealSubmodule R M.spanE2 ↔ M.α₃ = 0 ∧ M.α₄ = 0 := by
  rw [NonAssocAlgebra.isRightIdealSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h3, h4⟩ x hx a ↦ ?_⟩
  · have h1 := (M.mem_spanE2_iff (M.e₂ * M.e₁)).mp (h M.e₂ (by simp) M.e₁)
    have h2 := (M.mem_spanE2_iff (M.e₂ * M.e₂)).mp (h M.e₂ (by simp) M.e₂)
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rw [M.mem_spanE2_iff] at hx ⊢; simp [hx, h3, h4]

/-- The sloped line `R · (1, y)` is a right ideal submodule of `M.Alg` iff
`y ∈ M.rightIdealSlopeSet`. -/
theorem isRightIdealSubmodule_spanVec_iff (M : StructMatrix R) (y : R) :
    NonAssocAlgebra.IsRightIdealSubmodule R (M.spanVec y) ↔ y ∈ M.rightIdealSlopeSet := by
  rw [NonAssocAlgebra.isRightIdealSubmodule_iff, mem_rightIdealSlopeSet_iff,
    evalRightQuad1_def, evalRightQuad2_def]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ x hx a ↦ ?_⟩
  · have he₁ := (M.mem_spanVec_iff y (M.mkVec 1 y * M.e₁)).mp (h (M.mkVec 1 y) (by simp) M.e₁)
    have he₂ := (M.mem_spanVec_iff y (M.mkVec 1 y * M.e₂)).mp (h (M.mkVec 1 y) (by simp) M.e₂)
    simp only [mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd, mkVec_fst, mkVec_snd] at he₁ he₂
    exact ⟨by linear_combination -he₂, by linear_combination -he₁⟩
  · rw [M.mem_spanVec_iff] at hx ⊢
    simp only [mul_fst, mul_snd, hx]
    linear_combination -((a.fst * h2 + a.snd * h1) * x.fst)

end RightIdealsCommRing

section RightIdealsField

variable {F : Type*} [Field F]

/-- Exact description of `nontrivialRightIdeals F M.Alg` when `α₃ = 0` and `α₄ = 0`. -/
theorem nontrivialRightIdeals_alg_eq_of_spanE2 (M : StructMatrix F)
    (h3 : M.α₃ = 0) (h4 : M.α₄ = 0) :
    NonAssocAlgebra.nontrivialRightIdeals F M.Alg =
      insert M.spanE2 (M.spanVec '' M.rightIdealSlopeSet) :=
  nontrivialSubmodules_eq_of_spanE2 M (NonAssocAlgebra.IsRightIdealSubmodule F)
    M.rightIdealSlopeSet (M.isRightIdealSubmodule_spanE2_iff.mpr ⟨h3, h4⟩)
    M.isRightIdealSubmodule_spanVec_iff

/-- Exact description of `nontrivialRightIdeals F M.Alg` when `¬ (α₃ = 0 ∧ α₄ = 0)`. -/
theorem nontrivialRightIdeals_alg_eq_of_not_spanE2 (M : StructMatrix F)
    (h : ¬ (M.α₃ = 0 ∧ M.α₄ = 0)) :
    NonAssocAlgebra.nontrivialRightIdeals F M.Alg = M.spanVec '' M.rightIdealSlopeSet :=
  nontrivialSubmodules_eq_of_not_spanE2 M (NonAssocAlgebra.IsRightIdealSubmodule F)
    M.rightIdealSlopeSet (fun hE2 ↦ h (M.isRightIdealSubmodule_spanE2_iff.mp hE2))
    M.isRightIdealSubmodule_spanVec_iff

/-- Extended cardinality of `nontrivialRightIdeals F M.Alg` when `α₃ = 0` and `α₄ = 0`. -/
theorem encard_nontrivialRightIdeals_alg_eq_of_spanE2 (M : StructMatrix F)
    (h3 : M.α₃ = 0) (h4 : M.α₄ = 0) :
    (NonAssocAlgebra.nontrivialRightIdeals F M.Alg).encard = M.rightIdealSlopeSet.encard + 1 := by
  rw [M.nontrivialRightIdeals_alg_eq_of_spanE2 h3 h4,
    Set.encard_insert_of_notMem (by rintro ⟨y, _, hy⟩; exact M.spanE2_ne_spanVec y hy.symm),
    M.spanVec_injective.encard_image]

/-- Extended cardinality of `nontrivialRightIdeals F M.Alg` when `¬ (α₃ = 0 ∧ α₄ = 0)`. -/
theorem encard_nontrivialRightIdeals_alg_eq_of_not_spanE2 (M : StructMatrix F)
    (h : ¬ (M.α₃ = 0 ∧ M.α₄ = 0)) :
    (NonAssocAlgebra.nontrivialRightIdeals F M.Alg).encard = M.rightIdealSlopeSet.encard := by
  rw [M.nontrivialRightIdeals_alg_eq_of_not_spanE2 h, M.spanVec_injective.encard_image]

/-- Linear-remainder decomposition of `evalRightQuad2` modulo `evalRightQuad1` when `α₄ ≠ 0`. -/
theorem evalRightQuad2_eq_div_mul_evalRightQuad1 (M : StructMatrix F) (hα₄ : M.α₄ ≠ 0) (y : F) :
    M.evalRightQuad2 y =
      (M.α₃ / M.α₄) * M.evalRightQuad1 y +
        ((M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄)) / M.α₄) * y -
        (M.α₄ * M.β₁ - M.α₃ * M.β₂) / M.α₄ := by
  rw [evalRightQuad1_def, evalRightQuad2_def]; field_simp [hα₄]; ring

private lemma evalQuad_rightQuad1_eq (M : StructMatrix F) (y : F) :
    Polynomial.evalQuad M.α₄ (M.α₂ - M.β₄) (-M.β₂) y = M.evalRightQuad1 y := by
  rw [Polynomial.evalQuad_apply, evalRightQuad1_def]; ring

/-- Over a quadratically closed field, `rightIdealSlopeSet` has extended cardinality `⊤` iff all
six coefficients of the right-ideal quadratic pair vanish. -/
theorem encard_rightIdealSlopeSet_eq_top_iff_of_quadClosed (hq : IsQuadClosedField F)
    (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = ⊤ ↔
      M.α₁ - M.β₃ = 0 ∧ M.α₃ = 0 ∧ M.β₁ = 0 ∧ M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_eq_top_iff_of_quadClosed hq, neg_eq_zero, neg_eq_zero]
  exact and_six_reorder

/-- Over a quadratically closed field with `2 ≠ 0`, `rightIdealSlopeSet` has extended cardinality
`0` iff one of the six elimination conditions holds. -/
theorem encard_rightIdealSlopeSet_eq_zero_iff_of_two_ne_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) ≠ 0) (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = 0 ↔
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ = 0 ∧ M.β₂ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₃ * M.β₂ ^ 2 + M.β₂ * (M.α₁ - M.β₃) * (M.α₂ - M.β₄) -
          M.β₁ * (M.α₂ - M.β₄) ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₂ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₂ = 0 ∧
        M.α₃ * (M.α₂ - M.β₄) ^ 2 - 2 * M.α₄ * (M.α₁ - M.β₃) * (M.α₂ - M.β₄) -
          4 * M.β₁ * M.α₄ ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₂ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₂ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) ≠ 0 ∧
        M.evalRightQuad1 ((M.α₄ * M.β₁ - M.α₃ * M.β₂) /
          (M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄))) ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₂ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₂ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₃ * M.β₂ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ = 0 ∧ M.β₂ = 0 ∧ M.α₃ = 0 ∧ M.α₁ - M.β₃ = 0 ∧ M.β₁ ≠ 0) := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_zero_iff_of_two_ne_zero hq h2,
    evalQuad_rightQuad1_eq, mul_left_mid_comm (M.α₂ - M.β₄) (M.α₁ - M.β₃) M.β₂,
    mul_left_double_comm M.α₄ (M.α₂ - M.β₄) (M.α₁ - M.β₃), mul_four_sq_comm M.α₄ M.β₁]

/-- Over a quadratically closed field with `2 ≠ 0`, `rightIdealSlopeSet` has extended cardinality
`1` iff one of the five unique-root conditions holds. -/
theorem encard_rightIdealSlopeSet_eq_one_iff_of_two_ne_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) ≠ 0) (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = 1 ↔
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₃ * M.β₂ ^ 2 + M.β₂ * (M.α₁ - M.β₃) * (M.α₂ - M.β₄) -
          M.β₁ * (M.α₂ - M.β₄) ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₂ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₂ = 0 ∧
        M.α₃ * (M.α₂ - M.β₄) ^ 2 - 2 * M.α₄ * (M.α₁ - M.β₃) * (M.α₂ - M.β₄) -
          4 * M.β₁ * M.α₄ ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ (M.α₂ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₂ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) ≠ 0 ∧
        M.evalRightQuad1 ((M.α₄ * M.β₁ - M.α₃ * M.β₂) /
          (M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄))) = 0) ∨
      (M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 ∧
        (M.α₁ - M.β₃) ^ 2 + 4 * M.α₃ * M.β₁ = 0 ∧ M.α₃ ≠ 0) ∨
      (M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 ∧ M.α₃ = 0 ∧ M.α₁ - M.β₃ ≠ 0) := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_one_iff_of_two_ne_zero hq h2,
    evalQuad_rightQuad1_eq, mul_left_mid_comm (M.α₂ - M.β₄) (M.α₁ - M.β₃) M.β₂,
    mul_left_double_comm M.α₄ (M.α₂ - M.β₄) (M.α₁ - M.β₃), mul_four_sq_comm M.α₄ M.β₁]
  exact or_five_tail_reorder

/-- Over a quadratically closed field with `2 ≠ 0`, `rightIdealSlopeSet` has extended cardinality
`2` iff one of the two distinct-root conditions holds. -/
theorem encard_rightIdealSlopeSet_eq_two_iff_of_two_ne_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) ≠ 0) (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = 2 ↔
      (M.α₄ ≠ 0 ∧ (M.α₂ - M.β₄) ^ 2 + 4 * M.α₄ * M.β₂ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₃ * M.β₂ = 0) ∨
      (M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 ∧ M.α₃ ≠ 0 ∧
        (M.α₁ - M.β₃) ^ 2 + 4 * M.α₃ * M.β₁ ≠ 0) := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_two_iff_of_two_ne_zero hq h2]
  exact or_two_tail_reorder

/-- Over a quadratically closed field with `2 = 0`, `rightIdealSlopeSet` has extended cardinality
`0` iff one of the six characteristic-`2` elimination conditions holds. -/
theorem encard_rightIdealSlopeSet_eq_zero_iff_of_two_eq_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = 0 ↔
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ = 0 ∧ M.β₂ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₃ * M.β₂ ^ 2 + M.β₂ * (M.α₁ - M.β₃) * (M.α₂ - M.β₄) -
          M.β₁ * (M.α₂ - M.β₄) ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₂ - M.β₄ = 0 ∧
        M.α₃ ^ 2 * M.β₂ ^ 2 + M.β₂ * M.α₄ * (M.α₁ - M.β₃) ^ 2 - M.β₁ ^ 2 * M.α₄ ^ 2 ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) ≠ 0 ∧
        M.evalRightQuad1 ((M.α₄ * M.β₁ - M.α₃ * M.β₂) /
          (M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄))) ≠ 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₃ * M.β₂ ≠ 0) ∨
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ = 0 ∧ M.β₂ = 0 ∧ M.α₃ = 0 ∧ M.α₁ - M.β₃ = 0 ∧ M.β₁ ≠ 0) := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_zero_iff_of_two_eq_zero hq h2,
    evalQuad_rightQuad1_eq, mul_left_mid_comm (M.α₂ - M.β₄) (M.α₁ - M.β₃) M.β₂,
    mul_insep_mid_comm M.α₄ M.β₂ (M.α₁ - M.β₃), sq_mul_sq_comm M.α₄ M.β₁]

/-- Over a quadratically closed field with `2 = 0`, `rightIdealSlopeSet` has extended cardinality
`1` iff one of the five characteristic-`2` unique-root conditions holds. -/
theorem encard_rightIdealSlopeSet_eq_one_iff_of_two_eq_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = 1 ↔
      (M.α₄ = 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₃ * M.β₂ ^ 2 + M.β₂ * (M.α₁ - M.β₃) * (M.α₂ - M.β₄) -
          M.β₁ * (M.α₂ - M.β₄) ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₂ - M.β₄ = 0 ∧
        M.α₃ ^ 2 * M.β₂ ^ 2 + M.β₂ * M.α₄ * (M.α₁ - M.β₃) ^ 2 - M.β₁ ^ 2 * M.α₄ ^ 2 = 0) ∨
      (M.α₄ ≠ 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) ≠ 0 ∧
        M.evalRightQuad1 ((M.α₄ * M.β₁ - M.α₃ * M.β₂) /
          (M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄))) = 0) ∨
      (M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 ∧ M.α₁ - M.β₃ = 0 ∧ M.α₃ ≠ 0) ∨
      (M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 ∧ M.α₃ = 0 ∧ M.α₁ - M.β₃ ≠ 0) := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_one_iff_of_two_eq_zero hq h2,
    evalQuad_rightQuad1_eq, mul_left_mid_comm (M.α₂ - M.β₄) (M.α₁ - M.β₃) M.β₂,
    mul_insep_mid_comm M.α₄ M.β₂ (M.α₁ - M.β₃), sq_mul_sq_comm M.α₄ M.β₁]
  exact or_five_tail_reorder

/-- Over a quadratically closed field with `2 = 0`, `rightIdealSlopeSet` has extended cardinality
`2` iff one of the two characteristic-`2` distinct-root conditions holds. -/
theorem encard_rightIdealSlopeSet_eq_two_iff_of_two_eq_zero (hq : IsQuadClosedField F)
    (h2 : (2 : F) = 0) (M : StructMatrix F) :
    M.rightIdealSlopeSet.encard = 2 ↔
      (M.α₄ ≠ 0 ∧ M.α₂ - M.β₄ ≠ 0 ∧
        M.α₄ * (M.α₁ - M.β₃) - M.α₃ * (M.α₂ - M.β₄) = 0 ∧ M.α₄ * M.β₁ - M.α₃ * M.β₂ = 0) ∨
      (M.α₂ - M.β₄ = 0 ∧ M.α₄ = 0 ∧ M.β₂ = 0 ∧ M.α₃ ≠ 0 ∧ M.α₁ - M.β₃ ≠ 0) := by
  rw [M.rightIdealSlopeSet_eq_quadPairRootSet,
    Polynomial.encard_quadPairRootSet_neg_eq_two_iff_of_two_eq_zero hq h2]
  exact or_two_tail_reorder

/-- Over any infinite field `F`, the extended cardinality of proper nonzero right ideals of `M.Alg`
lies in `{0, 1, 2, ⊤}`. -/
theorem encard_nontrivialRightIdeals_alg_mem [Infinite F] (M : StructMatrix F) :
    (NonAssocAlgebra.nontrivialRightIdeals F M.Alg).encard ∈ ({0, 1, 2, ⊤} : Set ℕ∞) :=
  encard_slope_or_option_mem
    (fun h ↦ (M.encard_nontrivialRightIdeals_alg_eq_of_not_spanE2 h).trans
      (congrArg Set.encard M.rightIdealSlopeSet_eq_quadPairRootSet))
    (fun h3 h4 ↦ (M.encard_nontrivialRightIdeals_alg_eq_of_spanE2 h3 h4).trans
      (congrArg (fun k ↦ k + 1) (congrArg Set.encard M.rightIdealSlopeSet_eq_quadPairRootSet)))

end RightIdealsField

/-! ### Two-sided ideals and simplicity -/

section TwoSidedIdealsCommRing

variable {R : Type*} [CommRing R]

/-- Slope set of two-sided ideal lines `R · (1, y)`, equal to the intersection of the left and
right ideal slope sets. -/
def twoSidedIdealSlopeSet (M : StructMatrix R) : Set R :=
  M.leftIdealSlopeSet ∩ M.rightIdealSlopeSet

/-- Definitional unfolding of `twoSidedIdealSlopeSet`. -/
theorem twoSidedIdealSlopeSet_def (M : StructMatrix R) :
    M.twoSidedIdealSlopeSet = M.leftIdealSlopeSet ∩ M.rightIdealSlopeSet := rfl

/-- Membership characterization for `twoSidedIdealSlopeSet`. -/
@[simp, grind =] theorem mem_twoSidedIdealSlopeSet_iff (M : StructMatrix R) {y : R} :
    y ∈ M.twoSidedIdealSlopeSet ↔
      M.evalLeftQuad1 y = 0 ∧ M.evalLeftQuad2 y = 0 ∧
        M.evalRightQuad1 y = 0 ∧ M.evalRightQuad2 y = 0 := by
  simp only [twoSidedIdealSlopeSet, Set.mem_inter_iff, mem_leftIdealSlopeSet_iff,
    mem_rightIdealSlopeSet_iff, and_assoc]

/-- The vertical line `R · e₂` is a two-sided ideal submodule of `M.Alg` iff
`α₂ = 0 ∧ α₃ = 0 ∧ α₄ = 0`. -/
theorem isTwoSidedIdealSubmodule_spanE2_iff (M : StructMatrix R) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R M.spanE2 ↔ M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0 := by
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, M.isLeftIdealSubmodule_spanE2_iff,
    M.isRightIdealSubmodule_spanE2_iff]
  tauto

/-- The sloped line `R · (1, y)` is a two-sided ideal submodule of `M.Alg` iff
`y ∈ M.twoSidedIdealSlopeSet`. -/
theorem isTwoSidedIdealSubmodule_spanVec_iff (M : StructMatrix R) (y : R) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (M.spanVec y) ↔ y ∈ M.twoSidedIdealSlopeSet := by
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, M.isLeftIdealSubmodule_spanVec_iff,
    M.isRightIdealSubmodule_spanVec_iff, twoSidedIdealSlopeSet, Set.mem_inter_iff]

/-- Linear difference identity `l₁(y) - r₁(y) = y * (α₃ - α₂) - β₃ + β₂`. -/
theorem evalLeftQuad1_sub_evalRightQuad1 (M : StructMatrix R) (y : R) :
    M.evalLeftQuad1 y - M.evalRightQuad1 y = y * (M.α₃ - M.α₂) - M.β₃ + M.β₂ := by
  rw [evalLeftQuad1_def, evalRightQuad1_def]; ring

/-- Difference identity `r₂(y) - l₂(y) = y * (y * (α₃ - α₂) - β₃ + β₂)`. -/
theorem evalRightQuad2_sub_evalLeftQuad2 (M : StructMatrix R) (y : R) :
    M.evalRightQuad2 y - M.evalLeftQuad2 y = y * (y * (M.α₃ - M.α₂) - M.β₃ + M.β₂) := by
  rw [evalRightQuad2_def, evalLeftQuad2_def]; ring

/-- `y ∈ M.twoSidedIdealSlopeSet` iff `y ∈ M.leftIdealSlopeSet` and the linear difference
`y * (α₃ - α₂) - β₃ + β₂` vanishes. -/
theorem mem_twoSidedIdealSlopeSet_iff_left_and_linear_diff (M : StructMatrix R) (y : R) :
    y ∈ M.twoSidedIdealSlopeSet ↔
      y ∈ M.leftIdealSlopeSet ∧ y * (M.α₃ - M.α₂) - M.β₃ + M.β₂ = 0 := by
  rw [mem_twoSidedIdealSlopeSet_iff, mem_leftIdealSlopeSet_iff]
  have h1 := M.evalLeftQuad1_sub_evalRightQuad1 y
  have h2 := M.evalRightQuad2_sub_evalLeftQuad2 y
  exact ⟨fun ⟨hl1, hl2, hr1, _⟩ ↦ ⟨⟨hl1, hl2⟩, by linear_combination hl1 - hr1 - h1⟩,
    fun ⟨⟨hl1, hl2⟩, hd⟩ ↦ ⟨hl1, hl2, by linear_combination hl1 - h1 - hd,
      by linear_combination hl2 + h2 + y * hd⟩⟩

/-- In a commutative algebra (`α₂ = α₃` and `β₂ = β₃`), the nontrivial two-sided ideals coincide
with the nontrivial left ideals. -/
theorem nontrivialTwoSidedIdeals_alg_eq_left_of_comm (M : StructMatrix R)
    (hα : M.α₂ = M.α₃) (hβ : M.β₂ = M.β₃) :
    NonAssocAlgebra.nontrivialTwoSidedIdeals R M.Alg =
      NonAssocAlgebra.nontrivialLeftIdeals R M.Alg := by
  have hcomm := M.isCommutative_alg_iff.mpr ⟨hα, hβ⟩
  ext I
  simp only [NonAssocAlgebra.mem_nontrivialTwoSidedIdeals_iff,
    NonAssocAlgebra.mem_nontrivialLeftIdeals_iff, NonAssocAlgebra.isTwoSidedIdealSubmodule_iff]
  exact ⟨fun ⟨⟨hL, _⟩, hb, ht⟩ ↦ ⟨hL, hb, ht⟩,
    fun ⟨hL, hb, ht⟩ ↦ ⟨⟨hL, fun x hx a ↦ hcomm a x ▸ hL a x hx⟩, hb, ht⟩⟩

end TwoSidedIdealsCommRing

section TwoSidedIdealsField

variable {F : Type*} [Field F]

/-- Exact description of `nontrivialTwoSidedIdeals F M.Alg` when `α₂ = α₃ = α₄ = 0`. -/
theorem nontrivialTwoSidedIdeals_alg_eq_of_spanE2 (M : StructMatrix F)
    (h2 : M.α₂ = 0) (h3 : M.α₃ = 0) (h4 : M.α₄ = 0) :
    NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg =
      insert M.spanE2 (M.spanVec '' M.twoSidedIdealSlopeSet) :=
  nontrivialSubmodules_eq_of_spanE2 M (NonAssocAlgebra.IsTwoSidedIdealSubmodule F)
    M.twoSidedIdealSlopeSet (M.isTwoSidedIdealSubmodule_spanE2_iff.mpr ⟨h2, h3, h4⟩)
    M.isTwoSidedIdealSubmodule_spanVec_iff

/-- Exact description of `nontrivialTwoSidedIdeals F M.Alg` when `¬ (α₂ = 0 ∧ α₃ = 0 ∧ α₄ = 0)`. -/
theorem nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 (M : StructMatrix F)
    (h : ¬ (M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0)) :
    NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg = M.spanVec '' M.twoSidedIdealSlopeSet :=
  nontrivialSubmodules_eq_of_not_spanE2 M (NonAssocAlgebra.IsTwoSidedIdealSubmodule F)
    M.twoSidedIdealSlopeSet (fun hE2 ↦ h (M.isTwoSidedIdealSubmodule_spanE2_iff.mp hE2))
    M.isTwoSidedIdealSubmodule_spanVec_iff

/-- Extended cardinality of `nontrivialTwoSidedIdeals F M.Alg` when `α₂ = α₃ = α₄ = 0`. -/
theorem encard_nontrivialTwoSidedIdeals_alg_eq_of_spanE2 (M : StructMatrix F)
    (h2 : M.α₂ = 0) (h3 : M.α₃ = 0) (h4 : M.α₄ = 0) :
    (NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg).encard =
      M.twoSidedIdealSlopeSet.encard + 1 := by
  rw [M.nontrivialTwoSidedIdeals_alg_eq_of_spanE2 h2 h3 h4,
    Set.encard_insert_of_notMem (by rintro ⟨y, _, hy⟩; exact M.spanE2_ne_spanVec y hy.symm),
    M.spanVec_injective.encard_image]

/-- Extended cardinality of `nontrivialTwoSidedIdeals F M.Alg` when
`¬ (α₂ = 0 ∧ α₃ = 0 ∧ α₄ = 0)`. -/
theorem encard_nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 (M : StructMatrix F)
    (h : ¬ (M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0)) :
    (NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg).encard = M.twoSidedIdealSlopeSet.encard := by
  rw [M.nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 h, M.spanVec_injective.encard_image]

private lemma twoSidedIdealSlopeSet_eq_empty_of_eq_of_ne (M : StructMatrix F)
    (hα : M.α₂ = M.α₃) (hβ : M.β₂ ≠ M.β₃) : M.twoSidedIdealSlopeSet = ∅ := by
  ext y
  simp only [M.mem_twoSidedIdealSlopeSet_iff_left_and_linear_diff, hα, sub_self, mul_zero,
    zero_sub, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hd; exact hβ (by linear_combination hd)

/-- When `α₂ ≠ α₃`, `y ∈ M.twoSidedIdealSlopeSet` iff `y = (β₃ - β₂) / (α₃ - α₂)` and both
cleared-denominator quadratic residuals vanish. -/
theorem mem_twoSidedIdealSlopeSet_iff_of_alpha2_ne_alpha3 (M : StructMatrix F)
    (hα : M.α₂ ≠ M.α₃) (y : F) :
    y ∈ M.twoSidedIdealSlopeSet ↔
      y = (M.β₃ - M.β₂) / (M.α₃ - M.α₂) ∧
        (M.β₃ - M.β₂) ^ 2 * M.α₂ + (M.β₃ - M.β₂) * (M.α₃ - M.α₂) * (M.α₁ - M.β₂) -
            (M.α₃ - M.α₂) ^ 2 * M.β₁ = 0 ∧
        (M.β₃ - M.β₂) ^ 2 * M.α₄ + (M.β₃ - M.β₂) * (M.α₃ - M.α₂) * (M.α₃ - M.β₄) -
            (M.α₃ - M.α₂) ^ 2 * M.β₃ = 0 := by
  have hd : M.α₃ - M.α₂ ≠ 0 := sub_ne_zero.mpr hα.symm
  have hd2 : (M.α₃ - M.α₂) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hlin : y * (M.α₃ - M.α₂) - M.β₃ + M.β₂ = 0 ↔ y = (M.β₃ - M.β₂) / (M.α₃ - M.α₂) := by
    rw [eq_div_iff hd]; constructor <;> intro h <;> linear_combination h
  rw [M.mem_twoSidedIdealSlopeSet_iff_left_and_linear_diff, hlin, and_comm,
    mem_leftIdealSlopeSet_iff]
  refine and_congr_right fun hy ↦ ?_
  subst hy
  have hq1 : (M.α₃ - M.α₂) ^ 2 * M.evalLeftQuad1 ((M.β₃ - M.β₂) / (M.α₃ - M.α₂)) =
      (M.β₃ - M.β₂) ^ 2 * M.α₄ + (M.β₃ - M.β₂) * (M.α₃ - M.α₂) * (M.α₃ - M.β₄) -
        (M.α₃ - M.α₂) ^ 2 * M.β₃ := by rw [evalLeftQuad1_def]; field_simp [hd]
  have hq2 : (M.α₃ - M.α₂) ^ 2 * M.evalLeftQuad2 ((M.β₃ - M.β₂) / (M.α₃ - M.α₂)) =
      (M.β₃ - M.β₂) ^ 2 * M.α₂ + (M.β₃ - M.β₂) * (M.α₃ - M.α₂) * (M.α₁ - M.β₂) -
        (M.α₃ - M.α₂) ^ 2 * M.β₁ := by rw [evalLeftQuad2_def]; field_simp [hd]
  rw [← hq1, ← hq2, mul_eq_zero, mul_eq_zero]
  simp only [hd2, false_or, and_comm]

/-- Sharp four-case coordinate characterization of simplicity for `M.Alg` over any field `F`. -/
theorem isSimple_alg_iff (M : StructMatrix F) :
    NonAssocAlgebra.IsSimple F M.Alg ↔
      (M.β₂ ≠ M.β₃ ∧ M.α₂ = M.α₃ ∧ M.α₂ ≠ 0) ∨
      (M.β₂ ≠ M.β₃ ∧ M.α₂ = M.α₃ ∧ M.α₂ = 0 ∧ M.α₄ ≠ 0) ∨
      (M.α₂ ≠ M.α₃ ∧
        ((M.β₃ - M.β₂) ^ 2 * M.α₂ + (M.β₃ - M.β₂) * (M.α₃ - M.α₂) * (M.α₁ - M.β₂) -
            (M.α₃ - M.α₂) ^ 2 * M.β₁ ≠ 0 ∨
         (M.β₃ - M.β₂) ^ 2 * M.α₄ + (M.β₃ - M.β₂) * (M.α₃ - M.α₂) * (M.α₃ - M.β₄) -
            (M.α₃ - M.α₂) ^ 2 * M.β₃ ≠ 0)) ∨
      (M.α₂ = M.α₃ ∧ M.β₂ = M.β₃ ∧ ¬ (M.α₂ = 0 ∧ M.α₄ = 0) ∧ M.leftIdealSlopeSet = ∅) := by
  rw [NonAssocAlgebra.isSimple_iff_nontrivialTwoSidedIdeals_eq_empty M.finrank_alg]
  by_cases hα : M.α₂ = M.α₃
  · by_cases hβ : M.β₂ = M.β₃
    · rw [M.nontrivialTwoSidedIdeals_alg_eq_left_of_comm hα hβ]
      by_cases h24 : M.α₂ = 0 ∧ M.α₄ = 0
      · rw [M.nontrivialLeftIdeals_alg_eq_of_spanE2 h24.1 h24.2]
        refine iff_of_false (Set.insert_nonempty _ _).ne_empty ?_
        rintro (⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨_, _, hne, _⟩)
        exacts [hne hβ, hne hβ, hne hα, hne h24]
      · rw [M.nontrivialLeftIdeals_alg_eq_of_not_spanE2 h24, Set.image_eq_empty]
        refine ⟨fun he ↦ Or.inr (Or.inr (Or.inr ⟨hα, hβ, h24, he⟩)), ?_⟩
        rintro (⟨hne, _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨_, _, _, he⟩)
        exacts [absurd hβ hne, absurd hβ hne, absurd hα hne, he]
    · have hempty := twoSidedIdealSlopeSet_eq_empty_of_eq_of_ne M hα hβ
      by_cases h24 : M.α₂ = 0 ∧ M.α₄ = 0
      · rw [M.nontrivialTwoSidedIdeals_alg_eq_of_spanE2 h24.1 (hα.symm.trans h24.1) h24.2]
        refine iff_of_false (Set.insert_nonempty _ _).ne_empty ?_
        rintro (⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨hne, _⟩ | ⟨_, hEq, _⟩)
        exacts [hne h24.1, hne h24.2, hne hα, hβ hEq]
      · have hnot : ¬ (M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0) := fun ⟨h2, _, h4⟩ ↦ h24 ⟨h2, h4⟩
        rw [M.nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 hnot, hempty, Set.image_empty]
        refine iff_of_true rfl ?_
        by_cases h2 : M.α₂ = 0
        · exact Or.inr (Or.inl ⟨hβ, hα, h2, fun h4 ↦ h24 ⟨h2, h4⟩⟩)
        · exact Or.inl ⟨hβ, hα, h2⟩
  · have hnot : ¬ (M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0) := fun ⟨h2, h3, _⟩ ↦ hα (h2.trans h3.symm)
    rw [M.nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 hnot, Set.image_eq_empty,
      Set.eq_empty_iff_forall_notMem]
    refine ⟨fun h ↦ Or.inr (Or.inr (Or.inl ⟨hα, ?_⟩)), ?_⟩
    · have h' := h ((M.β₃ - M.β₂) / (M.α₃ - M.α₂))
      rw [M.mem_twoSidedIdealSlopeSet_iff_of_alpha2_ne_alpha3 hα] at h'
      by_contra hc; push Not at hc; exact h' ⟨rfl, hc.1, hc.2⟩
    · rintro (⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ | ⟨_, hne⟩ | ⟨hEq, _⟩) y hy
      · exact absurd hEq hα
      · exact absurd hEq hα
      · rcases (M.mem_twoSidedIdealSlopeSet_iff_of_alpha2_ne_alpha3 hα y).mp hy with ⟨_, h1, h2⟩
        rcases hne with hne | hne; exacts [hne h1, hne h2]
      · exact absurd hEq hα

/-- Over any field `F`, every two-dimensional structure-constants algebra with nonzero
multiplication has `0`, `1`, or `2` proper nonzero two-sided ideals. -/
theorem encard_nontrivialTwoSidedIdeals_alg_mem_of_isNonZeroMul (M : StructMatrix F)
    (h : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    (NonAssocAlgebra.nontrivialTwoSidedIdeals F M.Alg).encard ∈ ({0, 1, 2} : Set ℕ∞) := by
  apply mem_zero_one_two_of_le_two
  by_cases hα : M.α₂ = M.α₃
  · by_cases hβ : M.β₂ = M.β₃
    · rw [M.nontrivialTwoSidedIdeals_alg_eq_left_of_comm hα hβ]
      by_cases h24 : M.α₂ = 0 ∧ M.α₄ = 0
      · rcases h24 with ⟨h2, h4⟩
        rw [M.encard_nontrivialLeftIdeals_alg_eq_of_spanE2 h2 h4,
          M.leftIdealSlopeSet_eq_quadPairRootSet, h2, h4]
        have h3 : M.α₃ = 0 := hα.symm.trans h2
        have hall : ¬ (M.α₃ - M.β₄ = 0 ∧ -M.β₃ = 0 ∧ M.α₁ - M.β₂ = 0 ∧ -M.β₁ = 0) := by
          rintro ⟨h34, hb3, h12, hb1⟩
          have hb3' : M.β₃ = 0 := neg_eq_zero.mp hb3
          have hb2' : M.β₂ = 0 := hβ.trans hb3'
          have hb4' : M.β₄ = 0 := by linear_combination h3 - h34
          have ha1' : M.α₁ = 0 := by linear_combination h12 + hb2'
          have hb1' : M.β₁ = 0 := neg_eq_zero.mp hb1
          have hnz := M.isNonZeroMul_alg_iff.mp h
          simp [ha1', h2, h3, h4, hb1', hb2', hb3', hb4'] at hnz
        exact add_le_add_left (encard_quadPairRootSet_zero_zero_le_one hall) 1
      · rw [M.encard_nontrivialLeftIdeals_alg_eq_of_not_spanE2 h24,
          M.leftIdealSlopeSet_eq_quadPairRootSet]
        exact Polynomial.encard_quadPairRootSet_le_two_of_not_all_zero
          fun ⟨h4, _, _, h2, _, _⟩ ↦ h24 ⟨h2, h4⟩
    · have hempty := twoSidedIdealSlopeSet_eq_empty_of_eq_of_ne M hα hβ
      by_cases h234 : M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0
      · rw [M.encard_nontrivialTwoSidedIdeals_alg_eq_of_spanE2 h234.1 h234.2.1 h234.2.2, hempty]
        simp
      · rw [M.encard_nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 h234, hempty]; simp
  · have hnot : ¬ (M.α₂ = 0 ∧ M.α₃ = 0 ∧ M.α₄ = 0) := fun ⟨h2, h3, _⟩ ↦ hα (h2.trans h3.symm)
    rw [M.encard_nontrivialTwoSidedIdeals_alg_eq_of_not_spanE2 hnot]
    have hsub : M.twoSidedIdealSlopeSet ⊆ {(M.β₃ - M.β₂) / (M.α₃ - M.α₂)} := fun y hy ↦
      Set.mem_singleton_iff.mpr ((M.mem_twoSidedIdealSlopeSet_iff_of_alpha2_ne_alpha3 hα y).mp hy).1
    exact ((Set.encard_le_encard hsub).trans (by simp)).trans (by decide : (1 : ℕ∞) ≤ 2)

end TwoSidedIdealsField

/-! ### Left quasiunits coordinate system -/

section LeftQuasiunits

variable {R : Type*} [CommRing R]

/-- First left-quasiunit residual (`s * x` coefficient of the first coordinate defect). -/
def seqRes1 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -x₀ * M.α₁ ^ 2 - y₀ * M.α₃ * M.α₁ + M.α₁ - x₀ * M.α₃ * M.β₁ + y₀ * M.α₄ * M.β₁ -
    y₀ * M.α₂ * M.β₃ - y₀ * M.α₃ * M.β₃

/-- Second left-quasiunit residual (`t * x` coefficient of the first coordinate defect). -/
def seqRes2 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -x₀ * M.α₁ * M.α₂ - y₀ * M.β₄ * M.α₂ + M.α₂ - y₀ * M.α₁ * M.α₄ - x₀ * M.α₄ * M.β₁ +
    y₀ * M.α₄ * M.β₂ - y₀ * M.α₄ * M.β₃

/-- Third left-quasiunit residual (`s * y` coefficient of the first coordinate defect). -/
def seqRes3 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -x₀ * M.α₁ * M.α₂ + x₀ * M.β₃ * M.α₂ + M.α₃ - y₀ * M.α₁ * M.α₄ - x₀ * M.α₄ * M.β₁ -
    x₀ * M.α₃ * M.β₂ - y₀ * M.α₃ * M.β₄

/-- Fourth left-quasiunit residual (`t * y` coefficient of the first coordinate defect). -/
def seqRes4 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -x₀ * M.α₂ ^ 2 - x₀ * M.α₃ * M.α₂ - y₀ * M.α₄ * M.α₂ + x₀ * M.β₄ * M.α₂ + x₀ * M.α₁ * M.α₄ +
    M.α₄ - 2 * x₀ * M.α₄ * M.β₂ - y₀ * M.α₄ * M.β₄

/-- Fifth left-quasiunit residual (`s * x` coefficient of the second coordinate defect). -/
def seqRes5 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -y₀ * M.β₃ ^ 2 + y₀ * M.α₁ * M.β₃ - x₀ * M.β₁ * M.β₃ - y₀ * M.β₂ * M.β₃ - x₀ * M.α₁ * M.β₁ -
    2 * y₀ * M.α₃ * M.β₁ + M.β₁ + y₀ * M.β₁ * M.β₄

/-- Sixth left-quasiunit residual (`t * x` coefficient of the second coordinate defect). -/
def seqRes6 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -y₀ * M.α₄ * M.β₁ - x₀ * M.β₄ * M.β₁ - x₀ * M.α₁ * M.β₂ - y₀ * M.α₃ * M.β₂ + M.β₂ +
    y₀ * M.α₂ * M.β₃ - y₀ * M.β₃ * M.β₄

/-- Seventh left-quasiunit residual (`s * y` coefficient of the second coordinate defect). -/
def seqRes7 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -x₀ * M.α₂ * M.β₁ + x₀ * M.α₃ * M.β₁ - y₀ * M.α₄ * M.β₁ - x₀ * M.β₄ * M.β₁ -
    x₀ * M.α₁ * M.β₃ + M.β₃ - y₀ * M.β₃ * M.β₄

/-- Eighth left-quasiunit residual (`t * y` coefficient of the second coordinate defect). -/
def seqRes8 (M : StructMatrix R) (x₀ y₀ : R) : R :=
  -y₀ * M.β₄ ^ 2 - x₀ * M.β₂ * M.β₄ + M.β₄ + x₀ * M.α₄ * M.β₁ - x₀ * M.α₂ * M.β₂ -
    y₀ * M.α₄ * M.β₂ - x₀ * M.α₂ * M.β₃

/-- Definitional unfolding of `seqRes1`. -/
theorem seqRes1_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes1 x₀ y₀ = -x₀ * M.α₁ ^ 2 - y₀ * M.α₃ * M.α₁ + M.α₁ - x₀ * M.α₃ * M.β₁ +
      y₀ * M.α₄ * M.β₁ - y₀ * M.α₂ * M.β₃ - y₀ * M.α₃ * M.β₃ := rfl

/-- Definitional unfolding of `seqRes2`. -/
theorem seqRes2_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes2 x₀ y₀ = -x₀ * M.α₁ * M.α₂ - y₀ * M.β₄ * M.α₂ + M.α₂ - y₀ * M.α₁ * M.α₄ -
      x₀ * M.α₄ * M.β₁ + y₀ * M.α₄ * M.β₂ - y₀ * M.α₄ * M.β₃ := rfl

/-- Definitional unfolding of `seqRes3`. -/
theorem seqRes3_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes3 x₀ y₀ = -x₀ * M.α₁ * M.α₂ + x₀ * M.β₃ * M.α₂ + M.α₃ - y₀ * M.α₁ * M.α₄ -
      x₀ * M.α₄ * M.β₁ - x₀ * M.α₃ * M.β₂ - y₀ * M.α₃ * M.β₄ := rfl

/-- Definitional unfolding of `seqRes4`. -/
theorem seqRes4_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes4 x₀ y₀ = -x₀ * M.α₂ ^ 2 - x₀ * M.α₃ * M.α₂ - y₀ * M.α₄ * M.α₂ + x₀ * M.β₄ * M.α₂ +
      x₀ * M.α₁ * M.α₄ + M.α₄ - 2 * x₀ * M.α₄ * M.β₂ - y₀ * M.α₄ * M.β₄ := rfl

/-- Definitional unfolding of `seqRes5`. -/
theorem seqRes5_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes5 x₀ y₀ = -y₀ * M.β₃ ^ 2 + y₀ * M.α₁ * M.β₃ - x₀ * M.β₁ * M.β₃ - y₀ * M.β₂ * M.β₃ -
      x₀ * M.α₁ * M.β₁ - 2 * y₀ * M.α₃ * M.β₁ + M.β₁ + y₀ * M.β₁ * M.β₄ := rfl

/-- Definitional unfolding of `seqRes6`. -/
theorem seqRes6_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes6 x₀ y₀ = -y₀ * M.α₄ * M.β₁ - x₀ * M.β₄ * M.β₁ - x₀ * M.α₁ * M.β₂ -
      y₀ * M.α₃ * M.β₂ + M.β₂ + y₀ * M.α₂ * M.β₃ - y₀ * M.β₃ * M.β₄ := rfl

/-- Definitional unfolding of `seqRes7`. -/
theorem seqRes7_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes7 x₀ y₀ = -x₀ * M.α₂ * M.β₁ + x₀ * M.α₃ * M.β₁ - y₀ * M.α₄ * M.β₁ -
      x₀ * M.β₄ * M.β₁ - x₀ * M.α₁ * M.β₃ + M.β₃ - y₀ * M.β₃ * M.β₄ := rfl

/-- Definitional unfolding of `seqRes8`. -/
theorem seqRes8_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.seqRes8 x₀ y₀ = -y₀ * M.β₄ ^ 2 - x₀ * M.β₂ * M.β₄ + M.β₄ + x₀ * M.α₄ * M.β₁ -
      x₀ * M.α₂ * M.β₂ - y₀ * M.α₄ * M.β₂ - x₀ * M.α₂ * M.β₃ := rfl

/-- Coordinate system characterizing when `x₀ • e₁ + y₀ • e₂` is a left quasiunit of `M.Alg`. -/
def IsLeftQuasiunitCoords (M : StructMatrix R) (x₀ y₀ : R) : Prop :=
  M.seqRes1 x₀ y₀ = 0 ∧ M.seqRes2 x₀ y₀ = 0 ∧ M.seqRes3 x₀ y₀ = 0 ∧ M.seqRes4 x₀ y₀ = 0 ∧
    M.seqRes5 x₀ y₀ = 0 ∧ M.seqRes6 x₀ y₀ = 0 ∧ M.seqRes7 x₀ y₀ = 0 ∧ M.seqRes8 x₀ y₀ = 0

/-- Definitional unfolding of `IsLeftQuasiunitCoords`. -/
theorem isLeftQuasiunitCoords_def (M : StructMatrix R) (x₀ y₀ : R) :
    M.IsLeftQuasiunitCoords x₀ y₀ =
      (M.seqRes1 x₀ y₀ = 0 ∧ M.seqRes2 x₀ y₀ = 0 ∧ M.seqRes3 x₀ y₀ = 0 ∧ M.seqRes4 x₀ y₀ = 0 ∧
        M.seqRes5 x₀ y₀ = 0 ∧ M.seqRes6 x₀ y₀ = 0 ∧ M.seqRes7 x₀ y₀ = 0 ∧ M.seqRes8 x₀ y₀ = 0) :=
  rfl

/-- Characterization of `IsLeftQuasiunitCoords`. -/
@[simp, grind =] theorem isLeftQuasiunitCoords_iff (M : StructMatrix R) (x₀ y₀ : R) :
    M.IsLeftQuasiunitCoords x₀ y₀ ↔
      M.seqRes1 x₀ y₀ = 0 ∧ M.seqRes2 x₀ y₀ = 0 ∧ M.seqRes3 x₀ y₀ = 0 ∧ M.seqRes4 x₀ y₀ = 0 ∧
        M.seqRes5 x₀ y₀ = 0 ∧ M.seqRes6 x₀ y₀ = 0 ∧ M.seqRes7 x₀ y₀ = 0 ∧ M.seqRes8 x₀ y₀ = 0 :=
  Iff.rfl

/-- First coordinate of the left-quasiunit defect `e_q * (u * v) - ((e_q * u) * v + u * (e_q * v) -
u * v)` expanded in the bilinear monomials `(s * x, t * x, s * y, t * y)`. -/
theorem leftQuasiunitDefect_fst (M : StructMatrix R) (x₀ y₀ x y s t : R) :
    (M.mkVec x₀ y₀ * (M.mkVec x y * M.mkVec s t) -
      ((M.mkVec x₀ y₀ * M.mkVec x y) * M.mkVec s t +
        M.mkVec x y * (M.mkVec x₀ y₀ * M.mkVec s t) -
        M.mkVec x y * M.mkVec s t)).fst =
      s * x * M.seqRes1 x₀ y₀ + t * x * M.seqRes2 x₀ y₀ +
        s * y * M.seqRes3 x₀ y₀ + t * y * M.seqRes4 x₀ y₀ := by
  simp only [sub_fst, add_fst, mul_fst, mul_snd, mkVec_fst, mkVec_snd,
    seqRes1_def, seqRes2_def, seqRes3_def, seqRes4_def]
  ring

/-- Second coordinate of the left-quasiunit defect `e_q * (u * v) - ((e_q * u) * v + u * (e_q * v) -
u * v)` expanded in the bilinear monomials `(s * x, t * x, s * y, t * y)`. -/
theorem leftQuasiunitDefect_snd (M : StructMatrix R) (x₀ y₀ x y s t : R) :
    (M.mkVec x₀ y₀ * (M.mkVec x y * M.mkVec s t) -
      ((M.mkVec x₀ y₀ * M.mkVec x y) * M.mkVec s t +
        M.mkVec x y * (M.mkVec x₀ y₀ * M.mkVec s t) -
        M.mkVec x y * M.mkVec s t)).snd =
      s * x * M.seqRes5 x₀ y₀ + t * x * M.seqRes6 x₀ y₀ +
        s * y * M.seqRes7 x₀ y₀ + t * y * M.seqRes8 x₀ y₀ := by
  simp only [sub_snd, add_snd, mul_fst, mul_snd, mkVec_fst, mkVec_snd,
    seqRes5_def, seqRes6_def, seqRes7_def, seqRes8_def]
  ring

/-- Universal vanishing of the two bilinear defect forms is equivalent to
`IsLeftQuasiunitCoords`. -/
theorem forall_bilinear_seqRes_eq_zero_iff_isLeftQuasiunitCoords (M : StructMatrix R) (x₀ y₀ : R) :
    (∀ x y s t : R,
      s * x * M.seqRes1 x₀ y₀ + t * x * M.seqRes2 x₀ y₀ +
          s * y * M.seqRes3 x₀ y₀ + t * y * M.seqRes4 x₀ y₀ = 0 ∧
        s * x * M.seqRes5 x₀ y₀ + t * x * M.seqRes6 x₀ y₀ +
          s * y * M.seqRes7 x₀ y₀ + t * y * M.seqRes8 x₀ y₀ = 0) ↔
      M.IsLeftQuasiunitCoords x₀ y₀ := by
  rw [isLeftQuasiunitCoords_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ x y s t ↦ ?_⟩
  · rcases h 1 0 1 0 with ⟨c1, c5⟩; rcases h 1 0 0 1 with ⟨c2, c6⟩
    rcases h 0 1 1 0 with ⟨c3, c7⟩; rcases h 0 1 0 1 with ⟨c4, c8⟩
    exact ⟨by simpa using c1, by simpa using c2, by simpa using c3, by simpa using c4,
      by simpa using c5, by simpa using c6, by simpa using c7, by simpa using c8⟩
  · simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- `M.mkVec x₀ y₀` is a left quasiunit of `M.Alg` iff `M.IsLeftQuasiunitCoords x₀ y₀` holds. -/
theorem isLeftQuasiunit_mkVec_iff (M : StructMatrix R) (x₀ y₀ : R) :
    NonAssocAlgebra.IsLeftQuasiunit (M.mkVec x₀ y₀) ↔ M.IsLeftQuasiunitCoords x₀ y₀ := by
  rw [NonAssocAlgebra.isLeftQuasiunit_iff,
    ← M.forall_bilinear_seqRes_eq_zero_iff_isLeftQuasiunitCoords]
  refine ⟨fun h x y s t ↦ ?_, fun h u v ↦ ?_⟩
  · have hd := sub_eq_zero.mpr (h (M.mkVec x y) (M.mkVec s t))
    exact ⟨(M.leftQuasiunitDefect_fst x₀ y₀ x y s t).symm.trans (by rw [hd]; rfl),
      (M.leftQuasiunitDefect_snd x₀ y₀ x y s t).symm.trans (by rw [hd]; rfl)⟩
  · rcases h u.fst u.snd v.fst v.snd with ⟨h0, h1⟩
    apply sub_eq_zero.mp
    ext
    · exact (M.leftQuasiunitDefect_fst x₀ y₀ u.fst u.snd v.fst v.snd).trans h0
    · exact (M.leftQuasiunitDefect_snd x₀ y₀ u.fst u.snd v.fst v.snd).trans h1

end LeftQuasiunits

/-! ### Non-vacuity and non-tautology witnesses on `ℚ` -/

section Witnesses

/-- Positive witness for `IsLeftIdealEigenEq` on `ℚ`. -/
theorem isLeftIdealEigenEq_rat_witness :
    (StructMatrix.mk (1 : ℚ) 0 0 0 0 0 0 0).IsLeftIdealEigenEq 1 0 1 0 1 := by
  rw [isLeftIdealEigenEq_iff]; norm_num

/-- Negative witness for `IsLeftIdealEigenEq` on `ℚ`. -/
theorem not_isLeftIdealEigenEq_rat_witness :
    ¬ (StructMatrix.mk (1 : ℚ) 0 0 0 0 0 0 0).IsLeftIdealEigenEq 1 0 1 0 0 := by
  rw [isLeftIdealEigenEq_iff]; norm_num

/-- Positive witness for `IsRightIdealEigenEq` on `ℚ`. -/
theorem isRightIdealEigenEq_rat_witness :
    (StructMatrix.mk (1 : ℚ) 0 0 0 0 0 0 0).IsRightIdealEigenEq 1 0 1 0 1 := by
  rw [isRightIdealEigenEq_iff]; norm_num

/-- Negative witness for `IsRightIdealEigenEq` on `ℚ`. -/
theorem not_isRightIdealEigenEq_rat_witness :
    ¬ (StructMatrix.mk (1 : ℚ) 0 0 0 0 0 0 0).IsRightIdealEigenEq 1 0 1 0 0 := by
  rw [isRightIdealEigenEq_iff]; norm_num

/-- Positive witness for `IsLeftQuasiunitCoords` on `ℚ`. -/
theorem isLeftQuasiunitCoords_rat_witness :
    (StructMatrix.mk (1 : ℚ) 0 0 0 0 0 0 0).IsLeftQuasiunitCoords 1 0 := by
  rw [isLeftQuasiunitCoords_iff, seqRes1_def, seqRes2_def, seqRes3_def, seqRes4_def,
    seqRes5_def, seqRes6_def, seqRes7_def, seqRes8_def]
  norm_num

/-- Negative witness for `IsLeftQuasiunitCoords` on `ℚ`. -/
theorem not_isLeftQuasiunitCoords_rat_witness :
    ¬ (StructMatrix.mk (1 : ℚ) 0 0 0 0 0 0 0).IsLeftQuasiunitCoords 0 0 := by
  rw [isLeftQuasiunitCoords_iff, seqRes1_def]; norm_num

end Witnesses

end StructMatrix

/-! ### Abstract two-dimensional algebra ideal-cardinality spectra -/

section AbstractTwoDim

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Over any infinite field `F`, every two-dimensional non-associative `F`-algebra has `0`, `1`,
`2`, or infinitely many (`⊤`) proper nonzero left ideals. -/
theorem encard_nontrivialLeftIdeals_mem_of_finrank_eq_two [Infinite F]
    (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nontrivialLeftIdeals F A).encard ∈ ({0, 1, 2, ⊤} : Set ℕ∞) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  rw [NonAssocAlgebra.encard_nontrivialLeftIdeals_congr e]
  exact M.encard_nontrivialLeftIdeals_alg_mem

/-- Over any infinite field `F`, every two-dimensional non-associative `F`-algebra has `0`, `1`,
`2`, or infinitely many (`⊤`) proper nonzero right ideals. -/
theorem encard_nontrivialRightIdeals_mem_of_finrank_eq_two [Infinite F]
    (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nontrivialRightIdeals F A).encard ∈ ({0, 1, 2, ⊤} : Set ℕ∞) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  rw [NonAssocAlgebra.encard_nontrivialRightIdeals_congr e]
  exact M.encard_nontrivialRightIdeals_alg_mem

/-- Over any field `F`, every two-dimensional non-associative `F`-algebra with nonzero
multiplication has `0`, `1`, or `2` proper nonzero two-sided ideals. -/
theorem encard_nontrivialTwoSidedIdeals_mem_of_finrank_eq_two
    (hdim : Module.finrank F A = 2) (h : NonAssocAlgebra.IsNonZeroMul A) :
    (NonAssocAlgebra.nontrivialTwoSidedIdeals F A).encard ∈ ({0, 1, 2} : Set ℕ∞) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  rw [NonAssocAlgebra.encard_nontrivialTwoSidedIdeals_congr e]
  exact M.encard_nontrivialTwoSidedIdeals_alg_mem_of_isNonZeroMul
    ((NonAssocAlgebra.isNonZeroMul_congr e).mp h)

end AbstractTwoDim

end TwoDimAlgebra
