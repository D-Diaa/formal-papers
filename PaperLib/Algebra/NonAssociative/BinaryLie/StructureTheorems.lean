module

public import PaperLib.Algebra.NonAssoc.BinaryLie.ImagOctMalcev
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.Algebra.NonAssociative.BinaryLie.ModuleWeights
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Structure Theorems for Finite-Dimensional Binary Lie Algebras and Superalgebras

Structure theory and hypothesis-sharpness witnesses for finite-dimensional binary Lie algebras,
binary Lie modules, and simple binary Lie superalgebras in characteristic zero:

1. **Unconditional base cases, sharpness counterexamples, and Grishkov's structure theorems for
   solvable binary Lie algebras (under standard Lean axioms)**:
   - *Abelian base case (`AbelianAlg K`)*: over any field `K`, `AbelianAlg K` is a nontrivial
     finite-dimensional (`finrank = 1`) solvable binary Lie algebra possessing a solvable normal
     series, whose derived subalgebra is `⊥` (acting nilpotently on every module) and whose trivial
     `1`-dimensional module is irreducible (`abelianAlg_isBinaryLieAlgebra`,
     `abelianAlg_isSolvable`, `abelianAlg_hasSolvableNormalSeries`,
     `abelianAlg_derived_act_isNilpotent`).
   - *Sharpness of `[IsAlgClosed K]` (`planarRotAct`)*: over `ℝ` (characteristic zero, not
     algebraically closed), the `90°` planar rotation action of `AbelianAlg ℝ` on `ℝ × ℝ` is an
     irreducible finite-dimensional binary Lie module over a solvable binary Lie algebra with a
     solvable normal series whose dimension is `2 ≠ 1`
     (`exists_irreducibleModule_finrank_eq_two_real`), showing `[IsAlgClosed K]` cannot be omitted
     from Grishkov's Lie-type theorem.
   - *Sharpness of `Nontrivial ↥(ℬ 1)` (`not_isSolvable_even_purelyEven_imagOctMalcev`)*: over any
     characteristic-zero field `K` (including algebraically closed fields), the purely even
     superalgebra `purelyEvenGrading K (ImagOctMalcev K)` is finite-dimensional (`finrank = 7`),
     simple, and non-Lie, yet its even part is not solvable, showing `Nontrivial ↥(ℬ 1)` cannot be
     omitted from the Grishkov--Rasskazova--Shestakov theorem.
   - *Grishkov's Lie-type irreducible module theorem (`grishkov_irreducible_finrank_eq_one`)*
     (`[Grishkov 1977, Theorem 3]`): every irreducible finite-dimensional binary Lie module over a
     finite-dimensional solvable binary Lie algebra admitting a solvable normal series is
     `1`-dimensional, proved unconditionally in
     `PaperLib.Algebra.NonAssociative.BinaryLie.ModuleWeights`.
   - *Grishkov's Abelian Ideal Theorem (`grishkov_exists_nonzero_abelian_ideal`)*
     (`[Grishkov 1988, Theorem 1]`): every nontrivial finite-dimensional solvable binary Lie
     algebra over an algebraically closed field of characteristic zero contains a nonzero abelian
     two-sided ideal, proved unconditionally under standard Lean axioms.
   - *Unconditional solvable structure corollaries*:
     - `hasSolvableNormalSeries_of_isSolvable`: every finite-dimensional solvable binary Lie
       algebra admits a solvable normal series.
     - `grishkov_derived_mul_isNilpotent` (`[Grishkov 1980, Theorem A]`): elements of `L²` act
       nilpotently on every finite-dimensional binary Lie module over `L`.
     - `finrank_eq_one_of_isIrreducibleModule`: every irreducible finite-dimensional binary Lie
       module over a finite-dimensional solvable binary Lie algebra is `1`-dimensional.
2. **Canonical external structure megatheorems for simple binary Lie algebras and superalgebras**
   over an algebraically closed field `K` of characteristic zero:
   - `grishkov_rasskazova_shestakov_even_isSolvable`
     (`[Grishkov--Rasskazova--Shestakov 2024, Theorem 1]`): the even part of any finite-dimensional
     simple non-Lie binary Lie superalgebra with nontrivial odd part is solvable.
   - `grishkov_filippov_simple_purelyEven` (`[Grishkov 1980, Theorem B]` + `[Filippov 1976]`):
     every purely even finite-dimensional simple binary Lie superalgebra is either a Lie
     superalgebra or isomorphic to `purelyEvenGrading K (ImagOctMalcev K)`.
3. **Downstream megatheorem corollary (`@[megatheorem_corollary]`)**:
   - `grishkov_filippov_even_simple`: classification of arbitrary finite-dimensional simple binary
     Lie superalgebras `(B, ℬ)` with `Subsingleton ↥(ℬ 1)` via `SuperAlgEquiv.ofSubsingletonOdd`.

## Main declarations

- `PaperLib.BinaryLie.abelianAlg_isBinaryLieAlgebra`, `PaperLib.BinaryLie.abelianAlg_isSolvable`,
  `PaperLib.BinaryLie.abelianAlg_hasSolvableNormalSeries`,
  `PaperLib.BinaryLie.abelianAlg_derived_act_isNilpotent`
- `PaperLib.BinaryLie.planarRotAct`, `PaperLib.BinaryLie.isBinaryLieModule_planarRotAct`,
  `PaperLib.BinaryLie.isIrreducibleModule_planarRotAct`,
  `PaperLib.BinaryLie.exists_irreducibleModule_finrank_eq_two_real`
- `PaperLib.BinaryLie.not_isSolvable_even_purelyEven_imagOctMalcev`
- `PaperLib.BinaryLie.grishkov_irreducible_finrank_eq_one`
- `PaperLib.BinaryLie.grishkov_exists_nonzero_abelian_ideal`,
  `PaperLib.BinaryLie.grishkov_rasskazova_shestakov_even_isSolvable`,
  `PaperLib.BinaryLie.grishkov_filippov_simple_purelyEven`
- `PaperLib.BinaryLie.hasSolvableNormalSeries_of_isSolvable`,
  `PaperLib.BinaryLie.grishkov_derived_mul_isNilpotent`,
  `PaperLib.BinaryLie.finrank_eq_one_of_isIrreducibleModule`,
  `PaperLib.BinaryLie.grishkov_filippov_even_simple`
-/

public section

open BinaryLie Superalgebra

namespace PaperLib.BinaryLie

/-! ### 1. Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms) -/

/-- Over any commutative ring `R`, `AbelianAlg R` is a binary Lie algebra. -/
instance abelianAlg_isBinaryLieAlgebra (R : Type*) [CommRing R] :
    IsBinaryLieAlgebra (AbelianAlg R) where
  mul_skew _ _ := by change (0 : AbelianAlg R) = -(0 : AbelianAlg R); simp
  sbl_eq_zero _ _ _ _ := by
    simp only [sblExpr_apply, koszulSign_zero_left, one_smul]
    change (0 : AbelianAlg R) - 0 + (0 + 0 - 0) + (0 - 0 - 0) = 0
    simp

/-- `FiniteDimensional` instance on `AbelianAlg K` over any field `K`. -/
instance abelianAlg_finiteDimensional (K : Type*) [Field K] :
    FiniteDimensional K (AbelianAlg K) :=
  inferInstanceAs (FiniteDimensional K K)

/-- Over any commutative ring `R`, the first derived submodule of `AbelianAlg R` is `⊥`. -/
theorem abelianAlg_derived_eq_bot (R : Type*) [CommRing R] :
    mulSubmodule (⊤ : Submodule R (AbelianAlg R)) ⊤ = ⊥ := by
  rw [eq_bot_iff, mulSubmodule_le_iff]
  intro _ _ _ _
  rw [Submodule.mem_bot]
  rfl

/-- Over any commutative ring `R`, `AbelianAlg R` is solvable (of derived length at most `1`). -/
theorem abelianAlg_isSolvable (R : Type*) [CommRing R] : IsSolvable R (AbelianAlg R) :=
  ⟨1, by rw [derivedSeries_succ, derivedSeries_zero, abelianAlg_derived_eq_bot]⟩

/-- Over any commutative ring `R`, `AbelianAlg R` admits a solvable normal series `{⊥, ⊤}` of
length `1`. -/
theorem abelianAlg_hasSolvableNormalSeries (R : Type*) [CommRing R] :
    HasSolvableNormalSeries R (AbelianAlg R) :=
  ⟨1, ![⊥, ⊤], rfl, rfl,
    fun k ↦ by fin_cases k; exacts [isTwoSidedIdeal_bot R, isTwoSidedIdeal_top R],
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun k ↦ by
      fin_cases k
      exact (abelianAlg_derived_eq_bot R).le⟩

/-- Base case for `grishkov_derived_mul_isNilpotent`: for any module action of `AbelianAlg R` on
`V`, every element of the derived subalgebra `(AbelianAlg R)²` acts nilpotently on `V`. -/
theorem abelianAlg_derived_act_isNilpotent {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (act : AbelianAlg R →ₗ[R] V →ₗ[R] V) :
    ∀ x ∈ mulSubmodule (⊤ : Submodule R (AbelianAlg R)) ⊤, IsNilpotent (act x) := by
  intro x hx
  rw [abelianAlg_derived_eq_bot, Submodule.mem_bot] at hx
  subst hx
  exact ⟨1, by simp⟩

/-- Underlying `R`-linear equivalence `AbelianAlg R ≃ₗ[R] R`. -/
@[expose] def abelianAlgLinearEquiv (R : Type*) [CommRing R] : AbelianAlg R ≃ₗ[R] R :=
  LinearEquiv.refl R R

/-- The `90°` planar rotation `ℝ`-bilinear action of `AbelianAlg ℝ` on `ℝ × ℝ` given by
`a ↦ ((x, y) ↦ (-a • y, a • x))`. -/
@[expose]
noncomputable def planarRotAct : AbelianAlg ℝ →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.mk₂ ℝ (fun (a : ℝ) (v : ℝ × ℝ) ↦ (-a * v.2, a * v.1))
    (fun a₁ a₂ v ↦ by ext <;> dsimp <;> ring)
    (fun c a v ↦ by ext <;> dsimp <;> ring)
    (fun a v₁ v₂ ↦ by ext <;> dsimp <;> ring)
    (fun c a v ↦ by ext <;> dsimp <;> ring)).comp (abelianAlgLinearEquiv ℝ).toLinearMap

@[simp] theorem planarRotAct_apply (a : AbelianAlg ℝ) (v : ℝ × ℝ) :
    planarRotAct a v = (-(abelianAlgLinearEquiv ℝ a) * v.2, (abelianAlgLinearEquiv ℝ a) * v.1) :=
  rfl

/-- The planar rotation action `planarRotAct` makes `ℝ × ℝ` a binary Lie `AbelianAlg ℝ`-module
(in fact `SplitNullExt planarRotAct` is a Lie algebra). -/
theorem isBinaryLieModule_planarRotAct : IsBinaryLieModule planarRotAct := by
  have hf0 : ∀ u v : SplitNullExt planarRotAct, (u * v).fst = 0 := fun _ _ ↦ rfl
  have hLie : IsLieSuperalgebra ℝ (purelyEvenGrading ℝ (SplitNullExt planarRotAct)) :=
    { mul_mem_grading := fun {i j x y} hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · exact mem_purelyEvenGrading_zero ℝ _ (x * y)
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hy, mul_zero]; exact zero_mem _
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hx, zero_mul]; exact zero_mem _
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hx, zero_mul]; exact zero_mem _
      mul_skew := fun {i j x y} hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [koszulSign_zero_left, one_smul]
          apply SplitNullExt.ext
          · change (0 : AbelianAlg ℝ) = -(0 : AbelianAlg ℝ); simp
          · simp only [SplitNullExt.snd_mul, SplitNullExt.snd_neg, neg_sub]
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hy, mul_zero, zero_mul, smul_zero, neg_zero]
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hx, zero_mul, mul_zero, smul_zero, neg_zero]
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hx, zero_mul, mul_zero, smul_zero, neg_zero]
      mul_jacobi := fun {i j k x y z} hx hy hz ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rcases eq_zero_or_eq_one j with rfl | rfl
          · rcases eq_zero_or_eq_one k with rfl | rfl
            · simp only [koszulSign_zero_left, one_smul]
              apply SplitNullExt.ext
              · simp [hf0]
              · simp only [SplitNullExt.snd_add, SplitNullExt.snd_mul, SplitNullExt.snd_zero,
                  hf0, map_zero, LinearMap.zero_apply, zero_sub]
                ext <;> simp <;> ring
            · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hz]; simp
          · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hy]; simp
        · rw [(mem_purelyEvenGrading_one_iff ℝ _).mp hx]; simp }
  have _ : IsBinaryLieSuperalgebra ℝ (purelyEvenGrading ℝ (SplitNullExt planarRotAct)) :=
    hLie.toIsBinaryLieSuperalgebra
  refine ⟨fun a b ↦ SplitNullExt.ext (by change (0 : AbelianAlg ℝ) = -0; simp) (by simp),
    fun a b c d ↦ ?_⟩
  exact IsBinaryLieSuperalgebra.sbl_eq_zero (R := ℝ)
    (mem_purelyEvenGrading_zero ℝ _ a) (mem_purelyEvenGrading_zero ℝ _ b)
    (mem_purelyEvenGrading_zero ℝ _ c) (mem_purelyEvenGrading_zero ℝ _ d)

/-- Over `ℝ`, the `2`-dimensional planar rotation module `planarRotAct` is irreducible. -/
theorem isIrreducibleModule_planarRotAct : IsIrreducibleModule planarRotAct := by
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨⟨x, y⟩, hxyU, hxy0⟩ := (Submodule.ne_bot_iff U).mp hbot
    have hsq_pos : 0 < x ^ 2 + y ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact hxy0 (Prod.ext hx0 hy0)
    have hsq_ne : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hsq_pos
    let e1 : AbelianAlg ℝ := (abelianAlgLinearEquiv ℝ).symm 1
    have he1 : abelianAlgLinearEquiv ℝ e1 = 1 := (abelianAlgLinearEquiv ℝ).apply_symm_apply 1
    have hrotU : (-y, x) ∈ U := by
      simpa [he1] using hU e1 (x, y) hxyU
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    set r := x ^ 2 + y ^ 2
    have hcomb : ((a * x + b * y) / r) • (x, y) + ((b * x - a * y) / r) • (-y, x) = (a, b) := by
      ext <;> dsimp
      · field_simp [hsq_ne]; ring
      · field_simp [hsq_ne]; ring
    rw [← hcomb]
    exact U.add_mem (U.smul_mem _ hxyU) (U.smul_mem _ hrotU)

/-- Hypothesis-sharpness counterexample for `grishkov_irreducible_finrank_eq_one`: over `ℝ`
(`[Field ℝ] [CharZero ℝ]`, not algebraically closed), there exists a finite-dimensional solvable
binary Lie algebra admitting a solvable normal series and an irreducible finite-dimensional binary
Lie module of dimension `2 ≠ 1`. -/
theorem exists_irreducibleModule_finrank_eq_two_real :
    IsSolvable ℝ (AbelianAlg ℝ) ∧
      HasSolvableNormalSeries ℝ (AbelianAlg ℝ) ∧
      IsBinaryLieModule planarRotAct ∧
      IsIrreducibleModule planarRotAct ∧
      Module.finrank ℝ (ℝ × ℝ) = 2 := by
  refine ⟨abelianAlg_isSolvable ℝ, abelianAlg_hasSolvableNormalSeries ℝ,
    isBinaryLieModule_planarRotAct, isIrreducibleModule_planarRotAct, ?_⟩
  rw [Module.finrank_prod, Module.finrank_self]

/-- Hypothesis-sharpness counterexample for `grishkov_rasskazova_shestakov_even_isSolvable`: over
any field `K` of characteristic zero (including algebraically closed fields), the purely even
superalgebra `purelyEvenGrading K (ImagOctMalcev K)` is finite-dimensional (`finrank = 7`), simple,
and not a Lie superalgebra, yet its even part is not solvable — demonstrating that the hypothesis
`Nontrivial ↥(ℬ 1)` is essential. -/
theorem not_isSolvable_even_purelyEven_imagOctMalcev (K : Type*) [Field K] [CharZero K] :
    IsBinaryLieSuperalgebra K (purelyEvenGrading K (ImagOctMalcev K)) ∧
      IsSimpleSuperalgebra K (purelyEvenGrading K (ImagOctMalcev K)) ∧
      ¬ IsLieSuperalgebra K (purelyEvenGrading K (ImagOctMalcev K)) ∧
      Module.finrank K (ImagOctMalcev K) = 7 ∧
      ¬ IsSolvable K ↥(purelyEvenGrading K (ImagOctMalcev K) 0) :=
  ⟨inferInstance, isSimpleSuperalgebra_imagOctMalcev K,
    not_isLieSuperalgebra_imagOctMalcev K (by norm_num),
    finrank_imagOctMalcev K,
    (isSolvable_purelyEvenZero_iff K (ImagOctMalcev K)).not.mpr (not_isSolvable_imagOctMalcev K)⟩

/-- **Grishkov's Lie-Type Irreducible Module Theorem** (`[Grishkov 1977, Theorem 3]`): over an
algebraically closed field `K` of characteristic zero, if `L` is a finite-dimensional solvable
binary Lie algebra admitting a solvable normal series, then every irreducible finite-dimensional
binary Lie `L`-module `(V, act)` has dimension `1` over `K` (proved unconditionally under standard
Lean axioms in `PaperLib.Algebra.NonAssociative.BinaryLie.ModuleWeights`). -/
theorem grishkov_irreducible_finrank_eq_one {K L V : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L]
    [SMulCommClass K L L] [IsBinaryLieAlgebra L] [FiniteDimensional K L]
    (hSolv : IsSolvable K L) (hSer : HasSolvableNormalSeries K L)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (act : L →ₗ[K] V →ₗ[K] V) (hMod : IsBinaryLieModule act) (hIrr : IsIrreducibleModule act) :
    Module.finrank K V = 1 :=
  grishkov_irreducible_finrank_eq_one_of_isSolvable hSolv hSer act hMod hIrr

/-! ### 2. Unconditional proof of Grishkov's Abelian Ideal Theorem -/

section AbelianIdealProof

private def blJac {L : Type*} [NonUnitalNonAssocRing L] (u v w : L) : L :=
  (u * v) * w + (v * w) * u + (w * u) * v

private lemma blJac_skew_12 {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    (u v w : L) : blJac u v w = -blJac v u w := by
  simp only [blJac]; rw [IsBinaryLieAlgebra.mul_skew u v, IsBinaryLieAlgebra.mul_skew v w,
    IsBinaryLieAlgebra.mul_skew w u, neg_mul, neg_mul, neg_mul]; abel

private lemma blJac_skew_23 {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    (u v w : L) : blJac u v w = -blJac u w v := by
  simp only [blJac]; rw [IsBinaryLieAlgebra.mul_skew u v, IsBinaryLieAlgebra.mul_skew v w,
    IsBinaryLieAlgebra.mul_skew w u, neg_mul, neg_mul, neg_mul]; abel

private lemma blJac_cycle {L : Type*} [NonUnitalNonAssocRing L] (u v w : L) :
    blJac u v w = blJac v w u := by simp only [blJac]; abel

private lemma blJac_zero_1 {L : Type*} [NonUnitalNonAssocRing L] (v w : L) :
    blJac 0 v w = 0 := by simp [blJac]

private lemma blJac_smul_1 {K L : Type*} [Field K] [NonUnitalNonAssocRing L] [Module K L]
    [IsScalarTower K L L] [SMulCommClass K L L] (c : K) (u v w : L) :
    blJac (c • u) v w = c • blJac u v w := by
  simp only [blJac, smul_mul_assoc, mul_smul_comm, smul_add]

private lemma blJac_neg_1 {L : Type*} [NonUnitalNonAssocRing L] (u v w : L) :
    blJac (-u) v w = -blJac u v w := by simp only [blJac, neg_mul, mul_neg]; abel

private lemma blJac_self_12 {K L : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing L]
    [Module K L] [IsBinaryLieAlgebra L] (u w : L) : blJac u u w = 0 := by
  have h2 : (2 : K) • blJac u u w = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [blJac_skew_12 u u w]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sblExpr_eq_blJac {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    (x y z t : L) :
    sblExpr 0 0 0 0 x y z t =
      blJac (x * y) z t + blJac x y (z * t) + blJac (x * z) y t + blJac x z (y * t) := by
  simp only [sblExpr_apply, koszulSign_zero_left, one_smul, blJac]
  rw [IsBinaryLieAlgebra.mul_skew x (y * (z * t)), IsBinaryLieAlgebra.mul_skew y ((x * z) * t),
    IsBinaryLieAlgebra.mul_skew y (x * (z * t)), IsBinaryLieAlgebra.mul_skew y (x * z),
    IsBinaryLieAlgebra.mul_skew x ((y * t) * z), IsBinaryLieAlgebra.mul_skew x (y * t),
    IsBinaryLieAlgebra.mul_skew t (x * y), IsBinaryLieAlgebra.mul_skew t (x * z),
    IsBinaryLieAlgebra.mul_skew (z * t) x, IsBinaryLieAlgebra.mul_skew z (y * t),
    IsBinaryLieAlgebra.mul_skew (z * t) (x * y), IsBinaryLieAlgebra.mul_skew (y * t) (x * z)]
  simp only [neg_mul]; abel

private lemma blJac_sbl_eq_zero {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    (x y z t : L) :
    blJac (x * y) z t + blJac x y (z * t) + blJac (x * z) y t + blJac x z (y * t) = 0 := by
  rw [← sblExpr_eq_blJac]; exact IsBinaryLieAlgebra.sbl_eq_zero x y z t

private lemma blJac_mul_left_self {K L : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing L]
    [Module K L] [IsBinaryLieAlgebra L] (x y h : L) :
    blJac (x * y) h x = blJac x y (x * h) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hs := blJac_sbl_eq_zero x y x h
  rw [mul_self_eq_zero (R := K) x, blJac_zero_1, blJac_self_12 (K := K),
    blJac_skew_23 (x * y) x h] at hs
  exact eq_of_sub_eq_zero (neg_eq_zero.mp (by rw [← hs]; abel))

private def adPow {L : Type*} [NonUnitalNonAssocRing L] (x : L) : ℕ → L → L
  | 0, a => a
  | n + 1, a => x * adPow x n a

private lemma mul_adPow_succ_succ {K L : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing L]
    [Module K L] [IsBinaryLieAlgebra L] (x a h : L) (n : ℕ) :
    h * adPow x (n + 2) a =
      x * (h * adPow x (n + 1) a) - x * ((x * h) * adPow x n a) +
        (x * (x * h)) * adPow x n a := by
  have hj := blJac_mul_left_self (K := K) x (adPow x n a) h
  simp only [blJac] at hj
  change ((adPow x (n + 1) a * h) * x) + ((h * x) * adPow x (n + 1) a) +
      ((x * adPow x (n + 1) a) * h) =
    (adPow x (n + 1) a * (x * h)) + ((adPow x n a * (x * h)) * x) +
      (((x * h) * x) * adPow x n a) at hj
  rw [IsBinaryLieAlgebra.mul_skew (adPow x (n + 1) a * h) x,
    IsBinaryLieAlgebra.mul_skew (adPow x (n + 1) a) h,
    IsBinaryLieAlgebra.mul_skew h x,
    IsBinaryLieAlgebra.mul_skew (x * adPow x (n + 1) a) h,
    IsBinaryLieAlgebra.mul_skew (adPow x (n + 1) a) (x * h),
    IsBinaryLieAlgebra.mul_skew (adPow x n a * (x * h)) x,
    IsBinaryLieAlgebra.mul_skew (adPow x n a) (x * h),
    IsBinaryLieAlgebra.mul_skew (x * h) x] at hj
  simp only [mul_neg, neg_mul, neg_neg] at hj
  have hsub : (x * (h * adPow x (n + 1) a) + -((x * h) * adPow x (n + 1) a) +
      -(h * adPow x (n + 2) a)) -
    (-((x * h) * adPow x (n + 1) a) + x * ((x * h) * adPow x n a) +
      -((x * (x * h)) * adPow x n a)) = 0 := sub_eq_zero.mpr hj
  exact eq_of_sub_eq_zero (neg_eq_zero.mp (by rw [← hsub]; abel))

/-! #### Case 1: nonzero weight `α ≠ 0` on a 1-dimensional ideal of `H` -/

private lemma binom_recurrence_sum {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (c : ℕ → K) (v : ℕ → L) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 3),
        ((-1 : K) ^ k * (Nat.choose (n + 2) k : K) * c k) • v (n + 2 - k)) =
      (∑ k ∈ Finset.range (n + 2),
          ((-1 : K) ^ k * (Nat.choose (n + 1) k : K) * c k) • v (n + 2 - k)) -
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : K) ^ k * (Nat.choose n k : K) * c (k + 1)) • v (n + 1 - k)) +
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : K) ^ k * (Nat.choose n k : K) * c (k + 2)) • v (n - k)) := by
  have hS1 : (∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ k * (Nat.choose n k : K) * c (k + 1)) • v (n + 1 - k)) =
      -(∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ (k + 1) * (Nat.choose n k : K) * c (k + 1)) • v (n + 2 - (k + 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 2 - (k + 1) = n + 1 - k by omega, pow_succ, ← neg_smul]; congr 1; ring
  have hS2 : (∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ k * (Nat.choose n k : K) * c (k + 2)) • v (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ (k + 2) * (Nat.choose n k : K) * c (k + 2)) • v (n + 2 - (k + 2)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 2 - (k + 2) = n - k by omega, pow_add]; congr 1; ring
  rw [hS1, hS2, sub_neg_eq_add]
  let f : ℕ → ℕ → L := fun m k ↦
    ((-1 : K) ^ k * (Nat.choose m k : K) * c k) • v (n + 2 - k)
  have hsplit : ∀ (m : ℕ) (g : ℕ → L),
      ∑ k ∈ Finset.range (m + 2), g k = g 0 + g 1 + ∑ k ∈ Finset.range m, g (k + 2) :=
    fun m g ↦ by rw [Finset.sum_range_succ', Finset.sum_range_succ']; abel
  have hA : ∑ k ∈ Finset.range (n + 3), f (n + 2) k =
      f (n + 2) 0 + f (n + 2) 1 +
        (∑ k ∈ Finset.range n, f (n + 2) (k + 2)) + f (n + 2) (n + 2) := by
    rw [Finset.sum_range_succ, hsplit n (f (n + 2))]
  have hC : (∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ (k + 1) * (Nat.choose n k : K) * c (k + 1)) • v (n + 2 - (k + 1))) =
      ((-1 : K) ^ 1 * (Nat.choose n 0 : K) * c 1) • v (n + 1) +
        ∑ k ∈ Finset.range n,
          ((-1 : K) ^ (k + 2) * (Nat.choose n (k + 1) : K) * c (k + 2)) •
            v (n + 2 - (k + 2)) := by
    rw [Finset.sum_range_succ', add_comm]; rfl
  have hD : (∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ (k + 2) * (Nat.choose n k : K) * c (k + 2)) • v (n + 2 - (k + 2))) =
      (∑ k ∈ Finset.range n,
        ((-1 : K) ^ (k + 2) * (Nat.choose n k : K) * c (k + 2)) • v (n + 2 - (k + 2))) +
        ((-1 : K) ^ (n + 2) * (Nat.choose n n : K) * c (n + 2)) • v 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self]
  change (∑ k ∈ Finset.range (n + 3), f (n + 2) k) =
    (∑ k ∈ Finset.range (n + 2), f (n + 1) k) + _ + _
  rw [hA, hsplit n (f (n + 1)), hC, hD]
  have h0 : f (n + 2) 0 = f (n + 1) 0 := by simp [f]
  have h1 : f (n + 2) 1 = f (n + 1) 1 +
      ((-1 : K) ^ 1 * (Nat.choose n 0 : K) * c 1) • v (n + 1) := by
    simp only [f, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one]
    rw [show n + 2 - 1 = n + 1 by omega, ← add_smul]; congr 1; ring
  have hlast : f (n + 2) (n + 2) =
      ((-1 : K) ^ (n + 2) * (Nat.choose n n : K) * c (n + 2)) • v 0 := by simp [f]
  have hmid : ∑ k ∈ Finset.range n, f (n + 2) (k + 2) =
      (∑ k ∈ Finset.range n, f (n + 1) (k + 2)) +
        (∑ k ∈ Finset.range n,
          ((-1 : K) ^ (k + 2) * (Nat.choose n (k + 1) : K) * c (k + 2)) • v (n + 2 - (k + 2))) +
        (∑ k ∈ Finset.range n,
          ((-1 : K) ^ (k + 2) * (Nat.choose n k : K) * c (k + 2)) • v (n + 2 - (k + 2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f, ← add_smul]; congr 1
    have hnat : Nat.choose (n + 2) (k + 2) =
        Nat.choose (n + 1) (k + 2) + Nat.choose n (k + 1) + Nat.choose n k := by
      have h1' : Nat.choose (n + 2) (k + 2) =
          Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      have h2' : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      omega
    have hp : (Nat.choose (n + 2) (k + 2) : K) =
        (Nat.choose (n + 1) (k + 2) : K) + (Nat.choose n (k + 1) : K) + (Nat.choose n k : K) := by
      rw [← Nat.cast_add, ← Nat.cast_add, hnat]
    rw [hp]; ring
  rw [h0, h1, hlast, hmid]; abel

private lemma exists_abelian_ideal_of_weight_ne_zero {K L : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    [IsBinaryLieAlgebra L] (H : Submodule K L) (hH_id : IsTwoSidedIdeal K H) (x : L)
    (hx_span : ∀ u : L, ∃ c : K, ∃ h ∈ H, u = c • x + h)
    (a : L) (ha_mem : a ∈ H) (ha_ne : a ≠ 0) (α : ↥H →ₗ[K] K)
    (hα : ∀ h : ↥H, h.1 * a = α h • a)
    (hα_mul : ∀ u v : ↥H, α ⟨u.1 * v.1, hH_id.1 u.1 v.1 v.2⟩ = 0)
    (e : ↥H) (he : α e = 1) :
    ∃ I : Submodule K L, I ≠ ⊥ ∧ IsTwoSidedIdeal K I ∧ IsAbelianSubmodule I := by
  have had_mem : ∀ (n : ℕ) {y : L}, y ∈ H → adPow x n y ∈ H := by
    intro n y hy
    induction n with
    | zero => exact hy
    | succ n ih => exact hH_id.1 x (adPow x n y) ih
  have ha_mul : ∀ h : ↥H, a * h.1 = -(α h • a) := fun h ↦ by
    rw [IsBinaryLieAlgebra.mul_skew a h.1, hα h]
  have hjac_H : ∀ u v : ↥H, blJac a u.1 v.1 = 0 := fun u v ↦ by
    have huv : (u.1 * v.1) * a = 0 := by
      rw [hα ⟨u.1 * v.1, hH_id.1 u.1 v.1 v.2⟩, hα_mul u v, zero_smul]
    simp only [blJac, ha_mul u, neg_mul, smul_mul_assoc, ha_mul v, huv, add_zero]
    rw [hα v, smul_mul_assoc, ha_mul u]
    simp only [smul_neg, neg_neg, smul_smul, mul_comm (α u) (α v)]; abel
  have hjac_x : ∀ h : ↥H, blJac a h.1 x = 0 := by
    have hbilin : ∀ h₁ h₂ : ↥H,
        α h₁ • blJac a h₂.1 x + α h₂ • blJac a h₁.1 x = 0 := by
      intro h₁ h₂
      have hs := blJac_sbl_eq_zero a h₁.1 h₂.1 x
      rw [ha_mul h₁, ha_mul h₂, blJac_neg_1, blJac_neg_1, blJac_smul_1, blJac_smul_1,
        hjac_H h₁ ⟨h₂.1 * x, hH_id.2 h₂.1 h₂.2 x⟩,
        hjac_H h₂ ⟨h₁.1 * x, hH_id.2 h₁.1 h₁.2 x⟩, add_zero, add_zero] at hs
      exact neg_eq_zero.mp (by rw [← hs]; abel)
    have he0 : blJac a e.1 x = 0 := by
      have h := hbilin e e
      rw [he, one_smul, ← two_smul K] at h
      exact (smul_eq_zero.mp h).resolve_left two_ne_zero
    intro h
    have hh := hbilin e h
    rw [he, one_smul, he0, smul_zero, add_zero] at hh
    exact hh
  have hstep1 : ∀ h : ↥H,
      h.1 * adPow x 1 a = α h • adPow x 1 a - α ⟨x * h.1, hH_id.1 x h.1 h.2⟩ • a := by
    intro h
    have hj := hjac_x h
    simp only [blJac] at hj
    have h1 : (a * h.1) * x = α h • adPow x 1 a := by
      rw [ha_mul h, neg_mul, smul_mul_assoc, IsBinaryLieAlgebra.mul_skew a x, smul_neg, neg_neg]
      rfl
    have h2 : (h.1 * x) * a = -(α ⟨x * h.1, hH_id.1 x h.1 h.2⟩ • a) := by
      rw [IsBinaryLieAlgebra.mul_skew h.1 x, neg_mul, hα ⟨x * h.1, hH_id.1 x h.1 h.2⟩]
    have h3 : (x * a) * h.1 = -(h.1 * adPow x 1 a) := IsBinaryLieAlgebra.mul_skew (x * a) h.1
    rw [h1, h2, h3] at hj
    exact eq_of_sub_eq_zero (neg_eq_zero.mp (by rw [← hj]; abel))
  have hformula : ∀ (n : ℕ) (h : ↥H),
      h.1 * adPow x n a = ∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ k * (Nat.choose n k : K) *
          α ⟨adPow x k h.1, had_mem k h.2⟩) • adPow x (n - k) a := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · intro h; simp [adPow, hα h]
      · intro h
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          pow_one, Nat.choose_one_right, Nat.sub_self, neg_mul, neg_smul]
        simpa [adPow, sub_eq_add_neg] using hstep1 h
      · intro h
        rw [mul_adPow_succ_succ (K := K) x a h.1 n,
          ih (n + 1) (by omega) h, ih n (by omega) ⟨x * h.1, hH_id.1 x h.1 h.2⟩,
          ih n (by omega) ⟨x * (x * h.1), hH_id.1 x _ (hH_id.1 x h.1 h.2)⟩,
          Finset.mul_sum, Finset.mul_sum]
        have hstep_x : ∀ (k : ℕ) (y : L), adPow x k (x * y) = adPow x (k + 1) y := by
          intro k y; induction k with | zero => rfl | succ k ihk => simp only [adPow, ihk]
        have heq1 : (∑ k ∈ Finset.range (n + 2),
              x * (((-1 : K) ^ k * (Nat.choose (n + 1) k : K) *
                α ⟨adPow x k h.1, had_mem k h.2⟩) • adPow x (n + 1 - k) a)) =
            ∑ k ∈ Finset.range (n + 2),
              ((-1 : K) ^ k * (Nat.choose (n + 1) k : K) *
                α ⟨adPow x k h.1, had_mem k h.2⟩) • adPow x (n + 2 - k) a := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [mul_smul_comm]
          have hlt := Finset.mem_range.mp hk
          change _ • adPow x (n + 1 - k + 1) a = _; rw [show n + 1 - k + 1 = n + 2 - k by omega]
        have heq2 : (∑ k ∈ Finset.range (n + 1),
              x * (((-1 : K) ^ k * (Nat.choose n k : K) *
                α ⟨adPow x k (x * h.1), had_mem k (hH_id.1 x h.1 h.2)⟩) •
                  adPow x (n - k) a)) =
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : K) ^ k * (Nat.choose n k : K) *
                α ⟨adPow x (k + 1) h.1, had_mem (k + 1) h.2⟩) • adPow x (n + 1 - k) a := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [mul_smul_comm]
          have hlt := Finset.mem_range.mp hk
          have harg : (⟨adPow x k (x * h.1), had_mem k (hH_id.1 x h.1 h.2)⟩ : ↥H) =
              ⟨adPow x (k + 1) h.1, had_mem (k + 1) h.2⟩ := Subtype.ext (hstep_x k h.1)
          change _ • adPow x (n - k + 1) a = _
          rw [show n - k + 1 = n + 1 - k by omega, harg]
        have heq3 : (∑ k ∈ Finset.range (n + 1),
              ((-1 : K) ^ k * (Nat.choose n k : K) *
                α ⟨adPow x k (x * (x * h.1)),
                  had_mem k (hH_id.1 x _ (hH_id.1 x h.1 h.2))⟩) • adPow x (n - k) a) =
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : K) ^ k * (Nat.choose n k : K) *
                α ⟨adPow x (k + 2) h.1, had_mem (k + 2) h.2⟩) • adPow x (n - k) a := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : (⟨adPow x k (x * (x * h.1)),
                had_mem k (hH_id.1 x _ (hH_id.1 x h.1 h.2))⟩ : ↥H) =
              ⟨adPow x (k + 2) h.1, had_mem (k + 2) h.2⟩ :=
            Subtype.ext ((hstep_x k (x * h.1)).trans (hstep_x (k + 1) h.1))
          rw [harg]
        rw [heq1, heq2, heq3]
        exact (binom_recurrence_sum (fun k ↦ α ⟨adPow x k h.1, had_mem k h.2⟩)
          (fun m ↦ adPow x m a) n).symm
  have hα_adPow : ∀ n : ℕ, α ⟨adPow x n a, had_mem n ha_mem⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h0 : α ⟨e.1 * adPow x n a, hH_id.1 e.1 _ (had_mem n ha_mem)⟩ = 0 :=
        hα_mul e ⟨adPow x n a, had_mem n ha_mem⟩
      have hsub_eq : (⟨e.1 * adPow x n a, hH_id.1 e.1 _ (had_mem n ha_mem)⟩ : ↥H) =
          ∑ k ∈ Finset.range (n + 1),
            ((-1 : K) ^ k * (Nat.choose n k : K) *
              α ⟨adPow x k e.1, had_mem k e.2⟩) •
                (⟨adPow x (n - k) a, had_mem (n - k) ha_mem⟩ : ↥H) := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using hformula n e
      rw [hsub_eq, map_sum, Finset.sum_range_succ'] at h0
      have hrest : (∑ k ∈ Finset.range n,
          α (((-1 : K) ^ (k + 1) * (Nat.choose n (k + 1) : K) *
            α ⟨adPow x (k + 1) e.1, had_mem (k + 1) e.2⟩) •
              (⟨adPow x (n - (k + 1)) a, had_mem (n - (k + 1)) ha_mem⟩ : ↥H))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [map_smul, ih (n - (k + 1)) (by have := Finset.mem_range.mp hk; omega), smul_zero]
      rw [hrest, zero_add, map_smul] at h0; simpa [adPow, he] using h0
  let V : Submodule K L := Submodule.span K (Set.range (fun n ↦ adPow x n a))
  have hV_ne : V ≠ ⊥ := fun hbot ↦
    ha_ne ((Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span ⟨0, rfl⟩))
  have hV_mul_x : ∀ y ∈ V, x * y ∈ V := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨n, rfl⟩; exact Submodule.subset_span ⟨n + 1, rfl⟩
    · rw [mul_zero]; exact zero_mem V
    · intro u v _ _ hu hv; rw [mul_add]; exact add_mem hu hv
    · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem V c hu
  have hV_mul_H : ∀ h : ↥H, ∀ y ∈ V, h.1 * y ∈ V := fun h y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨n, rfl⟩
      rw [hformula n h]
      exact sum_mem fun k _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨n - k, rfl⟩)
    · rw [mul_zero]; exact zero_mem V
    · intro u v _ _ hu hv; rw [mul_add]; exact add_mem hu hv
    · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem V c hu
  have hV_id : IsTwoSidedIdeal K V := by
    have hleft : ∀ u : L, ∀ y ∈ V, u * y ∈ V := fun u y hy ↦ by
      obtain ⟨c, h, hh, rfl⟩ := hx_span u
      rw [add_mul, smul_mul_assoc]
      exact add_mem (Submodule.smul_mem V c (hV_mul_x y hy)) (hV_mul_H ⟨h, hh⟩ y hy)
    exact ⟨hleft, fun y hy u ↦ by
      rw [IsBinaryLieAlgebra.mul_skew y u]; exact neg_mem (hleft u y hy)⟩
  have hV_ab : IsAbelianSubmodule V := by
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨m, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨n, rfl⟩
        rw [hformula n ⟨adPow x m a, had_mem m ha_mem⟩]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hcomp : ∀ (k : ℕ), adPow x k (adPow x m a) = adPow x (k + m) a := by
          intro k; induction k with
          | zero => simp [adPow]
          | succ k ihk => simp only [adPow, ihk, Nat.succ_add]
        have harg : (⟨adPow x k (adPow x m a), had_mem k (had_mem m ha_mem)⟩ : ↥H) =
            ⟨adPow x (k + m) a, had_mem (k + m) ha_mem⟩ := Subtype.ext (hcomp k)
        rw [harg, hα_adPow (k + m), mul_zero, zero_smul]
      · rw [mul_zero]
      · intro v₁ v₂ _ _ hv₁ hv₂; rw [mul_add, hv₁, hv₂, add_zero]
      · intro c v₁ _ hv₁; rw [mul_smul_comm, hv₁, smul_zero]
    · rw [zero_mul]
    · intro u₁ u₂ _ _ hu₁ hu₂; rw [add_mul, hu₁, hu₂, add_zero]
    · intro c u₁ _ hu₁; rw [smul_mul_assoc, hu₁, smul_zero]
  exact ⟨V, hV_ne, hV_id, hV_ab⟩

/-! #### Case 2: central element (`α = 0`) and the symmetric-product abelian ideal theorem -/

private def iterMul {L : Type*} [Mul L] : L → List L → L
  | u, [] => u
  | u, a :: l => iterMul (u * a) l

private lemma iterMul_append {L : Type*} [Mul L] (u : L) (l₁ l₂ : List L) :
    iterMul u (l₁ ++ l₂) = iterMul (iterMul u l₁) l₂ := by
  induction l₁ generalizing u with | nil => rfl | cons a t ih => exact ih (u * a)

private def symLayer (K : Type*) {L : Type*} [Field K] [NonUnitalNonAssocRing L] [Module K L]
    (w : L) : ℕ → Submodule K L
  | 0 => K ∙ w
  | n + 1 => mulSubmodule (symLayer K w n) ⊤

private lemma iterMul_mem_symLayer {K L : Type*} [Field K] [NonUnitalNonAssocRing L] [Module K L]
    (w u : L) {p : ℕ} (hu : u ∈ symLayer K w p) (l : List L) :
    iterMul u l ∈ symLayer K w (p + l.length) := by
  induction l generalizing u p with
  | nil => simpa [iterMul] using hu
  | cons a t ih =>
    have h1 : u * a ∈ symLayer K w (p + 1) := mul_mem_mulSubmodule hu Submodule.mem_top
    have h2 := ih (u * a) h1
    simpa [iterMul, show p + 1 + t.length = p + (a :: t).length by simp; omega] using h2

private lemma symLayer_le_span_iterMul {K L : Type*} [Field K] [NonUnitalNonAssocRing L]
    [Module K L] [IsScalarTower K L L] (w : L) (n : ℕ) :
    symLayer K w n ≤ Submodule.span K {z | ∃ l : List L, l.length = n ∧ iterMul w l = z} := by
  induction n with
  | zero =>
    rw [symLayer, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | succ n ih =>
    rw [symLayer, mulSubmodule_le_iff]
    intro x hx y _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (ih hx)
    · rintro _ ⟨l, hl, rfl⟩
      exact Submodule.subset_span ⟨l ++ [y], by simp [hl], by rw [iterMul_append]; rfl⟩
    · rw [zero_mul]; exact zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv
    · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

private lemma eq_of_adj_swap_len {α β : Type*} (N : ℕ) (f : List α → β)
    (hswap : ∀ l₁ a b l₂, (l₁ ++ a :: b :: l₂).length = N →
      f (l₁ ++ a :: b :: l₂) = f (l₁ ++ b :: a :: l₂)) :
    ∀ l₁ l₂ l₃, (l₁ ++ l₂ ++ l₃).length = N →
      f (l₁ ++ l₂ ++ l₃) = f (l₁ ++ l₂.reverse ++ l₃) := by
  have hbubble : ∀ (l₁ : List α) (a : α) (l₂ l₃ : List α),
      (l₁ ++ (a :: l₂) ++ l₃).length = N →
      f (l₁ ++ (a :: l₂) ++ l₃) = f (l₁ ++ (l₂ ++ [a]) ++ l₃) := by
    intro l₁ a l₂
    induction l₂ generalizing l₁ with
    | nil => intro l₃ _; rfl
    | cons b t ih =>
      intro l₃ hlen
      have h1 : l₁ ++ (a :: b :: t) ++ l₃ = l₁ ++ a :: b :: (t ++ l₃) := by
        simp [List.append_assoc]
      have h2 : l₁ ++ b :: a :: (t ++ l₃) = (l₁ ++ [b]) ++ (a :: t) ++ l₃ := by
        simp [List.append_assoc]
      have h3 : (l₁ ++ [b]) ++ (t ++ [a]) ++ l₃ = l₁ ++ ((b :: t) ++ [a]) ++ l₃ := by
        simp [List.append_assoc]
      rw [h1, hswap l₁ a b (t ++ l₃) (h1 ▸ hlen), h2, ih (l₁ ++ [b]) l₃ (by
        simp at hlen ⊢; omega), h3]
  intro l₁ l₂
  induction l₂ generalizing l₁ with
  | nil => intro l₃ _; rfl
  | cons a t ih =>
    intro l₃ hlen
    rw [hbubble l₁ a t l₃ hlen]
    have h1 : l₁ ++ (t ++ [a]) ++ l₃ = l₁ ++ t ++ (a :: l₃) := by simp [List.append_assoc]
    have h2 : l₁ ++ t.reverse ++ (a :: l₃) = l₁ ++ (a :: t).reverse ++ l₃ := by
      simp [List.append_assoc]
    rw [h1, ih l₁ (a :: l₃) (by simp at hlen ⊢; omega), h2]

private lemma shift_two_of_vanish {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    {u v : L} (h0 : u * v = 0) (h1 : ∀ x : L, (u * x) * v = 0)
    (h2 : ∀ x : L, u * (v * x) = 0) (a b : L) :
    ((u * a) * b) * v = u * ((v * b) * a) := by
  have hs := blJac_sbl_eq_zero u a v b
  have hv_u : ∀ x : L, (v * x) * u = 0 := fun x ↦ by
    rw [IsBinaryLieAlgebra.mul_skew (v * x) u, h2 x, neg_zero]
  have hJ1 : blJac (u * v) a b = 0 := by rw [h0, blJac_zero_1]
  have hJ2 : blJac u v (a * b) = 0 := by
    simp only [blJac, h0, zero_mul, zero_add, hv_u (a * b)]
    rw [IsBinaryLieAlgebra.mul_skew (a * b) u, neg_mul, h1 (a * b), neg_zero]
  have hJ3 : blJac (u * a) v b = (v * b) * (u * a) - ((u * a) * b) * v := by
    simp only [blJac, h1 a, zero_mul, zero_add]
    rw [IsBinaryLieAlgebra.mul_skew b (u * a), neg_mul]; abel
  have hJ4 : blJac u a (v * b) = (u * a) * (v * b) + u * ((v * b) * a) := by
    simp only [blJac, hv_u b, zero_mul, add_zero]
    rw [IsBinaryLieAlgebra.mul_skew (a * (v * b)) u, IsBinaryLieAlgebra.mul_skew a (v * b),
      mul_neg, neg_neg]
  have hcancel : (v * b) * (u * a) + (u * a) * (v * b) = 0 := by
    rw [IsBinaryLieAlgebra.mul_skew (v * b) (u * a)]; abel
  rw [hJ1, hJ2, hJ3, hJ4] at hs
  have hdiff : ((u * a) * b) * v - u * ((v * b) * a) =
      -((v * b) * (u * a) - ((u * a) * b) * v + ((u * a) * (v * b) + u * ((v * b) * a)) + 0 + 0) +
        ((v * b) * (u * a) + (u * a) * (v * b)) := by abel
  exact eq_of_sub_eq_zero (by rw [hdiff, hs, hcancel, neg_zero, add_zero])

private lemma four_block_T2 {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    {u v : L} (h20 : ∀ x y : L, ((u * x) * y) * v = 0)
    (h30 : ∀ x y z : L, (((u * x) * y) * z) * v = 0) (a b c d : L) :
    ((((u * a) * b) * c) * d) * v - ((((u * a) * c) * b) * d) * v -
      ((((u * c) * a) * b) * d) * v + ((((u * c) * b) * a) * d) * v = 0 := by
  have hs := congrArg (fun z ↦ (z * d) * v) (IsBinaryLieAlgebra.sbl_eq_zero a b u c)
  simp only [sblExpr_apply, koszulSign_zero_left, one_smul, zero_mul, add_mul, sub_mul] at hs
  have ha1 : (((((a * b) * u) * c) * d) * v) = 0 := by
    rw [IsBinaryLieAlgebra.mul_skew (a * b) u]; simp only [neg_mul, h30 (a * b) c d, neg_zero]
  have ha2 : (((a * (b * (u * c))) * d) * v) = ((((u * c) * b) * a) * d) * v := by
    rw [IsBinaryLieAlgebra.mul_skew b (u * c), mul_neg,
      IsBinaryLieAlgebra.mul_skew a ((u * c) * b)]; simp only [neg_neg]
  have ha3 : (((b * ((a * u) * c)) * d) * v) = ((((u * a) * c) * b) * d) * v := by
    rw [IsBinaryLieAlgebra.mul_skew a u, neg_mul, mul_neg,
      IsBinaryLieAlgebra.mul_skew b ((u * a) * c)]; simp only [neg_neg]
  have ha4 : (((b * (a * (u * c))) * d) * v) = ((((u * c) * a) * b) * d) * v := by
    rw [IsBinaryLieAlgebra.mul_skew a (u * c), mul_neg,
      IsBinaryLieAlgebra.mul_skew b ((u * c) * a)]; simp only [neg_neg]
  have ha5 : ((((b * (a * u)) * c) * d) * v) = ((((u * a) * b) * c) * d) * v := by
    rw [IsBinaryLieAlgebra.mul_skew a u, mul_neg, IsBinaryLieAlgebra.mul_skew b (u * a), neg_neg]
  have ha6 : (((a * ((b * c) * u)) * d) * v) = 0 := by
    rw [IsBinaryLieAlgebra.mul_skew (b * c) u, mul_neg,
      IsBinaryLieAlgebra.mul_skew a (u * (b * c))]; simp only [neg_neg, h30 (b * c) a d]
  have ha7 : (((((a * b) * c) * u) * d) * v) = 0 := by
    rw [IsBinaryLieAlgebra.mul_skew ((a * b) * c) u]
    simp only [neg_mul, h20 ((a * b) * c) d, neg_zero]
  have ha8 : ((((a * (b * c)) * u) * d) * v) = 0 := by
    rw [IsBinaryLieAlgebra.mul_skew (a * (b * c)) u]
    simp only [neg_mul, h20 (a * (b * c)) d, neg_zero]
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8] at hs
  exact neg_eq_zero.mp (by rw [← hs]; abel)

private lemma four_block_T5 {L : Type*} [NonUnitalNonAssocRing L] [IsBinaryLieAlgebra L]
    {u v : L} (h20 : ∀ x y : L, ((u * x) * y) * v = 0)
    (h30 : ∀ x y z : L, (((u * x) * y) * z) * v = 0) (a b c d : L) :
    ((((u * a) * b) * c) * d) * v - ((((u * a) * b) * d) * c) * v +
      ((((u * a) * c) * b) * d) * v - ((((u * a) * c) * d) * b) * v = 0 := by
  have hs := congrArg (· * v) (IsBinaryLieAlgebra.sbl_eq_zero (u * a) b c d)
  simp only [sblExpr_apply, koszulSign_zero_left, one_smul, zero_mul, add_mul, sub_mul] at hs
  rw [h20 a (b * (c * d)), h20 a ((b * d) * c), h30 a (b * d) c,
    IsBinaryLieAlgebra.mul_skew b (((u * a) * c) * d),
    IsBinaryLieAlgebra.mul_skew b ((u * a) * (c * d)),
    IsBinaryLieAlgebra.mul_skew b ((u * a) * c)] at hs
  simp only [neg_mul, h30 a (c * d) b, neg_zero] at hs
  convert hs using 1; abel

private lemma four_block_swap {K L : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing L]
    [Module K L] [IsBinaryLieAlgebra L] {u v : L}
    (h20 : ∀ x y : L, ((u * x) * y) * v = 0) (h02 : ∀ x y : L, u * ((v * x) * y) = 0)
    (h30 : ∀ x y z : L, (((u * x) * y) * z) * v = 0)
    (h21 : ∀ x y z : L, ((u * x) * y) * (v * z) = 0)
    (h12 : ∀ x y z : L, (u * x) * ((v * y) * z) = 0)
    (h03 : ∀ x y z : L, u * (((v * x) * y) * z) = 0) (a b c d : L) :
    (((((u * a) * c) * b) * d) * v = ((((u * b) * a) * c) * d) * v) ∧
      (((((u * a) * c) * b) * d) * v = ((((u * a) * b) * d) * c) * v) := by
  have h20' : ∀ x y : L, ((v * x) * y) * u = 0 := fun x y ↦ by
    rw [IsBinaryLieAlgebra.mul_skew _ u, h02 x y, neg_zero]
  have h30' : ∀ x y z : L, (((v * x) * y) * z) * u = 0 := fun x y z ↦ by
    rw [IsBinaryLieAlgebra.mul_skew _ u, h03 x y z, neg_zero]
  have hdual : ∀ x₁ x₂ x₃ x₄ : L,
      ((((v * x₄) * x₃) * x₂) * x₁) * u = -(((((u * x₁) * x₂) * x₃) * x₄) * v) := by
    intro x₁ x₂ x₃ x₄
    have step1 := shift_two_of_vanish (h20' x₄ x₃) (h30' x₄ x₃)
      (fun y ↦ by rw [IsBinaryLieAlgebra.mul_skew _ (u * y), h12 y x₄ x₃, neg_zero]) x₂ x₁
    have step2 := shift_two_of_vanish (h20 x₁ x₂) (h30 x₁ x₂) (h21 x₁ x₂) x₃ x₄
    rw [step1, IsBinaryLieAlgebra.mul_skew ((v * x₄) * x₃) ((u * x₁) * x₂), ← step2]
  let T (w x y z : L) : L := ((((u * w) * x) * y) * z) * v
  have hT2 := four_block_T2 h20 h30
  have hT5 := four_block_T5 h20 h30
  have hT6 : ∀ w x y z, T w x y z - T x w y z + T w y x z - T y w x z = 0 := fun w x y z ↦ by
    have h := four_block_T5 h20' h30' z y x w
    rw [hdual w x y z, hdual x w y z, hdual w y x z, hdual y w x z] at h
    exact neg_eq_zero.mp (by rw [← h]; dsimp [T]; abel)
  have hdiff : ∀ w x y z, (2 : K) • T w y x z = T x w y z + T y x w z := fun w x y z ↦ by
    have hsub := congrArg₂ (· - ·) (hT6 w x y z) (hT2 w x y z)
    rw [sub_zero] at hsub; rw [two_smul]; exact eq_of_sub_eq_zero (by rw [← hsub]; abel)
  have h3_cancel : ∀ x y : L, (3 : K) • (x - y) = 0 → x = y := fun x y h3 ↦
    sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num))
  have hE2 : T a c b d = T b a c d := h3_cancel _ _ (by
    rw [show (3 : K) = (2 : K) + 1 by norm_num, add_smul, one_smul, smul_sub,
      hdiff a b c d, hdiff b c a d]; abel)
  have hT4 : ∀ w x y z, T w x y z - T w y x z - T w y z x + T w z y x = 0 := fun w x y z ↦ by
    have h := four_block_T2 h20' h30' z y x w
    rw [hdual w x y z, hdual w y x z, hdual w y z x, hdual w z y x] at h
    exact neg_eq_zero.mp (by rw [← h]; dsimp [T]; abel)
  have hdiffR : ∀ w x y z, (2 : K) • T w y x z = T w x z y + T w z y x := fun w x y z ↦ by
    have hsub := congrArg₂ (· - ·) (hT5 w x y z) (hT4 w x y z)
    rw [sub_zero] at hsub; rw [two_smul]; exact eq_of_sub_eq_zero (by rw [← hsub]; abel)
  have hE1 : T a c b d = T a b d c := h3_cancel _ _ (by
    rw [show (3 : K) = (2 : K) + 1 by norm_num, add_smul, one_smul, smul_sub,
      hdiffR a b c d, hdiffR a d b c]; abel)
  exact ⟨hE2, hE1⟩

private lemma exists_abelian_ideal_of_symMul {K L : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    [IsBinaryLieAlgebra L] (w : L) (hw_ne : w ≠ 0)
    (hw : ∀ u v : L, (w * u) * v = (w * v) * u) :
    ∃ I : Submodule K L, I ≠ ⊥ ∧ IsTwoSidedIdeal K I ∧ IsAbelianSubmodule I := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hw0 : w ∈ symLayer K w 0 := Submodule.mem_span_singleton_self w
  have hjac_w : ∀ a b : L, blJac w a b = (a * b) * w := fun a b ↦ by
    simp only [blJac]; rw [IsBinaryLieAlgebra.mul_skew b w, neg_mul, hw b a]; abel
  have hW_mul : ∀ (i j : ℕ),
      (∀ l₁ l₂ : List L, l₁.length = i → l₂.length = j →
        iterMul w l₁ * iterMul w l₂ = 0) →
      ∀ x ∈ symLayer K w i, ∀ y ∈ symLayer K w j, x * y = 0 := by
    intro i j hgen x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (symLayer_le_span_iterMul w i hx)
    · rintro _ ⟨l₁, hl₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (symLayer_le_span_iterMul w j hy)
      · rintro _ ⟨l₂, hl₂, rfl⟩; exact hgen l₁ l₂ hl₁ hl₂
      · rw [mul_zero]
      · intro v₁ v₂ _ _ hv₁ hv₂; rw [mul_add, hv₁, hv₂, add_zero]
      · intro c v₁ _ hv₁; rw [mul_smul_comm, hv₁, smul_zero]
    · rw [zero_mul]
    · intro u₁ u₂ _ _ hu₁ hu₂; rw [add_mul, hu₁, hu₂, add_zero]
    · intro c u₁ _ hu₁; rw [smul_mul_assoc, hu₁, smul_zero]
  have hW20 : ∀ a b : L, ((w * a) * b) * w = 0 := fun a b ↦ by
    have hj := blJac_mul_left_self (K := K) w a b
    rw [blJac_skew_23 (w * a) b w, blJac_cycle (w * a) w b,
      hjac_w b (w * a), hjac_w a (w * b),
      IsBinaryLieAlgebra.mul_skew b (w * a), IsBinaryLieAlgebra.mul_skew a (w * b),
      neg_mul, neg_mul, neg_neg, hw b a] at hj
    have h2 : (2 : K) • (((w * a) * b) * w) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hj]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmain : ∀ k : ℕ, ∀ i j : ℕ, i + j ≤ k →
      ∀ x ∈ symLayer K w i, ∀ y ∈ symLayer K w j, x * y = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj
      refine hW_mul 0 0 fun l₁ l₂ hl₁ hl₂ ↦ ?_
      rw [List.length_eq_zero_iff.mp hl₁, List.length_eq_zero_iff.mp hl₂]
      exact mul_self_eq_zero (R := K) w
    | succ k ih =>
      have hk1 : ∀ x ∈ symLayer K w k, ∀ y ∈ symLayer K w 1, x * y = 0 := by
        intro x hx y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (symLayer_le_span_iterMul w 1 hy)
        · rintro _ ⟨l, hl, rfl⟩
          obtain ⟨b, rfl⟩ : ∃ b, l = [b] := by
            rcases l with _ | ⟨b, _ | _⟩ <;>
              first | exact ⟨b, rfl⟩ |
                (simp only [List.length_nil, List.length_cons] at hl; omega)
          change x * (w * b) = 0
          rw [IsBinaryLieAlgebra.mul_skew x (w * b), hw b x,
            ih 0 k (by omega) w hw0 x hx, zero_mul, neg_zero]
        · rw [mul_zero]
        · intro v₁ v₂ _ _ hv₁ hv₂; rw [mul_add, hv₁, hv₂, add_zero]
        · intro c v₁ _ hv₁; rw [mul_smul_comm, hv₁, smul_zero]
      have hshift : ∀ (p q : ℕ) {u v : L}, u ∈ symLayer K w p → v ∈ symLayer K w q →
          p + q + 1 = k → ∀ a b : L, ((u * a) * b) * v = u * ((v * b) * a) := by
        intro p q u v hu hv hpq a b
        exact shift_two_of_vanish (ih p q (by omega) u hu v hv)
          (fun x ↦ ih (p + 1) q (by omega) _ (mul_mem_mulSubmodule hu Submodule.mem_top) v hv)
          (fun x ↦ ih p (q + 1) (by omega) u hu _ (mul_mem_mulSubmodule hv Submodule.mem_top))
          a b
      have hshift_even : ∀ (r p q : ℕ) {u v : L},
          u ∈ symLayer K w p → v ∈ symLayer K w q →
          p + q + 2 * r = k + 1 → ∀ l : List L, l.length = 2 * r →
          iterMul u l * v = u * iterMul v l.reverse := by
        intro r
        induction r with
        | zero =>
          intro p q u v _ _ _ l hl
          have hl0 : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
          rw [hl0]; rfl
        | succ r ihr =>
          intro p q u v hu hv hpq l hl
          let l' := l.take (2 * r)
          let tail := l.drop (2 * r)
          have hltail : tail.length = 2 := by simp [tail, hl]; omega
          have hl' : l'.length = 2 * r := by simp [l', hl]
          obtain ⟨a, b, htail_eq⟩ : ∃ a b, tail = [a, b] := by
            rcases tail with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
              first | exact ⟨a, b, rfl⟩ |
                (simp only [List.length_nil, List.length_cons] at hltail; omega)
          have hdecomp : l = l' ++ [a, b] := by
            simpa [l', tail, htail_eq] using (List.take_append_drop (2 * r) l).symm
          rw [hdecomp, iterMul_append]
          change ((iterMul u l' * a) * b) * v = u * iterMul v (l' ++ [a, b]).reverse
          have hu' : iterMul u l' ∈ symLayer K w (p + 2 * r) := by
            simpa [hl'] using iterMul_mem_symLayer w u hu l'
          rw [hshift (p + 2 * r) q hu' hv (by omega) a b]
          have hv' : (v * b) * a ∈ symLayer K w (q + 2) :=
            mul_mem_mulSubmodule (mul_mem_mulSubmodule hv Submodule.mem_top) Submodule.mem_top
          rw [ihr p (q + 2) hu hv' (by omega) l' hl']
          rw [show (l' ++ [a, b]).reverse = [b, a] ++ l'.reverse by simp, iterMul_append]; rfl
      have hW_odd_right : ∀ (r i : ℕ), i + (2 * r + 1) = k + 1 →
          ∀ x ∈ symLayer K w i, ∀ y ∈ symLayer K w (2 * r + 1), x * y = 0 := by
        intro r i hsum
        refine hW_mul i (2 * r + 1) fun l₁ l₂ hl₁ hl₂ ↦ ?_
        let a := l₂.head (List.ne_nil_of_length_pos (by omega))
        let tail := l₂.tail
        have hdecomp : l₂ = a :: tail := (List.cons_head_tail _).symm
        have htail_len : tail.length = 2 * r := by
          have := congrArg List.length hdecomp; simp [hl₂] at this; omega
        rw [hdecomp]
        change iterMul w l₁ * iterMul (w * a) tail = 0
        rw [IsBinaryLieAlgebra.mul_skew (iterMul w l₁) (iterMul (w * a) tail)]
        have hu : w * a ∈ symLayer K w 1 := mul_mem_mulSubmodule hw0 Submodule.mem_top
        have hv : iterMul w l₁ ∈ symLayer K w i := by
          simpa [hl₁] using iterMul_mem_symLayer w w hw0 l₁
        rw [hshift_even r 1 i hu hv (by omega) tail htail_len]
        have hrv : iterMul (iterMul w l₁) tail.reverse ∈ symLayer K w k := by
          simpa [htail_len, show i + 2 * r = k by omega] using
            iterMul_mem_symLayer w (iterMul w l₁) hv tail.reverse
        rw [IsBinaryLieAlgebra.mul_skew (w * a), hk1 _ hrv _ hu, neg_zero, neg_zero]
      have h4blk_layer : ∀ (p q : ℕ) {u v : L},
          u ∈ symLayer K w p → v ∈ symLayer K w q → p + q + 3 ≤ k → ∀ a b c d : L,
          (((((u * a) * c) * b) * d) * v = ((((u * b) * a) * c) * d) * v) ∧
            (((((u * a) * c) * b) * d) * v = ((((u * a) * b) * d) * c) * v) := by
        intro p q u v hu hv hpq a b c d
        have st : ∀ {r : ℕ} {x : L}, x ∈ symLayer K w r →
            ∀ y : L, x * y ∈ symLayer K w (r + 1) :=
          fun hx _ ↦ mul_mem_mulSubmodule hx Submodule.mem_top
        exact four_block_swap (K := K) (u := u) (v := v)
          (fun x y ↦ ih (p + 2) q (by omega) _ (st (st hu x) y) v hv)
          (fun x y ↦ ih p (q + 2) (by omega) u hu _ (st (st hv x) y))
          (fun x y z ↦ ih (p + 3) q (by omega) _ (st (st (st hu x) y) z) v hv)
          (fun x y z ↦ ih (p + 2) (q + 1) (by omega) _ (st (st hu x) y) _ (st hv z))
          (fun x y z ↦ ih (p + 1) (q + 2) (by omega) _ (st hu x) _ (st (st hv y) z))
          (fun x y z ↦ ih p (q + 3) (by omega) u hu _ (st (st (st hv x) y) z))
          a b c d
      have hW_even_top : ∀ (m : ℕ), 2 * m = k + 1 →
          ∀ l : List L, l.length = 2 * m → iterMul w l * w = 0 := by
        intro m hm
        rcases m with _ | _ | m'
        · omega
        · intro l hl
          rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl
          exact hW20 a b
        · set M := m' + 2
          let F : List L → L := fun l ↦ iterMul w l * w
          have hswap_even : ∀ (j : ℕ), 2 * j + 2 ≤ 2 * M →
              ∀ l₁ a b l₂, l₁.length = 2 * j → (l₁ ++ a :: b :: l₂).length = 2 * M →
              F (l₁ ++ a :: b :: l₂) = F (l₁ ++ b :: a :: l₂) := by
            intro j
            induction j with
            | zero =>
              intro _ l₁ a b l₂ hl₁ _
              rw [List.length_eq_zero_iff.mp hl₁]; simp only [F, List.nil_append, iterMul, hw a b]
            | succ j ihj =>
              intro hj l₁ a b l₂ hl₁ hlen
              let l_pre := l₁.take (2 * j)
              let mid := l₁.drop (2 * j)
              have hl_pre : l_pre.length = 2 * j := by simp [l_pre, hl₁]
              have hmid_len : mid.length = 2 := by simp [mid, hl₁]; omega
              obtain ⟨x, y, hmid_eq⟩ : ∃ x y, mid = [x, y] := by
                rcases h : mid with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
                  first | exact ⟨_, _, rfl⟩ |
                    (simp only [h, List.length_nil, List.length_cons] at hmid_len; omega)
              have hl₁_eq : l₁ = l_pre ++ [x, y] := by
                simpa [l_pre, mid, hmid_eq] using (List.take_append_drop (2 * j) l₁).symm
              have hl₂_len : l₂.length = 2 * (M - j - 2) := by simp [hl₁] at hlen; omega
              let u := iterMul w l_pre
              let v := iterMul w l₂.reverse
              have hu : u ∈ symLayer K w (2 * j) := by
                simpa [hl_pre] using iterMul_mem_symLayer w w hw0 l_pre
              have hv : v ∈ symLayer K w (2 * (M - j - 2)) := by
                simpa [hl₂_len] using iterMul_mem_symLayer w w hw0 l₂.reverse
              have hF_eval : ∀ p₁ p₂ p₃ p₄ : L,
                  F (l_pre ++ [p₁, p₂, p₃, p₄] ++ l₂) =
                    ((((u * p₁) * p₂) * p₃) * p₄) * v := by
                intro p₁ p₂ p₃ p₄
                dsimp only [F]; rw [iterMul_append, iterMul_append]
                exact hshift_even (M - j - 2) (2 * j + 4) 0
                  (iterMul_mem_symLayer w u hu [p₁, p₂, p₃, p₄]) hw0 (by omega)
                  l₂ hl₂_len
              have h4blk := h4blk_layer (2 * j) (2 * (M - j - 2)) hu hv (by omega) x y a b
              have hprev : F (l_pre ++ [x, y, a, b] ++ l₂) =
                  F (l_pre ++ [y, x, a, b] ++ l₂) := by
                simpa [List.append_assoc] using ihj (by omega) l_pre x y (a :: b :: l₂) hl_pre
                  (by simp [hl_pre, hl₂_len]; omega)
              rw [hF_eval x y a b, hF_eval y x a b] at hprev
              have heqL : l₁ ++ a :: b :: l₂ = l_pre ++ [x, y, a, b] ++ l₂ := by
                simp [hl₁_eq, List.append_assoc]
              have heqR : l₁ ++ b :: a :: l₂ = l_pre ++ [x, y, b, a] ++ l₂ := by
                simp [hl₁_eq, List.append_assoc]
              rw [heqL, heqR, hF_eval x y a b, hF_eval x y b a]
              exact hprev.trans (h4blk.1.symm.trans h4blk.2)
          have hswap_all : ∀ l₁ a b l₂, (l₁ ++ a :: b :: l₂).length = 2 * M →
              F (l₁ ++ a :: b :: l₂) = F (l₁ ++ b :: a :: l₂) := by
            intro l₁ a b l₂ hlen
            rcases Nat.even_or_odd' l₁.length with ⟨j, hj | hj⟩
            · exact hswap_even j (by simp [hj] at hlen; omega) l₁ a b l₂ hj hlen
            · let l_pre := l₁.take (2 * j)
              let last_el := l₁.drop (2 * j)
              have hl_pre : l_pre.length = 2 * j := by simp [l_pre, hj]
              have hlast_len : last_el.length = 1 := by simp [last_el, hj]
              obtain ⟨x, hlast_eq⟩ : ∃ x, last_el = [x] := by
                rcases h : last_el with _ | ⟨x, _ | _⟩ <;>
                  first | exact ⟨_, rfl⟩ |
                    (simp only [h, List.length_nil, List.length_cons] at hlast_len; omega)
              have hl₁_eq : l₁ = l_pre ++ [x] := by
                simpa [l_pre, last_el, hlast_eq] using (List.take_append_drop (2 * j) l₁).symm
              have hl₂_pos : 0 < l₂.length := by simp [hj] at hlen; omega
              rcases l₂ with _ | ⟨d, l_suf⟩
              · simp at hl₂_pos
              have hjM : j + 2 ≤ M := by simp [hj] at hlen; omega
              have hl_suf_len : l_suf.length = 2 * (M - j - 2) := by simp [hj] at hlen; omega
              let u := iterMul w l_pre
              let v := iterMul w l_suf.reverse
              have hu : u ∈ symLayer K w (2 * j) := by
                simpa [hl_pre] using iterMul_mem_symLayer w w hw0 l_pre
              have hv : v ∈ symLayer K w (2 * (M - j - 2)) := by
                simpa [hl_suf_len] using iterMul_mem_symLayer w w hw0 l_suf.reverse
              have hF_eval : ∀ p₁ p₂ p₃ p₄ : L,
                  F (l_pre ++ [p₁, p₂, p₃, p₄] ++ l_suf) =
                    ((((u * p₁) * p₂) * p₃) * p₄) * v := by
                intro p₁ p₂ p₃ p₄
                dsimp only [F]; rw [iterMul_append, iterMul_append]
                exact hshift_even (M - j - 2) (2 * j + 4) 0
                  (iterMul_mem_symLayer w u hu [p₁, p₂, p₃, p₄]) hw0 (by omega)
                  l_suf hl_suf_len
              have h4blk := h4blk_layer (2 * j) (2 * (M - j - 2)) hu hv (by omega) x a b d
              have hprev : F (l_pre ++ [x, a, b, d] ++ l_suf) =
                  F (l_pre ++ [a, x, b, d] ++ l_suf) := by
                simpa [List.append_assoc] using hswap_even j (by omega) l_pre x a
                  (b :: d :: l_suf) hl_pre (by simp [hl_pre, hl_suf_len]; omega)
              rw [hF_eval x a b d, hF_eval a x b d] at hprev
              have heqL : l₁ ++ a :: b :: d :: l_suf = l_pre ++ [x, a, b, d] ++ l_suf := by
                simp [hl₁_eq, List.append_assoc]
              have heqR : l₁ ++ b :: a :: d :: l_suf = l_pre ++ [x, b, a, d] ++ l_suf := by
                simp [hl₁_eq, List.append_assoc]
              rw [heqL, heqR, hF_eval x a b d, hF_eval x b a d]
              exact hprev.trans h4blk.1.symm
          intro l hl
          have hrev_eq : F l = F l.reverse := by
            simpa using eq_of_adj_swap_len (2 * M) F hswap_all [] l [] (by simpa using hl)
          have hneg : F l = -F l.reverse := by
            dsimp only [F]
            rw [hshift_even M 0 0 hw0 hw0 (by omega) l hl,
              IsBinaryLieAlgebra.mul_skew w (iterMul w l.reverse)]
          have h2 : (2 : K) • F l = 0 := by
            rw [two_smul]
            conv_lhs => rhs; rw [hneg, ← hrev_eq]
            exact add_neg_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      intro i j hij
      by_cases hle : i + j ≤ k
      · exact ih i j hle
      · have heq : i + j = k + 1 := by omega
        rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
        · rcases Nat.even_or_odd' i with ⟨s, rfl | rfl⟩
          · refine hW_mul (2 * s) (2 * r) fun l₁ l₂ hl₁ hl₂ ↦ ?_
            have hu : iterMul w l₁ ∈ symLayer K w (2 * s) := by
              simpa [hl₁] using iterMul_mem_symLayer w w hw0 l₁
            rw [IsBinaryLieAlgebra.mul_skew (iterMul w l₁) (iterMul w l₂),
              hshift_even r 0 (2 * s) hw0 hu (by omega) l₂ hl₂,
              IsBinaryLieAlgebra.mul_skew w, neg_neg, ← iterMul_append]
            exact hW_even_top (s + r) (by omega) (l₁ ++ l₂.reverse)
              (by simp [hl₁, hl₂]; omega)
          · intro x hx y hy
            rw [IsBinaryLieAlgebra.mul_skew x y, hW_odd_right s (2 * r) (by omega) y hy x hx,
              neg_zero]
        · exact hW_odd_right r i heq
  let I : Submodule K L := ⨆ n : ℕ, symLayer K w n
  let mulL : L →ₗ[K] L →ₗ[K] L :=
    LinearMap.mk₂ K (fun a b : L ↦ a * b) (fun _ _ _ ↦ add_mul _ _ _)
      (fun _ _ _ ↦ smul_mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
      (fun _ _ _ ↦ mul_smul_comm _ _ _)
  have hI_ne : I ≠ ⊥ := fun hbot ↦
    hw_ne ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_iSup_of_mem 0 hw0))
  have hI_id : IsTwoSidedIdeal K I := by
    have hright : ∀ x ∈ I, ∀ u : L, x * u ∈ I := fun x hx u ↦
      (show I ≤ I.comap (mulL.flip u) from iSup_le fun n y hy ↦
        Submodule.mem_iSup_of_mem (n + 1) (mul_mem_mulSubmodule hy Submodule.mem_top)) hx
    exact ⟨fun u x hx ↦ by rw [IsBinaryLieAlgebra.mul_skew u x]; exact neg_mem (hright x hx u),
      hright⟩
  have hI_ab : IsAbelianSubmodule I := fun x hx y hy ↦ by
    have hstep1 : ∀ (n : ℕ) (a : L), a ∈ symLayer K w n → ∀ b ∈ I, a * b = 0 :=
      fun n a ha b hb ↦
        (show I ≤ LinearMap.ker (mulL a) from
          iSup_le fun m c hc ↦ hmain (n + m) n m le_rfl a ha c hc) hb
    exact (show I ≤ LinearMap.ker (mulL.flip y) from iSup_le fun n a ha ↦ hstep1 n a ha y hy) hx
  exact ⟨I, hI_ne, hI_id, hI_ab⟩

/-! #### Subalgebra structure on a two-sided ideal and codimension-one reduction -/

@[instance_reducible]
private def idealNonUnitalNonAssocRing {K L : Type*} [Field K] [NonUnitalNonAssocRing L]
    [Module K L] {H : Submodule K L} (hH : IsTwoSidedIdeal K H) :
    NonUnitalNonAssocRing ↥H :=
  { (inferInstance : AddCommGroup ↥H) with
    mul := fun u v ↦ ⟨u.1 * v.1, hH.1 u.1 v.1 v.2⟩
    left_distrib := fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)
    right_distrib := fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)
    zero_mul := fun _ ↦ Subtype.ext (zero_mul _)
    mul_zero := fun _ ↦ Subtype.ext (mul_zero _) }

private lemma ideal_isScalarTower {K L : Type*} [Field K] [NonUnitalNonAssocRing L] [Module K L]
    [IsScalarTower K L L] {H : Submodule K L} (hH : IsTwoSidedIdeal K H) :
    let _ := idealNonUnitalNonAssocRing hH
    IsScalarTower K ↥H ↥H := by
  let _ := idealNonUnitalNonAssocRing hH
  exact ⟨fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)⟩

private lemma ideal_smulCommClass {K L : Type*} [Field K] [NonUnitalNonAssocRing L] [Module K L]
    [SMulCommClass K L L] {H : Submodule K L} (hH : IsTwoSidedIdeal K H) :
    let _ := idealNonUnitalNonAssocRing hH
    SMulCommClass K ↥H ↥H := by
  let _ := idealNonUnitalNonAssocRing hH
  exact ⟨fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _).symm⟩

private lemma ideal_isBinaryLieAlgebra {K L : Type*} [Field K] [NonUnitalNonAssocRing L]
    [Module K L] [IsBinaryLieAlgebra L] {H : Submodule K L} (hH : IsTwoSidedIdeal K H) :
    let _ := idealNonUnitalNonAssocRing hH
    IsBinaryLieAlgebra ↥H := by
  let _ := idealNonUnitalNonAssocRing hH
  refine ⟨fun u v ↦ Subtype.ext (IsBinaryLieAlgebra.mul_skew u.1 v.1), fun x y z t ↦ ?_⟩
  apply Subtype.ext
  have hs := IsBinaryLieAlgebra.sbl_eq_zero x.1 y.1 z.1 t.1
  simp only [sblExpr_apply, koszulSign_zero_left] at hs ⊢
  exact hs

private lemma ideal_isSolvable {K L : Type*} [Field K] [NonUnitalNonAssocRing L] [Module K L]
    {H : Submodule K L} (hH : IsTwoSidedIdeal K H) (hSolv : IsSolvable K L) :
    let _ := idealNonUnitalNonAssocRing hH
    IsSolvable K ↥H := by
  let _ := idealNonUnitalNonAssocRing hH
  have hle : ∀ n : ℕ, (derivedSeries K ↥H n).map H.subtype ≤ derivedSeries K L n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [derivedSeries_succ K ↥H, derivedSeries_succ K L, map_mulSubmodule (fun _ _ ↦ rfl)]
      exact mulSubmodule_mono ih ih
  obtain ⟨n, hn⟩ := hSolv
  refine ⟨n, eq_bot_iff.mpr fun u hu ↦ Subtype.ext ?_⟩
  have hmem : (u : L) ∈ derivedSeries K L n := hle n (Submodule.mem_map_of_mem hu)
  rwa [hn, Submodule.mem_bot] at hmem

private lemma exists_codim_one_ideal {K L : Type*} [Field K] [NonUnitalNonAssocRing L]
    [Module K L] [FiniteDimensional K L] [Nontrivial L] (hSolv : IsSolvable K L)
    (hL2_ne : mulSubmodule (⊤ : Submodule K L) ⊤ ≠ ⊥) :
    ∃ (H : Submodule K L) (x : L),
      IsTwoSidedIdeal K H ∧ (∀ u : L, ∃ c : K, ∃ h ∈ H, u = c • x + h) ∧
        Nontrivial ↥H ∧ Module.finrank K ↥H < Module.finrank K L := by
  let D : Submodule K L := mulSubmodule (⊤ : Submodule K L) ⊤
  have hD_ne_top : D ≠ ⊤ := fun htop ↦ by
    have hconst : ∀ n : ℕ, derivedSeries K L n = ⊤ := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [derivedSeries_succ, ih]; exact htop
    obtain ⟨n, hn⟩ := hSolv; rw [hconst n] at hn; exact top_ne_bot hn
  have _ : Nontrivial (L ⧸ D) := Submodule.Quotient.nontrivial_iff.mpr hD_ne_top
  obtain ⟨q₀, hq₀_ne⟩ := exists_ne (0 : L ⧸ D)
  obtain ⟨x, hx⟩ := D.mkQ_surjective q₀
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K ∙ q₀)
  let H : Submodule K L := C.comap D.mkQ
  have hD_le_H : D ≤ H := fun u hu ↦ by
    change D.mkQ u ∈ C
    have h0 : D.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hu
    rw [h0]; exact zero_mem C
  have hH_id : IsTwoSidedIdeal K H :=
    ⟨fun _ _ _ ↦ hD_le_H (mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top),
     fun _ _ _ ↦ hD_le_H (mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)⟩
  have hx_not_H : x ∉ H := fun hxH ↦ by
    have hmem : q₀ ∈ (K ∙ q₀) ⊓ C :=
      ⟨Submodule.mem_span_singleton_self q₀, hx ▸ hxH⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem; exact hq₀_ne hmem
  have hspan : ∀ u : L, ∃ c : K, ∃ h ∈ H, u = c • x + h := fun u ↦ by
    have hmem : D.mkQ u ∈ (K ∙ q₀) ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨q₁, hq₁, q₂, hq₂, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq₁
    refine ⟨c, u - c • x, ?_, by abel⟩
    change D.mkQ (u - c • x) ∈ C; rw [map_sub, map_smul, hx, ← hsum, add_sub_cancel_left]
    exact hq₂
  have hH_ne_bot : H ≠ ⊥ := fun hbot ↦ hL2_ne (le_bot_iff.mp (hbot ▸ hD_le_H))
  exact ⟨H, x, hH_id, hspan, Submodule.nontrivial_iff_ne_bot.mpr hH_ne_bot,
    Submodule.finrank_lt (fun htop ↦ hx_not_H (htop ▸ Submodule.mem_top))⟩

private theorem grishkov_abelian_ideal_and_series_aux.{u} {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] :
    ∀ (n : ℕ) (L : Type u) [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L]
      [SMulCommClass K L L] [IsBinaryLieAlgebra L] [FiniteDimensional K L],
      Module.finrank K L ≤ n → IsSolvable K L →
      (Nontrivial L → ∃ I : Submodule K L,
          I ≠ ⊥ ∧ IsTwoSidedIdeal K I ∧ IsAbelianSubmodule I) ∧
        HasSolvableNormalSeries K L := by
  intro n
  induction n with
  | zero =>
    intro L _ _ _ _ _ _ hdim _
    have _ : Subsingleton L := Module.finrank_zero_iff.mp (Nat.le_zero.mp hdim)
    exact ⟨fun hnt ↦ absurd hnt (not_nontrivial L),
      hasSolvableNormalSeries_of_subsingleton K L⟩
  | succ n ih =>
    intro L _ _ _ _ _ _ hdim hSolv
    have hAbIdeal : Nontrivial L →
        ∃ I : Submodule K L, I ≠ ⊥ ∧ IsTwoSidedIdeal K I ∧ IsAbelianSubmodule I := by
      intro hnt
      by_cases hL2 : mulSubmodule (⊤ : Submodule K L) ⊤ = ⊥
      · refine ⟨⊤, top_ne_bot, isTwoSidedIdeal_top K, ?_⟩
        exact isAbelianSubmodule_iff_mulSubmodule_eq_bot.mpr hL2
      · obtain ⟨H, x, hH_id, hx_span, hH_nt, hH_lt⟩ := exists_codim_one_ideal hSolv hL2
        let _ : NonUnitalNonAssocRing ↥H := idealNonUnitalNonAssocRing hH_id
        have _ : IsScalarTower K ↥H ↥H := ideal_isScalarTower hH_id
        have _ : SMulCommClass K ↥H ↥H := ideal_smulCommClass hH_id
        have _ : IsBinaryLieAlgebra ↥H := ideal_isBinaryLieAlgebra hH_id
        have hH_solv : IsSolvable K ↥H := ideal_isSolvable hH_id hSolv
        have hH_le : Module.finrank K ↥H ≤ n := by omega
        have hH_ser : HasSolvableNormalSeries K ↥H := (ih ↥H hH_le hH_solv).2
        obtain ⟨_, aH, α, _, _, _, haH_ne, _, _, hIdeal_a⟩ :=
          exists_one_dim_ideal_of_hasSolvableNormalSeries hH_ser
        have hα_id : ∀ u v : ↥H, α (u * v) * α u = α (u * (u * v)) := by
          intro u v
          have hj := blJac_mul_left_self (K := K) u v aH
          have hjac1 : blJac (u * v) aH u = α (u * (u * v)) • aH := by
            simp only [blJac, hIdeal_a (u * v), hIdeal_a (u * (u * v))]
            rw [IsBinaryLieAlgebra.mul_skew aH u, hIdeal_a u, neg_mul,
              smul_mul_assoc, smul_mul_assoc, IsBinaryLieAlgebra.mul_skew aH (u * v),
              hIdeal_a (u * v), IsBinaryLieAlgebra.mul_skew aH u, hIdeal_a u]
            simp only [smul_neg, neg_neg, smul_smul, mul_comm (α u) (α (u * v))]
            abel
          have hjac2 : blJac u v (u * aH) = (α (u * v) * α u) • aH := by
            rw [hIdeal_a u, blJac_cycle, blJac_cycle, blJac_smul_1, blJac_cycle]
            have huv : blJac u v aH = α (u * v) • aH := by
              simp only [blJac, hIdeal_a (u * v), hIdeal_a v, smul_mul_assoc]
              rw [IsBinaryLieAlgebra.mul_skew aH u, hIdeal_a u, neg_mul,
                smul_mul_assoc, IsBinaryLieAlgebra.mul_skew aH v, hIdeal_a v]
              simp only [smul_neg, neg_neg, smul_smul, mul_comm (α u) (α v)]
              abel
            rw [huv, smul_smul, mul_comm]
          rw [hjac1, hjac2] at hj
          exact (smul_left_injective K haH_ne hj).symm
        have hα_mul_H : ∀ u v : ↥H, α (u * v) = 0 := one_dim_mul_eq_zero hH_ser α hα_id
        have hα_L : ∀ h : ↥H, h.1 * aH.1 = α h • aH.1 := fun h ↦
          congrArg Subtype.val (hIdeal_a h)
        have ha_ne : aH.1 ≠ 0 := fun h0 ↦ haH_ne (Subtype.ext h0)
        by_cases hα0 : α = 0
        · have hHa0 : ∀ h ∈ H, h * aH.1 = 0 := fun h hh ↦ by
            have := hα_L ⟨h, hh⟩
            rw [hα0, LinearMap.zero_apply, zero_smul] at this
            exact this
          have haH0 : ∀ h ∈ H, aH.1 * h = 0 := fun h hh ↦ by
            rw [IsBinaryLieAlgebra.mul_skew aH.1 h, hHa0 h hh, neg_zero]
          set w : L := x * aH.1
          by_cases hw0 : w = 0
          · refine ⟨K ∙ aH.1, ?_, ?_, ?_⟩
            · intro hbot
              have hmem : aH.1 ∈ (⊥ : Submodule K L) :=
                hbot ▸ Submodule.mem_span_singleton_self aH.1
              exact ha_ne ((Submodule.mem_bot K).mp hmem)
            · have hLa0 : ∀ u : L, u * aH.1 = 0 := fun u ↦ by
                obtain ⟨c, h, hh, rfl⟩ := hx_span u
                rw [add_mul, smul_mul_assoc, hHa0 h hh, add_zero]
                change c • w = 0
                rw [hw0, smul_zero]
              refine ⟨fun u y hy ↦ ?_, fun y hy u ↦ ?_⟩
              · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
                rw [mul_smul_comm, hLa0 u, smul_zero]; exact zero_mem _
              · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
                rw [smul_mul_assoc, IsBinaryLieAlgebra.mul_skew aH.1 u, hLa0 u, neg_zero,
                  smul_zero]
                exact zero_mem _
            · intro u hu v hv
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
              obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv
              let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
              rw [smul_mul_assoc, mul_smul_comm, mul_self_eq_zero (R := K) aH.1,
                smul_zero, smul_zero]
          · have hsym_HH : ∀ h₁ ∈ H, ∀ h₂ ∈ H,
                (w * h₁) * h₂ = (w * h₂) * h₁ := by
              intro h₁ hh₁ h₂ hh₂
              have hs := blJac_sbl_eq_zero aH.1 x h₁ h₂
              have h1 : blJac (aH.1 * h₁) x h₂ = 0 := by rw [haH0 h₁ hh₁, blJac_zero_1]
              have h2 : blJac aH.1 h₁ (x * h₂) = 0 := by
                have hxh2 : x * h₂ ∈ H := hH_id.1 x h₂ hh₂
                simp only [blJac, haH0 h₁ hh₁, zero_mul, zero_add,
                  hHa0 (h₁ * (x * h₂)) (hH_id.1 h₁ (x * h₂) hxh2), hHa0 (x * h₂) hxh2]
              have h3 : blJac aH.1 x (h₁ * h₂) = -(w * (h₁ * h₂)) := by
                have hh12 : h₁ * h₂ ∈ H := hH_id.1 h₁ h₂ hh₂
                simp only [blJac, hHa0 (x * (h₁ * h₂)) (hH_id.1 x _ hh12),
                  hHa0 (h₁ * h₂) hh12, zero_mul, add_zero]
                rw [IsBinaryLieAlgebra.mul_skew aH.1 x, neg_mul]
              have h4 : blJac (aH.1 * x) h₁ h₂ = -((w * h₁) * h₂) + w * (h₁ * h₂) +
                  (w * h₂) * h₁ := by
                rw [IsBinaryLieAlgebra.mul_skew aH.1 x, blJac_neg_1]
                simp only [blJac]
                rw [IsBinaryLieAlgebra.mul_skew (h₁ * h₂) w, IsBinaryLieAlgebra.mul_skew h₂ w,
                  neg_mul]
                abel
              rw [h1, h2, h3, h4] at hs
              exact eq_of_sub_eq_zero (neg_eq_zero.mp (by rw [← hs]; abel))
            have hsym_xH : ∀ h ∈ H, (w * x) * h = (w * h) * x := by
              intro h hh
              have hrec := mul_adPow_succ_succ (K := K) x aH.1 h 0
              simp only [adPow, hHa0 (x * h) (hH_id.1 x h hh),
                hHa0 (x * (x * h)) (hH_id.1 x _ (hH_id.1 x h hh)), mul_zero, sub_zero,
                add_zero] at hrec
              have hL : h * (x * w) = (w * x) * h := by
                rw [IsBinaryLieAlgebra.mul_skew h (x * w), IsBinaryLieAlgebra.mul_skew x w,
                  neg_mul, neg_neg]
              have hR : x * (h * w) = (w * h) * x := by
                rw [IsBinaryLieAlgebra.mul_skew x (h * w), IsBinaryLieAlgebra.mul_skew h w,
                  neg_mul, neg_neg]
              rw [← hL, ← hR]; exact hrec
            have hsym_L : ∀ u v : L, (w * u) * v = (w * v) * u := by
              intro u v
              obtain ⟨c₁, h₁, hh₁, rfl⟩ := hx_span u
              obtain ⟨c₂, h₂, hh₂, rfl⟩ := hx_span v
              simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add,
                smul_smul, mul_comm c₁ c₂, hsym_HH h₁ hh₁ h₂ hh₂, hsym_xH h₁ hh₁,
                hsym_xH h₂ hh₂]
              abel
            exact exists_abelian_ideal_of_symMul w hw0 hsym_L
        · have hex : ∃ e : ↥H, α e ≠ 0 := by
            by_contra h
            push Not at h
            exact hα0 (LinearMap.ext h)
          obtain ⟨e₀, he₀⟩ := hex
          let e : ↥H := (α e₀)⁻¹ • e₀
          have he : α e = 1 := by simp [e, inv_mul_cancel₀ he₀]
          exact exists_abelian_ideal_of_weight_ne_zero H hH_id x hx_span aH.1 aH.2 ha_ne
            α hα_L hα_mul_H e he
    refine ⟨hAbIdeal, ?_⟩
    by_cases hnt : Nontrivial L
    · obtain ⟨I, hI_ne, hI_id, hI_ab⟩ := hAbIdeal hnt
      let _ : NonUnitalNonAssocRing (L ⧸ I) := quotientNonUnitalNonAssocRing hI_id
      have _ : IsScalarTower K (L ⧸ I) (L ⧸ I) := quotient_isScalarTower hI_id
      have _ : SMulCommClass K (L ⧸ I) (L ⧸ I) := quotient_smulCommClass hI_id
      have _ : IsBinaryLieAlgebra (L ⧸ I) := quotient_isBinaryLieAlgebra hI_id
      have hQ_solv : IsSolvable K (L ⧸ I) := quotient_isSolvable hI_id hSolv
      have hI_pos : 0 < Module.finrank K I := by
        have _ : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI_ne
        exact Module.finrank_pos
      have hadd := Submodule.finrank_quotient_add_finrank I
      have hQ_le : Module.finrank K (L ⧸ I) ≤ n := by omega
      exact hasSolvableNormalSeries_of_quotient hI_id hI_ab (ih (L ⧸ I) hQ_le hQ_solv).2
    · have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hnt
      exact hasSolvableNormalSeries_of_subsingleton K L

end AbelianIdealProof

/-- **Grishkov's Abelian Ideal Theorem** (`[Grishkov 1988, Theorem 1]`): over an algebraically
closed field `K` of characteristic zero, every nontrivial finite-dimensional solvable binary Lie
algebra `L` contains a nonzero abelian two-sided ideal (proved unconditionally under standard Lean
axioms). -/
theorem grishkov_exists_nonzero_abelian_ideal {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (L : Type*) [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L]
    [SMulCommClass K L L] [IsBinaryLieAlgebra L] [FiniteDimensional K L] [Nontrivial L]
    (hSolv : IsSolvable K L) :
    ∃ I : Submodule K L, I ≠ ⊥ ∧ IsTwoSidedIdeal K I ∧ IsAbelianSubmodule I :=
  (grishkov_abelian_ideal_and_series_aux (Module.finrank K L) L le_rfl hSolv).1 inferInstance

/-- Over an algebraically closed field `K` of characteristic zero, every finite-dimensional
solvable binary Lie algebra `L` admits a solvable normal series. -/
theorem hasSolvableNormalSeries_of_isSolvable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (L : Type*) [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    [IsBinaryLieAlgebra L] [FiniteDimensional K L] (hSolv : IsSolvable K L) :
    HasSolvableNormalSeries K L :=
  (grishkov_abelian_ideal_and_series_aux (Module.finrank K L) L le_rfl hSolv).2

/-- **Grishkov's Derived Nilpotency Theorem** (`[Grishkov 1980, Theorem A]`): over an algebraically
closed field `K` of characteristic zero, if `L` is a finite-dimensional solvable binary Lie algebra
and `(V, act)` is a finite-dimensional binary Lie `L`-module, then every element of the derived
subalgebra `L² = mulSubmodule ⊤ ⊤` acts on `V` by a nilpotent linear endomorphism. -/
theorem grishkov_derived_mul_isNilpotent {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    [IsBinaryLieAlgebra L] [FiniteDimensional K L] (hSolv : IsSolvable K L)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (act : L →ₗ[K] V →ₗ[K] V) (hMod : IsBinaryLieModule act) :
    ∀ x ∈ mulSubmodule (⊤ : Submodule K L) ⊤, IsNilpotent (act x) :=
  nilpotent_mulSubmodule_of_hasSolvableNormalSeries
    (hasSolvableNormalSeries_of_isSolvable L hSolv) act hMod

/-- Over an algebraically closed field `K` of characteristic zero, every irreducible
finite-dimensional binary Lie module `(V, act)` over a finite-dimensional solvable binary Lie
algebra `L` is `1`-dimensional. -/
theorem finrank_eq_one_of_isIrreducibleModule {K L V : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L]
    [SMulCommClass K L L] [IsBinaryLieAlgebra L] [FiniteDimensional K L] (hSolv : IsSolvable K L)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (act : L →ₗ[K] V →ₗ[K] V) (hMod : IsBinaryLieModule act) (hIrr : IsIrreducibleModule act) :
    Module.finrank K V = 1 :=
  grishkov_irreducible_finrank_eq_one hSolv (hasSolvableNormalSeries_of_isSolvable L hSolv)
    act hMod hIrr

/-! ### 3. Canonical external structure megatheorems for simple binary Lie superalgebras -/

/-- **Grishkov--Rasskazova--Shestakov Theorem**
(`[Grishkov--Rasskazova--Shestakov 2024, Theorem 1]`): over an algebraically closed field `K` of
characteristic zero, if `(B, ℬ)` is a finite-dimensional simple binary Lie superalgebra with
nontrivial odd part `Nontrivial ↥(ℬ 1)` that is not a Lie superalgebra, then its even part `↥(ℬ 0)`
is solvable. -/
megatheorem grishkov_rasskazova_shestakov_even_isSolvable {K B : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B]
    [SMulCommClass K B B] (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
    [IsBinaryLieSuperalgebra K ℬ] [FiniteDimensional K B]
    (hSimple : IsSimpleSuperalgebra K ℬ) (hOdd : Nontrivial ↥(ℬ 1))
    (hNotLie : ¬ IsLieSuperalgebra K ℬ) :
    IsSolvable K ↥(ℬ 0)

/-- **Grishkov--Filippov Classification of Simple Binary Lie Algebras**
(`[Grishkov 1980, Theorem B]` and `[Filippov 1976]`): over an algebraically closed field `K` of
characteristic zero, every finite-dimensional simple binary Lie algebra `L` (viewed via its purely
even grading `purelyEvenGrading K L`) is either a Lie algebra or isomorphic to the
seven-dimensional simple imaginary octonion Malcev algebra `ImagOctMalcev K`. -/
megatheorem grishkov_filippov_simple_purelyEven {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (L : Type*) [NonUnitalNonAssocRing L] [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    [IsBinaryLieAlgebra L] [FiniteDimensional K L]
    (hSimple : IsSimpleSuperalgebra K (purelyEvenGrading K L)) :
    IsLieSuperalgebra K (purelyEvenGrading K L) ∨
      Nonempty (SuperAlgEquiv K (purelyEvenGrading K L) (purelyEvenGrading K (ImagOctMalcev K)))

/-! ### 4. Downstream megatheorem corollary -/

/-- Over an algebraically closed field `K` of characteristic zero, every finite-dimensional simple
binary Lie superalgebra `(B, ℬ)` with trivial odd part `[Subsingleton ↥(ℬ 1)]` is either a Lie
superalgebra or isomorphic as a superalgebra to `purelyEvenGrading K (ImagOctMalcev K)`. -/
@[megatheorem_corollary]
theorem grishkov_filippov_even_simple {K B : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ] [IsBinaryLieSuperalgebra K ℬ]
    [FiniteDimensional K B] [Subsingleton ↥(ℬ 1)] (hSimple : IsSimpleSuperalgebra K ℬ) :
    IsLieSuperalgebra K ℬ ∨
      Nonempty (SuperAlgEquiv K ℬ (purelyEvenGrading K (ImagOctMalcev K))) := by
  let e0 : SuperAlgEquiv K ℬ (purelyEvenGrading K B) := SuperAlgEquiv.ofSubsingletonOdd K ℬ
  have _ : IsBinaryLieAlgebra B :=
    { mul_skew := fun x y ↦ by
        have hx : x ∈ ℬ 0 := (e0.map_grading' 0 x).mpr (mem_purelyEvenGrading_zero K B x)
        have hy : y ∈ ℬ 0 := (e0.map_grading' 0 y).mpr (mem_purelyEvenGrading_zero K B y)
        exact mul_even_even (𝒮 := ℬ) hx hy
      sbl_eq_zero := fun x y z t ↦ by
        have hx : x ∈ ℬ 0 := (e0.map_grading' 0 x).mpr (mem_purelyEvenGrading_zero K B x)
        have hy : y ∈ ℬ 0 := (e0.map_grading' 0 y).mpr (mem_purelyEvenGrading_zero K B y)
        have hz : z ∈ ℬ 0 := (e0.map_grading' 0 z).mpr (mem_purelyEvenGrading_zero K B z)
        have ht : t ∈ ℬ 0 := (e0.map_grading' 0 t).mpr (mem_purelyEvenGrading_zero K B t)
        exact IsBinaryLieSuperalgebra.sbl_eq_zero (R := K) (𝒮 := ℬ) hx hy hz ht }
  have hSimplePure : IsSimpleSuperalgebra K (purelyEvenGrading K B) :=
    (e0.isSimpleSuperalgebra_iff).mp hSimple
  rcases grishkov_filippov_simple_purelyEven B hSimplePure with hLie | hMalcev
  · exact Or.inl ((e0.isLieSuperalgebra_iff).mpr hLie)
  · obtain ⟨eMalcev⟩ := hMalcev
    exact Or.inr ⟨e0.trans eMalcev⟩

end PaperLib.BinaryLie
