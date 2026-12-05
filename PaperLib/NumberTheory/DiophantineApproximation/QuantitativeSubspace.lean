module

public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Veronese
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Gaussian
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Ridout
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.NumberTheory.DiophantineApproximation.SubspaceDescent
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-! # Evertse–Schlickewei Quantitative Subspace Theorem
Registers the Evertse–Schlickewei Quantitative Subspace Theorem (Evertse 1996; Evertse–Schlickewei
2002) as a canonical `PaperLib` megatheorem on `NumberField.normApproxProd`,
`NumberField.detNormFactor`, `LinearMap.HasFormRatioDegLe`, `LinearMap.absMulHeight`, and
`Projectivization.absMulHeight`, together with (under standard Lean axioms) coefficient-ratio field
and determinant
normalization infrastructure, (under standard Lean axioms) base-case witnesses, (Lean with standard
axioms) hypothesis-sharpness
counterexamples, and `@[megatheorem_corollary]` consequences recovering the qualitative projective
Schmidt Subspace Theorem via Northcott finiteness.

## Main declarations
- **Under standard Lean axioms, coefficient-ratio degree API (`LinearMap`)**:
  `formRatioField`, `formRatioField_def`, `div_apply_single_mem_formRatioField`,
  `formRatioField_zero`, `formRatioField_smul`, `formRatioField_units_smul`,
  `formRatioField_proj`, `formRatioField_eq_bot_of_mem_range`, `finiteDimensional_formRatioField`,
  `HasFormRatioDegLe`, `hasFormRatioDegLe_def`, `hasFormRatioDegLe_iff`,
  `HasFormRatioDegLe.mono`, `HasFormRatioDegLe.of_finiteDimensional`,
  `hasFormRatioDegLe_smul_iff`, `hasFormRatioDegLe_units_smul`,
  `hasFormRatioDegLe_of_algebraMap`, `hasFormRatioDegLe_zero`, `hasFormRatioDegLe_proj`,
  `hasFormRatioDegLe_sub_proj_rat`, `not_hasFormRatioDegLe_sqrt_two`,
  `exists_nontrivial_hasFormRatioDegLe`, `exists_nontrivial_not_hasFormRatioDegLe`.
- **Under standard Lean axioms, coefficient matrix & determinant normalization (`LinearMap`,
  `NumberField`)**: `LinearMap.coeffMatrix`, `LinearMap.coeffMatrix_apply`,
  `LinearMap.det_coeffMatrix_ne_zero_iff`, `LinearMap.det_coeffMatrix_smul`,
  `NumberField.detNormFactor`, `NumberField.detNormFactor_def`, `NumberField.detNormFactor_empty`,
  `NumberField.detNormFactor_nonneg`, `NumberField.detNormFactor_pos`,
  `NumberField.detNormFactor_smul`.
- **Base cases (under standard Lean axioms) (`NumberField`)**:
  `quantitative_subspace_empty`, `exists_finset_hyperplanes_covering_absMulHeight_le`.
- **Under standard Lean axioms, hypothesis-sharpness counterexamples (`Rat`)**:
  `not_quantitative_subspace_eps_zero`, `not_quantitative_subspace_of_not_linearIndependent`,
  `not_quantitative_subspace_uniform_in_card_places`.
- **Canonical megatheorem (`NumberField`)**: `evertseSchlickewei_quantitative_subspace`.
- **`@[megatheorem_corollary]` consequences (`NumberField`)**:
  `schmidt_subspace_of_quantitative`, `quantitative_subspace_of_finiteDimensional`,
  `quantitative_subspace_abs_ineq`, `quantitative_subspace_exists_small_height`. -/

public section

open AbsoluteValue Finset Height Module NumberField Real
open scoped IntermediateField NumberField

/-! ### standard Lean axioms Coefficient-Ratio Field and Degree Bound -/

namespace LinearMap

section FormRatioField

variable (K : Type*) {E ι : Type*} [Field K] [Field E] [Algebra K E]
/-- The intermediate field of `E / K` generated over `K` by all coefficient ratios
`L (Pi.single j 1) / L (Pi.single k 1)` (with `L (Pi.single k 1) ≠ 0`) of a linear form
`L : Module.Dual E (ι → E)`. -/
noncomputable def formRatioField [DecidableEq ι] (L : Module.Dual E (ι → E)) :
    IntermediateField K E :=
  IntermediateField.adjoin K
    {r : E | ∃ j k : ι, L (Pi.single k 1) ≠ 0 ∧ r = L (Pi.single j 1) / L (Pi.single k 1)}

/-- Unfolding equation for `LinearMap.formRatioField`. -/
theorem formRatioField_def [DecidableEq ι] (L : Module.Dual E (ι → E)) :
    formRatioField K L =
      IntermediateField.adjoin K
        {r : E | ∃ j k : ι, L (Pi.single k 1) ≠ 0 ∧ r = L (Pi.single j 1) / L (Pi.single k 1)} := by
  rw [formRatioField]

/-- Every coefficient ratio `L (Pi.single j 1) / L (Pi.single k 1)` with `L (Pi.single k 1) ≠ 0`
belongs to `LinearMap.formRatioField K L`. -/
theorem div_apply_single_mem_formRatioField [DecidableEq ι] (L : Module.Dual E (ι → E))
    (j : ι) {k : ι} (hk : L (Pi.single k 1) ≠ 0) :
    L (Pi.single j 1) / L (Pi.single k 1) ∈ formRatioField K L :=
  IntermediateField.subset_adjoin K _ ⟨j, k, hk, rfl⟩

/-- The coefficient-ratio field of the zero linear form is `⊥`. -/
@[simp]
theorem formRatioField_zero [DecidableEq ι] :
    formRatioField K (0 : Module.Dual E (ι → E)) = ⊥ := by
  have hempty :
      {r : E | ∃ j k : ι, (0 : Module.Dual E (ι → E)) (Pi.single k 1) ≠ 0 ∧
        r = (0 : Module.Dual E (ι → E)) (Pi.single j 1) /
          (0 : Module.Dual E (ι → E)) (Pi.single k 1)} = ∅ := by
    ext r; simp
  rw [formRatioField_def, hempty, IntermediateField.adjoin_empty]

/-- Projective scale invariance of `LinearMap.formRatioField` under nonzero scalar multiples. -/
theorem formRatioField_smul [DecidableEq ι] (L : Module.Dual E (ι → E)) {c : E} (hc : c ≠ 0) :
    formRatioField K (c • L) = formRatioField K L := by
  rw [formRatioField_def, formRatioField_def]
  congr 1; ext r
  constructor <;> rintro ⟨j, k, hk, rfl⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul] at hk ⊢
    exact ⟨j, k, right_ne_zero_of_mul hk, mul_div_mul_left _ _ hc⟩
  · refine ⟨j, k, by simp [mul_ne_zero hc hk], ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- Projective scale invariance of `LinearMap.formRatioField` under unit scalar multiples. -/
@[simp]
theorem formRatioField_units_smul [DecidableEq ι] (L : Module.Dual E (ι → E)) (c : Eˣ) :
    formRatioField K (c • L) = formRatioField K L := by
  rw [Units.smul_def]; exact formRatioField_smul K L c.ne_zero

/-- A linear form whose coefficients all lie in the image of `algebraMap K E` has trivial ratio
field `⊥`. -/
theorem formRatioField_eq_bot_of_mem_range [DecidableEq ι] {L : Module.Dual E (ι → E)}
    (hL : ∀ j : ι, L (Pi.single j 1) ∈ Set.range (algebraMap K E)) :
    formRatioField K L = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [formRatioField_def, IntermediateField.adjoin_le_iff]
  rintro r ⟨j, k, -, rfl⟩
  obtain ⟨aj, haj⟩ := hL j
  obtain ⟨ak, hak⟩ := hL k
  rw [← haj, ← hak, ← map_div₀ (algebraMap K E)]
  exact IntermediateField.algebraMap_mem ⊥ (aj / ak)

/-- The coefficient-ratio field of any coordinate projection `LinearMap.proj i` is `⊥`. -/
@[simp]
theorem formRatioField_proj [DecidableEq ι] (i : ι) :
    formRatioField K (LinearMap.proj (R := E) (φ := fun _ : ι ↦ E) i) = ⊥ := by
  refine formRatioField_eq_bot_of_mem_range K fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Pi.single_eq_of_ne (Ne.symm hji)]⟩

/-- For a finite index type `ι` and an algebraic extension `E / K`, `LinearMap.formRatioField K L`
is finite-dimensional over `K`. -/
theorem finiteDimensional_formRatioField [Algebra.IsAlgebraic K E] [Finite ι] [DecidableEq ι]
    (L : Module.Dual E (ι → E)) : FiniteDimensional K (formRatioField K L) := by
  let ratios : Set E :=
    {r : E | ∃ j k : ι, L (Pi.single k 1) ≠ 0 ∧ r = L (Pi.single j 1) / L (Pi.single k 1)}
  have hfin : ratios.Finite := by
    refine (Set.finite_range (fun p : ι × ι ↦ L (Pi.single p.1 1) / L (Pi.single p.2 1))).subset ?_
    rintro r ⟨j, k, -, rfl⟩; exact ⟨(j, k), rfl⟩
  have : Fintype ratios := hfin.fintype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

/-- Predicate asserting that the field generated over `K` by the coefficient ratios of a linear
form `L : Module.Dual E (ι → E)` is finite-dimensional of degree at most `D` over `K`. -/
def HasFormRatioDegLe (L : Module.Dual E (ι → E)) (D : ℕ) : Prop := by
  classical
  exact FiniteDimensional K (formRatioField K L) ∧ Module.finrank K (formRatioField K L) ≤ D

/-- Unfolding equation for `LinearMap.HasFormRatioDegLe`. -/
theorem hasFormRatioDegLe_def [DecidableEq ι] (L : Module.Dual E (ι → E)) (D : ℕ) :
    HasFormRatioDegLe K L D =
      (FiniteDimensional K (formRatioField K L) ∧ Module.finrank K (formRatioField K L) ≤ D) := by
  dsimp only [HasFormRatioDegLe]; congr!

/-- Equivalence characterization of `LinearMap.HasFormRatioDegLe`. -/
@[simp, grind =]
theorem hasFormRatioDegLe_iff [DecidableEq ι] (L : Module.Dual E (ι → E)) (D : ℕ) :
    HasFormRatioDegLe K L D ↔
      FiniteDimensional K (formRatioField K L) ∧ Module.finrank K (formRatioField K L) ≤ D := by
  rw [hasFormRatioDegLe_def]

end FormRatioField

section FormRatioFieldMono

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Monotonicity of `LinearMap.HasFormRatioDegLe` in the degree bound `D`. -/
theorem HasFormRatioDegLe.mono {L : Module.Dual E (ι → E)} {D₁ D₂ : ℕ}
    (h : HasFormRatioDegLe K L D₁) (hD : D₁ ≤ D₂) :
    HasFormRatioDegLe K L D₂ := by
  classical
  rw [hasFormRatioDegLe_iff] at h ⊢
  exact ⟨h.1, h.2.trans hD⟩

end FormRatioFieldMono

section FormRatioFieldAPI

variable (K : Type*) {E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Every linear form over a finite-dimensional extension `E / K` of degree at most `D` satisfies
`HasFormRatioDegLe K L D`. -/
theorem HasFormRatioDegLe.of_finiteDimensional [FiniteDimensional K E]
    (L : Module.Dual E (ι → E)) {D : ℕ} (hD : Module.finrank K E ≤ D) :
    HasFormRatioDegLe K L D := by
  classical
  rw [hasFormRatioDegLe_iff]
  exact ⟨inferInstance, (Submodule.finrank_le (formRatioField K L).toSubmodule).trans hD⟩

/-- Scale invariance of `LinearMap.HasFormRatioDegLe` under nonzero scalar multiples. -/
theorem hasFormRatioDegLe_smul_iff (L : Module.Dual E (ι → E)) {c : E} (hc : c ≠ 0) (D : ℕ) :
    HasFormRatioDegLe K (c • L) D ↔ HasFormRatioDegLe K L D := by
  classical
  rw [hasFormRatioDegLe_iff, hasFormRatioDegLe_iff, formRatioField_smul K L hc]

/-- Scale invariance of `LinearMap.HasFormRatioDegLe` under unit scalar multiples. -/
@[simp]
theorem hasFormRatioDegLe_units_smul (L : Module.Dual E (ι → E)) (c : Eˣ) (D : ℕ) :
    HasFormRatioDegLe K (c • L) D ↔ HasFormRatioDegLe K L D := by
  rw [Units.smul_def]; exact hasFormRatioDegLe_smul_iff K L c.ne_zero D

/-- A linear form defined over `K` (whose coefficients lie in the image of `algebraMap K E`) has
coefficient-ratio degree at most `1`. -/
theorem hasFormRatioDegLe_of_algebraMap [DecidableEq ι] {L : Module.Dual E (ι → E)}
    (hL : ∀ j : ι, L (Pi.single j 1) ∈ Set.range (algebraMap K E)) :
    HasFormRatioDegLe K L 1 := by
  rw [hasFormRatioDegLe_iff, formRatioField_eq_bot_of_mem_range K hL]
  exact ⟨(IntermediateField.botEquiv (F := K) (E := E)).symm.toLinearEquiv.finiteDimensional,
    by rw [IntermediateField.finrank_bot]⟩

/-- The zero linear form satisfies `HasFormRatioDegLe K 0 D` for every `1 ≤ D`. -/
theorem hasFormRatioDegLe_zero {D : ℕ} (hD : 1 ≤ D) :
    HasFormRatioDegLe K (0 : Module.Dual E (ι → E)) D := by
  classical
  exact (hasFormRatioDegLe_of_algebraMap K fun _ ↦ ⟨0, by simp⟩).mono hD

/-- Coordinate projections satisfy `HasFormRatioDegLe K (LinearMap.proj i) D` for every `1 ≤ D`. -/
theorem hasFormRatioDegLe_proj (i : ι) {D : ℕ} (hD : 1 ≤ D) :
    HasFormRatioDegLe K (LinearMap.proj (R := E) (φ := fun _ : ι ↦ E) i) D := by
  classical
  rw [hasFormRatioDegLe_iff, formRatioField_proj]
  exact ⟨(IntermediateField.botEquiv (F := K) (E := E)).symm.toLinearEquiv.finiteDimensional,
    by rw [IntermediateField.finrank_bot]; exact hD⟩

end FormRatioFieldAPI

section FormRatioWitnesses

/-- Concrete positive witness: the rational form `X₀ - X₁` on `Fin 2 → ℚ` satisfies
`HasFormRatioDegLe ℚ _ 1`. -/
theorem hasFormRatioDegLe_sub_proj_rat :
    HasFormRatioDegLe ℚ
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 -
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) 1 :=
  HasFormRatioDegLe.of_finiteDimensional ℚ _ (by simp)

/-- Concrete negative witness: the quadratic form `X₀ - √2 · X₁` on `Fin 2 → ℚ⟮√2⟯` fails
`HasFormRatioDegLe ℚ _ 1` because `[ℚ⟮√2⟯ : ℚ] = 2 > 1`. -/
theorem not_hasFormRatioDegLe_sqrt_two :
    let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
    ¬ HasFormRatioDegLe ℚ
        (LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 0 -
          a • LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 1) 1 := by
  intro F a hdeg
  rw [hasFormRatioDegLe_iff] at hdeg
  set L : Module.Dual F (Fin 2 → F) :=
    LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 0 -
      a • LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 1
  have hc0 : L (Pi.single (0 : Fin 2) 1) = 1 := by simp [L]
  have hc1 : L (Pi.single (1 : Fin 2) 1) = -a := by simp [L]
  have ha_mem : a ∈ formRatioField ℚ L := by
    have hneg : -a ∈ formRatioField ℚ L := by
      simpa [hc0, hc1] using
        div_apply_single_mem_formRatioField ℚ L (1 : Fin 2) (k := (0 : Fin 2)) (by simp [hc0])
    simpa using (formRatioField ℚ L).neg_mem hneg
  have hli : LinearIndependent ℚ ![(1 : formRatioField ℚ L), ⟨a, ha_mem⟩] := by
    refine linearIndependent_fin2.mpr ⟨fun h ↦ ?_, fun q h ↦ ?_⟩
    · have hval : Real.sqrt 2 = 0 := congrArg (fun z : formRatioField ℚ L ↦ (z.1 : ℝ)) h
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    · have hval : (q : ℝ) * Real.sqrt 2 = 1 := by
        have h0 := congrArg (fun z : formRatioField ℚ L ↦ (z.1 : ℝ)) h
        simpa [Algebra.smul_def, a] using h0
      have hsq : (q : ℝ) ^ 2 * 2 = 1 := by
        calc (q : ℝ) ^ 2 * 2 = (q : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = ((q : ℝ) * Real.sqrt 2) ^ 2 := by ring
          _ = 1 := by rw [hval]; ring
      have hq : q ^ 2 * 2 = 1 := by exact_mod_cast hsq
      have hrat : (q.num : ℤ) ^ 2 * 2 = (q.den : ℤ) ^ 2 := by
        have hnum : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        rw [hnum, div_pow] at hq
        have hmul : (q.num : ℚ) ^ 2 * 2 = (q.den : ℚ) ^ 2 := by
          field_simp [hden] at hq; linarith
        exact_mod_cast hmul
      have hdvd2 : (2 : ℤ) ∣ (q.den : ℤ) :=
        Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ (q.den : ℤ) ^ 2 from
          ⟨(q.num : ℤ) ^ 2, by linarith⟩)
      obtain ⟨k, hk⟩ := hdvd2
      have hnum2 : (2 : ℤ) ∣ (q.num : ℤ) :=
        Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ (q.num : ℤ) ^ 2 from
          ⟨k ^ 2, by rw [hk] at hrat; linarith⟩)
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have h2num : 2 ∣ q.num.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hnum2; simpa using this
      have h2den : 2 ∣ q.den := by
        have := Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩; simpa using this
      have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2num h2den
      omega
  have : FiniteDimensional ℚ (formRatioField ℚ L) := hdeg.1
  have h2 : 2 ≤ Module.finrank ℚ (formRatioField ℚ L) := by
    simpa using hli.fintype_card_le_finrank
  omega

/-- Non-vacuity witness: there exists a nonzero linear form over a nontrivial `ℚ`-algebra
satisfying `HasFormRatioDegLe ℚ L 1`. -/
theorem exists_nontrivial_hasFormRatioDegLe :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Nontrivial E)
      (L : Module.Dual E (Fin 2 → E)), L ≠ 0 ∧ HasFormRatioDegLe ℚ L 1 :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance,
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 -
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1,
    fun h ↦ one_ne_zero (α := ℚ) (by simpa using LinearMap.congr_fun h ![1, 0]),
    hasFormRatioDegLe_sub_proj_rat⟩

/-- Non-tautology witness: there exists a linear form over a nontrivial `ℚ`-algebra failing
`HasFormRatioDegLe ℚ L 1`. -/
theorem exists_nontrivial_not_hasFormRatioDegLe :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Nontrivial E)
      (L : Module.Dual E (Fin 2 → E)), ¬ HasFormRatioDegLe ℚ L 1 := by
  let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
  let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
  exact ⟨F, inferInstance, inferInstance, inferInstance,
    LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 0 -
      a • LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 1,
    not_hasFormRatioDegLe_sqrt_two⟩

end FormRatioWitnesses

/-! ### standard Lean axioms Coefficient Matrix of a Family of Linear Forms -/

section CoeffMatrix

variable {E ι : Type*} [CommRing E]

/-- The square coefficient matrix of a family `L : ι → Module.Dual E (ι → E)` of linear forms,
whose `(i, j)` entry is `L i (Pi.single j 1)`. -/
def coeffMatrix [DecidableEq ι] (L : ι → Module.Dual E (ι → E)) : Matrix ι ι E :=
  Matrix.of fun i j ↦ L i (Pi.single j 1)

/-- The `(i, j)` entry of `coeffMatrix L` is `L i (Pi.single j 1)`. -/
@[simp]
theorem coeffMatrix_apply [DecidableEq ι] (L : ι → Module.Dual E (ι → E)) (i j : ι) :
    coeffMatrix L i j = L i (Pi.single j 1) := by
  rw [coeffMatrix]; rfl

/-- Scaling the `i`-th linear form by `c i` multiplies `det (coeffMatrix L)` by `∏ i, c i`. -/
theorem det_coeffMatrix_smul [Fintype ι] [DecidableEq ι]
    (c : ι → E) (L : ι → Module.Dual E (ι → E)) :
    (coeffMatrix (fun i ↦ c i • L i)).det = (∏ i : ι, c i) * (coeffMatrix L).det := by
  have hmat : coeffMatrix (fun i ↦ c i • L i) = Matrix.diagonal c * coeffMatrix L := by
    ext i j; simp [coeffMatrix, Matrix.diagonal_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

/-- Over a field `F`, `det (coeffMatrix L) ≠ 0` if and only if `L` is `F`-linearly independent. -/
theorem det_coeffMatrix_ne_zero_iff {F : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (L : ι → Module.Dual F (ι → F)) :
    (coeffMatrix L).det ≠ 0 ↔ LinearIndependent F L := by
  have hrow : ∀ c : ι → F,
      Matrix.vecMul c (coeffMatrix L) = 0 ↔ ∑ i : ι, c i • L i = 0 := fun c ↦ by
    constructor
    · intro h
      refine LinearMap.ext fun x ↦ ?_
      rw [show x = ∑ j : ι, x j • Pi.single j (1 : F) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
        LinearMap.zero_apply]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (x j * ·) ?_
      have hj := congrFun h j
      simpa [Matrix.vecMul, dotProduct, coeffMatrix] using hj
    · intro h
      ext j
      have hj := LinearMap.congr_fun h (Pi.single j 1)
      simpa [Matrix.vecMul, dotProduct, coeffMatrix, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul] using hj
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : Matrix.vecMul c (coeffMatrix L) = 0 := (hrow c).mpr hc
    have h0 : c = 0 := by
      have := congrArg (fun v ↦ Matrix.vecMul v (coeffMatrix L)⁻¹) hmul
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.vecMul_one, Matrix.zero_vecMul] at this
      exact this
    intro i; exact congrFun h0 i
  · intro hLI hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rwa [Matrix.det_transpose] : (Matrix.transpose (coeffMatrix L)).det = 0)
    have hmul : Matrix.vecMul v (coeffMatrix L) = 0 := by
      rwa [Matrix.mulVec_transpose] at hv0
    have hsum : ∑ i : ι, v i • L i = 0 := (hrow v).mp hmul
    exact hv_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hLI v hsum i)

end CoeffMatrix

end LinearMap

/-! ### standard Lean axioms Normalized Determinant Factor -/

namespace NumberField

section DetNormFactor

variable {K F ι : Type*} [Field K] [NumberField K] [Field F] [Fintype ι] [DecidableEq ι]
variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
variable (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
variable (L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))

/-- The local normalized determinant factor
$$\prod_{v \in S_\infty} \left(\frac{|\det(L_v)|_{w_v}}{\prod_i \|L_{v,i}\|_{w_v}}\right)^{d_v}
  \cdot \prod_{v \in S_{\mathrm{fin}}} \frac{|\det(L_v)|_{w_v}}{\prod_i \|L_{v,i}\|_{w_v}}$$
appearing in the Evertse–Schlickewei Quantitative Subspace Theorem. It is projectively invariant
under nonzero scaling of every linear form `L v.1 i`. -/
noncomputable def detNormFactor : ℝ :=
  (∏ v ∈ Sinf,
    (w v.1 (LinearMap.coeffMatrix (L v.1)).det /
      ∏ i : ι, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
    ∏ v ∈ Sfin,
      w v.1 (LinearMap.coeffMatrix (L v.1)).det /
        ∏ i : ι, LinearMap.absNorm (w v.1) (L v.1 i)

/-- Unfolding equation for `NumberField.detNormFactor`. -/
theorem detNormFactor_def :
    detNormFactor Sinf Sfin w L =
      (∏ v ∈ Sinf,
        (w v.1 (LinearMap.coeffMatrix (L v.1)).det /
          ∏ i : ι, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
        ∏ v ∈ Sfin,
          w v.1 (LinearMap.coeffMatrix (L v.1)).det /
            ∏ i : ι, LinearMap.absNorm (w v.1) (L v.1 i) := by
  rw [detNormFactor]

/-- Over empty sets of infinite and finite places, `NumberField.detNormFactor` equals `1`. -/
@[simp]
theorem detNormFactor_empty : detNormFactor (K := K) ∅ ∅ w L = 1 := by
  simp [detNormFactor_def]

/-- `NumberField.detNormFactor` is non-negative. -/
theorem detNormFactor_nonneg : 0 ≤ detNormFactor Sinf Sfin w L := by
  rw [detNormFactor_def]
  exact mul_nonneg
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg
      (div_nonneg (apply_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ LinearMap.absNorm_nonneg _ _)) _)
    (Finset.prod_nonneg fun v _ ↦
      div_nonneg (apply_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ LinearMap.absNorm_nonneg _ _))

/-- `NumberField.detNormFactor` is strictly positive whenever the linear forms at every place in
`Sinf` and `Sfin` are linearly independent. -/
theorem detNormFactor_pos {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    {L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F)}
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) :
    0 < detNormFactor Sinf Sfin w L := by
  rw [detNormFactor_def]
  refine mul_pos (Finset.prod_pos fun v hv ↦ pow_pos ?_ _) (Finset.prod_pos fun v hv ↦ ?_)
  · exact div_pos
      ((w v.1).pos ((LinearMap.det_coeffMatrix_ne_zero_iff (L v.1)).mpr (hLInf v hv)))
      (Finset.prod_pos fun i _ ↦ LinearMap.absNorm_pos_of_ne_zero _ ((hLInf v hv).ne_zero i))
  · exact div_pos
      ((w v.1).pos ((LinearMap.det_coeffMatrix_ne_zero_iff (L v.1)).mpr (hLFin v hv)))
      (Finset.prod_pos fun i _ ↦ LinearMap.absNorm_pos_of_ne_zero _ ((hLFin v hv).ne_zero i))

/-- Projective scale invariance of `NumberField.detNormFactor` under nonzero rescaling of every
linear form `L v.1 i`. -/
theorem detNormFactor_smul {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    {L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F)}
    (c : AbsoluteValue K ℝ → ι → F)
    (hcInf : ∀ v ∈ Sinf, ∀ i : ι, c v.1 i ≠ 0)
    (hcFin : ∀ v ∈ Sfin, ∀ i : ι, c v.1 i ≠ 0) :
    detNormFactor Sinf Sfin w (fun a i ↦ c a i • L a i) = detNormFactor Sinf Sfin w L := by
  have hfac (a : AbsoluteValue K ℝ) (hc : ∀ i : ι, c a i ≠ 0) :
      w a (LinearMap.coeffMatrix (fun i ↦ c a i • L a i)).det /
          ∏ i : ι, LinearMap.absNorm (w a) (c a i • L a i) =
        w a (LinearMap.coeffMatrix (L a)).det /
          ∏ i : ι, LinearMap.absNorm (w a) (L a i) := by
    rw [LinearMap.det_coeffMatrix_smul, map_mul, AbsoluteValue.map_prod]
    simp_rw [LinearMap.absNorm_smul]
    rw [Finset.prod_mul_distrib]
    exact mul_div_mul_left _ _ (Finset.prod_pos fun i _ ↦ (w a).pos (hc i)).ne'
  rw [detNormFactor_def, detNormFactor_def]
  congr 1
  · refine Finset.prod_congr rfl fun v hv ↦ congrArg (· ^ v.mult) (hfac v.1 (hcInf v hv))
  · exact Finset.prod_congr rfl fun v hv ↦ hfac v.1 (hcFin v hv)

end DetNormFactor

/-! ### Base Cases (under standard Lean axioms) -/

section BaseCases

/-- Under standard Lean axioms, empty-place-set base case of the Quantitative Subspace Theorem:
when `Sinf = ∅` and
`Sfin = ∅`, `normApproxProd = 1 = detNormFactor` while `p.mulHeight ^ (-n - ε) ≤ 1`, so the empty
collection `ℋ = ∅` (of cardinality `0 ≤ 1`) covers every solution for any `B₀ ≥ 1`. -/
theorem quantitative_subspace_empty {K F : Type*} [Field K] [NumberField K] [Field F]
    [Algebra K F] {n : ℕ} (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
      ℋ.card ≤ 1 ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ p : Projectivization K (Fin n → K),
        normApproxProd ∅ ∅ w L p.rep <
          detNormFactor ∅ ∅ w L * p.mulHeight ^ (-(n : ℝ) - ε) →
        ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  refine ⟨∅, by simp, by simp, fun p hp ↦ ?_⟩
  rw [normApproxProd_empty, detNormFactor_empty, one_mul] at hp
  have hexp : -(n : ℝ) - ε ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : p.mulHeight ^ (-(n : ℝ) - ε) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le p.one_le_mulHeight hexp).trans_eq (Real.rpow_zero _)
  linarith

/-- Under standard Lean axioms, small-height Northcott base case: for `2 ≤ n` and any height bound
`B : ℝ`, all
projective points `p : Projectivization K (Fin n → K)` with `p.absMulHeight ≤ B` lie in a finite
union of proper `K`-rational hyperplanes. -/
theorem exists_finset_hyperplanes_covering_absMulHeight_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) (B : ℝ) :
    ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
      (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ p : Projectivization K (Fin n → K), p.absMulHeight ≤ B →
        ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  classical
  have hfin : {p : Projectivization K (Fin n → K) | p.absMulHeight ≤ B}.Finite :=
    Projectivization.finite_absMulHeight_le B
  have hex : ∀ p : Projectivization K (Fin n → K),
      ∃ φ : Module.Dual K (Fin n → K), φ ≠ 0 ∧ p.MemHyperplane φ := fun p ↦ by
    have hne : Submodule.span K ({p.rep} : Set (Fin n → K)) ≠ ⊤ := fun htop ↦ by
      have hle : Module.finrank K (Submodule.span K ({p.rep} : Set (Fin n → K))) ≤ 1 := by
        simpa using finrank_span_le_card (R := K) ({p.rep} : Set (Fin n → K))
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
      omega
    obtain ⟨φ, hφ, hle⟩ := Projectivization.exists_ne_zero_le_ker_of_ne_top hne
    exact ⟨φ, hφ, (Projectivization.memHyperplane_iff φ p).mpr
      (hle (Submodule.subset_span (Set.mem_singleton _)))⟩
  choose φOf hφOf_ne hφOf_mem using hex
  refine ⟨hfin.toFinset.image φOf, fun φ hφ ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hφ; exact hφOf_ne q
  · exact ⟨φOf p, Finset.mem_image_of_mem φOf (hfin.mem_toFinset.mpr hp), hφOf_mem p⟩

end BaseCases

end NumberField

/-! ### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

section SharpnessHelpers

private lemma ratInfinitePlace_apply_real (q : ℚ) : Rat.infinitePlace q = |(q : ℝ)| := by
  rw [Rat.infinitePlace_apply, Rat.cast_abs]

private lemma algebraMap_rat_intermediateField (F : IntermediateField ℚ ℝ) (q : ℚ) :
    (algebraMap F ℝ) ((algebraMap ℚ F) q) = (q : ℝ) := by
  rw [← IsScalarTower.algebraMap_apply ℚ F ℝ]; rfl

private lemma iSup_ratInfinitePlace_fin_two (x : Fin 2 → ℚ) :
    (⨆ j : Fin 2, Rat.infinitePlace (x j)) = max |(x 0 : ℝ)| |(x 1 : ℝ)| :=
  le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> simp)
    (max_le (ratInfinitePlace_apply_real (x 0) ▸ le_ciSup (f := fun j ↦ Rat.infinitePlace (x j))
        (Finite.bddAbove_range _) 0)
      (ratInfinitePlace_apply_real (x 1) ▸ le_ciSup (f := fun j ↦ Rat.infinitePlace (x j))
        (Finite.bddAbove_range _) 1))

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | n + 1 => let (p, q) := pellPair n; (3 * p + 4 * q, 2 * p + 3 * q)

private lemma pellPair_sq_eq (n : ℕ) :
    ((pellPair n).1 : ℝ) ^ 2 - 2 * ((pellPair n).2 : ℝ) ^ 2 = 1 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih =>
    simp only [pellPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linear_combination ih

private lemma pellPair_pos (n : ℕ) : 0 < (pellPair n).1 ∧ 0 < (pellPair n).2 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih => simp only [pellPair]; omega

private lemma pellPair_snd_lt_fst (n : ℕ) : (pellPair n).2 < (pellPair n).1 := by
  have hsq := pellPair_sq_eq n
  have h1 : (0 : ℝ) < (pellPair n).1 := Nat.cast_pos.mpr (pellPair_pos n).1
  have h2 : (0 : ℝ) < (pellPair n).2 := Nat.cast_pos.mpr (pellPair_pos n).2
  exact_mod_cast (show ((pellPair n).2 : ℝ) < (pellPair n).1 by nlinarith)

private lemma pellPair_fst_strictMono : StrictMono (fun n ↦ (pellPair n).1) :=
  strictMono_nat_of_lt_succ fun n ↦ by have := pellPair_pos n; simp only [pellPair]; omega

private lemma pellPair_snd_strictMono : StrictMono (fun n ↦ (pellPair n).2) :=
  strictMono_nat_of_lt_succ fun n ↦ by have := pellPair_pos n; simp only [pellPair]; omega

private lemma pellPair_sub_sqrt_two (n : ℕ) :
    ((pellPair n).1 : ℝ) - Real.sqrt 2 * ((pellPair n).2 : ℝ) =
      (((pellPair n).1 : ℝ) + Real.sqrt 2 * ((pellPair n).2 : ℝ))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination pellPair_sq_eq n - ((pellPair n).2 : ℝ) ^ 2 * h2)

private lemma pellPair_abs_sub_sqrt_two (n : ℕ) :
    |((pellPair n).1 : ℝ) - Real.sqrt 2 * ((pellPair n).2 : ℝ)| =
      (((pellPair n).1 : ℝ) + Real.sqrt 2 * ((pellPair n).2 : ℝ))⁻¹ := by
  rw [pellPair_sub_sqrt_two, abs_of_pos]
  have := Nat.cast_pos (α := ℝ).mpr (pellPair_pos n).1
  have := Nat.cast_pos (α := ℝ).mpr (pellPair_pos n).2; positivity

private lemma pellPair_gcd_eq_one (n : ℕ) :
    Finset.univ.gcd (![((pellPair n).1 : ℤ), ((pellPair n).2 : ℤ)] : Fin 2 → ℤ) = (1 : ℤ) := by
  have hsqZ : ((pellPair n).1 : ℤ) ^ 2 - 2 * ((pellPair n).2 : ℤ) ^ 2 = 1 := by
    exact_mod_cast pellPair_sq_eq n
  set g : ℤ := Finset.univ.gcd (![((pellPair n).1 : ℤ), ((pellPair n).2 : ℤ)] : Fin 2 → ℤ)
  have h0 : g ∣ ((pellPair n).1 : ℤ) :=
    Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2))
  have h1 : g ∣ ((pellPair n).2 : ℤ) :=
    Finset.gcd_dvd (Finset.mem_univ (1 : Fin 2))
  have hdvd1 : g ∣ 1 := by
    rw [← hsqZ]
    exact dvd_sub (dvd_pow h0 (by decide)) (dvd_mul_of_dvd_right (dvd_pow h1 (by decide)) 2)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h | h
  · exact h
  · have hnorm : _root_.normalize g = g := Finset.normalize_gcd
    rw [h, Int.normalize_of_nonpos (by norm_num)] at hnorm; norm_num at hnorm

private lemma pellPair_mulHeight_eq (n : ℕ) :
    Height.mulHeight (![((pellPair n).1 : ℚ), ((pellPair n).2 : ℚ)] : Fin 2 → ℚ) =
      ((pellPair n).1 : ℝ) := by
  have h := Rat.mulHeight_eq_max_abs_of_gcd_eq_one (pellPair_gcd_eq_one n)
  have heq : (((↑) : ℤ → ℚ) ∘ (![((pellPair n).1 : ℤ), ((pellPair n).2 : ℤ)] : Fin 2 → ℤ)) =
      (![((pellPair n).1 : ℚ), ((pellPair n).2 : ℚ)] : Fin 2 → ℚ) := by
    ext i; fin_cases i <;> simp
  rw [heq] at h
  rw [h]
  let z : Fin 2 → ℤ := ![((pellPair n).1 : ℤ), ((pellPair n).2 : ℤ)]
  have hsup : (⨆ i : Fin 2, |z i|) = ((pellPair n).1 : ℤ) := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · simp [z]
      · simp only [z, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          abs_of_nonneg (Int.natCast_nonneg _)]
        exact Int.ofNat_le.mpr (pellPair_snd_lt_fst n).le
    · have h0 := le_ciSup (f := fun i : Fin 2 ↦ |z i|) (Finite.bddAbove_range _) (0 : Fin 2)
      simpa [z] using h0
  change ((⨆ i : Fin 2, |z i| : ℤ) : ℝ) = ((pellPair n).1 : ℝ)
  rw [hsup]; simp

private lemma pellPair_vec_ne_zero (n : ℕ) :
    (![((pellPair n).1 : ℚ), ((pellPair n).2 : ℚ)] : Fin 2 → ℚ) ≠ 0 :=
  fun h ↦ Nat.cast_ne_zero.mpr (pellPair_pos n).2.ne' (congrFun h 1)

private lemma exists_pellPair_large_not_memHyperplane
    (ℋ : Finset (Module.Dual ℚ (Fin 2 → ℚ))) (hℋ : ∀ φ ∈ ℋ, φ ≠ 0) (B : ℝ) :
    ∃ n : ℕ, B ≤ ((pellPair n).1 : ℝ) ∧
      ∀ φ ∈ ℋ, ¬ (Projectivization.mk ℚ
        (![((pellPair n).1 : ℚ), ((pellPair n).2 : ℚ)] : Fin 2 → ℚ)
        (pellPair_vec_ne_zero n)).MemHyperplane φ := by
  classical
  have hanti : StrictAnti (fun n ↦ ((pellPair n).1 : ℝ) / ((pellPair n).2 : ℝ) - Real.sqrt 2) := by
    intro m n hmn; dsimp only
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiff (k : ℕ) : ((pellPair k).1 : ℝ) / ((pellPair k).2 : ℝ) - Real.sqrt 2 =
        (((pellPair k).2 : ℝ) * (((pellPair k).1 : ℝ) + Real.sqrt 2 * ((pellPair k).2 : ℝ)))⁻¹ := by
      have hqk : (0 : ℝ) < (pellPair k).2 := Nat.cast_pos.mpr (pellPair_pos k).2
      have hpk : (0 : ℝ) < (pellPair k).1 := Nat.cast_pos.mpr (pellPair_pos k).1
      rw [div_sub' hqk.ne', mul_comm ((pellPair k).2 : ℝ) (Real.sqrt 2), pellPair_sub_sqrt_two k]
      field_simp [hqk.ne', (show 0 < ((pellPair k).1 : ℝ) + Real.sqrt 2 * ((pellPair k).2 : ℝ) by
        positivity).ne']
    rw [hdiff n, hdiff m]
    have hqm : (0 : ℝ) < (pellPair m).2 := Nat.cast_pos.mpr (pellPair_pos m).2
    have hpm : (0 : ℝ) < (pellPair m).1 := Nat.cast_pos.mpr (pellPair_pos m).1
    have hpm_lt : ((pellPair m).1 : ℝ) < (pellPair n).1 :=
      Nat.cast_lt.mpr (pellPair_fst_strictMono hmn)
    have hqm_lt : ((pellPair m).2 : ℝ) < (pellPair n).2 :=
      Nat.cast_lt.mpr (pellPair_snd_strictMono hmn)
    exact inv_strictAnti₀ (by positivity)
      (mul_lt_mul'' hqm_lt (by nlinarith) hqm.le (by positivity))
  have hinj : Function.Injective (fun n : ℕ ↦ ((pellPair n).1 : ℚ) / ((pellPair n).2 : ℚ)) :=
    fun m n hmn ↦ hanti.injective <| by
      have hq := congrArg ((↑) : ℚ → ℝ) hmn; simp only [Rat.cast_div, Rat.cast_natCast] at hq
      change ((pellPair m).1 : ℝ) / ((pellPair m).2 : ℝ) - Real.sqrt 2 = _; rw [hq]
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hinjN :
      Function.Injective (fun k : ℕ ↦ ((pellPair (N + k)).1 : ℚ) / ((pellPair (N + k)).2 : ℚ)) :=
    fun a b hab ↦ Nat.add_left_cancel (hinj hab)
  let rootOf (φ : Module.Dual ℚ (Fin 2 → ℚ)) : ℚ :=
    -(φ (Pi.single 1 1)) / (φ (Pi.single 0 1))
  obtain ⟨_, ⟨k, rfl⟩, hk_notMem⟩ :=
    (Set.infinite_range_of_injective hinjN).exists_notMem_finset (ℋ.image rootOf)
  refine ⟨N + k, ?_, fun φ hφ hmem ↦ ?_⟩
  · have hNk : N ≤ (pellPair (N + k)).1 :=
      (Nat.le_add_right N k).trans (pellPair_fst_strictMono.id_le (N + k))
    exact hN.le.trans (Nat.cast_le.mpr hNk)
  · rw [Projectivization.memHyperplane_mk] at hmem
    have hexpand : φ (![((pellPair (N + k)).1 : ℚ), ((pellPair (N + k)).2 : ℚ)] : Fin 2 → ℚ) =
        ((pellPair (N + k)).1 : ℚ) * φ (Pi.single 0 1) +
          ((pellPair (N + k)).2 : ℚ) * φ (Pi.single 1 1) := by
      have hv : (![((pellPair (N + k)).1 : ℚ), ((pellPair (N + k)).2 : ℚ)] : Fin 2 → ℚ) =
          ((pellPair (N + k)).1 : ℚ) • Pi.single 0 1 +
            ((pellPair (N + k)).2 : ℚ) • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hexpand] at hmem
    have hq_ne : ((pellPair (N + k)).2 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pellPair_pos (N + k)).2.ne'
    have h0_ne : φ (Pi.single 0 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at hmem
      have h1 : φ (Pi.single 1 1) = 0 := (mul_eq_zero.mp hmem).resolve_left hq_ne
      apply hℋ φ hφ
      refine LinearMap.ext fun y ↦ ?_
      have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hy, map_add, map_smul, map_smul, h0, h1]; simp
    have hratio : ((pellPair (N + k)).1 : ℚ) / ((pellPair (N + k)).2 : ℚ) = rootOf φ := by
      dsimp only [rootOf]
      rw [div_eq_div_iff hq_ne h0_ne]; linarith
    exact hk_notMem (Finset.mem_image.mpr ⟨φ, hφ, hratio.symm⟩)

private lemma absNorm_sub_sqrt_two_proj :
    let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
    LinearMap.absNorm ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
      (LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 0 -
        a • LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 1) = Real.sqrt 2 := by
  intro F a
  rw [LinearMap.absNorm_def]
  refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
  · fin_cases j
    · simp
    · simp [a, abs_of_nonneg (Real.sqrt_nonneg 2)]
  · have h1 := le_ciSup
      (f := fun j : Fin 2 ↦ ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
        ((LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 0 -
          a • LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) 1) (Pi.single j 1)))
      (Finite.bddAbove_range _) (1 : Fin 2)
    simpa [a, abs_of_nonneg (Real.sqrt_nonneg 2)] using h1

private lemma absMulHeight_rat_eq_mulHeight {n : ℕ} (p : Projectivization ℚ (Fin n → ℚ)) :
    p.absMulHeight = p.mulHeight := by
  rw [Projectivization.absMulHeight_def, Module.finrank_self]; simp

private lemma exists_hyperplane_ratio_of_fin_three_cover
    (ℋ : Finset (Module.Dual ℚ (Fin 3 → ℚ))) (hℋ_ne : ∀ φ ∈ ℋ, φ ≠ 0) (r : ℚ) (m₀ : ℕ)
    (hcov : ∀ m : ℕ, m₀ ≤ m → ∃ φ ∈ ℋ, φ (![r, 1, (m : ℚ)] : Fin 3 → ℚ) = 0) :
    ∃ φ ∈ ℋ, φ (Pi.single 0 1) ≠ 0 ∧ -(φ (Pi.single 1 1)) / φ (Pi.single 0 1) = r := by
  choose f hf_mem hf_zero using fun j : Fin (ℋ.card + 1) ↦ hcov (m₀ + j.1) (Nat.le_add_right _ _)
  have hnotinj : ¬ Function.Injective (fun j : Fin (ℋ.card + 1) ↦ (⟨f j, hf_mem j⟩ : ℋ)) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
  dsimp only [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨j₁, j₂, hfeq, hjne⟩ := hnotinj
  set φ : Module.Dual ℚ (Fin 3 → ℚ) := f j₁
  have hφ_mem : φ ∈ ℋ := hf_mem j₁
  have hz1 : φ (![r, 1, ((m₀ + j₁.1 : ℕ) : ℚ)] : Fin 3 → ℚ) = 0 := hf_zero j₁
  have hz2 : φ (![r, 1, ((m₀ + j₂.1 : ℕ) : ℚ)] : Fin 3 → ℚ) = 0 := by
    rw [show φ = f j₂ from congrArg Subtype.val hfeq]; exact hf_zero j₂
  have hexpand (m : ℕ) :
      φ (![r, 1, (m : ℚ)] : Fin 3 → ℚ) =
        r * φ (Pi.single 0 1) + φ (Pi.single 1 1) + (m : ℚ) * φ (Pi.single 2 1) := by
    have hv : (![r, 1, (m : ℚ)] : Fin 3 → ℚ) =
        r • Pi.single 0 1 + (1 : ℚ) • Pi.single 1 1 + (m : ℚ) • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, one_mul]
  rw [hexpand] at hz1 hz2
  have hdiff : (((m₀ + j₁.1 : ℕ) : ℚ) - ((m₀ + j₂.1 : ℕ) : ℚ)) * φ (Pi.single 2 1) = 0 := by
    linarith
  have hne_diff : (((m₀ + j₁.1 : ℕ) : ℚ) - ((m₀ + j₂.1 : ℕ) : ℚ)) ≠ 0 := by
    intro h0
    have hnat : m₀ + j₁.1 = m₀ + j₂.1 := by exact_mod_cast sub_eq_zero.mp h0
    exact hjne (Fin.ext (Nat.add_left_cancel hnat))
  have hc2 : φ (Pi.single 2 1) = 0 := (mul_eq_zero.mp hdiff).resolve_left hne_diff
  rw [hc2, mul_zero, add_zero] at hz1
  have hc0 : φ (Pi.single 0 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hz1
    apply hℋ_ne φ hφ_mem
    refine LinearMap.ext fun y ↦ ?_
    have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    rw [hy, map_add, map_add, map_smul, map_smul, map_smul, h0, hz1, hc2]; simp
  refine ⟨φ, hφ_mem, hc0, ?_⟩
  rw [div_eq_iff hc0]; linarith

end SharpnessHelpers

namespace Rat

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: `0 < ε` cannot be relaxed to
`ε = 0` in the
Quantitative Subspace Theorem. Over `ℚ` with `F = ℚ⟮√2⟯`, `Sinf = {Rat.infinitePlace}`,
`Sfin = ∅`, and linearly independent forms `X₀ - √2 · X₁` and `X₁`, for every height threshold
`B : ℝ` and every finite collection `ℋ` of nonzero rational linear forms, there exists a Pell
solution `p ∈ ℙ(ℚ²)` with `B ≤ p.absMulHeight` satisfying the strict determinant-normalized
`ε = 0` inequality outside all hyperplanes of `ℋ`. -/
theorem not_quantitative_subspace_eps_zero (B : ℝ) :
    let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
    let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ :=
      fun _ ↦ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F
    let L : AbsoluteValue ℚ ℝ → Fin 2 → Module.Dual F (Fin 2 → F) :=
      fun _ ↦ ![LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2),
        LinearMap.proj (R := F) (1 : Fin 2)]
    ¬ ∃ ℋ : Finset (Module.Dual ℚ (Fin 2 → ℚ)),
        (∀ φ ∈ ℋ, φ ≠ 0) ∧
        ∀ p : Projectivization ℚ (Fin 2 → ℚ),
          B ≤ p.absMulHeight →
          normApproxProd {Rat.infinitePlace} ∅ w L p.rep <
            detNormFactor {Rat.infinitePlace} ∅ w L * p.mulHeight ^ (-(2 : ℝ) - 0) →
          ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  intro F a w L
  rintro ⟨ℋ, hℋ_ne, hℋ_cov⟩
  obtain ⟨n, hBn, hn_notMem⟩ := exists_pellPair_large_not_memHyperplane ℋ hℋ_ne B
  set pv := pellPair n
  set x : Fin 2 → ℚ := ![(pv.1 : ℚ), (pv.2 : ℚ)]
  set pt : Projectivization ℚ (Fin 2 → ℚ) := Projectivization.mk ℚ x (pellPair_vec_ne_zero n)
  have hHpt : pt.mulHeight = (pv.1 : ℝ) := by
    rw [Projectivization.mulHeight_mk (pellPair_vec_ne_zero n)]
    exact pellPair_mulHeight_eq n
  have hBpt : B ≤ pt.absMulHeight := by
    rw [absMulHeight_rat_eq_mulHeight, hHpt]; exact hBn
  have hLies : (w Rat.infinitePlace.1).LiesOver Rat.infinitePlace.1 :=
    ⟨AbsoluteValue.ext fun q ↦ by
      change |algebraMap F ℝ (algebraMap ℚ F q)| = Rat.infinitePlace q
      rw [algebraMap_rat_intermediateField, ratInfinitePlace_apply_real]⟩
  have hrep_eq : normApproxProd {Rat.infinitePlace} ∅ w L pt.rep =
      normApproxProd {Rat.infinitePlace} ∅ w L x := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℚ x (pellPair_vec_ne_zero n)
    rw [← hc, Units.smul_def,
      normApproxProd_smul (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hLies)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim) c.ne_zero]
  have hdet :
      LinearMap.coeffMatrix (L Rat.infinitePlace.1) = Matrix.of ![![(1 : F), -a], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, LinearMap.coeffMatrix]
  have hdet_val : (LinearMap.coeffMatrix (L Rat.infinitePlace.1)).det = 1 := by
    rw [hdet, Matrix.det_fin_two]; simp
  have hdetF : detNormFactor {Rat.infinitePlace} ∅ w L = (Real.sqrt 2)⁻¹ := by
    rw [detNormFactor_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Rat.isReal_infinitePlace.mult_eq_one, pow_one, hdet_val, map_one, Fin.prod_univ_two]
    simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.absNorm_proj, mul_one, one_div]
    rw [absNorm_sub_sqrt_two_proj]
  have hp_pos : (0 : ℝ) < pv.1 := Nat.cast_pos.mpr (pellPair_pos n).1
  have hq_pos : (0 : ℝ) < pv.2 := Nat.cast_pos.mpr (pellPair_pos n).2
  have hqp : pv.2 < pv.1 := pellPair_snd_lt_fst n
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : normApproxProd {Rat.infinitePlace} ∅ w L x =
      (Real.sqrt 2)⁻¹ * ((((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ))⁻¹ * (pv.2 : ℝ)) /
        (pv.1 : ℝ) ^ 2) := by
    rw [normApproxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Rat.isReal_infinitePlace.mult_eq_one, pow_one, Fin.prod_univ_two,
      iSup_ratInfinitePlace_fin_two]
    simp only [L, w, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.absNorm_proj, one_mul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, AbsoluteValue.under_apply, AbsoluteValue.abs_apply,
      map_sub, map_mul, algebraMap_rat_intermediateField, Rat.cast_natCast, Nat.abs_cast]
    rw [max_eq_left (Nat.cast_le.mpr hqp.le), absNorm_sub_sqrt_two_proj]
    change |((pv.1 : ℝ) - Real.sqrt 2 * (pv.2 : ℝ))| / (Real.sqrt 2 * (pv.1 : ℝ)) *
        ((pv.2 : ℝ) / (pv.1 : ℝ)) = _
    rw [pellPair_abs_sub_sqrt_two n]
    change (((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ))⁻¹ / (Real.sqrt 2 * (pv.1 : ℝ))) *
        ((pv.2 : ℝ) / (pv.1 : ℝ)) = _
    field_simp [hsqrt.ne', hp_pos.ne']
  have hlt : normApproxProd {Rat.infinitePlace} ∅ w L pt.rep <
      detNormFactor {Rat.infinitePlace} ∅ w L * pt.mulHeight ^ (-(2 : ℝ) - 0) := by
    rw [hrep_eq, hprod, hdetF, hHpt, sub_zero, Real.rpow_neg hp_pos.le, Real.rpow_two]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hsqrt)
    rw [div_lt_iff₀ (pow_pos hp_pos 2), inv_mul_cancel₀ (pow_pos hp_pos 2).ne']
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    nlinarith [show (pv.2 : ℝ) < (pv.1 : ℝ) from Nat.cast_lt.mpr hqp]
  obtain ⟨φ, hφ, hmem⟩ := hℋ_cov pt hBpt hlt
  exact hn_notMem φ hφ hmem

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: linear independence cannot be
dropped. Over `ℚ`
with `F = ℚ⟮√2⟯` and the repeated form `L₀ = L₁ = X₀ - √2 · X₁` at `ε = 1 / 2`, for every height
threshold `B : ℝ` and every finite collection `ℋ` of nonzero rational linear forms, Pell solutions
with `B ≤ p.absMulHeight` satisfy `normApproxProd < p.mulHeight ^ (-2 - 1 / 2)` outside all
hyperplanes of `ℋ`. -/
theorem not_quantitative_subspace_of_not_linearIndependent (B : ℝ) :
    let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
    let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ :=
      fun _ ↦ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F
    let l : Module.Dual F (Fin 2 → F) :=
      LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2)
    ¬ ∃ ℋ : Finset (Module.Dual ℚ (Fin 2 → ℚ)),
        (∀ φ ∈ ℋ, φ ≠ 0) ∧
        ∀ p : Projectivization ℚ (Fin 2 → ℚ),
          B ≤ p.absMulHeight →
          normApproxProd {Rat.infinitePlace} ∅ w (fun _ _ ↦ l) p.rep <
            p.mulHeight ^ (-(2 : ℝ) - (1 : ℝ) / 2) →
          ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  intro F a w l
  rintro ⟨ℋ, hℋ_ne, hℋ_cov⟩
  obtain ⟨n, hBn, hn_notMem⟩ := exists_pellPair_large_not_memHyperplane ℋ hℋ_ne B
  set pv := pellPair n
  set x : Fin 2 → ℚ := ![(pv.1 : ℚ), (pv.2 : ℚ)]
  set pt : Projectivization ℚ (Fin 2 → ℚ) := Projectivization.mk ℚ x (pellPair_vec_ne_zero n)
  have hHpt : pt.mulHeight = (pv.1 : ℝ) := by
    rw [Projectivization.mulHeight_mk (pellPair_vec_ne_zero n)]
    exact pellPair_mulHeight_eq n
  have hBpt : B ≤ pt.absMulHeight := by
    rw [absMulHeight_rat_eq_mulHeight, hHpt]; exact hBn
  have hLies : (w Rat.infinitePlace.1).LiesOver Rat.infinitePlace.1 :=
    ⟨AbsoluteValue.ext fun q ↦ by
      change |algebraMap F ℝ (algebraMap ℚ F q)| = Rat.infinitePlace q
      rw [algebraMap_rat_intermediateField, ratInfinitePlace_apply_real]⟩
  have hrep_eq : normApproxProd {Rat.infinitePlace} ∅ w (fun _ _ ↦ l) pt.rep =
      normApproxProd {Rat.infinitePlace} ∅ w (fun _ _ ↦ l) x := by
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℚ x (pellPair_vec_ne_zero n)
    rw [← hc, Units.smul_def,
      normApproxProd_smul (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hLies)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim) c.ne_zero]
  have hp_pos : (0 : ℝ) < pv.1 := Nat.cast_pos.mpr (pellPair_pos n).1
  have hp_ge3 : (3 : ℝ) ≤ pv.1 := by
    have h0 : 3 ≤ pv.1 := by
      have hmono := pellPair_fst_strictMono.monotone (Nat.zero_le n)
      simpa [pellPair] using hmono
    exact_mod_cast h0
  have hq_pos : (0 : ℝ) < pv.2 := Nat.cast_pos.mpr (pellPair_pos n).2
  have hqp : pv.2 < pv.1 := pellPair_snd_lt_fst n
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : normApproxProd {Rat.infinitePlace} ∅ w (fun _ _ ↦ l) pt.rep <
      pt.mulHeight ^ (-(2 : ℝ) - (1 : ℝ) / 2) := by
    rw [hrep_eq, hHpt, normApproxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Rat.isReal_infinitePlace.mult_eq_one, pow_one, Fin.prod_univ_two,
      iSup_ratInfinitePlace_fin_two]
    simp only [l, w, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      AbsoluteValue.under_apply, AbsoluteValue.abs_apply, map_sub, map_mul,
      algebraMap_rat_intermediateField, Rat.cast_natCast, Nat.abs_cast]
    rw [max_eq_left (Nat.cast_le.mpr hqp.le), absNorm_sub_sqrt_two_proj]
    change |((pv.1 : ℝ) - Real.sqrt 2 * (pv.2 : ℝ))| / (Real.sqrt 2 * (pv.1 : ℝ)) *
        (|((pv.1 : ℝ) - Real.sqrt 2 * (pv.2 : ℝ))| / (Real.sqrt 2 * (pv.1 : ℝ))) < _
    rw [pellPair_abs_sub_sqrt_two n]
    have hfactor :
        ((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ))⁻¹ / (Real.sqrt 2 * (pv.1 : ℝ)) ≤
          ((pv.1 : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hden : (pv.1 : ℝ) ^ 2 ≤ ((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ)) *
          (Real.sqrt 2 * (pv.1 : ℝ)) := by
        have hsqp : (pv.1 : ℝ) ≤ Real.sqrt 2 * (pv.1 : ℝ) :=
          le_mul_of_one_le_left hp_pos.le h1
        have hsum : (pv.1 : ℝ) ≤ (pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ) :=
          le_add_of_nonneg_right (by positivity)
        calc (pv.1 : ℝ) ^ 2 = (pv.1 : ℝ) * (pv.1 : ℝ) := sq _
          _ ≤ ((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ)) * (Real.sqrt 2 * (pv.1 : ℝ)) :=
              mul_le_mul hsum hsqp hp_pos.le (by positivity)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hmul : (1 : ℝ) ≤
          (((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ)) * (Real.sqrt 2 * (pv.1 : ℝ))) /
            (pv.1 : ℝ) ^ 2 := (one_le_div (pow_pos hp_pos 2)).mpr hden
      linarith [show (((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ)) * (Real.sqrt 2 * (pv.1 : ℝ))) /
          (pv.1 : ℝ) ^ 2 = ((pv.1 : ℝ) ^ 2)⁻¹ * (Real.sqrt 2 * (pv.1 : ℝ)) *
            ((pv.1 : ℝ) + Real.sqrt 2 * (pv.2 : ℝ)) by ring]
    have hp4 : ((pv.1 : ℝ) ^ 2)⁻¹ * ((pv.1 : ℝ) ^ 2)⁻¹ = (pv.1 : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hp_pos.le, ← mul_inv, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    exact ((mul_le_mul hfactor hfactor (by positivity) (by positivity)).trans_eq hp4).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num))
  obtain ⟨φ, hφ, hmem⟩ := hℋ_cov pt hBpt hlt
  exact hn_notMem φ hφ hmem

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: the hyperplane count bound
`t₀` in the Quantitative Subspace Theorem CANNOT be taken independent of the number of places
`Sinf.card + Sfin.card`. For any `t₀ : ℕ` and `B₀ : ℝ`, choosing `N = t₀ + 1` distinct rational
primes `p₁, …, p_N` with rational forms `L_{p_k, 0} = X₀ - k X₁`, `L_{p_k, 1} = X₁`,
`L_{p_k, 2} = X₂` of ratio degree `1` and height `≤ N`, the points `[k : 1 : m]` of arbitrarily
large height `m ≥ B₀ * N` satisfy the strict determinant-normalized inequality in dimension `3`
at `ε = 1 / 2` and require at least `t₀ + 1` distinct rational hyperplanes. -/
theorem not_quantitative_subspace_uniform_in_card_places (t₀ : ℕ) (B₀ : ℝ) :
    ∃ (Sfin : Finset (FinitePlace ℚ)) (M : ℝ)
      (L : AbsoluteValue ℚ ℝ → Fin 3 → Module.Dual ℚ (Fin 3 → ℚ)),
      1 ≤ M ∧
      (∀ v ∈ Sfin, LinearIndependent ℚ (L v.1)) ∧
      (∀ v ∈ Sfin, ∀ i : Fin 3, LinearMap.HasFormRatioDegLe ℚ (L v.1 i) 1) ∧
      (∀ v ∈ Sfin, ∀ i : Fin 3, LinearMap.absMulHeight (L v.1 i) ≤ M) ∧
      ¬ ∃ ℋ : Finset (Module.Dual ℚ (Fin 3 → ℚ)),
          ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
          ∀ p : Projectivization ℚ (Fin 3 → ℚ),
            B₀ * M ≤ p.absMulHeight →
            normApproxProd ∅ Sfin id L p.rep <
              detNormFactor ∅ Sfin id L * p.mulHeight ^ (-(3 : ℝ) - (1 : ℝ) / 2) →
            ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  classical
  set N : ℕ := t₀ + 1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_pos t₀
  let nthPrime : ℕ → Nat.Primes := fun k ↦
    ⟨Nat.nth Nat.Prime k, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩
  let fpOf : Fin N → FinitePlace ℚ := fun k ↦
    FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (nthPrime k.1))
  have hfp_inj : Function.Injective fpOf := fun a b hab ↦ by
    have hmax := congrArg FinitePlace.maximalIdeal hab
    simp only [fpOf, FinitePlace.maximalIdeal_mk] at hmax
    have hp := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective hmax
    have hval := congrArg Subtype.val hp
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hval)
  let Sfin : Finset (FinitePlace ℚ) := Finset.univ.image fpOf
  let formOf (k : Fin N) : Fin 3 → Module.Dual ℚ (Fin 3 → ℚ) :=
    ![LinearMap.proj (R := ℚ) (0 : Fin 3) -
        ((k.1 + 1 : ℕ) : ℚ) • LinearMap.proj (R := ℚ) (1 : Fin 3),
      LinearMap.proj (R := ℚ) (1 : Fin 3),
      LinearMap.proj (R := ℚ) (2 : Fin 3)]
  let L : AbsoluteValue ℚ ℝ → Fin 3 → Module.Dual ℚ (Fin 3 → ℚ) := fun a ↦
    if h : ∃ k : Fin N, (fpOf k).1 = a then formOf h.choose else fun i ↦ LinearMap.proj i
  have hL_fp (k : Fin N) : L (fpOf k).1 = formOf k := by
    have hex : ∃ j : Fin N, (fpOf j).1 = (fpOf k).1 := ⟨k, rfl⟩
    simp only [L, hex, dite_true]
    have hch : hex.choose = k := hfp_inj (Subtype.ext hex.choose_spec)
    rw [hch]
  have hformLI (k : Fin N) : LinearIndependent ℚ (formOf k) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h0 := LinearMap.congr_fun hc ![1, 0, 0]
    have h1 := LinearMap.congr_fun hc ![((k.1 + 1 : ℕ) : ℚ), 1, 0]
    have h2 := LinearMap.congr_fun hc ![0, 0, 1]
    simp [formOf, Fin.sum_univ_three] at h0 h1 h2
    fin_cases i <;> dsimp <;> linarith
  have hformHt (k : Fin N) (i : Fin 3) : LinearMap.absMulHeight (formOf k i) ≤ (N : ℝ) := by
    rw [LinearMap.absMulHeight_def, TauCeti.absoluteProjectiveTupleHeight_eq, Module.finrank_self]
    simp only [Nat.cast_one, inv_one, Real.rpow_one]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · let z : Fin 3 → ℤ := ![(1 : ℤ), -((k.1 + 1 : ℕ) : ℤ), 0]
      have hcoeff : (fun j : Fin 3 ↦ (formOf k 0) (Pi.single j 1)) = ((↑) : ℤ → ℚ) ∘ z := by
        ext j; fin_cases j <;> simp [formOf, z]
      rw [hcoeff]
      refine (Rat.mulHeight_le_max_abs (fun h ↦ one_ne_zero (congrFun h 0))).trans ?_
      have hkN : k.1 + 1 ≤ N := k.isLt
      have hz : (⨆ j : Fin 3, |z j|) ≤ (N : ℤ) := ciSup_le fun j ↦ by
        fin_cases j
        · simp [z]; omega
        · simp only [z, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg,
            abs_of_nonneg (Int.natCast_nonneg _)]
          exact Int.ofNat_le.mpr hkN
        · simp [z]
      exact_mod_cast hz
    · let z : Fin 3 → ℤ := ![(0 : ℤ), 1, 0]
      have hcoeff : (fun j : Fin 3 ↦ (formOf k 1) (Pi.single j 1)) = ((↑) : ℤ → ℚ) ∘ z := by
        ext j; fin_cases j <;> simp [formOf, z]
      rw [hcoeff]
      refine (Rat.mulHeight_le_max_abs (fun h ↦ one_ne_zero (congrFun h 1))).trans ?_
      have hz : (⨆ j : Fin 3, |z j|) ≤ (1 : ℤ) := ciSup_le fun j ↦ by fin_cases j <;> simp [z]
      exact (by exact_mod_cast hz : _ ≤ (1 : ℝ)).trans hN1
    · let z : Fin 3 → ℤ := ![(0 : ℤ), 0, 1]
      have hcoeff : (fun j : Fin 3 ↦ (formOf k 2) (Pi.single j 1)) = ((↑) : ℤ → ℚ) ∘ z := by
        ext j; fin_cases j <;> simp [formOf, z]
      rw [hcoeff]
      refine (Rat.mulHeight_le_max_abs (fun h ↦ one_ne_zero (congrFun h 2))).trans ?_
      have hz : (⨆ j : Fin 3, |z j|) ≤ (1 : ℤ) := ciSup_le fun j ↦ by fin_cases j <;> simp [z]
      exact (by exact_mod_cast hz : _ ≤ (1 : ℝ)).trans hN1
  have hSfinLI : ∀ v ∈ Sfin, LinearIndependent ℚ (L v.1) := fun v hv ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv; rw [hL_fp k]; exact hformLI k
  refine ⟨Sfin, (N : ℝ), L, hN1, hSfinLI,
    fun v _ i ↦ LinearMap.HasFormRatioDegLe.of_finiteDimensional ℚ _ (by simp),
    fun v hv i ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv; rw [hL_fp k]; exact hformHt k i, ?_⟩
  rintro ⟨ℋ, hℋ_card, hℋ_ne, hℋ_cov⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (B₀ * (N : ℝ)) (N : ℝ))
  have hdet_pos : 0 < detNormFactor ∅ Sfin id L :=
    detNormFactor_pos (fun _ h ↦ (Finset.notMem_empty _ h).elim) hSfinLI
  have hpt_cov (k : Fin N) (m : ℕ) (hm : m₀ ≤ m) :
      ∃ φ ∈ ℋ, φ (![((k.1 + 1 : ℕ) : ℚ), 1, (m : ℚ)] : Fin 3 → ℚ) = 0 := by
    set x : Fin 3 → ℚ := ![((k.1 + 1 : ℕ) : ℚ), 1, (m : ℚ)]
    have hx_ne : x ≠ 0 := fun h ↦ one_ne_zero (α := ℚ) (congrFun h 1)
    set pt : Projectivization ℚ (Fin 3 → ℚ) := Projectivization.mk ℚ x hx_ne
    let z : Fin 3 → ℤ := ![((k.1 + 1 : ℕ) : ℤ), 1, (m : ℤ)]
    have hgcd : Finset.univ.gcd z = (1 : ℤ) := by
      have hdvd : Finset.univ.gcd z ∣ (1 : ℤ) := by
        simpa [z] using Finset.gcd_dvd (f := z) (Finset.mem_univ (1 : Fin 3))
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h | h
      · exact h
      · have hnorm : _root_.normalize (Finset.univ.gcd z) = Finset.univ.gcd z :=
          Finset.normalize_gcd
        rw [h, Int.normalize_of_nonpos (by norm_num)] at hnorm; norm_num at hnorm
    have hHx : pt.mulHeight = (m : ℝ) := by
      rw [Projectivization.mulHeight_mk hx_ne]
      have h := Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd
      have hcomp : (((↑) : ℤ → ℚ) ∘ z) = x := by
        ext j; fin_cases j <;> simp [x, z]
      rw [hcomp] at h; rw [h]
      have hkm : k.1 + 1 ≤ m := by
        have hN_lt_m₀ : (N : ℝ) < (m₀ : ℝ) := (le_max_right _ _).trans_lt hm₀
        have hN_lt_m : N < m := (Nat.cast_lt.mp hN_lt_m₀).trans_le hm
        exact le_trans k.isLt hN_lt_m.le
      have hm1 : 1 ≤ m := le_trans (Nat.succ_pos k.1) hkm
      have hsup : (⨆ j : Fin 3, |z j|) = (m : ℤ) := by
        refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
        · fin_cases j
          · simp only [z, Fin.zero_eta, Matrix.cons_val_zero, abs_of_nonneg (Int.natCast_nonneg _)]
            exact Int.ofNat_le.mpr hkm
          · simp [z]; omega
          · simp [z]
        · have h2 := le_ciSup (f := fun j : Fin 3 ↦ |z j|) (Finite.bddAbove_range _) (2 : Fin 3)
          simpa [z] using h2
      rw [hsup]; simp
    have hBpt : B₀ * (N : ℝ) ≤ pt.absMulHeight := by
      rw [absMulHeight_rat_eq_mulHeight, hHx]
      exact ((le_max_left _ _).trans hm₀.le).trans (Nat.cast_le.mpr hm)
    have hrep_eq : normApproxProd ∅ Sfin id L pt.rep = normApproxProd ∅ Sfin id L x := by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℚ x hx_ne
      rw [← hc, Units.smul_def,
        normApproxProd_smul (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (fun _ _ ↦ ⟨rfl⟩) c.ne_zero]
    have hzero : normApproxProd ∅ Sfin id L x = 0 := by
      rw [normApproxProd_def, Finset.prod_empty, one_mul]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem fpOf (Finset.mem_univ k)) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
      have heval : L (fpOf k).1 0 (fun j ↦ algebraMap ℚ ℚ (x j)) = 0 := by
        rw [hL_fp k]; simp [formOf, x]
      rw [heval, map_zero, zero_div]
    have hlt : normApproxProd ∅ Sfin id L pt.rep <
        detNormFactor ∅ Sfin id L * pt.mulHeight ^ (-(3 : ℝ) - (1 : ℝ) / 2) := by
      rw [hrep_eq, hzero]
      exact mul_pos hdet_pos (Real.rpow_pos_of_pos pt.mulHeight_pos _)
    obtain ⟨φ, hφ, hmem⟩ := hℋ_cov pt hBpt hlt
    exact ⟨φ, hφ, (Projectivization.memHyperplane_mk φ hx_ne).mp hmem⟩
  have hpick (k : Fin N) : ∃ φ ∈ ℋ, φ (Pi.single 0 1) ≠ 0 ∧
      -(φ (Pi.single 1 1)) / φ (Pi.single 0 1) = ((k.1 + 1 : ℕ) : ℚ) :=
    exists_hyperplane_ratio_of_fin_three_cover ℋ hℋ_ne ((k.1 + 1 : ℕ) : ℚ) m₀ (hpt_cov k)
  choose φk hφk_mem _ hφk_ratio using hpick
  have hinj : Function.Injective (fun k : Fin N ↦ (⟨φk k, hφk_mem k⟩ : ℋ)) := fun a b hab ↦ by
    have hφeq : φk a = φk b := congrArg Subtype.val hab
    have hq : ((a.1 + 1 : ℕ) : ℚ) = ((b.1 + 1 : ℕ) : ℚ) := by
      rw [← hφk_ratio a, ← hφk_ratio b, hφeq]
    have hnat : a.1 + 1 = b.1 + 1 := by exact_mod_cast hq
    exact Fin.ext (Nat.succ.inj hnat)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

end Rat

/-! ### Evertse–Schlickewei Quantitative Subspace Theorem (Canonical Megatheorem) -/

namespace NumberField

/-- **Evertse–Schlickewei Quantitative Subspace Theorem** (Evertse 1996; Evertse–Schlickewei 2002):
for every dimension `n ≥ 2`, place-count bound `s : ℕ`, coefficient-ratio degree bound `D ≥ 1`, and
exponent slack `0 < ε < 1`, there exist constants `t₀ : ℕ` (`1 ≤ t₀`) and `B₀ : ℝ` (`1 ≤ B₀`) —
independent of the number field `K`, its degree `[K : ℚ]`, the algebraic extension `F / K`, the
choice of places `Sinf`, `Sfin` (subject to `Sinf.card + Sfin.card ≤ s`), the extensions `w`, the
height bound `M ≥ 1`, and the linearly independent linear forms `L` — such that all projective
points `p ∈ ℙ(K^n)` with `B₀ * M ≤ p.absMulHeight` satisfying the determinant-normalized Subspace
inequality
`normApproxProd Sinf Sfin w L p.rep < detNormFactor Sinf Sfin w L * p.mulHeight ^ (-n - ε)`
lie in the union of at most `t₀` proper `K`-rational hyperplanes.
References:
* J.-H. Evertse, *An improvement of the quantitative subspace theorem*, Compositio Math. 101
  (1996), 225–311.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), 21–127.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Chapter 7. -/
theorem evertseSchlickewei_quantitative_subspace.{u, v}
    {n s D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (t₀ : ℕ) (B₀ : ℝ), 1 ≤ t₀ ∧ 1 ≤ B₀ ∧
      ∀ (K : Type u) (F : Type v) [Field K] [NumberField K]
        [Field F] [CharZero F] [Algebra K F] [Algebra.IsAlgebraic K F]
        (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K)),
        Sinf.card + Sfin.card ≤ s →
        ∀ (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ),
        (∀ v ∈ Sinf, (w v.1).LiesOver v.1) →
        (∀ v ∈ Sfin, (w v.1).LiesOver v.1) →
        ∀ (M : ℝ), 1 ≤ M →
        ∀ (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F)),
        (∀ v ∈ Sinf, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sfin, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
          ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
          ∀ p : Projectivization K (Fin n → K),
            B₀ * M ≤ p.absMulHeight →
            normApproxProd Sinf Sfin w L p.rep <
              detNormFactor Sinf Sfin w L * p.mulHeight ^ (-(n : ℝ) - ε) →
            ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  obtain ⟨t₀, B₀, ht₀, hB₀, haux⟩ :=
    evertseSchlickewei_quantitative_subspace_aux.{u, v} (n := n) (s := s) (D := D) hn hD hε0 hε1
  refine ⟨t₀, B₀, ht₀, hB₀, fun K F _ _ _ _ _ _ Sinf Sfin hcard w hwInf hwFin M hM L hLInf hLFin
    hDegInf hDegFin hHtInf hHtFin ↦ ?_⟩
  obtain ⟨ℋ, hℋ_card, hℋ_ne, hℋ_cov⟩ :=
    haux K F Sinf Sfin hcard w hwInf hwFin M hM L hLInf hLFin
      (fun v hv i ↦ let h := (LinearMap.hasFormRatioDegLe_iff K (L v.1 i) D).mp (hDegInf v hv i)
        ⟨_, h.1, h.2, fun j _ hk ↦ LinearMap.div_apply_single_mem_formRatioField K _ j hk⟩)
      (fun v hv i ↦ let h := (LinearMap.hasFormRatioDegLe_iff K (L v.1 i) D).mp (hDegFin v hv i)
        ⟨_, h.1, h.2, fun j _ hk ↦ LinearMap.div_apply_single_mem_formRatioField K _ j hk⟩)
      hHtInf hHtFin
  refine ⟨ℋ, hℋ_card, hℋ_ne, fun p hBM hineq ↦ hℋ_cov p hBM ?_⟩
  have hmat (a : AbsoluteValue K ℝ) :
      LinearMap.coeffMatrix (L a) = Matrix.of fun i j : Fin n ↦ L a i (Pi.single j 1) :=
    Matrix.ext fun i j ↦ LinearMap.coeffMatrix_apply (L a) i j
  simpa only [detNormFactor_def, hmat] using hineq

/-! ### Consequences -/

/-- **Qualitative Projective Subspace Theorem deduced from the Quantitative Subspace Theorem**:
combines `NumberField.evertseSchlickewei_quantitative_subspace` (for large-height solutions) with
Northcott finiteness (`NumberField.exists_finset_hyperplanes_covering_absMulHeight_le`) for
small-height points, recovering the qualitative hyperplane covering without any height cutoff or
determinant normalization factor. -/
theorem schmidt_subspace_of_quantitative {K F : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] {n : ℕ} (hn : 2 ≤ n)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
      (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ p : Projectivization K (Fin n → K),
        normApproxProd Sinf Sfin w L p.rep ≤ p.mulHeight ^ (-(n : ℝ) - ε) →
        ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  classical
  have : CharZero F := Algebra.charZero_of_charZero K F
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  let D : ℕ :=
    1 + (∑ v ∈ Sinf, ∑ i : Fin n, Module.finrank K (LinearMap.formRatioField K (L v.1 i))) +
      ∑ v ∈ Sfin, ∑ i : Fin n, Module.finrank K (LinearMap.formRatioField K (L v.1 i))
  have hD : 1 ≤ D := by omega
  let M : ℝ :=
    1 + (∑ v ∈ Sinf, ∑ i : Fin n, LinearMap.absMulHeight (L v.1 i)) +
      ∑ v ∈ Sfin, ∑ i : Fin n, LinearMap.absMulHeight (L v.1 i)
  have hM : 1 ≤ M := by
    have h1 : 0 ≤ ∑ v ∈ Sinf, ∑ i : Fin n, LinearMap.absMulHeight (L v.1 i) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (LinearMap.absMulHeight_pos _).le
    have h2 : 0 ≤ ∑ v ∈ Sfin, ∑ i : Fin n, LinearMap.absMulHeight (L v.1 i) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (LinearMap.absMulHeight_pos _).le
    linarith
  have hDegInf :
      ∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D := fun v hv i ↦ by
    rw [LinearMap.hasFormRatioDegLe_iff]
    refine ⟨LinearMap.finiteDimensional_formRatioField K (L v.1 i), ?_⟩
    have hi : Module.finrank K (LinearMap.formRatioField K (L v.1 i)) ≤
        ∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L v.1 j)) :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ Module.finrank K (LinearMap.formRatioField K (L v.1 j)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hv' : (∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L v.1 j))) ≤
        ∑ u ∈ Sinf, ∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L u.1 j)) :=
      Finset.single_le_sum
        (f := fun u : InfinitePlace K ↦
          ∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L u.1 j)))
        (fun _ _ ↦ Nat.zero_le _) hv
    omega
  have hDegFin :
      ∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D := fun v hv i ↦ by
    rw [LinearMap.hasFormRatioDegLe_iff]
    refine ⟨LinearMap.finiteDimensional_formRatioField K (L v.1 i), ?_⟩
    have hi : Module.finrank K (LinearMap.formRatioField K (L v.1 i)) ≤
        ∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L v.1 j)) :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ Module.finrank K (LinearMap.formRatioField K (L v.1 j)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hv' : (∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L v.1 j))) ≤
        ∑ u ∈ Sfin, ∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L u.1 j)) :=
      Finset.single_le_sum
        (f := fun u : FinitePlace K ↦
          ∑ j : Fin n, Module.finrank K (LinearMap.formRatioField K (L u.1 j)))
        (fun _ _ ↦ Nat.zero_le _) hv
    omega
  have hHtInf : ∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M := fun v hv i ↦ by
    have hi : LinearMap.absMulHeight (L v.1 i) ≤
        ∑ j : Fin n, LinearMap.absMulHeight (L v.1 j) :=
      Finset.single_le_sum (f := fun j : Fin n ↦ LinearMap.absMulHeight (L v.1 j))
        (fun _ _ ↦ (LinearMap.absMulHeight_pos _).le) (Finset.mem_univ i)
    have hv' : (∑ j : Fin n, LinearMap.absMulHeight (L v.1 j)) ≤
        ∑ u ∈ Sinf, ∑ j : Fin n, LinearMap.absMulHeight (L u.1 j) :=
      Finset.single_le_sum
        (f := fun u : InfinitePlace K ↦ ∑ j : Fin n, LinearMap.absMulHeight (L u.1 j))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (LinearMap.absMulHeight_pos _).le) hv
    have hfin_nn : 0 ≤ ∑ u ∈ Sfin, ∑ j : Fin n, LinearMap.absMulHeight (L u.1 j) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (LinearMap.absMulHeight_pos _).le
    linarith
  have hHtFin : ∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M := fun v hv i ↦ by
    have hi : LinearMap.absMulHeight (L v.1 i) ≤
        ∑ j : Fin n, LinearMap.absMulHeight (L v.1 j) :=
      Finset.single_le_sum (f := fun j : Fin n ↦ LinearMap.absMulHeight (L v.1 j))
        (fun _ _ ↦ (LinearMap.absMulHeight_pos _).le) (Finset.mem_univ i)
    have hv' : (∑ j : Fin n, LinearMap.absMulHeight (L v.1 j)) ≤
        ∑ u ∈ Sfin, ∑ j : Fin n, LinearMap.absMulHeight (L u.1 j) :=
      Finset.single_le_sum
        (f := fun u : FinitePlace K ↦ ∑ j : Fin n, LinearMap.absMulHeight (L u.1 j))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (LinearMap.absMulHeight_pos _).le) hv
    have hinf_nn : 0 ≤ ∑ u ∈ Sinf, ∑ j : Fin n, LinearMap.absMulHeight (L u.1 j) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (LinearMap.absMulHeight_pos _).le
    linarith
  obtain ⟨_, B₀, _, _, hquant⟩ :=
    evertseSchlickewei_quantitative_subspace (s := Sinf.card + Sfin.card) hn hD hε'0 hε'1
  obtain ⟨ℋ_large, -, hℋ_large_ne, hℋ_large⟩ :=
    hquant K F Sinf Sfin le_rfl w hwInf hwFin M hM L hLInf hLFin hDegInf hDegFin hHtInf hHtFin
  let C : ℝ := detNormFactor Sinf Sfin w L
  have hC_pos : 0 < C := detNormFactor_pos hLInf hLFin
  let B_cut : ℝ := max (B₀ * M) ((max 1 C⁻¹) ^ (2 / ε) + 1)
  obtain ⟨ℋ_small, hℋ_small_ne, hℋ_small⟩ :=
    exists_finset_hyperplanes_covering_absMulHeight_le (K := K) hn B_cut
  refine ⟨ℋ_large ∪ ℋ_small, fun φ hφ ↦ ?_, fun p hp ↦ ?_⟩
  · rcases Finset.mem_union.mp hφ with hL | hS
    · exact hℋ_large_ne φ hL
    · exact hℋ_small_ne φ hS
  · by_cases hsmall : p.absMulHeight ≤ B_cut
    · obtain ⟨φ, hφ, hmem⟩ := hℋ_small p hsmall
      exact ⟨φ, Finset.mem_union_right _ hφ, hmem⟩
    · push Not at hsmall
      have hlarge : B₀ * M ≤ p.absMulHeight := (le_max_left _ _).trans hsmall.le
      have hH_gt : (max 1 C⁻¹) ^ (2 / ε) < p.mulHeight := by
        have hlt_abs : (max 1 C⁻¹) ^ (2 / ε) < p.absMulHeight := by
          linarith [(le_max_right (B₀ * M) ((max 1 C⁻¹) ^ (2 / ε) + 1)).trans_lt hsmall]
        have habs_le : p.absMulHeight ≤ p.mulHeight := by
          rw [Projectivization.absMulHeight_def]
          have hd : (1 : ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
          exact (Real.rpow_le_rpow_of_exponent_le p.one_le_mulHeight
            (inv_le_one_of_one_le₀ hd)).trans_eq (Real.rpow_one _)
        exact hlt_abs.trans_le habs_le
      have hC_lt : C⁻¹ < p.mulHeight ^ (ε / 2) := by
        have hmax_pos : 0 < max 1 C⁻¹ := zero_lt_one.trans_le (le_max_left _ _)
        have hr := Real.rpow_lt_rpow (by positivity : 0 ≤ (max 1 C⁻¹) ^ (2 / ε)) hH_gt
          (half_pos hε)
        rw [← Real.rpow_mul hmax_pos.le, show 2 / ε * (ε / 2) = 1 by field_simp,
          Real.rpow_one] at hr
        exact (le_max_right 1 C⁻¹).trans_lt hr
      have hstrict : p.mulHeight ^ (-(n : ℝ) - ε) < C * p.mulHeight ^ (-(n : ℝ) - ε') := by
        have h1 : (1 : ℝ) < C * p.mulHeight ^ (ε / 2) := by
          have := mul_lt_mul_of_pos_left hC_lt hC_pos
          rwa [mul_inv_cancel₀ hC_pos.ne'] at this
        have h2 : p.mulHeight ^ (-(n : ℝ) - ε) <
            C * p.mulHeight ^ (-(n : ℝ) - ε / 2) := by
          calc p.mulHeight ^ (-(n : ℝ) - ε)
              = 1 * p.mulHeight ^ (-(n : ℝ) - ε) := (one_mul _).symm
            _ < (C * p.mulHeight ^ (ε / 2)) * p.mulHeight ^ (-(n : ℝ) - ε) :=
                mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos p.mulHeight_pos _)
            _ = C * (p.mulHeight ^ (ε / 2) * p.mulHeight ^ (-(n : ℝ) - ε)) := by ring
            _ = C * p.mulHeight ^ (-(n : ℝ) - ε / 2) := by
                rw [← Real.rpow_add p.mulHeight_pos]; congr 2; ring
        refine h2.trans_le (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
        exact Real.rpow_le_rpow_of_exponent_le p.one_le_mulHeight (by linarith)
      obtain ⟨φ, hφ, hmem⟩ := hℋ_large p hlarge (hp.trans_lt hstrict)
      exact ⟨φ, Finset.mem_union_left _ hφ, hmem⟩

/-- Finite-dimensional convenience specialization of `evertseSchlickewei_quantitative_subspace`:
when `[FiniteDimensional K F]` with `Module.finrank K F ≤ D`, every linear form automatically
satisfies `LinearMap.HasFormRatioDegLe K (L v.1 i) D`, so no separate coefficient-ratio degree
hypothesis is needed. -/
theorem quantitative_subspace_of_finiteDimensional.{u, v}
    {n s D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (t₀ : ℕ) (B₀ : ℝ), 1 ≤ t₀ ∧ 1 ≤ B₀ ∧
      ∀ (K : Type u) (F : Type v) [Field K] [NumberField K]
        [Field F] [CharZero F] [Algebra K F] [FiniteDimensional K F],
        Module.finrank K F ≤ D →
        ∀ (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K)),
        Sinf.card + Sfin.card ≤ s →
        ∀ (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ),
        (∀ v ∈ Sinf, (w v.1).LiesOver v.1) →
        (∀ v ∈ Sfin, (w v.1).LiesOver v.1) →
        ∀ (M : ℝ), 1 ≤ M →
        ∀ (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F)),
        (∀ v ∈ Sinf, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sfin, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
          ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
          ∀ p : Projectivization K (Fin n → K),
            B₀ * M ≤ p.absMulHeight →
            normApproxProd Sinf Sfin w L p.rep <
              detNormFactor Sinf Sfin w L * p.mulHeight ^ (-(n : ℝ) - ε) →
            ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  obtain ⟨t₀, B₀, ht₀, hB₀, hquant⟩ :=
    evertseSchlickewei_quantitative_subspace.{u, v} (s := s) hn hD hε0 hε1
  refine ⟨t₀, B₀, ht₀, hB₀, fun K F _ _ _ _ _ _ hfin Sinf Sfin hcard w hwInf hwFin M hM L
    hLInf hLFin hHtInf hHtFin ↦ ?_⟩
  exact hquant K F Sinf Sfin hcard w hwInf hwFin M hM L hLInf hLFin
    (fun _ _ _ ↦ LinearMap.HasFormRatioDegLe.of_finiteDimensional K _ hfin)
    (fun _ _ _ ↦ LinearMap.HasFormRatioDegLe.of_finiteDimensional K _ hfin)
    hHtInf hHtFin

/-- Absolute-height reformulation of `evertseSchlickewei_quantitative_subspace` expressing the
Subspace inequality directly in `1 / [K : ℚ]`-normalized absolute form using
`Projectivization.absMulHeight`. -/
theorem quantitative_subspace_abs_ineq.{u, v}
    {n s D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (t₀ : ℕ) (B₀ : ℝ), 1 ≤ t₀ ∧ 1 ≤ B₀ ∧
      ∀ (K : Type u) (F : Type v) [Field K] [NumberField K]
        [Field F] [CharZero F] [Algebra K F] [Algebra.IsAlgebraic K F]
        (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K)),
        Sinf.card + Sfin.card ≤ s →
        ∀ (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ),
        (∀ v ∈ Sinf, (w v.1).LiesOver v.1) →
        (∀ v ∈ Sfin, (w v.1).LiesOver v.1) →
        ∀ (M : ℝ), 1 ≤ M →
        ∀ (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F)),
        (∀ v ∈ Sinf, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sfin, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
          ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
          ∀ p : Projectivization K (Fin n → K),
            B₀ * M ≤ p.absMulHeight →
            normApproxProd Sinf Sfin w L p.rep ^ (Module.finrank ℚ K : ℝ)⁻¹ <
              detNormFactor Sinf Sfin w L ^ (Module.finrank ℚ K : ℝ)⁻¹ *
                p.absMulHeight ^ (-(n : ℝ) - ε) →
            ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  obtain ⟨t₀, B₀, ht₀, hB₀, hquant⟩ :=
    evertseSchlickewei_quantitative_subspace.{u, v} (s := s) hn hD hε0 hε1
  refine ⟨t₀, B₀, ht₀, hB₀, fun K F _ _ _ _ _ _ Sinf Sfin hcard w hwInf hwFin M hM L
    hLInf hLFin hDegInf hDegFin hHtInf hHtFin ↦ ?_⟩
  obtain ⟨ℋ, hℋ_card, hℋ_ne, hℋ_cov⟩ :=
    hquant K F Sinf Sfin hcard w hwInf hwFin M hM L hLInf hLFin hDegInf hDegFin hHtInf hHtFin
  refine ⟨ℋ, hℋ_card, hℋ_ne, fun p hB hp ↦ hℋ_cov p hB ?_⟩
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (normApproxProd_nonneg _ _ _ _ _) _) hp hd_pos
  rw [← Real.rpow_mul (normApproxProd_nonneg _ _ _ _ _), inv_mul_cancel₀ hd_ne,
    Real.rpow_one] at hpow
  rw [Real.mul_rpow (Real.rpow_nonneg (detNormFactor_nonneg _ _ _ _) _)
    (Real.rpow_nonneg p.absMulHeight_pos.le _),
    ← Real.rpow_mul (detNormFactor_nonneg _ _ _ _), inv_mul_cancel₀ hd_ne, Real.rpow_one,
    Projectivization.absMulHeight_def, ← Real.rpow_mul p.mulHeight_pos.le,
    ← Real.rpow_mul p.mulHeight_pos.le] at hpow
  have hexp : (d : ℝ)⁻¹ * (-(n : ℝ) - ε) * (d : ℝ) = -(n : ℝ) - ε := by field_simp [hd_ne]
  rwa [hexp] at hpow

/-- Contrapositive small-height witness from `evertseSchlickewei_quantitative_subspace`: if a set
`A` of solutions to the quantitative Subspace inequality cannot be covered by `t₀` proper
`K`-rational hyperplanes, then `A` contains a solution of bounded height `p.absMulHeight < B₀ * M`.
-/
theorem quantitative_subspace_exists_small_height.{u, v}
    {n s D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (t₀ : ℕ) (B₀ : ℝ), 1 ≤ t₀ ∧ 1 ≤ B₀ ∧
      ∀ (K : Type u) (F : Type v) [Field K] [NumberField K]
        [Field F] [CharZero F] [Algebra K F] [Algebra.IsAlgebraic K F]
        (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K)),
        Sinf.card + Sfin.card ≤ s →
        ∀ (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ),
        (∀ v ∈ Sinf, (w v.1).LiesOver v.1) →
        (∀ v ∈ Sfin, (w v.1).LiesOver v.1) →
        ∀ (M : ℝ), 1 ≤ M →
        ∀ (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F)),
        (∀ v ∈ Sinf, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sfin, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.HasFormRatioDegLe K (L v.1 i) D) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        ∀ A : Set (Projectivization K (Fin n → K)),
        (∀ p ∈ A, normApproxProd Sinf Sfin w L p.rep <
          detNormFactor Sinf Sfin w L * p.mulHeight ^ (-(n : ℝ) - ε)) →
        (¬ ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
          ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧ ∀ p ∈ A, ∃ φ ∈ ℋ, p.MemHyperplane φ) →
        ∃ p ∈ A, p.absMulHeight < B₀ * M := by
  obtain ⟨t₀, B₀, ht₀, hB₀, hquant⟩ :=
    evertseSchlickewei_quantitative_subspace.{u, v} (s := s) hn hD hε0 hε1
  refine ⟨t₀, B₀, ht₀, hB₀, fun K F _ _ _ _ _ _ Sinf Sfin hcard w hwInf hwFin M hM L
    hLInf hLFin hDegInf hDegFin hHtInf hHtFin A hA hnot ↦ ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨ℋ, hℋ_card, hℋ_ne, hℋ_cov⟩ :=
    hquant K F Sinf Sfin hcard w hwInf hwFin M hM L hLInf hLFin hDegInf hDegFin hHtInf hHtFin
  exact hnot ⟨ℋ, hℋ_card, hℋ_ne, fun p hpA ↦ hℋ_cov p (hall p hpA) (hA p hpA)⟩

end NumberField
