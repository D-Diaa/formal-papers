module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.Valuation.ValuationRing
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# One-Dimensional Harmonic Analysis over Non-Archimedean Local Fields

Under standard Lean axioms, this module develops self-contained 1D harmonic analysis over any
non-Archimedean local field $F$, building directly on `Mathlib` and `TauCeti`
(`TauCeti.normalizedAbsoluteValue`, `TauCeti.normalizedValuation`,
`TauCeti.MeasureTheory.Group.LocalFieldScaling`, `TauCeti.RingTheory.Valuation.ValuationRing`,
`TauCeti.Topology.Algebra.ValuativeRel.AdicTopology`).

Design note: this self-contained pure-add foundation does not import
`PaperLib.NumberTheory.LocalField.{TateIntegral,FourierPlancherel,LocalFourier}` because their
root dependency `PaperLib.NumberTheory.LocalField.TateIntegral` fails to build on the base
snapshot without editing external modules.

## Main declarations

* `ZelevinskyLanglands.valBall`, `valBallAddSubgroup`, `exists_coset_representatives_valBall`.
* `ZelevinskyLanglands.integerPositiveCompacts`, `haarMeasure`, `haarMeasure_smul_units`,
  `haarMeasure_valBall`.
* `ZelevinskyLanglands.schwartzSpace`, `puncturedSchwartzSpace`, `schwartz_integrable`,
  `schwartz_exists_support_bound`.
* `ZelevinskyLanglands.IsSmoothUnitaryChar`, `exists_conductor`, `fourier1D`,
  `fourier1D_mem_schwartz`, `fourier1D_injective`.
-/

public section
open ValuativeRel TauCeti MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Pointwise
namespace ZelevinskyLanglands
universe u

/-- The valuation ball of integer level `n` in a non-Archimedean local field `F`. -/
def valBall (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) : Set F :=
  {x : F | x = 0 ∨ WithZero.exp n ≤ TauCeti.normalizedValuationWithZero F x}

section ValuationBalls
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- Definitional unfolding of `valBall`. -/
theorem valBall_def (n : ℤ) : valBall F n =
    {x : F | x = 0 ∨ WithZero.exp n ≤ TauCeti.normalizedValuationWithZero F x} := by rfl

/-- Membership characterization for `valBall`. -/
@[simp] theorem mem_valBall_iff {n : ℤ} {x : F} : x ∈ valBall F n ↔
    x = 0 ∨ WithZero.exp n ≤ TauCeti.normalizedValuationWithZero F x := by rfl

private lemma one_lt_card_residueField_nnrat : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
  have h : 1 < Nat.card 𝓀[F] := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨Nat.card_pos.ne', (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne'⟩
  exact_mod_cast h

private lemma card_residueField_nnrat_ne_zero : (Nat.card 𝓀[F] : ℚ≥0) ≠ 0 :=
  (zero_lt_one.trans (one_lt_card_residueField_nnrat (F := F))).ne'

private lemma mem_valBall_coe_iff {n : ℤ} (u : Fˣ) :
    (u : F) ∈ valBall F n ↔ n ≤ (TauCeti.normalizedValuation F u).toAdd := by
  rw [mem_valBall_iff, normalizedValuationWithZero_coe]
  simp only [u.ne_zero, false_or, WithZero.exp, WithZero.coe_le_coe]; rfl

/-- Membership in `valBall F n` is equivalent to `|x| ≤ q ^ (-n)`. -/
theorem mem_valBall_iff_normalizedAbsoluteValue_le {n : ℤ} {x : F} : x ∈ valBall F n ↔
    TauCeti.normalizedAbsoluteValue F x ≤ (Nat.card 𝓀[F] : ℚ≥0) ^ (-n) := by
  by_cases hx : x = 0
  · subst hx; simp [valBall_def]
  · let u : Fˣ := Units.mk0 x hx
    change (u : F) ∈ valBall F n ↔ normalizedAbsoluteValue F (u : F) ≤ _
    rw [mem_valBall_coe_iff, normalizedAbsoluteValue_coe,
      zpow_le_zpow_iff_right₀ (one_lt_card_residueField_nnrat (F := F)), neg_le_neg_iff]

/-- Zero belongs to every valuation ball. -/
theorem zero_mem_valBall (n : ℤ) : (0 : F) ∈ valBall F n := by exact Or.inl rfl

/-- Every valuation ball is closed under addition. -/
theorem add_mem_valBall {n : ℤ} {x y : F} (hx : x ∈ valBall F n) (hy : y ∈ valBall F n) :
    x + y ∈ valBall F n := by
  rw [mem_valBall_iff_normalizedAbsoluteValue_le] at hx hy ⊢
  exact (isNonarchimedean_normalizedAbsoluteValue x y).trans (max_le hx hy)

/-- Every valuation ball is closed under negation. -/
theorem neg_mem_valBall {n : ℤ} {x : F} (hx : x ∈ valBall F n) : -x ∈ valBall F n := by
  by_cases h0 : x = 0
  · subst h0; simp
  · let u : Fˣ := Units.mk0 x h0; change ((-u : Fˣ) : F) ∈ valBall F n
    rw [mem_valBall_coe_iff, normalizedValuation_neg]; exact (mem_valBall_coe_iff u).mp hx

/-- Every valuation ball is closed under subtraction. -/
theorem sub_mem_valBall {n : ℤ} {x y : F} (hx : x ∈ valBall F n) (hy : y ∈ valBall F n) :
    x - y ∈ valBall F n := by rw [sub_eq_add_neg]; exact add_mem_valBall hx (neg_mem_valBall hy)

/-- Multiplication maps `valBall F m × valBall F n` into `valBall F (m + n)`. -/
theorem mul_mem_valBall {m n : ℤ} {x y : F} (hx : x ∈ valBall F m) (hy : y ∈ valBall F n) :
    x * y ∈ valBall F (m + n) := by
  rw [mem_valBall_iff_normalizedAbsoluteValue_le] at hx hy ⊢
  rw [map_mul, neg_add, zpow_add₀ (card_residueField_nnrat_ne_zero (F := F))]
  exact mul_le_mul' hx hy

/-- Valuation balls are antitone in the level parameter. -/
theorem valBall_antitone {m n : ℤ} (h : m ≤ n) : valBall F n ⊆ valBall F m := fun _ hx ↦ by
  rw [mem_valBall_iff_normalizedAbsoluteValue_le] at hx ⊢
  exact hx.trans ((zpow_le_zpow_iff_right₀ (one_lt_card_residueField_nnrat (F := F))).mpr
    (neg_le_neg h))
end ValuationBalls

/-- The valuation ball `valBall F n` as an additive subgroup of `F`. -/
def valBallAddSubgroup (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℤ) : AddSubgroup F where
  carrier := valBall F n; add_mem' := add_mem_valBall
  zero_mem' := zero_mem_valBall n; neg_mem' := neg_mem_valBall

section ValuationBallsTopology
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- The underlying set of `valBallAddSubgroup F n` is `valBall F n`. -/
@[simp] theorem coe_valBallAddSubgroup (n : ℤ) :
    (valBallAddSubgroup F n : Set F) = valBall F n := by rfl

/-- Membership in `valBallAddSubgroup F n`. -/
@[simp] theorem mem_valBallAddSubgroup_iff {n : ℤ} {x : F} :
    x ∈ valBallAddSubgroup F n ↔ x ∈ valBall F n := by rfl

/-- The level-zero valuation ball is the ring of integers `𝒪[F]`. -/
theorem valBall_zero : valBall F 0 = (𝒪[F] : Set F) := by
  ext x; rw [mem_valBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero]
  exact (mem_integer_iff_normalizedAbsoluteValue_le_one x).symm

/-- Every valuation ball is a uniformizer-power translate of the ring of integers. -/
theorem valBall_eq_smul_integer {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (n : ℤ) : valBall F n = ((ϖ ^ n : Fˣ) : F) • (𝒪[F] : Set F) := by
  ext x; rw [Set.mem_smul_set]
  by_cases hx : x = 0
  · subst hx; exact ⟨fun _ ↦ ⟨0, zero_mem _, by simp⟩, fun _ ↦ zero_mem_valBall n⟩
  · let u : Fˣ := Units.mk0 x hx; change (u : F) ∈ valBall F n ↔ _; rw [mem_valBall_coe_iff]
    refine ⟨fun hle ↦ ⟨((ϖ ^ (-n) * u : Fˣ) : F), ?_, by
      rw [smul_eq_mul, ← Units.val_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
        one_mul]; rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · rw [SetLike.mem_coe, mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul,
        normalizedValuation_zpow_of_eq_ofAdd_one hϖ (-n), toAdd_mul, toAdd_ofAdd]; omega
    · have hy0 : y ≠ 0 := fun h ↦ hx (by simpa [h] using hyx.symm)
      have hu : u = ϖ ^ n * Units.mk0 y hy0 := Units.ext (by simpa [u, smul_eq_mul] using hyx.symm)
      have hyn := (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 y hy0)).mp hy
      rw [hu, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ n, toAdd_mul, toAdd_ofAdd]; omega

/-- The image of the `k`-th power of the maximal ideal in `F` is `valBall F k`. -/
theorem image_maximalIdeal_pow_eq_valBall (k : ℕ) :
    ((↑) : 𝒪[F] → F) '' ((𝓂[F] ^ k : Ideal 𝒪[F]) : Set 𝒪[F]) = valBall F k := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (isUniformizer_iff_exists_irreducible F π).mp hπ
  rw [hϖ_irr.image_maximalIdeal_pow_eq_smul k,
    valBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (k : ℤ)]
  congr 1; rw [zpow_natCast, Units.val_pow_eq_pow_val, hϖ_eq]

private lemma image_maximalIdeal_pow_zero :
    ((↑) : 𝒪[F] → F) '' ((𝓂[F] ^ (0 : ℕ) : Ideal 𝒪[F]) : Set 𝒪[F]) = (𝒪[F] : Set F) := by
  rw [image_maximalIdeal_pow_eq_valBall 0, Nat.cast_zero, valBall_zero]

/-- Every valuation ball is open in `F`. -/
theorem isOpen_valBall (n : ℤ) : IsOpen (valBall F n) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  rw [valBall_eq_smul_integer ((isUniformizer_def π).mp hπ) n,
    ← image_maximalIdeal_pow_zero (F := F)]
  exact (isOpen_image_maximalIdeal_pow F 0).smul₀ (π ^ n).ne_zero

/-- Every valuation ball is compact in `F`. -/
theorem isCompact_valBall (n : ℤ) : IsCompact (valBall F n) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  rw [valBall_eq_smul_integer ((isUniformizer_def π).mp hπ) n,
    ← image_maximalIdeal_pow_zero (F := F)]
  exact (isCompact_image_maximalIdeal_pow F 0).smul ((π ^ n : Fˣ) : F)

/-- Every neighborhood of `0` in `F` contains a valuation ball `valBall F n`. -/
theorem exists_valBall_subset_of_mem_nhds_zero {s : Set F} (hs : s ∈ 𝓝 (0 : F)) :
    ∃ n : ℤ, valBall F n ⊆ s := by
  obtain ⟨k, -, hk⟩ := (hasBasis_nhds_zero_maximalIdeal_pow F).mem_iff.mp hs
  exact ⟨(k : ℤ), by rwa [← image_maximalIdeal_pow_eq_valBall k]⟩

/-- Every element of `F` lies in some valuation ball `valBall F n`. -/
theorem exists_mem_valBall (x : F) : ∃ n : ℤ, x ∈ valBall F n := by
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ zero_mem_valBall 0⟩
  · exact ⟨(normalizedValuation F (Units.mk0 x hx)).toAdd,
      (mem_valBall_coe_iff (Units.mk0 x hx)).mpr le_rfl⟩

/-- Every valuation ball is nonempty. -/
theorem valBall_nonempty (n : ℤ) : (valBall F n).Nonempty := ⟨0, zero_mem_valBall n⟩

private lemma vadd_valBall_eq_or_disjoint (m : ℤ) (a b : F) :
    a +ᵥ valBall F m = b +ᵥ valBall F m ∨ Disjoint (a +ᵥ valBall F m) (b +ᵥ valBall F m) := by
  by_cases hab : a - b ∈ valBall F m
  · left; ext x; simp only [Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨(a - b) + v, add_mem_valBall hab hv, by linear_combination h⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨v - (a - b), sub_mem_valBall hv hab, by linear_combination h⟩⟩
  · right; rw [Set.disjoint_left]; rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hx⟩
    simp only [vadd_eq_add] at hx
    exact hab ((show a - b = v₂ - v₁ by linear_combination hx.symm) ▸ sub_mem_valBall hv₂ hv₁)

/-- Any compact subset `K ⊆ F` is covered by finitely many pairwise disjoint cosets of
`valBall F m`, each meeting `K`. -/
theorem exists_coset_representatives_valBall {K : Set F} (hK : IsCompact K) (m : ℤ) :
    ∃ t : Finset F,
      (∀ a ∈ t, ∃ z ∈ K, z - a ∈ valBall F m) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Disjoint (a +ᵥ valBall F m) (b +ᵥ valBall F m)) ∧
      (∀ x ∈ K, ∃ a ∈ t, x ∈ a +ᵥ valBall F m) := by
  classical
  obtain ⟨s, hsK, hsfin, hscov⟩ := hK.elim_finite_subcover_image
    (fun a _ ↦ (isOpen_valBall m).vadd a)
    (fun x hx ↦ Set.mem_biUnion hx ⟨0, zero_mem_valBall m, by simp⟩)
  have hdedup : ∀ u : Finset F, ∃ t : Finset F, t ⊆ u ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Disjoint (a +ᵥ valBall F m) (b +ᵥ valBall F m)) ∧
      (∀ a ∈ u, ∃ b ∈ t, a +ᵥ valBall F m = b +ᵥ valBall F m) := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | @insert x u _ ih =>
      obtain ⟨t, htu, hdisj, hrep⟩ := ih
      by_cases hex : ∃ b ∈ t, x +ᵥ valBall F m = b +ᵥ valBall F m
      · exact ⟨t, htu.trans (Finset.subset_insert x u), hdisj,
          fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hex) (hrep a)⟩
      · refine ⟨insert x t, Finset.insert_subset_insert x htu, fun a ha b hb hab ↦ ?_,
          fun a ha ↦ (Finset.mem_insert.mp ha).elim
            (fun h ↦ ⟨a, h ▸ Finset.mem_insert_self x t, rfl⟩)
            fun hau ↦ let ⟨b, hbt, hbeq⟩ := hrep a hau; ⟨b, Finset.mem_insert_of_mem hbt, hbeq⟩⟩
        rcases Finset.mem_insert.mp ha with rfl | hat <;>
          rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact (hab rfl).elim
        · exact (vadd_valBall_eq_or_disjoint m a b).resolve_left fun h ↦ hex ⟨b, hbt, h⟩
        · exact ((vadd_valBall_eq_or_disjoint m b a).resolve_left fun h ↦ hex ⟨a, hat, h⟩).symm
        · exact hdisj a hat b hbt hab
  obtain ⟨t, hts, hdisj, hrep⟩ := hdedup hsfin.toFinset
  refine ⟨t, fun a hat ↦ ⟨a, hsK (hsfin.mem_toFinset.mp (hts hat)), by simp⟩, hdisj, fun x hx ↦ ?_⟩
  obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hscov hx)
  obtain ⟨b, hbt, hbeq⟩ := hrep a (hsfin.mem_toFinset.mpr has)
  exact ⟨b, hbt, hbeq ▸ hxa⟩
end ValuationBallsTopology

/-- The ring of integers `𝒪[F]` packaged as a `TopologicalSpace.PositiveCompacts F`. -/
noncomputable def integerPositiveCompacts (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    TopologicalSpace.PositiveCompacts F where
  carrier := (𝒪[F] : Set F)
  isCompact' := valBall_zero (F := F) ▸ isCompact_valBall 0
  interior_nonempty' := by
    have hopen : IsOpen (𝒪[F] : Set F) := valBall_zero (F := F) ▸ isOpen_valBall 0
    rw [hopen.interior_eq]; exact ⟨0, zero_mem _⟩

/-- The normalized additive Haar measure on `F`, giving `𝒪[F]` measure `1`. -/
noncomputable def haarMeasure (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] :
    MeasureTheory.Measure F :=
  MeasureTheory.Measure.addHaarMeasure (integerPositiveCompacts F)

section HaarMeasure
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- The underlying set of `integerPositiveCompacts F` is `(𝒪[F] : Set F)`. -/
@[simp] theorem coe_integerPositiveCompacts :
    (integerPositiveCompacts F : Set F) = (𝒪[F] : Set F) := by rfl

/-- Definitional unfolding of `haarMeasure`. -/
theorem haarMeasure_def [MeasurableSpace F] [BorelSpace F] :
    haarMeasure F = MeasureTheory.Measure.addHaarMeasure (integerPositiveCompacts F) := by rfl

/-- `haarMeasure F` is an additive Haar measure on `F`. -/
theorem isAddHaarMeasure_haarMeasure [MeasurableSpace F] [BorelSpace F] :
    (haarMeasure F).IsAddHaarMeasure := by rw [haarMeasure_def]; infer_instance

/-- Instance making `(haarMeasure F).IsAddHaarMeasure` available automatically. -/
instance instIsAddHaarMeasureHaarMeasure [MeasurableSpace F] [BorelSpace F] :
    (haarMeasure F).IsAddHaarMeasure := isAddHaarMeasure_haarMeasure

/-- The ring of integers `𝒪[F]` has Haar measure `1`. -/
@[simp] theorem haarMeasure_integer [MeasurableSpace F] [BorelSpace F] :
    haarMeasure F (𝒪[F] : Set F) = 1 := by
  rw [haarMeasure_def, ← coe_integerPositiveCompacts]; exact Measure.addHaarMeasure_self

private lemma ennreal_coe_nnrat_inv {q : ℚ≥0} (hq : q ≠ 0) :
    ((q⁻¹ : ℚ≥0) : ℝ≥0∞) = (q : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.coe_nnratCast, ← ENNReal.coe_nnratCast, NNRat.cast_inv,
    ENNReal.coe_inv (by exact_mod_cast hq)]

private lemma haarMeasure_smul_integer_ne_zero [MeasurableSpace F] [BorelSpace F]
    (a : 𝒪[F]) (ha : (a : F) ≠ 0) (E : Set F) :
    haarMeasure F ((a : F) • E) =
      (TauCeti.normalizedAbsoluteValue F (a : F) : ℝ≥0∞) * haarMeasure F E := by
  let e : F ≃ₜ+ (Fin 1 → F) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl, continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply 0 }
  let μ₁ : Measure (Fin 1 → F) := (haarMeasure F).map e
  have : μ₁.IsAddHaarMeasure := e.isAddHaarMeasure_map (haarMeasure F)
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (isUniformizer_iff_exists_irreducible F π).mp hπ
  let ua : Fˣ := Units.mk0 (a : F) ha
  let k : ℕ := (normalizedValuation F ua).toAdd.toNat
  have hk_eq : (k : ℤ) = (normalizedValuation F ua).toAdd :=
    Int.toNat_of_nonneg ((mem_integer_iff_toAdd_normalizedValuation_nonneg ua).mp a.2)
  have hϖk_ne : ((ϖ ^ k : 𝒪[F]) : F) ≠ 0 := by
    rw [Subring.coe_pow]; exact pow_ne_zero k (hϖ_eq ▸ π.ne_zero)
  have hval_ϖk : (normalizedValuation F (Units.mk0 ((ϖ ^ k : 𝒪[F]) : F) hϖk_ne)).toAdd = k := by
    rw [show Units.mk0 ((ϖ ^ k : 𝒪[F]) : F) hϖk_ne = π ^ (k : ℤ) by ext; simp [hϖ_eq, zpow_natCast],
      normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).mp hπ), toAdd_ofAdd]
  let A : Matrix (Fin 1) (Fin 1) 𝒪[F] := Matrix.of fun _ _ ↦ a
  have hdet : Associated A.det (ϖ ^ k) := by
    simpa [A, Matrix.det_fin_one] using associated_of_dvd_dvd
      (by rw [dvd_iff_toAdd_normalizedValuation_le ha hϖk_ne, hval_ϖk, hk_eq])
      (by rw [dvd_iff_toAdd_normalizedValuation_le hϖk_ne ha, hval_ϖk, hk_eq])
  have hscale := Measure.addHaar_image_mulVec μ₁ (A := A) (k := k) hϖ_irr hdet (e '' E)
  have hvec : ∀ x : F, (A.map (algebraMap 𝒪[F] F)).mulVec (e x) = e ((a : F) * x) := fun x ↦
    funext fun i ↦ by
      fin_cases i; change ((A.map (algebraMap 𝒪[F] F)).mulVec (e x)) 0 = (a : F) * x
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, A, Matrix.of_apply]
      rfl
  have he : MeasurableEmbedding (⇑e) := e.toHomeomorph.measurableEmbedding
  have hμ₁_eq : ∀ S : Set F, μ₁ (e '' S) = haarMeasure F S := fun S ↦ by
    change ((haarMeasure F).map (⇑e)) (e '' S) = haarMeasure F S
    rw [he.map_apply, Set.preimage_image_eq S e.injective]
  rw [show (A.map (algebraMap 𝒪[F] F)).mulVec '' (e '' E) = e '' ((a : F) • E) by
    ext v; simp [Set.mem_image, Set.mem_smul_set, hvec], hμ₁_eq ((a : F) • E), hμ₁_eq E] at hscale
  rw [hscale]; congr 1
  rw [show normalizedAbsoluteValue F (a : F) = ((Nat.card 𝓀[F] : ℚ≥0) ^ k)⁻¹ by
      have h := normalizedAbsoluteValue_coe (K := F) ua; rwa [← hk_eq, zpow_neg, zpow_natCast] at h,
    one_div, ennreal_coe_nnrat_inv (pow_ne_zero k (card_residueField_nnrat_ne_zero (F := F)))]
  congr 1; rw [← ENNReal.coe_nnratCast, NNRat.cast_pow, NNRat.cast_natCast, ENNReal.coe_pow,
    ENNReal.coe_natCast]

/-- Unit scaling transformation law for the normalized additive Haar measure on `F`. -/
theorem haarMeasure_smul_units [MeasurableSpace F] [BorelSpace F] (u : Fˣ) (E : Set F) :
    haarMeasure F ((u : F) • E) =
      (TauCeti.normalizedAbsoluteValue F (u : F) : ℝ≥0∞) * haarMeasure F E := by
  by_cases hu : (u : F) ∈ 𝒪[F]
  · exact haarMeasure_smul_integer_ne_zero ⟨(u : F), hu⟩ u.ne_zero E
  · have hinv : ((u⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
      rw [mem_integer_iff_toAdd_normalizedValuation_nonneg] at hu ⊢; rw [map_inv, toAdd_inv]; omega
    have hstep :=
      haarMeasure_smul_integer_ne_zero ⟨((u⁻¹ : Fˣ) : F), hinv⟩ u⁻¹.ne_zero ((u : F) • E)
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hstep
    rw [← one_mul (haarMeasure F ((u : F) • E)),
      ← show (normalizedAbsoluteValue F (u : F) : ℝ≥0∞) *
          (normalizedAbsoluteValue F ((u⁻¹ : Fˣ) : F) : ℝ≥0∞) = 1 by
        rw [← ENNReal.coe_nnratCast, ← ENNReal.coe_nnratCast, ← ENNReal.coe_mul, ← NNRat.cast_mul,
          ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, NNRat.cast_one,
          ENNReal.coe_one], mul_assoc, ← hstep]

/-- The normalized Haar measure of `valBall F n` is `((Nat.card 𝓀[F]) ^ n)⁻¹`. -/
theorem haarMeasure_valBall [MeasurableSpace F] [BorelSpace F] (n : ℤ) :
    haarMeasure F (valBall F n) = ((Nat.card 𝓀[F] : ℝ≥0∞) ^ n)⁻¹ := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  have hπ_val := (isUniformizer_def π).mp hπ
  rw [valBall_eq_smul_integer hπ_val n, haarMeasure_smul_units, haarMeasure_integer, mul_one,
    normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hπ_val n, toAdd_ofAdd,
    zpow_neg, ennreal_coe_nnrat_inv (zpow_ne_zero n (card_residueField_nnrat_ne_zero (F := F)))]
  congr 1; rw [← ENNReal.coe_nnratCast, NNRat.cast_zpow, NNRat.cast_natCast,
    ENNReal.coe_zpow (by exact_mod_cast (card_residueField_nnrat_ne_zero (F := F))) n,
    ENNReal.coe_natCast]

private lemma haarMeasure_valBall_toReal_ne_zero [MeasurableSpace F] [BorelSpace F] (n : ℤ) :
    (haarMeasure F (valBall F n)).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr
    ⟨((isOpen_valBall n).measure_pos (haarMeasure F) (valBall_nonempty n)).ne',
     (isCompact_valBall n).measure_lt_top.ne⟩
end HaarMeasure

section SchwartzSpace

/-- The local Schwartz space of locally constant, compactly supported complex-valued functions. -/
def schwartzSpace (V : Type*) [TopologicalSpace V] : Submodule ℂ (V → ℂ) where
  carrier := {f : V → ℂ | IsLocallyConstant f ∧ HasCompactSupport f}
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' := fun c _ hf ↦ ⟨hf.1.comp (c • ·), hf.2.smul_left⟩

/-- Membership characterization for `schwartzSpace V`. -/
@[simp] theorem mem_schwartzSpace_iff {V : Type*} [TopologicalSpace V] {f : V → ℂ} :
    f ∈ schwartzSpace V ↔ IsLocallyConstant f ∧ HasCompactSupport f := by rfl

/-- The punctured local Schwartz space of Schwartz functions whose support avoids `0`. -/
def puncturedSchwartzSpace (V : Type*) [Zero V] [TopologicalSpace V] : Submodule ℂ (V → ℂ) where
  carrier := {f : V → ℂ | f ∈ schwartzSpace V ∧ (0 : V) ∉ tsupport f}
  add_mem' := fun {f g} hf hg ↦ ⟨(schwartzSpace V).add_mem hf.1 hg.1, fun h0 ↦
    (tsupport_add (f := f) (g := g) h0).elim hf.2 hg.2⟩
  zero_mem' := ⟨(schwartzSpace V).zero_mem, by simp⟩
  smul_mem' := fun c f hf ↦ ⟨(schwartzSpace V).smul_mem c hf.1, fun h0 ↦
    hf.2 (tsupport_smul_subset_right (fun _ : V ↦ c) f h0)⟩

/-- Membership characterization for `puncturedSchwartzSpace V`. -/
@[simp] theorem mem_puncturedSchwartzSpace_iff {V : Type*} [Zero V] [TopologicalSpace V]
    {f : V → ℂ} :
    f ∈ puncturedSchwartzSpace V ↔ f ∈ schwartzSpace V ∧ (0 : V) ∉ tsupport f := by rfl

/-- A local Schwartz function belongs to `puncturedSchwartzSpace V` iff it vanishes at `0`. -/
theorem mem_puncturedSchwartzSpace_iff_apply_zero {V : Type*} [Zero V] [TopologicalSpace V]
    {f : V → ℂ} (hf : f ∈ schwartzSpace V) : f ∈ puncturedSchwartzSpace V ↔ f 0 = 0 := by
  rw [mem_puncturedSchwartzSpace_iff]
  refine ⟨fun h ↦ by by_contra hne; exact h.2 (subset_tsupport f hne), fun h0 ↦ ⟨hf, fun hmem ↦ ?_⟩⟩
  have hsub : Function.support f ⊆ (f ⁻¹' ({0} : Set ℂ))ᶜ := fun _ hx hfx ↦ hx hfx
  exact closure_minimal hsub (hf.1 {0}).isClosed_compl hmem h0

/-- The constant-valued indicator of a compact open set lies in `schwartzSpace V`. -/
theorem schwartz_indicator_isCompact_isOpen {V : Type*} [TopologicalSpace V] [T2Space V]
    {U : Set V} (hKc : IsCompact U) (hUo : IsOpen U) (c : ℂ) :
    U.indicator (fun _ ↦ c) ∈ schwartzSpace V := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hKc Set.support_indicator_subset⟩
  by_cases hx : x ∈ U
  · exact Filter.mem_of_superset (hUo.mem_nhds hx) fun y hy ↦ by
      change U.indicator (fun _ ↦ c) y = U.indicator (fun _ ↦ c) x
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
  · exact Filter.mem_of_superset (hKc.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
      change U.indicator (fun _ ↦ c) y = U.indicator (fun _ ↦ c) x
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

section LocalFieldSchwartz
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every local Schwartz function on `F` is integrable with respect to `haarMeasure F`. -/
theorem schwartz_integrable [MeasurableSpace F] [BorelSpace F] {f : F → ℂ}
    (hf : f ∈ schwartzSpace F) : Integrable f (haarMeasure F) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

/-- Every local Schwartz function on `F` vanishes outside some valuation ball `valBall F (-M)`. -/
theorem schwartz_exists_support_bound {φ : F → ℂ} (hφ : φ ∈ schwartzSpace F) :
    ∃ M : ℤ, ∀ x : F, x ∉ valBall F (-M) → φ x = 0 := by
  obtain ⟨s, hs⟩ := hφ.2.elim_finite_subcover (fun n : ℕ ↦ valBall F (-(n : ℤ)))
    (fun n ↦ isOpen_valBall (-(n : ℤ))) fun x _ ↦
      let ⟨m, hm⟩ := exists_mem_valBall x
      Set.mem_iUnion.mpr ⟨(-m).toNat, valBall_antitone (by omega) hm⟩
  refine ⟨(s.sup id : ℕ), fun x hx ↦ ?_⟩
  by_contra hne
  obtain ⟨n, hns, hxn⟩ := Set.mem_iUnion₂.mp (hs (subset_tsupport φ hne))
  have hle : n ≤ s.sup id := Finset.le_sup (f := id) hns
  exact hx (valBall_antitone (by omega) hxn)

/-- Non-vacuity witness: the indicator of `𝒪[F]` is a nonzero element of `schwartzSpace F`. -/
theorem exists_nonzero_mem_schwartzSpace : ∃ φ : F → ℂ, φ ∈ schwartzSpace F ∧ φ ≠ 0 :=
  ⟨(valBall F 0).indicator (fun _ ↦ (1 : ℂ)),
    schwartz_indicator_isCompact_isOpen (isCompact_valBall 0) (isOpen_valBall 0) 1,
    fun h ↦ by have h0 := congr_fun h 0; simp at h0⟩

private lemma schwartz_exists_invariance_level {φ : F → ℂ} (hφ : φ ∈ schwartzSpace F) :
    ∃ m : ℤ, ∀ x : F, ∀ h ∈ valBall F m, φ (x + h) = φ x := by
  classical
  have hloc : ∀ x : F, ∃ n : ℤ, ∀ y ∈ x +ᵥ valBall F n, φ y = φ x := fun x ↦ by
    have hc : ContinuousAt (fun h : F ↦ x + h) 0 := continuousAt_const.add continuousAt_id
    obtain ⟨n, hn⟩ := exists_valBall_subset_of_mem_nhds_zero
      (hc.preimage_mem_nhds (by simpa using (hφ.1 {φ x}).mem_nhds rfl))
    exact ⟨n, fun y ⟨v, hv, h⟩ ↦ h ▸ hn hv⟩
  choose n hn using hloc
  obtain ⟨s, -, hsfin, hscov⟩ := hφ.2.elim_finite_subcover_image
    (fun x _ ↦ (isOpen_valBall (n x)).vadd x)
    (fun x hx ↦ Set.mem_biUnion hx ⟨0, zero_mem_valBall (n x), by simp⟩)
  let M : ℤ := (hsfin.toFinset.sup fun a ↦ (n a).toNat : ℕ)
  have hon : ∀ x ∈ tsupport φ, ∀ h ∈ valBall F M, φ (x + h) = φ x := fun x hx h hh ↦ by
    obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hscov hx)
    have hna : n a ≤ M := by
      have := Finset.le_sup (f := fun b ↦ (n b).toNat) (hsfin.mem_toFinset.mpr has); omega
    have hxa' := hn a x hxa; simp only [Set.mem_vadd_set, vadd_eq_add] at hxa
    rcases hxa with ⟨v, hv, rfl⟩
    rw [hn a (a + v + h) ⟨v + h, add_mem_valBall hv (valBall_antitone hna hh), by simp [add_assoc]⟩,
      hxa']
  refine ⟨M, fun x h hh ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact hon x hx h hh
  · by_cases hxh : x + h ∈ tsupport φ
    · simpa [add_neg_cancel_right] using (hon (x + h) hxh (-h) (neg_mem_valBall hh)).symm
    · rw [show φ x = 0 by by_contra hne; exact hx (subset_tsupport φ hne),
        show φ (x + h) = 0 by by_contra hne; exact hxh (subset_tsupport φ hne)]
end LocalFieldSchwartz
end SchwartzSpace

section Fourier1D
/-- A smooth nontrivial unitary additive character of `F`. -/
def IsSmoothUnitaryChar {F : Type u} [AddMonoid F] [TopologicalSpace F]
    (ψ : AddChar F ℂ) : Prop :=
  Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1

/-- Definitional unfolding of `IsSmoothUnitaryChar`. -/
theorem isSmoothUnitaryChar_def {F : Type u} [AddMonoid F] [TopologicalSpace F]
    (ψ : AddChar F ℂ) :
    IsSmoothUnitaryChar ψ ↔ Continuous ψ ∧ (∀ x : F, ‖ψ x‖ = 1) ∧ ∃ x : F, ψ x ≠ 1 := by rfl

private lemma eq_zero_of_eq_mul_char_neg {F : Type u} [AddCommGroup F] {ψ : AddChar F ℂ}
    {x : F} {w : ℂ} (hψ : ψ x ≠ 1) (h : w = ψ (-x) * w) : w = 0 := by
  have hne1 : ψ (-x) ≠ 1 := fun heq ↦ hψ <| by
    have hp : ψ x * ψ (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rwa [heq, mul_one] at hp
  exact (mul_eq_zero.mp (show (1 - ψ (-x)) * w = 0 by linear_combination h)).resolve_left
    (sub_ne_zero.mpr (Ne.symm hne1))

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma eq_one_of_norm_eq_one_of_pow_sub_one_lt_one {z : ℂ} (hz : ‖z‖ = 1)
    (hpow : ∀ k : ℕ, ‖z ^ k - 1‖ < 1) : z = 1 := by
  have hsq : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun w hw ↦ by
    have h := Complex.normSq_eq_norm_sq w; rw [hw, one_pow, Complex.normSq_apply] at h; linarith
  have hgt : ∀ w : ℂ, ‖w‖ = 1 → ‖w - 1‖ < 1 → (1 : ℝ) / 2 < w.re := fun w hw hlt ↦ by
    have h1 : ‖w - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1)]
    have h2 : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    nlinarith [hsq w hw]
  have hind : ∀ n : ℕ, (2 : ℝ) ^ n * (1 - z.re) ≤ 1 - (z ^ (2 ^ n)).re := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hw : ‖z ^ (2 ^ n)‖ = 1 := by rw [norm_pow, hz, one_pow]
      have hre : (z ^ (2 ^ (n + 1))).re = (z ^ (2 ^ n)).re ^ 2 - (z ^ (2 ^ n)).im ^ 2 := by
        rw [show z ^ (2 ^ (n + 1)) = (z ^ (2 ^ n)) ^ 2 by rw [← pow_mul, pow_succ]]
        simp [sq, Complex.mul_re]
      have hnn : 0 ≤ 1 - (z ^ (2 ^ n)).re := by linarith [Complex.re_le_norm (z ^ (2 ^ n))]
      rw [pow_succ']; nlinarith [hsq _ hw, hgt _ hw (hpow (2 ^ n))]
  have hre_eq : z.re = 1 := by
    by_contra hne
    have hle : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
    have hpos : 0 < 1 - z.re := by linarith [lt_of_le_of_ne hle hne]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - z.re))
    have hmul : 1 < (2 : ℝ) ^ n * (1 - z.re) :=
      (div_lt_iff₀ hpos).mp (hn.trans (by exact_mod_cast Nat.lt_two_pow_self))
    linarith [hind n, hgt _ (by rw [norm_pow, hz, one_pow]) (hpow (2 ^ n))]
  exact Complex.ext (by rw [Complex.one_re]; exact hre_eq)
    (by rw [Complex.one_im]; nlinarith [hsq z hz])

/-- Every smooth nontrivial unitary additive character `ψ` on `F` has a conductor `c : ℤ`:
`ψ` is trivial on `valBall F c` and nontrivial on `valBall F (c - 1)`. -/
theorem exists_conductor {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryChar ψ) :
    ∃ c : ℤ, (∀ x ∈ valBall F c, ψ x = 1) ∧ (∃ x ∈ valBall F (c - 1), ψ x ≠ 1) := by
  classical
  rcases hψ with ⟨hcont, hunit, ⟨x₀, hx₀⟩⟩
  obtain ⟨N, hN⟩ := exists_valBall_subset_of_mem_nhds_zero <| hcont.continuousAt.preimage_mem_nhds
    (by rw [AddChar.map_zero_eq_one]; exact Metric.ball_mem_nhds 1 zero_lt_one)
  have htrivN : ∀ x ∈ valBall F N, ψ x = 1 := fun x hx ↦
    eq_one_of_norm_eq_one_of_pow_sub_one_lt_one (hunit x) fun k ↦ by
      have hball : ψ (k • x) ∈ Metric.ball (1 : ℂ) 1 := hN ((valBallAddSubgroup F N).nsmul_mem hx k)
      rwa [Metric.mem_ball, dist_eq_norm, AddChar.map_nsmul_eq_pow] at hball
  obtain ⟨M, hM⟩ := exists_mem_valBall x₀
  have hnotM : ¬ ∀ x ∈ valBall F M, ψ x = 1 := fun h ↦ hx₀ (h x₀ hM)
  have hMN : M < N := by
    by_contra hle; exact hnotM fun x hx ↦ htrivN x (valBall_antitone (not_lt.mp hle) hx)
  let P : ℕ → Prop := fun k ↦ ∀ x ∈ valBall F (M + (k : ℤ)), ψ x = 1
  have hex : ∃ k : ℕ, P k := ⟨(N - M).toNat, by
    dsimp only [P]; rw [show M + ((N - M).toNat : ℤ) = N by omega]; exact htrivN⟩
  have hk₀_pos : 0 < Nat.find hex := by
    by_contra h0; have hk := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at hk; exact hnotM (by simpa [P] using hk)
  refine ⟨M + (Nat.find hex : ℤ), Nat.find_spec hex, ?_⟩
  have hprev : ¬ ∀ x ∈ valBall F (M + (Nat.find hex : ℤ) - 1), ψ x = 1 := by
    rw [show M + (Nat.find hex : ℤ) - 1 = M + ((Nat.find hex - 1 : ℕ) : ℤ) by omega]
    exact Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one)
  push Not at hprev; exact hprev

/-- The one-dimensional local Fourier transform with respect to `ψ` and `haarMeasure F`. -/
noncomputable def fourier1D [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ)
    (φ : F → ℂ) (y : F) : ℂ :=
  ∫ x : F, φ x * ψ (x * y) ∂(haarMeasure F)

/-- Definitional unfolding of `fourier1D`. -/
theorem fourier1D_def [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ) (φ : F → ℂ) (y : F) :
    fourier1D ψ φ y = ∫ x : F, φ x * ψ (x * y) ∂(haarMeasure F) := by rfl

/-- The Fourier transform of `0` is `0`. -/
@[simp] theorem fourier1D_zero [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ) (y : F) :
    fourier1D ψ 0 y = 0 := by simp [fourier1D_def]

/-- Additivity of `fourier1D` on `schwartzSpace F`. -/
theorem fourier1D_add [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryChar ψ) {φ₁ φ₂ : F → ℂ} (h₁ : φ₁ ∈ schwartzSpace F)
    (h₂ : φ₂ ∈ schwartzSpace F) (y : F) :
    fourier1D ψ (φ₁ + φ₂) y = fourier1D ψ φ₁ y + fourier1D ψ φ₂ y := by
  have hint : ∀ {φ : F → ℂ}, φ ∈ schwartzSpace F →
      Integrable (fun x : F ↦ φ x * ψ (x * y)) (haarMeasure F) := fun {φ} hφ ↦
    (hφ.1.continuous.mul
      (hψ.1.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
        hφ.2.mul_right
  simp only [fourier1D_def, Pi.add_apply, add_mul]; exact integral_add (hint h₁) (hint h₂)

/-- Scalar linearity of `fourier1D`. -/
theorem fourier1D_smul [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ) (c : ℂ)
    (φ : F → ℂ) (y : F) : fourier1D ψ (c • φ) y = c * fourier1D ψ φ y := by
  simp only [fourier1D_def, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _

/-- Translation equivariance of `fourier1D`. -/
theorem fourier1D_translate [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ)
    (φ : F → ℂ) (b y : F) :
    fourier1D ψ (fun x ↦ φ (x + b)) y = ψ (-(b * y)) * fourier1D ψ φ y := by
  simp only [fourier1D_def]
  rw [show (fun x : F ↦ φ (x + b) * ψ (x * y)) =
      fun x : F ↦ ψ (-(b * y)) * (φ (x + b) * ψ ((x + b) * y)) by
    ext x; rw [show ψ (x * y) = ψ (-(b * y)) * ψ ((x + b) * y) by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring]; ring, integral_const_mul]
  congr 1; exact integral_add_right_eq_self (fun u : F ↦ φ u * ψ (u * y)) b

/-- Dilation equivariance of `fourier1D`. -/
theorem fourier1D_dilate [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ)
    (φ : F → ℂ) (t : Fˣ) (y : F) :
    fourier1D ψ (fun x ↦ φ ((t : F) * x)) y =
      ((TauCeti.normalizedAbsoluteValue F (t : F) : ℝ)⁻¹ : ℂ) *
        fourier1D ψ φ (((t⁻¹ : Fˣ) : F) * y) := by
  let h : F ≃ₜ F := Homeomorph.mulLeft₀ (t : F) t.ne_zero
  have hemb : MeasurableEmbedding h := h.measurableEmbedding
  have hmap : (haarMeasure F).map h =
      (normalizedAbsoluteValue F (t : F) : ℝ≥0∞)⁻¹ • haarMeasure F := by
    ext s _; rw [hemb.map_apply, smul_apply, smul_eq_mul, show h ⁻¹' s = ((t⁻¹ : Fˣ) : F) • s by
      ext x; simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      refine ⟨fun hx ↦ ⟨(t : F) * x, hx, by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩,
        fun ⟨z, hz, hzx⟩ ↦ by
          change (t : F) * x ∈ s
          rwa [← hzx, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩,
      haarMeasure_smul_units]; congr 1
    rw [show normalizedAbsoluteValue F ((t⁻¹ : Fˣ) : F) = (normalizedAbsoluteValue F (t : F))⁻¹
      from eq_inv_of_mul_eq_one_left (by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]),
      ennreal_coe_nnrat_inv fun h0 ↦ t.ne_zero ((AbsoluteValue.eq_zero _).mp h0)]
  let g : F → ℂ := fun u ↦ φ u * ψ (u * (((t⁻¹ : Fˣ) : F) * y))
  simp only [fourier1D_def]
  rw [show (fun x : F ↦ φ ((t : F) * x) * ψ (x * y)) = fun x ↦ g (h x) by
    ext x; change φ ((t : F) * x) * ψ (x * y) = φ ((t : F) * x) * ψ (((t : F) * x) * _)
    congr 2; rw [show (t : F) * x * (((t⁻¹ : Fˣ) : F) * y) =
      ((t : F) * ((t⁻¹ : Fˣ) : F)) * (x * y) by ring,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul],
    ← hemb.integral_map g, hmap, integral_smul_measure]
  change (((normalizedAbsoluteValue F (t : F) : ℝ≥0∞)⁻¹).toReal : ℂ) * _ = _
  rw [show ((normalizedAbsoluteValue F (t : F) : ℝ≥0∞)⁻¹).toReal =
      (normalizedAbsoluteValue F (t : F) : ℝ)⁻¹ by
    rw [ENNReal.toReal_inv, ← ENNReal.coe_nnratCast, ENNReal.coe_toReal]; simp [NNRat.cast_def],
    Complex.ofReal_inv]

private lemma exists_mem_valBall_mul_char_ne_one {ψ : AddChar F ℂ} {c m : ℤ}
    (hnt : ∃ z ∈ valBall F (c - 1), ψ z ≠ 1) {y : F} (hy : y ∉ valBall F (c - m)) :
    ∃ b ∈ valBall F m, ψ (b * y) ≠ 1 := by
  have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ zero_mem_valBall _)
  obtain ⟨z, hz, hψz⟩ := hnt
  have hz0 : z ≠ 0 := fun h ↦ hψz (by rw [h, AddChar.map_zero_eq_one])
  let uy : Fˣ := Units.mk0 y hy0; let uz : Fˣ := Units.mk0 z hz0
  have hvy_lt := lt_of_not_ge fun hge ↦ hy ((mem_valBall_coe_iff uy).mpr hge)
  have hvz := (mem_valBall_coe_iff uz).mp hz
  refine ⟨((uz * uy⁻¹ : Fˣ) : F), ?_, by simpa [uz, uy, mul_assoc, inv_mul_cancel₀ hy0] using hψz⟩
  rw [mem_valBall_coe_iff, map_mul, map_inv, toAdd_mul, toAdd_inv]; omega

/-- The one-dimensional local Fourier transform preserves `schwartzSpace F`. -/
theorem fourier1D_mem_schwartz [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryChar ψ) {φ : F → ℂ} (hφ : φ ∈ schwartzSpace F) :
    fourier1D ψ φ ∈ schwartzSpace F := by
  obtain ⟨c, htriv, hnt⟩ := exists_conductor hψ
  obtain ⟨M, hM⟩ := schwartz_exists_support_bound hφ
  obtain ⟨m, hm⟩ := schwartz_exists_invariance_level hφ
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun y ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_valBall (c - m)) fun y hy ↦ ?_⟩
  · refine Filter.mem_of_superset ((isOpen_valBall (c + M)).vadd y |>.mem_nhds
      ⟨0, zero_mem_valBall _, by simp⟩) fun z ⟨h, hh, hz⟩ ↦ ?_
    rw [← hz]; simp only [vadd_eq_add, fourier1D_def]; congr 1; ext x
    by_cases hx : x ∈ valBall F (-M)
    · rw [mul_add, AddChar.map_add_eq_mul, htriv (x * h)
        (by simpa [show -M + (c + M) = c by ring] using mul_mem_valBall hx hh), mul_one]
    · rw [hM x hx, zero_mul, zero_mul]
  · by_contra hnot
    obtain ⟨b, hb, hψby⟩ := exists_mem_valBall_mul_char_ne_one hnt hnot
    exact hy (eq_zero_of_eq_mul_char_neg hψby <| calc
      fourier1D ψ φ y = fourier1D ψ (fun x ↦ φ (x + b)) y := by
        simp only [fourier1D_def]; congr 1; ext x; rw [hm x b hb]
      _ = ψ (-(b * y)) * fourier1D ψ φ y := fourier1D_translate ψ φ b y)

private lemma fourier1D_indicator_valBall_of_mem [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} {c : ℤ} (htriv : ∀ x ∈ valBall F c, ψ x = 1)
    {m : ℤ} {y : F} (hy : y ∈ valBall F (c - m)) :
    fourier1D ψ ((valBall F m).indicator (fun _ ↦ (1 : ℂ))) y =
      ((haarMeasure F (valBall F m)).toReal : ℂ) := by
  rw [fourier1D_def, show (fun x : F ↦ (valBall F m).indicator (fun _ ↦ (1 : ℂ)) x * ψ (x * y)) =
      (valBall F m).indicator (fun _ ↦ (1 : ℂ)) by
    ext x; by_cases hx : x ∈ valBall F m
    · simp [hx, htriv (x * y) (by simpa [show m + (c - m) = c by ring] using mul_mem_valBall hx hy)]
    · simp [hx], integral_indicator (isOpen_valBall m).measurableSet, setIntegral_const]
  simp [Measure.real]

private lemma fourier1D_indicator_valBall_of_notMem [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} {c : ℤ} (hnt : ∃ z ∈ valBall F (c - 1), ψ z ≠ 1)
    {m : ℤ} {y : F} (hy : y ∉ valBall F (c - m)) :
    fourier1D ψ ((valBall F m).indicator (fun _ ↦ (1 : ℂ))) y = 0 := by
  obtain ⟨b, hb, hψby⟩ := exists_mem_valBall_mul_char_ne_one hnt hy
  exact eq_zero_of_eq_mul_char_neg hψby <| calc
    fourier1D ψ ((valBall F m).indicator (fun _ ↦ (1 : ℂ))) y
        = fourier1D ψ (fun x ↦ (valBall F m).indicator (fun _ ↦ (1 : ℂ)) (x + b)) y := by
          simp only [fourier1D_def]; congr 1; ext x
          have hiff : x + b ∈ valBall F m ↔ x ∈ valBall F m :=
            ⟨fun h ↦ by simpa using sub_mem_valBall h hb, fun h ↦ add_mem_valBall h hb⟩
          by_cases hx : x ∈ valBall F m <;> simp [hx, hiff]
    _ = ψ (-(b * y)) * fourier1D ψ ((valBall F m).indicator (fun _ ↦ (1 : ℂ))) y :=
          fourier1D_translate ψ _ b y

private lemma fourier1D_indicator_vadd_valBall_of_mem [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} {c : ℤ} (htriv : ∀ x ∈ valBall F c, ψ x = 1)
    (a : F) {m : ℤ} {y : F} (hy : y ∈ valBall F (c - m)) :
    fourier1D ψ ((a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ))) y =
      ψ (a * y) * ((haarMeasure F (valBall F m)).toReal : ℂ) := by
  rw [show (a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ)) =
      fun x ↦ (valBall F m).indicator (fun _ ↦ (1 : ℂ)) (x + (-a)) by
    ext x; have hiff : x ∈ a +ᵥ valBall F m ↔ x + (-a) ∈ valBall F m := by
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨v, hv, h⟩ ↦ by rwa [← h, add_comm a v, add_neg_cancel_right],
        fun h ↦ ⟨x + (-a), h, by abel⟩⟩
    by_cases hx : x ∈ a +ᵥ valBall F m
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)],
    fourier1D_translate, fourier1D_indicator_valBall_of_mem htriv hy,
    show -(-a * y) = a * y by ring]

/-- Injectivity of the one-dimensional local Fourier transform on `schwartzSpace F`. -/
theorem fourier1D_injective [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryChar ψ) {φ₁ φ₂ : F → ℂ} (h₁ : φ₁ ∈ schwartzSpace F)
    (h₂ : φ₂ ∈ schwartzSpace F) (h : fourier1D ψ φ₁ = fourier1D ψ φ₂) : φ₁ = φ₂ := by
  classical
  suffices h0 : ∀ {φ : F → ℂ}, φ ∈ schwartzSpace F → fourier1D ψ φ = 0 → φ = 0 by
    refine sub_eq_zero.mp (h0 ((schwartzSpace F).sub_mem h₁ h₂) ?_)
    ext y; rw [show φ₁ - φ₂ = φ₁ + (-1 : ℂ) • φ₂ by ext x; simp [sub_eq_add_neg],
      fourier1D_add hψ h₁ ((schwartzSpace F).smul_mem (-1) h₂), fourier1D_smul, congr_fun h y]; simp
  intro φ hφ hzero
  obtain ⟨c, htriv, hnt⟩ := exists_conductor hψ
  obtain ⟨m, hm⟩ := schwartz_exists_invariance_level hφ
  obtain ⟨t, _, hdisj, hcov⟩ := exists_coset_representatives_valBall hφ.2 m
  have hdecomp : φ = ∑ a ∈ t, φ a • (a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x; rw [Finset.sum_apply]
    by_cases hex : ∃ a ∈ t, x ∈ a +ᵥ valBall F m
    · obtain ⟨a₀, ha₀, hxa₀⟩ := hex; rw [Finset.sum_eq_single a₀]
      · simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxa₀, mul_one]
        simp only [Set.mem_vadd_set, vadd_eq_add] at hxa₀; rcases hxa₀ with ⟨v, hv, rfl⟩
        exact hm a₀ v hv
      · intro a hat hne
        simp [Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj a hat a₀ ha₀ hne) hxa₀)]
      · exact fun h ↦ (h ha₀).elim
    · rw [show φ x = 0 by by_contra hne; exact hex (hcov x (subset_tsupport φ hne)), eq_comm]
      exact Finset.sum_eq_zero fun a hat ↦ by simp [Set.indicator_of_notMem fun h ↦ hex ⟨a, hat, h⟩]
  have hsum_zero : ∀ y ∈ valBall F (c - m), ∑ a ∈ t, φ a * ψ (a * y) = 0 := fun y hy ↦ by
    have hfy : fourier1D ψ φ y = 0 := congr_fun hzero y
    have hlin : ∀ s : Finset F,
        fourier1D ψ (∑ a ∈ s, φ a • (a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ))) y =
          ∑ a ∈ s, φ a * fourier1D ψ ((a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ))) y := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, fourier1D_add hψ, fourier1D_smul, ih]
        · exact (schwartzSpace F).smul_mem _ (schwartz_indicator_isCompact_isOpen
            ((isCompact_valBall m).vadd a) ((isOpen_valBall m).vadd a) 1)
        · exact (schwartzSpace F).sum_mem fun b _ ↦ (schwartzSpace F).smul_mem _
            (schwartz_indicator_isCompact_isOpen ((isCompact_valBall m).vadd b)
              ((isOpen_valBall m).vadd b) 1)
    rw [hdecomp, hlin t, show ∑ a ∈ t, φ a *
        fourier1D ψ ((a +ᵥ valBall F m).indicator (fun _ ↦ (1 : ℂ))) y =
        (∑ a ∈ t, φ a * ψ (a * y)) * ((haarMeasure F (valBall F m)).toReal : ℂ) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [fourier1D_indicator_vadd_valBall_of_mem htriv a hy]; ring] at hfy
    exact (mul_eq_zero.mp hfy).resolve_right
      (Complex.ofReal_ne_zero.mpr (haarMeasure_valBall_toReal_ne_zero m))
  have hcoeff_zero : ∀ a₀ ∈ t, φ a₀ = 0 := fun a₀ ha₀ ↦ by
    have hpoint : ∀ y ∈ valBall F (c - m), ∑ a ∈ t, φ a * ψ ((a - a₀) * y) = 0 := fun y hy ↦ by
      have hmul : ψ (-(a₀ * y)) * ∑ a ∈ t, φ a * ψ (a * y) = 0 := by rw [hsum_zero y hy, mul_zero]
      rw [Finset.mul_sum] at hmul; refine (Finset.sum_congr rfl fun a _ ↦ ?_).symm.trans hmul
      rw [← show ψ (-(a₀ * y)) * ψ (a * y) = ψ ((a - a₀) * y) by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring]; ring
    have hint_eq := setIntegral_eq_zero_of_forall_eq_zero (μ := haarMeasure F) hpoint
    have hint_term : ∀ a ∈ t, IntegrableOn (fun y : F ↦ φ a * ψ ((a - a₀) * y))
        (valBall F (c - m)) (haarMeasure F) := fun a _ ↦
      (continuous_const.mul
        (hψ.1.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
          (isCompact_valBall (c - m))
    rw [integral_finsetSum t hint_term, Finset.sum_congr rfl fun a hat ↦ show
        ∫ y in valBall F (c - m), φ a * ψ ((a - a₀) * y) ∂(haarMeasure F) =
          if a = a₀ then φ a₀ * ((haarMeasure F (valBall F (c - m))).toReal : ℂ) else 0 by
      rw [integral_const_mul, show ∫ y in valBall F (c - m), ψ ((a - a₀) * y) ∂(haarMeasure F) =
            fourier1D ψ ((valBall F (c - m)).indicator (fun _ ↦ (1 : ℂ))) (a - a₀) by
          rw [fourier1D_def, ← integral_indicator (isOpen_valBall (c - m)).measurableSet]
          congr 1; ext y; by_cases hy : y ∈ valBall F (c - m) <;> simp [hy, mul_comm]]
      by_cases heq : a = a₀
      · subst heq; simp only [↓reduceIte, sub_self]
        rw [fourier1D_indicator_valBall_of_mem htriv (zero_mem_valBall _)]
      · simp only [heq, ↓reduceIte]
        have hnot : a - a₀ ∉ valBall F (c - (c - m)) := by
          rw [show c - (c - m) = m by ring]; intro hmem
          exact Set.disjoint_left.mp (hdisj a hat a₀ ha₀ heq)
            (⟨0, zero_mem_valBall m, by simp⟩ : a ∈ a +ᵥ valBall F m)
            (⟨a - a₀, hmem, by simp⟩ : a ∈ a₀ +ᵥ valBall F m)
        rw [fourier1D_indicator_valBall_of_notMem hnt hnot, mul_zero],
      Finset.sum_ite_eq' t a₀] at hint_eq
    simp only [ha₀, ↓reduceIte] at hint_eq
    exact (mul_eq_zero.mp hint_eq).resolve_right
      (Complex.ofReal_ne_zero.mpr (haarMeasure_valBall_toReal_ne_zero (c - m)))
  rw [hdecomp]; exact Finset.sum_eq_zero fun a hat ↦ by rw [hcoeff_zero a hat, zero_smul]
end Fourier1D
end ZelevinskyLanglands
