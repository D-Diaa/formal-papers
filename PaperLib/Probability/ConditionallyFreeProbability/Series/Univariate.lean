module

public import PaperLib.Probability.ConditionallyFreeProbability.Series.Functional

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Univariate Conditionally Free Cumulant Series and the C-Free R-Transform

This module specializes the multivariate cumulant generating series of
`PaperLib.Probability.ConditionallyFreeProbability.Series.Basic` to a single variable in
`PowerSeries R`, establishing the univariate Boolean and conditionally free cumulant series,
the Bożejko–Leinert–Speicher (BLS) functional equation
`M_φ(z) = 1 + z M_φ(z) R^c_{φ,ψ}(z M_ψ(z))`, uniqueness of the C-free R-series, free and Boolean
specializations, additivity on conditionally free elements, scalar-shift invariance, dilation, and
univariate and multivariate separation results.

## Main declarations

- `ProbabilityTheory.booleanRSeries`, `ProbabilityTheory.cFreeCumulantSeries`,
  `ProbabilityTheory.cFreeRSeries`,
  `ProbabilityTheory.cFreeCumulantSeries_eq_one_add_X_mul_cFreeRSeries`,
  `ProbabilityTheory.cFreeRSeries_self`,
  `ProbabilityTheory.cFreeRSeries_eq_booleanRSeries_of_map_mul`: univariate Boolean and
  conditionally free cumulant series and their free and Boolean specializations.
- `ProbabilityTheory.jointBooleanCumulantSeries_unique`,
  `ProbabilityTheory.jointCFreeCumulantSeries_unique`: identification of one-letter multivariate
  cumulant series with univariate power series via `TauCeti.WordSeries.powerSeriesEquiv`.
- `ProbabilityTheory.momentSeries_mul_one_sub_X_mul_booleanRSeries`,
  `ProbabilityTheory.momentSeries_mul_one_sub_X_mul_cFreeRSeries_subst`,
  `ProbabilityTheory.momentSeries_eq_one_add_X_mul_momentSeries_mul_cFreeRSeries_subst`,
  `ProbabilityTheory.eq_cFreeRSeries_of_functional_eq`: univariate Boolean and BLS functional
  equations and uniqueness of the C-free R-series.
- `ProbabilityTheory.IsConditionallyFreeElements.cFreeRSeries_add`,
  `ProbabilityTheory.cFreeRSeries_add_algebraMap`, `ProbabilityTheory.cFreeRSeries_smul`:
  additivity on conditionally free elements, scalar shift, and dilation.
- `ProbabilityTheory.exists_cFreeRSeries_ne_rSeries_and_ne_booleanRSeries`,
  `ProbabilityTheory.exists_jointCFreeCumulantSeries_ne_jointRSeries_and_ne_boolean`: separation
  results distinguishing conditionally free, free, and Boolean cumulant series.
-/

public section

noncomputable section

namespace ProbabilityTheory

open Finset Function TauCeti

section UnivariateSeries

variable {R A : Type*} [CommRing R]

section UnivariateMonoid

variable [Monoid A]

/-- The univariate *Boolean self-energy series*
`B_φ(z) = ∑_{n ≥ 0} booleanCumulant φ (a, …, a) z ^ n` of `a : A` with respect to `φ : A → R`. -/
def booleanRSeries (φ : A → R) (a : A) : PowerSeries R :=
  PowerSeries.mk fun n ↦ booleanCumulant φ (fun _ : Fin (n + 1) ↦ a) univ

@[simp]
theorem coeff_booleanRSeries (φ : A → R) (a : A) (n : ℕ) :
    PowerSeries.coeff n (booleanRSeries φ a) =
      booleanCumulant φ (fun _ : Fin (n + 1) ↦ a) univ := by
  rw [booleanRSeries, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_booleanRSeries (φ : A → R) (a : A) :
    PowerSeries.constantCoeff (booleanRSeries φ a) = φ a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_booleanRSeries, Nat.zero_add,
    univ_unique, booleanCumulant_singleton]

/-- The univariate *conditionally free cumulant series*
`K_{φ,ψ,a}(z) = 1 + ∑_{n ≥ 1} cFreeCumulant φ ψ (a, …, a) z ^ n` of `a : A`. -/
def cFreeCumulantSeries (φ ψ : A → R) (a : A) : PowerSeries R :=
  PowerSeries.mk fun n ↦ cFreeCumulant φ ψ (fun _ : Fin n ↦ a) univ

@[simp]
theorem coeff_cFreeCumulantSeries (φ ψ : A → R) (a : A) (n : ℕ) :
    PowerSeries.coeff n (cFreeCumulantSeries φ ψ a) =
      cFreeCumulant φ ψ (fun _ : Fin n ↦ a) univ := by
  rw [cFreeCumulantSeries, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_cFreeCumulantSeries (φ ψ : A → R) (a : A) :
    PowerSeries.constantCoeff (cFreeCumulantSeries φ ψ a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cFreeCumulantSeries, univ_eq_empty,
    cFreeCumulant_empty]

/-- The univariate *conditionally free R-series* (C-series)
`R^c_{φ,ψ,a}(z) = ∑_{n ≥ 0} cFreeCumulant φ ψ (a, …, a) z ^ n`, satisfying
`cFreeCumulantSeries φ ψ a = 1 + X * cFreeRSeries φ ψ a`. -/
def cFreeRSeries (φ ψ : A → R) (a : A) : PowerSeries R :=
  PowerSeries.mk fun n ↦ cFreeCumulant φ ψ (fun _ : Fin (n + 1) ↦ a) univ

@[simp]
theorem coeff_cFreeRSeries (φ ψ : A → R) (a : A) (n : ℕ) :
    PowerSeries.coeff n (cFreeRSeries φ ψ a) =
      cFreeCumulant φ ψ (fun _ : Fin (n + 1) ↦ a) univ := by
  rw [cFreeRSeries, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_cFreeRSeries (φ ψ : A → R) (a : A) :
    PowerSeries.constantCoeff (cFreeRSeries φ ψ a) = φ a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cFreeRSeries, Nat.zero_add,
    univ_unique, cFreeCumulant_singleton]

/-- `cFreeCumulantSeries φ ψ a = 1 + X * cFreeRSeries φ ψ a`. -/
theorem cFreeCumulantSeries_eq_one_add_X_mul_cFreeRSeries (φ ψ : A → R) (a : A) :
    cFreeCumulantSeries φ ψ a = 1 + PowerSeries.X * cFreeRSeries φ ψ a := by
  ext (_ | n)
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

/-- Along `φ = ψ`, `cFreeRSeries ψ ψ a` equals Voiculescu's `TauCeti.rSeries ψ a`. -/
@[simp]
theorem cFreeRSeries_self (ψ : A → R) (a : A) : cFreeRSeries ψ ψ a = rSeries ψ a := by
  ext n; simp

/-- When `ψ` is multiplicative with `ψ 1 = 1` and `ψ a = 0`, `cFreeRSeries φ ψ a` equals
`booleanRSeries φ a`. -/
theorem cFreeRSeries_eq_booleanRSeries_of_map_mul (φ ψ : A → R) (hψ1 : ψ 1 = 1)
    (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y) (a : A) (h0 : ψ a = 0) :
    cFreeRSeries φ ψ a = booleanRSeries φ a := by
  ext n
  rw [coeff_cFreeRSeries, coeff_booleanRSeries]
  exact cFreeCumulant_eq_booleanCumulant_of_map_mul φ ψ hψ1 hψmul _ fun _ _ ↦ h0

/-- On a one-letter alphabet `[Unique ι]`, `jointBooleanCumulantSeries φ a` corresponds to
`PowerSeries.X * booleanRSeries φ (a default)`. -/
theorem jointBooleanCumulantSeries_unique {ι : Type*} [Unique ι] (φ : A → R) (a : ι → A) :
    jointBooleanCumulantSeries φ a =
      WordSeries.powerSeriesEquiv (PowerSeries.X * booleanRSeries φ (a default)) := by
  ext w
  rw [WordSeries.coeff_powerSeriesEquiv]
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp only [← WordSeries.constantCoeff_apply, constantCoeff_jointBooleanCumulantSeries,
      FreeMonoid.toList_one, List.length_nil, PowerSeries.coeff_zero_X_mul]
  · rw [coeff_jointBooleanCumulantSeries φ a w hw,
      booleanCumulant_congr φ (a := a ∘ w.toList.get) (b := fun _ ↦ a default)
        (fun _ _ ↦ congrArg a (Subsingleton.elim _ _))]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hw
    rw [hn, PowerSeries.coeff_succ_X_mul, coeff_booleanRSeries]

/-- On a one-letter alphabet `[Unique ι]`, `jointCFreeCumulantSeries φ ψ a` corresponds to
`PowerSeries.X * cFreeRSeries φ ψ (a default)`. -/
theorem jointCFreeCumulantSeries_unique {ι : Type*} [Unique ι] (φ ψ : A → R) (a : ι → A) :
    jointCFreeCumulantSeries φ ψ a =
      WordSeries.powerSeriesEquiv (PowerSeries.X * cFreeRSeries φ ψ (a default)) := by
  ext w
  rw [WordSeries.coeff_powerSeriesEquiv]
  by_cases hw : w.toList.length = 0
  · have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.1 hw)
    subst hw1
    simp only [← WordSeries.constantCoeff_apply, constantCoeff_jointCFreeCumulantSeries,
      FreeMonoid.toList_one, List.length_nil, PowerSeries.coeff_zero_X_mul]
  · rw [coeff_jointCFreeCumulantSeries φ ψ a w hw,
      cFreeCumulant_congr φ ψ (a := a ∘ w.toList.get) (b := fun _ ↦ a default)
        (fun _ _ ↦ congrArg a (Subsingleton.elim _ _))]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hw
    rw [hn, PowerSeries.coeff_succ_X_mul, coeff_cFreeRSeries]

private lemma substRight_powerSeriesEquiv {ι : Type*} [Unique ι] (p q : PowerSeries R) :
    WordSeries.substRight (WordSeries.powerSeriesEquiv (ι := ι) p)
      (WordSeries.powerSeriesEquiv q) =
      WordSeries.powerSeriesEquiv (p.subst (PowerSeries.X * q)) := by
  have hlift : ∀ u : FreeMonoid ι,
      FreeMonoid.lift (fun i : ι ↦ WordSeries.X i * WordSeries.powerSeriesEquiv (ι := ι) q) u =
        WordSeries.powerSeriesEquiv ((PowerSeries.X * q) ^ u.toList.length) := by
    intro u
    induction u using FreeMonoid.recOn with
    | ofList l =>
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih,
          Subsingleton.elim x default, ← WordSeries.powerSeriesEquiv_X, ← map_mul, ← map_mul]
        congr 1
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton,
          add_comm, pow_succ']
  ext w
  rw [WordSeries.coeff_substRight, WordSeries.coeff_powerSeriesEquiv,
    PowerSeries.coeff_subst_eq_sum_range p
      (by simp : PowerSeries.constantCoeff (PowerSeries.X * q) = 0)]
  refine sum_nbij (fun u : FreeMonoid ι ↦ u.toList.length)
    (fun u hu ↦ mem_range.2 (Nat.lt_succ_of_le (WordSeries.mem_wordsOfLengthLe.1 hu)))
    (fun u₁ _ u₂ _ heq ↦ FreeMonoid.ext <| by
      dsimp only at heq
      have h1 : u₁.toList = List.replicate u₁.toList.length default :=
        List.eq_replicate_length.2 (fun _ _ ↦ Subsingleton.elim _ _)
      have h2 : u₂.toList = List.replicate u₂.toList.length default :=
        List.eq_replicate_length.2 (fun _ _ ↦ Subsingleton.elim _ _)
      rw [h1, h2, heq])
    (fun k hk ↦ ⟨FreeMonoid.ofList (List.replicate k default),
      WordSeries.mem_wordsOfLengthLe.2 (by simp [Nat.le_of_lt_succ (mem_range.1 hk)]), by simp⟩)
    (fun u _ ↦ by
      rw [WordSeries.coeff_powerSeriesEquiv, hlift u, WordSeries.coeff_powerSeriesEquiv,
        smul_eq_mul])

/-- *Univariate Boolean functional equation*: for normalized `φ`,
`momentSeries φ a * (1 - X * booleanRSeries φ a) = 1`. -/
theorem momentSeries_mul_one_sub_X_mul_booleanRSeries (φ : A → R) (hφ : φ 1 = 1) (a : A) :
    momentSeries φ a * (1 - PowerSeries.X * booleanRSeries φ a) = 1 := by
  have h := jointMomentSeries_mul_one_sub_jointBooleanCumulantSeries (ι := Unit) φ hφ (fun _ ↦ a)
  rw [jointMomentSeries_unique, jointBooleanCumulantSeries_unique,
    ← map_one WordSeries.powerSeriesEquiv, ← map_sub, ← map_mul] at h
  exact WordSeries.powerSeriesEquiv.injective h

/-- *Univariate BLS functional equation (factored form)*: for normalized `φ, ψ`,
`M_φ(z) * (1 - z * R^c_{φ,ψ}(z * M_ψ(z))) = 1`. -/
theorem momentSeries_mul_one_sub_X_mul_cFreeRSeries_subst (φ ψ : A → R) (hφ : φ 1 = 1)
    (hψ : ψ 1 = 1) (a : A) :
    momentSeries φ a *
      (1 - PowerSeries.X * (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a)) = 1 := by
  have hbls := jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight (ι := Unit) φ ψ hψ
    (fun _ ↦ a)
  rw [jointBooleanCumulantSeries_unique, jointMomentSeries_unique, jointCFreeCumulantSeries_unique,
    substRight_powerSeriesEquiv, ← map_mul] at hbls
  have hps := WordSeries.powerSeriesEquiv.injective hbls
  have hsub : PowerSeries.HasSubst (PowerSeries.X * momentSeries ψ a) :=
    .of_constantCoeff_zero' (by simp)
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub] at hps
  have hunit : IsUnit (momentSeries ψ a) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hψ])
  have hη : PowerSeries.X * booleanRSeries φ a =
      PowerSeries.X * (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a) := by
    have h' : (PowerSeries.X * booleanRSeries φ a) * momentSeries ψ a =
        (PowerSeries.X * (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a)) *
          momentSeries ψ a := by
      simpa [mul_assoc, mul_comm (momentSeries ψ a)] using hps
    exact hunit.mul_right_cancel h'
  rw [← hη]
  exact momentSeries_mul_one_sub_X_mul_booleanRSeries φ hφ a

/-- *Univariate Bożejko–Leinert–Speicher functional equation*: for normalized `φ, ψ`,
`M_φ(z) = 1 + z * M_φ(z) * R^c_{φ,ψ}(z * M_ψ(z))`. -/
theorem momentSeries_eq_one_add_X_mul_momentSeries_mul_cFreeRSeries_subst (φ ψ : A → R)
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1) (a : A) :
    momentSeries φ a =
      1 + PowerSeries.X * momentSeries φ a *
        (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a) := by
  have h := momentSeries_mul_one_sub_X_mul_cFreeRSeries_subst φ ψ hφ hψ a
  rw [mul_sub, mul_one, sub_eq_iff_eq_add] at h
  calc momentSeries φ a
      = 1 + momentSeries φ a *
          (PowerSeries.X * (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a)) := h
    _ = 1 + PowerSeries.X * momentSeries φ a *
          (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a) := by ring

/-- *Uniqueness of the univariate C-free R-series*: any power series `f` satisfying the BLS
functional equation for normalized `(φ, ψ)` coincides with `cFreeRSeries φ ψ a`. -/
theorem eq_cFreeRSeries_of_functional_eq (φ ψ : A → R) (hφ : φ 1 = 1) (hψ : ψ 1 = 1) (a : A)
    {f : PowerSeries R}
    (hf : momentSeries φ a = 1 + PowerSeries.X * momentSeries φ a *
      f.subst (PowerSeries.X * momentSeries ψ a)) :
    f = cFreeRSeries φ ψ a := by
  have h1 := momentSeries_eq_one_add_X_mul_momentSeries_mul_cFreeRSeries_subst φ ψ hφ hψ a
  have hM : IsUnit (momentSeries φ a) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hφ])
  have hmul : momentSeries φ a * (PowerSeries.X * f.subst (PowerSeries.X * momentSeries ψ a)) =
      momentSeries φ a *
        (PowerSeries.X * (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a)) := by
    have hdiff := hf.symm.trans h1
    have hdiff' : PowerSeries.X * momentSeries φ a * f.subst (PowerSeries.X * momentSeries ψ a) =
        PowerSeries.X * momentSeries φ a *
          (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a) := add_left_cancel hdiff
    simpa [mul_assoc, mul_left_comm] using hdiff'
  have hX : PowerSeries.X * f.subst (PowerSeries.X * momentSeries ψ a) =
      PowerSeries.X * (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a) :=
    hM.mul_left_cancel hmul
  have hsub_eq : f.subst (PowerSeries.X * momentSeries ψ a) =
      (cFreeRSeries φ ψ a).subst (PowerSeries.X * momentSeries ψ a) := by
    ext n
    have hn := congrArg (PowerSeries.coeff (n + 1)) hX
    simpa [PowerSeries.coeff_succ_X_mul] using hn
  have hu := isUnit_coeff_one_X_mul_momentSeries a hψ
  have hinv := (PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit (by simp) hu).1 hsub_eq
  rw [hinv, ← (PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit (by simp) hu).1 rfl]

end UnivariateMonoid

section UnivariateAlgebra

variable [Semiring A] [Algebra R A]

/-- *Additivity of the univariate C-free R-series* on two conditionally free elements. -/
theorem IsConditionallyFreeElements.cFreeRSeries_add {ι : Type*} {φ ψ : A →ₗ[R] R} {c : ι → A}
    (h : IsConditionallyFreeElements φ ψ c) (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {i j : ι}
    (hij : i ≠ j) :
    cFreeRSeries φ ψ (c i + c j) = cFreeRSeries φ ψ (c i) + cFreeRSeries φ ψ (c j) := by
  ext n
  rw [coeff_cFreeRSeries, map_add, coeff_cFreeRSeries, coeff_cFreeRSeries]
  exact h.cFreeCumulant_add hφ1 hψ1 hij univ_nonempty

/-- *Scalar-shift invariance of the univariate C-free R-series*: shifting `a` by `algebraMap R A c`
adds the constant `c` to `cFreeRSeries φ ψ a`. -/
theorem cFreeRSeries_add_algebraMap (φ ψ : A →ₗ[R] R) (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1)
    (a : A) (c : R) :
    cFreeRSeries φ ψ (a + algebraMap R A c) = cFreeRSeries φ ψ a + PowerSeries.C c := by
  ext (_ | n)
  · simp [Algebra.algebraMap_eq_smul_one, hφ1]
  · rw [coeff_cFreeRSeries, map_add, coeff_cFreeRSeries, PowerSeries.coeff_succ_C, add_zero]
    exact cFreeCumulant_add_algebraMap φ ψ (fun _ ↦ a) hφ1 hψ1 (fun _ ↦ c)
      (by rw [card_univ, Fintype.card_fin]; omega)

/-- *Dilation of the univariate C-free R-series*: `R^c_{c a}(z) = c * R^c_a(c z)`. -/
theorem cFreeRSeries_smul (φ ψ : A →ₗ[R] R) (c : R) (a : A) :
    cFreeRSeries φ ψ (c • a) = c • PowerSeries.rescale c (cFreeRSeries φ ψ a) := by
  ext n
  rw [coeff_cFreeRSeries, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, coeff_cFreeRSeries,
    smul_eq_mul, cFreeCumulant_smul φ ψ (fun _ ↦ c) (fun _ ↦ a) univ, prod_const, card_univ,
    Fintype.card_fin, pow_succ', mul_assoc]

end UnivariateAlgebra

end UnivariateSeries

/-! ### Separation of Conditionally Free, Free, and Boolean Series -/

section Separation

/-- On `ℚ × ℚ`, there exist normalized `ℚ`-linear functionals `φ, ψ` and an element `a : ℚ × ℚ`
such that `cFreeRSeries φ ψ a` is distinct from both `rSeries φ a` and `booleanRSeries φ a`. -/
theorem exists_cFreeRSeries_ne_rSeries_and_ne_booleanRSeries :
    ∃ (φ ψ : ℚ × ℚ →ₗ[ℚ] ℚ) (a : ℚ × ℚ),
      φ 1 = 1 ∧ ψ 1 = 1 ∧
      cFreeRSeries φ ψ a ≠ rSeries φ a ∧
      cFreeRSeries φ ψ a ≠ booleanRSeries φ a := by
  let φ : ℚ × ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun p ↦ (p.1 + p.2) / 2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r p ↦ by
        change (r * p.1 + r * p.2) / 2 = r * ((p.1 + p.2) / 2)
        ring }
  let ψ : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  let a : ℚ × ℚ := (2, 0)
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hcf : cFreeCumulant φ ψ (fun _ : Fin 3 ↦ a) univ = -1 := by
    rw [hu, cFreeCumulant_triple φ ψ _
      (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
    norm_num [φ, ψ, a]
  refine ⟨φ, ψ, a, by norm_num [φ], rfl, ?_, ?_⟩
  · intro h
    have hc : cFreeCumulant φ ψ (fun _ : Fin 3 ↦ a) univ =
        cFreeCumulant φ φ (fun _ : Fin 3 ↦ a) univ := by
      have h2 := congrArg (PowerSeries.coeff 2) h
      rw [← cFreeRSeries_self, coeff_cFreeRSeries, coeff_cFreeRSeries] at h2
      exact h2
    have hfr : cFreeCumulant φ φ (fun _ : Fin 3 ↦ a) univ = 0 := by
      rw [hu, cFreeCumulant_triple φ φ _
        (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
      norm_num [φ, a]
    linarith
  · intro h
    have hc : cFreeCumulant φ ψ (fun _ : Fin 3 ↦ a) univ =
        booleanCumulant φ (fun _ : Fin 3 ↦ a) univ := by
      have h2 := congrArg (PowerSeries.coeff 2) h
      rw [coeff_cFreeRSeries, coeff_booleanRSeries] at h2
      exact h2
    have hbool : booleanCumulant φ (fun _ : Fin 3 ↦ a) univ = 1 := by
      have hzero : ∀ B ⊆ (univ : Finset (Fin 3)), B.Nonempty →
          freeCumulant (fun _ : ℚ × ℚ ↦ (0 : ℚ)) (fun _ : Fin 3 ↦ a) B = 0 := fun B _ hB ↦ by
        rw [freeCumulant_eq_sum_mu_mul_partitionMoment]
        exact sum_eq_zero fun σ _ ↦ by
          obtain ⟨C, hC⟩ := Finpartition.parts_nonempty σ.1 hB.ne_empty
          rw [partitionMoment_def, prod_eq_zero hC rfl, mul_zero]
      rw [← cFreeCumulant_eq_booleanCumulant_of_freeCumulant_eq_zero φ _ _ hzero, hu,
        cFreeCumulant_triple φ _ _
          (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
      norm_num [φ, a]
    linarith

/-- On `ℚ × ℚ`, there exist normalized `ℚ`-linear functionals `φ, ψ` and a 1-element family
`a : Fin 1 → ℚ × ℚ` such that `jointCFreeCumulantSeries φ ψ a` is distinct from both
`jointRSeries φ a` and `jointBooleanCumulantSeries φ a`. -/
theorem exists_jointCFreeCumulantSeries_ne_jointRSeries_and_ne_boolean :
    ∃ (φ ψ : ℚ × ℚ →ₗ[ℚ] ℚ) (a : Fin 1 → ℚ × ℚ),
      φ 1 = 1 ∧ ψ 1 = 1 ∧
      jointCFreeCumulantSeries φ ψ a ≠ jointRSeries φ a ∧
      jointCFreeCumulantSeries φ ψ a ≠ jointBooleanCumulantSeries φ a := by
  let φ : ℚ × ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun p ↦ (p.1 + p.2) / 2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r p ↦ by
        change (r * p.1 + r * p.2) / 2 = r * ((p.1 + p.2) / 2)
        ring }
  let ψ : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  let a : Fin 1 → ℚ × ℚ := fun _ ↦ (2, 0)
  let w₃ : FreeMonoid (Fin 1) := FreeMonoid.ofList [(0 : Fin 1), 0, 0]
  have hw₃ : w₃.toList.length ≠ 0 := by decide
  have hcf : cFreeCumulant φ ψ (a ∘ w₃.toList.get) univ = -1 := by
    have hu : (univ : Finset (Fin w₃.toList.length)) = {0, 1, 2} := by decide
    rw [hu, cFreeCumulant_triple φ ψ _ (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
    norm_num [φ, ψ, a]
  refine ⟨φ, ψ, a, by norm_num [φ], rfl, ?_, ?_⟩
  · intro h
    have hc := congrArg (WordSeries.coeff w₃) h
    rw [coeff_jointCFreeCumulantSeries φ ψ a w₃ hw₃, coeff_jointRSeries φ a w₃ hw₃] at hc
    have hfr : freeCumulant φ (a ∘ w₃.toList.get) univ = 0 := by
      have hu : (univ : Finset (Fin w₃.toList.length)) = {0, 1, 2} := by decide
      rw [← cFreeCumulant_self, hu,
        cFreeCumulant_triple φ φ _ (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
      norm_num [φ, a]
    linarith
  · intro h
    have hc := congrArg (WordSeries.coeff w₃) h
    rw [coeff_jointCFreeCumulantSeries φ ψ a w₃ hw₃,
      coeff_jointBooleanCumulantSeries φ a w₃ hw₃] at hc
    have hbool : booleanCumulant φ (a ∘ w₃.toList.get) univ = 1 := by
      have hzero : ∀ B ⊆ (univ : Finset (Fin w₃.toList.length)), B.Nonempty →
          freeCumulant (fun _ : ℚ × ℚ ↦ (0 : ℚ)) (a ∘ w₃.toList.get) B = 0 := fun B _ hB ↦ by
        rw [freeCumulant_eq_sum_mu_mul_partitionMoment]
        exact sum_eq_zero fun σ _ ↦ by
          obtain ⟨C, hC⟩ := Finpartition.parts_nonempty σ.1 hB.ne_empty
          rw [partitionMoment_def, prod_eq_zero hC rfl, mul_zero]
      rw [← cFreeCumulant_eq_booleanCumulant_of_freeCumulant_eq_zero φ _ _ hzero]
      have hu : (univ : Finset (Fin w₃.toList.length)) = {0, 1, 2} := by decide
      rw [hu, cFreeCumulant_triple φ _ _
        (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
      norm_num [φ, a]
    linarith

end Separation

end ProbabilityTheory
