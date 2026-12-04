/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.FormalTaylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Monomial Division, Product Factoring, Tschirnhausen Expansion, and Noetherian Pullbacks

Establishes the algebraic engine for quasianalytic local monomialization:
iterated monomial division at `0`, primality of coordinate variables `X i` in
`MvPowerSeries (Fin n) ℝ`, product factoring of monomials without requiring a UFD, 1D monomial
factoring, Tschirnhausen coordinate expansion of order `d`, and Noetherian ideal pullbacks of
fiberwise Taylor series.

## Main declarations

* `Real.IsQuasianalyticClass.X_dvd_iff_coeff_zero`,
  `Real.IsQuasianalyticClass.monomial_dvd_iff_coeff_zero`,
  `Real.IsQuasianalyticClass.prime_X`: coordinate divisibility and primality in `MvPowerSeries`.
* `Real.IsQuasianalyticClass.div_monomial_of_dvd`,
  `Real.IsQuasianalyticClass.eqOn_of_monomial_mul_eqOn`,
  `Real.IsQuasianalyticClass.factor_mul_monomial`,
  `Real.IsQuasianalyticClass.factor_fin_prod_monomial`,
  `Real.IsQuasianalyticClass.exists_pow_mul_unit_one`: monomial division and factoring.
* `Real.IsQuasianalyticClass.restrict_last_zero`,
  `Real.IsQuasianalyticClass.coeff_formalTaylorAt_fiber`,
  `Real.IsQuasianalyticClass.exists_tschirnhausen_expansion`,
  `Real.IsQuasianalyticClass.exists_noetherian_fiber_bound`,
  `Real.IsQuasianalyticClass.exists_noetherian_pullback_z_regular`:
  Tschirnhausen expansion and Noetherian pullback.
-/

@[expose] public section

open Filter Set Topology

namespace Real

namespace IsQuasianalyticClass

variable {C : Real.FunctionFamily}

private lemma single_one_le_of_ne_zero {n : ℕ} {m : Fin n →₀ ℕ} {i : Fin n} (hi : m i ≠ 0) :
    Finsupp.single i 1 ≤ m := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp; omega
  · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _

private lemma eq_zero_of_degree_eq_zero {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 0) :
    m = 0 := by
  ext i
  have hsum : ∑ j ∈ m.support, m j = 0 := hm
  rw [Finset.sum_eq_zero_iff] at hsum
  by_cases hi : i ∈ m.support
  · exact hsum i hi
  · exact Finsupp.notMem_support_iff.mp hi

/-- Coordinate divisibility in `MvPowerSeries` is equivalent to vanishing of all coefficients with
`m i = 0`. -/
theorem X_dvd_iff_coeff_zero {n : ℕ} (i : Fin n) (P : MvPowerSeries (Fin n) ℝ) :
    MvPowerSeries.X i ∣ P ↔ ∀ m : Fin n →₀ ℕ, m i = 0 → MvPowerSeries.coeff m P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ m hm
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, ite_eq_right]
    intro hle
    have := hle i
    simp [hm] at this
  · intro hvan
    let Q : MvPowerSeries (Fin n) ℝ := fun m ↦ MvPowerSeries.coeff (m + Finsupp.single i 1) P
    refine ⟨Q, ?_⟩
    ext m
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
    by_cases hmi : m i = 0
    · have hnot : ¬(Finsupp.single i 1 ≤ m) := fun hle ↦ by
        have := hle i; simp [hmi] at this
      rw [ite_eq_right hnot, hvan m hmi]
    · have hle := single_one_le_of_ne_zero hmi
      rw [ite_eq_left hle, one_mul]
      change MvPowerSeries.coeff m P =
        MvPowerSeries.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) P
      rw [tsub_add_cancel_of_le hle]

/-- Monomial divisibility in `MvPowerSeries` is equivalent to vanishing of all coefficients with
`¬(α ≤ m)`. -/
theorem monomial_dvd_iff_coeff_zero {n : ℕ} (α : Fin n →₀ ℕ) (P : MvPowerSeries (Fin n) ℝ) :
    MvPowerSeries.monomial α (1 : ℝ) ∣ P ↔
      ∀ m : Fin n →₀ ℕ, ¬(α ≤ m) → MvPowerSeries.coeff m P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ m hm
    rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right hm]
  · intro hvan
    let Q : MvPowerSeries (Fin n) ℝ := fun m ↦ MvPowerSeries.coeff (m + α) P
    refine ⟨Q, ?_⟩
    ext m
    rw [MvPowerSeries.coeff_monomial_mul]
    by_cases hle : α ≤ m
    · rw [ite_eq_left hle, one_mul]
      change MvPowerSeries.coeff m P = MvPowerSeries.coeff (m - α + α) P
      rw [tsub_add_cancel_of_le hle]
    · rw [ite_eq_right hle, hvan m hle]

/-- Each variable `MvPowerSeries.X i` is prime in `MvPowerSeries (Fin n) ℝ`. -/
theorem prime_X {n : ℕ} (i : Fin n) {P Q : MvPowerSeries (Fin n) ℝ}
    (hdvd : MvPowerSeries.X i ∣ P * Q) :
    MvPowerSeries.X i ∣ P ∨ MvPowerSeries.X i ∣ Q := by
  classical
  let proj : MvPowerSeries (Fin n) ℝ → MvPowerSeries (Fin n) ℝ :=
    fun F ↦ (fun m ↦ if m i = 0 then MvPowerSeries.coeff m F else 0 : MvPowerSeries (Fin n) ℝ)
  have hproj_coeff : ∀ (F : MvPowerSeries (Fin n) ℝ) (m : Fin n →₀ ℕ),
      MvPowerSeries.coeff m (proj F) = if m i = 0 then MvPowerSeries.coeff m F else 0 :=
    fun _ _ ↦ rfl
  have hproj_mul : proj (P * Q) = proj P * proj Q := by
    ext m
    rw [hproj_coeff, MvPowerSeries.coeff_mul]
    by_cases hmi : m i = 0
    · rw [ite_eq_left hmi, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hsum : ab.1 i + ab.2 i = 0 := by
        have := congrArg (fun g : Fin n →₀ ℕ ↦ g i) (Finset.mem_antidiagonal.mp hab)
        simpa [hmi] using this
      have h1 : ab.1 i = 0 := by omega
      have h2 : ab.2 i = 0 := by omega
      rw [hproj_coeff, hproj_coeff, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hmi]
      symm
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 i + ab.2 i = m i := by
        have hmem := (@Finset.mem_antidiagonal _ _
          (@Finsupp.instHasAntidiagonal _ (Classical.decEq _)) _ _).mp hab
        have := congrArg (fun g : Fin n →₀ ℕ ↦ g i) hmem
        simpa using this
      rw [hproj_coeff, hproj_coeff]
      by_cases h1 : ab.1 i = 0
      · have h2 : ab.2 i ≠ 0 := by omega
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hzero : proj (P * Q) = 0 := by
    ext m
    rw [hproj_coeff, map_zero]
    split_ifs with hmi
    · exact (X_dvd_iff_coeff_zero i (P * Q)).mp hdvd m hmi
    · rfl
  rw [hproj_mul] at hzero
  rcases mul_eq_zero.mp hzero with hP | hQ
  · left
    rw [X_dvd_iff_coeff_zero]
    intro m hm
    have h := congrArg (MvPowerSeries.coeff m) hP
    rw [hproj_coeff, ite_eq_left hm, map_zero] at h
    exact h
  · right
    rw [X_dvd_iff_coeff_zero]
    intro m hm
    have h := congrArg (MvPowerSeries.coeff m) hQ
    rw [hproj_coeff, ite_eq_left hm, map_zero] at h
    exact h

private lemma prod_pow_add_single {n : ℕ} (x : Fin n → ℝ) (α : Fin n →₀ ℕ) (i : Fin n) :
    ∏ j : Fin n, (x j) ^ ((α + Finsupp.single i (1 : ℕ)) j) =
      (∏ j : Fin n, (x j) ^ (α j)) * x i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finsupp.add_apply, Finsupp.single_eq_same, pow_succ]
  have hrest : ∏ j ∈ Finset.univ.erase i, (x j) ^ ((α + Finsupp.single i (1 : ℕ)) j) =
      ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]
  rw [hrest]
  ring

private lemma prod_pow_single_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    ∏ j : Fin n, (x j) ^ ((Finsupp.single i (1 : ℕ)) j) = x i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Finsupp.single_eq_same, pow_one]
  have h1 : ∏ j ∈ Finset.univ.erase i, (x j) ^ ((Finsupp.single i (1 : ℕ)) j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, pow_zero]
  rw [h1, mul_one]

/-- Iterated monomial division at `0`: if `monomial α 1 ∣ formalTaylorAt 0 f` for `f ∈ C n`,
then `f x = (∏ i, (x i)^(α i)) * g x` on `unitCube n` for some `g ∈ C n`. -/
theorem div_monomial_of_dvd (hC : IsQuasianalyticClass C) (hdiv : HasMonomialDivisionAtOrigin C)
    {n : ℕ} (α : Fin n →₀ ℕ) {f : (Fin n → ℝ) → ℝ} (hf : f ∈ C n)
    (hdvd : MvPowerSeries.monomial α (1 : ℝ) ∣ Real.formalTaylorAt 0 f) :
    ∃ g ∈ C n, ∀ x ∈ Real.unitCube n, f x = (∏ i : Fin n, (x i) ^ (α i)) * g x := by
  suffices ∀ (d : ℕ) (β : Fin n →₀ ℕ), β.degree = d →
      ∀ {h : (Fin n → ℝ) → ℝ}, h ∈ C n →
        MvPowerSeries.monomial β (1 : ℝ) ∣ Real.formalTaylorAt 0 h →
        ∃ g ∈ C n, ∀ x ∈ Real.unitCube n, h x = (∏ i : Fin n, (x i) ^ (β i)) * g x from
    this α.degree α rfl hf hdvd
  intro d
  induction d with
  | zero =>
    intro β hβ h hh _
    have hβ0 : β = 0 := eq_zero_of_degree_eq_zero hβ
    subst hβ0
    exact ⟨h, hh, fun x _ ↦ by simp⟩
  | succ d ih =>
    intro β hβ h hh hdvd'
    have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    obtain ⟨i, hi⟩ : ∃ i : Fin n, β i ≠ 0 := by
      by_contra hall; push Not at hall; exact hβ_ne (Finsupp.ext hall)
    have hle := single_one_le_of_ne_zero hi
    set β' := β - Finsupp.single i 1
    have hβ_eq : β' + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
    have hβ'_deg : β'.degree = d := by
      have := congrArg Finsupp.degree hβ_eq
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    have hXi_dvd : MvPowerSeries.X i ∣ Real.formalTaylorAt 0 h := by
      rw [X_dvd_iff_coeff_zero]
      intro m hm
      apply (monomial_dvd_iff_coeff_zero β _).mp hdvd' m
      intro hβm
      have := hβm i
      omega
    obtain ⟨h₁, hh₁, hh_eq⟩ := hdiv n i hh ((X_dvd_iff_coeff_zero i _).mp hXi_dvd)
    have hT_eq : Real.formalTaylorAt 0 h =
        MvPowerSeries.X i * Real.formalTaylorAt 0 h₁ := by
      obtain ⟨U₁, hU₁, hsub₁, hh₁U⟩ := hC.smooth hh₁
      have hx_cd : ContDiffOn ℝ ⊤ (fun x : Fin n → ℝ ↦ x i) U₁ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn
      rw [hC.formalTaylorAt_zero_congr_of_eqOn hh (hC.mul (hC.proj i) hh₁) hh_eq,
        formalTaylorAt_mul hU₁ (hsub₁ (IsQuasianalyticClass.zero_mem_unitCube _)) hx_cd hh₁U,
        formalTaylorAt_zero_coord i]
    have hβ'_dvd : MvPowerSeries.monomial β' (1 : ℝ) ∣ Real.formalTaylorAt 0 h₁ := by
      obtain ⟨Q, hQ⟩ := hdvd'
      refine ⟨Q, ?_⟩
      have hmon : MvPowerSeries.monomial β (1 : ℝ) =
          MvPowerSeries.X i * MvPowerSeries.monomial β' (1 : ℝ) := by
        rw [← hβ_eq, add_comm, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
      rw [hT_eq, hmon, mul_assoc] at hQ
      have hXi_ne : (MvPowerSeries.X i : MvPowerSeries (Fin n) ℝ) ≠ 0 := by
        intro h0
        have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h0
        simp at this
      exact mul_left_cancel₀ hXi_ne hQ
    obtain ⟨g, hg, hh₁_eq⟩ := ih β' hβ'_deg hh₁ hβ'_dvd
    refine ⟨g, hg, fun x hx ↦ ?_⟩
    rw [hh_eq x hx, hh₁_eq x hx, ← hβ_eq, prod_pow_add_single]
    ring

/-- Canceling a monomial factor on `unitCube n`: if `x^α * f x = x^α * g x` on `unitCube n`
for `f, g ∈ C n`, then `f x = g x` on `unitCube n`. -/
theorem eqOn_of_monomial_mul_eqOn (hC : IsQuasianalyticClass C) {n : ℕ} (α : Fin n →₀ ℕ)
    {f g : (Fin n → ℝ) → ℝ} (hf : f ∈ C n) (hg : g ∈ C n)
    (heq : ∀ x ∈ Real.unitCube n,
      (∏ i : Fin n, (x i) ^ (α i)) * f x = (∏ i : Fin n, (x i) ^ (α i)) * g x) :
    ∀ x ∈ Real.unitCube n, f x = g x := by
  have hdiff : ∀ x ∈ Real.unitCube n,
      (∏ i : Fin n, (x i) ^ (α i)) * (f x - g x) = 0 := fun x hx ↦ by
    rw [mul_sub, sub_eq_zero]; exact heq x hx
  have hT0 : Real.formalTaylorAt 0 (fun x ↦ (∏ i : Fin n, (x i) ^ (α i)) * (f x - g x)) = 0 :=
    (hC.formalTaylorAt_zero_eq_zero_iff (hC.mul (hC.monomial α) (hC.sub hf hg))).mpr hdiff
  obtain ⟨U, hU, hsub, hfgU⟩ := hC.smooth (hC.sub hf hg)
  have hmon_cd : ContDiffOn ℝ ⊤ (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i) ^ (α i)) U :=
    contDiffOn_prod fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.pow
        (α i)).contDiffOn
  rw [formalTaylorAt_mul hU (hsub (IsQuasianalyticClass.zero_mem_unitCube _)) hmon_cd hfgU,
    formalTaylorAt_zero_monomial α] at hT0
  have hfgT0 : Real.formalTaylorAt 0 (fun x ↦ f x - g x) = 0 := by
    ext m
    have hcoeff := congrArg (MvPowerSeries.coeff (m + α)) hT0
    rw [MvPowerSeries.coeff_monomial_mul, ite_eq_left le_add_self, one_mul, add_tsub_cancel_right,
      map_zero] at hcoeff
    simpa only [map_zero] using hcoeff
  intro x hx
  exact sub_eq_zero.mp ((hC.formalTaylorAt_zero_eq_zero_iff (hC.sub hf hg)).mp hfgT0 x hx)

/-- **Product factoring without UFD**: if `f * g = x^α * u` on `unitCube n` for `f, g, u ∈ C n`,
then `f = x^{α₁} * u₁` and `g = x^{α₂} * u₂` on `unitCube n` with `α₁ + α₂ = α`, `u₁, u₂ ∈ C n`,
and `u₁ x * u₂ x = u x` for all `x ∈ unitCube n`. -/
theorem factor_mul_monomial (hC : IsQuasianalyticClass C) (hdiv : HasMonomialDivisionAtOrigin C)
    {n : ℕ} (α : Fin n →₀ ℕ) {f g u : (Fin n → ℝ) → ℝ}
    (hf : f ∈ C n) (hg : g ∈ C n) (hu : u ∈ C n)
    (heq : ∀ x ∈ Real.unitCube n, f x * g x = (∏ i : Fin n, (x i) ^ (α i)) * u x) :
    ∃ (α₁ α₂ : Fin n →₀ ℕ) (u₁ u₂ : (Fin n → ℝ) → ℝ),
      α₁ + α₂ = α ∧ u₁ ∈ C n ∧ u₂ ∈ C n ∧
      (∀ x ∈ Real.unitCube n, f x = (∏ i : Fin n, (x i) ^ (α₁ i)) * u₁ x) ∧
      (∀ x ∈ Real.unitCube n, g x = (∏ i : Fin n, (x i) ^ (α₂ i)) * u₂ x) ∧
      (∀ x ∈ Real.unitCube n, u₁ x * u₂ x = u x) := by
  suffices ∀ (d : ℕ) (β : Fin n →₀ ℕ), β.degree = d →
      ∀ {f g u : (Fin n → ℝ) → ℝ}, f ∈ C n → g ∈ C n → u ∈ C n →
        (∀ x ∈ Real.unitCube n, f x * g x = (∏ i : Fin n, (x i) ^ (β i)) * u x) →
        ∃ (α₁ α₂ : Fin n →₀ ℕ) (u₁ u₂ : (Fin n → ℝ) → ℝ),
          α₁ + α₂ = β ∧ u₁ ∈ C n ∧ u₂ ∈ C n ∧
          (∀ x ∈ Real.unitCube n, f x = (∏ i : Fin n, (x i) ^ (α₁ i)) * u₁ x) ∧
          (∀ x ∈ Real.unitCube n, g x = (∏ i : Fin n, (x i) ^ (α₂ i)) * u₂ x) ∧
          (∀ x ∈ Real.unitCube n, u₁ x * u₂ x = u x) from
    this α.degree α rfl hf hg hu heq
  intro d
  induction d with
  | zero =>
    intro β hβ f g u hf hg hu hfg
    have hβ0 : β = 0 := eq_zero_of_degree_eq_zero hβ
    subst hβ0
    refine ⟨0, 0, f, g, zero_add 0, hf, hg, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun x hx ↦ by simpa using hfg x hx⟩
  | succ d ih =>
    intro β hβ f g u hf hg hu hfg
    have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    obtain ⟨i, hi⟩ : ∃ i : Fin n, β i ≠ 0 := by
      by_contra hall; push Not at hall; exact hβ_ne (Finsupp.ext hall)
    have hle := single_one_le_of_ne_zero hi
    set β' := β - Finsupp.single i 1
    have hβ_eq : β' + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
    have hβ'_deg : β'.degree = d := by
      have := congrArg Finsupp.degree hβ_eq
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    have hprod_split : ∀ x : Fin n → ℝ,
        ∏ j : Fin n, x j ^ β j = x i * ∏ j : Fin n, x j ^ β' j := fun x ↦ by
      rw [← hβ_eq, prod_pow_add_single]; ring
    obtain ⟨Uf, hUf, hUf_sub, hfU⟩ := hC.smooth hf
    obtain ⟨Ug, hUg, hUg_sub, hgU⟩ := hC.smooth hg
    obtain ⟨Uu, hUu, hUu_sub, huU⟩ := hC.smooth hu
    let U := Uf ∩ Ug ∩ Uu
    have hU : IsOpen U := (hUf.inter hUg).inter hUu
    have h0U : (0 : Fin n → ℝ) ∈ U :=
      ⟨⟨hUf_sub (IsQuasianalyticClass.zero_mem_unitCube _),
        hUg_sub (IsQuasianalyticClass.zero_mem_unitCube _)⟩,
        hUu_sub (IsQuasianalyticClass.zero_mem_unitCube _)⟩
    have hT_mul : Real.formalTaylorAt 0 f * Real.formalTaylorAt 0 g =
        MvPowerSeries.monomial β (1 : ℝ) * Real.formalTaylorAt 0 u := by
      have hmon_cd : ContDiffOn ℝ ⊤ (fun x : Fin n → ℝ ↦ ∏ j : Fin n, x j ^ β j) U :=
        contDiffOn_prod fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.pow
            (β j)).contDiffOn
      rw [← formalTaylorAt_mul hU h0U (hfU.mono (Set.inter_subset_left.trans Set.inter_subset_left))
          (hgU.mono (Set.inter_subset_left.trans Set.inter_subset_right)),
        hC.formalTaylorAt_zero_congr_of_eqOn (hC.mul hf hg) (hC.mul (hC.monomial β) hu) hfg,
        formalTaylorAt_mul hU h0U hmon_cd (huU.mono Set.inter_subset_right),
        formalTaylorAt_zero_monomial β]
    have hXi_dvd : MvPowerSeries.X i ∣ Real.formalTaylorAt 0 f * Real.formalTaylorAt 0 g := by
      rw [hT_mul]
      have hmon : MvPowerSeries.monomial β (1 : ℝ) =
          MvPowerSeries.X i * MvPowerSeries.monomial β' (1 : ℝ) := by
        rw [← hβ_eq, add_comm, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
      rw [hmon, mul_assoc]
      exact dvd_mul_right _ _
    rcases prime_X i hXi_dvd with hdivf | hdivg
    · obtain ⟨f₁, hf₁, hf_eq⟩ := hdiv n i hf ((X_dvd_iff_coeff_zero i _).mp hdivf)
      have hfg₁ : ∀ x ∈ Real.unitCube n,
          f₁ x * g x = (∏ j : Fin n, x j ^ β' j) * u x := by
        apply hC.eqOn_of_monomial_mul_eqOn (Finsupp.single i 1) (hC.mul hf₁ hg)
          (hC.mul (hC.monomial β') hu)
        intro x hx
        rw [prod_pow_single_one, ← mul_assoc, ← hf_eq x hx, hfg x hx, hprod_split x, mul_assoc]
      obtain ⟨α₁, α₂, u₁, u₂, hα, hu₁, hu₂, hf₁_eq, hg_eq, hu_eq⟩ := ih β' hβ'_deg hf₁ hg hu hfg₁
      refine ⟨α₁ + Finsupp.single i 1, α₂, u₁, u₂, ?_, hu₁, hu₂, fun x hx ↦ ?_, hg_eq, hu_eq⟩
      · rw [add_right_comm, hα, hβ_eq]
      · rw [hf_eq x hx, hf₁_eq x hx, prod_pow_add_single]; ring
    · obtain ⟨g₁, hg₁, hg_eq⟩ := hdiv n i hg ((X_dvd_iff_coeff_zero i _).mp hdivg)
      have hfg₁ : ∀ x ∈ Real.unitCube n,
          f x * g₁ x = (∏ j : Fin n, x j ^ β' j) * u x := by
        apply hC.eqOn_of_monomial_mul_eqOn (Finsupp.single i 1) (hC.mul hf hg₁)
          (hC.mul (hC.monomial β') hu)
        intro x hx
        rw [prod_pow_single_one, ← mul_assoc, mul_comm (x i), mul_assoc, ← hg_eq x hx, hfg x hx,
          hprod_split x, mul_assoc]
      obtain ⟨α₁, α₂, u₁, u₂, hα, hu₁, hu₂, hf_eq, hg₁_eq, hu_eq⟩ := ih β' hβ'_deg hf hg₁ hu hfg₁
      refine ⟨α₁, α₂ + Finsupp.single i 1, u₁, u₂, ?_, hu₁, hu₂, hf_eq, fun x hx ↦ ?_, hu_eq⟩
      · rw [← add_assoc, hα, hβ_eq]
      · rw [hg_eq x hx, hg₁_eq x hx, prod_pow_add_single]; ring

/-- Finite-product version of `factor_mul_monomial`: if `∏ k, f k = x^α * u` on `unitCube n`
with `u` nonvanishing on `unitCube n`, then each `f k = x^{α k} * u k` with `u k ∈ C n`
nonvanishing on `unitCube n`. -/
theorem factor_fin_prod_monomial (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {n : ℕ} :
    ∀ {s : ℕ} (f : Fin s → (Fin n → ℝ) → ℝ), (∀ k, f k ∈ C n) →
      ∀ (α : Fin n →₀ ℕ) {u : (Fin n → ℝ) → ℝ}, u ∈ C n →
        (∀ x ∈ Real.unitCube n, u x ≠ 0) →
        (∀ x ∈ Real.unitCube n, (∏ k : Fin s, f k x) = (∏ i : Fin n, (x i) ^ (α i)) * u x) →
        ∃ (β : Fin s → (Fin n →₀ ℕ)) (v : Fin s → (Fin n → ℝ) → ℝ),
          (∀ k, v k ∈ C n) ∧ (∀ k, ∀ x ∈ Real.unitCube n, v k x ≠ 0) ∧
          (∀ k, ∀ x ∈ Real.unitCube n, f k x = (∏ i : Fin n, (x i) ^ (β k i)) * v k x)
  | 0, _, _, _, _, _, _, _ =>
    ⟨Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | s + 1, f, hf, α, u, hu, hu_ne, heq => by
    have hsplit : ∀ x ∈ Real.unitCube n,
        f 0 x * (∏ k : Fin s, f k.succ x) = (∏ i : Fin n, (x i) ^ (α i)) * u x := fun x hx ↦ by
      rw [← Fin.prod_univ_succ (fun k ↦ f k x)]; exact heq x hx
    have hprod_mem : (fun x ↦ ∏ k : Fin s, f k.succ x) ∈ C n :=
      hC.finset_prod Finset.univ (f := fun k : Fin s ↦ f k.succ) fun k _ ↦ hf k.succ
    obtain ⟨α₁, α₂, u₁, u₂, _, hu₁, hu₂, hf0_eq, hrest_eq, hu12⟩ :=
      hC.factor_mul_monomial hdiv α (hf 0) hprod_mem hu hsplit
    have hu₁_ne : ∀ x ∈ Real.unitCube n, u₁ x ≠ 0 := fun x hx h0 ↦
      hu_ne x hx (by rw [← hu12 x hx, h0, zero_mul])
    have hu₂_ne : ∀ x ∈ Real.unitCube n, u₂ x ≠ 0 := fun x hx h0 ↦
      hu_ne x hx (by rw [← hu12 x hx, h0, mul_zero])
    obtain ⟨β', v', hv', hv'_ne, hrest⟩ :=
      hC.factor_fin_prod_monomial hdiv (fun k : Fin s ↦ f k.succ) (fun k ↦ hf k.succ) α₂ hu₂
        hu₂_ne hrest_eq
    refine ⟨Fin.cons α₁ β', Fin.cons u₁ v', fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · exact Fin.cases hu₁ hv' k
    · exact Fin.cases hu₁_ne hv'_ne k
    · exact Fin.cases hf0_eq hrest k

/-- One-dimensional monomial factoring at `0`: every `f ∈ C 1` not identically `0` on `unitCube 1`
factors as `f x = (x 0)^k * u x` on `unitCube 1` with `u ∈ C 1` and `u 0 ≠ 0`. -/
theorem exists_pow_mul_unit_one (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {f : (Fin 1 → ℝ) → ℝ} (hf : f ∈ C 1)
    (hne : ∃ x ∈ Real.unitCube 1, f x ≠ 0) :
    ∃ (k : ℕ) (u : (Fin 1 → ℝ) → ℝ), u ∈ C 1 ∧ u 0 ≠ 0 ∧
      ∀ x ∈ Real.unitCube 1, f x = (x 0) ^ k * u x := by
  classical
  have hT_ne : Real.formalTaylorAt 0 f ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx, hfx⟩ := hne
    exact hfx ((hC.formalTaylorAt_zero_eq_zero_iff hf).mp h0 x hx)
  have hex : ∃ k : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
      (Real.formalTaylorAt 0 f) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT_ne
    ext m
    have hm : m = Finsupp.single (0 : Fin 1) (m 0) :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hm, hall (m 0), map_zero]
  let k := Nat.find hex
  have hk_ne : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (Real.formalTaylorAt 0 f) ≠ 0 :=
    Nat.find_spec hex
  have hk_min : ∀ j < k, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) j)
      (Real.formalTaylorAt 0 f) = 0 := fun j hj ↦ by
    by_contra hne'
    exact Nat.find_min hex hj hne'
  have hdvd : MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) (1 : ℝ) ∣
      Real.formalTaylorAt 0 f := by
    rw [monomial_dvd_iff_coeff_zero]
    intro m hm
    have hlt : m 0 < k := by
      by_contra hge
      apply hm
      intro i; fin_cases i; simp; omega
    have hm_eq : m = Finsupp.single (0 : Fin 1) (m 0) :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hm_eq]
    exact hk_min (m 0) hlt
  obtain ⟨u, hu, heq⟩ := hC.div_monomial_of_dvd hdiv (Finsupp.single (0 : Fin 1) k) hf hdvd
  have heq' : ∀ x ∈ Real.unitCube 1, f x = (x 0) ^ k * u x := fun x hx ↦ by
    simpa [Fin.prod_univ_one] using heq x hx
  have hu0 : u 0 ≠ 0 := by
    obtain ⟨U, hU, hsub, huU⟩ := hC.smooth hu
    have hx_cd : ContDiffOn ℝ ⊤ (fun x : Fin 1 → ℝ ↦ (x 0) ^ k) U :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff.pow
        k).contDiffOn
    have hT_eq : Real.formalTaylorAt 0 f =
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) (1 : ℝ) *
          Real.formalTaylorAt 0 u := by
      rw [hC.formalTaylorAt_zero_congr_of_eqOn hf (hC.mul (hC.pow (hC.proj 0) k) hu) heq',
        formalTaylorAt_mul hU (hsub (IsQuasianalyticClass.zero_mem_unitCube _)) hx_cd huU]
      congr 1
      simpa [Fin.prod_univ_one] using formalTaylorAt_zero_monomial (Finsupp.single (0 : Fin 1) k)
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)) hT_eq
    rw [MvPowerSeries.coeff_monomial_mul, ite_eq_left le_rfl, one_mul, tsub_self] at hcoeff
    rw [hcoeff, Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero] at hk_ne
    simpa using hk_ne
  exact ⟨k, u, hu, hu0, heq'⟩

/-! ### 2. Tschirnhausen coordinate expansion and Noetherian fiberwise pullback -/

private lemma partialDeriv_last_comp_snoc {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (g : (Fin n → ℝ) → (Fin n → ℝ)) :
    Real.partialDeriv (Fin.last n) (fun z ↦ f (Fin.snoc (g (Fin.init z)) (z (Fin.last n)))) =
      fun z ↦ Real.partialDeriv (Fin.last n) f (Fin.snoc (g (Fin.init z)) (z (Fin.last n))) := by
  ext z
  simp only [Real.partialDeriv_apply, Fin.snoc_last]
  congr 1; ext t; congr 1; ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [Function.update_self]
  · simp only [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i)]
    congr 1; ext j
    simp [Fin.init_def]

private lemma iterate_partialDeriv_last_comp_snoc {n : ℕ} (k : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ)
    (g : (Fin n → ℝ) → (Fin n → ℝ)) :
    (Real.partialDeriv (Fin.last n))^[k]
        (fun z ↦ f (Fin.snoc (g (Fin.init z)) (z (Fin.last n)))) =
      fun z ↦ ((Real.partialDeriv (Fin.last n))^[k] f)
        (Fin.snoc (g (Fin.init z)) (z (Fin.last n))) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      partialDeriv_last_comp_snoc, ih]

private lemma partialDeriv_castSucc_comp_snoc_zero {n : ℕ} (i : Fin n)
    (f : (Fin (n + 1) → ℝ) → ℝ) :
    Real.partialDeriv i (fun x : Fin n → ℝ ↦ f (Fin.snoc x 0)) =
      fun x : Fin n → ℝ ↦ Real.partialDeriv i.castSucc f (Fin.snoc x 0) := by
  ext x
  simp only [Real.partialDeriv_apply, Fin.snoc_castSucc]
  congr 1; ext t; congr 1; ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
  · by_cases hji : j = i
    · subst hji; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective n h)
      simp [Function.update_of_ne hji, Function.update_of_ne hne]

private lemma iteratedPartialDeriv_castSucc_comp_snoc_zero {n : ℕ} (m : Fin n →₀ ℕ)
    (f : (Fin (n + 1) → ℝ) → ℝ) :
    Real.iteratedPartialDeriv m (fun x : Fin n → ℝ ↦ f (Fin.snoc x 0)) =
      fun x : Fin n → ℝ ↦
        Real.iteratedPartialDeriv (m.mapDomain Fin.castSucc) f (Fin.snoc x 0) := by
  rw [Real.iteratedPartialDeriv_def, Real.iteratedPartialDeriv_def, List.finRange_succ_last,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlast : (m.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
  rw [hlast, Function.iterate_zero, id_eq, List.foldl_map]
  have hfold : ∀ (l : List (Fin n)) (h : (Fin (n + 1) → ℝ) → ℝ),
      l.foldl (fun g j ↦ (Real.partialDeriv j)^[m j] g) (fun x ↦ h (Fin.snoc x 0)) =
        fun x ↦ (l.foldl (fun g j ↦ (Real.partialDeriv j.castSucc)^[
          (m.mapDomain Fin.castSucc) j.castSucc] g) h) (Fin.snoc x 0) := by
    intro l h
    induction l generalizing h with
    | nil => rfl
    | cons a t ih =>
      rw [List.foldl_cons, List.foldl_cons,
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n) m a]
      have hiter : ∀ r : ℕ, (Real.partialDeriv a)^[r] (fun x ↦ h (Fin.snoc x 0)) =
          fun x ↦ ((Real.partialDeriv a.castSucc)^[r] h) (Fin.snoc x 0) := by
        intro r
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [Function.iterate_succ_apply' (Real.partialDeriv a) r (fun x ↦ h (Fin.snoc x 0)),
            ihr, partialDeriv_castSucc_comp_snoc_zero a,
            ← Function.iterate_succ_apply' (Real.partialDeriv a.castSucc) r h]
      rw [hiter, ih]
  exact hfold (List.finRange n) f

/-- Restriction of a `C (n + 1)` function to the hyperplane `z_{last} = 0` belongs to `C n`. -/
theorem restrict_last_zero (hC : IsQuasianalyticClass C) {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : f ∈ C (n + 1)) :
    (fun x : Fin n → ℝ ↦ f (Fin.snoc x 0)) ∈ C n := by
  let g : Fin (n + 1) → (Fin n → ℝ) → ℝ :=
    Fin.lastCases (fun _ ↦ (0 : ℝ)) (fun i x ↦ x i)
  have hg : ∀ j, g j ∈ C n := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [g] using hC.const n 0
    · simpa [g] using hC.proj i
  have hcube : ∀ x ∈ Real.unitCube n, (fun j ↦ g j x) ∈ Real.unitCube (n + 1) := by
    intro x hx
    rw [Real.mem_unitCube_iff]
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [g]
    · simpa [g] using Real.mem_unitCube_iff.mp hx i
  have hcomp := hC.comp hf hg hcube
  convert hcomp using 1
  ext x
  congr 1; ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [g]

/-- Relating formal Taylor coefficients of `f ∈ C (n + 1)` to those of its fiberwise `z`-Taylor
coefficients `a_k(x) = (k!)⁻¹ (∂_{last}^k f)(snoc x 0)`. -/
theorem coeff_formalTaylorAt_fiber {n : ℕ} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (h0U : (0 : Fin (n + 1) → ℝ) ∈ U) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U) (m : Fin n →₀ ℕ) (k : ℕ) :
    MvPowerSeries.coeff (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k)
        (Real.formalTaylorAt 0 f) =
      MvPowerSeries.coeff m (Real.formalTaylorAt 0
        (fun x : Fin n → ℝ ↦ ((k.factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc x 0))) := by
  have hU' : IsOpen {x : Fin n → ℝ | Fin.snoc (α := fun _ ↦ ℝ) x 0 ∈ U} := by
    have hcont : Continuous (fun x : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x 0) := by
      refine continuous_pi fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using continuous_const
      · simpa using continuous_apply i
    exact hU.preimage hcont
  have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin n → ℝ) 0 = 0 := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  have h0U' : (0 : Fin n → ℝ) ∈ {x : Fin n → ℝ | Fin.snoc (α := fun _ ↦ ℝ) x 0 ∈ U} := by
    simpa [hsnoc0] using h0U
  have hcd_snoc : ContDiffOn ℝ ⊤
      (fun x : Fin n → ℝ ↦ ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc x 0))
      {x : Fin n → ℝ | Fin.snoc (α := fun _ ↦ ℝ) x 0 ∈ U} := by
    have hsnoc_cd : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x 0) :=
      contDiff_pi.mpr fun j ↦ Fin.lastCases (by simpa using contDiff_const)
        (fun i ↦ by simpa [Fin.snoc_castSucc] using contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i) j
    exact (contDiffOn_iterate_partialDeriv hU (Fin.last n) k hf).comp hsnoc_cd.contDiffOn
      (fun _ hx ↦ hx)
  rw [formalTaylorAt_smul hU' h0U' ((k.factorial : ℝ))⁻¹ hcd_snoc, map_smul, smul_eq_mul,
    Real.coeff_formalTaylorAt, Real.coeff_formalTaylorAt,
    iteratedPartialDeriv_castSucc_comp_snoc_zero m]
  dsimp only
  rw [hsnoc0]
  have hiter_shift : ∀ r : ℕ, ∀ (μ : Fin (n + 1) →₀ ℕ),
      Real.iteratedPartialDeriv μ ((Real.partialDeriv (Fin.last n))^[r] f) 0 =
        Real.iteratedPartialDeriv (μ + Finsupp.single (Fin.last n) r) f 0 := by
    intro r
    induction r with
    | zero => intro μ; simp
    | succ r ihr =>
      intro μ
      rw [Function.iterate_succ_apply',
        iteratedPartialDeriv_partialDeriv_of_contDiffOn hU (Fin.last n) μ
          (contDiffOn_iterate_partialDeriv hU (Fin.last n) r hf) h0U,
        ihr (μ + Finsupp.single (Fin.last n) 1), add_assoc, ← Finsupp.single_add, add_comm 1 r]
  rw [hiter_shift k (m.mapDomain Fin.castSucc)]
  have hfac : ∏ j : Fin (n + 1),
      (((m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) j).factorial : ℝ) =
      (∏ i : Fin n, ((m i).factorial : ℝ)) * (k.factorial : ℝ) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n) m i,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]
    · have h0 : (m.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
      rw [Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same]
  rw [hfac, mul_inv]
  ring

private lemma formalTaylorAt_zero_last_pow {n : ℕ} (k : ℕ) :
    Real.formalTaylorAt 0 (fun z : Fin (n + 1) → ℝ ↦ (z (Fin.last n)) ^ k) =
      MvPowerSeries.monomial (Finsupp.single (Fin.last n) k) (1 : ℝ) := by
  have hfun : (fun z : Fin (n + 1) → ℝ ↦ (z (Fin.last n)) ^ k) =
      fun z : Fin (n + 1) → ℝ ↦
        ∏ j : Fin (n + 1), (z j) ^ ((Finsupp.single (Fin.last n) k) j) := by
    ext z
    rw [Fin.prod_univ_castSucc, Finsupp.single_eq_same]
    have h1 : ∏ i : Fin n, z i.castSucc ^ ((Finsupp.single (Fin.last n) k) i.castSucc) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), pow_zero]
    rw [h1, one_mul]
  rw [hfun, formalTaylorAt_zero_monomial]

private lemma coeff_formalTaylorAt_poly_sum_eq_zero (hC : IsQuasianalyticClass C) {n d : ℕ}
    (c : Fin d → (Fin n → ℝ) → ℝ) (hc : ∀ k, c k ∈ C n) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) d)
      (Real.formalTaylorAt 0 (fun z : Fin (n + 1) → ℝ ↦
        ∑ k : Fin d, c k (Fin.init z) * (z (Fin.last n)) ^ (k : ℕ))) = 0 := by
  have hfin : ∃ U₀, IsOpen U₀ ∧ Real.unitCube (n + 1) ⊆ U₀ ∧
      ∀ k : Fin d, ContDiffOn ℝ ⊤
        (fun z : Fin (n + 1) → ℝ ↦ c k (Fin.init z)) U₀ := by
    choose Uk hUk hsubk hcdk using fun k : Fin d ↦
      hC.smooth (hC.comp_coord (hc k) Fin.castSucc)
    refine ⟨⋂ k : Fin d, Uk k, isOpen_iInter_of_finite hUk,
      Set.subset_iInter hsubk, fun k ↦ (hcdk k).mono (Set.iInter_subset Uk k)⟩
  obtain ⟨U₀, hU₀, hsub₀, hcd₀⟩ := hfin
  have h0U₀ : (0 : Fin (n + 1) → ℝ) ∈ U₀ := hsub₀ (IsQuasianalyticClass.zero_mem_unitCube _)
  have hpow_cd : ∀ k : Fin d, ContDiffOn ℝ ⊤
      (fun z : Fin (n + 1) → ℝ ↦ (z (Fin.last n)) ^ (k : ℕ)) U₀ := fun k ↦
    ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).pow (k : ℕ)).contDiffOn
  rw [formalTaylorAt_finset_sum hU₀ h0U₀ Finset.univ
    (fun k : Fin d ↦ fun z : Fin (n + 1) → ℝ ↦ c k (Fin.init z) * (z (Fin.last n)) ^ (k : ℕ))
    (fun k _ ↦ (hcd₀ k).mul (hpow_cd k)), map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [formalTaylorAt_mul hU₀ h0U₀ (hcd₀ k) (hpow_cd k),
    formalTaylorAt_zero_last_pow, mul_comm, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul]
    set μ := m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) d -
      Finsupp.single (Fin.last n) (k : ℕ)
    have hμ_pos : μ (Fin.last n) ≠ 0 := by
      have h0 : (m.mapDomain Fin.castSucc) (Fin.last n) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
      simp only [μ, Finsupp.tsub_apply, Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same]
      omega
    have hle1 := single_one_le_of_ne_zero hμ_pos
    have hstep := coeff_formalTaylorAt_partialDeriv hU₀ h0U₀ (Fin.last n) (hcd₀ k)
      (μ - Finsupp.single (Fin.last n) 1)
    have hpd0 : Real.partialDeriv (Fin.last n)
        (fun z : Fin (n + 1) → ℝ ↦ c k (Fin.init z)) = 0 := by
      ext z
      simp [Real.partialDeriv_apply, Fin.init_def]
    rw [hpd0, formalTaylorAt_zero_fun, map_zero, tsub_add_cancel_of_le hle1] at hstep
    exact (mul_eq_zero.mp hstep.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  · rfl

private lemma coeff_formalTaylorAt_tschirnhausen_rem (hC : IsQuasianalyticClass C) {n d : ℕ}
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg : g ∈ C (n + 1))
    (c : Fin d → (Fin n → ℝ) → ℝ) (hc : ∀ k, c k ∈ C n)
    {b : (Fin (n + 1) → ℝ) → ℝ} (hb : b ∈ C (n + 1))
    (hg_eq : ∀ z ∈ Real.unitCube (n + 1),
      g z = (∑ k : Fin d, c k (Fin.init z) * (z (Fin.last n)) ^ (k : ℕ)) +
        (z (Fin.last n)) ^ d * b z) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) d)
        (Real.formalTaylorAt 0 g) =
      MvPowerSeries.coeff m (Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦ b (Fin.snoc x 0))) := by
  let S : (Fin (n + 1) → ℝ) → ℝ := fun z ↦
    ∑ k : Fin d, c k (Fin.init z) * (z (Fin.last n)) ^ (k : ℕ)
  have hS_mem : S ∈ C (n + 1) := hC.finset_sum Finset.univ
    (f := fun k : Fin d ↦ fun z : Fin (n + 1) → ℝ ↦ c k (Fin.init z) * (z (Fin.last n)) ^ (k : ℕ))
    fun k _ ↦ hC.mul (hC.comp_coord (hc k) Fin.castSucc) (hC.pow (hC.proj (Fin.last n)) k)
  obtain ⟨US, hUS, hsub_S, hSU⟩ := hC.smooth hS_mem
  obtain ⟨Ub, hUb, hsub_b, hbU⟩ := hC.smooth hb
  let Uall := US ∩ Ub
  have hUall : IsOpen Uall := hUS.inter hUb
  have h0Uall : (0 : Fin (n + 1) → ℝ) ∈ Uall :=
    ⟨hsub_S (IsQuasianalyticClass.zero_mem_unitCube _),
      hsub_b (IsQuasianalyticClass.zero_mem_unitCube _)⟩
  have hpow_cd : ContDiffOn ℝ ⊤
      (fun z : Fin (n + 1) → ℝ ↦ (z (Fin.last n)) ^ d) Uall :=
    ((contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).pow d).contDiffOn
  rw [hC.formalTaylorAt_zero_congr_of_eqOn hg
      (hC.add hS_mem (hC.mul (hC.pow (hC.proj (Fin.last n)) d) hb)) hg_eq,
    formalTaylorAt_add hUall h0Uall (hSU.mono Set.inter_subset_left)
      (hpow_cd.mul (hbU.mono Set.inter_subset_right)),
    map_add, hC.coeff_formalTaylorAt_poly_sum_eq_zero c hc m, zero_add,
    formalTaylorAt_mul hUall h0Uall hpow_cd (hbU.mono Set.inter_subset_right),
    formalTaylorAt_zero_last_pow d, MvPowerSeries.coeff_monomial_mul,
    ite_eq_left le_add_self, one_mul, add_tsub_cancel_right]
  have h0_eq : m.mapDomain Fin.castSucc =
      m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) 0 := by simp
  rw [h0_eq, coeff_formalTaylorAt_fiber hUb
    (hsub_b (IsQuasianalyticClass.zero_mem_unitCube _)) hbU m 0]
  simp

/-- **Tschirnhausen coordinate expansion of order `d`.** For any `g ∈ C (n + 1)` and `d : ℕ`,
`g(x, z) = ∑_{k < d} c_k(x) z^k + z^d b(x, z)` on `unitCube (n + 1)` with `c_k ∈ C n`,
`b ∈ C (n + 1)`, `c_k(x) = (k!)⁻¹ ∂_{last}^k g(x, 0)`, and `b(0) = (d!)⁻¹ ∂_{last}^d g(0)`. -/
theorem exists_tschirnhausen_expansion (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {n : ℕ} (d : ℕ) {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : g ∈ C (n + 1)) :
    ∃ (c : Fin d → (Fin n → ℝ) → ℝ) (b : (Fin (n + 1) → ℝ) → ℝ),
      (∀ k : Fin d, c k ∈ C n) ∧ b ∈ C (n + 1) ∧
      (∀ k : Fin d, ∀ x : Fin n → ℝ,
        c k x = (((k : ℕ).factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last n))^[k] g) (Fin.snoc x 0)) ∧
      b 0 = ((d.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[d] g) 0 ∧
      ∀ z ∈ Real.unitCube (n + 1),
        g z = (∑ k : Fin d, c k (Fin.init z) * (z (Fin.last n)) ^ (k : ℕ)) +
          (z (Fin.last n)) ^ d * b z := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, g, fun k ↦ k.elim0, hg, fun k ↦ k.elim0, by simp, fun z _ ↦ by simp⟩
  | succ d ih =>
    obtain ⟨c, b, hc, hb, hc_eq, _, hg_eq⟩ := ih
    let cd : (Fin n → ℝ) → ℝ := fun x ↦ b (Fin.snoc x 0)
    have hcd_mem : cd ∈ C n := hC.restrict_last_zero hb
    let hrem : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ b z - cd (Fin.init z)
    have hrem_mem : hrem ∈ C (n + 1) := hC.sub hb (hC.comp_coord hcd_mem Fin.castSucc)
    have hrem_van : ∀ m : Fin (n + 1) →₀ ℕ, m (Fin.last n) = 0 →
        MvPowerSeries.coeff m (Real.formalTaylorAt 0 hrem) = 0 := by
      intro m hm
      obtain ⟨U, hU, hsub, hremU⟩ := hC.smooth hrem_mem
      have hm_eq : m = (m.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn).mapDomain
          Fin.castSucc + Finsupp.single (Fin.last n) 0 := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [hm, Finsupp.mapDomain_of_notMem_range]
        · simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
      rw [hm_eq, coeff_formalTaylorAt_fiber hU
        (hsub (IsQuasianalyticClass.zero_mem_unitCube _)) hremU]
      have hzero : (fun x : Fin n → ℝ ↦ (((0 : ℕ).factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last n))^[0] hrem) (Fin.snoc x 0)) = 0 := by
        ext x
        simp only [Function.iterate_zero, id_eq, hrem, cd, Fin.init_snoc, sub_self, mul_zero,
          Pi.zero_apply]
      rw [hzero, formalTaylorAt_zero_fun, map_zero]
    obtain ⟨b', hb', hb_eq⟩ := hdiv (n + 1) (Fin.last n) hrem_mem hrem_van
    have hb_decomp : ∀ z ∈ Real.unitCube (n + 1),
        b z = cd (Fin.init z) + z (Fin.last n) * b' z := fun z hz ↦ by
      have h := hb_eq z hz; dsimp only [hrem] at h; linarith
    have hg_eq' : ∀ z ∈ Real.unitCube (n + 1),
        g z = (∑ k : Fin (d + 1),
          (Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) c cd) k (Fin.init z) *
            (z (Fin.last n)) ^ (k : ℕ)) +
          (z (Fin.last n)) ^ (d + 1) * b' z := by
      intro z hz
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, hg_eq z hz, hb_decomp z hz, pow_succ, Fin.val_last]
      have hsum : ∑ k : Fin d,
            Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) c cd k.castSucc (Fin.init z) *
              z (Fin.last n) ^ (k.castSucc : ℕ) =
          ∑ k : Fin d, c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [Fin.snoc_castSucc]
      rw [hsum]; ring
    let cd_canon : (Fin n → ℝ) → ℝ := fun x ↦
      ((d.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[d] g) (Fin.snoc x 0)
    have hcd_canon_mem : cd_canon ∈ C n :=
      hC.smul _ (hC.restrict_last_zero (hC.iterate_partialDeriv (Fin.last n) d hg))
    obtain ⟨Ug, hUg, hsub_g, hgU⟩ := hC.smooth hg
    have hcd_eq : ∀ x ∈ Real.unitCube n, cd x = cd_canon x := by
      suffices hT : Real.formalTaylorAt 0 (fun x ↦ cd x - cd_canon x) = 0 by
        intro x hx
        exact sub_eq_zero.mp ((hC.formalTaylorAt_zero_eq_zero_iff (hC.sub hcd_mem hcd_canon_mem)).mp
          hT x hx)
      obtain ⟨Ucd, hUcd, hsub_cd, hcdU⟩ := hC.smooth hcd_mem
      obtain ⟨Uc, hUc, hsub_c, hcU⟩ := hC.smooth hcd_canon_mem
      rw [formalTaylorAt_sub (hUcd.inter hUc)
        ⟨hsub_cd (IsQuasianalyticClass.zero_mem_unitCube _),
          hsub_c (IsQuasianalyticClass.zero_mem_unitCube _)⟩
        (hcdU.mono Set.inter_subset_left) (hcU.mono Set.inter_subset_right), sub_eq_zero]
      ext m
      rw [← hC.coeff_formalTaylorAt_tschirnhausen_rem hg c hc hb hg_eq m,
        coeff_formalTaylorAt_fiber hUg (hsub_g (IsQuasianalyticClass.zero_mem_unitCube _)) hgU m d]
    have hb'_0 : b' 0 = (((d + 1).factorial : ℝ))⁻¹ *
        ((Real.partialDeriv (Fin.last n))^[d + 1] g) 0 := by
      have h0 := hC.coeff_formalTaylorAt_tschirnhausen_rem hg
        (Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) c cd)
        (fun k ↦ Fin.lastCases (by simpa using hcd_mem) (fun j ↦ by simpa using hc j) k)
        hb' hg_eq' 0
      rw [coeff_formalTaylorAt_fiber hUg (hsub_g (IsQuasianalyticClass.zero_mem_unitCube _)) hgU 0
        (d + 1)] at h0
      have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin n → ℝ) 0 = 0 := by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      simp only [Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero, Finsupp.coe_zero,
        Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, inv_one, one_mul,
        hsnoc0] at h0
      exact h0.symm
    refine ⟨Fin.snoc (α := fun _ ↦ (Fin n → ℝ) → ℝ) c cd_canon, b',
      fun k ↦ Fin.lastCases (by simpa using hcd_canon_mem) (fun j ↦ by simpa using hc j) k,
      hb', fun k x ↦ ?_, hb'_0, fun z hz ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [cd_canon]
      · simpa [Fin.snoc_castSucc] using hc_eq j x
    · rw [hg_eq' z hz]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [Fin.snoc_last]
        have hinit : Fin.init z ∈ Real.unitCube n :=
          Real.mem_unitCube_iff.mpr fun i ↦ Real.mem_unitCube_iff.mp hz i.castSucc
        rw [hcd_eq (Fin.init z) hinit]
      · simp [Fin.snoc_castSucc]

/-- **Noetherian ideal bound for fiberwise Taylor coefficients.** For `f ∈ C (n + 1)`, the ideal
generated by `{formalTaylorAt 0 (a_k) | k : ℕ}` in `MvPowerSeries (Fin n) ℝ` is generated by
finitely many `k < N`, where `a_k(x) = (k!)⁻¹ (∂_{last}^k f)(snoc x 0)`. -/
theorem exists_noetherian_fiber_bound {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    ∃ N : ℕ, ∀ k : ℕ,
      Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
        ((k.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc x 0)) ∈
      Ideal.span (Set.image (fun j : Fin N ↦ Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
        (((j : ℕ).factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last n))^[j] f) (Fin.snoc x 0))) Set.univ) := by
  classical
  let a : ℕ → MvPowerSeries (Fin n) ℝ := fun k ↦ Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
    ((k.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc x 0))
  let I : Ideal (MvPowerSeries (Fin n) ℝ) := Ideal.span (Set.range a)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  have hS_sub : ∀ s ∈ S, s ∈ I := fun s hs ↦ by rw [← hS]; exact Ideal.subset_span hs
  have hgen : ∀ s ∈ S, ∃ M : ℕ, s ∈ Ideal.span (a '' (Finset.range M : Set ℕ)) := by
    intro s hs
    have hsI := hS_sub s hs
    rw [Finsupp.mem_ideal_span_range_iff_exists_finsupp] at hsI
    obtain ⟨c, hc⟩ := hsI
    let M : ℕ := c.support.sup id + 1
    refine ⟨M, ?_⟩
    rw [← hc, Finsupp.sum]
    refine Ideal.sum_mem _ fun k hk ↦ ?_
    have hkM : k < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, Finset.mem_range.mpr hkM, rfl⟩)
  choose Ms hMs using hgen
  let N : ℕ := S.attach.sup (fun s ↦ Ms s.1 s.2)
  refine ⟨N, fun k ↦ ?_⟩
  have hak : a k ∈ I := Ideal.subset_span ⟨k, rfl⟩
  rw [← hS] at hak
  have hsub : (S : Set (MvPowerSeries (Fin n) ℝ)) ⊆
      Ideal.span (Set.image (fun j : Fin N ↦ a j) Set.univ) := by
    intro s hs
    have hM_le : Ms s hs ≤ N := Finset.le_sup (f := fun t : {x // x ∈ S} ↦ Ms t.1 t.2)
      (Finset.mem_attach S ⟨s, hs⟩)
    refine Ideal.span_mono ?_ (hMs s hs)
    rintro _ ⟨j, hj, rfl⟩
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hM_le
    exact ⟨⟨j, hjN⟩, Set.mem_univ _, rfl⟩
  exact Ideal.span_le.mpr hsub hak

/-- **Noetherian pullback to a `z`-regular function.** Given `f ∈ C (n + 1)` with fiberwise
coefficients `a_k`, if a quasianalytic cube map `ψ` fixing `0` pulls back every `a_j` (`j < N`)
to a multiple of `x^β` with `coeff β (T (a_{k₀} ∘ ψ)) ≠ 0`, then `F(x, z) = f(ψ x, z)` factors
on `unitCube (n + 1)` as `F(x, z) = (∏ i, x_i^{β i}) * g(x, z)` with `g ∈ C (n + 1)` and
`((∂_{last})^{k₀} g) 0 ≠ 0`. -/
theorem exists_noetherian_pullback_z_regular (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {n N : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : f ∈ C (n + 1))
    (hN : ∀ k : ℕ,
      Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
        ((k.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc x 0)) ∈
      Ideal.span (Set.image (fun j : Fin N ↦ Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
        (((j : ℕ).factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last n))^[j] f) (Fin.snoc x 0))) Set.univ))
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hψ : IsQuasianalyticMap C ψ) (hψ0 : ψ 0 = 0)
    (β : Fin n →₀ ℕ)
    (hdvd_j : ∀ j : Fin N, MvPowerSeries.monomial β (1 : ℝ) ∣
      Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
        (((j : ℕ).factorial : ℝ))⁻¹ *
          ((Real.partialDeriv (Fin.last n))^[j] f) (Fin.snoc (ψ x) 0)))
    (k₀ : Fin N)
    (hne_k₀ : MvPowerSeries.coeff β (Real.formalTaylorAt 0 (fun x : Fin n → ℝ ↦
      (((k₀ : ℕ).factorial : ℝ))⁻¹ *
        ((Real.partialDeriv (Fin.last n))^[k₀] f) (Fin.snoc (ψ x) 0))) ≠ 0) :
    ∃ g ∈ C (n + 1),
      (∀ z ∈ Real.unitCube (n + 1),
        f (Fin.snoc (ψ (Fin.init z)) (z (Fin.last n))) =
          (∏ i : Fin n, (z i.castSucc) ^ (β i)) * g z) ∧
      ((Real.partialDeriv (Fin.last n))^[k₀] g) 0 ≠ 0 := by
  let a : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦
    ((k.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc x 0)
  have ha_mem : ∀ k, a k ∈ C n := fun k ↦
    hC.smul _ (hC.restrict_last_zero (hC.iterate_partialDeriv (Fin.last n) k hf))
  have hψ_const0 : ∀ i : Fin n,
      (Real.formalTaylorAt 0 (fun x ↦ ψ x i)).constantCoeff = 0 := fun i ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Real.coeff_formalTaylorAt,
      Real.iteratedPartialDeriv_zero]
    simp [hψ0]
  have hsubst : MvPowerSeries.HasSubst (fun i ↦ Real.formalTaylorAt 0 (fun x ↦ ψ x i)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hψ_const0
  let Φ : MvPowerSeries (Fin n) ℝ →ₐ[ℝ] MvPowerSeries (Fin n) ℝ :=
    MvPowerSeries.substAlgHom hsubst
  have hΦ_a : ∀ k : ℕ, Φ (Real.formalTaylorAt 0 (a k)) =
      Real.formalTaylorAt 0 (fun x ↦ a k (ψ x)) := fun k ↦ by
    rw [MvPowerSeries.substAlgHom_apply]
    exact (hC.formalTaylorAt_zero_comp_map (ha_mem k) hψ hψ0).symm
  have hdvd_all : ∀ k : ℕ,
      MvPowerSeries.monomial β (1 : ℝ) ∣ Real.formalTaylorAt 0 (fun x ↦ a k (ψ x)) := by
    intro k
    have hmem_span : Φ (Real.formalTaylorAt 0 (a k)) ∈
        Ideal.span {MvPowerSeries.monomial β (1 : ℝ)} := by
      have hmap : Ideal.map Φ.toRingHom
          (Ideal.span (Set.image (fun j : Fin N ↦ Real.formalTaylorAt 0 (a j)) Set.univ)) ≤
          Ideal.span {MvPowerSeries.monomial β (1 : ℝ)} := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, _, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        change MvPowerSeries.monomial β (1 : ℝ) ∣ Φ (Real.formalTaylorAt 0 (a j))
        rw [hΦ_a j]
        exact hdvd_j j
      exact hmap (Ideal.mem_map_of_mem Φ.toRingHom (hN k))
    rw [hΦ_a k, Ideal.mem_span_singleton] at hmem_span
    exact hmem_span
  let F : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ f (Fin.snoc (ψ (Fin.init z)) (z (Fin.last n)))
  have hF_mem : F ∈ C (n + 1) := (hψ.snocId hC).pullback hC hf
  obtain ⟨UF, hUF, hsubF, hFU⟩ := hC.smooth hF_mem
  have hF_fiber : ∀ (m : Fin n →₀ ℕ) (k : ℕ),
      MvPowerSeries.coeff (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k)
          (Real.formalTaylorAt 0 F) =
        MvPowerSeries.coeff m (Real.formalTaylorAt 0 (fun x ↦ a k (ψ x))) := by
    intro m k
    rw [coeff_formalTaylorAt_fiber hUF (hsubF (IsQuasianalyticClass.zero_mem_unitCube _)) hFU m k]
    congr 2
    ext x
    change ((k.factorial : ℝ))⁻¹ *
        ((Real.partialDeriv (Fin.last n))^[k]
          (fun z ↦ f (Fin.snoc (ψ (Fin.init z)) (z (Fin.last n))))) (Fin.snoc x 0) =
      ((k.factorial : ℝ))⁻¹ * ((Real.partialDeriv (Fin.last n))^[k] f) (Fin.snoc (ψ x) 0)
    rw [iterate_partialDeriv_last_comp_snoc k f ψ]
    simp [Fin.init_snoc, Fin.snoc_last]
  let β_lift : Fin (n + 1) →₀ ℕ := β.mapDomain Fin.castSucc
  have hβ_dvd_F : MvPowerSeries.monomial β_lift (1 : ℝ) ∣ Real.formalTaylorAt 0 F := by
    rw [monomial_dvd_iff_coeff_zero]
    intro μ hμ
    set m := μ.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
    set k := μ (Fin.last n)
    have hμ_eq : μ = m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [k, Finsupp.mapDomain_of_notMem_range]
      · simp [m, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
    have hnot : ¬(β ≤ m) := by
      intro hle
      apply hμ
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [β_lift, Finsupp.mapDomain_of_notMem_range]
      · simpa [β_lift, m, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)] using
          hle i
    rw [hμ_eq, hF_fiber m k]
    exact (monomial_dvd_iff_coeff_zero β _).mp (hdvd_all k) m hnot
  obtain ⟨g, hg, hF_eq⟩ := hC.div_monomial_of_dvd hdiv β_lift hF_mem hβ_dvd_F
  have hprod_eq : ∀ z : Fin (n + 1) → ℝ,
      ∏ j : Fin (n + 1), (z j) ^ (β_lift j) = ∏ i : Fin n, (z i.castSucc) ^ (β i) := fun z ↦ by
    rw [Fin.prod_univ_castSucc]
    have hlast : β_lift (Fin.last n) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
    rw [hlast, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [β_lift]
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]
  have hF_eq' : ∀ z ∈ Real.unitCube (n + 1),
      F z = (∏ i : Fin n, (z i.castSucc) ^ (β i)) * g z := fun z hz ↦ by
    rw [hF_eq z hz, hprod_eq z]
  refine ⟨g, hg, hF_eq', ?_⟩
  obtain ⟨Ug, hUg, hsub_g, hgU⟩ := hC.smooth hg
  have hmon_cd : ContDiffOn ℝ ⊤ (fun z : Fin (n + 1) → ℝ ↦ ∏ j, (z j) ^ (β_lift j)) Ug :=
    contDiffOn_prod fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).contDiff.pow
        (β_lift j)).contDiffOn
  have hTF_eq : Real.formalTaylorAt 0 F =
      MvPowerSeries.monomial β_lift (1 : ℝ) * Real.formalTaylorAt 0 g := by
    rw [hC.formalTaylorAt_zero_congr_of_eqOn hF_mem (hC.mul (hC.monomial β_lift) hg) hF_eq,
      formalTaylorAt_mul hUg (hsub_g (IsQuasianalyticClass.zero_mem_unitCube _)) hmon_cd hgU,
      formalTaylorAt_zero_monomial β_lift]
  have hcoeff := congrArg
    (MvPowerSeries.coeff (β_lift + Finsupp.single (Fin.last n) (k₀ : ℕ))) hTF_eq
  rw [MvPowerSeries.coeff_monomial_mul, ite_eq_left le_self_add, one_mul, add_tsub_cancel_left]
    at hcoeff
  have hlhs : MvPowerSeries.coeff (β_lift + Finsupp.single (Fin.last n) (k₀ : ℕ))
      (Real.formalTaylorAt 0 F) ≠ 0 := by
    rw [hF_fiber β k₀]; exact hne_k₀
  rw [hcoeff] at hlhs
  have h0_eq : Finsupp.single (Fin.last n) (k₀ : ℕ) =
      (0 : Fin n →₀ ℕ).mapDomain Fin.castSucc + Finsupp.single (Fin.last n) (k₀ : ℕ) := by simp
  rw [h0_eq, coeff_formalTaylorAt_fiber hUg
      (hsub_g (IsQuasianalyticClass.zero_mem_unitCube _)) hgU 0 k₀,
    Real.coeff_formalTaylorAt, Real.iteratedPartialDeriv_zero] at hlhs
  have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin n → ℝ) 0 = 0 := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, inv_one, one_mul, hsnoc0] at hlhs
  exact right_ne_zero_of_mul hlhs

end IsQuasianalyticClass

end Real
