/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DifferentialTameness
public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion

import Mathlib.Analysis.Analytic.IteratedFDeriv
import TauCeti.Analysis.Analytic.Inverse

/-!
# Generalized Quasianalytic Classes and Analytic Unit-Cube Witness

Formalizes generalized quasianalytic classes on `Real.unitCube` in the sense of
Rolin–Speissegger–Wilkie (2003), defines unit-cube restricted families, monomial division at the
origin, and `Real.unitCubeAnalyticFamily`, develops multivariate analytic partial-derivative and
formal-Taylor-uniqueness APIs, and proves `Real.isQuasianalyticClass_unitCubeAnalyticFamily`.

## Main declarations

* `Real.restrictedQuasianalyticFamily`, `Real.HasMonomialDivisionAtOrigin`,
  `Real.IsQuasianalyticClass`, `Real.unitCubeAnalyticFamily`: quasianalytic class interface and
  canonical real-analytic unit-cube family.
* `Real.exists_pos_openCube_subset`, `Real.partialDeriv_eq_fderiv_single`,
  `Real.analyticOnNhd_partialDeriv`, `Real.iteratedPartialDeriv_partialDeriv_of_analyticOnNhd`,
  `Real.formalTaylorAt_eq_zero_iff`, `Real.eqOn_zero_of_formalTaylorAt_eq_zero`: multivariate
  analytic partial-derivative and formal-Taylor-uniqueness lemmas.
* `Real.isQuasianalyticClass_unitCubeAnalyticFamily`: proved under standard Lean axioms, positive
  witness showing
  `Real.unitCubeAnalyticFamily` satisfies all axioms of `Real.IsQuasianalyticClass`.
-/

@[expose] public section

namespace Real

/-- The unit-cube restricted function family associated to `C`: zero-extensions
`(Real.unitCube n).indicator g` for `g ∈ C n`. -/
def restrictedQuasianalyticFamily (C : Real.FunctionFamily) : Real.FunctionFamily :=
  fun n ↦ {f | ∃ g ∈ C n, f = (Real.unitCube n).indicator g}

lemma restrictedQuasianalyticFamily_def (C : Real.FunctionFamily) :
    restrictedQuasianalyticFamily C =
      fun n ↦ {f | ∃ g ∈ C n, f = (Real.unitCube n).indicator g} := rfl

@[simp, grind =] lemma mem_restrictedQuasianalyticFamily_iff {C : Real.FunctionFamily} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} :
    f ∈ restrictedQuasianalyticFamily C n ↔
      ∃ g ∈ C n, f = (Real.unitCube n).indicator g := Iff.rfl

/-- The unit-cube zero-extension of any `g ∈ C n` belongs to `restrictedQuasianalyticFamily C n`. -/
lemma indicator_unitCube_mem_restrictedQuasianalyticFamily {C : Real.FunctionFamily} {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg : g ∈ C n) :
    (Real.unitCube n).indicator g ∈ restrictedQuasianalyticFamily C n := ⟨g, hg, rfl⟩

/-- Monomial division at the origin for a function family `C`: if every formal Taylor coefficient of
`f ∈ C n` at `0` with `m i = 0` vanishes, then `f x = x i * g x` on `Real.unitCube n` for some
`g ∈ C n`. -/
def HasMonomialDivisionAtOrigin (C : Real.FunctionFamily) : Prop :=
  ∀ (n : ℕ) (i : Fin n) {f : (Fin n → ℝ) → ℝ}, f ∈ C n →
    (∀ m : Fin n →₀ ℕ, m i = 0 → MvPowerSeries.coeff m (Real.formalTaylorAt 0 f) = 0) →
      ∃ g ∈ C n, ∀ x ∈ Real.unitCube n, f x = x i * g x

lemma hasMonomialDivisionAtOrigin_def (C : Real.FunctionFamily) :
    HasMonomialDivisionAtOrigin C =
      (∀ (n : ℕ) (i : Fin n) {f : (Fin n → ℝ) → ℝ}, f ∈ C n →
        (∀ m : Fin n →₀ ℕ, m i = 0 → MvPowerSeries.coeff m (Real.formalTaylorAt 0 f) = 0) →
          ∃ g ∈ C n, ∀ x ∈ Real.unitCube n, f x = x i * g x) := rfl

@[simp, grind =] lemma hasMonomialDivisionAtOrigin_iff {C : Real.FunctionFamily} :
    HasMonomialDivisionAtOrigin C ↔
      ∀ (n : ℕ) (i : Fin n) {f : (Fin n → ℝ) → ℝ}, f ∈ C n →
        (∀ m : Fin n →₀ ℕ, m i = 0 → MvPowerSeries.coeff m (Real.formalTaylorAt 0 f) = 0) →
          ∃ g ∈ C n, ∀ x ∈ Real.unitCube n, f x = x i * g x := Iff.rfl

/-- Generalized quasianalytic class on `Real.unitCube` in the sense of Rolin–Speissegger–Wilkie
(2003, *J. Amer. Math. Soc.* 16(4)): smoothness on an open neighborhood of
`Real.unitCube n`, boundary dilation / overconvergence (`∃ ρ > 1`), `ℝ`-algebra containing
constants and coordinate projections, closure under partial differentiation, cube-preserving
composition, reciprocals and implicit functions, and Denjoy–Carleman quasianalytic uniqueness at
every point of `Real.unitCube n`. -/
def IsQuasianalyticClass (C : Real.FunctionFamily) : Prop :=
  (∀ n f, f ∈ C n → ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ ContDiffOn ℝ ⊤ f U) ∧
  (∀ n f, f ∈ C n → ∃ ρ > (1 : ℝ), (fun x ↦ f (fun i ↦ ρ * x i)) ∈ C n) ∧
  ((∀ n c, (fun _ : Fin n → ℝ ↦ c) ∈ C n) ∧
    (∀ n (i : Fin n), (fun x : Fin n → ℝ ↦ x i) ∈ C n) ∧
    (∀ n f g, f ∈ C n → g ∈ C n → (fun x ↦ f x + g x) ∈ C n) ∧
    (∀ n f g, f ∈ C n → g ∈ C n → (fun x ↦ f x * g x) ∈ C n)) ∧
  (∀ n (i : Fin n) f, f ∈ C n → Real.partialDeriv i f ∈ C n) ∧
  (∀ n k f (g : Fin k → (Fin n → ℝ) → ℝ), f ∈ C k → (∀ j, g j ∈ C n) →
    (∀ x ∈ Real.unitCube n, (fun j ↦ g j x) ∈ Real.unitCube k) →
    (fun x ↦ f (fun j ↦ g j x)) ∈ C n) ∧
  ((∀ n f, f ∈ C n → (∀ x ∈ Real.unitCube n, f x ≠ 0) → (fun x ↦ (f x)⁻¹) ∈ C n) ∧
    (∀ n f, f ∈ C (n + 1) → f 0 = 0 → Real.partialDeriv (Fin.last n) f 0 ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ h ∈ C n, h 0 = 0 ∧ (∀ x ∈ Real.unitCube n, |h x| ≤ 1) ∧
        ∀ x ∈ Real.unitCube n, f (Fin.snoc (fun i ↦ r * x i) (h x)) = 0)) ∧
  (∀ n (a : Fin n → ℝ), a ∈ Real.unitCube n → ∀ f ∈ C n,
    Real.formalTaylorAt a f = 0 → ∀ x ∈ Real.unitCube n, f x = 0)

lemma isQuasianalyticClass_def (C : Real.FunctionFamily) :
    IsQuasianalyticClass C =
      ((∀ n f, f ∈ C n → ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ ContDiffOn ℝ ⊤ f U) ∧
      (∀ n f, f ∈ C n → ∃ ρ > (1 : ℝ), (fun x ↦ f (fun i ↦ ρ * x i)) ∈ C n) ∧
      ((∀ n c, (fun _ : Fin n → ℝ ↦ c) ∈ C n) ∧
        (∀ n (i : Fin n), (fun x : Fin n → ℝ ↦ x i) ∈ C n) ∧
        (∀ n f g, f ∈ C n → g ∈ C n → (fun x ↦ f x + g x) ∈ C n) ∧
        (∀ n f g, f ∈ C n → g ∈ C n → (fun x ↦ f x * g x) ∈ C n)) ∧
      (∀ n (i : Fin n) f, f ∈ C n → Real.partialDeriv i f ∈ C n) ∧
      (∀ n k f (g : Fin k → (Fin n → ℝ) → ℝ), f ∈ C k → (∀ j, g j ∈ C n) →
        (∀ x ∈ Real.unitCube n, (fun j ↦ g j x) ∈ Real.unitCube k) →
        (fun x ↦ f (fun j ↦ g j x)) ∈ C n) ∧
      ((∀ n f, f ∈ C n → (∀ x ∈ Real.unitCube n, f x ≠ 0) → (fun x ↦ (f x)⁻¹) ∈ C n) ∧
        (∀ n f, f ∈ C (n + 1) → f 0 = 0 → Real.partialDeriv (Fin.last n) f 0 ≠ 0 →
          ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ h ∈ C n, h 0 = 0 ∧ (∀ x ∈ Real.unitCube n, |h x| ≤ 1) ∧
            ∀ x ∈ Real.unitCube n, f (Fin.snoc (fun i ↦ r * x i) (h x)) = 0)) ∧
      (∀ n (a : Fin n → ℝ), a ∈ Real.unitCube n → ∀ f ∈ C n,
        Real.formalTaylorAt a f = 0 → ∀ x ∈ Real.unitCube n, f x = 0)) := rfl

@[simp, grind =] lemma isQuasianalyticClass_iff {C : Real.FunctionFamily} :
    IsQuasianalyticClass C ↔
      (∀ n f, f ∈ C n → ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ ContDiffOn ℝ ⊤ f U) ∧
      (∀ n f, f ∈ C n → ∃ ρ > (1 : ℝ), (fun x ↦ f (fun i ↦ ρ * x i)) ∈ C n) ∧
      ((∀ n c, (fun _ : Fin n → ℝ ↦ c) ∈ C n) ∧
        (∀ n (i : Fin n), (fun x : Fin n → ℝ ↦ x i) ∈ C n) ∧
        (∀ n f g, f ∈ C n → g ∈ C n → (fun x ↦ f x + g x) ∈ C n) ∧
        (∀ n f g, f ∈ C n → g ∈ C n → (fun x ↦ f x * g x) ∈ C n)) ∧
      (∀ n (i : Fin n) f, f ∈ C n → Real.partialDeriv i f ∈ C n) ∧
      (∀ n k f (g : Fin k → (Fin n → ℝ) → ℝ), f ∈ C k → (∀ j, g j ∈ C n) →
        (∀ x ∈ Real.unitCube n, (fun j ↦ g j x) ∈ Real.unitCube k) →
        (fun x ↦ f (fun j ↦ g j x)) ∈ C n) ∧
      ((∀ n f, f ∈ C n → (∀ x ∈ Real.unitCube n, f x ≠ 0) → (fun x ↦ (f x)⁻¹) ∈ C n) ∧
        (∀ n f, f ∈ C (n + 1) → f 0 = 0 → Real.partialDeriv (Fin.last n) f 0 ≠ 0 →
          ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ h ∈ C n, h 0 = 0 ∧ (∀ x ∈ Real.unitCube n, |h x| ≤ 1) ∧
            ∀ x ∈ Real.unitCube n, f (Fin.snoc (fun i ↦ r * x i) (h x)) = 0)) ∧
      (∀ n (a : Fin n → ℝ), a ∈ Real.unitCube n → ∀ f ∈ C n,
        Real.formalTaylorAt a f = 0 → ∀ x ∈ Real.unitCube n, f x = 0) := Iff.rfl

/-- Canonical family of functions real-analytic on some open neighborhood of `Real.unitCube n`. -/
def unitCubeAnalyticFamily : Real.FunctionFamily :=
  fun n ↦ {f | ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ AnalyticOnNhd ℝ f U}

lemma unitCubeAnalyticFamily_def :
    unitCubeAnalyticFamily =
      fun n ↦ {f | ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ AnalyticOnNhd ℝ f U} := rfl

@[simp, grind =] lemma mem_unitCubeAnalyticFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ unitCubeAnalyticFamily n ↔
      ∃ U, IsOpen U ∧ Real.unitCube n ⊆ U ∧ AnalyticOnNhd ℝ f U := Iff.rfl

/-- Every open neighborhood `U` of `Real.unitCube n` contains an open cube `(-(1 + ε), 1 + ε)^n`
for some `ε > 0`. -/
theorem exists_pos_openCube_subset {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : Real.unitCube n ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (-(1 + ε)) (1 + ε)) ⊆ U := by
  have hcomp : IsCompact (Real.unitCube n) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨ε, hε, hthick⟩ := hcomp.exists_thickening_subset_open hU hsub
  refine ⟨ε, hε, fun z hz ↦ hthick <| Metric.mem_thickening_iff.mpr ?_⟩
  let y : Fin n → ℝ := fun i ↦ max (-1 : ℝ) (min 1 (z i))
  have hy : y ∈ Real.unitCube n := Real.mem_unitCube_iff.mpr fun i ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨y, hy, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
  have hzi : -(1 + ε) < z i ∧ z i < 1 + ε := hz i (Set.mem_univ i)
  rw [Real.dist_eq, abs_lt]
  rcases le_or_gt (z i) (-1) with hle | hgt
  · have hyi : y i = -1 := by
      dsimp only [y]
      rw [min_eq_right (by linarith), max_eq_left hle]
    rw [hyi]; constructor <;> linarith
  · rcases le_or_gt (z i) 1 with hle1 | hgt1
    · have hyi : y i = z i := by
        dsimp only [y]
        rw [min_eq_right hle1, max_eq_right hgt.le]
      rw [hyi, sub_self]; constructor <;> linarith
    · have hyi : y i = 1 := by
        dsimp only [y]
        rw [min_eq_left hgt1.le, max_eq_right (by norm_num)]
      rw [hyi]; constructor <;> linarith

private lemma hasDerivAt_update_self {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ Function.update x i s) =
      fun s : ℝ ↦ Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
    ext s j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add (Function.update x i 0)

/-- At any point of differentiability, `Real.partialDeriv i f x` equals the Fréchet derivative
evaluated at the `i`-th standard basis vector `Pi.single i 1`. -/
theorem partialDeriv_eq_fderiv_single {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    Real.partialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by
  have h0 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  exact (h0.comp_hasDerivAt (x i) (hasDerivAt_update_self i x (x i))).deriv

private lemma partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (Real.partialDeriv i f) (Real.partialDeriv i g) U := by
  intro x hx
  have hev : (fun t : ℝ ↦ f (Function.update x i t)) =ᶠ[nhds (x i)]
      (fun t : ℝ ↦ g (Function.update x i t)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Function.update x i t) (x i) :=
      (hasDerivAt_update_self i x (x i)).continuousAt
    have hmem : (fun t : ℝ ↦ Function.update x i t) (x i) ∈ U := by
      simpa [Function.update_eq_self] using hx
    filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds hmem)] with t ht
    exact hfg ht
  exact hev.deriv_eq

/-- Partial derivatives of a real-analytic function on an open set `U` are real-analytic on `U`. -/
theorem analyticOnNhd_partialDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (Real.partialDeriv i f) U := by
  intro x hx
  let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hfd : AnalyticAt ℝ (fun y ↦ fderiv ℝ f y (Pi.single i 1)) x :=
    (ev.analyticAt _).comp (hf.fderiv_of_isOpen hU x hx)
  refine hfd.congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (partialDeriv_eq_fderiv_single i (hf y hy).differentiableAt).symm

private lemma analyticOnNhd_iterate_partialDeriv {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) (r : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ ((Real.partialDeriv i)^[r] f) U := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact analyticOnNhd_partialDeriv hU i ih

private lemma iterate_partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) (r : ℕ) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((Real.partialDeriv i)^[r] f) ((Real.partialDeriv i)^[r] g) U := by
  induction r with
  | zero => exact hfg
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialDeriv_congr_of_isOpen hU i ih

private lemma partialDeriv_comm_of_analyticOnNhd {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i j : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) :
    Set.EqOn (Real.partialDeriv i (Real.partialDeriv j f))
      (Real.partialDeriv j (Real.partialDeriv i f)) U := by
  have h2 : ∀ a b : Fin n, ∀ x ∈ U,
      Real.partialDeriv a (Real.partialDeriv b f) x =
        iteratedFDeriv ℝ 2 f x ![Pi.single a 1, Pi.single b 1] := by
    intro a b x hx
    have hc2 : ContDiffAt ℝ (2 : ℕ) f x := (hf x hx).contDiffAt
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
      hc2.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (by decide : 1 < 2))
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have htail : Fin.tail (![Pi.single a (1 : ℝ), Pi.single b 1] : Fin 2 → Fin n → ℝ) =
        ![Pi.single b 1] := by ext k; fin_cases k; rfl
    rw [htail, Matrix.cons_val_zero]
    have hev : (fun y ↦ iteratedFDeriv ℝ 1 f y ![Pi.single b 1]) =ᶠ[nhds x]
        Real.partialDeriv b f := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [iteratedFDeriv_one_apply, Matrix.cons_val_zero,
        partialDeriv_eq_fderiv_single b (hf y hy).differentiableAt]
    rw [hev.fderiv_eq,
      partialDeriv_eq_fderiv_single a ((analyticOnNhd_partialDeriv hU b hf) x hx).differentiableAt]
  intro x hx
  rw [h2 i j x hx, h2 j i x hx]
  have hsym := (hf x hx).contDiffAt.iteratedFDeriv_comp_perm
    ![Pi.single i (1 : ℝ), Pi.single j 1] (Equiv.swap 0 1)
  have hswap : (![Pi.single i (1 : ℝ), Pi.single j 1] : Fin 2 → Fin n → ℝ) ∘ Equiv.swap 0 1 =
      ![Pi.single j 1, Pi.single i 1] := by
    ext k; fin_cases k <;> simp
  rw [hswap] at hsym
  exact hsym.symm

private lemma iterate_partialDeriv_comm_of_analyticOnNhd {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (i j : Fin n) (r : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) :
    Set.EqOn ((Real.partialDeriv j)^[r] (Real.partialDeriv i f))
      (Real.partialDeriv i ((Real.partialDeriv j)^[r] f)) U := by
  induction r with
  | zero => exact Set.eqOn_refl _ _
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (partialDeriv_congr_of_isOpen hU j ih).trans
      (partialDeriv_comm_of_analyticOnNhd hU j i (analyticOnNhd_iterate_partialDeriv hU j r hf))

private lemma foldl_partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (l : List (Fin n)) (m : Fin n →₀ ℕ) {f g : (Fin n → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) f)
      (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g) U := by
  induction l generalizing f g with
  | nil => exact hfg
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (iterate_partialDeriv_congr_of_isOpen hU a (m a) hfg)

private lemma foldl_partialDeriv_partialDeriv_of_mem {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (i : Fin n) (m : Fin n →₀ ℕ) :
    ∀ (l : List (Fin n)), l.Nodup → i ∈ l → ∀ {f : (Fin n → ℝ) → ℝ}, AnalyticOnNhd ℝ f U →
      Set.EqOn (l.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) (Real.partialDeriv i f))
        (l.foldl (fun h j ↦ (Real.partialDeriv j)^[(m + Finsupp.single i (1 : ℕ)) j] h) f) U
  | [], _, hi, _, _ => (List.not_mem_nil hi).elim
  | a :: t, hl, hi, f, hf => by
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    by_cases hai : a = i
    · subst hai
      have hstep : (Real.partialDeriv a)^[m a] (Real.partialDeriv a f) =
          (Real.partialDeriv a)^[(m + Finsupp.single a (1 : ℕ)) a] f := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same, Function.iterate_succ_apply]
      rw [hstep]
      have hfold : ∀ (s : List (Fin n)) (g : (Fin n → ℝ) → ℝ), a ∉ s →
          s.foldl (fun h j ↦ (Real.partialDeriv j)^[m j] h) g =
            s.foldl (fun h j ↦ (Real.partialDeriv j)^[(m + Finsupp.single a (1 : ℕ)) j] h) g := by
        intro s g has
        induction s generalizing g with
        | nil => rfl
        | cons b s' ihs =>
          have hba : b ≠ a := fun h ↦ has (h ▸ List.mem_cons_self)
          have has' : a ∉ s' := fun h ↦ has (List.mem_cons_of_mem b h)
          simp only [List.foldl_cons, Finsupp.add_apply, Finsupp.single_eq_of_ne hba, add_zero]
          exact ihs _ has'
      rw [hfold t _ hl.1]
      exact Set.eqOn_refl _ _
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      have hma : (m + Finsupp.single i (1 : ℕ)) a = m a := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hai, add_zero]
      rw [hma]
      exact (foldl_partialDeriv_congr_of_isOpen hU t m
          (iterate_partialDeriv_comm_of_analyticOnNhd hU i a (m a) hf)).trans
        (foldl_partialDeriv_partialDeriv_of_mem hU i m t hl.2 hit
          (analyticOnNhd_iterate_partialDeriv hU a (m a) hf))

/-- For a real-analytic function on an open set `U`, taking `Real.partialDeriv i` shifts the
multi-index of `Real.iteratedPartialDeriv` by `Finsupp.single i 1`. -/
theorem iteratedPartialDeriv_partialDeriv_of_analyticOnNhd {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (i : Fin n) (m : Fin n →₀ ℕ) {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f U) :
    Set.EqOn (Real.iteratedPartialDeriv m (Real.partialDeriv i f))
      (Real.iteratedPartialDeriv (m + Finsupp.single i 1) f) U :=
  foldl_partialDeriv_partialDeriv_of_mem hU i m (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange i) hf

/-- `Real.formalTaylorAt a f` vanishes if and only if every iterated partial derivative of `f`
vanishes at `a`. -/
theorem formalTaylorAt_eq_zero_iff {n : ℕ} {a : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} :
    Real.formalTaylorAt a f = 0 ↔ ∀ m : Fin n →₀ ℕ, Real.iteratedPartialDeriv m f a = 0 := by
  constructor
  · intro h m
    have hcoeff := congrArg (MvPowerSeries.coeff m) h
    rw [Real.coeff_formalTaylorAt, map_zero, mul_eq_zero] at hcoeff
    have hne : (∏ i : Fin n, ((m i).factorial : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i)))
    exact hcoeff.resolve_left hne
  · intro h
    ext m
    rw [Real.coeff_formalTaylorAt, map_zero, h m, mul_zero]

private lemma iteratedFDeriv_eq_zero_of_formalTaylorAt_eq_zero {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {a : Fin n → ℝ} (ha : a ∈ U) :
    ∀ (k : ℕ) {f : (Fin n → ℝ) → ℝ}, AnalyticOnNhd ℝ f U →
      Real.formalTaylorAt a f = 0 → iteratedFDeriv ℝ k f a = 0
  | 0, f, _, hT => by
    ext v
    have h0 := formalTaylorAt_eq_zero_iff.mp hT 0
    simpa [iteratedFDeriv_zero_apply] using h0
  | k + 1, f, hf, hT => by
    ext v
    rw [zero_apply, iteratedFDeriv_succ_apply_right]
    have hv : v (Fin.last k) = ∑ i : Fin n, v (Fin.last k) i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    suffices h0 : (iteratedFDeriv ℝ k (fderiv ℝ f) a (Fin.init v)) (Pi.single i 1) = 0 by
      rw [h0, mul_zero]
    let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    have hcomp := congrArg (fun M ↦ M (Fin.init v))
      (ev.iteratedFDeriv_comp_left ((hf.fderiv_of_isOpen hU a ha).contDiffAt) (i := k) le_top)
    have hev : (ev ∘ fderiv ℝ f) =ᶠ[nhds a] Real.partialDeriv i f := by
      filter_upwards [hU.mem_nhds ha] with y hy
      exact (partialDeriv_eq_fderiv_single i (hf y hy).differentiableAt).symm
    have hTi : Real.formalTaylorAt a (Real.partialDeriv i f) = 0 :=
      formalTaylorAt_eq_zero_iff.mpr fun m ↦ by
        rw [iteratedPartialDeriv_partialDeriv_of_analyticOnNhd hU i m hf ha]
        exact formalTaylorAt_eq_zero_iff.mp hT (m + Finsupp.single i 1)
    have hih := iteratedFDeriv_eq_zero_of_formalTaylorAt_eq_zero hU ha k
      (analyticOnNhd_partialDeriv hU i hf) hTi
    have hstep : ev (iteratedFDeriv ℝ k (fderiv ℝ f) a (Fin.init v)) =
        iteratedFDeriv ℝ k (Real.partialDeriv i f) a (Fin.init v) := by
      change (ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) a)) (Fin.init v) = _
      rw [← hcomp, (hev.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa [ev, hih] using hstep

/-- Identity principle from formal Taylor series: a real-analytic function on an open set `U` whose
formal Taylor series vanishes at `a ∈ S` vanishes identically on any preconnected subset `S ⊆ U`.
-/
theorem eqOn_zero_of_formalTaylorAt_eq_zero {n : ℕ} {U S : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : S ⊆ U) (hconn : IsPreconnected S) {a : Fin n → ℝ} (ha : a ∈ S)
    {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) (hT : Real.formalTaylorAt a f = 0) :
    ∀ x ∈ S, f x = 0 := by
  obtain ⟨p, r, hp⟩ := hf a (hsub ha)
  have hp0 : ∀ (k : ℕ) (y : Fin n → ℝ), p k (fun _ ↦ y) = 0 := by
    intro k y
    have hsum := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := k) (fun _ ↦ y)
    rw [iteratedFDeriv_eq_zero_of_formalTaylorAt_eq_zero hU (hsub ha) k hf hT,
      zero_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hzero : f =ᶠ[nhds a] 0 := by
    filter_upwards [Metric.eball_mem_nhds a hp.r_pos] with z hz
    have h1 := hp.hasSum_sub hz
    have h2 : HasSum (fun k ↦ p k (fun _ ↦ z - a)) (0 : ℝ) := by
      simpa only [hp0] using hasSum_zero (α := ℝ)
    exact HasSum.unique h1 h2
  exact (hf.mono hsub).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn ha hzero

private def snocCLM (n : ℕ) : (Fin n → ℝ) × ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    Fin.lastCases (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ)
      (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)) k

private lemma snocCLM_apply {n : ℕ} (p : (Fin n → ℝ) × ℝ) :
    snocCLM n p = Fin.snoc p.1 p.2 := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [snocCLM]
  · simp [snocCLM]

/-- Under standard Lean axioms, positive non-vacuity witness: `Real.unitCubeAnalyticFamily`
satisfies all axioms of
`Real.IsQuasianalyticClass`. -/
theorem isQuasianalyticClass_unitCubeAnalyticFamily :
    IsQuasianalyticClass unitCubeAnalyticFamily := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- Smoothness
    rintro n f ⟨U, hU, hsub, hf⟩
    exact ⟨U, hU, hsub, hf.contDiffOn hU.uniqueDiffOn⟩
  · -- Overconvergence / boundary dilation
    rintro n f ⟨U, hU, hsub, hf⟩
    obtain ⟨ε, hε, hcube⟩ := exists_pos_openCube_subset hU hsub
    let ρ : ℝ := 1 + ε / 2
    have hρ_gt : 1 < ρ := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
    let R : ℝ := (1 + ε) / ρ
    have hR_gt : 1 < R := by
      dsimp only [R]
      rw [one_lt_div hρ_pos]
      dsimp only [ρ]; linarith
    let V : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-R) R
    have hV_open : IsOpen V := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hV_sub : Real.unitCube n ⊆ V := fun x hx i _ ↦ by
      have hxi := Real.mem_unitCube_iff.mp hx i
      exact ⟨by linarith, by linarith⟩
    refine ⟨ρ, hρ_gt, V, hV_open, hV_sub, fun x hx ↦ ?_⟩
    have hmaps : (fun i ↦ ρ * x i) ∈ U := hcube fun i _ ↦ by
      have hxi : -R < x i ∧ x i < R := hx i (Set.mem_univ i)
      have hρR : ρ * R = 1 + ε := mul_div_cancel₀ (1 + ε) hρ_pos.ne'
      exact ⟨by nlinarith, by nlinarith⟩
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)
    exact (hf _ hmaps).comp (L.analyticAt x)
  · -- Constants
    intro n c
    exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ ↦ analyticAt_const⟩
  · -- Coordinate projections
    intro n i
    exact ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun x _ ↦ (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x⟩
  · -- Addition
    rintro n f g ⟨U₁, hU₁, hsub₁, hf⟩ ⟨U₂, hU₂, hsub₂, hg⟩
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, Set.subset_inter hsub₁ hsub₂,
      fun x hx ↦ (hf x hx.1).add (hg x hx.2)⟩
  · -- Multiplication
    rintro n f g ⟨U₁, hU₁, hsub₁, hf⟩ ⟨U₂, hU₂, hsub₂, hg⟩
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, Set.subset_inter hsub₁ hsub₂,
      fun x hx ↦ (hf x hx.1).mul (hg x hx.2)⟩
  · -- Partial derivatives
    rintro n i f ⟨U, hU, hsub, hf⟩
    exact ⟨U, hU, hsub, analyticOnNhd_partialDeriv hU i hf⟩
  · -- Cube-preserving composition
    rintro n k f g ⟨V, hV, hVsub, hf⟩ hg hmaps
    choose U hU hUsub hg_an using hg
    let W₀ : Set (Fin n → ℝ) := ⋂ j : Fin k, U j
    have hW₀_open : IsOpen W₀ := isOpen_iInter_of_finite hU
    have hg_cont : ContinuousOn (fun x j ↦ g j x) W₀ :=
      continuousOn_pi.mpr fun j ↦ (hg_an j).continuousOn.mono (Set.iInter_subset U j)
    let W : Set (Fin n → ℝ) := W₀ ∩ (fun x j ↦ g j x) ⁻¹' V
    have hW_open : IsOpen W := hg_cont.isOpen_inter_preimage hW₀_open hV
    have hW_sub : Real.unitCube n ⊆ W :=
      Set.subset_inter (Set.subset_iInter hUsub) fun x hx ↦ hVsub (hmaps x hx)
    refine ⟨W, hW_open, hW_sub, fun x hx ↦ ?_⟩
    exact (hf _ hx.2).comp (AnalyticAt.pi fun j ↦ hg_an j x (Set.mem_iInter.mp hx.1 j))
  · -- Reciprocals
    rintro n f ⟨U, hU, hsub, hf⟩ hne
    have hU'_open : IsOpen (U ∩ f ⁻¹' ({(0 : ℝ)}ᶜ)) :=
      hf.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
    have hU'_sub : Real.unitCube n ⊆ U ∩ f ⁻¹' ({(0 : ℝ)}ᶜ) :=
      Set.subset_inter hsub fun x hx ↦ hne x hx
    exact ⟨U ∩ f ⁻¹' ({(0 : ℝ)}ᶜ), hU'_open, hU'_sub, fun x hx ↦ (hf x hx.1).inv hx.2⟩
  · -- Implicit function theorem
    rintro n f ⟨U, hU, hsub, hf⟩ hf0 hpd
    let F : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ f (snocCLM n p)
    have h0_mem : (0 : Fin (n + 1) → ℝ) ∈ U := hsub (Real.mem_unitCube_iff.mpr fun _ ↦ by norm_num)
    have hF_an : AnalyticAt ℝ F (0, 0) := by
      have h0eq : snocCLM n (0, 0) = 0 := map_zero (snocCLM n)
      exact (hf _ (h0eq.symm ▸ h0_mem)).comp ((snocCLM n).analyticAt (0, 0))
    have hF0 : F (0, 0) = 0 := by
      dsimp only [F]
      rw [show (0, (0 : ℝ)) = (0 : (Fin n → ℝ) × ℝ) from rfl, map_zero, hf0]
    have hF_deriv : deriv (fun z ↦ F (0, z)) 0 ≠ 0 := by
      have hfun : (fun z : ℝ ↦ F (0, z)) =
          fun z : ℝ ↦ f (Function.update (0 : Fin (n + 1) → ℝ) (Fin.last n) z) := by
        ext z; dsimp only [F]; rw [snocCLM_apply]; congr 1
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp
        · simp
      rw [hfun]
      simpa [Real.partialDeriv_apply] using hpd
    obtain ⟨g, hg_an, hg0, hg_eq, _⟩ :=
      hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF_deriv
    obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.eventually_nhds_iff_ball.mp hg_an.eventually_analyticAt
    have hle1 : ∀ᶠ w in nhds (0 : Fin n → ℝ), |g w| < 1 := by
      have hcont := hg_an.continuousAt.abs
      have hlt : |g 0| < 1 := by simp [hg0]
      exact hcont.eventually (gt_mem_nhds hlt)
    obtain ⟨δ₂, hδ₂, hg_bd⟩ := Metric.eventually_nhds_iff_ball.mp hle1
    obtain ⟨δ₃, hδ₃, hg_zero⟩ := Metric.eventually_nhds_iff_ball.mp hg_eq
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    let r : ℝ := min 1 (δ / 2)
    have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hδ)
    have hr_le : r ≤ 1 := min_le_left _ _
    have hr_lt : 2 * r ≤ δ := by have := min_le_right (1 : ℝ) (δ / 2); linarith
    let h : (Fin n → ℝ) → ℝ := fun x ↦ g (fun i ↦ r * x i)
    have hnorm_cube : ∀ x ∈ Real.unitCube n, ‖x‖ ≤ 1 := fun x hx ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        have hxi := Real.mem_unitCube_iff.mp hx i
        rw [Real.norm_eq_abs, abs_le]; exact hxi
    have hscale_lt : ∀ x : Fin n → ℝ, ‖x‖ < 2 → ‖(fun i ↦ r * x i)‖ < δ := fun x hx ↦ by
      have h1 : ‖(fun i ↦ r * x i)‖ = r * ‖x‖ := by
        change ‖r • x‖ = r * ‖x‖
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      rw [h1]
      nlinarith
    have hh_mem : h ∈ unitCubeAnalyticFamily n := by
      refine ⟨Metric.ball 0 2, Metric.isOpen_ball, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [mem_ball_zero_iff]; linarith [hnorm_cube x hx]
      · have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
        have hrx : (fun i ↦ r * x i) ∈ Metric.ball 0 δ₁ := by
          rw [mem_ball_zero_iff]
          exact (hscale_lt x hx2).trans_le (min_le_left _ _)
        let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := r • ContinuousLinearMap.id ℝ (Fin n → ℝ)
        exact (hg_ball _ hrx).comp (L.analyticAt x)
    refine ⟨r, hr_pos, hr_le, h, hh_mem, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change g (fun _ ↦ r * (0 : ℝ)) = 0
      rw [show (fun _ : Fin n ↦ r * (0 : ℝ)) = 0 from by ext; simp]
      exact hg0
    · have hrx : (fun i ↦ r * x i) ∈ Metric.ball 0 δ₂ := by
        rw [mem_ball_zero_iff]
        exact (hscale_lt x (by linarith [hnorm_cube x hx])).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
      exact (hg_bd _ hrx).le
    · have hrx : (fun i ↦ r * x i) ∈ Metric.ball 0 δ₃ := by
        rw [mem_ball_zero_iff]
        exact (hscale_lt x (by linarith [hnorm_cube x hx])).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      simpa [F, h, snocCLM_apply] using hg_zero _ hrx
  · -- Quasianalytic uniqueness
    rintro n a ha f ⟨U, hU, hsub, hf⟩ hT x hx
    have hconn : IsPreconnected (Real.unitCube n) :=
      (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).isPreconnected
    exact eqOn_zero_of_formalTaylorAt_eq_zero hU hsub hconn ha hf hT x hx

end Real
