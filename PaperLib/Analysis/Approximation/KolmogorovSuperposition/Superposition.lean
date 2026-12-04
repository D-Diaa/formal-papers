module

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs

import PaperLib.Analysis.Approximation.KolmogorovSuperposition.ContractionSeries
import PaperLib.Analysis.Approximation.KolmogorovSuperposition.GridSeparation
import Mathlib.Topology.Order.ProjIcc

/-!
# The Kolmogorov–Arnold Superposition Theorem and Dense Dictionary Approximation

This module proves the Kolmogorov–Arnold superposition theorem unconditionally under standard Lean
axioms on `C(Fin d → I, ℝ)` (`I := unitInterval = Set.Icc (0 : ℝ) 1`) for arbitrary dimension
`d : ℕ` — including the universal-inner-function form in which the `(2 * d + 1) * d` monotone
continuous inner coordinate functions depend solely on the dimension `d` — and derives its
real-domain extension on the unit cube `[0, 1]^d ⊆ Fin d → ℝ` together with the universal uniform
approximation corollary for locally uniformly dense univariate function classes `S : Set (ℝ → ℝ)`.

The proof combines the Baire-category multi-scale shifted-grid separation theorem of
`PaperLib.Analysis.Approximation.KolmogorovSuperposition.GridSeparation` with the metric
`infDist` interpolation and uniform geometric-series iteration engine of
`PaperLib.Analysis.Approximation.KolmogorovSuperposition.ContractionSeries`.

## Main declarations

* `ContinuousMap.exists_universal_inner_kolmogorovSuperposition`: for every `d : ℕ`, there exist
  `(2 * d + 1) * d` monotone continuous inner coordinate functions
  `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` (independent of `f`) such that every continuous function
  `f : C(Fin d → I, ℝ)` admits `2 * d + 1` continuous outer functions
  `Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` satisfying `f = kolmogorovSuperposition Φ φ`.
* `ContinuousMap.kolmogorov_arnold_superposition`: for every `d : ℕ` and every continuous function
  `f : C(Fin d → I, ℝ)`, there exist `2 * d + 1` continuous outer functions
  `Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` and `(2 * d + 1) * d` continuous inner coordinate functions
  `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` such that `f = kolmogorovSuperposition Φ φ`.
* `ContinuousMap.exists_kolmogorovEval_eq_on_unitCube`: for every `d : ℕ` and every
  `f : (Fin d → ℝ) → ℝ` continuous on `[0, 1]^d`, there exist continuous univariate functions
  `Φ : Fin (2 * d + 1) → ℝ → ℝ` and `φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ` such that
  `f x = kolmogorovEval Φ φ x` for all `x ∈ [0, 1]^d`.
* `ContinuousMap.exists_kolmogorovEval_eq_of_continuous`: global-continuity specialization of
  `exists_kolmogorovEval_eq_on_unitCube`.
* `ContinuousMap.exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc`: for every `d : ℕ`,
  every `f : (Fin d → ℝ) → ℝ` continuous on `[0, 1]^d`, every univariate class `S : Set (ℝ → ℝ)`
  uniformly dense in continuous functions on every compact interval `[a, b]`, and every `ε > 0`,
  there exist `Φ_hat q ∈ S` and `φ_hat q p ∈ S` such that
  `|f x - kolmogorovEval Φ_hat φ_hat x| < ε` for all `x ∈ [0, 1]^d`.
* `ContinuousMap.exists_kolmogorovEval_sub_lt_of_continuous_of_dense_Icc`: global-continuity
  specialization of `exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc`.
-/

public section

open unitInterval

namespace ContinuousMap

/-- **Universal-Inner-Function Kolmogorov–Arnold Superposition Theorem** (Kolmogorov 1957,
*Dokl. Akad. Nauk SSSR* **114**, 953–956; Lorentz 1966, *Approximation of Functions*, Chapter 11,
Theorem 1; Kahane 1975, *J. Approx. Theory* **13**, 229–234):
for every integer `d : ℕ`, there exist `(2 * d + 1) * d` monotone continuous inner coordinate
functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` depending only on `d` such that every continuous
function `f : C(Fin d → I, ℝ)` admits `2 * d + 1` continuous outer functions
`Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` with `f = kolmogorovSuperposition Φ φ`. -/
theorem exists_universal_inner_kolmogorovSuperposition (d : ℕ) :
    ∃ φ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      (∀ q p, Monotone (φ q p)) ∧
      ∀ f : C(Fin d → I, ℝ),
        ∃ Φ : Fin (2 * d + 1) → C(ℝ, ℝ), f = kolmogorovSuperposition Φ φ := by
  obtain ⟨φ, hmono, hcover⟩ := exists_separating_box_cover_kolmogorovInnerSum d
  exact ⟨φ, hmono, fun f ↦ exists_kolmogorovSuperposition_of_separating_cover hcover f⟩

/-- **Kolmogorov–Arnold Superposition Theorem** (Kolmogorov 1957, *Dokl. Akad. Nauk SSSR* **114**,
953–956; Arnol'd 1957, *Dokl. Akad. Nauk SSSR* **114**, 679–681; Lorentz 1966, *Approximation of
Functions*, Chapter 11, Theorem 1):
for every integer `d : ℕ` and every continuous function `f : C(Fin d → I, ℝ)` on the
`d`-dimensional unit cube `Fin d → I`, there exist `2 * d + 1` continuous outer functions
`Φ : Fin (2 * d + 1) → C(ℝ, ℝ)` and `(2 * d + 1) * d` continuous inner coordinate functions
`φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` such that `f = kolmogorovSuperposition Φ φ`. -/
theorem kolmogorov_arnold_superposition {d : ℕ} (f : C(Fin d → I, ℝ)) :
    ∃ (Φ : Fin (2 * d + 1) → C(ℝ, ℝ)) (φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)),
      f = kolmogorovSuperposition Φ φ := by
  obtain ⟨φ, _, hφ⟩ := exists_universal_inner_kolmogorovSuperposition d
  obtain ⟨Φ, hf⟩ := hφ f
  exact ⟨Φ, φ, hf⟩

/-- **Real-domain Kolmogorov–Arnold Superposition Theorem on `[0, 1]^d ⊆ Fin d → ℝ`**:
for every `d : ℕ` and every function `f : (Fin d → ℝ) → ℝ` that is continuous on the unit cube
`{x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1}`, there exist continuous univariate outer functions
`Φ : Fin (2 * d + 1) → ℝ → ℝ` and continuous univariate inner coordinate functions
`φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ` such that `f x = kolmogorovEval Φ φ x` for all
`x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_eq_on_unitCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1}) :
    ∃ (Φ : Fin (2 * d + 1) → ℝ → ℝ) (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        f x = kolmogorovEval Φ φ x := by
  let incl : (Fin d → I) → (Fin d → ℝ) := fun y p ↦ (y p : ℝ)
  have hincl_cont : Continuous incl := by
    dsimp [incl]
    fun_prop
  have hincl_mem : ∀ y : Fin d → I, incl y ∈ {x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1} :=
    fun y p ↦ (y p).2
  let f_I : C(Fin d → I, ℝ) := ⟨f ∘ incl, hf.comp_continuous hincl_cont hincl_mem⟩
  obtain ⟨Φ, φ_I, hf_I⟩ := kolmogorov_arnold_superposition f_I
  refine ⟨fun q ↦ ⇑(Φ q), fun q p t ↦ φ_I q p (Set.projIcc (0 : ℝ) 1 zero_le_one t),
    fun q ↦ (Φ q).continuous,
    fun q p ↦ (φ_I q p).continuous.comp continuous_projIcc,
    fun x hx ↦ ?_⟩
  let y : Fin d → I := fun p ↦ ⟨x p, hx p⟩
  have hxy : incl y = x := rfl
  have hval : f x = kolmogorovSuperposition Φ φ_I y := by
    have h1 := congrArg (fun g : C(Fin d → I, ℝ) ↦ g y) hf_I
    simpa [f_I, hxy] using h1
  rw [hval, kolmogorovSuperposition_eq_kolmogorovEval]

/-- **Real-domain Kolmogorov–Arnold Superposition Theorem for globally continuous functions**:
for every `d : ℕ` and every continuous function `f : (Fin d → ℝ) → ℝ`, there exist continuous
univariate functions `Φ : Fin (2 * d + 1) → ℝ → ℝ` and `φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ` such
that `f x = kolmogorovEval Φ φ x` for all `x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_eq_of_continuous {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    ∃ (Φ : Fin (2 * d + 1) → ℝ → ℝ) (φ : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Continuous (Φ q)) ∧ (∀ q p, Continuous (φ q p)) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        f x = kolmogorovEval Φ φ x :=
  exists_kolmogorovEval_eq_on_unitCube hf.continuousOn

/-- **Universal uniform approximation on `[0, 1]^d` by Kolmogorov superpositions from a locally
uniformly dense univariate class**:
given any function `f : (Fin d → ℝ) → ℝ` continuous on `[0, 1]^d` and any family `S : Set (ℝ → ℝ)`
that is uniformly dense in continuous functions on every compact interval `[a, b]`, for every
`ε > 0` there exist outer functions `Φ_hat q ∈ S` and inner coordinate functions `φ_hat q p ∈ S`
such that `|f x - kolmogorovEval Φ_hat φ_hat x| < ε` for all `x ∈ [0, 1]^d`. -/
theorem exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc {d : ℕ}
    {f : (Fin d → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin d → ℝ | ∀ p, x p ∈ Set.Icc (0 : ℝ) 1})
    {S : Set (ℝ → ℝ)}
    (hS : ∀ (a b : ℝ) (g : ℝ → ℝ), Continuous g → ∀ ε > 0,
      ∃ h ∈ S, ∀ t ∈ Set.Icc a b, |g t - h t| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ S) ∧ (∀ q p, φ_hat q p ∈ S) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |f x - kolmogorovEval Φ_hat φ_hat x| < ε := by
  obtain ⟨Φ, φ, hΦ, hφ, hfeq⟩ := exists_kolmogorovEval_eq_on_unitCube hf
  obtain ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, happrox⟩ :=
    exists_kolmogorovEval_sub_lt_of_dense_Icc hΦ hφ hS hε
  refine ⟨Φ_hat, φ_hat, hΦ_hat, hφ_hat, fun x hx ↦ ?_⟩
  rw [hfeq x hx]
  exact happrox x hx

/-- **Universal uniform approximation on `[0, 1]^d` for globally continuous functions**:
specialization of `exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc` to `Continuous f`. -/
theorem exists_kolmogorovEval_sub_lt_of_continuous_of_dense_Icc {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    {S : Set (ℝ → ℝ)}
    (hS : ∀ (a b : ℝ) (g : ℝ → ℝ), Continuous g → ∀ ε > 0,
      ∃ h ∈ S, ∀ t ∈ Set.Icc a b, |g t - h t| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_hat : Fin (2 * d + 1) → ℝ → ℝ) (φ_hat : Fin (2 * d + 1) → Fin d → ℝ → ℝ),
      (∀ q, Φ_hat q ∈ S) ∧ (∀ q p, φ_hat q p ∈ S) ∧
      ∀ x : Fin d → ℝ, (∀ p, x p ∈ Set.Icc (0 : ℝ) 1) →
        |f x - kolmogorovEval Φ_hat φ_hat x| < ε :=
  exists_kolmogorovEval_sub_lt_of_continuousOn_of_dense_Icc hf.continuousOn hS hε

end ContinuousMap
