module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hilbert Full Fock Space, Cuntz–Toeplitz Operators, and Left Matrix Action

Hilbert-space full Fock space `lp (fun _ : List (Fin n) ↦ ℂ) 2` and matrix-valued full Fock
Hilbert space `lp (fun _ : Fin m × List (Fin n) ↦ ℂ) 2`, isometric vacuum embedding, bounded left
and right creation and annihilation operators, Cuntz–Toeplitz relations, left–right commutation
identities, and left matrix multiplication operators `A ⊗ 1`.

## Main declarations

* `ProbabilityTheory.FockHilbert`, `ProbabilityTheory.MatrixFockHilbert`:
  the scalar and `m × m` matrix-valued `ℓ²` full Fock Hilbert spaces over `Fin n`.
* `ProbabilityTheory.fockMatrixVacuumEmb`:
  isometric vacuum embedding `EuclideanSpace ℂ (Fin m) →L[ℂ] MatrixFockHilbert m n`.
* `ProbabilityTheory.fockMatrixLeftCreation`, `ProbabilityTheory.fockMatrixLeftAnnihilation`,
  `ProbabilityTheory.fockMatrixRightCreation`, `ProbabilityTheory.fockMatrixRightAnnihilation`:
  bounded left and right creation/annihilation operators, adjoint identities, Cuntz–Toeplitz
  relations, and left–right commutation identities.
* `ProbabilityTheory.fockMatrixMul`:
  left matrix multiplication operator `A ⊗ 1` on `MatrixFockHilbert m n`, algebraic homomorphism
  properties, Hilbert-space adjoint identity `(A ⊗ 1)* = Aᴴ ⊗ 1`, positivity for positive
  semidefinite `A`, and upper quadratic-form bound by `maxEigenvalue`.
-/

public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### Full Fock Hilbert spaces and vacuum embedding -/

/-- Scalar Hilbert full Fock space `ℓ²(List (Fin n), ℂ)`. -/
noncomputable abbrev FockHilbert (n : ℕ) := lp (fun _ : List (Fin n) ↦ ℂ) 2

/-- Matrix-valued Hilbert full Fock space `ℓ²(Fin m × List (Fin n), ℂ)`. -/
noncomputable abbrev MatrixFockHilbert (m n : ℕ) := lp (fun _ : Fin m × List (Fin n) ↦ ℂ) 2

private lemma summable_sq_matrixFock {m n : ℕ} (f : MatrixFockHilbert m n) :
    Summable (fun x : Fin m × List (Fin n) ↦ ‖f x‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma norm_sq_eq_tsum_matrixFock {m n : ℕ} (f : MatrixFockHilbert m n) :
    ‖f‖ ^ 2 = ∑' x : Fin m × List (Fin n), ‖f x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma memℓp_of_injective_shift {m n : ℕ} {g : Fin m × List (Fin n) → ℂ}
    {ι : Fin m × List (Fin n) → Fin m × List (Fin n)} (hι : Function.Injective ι)
    (f : MatrixFockHilbert m n) (h1 : ∀ y, g (ι y) = f y)
    (h0 : ∀ x ∉ Set.range ι, g x = 0) : Memℓp g 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hcomp : ((fun x ↦ ‖g x‖ ^ 2) ∘ ι) = (fun y ↦ ‖f y‖ ^ 2) :=
    funext fun y ↦ by simp [h1 y]
  refine (Function.Injective.summable_iff hι fun x hx ↦ ?_).mp
    (hcomp ▸ summable_sq_matrixFock f)
  simp [h0 x hx]

private lemma norm_eq_of_injective_shift {m n : ℕ} (g : MatrixFockHilbert m n)
    {ι : Fin m × List (Fin n) → Fin m × List (Fin n)} (hι : Function.Injective ι)
    (f : MatrixFockHilbert m n) (h1 : ∀ y, g (ι y) = f y)
    (h0 : ∀ x ∉ Set.range ι, g x = 0) : ‖g‖ = ‖f‖ := by
  have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum_matrixFock g, norm_sq_eq_tsum_matrixFock f]
    symm
    have htsum : ∑' y : Fin m × List (Fin n), ‖g (ι y)‖ ^ 2 =
        ∑' x : Fin m × List (Fin n), ‖g x‖ ^ 2 :=
      hι.tsum_eq (f := fun x : Fin m × List (Fin n) ↦ ‖g x‖ ^ 2) fun x hx ↦ by
        by_contra hnot
        have hx0 : g x = 0 := h0 x hnot
        exact Function.mem_support.mp hx (by simp [hx0])
    simpa [h1] using htsum
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma memℓp_of_pullback_shift {m n : ℕ}
    {ι : Fin m × List (Fin n) → Fin m × List (Fin n)} (hι : Function.Injective ι)
    (f : MatrixFockHilbert m n) : Memℓp (f ∘ ι) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_apply]
  exact (summable_sq_matrixFock f).comp_injective hι

private lemma norm_le_of_pullback_shift {m n : ℕ}
    {ι : Fin m × List (Fin n) → Fin m × List (Fin n)} (hι : Function.Injective ι)
    (f : MatrixFockHilbert m n) :
    ‖(⟨f ∘ ι, memℓp_of_pullback_shift hι f⟩ : MatrixFockHilbert m n)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine lp.norm_le_of_tsum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (norm_nonneg f) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  change ∑' x : Fin m × List (Fin n), ‖f (ι x)‖ ^ 2 ≤ ‖f‖ ^ 2
  rw [norm_sq_eq_tsum_matrixFock f]
  exact Summable.tsum_le_tsum_of_inj ι hι
    (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    ((summable_sq_matrixFock f).comp_injective hι) (summable_sq_matrixFock f)

private def vacuumFun {m n : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    Fin m × List (Fin n) → ℂ :=
  fun x ↦ if x.2 = [] then u x.1 else 0

private lemma vacuumEmb_injective (m n : ℕ) :
    Function.Injective (fun α : Fin m ↦ (α, ([] : List (Fin n)))) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

private lemma memℓp_vacuumFun {m n : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    Memℓp (vacuumFun (n := n) u) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable (fun α : Fin m ↦ ‖u α‖ ^ 2) := (hasSum_fintype _).summable
  refine (Function.Injective.summable_iff (vacuumEmb_injective m n) fun x hx ↦ ?_).mp hsum
  have hne : x.2 ≠ [] := fun hnil ↦ hx ⟨x.1, Prod.ext rfl hnil.symm⟩
  simp [vacuumFun, hne]

private noncomputable def fockMatrixVacuumLI (m n : ℕ) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] MatrixFockHilbert m n where
  toFun u := ⟨vacuumFun u, memℓp_vacuumFun u⟩
  map_add' u v := by
    ext ⟨α, w⟩
    change vacuumFun (u + v) (α, w) = vacuumFun u (α, w) + vacuumFun v (α, w)
    by_cases hw : w = [] <;> simp [vacuumFun, hw]
  map_smul' c u := by
    ext ⟨α, w⟩
    change vacuumFun (c • u) (α, w) = c * vacuumFun u (α, w)
    by_cases hw : w = [] <;> simp [vacuumFun, hw]
  norm_map' u := by
    have hsq : ‖(⟨vacuumFun u, memℓp_vacuumFun u⟩ : MatrixFockHilbert m n)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_tsum_matrixFock, EuclideanSpace.norm_sq_eq]
      have htsum : ∑' x : Fin m × List (Fin n), ‖vacuumFun (n := n) u x‖ ^ 2 =
          ∑' α : Fin m, ‖u α‖ ^ 2 := by
        symm
        exact (vacuumEmb_injective m n).tsum_eq
          (f := fun x : Fin m × List (Fin n) ↦ ‖vacuumFun (n := n) u x‖ ^ 2) fun x hx ↦ by
          by_contra hnot
          have hne : x.2 ≠ [] := fun hnil ↦ hnot ⟨x.1, Prod.ext rfl hnil.symm⟩
          exact Function.mem_support.mp hx (by simp [vacuumFun, hne])
      rw [htsum, tsum_fintype]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric vacuum embedding `EuclideanSpace ℂ (Fin m) →L[ℂ] MatrixFockHilbert m n` placing
`u` on the empty-word fiber `w = []`. -/
noncomputable def fockMatrixVacuumEmb (m n : ℕ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] MatrixFockHilbert m n :=
  (fockMatrixVacuumLI m n).toContinuousLinearMap

/-- Coordinate evaluation of `fockMatrixVacuumEmb`. -/
@[simp, grind =]
theorem fockMatrixVacuumEmb_apply (m n : ℕ) (u : EuclideanSpace ℂ (Fin m))
    (α : Fin m) (w : List (Fin n)) :
    fockMatrixVacuumEmb m n u (α, w) = if w = [] then u α else 0 := by rfl

/-- Definitional function unfolding of `fockMatrixVacuumEmb`. -/
theorem fockMatrixVacuumEmb_def (m n : ℕ) (u : EuclideanSpace ℂ (Fin m)) :
    ⇑(fockMatrixVacuumEmb m n u) = fun x ↦ if x.2 = [] then u x.1 else 0 := by rfl

/-- `fockMatrixVacuumEmb` preserves norms. -/
theorem fockMatrixVacuumEmb_norm (m n : ℕ) (u : EuclideanSpace ℂ (Fin m)) :
    ‖fockMatrixVacuumEmb m n u‖ = ‖u‖ := (fockMatrixVacuumLI m n).norm_map u

/-- `fockMatrixVacuumEmb` is an isometry. -/
theorem isometry_fockMatrixVacuumEmb (m n : ℕ) :
    Isometry (fockMatrixVacuumEmb m n) := (fockMatrixVacuumLI m n).isometry

/-- Existence of a unit vector in `MatrixFockHilbert m n` whenever `m ≥ 1`. -/
theorem exists_unit_matrixFockHilbert (m n : ℕ) [NeZero m] :
    ∃ ψ : MatrixFockHilbert m n, ‖ψ‖ = 1 :=
  ⟨fockMatrixVacuumEmb m n (EuclideanSpace.single 0 1), by rw [fockMatrixVacuumEmb_norm]; simp⟩

/-- Inner product of `fockMatrixVacuumEmb m n u` with `f : MatrixFockHilbert m n`. -/
theorem inner_fockMatrixVacuumEmb_left (m n : ℕ) (u : EuclideanSpace ℂ (Fin m))
    (f : MatrixFockHilbert m n) :
    ⟪fockMatrixVacuumEmb m n u, f⟫_ℂ = ∑ α : Fin m, ⟪u α, f (α, [])⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  have htsum : ∑' x : Fin m × List (Fin n), ⟪fockMatrixVacuumEmb m n u x, f x⟫_ℂ =
      ∑' α : Fin m, ⟪u α, f (α, [])⟫_ℂ := by
    symm
    exact (vacuumEmb_injective m n).tsum_eq
      (f := fun x : Fin m × List (Fin n) ↦ ⟪fockMatrixVacuumEmb m n u x, f x⟫_ℂ) fun x hx ↦ by
      by_contra hnot
      rcases x with ⟨α, w⟩
      have hne : w ≠ [] := fun hnil ↦ hnot ⟨α, Prod.ext rfl hnil.symm⟩
      exact Function.mem_support.mp hx (by simp [hne])
  rw [htsum, tsum_fintype]

/-- `fockMatrixVacuumEmb` is an isometry: `V₀† ∘L V₀ = id`. -/
theorem fockMatrixVacuumEmb_adjoint_comp_self (m n : ℕ) :
    (fockMatrixVacuumEmb m n).adjoint.comp (fockMatrixVacuumEmb m n) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) :=
  (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self (fockMatrixVacuumEmb m n)).mp
    (fockMatrixVacuumLI m n).inner_map_map

/-- Coordinate formula for `(fockMatrixVacuumEmb m n).adjoint f`. -/
@[simp, grind =]
theorem fockMatrixVacuumEmb_adjoint_apply (m n : ℕ) (f : MatrixFockHilbert m n) (α : Fin m) :
    (fockMatrixVacuumEmb m n).adjoint f α = f (α, []) := by
  let g : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun β ↦ f (β, []))
  have heq : (fockMatrixVacuumEmb m n).adjoint f = g := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_fockMatrixVacuumEmb_left, PiLp.inner_apply]
  rw [heq]

/-- Coordinate formula for the vacuum projection `V₀ ∘L V₀†`. -/
theorem fockMatrixVacuumEmb_comp_adjoint_apply (m n : ℕ) (f : MatrixFockHilbert m n)
    (α : Fin m) (w : List (Fin n)) :
    ((fockMatrixVacuumEmb m n).comp (fockMatrixVacuumEmb m n).adjoint) f (α, w) =
      if w = [] then f (α, w) else 0 := by
  rcases w with _ | ⟨k, w'⟩ <;> simp

/-! ### Left and right creation and annihilation operators and Cuntz–Toeplitz relations -/

private def leftCreationFun {m n : ℕ} (j : Fin n) (f : Fin m × List (Fin n) → ℂ) :
    Fin m × List (Fin n) → ℂ
  | (_, []) => 0
  | (α, k :: w') => if k = j then f (α, w') else 0

private lemma leftCons_injective (m n : ℕ) (j : Fin n) :
    Function.Injective (fun x : Fin m × List (Fin n) ↦ (x.1, j :: x.2)) :=
  fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (List.cons.inj (Prod.mk.inj h).2).2

private lemma leftCreationFun_range {m n : ℕ} (j : Fin n) (f : Fin m × List (Fin n) → ℂ) :
    (∀ y, leftCreationFun j f (y.1, j :: y.2) = f y) ∧
      (∀ x ∉ Set.range (fun y : Fin m × List (Fin n) ↦ (y.1, j :: y.2)),
        leftCreationFun j f x = 0) := by
  refine ⟨fun ⟨α, w⟩ ↦ by simp [leftCreationFun], fun x hx ↦ ?_⟩
  rcases x with ⟨α, _ | ⟨k, w'⟩⟩
  · simp [leftCreationFun]
  · by_cases hkj : k = j
    · subst hkj; exact absurd ⟨(α, w'), rfl⟩ hx
    · simp [leftCreationFun, hkj]

private noncomputable def fockMatrixLeftCreationLI (m n : ℕ) (j : Fin n) :
    MatrixFockHilbert m n →ₗᵢ[ℂ] MatrixFockHilbert m n where
  toFun f := ⟨leftCreationFun j f, memℓp_of_injective_shift (leftCons_injective m n j) f
    (leftCreationFun_range j f).1 (leftCreationFun_range j f).2⟩
  map_add' f g := by
    ext ⟨α, _ | ⟨k, w'⟩⟩
    · change leftCreationFun j (f + g) (α, []) =
        leftCreationFun j f (α, []) + leftCreationFun j g (α, [])
      simp [leftCreationFun]
    · change leftCreationFun j (f + g) (α, k :: w') =
        leftCreationFun j f (α, k :: w') + leftCreationFun j g (α, k :: w')
      dsimp [leftCreationFun]
      split_ifs <;> simp
  map_smul' c f := by
    ext ⟨α, _ | ⟨k, w'⟩⟩
    · change leftCreationFun j (c • f) (α, []) = c * leftCreationFun j f (α, [])
      simp [leftCreationFun]
    · change leftCreationFun j (c • f) (α, k :: w') = c * leftCreationFun j f (α, k :: w')
      dsimp [leftCreationFun]
      split_ifs <;> simp
  norm_map' f := norm_eq_of_injective_shift _ (leftCons_injective m n j) f
    (leftCreationFun_range j f).1 (leftCreationFun_range j f).2

/-- Bounded left creation operator `Lⱼ` on `MatrixFockHilbert m n`, prepending letter `j`. -/
noncomputable def fockMatrixLeftCreation (m n : ℕ) (j : Fin n) :
    MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
  (fockMatrixLeftCreationLI m n j).toContinuousLinearMap

/-- Coordinate evaluation of `fockMatrixLeftCreation`. -/
@[simp, grind =]
theorem fockMatrixLeftCreation_apply (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n)
    (α : Fin m) (w : List (Fin n)) :
    fockMatrixLeftCreation m n j f (α, w) =
      match w with
      | [] => 0
      | k :: w' => if k = j then f (α, w') else 0 := by
  rcases w with _ | ⟨k, w'⟩ <;> rfl

/-- Definitional function unfolding of `fockMatrixLeftCreation`. -/
theorem fockMatrixLeftCreation_def (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n) :
    ⇑(fockMatrixLeftCreation m n j f) = fun x ↦
      match x.2 with
      | [] => 0
      | k :: w' => if k = j then f (x.1, w') else 0 := by
  ext ⟨α, w⟩; exact fockMatrixLeftCreation_apply m n j f α w

/-- `fockMatrixLeftCreation` is an exact isometry (`‖Lⱼ f‖ = ‖f‖`). -/
theorem fockMatrixLeftCreation_norm (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n) :
    ‖fockMatrixLeftCreation m n j f‖ = ‖f‖ := (fockMatrixLeftCreationLI m n j).norm_map f

/-- `fockMatrixLeftCreation` is an isometry. -/
theorem isometry_fockMatrixLeftCreation (m n : ℕ) (j : Fin n) :
    Isometry (fockMatrixLeftCreation m n j) := (fockMatrixLeftCreationLI m n j).isometry

/-- Bounded left annihilation operator `Lⱼ*` on `MatrixFockHilbert m n`, stripping leading `j`. -/
noncomputable def fockMatrixLeftAnnihilation (m n : ℕ) (j : Fin n) :
    MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f ∘ (fun x : Fin m × List (Fin n) ↦ (x.1, j :: x.2)),
          memℓp_of_pullback_shift (leftCons_injective m n j) f⟩
      map_add' := fun f g ↦ by
        ext ⟨α, w⟩
        change (f + g) (α, j :: w) = f (α, j :: w) + g (α, j :: w)
        simp
      map_smul' := fun c f ↦ by
        ext ⟨α, w⟩
        change (c • f) (α, j :: w) = c * f (α, j :: w)
        simp }
    1 (fun f ↦ norm_le_of_pullback_shift (leftCons_injective m n j) f)

/-- Coordinate evaluation of `fockMatrixLeftAnnihilation`. -/
@[simp, grind =]
theorem fockMatrixLeftAnnihilation_apply (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n)
    (α : Fin m) (w : List (Fin n)) :
    fockMatrixLeftAnnihilation m n j f (α, w) = f (α, j :: w) := by rfl

/-- Definitional function unfolding of `fockMatrixLeftAnnihilation`. -/
theorem fockMatrixLeftAnnihilation_def (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n) :
    ⇑(fockMatrixLeftAnnihilation m n j f) = fun x ↦ f (x.1, j :: x.2) := by rfl

/-- `fockMatrixLeftAnnihilation` is the Hilbert-space adjoint of `fockMatrixLeftCreation`. -/
theorem fockMatrixLeftCreation_adjoint (m n : ℕ) (j : Fin n) :
    (fockMatrixLeftCreation m n j).adjoint = fockMatrixLeftAnnihilation m n j := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (fockMatrixLeftAnnihilation m n j)
    (fockMatrixLeftCreation m n j)).2 fun g f ↦ ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have htsum := (leftCons_injective m n j).tsum_eq
    (f := fun x : Fin m × List (Fin n) ↦ ⟪g x, fockMatrixLeftCreation m n j f x⟫_ℂ)
    fun ⟨α, w⟩ hx ↦ by
    by_contra hnot
    have h0 : fockMatrixLeftCreation m n j f (α, w) = 0 :=
      (leftCreationFun_range j f).2 (α, w) hnot
    rw [Function.mem_support, h0, inner_zero_right] at hx
    exact hx rfl
  simp only [fockMatrixLeftAnnihilation_def] at htsum ⊢
  simp only [fockMatrixLeftCreation_apply, ↓reduceIte] at htsum
  exact htsum

/-- `fockMatrixLeftCreation` is the Hilbert-space adjoint of `fockMatrixLeftAnnihilation`. -/
theorem fockMatrixLeftAnnihilation_adjoint (m n : ℕ) (j : Fin n) :
    (fockMatrixLeftAnnihilation m n j).adjoint = fockMatrixLeftCreation m n j := by
  rw [← fockMatrixLeftCreation_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- Cuntz–Toeplitz diagonal relation `Lⱼ* ∘L Lⱼ = id`. -/
@[simp]
theorem fockMatrixLeftAnnihilation_comp_creation_self (m n : ℕ) (j : Fin n) :
    (fockMatrixLeftAnnihilation m n j).comp (fockMatrixLeftCreation m n j) =
      ContinuousLinearMap.id ℂ (MatrixFockHilbert m n) := by ext f ⟨α, w⟩; simp

/-- Cuntz–Toeplitz off-diagonal relation `Lᵢ* ∘L Lⱼ = 0` for `i ≠ j`. -/
theorem fockMatrixLeftAnnihilation_comp_creation_ne (m n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (fockMatrixLeftAnnihilation m n i).comp (fockMatrixLeftCreation m n j) = 0 := by
  ext f ⟨α, w⟩; simp [hij]

/-- Cuntz–Toeplitz resolution of the identity `V₀ ∘L V₀† + ∑ j, Lⱼ ∘L Lⱼ* = id`. -/
theorem fockMatrixLeftCreation_comp_creation_sum_add_vacuum (m n : ℕ) :
    (fockMatrixVacuumEmb m n).comp (fockMatrixVacuumEmb m n).adjoint +
      ∑ j : Fin n, (fockMatrixLeftCreation m n j).comp (fockMatrixLeftAnnihilation m n j) =
      ContinuousLinearMap.id ℂ (MatrixFockHilbert m n) := by
  ext f ⟨α, _ | ⟨k, w'⟩⟩
  · rw [add_apply, lp.coeFn_add, Pi.add_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    simp
  · rw [add_apply, lp.coeFn_add, Pi.add_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    simp

/-- Left annihilation annihilates the vacuum range: `Lⱼ* ∘L V₀ = 0`. -/
@[simp]
theorem fockMatrixLeftAnnihilation_comp_vacuumEmb (m n : ℕ) (j : Fin n) :
    (fockMatrixLeftAnnihilation m n j).comp (fockMatrixVacuumEmb m n) = 0 := by
  ext u ⟨α, w⟩; simp

private lemma concat_singleton_inj_right {α : Type*} {w₁ w₂ : List α} {k j : α}
    (h : w₁ ++ [k] = w₂ ++ [j]) : k = j := by
  simpa using congrArg List.getLast? h

private lemma exists_concat_iff_getLast? {α : Type*} (j : α) (w : List α) :
    (∃ w', w = w' ++ [j]) ↔ w.getLast? = some j := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w₀ k _ =>
    simp only [List.getLast?_concat, Option.some.injEq]
    exact ⟨fun ⟨_, hw'⟩ ↦ concat_singleton_inj_right hw', fun h ↦ h ▸ ⟨w₀, rfl⟩⟩

private def decidableExistsConcat {α : Type*} [DecidableEq α] (j : α) (w : List α) :
    Decidable (∃ w', w = w' ++ [j]) :=
  decidable_of_iff (w.getLast? = some j) (exists_concat_iff_getLast? j w).symm

private def rightCreationFun {m n : ℕ} (j : Fin n) (f : Fin m × List (Fin n) → ℂ) :
    Fin m × List (Fin n) → ℂ :=
  fun (α, w) ↦ @ite _ (∃ w', w = w' ++ [j]) (decidableExistsConcat j w) (f (α, w.dropLast)) 0

private lemma rightConcat_injective (m n : ℕ) (j : Fin n) :
    Function.Injective (fun x : Fin m × List (Fin n) ↦ (x.1, x.2 ++ [j])) :=
  fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (List.append_cancel_right (Prod.mk.inj h).2)

private lemma rightCreationFun_range {m n : ℕ} (j : Fin n) (f : Fin m × List (Fin n) → ℂ) :
    (∀ y, rightCreationFun j f (y.1, y.2 ++ [j]) = f y) ∧
      (∀ x ∉ Set.range (fun y : Fin m × List (Fin n) ↦ (y.1, y.2 ++ [j])),
        rightCreationFun j f x = 0) := by
  refine ⟨fun ⟨α, w⟩ ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [rightCreationFun]
    split_ifs with h
    · rw [List.dropLast_concat]
    · exact absurd ⟨w, rfl⟩ h
  · have hnot : ¬ ∃ w', x.2 = w' ++ [j] := fun ⟨w', hw'⟩ ↦
      hx ⟨(x.1, w'), Prod.ext rfl hw'.symm⟩
    dsimp [rightCreationFun]
    split_ifs
    rfl

private noncomputable def fockMatrixRightCreationLI (m n : ℕ) (j : Fin n) :
    MatrixFockHilbert m n →ₗᵢ[ℂ] MatrixFockHilbert m n where
  toFun f := ⟨rightCreationFun j f, memℓp_of_injective_shift (rightConcat_injective m n j) f
    (rightCreationFun_range j f).1 (rightCreationFun_range j f).2⟩
  map_add' f g := by
    ext ⟨α, w⟩
    change rightCreationFun j (f + g) (α, w) =
      rightCreationFun j f (α, w) + rightCreationFun j g (α, w)
    dsimp [rightCreationFun]
    split_ifs <;> simp
  map_smul' c f := by
    ext ⟨α, w⟩
    change rightCreationFun j (c • f) (α, w) = c * rightCreationFun j f (α, w)
    dsimp [rightCreationFun]
    split_ifs <;> simp
  norm_map' f := norm_eq_of_injective_shift _ (rightConcat_injective m n j) f
    (rightCreationFun_range j f).1 (rightCreationFun_range j f).2

/-- Bounded right creation operator `Rⱼ` on `MatrixFockHilbert m n`, appending letter `j`. -/
noncomputable def fockMatrixRightCreation (m n : ℕ) (j : Fin n) :
    MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
  (fockMatrixRightCreationLI m n j).toContinuousLinearMap

/-- Coordinate evaluation of `fockMatrixRightCreation`. -/
@[grind =]
theorem fockMatrixRightCreation_apply (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n)
    (α : Fin m) (w : List (Fin n)) [Decidable (∃ w', w = w' ++ [j])] :
    fockMatrixRightCreation m n j f (α, w) =
      if ∃ w', w = w' ++ [j] then f (α, w.dropLast) else 0 := by
  change (@ite _ (∃ w', w = w' ++ [j]) (decidableExistsConcat j w) (f (α, w.dropLast)) 0) = _
  congr 1

/-- Definitional function unfolding of `fockMatrixRightCreation`. -/
theorem fockMatrixRightCreation_def (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n)
    [DecidablePred fun w : List (Fin n) ↦ ∃ w', w = w' ++ [j]] :
    ⇑(fockMatrixRightCreation m n j f) =
      fun x ↦ if ∃ w', x.2 = w' ++ [j] then f (x.1, x.2.dropLast) else 0 := by
  ext ⟨α, w⟩; exact fockMatrixRightCreation_apply m n j f α w

/-- Coordinate evaluation of `fockMatrixRightCreation` on concatenated words `w ++ [j]`. -/
@[simp, grind =]
theorem fockMatrixRightCreation_apply_concat (m n : ℕ) (j : Fin n)
    (f : MatrixFockHilbert m n) (α : Fin m) (w : List (Fin n)) :
    fockMatrixRightCreation m n j f (α, w ++ [j]) = f (α, w) :=
  (rightCreationFun_range j f).1 (α, w)

/-- Coordinate evaluation of `fockMatrixRightCreation` on the empty word `[]`. -/
@[simp]
theorem fockMatrixRightCreation_apply_nil (m n : ℕ) (j : Fin n)
    (f : MatrixFockHilbert m n) (α : Fin m) :
    fockMatrixRightCreation m n j f (α, []) = 0 :=
  (rightCreationFun_range j f).2 (α, []) (by rintro ⟨w', hw'⟩; simp at hw')

private lemma fockMatrixRightCreation_apply_of_not_concat {m n : ℕ} (j : Fin n)
    (f : MatrixFockHilbert m n) (α : Fin m) (w : List (Fin n))
    (hw : ¬ ∃ w', w = w' ++ [j]) :
    fockMatrixRightCreation m n j f (α, w) = 0 := by
  classical
  rw [fockMatrixRightCreation_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hw]

/-- `fockMatrixRightCreation` is an exact isometry (`‖Rⱼ f‖ = ‖f‖`). -/
theorem fockMatrixRightCreation_norm (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n) :
    ‖fockMatrixRightCreation m n j f‖ = ‖f‖ := (fockMatrixRightCreationLI m n j).norm_map f

/-- Bounded right annihilation operator `Rⱼ*` on `MatrixFockHilbert m n`, stripping trailing `j`. -/
noncomputable def fockMatrixRightAnnihilation (m n : ℕ) (j : Fin n) :
    MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f ∘ (fun x : Fin m × List (Fin n) ↦ (x.1, x.2 ++ [j])),
          memℓp_of_pullback_shift (rightConcat_injective m n j) f⟩
      map_add' := fun f g ↦ by
        ext ⟨α, w⟩
        change (f + g) (α, w ++ [j]) = f (α, w ++ [j]) + g (α, w ++ [j])
        simp
      map_smul' := fun c f ↦ by
        ext ⟨α, w⟩
        change (c • f) (α, w ++ [j]) = c * f (α, w ++ [j])
        simp }
    1 (fun f ↦ norm_le_of_pullback_shift (rightConcat_injective m n j) f)

/-- Coordinate evaluation of `fockMatrixRightAnnihilation`. -/
@[simp, grind =]
theorem fockMatrixRightAnnihilation_apply (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n)
    (α : Fin m) (w : List (Fin n)) :
    fockMatrixRightAnnihilation m n j f (α, w) = f (α, w ++ [j]) := by rfl

/-- Definitional function unfolding of `fockMatrixRightAnnihilation`. -/
theorem fockMatrixRightAnnihilation_def (m n : ℕ) (j : Fin n) (f : MatrixFockHilbert m n) :
    ⇑(fockMatrixRightAnnihilation m n j f) = fun x ↦ f (x.1, x.2 ++ [j]) := by rfl

/-- `fockMatrixRightAnnihilation` is the Hilbert-space adjoint of `fockMatrixRightCreation`. -/
theorem fockMatrixRightCreation_adjoint (m n : ℕ) (j : Fin n) :
    (fockMatrixRightCreation m n j).adjoint = fockMatrixRightAnnihilation m n j := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (fockMatrixRightAnnihilation m n j)
    (fockMatrixRightCreation m n j)).2 fun g f ↦ ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have htsum := (rightConcat_injective m n j).tsum_eq
    (f := fun x : Fin m × List (Fin n) ↦ ⟪g x, fockMatrixRightCreation m n j f x⟫_ℂ)
    fun ⟨α, w⟩ hx ↦ by
    by_contra hnot
    have h0 : fockMatrixRightCreation m n j f (α, w) = 0 :=
      (rightCreationFun_range j f).2 (α, w) hnot
    rw [Function.mem_support, h0, inner_zero_right] at hx
    exact hx rfl
  simp only [fockMatrixRightAnnihilation_def] at htsum ⊢
  simp only [fockMatrixRightCreation_apply_concat] at htsum
  exact htsum

/-- Right annihilation annihilates vacuum vectors: `Rⱼ* (V₀ u) = 0`. -/
@[simp]
theorem fockMatrixRightCreation_adjoint_vacuumEmb (m n : ℕ) (j : Fin n)
    (u : EuclideanSpace ℂ (Fin m)) :
    (fockMatrixRightCreation m n j).adjoint (fockMatrixVacuumEmb m n u) = 0 := by
  rw [fockMatrixRightCreation_adjoint]; ext ⟨α, w⟩; simp

/-- Right annihilation composed with vacuum embedding vanishes: `Rⱼ* ∘L V₀ = 0`. -/
@[simp]
theorem fockMatrixRightCreation_adjoint_comp_vacuumEmb (m n : ℕ) (j : Fin n) :
    (fockMatrixRightCreation m n j).adjoint.comp (fockMatrixVacuumEmb m n) = 0 := by
  ext u ⟨α, w⟩; simp [fockMatrixRightCreation_adjoint]

/-- Vacuum adjoint composed with right creation vanishes: `V₀† ∘L Rⱼ = 0`. -/
@[simp]
theorem fockMatrixVacuumEmb_adjoint_comp_rightCreation (m n : ℕ) (j : Fin n) :
    (fockMatrixVacuumEmb m n).adjoint.comp (fockMatrixRightCreation m n j) = 0 := by
  ext f α; simp

/-- Left and right creation agree on the vacuum embedding: `Lⱼ ∘L V₀ = Rⱼ ∘L V₀`. -/
theorem fockMatrixLeftCreation_comp_vacuumEmb (m n : ℕ) (j : Fin n) :
    (fockMatrixLeftCreation m n j).comp (fockMatrixVacuumEmb m n) =
      (fockMatrixRightCreation m n j).comp (fockMatrixVacuumEmb m n) := by
  classical
  ext u ⟨α, _ | ⟨k, _ | ⟨r, w''⟩⟩⟩
  · simp
  · by_cases hkj : k = j
    · subst hkj
      simpa using (fockMatrixRightCreation_apply_concat m n k (fockMatrixVacuumEmb m n u) α []).symm
    · have hnot : ¬ ∃ w', [k] = w' ++ [j] := by rintro ⟨_ | ⟨a, t⟩, hw'⟩ <;> simp_all
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        fockMatrixLeftCreation_apply,
        fockMatrixRightCreation_apply_of_not_concat j (fockMatrixVacuumEmb m n u) α [k] hnot]
      simp [hkj]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fockMatrixLeftCreation_apply, fockMatrixRightCreation_apply]
    simp

/-- Left creation and right creation commute: `Lᵢ ∘L Rⱼ = Rⱼ ∘L Lᵢ`. -/
theorem fockMatrixLeftCreation_comp_rightCreation (m n : ℕ) (i j : Fin n) :
    (fockMatrixLeftCreation m n i).comp (fockMatrixRightCreation m n j) =
      (fockMatrixRightCreation m n j).comp (fockMatrixLeftCreation m n i) := by
  ext f ⟨α, w⟩
  rcases w with _ | ⟨k, u⟩
  · simp
  · induction u using List.reverseRecOn with
    | nil =>
      by_cases hkj : k = j
      · subst hkj
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          show ([k] : List (Fin n)) = [] ++ [k] from rfl,
          fockMatrixRightCreation_apply_concat m n k (fockMatrixLeftCreation m n i f) α [],
          fockMatrixLeftCreation_apply]
        simp
      · have hnot : ¬ ∃ w', [k] = w' ++ [j] := by rintro ⟨_ | ⟨a, t⟩, hw'⟩ <;> simp_all
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          fockMatrixLeftCreation_apply,
          fockMatrixRightCreation_apply_of_not_concat j (fockMatrixLeftCreation m n i f) α
            [k] hnot]
        simp [fockMatrixRightCreation_apply_nil]
    | append_singleton u₀ r _ =>
      have hcons : k :: (u₀ ++ [r]) = (k :: u₀) ++ [r] := rfl
      by_cases hrj : r = j
      · subst hrj
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          hcons,
          fockMatrixRightCreation_apply_concat m n r (fockMatrixLeftCreation m n i f) α (k :: u₀),
          fockMatrixLeftCreation_apply]
        simp
      · have h1 : ¬ ∃ w', u₀ ++ [r] = w' ++ [j] := fun ⟨_, hw'⟩ ↦
          hrj (concat_singleton_inj_right hw')
        have h2 : ¬ ∃ w', (k :: u₀) ++ [r] = w' ++ [j] := fun ⟨_, hw'⟩ ↦
          hrj (concat_singleton_inj_right hw')
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          hcons,
          fockMatrixRightCreation_apply_of_not_concat j (fockMatrixLeftCreation m n i f) α
            ((k :: u₀) ++ [r]) h2,
          fockMatrixLeftCreation_apply]
        simp [fockMatrixRightCreation_apply_of_not_concat j f α (u₀ ++ [r]) h1]

/-- Commutator between left annihilation and right creation:
`Lᵢ* ∘L Rⱼ = Rⱼ ∘L Lᵢ* + δ_{i,j} V₀ ∘L V₀†`. -/
theorem fockMatrixLeftAnnihilation_comp_rightCreation (m n : ℕ) (i j : Fin n) :
    (fockMatrixLeftAnnihilation m n i).comp (fockMatrixRightCreation m n j) =
      (fockMatrixRightCreation m n j).comp (fockMatrixLeftAnnihilation m n i) +
        if i = j then (fockMatrixVacuumEmb m n).comp (fockMatrixVacuumEmb m n).adjoint else 0 := by
  ext f ⟨α, w⟩
  rw [add_apply, lp.coeFn_add, Pi.add_apply]
  induction w using List.reverseRecOn with
  | nil =>
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fockMatrixLeftAnnihilation_apply, fockMatrixRightCreation_apply_nil]
    by_cases hij : i = j
    · subst hij
      rw [show ([i] : List (Fin n)) = [] ++ [i] from rfl,
        fockMatrixRightCreation_apply_concat m n i f α []]
      simp
    · have h1 : ¬ ∃ w', [i] = w' ++ [j] := by rintro ⟨_ | ⟨a, t⟩, hw'⟩ <;> simp_all
      rw [fockMatrixRightCreation_apply_of_not_concat j f α [i] h1]
      simp [hij]
  | append_singleton w₀ k _ =>
    have hcons : i :: (w₀ ++ [k]) = (i :: w₀) ++ [k] := rfl
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fockMatrixLeftAnnihilation_apply, hcons]
    by_cases hkj : k = j
    · subst hkj
      rw [fockMatrixRightCreation_apply_concat m n k f α (i :: w₀),
        fockMatrixRightCreation_apply_concat m n k (fockMatrixLeftAnnihilation m n i f) α w₀,
        fockMatrixLeftAnnihilation_apply]
      by_cases hij : i = k <;> simp [hij]
    · have h1 : ¬ ∃ w', (i :: w₀) ++ [k] = w' ++ [j] := fun ⟨_, hw'⟩ ↦
        hkj (concat_singleton_inj_right hw')
      have h2 : ¬ ∃ w', w₀ ++ [k] = w' ++ [j] := fun ⟨_, hw'⟩ ↦
        hkj (concat_singleton_inj_right hw')
      rw [fockMatrixRightCreation_apply_of_not_concat j f α ((i :: w₀) ++ [k]) h1,
        fockMatrixRightCreation_apply_of_not_concat j (fockMatrixLeftAnnihilation m n i f) α
          (w₀ ++ [k]) h2]
      by_cases hij : i = j <;> simp [hij]

/-- Vacuum expectation identity `V₀† ∘L Lⱼ* = V₀† ∘L Rⱼ*`. -/
theorem fockMatrixVacuumEmb_adjoint_comp_leftAnnihilation (m n : ℕ) (j : Fin n) :
    (fockMatrixVacuumEmb m n).adjoint.comp (fockMatrixLeftAnnihilation m n j) =
      (fockMatrixVacuumEmb m n).adjoint.comp (fockMatrixRightCreation m n j).adjoint := by
  rw [fockMatrixRightCreation_adjoint]; ext f α; simp

/-! ### Left matrix action on `MatrixFockHilbert` -/

private def matrixMulFun {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin m × List (Fin n) → ℂ) : Fin m × List (Fin n) → ℂ :=
  fun (α, w) ↦ ∑ β : Fin m, A α β * f (β, w)

private lemma matrixMulFun_sum_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (f : MatrixFockHilbert m n) (s : Finset (Fin m × List (Fin n))) :
    ∑ x ∈ s, ‖matrixMulFun A f x‖ ^ 2 ≤
      (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2) * ‖f‖ ^ 2 := by
  let t : Finset (List (Fin n)) := s.image Prod.snd
  have hsub : s ⊆ (Finset.univ : Finset (Fin m)) ×ˢ t := fun x hx ↦
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩
  have hfib : ∀ w : List (Fin n), ∑ α : Fin m, ‖matrixMulFun A f (α, w)‖ ^ 2 ≤
      (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2) * ∑ β : Fin m, ‖f (β, w)‖ ^ 2 := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun α _ ↦ ?_
    calc ‖∑ β : Fin m, A α β * f (β, w)‖ ^ 2
        ≤ (∑ β : Fin m, ‖A α β * f (β, w)‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2
            (norm_sum_le _ _)
      _ = (∑ β : Fin m, ‖A α β‖ * ‖f (β, w)‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ β : Fin m, ‖A α β‖ ^ 2) * ∑ β : Fin m, ‖f (β, w)‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun β ↦ ‖A α β‖) (fun β ↦ ‖f (β, w)‖)
  calc ∑ x ∈ s, ‖matrixMulFun A f x‖ ^ 2
      ≤ ∑ x ∈ (Finset.univ : Finset (Fin m)) ×ˢ t, ‖matrixMulFun A f x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ = ∑ w ∈ t, ∑ α : Fin m, ‖matrixMulFun A f (α, w)‖ ^ 2 := by rw [Finset.sum_product_right]
    _ ≤ ∑ w ∈ t, (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2) * ∑ β : Fin m, ‖f (β, w)‖ ^ 2 :=
        Finset.sum_le_sum fun w _ ↦ hfib w
    _ = (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2) *
          ∑ x ∈ (Finset.univ : Finset (Fin m)) ×ˢ t, ‖f x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product_right]
    _ ≤ (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2) * ‖f‖ ^ 2 := by
        gcongr
        have h := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
          ((Finset.univ : Finset (Fin m)) ×ˢ t)
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma memℓp_matrixMulFun {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (f : MatrixFockHilbert m n) : Memℓp (matrixMulFun A f) 2 := by
  refine memℓp_gen' (C := (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2) * ‖f‖ ^ 2) fun s ↦ ?_
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using matrixMulFun_sum_sq_le A f s

/-- Left matrix multiplication operator `A ⊗ 1` on `MatrixFockHilbert m n`. -/
noncomputable def fockMatrixMul {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    MatrixFockHilbert m n →L[ℂ] MatrixFockHilbert m n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨matrixMulFun A f, memℓp_matrixMulFun A f⟩
      map_add' := fun f g ↦ by
        ext ⟨α, w⟩
        change matrixMulFun A (f + g) (α, w) = matrixMulFun A f (α, w) + matrixMulFun A g (α, w)
        simp [matrixMulFun, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext ⟨α, w⟩
        change matrixMulFun A (c • f) (α, w) = c * matrixMulFun A f (α, w)
        simp [matrixMulFun, mul_left_comm, Finset.mul_sum] }
    (Real.sqrt (∑ α : Fin m, ∑ β : Fin m, ‖A α β‖ ^ 2))
    (fun f ↦ by
      refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      change ∑ x ∈ s, ‖matrixMulFun A f x‖ ^ 2 ≤ _
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)]
      exact matrixMulFun_sum_sq_le A f s)

/-- Coordinate evaluation of `fockMatrixMul`. -/
@[simp, grind =]
theorem fockMatrixMul_apply {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (f : MatrixFockHilbert m n) (α : Fin m) (w : List (Fin n)) :
    fockMatrixMul n A f (α, w) = ∑ β : Fin m, A α β * f (β, w) := by rfl

/-- Definitional function unfolding of `fockMatrixMul`. -/
theorem fockMatrixMul_def {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (f : MatrixFockHilbert m n) :
    ⇑(fockMatrixMul n A f) = fun x ↦ ∑ β : Fin m, A x.1 β * f (β, x.2) := by rfl

/-- `fockMatrixMul n 0 = 0`. -/
@[simp, grind =]
theorem fockMatrixMul_zero {m : ℕ} (n : ℕ) : fockMatrixMul (m := m) n 0 = 0 := by
  ext f ⟨α, w⟩; simp

/-- `fockMatrixMul n 1 = id`. -/
@[simp, grind =]
theorem fockMatrixMul_one {m : ℕ} (n : ℕ) :
    fockMatrixMul (m := m) n 1 = ContinuousLinearMap.id ℂ (MatrixFockHilbert m n) := by
  ext f ⟨α, w⟩; simp [Matrix.one_apply]

/-- Additivity of `fockMatrixMul`. -/
theorem fockMatrixMul_add {m : ℕ} (n : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixMul n (A + B) = fockMatrixMul n A + fockMatrixMul n B := by
  ext f ⟨α, w⟩; simp [add_mul, Finset.sum_add_distrib]

/-- Negation of `fockMatrixMul`. -/
theorem fockMatrixMul_neg {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixMul n (-A) = -fockMatrixMul n A := by ext f ⟨α, w⟩; simp

/-- Subtraction of `fockMatrixMul`. -/
theorem fockMatrixMul_sub {m : ℕ} (n : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixMul n (A - B) = fockMatrixMul n A - fockMatrixMul n B := by
  ext f ⟨α, w⟩; simp [sub_mul, Finset.sum_sub_distrib]

/-- Scalar multiplication of `fockMatrixMul`. -/
theorem fockMatrixMul_smul {m : ℕ} (n : ℕ) (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixMul n (c • A) = c • fockMatrixMul n A := by
  ext f ⟨α, w⟩; simp [mul_assoc, Finset.mul_sum]

/-- `fockMatrixMul n (c • 1) = c • id`. -/
@[simp]
theorem fockMatrixMul_smul_one {m : ℕ} (n : ℕ) (c : ℂ) :
    fockMatrixMul (m := m) n (c • 1) = c • ContinuousLinearMap.id ℂ (MatrixFockHilbert m n) := by
  rw [fockMatrixMul_smul, fockMatrixMul_one]

/-- Multiplicativity of `fockMatrixMul`. -/
theorem fockMatrixMul_mul {m : ℕ} (n : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixMul n (A * B) = (fockMatrixMul n A).comp (fockMatrixMul n B) := by
  ext f ⟨α, w⟩
  simp only [fockMatrixMul_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_comm (f := fun k j ↦ A α k * (B k j * f (j, w)))).symm

/-- Sum of `fockMatrixMul`. -/
theorem fockMatrixMul_sum {m : ℕ} (n : ℕ) {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) :
    fockMatrixMul n (∑ i ∈ s, A i) = ∑ i ∈ s, fockMatrixMul n (A i) := by
  ext f ⟨α, w⟩
  rw [fockMatrixMul_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [fockMatrixMul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm (f := fun β i ↦ A i α β * f (β, w))

private lemma summable_fiber_inner {m n : ℕ} (f g : MatrixFockHilbert m n) (β α : Fin m) :
    Summable (fun w : List (Fin n) ↦ ⟪f (β, w), g (α, w)⟫_ℂ) := by
  refine Summable.of_norm_bounded
    ((summable_sq_matrixFock f).prod_factor β |>.add ((summable_sq_matrixFock g).prod_factor α))
    fun w ↦ ?_
  calc ‖⟪f (β, w), g (α, w)⟫_ℂ‖ ≤ ‖f (β, w)‖ * ‖g (α, w)‖ := norm_inner_le_norm _ _
    _ ≤ ‖f (β, w)‖ ^ 2 + ‖g (α, w)‖ ^ 2 := by nlinarith [sq_nonneg (‖f (β, w)‖ - ‖g (α, w)‖)]

/-- Hilbert-space adjoint of `fockMatrixMul n A` is `fockMatrixMul n Aᴴ`. -/
theorem fockMatrixMul_adjoint {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    (fockMatrixMul n A).adjoint = fockMatrixMul n Aᴴ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (fockMatrixMul n Aᴴ)
    (fockMatrixMul n A)).2 fun g f ↦ ?_
  have hS1 : Summable (fun x : Fin m × List (Fin n) ↦ ⟪fockMatrixMul n Aᴴ g x, f x⟫_ℂ) :=
    lp.summable_inner (fockMatrixMul n Aᴴ g) f
  have hS2 : Summable (fun x : Fin m × List (Fin n) ↦ ⟪g x, fockMatrixMul n A f x⟫_ℂ) :=
    lp.summable_inner g (fockMatrixMul n A f)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    hS1.tsum_prod' (fun β ↦ hS1.prod_factor β),
    hS2.tsum_prod' (fun α ↦ hS2.prod_factor α),
    tsum_fintype
      (f := fun β : Fin m ↦ ∑' w : List (Fin n), ⟪fockMatrixMul n Aᴴ g (β, w), f (β, w)⟫_ℂ),
    tsum_fintype
      (f := fun α : Fin m ↦ ∑' w : List (Fin n), ⟪g (α, w), fockMatrixMul n A f (α, w)⟫_ℂ)]
  have hL : ∑ β : Fin m, ∑' w : List (Fin n), ⟪fockMatrixMul n Aᴴ g (β, w), f (β, w)⟫_ℂ =
      ∑ β : Fin m, ∑ α : Fin m,
        A α β * ∑' w : List (Fin n), ⟪g (α, w), f (β, w)⟫_ℂ := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have h1 : (fun w : List (Fin n) ↦ ⟪fockMatrixMul n Aᴴ g (β, w), f (β, w)⟫_ℂ) =
        fun w : List (Fin n) ↦ ∑ α : Fin m, A α β * ⟪g (α, w), f (β, w)⟫_ℂ := by
      ext w; simp [Finset.mul_sum, mul_left_comm]
    rw [h1, Summable.tsum_finsetSum fun α _ ↦ (summable_fiber_inner g f α β).mul_left _]
    exact Finset.sum_congr rfl fun α _ ↦ (summable_fiber_inner g f α β).tsum_mul_left _
  have hR : ∑ α : Fin m, ∑' w : List (Fin n), ⟪g (α, w), fockMatrixMul n A f (α, w)⟫_ℂ =
      ∑ α : Fin m, ∑ β : Fin m,
        A α β * ∑' w : List (Fin n), ⟪g (α, w), f (β, w)⟫_ℂ := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h1 : (fun w : List (Fin n) ↦ ⟪g (α, w), fockMatrixMul n A f (α, w)⟫_ℂ) =
        fun w : List (Fin n) ↦ ∑ β : Fin m, A α β * ⟪g (α, w), f (β, w)⟫_ℂ := by
      ext w; simp [Finset.sum_mul, mul_assoc]
    rw [h1, Summable.tsum_finsetSum fun β _ ↦ (summable_fiber_inner g f α β).mul_left _]
    exact Finset.sum_congr rfl fun β _ ↦ (summable_fiber_inner g f α β).tsum_mul_left _
  rw [hL, hR]
  exact Finset.sum_comm (f := fun β α ↦ A α β * ∑' w : List (Fin n), ⟪g (α, w), f (β, w)⟫_ℂ)

/-- `fockMatrixMul n A` commutes with left creation `Lⱼ`. -/
theorem fockMatrixMul_comm_leftCreation {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin n) :
    (fockMatrixMul n A).comp (fockMatrixLeftCreation m n j) =
      (fockMatrixLeftCreation m n j).comp (fockMatrixMul n A) := by
  ext f ⟨α, _ | ⟨k, w'⟩⟩ <;> simp

/-- `fockMatrixMul n A` commutes with left annihilation `Lⱼ*`. -/
theorem fockMatrixMul_comm_leftAnnihilation {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin n) :
    (fockMatrixMul n A).comp (fockMatrixLeftAnnihilation m n j) =
      (fockMatrixLeftAnnihilation m n j).comp (fockMatrixMul n A) := by
  ext f ⟨α, w⟩; simp

/-- `fockMatrixMul n A` commutes with right creation `Rⱼ`. -/
theorem fockMatrixMul_comm_rightCreation {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin n) :
    (fockMatrixMul n A).comp (fockMatrixRightCreation m n j) =
      (fockMatrixRightCreation m n j).comp (fockMatrixMul n A) := by
  classical
  ext f ⟨α, w⟩
  by_cases hw : ∃ w', w = w' ++ [j] <;> simp [fockMatrixRightCreation_apply, hw]

/-- Intertwining of `fockMatrixMul` with the vacuum embedding `V₀`. -/
theorem fockMatrixMul_comp_vacuumEmb {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    (fockMatrixMul n A).comp (fockMatrixVacuumEmb m n) =
      (fockMatrixVacuumEmb m n).comp (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := by
  ext u ⟨α, _ | ⟨k, w'⟩⟩ <;> simp [Matrix.mulVec, dotProduct]

/-- Positivity of `fockMatrixMul`: if `A.PosSemidef`, then `0 ≤ re ⟪f, (A ⊗ 1) f⟫` for all `f`. -/
theorem fockMatrixMul_posSemidef {m : ℕ} (n : ℕ) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (f : MatrixFockHilbert m n) :
    0 ≤ Complex.re ⟪f, fockMatrixMul n A f⟫_ℂ := by
  let S : Matrix (Fin m) (Fin m) ℂ := CFC.sqrt A
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
  have hfac : Sᴴ * S = A := by rw [hS_herm.eq]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hop : fockMatrixMul n A = (fockMatrixMul n S).adjoint.comp (fockMatrixMul n S) := by
    rw [← hfac, fockMatrixMul_mul, fockMatrixMul_adjoint]
  rw [hop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_cast; exact sq_nonneg _

/-- Upper quadratic-form bound for `fockMatrixMul` by `maxEigenvalue`. -/
theorem re_inner_fockMatrixMul_le_maxEigenvalue {m : ℕ} [NeZero m] (n : ℕ)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (f : MatrixFockHilbert m n) :
    Complex.re ⟪f, fockMatrixMul n A f⟫_ℂ ≤ hA.maxEigenvalue * ‖f‖ ^ 2 := by
  let B : Matrix (Fin m) (Fin m) ℂ := (hA.maxEigenvalue : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - A
  have hB_herm : B.IsHermitian :=
    (by simp [Matrix.IsHermitian] :
      ((hA.maxEigenvalue : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian).sub hA
  have hB_psd : B.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hB_herm, fun x ↦ ?_⟩
    let u : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x
    have hquad := hA.re_inner_le_maxEigenvalue_mul_norm_sq u
    have hinner_u : ⟪u, A.toEuclideanLin u⟫_ℂ = star x ⬝ᵥ A *ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    have hnorm_u : ‖u‖ ^ 2 = RCLike.re (star x ⬝ᵥ x) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, RCLike.norm_sq_eq_def, dotProduct, mul_comm]
    have hdot_B : star x ⬝ᵥ B *ᵥ x =
        (hA.maxEigenvalue : ℂ) * (star x ⬝ᵥ x) - star x ⬝ᵥ A *ᵥ x := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    have him : (star x ⬝ᵥ B *ᵥ x).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      change star (star x ⬝ᵥ B *ᵥ x) = star x ⬝ᵥ B *ᵥ x
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Matrix.mulVec,
        Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j ↦ x i * (star (B i j) * star (x j)))]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hBij : star (B j i) = B i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB_herm.eq i) j
      rw [hBij]; ring
    rw [hinner_u, hnorm_u] at hquad
    simp only [RCLike.re_to_complex] at hquad
    rw [Complex.le_def, Complex.zero_re, Complex.zero_im, hdot_B, Complex.sub_re]
    refine ⟨?_, ?_⟩
    · have hre1 : Complex.re ((hA.maxEigenvalue : ℂ) * (star x ⬝ᵥ x)) =
          hA.maxEigenvalue * Complex.re (star x ⬝ᵥ x) := by
        simp [Complex.mul_re]
      rw [hre1]
      linarith
    · have him0 : (star x ⬝ᵥ B *ᵥ x).im = 0 := by linarith
      rw [hdot_B, Complex.sub_im] at him0
      exact him0.symm
  have hnonneg := fockMatrixMul_posSemidef n hB_psd f
  change 0 ≤ Complex.re ⟪f, fockMatrixMul n ((hA.maxEigenvalue : ℂ) • 1 - A) f⟫_ℂ at hnonneg
  rw [fockMatrixMul_sub, fockMatrixMul_smul_one, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.sub_re] at hnonneg
  have hre : Complex.re ((hA.maxEigenvalue : ℂ) * (RCLike.ofReal ‖f‖ : ℂ) ^ 2) =
      hA.maxEigenvalue * ‖f‖ ^ 2 := by
    simp [Complex.mul_re, sq]
  rw [hre] at hnonneg
  linarith

end ProbabilityTheory
