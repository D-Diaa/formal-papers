/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.BigradedCoord
public import PaperLib.Analysis.ExtensibleCurrent.HalfSpaceDbar

import PaperLib.Analysis.ExtensibleCurrent.CoordDbarSolver
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Extensible Dolbeault Cohomology and Half-Space `∂̄`- and `∂`-Resolutions

This module defines `∂̄`-closed and `∂`-closed complex currents, constructs the extensible Dolbeault
cohomology `\check{H}^{p, q}(Ω)` on an open subset `Ω ⊆ EuclideanSpace ℂ (Fin n)`, proves vanishing
of `\check{H}^{p, q}(Ω)` on the complex upper half-space `Ω = Complex.complexUpperHalfSpace n hn`
for all `0 ≤ p ≤ n` and `1 ≤ q ≤ n` (together with the conjugate `∂`-resolution for `1 ≤ p ≤ n`,
`0 ≤ q ≤ n`), and records both the sharp `q = 0` non-vanishing witness and negative closedness
witnesses.

## Main declarations

* **Closed currents and extensible Dolbeault cohomology**: `Distribution.IsDbarClosedCurrentDim`,
  `Distribution.IsDelClosedCurrentDim`, `Distribution.exists_not_isDbarClosedCurrentDim`,
  `Distribution.exists_not_isDelClosedCurrentDim`, `Distribution.extensibleDbarClosedSubmodule`,
  `Distribution.extensibleDbarExactSubmodule`,
  `Distribution.extensibleDbarExactSubmodule_le_closed`,
  `Distribution.ExtensibleDolbeaultCohomology`,
  `Distribution.subsingleton_extensibleDolbeaultCohomology_iff`.
* **Half-space extensible `∂̄`- and `∂`-resolutions**:
  `Distribution.exists_extensible_currentDbarCLM_eq_halfSpace`,
  `Distribution.exists_extensible_currentDelCLM_eq_halfSpace`,
  `Distribution.subsingleton_extensibleDolbeaultCohomology_halfSpace`.
* **Sharpness at `q = 0`**:
  `Distribution.exists_nonzero_dbarClosed_extensible_bidegree_zero_halfSpace`,
  `Distribution.nontrivial_extensibleDolbeaultCohomology_zero_halfSpace`.
-/

public section

open Complex Filter Finset MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Distribution

/-! ### Extensible Dolbeault Cohomology -/

section ExtensibleDolbeaultCohomology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A complex current `T` of dimension `r` on `Ω` is **`∂̄`-closed** if `currentDbarCLM Ω r' T = 0`
when `r = r' + 1` (and automatically `∂̄`-closed when `r = 0`). -/
def IsDbarClosedCurrentDim {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω r) : Prop :=
  match r with
  | 0 => True
  | r' + 1 => currentDbarCLM Ω r' T = 0

/-- Explicit unfolding of `Distribution.IsDbarClosedCurrentDim`. -/
theorem isDbarClosedCurrentDim_def {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω r) :
    IsDbarClosedCurrentDim T =
      (match r with | 0 => True | r' + 1 => currentDbarCLM Ω r' T = 0) := by rfl

@[simp]
theorem isDbarClosedCurrentDim_zero {Ω : Opens V} (T : CurrentDim Ω 0) :
    IsDbarClosedCurrentDim T := trivial

@[simp, grind =]
theorem isDbarClosedCurrentDim_succ {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω (r + 1)) :
    IsDbarClosedCurrentDim T ↔ currentDbarCLM Ω r T = 0 := Iff.rfl

/-- The zero current is `∂̄`-closed in every dimension. -/
theorem isDbarClosedCurrentDim_zero_current {Ω : Opens V} {r : ℕ} :
    IsDbarClosedCurrentDim (0 : CurrentDim Ω r) := by
  cases r with | zero => trivial | succ r' => exact map_zero (currentDbarCLM Ω r')

/-- Sum of two `∂̄`-closed currents is `∂̄`-closed. -/
theorem IsDbarClosedCurrentDim.add {Ω : Opens V} {r : ℕ} {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsDbarClosedCurrentDim T₁) (h₂ : IsDbarClosedCurrentDim T₂) :
    IsDbarClosedCurrentDim (T₁ + T₂) := by
  cases r with
  | zero => trivial
  | succ r' => change currentDbarCLM Ω r' (T₁ + T₂) = 0; rw [map_add, h₁, h₂, add_zero]

/-- Complex scalar multiple of a `∂̄`-closed current is `∂̄`-closed. -/
theorem IsDbarClosedCurrentDim.smul {Ω : Opens V} {r : ℕ} (c : ℂ) {T : CurrentDim Ω r}
    (h : IsDbarClosedCurrentDim T) : IsDbarClosedCurrentDim (c • T) := by
  cases r with
  | zero => trivial
  | succ r' => change currentDbarCLM Ω r' (c • T) = 0; rw [map_smul, h, smul_zero]

/-- Every `∂̄`-exact current `∂̄ T` is `∂̄`-closed. -/
theorem isDbarClosedCurrentDim_currentDbarCLM {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω (r + 1)) :
    IsDbarClosedCurrentDim (currentDbarCLM Ω r T) := by
  cases r with | zero => trivial | succ r' => exact currentDbarCLM_currentDbarCLM Ω r' T

/-- A complex current `T` of dimension `r` on `Ω` is **`∂`-closed** if `currentDelCLM Ω r' T = 0`
when `r = r' + 1` (and automatically `∂`-closed when `r = 0`). -/
def IsDelClosedCurrentDim {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω r) : Prop :=
  match r with
  | 0 => True
  | r' + 1 => currentDelCLM Ω r' T = 0

/-- Explicit unfolding of `Distribution.IsDelClosedCurrentDim`. -/
theorem isDelClosedCurrentDim_def {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω r) :
    IsDelClosedCurrentDim T =
      (match r with | 0 => True | r' + 1 => currentDelCLM Ω r' T = 0) := by rfl

@[simp]
theorem isDelClosedCurrentDim_zero {Ω : Opens V} (T : CurrentDim Ω 0) :
    IsDelClosedCurrentDim T := trivial

@[simp, grind =]
theorem isDelClosedCurrentDim_succ {Ω : Opens V} {r : ℕ} (T : CurrentDim Ω (r + 1)) :
    IsDelClosedCurrentDim T ↔ currentDelCLM Ω r T = 0 := Iff.rfl

/-- The zero current is `∂`-closed in every dimension. -/
theorem isDelClosedCurrentDim_zero_current {Ω : Opens V} {r : ℕ} :
    IsDelClosedCurrentDim (0 : CurrentDim Ω r) := by
  cases r with | zero => trivial | succ r' => exact map_zero (currentDelCLM Ω r')

/-- Sum of two `∂`-closed currents is `∂`-closed. -/
theorem IsDelClosedCurrentDim.add {Ω : Opens V} {r : ℕ} {T₁ T₂ : CurrentDim Ω r}
    (h₁ : IsDelClosedCurrentDim T₁) (h₂ : IsDelClosedCurrentDim T₂) :
    IsDelClosedCurrentDim (T₁ + T₂) := by
  cases r with
  | zero => trivial
  | succ r' => change currentDelCLM Ω r' (T₁ + T₂) = 0; rw [map_add, h₁, h₂, add_zero]

/-- Complex scalar multiple of a `∂`-closed current is `∂`-closed. -/
theorem IsDelClosedCurrentDim.smul {Ω : Opens V} {r : ℕ} (c : ℂ) {T : CurrentDim Ω r}
    (h : IsDelClosedCurrentDim T) : IsDelClosedCurrentDim (c • T) := by
  cases r with
  | zero => trivial
  | succ r' => change currentDelCLM Ω r' (c • T) = 0; rw [map_smul, h, smul_zero]

/-- Complex conjugation maps `∂`-closed currents to `∂̄`-closed currents. -/
theorem IsDelClosedCurrentDim.currentConjMap {Ω : Opens V} {r : ℕ} {T : CurrentDim Ω r}
    (h : IsDelClosedCurrentDim T) :
    IsDbarClosedCurrentDim (Distribution.currentConjMap Ω r T) := by
  cases r with
  | zero => trivial
  | succ r' =>
    change currentDbarCLM Ω r' (Distribution.currentConjMap Ω (r' + 1) T) = 0
    rw [← currentConjMap_currentDelCLM, h]; ext η; simp

/-- Negative non-tautology witness for `Distribution.IsDbarClosedCurrentDim`: on
`EuclideanSpace ℂ (Fin 1)`, the Dirac `(1, 1)`-bidimension current at the origin is not
`∂̄`-closed. -/
theorem exists_not_isDbarClosedCurrentDim :
    ∃ T : CurrentDim (⊤ : Opens (EuclideanSpace ℂ (Fin 1))) 2, ¬ IsDbarClosedCurrentDim T := by
  classical
  let E := EuclideanSpace ℂ (Fin 1)
  let Ω : Opens E := ⊤
  let δ₀ : 𝓓(Ω, ℂ) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ (0 : E)).comp
      (TestFunction.toBoundedContinuousFunctionCLM ℂ)
  let T : CurrentDim Ω (1 + 1) := currentOfBidegreeCoords Ω (fun _ _ ↦ δ₀)
  refine ⟨T, fun hCl ↦ ?_⟩
  have hT_bi : IsCurrentBidim Ω (1 + 1) 1 1 T := isCurrentBidim_currentOfBidegreeCoords Ω _
  let I : Fin 1 ↪o Fin 1 := RelEmbedding.refl (· ≤ ·)
  let J : Fin 0 ↪o Fin 1 := removeOrderEmb I 0
  let ρ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let conjCoord : E →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin 1)).restrictScalars ℝ)
  let φ : 𝓓(Ω, ℂ) :=
    ⟨fun z ↦ (ρ z : ℂ) * conjCoord z,
      (Complex.ofRealCLM.contDiff.comp ρ.contDiff).mul conjCoord.contDiff,
      (ρ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right,
      Set.subset_univ _⟩
  have hφ_ev : (φ : E → ℂ) =ᶠ[𝓝 (0 : E)] fun z ↦ conjCoord z := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    have h1 : ρ z = 1 := ρ.one_of_mem_closedBall hz
    change (ρ z : ℂ) * conjCoord z = conjCoord z
    rw [h1, Complex.ofReal_one, one_mul]
  have hdbar_φ :
      TauCeti.conjWirtingerDeriv (φ : E → ℂ) (0 : E) (EuclideanSpace.single 0 (1 : ℂ)) = 1 := by
    rw [hφ_ev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply, conjCoord.fderiv]
    have hv1 : conjCoord (EuclideanSpace.single 0 (1 : ℂ)) = 1 := by
      change starRingEnd ℂ ((EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : E).ofLp 0) = 1
      simp
    have hvI : conjCoord (Complex.I • EuclideanSpace.single 0 (1 : ℂ)) = -Complex.I := by
      have hsmul : Complex.I • (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) : E) =
          EuclideanSpace.single (0 : Fin 1) Complex.I := by
        ext i; fin_cases i; simp
      rw [hsmul]
      change starRingEnd ℂ ((EuclideanSpace.single (0 : Fin 1) Complex.I : E).ofLp 0) = -Complex.I
      simp
    rw [hv1, hvI]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hcoord0 : currentBidegreeCoordCLM Ω I J (currentDbarCLM Ω (1 + 0) T) φ = 0 := by
    rw [show currentDbarCLM Ω (1 + 0) T = 0 from hCl, map_zero, zero_apply]
  rw [currentBidegreeCoordCLM_currentDbarCLM hT_bi I J, smul_apply, smul_eq_mul] at hcoord0
  have hsum0 := (mul_eq_zero.mp hcoord0).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hK_uniq : ∀ K : Fin 1 ↪o Fin 1, K = I := fun K ↦ by
    ext x; fin_cases x
    have : K 0 = 0 := Subsingleton.elim _ _
    simp [I, this]
  simp only [FunLike.coe_sum, Finset.sum_apply] at hsum0
  rw [Finset.sum_eq_single I (fun K _ hKI ↦ absurd (hK_uniq K) hKI)
    (fun h ↦ absurd (Finset.mem_univ I) h),
    Finset.sum_eq_single (0 : Fin 1) (fun s _ hs ↦ absurd (Subsingleton.elim s 0) hs)
    (fun h ↦ absurd (Finset.mem_univ (0 : Fin 1)) h)] at hsum0
  simp only [J, ↓reduceIte, Fin.val_zero, pow_zero, one_smul,
    distConjWirtingerDeriv_apply] at hsum0
  rw [show currentBidegreeCoordCLM Ω I I T = δ₀ from
    currentBidegreeCoordCLM_currentOfBidegreeCoords Ω (fun _ _ ↦ δ₀) I I] at hsum0
  have heval : δ₀ (TestFunction.conjWirtingerDerivCLM Ω (EuclideanSpace.single (I 0) 1) φ) = 1 := by
    change TestFunction.conjWirtingerDerivCLM Ω (EuclideanSpace.single (I 0) 1) φ (0 : E) = 1
    rw [TestFunction.conjWirtingerDerivCLM_apply]
    simpa [I] using hdbar_φ
  rw [heval] at hsum0
  exact neg_ne_zero.mpr one_ne_zero hsum0

/-- Negative non-tautology witness for `Distribution.IsDelClosedCurrentDim`: on
`EuclideanSpace ℂ (Fin 1)`, there exists a `2`-current that is not `∂`-closed. -/
theorem exists_not_isDelClosedCurrentDim :
    ∃ T : CurrentDim (⊤ : Opens (EuclideanSpace ℂ (Fin 1))) 2, ¬ IsDelClosedCurrentDim T := by
  obtain ⟨T, hT⟩ := exists_not_isDbarClosedCurrentDim
  refine ⟨currentConjMap ⊤ 2 T, fun hDel ↦ hT ?_⟩
  simpa [currentConjMap_currentConjMap] using hDel.currentConjMap

/-- The `ℂ`-submodule of `∂̄`-closed extensible `(p, q)`-currents on
`Ω ⊆ EuclideanSpace ℂ (Fin n)`. -/
def extensibleDbarClosedSubmodule {n : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n))) (p q : ℕ) :
    Submodule ℂ (CurrentDim Ω (2 * n - (p + q))) where
  carrier := {T | IsExtensibleCurrent T ∧ IsCurrentBidegree p q T ∧ IsDbarClosedCurrentDim T}
  zero_mem' := ⟨isExtensibleCurrent_zero,
    (isCurrentBidegree_iff p q 0).mpr (isCurrentBidim_zero _ _ _ _),
    isDbarClosedCurrentDim_zero_current⟩
  add_mem' {T₁ T₂} h₁ h₂ := by
    refine ⟨h₁.1.add h₂.1, ?_, h₁.2.2.add h₂.2.2⟩
    rw [isCurrentBidegree_iff, isCurrentBidim_iff, map_add,
      (isCurrentBidim_iff _ _ _ _ T₁).mp ((isCurrentBidegree_iff p q T₁).mp h₁.2.1),
      (isCurrentBidim_iff _ _ _ _ T₂).mp ((isCurrentBidegree_iff p q T₂).mp h₂.2.1)]
  smul_mem' c {T} h := by
    refine ⟨h.1.smul c, ?_, h.2.2.smul c⟩
    rw [isCurrentBidegree_iff, isCurrentBidim_iff, map_smul,
      (isCurrentBidim_iff _ _ _ _ T).mp ((isCurrentBidegree_iff p q T).mp h.2.1)]

@[simp, grind =]
theorem mem_extensibleDbarClosedSubmodule_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    {p q : ℕ} {T : CurrentDim Ω (2 * n - (p + q))} :
    T ∈ extensibleDbarClosedSubmodule Ω p q ↔
      IsExtensibleCurrent T ∧ IsCurrentBidegree p q T ∧ IsDbarClosedCurrentDim T := by rfl

/-- The `ℂ`-submodule of `∂̄`-exact extensible `(p, q)`-currents on `Ω ⊆ EuclideanSpace ℂ (Fin n)`,
consisting of images `currentDbarCLM Ω (2 * n - (p + q)) S` of extensible currents `S` of pure
bidimension `(n - p, n - q + 1)`. -/
noncomputable def extensibleDbarExactSubmodule {n : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (p q : ℕ) : Submodule ℂ (CurrentDim Ω (2 * n - (p + q))) where
  carrier := {T | ∃ S : CurrentDim Ω (2 * n - (p + q) + 1),
    IsExtensibleCurrent S ∧ IsCurrentBidim Ω (2 * n - (p + q) + 1) (n - p) (n - q + 1) S ∧
      currentDbarCLM Ω (2 * n - (p + q)) S = T}
  zero_mem' := ⟨0, isExtensibleCurrent_zero, isCurrentBidim_zero _ _ _ _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨S₁, hE₁, hB₁, rfl⟩ ⟨S₂, hE₂, hB₂, rfl⟩
    refine ⟨S₁ + S₂, hE₁.add hE₂, ?_, map_add _ _ _⟩
    rw [isCurrentBidim_iff, map_add, (isCurrentBidim_iff _ _ _ _ S₁).mp hB₁,
      (isCurrentBidim_iff _ _ _ _ S₂).mp hB₂]
  smul_mem' c := by
    rintro _ ⟨S, hE, hB, rfl⟩
    refine ⟨c • S, hE.smul c, ?_, map_smul _ _ _⟩
    rw [isCurrentBidim_iff, map_smul, (isCurrentBidim_iff _ _ _ _ S).mp hB]

@[simp, grind =]
theorem mem_extensibleDbarExactSubmodule_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    {p q : ℕ} {T : CurrentDim Ω (2 * n - (p + q))} :
    T ∈ extensibleDbarExactSubmodule Ω p q ↔
      ∃ S : CurrentDim Ω (2 * n - (p + q) + 1),
        IsExtensibleCurrent S ∧ IsCurrentBidim Ω (2 * n - (p + q) + 1) (n - p) (n - q + 1) S ∧
          currentDbarCLM Ω (2 * n - (p + q)) S = T := by rfl

/-- For `p ≤ n` and `q ≤ n`, every `∂̄`-exact extensible `(p, q)`-current is `∂̄`-closed and of pure
bidegree `(p, q)`. -/
theorem extensibleDbarExactSubmodule_le_closed {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (Ω : Opens (EuclideanSpace ℂ (Fin n))) :
    extensibleDbarExactSubmodule Ω p q ≤ extensibleDbarClosedSubmodule Ω p q := by
  intro T hT
  obtain ⟨S, hE, hB, rfl⟩ := mem_extensibleDbarExactSubmodule_iff.mp hT
  refine ⟨hE.currentDbarCLM, ?_, isDbarClosedCurrentDim_currentDbarCLM S⟩
  rw [isCurrentBidegree_iff]
  have hgen : ∀ (r : ℕ) (h : (n - p) + (n - q) = r) (S : CurrentDim Ω (r + 1)),
      IsCurrentBidim Ω (r + 1) (n - p) (n - q + 1) S →
        IsCurrentBidim Ω r (n - p) (n - q) (currentDbarCLM Ω r S) := by
    intro r h S hB; subst h; exact hB.currentDbarCLM
  exact hgen (2 * n - (p + q)) (by omega) S hB

/-- The `(p, q)`-th **extensible Dolbeault cohomology** `\check{H}^{p, q}(Ω)` of an open set
`Ω ⊆ EuclideanSpace ℂ (Fin n)`, defined as the quotient of `∂̄`-closed extensible `(p, q)`-currents
by `∂̄`-exact extensible `(p, q)`-currents. -/
abbrev ExtensibleDolbeaultCohomology {n : ℕ} (Ω : Opens (EuclideanSpace ℂ (Fin n)))
    (p q : ℕ) : Type _ :=
  extensibleDbarClosedSubmodule Ω p q ⧸
    (extensibleDbarExactSubmodule Ω p q).comap (extensibleDbarClosedSubmodule Ω p q).subtype

/-- Vanishing of the `(p, q)`-th extensible Dolbeault cohomology `\check{H}^{p, q}(Ω)` is
equivalent to every `∂̄`-closed extensible `(p, q)`-current being `∂̄ S` for an extensible current
`S` of bidimension `(n - p, n - q + 1)`. -/
theorem subsingleton_extensibleDolbeaultCohomology_iff {n : ℕ}
    (Ω : Opens (EuclideanSpace ℂ (Fin n))) (p q : ℕ) :
    Subsingleton (ExtensibleDolbeaultCohomology Ω p q) ↔
      ∀ T : CurrentDim Ω (2 * n - (p + q)),
        IsExtensibleCurrent T → IsCurrentBidegree p q T → IsDbarClosedCurrentDim T →
          ∃ S : CurrentDim Ω (2 * n - (p + q) + 1),
            IsExtensibleCurrent S ∧
            IsCurrentBidim Ω (2 * n - (p + q) + 1) (n - p) (n - q + 1) S ∧
            currentDbarCLM Ω (2 * n - (p + q)) S = T := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h T hE hB hC ↦ mem_extensibleDbarExactSubmodule_iff.mp (h ⟨T, hE, hB, hC⟩),
    fun h ⟨T, hE, hB, hC⟩ ↦ mem_extensibleDbarExactSubmodule_iff.mpr (h T hE hB hC)⟩

end ExtensibleDolbeaultCohomology

/-! ### Extensible `∂̄`- and `∂`-Resolutions on `complexUpperHalfSpace` -/

section HalfSpaceDbarResolution

private abbrev GlobalScalarDist (n : ℕ) :=
  𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ

private lemma distConjWirtingerDeriv_restrict_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℂ (Fin n))}
    (j : Fin n) (u : GlobalScalarDist n) (φ : 𝓓(Ω, ℂ)) :
    distConjWirtingerDeriv Ω (EuclideanSpace.single j (1 : ℂ)) (u.comp TestFunction.monoCLMℂ) φ =
      distConjWirtingerDerivCLM n j u (TestFunction.monoCLMℂ φ) := by
  rw [distConjWirtingerDeriv_apply, ContinuousLinearMap.comp_apply, distConjWirtingerDerivCLM_apply]
  congr 2; ext z
  rw [TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤), TestFunction.conjWirtingerDerivCLM_apply,
    testConjWirtingerDerivCLM_apply,
    show ((TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ)) :
      EuclideanSpace ℂ (Fin n) → ℂ) = (φ : EuclideanSpace ℂ (Fin n) → ℂ) from
      funext fun w ↦ TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤) φ w]

private lemma exists_extensible_currentDbarCLM_eq_halfSpace_aux {n a b : ℕ} (hn : 1 ≤ n)
    (hb : b + 1 ≤ n) (T : CurrentDim (complexUpperHalfSpace n hn) (a + b))
    (hExt : IsExtensibleCurrent T)
    (hBidim : IsCurrentBidim (complexUpperHalfSpace n hn) (a + b) a b T)
    (hClosed : IsDbarClosedCurrentDim T) :
    ∃ S : CurrentDim (complexUpperHalfSpace n hn) (a + b + 1),
      IsExtensibleCurrent S ∧
      IsCurrentBidim (complexUpperHalfSpace n hn) (a + b + 1) a (b + 1) S ∧
      currentDbarCLM (complexUpperHalfSpace n hn) (a + b) S = T := by
  classical
  let Ω := complexUpperHalfSpace n hn
  obtain ⟨T_glob, hT_glob⟩ := (isExtensibleCurrent_iff T).mp hExt
  let tCoord : (Fin a ↪o Fin n) → (Fin b ↪o Fin n) → GlobalScalarDist n :=
    fun I J ↦ currentBidegreeCoordCLM ⊤ I J T_glob
  have htCoord_eq : ∀ I J, (tCoord I J).comp TestFunction.monoCLMℂ =
      currentBidegreeCoordCLM Ω I J T := fun I J ↦ by
    rw [← hT_glob, currentBidegreeCoordCLM_currentRestrictCLM]
  let cSign : ℂ := (-1 : ℂ) ^ (2 * n - (a + b) + a + 1)
  have hcSign_sq : cSign * cSign = 1 := by
    rw [show cSign = (-1 : ℂ) ^ (2 * n - (a + b) + a + 1) from rfl, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
  choose S_glob hS_glob using fun I : Fin a ↪o Fin n ↦ by
    refine exists_divDbar_eq_on_halfSpace hn hb (fun J ↦ cSign • tCoord I J) ?_
    intro b' hbb J' φ; subst hbb
    have hcoord0 : currentBidegreeCoordCLM Ω I J' (currentDbarCLM Ω (a + b') T) φ = 0 := by
      rw [show currentDbarCLM Ω (a + b') T = 0 from hClosed, map_zero, zero_apply]
    rw [currentBidegreeCoordCLM_currentDbarCLM hBidim I J', smul_apply, smul_eq_mul] at hcoord0
    have hsum0 := (mul_eq_zero.mp hcoord0).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    simp only [FunLike.coe_sum, Finset.sum_apply] at hsum0 ⊢
    have hterm : ∀ (K : Fin (b' + 1) ↪o Fin n) (s : Fin (b' + 1)),
        (if removeOrderEmb K s = J' then (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDerivCLM n (K s)
          (cSign • tCoord I ((Fin.castOrderIso rfl).symm.toOrderEmbedding.trans K)) else 0)
          (TestFunction.monoCLMℂ φ) =
        cSign * (if removeOrderEmb K s = J' then (-1 : ℂ) ^ (s : ℕ) •
          distConjWirtingerDeriv Ω (EuclideanSpace.single (K s) 1)
            (currentBidegreeCoordCLM Ω I K T) else 0) φ := fun K s ↦ by
      by_cases hrem : removeOrderEmb K s = J'
      · simp only [hrem, ↓reduceIte, smul_apply, smul_eq_mul, map_smul]
        rw [show (Fin.castOrderIso rfl).symm.toOrderEmbedding.trans K = K from by ext x; rfl,
          ← htCoord_eq I K, distConjWirtingerDeriv_restrict_eq]; ring
      · simp [hrem]
    simp_rw [hterm, ← Finset.mul_sum]; rw [hsum0, mul_zero]
  let S_top : CurrentDim (⊤ : Opens (EuclideanSpace ℂ (Fin n))) (a + (b + 1)) :=
    currentOfBidegreeCoords ⊤ S_glob
  let S : CurrentDim Ω (a + b + 1) := currentRestrictCLM S_top
  have hS_bi : IsCurrentBidim Ω (a + b + 1) a (b + 1) S := by
    rw [isCurrentBidim_iff]
    change currentBidegreeProjCLM Ω (a + (b + 1)) a (b + 1) (currentRestrictCLM S_top) =
      currentRestrictCLM S_top
    rw [← currentRestrictCLM_currentBidegreeProjCLM,
      (isCurrentBidim_iff _ _ _ _ S_top).mp (isCurrentBidim_currentOfBidegreeCoords ⊤ S_glob)]
  refine ⟨S, (isExtensibleCurrent_iff S).mpr ⟨S_top, rfl⟩, hS_bi, ?_⟩
  rw [← currentOfBidegreeCoords_eq_self hS_bi.currentDbarCLM,
    ← currentOfBidegreeCoords_eq_self hBidim]
  congr 1; funext I J; ext φ
  rw [currentBidegreeCoordCLM_currentDbarCLM hS_bi I J]
  have hS_coord : ∀ K, currentBidegreeCoordCLM Ω I K S = (S_glob I K).comp TestFunction.monoCLMℂ :=
    fun K ↦ by
      change currentBidegreeCoordCLM Ω I K (currentRestrictCLM S_top) = _
      rw [currentBidegreeCoordCLM_currentRestrictCLM,
        currentBidegreeCoordCLM_currentOfBidegreeCoords]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ (K : Fin (b + 1) ↪o Fin n) (s : Fin (b + 1)),
      (if removeOrderEmb K s = J then (-1 : ℂ) ^ (s : ℕ) •
        distConjWirtingerDeriv Ω (EuclideanSpace.single (K s) 1)
          (currentBidegreeCoordCLM Ω I K S) else 0) φ =
      (if removeOrderEmb K s = J then
        (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDerivCLM n (K s) (S_glob I K) else 0)
        (TestFunction.monoCLMℂ φ) := fun K s ↦ by
    by_cases hrem : removeOrderEmb K s = J
    · simp only [hrem, ↓reduceIte, smul_apply, smul_eq_mul, hS_coord K,
        distConjWirtingerDeriv_restrict_eq]
    · simp [hrem]
  simp_rw [hterm]
  have hsum := hS_glob I J φ
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at hsum
  change cSign * _ = _
  rw [hsum, ← mul_assoc, hcSign_sq, one_mul, ← htCoord_eq I J, ContinuousLinearMap.comp_apply]

/-- **Extensible `∂̄`-resolution on the complex upper half-space**: for every `1 ≤ n`, `p ≤ n`,
`1 ≤ q`, `q ≤ n`, and every `∂̄`-closed extensible `(p, q)`-current `T` on
`Ω = complexUpperHalfSpace n hn`, there exists an extensible current `S` of pure bidimension
`(n - p, n - q + 1)` on `Ω` such that `currentDbarCLM Ω (2 * n - (p + q)) S = T`. -/
theorem exists_extensible_currentDbarCLM_eq_halfSpace {n p q : ℕ} (hn : 1 ≤ n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (T : CurrentDim (complexUpperHalfSpace n hn) (2 * n - (p + q)))
    (hExt : IsExtensibleCurrent T) (hBi : IsCurrentBidegree p q T)
    (hClosed : IsDbarClosedCurrentDim T) :
    ∃ S : CurrentDim (complexUpperHalfSpace n hn) (2 * n - (p + q) + 1),
      IsExtensibleCurrent S ∧
      IsCurrentBidim (complexUpperHalfSpace n hn) (2 * n - (p + q) + 1) (n - p) (n - q + 1) S ∧
      currentDbarCLM (complexUpperHalfSpace n hn) (2 * n - (p + q)) S = T := by
  have hgen : ∀ (r : ℕ) (h : (n - p) + (n - q) = r)
      (T : CurrentDim (complexUpperHalfSpace n hn) r),
      IsExtensibleCurrent T → IsCurrentBidim (complexUpperHalfSpace n hn) r (n - p) (n - q) T →
        IsDbarClosedCurrentDim T →
        ∃ S : CurrentDim (complexUpperHalfSpace n hn) (r + 1),
          IsExtensibleCurrent S ∧
          IsCurrentBidim (complexUpperHalfSpace n hn) (r + 1) (n - p) (n - q + 1) S ∧
          currentDbarCLM (complexUpperHalfSpace n hn) r S = T := by
    intro r h T hE hB hC; subst h
    exact exists_extensible_currentDbarCLM_eq_halfSpace_aux hn (by omega) T hE hB hC
  exact hgen (2 * n - (p + q)) (by omega) T hExt ((isCurrentBidegree_iff p q T).mp hBi) hClosed

/-- **Vanishing of extensible Dolbeault cohomology on the complex upper half-space**:
`\check{H}^{p, q}(complexUpperHalfSpace n hn) = 0` for all `1 ≤ n`, `p ≤ n`, and `1 ≤ q ≤ n`. -/
theorem subsingleton_extensibleDolbeaultCohomology_halfSpace {n p q : ℕ} (hn : 1 ≤ n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    Subsingleton (ExtensibleDolbeaultCohomology (complexUpperHalfSpace n hn) p q) :=
  (subsingleton_extensibleDolbeaultCohomology_iff (complexUpperHalfSpace n hn) p q).mpr
    fun T hExt hBi hCl ↦ exists_extensible_currentDbarCLM_eq_halfSpace hn hp hq1 hqn T hExt hBi hCl

/-- **Extensible `∂`-resolution on the complex upper half-space**: for every `1 ≤ n`, `1 ≤ p`,
`p ≤ n`, `q ≤ n`, and every `∂`-closed extensible `(p, q)`-current `T` on
`Ω = complexUpperHalfSpace n hn`, there exists an extensible current `S` of pure bidimension
`(n - p + 1, n - q)` on `Ω` such that `currentDelCLM Ω (2 * n - (p + q)) S = T`. -/
theorem exists_extensible_currentDelCLM_eq_halfSpace {n p q : ℕ} (hn : 1 ≤ n)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hq : q ≤ n)
    (T : CurrentDim (complexUpperHalfSpace n hn) (2 * n - (p + q)))
    (hExt : IsExtensibleCurrent T) (hBi : IsCurrentBidegree p q T)
    (hClosed : IsDelClosedCurrentDim T) :
    ∃ S : CurrentDim (complexUpperHalfSpace n hn) (2 * n - (p + q) + 1),
      IsExtensibleCurrent S ∧
      IsCurrentBidim (complexUpperHalfSpace n hn) (2 * n - (p + q) + 1) (n - p + 1) (n - q) S ∧
      currentDelCLM (complexUpperHalfSpace n hn) (2 * n - (p + q)) S = T := by
  let Ω := complexUpperHalfSpace n hn
  have hgen : ∀ (r : ℕ) (h : (n - q) + (n - p) = r) (T : CurrentDim Ω r),
      IsExtensibleCurrent T → IsCurrentBidim Ω r (n - p) (n - q) T →
        IsDelClosedCurrentDim T →
        ∃ S : CurrentDim Ω (r + 1),
          IsExtensibleCurrent S ∧ IsCurrentBidim Ω (r + 1) (n - p + 1) (n - q) S ∧
          currentDelCLM Ω r S = T := by
    intro r h T hE hB hC; subst h
    obtain ⟨Sbar, hSbar_ext, hSbar_bi, hSbar_eq⟩ :=
      exists_extensible_currentDbarCLM_eq_halfSpace_aux hn (by omega)
        (currentConjMap Ω _ T) hE.currentConjMap hB.currentConjMap hC.currentConjMap
    refine ⟨currentConjMap Ω _ Sbar, hSbar_ext.currentConjMap, hSbar_bi.currentConjMap, ?_⟩
    rw [← currentConjMap_currentDbarCLM, hSbar_eq, currentConjMap_currentConjMap]
  exact hgen (2 * n - (p + q)) (by omega) T hExt ((isCurrentBidegree_iff p q T).mp hBi) hClosed

/-! ### Degree-0 Sharpness Witness at `q = 0` -/

private noncomputable def globalIntegralDist (n : ℕ) : GlobalScalarDist n :=
  TestFunction.limitCLM ℂ
    (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) ↦ ∫ z, φ z)
    (fun K _ ↦
      ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ
        (fun f : 𝓓_{K}(EuclideanSpace ℂ (Fin n), ℂ) ↦ ∫ z, f z)
        (fun f g ↦ integral_add
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
          (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport))
        (fun c f ↦ integral_smul c (f : EuclideanSpace ℂ (Fin n) → ℂ))
        ⟨{0}, volume.real (K : Set (EuclideanSpace ℂ (Fin n))), ENNReal.toReal_nonneg, fun f ↦ by
          have hset : (∫ z, f z) = ∫ z in (K : Set (EuclideanSpace ℂ (Fin n))), f z :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
              image_eq_zero_of_notMem_tsupport fun hm ↦ hz (f.tsupport_subset hm)).symm
          rw [hset]
          have hle := norm_setIntegral_le_of_norm_le_const (f := (f : EuclideanSpace ℂ (Fin n) → ℂ))
            (hs := K.isCompact.measure_lt_top (μ := volume))
            (C := (ContDiffMapSupportedIn.seminorm ℂ (EuclideanSpace ℂ (Fin n)) ℂ ⊤ K 0) f)
            (fun z _ ↦ ContDiffMapSupportedIn.norm_apply_le_seminorm (x := z) ℂ)
          simpa [mul_comm] using hle⟩)
    (fun _ _ _ ↦ rfl)

/-- **Sharpness of `1 ≤ q` at `q = 0`**: for every `1 ≤ n`, there exists a nonzero extensible
`(0, 0)`-current `T` on `Ω = complexUpperHalfSpace n hn` (dimension `2 * n`, pure bidimension
`(n, n)`) that is `∂̄`-closed (`IsDbarClosedCurrentDim T`) and not `∂̄`-exact (no current `S` of
dimension `2 * n + 1` satisfies `currentDbarCLM Ω (2 * n) S = T`). -/
theorem exists_nonzero_dbarClosed_extensible_bidegree_zero_halfSpace {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : CurrentDim (complexUpperHalfSpace n hn) (2 * n - (0 + 0)),
      T ≠ 0 ∧
      IsExtensibleCurrent T ∧
      IsCurrentBidegree 0 0 T ∧
      IsDbarClosedCurrentDim T ∧
      ¬ ∃ S : CurrentDim (complexUpperHalfSpace n hn) (2 * n - (0 + 0) + 1),
          currentDbarCLM (complexUpperHalfSpace n hn) (2 * n - (0 + 0)) S = T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let Ω := complexUpperHalfSpace (m + 1) hn; let E := EuclideanSpace ℂ (Fin (m + 1))
  let Iall : Fin (m + 1) ↪o Fin (m + 1) := RelEmbedding.refl (· ≤ ·)
  let intDist : GlobalScalarDist (m + 1) := globalIntegralDist (m + 1)
  have hintDist_apply : ∀ φ : 𝓓((⊤ : Opens E), ℂ), intDist φ = ∫ z, φ z := fun _ ↦ rfl
  let T_glob : CurrentDim (⊤ : Opens E) ((m + 1) + (m + 1)) :=
    currentOfBidegreeCoords ⊤ (fun _ _ ↦ intDist)
  let T0 : CurrentDim Ω ((m + 1) + (m + 1)) := currentRestrictCLM T_glob
  have hT0_ne : T0 ≠ 0 := by
    intro h0
    have hΩ_ne : (Ω : Set E).Nonempty :=
      ⟨EuclideanSpace.single ⟨m, by omega⟩ Complex.I, by
        change 0 < ((EuclideanSpace.single ⟨m, by omega⟩ Complex.I : E).ofLp ⟨m, by omega⟩).im
        simp⟩
    obtain ⟨φ_real, _, _, hφ_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (n := (⊤ : ℕ∞)) (μ := volume) Ω.isOpen hΩ_ne
        Subset.rfl
    let φ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM φ_real
    have hcoord_eq : currentBidegreeCoordCLM Ω Iall Iall T0 φ = 1 := by
      rw [currentBidegreeCoordCLM_currentRestrictCLM,
        currentBidegreeCoordCLM_currentOfBidegreeCoords, ContinuousLinearMap.comp_apply,
        hintDist_apply, show (fun z ↦ (TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens E), ℂ)) z) =
          fun z ↦ Complex.ofRealCLM (φ_real z) from funext fun z ↦ by
            rw [TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤)]; rfl,
        Complex.ofRealCLM.integral_comp_comm
          (φ_real.continuous.integrable_of_hasCompactSupport φ_real.hasCompactSupport),
        hφ_int, Complex.ofRealCLM_apply, Complex.ofReal_one]
    rw [h0, map_zero, zero_apply] at hcoord_eq; exact zero_ne_one hcoord_eq
  have hT0_bi : IsCurrentBidim Ω ((m + 1) + (m + 1)) (m + 1) (m + 1) T0 := by
    rw [isCurrentBidim_iff, ← currentRestrictCLM_currentBidegreeProjCLM,
      (isCurrentBidim_iff _ _ _ _ T_glob).mp (isCurrentBidim_currentOfBidegreeCoords ⊤ _)]
  have hT0_cl : IsDbarClosedCurrentDim T0 := by
    change currentDbarCLM Ω ((m + 1) + m) T0 = 0
    rw [← currentOfBidegreeCoords_eq_self hT0_bi.currentDbarCLM]
    have hall : (fun I J ↦ currentBidegreeCoordCLM Ω I J
        (currentDbarCLM Ω ((m + 1) + m) T0)) = 0 := by
      funext I J; ext φ
      rw [currentBidegreeCoordCLM_currentDbarCLM hT0_bi I J]
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Pi.zero_apply,
        zero_apply]
      have hzero : ∀ (K : Fin (m + 1) ↪o Fin (m + 1)) (s : Fin (m + 1)),
          (if removeOrderEmb K s = J then (-1 : ℂ) ^ (s : ℕ) • distConjWirtingerDeriv Ω
            (EuclideanSpace.single (K s) 1) (currentBidegreeCoordCLM Ω I K T0) else 0) φ = 0 :=
        fun K s ↦ by
          by_cases hrem : removeOrderEmb K s = J
          · simp only [hrem, ↓reduceIte, smul_apply, smul_eq_mul, distConjWirtingerDeriv_apply]
            rw [show currentBidegreeCoordCLM Ω I K T0 = intDist.comp TestFunction.monoCLMℂ from by
              rw [currentBidegreeCoordCLM_currentRestrictCLM,
                currentBidegreeCoordCLM_currentOfBidegreeCoords],
              ContinuousLinearMap.comp_apply, hintDist_apply,
              show (fun z ↦ (TestFunction.monoCLMℂ (TestFunction.conjWirtingerDerivCLM Ω
                (EuclideanSpace.single (K s) 1) φ) : 𝓓((⊤ : Opens E), ℂ)) z) = fun z ↦
                TauCeti.conjWirtingerDeriv (φ : E → ℂ) z (EuclideanSpace.single (K s) 1) from
                funext fun z ↦ by
                  rw [TestFunction.monoCLMℂ_apply (le_top : Ω ≤ ⊤),
                    TestFunction.conjWirtingerDerivCLM_apply],
              integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport
                (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, neg_zero, mul_zero]
          · simp [hrem]
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
    rw [hall]; ext η; simp
  have hcast : ∀ (k : ℕ) (hk : (m + 1) + (m + 1) = k),
      ∃ T : CurrentDim Ω k, T ≠ 0 ∧ IsExtensibleCurrent T ∧ IsCurrentBidim Ω k (m + 1) (m + 1) T ∧
        IsDbarClosedCurrentDim T ∧ ¬ ∃ S : CurrentDim Ω (k + 1), currentDbarCLM Ω k S = T := by
    intro k hk; subst hk
    refine ⟨T0, hT0_ne, (isExtensibleCurrent_iff T0).mpr ⟨T_glob, rfl⟩, hT0_bi, hT0_cl,
      fun ⟨S, hS⟩ ↦ hT0_ne ?_⟩
    rw [← hS]; ext η; rw [currentDbarCLM_apply, zero_apply]
    have hform0 : Complex.testFormDbarCLM Ω ((m + 1) + (m + 1)) η = 0 := by
      ext z : 1
      have hfinrank : Module.finrank ℝ E < Fintype.card (Fin ((m + 1) + (m + 1) + 1)) := by
        rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
          finrank_euclideanSpace_fin, Fintype.card_fin]; omega
      ext v
      exact (Complex.testFormDbarCLM Ω ((m + 1) + (m + 1)) η z).toAlternatingMap.map_linearDependent
        v fun hli ↦ not_lt_of_ge hli.fintype_card_le_finrank hfinrank
    rw [hform0, map_zero, mul_zero]
  obtain ⟨T, hne, hext, hbi, hcl, hnot⟩ := hcast (2 * (m + 1) - (0 + 0)) (by omega)
  exact ⟨T, hne, hext, by simpa [isCurrentBidegree_iff] using hbi, hcl, hnot⟩

/-- For every `1 ≤ n`, the `(0, 0)`-th extensible Dolbeault cohomology
`\check{H}^{0, 0}(complexUpperHalfSpace n hn)` is nontrivial, showing sharpness of the hypothesis
`1 ≤ q` in `Distribution.subsingleton_extensibleDolbeaultCohomology_halfSpace`. -/
theorem nontrivial_extensibleDolbeaultCohomology_zero_halfSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (ExtensibleDolbeaultCohomology (complexUpperHalfSpace n hn) 0 0) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_extensibleDolbeaultCohomology_iff]
  push Not
  obtain ⟨T, _, hExt, hBi, hCl, hNot⟩ :=
    exists_nonzero_dbarClosed_extensible_bidegree_zero_halfSpace hn
  exact ⟨T, hExt, hBi, hCl, fun S _ _ hS ↦ hNot ⟨S, hS⟩⟩

end HalfSpaceDbarResolution

end Distribution
