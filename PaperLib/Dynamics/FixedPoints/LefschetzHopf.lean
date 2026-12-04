/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.FixedPoints.NeighborhoodRetract
public import PaperLib.Topology.Constructions.Sym.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.Binomial

import PaperLib.Dynamics.FixedPoints.DoldCongruence
import PaperLib.Dynamics.FixedPoints.EuclideanDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower

/-!
# Graded Lefschetz Traces, Macdonald's Symmetric-Power Formula, and 2D Square ENR Realizations

This module formalizes graded alternating traces (`PaperLib.Dynamics.gradedAlternatingTrace`),
combinatorial and module-theoretic Euler–Poincaré characteristics
(`PaperLib.Dynamics.eulerCharacteristicFromBetti`, `PaperLib.Dynamics.gradedLefschetzNumber`,
`PaperLib.Dynamics.gradedEulerChar`), Macdonald's integer-valued symmetric-power Euler
characteristic (`PaperLib.Dynamics.macdonaldSymmetricProductEulerChar`) and its constant-$\chi$
logarithmic recurrence characterization
(`PaperLib.Dynamics.eq_macdonaldSymmetricProductEulerChar_of_log_recurrence`), and genuine
two-dimensional Euclidean neighborhood retraction realizations on the compact unit square
`Metric.closedBall (0 : ℝ × ℝ) 1` and all its symmetric powers
`Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)` via Vieta's homeomorphism `Sym.coeffHomeomorph`.

## Main declarations

- `PaperLib.Dynamics.gradedAlternatingTrace`, `PaperLib.Dynamics.eulerCharacteristicFromBetti`,
  `PaperLib.Dynamics.gradedLefschetzNumber`, `PaperLib.Dynamics.gradedEulerChar`,
  `PaperLib.Dynamics.gradedLefschetzNumber_id_eq_gradedEulerChar`,
  `PaperLib.Dynamics.gradedAlternatingTrace_eq_gradedEulerChar`: graded Lefschetz traces and free
  finite-rank Euler–Poincaré characteristics.
- `PaperLib.Dynamics.macdonaldSymmetricProductEulerChar`,
  `PaperLib.Dynamics.eq_macdonaldSymmetricProductEulerChar_of_log_recurrence`: Macdonald's
  symmetric-power Euler characteristic $(-1)^n \binom{-\chi}{n}$ from the logarithmic recurrence.
- `PaperLib.Dynamics.planeTupleHomeomorph`, `PaperLib.Dynamics.symComplexToRealHomeomorph`,
  `PaperLib.Dynamics.continuous_sym_map_uncurry`: Vieta realification of `Sym ℂ n` and joint
  continuity of `Sym.map` along parameter families.
- `PaperLib.Dynamics.clampClosedBall2D`, `PaperLib.Dynamics.closedBall2DRetraction`,
  `PaperLib.Dynamics.symClosedBall2DRetraction`, `PaperLib.Dynamics.closedBall2DIndex`,
  `PaperLib.Dynamics.symClosedBall2DIndex`, `PaperLib.Dynamics.closedBall2DIndex_univ_eq_one`,
  `PaperLib.Dynamics.exists_fixedPt_closedBall2D`,
  `PaperLib.Dynamics.symClosedBall2DIndex_id_univ_eq_one`,
  `PaperLib.Dynamics.symClosedBall2DIndex_id_univ_eq_macdonald`: 2D square and symmetric-power
  ENR fixed-point indices and Brouwer/Macdonald evaluations.
-/

public section

namespace PaperLib.Dynamics

open Function Set Filter Topology
open _root_.Dynamics

section GradedLefschetzTrace

/-- Graded alternating trace $\Lambda_N(\tau) = \sum_{q=0}^N (-1)^q \tau(q) \in \mathbb{Z}$ up to
degree $N$. -/
def gradedAlternatingTrace (N : ℕ) (t : ℕ → ℤ) : ℤ :=
  ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * t q

/-- Definitional equality for `PaperLib.Dynamics.gradedAlternatingTrace`. -/
theorem gradedAlternatingTrace_def (N : ℕ) (t : ℕ → ℤ) :
    gradedAlternatingTrace N t = ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * t q := by rfl

/-- At degree $0$, `gradedAlternatingTrace 0 t = t 0`. -/
@[simp, grind =] theorem gradedAlternatingTrace_zero (t : ℕ → ℤ) :
    gradedAlternatingTrace 0 t = t 0 := by simp [gradedAlternatingTrace]

/-- Step recurrence for `PaperLib.Dynamics.gradedAlternatingTrace` from degree $N$ to $N + 1$. -/
theorem gradedAlternatingTrace_succ (N : ℕ) (t : ℕ → ℤ) :
    gradedAlternatingTrace (N + 1) t =
      gradedAlternatingTrace N t + (-1 : ℤ) ^ (N + 1) * t (N + 1) :=
  Finset.sum_range_succ _ (N + 1)

/-- Combinatorial Euler characteristic $\chi_N(\beta) = \sum_{q=0}^N (-1)^q \beta(q) \in \mathbb{Z}$
from Betti numbers $\beta : \mathbb{N} \to \mathbb{N}$ up to degree $N$. -/
def eulerCharacteristicFromBetti (N : ℕ) (b : ℕ → ℕ) : ℤ :=
  ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (b q : ℤ)

/-- Definitional equality for `PaperLib.Dynamics.eulerCharacteristicFromBetti`. -/
theorem eulerCharacteristicFromBetti_def (N : ℕ) (b : ℕ → ℕ) :
    eulerCharacteristicFromBetti N b = ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (b q : ℤ) := by
  rfl

/-- At degree $0$, `eulerCharacteristicFromBetti 0 b = (b 0 : ℤ)`. -/
@[simp, grind =] theorem eulerCharacteristicFromBetti_zero (b : ℕ → ℕ) :
    eulerCharacteristicFromBetti 0 b = (b 0 : ℤ) := by simp [eulerCharacteristicFromBetti]

/-- Step recurrence for `PaperLib.Dynamics.eulerCharacteristicFromBetti` from degree $N$ to
$N + 1$. -/
theorem eulerCharacteristicFromBetti_succ (N : ℕ) (b : ℕ → ℕ) :
    eulerCharacteristicFromBetti (N + 1) b =
      eulerCharacteristicFromBetti N b + (-1 : ℤ) ^ (N + 1) * (b (N + 1) : ℤ) :=
  Finset.sum_range_succ _ (N + 1)

/-- When $\tau(q) = \beta(q)$ for all $q \le N$, $\Lambda_N(\tau) = \chi_N(\beta)$. -/
theorem gradedAlternatingTrace_eq_eulerCharacteristicFromBetti (N : ℕ) (b : ℕ → ℕ) (t : ℕ → ℤ)
    (ht : ∀ q ≤ N, t q = (b q : ℤ)) :
    gradedAlternatingTrace N t = eulerCharacteristicFromBetti N b :=
  Finset.sum_congr rfl fun q hq ↦ by rw [ht q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]

/-- Graded Lefschetz number $\Lambda_d(T_\bullet) = \sum_{q=0}^d (-1)^q \mathrm{tr}_K(T_q) \in K$
of a graded $K$-linear endomorphism $T$ truncated at degree $d$. -/
noncomputable def gradedLefschetzNumber (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ) (T : ∀ q, V q →ₗ[K] V q) : K :=
  ∑ q ∈ Finset.range (d + 1), (-1 : K) ^ q * LinearMap.trace K (V q) (T q)

/-- Definitional equality for `PaperLib.Dynamics.gradedLefschetzNumber`. -/
theorem gradedLefschetzNumber_def (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ) (T : ∀ q, V q →ₗ[K] V q) :
    gradedLefschetzNumber K V d T =
      ∑ q ∈ Finset.range (d + 1), (-1 : K) ^ q * LinearMap.trace K (V q) (T q) := by rfl

/-- At truncation degree $0$, `gradedLefschetzNumber` equals the degree-$0$ trace. -/
@[simp] theorem gradedLefschetzNumber_zero_right (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (T : ∀ q, V q →ₗ[K] V q) :
    gradedLefschetzNumber K V 0 T = LinearMap.trace K (V 0) (T 0) := by
  simp [gradedLefschetzNumber]

/-- The graded Lefschetz number of the zero graded endomorphism is $0$. -/
@[simp] theorem gradedLefschetzNumber_zero (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ) :
    gradedLefschetzNumber K V d (fun _ ↦ 0) = 0 := by simp [gradedLefschetzNumber]

/-- Cyclic trace commutativity for `gradedLefschetzNumber`. -/
theorem gradedLefschetzNumber_comp_comm (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] [∀ q, Module.Free K (V q)]
    [∀ q, Module.Finite K (V q)] (d : ℕ)
    (T₁ T₂ : ∀ q, V q →ₗ[K] V q) :
    gradedLefschetzNumber K V d (fun q ↦ (T₁ q).comp (T₂ q)) =
      gradedLefschetzNumber K V d (fun q ↦ (T₂ q).comp (T₁ q)) :=
  Finset.sum_congr rfl fun q _ ↦ by rw [LinearMap.trace_comp_comm' (T₁ q) (T₂ q)]

/-- Graded Euler–Poincaré characteristic
$\chi_d(V_\bullet) = \sum_{q=0}^d (-1)^q \dim_K(V_q) \in \mathbb{Z}$ of a graded family of
$K$-modules truncated at degree $d$. -/
noncomputable def gradedEulerChar (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * (Module.finrank K (V q) : ℤ)

/-- Definitional equality for `PaperLib.Dynamics.gradedEulerChar`. -/
theorem gradedEulerChar_def (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ) :
    gradedEulerChar K V d =
      ∑ q ∈ Finset.range (d + 1), (-1 : ℤ) ^ q * (Module.finrank K (V q) : ℤ) := by rfl

/-- At degree $0$, `gradedEulerChar K V 0 = (Module.finrank K (V 0) : ℤ)`. -/
@[simp, grind =] theorem gradedEulerChar_zero (K : Type*) [CommRing K] (V : ℕ → Type*)
    [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] :
    gradedEulerChar K V 0 = (Module.finrank K (V 0) : ℤ) := by simp [gradedEulerChar]

/-- If `(t q : K) = LinearMap.trace K (V q) (T q)` for $q \le d$, then
`(gradedAlternatingTrace d t : K) = gradedLefschetzNumber K V d T`. -/
theorem cast_gradedAlternatingTrace_eq_gradedLefschetzNumber (K : Type*) [CommRing K]
    (V : ℕ → Type*) [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ)
    (T : ∀ q, V q →ₗ[K] V q) (t : ℕ → ℤ)
    (ht : ∀ q ≤ d, (t q : K) = LinearMap.trace K (V q) (T q)) :
    (gradedAlternatingTrace d t : K) = gradedLefschetzNumber K V d T := by
  rw [gradedAlternatingTrace_def, gradedLefschetzNumber_def]; push_cast
  exact Finset.sum_congr rfl fun q hq ↦ by rw [ht q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]

/-- If `b q = Module.finrank K (V q)` for $q \le d$, then
`eulerCharacteristicFromBetti d b = gradedEulerChar K V d`. -/
theorem eulerCharacteristicFromBetti_eq_gradedEulerChar (K : Type*) [CommRing K]
    (V : ℕ → Type*) [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] (d : ℕ) (b : ℕ → ℕ)
    (hb : ∀ q ≤ d, b q = Module.finrank K (V q)) :
    eulerCharacteristicFromBetti d b = gradedEulerChar K V d := by
  rw [gradedEulerChar_def, eulerCharacteristicFromBetti_def]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [hb q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]

/-- On any graded family of free finite-rank $K$-modules, the graded Lefschetz number of the
identity endomorphism equals `(gradedEulerChar K V d : K)`. -/
@[simp] theorem gradedLefschetzNumber_id_eq_gradedEulerChar (K : Type*) [CommRing K]
    (V : ℕ → Type*) [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] [∀ q, Module.Free K (V q)]
    [∀ q, Module.Finite K (V q)] (d : ℕ) :
    gradedLefschetzNumber K V d (fun _ ↦ LinearMap.id) = (gradedEulerChar K V d : K) := by
  by_cases hK : Nontrivial K
  · rw [gradedEulerChar_def, gradedLefschetzNumber_def]; push_cast
    exact Finset.sum_congr rfl fun q _ ↦ by rw [LinearMap.trace_id]
  · have _ : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    exact Subsingleton.elim _ _

/-- Over a field $K$ of characteristic zero, if integer traces `t q` match the $K$-linear identity
traces on a graded finite-dimensional $K$-vector space $V$ for $q \le d$, then
`gradedAlternatingTrace d t = gradedEulerChar K V d`. -/
theorem gradedAlternatingTrace_eq_gradedEulerChar (K : Type*) [Field K] [CharZero K]
    (V : ℕ → Type*) [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)] [∀ q, Module.Finite K (V q)]
    (d : ℕ) (t : ℕ → ℤ) (ht : ∀ q ≤ d, (t q : K) = LinearMap.trace K (V q) LinearMap.id) :
    gradedAlternatingTrace d t = gradedEulerChar K V d := by
  apply Int.cast_injective (α := K)
  rw [cast_gradedAlternatingTrace_eq_gradedLefschetzNumber K V d (fun _ ↦ LinearMap.id) t ht,
    gradedLefschetzNumber_id_eq_gradedEulerChar]

end GradedLefschetzTrace

section MacdonaldSymmetricProduct

/-- Macdonald's symmetric-power Euler characteristic
$\chi_{\mathrm{Mac}}(\chi, n) = (-1)^n \binom{-\chi}{n} \in \mathbb{Z}$. -/
noncomputable def macdonaldSymmetricProductEulerChar (χ : ℤ) (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * Ring.choose (-χ) n

/-- Definitional equality for `PaperLib.Dynamics.macdonaldSymmetricProductEulerChar`. -/
theorem macdonaldSymmetricProductEulerChar_def (χ : ℤ) (n : ℕ) :
    macdonaldSymmetricProductEulerChar χ n = (-1 : ℤ) ^ n * Ring.choose (-χ) n := by rfl

/-- At symmetric power $n = 0$, `macdonaldSymmetricProductEulerChar χ 0 = 1`. -/
@[simp, grind =] theorem macdonaldSymmetricProductEulerChar_zero_right (χ : ℤ) :
    macdonaldSymmetricProductEulerChar χ 0 = 1 := by simp [macdonaldSymmetricProductEulerChar]

/-- Identification of `macdonaldSymmetricProductEulerChar χ n` with `Ring.multichoose χ n`. -/
theorem macdonaldSymmetricProductEulerChar_eq_multichoose (χ : ℤ) (n : ℕ) :
    macdonaldSymmetricProductEulerChar χ n = Ring.multichoose χ n :=
  Ring.neg_one_pow_mul_choose_neg_eq_multichoose χ n

/-- Any integer sequence $s : \mathbb{N} \to \mathbb{Z}$ satisfying $s(0) = 1$ and the
constant-$\chi$ logarithmic recurrence $(n + 1) s(n + 1) = \sum_{j=0}^n s(n - j) \chi$ satisfies
$s(n) = \chi_{\mathrm{Mac}}(\chi, n)$ for every $n \in \mathbb{N}$. -/
theorem eq_macdonaldSymmetricProductEulerChar_of_log_recurrence {s : ℕ → ℤ} {χ : ℤ} (hs0 : s 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℤ) + 1) * s (n + 1) = ∑ j ∈ Finset.range (n + 1), s (n - j) * χ)
    (n : ℕ) : s n = macdonaldSymmetricProductEulerChar χ n :=
  (Ring.eq_multichoose_of_log_recurrence hs0 hrec n).trans
    (macdonaldSymmetricProductEulerChar_eq_multichoose χ n).symm

/-- For Euler characteristic $\chi = 1$, `macdonaldSymmetricProductEulerChar 1 n = 1` for all $n$.
-/
@[simp] theorem macdonaldSymmetricProductEulerChar_one_left (n : ℕ) :
    macdonaldSymmetricProductEulerChar 1 n = 1 :=
  (eq_macdonaldSymmetricProductEulerChar_of_log_recurrence (s := fun _ ↦ 1) rfl
    (fun k ↦ by simp) n).symm

end MacdonaldSymmetricProduct

section ClosedSquareAndSymmetricPowerRealizations

/-- Coordinate-flattening homeomorphism `(Fin n → ℝ × ℝ) ≃ₜ (Fin (2 * n) → ℝ)`. -/
def planeTupleHomeomorph (n : ℕ) : (Fin n → ℝ × ℝ) ≃ₜ (Fin (2 * n) → ℝ) where
  toFun p k := if (finProdFinEquiv.symm k).1 = 0 then (p (finProdFinEquiv.symm k).2).1
    else (p (finProdFinEquiv.symm k).2).2
  invFun v i := (v (finProdFinEquiv (0, i)), v (finProdFinEquiv (1, i)))
  left_inv p := by ext i <;> simp
  right_inv v := by
    ext k; obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k; fin_cases j <;> simp
  continuous_toFun := continuous_pi fun k ↦ by
    by_cases h : (finProdFinEquiv.symm k).1 = 0 <;> simp only [h, ↓reduceIte]
    · exact continuous_fst.comp (continuous_apply _)
    · exact continuous_snd.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun i ↦ (continuous_apply _).prodMk (continuous_apply _)

/-- Inverse coordinate evaluation of `PaperLib.Dynamics.planeTupleHomeomorph`. -/
@[simp] theorem planeTupleHomeomorph_symm_apply (n : ℕ) (v : Fin (2 * n) → ℝ) (i : Fin n) :
    (planeTupleHomeomorph n).symm v i =
      (v (finProdFinEquiv (0, i)), v (finProdFinEquiv (1, i))) := by rfl

/-- Vieta homeomorphism `Sym ℂ n ≃ₜ (Fin (2 * n) → ℝ)` obtained by composing Vieta's elementary
symmetric homeomorphism `Sym.coeffHomeomorph ℂ n` with `Complex.equivRealProdCLM` and
`planeTupleHomeomorph n`. -/
noncomputable def symComplexToRealHomeomorph (n : ℕ) : Sym ℂ n ≃ₜ (Fin (2 * n) → ℝ) :=
  (Sym.coeffHomeomorph ℂ n).trans
    ((Homeomorph.piCongrRight fun _ : Fin n ↦ Complex.equivRealProdCLM.toHomeomorph).trans
      (planeTupleHomeomorph n))

/-- Joint continuity of `(t, z) ↦ Sym.map (h t) z` on `T × Sym α m` whenever `(t, x) ↦ h t x` is
jointly continuous on `T × α`. -/
theorem continuous_sym_map_uncurry {T α β : Type*} [TopologicalSpace T] [TopologicalSpace α]
    [TopologicalSpace β] {m : ℕ} {h : T → α → β} (hh : Continuous fun q : T × α ↦ h q.1 q.2) :
    Continuous fun q : T × Sym α m ↦ Sym.map (h q.1) q.2 := by
  rw [(IsOpenQuotientMap.id.prodMap
    (Sym.isOpenQuotientMap_ofFn (α := α) (n := m))).isQuotientMap.continuous_iff]
  have hcomp : ((fun q : T × Sym α m ↦ Sym.map (h q.1) q.2) ∘ Prod.map id Sym.ofFn) =
      fun p : T × (Fin m → α) ↦ Sym.ofFn fun i ↦ h p.1 (p.2 i) := by
    ext ⟨t, f⟩; simp [Sym.map_ofFn, Function.comp_def]
  rw [hcomp]
  exact Sym.continuous_ofFn.comp (continuous_pi fun i ↦
    hh.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))

/-- Coordinatewise clamping retraction from $\mathbb{R} \times \mathbb{R}$ onto the compact unit
square `Metric.closedBall (0 : ℝ × ℝ) 1` ($[-1, 1]^2$). -/
noncomputable def clampClosedBall2D (p : ℝ × ℝ) : Metric.closedBall (0 : ℝ × ℝ) 1 :=
  ⟨(projIcc (-1) 1 (by norm_num) p.1, projIcc (-1) 1 (by norm_num) p.2), by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs, abs_le]
    exact ⟨(projIcc (-1) 1 (by norm_num) p.1).2, (projIcc (-1) 1 (by norm_num) p.2).2⟩⟩

/-- Continuity of `PaperLib.Dynamics.clampClosedBall2D`. -/
theorem continuous_clampClosedBall2D : Continuous clampClosedBall2D :=
  ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))).subtype_mk _

/-- `PaperLib.Dynamics.clampClosedBall2D` fixes every point of
`Metric.closedBall (0 : ℝ × ℝ) 1`. -/
@[simp] theorem clampClosedBall2D_coe (y : Metric.closedBall (0 : ℝ × ℝ) 1) :
    clampClosedBall2D y.1 = y := by
  rcases y with ⟨⟨a, b⟩, hab⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hab
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs, abs_le] at hab
  ext <;> simp [clampClosedBall2D, projIcc_of_mem _ hab.1, projIcc_of_mem _ hab.2]

/-- Global `EuclideanNeighborhoodRetraction` of the 2D compact square
`Metric.closedBall (0 : ℝ × ℝ) 1` in `Fin 2 → ℝ`. -/
noncomputable def closedBall2DRetraction :
    EuclideanNeighborhoodRetraction (Metric.closedBall (0 : ℝ × ℝ) 1) 2 where
  toFun y := planeTupleHomeomorph 1 fun _ ↦ y.1
  retract v := clampClosedBall2D ((planeTupleHomeomorph 1).symm v 0)
  openSet := univ
  isOpen_openSet := isOpen_univ
  continuous_toFun :=
    (planeTupleHomeomorph 1).continuous.comp (continuous_pi fun _ ↦ continuous_subtype_val)
  continuousOn_retract := (continuous_clampClosedBall2D.comp
    ((continuous_apply 0).comp (planeTupleHomeomorph 1).symm.continuous)).continuousOn
  mem_openSet _ := mem_univ _
  retract_toFun y := by simp

/-- Global `EuclideanNeighborhoodRetraction` of `Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)` in
`Fin (2 * (n + 1)) → ℝ`, built from `Sym.coeffHomeomorph ℂ (n + 1)` and `Sym.map`. -/
noncomputable def symClosedBall2DRetraction (n : ℕ) :
    EuclideanNeighborhoodRetraction
      (Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)) (2 * (n + 1)) where
  toFun z := symComplexToRealHomeomorph (n + 1)
    (Sym.map (fun y : Metric.closedBall (0 : ℝ × ℝ) 1 ↦ Complex.equivRealProdCLM.symm y.1) z)
  retract v := Sym.map (fun c : ℂ ↦ clampClosedBall2D (Complex.equivRealProdCLM c))
    ((symComplexToRealHomeomorph (n + 1)).symm v)
  openSet := univ
  isOpen_openSet := isOpen_univ
  continuous_toFun := (symComplexToRealHomeomorph (n + 1)).continuous.comp
    (Sym.continuous_map (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val))
  continuousOn_retract := ((Sym.continuous_map
    (continuous_clampClosedBall2D.comp Complex.equivRealProdCLM.continuous)).comp
      (symComplexToRealHomeomorph (n + 1)).symm.continuous).continuousOn
  mem_openSet _ := mem_univ _
  retract_toFun z := by
    rw [Homeomorph.symm_apply_apply, Sym.map_map]
    have hcomp : ((fun c : ℂ ↦ clampClosedBall2D (Complex.equivRealProdCLM c)) ∘
        fun y : Metric.closedBall (0 : ℝ × ℝ) 1 ↦ Complex.equivRealProdCLM.symm y.1) = id := by
      ext y <;> simp
    rw [hcomp]; exact Sym.map_id z

/-- Induced ENR fixed-point index on `Metric.closedBall (0 : ℝ × ℝ) 1` from
`instFixedPointIndexTheoryPi 2`. -/
noncomputable def closedBall2DIndex :
    (Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1) →
      Set (Metric.closedBall (0 : ℝ × ℝ) 1) → ℤ :=
  closedBall2DRetraction.shrunkFixedPointIndex fixedPointIndex

/-- Induced ENR fixed-point index on `Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)` from
`instFixedPointIndexTheoryPi (2 * (n + 1))`. -/
noncomputable def symClosedBall2DIndex (n : ℕ) :
    (Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1) →
      Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)) →
        Set (Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)) → ℤ :=
  (symClosedBall2DRetraction n).shrunkFixedPointIndex fixedPointIndex

/-- `closedBall2DIndex` satisfies `IsFixedPointIndex`. -/
theorem isFixedPointIndex_closedBall2DIndex : IsFixedPointIndex closedBall2DIndex :=
  closedBall2DRetraction.isFixedPointIndex_shrunkFixedPointIndex instIsFixedPointIndex

/-- For every $n \in \mathbb{N}$, `symClosedBall2DIndex n` satisfies `IsFixedPointIndex`. -/
theorem isFixedPointIndex_symClosedBall2DIndex (n : ℕ) :
    IsFixedPointIndex (symClosedBall2DIndex n) :=
  (symClosedBall2DRetraction n).isFixedPointIndex_shrunkFixedPointIndex instIsFixedPointIndex

/-- Every continuous self-map $f$ of `Metric.closedBall (0 : ℝ × ℝ) 1` has global fixed-point
index $1$ under `closedBall2DIndex`. -/
theorem closedBall2DIndex_univ_eq_one
    {f : Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1} (hf : Continuous f) :
    closedBall2DIndex f univ = 1 := by
  have _ : CompactSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let H : ℝ → Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1 :=
    fun t y ↦ clampClosedBall2D (((1 : ℝ) - projIcc 0 1 zero_le_one t) • (f y).1)
  have hcontH : Continuous fun q : ℝ × Metric.closedBall (0 : ℝ × ℝ) 1 ↦ H q.1 q.2 :=
    continuous_clampClosedBall2D.comp
      ((continuous_const.sub (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_fst))).smul
        (continuous_subtype_val.comp (hf.comp continuous_snd)))
  refine isFixedPointIndex_closedBall2DIndex.apply_univ_eq_one_of_nullhomotopic
    (c := clampClosedBall2D 0) hcontH (funext fun y ↦ ?_) (funext fun y ↦ ?_)
  · dsimp only [H]; rw [projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc 0 1)]; simp
  · dsimp only [H]; rw [projIcc_of_mem _ (by norm_num : (1 : ℝ) ∈ Icc 0 1)]; simp

/-- Every continuous self-map of `Metric.closedBall (0 : ℝ × ℝ) 1` admits a fixed point. -/
theorem exists_fixedPt_closedBall2D
    {f : Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1} (hf : Continuous f) :
    ∃ y : Metric.closedBall (0 : ℝ × ℝ) 1, f y = y := by
  have _ : CompactSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  by_contra hno; push Not at hno
  have h0 : closedBall2DIndex f univ = 0 :=
    isFixedPointIndex_closedBall2DIndex.apply_eq_zero_of_disjoint
      (isIterateAdmissiblePair_univ_of_compactSpace hf)
      (eq_empty_iff_forall_notMem.mpr fun y ⟨hfy, _⟩ ↦ hno y hfy)
  linarith [closedBall2DIndex_univ_eq_one hf]

/-- For every $n \in \mathbb{N}$, the identity map on
`Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)` has global fixed-point index $1$. -/
theorem symClosedBall2DIndex_id_univ_eq_one (n : ℕ) :
    symClosedBall2DIndex n id univ = 1 := by
  have _ : CompactSpace (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let h : ℝ → Metric.closedBall (0 : ℝ × ℝ) 1 → Metric.closedBall (0 : ℝ × ℝ) 1 :=
    fun t y ↦ clampClosedBall2D (((1 : ℝ) - projIcc 0 1 zero_le_one t) • y.1)
  have hcont_h : Continuous fun q : ℝ × Metric.closedBall (0 : ℝ × ℝ) 1 ↦ h q.1 q.2 :=
    continuous_clampClosedBall2D.comp
      ((continuous_const.sub (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_fst))).smul
        (continuous_subtype_val.comp continuous_snd))
  have hc0 : h 0 = id := funext fun y ↦ by
    dsimp only [h]; rw [projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc 0 1)]; simp
  have hc1 : h 1 = fun _ ↦ clampClosedBall2D 0 := funext fun y ↦ by
    dsimp only [h]; rw [projIcc_of_mem _ (by norm_num : (1 : ℝ) ∈ Icc 0 1)]; simp
  refine (isFixedPointIndex_symClosedBall2DIndex n).apply_univ_eq_one_of_nullhomotopic
    (c := Sym.replicate (n + 1) (clampClosedBall2D 0))
    (H := fun t z ↦ Sym.map (h t) z) (continuous_sym_map_uncurry hcont_h)
    (funext fun z ↦ by rw [hc0]; exact Sym.map_id z)
    (funext fun z ↦ ?_)
  obtain ⟨tup, rfl⟩ := Sym.ofFn_surjective z
  rw [hc1, Sym.map_ofFn, PaperLib.Sym.replicate_eq_ofFn]; rfl

/-- On `Sym (Metric.closedBall (0 : ℝ × ℝ) 1) (n + 1)`, the global identity index equals $1 =
\chi_{\mathrm{Mac}}(1, n + 1)$. -/
theorem symClosedBall2DIndex_id_univ_eq_macdonald (n : ℕ) :
    symClosedBall2DIndex n id univ = macdonaldSymmetricProductEulerChar 1 (n + 1) := by
  rw [symClosedBall2DIndex_id_univ_eq_one, macdonaldSymmetricProductEulerChar_one_left]

end ClosedSquareAndSymmetricPowerRealizations

end PaperLib.Dynamics
