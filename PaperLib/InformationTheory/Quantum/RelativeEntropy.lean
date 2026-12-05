module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Relative Entropy for Positive Linear Functionals on C⋆-Algebras

Kosaki's finite-step variational definition of quantum relative entropy `S(φ, ψ)` for positive
linear functionals on a unital complex C⋆-algebra under standard Lean axioms: core properties
(nonnegativity, self-vanishing, data processing, `⋆`-isomorphism invariance, monotone dense-net
limits), agreement with `Matrix.relativeEntropy` and `Matrix.quantumMutualInfo`, and witnesses.
-/

public section
noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### Section 1: Pullbacks of Positive Linear Maps -/

namespace PositiveLinearMap

section Pullback
variable {A B C : Type*}
  [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [PartialOrder B] [StarOrderedRing B] [Algebra ℂ B]
  [Ring C] [StarRing C] [PartialOrder C] [StarOrderedRing C] [Algebra ℂ C]

private lemma starAlgHom_monotone (ι : B →⋆ₐ[ℂ] A) : Monotone ι := by
  intro x y hxy; rw [← sub_nonneg, StarOrderedRing.nonneg_iff] at hxy ⊢; rw [← map_sub]
  refine AddSubmonoid.closure_induction (fun _ ⟨s, hs⟩ ↦ ?_)
    (by simp only [map_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb) hxy
  rw [← hs, map_mul, map_star]; exact AddSubmonoid.subset_closure ⟨ι s, rfl⟩

/-- Pull a positive linear functional back along a unital `⋆`-algebra homomorphism. -/
def compStarAlgHom (φ : A →ₚ[ℂ] ℂ) (ι : B →⋆ₐ[ℂ] A) : B →ₚ[ℂ] ℂ where
  toLinearMap := φ.toLinearMap.comp ι.toAlgHom.toLinearMap
  monotone' := φ.monotone'.comp (starAlgHom_monotone ι)

/-- Definitional expansion of `PositiveLinearMap.compStarAlgHom`. -/
theorem compStarAlgHom_def (φ : A →ₚ[ℂ] ℂ) (ι : B →⋆ₐ[ℂ] A) :
    (φ.compStarAlgHom ι).toLinearMap = φ.toLinearMap.comp ι.toAlgHom.toLinearMap := by rfl

/-- Pointwise evaluation of `PositiveLinearMap.compStarAlgHom`. -/
@[simp] theorem compStarAlgHom_apply (φ : A →ₚ[ℂ] ℂ) (ι : B →⋆ₐ[ℂ] A) (b : B) :
    φ.compStarAlgHom ι b = φ (ι b) := by rfl

/-- Pulling back along the identity `⋆`-homomorphism is the identity. -/
@[simp] theorem compStarAlgHom_id (φ : A →ₚ[ℂ] ℂ) :
    φ.compStarAlgHom (StarAlgHom.id ℂ A) = φ := by ext; simp

/-- Pulling back along a composition of `⋆`-homomorphisms factors through the two pullbacks. -/
theorem compStarAlgHom_comp (φ : A →ₚ[ℂ] ℂ) (ι₂ : B →⋆ₐ[ℂ] A) (ι₁ : C →⋆ₐ[ℂ] B) :
    φ.compStarAlgHom (ι₂.comp ι₁) = (φ.compStarAlgHom ι₂).compStarAlgHom ι₁ := by ext; simp
end Pullback

section SubalgebraPullback
variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [Algebra ℂ A] [StarModule ℂ A]
/-- Restrict a positive linear functional to a unital `⋆`-subalgebra. -/
def compSubalgebra (φ : A →ₚ[ℂ] ℂ) (S : StarSubalgebra ℂ A) : S →ₚ[ℂ] ℂ where
  toLinearMap := φ.toLinearMap.comp S.subtype.toAlgHom.toLinearMap
  monotone' _ _ h := φ.monotone' h

/-- Definitional expansion of `PositiveLinearMap.compSubalgebra`. -/
theorem compSubalgebra_def (φ : A →ₚ[ℂ] ℂ) (S : StarSubalgebra ℂ A) :
    (φ.compSubalgebra S).toLinearMap =
      φ.toLinearMap.comp S.subtype.toAlgHom.toLinearMap := by rfl

/-- Pointwise evaluation of `PositiveLinearMap.compSubalgebra`. -/
@[simp] theorem compSubalgebra_apply (φ : A →ₚ[ℂ] ℂ) (S : StarSubalgebra ℂ A) (x : S) :
    φ.compSubalgebra S x = φ (x : A) := by rfl
end SubalgebraPullback

end PositiveLinearMap

/-! ### Section 2: Kosaki Variational Formula and C⋆-Relative Entropy -/

namespace CStarAlgebra

section Definitions
/-- Predicate asserting that `t : Fin (m + 1) → ℝ` is a Kosaki partition grid. -/
structure IsKosakiGrid {m : ℕ} (t : Fin (m + 1) → ℝ) : Prop where
  /-- A Kosaki grid has at least one subinterval. -/
  one_le : 1 ≤ m
  /-- The initial node of a Kosaki grid is strictly positive. -/
  zero_pos : 0 < t 0
  /-- The nodes of a Kosaki grid are strictly increasing. -/
  strictMono : StrictMono t

/-- Characterization of `CStarAlgebra.IsKosakiGrid`. -/
@[simp] theorem isKosakiGrid_iff {m : ℕ} {t : Fin (m + 1) → ℝ} :
    IsKosakiGrid t ↔ 1 ≤ m ∧ 0 < t 0 ∧ StrictMono t :=
  ⟨fun ht ↦ ⟨ht.one_le, ht.zero_pos, ht.strictMono⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Definitional expansion of `CStarAlgebra.IsKosakiGrid`. -/
theorem isKosakiGrid_def {m : ℕ} (t : Fin (m + 1) → ℝ) :
    IsKosakiGrid t = (1 ≤ m ∧ 0 < t 0 ∧ StrictMono t) := propext isKosakiGrid_iff

/-- Every node of a Kosaki grid is strictly positive. -/
theorem IsKosakiGrid.pos {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : IsKosakiGrid t)
    (i : Fin (m + 1)) : 0 < t i :=
  ht.zero_pos.trans_le (ht.strictMono.monotone (Fin.zero_le i))

/-- Adjacent nodes of a Kosaki grid are strictly increasing. -/
theorem IsKosakiGrid.lt_succ {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : IsKosakiGrid t)
    (k : Fin m) : t k.castSucc < t k.succ := ht.strictMono Fin.castSucc_lt_succ

/-- The initial node of a Kosaki grid is strictly less than the final node. -/
theorem IsKosakiGrid.zero_lt_last {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht : IsKosakiGrid t) : t 0 < t (Fin.last m) :=
  ht.strictMono (Fin.lt_def.mpr (by simpa using Nat.lt_of_lt_of_le zero_lt_one ht.one_le))

private lemma isKosakiGrid_two : IsKosakiGrid (fun i : Fin 2 ↦ (i : ℝ) + 1) :=
  ⟨le_rfl, by simp, fun i j hij ↦ by simpa using Nat.cast_lt (α := ℝ).mpr hij⟩

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [Module ℂ A]

/-- The finite-step Kosaki variational functional on partition `t` and test elements `x`. -/
def kosakiStepSum (φ ψ : A →ₚ[ℂ] ℂ) (m : ℕ) (t : Fin (m + 1) → ℝ) (x : Fin m → A) : ℝ :=
  -(φ 1).re * Real.log (t 0) - (ψ 1).re * (t (Fin.last m))⁻¹ - ∑ k : Fin m,
    ((φ (star (x k) * x k)).re * Real.log (t k.succ / t k.castSucc) +
      (ψ ((1 - x k) * star (1 - x k))).re * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹))

/-- Definitional expansion of `CStarAlgebra.kosakiStepSum`. -/
theorem kosakiStepSum_def : (kosakiStepSum (A := A)) = fun φ ψ m t x ↦
    -(φ 1).re * Real.log (t 0) - (ψ 1).re * (t (Fin.last m))⁻¹ - ∑ k : Fin m,
      ((φ (star (x k) * x k)).re * Real.log (t k.succ / t k.castSucc) +
        (ψ ((1 - x k) * star (1 - x k))).re * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) := by rfl

/-- Pointwise evaluation of `CStarAlgebra.kosakiStepSum`. -/
@[simp] theorem kosakiStepSum_apply (φ ψ : A →ₚ[ℂ] ℂ) (m : ℕ) (t : Fin (m + 1) → ℝ)
    (x : Fin m → A) : kosakiStepSum φ ψ m t x = -(φ 1).re * Real.log (t 0) -
      (ψ 1).re * (t (Fin.last m))⁻¹ - ∑ k : Fin m, ((φ (star (x k) * x k)).re *
        Real.log (t k.succ / t k.castSucc) + (ψ ((1 - x k) * star (1 - x k))).re *
          ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) := by rfl

/-- Kosaki's variational relative entropy `S(φ, ψ) ∈ EReal` of two positive functionals. -/
def cstarRelativeEntropy (φ ψ : A →ₚ[ℂ] ℂ) : EReal :=
  ⨆ p : Σ m : ℕ, {t : Fin (m + 1) → ℝ // IsKosakiGrid t} × (Fin m → A),
    (kosakiStepSum φ ψ p.1 p.2.1.1 p.2.2 : EReal)

/-- Definitional expansion of `CStarAlgebra.cstarRelativeEntropy`. -/
theorem cstarRelativeEntropy_def : (cstarRelativeEntropy (A := A)) = fun φ ψ ↦
    ⨆ p : Σ m : ℕ, {t : Fin (m + 1) → ℝ // IsKosakiGrid t} × (Fin m → A),
      (kosakiStepSum φ ψ p.1 p.2.1.1 p.2.2 : EReal) := by rfl

/-- Applied expansion of `CStarAlgebra.cstarRelativeEntropy`. -/
theorem cstarRelativeEntropy_apply (φ ψ : A →ₚ[ℂ] ℂ) : cstarRelativeEntropy φ ψ =
    ⨆ p : Σ m : ℕ, {t : Fin (m + 1) → ℝ // IsKosakiGrid t} × (Fin m → A),
      (kosakiStepSum φ ψ p.1 p.2.1.1 p.2.2 : EReal) := by rfl

/-- Every Kosaki step sum is a lower bound for `cstarRelativeEntropy`. -/
theorem le_cstarRelativeEntropy {φ ψ : A →ₚ[ℂ] ℂ} {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht : IsKosakiGrid t) (x : Fin m → A) :
    (kosakiStepSum φ ψ m t x : EReal) ≤ cstarRelativeEntropy φ ψ :=
  le_iSup (fun p : Σ m : ℕ, {t : Fin (m + 1) → ℝ // IsKosakiGrid t} × (Fin m → A) ↦
    (kosakiStepSum φ ψ p.1 p.2.1.1 p.2.2 : EReal)) ⟨m, ⟨t, ht⟩, x⟩

/-- Universal characterization of upper bounds on `cstarRelativeEntropy`. -/
theorem cstarRelativeEntropy_le {φ ψ : A →ₚ[ℂ] ℂ} {c : EReal}
    (h : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), IsKosakiGrid t → ∀ x : Fin m → A,
      (kosakiStepSum φ ψ m t x : EReal) ≤ c) : cstarRelativeEntropy φ ψ ≤ c :=
  iSup_le fun p ↦ h p.1 p.2.1.1 p.2.1.2 p.2.2

/-- Characterization of `cstarRelativeEntropy φ ψ ≤ c`. -/
theorem cstarRelativeEntropy_le_iff {φ ψ : A →ₚ[ℂ] ℂ} {c : EReal} :
    cstarRelativeEntropy φ ψ ≤ c ↔ ∀ (m : ℕ) (t : Fin (m + 1) → ℝ), IsKosakiGrid t →
      ∀ x : Fin m → A, (kosakiStepSum φ ψ m t x : EReal) ≤ c :=
  ⟨fun hc _ _ ht x ↦ (le_cstarRelativeEntropy ht x).trans hc, cstarRelativeEntropy_le⟩

/-- `cstarRelativeEntropy` is never `⊥`. -/
theorem bot_lt_cstarRelativeEntropy (φ ψ : A →ₚ[ℂ] ℂ) : ⊥ < cstarRelativeEntropy φ ψ :=
  (EReal.bot_lt_coe _).trans_le (le_cstarRelativeEntropy isKosakiGrid_two (fun _ ↦ 0))

/-- Relative entropy of a positive functional `φ` against a reference product state `ψProd`. -/
def cstarMutualInfo (φ ψProd : A →ₚ[ℂ] ℂ) : EReal := cstarRelativeEntropy φ ψProd

/-- Definitional expansion of `CStarAlgebra.cstarMutualInfo`. -/
theorem cstarMutualInfo_def (φ ψProd : A →ₚ[ℂ] ℂ) :
    cstarMutualInfo φ ψProd = cstarRelativeEntropy φ ψProd := by rfl

/-- Pointwise simplification of `CStarAlgebra.cstarMutualInfo`. -/
@[simp] theorem cstarMutualInfo_apply (φ ψProd : A →ₚ[ℂ] ℂ) :
    cstarMutualInfo φ ψProd = cstarRelativeEntropy φ ψProd := by rfl
end Definitions

/-! ### Section 3: Nonnegativity, Self-Entropy, Data Processing, and Net Approximation -/

section CoreTheorems

private lemma fin_sum_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ k : Fin m, (f k.succ - f k.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.succ_last]; have h := ih (fun i ↦ f i.castSucc)
    change ∑ k : Fin m, (f k.succ.castSucc - f k.castSucc.castSucc) +
      (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = f (Fin.last (m + 1)) - f 0
    rw [h, Fin.castSucc_zero]; ring

private lemma ereal_le_of_forall_sub_le {r : ℝ} {s : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((r - ε : ℝ) : EReal) ≤ s) : (r : EReal) ≤ s := by
  induction s with
  | bot => exact absurd (le_bot_iff.mp (h 1 one_pos)) (EReal.coe_ne_bot _)
  | coe x =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [EReal.coe_le_coe_iff.mp (h ε hε)])
  | top => exact le_top

private lemma re_map_one_nonneg {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] (φ : A →ₚ[ℂ] ℂ) : 0 ≤ (φ 1).re :=
  (Complex.nonneg_iff.mp (φ.map_nonneg (by simp))).1

private lemma kosakiScalarStep_ge {a b t₀ t₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t₁) (z : ℂ) :
    a * (Real.log (a * t₁ / (a * t₁ + b)) - Real.log (a * t₀ / (a * t₀ + b))) ≤
      a * ‖z‖ ^ 2 * Real.log (t₁ / t₀) + b * ‖1 - z‖ ^ 2 * (t₀⁻¹ - t₁⁻¹) := by
  set x := a * t₀ / b; set y := a * t₁ / b; set r := z.re
  have hx : 0 < x := by positivity
  have hxy : x ≤ y := by dsimp [x, y]; gcongr
  have hy0 := hx.trans_le hxy
  have hre1 : r ^ 2 ≤ ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have hre2 : (1 - r) ^ 2 ≤ ‖1 - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [r]; nlinarith [mul_self_nonneg z.im]
  set F : ℝ → ℝ := fun s ↦ r ^ 2 * Real.log s - (1 - r) ^ 2 * s⁻¹ - Real.log s + Real.log (s + 1)
  set F' : ℝ → ℝ := fun s ↦ r ^ 2 * s⁻¹ + (1 - r) ^ 2 * (s ^ 2)⁻¹ - s⁻¹ + (s + 1)⁻¹
  have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt F (F' s) s := by
    convert (((Real.hasDerivAt_log hs.ne').const_mul (r ^ 2)).sub ((hasDerivAt_inv
      hs.ne').const_mul ((1 - r) ^ 2))).sub (Real.hasDerivAt_log hs.ne') |>.add (by
        simpa using (Real.hasDerivAt_log (by linarith : s + 1 ≠ 0)).comp_add_const s 1) using 1
    dsimp [F']; ring
  have hFy : F x ≤ F y := monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Ici x)
    (fun s hs ↦ (hderiv s (hx.trans_le hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (by rw [interior_Ici] at hs; exact hx.trans hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Ici] at hs; have hs0 := hx.trans hs; dsimp [F']
      rw [show r ^ 2 * s⁻¹ + (1 - r) ^ 2 * (s ^ 2)⁻¹ - s⁻¹ + (s + 1)⁻¹ =
        ((s + 1) * r - 1) ^ 2 / (s ^ 2 * (s + 1)) by field_simp; ring]; positivity)
    le_rfl hxy hxy
  have hF_eval : a * (F y - F x) = a * r ^ 2 * Real.log (t₁ / t₀) + b * (1 - r) ^ 2 *
      (t₀⁻¹ - t₁⁻¹) - a * (Real.log (a * t₁ / (a * t₁ + b)) -
        Real.log (a * t₀ / (a * t₀ + b))) := by
    rw [show Real.log (t₁ / t₀) = Real.log y - Real.log x by
        rw [← Real.log_div hy0.ne' hx.ne']; congr 1; dsimp [x, y]; field_simp,
      show Real.log (a * t₁ / (a * t₁ + b)) - Real.log (a * t₀ / (a * t₀ + b)) = Real.log y -
          Real.log (y + 1) - (Real.log x - Real.log (x + 1)) by
        rw [show a * t₁ / (a * t₁ + b) = y / (y + 1) by dsimp [y]; field_simp,
          show a * t₀ / (a * t₀ + b) = x / (x + 1) by dsimp [x]; field_simp,
          Real.log_div hy0.ne' (by positivity), Real.log_div hx.ne' (by positivity)]]
    dsimp [F]; have h3 : a * (x⁻¹ - y⁻¹) = b * (t₀⁻¹ - t₁⁻¹) := by dsimp [x, y]; field_simp
    linear_combination (1 - r) ^ 2 * h3
  have hlog_nn := Real.log_nonneg ((one_le_div ht₀).mpr ht)
  have hinv_nn := sub_nonneg.mpr (inv_anti₀ ht₀ ht)
  linarith [mul_nonneg ha.le (sub_nonneg.mpr hFy), show a * r ^ 2 * Real.log (t₁ / t₀) +
    b * (1 - r) ^ 2 * (t₀⁻¹ - t₁⁻¹) ≤ a * ‖z‖ ^ 2 * Real.log (t₁ / t₀) +
      b * ‖1 - z‖ ^ 2 * (t₀⁻¹ - t₁⁻¹) by gcongr]

private lemma kosakiScalarGrid_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ}
    {t : Fin (m + 1) → ℝ} (ht : IsKosakiGrid t) (z : Fin m → ℂ) :
    -a * Real.log (t 0) - b * (t (Fin.last m))⁻¹ - ∑ k : Fin m, (a * ‖z k‖ ^ 2 * Real.log
      (t k.succ / t k.castSucc) + b * ‖1 - z k‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) ≤
      a * Real.log a - a * Real.log b := by
  have hm0 : 0 < t (Fin.last m) := ht.pos _; have h00 : 0 < t 0 := ht.pos 0
  have htele : a * (Real.log (a * t (Fin.last m) / (a * t (Fin.last m) + b)) -
      Real.log (a * t 0 / (a * t 0 + b))) ≤ ∑ k : Fin m, (a * ‖z k‖ ^ 2 * Real.log
        (t k.succ / t k.castSucc) + b * ‖1 - z k‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) := by
    rw [← fin_sum_sub (fun i ↦ Real.log (a * t i / (a * t i + b))), Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ kosakiScalarStep_ge ha hb (ht.pos _) (ht.lt_succ k).le _
  rw [show a * t (Fin.last m) / (a * t (Fin.last m) + b) = (1 + b / (a * t (Fin.last m)))⁻¹ by
      field_simp [ha.ne', hm0.ne'], Real.log_inv,
    Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' h00.ne'] at htele
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (by positivity : 0 < 1 + b / (a * t (Fin.last m)))) ha.le,
    mul_le_mul_of_nonneg_left (Real.log_le_log hb (by linarith [mul_pos ha h00] :
      b ≤ a * t 0 + b)) ha.le, (by field_simp [ha.ne', hm0.ne']; ring :
      a * (1 + b / (a * t (Fin.last m)) - 1) = b * (t (Fin.last m))⁻¹)]

private def kosakiGeomGrid (t₀ : ℝ) (K N : ℕ) : Fin (K * N + 1) → ℝ :=
  fun k ↦ t₀ * (1 + (N : ℝ)⁻¹) ^ (k : ℕ)

private lemma isKosakiGrid_kosakiGeomGrid {t₀ : ℝ} (ht₀ : 0 < t₀) {K N : ℕ}
    (hK : 1 ≤ K) (hN : 1 ≤ N) : IsKosakiGrid (kosakiGeomGrid t₀ K N) :=
  ⟨by nlinarith, by simp [kosakiGeomGrid, ht₀], fun i j hij ↦ mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by linarith [show (0 : ℝ) < (N : ℝ)⁻¹ by positivity]) hij) ht₀⟩

private lemma kosakiGeomGrid_last_ge {t₀ : ℝ} (ht₀ : 0 < t₀) {K N : ℕ} (hN : 1 ≤ N) :
    t₀ * (1 + (K : ℝ)) ≤ kosakiGeomGrid t₀ K N (Fin.last (K * N)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbern := one_add_mul_le_pow (by linarith [show (0 : ℝ) < (N : ℝ)⁻¹ by positivity] :
    (-2 : ℝ) ≤ (N : ℝ)⁻¹) (K * N)
  rw [show ((K * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = (K : ℝ) by push_cast; field_simp [hN0]] at hbern
  simpa [kosakiGeomGrid] using mul_le_mul_of_nonneg_left hbern ht₀.le

private lemma geomStep_error {u r : ℝ} (hu : 0 < u) (hr : 1 < r) :
    (1 + u)⁻¹ ^ 2 * Real.log r + u * (1 + u)⁻¹ ^ 2 * (1 - r⁻¹) -
      (Real.log (r * u / (1 + r * u)) - Real.log (u / (1 + u))) ≤ (r - 1) ^ 2 / r := by
  have hr0 := zero_lt_one.trans hr; have h1u : 0 < 1 + u := by linarith
  have h1ru : 0 < 1 + r * u := by positivity
  have hlogr : 1 - r⁻¹ ≤ Real.log r := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0); rw [Real.log_inv] at h; linarith
  rw [show Real.log (r * u / (1 + r * u)) - Real.log (u / (1 + u)) = Real.log r -
      Real.log ((1 + r * u) / (1 + u)) by
    rw [Real.log_div (by positivity) h1ru.ne', Real.log_div hu.ne' h1u.ne',
      Real.log_mul hr0.ne' hu.ne', Real.log_div h1ru.ne' h1u.ne']; ring]
  have h1 := mul_le_mul_of_nonpos_left hlogr (sub_nonpos.mpr
    (show (1 + u)⁻¹ ^ 2 ≤ 1 by rw [inv_pow]; exact inv_le_one_of_one_le₀ (by nlinarith)))
  linarith [Real.log_le_sub_one_of_pos (div_pos h1ru h1u), mul_le_of_le_one_right
    (by positivity : 0 ≤ (r - 1) ^ 2 / r) ((div_le_one h1u).mpr (by linarith : u ≤ 1 + u)),
    (by field_simp; ring : (1 + r * u) / (1 + u) - 1 = (r - 1) * u / (1 + u)),
    (by field_simp; ring : ((1 + u)⁻¹ ^ 2 - 1) * (1 - r⁻¹) + u * (1 + u)⁻¹ ^ 2 * (1 - r⁻¹) +
      (r - 1) * u / (1 + u) = (r - 1) ^ 2 / r * (u / (1 + u)))]

private lemma kosakiGeomGrid_scalar_lower {a b t₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht₀ : 0 < t₀)
    {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    let t := kosakiGeomGrid t₀ K N
    (a * Real.log a - a * Real.log b) - b * (t (Fin.last (K * N)))⁻¹ - a ^ 2 / b * t₀ -
        a * ((K : ℝ) / (N : ℝ)) ≤
      -a * Real.log (t 0) - b * (t (Fin.last (K * N)))⁻¹ - ∑ k : Fin (K * N),
        (a * (b / (a * t k.castSucc + b)) ^ 2 * Real.log (t k.succ / t k.castSucc) +
         b * (1 - b / (a * t k.castSucc + b)) ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) := by
  intro t; set r : ℝ := 1 + (N : ℝ)⁻¹
  have hr1 : 1 < r := by linarith [show (0 : ℝ) < (N : ℝ)⁻¹ by positivity]
  have hr0 := zero_lt_one.trans hr1; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht := isKosakiGrid_kosakiGeomGrid ht₀ hK hN
  have hsucc (k : Fin (K * N)) : t k.succ = r * t k.castSucc := by
    dsimp [t, kosakiGeomGrid]; simp [pow_succ]; ring
  have herr : ((K * N : ℕ) : ℝ) * ((r - 1) ^ 2 / r) ≤ (K : ℝ) / (N : ℝ) := by
    rw [show ((K * N : ℕ) : ℝ) * ((r - 1) ^ 2 / r) = (K : ℝ) / (N : ℝ) * (1 / r) by
      dsimp [r]; push_cast; field_simp [hN0]; ring]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hr1.le hr0.le)
  have hterm (k : Fin (K * N)) : a * (b / (a * t k.castSucc + b)) ^ 2 * Real.log (t k.succ /
      t k.castSucc) + b * (1 - b / (a * t k.castSucc + b)) ^ 2 * ((t k.castSucc)⁻¹ -
      (t k.succ)⁻¹) ≤ a * ((Real.log (a * t k.succ / (a * t k.succ + b)) - Real.log
        (a * t k.castSucc / (a * t k.castSucc + b))) + (r - 1) ^ 2 / r) := by
    set u := a * t k.castSucc / b; have htk0 : 0 < t k.castSucc := ht.pos _
    have hu : 0 < u := by positivity
    rw [show 1 - b / (a * t k.castSucc + b) = u * (1 + u)⁻¹ by dsimp [u]; field_simp [hb.ne']; ring,
      show b / (a * t k.castSucc + b) = (1 + u)⁻¹ by dsimp [u]; field_simp [hb.ne']; ring,
      show t k.succ / t k.castSucc = r by rw [hsucc k]; field_simp [htk0.ne'],
      show b * (u * (1 + u)⁻¹) ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹) =
        a * (u * (1 + u)⁻¹ ^ 2 * (1 - r⁻¹)) by
        rw [hsucc k]; dsimp [u]; field_simp [htk0.ne', hr0.ne', hb.ne'],
      show a * t k.succ / (a * t k.succ + b) = r * u / (1 + r * u) by
        rw [hsucc k]; dsimp [u]; field_simp [hb.ne']; ring,
      show a * t k.castSucc / (a * t k.castSucc + b) = u / (1 + u) by
        dsimp [u]; field_simp [hb.ne']; ring]
    nlinarith [mul_le_mul_of_nonneg_left (geomStep_error hu hr1) ha.le]
  have hsum : ∑ k : Fin (K * N), (a * (b / (a * t k.castSucc + b)) ^ 2 * Real.log
      (t k.succ / t k.castSucc) + b * (1 - b / (a * t k.castSucc + b)) ^ 2 *
        ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) ≤
      a * (Real.log (a * t (Fin.last (K * N)) / (a * t (Fin.last (K * N)) + b)) -
        Real.log (a * t 0 / (a * t 0 + b)) + ((K * N : ℕ) : ℝ) * ((r - 1) ^ 2 / r)) := by
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, fin_sum_sub (fun i ↦ Real.log (a * t i / (a * t i + b)))]
  have htm0 : 0 < t (Fin.last (K * N)) := ht.pos _
  have ht00 : t 0 = t₀ := by simp [t, kosakiGeomGrid]
  rw [show a * t (Fin.last (K * N)) / (a * t (Fin.last (K * N)) + b) =
      a / (a + b / t (Fin.last (K * N))) by field_simp [htm0.ne'],
    Real.log_div ha.ne' (by positivity), ht00, Real.log_div (by positivity) (by positivity),
    Real.log_mul ha.ne' ht₀.ne'] at hsum
  have hB : a * (Real.log (a * t₀ + b) - Real.log b) ≤ a ^ 2 / b * t₀ := by
    rw [← Real.log_div (by positivity) hb.ne']
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos (by positivity : 0 < a * t₀ + b) hb)) ha.le,
      (by field_simp; ring : a * ((a * t₀ + b) / b - 1) = a ^ 2 / b * t₀)]
  rw [ht00]; linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr
    (Real.log_le_log ha (by linarith [div_pos hb htm0] : a ≤ a + b / t (Fin.last (K * N))))),
    mul_le_mul_of_nonneg_left herr ha.le]

private lemma exists_kosakiGeomGrid_params {ε M₁ M₂ C₀ : ℝ} (hε : 0 < ε) (hM₁ : 0 ≤ M₁)
    (hC₀ : 0 ≤ C₀) : ∃ (t₀ : ℝ) (K N : ℕ), 0 < t₀ ∧ 1 ≤ K ∧ 1 ≤ N ∧
      M₁ * (kosakiGeomGrid t₀ K N (Fin.last (K * N)))⁻¹ ≤ ε / 3 ∧
      C₀ * t₀ ≤ ε / 3 ∧ M₂ * ((K : ℝ) / (N : ℝ)) ≤ ε / 3 := by
  let t₀ := ε / (3 * (C₀ + 1)); have ht₀ : 0 < t₀ := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (M₁ / (t₀ * (ε / 3))); let K := max K₀ 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M₂ * (K : ℝ) / (ε / 3)); let N := max N₀ 1
  have hK1 : 1 ≤ K := le_max_right _ _; have hN1 : 1 ≤ N := le_max_right _ _
  have hK0' : (K₀ : ℝ) ≤ K := Nat.cast_le.mpr (le_max_left K₀ 1)
  have hN0' : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_left N₀ 1)
  refine ⟨t₀, K, N, ht₀, hK1, hN1, ?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv]; refine (div_le_div_of_nonneg_left hM₁ (by positivity)
      ((mul_le_mul_of_nonneg_left (by linarith : (K : ℝ) ≤ 1 + (K : ℝ)) ht₀.le).trans
        (kosakiGeomGrid_last_ge ht₀ hN1))).trans ((div_le_iff₀ (by positivity)).mpr <| by
      linarith [(div_lt_iff₀ (by positivity : 0 < t₀ * (ε / 3))).mp (hK₀.trans_le hK0')])
  · exact (mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ C₀ + 1) ht₀.le).trans_eq
      (by dsimp [t₀]; field_simp [show (C₀ + 1 : ℝ) ≠ 0 by positivity])
  · rw [← mul_div_assoc]; exact (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mpr <| by
      linarith [(div_lt_iff₀ (by positivity : 0 < ε / 3)).mp (hN₀.trans_le hN0')]

section EqualMass
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Nonnegativity of C⋆-relative entropy whenever `(φ 1).re = (ψ 1).re`. -/
theorem cstarRelativeEntropy_nonneg_of_re_eq {φ ψ : A →ₚ[ℂ] ℂ}
    (h : (φ 1).re = (ψ 1).re) : 0 ≤ cstarRelativeEntropy φ ψ := by
  rw [← EReal.coe_zero]; refine ereal_le_of_forall_sub_le fun ε hε ↦ ?_; set c := (φ 1).re
  rcases (re_map_one_nonneg φ).eq_or_lt with hc | hc_pos
  · exact (EReal.coe_le_coe_iff.mpr (by
      simp [kosakiStepSum_apply, show (φ 1).re = 0 from hc.symm,
        show (ψ 1).re = 0 from h.symm.trans hc.symm]; linarith)).trans
      (le_cstarRelativeEntropy isKosakiGrid_two (fun _ ↦ 0))
  · obtain ⟨t₀, K, N, ht₀, hK, hN, h1, h2, h3⟩ :=
      exists_kosakiGeomGrid_params hε hc_pos.le hc_pos.le (M₂ := c)
    let t := kosakiGeomGrid t₀ K N
    let x : Fin (K * N) → A := fun k ↦ (c / (c * t k.castSucc + c)) • 1
    have heval : kosakiStepSum φ ψ (K * N) t x = -c * Real.log (t 0) - c * (t (Fin.last (K * N)))⁻¹
        - ∑ k : Fin (K * N), (c * (c / (c * t k.castSucc + c)) ^ 2 * Real.log (t k.succ /
            t k.castSucc) + c * (1 - c / (c * t k.castSucc + c)) ^ 2 *
            ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) := by
      rw [kosakiStepSum_apply, show (φ 1).re = c from rfl, show (ψ 1).re = c from h.symm]
      congr 2; ext k; set s := c / (c * t k.castSucc + c)
      have h1' : star (x k) * x k = ((s ^ 2 : ℝ) : ℂ) • (1 : A) := by
        dsimp [x, s]; rw [star_smul, star_trivial, star_one, smul_mul_smul_comm, mul_one, ← sq]
      have h2' : (1 - x k) * star (1 - x k) = (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : A) := by
        rw [show (1 : A) - x k = (1 - s) • (1 : A) by dsimp [x, s]; rw [sub_smul, one_smul],
          star_smul, star_trivial, star_one, smul_mul_smul_comm, mul_one, ← sq]; rfl
      rw [h1', h2', map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, ← h]; dsimp [c]; ring
    exact (EReal.coe_le_coe_iff.mpr (by
      rw [heval]; linarith [kosakiGeomGrid_scalar_lower hc_pos hc_pos ht₀ hK hN,
        (by field_simp [hc_pos.ne'] : c ^ 2 / c * t₀ = c * t₀), sub_self (c * Real.log c)])).trans
      (le_cstarRelativeEntropy (isKosakiGrid_kosakiGeomGrid ht₀ hK hN) x)

/-- Nonnegativity of C⋆-relative entropy for normalized states (`φ 1 = 1` and `ψ 1 = 1`). -/
theorem cstarRelativeEntropy_nonneg_of_eq_one {φ ψ : A →ₚ[ℂ] ℂ}
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1) : 0 ≤ cstarRelativeEntropy φ ψ :=
  cstarRelativeEntropy_nonneg_of_re_eq (by rw [hφ, hψ])

/-- **Self-entropy vanishes:** `cstarRelativeEntropy φ φ = 0` for every positive functional `φ`. -/
@[simp] theorem cstarRelativeEntropy_self (φ : A →ₚ[ℂ] ℂ) : cstarRelativeEntropy φ φ = 0 := by
  refine le_antisymm ?_ (cstarRelativeEntropy_nonneg_of_re_eq rfl)
  rw [cstarRelativeEntropy_le_iff]; intro m t ht x; rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  set c := (φ 1).re; have hc0 := re_map_one_nonneg φ
  have hφ1_eq : φ 1 = (c : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (φ.map_nonneg (by simp))).2.symm
  have hnorm1 : ‖φ 1‖ = c := by rw [hφ1_eq, Complex.norm_real, Real.norm_of_nonneg hc0]
  rcases hc0.eq_or_lt with hc | hc_pos
  · have hc' : c = 0 := hc.symm
    have hzero : ∀ a : A, φ a = 0 := fun a ↦ by
      have hcs := PositiveLinearMap.norm_map_star_mul_sq_le φ 1 a
      simp only [star_one, one_mul, hnorm1] at hcs; rw [hc', zero_mul] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    simp [kosakiStepSum_apply, hzero]
  · have hre_norm {a : A} (ha : 0 ≤ a) : ‖φ a‖ = (φ a).re := by
      have hnn := Complex.nonneg_iff.mp (φ.map_nonneg ha)
      conv_lhs => rw [← Complex.re_add_im (φ a)]
      rw [hnn.2.symm, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
        Real.norm_of_nonneg hnn.1]
    have hstep (k : Fin m) : c * ‖φ (x k) / (c : ℂ)‖ ^ 2 * Real.log (t k.succ / t k.castSucc) +
        c * ‖1 - φ (x k) / (c : ℂ)‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹) ≤
        (φ (star (x k) * x k)).re * Real.log (t k.succ / t k.castSucc) +
          (φ ((1 - x k) * star (1 - x k))).re * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹) := by
      have hdiv1 : c * ‖φ (x k) / (c : ℂ)‖ ^ 2 ≤ (φ (star (x k) * x k)).re := by
        have hcs := PositiveLinearMap.norm_map_star_mul_sq_le φ 1 (x k)
        simp only [star_one, one_mul, hnorm1, hre_norm (star_mul_self_nonneg _)] at hcs
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_pow, mul_div_assoc',
          div_le_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith
      have hdiv2 : c * ‖1 - φ (x k) / (c : ℂ)‖ ^ 2 ≤ (φ ((1 - x k) * star (1 - x k))).re := by
        have hcs := PositiveLinearMap.norm_map_mul_star_sq_le φ (1 - x k) 1
        simp only [star_one, mul_one, hnorm1, hre_norm (mul_star_self_nonneg _)] at hcs
        rw [show 1 - φ (x k) / (c : ℂ) = φ (1 - x k) / (c : ℂ) by
          rw [map_sub, hφ1_eq, sub_div, div_self (Complex.ofReal_ne_zero.mpr hc_pos.ne')],
          norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_pow, mul_div_assoc',
          div_le_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith
      have hlog0 := Real.log_nonneg ((one_le_div (ht.pos _)).mpr (ht.lt_succ k).le)
      have hinv0 := sub_nonneg.mpr (inv_anti₀ (ht.pos _) (ht.lt_succ k).le); gcongr
    rw [kosakiStepSum_apply]
    linarith [kosakiScalarGrid_upper hc_pos hc_pos ht (fun k ↦ φ (x k) / (c : ℂ)),
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep k, sub_self (c * Real.log c)]
end EqualMass

section DataProcessing
variable {B A' : Type*}
  [Ring B] [StarRing B] [PartialOrder B] [StarOrderedRing B] [Algebra ℂ B]
  [Ring A'] [StarRing A'] [PartialOrder A'] [StarOrderedRing A'] [Algebra ℂ A']

/-- **Data-processing monotonicity under unital `⋆`-homomorphisms.** -/
theorem cstarRelativeEntropy_comp_le (φ ψ : A' →ₚ[ℂ] ℂ) (ι : B →⋆ₐ[ℂ] A') :
    cstarRelativeEntropy (φ.compStarAlgHom ι) (ψ.compStarAlgHom ι) ≤ cstarRelativeEntropy φ ψ :=
  cstarRelativeEntropy_le fun m t ht x ↦ (by
    rw [show kosakiStepSum (φ.compStarAlgHom ι) (ψ.compStarAlgHom ι) m t x =
      kosakiStepSum φ ψ m t (fun k ↦ ι (x k)) by
      simp [kosakiStepSum_apply, map_one, map_mul, map_star, map_sub]]
    exact le_cstarRelativeEntropy ht _)

/-- **Invariance under `⋆`-algebra equivalences.** -/
theorem cstarRelativeEntropy_starAlgEquiv (φ ψ : A' →ₚ[ℂ] ℂ) (e : B ≃⋆ₐ[ℂ] A') :
    cstarRelativeEntropy (φ.compStarAlgHom e.toStarAlgHom) (ψ.compStarAlgHom e.toStarAlgHom) =
      cstarRelativeEntropy φ ψ := by
  refine le_antisymm (cstarRelativeEntropy_comp_le φ ψ e.toStarAlgHom) ?_
  have hle := cstarRelativeEntropy_comp_le
    (φ.compStarAlgHom e.toStarAlgHom) (ψ.compStarAlgHom e.toStarAlgHom) e.symm.toStarAlgHom
  rwa [show (φ.compStarAlgHom e.toStarAlgHom).compStarAlgHom e.symm.toStarAlgHom = φ by ext; simp,
    show (ψ.compStarAlgHom e.toStarAlgHom).compStarAlgHom e.symm.toStarAlgHom = ψ by
      ext; simp] at hle

/-- Restricting states to a unital `⋆`-subalgebra cannot increase relative entropy. -/
theorem cstarRelativeEntropy_compSubalgebra_le {A : Type*}
    [Ring A] [StarRing A] [PartialOrder A] [Algebra ℂ A] [StarModule ℂ A]
    (φ ψ : A →ₚ[ℂ] ℂ) (S : StarSubalgebra ℂ A) :
    cstarRelativeEntropy (φ.compSubalgebra S) (ψ.compSubalgebra S) ≤ cstarRelativeEntropy φ ψ :=
  cstarRelativeEntropy_le fun m t ht x ↦ (by
    rw [show kosakiStepSum (φ.compSubalgebra S) (ψ.compSubalgebra S) m t x =
      kosakiStepSum φ ψ m t (fun k ↦ (x k : A)) by simp [kosakiStepSum_apply]]
    exact le_cstarRelativeEntropy ht _)

/-- Monotonicity of C⋆-relative entropy along inclusions of `⋆`-subalgebras. -/
theorem cstarRelativeEntropy_compSubalgebra_mono {A : Type*}
    [Ring A] [StarRing A] [PartialOrder A] [Algebra ℂ A] [StarModule ℂ A]
    (φ ψ : A →ₚ[ℂ] ℂ) {S T : StarSubalgebra ℂ A} (hST : S ≤ T) :
    cstarRelativeEntropy (φ.compSubalgebra S) (ψ.compSubalgebra S) ≤
      cstarRelativeEntropy (φ.compSubalgebra T) (ψ.compSubalgebra T) :=
  cstarRelativeEntropy_le fun m t ht x ↦ (by
    rw [show kosakiStepSum (φ.compSubalgebra S) (ψ.compSubalgebra S) m t x = kosakiStepSum
      (φ.compSubalgebra T) (ψ.compSubalgebra T) m t (fun k ↦ ⟨(x k : A), hST (x k).2⟩) by
      simp [kosakiStepSum_apply]]
    exact le_cstarRelativeEntropy ht _)

/-- Nonnegativity of `cstarMutualInfo` when `(φ 1).re = (ψProd 1).re`. -/
theorem cstarMutualInfo_nonneg_of_re_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ ψProd : A →ₚ[ℂ] ℂ} (h : (φ 1).re = (ψProd 1).re) :
    0 ≤ cstarMutualInfo φ ψProd := cstarRelativeEntropy_nonneg_of_re_eq h

/-- Data-processing monotonicity of `cstarMutualInfo` under unital `⋆`-homomorphisms. -/
theorem cstarMutualInfo_comp_le (φ ψProd : A' →ₚ[ℂ] ℂ) (ι : B →⋆ₐ[ℂ] A') :
    cstarMutualInfo (φ.compStarAlgHom ι) (ψProd.compStarAlgHom ι) ≤ cstarMutualInfo φ ψProd :=
  cstarRelativeEntropy_comp_le φ ψProd ι
end DataProcessing

section NetApproximation
private lemma exists_upperBound_fin {I : Type*} [Nonempty I] [Preorder I] [IsDirected I (· ≤ ·)]
    {m : ℕ} (f : Fin m → I) : ∃ i₀ : I, ∀ k : Fin m, f k ≤ i₀ := by
  induction m with
  | zero => exact ⟨Classical.arbitrary I, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨i₁, hi₁⟩ := ih (fun k : Fin m ↦ f k.castSucc)
    obtain ⟨i₀, hi10, hlast⟩ := directed_of (· ≤ ·) i₁ (f (Fin.last m))
    exact ⟨i₀, Fin.lastCases hlast fun k ↦ (hi₁ k).trans hi10⟩

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Monotone dense-net approximation:** for a directed monotone net of unital `⋆`-subalgebras
whose union is dense in `A`, `cstarRelativeEntropy φ ψ` is the supremum of its restrictions. -/
theorem cstarRelativeEntropy_eq_iSup_compSubalgebra {I : Type*} [Nonempty I] [Preorder I]
    [IsDirected I (· ≤ ·)] (φ ψ : A →ₚ[ℂ] ℂ) (D : I → StarSubalgebra ℂ A)
    (hmono : Monotone D) (hdense : Dense (⋃ i, (D i : Set A))) :
    cstarRelativeEntropy φ ψ =
      ⨆ i : I, cstarRelativeEntropy (φ.compSubalgebra (D i)) (ψ.compSubalgebra (D i)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ cstarRelativeEntropy_compSubalgebra_le φ ψ (D i))
  refine cstarRelativeEntropy_le fun m t ht x ↦ ereal_le_of_forall_sub_le fun ε hε ↦ ?_
  let g : (Fin m → A) → ℝ := fun y ↦ kosakiStepSum φ ψ m t y
  have hg_cont : Continuous g := by
    dsimp [g]; simp only [kosakiStepSum_apply]
    have _ := map_continuous φ; have _ := map_continuous ψ; fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := x)) ε hε
  have hmem (k : Fin m) : ∃ i : I, ∃ a ∈ D i, dist a (x k) < δ := by
    obtain ⟨a, ha, had⟩ := Metric.mem_closure_iff.mp (hdense (x k)) δ hδ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha; exact ⟨i, a, hi, by simpa [dist_comm] using had⟩
  choose idx a ha_mem ha_dist using hmem; obtain ⟨i₀, hi₀⟩ := exists_upperBound_fin idx
  let y : Fin m → D i₀ := fun k ↦ ⟨a k, hmono (hi₀ k) (ha_mem k)⟩
  have hle_step : kosakiStepSum φ ψ m t x - ε ≤
      kosakiStepSum (φ.compSubalgebra (D i₀)) (ψ.compSubalgebra (D i₀)) m t y := by
    rw [show kosakiStepSum (φ.compSubalgebra (D i₀)) (ψ.compSubalgebra (D i₀)) m t y =
      g (fun k ↦ a k) by simp [g, y, kosakiStepSum_apply]]
    exact le_of_lt (sub_lt_of_abs_sub_lt_left (hball ((dist_pi_lt_iff hδ).mpr ha_dist)))
  exact (EReal.coe_le_coe_iff.mpr hle_step).trans ((le_cstarRelativeEntropy ht y).trans
    (le_iSup (fun i : I ↦
      cstarRelativeEntropy (φ.compSubalgebra (D i)) (ψ.compSubalgebra (D i))) i₀))

/-- Convergence of the monotone dense-net approximation in the order topology on `EReal`. -/
theorem tendsto_cstarRelativeEntropy_compSubalgebra {I : Type*} [Nonempty I] [Preorder I]
    [IsDirected I (· ≤ ·)] (φ ψ : A →ₚ[ℂ] ℂ) (D : I → StarSubalgebra ℂ A)
    (hmono : Monotone D) (hdense : Dense (⋃ i, (D i : Set A))) :
    Filter.Tendsto
      (fun i ↦ cstarRelativeEntropy (φ.compSubalgebra (D i)) (ψ.compSubalgebra (D i)))
      Filter.atTop (𝓝 (cstarRelativeEntropy φ ψ)) := by
  rw [cstarRelativeEntropy_eq_iSup_compSubalgebra φ ψ D hmono hdense]
  exact tendsto_atTop_iSup fun i j hij ↦ cstarRelativeEntropy_compSubalgebra_mono φ ψ (hmono hij)
end NetApproximation

end CoreTheorems

/-! ### Section 4: Finite-Dimensional Matrix Agreement and Bipartite Mutual Information -/

section MatrixAgreement

/-- The positive linear functional `x ↦ Tr(ρ x)` on `CStarMatrix n n ℂ`. -/
def matrixPositiveLinearMap {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : CStarMatrix n n ℂ →ₚ[ℂ] ℂ where
  toLinearMap := { toFun := fun x ↦ (ρ * CStarMatrix.ofMatrixStarAlgEquiv.symm x).trace
                   map_add' := fun _ _ ↦ by simp [mul_add, Matrix.trace_add]
                   map_smul' := fun _ _ ↦ by simp }
  monotone' := by
    intro x y hxy; rw [← sub_nonneg] at hxy ⊢
    obtain ⟨z, hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hxy
    set M := CStarMatrix.ofMatrixStarAlgEquiv.symm z
    change 0 ≤ (ρ * CStarMatrix.ofMatrixStarAlgEquiv.symm y).trace -
      (ρ * CStarMatrix.ofMatrixStarAlgEquiv.symm x).trace
    rw [← Matrix.trace_sub, ← mul_sub, ← map_sub,
      show CStarMatrix.ofMatrixStarAlgEquiv.symm (y - x) = Mᴴ * M by
        rw [hz, map_mul, map_star, Matrix.star_eq_conjTranspose],
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact (hρ.mul_mul_conjTranspose_same M).trace_nonneg

/-- Definitional expansion of `CStarAlgebra.matrixPositiveLinearMap`. -/
theorem matrixPositiveLinearMap_def {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : (matrixPositiveLinearMap hρ : CStarMatrix n n ℂ → ℂ) =
      fun x ↦ (ρ * CStarMatrix.ofMatrix.symm x).trace := by rfl

/-- Pointwise evaluation of `CStarAlgebra.matrixPositiveLinearMap`. -/
@[simp] theorem matrixPositiveLinearMap_apply {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (x : CStarMatrix n n ℂ) :
    matrixPositiveLinearMap hρ x = (ρ * CStarMatrix.ofMatrix.symm x).trace := by rfl

/-- Evaluation of `CStarAlgebra.matrixPositiveLinearMap` at the identity matrix. -/
theorem matrixPositiveLinearMap_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : matrixPositiveLinearMap hρ 1 = ρ.trace := by
  rw [matrixPositiveLinearMap_apply]; change (ρ * (1 : Matrix n n ℂ)).trace = ρ.trace; simp

private lemma eq_zero_of_sum_sq_norm {n : Type*} [Fintype n] {v : n → ℂ}
    (h : ∑ i : n, ‖v i‖ ^ 2 = 0) : v = 0 := funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
  ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)))

private lemma trace_posSemidef_mul_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (X : Matrix n n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    let U : Matrix n n ℂ := hρ.1.eigenvectorUnitary
    let Y : Matrix n n ℂ := (V : Matrix n n ℂ)ᴴ * X * U
    (ρ * (Xᴴ * X)).trace =
      ∑ i : n, ∑ j : n, (hρ.1.eigenvalues i : ℂ) * ((‖Y j i‖ ^ 2 : ℝ) : ℂ) := by
  intro U Y
  have hXU : Uᴴ * (Xᴴ * X) * U = Yᴴ * Y := by
    have hX : X * U = (V : Matrix n n ℂ) * Y := by
      dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show (V : Matrix n n ℂ) *
        (V : Matrix n n ℂ)ᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self V, Matrix.one_mul]
    calc Uᴴ * (Xᴴ * X) * U = (X * U)ᴴ * (X * U) := by simp [Matrix.mul_assoc]
      _ = Yᴴ * ((V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) * Y := by rw [hX]; simp [Matrix.mul_assoc]
      _ = Yᴴ * Y := by rw [show (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V, Matrix.mul_one]
  calc (ρ * (Xᴴ * X)).trace
      = (Matrix.diagonal (fun i ↦ (hρ.1.eigenvalues i : ℂ)) * (Yᴴ * Y)).trace := by
        conv_lhs => rw [show ρ = U * Matrix.diagonal (fun i ↦ (hρ.1.eigenvalues i : ℂ)) * Uᴴ by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
            using hρ.1.spectral_theorem]; simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm U]; simp only [Matrix.mul_assoc, hXU]
    _ = ∑ i : n, ∑ j : n, (hρ.1.eigenvalues i : ℂ) * ((‖Y j i‖ ^ 2 : ℝ) : ℂ) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Finset.mul_sum, Complex.conj_mul', Complex.ofReal_pow]

private lemma trace_posSemidef_mul_sub_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (X : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    let V : Matrix n n ℂ := hσ.1.eigenvectorUnitary
    let W : Matrix n n ℂ := Vᴴ * U; let Y : Matrix n n ℂ := Vᴴ * X * U
    (σ * ((1 - X) * (1 - X)ᴴ)).trace =
      ∑ i : n, ∑ j : n, (hσ.1.eigenvalues j : ℂ) * ((‖W j i - Y j i‖ ^ 2 : ℝ) : ℂ) := by
  intro V W Y
  rw [show (1 - X) * (1 - X)ᴴ = ((1 - X)ᴴ)ᴴ * (1 - X)ᴴ by rw [Matrix.conjTranspose_conjTranspose],
    trace_posSemidef_mul_conjTranspose_mul_self hσ (1 - X)ᴴ U, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrArg (fun M : Matrix n n ℂ ↦ ‖M i j‖ ^ 2) (by dsimp [W, Y, V]; simp [Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc] :
    (U : Matrix n n ℂ)ᴴ * (1 - X)ᴴ * (hσ.1.eigenvectorUnitary : Matrix n n ℂ) = (W - Y)ᴴ),
    Matrix.conjTranspose_apply, norm_star, Matrix.sub_apply]

private lemma posSemidef_cfc_sqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
  rw [← cfc_mul Real.sqrt Real.sqrt ρ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  refine (cfc_congr fun x hx ↦ ?_).trans (cfc_id' ℝ ρ hρ.1.isSelfAdjoint)
  obtain ⟨i, rfl⟩ := (hρ.1.spectrum_real_eq_range_eigenvalues ▸ hx)
  exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)

private lemma re_trace_pureVecDensity_pos {n : Type*} [Fintype n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {u : n → ℂ} (hu : ρ *ᵥ u ≠ 0) :
    0 < (ρ * Matrix.pureVecDensity u).trace.re := by
  classical
  let S := cfc Real.sqrt ρ; have hS2 : S * S = ρ := posSemidef_cfc_sqrt_mul_self hρ
  have hSh : Sᴴ = S := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt ρ)
  let v := S *ᵥ u
  have hSP : S * Matrix.pureVecDensity u * Sᴴ = Matrix.pureVecDensity v := by
    ext i j
    calc (S * Matrix.pureVecDensity u * Sᴴ) i j
        = ∑ l, ∑ k, S i k * (u k * star (u l)) * star (S j l) := by
          simp [Matrix.mul_apply, Matrix.pureVecDensity_apply, Matrix.conjTranspose_apply,
            Finset.sum_mul]
      _ = ∑ k, ∑ l, (S i k * u k) * star (S j l * u l) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul']; ring
      _ = (Matrix.pureVecDensity v) i j := by
          simp [v, Matrix.pureVecDensity_apply, Matrix.mulVec, dotProduct, Finset.sum_mul_sum,
            star_sum]
  have htr : (ρ * Matrix.pureVecDensity u).trace.re = ∑ i : n, ‖v i‖ ^ 2 := by
    rw [← hS2, Matrix.mul_assoc]; nth_rw 1 [← hSh]
    rw [Matrix.trace_mul_comm Sᴴ, hSP]; exact Matrix.re_trace_pureVecDensity v
  rw [htr]; refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hu ?_
  rw [← hS2, ← Matrix.mulVec_mulVec, show S *ᵥ u = 0 from eq_zero_of_sum_sq_norm h0.symm,
    Matrix.mulVec_zero]

private lemma kosakiStepSum_matrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (W : Matrix n n ℂ)
    (hW : W = (hσ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hρ.1.eigenvectorUnitary : Matrix n n ℂ))
    (hρtr : ρ.trace.re = ∑ i : n, ∑ j : n, ‖W j i‖ ^ 2 * hρ.1.eigenvalues i)
    (hσtr : σ.trace.re = ∑ i : n, ∑ j : n, ‖W j i‖ ^ 2 * hσ.1.eigenvalues j)
    (m : ℕ) (t : Fin (m + 1) → ℝ) (x : Fin m → CStarMatrix n n ℂ) :
    let Z : Fin m → n → n → ℂ := fun k j i ↦
      ((hσ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * CStarMatrix.ofMatrix.symm (x k) *
        (hρ.1.eigenvectorUnitary : Matrix n n ℂ)) j i
    kosakiStepSum (matrixPositiveLinearMap hρ) (matrixPositiveLinearMap hσ) m t x =
      ∑ i : n, ∑ j : n, (-(‖W j i‖ ^ 2 * hρ.1.eigenvalues i) * Real.log (t 0) -
        (‖W j i‖ ^ 2 * hσ.1.eigenvalues j) * (t (Fin.last m))⁻¹ -
        ∑ k : Fin m, (hρ.1.eigenvalues i * ‖Z k j i‖ ^ 2 * Real.log (t k.succ / t k.castSucc) +
          hσ.1.eigenvalues j * ‖W j i - Z k j i‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹))) := by
  intro Z; subst hW
  have hφx (k : Fin m) : (matrixPositiveLinearMap hρ (star (x k) * x k)).re =
      ∑ i : n, ∑ j : n, hρ.1.eigenvalues i * ‖Z k j i‖ ^ 2 := by
    change (ρ * CStarMatrix.ofMatrix.symm (star (x k) * x k)).trace.re = _
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      trace_posSemidef_mul_conjTranspose_mul_self hρ _ hσ.1.eigenvectorUnitary]
    simp only [Z, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hψx (k : Fin m) : (matrixPositiveLinearMap hσ ((1 - x k) * star (1 - x k))).re =
      ∑ i : n, ∑ j : n, hσ.1.eigenvalues j * ‖((hσ.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hρ.1.eigenvectorUnitary : Matrix n n ℂ)) j i - Z k j i‖ ^ 2 := by
    change (σ * ((1 - CStarMatrix.ofMatrix.symm (x k)) *
      CStarMatrix.ofMatrix.symm (star (1 - x k)))).trace.re = _
    rw [CStarMatrix.ofMatrix_symm_star,
      show (CStarMatrix.ofMatrix.symm (1 - x k))ᴴ = (1 - CStarMatrix.ofMatrix.symm (x k))ᴴ by rfl,
      trace_posSemidef_mul_sub_mul_conjTranspose hσ _ hρ.1.eigenvectorUnitary]
    simp only [Z, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [kosakiStepSum_apply, matrixPositiveLinearMap_one, matrixPositiveLinearMap_one, hρtr, hσtr]
  simp_rw [hφx, hψx]; symm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, neg_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_mul]
  congr 1; · congr 1; simp only [Finset.sum_neg_distrib, neg_mul, ← Finset.sum_mul]
  refine congr_arg₂ (· + ·) ?_ ?_ <;>
    · rw [show (∑ i : n, ∑ j : n, ∑ k : Fin m, _) = ∑ i : n, ∑ k : Fin m, ∑ j : n, _ from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [← Finset.sum_mul]

private lemma cstarRelativeEntropy_matrix_eq_top {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : ¬ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    cstarRelativeEntropy (matrixPositiveLinearMap hρ) (matrixPositiveLinearMap hσ) = ⊤ := by
  classical
  rw [EReal.eq_top_iff_forall_lt]; obtain ⟨v, hvσ, hvρ⟩ := IsConcreteLE.not_le_iff_exists.mp hker
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvσ hvρ
  have hv_norm : 0 < ∑ i : n, ‖v i‖ ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    fun h0 ↦ hvρ <| by simp [eq_zero_of_sum_sq_norm h0.symm]
  let s := Real.sqrt (∑ i : n, ‖v i‖ ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr hv_norm
  let u : n → ℂ := ((s⁻¹ : ℝ) : ℂ) • v
  have hu_norm : ∑ i : n, ‖u i‖ ^ 2 = 1 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt hv_norm.le, inv_mul_cancel₀ hv_norm.ne']
  have huσ : σ *ᵥ u = 0 := by simp [u, Matrix.mulVec_smul, hvσ]
  have huρ : ρ *ᵥ u ≠ 0 := fun h0 ↦ hvρ <| by
    have hsu : ((s : ℝ) : ℂ) • u = v := by ext i; dsimp [u]; rw [← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]
    simpa [← hsu, Matrix.mulVec_smul] using congrArg (((s : ℝ) : ℂ) • ·) h0
  set P := Matrix.pureVecDensity u
  have hP_sq : P * P = P := Matrix.pureVecDensity_mul_self_of_norm_eq_one hu_norm
  have hP_herm : Pᴴ = P := (Matrix.pureVecDensity_isHermitian u).eq
  have hσP : (σ * P).trace = 0 := by
    rw [show (σ * P).trace = ∑ i : n, (σ *ᵥ u) i * star (u i) by
      simp [P, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.pureVecDensity_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]]; simp [huσ]
  have hρP := re_trace_pureVecDensity_pos hρ huρ; have hρP' : (ρ * P).trace.re ≠ 0 := hρP.ne'
  intro M; have hσ_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  let eps := Real.exp (-((|M| + 1 + σ.trace.re) / (ρ * P).trace.re))
  have ht : IsKosakiGrid ![eps, 1] := ⟨le_rfl, Real.exp_pos _, fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (Fin.lt_def.not.mpr (by decide)) |
      · dsimp [eps]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩
  let x : Fin 1 → CStarMatrix n n ℂ := fun _ ↦ CStarMatrix.ofMatrix (1 - P)
  have hφx :
      (matrixPositiveLinearMap hρ (star (x 0) * x 0)).re = ρ.trace.re - (ρ * P).trace.re := by
    change (ρ * CStarMatrix.ofMatrix.symm (star (x 0) * x 0)).trace.re = _
    rw [show CStarMatrix.ofMatrix.symm (star (x 0) * x 0) = 1 - P by
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      change (1 - P)ᴴ * (1 - P) = _
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm, sub_mul, mul_sub,
        one_mul, mul_one, hP_sq]; abel, mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re]
  have hψx : (matrixPositiveLinearMap hσ ((1 - x 0) * star (1 - x 0))).re = 0 := by
    change (σ * CStarMatrix.ofMatrix.symm ((1 - x 0) * star (1 - x 0))).trace.re = 0
    rw [show CStarMatrix.ofMatrix.symm ((1 - x 0) * star (1 - x 0)) = P by
      change (1 - CStarMatrix.ofMatrix.symm (x 0)) * CStarMatrix.ofMatrix.symm (star (1 - x 0)) = P
      rw [CStarMatrix.ofMatrix_symm_star]; change (1 - (1 - P)) * (1 - (1 - P))ᴴ = P
      simp [hP_herm, hP_sq], hσP, Complex.zero_re]
  have hstep : kosakiStepSum (matrixPositiveLinearMap hρ) (matrixPositiveLinearMap hσ) 1
      ![eps, 1] x = |M| + 1 := by
    rw [kosakiStepSum_apply, Fin.sum_univ_one]
    have h0 : (![eps, 1] : Fin 2 → ℝ) (0 : Fin 1).castSucc = eps := rfl
    have h1 : (![eps, 1] : Fin 2 → ℝ) (0 : Fin 1).succ = 1 := rfl
    have hlast : (![eps, 1] : Fin 2 → ℝ) (Fin.last 1) = 1 := rfl
    have h00 : (![eps, 1] : Fin 2 → ℝ) 0 = eps := rfl
    rw [matrixPositiveLinearMap_one, matrixPositiveLinearMap_one, hφx, hψx, h0, h1, hlast, h00,
      inv_one, mul_one, one_div, zero_mul, add_zero, Real.log_inv, Real.log_exp]
    field_simp [hρP']; ring
  exact (EReal.coe_lt_coe_iff.mpr (by rw [hstep]; linarith [le_abs_self M])).trans_le
    (le_cstarRelativeEntropy ht x)

/-- **Agreement with finite-dimensional Umegaki relative entropy.** -/
theorem cstarRelativeEntropy_matrixPositiveLinearMap {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    cstarRelativeEntropy (matrixPositiveLinearMap hρ) (matrixPositiveLinearMap hσ) =
      Matrix.relativeEntropy ρ σ := by
  classical
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [Matrix.relativeEntropy_of_ker_le hker]
    set a := hρ.1.eigenvalues; set b := hσ.1.eigenvalues; set U := hρ.1.eigenvectorUnitary
    set V := hσ.1.eigenvectorUnitary; set W : Matrix n n ℂ := (V : Matrix n n ℂ)ᴴ * U
    set w : n → n → ℝ := fun j i ↦ ‖W j i‖ ^ 2
    have hw_ip (i j : n) : w j i = ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      rw [show w j i = ‖W j i‖ ^ 2 from rfl, show W j i =
        ⟪hσ.1.eigenvectorBasis j, hρ.1.eigenvectorBasis i⟫_ℂ by simpa [W, V, U,
          Matrix.star_eq_conjTranspose] using
          hσ.1.star_eigenvectorUnitary_mul_eigenvectorUnitary_apply hρ.1 j i,
        ← inner_conj_symm, Complex.norm_conj]
    have hw_col (i : n) : ∑ j : n, w j i = 1 := by simp_rw [hw_ip]; rw [
      hσ.1.eigenvectorBasis.sum_sq_norm_inner_left, hρ.1.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hw_row (j : n) : ∑ i : n, w j i = 1 := by simp_rw [hw_ip]; rw [
      hρ.1.eigenvectorBasis.sum_sq_norm_inner_right, hσ.1.eigenvectorBasis.orthonormal.1 j, one_pow]
    have hzero_of_ne {i j : n} (hw0 : w j i ≠ 0) (hb0 : b j = 0) : a i = 0 :=
      hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker
        (fun h ↦ hw0 (by rw [hw_ip, h, norm_zero, zero_pow two_ne_zero])) hb0
    have hr_sum : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
        ∑ i : n, ∑ j : n, w j i * (a i * Real.log (a i) - a i * Real.log (b j)) := by
      rw [show ρ * (cfc Real.log ρ - cfc Real.log σ) = cfc (fun x ↦ x * Real.log x) ρ *
          cfc (fun _ : ℝ ↦ (1 : ℝ)) σ - cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ by
          rw [mul_sub, hρ.1.mul_cfc, cfc_const_one ℝ σ hσ.1.isSelfAdjoint, mul_one,
            cfc_id' ℝ ρ hρ.1.isSelfAdjoint],
        Matrix.trace_sub, map_sub, hρ.1.re_trace_cfc_mul_cfc hσ.1,
        hρ.1.re_trace_cfc_mul_cfc hσ.1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_ip]; simp only [a, b, mul_one]; ring
    have hρtr : ρ.trace.re = ∑ i : n, ∑ j : n, w j i * a i := by
      rw [hρ.1.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [a, hw_col i, ← Finset.sum_mul]
    have hσtr : σ.trace.re = ∑ i : n, ∑ j : n, w j i * b j := by
      rw [hσ.1.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [b, hw_row j, ← Finset.sum_mul]
    have heval_step : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ) (x : Fin m → CStarMatrix n n ℂ),
        let Z : Fin m → n → n → ℂ := fun k j i ↦
          ((V : Matrix n n ℂ)ᴴ * CStarMatrix.ofMatrix.symm (x k) * (U : Matrix n n ℂ)) j i
        kosakiStepSum (matrixPositiveLinearMap hρ) (matrixPositiveLinearMap hσ) m t x =
          ∑ i : n, ∑ j : n, (-(w j i * a i) * Real.log (t 0) -
            (w j i * b j) * (t (Fin.last m))⁻¹ -
            ∑ k : Fin m, (a i * ‖Z k j i‖ ^ 2 * Real.log (t k.succ / t k.castSucc) +
              b j * ‖W j i - Z k j i‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹))) :=
      kosakiStepSum_matrix_eq hρ hσ W rfl hρtr hσtr
    refine le_antisymm ?_ ?_
    · rw [cstarRelativeEntropy_le_iff]; intro m t ht x
      rw [EReal.coe_le_coe_iff, heval_step, hr_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      set Z : Fin m → n → n → ℂ := fun k j i ↦
        ((V : Matrix n n ℂ)ᴴ * CStarMatrix.ofMatrix.symm (x k) * (U : Matrix n n ℂ)) j i
      have hsum_nn : 0 ≤ ∑ k : Fin m, (a i * ‖Z k j i‖ ^ 2 * Real.log (t k.succ / t k.castSucc) +
          b j * ‖W j i - Z k j i‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) :=
        Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (mul_nonneg (hρ.eigenvalues_nonneg i)
            (sq_nonneg _)) (Real.log_nonneg ((one_le_div (ht.pos _)).mpr (ht.lt_succ k).le)))
          (mul_nonneg (mul_nonneg (hσ.eigenvalues_nonneg j) (sq_nonneg _))
            (sub_nonneg.mpr (inv_anti₀ (ht.pos _) (ht.lt_succ k).le)))
      by_cases ha0 : a i = 0
      · rw [ha0] at hsum_nn ⊢; simp only [mul_zero, zero_mul, sub_zero] at hsum_nn ⊢
        linarith [mul_nonneg (mul_nonneg (sq_nonneg (‖W j i‖)) (hσ.eigenvalues_nonneg j))
          (inv_nonneg.mpr (ht.pos (Fin.last m)).le)]
      · have ha_pos := lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm ha0)
        by_cases hw0 : w j i = 0
        · rw [hw0]; simp only [zero_mul, neg_zero, zero_sub]; linarith
        · have hw_pos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
          have hW0 : W j i ≠ 0 := fun h ↦ hw0 (by simp [w, h])
          have hb_pos : 0 < b j :=
            lt_of_le_of_ne (hσ.eigenvalues_nonneg j) fun hb0 ↦ ha0 (hzero_of_ne hw0 hb0.symm)
          let z : Fin m → ℂ := fun k ↦ Z k j i / W j i
          have hn1 (k : Fin m) : ‖Z k j i‖ ^ 2 = w j i * ‖z k‖ ^ 2 := by
            dsimp [z, w]; rw [norm_div, div_pow, mul_div_cancel₀ _ hw0]
          have hn2 (k : Fin m) : ‖W j i - Z k j i‖ ^ 2 = w j i * ‖1 - z k‖ ^ 2 := by
            rw [show W j i - Z k j i = W j i * (1 - z k) by
              dsimp [z]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hW0], norm_mul, mul_pow]
          simp only [hn1, hn2]
          calc _ = w j i * (-a i * Real.log (t 0) - b j * (t (Fin.last m))⁻¹ - ∑ k : Fin m,
                  (a i * ‖z k‖ ^ 2 * Real.log (t k.succ / t k.castSucc) + b j * ‖1 - z k‖ ^ 2 *
                    ((t k.castSucc)⁻¹ - (t k.succ)⁻¹))) := by
                  simp only [mul_sub, Finset.mul_sum]; ring_nf
            _ ≤ w j i * (a i * Real.log (a i) - a i * Real.log (b j)) :=
                  mul_le_mul_of_nonneg_left (kosakiScalarGrid_upper ha_pos hb_pos ht z) hw_pos.le
    · refine ereal_le_of_forall_sub_le fun ε hε ↦ ?_
      set C₀ := ∑ i : n, ∑ j : n, if a i = 0 ∨ w j i = 0 then 0 else w j i * (a i ^ 2 / b j)
      have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs; exacts [le_rfl, mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
          (hσ.eigenvalues_nonneg j))]
      have hσ_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
      obtain ⟨t₀, K, N, ht₀, hK, hN, h1, h2, h3⟩ :=
        exists_kosakiGeomGrid_params hε hσ_nn hC₀ (M₂ := ρ.trace.re)
      let t := kosakiGeomGrid t₀ K N
      let Y : Fin (K * N) → Matrix n n ℂ := fun k ↦ Matrix.of fun j i ↦
        ((if b j = 0 then 0 else b j / (a i * t k.castSucc + b j) : ℝ) : ℂ) * W j i
      let x : Fin (K * N) → CStarMatrix n n ℂ := fun k ↦
        CStarMatrix.ofMatrix ((V : Matrix n n ℂ) * Y k * (U : Matrix n n ℂ)ᴴ)
      have hVY (k : Fin (K * N)) :
          (V : Matrix n n ℂ)ᴴ * CStarMatrix.ofMatrix.symm (x k) * (U : Matrix n n ℂ) = Y k := by
        change (V : Matrix n n ℂ)ᴴ * ((V : Matrix n n ℂ) * Y k * (U : Matrix n n ℂ)ᴴ) *
          (U : Matrix n n ℂ) = Y k
        simp only [Matrix.mul_assoc, show (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U, Matrix.mul_one]
        rw [← Matrix.mul_assoc, show (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V, Matrix.one_mul]
      let L (i j : n) : ℝ := w j i * (a i * Real.log (a i) - a i * Real.log (b j)) -
        w j i * b j * (t (Fin.last (K * N)))⁻¹ - (if a i = 0 ∨ w j i = 0 then 0 else
          w j i * (a i ^ 2 / b j)) * t₀ - w j i * a i * ((K : ℝ) / (N : ℝ))
      let R (i j : n) : ℝ := -(w j i * a i) * Real.log (t 0) -
        (w j i * b j) * (t (Fin.last (K * N)))⁻¹ - ∑ k : Fin (K * N), (a i * ‖Y k j i‖ ^ 2 *
          Real.log (t k.succ / t k.castSucc) + b j * ‖W j i - Y k j i‖ ^ 2 *
          ((t k.castSucc)⁻¹ - (t k.succ)⁻¹))
      have hterm_low (i j : n) : L i j ≤ R i j := by
        dsimp only [L, R]; by_cases ha0 : a i = 0
        · rw [show ∑ k : Fin (K * N), (a i * ‖Y k j i‖ ^ 2 * Real.log (t k.succ / t k.castSucc) +
              b j * ‖W j i - Y k j i‖ ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹)) = 0 from
            Finset.sum_eq_zero fun k _ ↦ by
              by_cases hb0 : b j = 0; · simp [ha0, hb0]
              · simp [ha0, show Y k j i = W j i by simp [Y, hb0, ha0]]]; simp [ha0]
        · have ha_pos := lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm ha0)
          by_cases hw0 : w j i = 0
          · have hW0 : W j i = 0 := by simpa [w] using hw0
            simp [hw0, hW0, Y]
          · have hw_pos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
            have hb_pos : 0 < b j :=
              lt_of_le_of_ne (hσ.eigenvalues_nonneg j) fun hb0 ↦ ha0 (hzero_of_ne hw0 hb0.symm)
            have htk (k : Fin (K * N)) :=
              (isKosakiGrid_kosakiGeomGrid ht₀ hK hN).pos k.castSucc
            have hn1 (k : Fin (K * N)) :
                ‖Y k j i‖ ^ 2 = w j i * (b j / (a i * t k.castSucc + b j)) ^ 2 := by
              have htk' := htk k; dsimp [Y, w]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_pos.ne', norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg hb_pos.le (by positivity)), mul_pow, mul_comm]
            have hn2 (k : Fin (K * N)) :
                ‖W j i - Y k j i‖ ^ 2 = w j i * (1 - b j / (a i * t k.castSucc + b j)) ^ 2 := by
              have htk' := htk k
              have hsub : W j i - Y k j i =
                  (((1 - b j / (a i * t k.castSucc + b j) : ℝ) : ℂ)) * W j i := by
                dsimp [Y]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_pos.ne']; push_cast; ring
              have hle1 : b j / (a i * t k.castSucc + b j) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [mul_pos ha_pos htk']) (by positivity)
              rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hle1),
                mul_pow, show ‖W j i‖ ^ 2 = w j i from rfl, mul_comm]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨ha0, hw0⟩)]; simp only [hn1, hn2]
            calc _ = w j i * ((a i * Real.log (a i) - a i * Real.log (b j)) -
                    b j * (t (Fin.last (K * N)))⁻¹ - a i ^ 2 / b j * t₀ -
                    a i * ((K : ℝ) / (N : ℝ))) := by ring
              _ ≤ w j i * (-a i * Real.log (t 0) - b j * (t (Fin.last (K * N)))⁻¹ -
                    ∑ k : Fin (K * N), (a i * (b j / (a i * t k.castSucc + b j)) ^ 2 *
                      Real.log (t k.succ / t k.castSucc) + b j * (1 - b j / (a i * t k.castSucc +
                        b j)) ^ 2 * ((t k.castSucc)⁻¹ - (t k.succ)⁻¹))) :=
                  mul_le_mul_of_nonneg_left
                    (kosakiGeomGrid_scalar_lower ha_pos hb_pos ht₀ hK hN) hw_pos.le
              _ = _ := by simp only [mul_sub, Finset.mul_sum]; ring_nf
      have hsum_all : (∑ i : n, ∑ j : n, L i j) ≤
          kosakiStepSum (matrixPositiveLinearMap hρ) (matrixPositiveLinearMap hσ) (K * N) t x :=
        (Finset.sum_le_sum (s := (Finset.univ : Finset n)) fun i _ ↦
          Finset.sum_le_sum (s := (Finset.univ : Finset n)) fun j _ ↦ hterm_low i j).trans_eq
            (by dsimp only [R]; rw [heval_step]; simp_rw [hVY])
      have hlhs : (∑ i : n, ∑ j : n, L i j) =
          RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace -
            σ.trace.re * (t (Fin.last (K * N)))⁻¹ - C₀ * t₀ -
            ρ.trace.re * ((K : ℝ) / (N : ℝ)) := by
        dsimp only [L, C₀]; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hr_sum, hσtr, hρtr]
      rw [hlhs] at hsum_all
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
        (le_cstarRelativeEntropy (isKosakiGrid_kosakiGeomGrid ht₀ hK hN) x)
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]
    exact cstarRelativeEntropy_matrix_eq_top hρ hσ hker

private lemma posSemidef_mul_proj_eq_zero {n : Type*} [Fintype n] {ρ P : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hPh : P.IsHermitian) (hP2 : P * P = P) (htr : (ρ * P).trace = 0) :
    ρ * P = 0 := by
  classical
  have hS2 := posSemidef_cfc_sqrt_mul_self hρ
  have hSh : (cfc Real.sqrt ρ)ᴴ = cfc Real.sqrt ρ :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt ρ)
  let M := cfc Real.sqrt ρ * P
  have hMM : (Mᴴ * M).trace = 0 := by
    calc (Mᴴ * M).trace = (P * (cfc Real.sqrt ρ * cfc Real.sqrt ρ) * P).trace := by
          dsimp [M]; simp only [Matrix.conjTranspose_mul, hSh, hPh.eq, Matrix.mul_assoc]
      _ = (P * P * ρ).trace := by rw [hS2, Matrix.trace_mul_cycle P ρ P]
      _ = 0 := by rw [hP2, Matrix.trace_mul_comm, htr]
  have hre0 : ∑ j : n, ∑ i : n, ‖M i j‖ ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum] using congrArg Complex.re hMM
  have hM0 : M = 0 := by ext i j; exact congrFun (eq_zero_of_sum_sq_norm
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
      hre0 j (Finset.mem_univ j))) i
  calc ρ * P = cfc Real.sqrt ρ * M := by dsimp [M]; rw [← Matrix.mul_assoc, hS2]
    _ = 0 := by rw [hM0, Matrix.mul_zero]

private lemma posDef_cfc_replace_zero {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (cfc (fun x : ℝ ↦ if x = 0 then 1 else x) ρ).PosDef := by
  open scoped MatrixOrder in
  refine Matrix.isStrictlyPositive_iff_posDef.1 ((cfc_isStrictlyPositive_iff
    (fun x : ℝ ↦ if x = 0 then 1 else x) ρ (ρ.finite_real_spectrum.continuousOn _)
    hρ.1.isSelfAdjoint).2 fun x hx ↦ ?_)
  rw [hρ.1.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  by_cases h0 : hρ.1.eigenvalues i = 0; · simp [h0]
  · simp [h0, lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm h0)]

private lemma re_trace_mul_cfc_log_replace_zero {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    RCLike.re (ρ * cfc Real.log (cfc (fun x : ℝ ↦ if x = 0 then 1 else x) ρ)).trace =
      -ρ.vonNeumannEntropy := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x
  rw [hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg,
    ← cfc_comp' Real.log g ρ ((ρ.finite_real_spectrum.image g).continuousOn _)
      (ρ.finite_real_spectrum.continuousOn _) hρ.isSelfAdjoint, hρ.mul_cfc, hρ.mul_cfc]
  congr 3; funext x; by_cases hx : x = 0 <;> simp [g, hx]

private lemma cfc_support_decomp {k : Type*} [Fintype k] [DecidableEq k] {τ : Matrix k k ℂ}
    (hτ : τ.IsHermitian) :
    let p0 : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    let q0 : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
    let inv0 : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x⁻¹
    let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x
    (cfc p0 τ).IsHermitian ∧ cfc p0 τ * cfc p0 τ = cfc p0 τ ∧ τ * cfc p0 τ = 0 ∧
      cfc q0 τ = 1 - cfc p0 τ ∧ cfc inv0 τ * τ = cfc q0 τ ∧
      τ * cfc q0 τ = cfc q0 τ * τ ∧ τ * cfc q0 τ = cfc q0 τ * cfc g τ := by
  intro p0 q0 inv0 g
  refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate p0 τ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cfc_mul p0 p0 τ (τ.finite_real_spectrum.continuousOn _)
      (τ.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [p0, hx]
  · rw [hτ.mul_cfc]; exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [p0, hx]).trans
      (cfc_zero ℝ τ)
  · rw [eq_sub_iff_add_eq, ← cfc_add τ q0 p0 (τ.finite_real_spectrum.continuousOn _)
      (τ.finite_real_spectrum.continuousOn _)]
    exact (cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [p0, q0, hx]).trans
      (cfc_const_one ℝ τ hτ.isSelfAdjoint)
  · rw [hτ.cfc_mul]; exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [inv0, q0, hx]
  · rw [hτ.mul_cfc, hτ.cfc_mul]; simp_rw [mul_comm]
  · rw [hτ.mul_cfc, ← cfc_mul q0 g τ (τ.finite_real_spectrum.continuousOn _)
      (τ.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = 0 <;> simp [q0, g, hx]

/-- **Bipartite matrix relative entropy against the product of marginals.** -/
theorem cstarRelativeEntropy_matrixPositiveLinearMap_kronecker {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    cstarRelativeEntropy (matrixPositiveLinearMap hρ.posSemidef)
        (matrixPositiveLinearMap
          (hρ.partialTraceRight.posSemidef.kronecker hρ.partialTraceLeft.posSemidef)) =
      (Matrix.quantumMutualInfo ρ : EReal) := by
  let ρA := ρ.partialTraceRight; let ρB := ρ.partialTraceLeft
  have hρA := hρ.partialTraceRight; have hρB := hρ.partialTraceLeft
  have hσ_psd := hρA.posSemidef.kronecker hρB.posSemidef
  rw [cstarRelativeEntropy_matrixPositiveLinearMap hρ.posSemidef hσ_psd]
  let p0 : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  let q0 : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x
  let PA := cfc p0 ρA; let QA := cfc q0 ρA; let σA := cfc g ρA
  let PB := cfc p0 ρB; let QB := cfc q0 ρB; let σB := cfc g ρB
  obtain ⟨hPA_herm, hPA_sq, hρA_PA, hQA_eq, hinvA, hcommA, hmatchA⟩ :=
    cfc_support_decomp hρA.isHermitian
  obtain ⟨hPB_herm, hPB_sq, hρB_PB, hQB_eq, hinvB, hcommB, hmatchB⟩ :=
    cfc_support_decomp hρB.isHermitian
  have hkron_conj : ∀ {A : Matrix m m ℂ} {B : Matrix n n ℂ},
      (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := fun {_ _} ↦ by ext ⟨_, _⟩ ⟨_, _⟩; simp
  have hρ_PA : ρ * (PA ⊗ₖ (1 : Matrix n n ℂ)) = 0 := posSemidef_mul_proj_eq_zero hρ.posSemidef
    (by rw [Matrix.IsHermitian, hkron_conj, hPA_herm.eq, Matrix.conjTranspose_one])
    (by rw [← Matrix.mul_kronecker_mul, hPA_sq, Matrix.mul_one])
    (by rw [← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_mul_kronecker_one,
      show ρ.partialTraceRight = ρA from rfl, hρA_PA, Matrix.trace_zero])
  have hρ_PB : ρ * ((1 : Matrix m m ℂ) ⊗ₖ PB) = 0 := posSemidef_mul_proj_eq_zero hρ.posSemidef
    (by rw [Matrix.IsHermitian, hkron_conj, hPB_herm.eq, Matrix.conjTranspose_one])
    (by rw [← Matrix.mul_kronecker_mul, hPB_sq, Matrix.mul_one])
    (by rw [← Matrix.trace_partialTraceLeft, Matrix.partialTraceLeft_mul_one_kronecker,
      show ρ.partialTraceLeft = ρB from rfl, hρB_PB, Matrix.trace_zero])
  have hQ_decomp : QA ⊗ₖ QB =
      (1 - PA ⊗ₖ (1 : Matrix n n ℂ)) * (1 - (1 : Matrix m m ℂ) ⊗ₖ PB) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one,
      show (PA ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ PB) = PA ⊗ₖ PB by
        rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]]
    dsimp only [QA, QB, PA, PB]; rw [hQA_eq, hQB_eq]; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj] <;> ring
  have hρ_Q : ρ * (QA ⊗ₖ QB) = ρ := by
    rw [hQ_decomp, ← Matrix.mul_assoc, mul_sub ρ 1, mul_one, hρ_PA, sub_zero, mul_sub, mul_one,
      hρ_PB, sub_zero]
  have hker : LinearMap.ker (ρA ⊗ₖ ρB).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    intro v hv; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← hρ_Q, ← Matrix.mulVec_mulVec, show (QA ⊗ₖ QB) *ᵥ v = 0 by
      dsimp only [QA, QB]; rw [← hinvA, ← hinvB, Matrix.mul_kronecker_mul,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero], Matrix.mulVec_zero]
  have hcomm_kron : (ρA ⊗ₖ ρB) * (QA ⊗ₖ QB) = (QA ⊗ₖ QB) * (ρA ⊗ₖ ρB) := by
    rw [← Matrix.mul_kronecker_mul, hcommA, hcommB, Matrix.mul_kronecker_mul]
  have hmatch_kron : (ρA ⊗ₖ ρB) * (QA ⊗ₖ QB) = (QA ⊗ₖ QB) * (σA ⊗ₖ σB) := by
    rw [← Matrix.mul_kronecker_mul, hmatchA, hmatchB, Matrix.mul_kronecker_mul]
  have hσA_pd := posDef_cfc_replace_zero hρA.posSemidef
  have hσB_pd := posDef_cfc_replace_zero hρB.posSemidef
  have hlog_eq : ρ * cfc Real.log (ρA ⊗ₖ ρB) = ρ * cfc Real.log (σA ⊗ₖ σB) :=
    calc ρ * cfc Real.log (ρA ⊗ₖ ρB)
        = ρ * ((QA ⊗ₖ QB) * cfc Real.log (ρA ⊗ₖ ρB)) := by rw [← Matrix.mul_assoc, hρ_Q]
      _ = ρ * (cfc Real.log (ρA ⊗ₖ ρB) * (QA ⊗ₖ QB)) := by
          rw [hσ_psd.1.cfc_mul_eq_mul_cfc hσ_psd.1 hcomm_kron Real.log]
      _ = ρ * ((QA ⊗ₖ QB) * cfc Real.log (σA ⊗ₖ σB)) := by
          rw [hσ_psd.1.cfc_mul_eq_mul_cfc (hσA_pd.kronecker hσB_pd).1 hmatch_kron Real.log]
      _ = ρ * cfc Real.log (σA ⊗ₖ σB) := by rw [← Matrix.mul_assoc, hρ_Q]
  have hlog_tot : RCLike.re (ρ * cfc Real.log (ρA ⊗ₖ ρB)).trace =
      -ρA.vonNeumannEntropy - ρB.vonNeumannEntropy := by
    rw [hlog_eq, hσA_pd.cfc_log_kronecker hσB_pd, mul_add, Matrix.trace_add, map_add,
      ← Matrix.trace_partialTraceRight (ρ * _), Matrix.partialTraceRight_mul_kronecker_one,
      ← Matrix.trace_partialTraceLeft (ρ * _), Matrix.partialTraceLeft_mul_one_kronecker,
      show ρ.partialTraceRight = ρA from rfl, show ρ.partialTraceLeft = ρB from rfl,
      re_trace_mul_cfc_log_replace_zero hρA.isHermitian,
      re_trace_mul_cfc_log_replace_zero hρB.isHermitian]; ring
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hlog_tot,
    Matrix.quantumMutualInfo_def]; congr 1; ring

/-- Agreement of `cstarMutualInfo` on bipartite `CStarMatrix (m × n) (m × n) ℂ` with
`Matrix.quantumMutualInfo`. -/
theorem cstarMutualInfo_matrixPositiveLinearMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    cstarMutualInfo (matrixPositiveLinearMap hρ.posSemidef)
        (matrixPositiveLinearMap
          (hρ.partialTraceRight.posSemidef.kronecker hρ.partialTraceLeft.posSemidef)) =
      (Matrix.quantumMutualInfo ρ : EReal) :=
  cstarRelativeEntropy_matrixPositiveLinearMap_kronecker hρ

end MatrixAgreement

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Qubit pure state `|0⟩⟨0|` vs. maximally mixed `2⁻¹ • 1` has C⋆-relative entropy `log 2`. -/
theorem cstarRelativeEntropy_qubit_pure_maximallyMixed :
    cstarRelativeEntropy
      (matrixPositiveLinearMap (Matrix.pureVecDensity_posSemidef (![1, 0] : Fin 2 → ℂ)))
      (matrixPositiveLinearMap (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))) =
      (Real.log 2 : EReal) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ![1, 0]
  have hρ := Matrix.pureVecDensity_posSemidef (![1, 0] : Fin 2 → ℂ)
  rw [cstarRelativeEntropy_matrixPositiveLinearMap hρ (Matrix.PosSemidef.one.smul (by norm_num)),
    hρ.1.relativeEntropy_smul_one (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
    Matrix.vonNeumannEntropy_pureVecDensity (by simp [Fin.sum_univ_two]),
    show RCLike.re ρ.trace = 1 by simp [ρ, Matrix.trace_pureVecDensity, Fin.sum_univ_two],
    Real.log_inv]; norm_num

/-- Two orthogonal pure qubit states `|0⟩⟨0|` and `|1⟩⟨1|` have C⋆-relative entropy `⊤`. -/
theorem cstarRelativeEntropy_qubit_orthogonal_pure :
    cstarRelativeEntropy
      (matrixPositiveLinearMap (Matrix.pureVecDensity_posSemidef (![1, 0] : Fin 2 → ℂ)))
      (matrixPositiveLinearMap (Matrix.pureVecDensity_posSemidef (![0, 1] : Fin 2 → ℂ))) = ⊤ := by
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity ![0, 1]
  rw [cstarRelativeEntropy_matrixPositiveLinearMap (Matrix.pureVecDensity_posSemidef _)
    (Matrix.pureVecDensity_posSemidef _)]
  refine Matrix.relativeEntropy_of_not_ker_le fun hle ↦ ?_
  have hvσ : (![1, 0] : Fin 2 → ℂ) ∈ LinearMap.ker σ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases i <;> simp [σ, Matrix.mulVec, dotProduct, Matrix.pureVecDensity_apply]
  have hvρ := hle hvσ; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvρ
  have h0 := congrFun hvρ 0; simp [Matrix.mulVec, dotProduct, Matrix.pureVecDensity_apply] at h0

/-- The maximally entangled two-qubit Bell state achieves C⋆-mutual information `2 * log 2`. -/
theorem cstarMutualInfo_bellState :
    have hρ := Matrix.isDensityMatrix_pureVecDensity_bellState
    cstarMutualInfo (matrixPositiveLinearMap hρ.posSemidef)
      (matrixPositiveLinearMap
        (hρ.partialTraceRight.posSemidef.kronecker hρ.partialTraceLeft.posSemidef)) =
      ((2 * Real.log 2 : ℝ) : EReal) := by
  intro hρ; rw [cstarMutualInfo_matrixPositiveLinearMap hρ, Matrix.quantumMutualInfo_bellState]

end Witnesses

end CStarAlgebra
end
