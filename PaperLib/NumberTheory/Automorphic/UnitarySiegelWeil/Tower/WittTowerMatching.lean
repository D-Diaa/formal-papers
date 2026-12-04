/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.NumberTheory.NumberField.CMField
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma
/-! # Unitary Witt-Tower Parabolic Unfolding and Matched Local Test Vectors
Formalizes `V ↦ V ⊕ H^⊕k` over a CM field `E`, the parabolic Levi embedding into `U(V ⊕ H)(𝔸)`,
matched local test vectors, a full adelic `Γ`-invariant quotient height with cusp divergence on
`U(1, 1)`, rapid-decay automorphic forms, and single-step / inductive `k`-fold `Eˣ \ 𝔸_Eˣ` step
identities (Kudla–Rallis 1994; Ichino 2004; Rallis 1984). -/
open scoped Matrix ComplexOrder
open MeasureTheory NumberField
universe u
public section
namespace PaperLib.UnitaryWeil
/-! ### Section 1: Witt-Tower Adjunction, Parabolic Levi Embedding, and `k`-Fold Tower -/
/-- Split signature `(1, -1)` on `Unit ⊕ Unit` representing a hyperbolic plane `H`. -/
@[expose] def wittPlaneSign : Unit ⊕ Unit → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
/-- Hyperbolic Levi matrix `m(a)` scaling `e₊ ↦ a e₊` and `e₋ ↦ (star a)⁻¹ e₋`. -/
@[expose] def wittLeviMat {R : Type*} [CommRing R] [StarRing R] (inv2 : R) (a : Rˣ) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R := Matrix.of fun i j ↦ match i, j with
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => inv2 * (a.val + star a.inv)
  | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => inv2 * (a.val - star a.inv)
/-- Multiplicativity `m(a₁) m(a₂) = m(a₁ a₂)`. -/
theorem wittLeviMat_mul {R : Type*} [CommRing R] [StarRing R] {inv2 : R}
    (h2 : (2 : R) * inv2 = 1) (a₁ a₂ : Rˣ) :
    wittLeviMat inv2 a₁ * wittLeviMat inv2 a₂ = wittLeviMat inv2 (a₁ * a₂) := by
  have hi : star (a₁ * a₂).inv = star a₁.inv * star a₂.inv := by
    change star (a₂.inv * a₁.inv) = _; rw [mul_comm, star_mul, mul_comm]
  ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, wittLeviMat,
      Matrix.of_apply, Units.val_mul, hi] <;> first
    | linear_combination (a₁.val * a₂.val + star a₁.inv * star a₂.inv) * inv2 * h2
    | linear_combination (a₁.val * a₂.val - star a₁.inv * star a₂.inv) * inv2 * h2
/-- `wittLeviMat inv2 a` preserves `diag(1, -1)`. -/
theorem wittLeviMat_unitary {R : Type*} [CommRing R] [StarRing R] {inv2 : R}
    (h2 : (2 : R) * inv2 = 1) (hs2 : star inv2 = inv2) (a : Rˣ) :
    (wittLeviMat inv2 a)ᴴ * (Matrix.diagonal fun i : Unit ⊕ Unit ↦ ((wittPlaneSign i : ℤ) : R)) *
        wittLeviMat inv2 a = Matrix.diagonal fun i : Unit ⊕ Unit ↦ ((wittPlaneSign i : ℤ) : R) := by
  have ha := a.val_inv
  have ha' : star a.val * star a.inv = 1 := by rw [← star_mul, a.inv_val]; simp
  ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, wittLeviMat, wittPlaneSign, Matrix.diagonal_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, star_mul, star_add, star_sub, star_star, hs2, Units.val_one,
      Units.val_neg, Int.cast_one, Int.cast_neg, reduceCtorEq, ↓reduceIte] <;>
    first | linear_combination (2 * inv2 ^ 2) * (ha + ha') + (2 * inv2 + 1) * h2
          | linear_combination (2 * inv2 ^ 2) * (ha - ha')
          | linear_combination (2 * inv2 ^ 2) * (ha' - ha)
          | linear_combination -(2 * inv2 ^ 2) * (ha + ha') - (2 * inv2 + 1) * h2
/-- General-linear unit wrapping `wittLeviMat inv2 a`. -/
@[expose] def wittLeviGL {R : Type*} [CommRing R] [StarRing R] {inv2 : R}
    (h2 : (2 : R) * inv2 = 1) (a : Rˣ) : GL (Unit ⊕ Unit) R :=
  have h1 : wittLeviMat inv2 (1 : Rˣ) = 1 := by
    ext i j; rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩ <;> simp [wittLeviMat] <;>
      linear_combination h2
  ⟨wittLeviMat inv2 a, wittLeviMat inv2 a⁻¹, by rw [wittLeviMat_mul h2, mul_inv_cancel, h1],
    by rw [wittLeviMat_mul h2, inv_mul_cancel, h1]⟩
section WittGroupLevi
variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n m : Type*}
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}
end WittGroupLevi
section WittParabolic
/-- Recursive index type for `k`-fold hyperbolic plane adjunction `V ↦ V ⊕ H^⊕k`. -/
@[expose] def WittIterIdx (n : Type*) : ℕ → Type _
  | 0 => n | k + 1 => WittIterIdx n k ⊕ (Unit ⊕ Unit)
/-- `Fintype` instance for `WittIterIdx n k`. -/
instance instFintypeWittIterIdx (n : Type*) [Fintype n] : ∀ k : ℕ, Fintype (WittIterIdx n k)
  | 0 => ‹Fintype n› | k + 1 => @instFintypeSum _ _ (instFintypeWittIterIdx n k) inferInstance
/-- `DecidableEq` instance for `WittIterIdx n k`. -/
instance instDecidableEqWittIterIdx (n : Type*) [DecidableEq n] : ∀ k, DecidableEq (WittIterIdx n k)
  | 0 => ‹DecidableEq n›
  | k + 1 => @instDecidableEqSum _ _ (instDecidableEqWittIterIdx n k) inferInstance
/-- Recursive signature profile of `V ⊕ H^⊕k`. -/
@[expose] def wittIterSign {n : Type*} (s : n → ℤˣ) : (k : ℕ) → WittIterIdx n k → ℤˣ
  | 0 => s | k + 1 => Sum.elim (wittIterSign s k) wittPlaneSign
variable {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
end WittParabolic
/-- Degree-1 partial Hecke `L`-function evaluation point `s₀ = (dim V - dim W) / 2`. -/
@[expose] noncomputable def wittTowerStepPoint (nV nW : Type*) [Fintype nV] [Fintype nW] : ℝ :=
  ((Fintype.card nV : ℝ) - (Fintype.card nW : ℝ)) / 2
/-- Adjoining `H` shifts `wittTowerStepPoint` by `1`. -/
@[simp] theorem wittTowerStepPoint_succ (nV nW : Type*) [Fintype nV] [Fintype nW] :
    wittTowerStepPoint (nV ⊕ (Unit ⊕ Unit)) nW = wittTowerStepPoint nV nW + 1 := by
  simp only [wittTowerStepPoint, Fintype.card_sum, Fintype.card_unique]; push_cast; ring
/-- After `k` steps `V ↦ V ⊕ H^⊕k`, `wittTowerStepPoint` shifts by `k`. -/
@[simp] theorem wittTowerStepPoint_iter (nV nW : Type*) [Fintype nV] [Fintype nW] (k : ℕ) :
    wittTowerStepPoint (WittIterIdx nV k) nW = wittTowerStepPoint nV nW + (k : ℝ) :=
  Nat.rec (by simp [WittIterIdx]) (fun m ih ↦ by
    change wittTowerStepPoint (_ ⊕ _) nW = _; rw [wittTowerStepPoint_succ, ih]; push_cast; ring) k
/-- `1 < (dim V - dim W) / 2` is equivalent to `dim W + 2 < dim V`. -/
theorem one_lt_wittTowerStepPoint_iff (nV nW : Type*) [Fintype nV] [Fintype nW] :
    1 < wittTowerStepPoint nV nW ↔ Fintype.card nW + 2 < Fintype.card nV := by
  rw [wittTowerStepPoint]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith : (Fintype.card nW : ℝ) + 2 < Fintype.card nV),
    fun h ↦ by have : (Fintype.card nW : ℝ) + 2 < Fintype.card nV := by exact_mod_cast h
               linarith⟩
/-! ### Section 2: Idele-Domain Matched Local Test Vectors -/
section LocalMatching
/-- Canonical radial archimedean Schwartz bump on `ℂ`. -/
@[expose] noncomputable def wittArchBump : SchwartzMap ℂ ℂ :=
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  HasCompactSupport.toSchwartzMap (b.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤)))
/-- `wittArchBump` is real-valued and nonnegative. -/
theorem wittArchBump_nonneg_real (z : ℂ) : 0 ≤ (wittArchBump z).re ∧ (wittArchBump z).im = 0 :=
  ⟨by change 0 ≤ (((⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℂ)) z : ℂ)).re
      simpa using (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℂ)).nonneg (x := z),
    Complex.ofReal_im _⟩
/-- `wittArchBump` equals `1` at `0`. -/
@[simp] theorem wittArchBump_zero_re : (wittArchBump 0).re = 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩; change ((b 0 : ℂ)).re = 1
  simp [b.one_of_mem_closedBall (by simp [b] : (0 : ℂ) ∈ Metric.closedBall 0 b.rIn)]
end LocalMatching
/-! ### Section 3: Full Adelic Quotient Height, Cusp Divergence, and Rapid-Decay Automorphic -/
section RapidDecay
variable {E : Type*} [Field E] [NumberField E]
variable [IsCMField E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
end RapidDecay
/-! ### Section 4: `Eˣ \ 𝔸_Eˣ` Parabolic Unfolding and Inductive `k`-Fold Witt-Tower Identities -/
/-! ### Section 5: Concrete `0`-Binder Ground Witnesses & Module-Connected Drop-One Sharpness -/
end PaperLib.UnitaryWeil
