/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.CampanatoDuality

import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Discrete Lipschitz Spaces `Lip_α(ℤ^n)` and `(H^{p, ∞, s}_{at}(ℤ^n))^* ≃ Lip_{n(1/p - 1)}`

Discrete Lipschitz/Hölder spaces `Lip_α(ℤ^n)` (`0 < α < 1`), their equivalence with zero-order
Campanato spaces `L_{p, 0}(ℤ^n) / ℂ` when `n / (n + 1) < p < 1`, generalized Lipschitz–Campanato
duality for `(H^{p, ∞, s}_{at}(ℤ^n))^*` across all `0 < p ≤ 1` (`s ≥ ⌊n(1/p - 1)⌋`), and explicit
non-degeneracy and unboundedness witnesses, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete Lipschitz spaces (`PaperLib.BozaCarroDiscreteHardy.DiscreteLipschitzSpace`,
   `PaperLib.BozaCarroDiscreteHardy.DiscreteLipschitzQuotient`)**: Lipschitz/Hölder seminorm
   `discreteLipschitzENorm`, Banach space completeness, and quotient `Lip_α(ℤ^n) / ℂ`.
2. **Lipschitz–Campanato and Hardy duality
   (`PaperLib.BozaCarroDiscreteHardy.discreteLipschitzEquivCampanato`,
   `PaperLib.BozaCarroDiscreteHardy.discreteLipschitzEquivHardyDual`,
   `PaperLib.BozaCarroDiscreteHardy.discreteHardyDualEquivLipschitzCampanato`)**: continuous linear
   isomorphism
   `Lip_{n(1/p - 1)}(ℤ^n) / ℂ ≃L[ℂ] (H^{p, ∞, 0}_{at}(ℤ^n))^*` for `n / (n + 1) < p < 1`, and
   higher-order identification `(H^{p, ∞, ⌊n(1/p - 1)⌋}_{at}(ℤ^n))^* ≃L[ℂ] Lip_{n(1/p - 1)}^{Camp}`.
3. **Non-degeneracy witnesses**: nontrivial `Lip_α(ℤ^n)` element `lipAbsCoord` (`j ↦ |j_0|^α`),
   linear coordinate exclusion `not_memDiscreteLipschitz_coord` (`α < 1`), and nonzero elements in
   `DiscreteCampanatoQuotient` and `DiscreteHardyDual`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteLipschitzENorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteLipschitzNorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteLipschitz`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteLipschitzSpace`,
  `PaperLib.BozaCarroDiscreteHardy.constLipschitzSubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteLipschitzQuotient`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteLipschitzCampanatoQuotient`,
  `PaperLib.BozaCarroDiscreteHardy.lipAbsCoord`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.instCompleteSpaceDiscreteLipschitzSpace`,
  `PaperLib.BozaCarroDiscreteHardy.discreteLipschitz_campanato_fwd`,
  `PaperLib.BozaCarroDiscreteHardy.discreteLipschitzEquivCampanato`,
  `PaperLib.BozaCarroDiscreteHardy.discreteLipschitzEquivHardyDual`,
  `PaperLib.BozaCarroDiscreteHardy.discreteHardyDualEquivLipschitzCampanato`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteLipschitz_lipAbsCoord`,
  `PaperLib.BozaCarroDiscreteHardy.lipAbsCoord_mk_ne_zero`,
  `PaperLib.BozaCarroDiscreteHardy.not_memDiscreteLipschitz_coord`,
  `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_discreteCampanatoQuotient`,
  `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_discreteHardyDual`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* C. Fefferman and E. M. Stein, *`H^p` spaces of several variables*, Acta Math. **129** (1972),
  137–193.
* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa Cl.
  Sci. (3) **18** (1964), 137–160.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### Discrete Lipschitz Spaces `Lip_α(ℤ^n)` and `(H^p)^* ≃ Lip_{n(1/p - 1)}` -/

section LipschitzSpacesAndDuality

/-- Extended discrete Lipschitz seminorm `sup_{j ≠ k} ‖b j - b k‖ / |j - k|^α`. -/
@[expose] noncomputable def discreteLipschitzENorm (n : ℕ) (α : ℝ)
    (b : (Fin n → ℤ) → ℂ) : ℝ≥0∞ :=
  ⨆ (j : Fin n → ℤ) (k : Fin n → ℤ) (_ : j ≠ k),
    ENNReal.ofReal (‖b j - b k‖ / discreteLatticeNorm (j - k) ^ α)

/-- Real-valued discrete Lipschitz seminorm. -/
@[expose] noncomputable def discreteLipschitzNorm (n : ℕ) (α : ℝ)
    (b : (Fin n → ℤ) → ℂ) : ℝ := (discreteLipschitzENorm n α b).toReal

/-- Membership predicate for `Lip_α(ℤ^n)`. -/
@[expose] def MemDiscreteLipschitz (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) : Prop :=
  discreteLipschitzENorm n α b < ⊤

/-- Definitional equation for `discreteLipschitzENorm`. -/
theorem discreteLipschitzENorm_def (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteLipschitzENorm n α b = ⨆ (j : Fin n → ℤ) (k : Fin n → ℤ) (_ : j ≠ k),
      ENNReal.ofReal (‖b j - b k‖ / discreteLatticeNorm (j - k) ^ α) := rfl

/-- Definitional equation for `discreteLipschitzNorm`. -/
theorem discreteLipschitzNorm_def (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteLipschitzNorm n α b = (discreteLipschitzENorm n α b).toReal := rfl

/-- Nonnegativity of `discreteLipschitzNorm`. -/
theorem discreteLipschitzNorm_nonneg (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) :
    0 ≤ discreteLipschitzNorm n α b := ENNReal.toReal_nonneg

/-- Characterization of `MemDiscreteLipschitz` as finiteness of `discreteLipschitzENorm`. -/
@[grind =] theorem memDiscreteLipschitz_iff (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteLipschitz n α b ↔ discreteLipschitzENorm n α b < ⊤ := Iff.rfl

/-- Difference quotient for distinct `j, k` is bounded by `discreteLipschitzENorm`. -/
theorem discreteLipschitzDiff_le_discreteLipschitzENorm {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ}
    {j k : Fin n → ℤ} (hjk : j ≠ k) :
    ENNReal.ofReal (‖b j - b k‖ / discreteLatticeNorm (j - k) ^ α) ≤
      discreteLipschitzENorm n α b :=
  le_iSup_of_le j (le_iSup₂ (f := fun k (_ : j ≠ k) ↦
    ENNReal.ofReal (‖b j - b k‖ / discreteLatticeNorm (j - k) ^ α)) k hjk)

/-- Pointwise Hölder difference bound `‖b j - b k‖ ≤ ‖b‖_{Lip_α} |j - k|^α`. -/
theorem norm_sub_le_discreteLipschitzNorm_mul {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteLipschitz n α b) (j k : Fin n → ℤ) :
    ‖b j - b k‖ ≤ discreteLipschitzNorm n α b * discreteLatticeNorm (j - k) ^ α := by
  by_cases hjk : j = k
  · subst hjk; simp only [sub_self, norm_zero]
    exact mul_nonneg (discreteLipschitzNorm_nonneg _ _ _)
      (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _)
  · have hpos : 0 < discreteLatticeNorm (j - k) ^ α := Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hjk))) α
    have htr := ENNReal.toReal_mono hb.ne (discreteLipschitzDiff_le_discreteLipschitzENorm hjk)
    rwa [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hpos.le), div_le_iff₀ hpos] at htr

/-- Upper bound criterion for `discreteLipschitzENorm`. -/
theorem discreteLipschitzENorm_le {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ} {C : ℝ≥0∞}
    (h : ∀ j k : Fin n → ℤ, j ≠ k →
      ENNReal.ofReal (‖b j - b k‖ / discreteLatticeNorm (j - k) ^ α) ≤ C) :
    discreteLipschitzENorm n α b ≤ C := iSup_le fun j ↦ iSup₂_le (h j)

@[simp] theorem discreteLipschitzENorm_of_const (n : ℕ) (α : ℝ) (c : ℂ) :
    discreteLipschitzENorm n α (fun _ : Fin n → ℤ ↦ c) = 0 := by
  simp [discreteLipschitzENorm_def]

/-- Extended Lipschitz seminorm of the zero sequence vanishes. -/
theorem discreteLipschitzENorm_zero (n : ℕ) (α : ℝ) :
    discreteLipschitzENorm n α 0 = 0 := discreteLipschitzENorm_of_const n α 0

@[simp] theorem discreteLipschitzNorm_zero (n : ℕ) (α : ℝ) :
    discreteLipschitzNorm n α 0 = 0 := by
  rw [discreteLipschitzNorm_def, discreteLipschitzENorm_zero, ENNReal.toReal_zero]

@[simp] theorem discreteLipschitzENorm_add_const (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) (c : ℂ) :
    discreteLipschitzENorm n α (fun j ↦ b j + c) = discreteLipschitzENorm n α b := by
  simp [discreteLipschitzENorm_def]

@[simp] theorem discreteLipschitzNorm_add_const (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) (c : ℂ) :
    discreteLipschitzNorm n α (fun j ↦ b j + c) = discreteLipschitzNorm n α b := by
  simp [discreteLipschitzNorm_def]

/-- Homogeneity of `discreteLipschitzENorm`. -/
theorem discreteLipschitzENorm_smul (n : ℕ) (α : ℝ) (c : ℂ) (b : (Fin n → ℤ) → ℂ) :
    discreteLipschitzENorm n α (c • b) = ‖c‖ₑ * discreteLipschitzENorm n α b := by
  simp only [discreteLipschitzENorm_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul,
    mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm, ENNReal.mul_iSup]

/-- Homogeneity of `discreteLipschitzNorm`. -/
theorem discreteLipschitzNorm_smul (n : ℕ) (α : ℝ) (c : ℂ) (b : (Fin n → ℤ) → ℂ) :
    discreteLipschitzNorm n α (c • b) = ‖c‖ * discreteLipschitzNorm n α b := by
  simp [discreteLipschitzNorm_def, discreteLipschitzENorm_smul, ENNReal.toReal_mul, ← ofReal_norm]

@[simp] theorem discreteLipschitzENorm_neg (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteLipschitzENorm n α (-b) = discreteLipschitzENorm n α b := by
  simpa [neg_one_smul] using discreteLipschitzENorm_smul n α (-1) b

@[simp] theorem discreteLipschitzNorm_neg (n : ℕ) (α : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteLipschitzNorm n α (-b) = discreteLipschitzNorm n α b := by
  simp [discreteLipschitzNorm_def]

/-- Subadditivity of `discreteLipschitzENorm`. -/
theorem discreteLipschitzENorm_add_le (n : ℕ) (α : ℝ) (b₁ b₂ : (Fin n → ℤ) → ℂ) :
    discreteLipschitzENorm n α (b₁ + b₂) ≤
      discreteLipschitzENorm n α b₁ + discreteLipschitzENorm n α b₂ :=
  discreteLipschitzENorm_le fun j k hjk ↦ by
    have hnn := Real.rpow_nonneg (discreteLatticeNorm_nonneg (j - k)) α
    have htri : ‖(b₁ + b₂) j - (b₁ + b₂) k‖ / discreteLatticeNorm (j - k) ^ α ≤
        ‖b₁ j - b₁ k‖ / discreteLatticeNorm (j - k) ^ α +
          ‖b₂ j - b₂ k‖ / discreteLatticeNorm (j - k) ^ α := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hnn
      exact (congrArg norm (by ring :
        b₁ j + b₂ j - (b₁ k + b₂ k) = (b₁ j - b₁ k) + (b₂ j - b₂ k))).le.trans (norm_add_le _ _)
    exact (ENNReal.ofReal_le_ofReal htri).trans ((ENNReal.ofReal_add
      (div_nonneg (norm_nonneg _) hnn) (div_nonneg (norm_nonneg _) hnn)).trans_le (add_le_add
      (discreteLipschitzDiff_le_discreteLipschitzENorm hjk)
      (discreteLipschitzDiff_le_discreteLipschitzENorm hjk)))

/-- The zero sequence belongs to `Lip_α(ℤ^n)`. -/
theorem memDiscreteLipschitz_zero (n : ℕ) (α : ℝ) : MemDiscreteLipschitz n α 0 := by
  rw [memDiscreteLipschitz_iff, discreteLipschitzENorm_zero]; exact ENNReal.zero_lt_top

/-- Every constant sequence belongs to `Lip_α(ℤ^n)`. -/
theorem memDiscreteLipschitz_const (n : ℕ) (α : ℝ) (c : ℂ) :
    MemDiscreteLipschitz n α (fun _ ↦ c) := by simp [MemDiscreteLipschitz]

/-- Closure of `MemDiscreteLipschitz` under addition. -/
theorem MemDiscreteLipschitz.add {n : ℕ} {α : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteLipschitz n α b₁) (h₂ : MemDiscreteLipschitz n α b₂) :
    MemDiscreteLipschitz n α (b₁ + b₂) :=
  (discreteLipschitzENorm_add_le n α b₁ b₂).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)

/-- Closure of `MemDiscreteLipschitz` under scalar multiplication. -/
theorem MemDiscreteLipschitz.smul {n : ℕ} {α : ℝ} (c : ℂ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteLipschitz n α b) : MemDiscreteLipschitz n α (c • b) := by
  rw [memDiscreteLipschitz_iff, discreteLipschitzENorm_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top hb

/-- Closure of `MemDiscreteLipschitz` under negation. -/
theorem MemDiscreteLipschitz.neg {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteLipschitz n α b) : MemDiscreteLipschitz n α (-b) := by
  rwa [memDiscreteLipschitz_iff, discreteLipschitzENorm_neg]

/-- Closure of `MemDiscreteLipschitz` under subtraction. -/
theorem MemDiscreteLipschitz.sub {n : ℕ} {α : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteLipschitz n α b₁) (h₂ : MemDiscreteLipschitz n α b₂) :
    MemDiscreteLipschitz n α (b₁ - b₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Kernel of `discreteLipschitzENorm` consists of constant sequences. -/
theorem discreteLipschitzENorm_eq_zero_iff {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ} :
    discreteLipschitzENorm n α b = 0 ↔ ∃ c : ℂ, b = fun _ ↦ c := by
  refine ⟨fun hz ↦ ⟨b 0, funext fun j ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ discreteLipschitzENorm_of_const _ _ _⟩
  by_cases hj : j = 0
  · rw [hj]
  · have hpos : 0 < discreteLatticeNorm (j - 0) ^ α := Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hj))) α
    have hq0 : ‖b j - b 0‖ / discreteLatticeNorm (j - 0) ^ α = 0 := le_antisymm
      (ENNReal.ofReal_eq_zero.mp (le_antisymm
        (hz ▸ discreteLipschitzDiff_le_discreteLipschitzENorm (b := b) hj) bot_le))
      (div_nonneg (norm_nonneg _) hpos.le)
    exact sub_eq_zero.mp (norm_eq_zero.mp ((div_eq_zero_iff.mp hq0).resolve_right hpos.ne'))

/-- Seminormed space `Lip_α(ℤ^n)` bundled as a sequence type. -/
@[ext] structure DiscreteLipschitzSpace (n : ℕ) (α : ℝ) where
  /-- Underlying sequence on `ℤ^n`. -/
  toFun : (Fin n → ℤ) → ℂ
  /-- Finite discrete Lipschitz seminorm. -/
  mem : MemDiscreteLipschitz n α toFun

namespace DiscreteLipschitzSpace

instance instZero (n : ℕ) (α : ℝ) : Zero (DiscreteLipschitzSpace n α) :=
  ⟨⟨0, memDiscreteLipschitz_zero n α⟩⟩

instance instAdd (n : ℕ) (α : ℝ) : Add (DiscreteLipschitzSpace n α) :=
  ⟨fun a b ↦ ⟨a.toFun + b.toFun, a.mem.add b.mem⟩⟩

instance instNeg (n : ℕ) (α : ℝ) : Neg (DiscreteLipschitzSpace n α) :=
  ⟨fun a ↦ ⟨-a.toFun, a.mem.neg⟩⟩

instance instSub (n : ℕ) (α : ℝ) : Sub (DiscreteLipschitzSpace n α) :=
  ⟨fun a b ↦ ⟨a.toFun - b.toFun, a.mem.sub b.mem⟩⟩

instance instSMul (n : ℕ) (α : ℝ) : SMul ℂ (DiscreteLipschitzSpace n α) :=
  ⟨fun c a ↦ ⟨c • a.toFun, a.mem.smul c⟩⟩

@[simp] theorem zero_toFun {n : ℕ} {α : ℝ} : (0 : DiscreteLipschitzSpace n α).toFun = 0 := rfl

@[simp] theorem add_toFun {n : ℕ} {α : ℝ} (a b : DiscreteLipschitzSpace n α) :
    (a + b).toFun = a.toFun + b.toFun := rfl

@[simp] theorem neg_toFun {n : ℕ} {α : ℝ} (a : DiscreteLipschitzSpace n α) :
    (-a).toFun = -a.toFun := rfl

@[simp] theorem sub_toFun {n : ℕ} {α : ℝ} (a b : DiscreteLipschitzSpace n α) :
    (a - b).toFun = a.toFun - b.toFun := rfl

@[simp] theorem smul_toFun {n : ℕ} {α : ℝ} (c : ℂ) (a : DiscreteLipschitzSpace n α) :
    (c • a).toFun = c • a.toFun := rfl

noncomputable instance instSeminormedAddCommGroup (n : ℕ) (α : ℝ) :
    SeminormedAddCommGroup (DiscreteLipschitzSpace n α) where
  add_assoc _ _ _ := by ext j; exact add_assoc _ _ _
  zero_add _ := by ext j; exact zero_add _
  add_zero _ := by ext j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext j; exact neg_add_cancel _
  add_comm _ _ := by ext j; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext j; exact sub_eq_add_neg _ _
  norm b := discreteLipschitzNorm n α b.toFun
  dist a b := discreteLipschitzNorm n α (a.toFun - b.toFun)
  dist_self a := by simp
  dist_comm a b := by rw [← neg_sub b.toFun a.toFun, discreteLipschitzNorm_neg]
  dist_triangle a b c := by
    have hs : a.toFun - c.toFun = (a.toFun - b.toFun) + (b.toFun - c.toFun) := by ext j; simp
    rw [hs, discreteLipschitzNorm_def, discreteLipschitzNorm_def, discreteLipschitzNorm_def]
    have ha := (a.mem.sub b.mem).ne
    have hb := (b.mem.sub c.mem).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
      (discreteLipschitzENorm_add_le n α _ _)).trans_eq (ENNReal.toReal_add ha hb)
  dist_eq a b := by
    change discreteLipschitzNorm n α (a.toFun - b.toFun) =
      discreteLipschitzNorm n α (-a.toFun + b.toFun)
    rw [← neg_sub b.toFun a.toFun, discreteLipschitzNorm_neg, sub_eq_add_neg, add_comm]

/-- Definitional equation for the seminorm on `DiscreteLipschitzSpace`. -/
theorem norm_def {n : ℕ} {α : ℝ} (b : DiscreteLipschitzSpace n α) :
    ‖b‖ = discreteLipschitzNorm n α b.toFun := rfl

/-- Definitional equation for the metric distance on `DiscreteLipschitzSpace`. -/
theorem dist_def {n : ℕ} {α : ℝ} (a b : DiscreteLipschitzSpace n α) :
    dist a b = discreteLipschitzNorm n α (a.toFun - b.toFun) := rfl

instance instModule (n : ℕ) (α : ℝ) : Module ℂ (DiscreteLipschitzSpace n α) where
  one_smul _ := by ext j; simp
  mul_smul _ _ _ := by ext j; simp [mul_assoc]
  smul_zero _ := by ext j; simp
  smul_add _ _ _ := by ext j; simp [mul_add]
  add_smul _ _ _ := by ext j; simp [add_mul]
  zero_smul _ := by ext j; simp

noncomputable instance instNormedSpace (n : ℕ) (α : ℝ) :
    NormedSpace ℂ (DiscreteLipschitzSpace n α) where
  norm_smul_le c b := by
    rw [norm_def, norm_def, smul_toFun, discreteLipschitzNorm_smul]

end DiscreteLipschitzSpace

/-- Closed submodule of constant sequences in `DiscreteLipschitzSpace n α`. -/
@[expose] noncomputable def constLipschitzSubmodule (n : ℕ) (α : ℝ) :
    Submodule ℂ (DiscreteLipschitzSpace n α) where
  carrier := {b | ∃ c : ℂ, b.toFun = fun _ ↦ c}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by ext j; simp [h₁, h₂]⟩
  smul_mem' c := fun ⟨c₁, h₁⟩ ↦ ⟨c * c₁, by ext j; simp [h₁]⟩

/-- Membership characterization for `constLipschitzSubmodule`. -/
theorem mem_constLipschitzSubmodule_iff {n : ℕ} {α : ℝ}
    {b : DiscreteLipschitzSpace n α} :
    b ∈ constLipschitzSubmodule n α ↔ ∃ c : ℂ, b.toFun = fun _ ↦ c := Iff.rfl

instance instIsClosedConstLipschitzSubmodule (n : ℕ) (α : ℝ) :
    IsClosed (constLipschitzSubmodule n α : Set (DiscreteLipschitzSpace n α)) := by
  have heq : (constLipschitzSubmodule n α : Set (DiscreteLipschitzSpace n α)) = norm ⁻¹' {0} := by
    ext b; simp only [SetLike.mem_coe, mem_constLipschitzSubmodule_iff, Set.mem_preimage,
      Set.mem_singleton_iff, DiscreteLipschitzSpace.norm_def, discreteLipschitzNorm_def,
      ENNReal.toReal_eq_zero_iff]
    exact ⟨fun h ↦ Or.inl (discreteLipschitzENorm_eq_zero_iff.mpr h),
      fun h ↦ discreteLipschitzENorm_eq_zero_iff.mp (h.resolve_right b.mem.ne)⟩
  rw [heq]; exact isClosed_singleton.preimage continuous_norm

/-- Quotient Banach space `Lip_α(ℤ^n) / ℂ`. -/
abbrev DiscreteLipschitzQuotient (n : ℕ) (α : ℝ) : Type :=
  DiscreteLipschitzSpace n α ⧸ constLipschitzSubmodule n α

namespace DiscreteLipschitzQuotient

/-- Quotient map from `MemDiscreteLipschitz` to `DiscreteLipschitzQuotient`. -/
@[expose] noncomputable def mk {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteLipschitz n α b) : DiscreteLipschitzQuotient n α :=
  Submodule.Quotient.mk ⟨b, hb⟩

/-- Induction principle on `DiscreteLipschitzQuotient` via `MemDiscreteLipschitz` classes. -/
theorem induction_on {n : ℕ} {α : ℝ} {P : DiscreteLipschitzQuotient n α → Prop}
    (h : ∀ (b : (Fin n → ℤ) → ℂ) (hb : MemDiscreteLipschitz n α b), P (mk hb)) :
    ∀ q : DiscreteLipschitzQuotient n α, P q :=
  fun q ↦ Quotient.inductionOn' q fun b ↦ h b.toFun b.mem

@[simp] theorem mk_zero {n : ℕ} {α : ℝ} : mk (memDiscreteLipschitz_zero n α) = 0 := rfl

/-- Compatibility of `DiscreteLipschitzQuotient.mk` with addition. -/
theorem mk_add {n : ℕ} {α : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteLipschitz n α b₁) (h₂ : MemDiscreteLipschitz n α b₂) :
    mk (h₁.add h₂) = mk h₁ + mk h₂ := rfl

/-- Compatibility of `DiscreteLipschitzQuotient.mk` with negation. -/
theorem mk_neg {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteLipschitz n α b) :
    mk hb.neg = -mk hb := rfl

/-- Compatibility of `DiscreteLipschitzQuotient.mk` with subtraction. -/
theorem mk_sub {n : ℕ} {α : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteLipschitz n α b₁) (h₂ : MemDiscreteLipschitz n α b₂) :
    mk (h₁.sub h₂) = mk h₁ - mk h₂ := rfl

/-- Compatibility of `DiscreteLipschitzQuotient.mk` with scalar multiplication. -/
theorem mk_smul {n : ℕ} {α : ℝ} (c : ℂ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteLipschitz n α b) : mk (hb.smul c) = c • mk hb := rfl

/-- Constant sequences represent zero in `DiscreteLipschitzQuotient`. -/
theorem mk_const {n : ℕ} {α : ℝ} (c : ℂ) : mk (memDiscreteLipschitz_const n α c) = 0 := by
  rw [mk, Submodule.Quotient.mk_eq_zero, mem_constLipschitzSubmodule_iff]; exact ⟨c, rfl⟩

/-- Quotient class vanishes iff its representative is constant. -/
theorem mk_eq_zero_iff {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteLipschitz n α b) :
    mk hb = 0 ↔ ∃ c : ℂ, b = fun _ ↦ c := by
  rw [mk, Submodule.Quotient.mk_eq_zero, mem_constLipschitzSubmodule_iff]

/-- Equality of quotient classes iff difference is constant. -/
theorem mk_eq_mk_iff {n : ℕ} {α : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ} (h₁ : MemDiscreteLipschitz n α b₁)
    (h₂ : MemDiscreteLipschitz n α b₂) : mk h₁ = mk h₂ ↔ ∃ c : ℂ, b₁ - b₂ = fun _ ↦ c := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]

@[simp] theorem norm_mk {n : ℕ} {α : ℝ} {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteLipschitz n α b) :
    ‖mk hb‖ = discreteLipschitzNorm n α b := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le _ _) ?_
  change discreteLipschitzNorm n α b ≤ ‖((⟨b, hb⟩ : DiscreteLipschitzSpace n α) :
    DiscreteLipschitzSpace n α ⧸ (constLipschitzSubmodule n α).toAddSubgroup)‖
  rw [QuotientAddGroup.le_norm_iff]; intro m hm
  have hrel : m - ⟨b, hb⟩ ∈ constLipschitzSubmodule n α := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hm
  obtain ⟨c, hc⟩ := mem_constLipschitzSubmodule_iff.mp hrel
  have hm_eq : m.toFun = fun j ↦ b j + c := funext fun j ↦ by
    have := congrFun hc j; simp only [DiscreteLipschitzSpace.sub_toFun, Pi.sub_apply] at this
    exact (sub_eq_iff_eq_add.mp this).trans (add_comm _ _)
  rw [DiscreteLipschitzSpace.norm_def, hm_eq, discreteLipschitzNorm_add_const]

end DiscreteLipschitzQuotient

instance instCompleteSpaceDiscreteLipschitzSpace (n : ℕ) (α : ℝ) :
    CompleteSpace (DiscreteLipschitzSpace n α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let rep : ℕ → (Fin n → ℤ) → ℂ := fun m j ↦ (u m).toFun j - (u m).toFun 0
  have hrep_mem : ∀ m, MemDiscreteLipschitz n α (rep m) := fun m ↦ by
    rw [memDiscreteLipschitz_iff]; dsimp only [rep]; simp_rw [sub_eq_add_neg]
    rw [discreteLipschitzENorm_add_const]; exact (u m).mem
  have hpt : ∀ j : Fin n → ℤ, CauchySeq fun m : ℕ ↦ rep m j := fun j ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let K : ℝ := discreteLatticeNorm j ^ α + 1
    have hK : 0 < K := add_pos_of_nonneg_of_pos (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _)
      zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / K) (div_pos hε hK)
    refine ⟨N, fun m hm r hr ↦ ?_⟩
    rw [Complex.dist_eq, show rep m j - rep r j = (u m - u r).toFun j - (u m - u r).toFun 0 by
      dsimp only [rep]; simp only [DiscreteLipschitzSpace.sub_toFun, Pi.sub_apply]; ring]
    have hbd := (norm_sub_le_discreteLipschitzNorm_mul (u m - u r).mem j 0).trans
      (mul_le_mul_of_nonneg_left
        (by simp only [sub_zero]; exact le_add_of_nonneg_right zero_le_one)
        (discreteLipschitzNorm_nonneg _ _ _))
    rw [DiscreteLipschitzSpace.sub_toFun, ← DiscreteLipschitzSpace.dist_def] at hbd
    exact hbd.trans_lt ((mul_lt_mul_of_pos_right (hN m hm r hr) hK).trans_eq
      (div_mul_cancel₀ _ hK.ne'))
  choose bLim hbLim using fun j ↦ cauchySeq_tendsto_of_complete (hpt j)
  have hdiff_bd : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ j k : Fin n → ℤ, j ≠ k →
      ‖(rep m - bLim) j - (rep m - bLim) k‖ / discreteLatticeNorm (j - k) ^ α ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm j k hjk ↦ ?_⟩
    have hpos : 0 < discreteLatticeNorm (j - k) ^ α := Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hjk))) α
    have ht : Tendsto (fun r ↦ ‖(rep m j - rep r j) - (rep m k - rep r k)‖ /
        discreteLatticeNorm (j - k) ^ α) atTop
        (𝓝 (‖(rep m - bLim) j - (rep m - bLim) k‖ / discreteLatticeNorm (j - k) ^ α)) :=
      (((tendsto_const_nhds.sub (hbLim j)).sub (tendsto_const_nhds.sub (hbLim k))).norm).div_const _
    refine le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun r hr ↦ ?_⟩)
    rw [show (rep m j - rep r j) - (rep m k - rep r k) =
        (u m - u r).toFun j - (u m - u r).toFun k by
      dsimp only [rep]; simp only [DiscreteLipschitzSpace.sub_toFun, Pi.sub_apply]; ring]
    exact (div_le_iff₀ hpos).mpr ((norm_sub_le_discreteLipschitzNorm_mul (u m - u r).mem j k).trans
      (mul_le_mul_of_nonneg_right
        (by simpa [DiscreteLipschitzSpace.dist_def] using (hN m hm r hr).le) hpos.le))
  obtain ⟨N₁, hN₁⟩ := hdiff_bd 1 zero_lt_one
  have hbLim_mem : MemDiscreteLipschitz n α bLim := by
    rw [show bLim = rep N₁ - (rep N₁ - bLim) by ext j; simp]
    exact (hrep_mem N₁).sub ((discreteLipschitzENorm_le fun j k hjk ↦
      ENNReal.ofReal_le_ofReal (hN₁ N₁ le_rfl j k hjk)).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨bLim, hbLim_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hdiff_bd (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [DiscreteLipschitzSpace.dist_def]
  change discreteLipschitzNorm n α ((u m).toFun - bLim) < ε
  rw [show (u m).toFun - bLim = fun j ↦ (rep m - bLim) j + (u m).toFun 0 from
      funext fun j ↦ by simp only [Pi.sub_apply, rep]; ring,
    discreteLipschitzNorm_add_const, discreteLipschitzNorm_def]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (discreteLipschitzENorm_le fun j k hjk ↦
    ENNReal.ofReal_le_ofReal (hN m hm j k hjk))
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at htr; linarith

private lemma polySubmodule_zero_iff {n : ℕ} {P : (Fin n → ℤ) → ℂ} :
    P ∈ polySubmodule n 0 ↔ ∃ c : ℂ, P = fun _ ↦ c := by
  refine ⟨fun hP ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ const_mem_polySubmodule c⟩
  obtain ⟨c, hc⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def 0 P).mpr hP)
  have h0 : polyIdxFinset n 0 = {0} := by
    ext β; simp only [mem_polyIdxFinset, Finset.mem_singleton, Nat.le_zero]
    exact ⟨fun h ↦ funext fun l ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans h.le), fun h ↦ by simp [h]⟩
  exact ⟨c 0, by rw [hc]; ext j; simp [h0, multiPow_zero_exp]⟩

/-- Continuous embedding `Lip_{n(1/p - 1)}(ℤ^n) → L_{p, 0}(ℤ^n)` for `0 < p ≤ 1`. -/
theorem discreteLipschitz_campanato_fwd {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteLipschitz n ((n : ℝ) * (p⁻¹ - 1)) b) :
    MemDiscreteCampanato n p 0 b ∧
      discreteCampanatoNorm n p 0 b ≤
        (√(n : ℝ)) ^ ((n : ℝ) * (p⁻¹ - 1)) * discreteLipschitzNorm n ((n : ℝ) * (p⁻¹ - 1)) b := by
  let α : ℝ := (n : ℝ) * (p⁻¹ - 1)
  have hα : 0 ≤ α := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((one_le_inv₀ hp₀).mpr hp₁))
  let C : ℝ := (√(n : ℝ)) ^ α * discreteLipschitzNorm n α b
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (discreteLipschitzNorm_nonneg _ _ _)
  have hosc : ∀ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L → discreteCampanatoOsc n p 0 b a L ≤ C := by
    intro a L hL; let Q := discreteCube a L
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (discreteCube_nonempty a hL).card_pos
    have hpt : ∀ j ∈ Q, ‖b j - discreteCubePolyProj a L 0 b j‖ ≤ C * (L : ℝ) ^ α := fun j hj ↦ by
      rw [discreteCubePolyProj_zero_eqOn a hL b j, discreteCubeMean_def]
      have hcardC : (Q.card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (discreteCube_nonempty a hL).card_pos.ne'
      rw [show b j - (Q.card : ℂ)⁻¹ * ∑ k ∈ Q, b k = (Q.card : ℂ)⁻¹ * ∑ k ∈ Q, (b j - b k) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hcardC, one_mul], norm_mul, norm_inv, Complex.norm_natCast]
      have hsub : ∀ k ∈ Q, ‖b j - b k‖ ≤ C * (L : ℝ) ^ α := fun k hk ↦ by
        have hnorm : discreteLatticeNorm (j - k) ≤ √(n : ℝ) * (L : ℝ) :=
          discreteLatticeNorm_le_sqrt_mul_of_forall_abs_le hLpos.le fun l ↦ by
            have := mem_discreteCube.mp hj l; have := mem_discreteCube.mp hk l
            rw [Pi.sub_apply]; exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ :
              |j l - k l| ≤ (L : ℤ))
        refine (norm_sub_le_discreteLipschitzNorm_mul hb j k).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (discreteLatticeNorm_nonneg _) hnorm hα)
          (discreteLipschitzNorm_nonneg _ _ _)).trans_eq ?_)
        rw [Real.mul_rpow (Real.sqrt_nonneg _) hLpos.le]; dsimp only [C]; ring
      exact ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hsub))
        (by positivity)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hQpos.ne', one_mul]))
    rw [discreteCampanatoOsc_def]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt)
      (Real.rpow_nonneg hQpos.le _)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcan : (Q.card : ℝ) ^ (-p⁻¹) * ((Q.card : ℝ) * (L : ℝ) ^ α) = 1 := by
      rw [show (Q.card : ℝ) = (L : ℝ) ^ (n : ℝ) by rw [card_discreteCube]; norm_cast,
        ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
        show (n : ℝ) * -p⁻¹ + ((n : ℝ) + α) = 0 by dsimp only [α]; ring, Real.rpow_zero]
    calc (Q.card : ℝ) ^ (-p⁻¹) * ((Q.card : ℝ) * (C * (L : ℝ) ^ α))
        = C * ((Q.card : ℝ) ^ (-p⁻¹) * ((Q.card : ℝ) * (L : ℝ) ^ α)) := by ring
      _ = C * 1 := by rw [hcan]
      _ = C := mul_one C
  refine ⟨(discreteCampanatoENorm_le fun a L hL ↦
      ENNReal.ofReal_le_ofReal (hosc a L hL)).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [discreteCampanatoNorm_def]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (discreteCampanatoENorm_le fun a L hL ↦ ENNReal.ofReal_le_ofReal (hosc a L hL))
  rwa [ENNReal.toReal_ofReal hC] at htr

private lemma discreteLipschitz_campanato_bwd {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) : ∃ C > (0 : ℝ), ∀ {b : (Fin n → ℤ) → ℂ}, MemDiscreteCampanato n p 0 b →
      MemDiscreteLipschitz n ((n : ℝ) * (p⁻¹ - 1)) b ∧
        discreteLipschitzNorm n ((n : ℝ) * (p⁻¹ - 1)) b ≤ C * discreteCampanatoNorm n p 0 b := by
  obtain ⟨Csub, hCsub, hsub_proj⟩ := discreteCubePolyProj_sub_le_of_subset n 0
  let α : ℝ := (n : ℝ) * (p⁻¹ - 1)
  have hα : 0 < α := mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr ((one_lt_inv₀ hp₀).mpr hp₁))
  let r : ℝ := (2 : ℝ) ^ α; have hr1 : 1 < r := Real.one_lt_rpow one_lt_two hα
  let C : ℝ := 2 * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((4 : ℝ) ^ α / (r - 1))) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {b} hb ↦ ?_⟩
  have htelesc : ∀ (u aH : Fin n → ℤ) (LH : ℕ), 2 ≤ LH →
      discreteCube u 1 ⊆ discreteCube aH LH → ‖b u - discreteCubePolyProj aH LH 0 b u‖ ≤
        Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((2 * (LH : ℝ)) ^ α / (r - 1)) *
          discreteCampanatoNorm n p 0 b := fun u aH LH hLH hsub ↦ by
    obtain ⟨K, hK1, hc0, hcK, hcsub, _, hcm⟩ :=
      exists_cubeChain_props le_rfl (by omega : 1 < LH) hsub
    let c := cubeChain aH LH u 1
    have hu_mem : ∀ m, u ∈ discreteCube (c m).1 (c m).2 := fun m ↦ by
      induction m with
      | zero => simp only [c, hc0]; exact mem_discreteCube.mpr fun _ ↦ by omega
      | succ m ih => exact hcsub m ih
    have hproj1 : discreteCubePolyProj u 1 0 b u = b u := by
      rw [discreteCubePolyProj_zero_eqOn u le_rfl b u, discreteCubeMean_def, discreteCube_one]; simp
    have hsum : b u - discreteCubePolyProj aH LH 0 b u = ∑ m ∈ Finset.range K,
        (discreteCubePolyProj (c m).1 (c m).2 0 b u -
          discreteCubePolyProj (c (m + 1)).1 (c (m + 1)).2 0 b u) := by
      rw [← hproj1, Finset.sum_range_sub' (fun m ↦ discreteCubePolyProj (c m).1 (c m).2 0 b u) K]
      dsimp only [c]; rw [hc0, hcK]
    have hstep : ∀ m ∈ Finset.range K,
        ‖discreteCubePolyProj (c m).1 (c m).2 0 b u -
          discreteCubePolyProj (c (m + 1)).1 (c (m + 1)).2 0 b u‖ ≤
          Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * r ^ m * discreteCampanatoNorm n p 0 b := by
      intro m hm; obtain ⟨hcm2, h1m, _, _, h2m, h1m1, _⟩ := hcm m (Finset.mem_range.mp hm)
      have hd := hsub_proj hp₀ hb h1m h1m1 (hcsub m) h2m (hu_mem m)
      have hpow : ((c m).2 : ℝ) ^ (↑n * (p⁻¹ - 1)) = r ^ m := by
        rw [hcm2, mul_one]; push_cast
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast r m]; dsimp only [r]; rw [← Real.rpow_mul zero_le_two, mul_comm α]
      dsimp only [c] at hd ⊢; rwa [hpow] at hd
    have h2K : (2 : ℝ) ^ K ≤ 2 * (LH : ℝ) := by
      obtain ⟨h2', _, _, hLHm, _⟩ := hcm (K - 1) (Nat.sub_lt hK1 zero_lt_one)
      have hnat : 2 ^ (K - 1) ≤ LH := by linarith
      calc (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK1]
        _ ≤ 2 * (LH : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hnat) zero_le_two
    have hrK : r ^ K ≤ (2 * (LH : ℝ)) ^ α := by
      refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by positivity) h2K hα.le)
      dsimp only [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ α) K, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul zero_le_two, mul_comm]
    have hgeo : ∑ m ∈ Finset.range K, r ^ m ≤ (2 * (LH : ℝ)) ^ α / (r - 1) := by
      rw [geom_sum_eq hr1.ne']
      exact div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans hrK) (sub_pos.mpr hr1).le
    rw [hsum]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hstep)).trans ((by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgeo (by positivity)) (discreteCampanatoNorm_nonneg _ _ _ _)))
  have hdiff : ∀ j k : Fin n → ℤ, j ≠ k →
      ‖b j - b k‖ / discreteLatticeNorm (j - k) ^ α ≤ C * discreteCampanatoNorm n p 0 b := by
    intro j k hjk
    let d : ℕ := Finset.univ.sup fun l : Fin n ↦ (j l - k l).natAbs
    let L_jk : ℕ := d + 1; let a_jk : Fin n → ℤ := fun l ↦ min (j l) (k l)
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun l ↦ (j l - k l).natAbs)
    have hd_pos : 1 ≤ d := by
      obtain ⟨l, hl⟩ : ∃ l : Fin n, j l ≠ k l := by
        by_contra h; exact hjk (funext fun l ↦ not_not.mp (not_exists.mp h l))
      exact (Int.natAbs_pos.mpr (sub_ne_zero.mpr hl)).trans_le
        (Finset.le_sup (f := fun l ↦ (j l - k l).natAbs) (Finset.mem_univ l))
    have hL_ge2 : 2 ≤ L_jk := by omega
    have hnorm_pos : 0 < discreteLatticeNorm (j - k) :=
      lt_of_lt_of_le zero_lt_one (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hjk))
    have hd_le : (d : ℝ) ≤ discreteLatticeNorm (j - k) := by
      dsimp only [d]; rw [hl₀]
      have hcoord := abs_coord_le_discreteLatticeNorm (j - k) l₀
      rw [Pi.sub_apply, Int.cast_sub] at hcoord
      have hab : ((j l₀ - k l₀).natAbs : ℝ) = |(j l₀ : ℝ) - (k l₀ : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact hab ▸ hcoord
    have hL_le : (L_jk : ℝ) ≤ 2 * discreteLatticeNorm (j - k) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hL2d : (L_jk : ℝ) ≤ 2 * (d : ℝ) := by push_cast [L_jk]; linarith
      exact hL2d.trans (mul_le_mul_of_nonneg_left hd_le zero_le_two)
    have hsub_u : ∀ u, u = j ∨ u = k → discreteCube u 1 ⊆ discreteCube a_jk L_jk := by
      intro u hu m hm; rw [discreteCube_one, Finset.mem_singleton] at hm; rw [hm]
      exact mem_discreteCube.mpr fun l ↦ by
        have hdl := Finset.le_sup (f := fun l ↦ (j l - k l).natAbs) (Finset.mem_univ l)
        dsimp only [a_jk, L_jk, d] at *; rcases hu with rfl | rfl <;> omega
    have hPeq : discreteCubePolyProj a_jk L_jk 0 b j = discreteCubePolyProj a_jk L_jk 0 b k := by
      rw [discreteCubePolyProj_zero_eqOn a_jk (by omega) b j,
        discreteCubePolyProj_zero_eqOn a_jk (by omega) b k]
    have hbd_jk : ‖b j - b k‖ ≤
        2 * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((2 * (L_jk : ℝ)) ^ α / (r - 1))) *
          discreteCampanatoNorm n p 0 b := by
      have htri : ‖b j - b k‖ ≤ ‖b j - discreteCubePolyProj a_jk L_jk 0 b j‖ +
          ‖b k - discreteCubePolyProj a_jk L_jk 0 b k‖ := by
        rw [show b j - b k = (b j - discreteCubePolyProj a_jk L_jk 0 b j) -
            (b k - discreteCubePolyProj a_jk L_jk 0 b k) by rw [hPeq]; ring]
        exact norm_sub_le _ _
      exact htri.trans ((add_le_add (htelesc j a_jk L_jk hL_ge2 (hsub_u j (Or.inl rfl)))
        (htelesc k a_jk L_jk hL_ge2 (hsub_u k (Or.inr rfl)))).trans_eq (by ring))
    have h2L : (2 * (L_jk : ℝ)) ^ α ≤ (4 : ℝ) ^ α * discreteLatticeNorm (j - k) ^ α := by
      refine (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hL_le zero_le_two)
        hα.le).trans_eq ?_
      rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, Real.mul_rpow (by norm_num) hnorm_pos.le]
    have hpow_pos : 0 < discreteLatticeNorm (j - k) ^ α := Real.rpow_pos_of_pos hnorm_pos α
    rw [div_le_iff₀ hpow_pos]
    refine hbd_jk.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2L (sub_pos.mpr hr1).le)
      (by positivity)) zero_le_two) (discreteCampanatoNorm_nonneg _ _ _ _)).trans ?_)
    have hC1 : 2 * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((4 : ℝ) ^ α / (r - 1))) ≤ C := by
      dsimp only [C]; linarith
    calc 2 * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) *
            ((4 : ℝ) ^ α * discreteLatticeNorm (j - k) ^ α / (r - 1))) *
            discreteCampanatoNorm n p 0 b
        = 2 * (Csub * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * ((4 : ℝ) ^ α / (r - 1))) *
            discreteCampanatoNorm n p 0 b * discreteLatticeNorm (j - k) ^ α := by ring
      _ ≤ C * discreteCampanatoNorm n p 0 b * discreteLatticeNorm (j - k) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1
            (discreteCampanatoNorm_nonneg _ _ _ _)) hpow_pos.le
  refine ⟨(discreteLipschitzENorm_le fun j k hjk ↦
    ENNReal.ofReal_le_ofReal (hdiff j k hjk)).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  rw [discreteLipschitzNorm_def]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (discreteLipschitzENorm_le fun j k hjk ↦ ENNReal.ofReal_le_ofReal (hdiff j k hjk))
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC.le (discreteCampanatoNorm_nonneg _ _ _ _))] at htr

/-- Isomorphism `Lip_{n(1/p - 1)}(ℤ^n)/ℂ ≃L[ℂ] L_{p, 0}(ℤ^n)/𝒫_0` for `0 < p < 1`. -/
noncomputable def discreteLipschitzEquivCampanato {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    DiscreteLipschitzQuotient n ((n : ℝ) * (p⁻¹ - 1)) ≃L[ℂ] DiscreteCampanatoQuotient n p 0 :=
  let hC_bwd := (discreteLipschitz_campanato_bwd hn hp₀ hp₁).choose_spec
  let fwd : DiscreteLipschitzQuotient n ((n : ℝ) * (p⁻¹ - 1)) →L[ℂ]
      DiscreteCampanatoQuotient n p 0 :=
    LinearMap.mkContinuous
      ((constLipschitzSubmodule n ((n : ℝ) * (p⁻¹ - 1))).liftQ
        { toFun := fun b ↦
            DiscreteCampanatoQuotient.mk (discreteLipschitz_campanato_fwd hp₀ hp₁.le b.mem).1
          map_add' := fun b₁ b₂ ↦ by
            rw [← DiscreteCampanatoQuotient.mk_add, DiscreteCampanatoQuotient.mk_eq_mk_iff]
            simp only [DiscreteLipschitzSpace.add_toFun, sub_self, Submodule.zero_mem]
          map_smul' := fun c b ↦ by
            rw [RingHom.id_apply, ← DiscreteCampanatoQuotient.mk_smul,
              DiscreteCampanatoQuotient.mk_eq_mk_iff]
            simp only [DiscreteLipschitzSpace.smul_toFun, sub_self, Submodule.zero_mem] }
        (fun b hb ↦ by
          obtain ⟨c, hc⟩ := mem_constLipschitzSubmodule_iff.mp hb
          rw [LinearMap.mem_ker]; change DiscreteCampanatoQuotient.mk _ = 0
          rw [DiscreteCampanatoQuotient.mk_eq_zero_iff, hc]; exact const_mem_polySubmodule c))
      ((√(n : ℝ)) ^ ((n : ℝ) * (p⁻¹ - 1)))
      (fun q ↦ by
        induction q using DiscreteLipschitzQuotient.induction_on with
        | h b hb =>
          change ‖DiscreteCampanatoQuotient.mk _‖ ≤ _
          rw [DiscreteCampanatoQuotient.norm_mk, DiscreteLipschitzQuotient.norm_mk]
          exact (discreteLipschitz_campanato_fwd hp₀ hp₁.le hb).2)
  let bwd : DiscreteCampanatoQuotient n p 0 →L[ℂ]
      DiscreteLipschitzQuotient n ((n : ℝ) * (p⁻¹ - 1)) :=
    LinearMap.mkContinuous
      ((polyCampanatoSubmodule n p 0).liftQ
        { toFun := fun b ↦ DiscreteLipschitzQuotient.mk (hC_bwd.2 b.mem).1
          map_add' := fun b₁ b₂ ↦ by
            rw [← DiscreteLipschitzQuotient.mk_add, DiscreteLipschitzQuotient.mk_eq_mk_iff]
            exact ⟨0, by ext j; simp⟩
          map_smul' := fun c b ↦ by
            rw [RingHom.id_apply, ← DiscreteLipschitzQuotient.mk_smul,
              DiscreteLipschitzQuotient.mk_eq_mk_iff]
            exact ⟨0, by ext j; simp⟩ }
        (fun b hb ↦ by
          obtain ⟨c, hc⟩ := polySubmodule_zero_iff.mp (mem_polyCampanatoSubmodule_iff.mp hb)
          rw [LinearMap.mem_ker]; change DiscreteLipschitzQuotient.mk _ = 0
          rw [DiscreteLipschitzQuotient.mk_eq_zero_iff]; exact ⟨c, hc⟩))
      (discreteLipschitz_campanato_bwd hn hp₀ hp₁).choose
      (fun q ↦ by
        induction q using DiscreteCampanatoQuotient.induction_on with
        | h b hb =>
          change ‖DiscreteLipschitzQuotient.mk _‖ ≤ _
          rw [DiscreteLipschitzQuotient.norm_mk, DiscreteCampanatoQuotient.norm_mk]
          exact (hC_bwd.2 hb).2)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun q ↦ by induction q using DiscreteLipschitzQuotient.induction_on with | h _ _ => rfl)
    (fun q ↦ by induction q using DiscreteCampanatoQuotient.induction_on with | h _ _ => rfl)

@[simp] theorem discreteLipschitzEquivCampanato_mk {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteLipschitz n ((n : ℝ) * (p⁻¹ - 1)) b) :
    discreteLipschitzEquivCampanato hn hp₀ hp₁ (DiscreteLipschitzQuotient.mk hb) =
      DiscreteCampanatoQuotient.mk (discreteLipschitz_campanato_fwd hp₀ hp₁.le hb).1 := by
  rw [discreteLipschitzEquivCampanato]; rfl

/-- Inverse of `discreteLipschitzEquivCampanato` sends a class `[b]` with `b ∈ Lip_α` to `[b]`. -/
theorem discreteLipschitzEquivCampanato_symm_mk {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {b : (Fin n → ℤ) → ℂ}
    (hbL : MemDiscreteLipschitz n ((n : ℝ) * (p⁻¹ - 1)) b)
    (hbC : MemDiscreteCampanato n p 0 b) :
    (discreteLipschitzEquivCampanato hn hp₀ hp₁).symm (DiscreteCampanatoQuotient.mk hbC) =
      DiscreteLipschitzQuotient.mk hbL :=
  (ContinuousLinearEquiv.symm_apply_eq _).mpr
    (discreteLipschitzEquivCampanato_mk hn hp₀ hp₁ hbL).symm

/-- For `n / (n + 1) < p`, the critical discrete Hardy order `⌊n(1/p - 1)⌋` vanishes. -/
theorem discreteHardyOrder_le_zero_of_lt {n : ℕ} {p : ℝ} (hp₀ : 0 < p)
    (hp_lo : (n : ℝ) / ((n : ℝ) + 1) < p) : discreteHardyOrder n p ≤ 0 := by
  rw [discreteHardyOrder_def, Nat.le_zero, Nat.floor_eq_zero]
  have h1 : (n : ℝ) < p * ((n : ℝ) + 1) := (div_lt_iff₀ (by positivity)).mp hp_lo
  calc (n : ℝ) * (p⁻¹ - 1) = (n : ℝ) * (1 - p) / p := by field_simp [hp₀.ne']
    _ < 1 := (div_lt_one hp₀).mpr (by linarith)

/-- Isomorphism `Lip_{n(1/p - 1)}(ℤ^n)/ℂ ≃L[ℂ] DiscreteHardyDual n p 0` for `n/(n+1) < p < 1`. -/
noncomputable def discreteLipschitzEquivHardyDual {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] (hp_lt : p < 1)
    (hp_lo : (n : ℝ) / ((n : ℝ) + 1) < p) :
    DiscreteLipschitzQuotient n ((n : ℝ) * (p⁻¹ - 1)) ≃L[ℂ] DiscreteHardyDual n p 0 :=
  (discreteLipschitzEquivCampanato hn hp₀.out hp_lt).trans
    (discreteCampanatoEquivHardyDual hn (discreteHardyOrder_le_zero_of_lt hp₀.out hp_lo))

/-- Forward evaluation of `discreteLipschitzEquivHardyDual` factors through
`discreteCampanatoPairing`. -/
theorem discreteLipschitzEquivHardyDual_apply {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] (hp_lt : p < 1)
    (hp_lo : (n : ℝ) / ((n : ℝ) + 1) < p)
    (q : DiscreteLipschitzQuotient n ((n : ℝ) * (p⁻¹ - 1))) :
    discreteLipschitzEquivHardyDual hn hp_lt hp_lo q =
      discreteCampanatoPairing hn (discreteHardyOrder_le_zero_of_lt hp₀.out hp_lo)
        (discreteLipschitzEquivCampanato hn hp₀.out hp_lt q) := by
  unfold discreteLipschitzEquivHardyDual
  simp only [ContinuousLinearEquiv.trans_apply, discreteCampanatoEquivHardyDual_apply]

/-- Pairing `discreteLipschitzEquivHardyDual` on `[b]` against an atom `a` yields `∑ b_j a_j`. -/
theorem discreteLipschitzEquivHardyDual_mk_ofAtom {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] (hp_lt : p < 1)
    (hp_lo : (n : ℝ) / ((n : ℝ) + 1) < p)
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteLipschitz n ((n : ℝ) * (p⁻¹ - 1)) b)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ 0 Q a) :
    discreteLipschitzEquivHardyDual hn hp_lt hp_lo (DiscreteLipschitzQuotient.mk hb)
        (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) = ∑ j ∈ Q, b j * a j := by
  rw [discreteLipschitzEquivHardyDual_apply, discreteLipschitzEquivCampanato_mk,
    discreteCampanatoPairing_mk, DiscreteHardyDual.coe_mk]
  exact discreteCampanatoLinearFunctional_ofAtom hn _ _ ha

/-- Inverse evaluation of `discreteLipschitzEquivHardyDual` lifts `discreteDualCampanatoRep Λ`. -/
theorem discreteLipschitzEquivHardyDual_symm_apply {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] (hp_lt : p < 1)
    (hp_lo : (n : ℝ) / ((n : ℝ) + 1) < p) (Λ : DiscreteHardyDual n p 0) :
    (discreteLipschitzEquivHardyDual hn hp_lt hp_lo).symm Λ =
      (discreteLipschitzEquivCampanato hn hp₀.out hp_lt).symm
        (DiscreteCampanatoQuotient.mk (memDiscreteCampanato_discreteDualCampanatoRep Λ)) := by
  unfold discreteLipschitzEquivHardyDual
  rw [ContinuousLinearEquiv.symm_trans_apply, discreteCampanatoEquivHardyDual_symm_apply]

/-- Higher-order Lipschitz–Campanato quotient `Lip_α^{Camp}(ℤ^n) = L_{n/(n+α), ⌊α⌋}/𝒫_{⌊α⌋}`. -/
abbrev DiscreteLipschitzCampanatoQuotient (n : ℕ) (α : ℝ) : Type :=
  DiscreteCampanatoQuotient n ((n : ℝ) / ((n : ℝ) + α)) (Nat.floor α)

private noncomputable def discreteCampanatoQuotientCongr {n : ℕ} {p₁ p₂ : ℝ} (hp : p₁ = p₂)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) :
    DiscreteCampanatoQuotient n p₁ s₁ ≃L[ℂ] DiscreteCampanatoQuotient n p₂ s₂ := by
  subst hp; subst hs; exact ContinuousLinearEquiv.refl ℂ _

private lemma discreteCampanatoQuotientCongr_mk {n : ℕ} {p₁ p₂ : ℝ} (hp : p₁ = p₂)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) {b : (Fin n → ℤ) → ℂ}
    (hb₁ : MemDiscreteCampanato n p₁ s₁ b) (hb₂ : MemDiscreteCampanato n p₂ s₂ b) :
    discreteCampanatoQuotientCongr hp hs (DiscreteCampanatoQuotient.mk hb₁) =
      DiscreteCampanatoQuotient.mk hb₂ := by
  subst hp; subst hs; rfl

private lemma discreteCampanatoQuotientCongr_symm_mk {n : ℕ} {p₁ p₂ : ℝ} (hp : p₁ = p₂)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) {b : (Fin n → ℤ) → ℂ}
    (hb₁ : MemDiscreteCampanato n p₁ s₁ b) (hb₂ : MemDiscreteCampanato n p₂ s₂ b) :
    (discreteCampanatoQuotientCongr hp hs).symm (DiscreteCampanatoQuotient.mk hb₂) =
      DiscreteCampanatoQuotient.mk hb₁ := by
  subst hp; subst hs; rfl

/-- The dipole representer of `Λ` lies in the reindexed Lipschitz-Campanato space. -/
theorem memDiscreteCampanato_lipschitz_discreteDualCampanatoRep {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)]
    (Λ : DiscreteHardyDual n p (discreteHardyOrder n p)) :
    MemDiscreteCampanato n ((n : ℝ) / ((n : ℝ) + (n : ℝ) * (p⁻¹ - 1)))
      (Nat.floor ((n : ℝ) * (p⁻¹ - 1))) (discreteDualCampanatoRep Λ) := by
  have hp_eq : (n : ℝ) / ((n : ℝ) + (n : ℝ) * (p⁻¹ - 1)) = p := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, hp₀.out.ne']; ring
  rw [hp_eq, ← discreteHardyOrder_def]
  exact memDiscreteCampanato_discreteDualCampanatoRep Λ

/-- General duality
`DiscreteHardyDual n p (discreteHardyOrder n p) ≃L[ℂ] Lip_{n(1/p - 1)}^{Camp}`. -/
noncomputable def discreteHardyDualEquivLipschitzCampanato {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] :
    DiscreteHardyDual n p (discreteHardyOrder n p) ≃L[ℂ]
      DiscreteLipschitzCampanatoQuotient n ((n : ℝ) * (p⁻¹ - 1)) :=
  have hp_eq : (n : ℝ) / ((n : ℝ) + (n : ℝ) * (p⁻¹ - 1)) = p := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, hp₀.out.ne']; ring
  (discreteCampanatoEquivHardyDual hn le_rfl).symm.trans
    (discreteCampanatoQuotientCongr hp_eq.symm (discreteHardyOrder_def n p))

/-- Forward evaluation of `discreteHardyDualEquivLipschitzCampanato` sends `Λ` to `[b_Λ]`. -/
theorem discreteHardyDualEquivLipschitzCampanato_apply {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)]
    (Λ : DiscreteHardyDual n p (discreteHardyOrder n p)) :
    discreteHardyDualEquivLipschitzCampanato hn Λ =
      DiscreteCampanatoQuotient.mk (memDiscreteCampanato_lipschitz_discreteDualCampanatoRep hn Λ)
        := by
  unfold discreteHardyDualEquivLipschitzCampanato
  simp only [ContinuousLinearEquiv.trans_apply, discreteCampanatoEquivHardyDual_symm_apply]
  exact discreteCampanatoQuotientCongr_mk _ _ _ _

/-- Inverse of `discreteHardyDualEquivLipschitzCampanato` pairs `[b]` with atoms as `∑ b_j a_j`. -/
theorem discreteHardyDualEquivLipschitzCampanato_symm_mk_ofAtom {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n ((n : ℝ) / ((n : ℝ) + (n : ℝ) * (p⁻¹ - 1)))
      (Nat.floor ((n : ℝ) * (p⁻¹ - 1))) b)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ (discreteHardyOrder n p) Q a) :
    (discreteHardyDualEquivLipschitzCampanato hn).symm (DiscreteCampanatoQuotient.mk hb)
        (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) = ∑ j ∈ Q, b j * a j := by
  have hp_eq : (n : ℝ) / ((n : ℝ) + (n : ℝ) * (p⁻¹ - 1)) = p := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, hp₀.out.ne']; ring
  have hb' : MemDiscreteCampanato n p (discreteHardyOrder n p) b := by
    rw [discreteHardyOrder_def]; rwa [hp_eq] at hb
  unfold discreteHardyDualEquivLipschitzCampanato
  rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    discreteCampanatoQuotientCongr_symm_mk _ _ hb' hb]
  exact discreteCampanatoEquivHardyDual_mk_ofAtom hn le_rfl hb' ha

/-- Non-constant Hölder test sequence `j ↦ |j_0|^α` on `ℤ^n`. -/
@[expose] noncomputable def lipAbsCoord (n : ℕ) (α : ℝ) (j : Fin n → ℤ) : ℂ :=
  if h : 0 < n then ((|(j ⟨0, h⟩ : ℝ)| ^ α : ℝ) : ℂ) else 0

/-- For `0 ≤ α ≤ 1`, `lipAbsCoord n α` belongs to `Lip_α(ℤ^n)`. -/
theorem memDiscreteLipschitz_lipAbsCoord {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) : MemDiscreteLipschitz n α (lipAbsCoord n α) := by
  refine (discreteLipschitzENorm_le fun j k hjk ↦ ?_).trans_lt (by simp : (1 : ℝ≥0∞) < ⊤)
  have h0 : 0 < n := by omega
  have hpow_pos : 0 < discreteLatticeNorm (j - k) ^ α := Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hjk))) α
  have hdiff : ‖lipAbsCoord n α j - lipAbsCoord n α k‖ ≤ discreteLatticeNorm (j - k) ^ α := by
    simp only [lipAbsCoord, h0, ↓reduceDIte, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    refine (Real.abs_rpow_sub_rpow_le (abs_nonneg _) (abs_nonneg _) hα₀ hα₁).trans
      (Real.rpow_le_rpow (abs_nonneg _) ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hα₀)
    simpa [Pi.sub_apply] using abs_coord_le_discreteLatticeNorm (j - k) ⟨0, h0⟩
  exact (ENNReal.ofReal_le_ofReal ((div_le_one hpow_pos).mpr hdiff)).trans_eq ENNReal.ofReal_one

/-- For `0 < α ≤ 1`, `lipAbsCoord n α` represents a nonzero class modulo constants. -/
theorem lipAbsCoord_mk_ne_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    DiscreteLipschitzQuotient.mk (memDiscreteLipschitz_lipAbsCoord hn hα₀.le hα₁) ≠ 0 := by
  rw [ne_eq, DiscreteLipschitzQuotient.mk_eq_zero_iff]; rintro ⟨c, hc⟩
  have h0 : 0 < n := by omega
  have hc0 := congrFun hc 0; have hc1 := congrFun hc (fun l ↦ if l = ⟨0, h0⟩ then 1 else 0)
  simp only [lipAbsCoord, h0, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero,
    Real.zero_rpow hα₀.ne', Complex.ofReal_zero, ↓reduceIte, Int.cast_one, abs_one,
    Real.one_rpow, Complex.ofReal_one] at hc0 hc1
  exact zero_ne_one (hc0.trans hc1.symm)

/-- For `α < 1`, the linear coordinate `j ↦ j_0` does not belong to `Lip_α(ℤ^n)`. -/
theorem not_memDiscreteLipschitz_coord {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα₁ : α < 1) :
    ¬ MemDiscreteLipschitz n α (fun j : Fin n → ℤ ↦ ((j ⟨0, hn⟩ : ℝ) : ℂ)) := by
  intro hmem
  let b : (Fin n → ℤ) → ℂ := fun j ↦ ((j ⟨0, hn⟩ : ℝ) : ℂ)
  let K : ℝ := max ((√(n : ℝ)) ^ α) 1
  let B : ℝ := max (discreteLipschitzNorm n α b * K) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgap : 0 < 1 - α := sub_pos.mpr hα₁
  let m : ℕ := Nat.ceil (B ^ (1 - α)⁻¹) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_lt : B < (m : ℝ) ^ (1 - α) := by
    have hm_gt : B ^ (1 - α)⁻¹ < (m : ℝ) := by
      have hceil : B ^ (1 - α)⁻¹ ≤ (Nat.ceil (B ^ (1 - α)⁻¹) : ℝ) := Nat.le_ceil _
      push_cast [m]; linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hB.le _) hm_gt hgap
    rwa [← Real.rpow_mul hB.le, inv_mul_cancel₀ hgap.ne', Real.rpow_one] at hpow
  let j : Fin n → ℤ := fun l ↦ if l = ⟨0, hn⟩ then (m : ℤ) else 0
  have hln_lo : (m : ℝ) ≤ discreteLatticeNorm (j - 0) := by
    have h := abs_coord_le_discreteLatticeNorm (j - 0) ⟨0, hn⟩
    rw [Pi.sub_apply, Pi.zero_apply, sub_zero] at h; simpa [j, abs_of_nonneg hm_pos.le] using h
  have hln_hi : discreteLatticeNorm (j - 0) ≤ √(n : ℝ) * (m : ℝ) :=
    discreteLatticeNorm_le_sqrt_mul_of_forall_abs_le hm_pos.le fun l ↦ by
      simp only [sub_zero, j]; split_ifs <;> simp [abs_of_nonneg hm_pos.le, hm_pos.le]
  have hpow_le : discreteLatticeNorm (j - 0) ^ α ≤ K * (m : ℝ) ^ α := by
    rcases le_or_gt 0 α with hα₀ | hα₀
    · exact ((Real.rpow_le_rpow (discreteLatticeNorm_nonneg _) hln_hi hα₀).trans_eq
        (Real.mul_rpow (Real.sqrt_nonneg _) hm_pos.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _))
    · exact ((Real.rpow_le_rpow_of_nonpos hm_pos hln_lo hα₀.le).trans_eq
        (one_mul _).symm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hm_pos.le _))
  have hm_eq : ‖b j - b 0‖ = (m : ℝ) := by simp [b, j]
  have hmr : (m : ℝ) ^ (1 - α) * (m : ℝ) ^ α ≤ B * (m : ℝ) ^ α := by
    calc (m : ℝ) ^ (1 - α) * (m : ℝ) ^ α
        = (m : ℝ) := by rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
      _ = ‖b j - b 0‖ := hm_eq.symm
      _ ≤ discreteLipschitzNorm n α b * discreteLatticeNorm (j - 0) ^ α :=
            norm_sub_le_discreteLipschitzNorm_mul hmem j 0
      _ ≤ discreteLipschitzNorm n α b * (K * (m : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hpow_le (discreteLipschitzNorm_nonneg _ _ _)
      _ = (discreteLipschitzNorm n α b * K) * (m : ℝ) ^ α := by ring
      _ ≤ B * (m : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
  exact absurd (le_of_mul_le_mul_right hmr (Real.rpow_pos_of_pos hm_pos α)) (not_le.mpr hB_lt)

/-- Non-triviality witness: `DiscreteCampanatoQuotient n p s` contains a nonzero element. -/
theorem exists_nonzero_discreteCampanatoQuotient {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (s : ℕ) : ∃ q : DiscreteCampanatoQuotient n p s, q ≠ 0 := by
  let δ₀ : (Fin n → ℤ) → ℂ := fun j ↦ if j = 0 then 1 else 0
  obtain ⟨C, hC, hosc⟩ := discreteCampanatoOsc_le_proj_const n s
  have hmem : MemDiscreteCampanato n p s δ₀ := by
    refine (discreteCampanatoENorm_le fun a L hL ↦ (ENNReal.ofReal_le_ofReal ?_ :
      ENNReal.ofReal _ ≤ ENNReal.ofReal C)).trans_lt ENNReal.ofReal_lt_top
    have hpow : ((discreteCube a L).card : ℝ) ^ (-p⁻¹) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (discreteCube_nonempty a hL).card_pos)
      (neg_nonpos.mpr (inv_nonneg.mpr hp₀.le))
    have hsum : ∑ j ∈ discreteCube a L, ‖δ₀ j - (0 : (Fin n → ℤ) → ℂ) j‖ ≤ 1 := by
      simp only [Pi.zero_apply, sub_zero]
      by_cases h0 : (0 : Fin n → ℤ) ∈ discreteCube a L
      · rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [δ₀, hj]) (fun h ↦ absurd h0 h)]; simp [δ₀]
      · exact (Finset.sum_eq_zero fun j hj ↦ by
          simp [δ₀, show j ≠ 0 by rintro rfl; exact h0 hj]).trans_le zero_le_one
    calc discreteCampanatoOsc n p s δ₀ a L
        ≤ C * ((discreteCube a L).card : ℝ) ^ (-p⁻¹) *
            ∑ j ∈ discreteCube a L, ‖δ₀ j - (0 : (Fin n → ℤ) → ℂ) j‖ :=
          hosc p δ₀ a L hL 0 (Submodule.zero_mem _)
      _ ≤ (C * 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hsum
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hC.le zero_le_one)
      _ = C := by ring
  refine ⟨DiscreteCampanatoQuotient.mk hmem, fun h0 ↦ ?_⟩
  rw [DiscreteCampanatoQuotient.mk_eq_zero_iff] at h0
  have htr : (fun j : Fin n → ℤ ↦ δ₀ (j + fun _ ↦ 1)) ∈ polySubmodule n s :=
    translate_mem_polySubmodule h0 (fun _ : Fin n ↦ (1 : ℤ))
  have hzero : (evalOnSimplex n s) ⟨fun j ↦ δ₀ (j + fun _ ↦ 1), htr⟩ = 0 := by
    ext ⟨α, _⟩; change δ₀ (simplexSite α + fun _ ↦ 1) = 0
    have hne : simplexSite α + (fun _ : Fin n ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
      have h0 := congrFun h ⟨0, hn⟩
      simp only [Pi.add_apply, simplexSite_apply, Pi.zero_apply] at h0
      omega
    simp [δ₀, hne]
  have hp0 := congrArg Subtype.val ((evalOnSimplex n s).injective (hzero.trans (map_zero _).symm))
  have h1 := congrFun hp0 (-(fun _ : Fin n ↦ (1 : ℤ))); simp [δ₀] at h1

/-- Non-triviality witness: `DiscreteHardyDual n p s` contains a nonzero functional. -/
theorem exists_nonzero_discreteHardyDual {n : ℕ} (hn : 1 ≤ n) {p : ℝ} [hp₀ : Fact (0 < p)]
    [hp₁ : Fact (p ≤ 1)] {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ Λ : DiscreteHardyDual n p s, Λ ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_nonzero_discreteCampanatoQuotient hn hp₀.out s
  exact ⟨discreteCampanatoEquivHardyDual hn hs q, fun h ↦
    hq ((discreteCampanatoEquivHardyDual hn hs).injective (h.trans (map_zero _).symm))⟩

end LipschitzSpacesAndDuality

end PaperLib.BozaCarroDiscreteHardy
