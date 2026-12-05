/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Convex.StopLossOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Absolute Majorization, Convex Ramp Characterizations, and `(a, b)`-Majorization

Weak absolute majorization, monotonically even functions, four-way convex and piecewise-linear
ramp characterizations of classical majorization orders, and weighted affine `(a, b)`-majorization
on finite index types (Marshall--Olkin--Arnold 2011; Veinott 1971; Eaton 1984; Zhan 2005;
Niezgoda 2012):

1. **Absolute decreasing rearrangement and monotonically even maps**: `Analysis.absDecSort`,
   `Analysis.WeaklyAbsMajorizedBy`, `Analysis.IsSignEven`, `Analysis.IsMonotonicallyEven`,
   `Analysis.IsMonotonicallyEven.le_of_weaklyAbsMajorizedBy`,
   `Analysis.Even.isMonotonicallyEven_sum_of_convex`.
2. **Four-way TFAE characterizations (`Fin n → ℝ`)**: `Analysis.weaklySubmajorizedBy_tfae`,
   `Analysis.weaklySupermajorizedBy_tfae`, `Analysis.majorizedBy_tfae`,
   `Analysis.weaklyAbsMajorizedBy_tfae`, and non-continuous Schur-convex variants.
3. **`(a, b)`-majorization (`{E : Type*} [Fintype E]`)**: `Analysis.ABMajorizedBy`,
   `Analysis.WeaklySubABMajorizedBy`, `Analysis.WeaklySuperABMajorizedBy`,
   `Analysis.WeaklyAbsABMajorizedBy`, bridges at `a = 1, b = 0`, and ramp/split characterizations.
4. **Least `(a, b)`-majorized elements and separation witnesses**: `Analysis.IsLeastABMajorized`
   (and weak/absolute variants), uniqueness on convex sets, and `Fin 2`/`Fin 3` witnesses.
-/

public section

open Finset Function

namespace Analysis

/-! ### 1. Absolute decreasing rearrangement and monotonically even functions -/

section AbsMajorization

variable {n : ℕ}

/-- Decreasing rearrangement of coordinatewise absolute values: `|x|_↓ := decSort |x|`. -/
noncomputable def absDecSort (x : Fin n → ℝ) : Fin n → ℝ := TauCeti.decSort (fun i ↦ |x i|)

theorem absDecSort_def (x : Fin n → ℝ) :
    absDecSort x = TauCeti.decSort (fun i ↦ |x i|) := by rw [absDecSort]

@[simp, grind =] theorem absDecSort_apply (x : Fin n → ℝ) (i : Fin n) :
    absDecSort x i = TauCeti.decSort (fun j ↦ |x j|) i := by rw [absDecSort_def]

theorem absDecSort_antitone (x : Fin n → ℝ) : Antitone (absDecSort x) := by
  rw [absDecSort_def]; exact TauCeti.decSort_antitone _

theorem absDecSort_nonneg (x : Fin n → ℝ) (i : Fin n) : 0 ≤ absDecSort x i := by
  rw [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _

@[simp, grind =] theorem absDecSort_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    absDecSort (x ∘ σ) = absDecSort x := by
  rw [absDecSort_def, absDecSort_def]; exact TauCeti.decSort_comp_perm (fun i ↦ |x i|) σ

@[simp, grind =] theorem absDecSort_neg (x : Fin n → ℝ) : absDecSort (-x) = absDecSort x := by
  rw [absDecSort_def, absDecSort_def]; congr 1; ext i; exact abs_neg (x i)

theorem absDecSort_abs (x : Fin n → ℝ) : absDecSort (fun i ↦ |x i|) = absDecSort x := by
  rw [absDecSort_def, absDecSort_def]; congr 1; ext i; exact abs_abs (x i)

theorem sum_absDecSort (x : Fin n → ℝ) : ∑ i, absDecSort x i = ∑ i, |x i| := by
  rw [absDecSort_def]; exact TauCeti.sum_decSort (fun i ↦ |x i|)

/-- **Weak absolute majorization** (`x ≺_{w,|} y`): `(|x i|)_i ≺_w (|y i|)_i`. -/
def WeaklyAbsMajorizedBy (x y : Fin n → ℝ) : Prop :=
  TauCeti.WeaklySubmajorizedBy (fun i ↦ |x i|) (fun i ↦ |y i|)

theorem weaklyAbsMajorizedBy_def {x y : Fin n → ℝ} : WeaklyAbsMajorizedBy x y ↔
    TauCeti.WeaklySubmajorizedBy (fun i ↦ |x i|) (fun i ↦ |y i|) := by rw [WeaklyAbsMajorizedBy]

@[simp, grind =] theorem weaklyAbsMajorizedBy_iff {x y : Fin n → ℝ} : WeaklyAbsMajorizedBy x y ↔
    ∀ k : ℕ, TauCeti.prefixSum k (absDecSort x) ≤ TauCeti.prefixSum k (absDecSort y) := by
  rw [weaklyAbsMajorizedBy_def, TauCeti.weaklySubmajorizedBy_def, absDecSort_def, absDecSort_def]

theorem WeaklyAbsMajorizedBy.iff_prefixSum {x y : Fin n → ℝ} : WeaklyAbsMajorizedBy x y ↔
    ∀ k : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), absDecSort x i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), absDecSort y i := by
  rw [weaklyAbsMajorizedBy_iff]; simp only [TauCeti.prefixSum_def]

theorem WeaklyAbsMajorizedBy.iff_forall_fin {x y : Fin n → ℝ} : WeaklyAbsMajorizedBy x y ↔
    ∀ k : Fin n, ∑ i ∈ Finset.Iic k, absDecSort x i ≤ ∑ i ∈ Finset.Iic k, absDecSort y i := by
  rw [weaklyAbsMajorizedBy_def, TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    absDecSort_def, absDecSort_def]

namespace WeaklyAbsMajorizedBy
theorem refl (x : Fin n → ℝ) : WeaklyAbsMajorizedBy x x :=
  weaklyAbsMajorizedBy_def.mpr (TauCeti.WeaklySubmajorizedBy.refl _)

@[trans] theorem trans {x y z : Fin n → ℝ} (hxy : WeaklyAbsMajorizedBy x y)
    (hyz : WeaklyAbsMajorizedBy y z) : WeaklyAbsMajorizedBy x z :=
  weaklyAbsMajorizedBy_def.mpr
    ((weaklyAbsMajorizedBy_def.mp hxy).trans (weaklyAbsMajorizedBy_def.mp hyz))

theorem of_weaklySubmajorizedBy_nonneg {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : TauCeti.WeaklySubmajorizedBy x y) : WeaklyAbsMajorizedBy x y := by
  rw [weaklyAbsMajorizedBy_def]
  rwa [show (fun i ↦ |x i|) = x from funext fun i ↦ abs_of_nonneg (hx i),
    show (fun i ↦ |y i|) = y from funext fun i ↦ abs_of_nonneg (hy i)]

theorem of_abs_le {x y : Fin n → ℝ} (h : ∀ i, |x i| ≤ |y i|) : WeaklyAbsMajorizedBy x y :=
  weaklyAbsMajorizedBy_def.mpr (TauCeti.WeaklySubmajorizedBy.of_le h)

theorem comp_perm_left {x y : Fin n → ℝ} (h : WeaklyAbsMajorizedBy x y)
    (σ : Equiv.Perm (Fin n)) : WeaklyAbsMajorizedBy (x ∘ σ) y := by
  rw [weaklyAbsMajorizedBy_iff, absDecSort_comp_perm]; exact weaklyAbsMajorizedBy_iff.mp h

theorem comp_perm_right {x y : Fin n → ℝ} (h : WeaklyAbsMajorizedBy x y)
    (σ : Equiv.Perm (Fin n)) : WeaklyAbsMajorizedBy x (y ∘ σ) := by
  rw [weaklyAbsMajorizedBy_iff, absDecSort_comp_perm]; exact weaklyAbsMajorizedBy_iff.mp h

theorem neg_left {x y : Fin n → ℝ} (h : WeaklyAbsMajorizedBy x y) :
    WeaklyAbsMajorizedBy (-x) y := by
  rw [weaklyAbsMajorizedBy_iff, absDecSort_neg]; exact weaklyAbsMajorizedBy_iff.mp h

theorem neg_right {x y : Fin n → ℝ} (h : WeaklyAbsMajorizedBy x y) :
    WeaklyAbsMajorizedBy x (-y) := by
  rw [weaklyAbsMajorizedBy_iff, absDecSort_neg]; exact weaklyAbsMajorizedBy_iff.mp h

theorem smul {x y : Fin n → ℝ} (h : WeaklyAbsMajorizedBy x y) (c : ℝ) :
    WeaklyAbsMajorizedBy (c • x) (c • y) := by
  rw [weaklyAbsMajorizedBy_def]
  have hmul (z : Fin n → ℝ) : (fun i ↦ |(c • z) i|) = |c| • (fun i ↦ |z i|) := by
    ext i; simp [abs_mul]
  rw [hmul x, hmul y]; exact (weaklyAbsMajorizedBy_def.mp h).smul (abs_nonneg c)

theorem sum_abs_le {x y : Fin n → ℝ} (h : WeaklyAbsMajorizedBy x y) :
    ∑ i, |x i| ≤ ∑ i, |y i| := (weaklyAbsMajorizedBy_def.mp h).sum_le
end WeaklyAbsMajorizedBy

/-- Explicit characterization of weak absolute majorization on `Fin 2`. -/
theorem weaklyAbsMajorizedBy_fin2_iff {a b c d : ℝ} :
    WeaklyAbsMajorizedBy ![a, b] ![c, d] ↔ max |a| |b| ≤ max |c| |d| ∧ |a| + |b| ≤ |c| + |d| := by
  rw [weaklyAbsMajorizedBy_def,
    show (fun i : Fin 2 ↦ |(![a, b] : Fin 2 → ℝ) i|) = ![|a|, |b|] by ext i; fin_cases i <;> rfl,
    show (fun i : Fin 2 ↦ |(![c, d] : Fin 2 → ℝ) i|) = ![|c|, |d|] by ext i; fin_cases i <;> rfl,
    TauCeti.weaklySubmajorizedBy_fin2_iff]

/-- `Φ : (Fin n → ℝ) → ℝ` is **sign-even** if negating any single coordinate preserves `Φ x`. -/
def IsSignEven (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (i : Fin n), Φ (Function.update x i (-x i)) = Φ x

theorem isSignEven_def {Φ : (Fin n → ℝ) → ℝ} : IsSignEven Φ ↔
    ∀ (x : Fin n → ℝ) (i : Fin n), Φ (Function.update x i (-x i)) = Φ x := by rw [IsSignEven]

@[simp, grind =] theorem isSignEven_iff {Φ : (Fin n → ℝ) → ℝ} : IsSignEven Φ ↔
    ∀ (x : Fin n → ℝ) (i : Fin n), Φ (Function.update x i (-x i)) = Φ x := isSignEven_def

/-- A sign-even function depends only on coordinatewise absolute values. -/
theorem IsSignEven.apply_abs_eq {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsSignEven Φ) (x : Fin n → ℝ) :
    Φ (fun i ↦ |x i|) = Φ x := by
  classical
  let flipOn : Finset (Fin n) → Fin n → ℝ := fun S i ↦ if i ∈ S then |x i| else x i
  have hS : ∀ S : Finset (Fin n), Φ (flipOn S) = Φ x := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rw [show flipOn ∅ = x by ext i; simp [flipOn]]
    | @insert a S ha ih =>
      rcases le_total 0 (x a) with hxa | hxa
      · rw [show flipOn (insert a S) = flipOn S by
          ext i; by_cases hia : i = a <;> simp [flipOn, hia, ha, abs_of_nonneg hxa], ih]
      · rw [show flipOn (insert a S) = Function.update (flipOn S) a (-(flipOn S a)) by
          ext i; by_cases hia : i = a <;> simp [flipOn, hia, ha, abs_of_nonpos hxa], hΦ, ih]
  rw [← show flipOn Finset.univ = fun i ↦ |x i| by ext i; simp [flipOn], hS]

theorem IsSignEven.apply_neg_eq {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsSignEven Φ) (x : Fin n → ℝ) :
    Φ (-x) = Φ x := by
  rw [← hΦ.apply_abs_eq (-x), ← hΦ.apply_abs_eq x]; congr 1; ext i; exact abs_neg (x i)

/-- `Φ : (Fin n → ℝ) → ℝ` is **monotonically even** if it is sign-even, coordinatewise
nonincreasing on `(-∞, 0]`, and coordinatewise nondecreasing on `[0, ∞)`. -/
def IsMonotonicallyEven (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  IsSignEven Φ ∧
    (∀ (x : Fin n → ℝ) (i : Fin n) (ε : ℝ),
      0 < ε → x i ≤ 0 → Φ x ≤ Φ (Function.update x i (x i - ε))) ∧
    (∀ (x : Fin n → ℝ) (i : Fin n) (ε : ℝ),
      0 < ε → 0 ≤ x i → Φ x ≤ Φ (Function.update x i (x i + ε)))

theorem isMonotonicallyEven_def {Φ : (Fin n → ℝ) → ℝ} : IsMonotonicallyEven Φ ↔ IsSignEven Φ ∧
    (∀ (x : Fin n → ℝ) (i : Fin n) (ε : ℝ),
      0 < ε → x i ≤ 0 → Φ x ≤ Φ (Function.update x i (x i - ε))) ∧
    (∀ (x : Fin n → ℝ) (i : Fin n) (ε : ℝ),
      0 < ε → 0 ≤ x i → Φ x ≤ Φ (Function.update x i (x i + ε))) := by rw [IsMonotonicallyEven]

@[simp, grind =] theorem isMonotonicallyEven_iff {Φ : (Fin n → ℝ) → ℝ} :
    IsMonotonicallyEven Φ ↔ IsSignEven Φ ∧
      (∀ (x : Fin n → ℝ) (i : Fin n) (ε : ℝ),
        0 < ε → x i ≤ 0 → Φ x ≤ Φ (Function.update x i (x i - ε))) ∧
      (∀ (x : Fin n → ℝ) (i : Fin n) (ε : ℝ),
        0 < ε → 0 ≤ x i → Φ x ≤ Φ (Function.update x i (x i + ε))) := isMonotonicallyEven_def

namespace IsMonotonicallyEven
theorem isSignEven {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsMonotonicallyEven Φ) : IsSignEven Φ := hΦ.1

theorem apply_abs_eq {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsMonotonicallyEven Φ) (x : Fin n → ℝ) :
    Φ (fun i ↦ |x i|) = Φ x := hΦ.1.apply_abs_eq x

/-- A monotonically even function is coordinatewise monotone on the nonnegative orthant. -/
theorem monotoneOn_nonneg {Φ : (Fin n → ℝ) → ℝ} (hΦ : IsMonotonicallyEven Φ) :
    MonotoneOn Φ {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
  classical
  intro x hx y _ hxy
  let patch : Finset (Fin n) → Fin n → ℝ := fun S i ↦ if i ∈ S then y i else x i
  have hS : ∀ S : Finset (Fin n), Φ x ≤ Φ (patch S) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rw [show patch ∅ = x by ext i; simp [patch]]
    | @insert a S ha ih =>
      rcases (hxy a).eq_or_lt with heq | hlt
      · rw [show patch (insert a S) = patch S by
          ext i; by_cases hia : i = a <;> simp [patch, hia, ha, heq]]; exact ih
      · have hupd : patch (insert a S) =
            Function.update (patch S) a (patch S a + (y a - x a)) := by
          ext i; by_cases hia : i = a <;> simp [patch, hia, ha]
        have ha0 : 0 ≤ patch S a := by simp [patch, ha, hx a]
        exact ih.trans (by
          rw [hupd]; exact hΦ.2.2 (patch S) a (y a - x a) (sub_pos.mpr hlt) ha0)
  rw [← show patch Finset.univ = y by ext i; simp [patch]]; exact hS Finset.univ

/-- **Weak absolute majorization transfer:** monotonically even Schur-convex functions preserve
weak absolute majorization (`x ≺_{w,|} y → Φ x ≤ Φ y`). -/
theorem le_of_weaklyAbsMajorizedBy {Φ : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ}
    (hΦ : IsMonotonicallyEven Φ) (hschur : TauCeti.IsSchurConvex Φ)
    (hxy : WeaklyAbsMajorizedBy x y) : Φ x ≤ Φ y := by
  rw [← hΦ.apply_abs_eq x, ← hΦ.apply_abs_eq y]
  exact (hschur.isSchurConvexOn {z | ∀ i, 0 ≤ z i}).le_of_weaklySubmajorizedBy_pi
    (convex_Ici 0) hΦ.monotoneOn_nonneg (fun i ↦ abs_nonneg (x i))
    (fun i ↦ abs_nonneg (y i)) hxy
end IsMonotonicallyEven

/-- An even convex function `φ : ℝ → ℝ` is monotone on `[0, ∞)`. -/
theorem Even.monotoneOn_Ici_of_convexOn {φ : ℝ → ℝ}
    (heven : Function.Even φ) (hconv : ConvexOn ℝ Set.univ φ) :
    MonotoneOn φ (Set.Ici (0 : ℝ)) := by
  have h0 (z : ℝ) : φ 0 ≤ φ z := by
    have h := hconv.2 (Set.mem_univ z) (Set.mem_univ (-z))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [heven z, smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * z + (1 / 2 : ℝ) * -z = 0 by ring] at h; linarith
  intro u hu v _ huv; have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
  rcases (hu0.trans huv).eq_or_lt with hv0 | hvpos
  · rw [le_antisymm (hv0 ▸ huv) hu0, ← hv0]
  · have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ v)
      (sub_nonneg.mpr ((div_le_one hvpos).mpr huv)) (div_nonneg hu0 hvpos.le)
      (sub_add_cancel 1 (u / v))
    simp only [smul_eq_mul, mul_zero, zero_add] at h; rw [div_mul_cancel₀ u hvpos.ne'] at h
    linarith [mul_le_mul_of_nonneg_left (h0 v) (sub_nonneg.mpr ((div_le_one hvpos).mpr huv))]

/-- An even convex function `φ : ℝ → ℝ` is antitone on `(-∞, 0]`. -/
theorem Even.antitoneOn_Iic_of_convexOn {φ : ℝ → ℝ}
    (heven : Function.Even φ) (hconv : ConvexOn ℝ Set.univ φ) :
    AntitoneOn φ (Set.Iic (0 : ℝ)) := by
  have hmono := Even.monotoneOn_Ici_of_convexOn heven hconv
  intro u _ v hv huv; rw [← heven u, ← heven v]
  exact hmono (Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hv)))
    (Set.mem_Ici.mpr (neg_nonneg.mpr (huv.trans (Set.mem_Iic.mp hv)))) (neg_le_neg huv)

private lemma sum_update_le_of_le (φ : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) {v : ℝ}
    (hv : φ (x i) ≤ φ v) : ∑ j, φ (x j) ≤ ∑ j, φ (Function.update x i v j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact add_le_add hv (le_of_eq <| Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

/-- If `φ : ℝ → ℝ` is even and convex on `ℝ`, then `x ↦ ∑ i, φ (x i)` is monotonically even. -/
theorem Even.isMonotonicallyEven_sum_of_convex {φ : ℝ → ℝ}
    (heven : Function.Even φ) (hconv : ConvexOn ℝ Set.univ φ) :
    IsMonotonicallyEven (fun x : Fin n → ℝ ↦ ∑ i, φ (x i)) := by
  have hmono := Even.monotoneOn_Ici_of_convexOn heven hconv
  have hanti := Even.antitoneOn_Iic_of_convexOn heven hconv
  refine ⟨fun x i ↦ Finset.sum_congr rfl fun j _ ↦ ?_, fun x i ε hε hxi ↦ ?_,
    fun x i ε hε hxi ↦ ?_⟩
  · by_cases hji : j = i
    · rw [hji, Function.update_self, heven]
    · rw [Function.update_of_ne hji]
  · exact sum_update_le_of_le φ x i
      (hanti (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr hxi) (by linarith))
  · exact sum_update_le_of_le φ x i
      (hmono (Set.mem_Ici.mpr hxi) (Set.mem_Ici.mpr (by linarith)) (by linarith))

end AbsMajorization

/-! ### 2. Four-way TFAE characterizations of classical majorization orders -/

section ClassicalTFAE

private lemma tfae_of_cycle4 {P₁ P₂ P₃ P₄ : Prop}
    (h12 : P₁ → P₂) (h23 : P₂ → P₃) (h34 : P₃ → P₄) (h41 : P₄ → P₁) :
    [P₁, P₂, P₃, P₄].TFAE := by
  have h13 : P₁ → P₃ := fun h ↦ h23 (h12 h); have h14 : P₁ → P₄ := fun h ↦ h34 (h13 h)
  have h24 : P₂ → P₄ := fun h ↦ h34 (h23 h); have h21 : P₂ → P₁ := fun h ↦ h41 (h24 h)
  have h31 : P₃ → P₁ := fun h ↦ h41 (h34 h); have h32 : P₃ → P₂ := fun h ↦ h12 (h31 h)
  have h42 : P₄ → P₂ := fun h ↦ h12 (h41 h); have h43 : P₄ → P₃ := fun h ↦ h23 (h42 h)
  intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact Iff.rfl | exact ⟨by assumption, by assumption⟩

private lemma tfae_first_iff_third {P₁ P₂ P₃ P₄ : Prop} (h : [P₁, P₂, P₃, P₄].TFAE) : P₁ ↔ P₃ :=
  h P₁ (List.mem_cons_self ..) P₃
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i, Continuous (f i)) → Continuous (fun x ↦ ∑ i, f i x)
  | 0, _, _ => by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using continuous_const
  | _ + 1, f, hf => by
    simp only [Fin.sum_univ_succ]; exact (hf 0).add (continuous_sum_fin fun i ↦ hf i.succ)

private lemma convexOn_comp_neg {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ φ (-z)) := by
  refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]; rw [show -(p * u + q * v) = p * (-u) + q * (-v) by ring]
  exact hconv.2 (Set.mem_univ (-u)) (Set.mem_univ (-v)) hp hq hpq

private lemma convexOn_max_zero_add (α : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max 0 (α + z)) :=
  (convexOn_const 0 convex_univ).sup
    ((convexOn_const α convex_univ).add (convexOn_id convex_univ))

private lemma convexOn_max_zero_sub (α : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max 0 (α - z)) :=
  (convexOn_const 0 convex_univ).sup
    ((convexOn_const α convex_univ).sub (concaveOn_id convex_univ))

private lemma convexOn_abs_ramp (α : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (α - z) (max 0 (α + z))) :=
  ((convexOn_const α convex_univ).sub (concaveOn_id convex_univ)).sup (convexOn_max_zero_add α)

private lemma even_abs_ramp (α : ℝ) :
    Function.Even (fun z : ℝ ↦ max (α - z) (max 0 (α + z))) := fun z ↦ by
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  rw [← max_assoc, max_comm (α + z) 0, max_comm (max 0 (α + z)) (α - z)]

private lemma max_abs_ramp_eq_of_nonpos {α : ℝ} (hα : α ≤ 0) (z : ℝ) :
    max (α - z) (max 0 (α + z)) = max 0 (α + |z|) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, max_eq_right (le_max_of_le_left (by linarith))]
  · rw [abs_of_nonpos hz, max_eq_left (by linarith : α + z ≤ 0), max_comm, sub_eq_add_neg]

private lemma prefixSum_decSort_le_of_sum_max_add_le {n : ℕ} (x y : Fin n → ℝ) (k : ℕ)
    (hk : 0 < k) (hkn : k ≤ n)
    (hα : ∑ i, max 0 (-TauCeti.decSort y ⟨k - 1, by omega⟩ + x i) ≤
      ∑ i, max 0 (-TauCeti.decSort y ⟨k - 1, by omega⟩ + y i)) :
    TauCeti.prefixSum k (TauCeti.decSort x) ≤ TauCeti.prefixSum k (TauCeti.decSort y) := by
  classical
  set α : ℝ := -TauCeti.decSort y ⟨k - 1, by omega⟩
  set A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  have hsum_sort (z : Fin n → ℝ) : ∑ i, max 0 (α + z i) =
      ∑ i ∈ A, max 0 (α + TauCeti.decSort z i) +
        ∑ i ∈ Aᶜ, max 0 (α + TauCeti.decSort z i) := by
    rw [← Equiv.sum_comp (Tuple.sortDesc z) (fun i ↦ max 0 (α + z i))]
    simp_rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    rw [← Finset.sum_add_sum_compl A]
  have hy1 : ∑ i ∈ A, max 0 (α + TauCeti.decSort y i) =
      (#A : ℝ) * α + TauCeti.prefixSum k (TauCeti.decSort y) := by
    rw [Finset.sum_congr rfl fun i hi ↦ max_eq_right (by
      linarith [TauCeti.decSort_antitone y (a := i) (b := ⟨k - 1, by omega⟩)
        (Fin.le_def.mpr (Nat.le_pred_of_lt (Finset.mem_filter.mp hi).2))]),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, TauCeti.prefixSum_def]
  have hy2 : ∑ i ∈ Aᶜ, max 0 (α + TauCeti.decSort y i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ max_eq_left (by
      have hik : ¬ i.val < k := by simpa [A] using hi
      linarith [TauCeti.decSort_antitone y (a := ⟨k - 1, by omega⟩) (b := i)
        (Fin.le_def.mpr (show k - 1 ≤ i.val by omega))])
  have hx1 : (#A : ℝ) * α + TauCeti.prefixSum k (TauCeti.decSort x) ≤
      ∑ i ∈ A, max 0 (α + TauCeti.decSort x i) := by
    have hle := Finset.sum_le_sum (s := A) fun i _ ↦
      le_max_right (0 : ℝ) (α + TauCeti.decSort x i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
    rw [TauCeti.prefixSum_def]; exact hle
  have hx2 : (0 : ℝ) ≤ ∑ i ∈ Aᶜ, max 0 (α + TauCeti.decSort x i) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  rw [hsum_sort x, hsum_sort y, hy1, hy2, add_zero] at hα; linarith

private lemma weaklySubmajorizedBy_of_forall_sum_max_add_le {n : ℕ} {x y : Fin n → ℝ}
    (h : ∀ α : ℝ, ∑ i, max 0 (α + x i) ≤ ∑ i, max 0 (α + y i)) :
    TauCeti.WeaklySubmajorizedBy x y := by
  rw [TauCeti.weaklySubmajorizedBy_def]; intro k
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort y)]
  rcases Nat.eq_zero_or_pos (min k n) with hm0 | hmpos
  · simp [hm0]
  · exact prefixSum_decSort_le_of_sum_max_add_le x y (min k n) hmpos (min_le_right k n) (h _)

/-- **Four-way characterization of weak submajorization** (`x ≺_w y`). -/
theorem weaklySubmajorizedBy_tfae {n : ℕ} (x y : Fin n → ℝ) :
    [ TauCeti.WeaklySubmajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, Monotone Φ → Continuous Φ → TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Monotone φ → Continuous φ → ConvexOn ℝ Set.univ φ →
        ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      ∀ α : ℝ, ∑ i, max 0 (α + x i) ≤ ∑ i, max 0 (α + y i) ].TFAE :=
  tfae_of_cycle4 (fun hxy _ hmono _ hschur ↦ hschur.le_of_weaklySubmajorizedBy hmono hxy)
    (fun h2 φ hmono hcont hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (fun _ _ huv ↦ Finset.sum_le_sum fun i _ ↦ hmono (huv i))
      (continuous_sum_fin fun i ↦ hcont.comp (continuous_apply i)) hconv.isSchurConvex_sum)
    (fun h3 α ↦ h3 (fun z ↦ max 0 (α + z))
      (fun _ _ huv ↦ max_le_max_left 0 (add_le_add_right huv α))
      (continuous_const.max (continuous_const.add continuous_id)) (convexOn_max_zero_add α))
    weaklySubmajorizedBy_of_forall_sum_max_add_le

/-- Non-continuous Schur-convex variant of `weaklySubmajorizedBy_tfae`. -/
theorem weaklySubmajorizedBy_tfae_without_continuous {n : ℕ} (x y : Fin n → ℝ) :
    [ TauCeti.WeaklySubmajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, Monotone Φ → TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      ∀ α : ℝ, ∑ i, max 0 (α + x i) ≤ ∑ i, max 0 (α + y i) ].TFAE :=
  tfae_of_cycle4 (fun hxy _ hmono hschur ↦ hschur.le_of_weaklySubmajorizedBy hmono hxy)
    (fun h2 φ hmono hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (fun _ _ huv ↦ Finset.sum_le_sum fun i _ ↦ hmono (huv i)) hconv.isSchurConvex_sum)
    (fun h3 α ↦ h3 (fun z ↦ max 0 (α + z))
      (fun _ _ huv ↦ max_le_max_left 0 (add_le_add_right huv α)) (convexOn_max_zero_add α))
    weaklySubmajorizedBy_of_forall_sum_max_add_le

private lemma weaklySupermajorizedBy_of_forall_sum_max_sub_le {n : ℕ} {x y : Fin n → ℝ}
    (h : ∀ α : ℝ, ∑ i, max 0 (α - x i) ≤ ∑ i, max 0 (α - y i)) :
    TauCeti.WeaklySupermajorizedBy x y := by
  rw [TauCeti.weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy]
  refine weaklySubmajorizedBy_of_forall_sum_max_add_le fun α ↦ ?_
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using h α

private lemma weaklySupermajorizedBy_imp_schurConvex {n : ℕ} {x y : Fin n → ℝ}
    (hxy : TauCeti.WeaklySupermajorizedBy x y) {Φ : (Fin n → ℝ) → ℝ}
    (hanti : Antitone Φ) (hschur : TauCeti.IsSchurConvex Φ) : Φ x ≤ Φ y := by
  have hneg := TauCeti.weaklySupermajorizedBy_iff_neg_weaklySubmajorizedBy.mp hxy
  have hle := (TauCeti.isSchurConvex_iff.mpr fun _ _ huv ↦
    TauCeti.isSchurConvex_iff.mp hschur huv.neg).le_of_weaklySubmajorizedBy
      (φ := fun z ↦ Φ (-z)) (fun _ _ huv ↦ hanti (neg_le_neg huv)) hneg
  simpa only [neg_neg] using hle

/-- **Four-way characterization of weak supermajorization** (`x ≺^w y`). -/
theorem weaklySupermajorizedBy_tfae {n : ℕ} (x y : Fin n → ℝ) :
    [ TauCeti.WeaklySupermajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, Antitone Φ → Continuous Φ → TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Antitone φ → Continuous φ → ConvexOn ℝ Set.univ φ →
        ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      ∀ α : ℝ, ∑ i, max 0 (α - x i) ≤ ∑ i, max 0 (α - y i) ].TFAE :=
  tfae_of_cycle4
    (fun hxy _ hanti _ hschur ↦ weaklySupermajorizedBy_imp_schurConvex hxy hanti hschur)
    (fun h2 φ hanti hcont hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (fun _ _ huv ↦ Finset.sum_le_sum fun i _ ↦ hanti (huv i))
      (continuous_sum_fin fun i ↦ hcont.comp (continuous_apply i)) hconv.isSchurConvex_sum)
    (fun h3 α ↦ h3 (fun z ↦ max 0 (α - z))
      (fun _ _ huv ↦ max_le_max_left 0 (sub_le_sub_left huv α))
      (continuous_const.max (continuous_const.sub continuous_id)) (convexOn_max_zero_sub α))
    weaklySupermajorizedBy_of_forall_sum_max_sub_le

/-- Non-continuous Schur-convex variant of `weaklySupermajorizedBy_tfae`. -/
theorem weaklySupermajorizedBy_tfae_without_continuous {n : ℕ} (x y : Fin n → ℝ) :
    [ TauCeti.WeaklySupermajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, Antitone Φ → TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Antitone φ → ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      ∀ α : ℝ, ∑ i, max 0 (α - x i) ≤ ∑ i, max 0 (α - y i) ].TFAE :=
  tfae_of_cycle4
    (fun hxy _ hanti hschur ↦ weaklySupermajorizedBy_imp_schurConvex hxy hanti hschur)
    (fun h2 φ hanti hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (fun _ _ huv ↦ Finset.sum_le_sum fun i _ ↦ hanti (huv i)) hconv.isSchurConvex_sum)
    (fun h3 α ↦ h3 (fun z ↦ max 0 (α - z))
      (fun _ _ huv ↦ max_le_max_left 0 (sub_le_sub_left huv α)) (convexOn_max_zero_sub α))
    weaklySupermajorizedBy_of_forall_sum_max_sub_le

/-- **Four-way characterization of majorization** (`x ≺ y`). -/
theorem majorizedBy_tfae {n : ℕ} (x y : Fin n → ℝ) :
    [ TauCeti.MajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, Continuous Φ → TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Continuous φ → ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      (∑ i, x i = ∑ i, y i) ∧ ∀ α : ℝ, ∑ i, max 0 (α - x i) ≤ ∑ i, max 0 (α - y i) ].TFAE := by
  refine tfae_of_cycle4 (fun hxy _ _ hschur ↦ TauCeti.isSchurConvex_iff.mp hschur hxy)
    (fun h2 φ hcont hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (continuous_sum_fin fun i ↦ hcont.comp (continuous_apply i)) hconv.isSchurConvex_sum)
    (fun h3 ↦ ⟨le_antisymm (h3 id continuous_id (convexOn_id convex_univ)) ?_, fun α ↦
      h3 (fun z ↦ max 0 (α - z)) (continuous_const.max (continuous_const.sub continuous_id))
        (convexOn_max_zero_sub α)⟩)
    (fun ⟨hsum, hα⟩ ↦ TauCeti.majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq.mpr
      ⟨weaklySupermajorizedBy_of_forall_sum_max_sub_le hα, hsum⟩)
  have hneg := h3 (fun z : ℝ ↦ -z) continuous_neg (convexOn_comp_neg (convexOn_id convex_univ))
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hneg; exact hneg

/-- Non-continuous Schur-convex variant of `majorizedBy_tfae`. -/
theorem majorizedBy_tfae_without_continuous {n : ℕ} (x y : Fin n → ℝ) :
    [ TauCeti.MajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      (∑ i, x i = ∑ i, y i) ∧ ∀ α : ℝ, ∑ i, max 0 (α - x i) ≤ ∑ i, max 0 (α - y i) ].TFAE := by
  refine tfae_of_cycle4 (fun hxy _ hschur ↦ TauCeti.isSchurConvex_iff.mp hschur hxy)
    (fun h2 φ hconv ↦ h2 (fun z ↦ ∑ i, φ (z i)) hconv.isSchurConvex_sum)
    (fun h3 ↦ ⟨le_antisymm (h3 id (convexOn_id convex_univ)) ?_, fun α ↦
      h3 (fun z ↦ max 0 (α - z)) (convexOn_max_zero_sub α)⟩)
    (fun ⟨hsum, hα⟩ ↦ TauCeti.majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq.mpr
      ⟨weaklySupermajorizedBy_of_forall_sum_max_sub_le hα, hsum⟩)
  have hneg := h3 (fun z : ℝ ↦ -z) (convexOn_comp_neg (convexOn_id convex_univ))
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hneg; exact hneg

private lemma weaklyAbsMajorizedBy_of_forall_sum_abs_ramp_le {n : ℕ} {x y : Fin n → ℝ}
    (h : ∀ α : ℝ, ∑ i, max (α - x i) (max 0 (α + x i)) ≤
      ∑ i, max (α - y i) (max 0 (α + y i))) : WeaklyAbsMajorizedBy x y := by
  rw [weaklyAbsMajorizedBy_def, TauCeti.weaklySubmajorizedBy_def]; intro k
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort (fun i ↦ |y i|))]
  rcases Nat.eq_zero_or_pos (min k n) with hm0 | hmpos
  · simp [hm0]
  · set α : ℝ := -TauCeti.decSort (fun i ↦ |y i|) ⟨min k n - 1, by omega⟩
    have hα_nonpos : α ≤ 0 := by
      simpa only [α, absDecSort_def, neg_nonpos] using absDecSort_nonneg y ⟨min k n - 1, by omega⟩
    refine prefixSum_decSort_le_of_sum_max_add_le (fun i ↦ |x i|) (fun i ↦ |y i|) (min k n) hmpos
      (min_le_right k n) ?_
    have hα_eq (z : Fin n → ℝ) :
        ∑ i, max 0 (α + |z i|) = ∑ i, max (α - z i) (max 0 (α + z i)) :=
      Finset.sum_congr rfl fun i _ ↦ (max_abs_ramp_eq_of_nonpos hα_nonpos (z i)).symm
    rw [hα_eq x, hα_eq y]; exact h α

/-- **Four-way characterization of weak absolute majorization** (`x ≺_{w,|} y`). -/
theorem weaklyAbsMajorizedBy_tfae {n : ℕ} (x y : Fin n → ℝ) :
    [ WeaklyAbsMajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, IsMonotonicallyEven Φ → Continuous Φ →
        TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Function.Even φ → Continuous φ → ConvexOn ℝ Set.univ φ →
        ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      ∀ α : ℝ, ∑ i, max (α - x i) (max 0 (α + x i)) ≤
        ∑ i, max (α - y i) (max 0 (α + y i)) ].TFAE :=
  tfae_of_cycle4 (fun hxy _ hme _ hschur ↦ hme.le_of_weaklyAbsMajorizedBy hschur hxy)
    (fun h2 φ heven hcont hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (Even.isMonotonicallyEven_sum_of_convex heven hconv)
      (continuous_sum_fin fun i ↦ hcont.comp (continuous_apply i)) hconv.isSchurConvex_sum)
    (fun h3 α ↦ h3 (fun z ↦ max (α - z) (max 0 (α + z))) (even_abs_ramp α)
      ((continuous_const.sub continuous_id).max
        (continuous_const.max (continuous_const.add continuous_id))) (convexOn_abs_ramp α))
    weaklyAbsMajorizedBy_of_forall_sum_abs_ramp_le

/-- Non-continuous Schur-convex variant of `weaklyAbsMajorizedBy_tfae`. -/
theorem weaklyAbsMajorizedBy_tfae_without_continuous {n : ℕ} (x y : Fin n → ℝ) :
    [ WeaklyAbsMajorizedBy x y,
      ∀ Φ : (Fin n → ℝ) → ℝ, IsMonotonicallyEven Φ → TauCeti.IsSchurConvex Φ → Φ x ≤ Φ y,
      ∀ φ : ℝ → ℝ, Function.Even φ → ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i),
      ∀ α : ℝ, ∑ i, max (α - x i) (max 0 (α + x i)) ≤
        ∑ i, max (α - y i) (max 0 (α + y i)) ].TFAE :=
  tfae_of_cycle4 (fun hxy _ hme hschur ↦ hme.le_of_weaklyAbsMajorizedBy hschur hxy)
    (fun h2 φ heven hconv ↦ h2 (fun z ↦ ∑ i, φ (z i))
      (Even.isMonotonicallyEven_sum_of_convex heven hconv) hconv.isSchurConvex_sum)
    (fun h3 α ↦ h3 (fun z ↦ max (α - z) (max 0 (α + z))) (even_abs_ramp α) (convexOn_abs_ramp α))
    weaklyAbsMajorizedBy_of_forall_sum_abs_ramp_le

end ClassicalTFAE

/-! ### 3. `(a, b)`-majorization on finite index types -/

section ABMajorization

variable {E : Type*} [Fintype E]

/-- **`(a, b)`-majorization** on `E`: `∑ x_i = ∑ y_i` and weighted convex sums compare. -/
def ABMajorizedBy (a b x y : E → ℝ) : Prop := (∑ i, x i = ∑ i, y i) ∧
  ∀ φ : ℝ → ℝ, Continuous φ → ConvexOn ℝ Set.univ φ →
    ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i)

/-- **Weak `(a, b)`-submajorization** on `E` (monotone continuous convex tests). -/
def WeaklySubABMajorizedBy (a b x y : E → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Monotone φ → Continuous φ → ConvexOn ℝ Set.univ φ →
    ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i)

/-- **Weak `(a, b)`-supermajorization** on `E` (antitone continuous convex tests). -/
def WeaklySuperABMajorizedBy (a b x y : E → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Antitone φ → Continuous φ → ConvexOn ℝ Set.univ φ →
    ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i)

/-- **Weak absolute `(a, b)`-majorization** on `E` (even continuous convex tests). -/
def WeaklyAbsABMajorizedBy (a b x y : E → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Function.Even φ → Continuous φ → ConvexOn ℝ Set.univ φ →
    ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i)

theorem abMajorizedBy_def {a b x y : E → ℝ} : ABMajorizedBy a b x y ↔ (∑ i, x i = ∑ i, y i) ∧
    ∀ φ : ℝ → ℝ, Continuous φ → ConvexOn ℝ Set.univ φ →
      ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) := by rw [ABMajorizedBy]

@[simp, grind =] theorem abMajorizedBy_iff {a b x y : E → ℝ} : ABMajorizedBy a b x y ↔
    (∑ i, x i = ∑ i, y i) ∧ ∀ φ : ℝ → ℝ, Continuous φ → ConvexOn ℝ Set.univ φ →
      ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) := abMajorizedBy_def

theorem weaklySubABMajorizedBy_def {a b x y : E → ℝ} : WeaklySubABMajorizedBy a b x y ↔
    ∀ φ : ℝ → ℝ, Monotone φ → Continuous φ → ConvexOn ℝ Set.univ φ →
      ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) := by
  rw [WeaklySubABMajorizedBy]

@[simp, grind =] theorem weaklySubABMajorizedBy_iff {a b x y : E → ℝ} :
    WeaklySubABMajorizedBy a b x y ↔ ∀ φ : ℝ → ℝ, Monotone φ → Continuous φ →
      ConvexOn ℝ Set.univ φ → ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) :=
  weaklySubABMajorizedBy_def

theorem weaklySuperABMajorizedBy_def {a b x y : E → ℝ} : WeaklySuperABMajorizedBy a b x y ↔
    ∀ φ : ℝ → ℝ, Antitone φ → Continuous φ → ConvexOn ℝ Set.univ φ →
      ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) := by
  rw [WeaklySuperABMajorizedBy]

@[simp, grind =] theorem weaklySuperABMajorizedBy_iff {a b x y : E → ℝ} :
    WeaklySuperABMajorizedBy a b x y ↔ ∀ φ : ℝ → ℝ, Antitone φ → Continuous φ →
      ConvexOn ℝ Set.univ φ → ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) :=
  weaklySuperABMajorizedBy_def

theorem weaklyAbsABMajorizedBy_def {a b x y : E → ℝ} : WeaklyAbsABMajorizedBy a b x y ↔
    ∀ φ : ℝ → ℝ, Function.Even φ → Continuous φ → ConvexOn ℝ Set.univ φ →
      ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) := by
  rw [WeaklyAbsABMajorizedBy]

@[simp, grind =] theorem weaklyAbsABMajorizedBy_iff {a b x y : E → ℝ} :
    WeaklyAbsABMajorizedBy a b x y ↔ ∀ φ : ℝ → ℝ, Function.Even φ → Continuous φ →
      ConvexOn ℝ Set.univ φ → ∑ i, a i * φ (x i / a i + b i) ≤ ∑ i, a i * φ (y i / a i + b i) :=
  weaklyAbsABMajorizedBy_def

namespace ABMajorizedBy
theorem refl (a b x : E → ℝ) : ABMajorizedBy a b x x :=
  abMajorizedBy_def.mpr ⟨rfl, fun _ _ _ ↦ le_rfl⟩

@[trans] theorem trans {a b x y z : E → ℝ} (hxy : ABMajorizedBy a b x y)
    (hyz : ABMajorizedBy a b y z) : ABMajorizedBy a b x z :=
  abMajorizedBy_def.mpr ⟨(abMajorizedBy_def.mp hxy).1.trans (abMajorizedBy_def.mp hyz).1,
    fun φ hc hv ↦
      ((abMajorizedBy_def.mp hxy).2 φ hc hv).trans ((abMajorizedBy_def.mp hyz).2 φ hc hv)⟩

theorem sum_eq {a b x y : E → ℝ} (h : ABMajorizedBy a b x y) : ∑ i, x i = ∑ i, y i :=
  (abMajorizedBy_def.mp h).1

theorem weaklySubABMajorizedBy {a b x y : E → ℝ} (h : ABMajorizedBy a b x y) :
    WeaklySubABMajorizedBy a b x y :=
  weaklySubABMajorizedBy_def.mpr fun φ _ hc hv ↦ (abMajorizedBy_def.mp h).2 φ hc hv

theorem weaklySuperABMajorizedBy {a b x y : E → ℝ} (h : ABMajorizedBy a b x y) :
    WeaklySuperABMajorizedBy a b x y :=
  weaklySuperABMajorizedBy_def.mpr fun φ _ hc hv ↦ (abMajorizedBy_def.mp h).2 φ hc hv

theorem weaklyAbsABMajorizedBy {a b x y : E → ℝ} (h : ABMajorizedBy a b x y) :
    WeaklyAbsABMajorizedBy a b x y :=
  weaklyAbsABMajorizedBy_def.mpr fun φ _ hc hv ↦ (abMajorizedBy_def.mp h).2 φ hc hv
end ABMajorizedBy

namespace WeaklySubABMajorizedBy
theorem refl (a b x : E → ℝ) : WeaklySubABMajorizedBy a b x x :=
  weaklySubABMajorizedBy_def.mpr fun _ _ _ _ ↦ le_rfl

@[trans] theorem trans {a b x y z : E → ℝ} (hxy : WeaklySubABMajorizedBy a b x y)
    (hyz : WeaklySubABMajorizedBy a b y z) : WeaklySubABMajorizedBy a b x z :=
  weaklySubABMajorizedBy_def.mpr fun φ hm hc hv ↦
    ((weaklySubABMajorizedBy_def.mp hxy) φ hm hc hv).trans
      ((weaklySubABMajorizedBy_def.mp hyz) φ hm hc hv)

theorem sum_le {a b x y : E → ℝ} (ha : ∀ i, 0 < a i) (h : WeaklySubABMajorizedBy a b x y) :
    ∑ i, x i ≤ ∑ i, y i := by
  have hid :=
    (weaklySubABMajorizedBy_def.mp h) id monotone_id continuous_id (convexOn_id convex_univ)
  have hrew (z : E → ℝ) : ∑ i, a i * id (z i / a i + b i) = (∑ i, z i) + ∑ i, a i * b i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_add, mul_div_cancel₀ _ (ha i).ne']
  rw [hrew x, hrew y] at hid; linarith
end WeaklySubABMajorizedBy

namespace WeaklySuperABMajorizedBy
theorem refl (a b x : E → ℝ) : WeaklySuperABMajorizedBy a b x x :=
  weaklySuperABMajorizedBy_def.mpr fun _ _ _ _ ↦ le_rfl

@[trans] theorem trans {a b x y z : E → ℝ} (hxy : WeaklySuperABMajorizedBy a b x y)
    (hyz : WeaklySuperABMajorizedBy a b y z) : WeaklySuperABMajorizedBy a b x z :=
  weaklySuperABMajorizedBy_def.mpr fun φ ha hc hv ↦
    ((weaklySuperABMajorizedBy_def.mp hxy) φ ha hc hv).trans
      ((weaklySuperABMajorizedBy_def.mp hyz) φ ha hc hv)

theorem sum_ge {a b x y : E → ℝ} (ha : ∀ i, 0 < a i) (h : WeaklySuperABMajorizedBy a b x y) :
    ∑ i, y i ≤ ∑ i, x i := by
  have hneg := (weaklySuperABMajorizedBy_def.mp h) (fun z : ℝ ↦ -z) (fun _ _ huv ↦ neg_le_neg huv)
    continuous_neg (convexOn_comp_neg (convexOn_id convex_univ))
  have hrew (z : E → ℝ) : ∑ i, a i * (-(z i / a i + b i)) = -((∑ i, z i) + ∑ i, a i * b i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_neg, mul_add, mul_div_cancel₀ _ (ha i).ne']
  rw [hrew x, hrew y] at hneg; linarith
end WeaklySuperABMajorizedBy

namespace WeaklyAbsABMajorizedBy
theorem refl (a b x : E → ℝ) : WeaklyAbsABMajorizedBy a b x x :=
  weaklyAbsABMajorizedBy_def.mpr fun _ _ _ _ ↦ le_rfl

@[trans] theorem trans {a b x y z : E → ℝ} (hxy : WeaklyAbsABMajorizedBy a b x y)
    (hyz : WeaklyAbsABMajorizedBy a b y z) : WeaklyAbsABMajorizedBy a b x z :=
  weaklyAbsABMajorizedBy_def.mpr fun φ he hc hv ↦
    ((weaklyAbsABMajorizedBy_def.mp hxy) φ he hc hv).trans
      ((weaklyAbsABMajorizedBy_def.mp hyz) φ he hc hv)
end WeaklyAbsABMajorizedBy

/-- At `a = 1` and `b = 0`, `ABMajorizedBy` on `Fin n → ℝ` is `TauCeti.MajorizedBy`. -/
theorem abMajorizedBy_one_zero_iff {n : ℕ} (x y : Fin n → ℝ) :
    ABMajorizedBy (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) x y ↔ TauCeti.MajorizedBy x y := by
  rw [abMajorizedBy_def, tfae_first_iff_third (majorizedBy_tfae x y)]
  simp only [div_one, add_zero, one_mul]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_antisymm (h id continuous_id (convexOn_id convex_univ)) ?_,
    h⟩⟩
  have hneg := h (fun z : ℝ ↦ -z) continuous_neg (convexOn_comp_neg (convexOn_id convex_univ))
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hneg; exact hneg

/-- At `a = 1, b = 0`, `WeaklySubABMajorizedBy` is `TauCeti.WeaklySubmajorizedBy`. -/
theorem weaklySubABMajorizedBy_one_zero_iff {n : ℕ} (x y : Fin n → ℝ) :
    WeaklySubABMajorizedBy (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) x y ↔
      TauCeti.WeaklySubmajorizedBy x y := by
  rw [weaklySubABMajorizedBy_def, tfae_first_iff_third (weaklySubmajorizedBy_tfae x y)]
  simp only [div_one, add_zero, one_mul]

/-- At `a = 1, b = 0`, `WeaklySuperABMajorizedBy` is `TauCeti.WeaklySupermajorizedBy`. -/
theorem weaklySuperABMajorizedBy_one_zero_iff {n : ℕ} (x y : Fin n → ℝ) :
    WeaklySuperABMajorizedBy (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) x y ↔
      TauCeti.WeaklySupermajorizedBy x y := by
  rw [weaklySuperABMajorizedBy_def, tfae_first_iff_third (weaklySupermajorizedBy_tfae x y)]
  simp only [div_one, add_zero, one_mul]

/-- At `a = 1, b = 0`, `WeaklyAbsABMajorizedBy` is `WeaklyAbsMajorizedBy`. -/
theorem weaklyAbsABMajorizedBy_one_zero_iff {n : ℕ} (x y : Fin n → ℝ) :
    WeaklyAbsABMajorizedBy (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) x y ↔
      WeaklyAbsMajorizedBy x y := by
  rw [weaklyAbsABMajorizedBy_def, tfae_first_iff_third (weaklyAbsMajorizedBy_tfae x y)]
  simp only [div_one, add_zero, one_mul]

private lemma convexOn_shift_sub {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ φ (c + t) - φ c) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ p q hp hq hpq ↦ ?_⟩; simp only [smul_eq_mul]
  rw [show c + (p * t₁ + q * t₂) = p * (c + t₁) + q * (c + t₂) by linear_combination -c * hpq]
  have hsub := hconv.2 (Set.mem_univ (c + t₁)) (Set.mem_univ (c + t₂)) hp hq hpq
  simp only [smul_eq_mul] at hsub
  have hconst : φ c = p * φ c + q * φ c := by linear_combination -φ c * hpq
  linarith

private lemma sum_weighted_superposition (a w : E → ℝ) (c₀ : ℝ) (m : ℕ)
    (c : ℕ → ℝ) (g : ℕ → ℝ → ℝ) :
    ∑ i, a i * (c₀ + ∑ k ∈ Finset.range m, c k * g k (w i)) =
      (∑ i, a i) * c₀ + ∑ k ∈ Finset.range m, c k * ∑ i, a i * g k (w i) := by
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm (a i) (c k) _

private lemma weighted_sum_le_of_posPart_superposition (a u v : E → ℝ) (c₀ : ℝ) (φ : ℝ → ℝ)
    (hF_mono : MonotoneOn (fun t ↦ φ (c₀ + t) - φ c₀) (Set.Ici (0 : ℝ)))
    (hF_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ φ (c₀ + t) - φ c₀))
    (hu : ∀ i, c₀ ≤ u i) (hv : ∀ i, c₀ ≤ v i)
    (hramp : ∀ t : ℝ, 0 ≤ t →
      ∑ i, a i * max 0 (-(c₀ + t) + u i) ≤ ∑ i, a i * max 0 (-(c₀ + t) + v i)) :
    ∑ i, a i * φ (u i) ≤ ∑ i, a i * φ (v i) := by
  classical
  set S : Finset ℝ := Finset.univ.image (fun i ↦ u i - c₀) ∪ Finset.univ.image (fun i ↦ v i - c₀)
  have hS : ∀ s ∈ S, 0 ≤ s := fun s hs ↦ by
    rcases Finset.mem_union.mp hs with hs | hs <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    · exact sub_nonneg.mpr (hu i)
    · exact sub_nonneg.mpr (hv i)
  obtain ⟨m, t, c, ht0, hc0, hF_eq⟩ :=
    TauCeti.exists_posPart_sub_superposition_on_finset hF_mono hF_conv (by simp) hS
  have hrew (w : E → ℝ) (hw : ∀ i, w i - c₀ ∈ S) : ∑ i, a i * φ (w i) =
      (∑ i, a i) * φ c₀ + ∑ k ∈ Finset.range m, c k * ∑ i, a i * max 0 (-(c₀ + t k) + w i) := by
    rw [← sum_weighted_superposition a w (φ c₀) m c (fun k z ↦ max 0 (-(c₀ + t k) + z))]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) ?_
    have hFz := hF_eq (w i - c₀) (hw i); simp only [add_sub_cancel] at hFz
    have htail : ∑ k ∈ Finset.range m, c k * (w i - c₀ - t k)⁺ =
        ∑ k ∈ Finset.range m, c k * max 0 (-(c₀ + t k) + w i) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [posPart_def, max_comm, show w i - c₀ - t k = -(c₀ + t k) + w i by ring]
    linarith
  rw [hrew u fun i ↦ by simp [S], hrew v fun i ↦ by simp [S]]
  exact add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (hramp (t k) (ht0 k (Finset.mem_range.mp hk))) (hc0 k (Finset.mem_range.mp hk)))

/-- **Ramp characterization of weak `(a, b)`-submajorization.** -/
theorem weaklySubABMajorizedBy_iff_forall_max {a b x y : E → ℝ} :
    WeaklySubABMajorizedBy a b x y ↔
      ∀ α : ℝ, ∑ i, a i * max 0 (α + (x i / a i + b i)) ≤
        ∑ i, a i * max 0 (α + (y i / a i + b i)) := by
  classical
  refine ⟨fun h α ↦ (weaklySubABMajorizedBy_def.mp h) (fun z ↦ max 0 (α + z))
    (fun _ _ huv ↦ max_le_max_left 0 (add_le_add_right huv α))
    (continuous_const.max (continuous_const.add continuous_id))
    (convexOn_max_zero_add α), fun hmax φ hmono _ hconv ↦ ?_⟩
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  · obtain ⟨i₀⟩ := hE
    set u : E → ℝ := fun i ↦ x i / a i + b i; set v : E → ℝ := fun i ↦ y i / a i + b i
    set S₀ : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
    set δ' : ℝ := S₀.min' ⟨u i₀, by simp [S₀]⟩
    exact weighted_sum_le_of_posPart_superposition a u v δ' φ
      (fun t₁ _ t₂ _ ht ↦ show φ (δ' + t₁) - φ δ' ≤ φ (δ' + t₂) - φ δ' from
        sub_le_sub_right (hmono (add_le_add_right ht δ')) (φ δ'))
      ((convexOn_shift_sub hconv δ').subset (Set.subset_univ _) (convex_Ici 0))
      (fun i ↦ Finset.min'_le S₀ (u i) (by simp [S₀]))
      (fun i ↦ Finset.min'_le S₀ (v i) (by simp [S₀])) (fun t _ ↦ hmax (-(δ' + t)))

/-- **Ramp characterization of weak `(a, b)`-supermajorization.** -/
theorem weaklySuperABMajorizedBy_iff_forall_max {a b x y : E → ℝ} :
    WeaklySuperABMajorizedBy a b x y ↔
      ∀ α : ℝ, ∑ i, a i * max 0 (α - (x i / a i + b i)) ≤
        ∑ i, a i * max 0 (α - (y i / a i + b i)) := by
  have harg (z : E → ℝ) (i : E) : (-z) i / a i + (-b) i = -(z i / a i + b i) := by
    simp only [Pi.neg_apply]; ring
  have hbridge : WeaklySuperABMajorizedBy a b x y ↔ WeaklySubABMajorizedBy a (-b) (-x) (-y) := by
    refine ⟨fun h φ hmono hcont hconv ↦ ?_, fun h φ hanti hcont hconv ↦ ?_⟩
    · simpa only [harg] using (weaklySuperABMajorizedBy_def.mp h) (fun z ↦ φ (-z))
        (fun _ _ huv ↦ hmono (neg_le_neg huv)) (hcont.comp continuous_neg)
        (convexOn_comp_neg hconv)
    · simpa only [harg, neg_neg] using (weaklySubABMajorizedBy_def.mp h) (fun z ↦ φ (-z))
        (fun _ _ huv ↦ hanti (neg_le_neg huv)) (hcont.comp continuous_neg)
        (convexOn_comp_neg hconv)
  rw [hbridge, weaklySubABMajorizedBy_iff_forall_max]
  refine forall_congr' fun α ↦ ?_; simp only [harg, ← sub_eq_add_neg]

private lemma exists_convex_piecewise_ramp_on_finset (S₀ : Finset ℝ) (hS₀ : S₀.Nonempty)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    ∃ (c₀ s₀ : ℝ) (m : ℕ) (p : ℕ → ℝ) (w : ℕ → ℝ), (∀ k < m, 0 ≤ w k) ∧
      ∀ z ∈ S₀, φ z = c₀ + s₀ * z + ∑ k ∈ Finset.range m, w k * max 0 (-(p k) + z) := by
  classical
  set n : ℕ := S₀.card - 1
  have hn_card : S₀.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS₀)).symm
  set e : Fin (n + 1) ↪o ℝ := S₀.orderEmbOfFin hn_card
  let p : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then e ⟨k, hk⟩ else 0
  have hp_inc (k) (hk : k < n) : p k < p (k + 1) := by
    simp only [p, dite_eq_left (Nat.lt_succ_of_lt hk), dite_eq_left (Nat.succ_lt_succ hk)]
    exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hp_mem (z) (hz : z ∈ S₀) : ∃ q ≤ n, p q = z := by
    have hzr : z ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S₀ hn_card]; exact Finset.mem_coe.mpr hz
    obtain ⟨q, rfl⟩ := hzr; exact ⟨q.1, Nat.lt_succ_iff.mp q.2, dite_eq_left q.2⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · refine ⟨φ (p 0), 0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun z hz ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := hp_mem z hz; simp [show q = 0 by omega]
  · set F : ℝ → ℝ := fun t ↦ φ (p 0 + t) - φ (p 0); set t : ℕ → ℝ := fun k ↦ p k - p 0
    have ht_inc (k) (hk : k < n) : t k < t (k + 1) := sub_lt_sub_right (hp_inc k hk) (p 0)
    have ht0_le : ∀ r ≤ n, t 0 ≤ t r := fun r hr ↦ by
      induction r with
      | zero => exact le_rfl
      | succ r ih => exact (ih (Nat.le_of_succ_le hr)).trans (ht_inc r hr).le
    let w : ℕ → ℝ := TauCeti.stopLossWeight F t
    refine ⟨φ (p 0) - w 0 * p 0, w 0, n - 1, fun k ↦ p (k + 1), fun k ↦ w (k + 1),
      fun k hk ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [w, TauCeti.stopLossWeight_succ, sub_nonneg, slope_def_field]
      exact (convexOn_shift_sub hconv (p 0)).slope_mono_adjacent
        (Set.mem_univ _) (Set.mem_univ _) (ht_inc k (by omega)) (ht_inc (k + 1) (by omega))
    · obtain ⟨q, hq, rfl⟩ := hp_mem z hz
      have hinterp := TauCeti.sum_stopLossWeight_mul_posPart_sub_eq (F := F) (t := t)
        (by dsimp only [F]; rw [add_zero, sub_self]) (by dsimp only [t]; exact sub_self _)
        ht_inc hq
      rw [(Nat.sub_add_cancel hnpos).symm, Finset.sum_range_succ'] at hinterp
      have h0_term : w 0 * (t q - t 0)⁺ = w 0 * (p q - p 0) := by
        rw [posPart_eq_self.mpr (sub_nonneg.mpr (ht0_le q hq))]; dsimp only [t]; ring
      have htail : ∑ k ∈ Finset.range (n - 1), w (k + 1) * (t q - t (k + 1))⁺ =
          ∑ k ∈ Finset.range (n - 1), w (k + 1) * max 0 (-(p (k + 1)) + p q) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [posPart_def, max_comm]; congr 2; simp only [t]; ring
      have hFq : F (t q) = φ (p q) - φ (p 0) := by simp [F, t]
      linarith [hinterp, h0_term, htail, hFq]

/-- **`(a, b)`-majorization equals weak submajorization plus equal total sum.** -/
theorem abMajorizedBy_iff_weaklySub_and_sum_eq {a b x y : E → ℝ} (ha : ∀ i, 0 < a i) :
    ABMajorizedBy a b x y ↔ WeaklySubABMajorizedBy a b x y ∧ ∑ i, x i = ∑ i, y i := by
  classical
  refine ⟨fun h ↦ ⟨h.weaklySubABMajorizedBy, h.sum_eq⟩, fun ⟨hsub, hsum⟩ ↦ ?_⟩
  rw [abMajorizedBy_def]; refine ⟨hsum, fun φ _ hconv ↦ ?_⟩
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  · obtain ⟨i₀⟩ := hE
    set u : E → ℝ := fun i ↦ x i / a i + b i; set v : E → ℝ := fun i ↦ y i / a i + b i
    set S₀ : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
    have hu_mem (i) : u i ∈ S₀ :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
    have hv_mem (i) : v i ∈ S₀ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
    obtain ⟨c₀, s₀, m, p, w, hw, hφ_eq⟩ :=
      exists_convex_piecewise_ramp_on_finset S₀ ⟨u i₀, hu_mem i₀⟩ hconv
    have hrew (z : E → ℝ) (hz : ∀ i, z i ∈ S₀) : ∑ i, a i * φ (z i) = s₀ * (∑ i, a i * z i) +
        ((∑ i, a i) * c₀ + ∑ k ∈ Finset.range m, w k * ∑ i, a i * max 0 (-(p k) + z i)) := by
      rw [← sum_weighted_superposition a z c₀ m w (fun k y ↦ max 0 (-(p k) + y)),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ_eq (z i) (hz i)]; ring
    have hlin_eq : ∑ i, a i * u i = ∑ i, a i * v i := by
      have hmul (z : E → ℝ) : ∑ i, a i * (z i / a i + b i) = (∑ i, z i) + ∑ i, a i * b i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, mul_div_cancel₀ _ (ha i).ne']
      simp only [u, v, hmul, hsum]
    change ∑ i, a i * φ (u i) ≤ ∑ i, a i * φ (v i)
    rw [hrew u hu_mem, hrew v hv_mem, hlin_eq]
    exact add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (weaklySubABMajorizedBy_iff_forall_max.mp hsub (-(p k)))
        (hw k (Finset.mem_range.mp hk))))

/-- **Split characterization of `(a, b)`-majorization.** -/
theorem abMajorizedBy_iff_weaklySub_and_weaklySuper {a b x y : E → ℝ} (ha : ∀ i, 0 < a i) :
    ABMajorizedBy a b x y ↔ WeaklySubABMajorizedBy a b x y ∧ WeaklySuperABMajorizedBy a b x y :=
  ⟨fun h ↦ ⟨h.weaklySubABMajorizedBy, h.weaklySuperABMajorizedBy⟩, fun ⟨hsub, hsup⟩ ↦
    (abMajorizedBy_iff_weaklySub_and_sum_eq ha).mpr
      ⟨hsub, le_antisymm (hsub.sum_le ha) (hsup.sum_ge ha)⟩⟩

/-- **Ramp characterization of weak absolute `(a, b)`-majorization.** -/
theorem weaklyAbsABMajorizedBy_iff_forall_max {a b x y : E → ℝ} :
    WeaklyAbsABMajorizedBy a b x y ↔
      ∀ α : ℝ,
        ∑ i, a i * max (α - (x i / a i + b i)) (max 0 (α + (x i / a i + b i))) ≤
          ∑ i, a i * max (α - (y i / a i + b i)) (max 0 (α + (y i / a i + b i))) := by
  refine ⟨fun h α ↦ (weaklyAbsABMajorizedBy_def.mp h) (fun z ↦ max (α - z) (max 0 (α + z)))
    (even_abs_ramp α) ((continuous_const.sub continuous_id).max
      (continuous_const.max (continuous_const.add continuous_id)))
    (convexOn_abs_ramp α), fun hmax φ heven _ hconv ↦ ?_⟩
  set u : E → ℝ := fun i ↦ x i / a i + b i; set v : E → ℝ := fun i ↦ y i / a i + b i
  have hφ_abs (z : ℝ) : φ |z| = φ z := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, heven z]
  have hF_mono : MonotoneOn (fun t ↦ φ (0 + t) - φ 0) (Set.Ici (0 : ℝ)) :=
    fun t₁ ht₁ t₂ ht₂ ht ↦ by
      simp only [zero_add]
      exact sub_le_sub_right (Even.monotoneOn_Ici_of_convexOn heven hconv ht₁ ht₂ ht) (φ 0)
  have hramp (t : ℝ) (ht : 0 ≤ t) :
      ∑ i, a i * max 0 (-(0 + t) + |u i|) ≤ ∑ i, a i * max 0 (-(0 + t) + |v i|) := by
    have hrew (w : E → ℝ) : ∑ i, a i * max 0 (-(0 + t) + |w i|) =
        ∑ i, a i * max (-t - w i) (max 0 (-t + w i)) := Finset.sum_congr rfl fun i _ ↦ by
      rw [zero_add, ← max_abs_ramp_eq_of_nonpos (neg_nonpos.mpr ht) (w i)]
    rw [hrew u, hrew v]; exact hmax (-t)
  have hle := weighted_sum_le_of_posPart_superposition a (fun i ↦ |u i|) (fun i ↦ |v i|) 0 φ
    hF_mono ((convexOn_shift_sub hconv 0).subset (Set.subset_univ _) (convex_Ici 0))
    (fun i ↦ abs_nonneg (u i)) (fun i ↦ abs_nonneg (v i)) hramp
  simpa only [hφ_abs] using hle

end ABMajorization

/-! ### 4. Least `(a, b)`-majorized elements and separation witnesses -/

section LeastABMajorized

variable {E : Type*} [Fintype E]

/-- `x ∈ C` is a **least `(a, b)`-majorized element** of `C`. -/
def IsLeastABMajorized (a b : E → ℝ) (C : Set (E → ℝ)) (x : E → ℝ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, ABMajorizedBy a b x y

/-- `x ∈ C` is a **least weakly `(a, b)`-submajorized element** of `C`. -/
def IsLeastWeaklySubABMajorized (a b : E → ℝ) (C : Set (E → ℝ)) (x : E → ℝ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, WeaklySubABMajorizedBy a b x y

/-- `x ∈ C` is a **least weakly `(a, b)`-supermajorized element** of `C`. -/
def IsLeastWeaklySuperABMajorized (a b : E → ℝ) (C : Set (E → ℝ)) (x : E → ℝ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, WeaklySuperABMajorizedBy a b x y

/-- `x ∈ C` is a **least weakly absolutely `(a, b)`-majorized element** of `C`. -/
def IsLeastWeaklyAbsABMajorized (a b : E → ℝ) (C : Set (E → ℝ)) (x : E → ℝ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, WeaklyAbsABMajorizedBy a b x y

theorem isLeastABMajorized_def {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ} :
    IsLeastABMajorized a b C x ↔ x ∈ C ∧ ∀ y ∈ C, ABMajorizedBy a b x y := by
  rw [IsLeastABMajorized]

@[simp, grind =] theorem isLeastABMajorized_iff {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ} :
    IsLeastABMajorized a b C x ↔ x ∈ C ∧ ∀ y ∈ C, ABMajorizedBy a b x y := isLeastABMajorized_def

theorem isLeastWeaklySubABMajorized_def {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ} :
    IsLeastWeaklySubABMajorized a b C x ↔ x ∈ C ∧ ∀ y ∈ C, WeaklySubABMajorizedBy a b x y := by
  rw [IsLeastWeaklySubABMajorized]

@[simp, grind =] theorem isLeastWeaklySubABMajorized_iff {a b : E → ℝ} {C : Set (E → ℝ)}
    {x : E → ℝ} : IsLeastWeaklySubABMajorized a b C x ↔
      x ∈ C ∧ ∀ y ∈ C, WeaklySubABMajorizedBy a b x y := isLeastWeaklySubABMajorized_def

theorem isLeastWeaklySuperABMajorized_def {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ} :
    IsLeastWeaklySuperABMajorized a b C x ↔
      x ∈ C ∧ ∀ y ∈ C, WeaklySuperABMajorizedBy a b x y := by rw [IsLeastWeaklySuperABMajorized]

@[simp, grind =] theorem isLeastWeaklySuperABMajorized_iff {a b : E → ℝ} {C : Set (E → ℝ)}
    {x : E → ℝ} : IsLeastWeaklySuperABMajorized a b C x ↔
      x ∈ C ∧ ∀ y ∈ C, WeaklySuperABMajorizedBy a b x y := isLeastWeaklySuperABMajorized_def

theorem isLeastWeaklyAbsABMajorized_def {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ} :
    IsLeastWeaklyAbsABMajorized a b C x ↔
      x ∈ C ∧ ∀ y ∈ C, WeaklyAbsABMajorizedBy a b x y := by rw [IsLeastWeaklyAbsABMajorized]

@[simp, grind =] theorem isLeastWeaklyAbsABMajorized_iff {a b : E → ℝ} {C : Set (E → ℝ)}
    {x : E → ℝ} : IsLeastWeaklyAbsABMajorized a b C x ↔
      x ∈ C ∧ ∀ y ∈ C, WeaklyAbsABMajorizedBy a b x y := isLeastWeaklyAbsABMajorized_def

namespace IsLeastABMajorized
theorem mem {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ} (h : IsLeastABMajorized a b C x) :
    x ∈ C := h.1

theorem abMajorizedBy {a b : E → ℝ} {C : Set (E → ℝ)} {x y : E → ℝ}
    (h : IsLeastABMajorized a b C x) (hy : y ∈ C) : ABMajorizedBy a b x y := h.2 y hy

theorem isLeastWeaklySubABMajorized {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ}
    (h : IsLeastABMajorized a b C x) : IsLeastWeaklySubABMajorized a b C x :=
  ⟨h.1, fun y hy ↦ (h.2 y hy).weaklySubABMajorizedBy⟩

theorem isLeastWeaklySuperABMajorized {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ}
    (h : IsLeastABMajorized a b C x) : IsLeastWeaklySuperABMajorized a b C x :=
  ⟨h.1, fun y hy ↦ (h.2 y hy).weaklySuperABMajorizedBy⟩

theorem isLeastWeaklyAbsABMajorized {a b : E → ℝ} {C : Set (E → ℝ)} {x : E → ℝ}
    (h : IsLeastABMajorized a b C x) : IsLeastWeaklyAbsABMajorized a b C x :=
  ⟨h.1, fun y hy ↦ (h.2 y hy).weaklyAbsABMajorizedBy⟩
end IsLeastABMajorized

/-- For `a > 0`, `IsLeastABMajorized` splits into sub- and supermajorization. -/
theorem isLeastABMajorized_iff_weaklySub_and_weaklySuper {a b : E → ℝ} {C : Set (E → ℝ)}
    {x : E → ℝ} (ha : ∀ i, 0 < a i) : IsLeastABMajorized a b C x ↔
      IsLeastWeaklySubABMajorized a b C x ∧ IsLeastWeaklySuperABMajorized a b C x :=
  ⟨fun h ↦ ⟨h.isLeastWeaklySubABMajorized, h.isLeastWeaklySuperABMajorized⟩, fun ⟨hsub, hsup⟩ ↦
    ⟨hsub.1, fun y hy ↦ (abMajorizedBy_iff_weaklySub_and_weaklySuper ha).mpr ⟨hsub.2 y hy,
      hsup.2 y hy⟩⟩⟩

private lemma convexOn_sq : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩; simp only [smul_eq_mul]
  have hid : (p + q) * (p * u ^ 2 + q * v ^ 2) - (p * u + q * v) ^ 2 = p * q * (u - v) ^ 2 := by
    ring
  rw [hpq, one_mul] at hid; linarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (u - v))]

private lemma eq_of_sq_sum_le_midpoint {a b x₁ x₂ : E → ℝ} (ha : ∀ i, 0 < a i)
    (heq : ∑ i, a i * (x₁ i / a i + b i) ^ 2 = ∑ i, a i * (x₂ i / a i + b i) ^ 2)
    (hmid : ∑ i, a i * (x₁ i / a i + b i) ^ 2 ≤
      ∑ i, a i * (((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) i / a i + b i) ^ 2) : x₁ = x₂ := by
  set u₁ : E → ℝ := fun i ↦ x₁ i / a i + b i; set u₂ : E → ℝ := fun i ↦ x₂ i / a i + b i
  have hm_eq (i) : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) i / a i + b i =
      (1 / 2 : ℝ) * u₁ i + (1 / 2 : ℝ) * u₂ i := by
    simp only [u₁, u₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [(ha i).ne']; ring
  have hsum_le : ∑ i, a i * ((u₁ i - u₂ i) / 2) ^ 2 ≤ 0 := by
    have hid : ∑ i, a i * ((u₁ i - u₂ i) / 2) ^ 2 = (1 / 2 : ℝ) * ∑ i, a i * (u₁ i) ^ 2 +
        (1 / 2 : ℝ) * ∑ i, a i * (u₂ i) ^ 2 -
          ∑ i, a i * ((1 / 2 : ℝ) * u₁ i + (1 / 2 : ℝ) * u₂ i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hm_eq] at hmid; linarith [heq, hmid, hid]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (ha i).le (sq_nonneg ((u₁ i - u₂ i) / 2))).mp (le_antisymm hsum_le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (sq_nonneg _)))
  ext i; rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hai | hsq
  · exact absurd hai (ha i).ne'
  · have hsub : (u₁ i - u₂ i) / 2 = 0 := sq_eq_zero_iff.mp hsq
    exact (div_left_inj₀ (ha i).ne').mp (add_right_cancel (by linarith : u₁ i = u₂ i))

/-- **Uniqueness on convex sets (least weakly absolutely `(a, b)`-majorized element).** -/
theorem IsLeastWeaklyAbsABMajorized.unique_of_convex {a b : E → ℝ} {C : Set (E → ℝ)}
    {x₁ x₂ : E → ℝ} (ha : ∀ i, 0 < a i) (hC : Convex ℝ C)
    (hx₁ : IsLeastWeaklyAbsABMajorized a b C x₁) (hx₂ : IsLeastWeaklyAbsABMajorized a b C x₂) :
    x₁ = x₂ := by
  have hm : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ C :=
    hC hx₁.1 hx₂.1 (by norm_num) (by norm_num) (by norm_num)
  exact eq_of_sq_sum_le_midpoint ha (le_antisymm
    ((weaklyAbsABMajorizedBy_def.mp (hx₁.2 x₂ hx₂.1)) _ neg_sq (continuous_pow 2) convexOn_sq)
    ((weaklyAbsABMajorizedBy_def.mp (hx₂.2 x₁ hx₁.1)) _ neg_sq (continuous_pow 2) convexOn_sq))
    ((weaklyAbsABMajorizedBy_def.mp (hx₁.2 _ hm)) _ neg_sq (continuous_pow 2) convexOn_sq)

/-- **Uniqueness on convex sets (least `(a, b)`-majorized element).** -/
theorem IsLeastABMajorized.unique_of_convex {a b : E → ℝ} {C : Set (E → ℝ)} {x₁ x₂ : E → ℝ}
    (ha : ∀ i, 0 < a i) (hC : Convex ℝ C)
    (hx₁ : IsLeastABMajorized a b C x₁) (hx₂ : IsLeastABMajorized a b C x₂) : x₁ = x₂ :=
  hx₁.isLeastWeaklyAbsABMajorized.unique_of_convex ha hC hx₂.isLeastWeaklyAbsABMajorized

/-- **Separation on `Fin 2`:** `![-1, 1] ≺_{w,|} ![0, -2]`, yet neither `≺` nor `≺_w` holds. -/
theorem exists_weaklyAbsMajorizedBy_not_majorizedBy_fin2 :
    ∃ x y : Fin 2 → ℝ, WeaklyAbsMajorizedBy x y ∧
      ¬ TauCeti.MajorizedBy x y ∧ ¬ TauCeti.WeaklySubmajorizedBy x y := by
  refine ⟨![-1, 1], ![0, -2], ?_, ?_, ?_⟩
  · rw [weaklyAbsMajorizedBy_fin2_iff]; norm_num
  · rw [TauCeti.majorizedBy_fin2_iff]; norm_num
  · rw [TauCeti.weaklySubmajorizedBy_fin2_iff]; norm_num

/-- **Equal-sum separation on `Fin 3`:** `![-3, 2, 1]` and `![4, -2, -2]` have equal sum `0`
and satisfy `x ≺_{w,|} y`, yet `x ≺ y` fails. -/
theorem exists_weaklyAbsMajorizedBy_same_sum_not_majorizedBy_fin3 :
    ∃ x y : Fin 3 → ℝ,
      ∑ i, x i = ∑ i, y i ∧ WeaklyAbsMajorizedBy x y ∧ ¬ TauCeti.MajorizedBy x y := by
  set x : Fin 3 → ℝ := ![-3, 2, 1]; set y : Fin 3 → ℝ := ![4, -2, -2]
  have hx_anti : Antitone (fun i ↦ |x i|) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp [x]; norm_num)
  have hy_anti : Antitone (fun i ↦ |y i|) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp [y]; norm_num)
  refine ⟨x, y, by simp [x, y, Fin.sum_univ_three]; norm_num, ?_, ?_⟩
  · rw [weaklyAbsMajorizedBy_def, TauCeti.weaklySubmajorizedBy_def]; intro k
    rw [TauCeti.decSort_eq_self_of_antitone hx_anti, TauCeti.decSort_eq_self_of_antitone hy_anti]
    rcases k with _ | _ | _ | k
    · simp
    · rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide)]
      simp [x, y]; norm_num
    · rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide),
        TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide)]
      simp [x, y]; norm_num
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega)]
      simp [x, y, Fin.sum_univ_three]; norm_num
  · intro hm; have hle := (tfae_first_iff_third (majorizedBy_tfae x y)).mp hm
      (fun z : ℝ ↦ max 0 (2 + z)) (continuous_const.max (continuous_const.add continuous_id))
      (convexOn_max_zero_add 2)
    simp only [x, y, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle

/-- **Asymmetric least `(a, b)`-majorized element witness on `Fin 2`.** -/
theorem exists_leastABMajorized_asymmetric_fin2 :
    ∃ (a b : Fin 2 → ℝ) (C : Set (Fin 2 → ℝ)) (x y : Fin 2 → ℝ),
      (∀ i, 0 < a i) ∧ Convex ℝ C ∧ IsLeastABMajorized a b C x ∧ y ∈ C ∧
        ABMajorizedBy a b x y ∧ ¬ ABMajorizedBy a b y x := by
  set a : Fin 2 → ℝ := ![1, 2]; set b : Fin 2 → ℝ := ![0, 1]
  set C : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 = 1}
  set x : Fin 2 → ℝ := ![1, 0]; set y : Fin 2 → ℝ := ![0, 1]
  have hC : Convex ℝ C := fun u hu v hv p q hp hq hpq ↦ ⟨add_nonneg (mul_nonneg hp hu.1)
      (mul_nonneg hq hv.1), add_nonneg (mul_nonneg hp hu.2.1) (mul_nonneg hq hv.2.1), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination p * hu.2.2 + q * hv.2.2 + hpq⟩
  have hleast : IsLeastABMajorized a b C x := by
    refine ⟨⟨by simp [x], by simp [x], by simp [x]⟩, fun z hz ↦
      abMajorizedBy_def.mpr ⟨by simp [x, Fin.sum_univ_two, hz.2.2], fun φ _ hconv ↦ ?_⟩⟩
    simp only [Fin.sum_univ_two, a, b, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc := hconv.2 (Set.mem_univ (z 0 / 1 + 0)) (Set.mem_univ (z 1 / 2 + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show (1 / 3 : ℝ) * (z 0 / 1 + 0) + (2 / 3 : ℝ) * (z 1 / 2 + 1) = 1 by linarith [hz.2.2]]
      at hc
    norm_num at hc ⊢; linarith
  refine ⟨a, b, C, x, y, fun i ↦ by fin_cases i <;> simp [a], hC, hleast,
    ⟨by simp [y], by simp [y], by simp [y]⟩, hleast.2 y ⟨by simp [y], by simp [y], by simp [y]⟩,
    fun hyx ↦ ?_⟩
  have hsq := (abMajorizedBy_def.mp hyx).2 (fun z : ℝ ↦ z ^ 2) (continuous_pow 2) convexOn_sq
  simp only [Fin.sum_univ_two, a, b, x, y, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  norm_num at hsq

end LeastABMajorized

end Analysis
