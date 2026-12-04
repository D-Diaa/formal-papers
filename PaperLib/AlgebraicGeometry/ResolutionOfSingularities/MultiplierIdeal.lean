module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension

/-!
# Valuative Multiplier Ideals, Jumping Numbers, and Log Canonical Thresholds on Varieties

This module constructs the intrinsic valuative multiplier ideal sheaf `Scheme.multiplierIdeal`,
jumping numbers `Scheme.IsJumpingNumber` and `Scheme.jumpingNumbers`, and log canonical threshold
`Scheme.logCanonicalThreshold` on normal integral Noetherian schemes over a field `K` (including
all smooth algebraic varieties over `K`), following Lazarsfeld (*Positivity in Algebraic Geometry
II*, Chapter 9, Proposition 9.2.32 & Definition 9.3.60), and proves their foundational lattice and
boundary properties together with a concrete witness on `Spec (.of ℚ[X])` under standard Lean
axioms.

## Mathematical design

For a normal integral Noetherian `K`-scheme `X`, an ideal sheaf `I : X.IdealSheafData`, and a real
exponent `c : ℝ`:
- Each prime divisor `y : CodimensionOnePoint Y` on a smooth birational `K`-modification
  `f : Y ⟶ X` carries its prime divisor ideal sheaf
  `primeDivisorIdeal Y y = IdealSheafData.vanishingIdeal ⟨closure {y.1}, isClosed_closure⟩`.
- Given compatible canonical divisors `(K_X, K_Y)` with `A = logDiscrepancy f K_X 0 hRC K_Y y ≥ 1`
  (automatically `≥ 1` for every modification of a smooth variety `X`), whenever
  `I.comap f ≤ primeDivisorIdeal Y y ^ r` (`r : ℕ`), sections of `X.multiplierIdeal K I c` vanish
  along `y` to order at least `(⌊c * (r : ℝ) + 1 - A⌋).toNat`, captured globally in the complete
  lattice `X.IdealSheafData` via the pushforward `(primeDivisorIdeal Y y ^ m).map f`.
- Without any case splits in the definition:
  * `X.multiplierIdeal K I c = ⊤` for all `c ≤ 0`,
  * `X.multiplierIdeal K ⊤ c = ⊤` for all `c : ℝ`,
  * `X.multiplierIdeal K I` is antitone in `c : ℝ` and monotone in `I : X.IdealSheafData`,
  * `I ≤ X.multiplierIdeal K I 1` (Lazarsfeld Proposition 9.2.32(i)),
  * `J ≤ I ^ d → X.multiplierIdeal K J (α / d) ≤ X.multiplierIdeal K I α` (`1 ≤ d`),
  * On `Spec (.of ℚ[X])` at the origin divisor `P₀ = primeDivisorIdeal _ specRatPolyOrigin`,
    `multiplierIdeal ℚ P₀ 1 = P₀ ≠ ⊤`, separating `c = 0` from `c = 1` constructively.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `AlgebraicGeometry.Scheme.primeDivisorIdeal`,
  `AlgebraicGeometry.Scheme.primeDivisorIdeal_ne_top`
- `AlgebraicGeometry.Scheme.multiplierIdeal`, `AlgebraicGeometry.Scheme.multiplierIdeal_of_nonpos`,
  `AlgebraicGeometry.Scheme.multiplierIdeal_zero`, `AlgebraicGeometry.Scheme.multiplierIdeal_top`,
  `AlgebraicGeometry.Scheme.multiplierIdeal_anti`, `AlgebraicGeometry.Scheme.multiplierIdeal_mono`,
  `AlgebraicGeometry.Scheme.le_multiplierIdeal_one`,
  `AlgebraicGeometry.Scheme.multiplierIdeal_pow_le`
- `AlgebraicGeometry.Scheme.IsJumpingNumber`, `AlgebraicGeometry.Scheme.jumpingNumbers`,
  `AlgebraicGeometry.Scheme.logCanonicalThreshold`,
  `AlgebraicGeometry.Scheme.jumpingNumbers_top_eq_empty`,
  `AlgebraicGeometry.Scheme.logCanonicalThreshold_top_eq_zero`
- `AlgebraicGeometry.Scheme.multiplierIdeal_specRatPolyOrigin_one`,
  `AlgebraicGeometry.Scheme.multiplierIdeal_specRatPolyOrigin_one_ne_top`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace AlgebraicGeometry.Scheme

section ValuativeMultiplierIdeal

/-- The prime ideal sheaf `ℐ_{E_y}` of the closure of a codimension-one point
`y : CodimensionOnePoint Y` on a scheme `Y`. -/
noncomputable def primeDivisorIdeal (Y : Scheme.{u}) (y : CodimensionOnePoint Y) :
    Y.IdealSheafData :=
  IdealSheafData.vanishingIdeal ⟨closure ({y.1} : Set Y), isClosed_closure⟩

/-- Definitional formula for `AlgebraicGeometry.Scheme.primeDivisorIdeal`. -/
theorem primeDivisorIdeal_def (Y : Scheme.{u}) (y : CodimensionOnePoint Y) :
    Y.primeDivisorIdeal y =
      IdealSheafData.vanishingIdeal ⟨closure ({y.1} : Set Y), isClosed_closure⟩ :=
  rfl

/-- The prime divisor ideal sheaf `Y.primeDivisorIdeal y` is a proper ideal sheaf (`≠ ⊤`). -/
theorem primeDivisorIdeal_ne_top (Y : Scheme.{u}) (y : CodimensionOnePoint Y) :
    Y.primeDivisorIdeal y ≠ ⊤ := by
  rw [Ne, ← IdealSheafData.support_eq_bot_iff, primeDivisorIdeal_def]
  have hsup : (IdealSheafData.vanishingIdeal
      ⟨closure ({y.1} : Set Y), isClosed_closure⟩).support =
      ⟨closure ({y.1} : Set Y), isClosed_closure⟩ := by
    ext z
    rfl
  rw [hsup]
  intro hbot
  have hmem : y.1 ∈ (⟨closure ({y.1} : Set Y), isClosed_closure⟩ : Closeds Y) :=
    subset_closure (Set.mem_singleton y.1)
  rw [hbot] at hmem
  exact hmem

private lemma idealSheafData_pow_anti {Y : Scheme.{u}} (J : Y.IdealSheafData) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    J ^ m₂ ≤ J ^ m₁ := fun U ↦ by
  rw [IdealSheafData.ideal_pow, IdealSheafData.ideal_pow]
  exact Ideal.pow_le_pow_right hm

/-- **Valuative multiplier ideal sheaf `𝒥(X, I^c)`** (Lazarsfeld 2004, Proposition 9.2.32): on a
normal integral Noetherian `K`-scheme `X`, the largest quasi-coherent ideal sheaf on `X` whose
pullback along every smooth birational `K`-modification `f : Y ⟶ X` vanishes along every prime
divisor `y : CodimensionOnePoint Y` with log discrepancy `A = a(y; X, 0) ≥ 1` to order at least
`(⌊c * r + 1 - A⌋).toNat` whenever `I.comap f ≤ (Y.primeDivisorIdeal y) ^ r`. -/
noncomputable def multiplierIdeal (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) (c : ℝ) :
    X.IdealSheafData :=
  ⨅ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of K))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
    (_ : IsNoetherian Y) (_ : LocallyOfFiniteType (Y ↘ Spec (.of K)))
    (_ : Y.IsSmoothVarietyOver K) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of K)))
    (_ : IsModification f) (K_X : SchemeWeilDivisor X)
    (hRC : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    (K_Y : SchemeWeilDivisor Y)
    (_ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    (y : CodimensionOnePoint Y)
    (_ : 1 ≤ SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y)
    (r : ℕ) (_ : I.comap f ≤ Y.primeDivisorIdeal y ^ r),
    (Y.primeDivisorIdeal y ^
      (⌊c * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y⌋).toNat).map f

/-- For `c ≤ 0`, `X.multiplierIdeal K I c = ⊤`. -/
theorem multiplierIdeal_of_nonpos (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) {c : ℝ} (hc : c ≤ 0) :
    X.multiplierIdeal K I c = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf fun Y ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun f ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun K_X ↦ le_iInf fun hRC ↦ le_iInf fun K_Y ↦ le_iInf fun _ ↦ le_iInf fun y ↦
    le_iInf fun hA ↦ le_iInf fun r ↦ le_iInf fun _ ↦ ?_
  have hnonpos : c * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y ≤ 0 := by
    have hcr : c * (r : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg r)
    linarith
  have hfl : ⌊c * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y⌋ ≤ 0 :=
    (Int.floor_mono hnonpos).trans (by simp)
  rw [Int.toNat_of_nonpos hfl, pow_zero, IdealSheafData.one_eq_top, IdealSheafData.map_top]

/-- At `c = 0`, `X.multiplierIdeal K I 0 = ⊤`. -/
@[simp]
theorem multiplierIdeal_zero (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) :
    X.multiplierIdeal K I 0 = ⊤ :=
  X.multiplierIdeal_of_nonpos K I le_rfl

/-- For the unit ideal sheaf `I = ⊤`, `X.multiplierIdeal K ⊤ c = ⊤` for all `c : ℝ`. -/
@[simp]
theorem multiplierIdeal_top (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (c : ℝ) :
    X.multiplierIdeal K ⊤ c = ⊤ := by
  rw [eq_top_iff]
  refine le_iInf fun Y ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun f ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun K_X ↦ le_iInf fun hRC ↦ le_iInf fun K_Y ↦ le_iInf fun _ ↦ le_iInf fun y ↦
    le_iInf fun hA ↦ le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr_ne
  · have hnonpos :
        c * ((0 : ℕ) : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y ≤ 0 := by
      push_cast
      linarith
    have hfl :
        ⌊c * ((0 : ℕ) : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y⌋ ≤ 0 :=
      (Int.floor_mono hnonpos).trans (by simp)
    rw [Int.toNat_of_nonpos hfl, pow_zero, IdealSheafData.one_eq_top, IdealSheafData.map_top]
  · exfalso
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne
    have htop_le : (⊤ : Y.IdealSheafData) ≤ Y.primeDivisorIdeal y := by
      calc (⊤ : Y.IdealSheafData)
          = (⊤ : X.IdealSheafData).comap f := (IdealSheafData.comap_top f).symm
        _ ≤ Y.primeDivisorIdeal y ^ r := hr
        _ ≤ Y.primeDivisorIdeal y ^ 1 := idealSheafData_pow_anti _ hr1
        _ = Y.primeDivisorIdeal y := pow_one _
    exact Y.primeDivisorIdeal_ne_top y (top_le_iff.mp htop_le)

/-- `Scheme.multiplierIdeal` is antitone in the exponent `c : ℝ`. -/
theorem multiplierIdeal_anti (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    X.multiplierIdeal K I c₂ ≤ X.multiplierIdeal K I c₁ := by
  refine iInf_mono fun Y ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun f ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun K_X ↦ iInf_mono fun hRC ↦
    iInf_mono fun K_Y ↦ iInf_mono fun _ ↦ iInf_mono fun y ↦ iInf_mono fun _ ↦
    iInf_mono fun r ↦ iInf_mono fun _ ↦ ?_
  apply IdealSheafData.map_mono f
  apply idealSheafData_pow_anti
  apply Int.toNat_le_toNat
  apply Int.floor_mono
  have hmul : c₁ * (r : ℝ) ≤ c₂ * (r : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg r)
  linarith

/-- `Scheme.multiplierIdeal` is monotone in the ideal sheaf `I : X.IdealSheafData`. -/
theorem multiplierIdeal_mono (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {I₁ I₂ : X.IdealSheafData} (hI : I₁ ≤ I₂) (c : ℝ) :
    X.multiplierIdeal K I₁ c ≤ X.multiplierIdeal K I₂ c := by
  refine iInf_mono fun Y ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun f ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun K_X ↦ iInf_mono fun hRC ↦
    iInf_mono fun K_Y ↦ iInf_mono fun _ ↦ iInf_mono fun y ↦ iInf_mono fun _ ↦
    iInf_mono fun r ↦ le_iInf fun hr₂ ↦ ?_
  exact iInf_le _ ((IdealSheafData.comap_mono f hI).trans hr₂)

/-- **Containment `I ≤ 𝒥(X, I^1)` (Lazarsfeld 2004, Proposition 9.2.32(i))**: for every ideal
sheaf `I : X.IdealSheafData`, `I ≤ X.multiplierIdeal K I 1`. -/
theorem le_multiplierIdeal_one (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) :
    I ≤ X.multiplierIdeal K I 1 := by
  refine le_iInf fun Y ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun f ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun K_X ↦ le_iInf fun hRC ↦ le_iInf fun K_Y ↦ le_iInf fun _ ↦ le_iInf fun y ↦
    le_iInf fun hA ↦ le_iInf fun r ↦ le_iInf fun hr ↦ ?_
  rw [IdealSheafData.le_map_iff_comap_le]
  have hle_r :
      (⌊(1 : ℝ) * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y⌋).toNat ≤ r := by
    have hreal : (1 : ℝ) * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y ≤
        ((r : ℤ) : ℝ) := by
      push_cast
      linarith
    have hfl : ⌊(1 : ℝ) * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC K_Y y⌋ ≤
        (r : ℤ) :=
      (Int.floor_mono hreal).trans (Int.floor_intCast r).le
    have hto := Int.toNat_le_toNat hfl
    simpa using hto
  exact hr.trans (idealSheafData_pow_anti _ hle_r)

/-- **Power-comparison containment**: if `J ≤ I ^ d` (`1 ≤ d`), then for every `α : ℝ`,
`X.multiplierIdeal K J (α / d) ≤ X.multiplierIdeal K I α`. -/
theorem multiplierIdeal_pow_le (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {J I : X.IdealSheafData} {d : ℕ} (hd : 1 ≤ d)
    (hJI : J ≤ I ^ d) (α : ℝ) :
    X.multiplierIdeal K J (α / (d : ℝ)) ≤ X.multiplierIdeal K I α := by
  have hd_ne : (d : ℝ) ≠ 0 := by
    have hd0 : d ≠ 0 := by omega
    exact_mod_cast hd0
  refine iInf_mono fun Y ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun f ↦
    iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun K_X ↦ iInf_mono fun hRC ↦
    iInf_mono fun K_Y ↦ iInf_mono fun _ ↦ iInf_mono fun y ↦ iInf_mono fun _ ↦
    le_iInf fun r ↦ le_iInf fun hrI ↦ ?_
  have hrJ : J.comap f ≤ Y.primeDivisorIdeal y ^ (r * d) := by
    calc J.comap f ≤ (I ^ d).comap f := IdealSheafData.comap_mono f hJI
      _ = I.comap f ^ d := IdealSheafData.comap_pow I f d
      _ ≤ (Y.primeDivisorIdeal y ^ r) ^ d := pow_le_pow_left₀ bot_le hrI d
      _ = Y.primeDivisorIdeal y ^ (r * d) := (pow_mul _ r d).symm
  have hmul : α / (d : ℝ) * ((r * d : ℕ) : ℝ) = α * (r : ℝ) := by
    push_cast
    field_simp [hd_ne]
  refine (iInf_le _ (r * d)).trans ((iInf_le _ hrJ).trans ?_)
  rw [hmul]

end ValuativeMultiplierIdeal

section JumpingNumbersAndLCT

/-- Predicate that `c : ℝ` is a *jumping number* of `I : X.IdealSheafData` on `X`
(Lazarsfeld 2004, Definition 9.3.22): `0 < c` and `𝒥(X, I^{c'}) ≠ 𝒥(X, I^c)` for all
`0 ≤ c' < c`. -/
def IsJumpingNumber (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) (c : ℝ) : Prop :=
  0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → X.multiplierIdeal K I c' ≠ X.multiplierIdeal K I c

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.IsJumpingNumber`. -/
theorem isJumpingNumber_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) (c : ℝ) :
    X.IsJumpingNumber K I c =
      (0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → X.multiplierIdeal K I c' ≠ X.multiplierIdeal K I c) :=
  rfl

/-- Equivalence characterization for `AlgebraicGeometry.Scheme.IsJumpingNumber`. -/
theorem isJumpingNumber_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) (c : ℝ) :
    X.IsJumpingNumber K I c ↔
      0 < c ∧ ∀ c' : ℝ, 0 ≤ c' → c' < c → X.multiplierIdeal K I c' ≠ X.multiplierIdeal K I c :=
  Iff.rfl

/-- Set of *jumping numbers* of `I : X.IdealSheafData` on `X`. -/
def jumpingNumbers (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) : Set ℝ :=
  {c : ℝ | X.IsJumpingNumber K I c}

/-- Definitional formula for `AlgebraicGeometry.Scheme.jumpingNumbers`. -/
theorem jumpingNumbers_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) :
    X.jumpingNumbers K I = {c : ℝ | X.IsJumpingNumber K I c} :=
  rfl

/-- Membership characterization for `AlgebraicGeometry.Scheme.jumpingNumbers`. -/
@[simp]
theorem mem_jumpingNumbers_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) (c : ℝ) :
    c ∈ X.jumpingNumbers K I ↔ X.IsJumpingNumber K I c :=
  Iff.rfl

/-- The *log canonical threshold* `lct(X, I)` of `I : X.IdealSheafData`, defined as the infimum of
its jumping numbers `sInf (X.jumpingNumbers K I)`. -/
noncomputable def logCanonicalThreshold (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) : ℝ :=
  sInf (X.jumpingNumbers K I)

/-- Definitional formula for `AlgebraicGeometry.Scheme.logCanonicalThreshold`. -/
theorem logCanonicalThreshold_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (I : X.IdealSheafData) :
    X.logCanonicalThreshold K I = sInf (X.jumpingNumbers K I) :=
  rfl

/-- The unit ideal sheaf `⊤` has no jumping numbers (`X.jumpingNumbers K ⊤ = ∅`). -/
theorem jumpingNumbers_top_eq_empty (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    X.jumpingNumbers K ⊤ = ∅ := by
  ext c
  simp only [mem_jumpingNumbers_iff, isJumpingNumber_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hc_pos hjump
  refine hjump 0 le_rfl hc_pos ?_
  rw [multiplierIdeal_top, multiplierIdeal_top]

/-- At `I = ⊤`, `X.logCanonicalThreshold K ⊤ = 0`. -/
theorem logCanonicalThreshold_top_eq_zero (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    X.logCanonicalThreshold K ⊤ = 0 := by
  rw [logCanonicalThreshold_def, jumpingNumbers_top_eq_empty, Real.sInf_empty]

end JumpingNumbersAndLCT

section AffineLineWitness

/-- **Constructive computation on `𝔸¹_ℚ` at the origin**: for the prime divisor ideal sheaf
`P₀ = (Spec (.of ℚ[X])).primeDivisorIdeal specRatPolyOrigin`,
`(Spec (.of ℚ[X])).multiplierIdeal ℚ P₀ 1 = P₀`. -/
theorem multiplierIdeal_specRatPolyOrigin_one :
    (Spec (.of ℚ[X])).multiplierIdeal ℚ
      ((Spec (.of ℚ[X])).primeDivisorIdeal specRatPolyOrigin) 1 =
      (Spec (.of ℚ[X])).primeDivisorIdeal specRatPolyOrigin := by
  let X₀ : Scheme.{0} := Spec (.of ℚ[X])
  let P₀ : X₀.IdealSheafData := X₀.primeDivisorIdeal specRatPolyOrigin
  refine le_antisymm ?_ (X₀.le_multiplierIdeal_one ℚ P₀)
  have hRC := isEpsLogCanonical_zero_zero_spec_ratPoly.isRCartier
  have hcomp := SchemeWeilDivisor.IsCompatibleCanonicalDivisor.refl ℚ
    isEpsLogCanonical_zero_zero_spec_ratPoly.1
  have hlog :
      SchemeWeilDivisor.logDiscrepancy (𝟙 X₀) 0 0 hRC 0 specRatPolyOrigin = 1 := by
    rw [SchemeWeilDivisor.logDiscrepancy_id]
    simp
  have hA : 1 ≤ SchemeWeilDivisor.logDiscrepancy (𝟙 X₀) 0 0 hRC 0 specRatPolyOrigin :=
    hlog.ge
  have hr : P₀.comap (𝟙 X₀) ≤ P₀ ^ 1 := by
    rw [IdealSheafData.comap_id, pow_one]
  have hle :
      X₀.multiplierIdeal ℚ P₀ 1 ≤
        (P₀ ^ (⌊(1 : ℝ) * ((1 : ℕ) : ℝ) + 1 -
          SchemeWeilDivisor.logDiscrepancy (𝟙 X₀) 0 0 hRC 0 specRatPolyOrigin⌋).toNat).map
          (𝟙 X₀) := by
    unfold multiplierIdeal
    exact iInf_le_of_le X₀ <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
      iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
      iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
      iInf_le_of_le (𝟙 X₀) <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
      iInf_le_of_le 0 <| iInf_le_of_le hRC <| iInf_le_of_le 0 <| iInf_le_of_le hcomp <|
      iInf_le_of_le specRatPolyOrigin <| iInf_le_of_le hA <| iInf_le_of_le 1 <|
      iInf_le _ hr
  have hexp :
      (⌊(1 : ℝ) * ((1 : ℕ) : ℝ) + 1 -
        SchemeWeilDivisor.logDiscrepancy (𝟙 X₀) 0 0 hRC 0 specRatPolyOrigin⌋).toNat = 1 := by
    rw [hlog]
    norm_num
  have hmap_id : P₀.map (𝟙 X₀) = P₀ := by
    have h1 := IdealSheafData.comap_map_of_isOpenImmersion P₀ (𝟙 X₀)
    rwa [IdealSheafData.comap_id] at h1
  rwa [hexp, pow_one, hmap_id] at hle

/-- On `Spec (.of ℚ[X])`, the multiplier ideal sheaf at the origin divisor and exponent `1` is
strictly proper (`≠ ⊤`), constructively separating `multiplierIdeal ℚ P₀ 0 = ⊤` from
`multiplierIdeal ℚ P₀ 1`. -/
theorem multiplierIdeal_specRatPolyOrigin_one_ne_top :
    (Spec (.of ℚ[X])).multiplierIdeal ℚ
      ((Spec (.of ℚ[X])).primeDivisorIdeal specRatPolyOrigin) 1 ≠ ⊤ := by
  rw [multiplierIdeal_specRatPolyOrigin_one]
  exact (Spec (.of ℚ[X])).primeDivisorIdeal_ne_top specRatPolyOrigin

end AffineLineWitness

section MvPolynomialVariety

/-- Affine `n`-space `Spec (.of (MvPolynomial (Fin n) K))` is a smooth variety over `K`. -/
instance instIsSmoothVarietyOverSpecMvPolynomial (K : Type u) [Field K] (n : ℕ) :
    (Spec (.of (MvPolynomial (Fin n) K))).IsSmoothVarietyOver K :=
  have hAff : (Spec (.of (MvPolynomial (Fin n) K))).IsAffineVarietyOver K := inferInstance
  have _ : (Spec (.of (MvPolynomial (Fin n) K))).IsVarietyOver K := hAff.toIsVarietyOver
  have _ : Smooth (Spec (.of (MvPolynomial (Fin n) K)) ↘ Spec (.of K)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  ⟨⟩

/-- Affine `n`-space `Spec (.of (MvPolynomial (Fin n) K))` has algebraic dimension `n` over `K`. -/
theorem varietyDim_spec_mvPolynomial (K : Type u) [Field K] (n : ℕ) :
    (Spec (.of (MvPolynomial (Fin n) K))).varietyDim K = n := by
  obtain ⟨e⟩ := Hom.nonempty_functionField_algEquiv_of_isOpenImmersion
    (k := K) (R := MvPolynomial (Fin n) K) (Y := Spec (.of (MvPolynomial (Fin n) K))) (𝟙 _)
    (by simp [specOverSpec_over]) (FractionRing (MvPolynomial (Fin n) K))
  have htr : Algebra.trdeg K (Spec (.of (MvPolynomial (Fin n) K))).functionField = n := by
    rw [e.trdeg_eq, ← _root_.trdeg_add_eq K (MvPolynomial (Fin n) K)
        (A := FractionRing (MvPolynomial (Fin n) K)),
      _root_.trdeg_eq_zero_iff.mpr
        (IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin n) K))
          (nonZeroDivisors (MvPolynomial (Fin n) K))),
      add_zero, MvPolynomial.trdeg_of_isDomain]
    simp
  rw [varietyDim_def, htr]
  exact Cardinal.toNat_natCast n

/-- Every smooth variety over `K` is a normal Noetherian scheme. -/
theorem isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothVarietyOver K] :
    IsNormalScheme X ∧ IsNoetherian X := by
  have _ : IsRegular X := IsSmoothVarietyOver.isRegular (K := K)
  exact ⟨inferInstance, IsVarietyOver.isNoetherian K⟩

end MvPolynomialVariety

section ModelOver

open Limits

/-- An *integral model* `(model, proj, genericIso)` of a `K`-scheme `X` over a subalgebra
`A : Subalgebra ℤ K`: a quasi-compact morphism `proj : model ⟶ Spec (.of A)` locally of finite type
together with an isomorphism `model ×_{Spec A} Spec K ≅ X` over `Spec K`. -/
structure ModelOver (K : Type u) [Field K] (A : Subalgebra ℤ K) (X : Scheme.{u})
    [X.Over (Spec (.of K))] where
  /-- Total scheme of the model over `Spec (.of A)`. -/
  model : Scheme.{u}
  /-- Structure morphism `model ⟶ Spec (.of A)`. -/
  proj : model ⟶ Spec (.of A)
  /-- `proj` is locally of finite type. -/
  [locallyOfFiniteType : LocallyOfFiniteType proj]
  /-- `proj` is quasi-compact. -/
  [quasiCompact : QuasiCompact proj]
  /-- Generic-fiber isomorphism `model ×_{Spec A} Spec K ≅ X`. -/
  genericIso : pullback proj (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≅ X
  /-- Compatibility of `genericIso` with the `Spec (.of K)` structure morphism. -/
  genericIso_over : genericIso.hom ≫ (X ↘ Spec (.of K)) = pullback.snd _ _

attribute [instance] ModelOver.locallyOfFiniteType ModelOver.quasiCompact

/-- Residue field characteristic `p_t = ringChar κ(t)` at a point `t : Spec (.of A)`. -/
noncomputable def specResidueChar {A : Type u} [CommRing A] (t : Spec (.of A)) : ℕ :=
  ringChar ((Spec (.of A)).residueField t)

/-- Definitional formula for `AlgebraicGeometry.Scheme.specResidueChar`. -/
theorem specResidueChar_def {A : Type u} [CommRing A] (t : Spec (.of A)) :
    specResidueChar t = ringChar ((Spec (.of A)).residueField t) :=
  rfl

namespace ModelOver

variable {K : Type u} [Field K] {A : Subalgebra ℤ K} {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- Canonical generic-fiber morphism `X ⟶ M.model`. -/
noncomputable def toModel (M : X.ModelOver K A) : X ⟶ M.model :=
  M.genericIso.inv ≫ pullback.fst _ _

/-- Definitional formula for `ModelOver.toModel`. -/
theorem toModel_def (M : X.ModelOver K A) :
    M.toModel = M.genericIso.inv ≫ pullback.fst _ _ :=
  rfl

/-- `M.model` is quasi-compact as a topological space. -/
instance compactSpace_model (M : X.ModelOver K A) : CompactSpace M.model :=
  QuasiCompact.compactSpace_of_compactSpace M.proj

/-- `(M.toModel, X ↘ Spec (.of K), M.proj, Spec.map (algebraMap A K))` is a pullback square. -/
theorem isPullback_toModel (M : X.ModelOver K A) :
    IsPullback M.toModel (X ↘ Spec (.of K)) M.proj
      (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  have hp := IsPullback.of_hasPullback M.proj (Spec.map (CommRingCat.ofHom (algebraMap A K)))
  refine IsPullback.of_iso hp M.genericIso (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp) (by simp)
  · simp [toModel]
  · simp [M.genericIso_over]

/-- Scheme-theoretic fiber `X_t = M.proj.fiber t` over a point `t : Spec (.of A)`. -/
noncomputable abbrev fiber (M : X.ModelOver K A) (t : Spec (.of A)) : Scheme.{u} :=
  M.proj.fiber t

/-- Predicate that `I_A : M.model.IdealSheafData` is a model of `I : X.IdealSheafData`. -/
def IsIdealModel (M : X.ModelOver K A) (I : X.IdealSheafData) (I_A : M.model.IdealSheafData) :
    Prop :=
  I_A.comap M.toModel = I

/-- Definitional unfolding of `ModelOver.IsIdealModel`. -/
theorem isIdealModel_def (M : X.ModelOver K A) (I : X.IdealSheafData)
    (I_A : M.model.IdealSheafData) :
    M.IsIdealModel I I_A = (I_A.comap M.toModel = I) :=
  rfl

/-- Pullback ideal sheaf `I_t` on `M.fiber t` of a model ideal sheaf `I_A`. -/
noncomputable def fiberIdeal (M : X.ModelOver K A) (I_A : M.model.IdealSheafData)
    (t : Spec (.of A)) : (M.fiber t).IdealSheafData :=
  I_A.comap (M.proj.fiberι t)

/-- Definitional formula for `ModelOver.fiberIdeal`. -/
theorem fiberIdeal_def (M : X.ModelOver K A) (I_A : M.model.IdealSheafData) (t : Spec (.of A)) :
    M.fiberIdeal I_A t = I_A.comap (M.proj.fiberι t) :=
  rfl

/-- Predicate that `f_A : Γ(M.model, ⊤)` is a model of a global section `f : Γ(X, ⊤)`. -/
def IsSectionModel (M : X.ModelOver K A) (f : Γ(X, ⊤)) (f_A : Γ(M.model, ⊤)) : Prop :=
  M.toModel.appTop f_A = f

/-- Definitional unfolding of `ModelOver.IsSectionModel`. -/
theorem isSectionModel_def (M : X.ModelOver K A) (f : Γ(X, ⊤)) (f_A : Γ(M.model, ⊤)) :
    M.IsSectionModel f f_A = (M.toModel.appTop f_A = f) :=
  rfl

/-- Fiber global section `f_t : Γ(M.fiber t, ⊤)` induced by `f_A : Γ(M.model, ⊤)`. -/
noncomputable def fiberSection (M : X.ModelOver K A) (f_A : Γ(M.model, ⊤)) (t : Spec (.of A)) :
    Γ(M.fiber t, ⊤) :=
  (M.proj.fiberι t).appTop f_A

/-- Definitional formula for `ModelOver.fiberSection`. -/
theorem fiberSection_def (M : X.ModelOver K A) (f_A : Γ(M.model, ⊤)) (t : Spec (.of A)) :
    M.fiberSection f_A t = (M.proj.fiberι t).appTop f_A :=
  rfl

/-- Principal ideal sheaf `(f_t) · 𝒪_{X_t}` on `M.fiber t`. -/
noncomputable def fiberPrincipalIdeal (M : X.ModelOver K A) (f_A : Γ(M.model, ⊤))
    (t : Spec (.of A)) : (M.fiber t).IdealSheafData :=
  IdealSheafData.ofIdealTop (Ideal.span {M.fiberSection f_A t})

/-- Definitional formula for `ModelOver.fiberPrincipalIdeal`. -/
theorem fiberPrincipalIdeal_def (M : X.ModelOver K A) (f_A : Γ(M.model, ⊤)) (t : Spec (.of A)) :
    M.fiberPrincipalIdeal f_A t = IdealSheafData.ofIdealTop (Ideal.span {M.fiberSection f_A t}) :=
  rfl

/-- Every section model `f_A` of `f` induces an ideal model `(f_A)` of `(f)`. -/
theorem isIdealModel_of_isSectionModel (M : X.ModelOver K A) {f : Γ(X, ⊤)} {f_A : Γ(M.model, ⊤)}
    (hf : M.IsSectionModel f f_A) :
    M.IsIdealModel (IdealSheafData.ofIdealTop (Ideal.span {f}))
      (IdealSheafData.ofIdealTop (Ideal.span {f_A})) := by
  rw [isIdealModel_def, IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  congr 3

/-- The fiber ideal of `ofIdealTop (span {f_A})` equals `M.fiberPrincipalIdeal f_A t`. -/
theorem fiberIdeal_ofIdealTop_span_singleton (M : X.ModelOver K A) (f_A : Γ(M.model, ⊤))
    (t : Spec (.of A)) :
    M.fiberIdeal (IdealSheafData.ofIdealTop (Ideal.span {f_A})) t =
      M.fiberPrincipalIdeal f_A t := by
  rw [fiberIdeal_def, fiberPrincipalIdeal, IdealSheafData.comap_ofIdealTop, Ideal.map_span,
    Set.image_singleton]
  rfl

/-- Canonical reduction `J_t` on `M.fiber t` of a generic-fiber ideal sheaf `J : X.IdealSheafData`,
defined by scheme-theoretic closure `J.map M.toModel` on `M.model` followed by pullback to
`M.fiber t`. -/
noncomputable def genericReduction (M : X.ModelOver K A) (J : X.IdealSheafData)
    (t : Spec (.of A)) : (M.fiber t).IdealSheafData :=
  (J.map M.toModel).comap (M.proj.fiberι t)

/-- Definitional formula for `ModelOver.genericReduction`. -/
theorem genericReduction_def (M : X.ModelOver K A) (J : X.IdealSheafData) (t : Spec (.of A)) :
    M.genericReduction J t = (J.map M.toModel).comap (M.proj.fiberι t) :=
  rfl

/-- At `J = ⊤`, `M.genericReduction ⊤ t = ⊤` for every `t : Spec (.of A)`. -/
@[simp]
theorem genericReduction_top (M : X.ModelOver K A) (t : Spec (.of A)) :
    M.genericReduction ⊤ t = ⊤ := by
  rw [genericReduction_def, IdealSheafData.map_top, IdealSheafData.comap_top]

/-- `M.genericReduction` is monotone in `J : X.IdealSheafData`. -/
theorem genericReduction_mono (M : X.ModelOver K A) {J₁ J₂ : X.IdealSheafData} (h : J₁ ≤ J₂)
    (t : Spec (.of A)) :
    M.genericReduction J₁ t ≤ M.genericReduction J₂ t :=
  IdealSheafData.comap_mono _ (IdealSheafData.map_mono _ h)

/-- If `I_A` models `I`, then `M.fiberIdeal I_A t ≤ M.genericReduction I t` on every fiber. -/
theorem fiberIdeal_le_genericReduction (M : X.ModelOver K A) {I : X.IdealSheafData}
    {I_A : M.model.IdealSheafData} (hI : M.IsIdealModel I I_A) (t : Spec (.of A)) :
    M.fiberIdeal I_A t ≤ M.genericReduction I t := by
  rw [fiberIdeal_def, genericReduction_def, ← hI]
  exact IdealSheafData.comap_mono _ (IdealSheafData.le_map_comap _ _)

/-- **Non-vacuity witness for `ModelOver` under standard Lean axioms**: the point scheme
`Spec (.of ℚ)` over `ℚ` admits an integral model over `⊥ : Subalgebra ℤ ℚ` (`≅ ℤ`). -/
theorem exists_witness :
    let A : Subalgebra ℤ ℚ := ⊥
    let X : Scheme.{0} := Spec (.of ℚ)
    let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 _⟩
    ∃ _ : X.ModelOver ℚ A, A.FG := by
  let A : Subalgebra ℤ ℚ := ⊥
  have hA : A.FG := ⟨∅, by simp [A]⟩
  let X : Scheme.{0} := Spec (.of ℚ)
  let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 _⟩
  let S : Scheme.{0} := Spec (.of A)
  let f : Spec (.of ℚ) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A ℚ))
  let e : pullback (𝟙 S) f ≅ X :=
    { hom := pullback.snd (𝟙 S) f
      inv := pullback.lift f (𝟙 X) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simpa using (pullback.condition (f := 𝟙 S) (g := f)).symm
        · simp
      inv_hom_id := by simp }
  exact ⟨{
    model := S
    proj := 𝟙 S
    genericIso := e
    genericIso_over := by
      change pullback.snd (𝟙 S) f ≫ 𝟙 X = pullback.snd (𝟙 S) f
      rw [Category.comp_id] }, hA⟩

end ModelOver

end ModelOver

end AlgebraicGeometry.Scheme

end
