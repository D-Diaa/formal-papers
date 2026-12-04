/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.Defs
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.ExtensionCocycle
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.PowerSeriesHull
public import PaperLib.NumberTheory.GaloisDeformation.CrystallineDeformation
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.TangentSpace
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedDeformationLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.FilteredPhiAdmissibility
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PotentialDiagonalLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ArchimedeanWeightIntertwiner
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth Fontaine--Laffaille Polarized Lifting Rings, Tangent Dimension, and Crystalline Comparison

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the smooth polarized Fontaine--Laffaille local lifting theory of J.-M. Fontaine and G. Laffaille
(1982), L. Clozel, M. Harris, and R. Taylor (2008, §2.4.1), R. Taylor (2008), and
T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor (2014, Lemma 1.4.3) in the Fontaine--Laffaille
range $h_{\max} - h_{\min} \le p - 2$:

1. **Weight range & regularity bridge**: `flWeightWidth`, `IsInFontaineLaffailleRange`,
   `IsCMFontaineLaffailleWeight`, `shiftWeightTuple`, `dualWeightTuple`, self-dual symmetry,
   $n + 1 \le p$, shift/duality invariance, and torsion `FLModule` window bridge.
2. **Smooth FL tangent dimensions & CHT §2.4.1 hulls**: `flRelativeDim` ($f n(n-1)/2$),
   `flFramedDim` ($n^2 + f n(n-1)/2$), parity divisibility, Hodge midpoint comparison with
   `FilteredPhiAdmissibility`, `CrystallineTangentComplex` comparison, closed/polarized
   Schlessinger smoothness, and power-series hull Krull dimensions.
3. **Component uniqueness & BLGGT Lemma 1.4.3**: `isDomain_mvPowerSeries_fin`, unique minimal
   prime on smooth hulls, generic-fiber localization $R[S^{-1}]$, and class-constrained
   `ConnectsToLift` / `IsPotentiallyDiagonalizable` / `IsPotentiallyPolarizedDiagonalizable`.
4. **Polarized duality ($D^\vee(1 - n)$) & twist stability**: `polarizedDualZFiltration`,
   `dualEndLinearEquiv`, `parabolicDualMapEquiv`, `twistModPFLExtComplex`, `dualModPFLExtComplex`,
   `twistFLModule`, and stability of FL range, weak admissibility, tangent dimension, and
   potential diagonalizability.
5. **Concrete rank-1/2/3 witnesses & sharpness**: rank-1, rank-2 ($p = 5$, $a = (1, -1)$), and
   rank-3 ($p = 7$, $a = (1, 0, -1)$) witnesses, plus sharpness at $p = 3$, colliding non-regular
   weights, and reducible rings $k \times k$.

## Source correspondence (`FontaineLaffailleLift.tex`, `\label{sec:pra-fll-overview}`)

- `\label{def:pra-fll-weights}`, `\label{thm:pra-fll-weights}`: FL weight range, symmetry, CM law.
- `\label{def:pra-fll-tangent}`, `\label{thm:pra-fll-tangent}`: dimensions & crystalline comparison.
- `\label{thm:pra-fll-smooth-hull}`: smooth closed/polarized subfunctors & power-series hulls.
- `\label{thm:pra-fll-component-potdiag}`: component uniqueness & BLGGT Lemma 1.4.3.
- `\label{def:pra-fll-duality}`, `\label{thm:pra-fll-duality}`: polarized duality & twist stability.
- `\label{thm:pra-fll-witnesses}`, `\label{thm:pra-fll-sharpness}`: rank-1/2/3 witnesses and
  sharpness counterexamples.
-/

public noncomputable section

open CategoryTheory GaloisDeformation PaperLib.GaloisDeformation IsLocalRing Matrix
open PaperLib.NumberTheory.FontaineLaffaille
open PaperLib.ArchimedeanWeightIntertwiner TauCeti.Deformation
open scoped BigOperators GaloisDeformation PaperLib.GaloisDeformation MatrixGroups TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

universe u

/-! ### 1. Fontaine--Laffaille Weight Range, Regularity Bridge, and Window Symmetry -/

section WeightRangeBridge
private lemma localShiftedWeight_eq_apply {n : ℕ} (a : Fin n → ℤ) (k : Fin n) :
    localShiftedWeight a k = a k + ((n : ℤ) - 1 - (k.1 : ℤ)) := rfl
/-- Hodge--Tate window width $h_0 - h_{n - 1}$ of $a : \mathrm{Fin}\,n \to \mathbb{Z}$
(normalized to $0$ when $n = 0$). -/
@[expose] def flWeightWidth : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | m + 1, a => localShiftedWeight a 0 - localShiftedWeight a (Fin.last m)
/-- Weight-tuple width vanishes at rank $0$. -/
@[simp] theorem flWeightWidth_zero (a : Fin 0 → ℤ) : flWeightWidth a = 0 := rfl
/-- Explicit endpoint formula for `flWeightWidth` at positive rank $m + 1$. -/
@[simp] theorem flWeightWidth_succ {m : ℕ} (a : Fin (m + 1) → ℤ) :
    flWeightWidth a = localShiftedWeight a 0 - localShiftedWeight a (Fin.last m) := rfl
/-- Explicit difference formula $h_0 - h_m = (a_0 - a_m) + m$ for `flWeightWidth`. -/
theorem flWeightWidth_eq_diff {m : ℕ} (a : Fin (m + 1) → ℤ) :
    flWeightWidth a = (a 0 - a (Fin.last m)) + (m : ℤ) := by
  rw [flWeightWidth_succ, localShiftedWeight_eq_apply, localShiftedWeight_eq_apply]
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
/-- A weight tuple $a : \mathrm{Fin}\,n \to \mathbb{Z}$ lies in the **Fontaine--Laffaille range**
at prime $p$ if $a$ is antitone and $h_i - h_j \le p - 2$ for all $i, j$. -/
@[expose] def IsInFontaineLaffailleRange (p : ℕ) {n : ℕ} (a : Fin n → ℤ) : Prop :=
  Antitone a ∧ ∀ i j : Fin n, localShiftedWeight a i - localShiftedWeight a j ≤ (p : ℤ) - 2
/-- A CM automorphic weight tuple $a$ is a **CM Fontaine--Laffaille weight** at $p$ if it is
regular $C$-algebraic and lies in `IsInFontaineLaffailleRange p` at every embedding $\tau$. -/
@[expose] def IsCMFontaineLaffailleWeight {E : Type*} [Field E] (p : ℕ) {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) : Prop :=
  AutomorphicForm.IsRegularCAlgebraicWeight a ∧
    ∀ τ : E →+* ℂ, IsInFontaineLaffailleRange p (a τ)
/-- Uniform integer shift $k \mapsto a_k + m$ of a weight tuple. -/
@[expose] def shiftWeightTuple {n : ℕ} (m : ℤ) (a : Fin n → ℤ) : Fin n → ℤ := fun k ↦ a k + m
/-- Pointwise evaluation of `shiftWeightTuple`. -/
@[simp] theorem shiftWeightTuple_apply {n : ℕ} (m : ℤ) (a : Fin n → ℤ) (k : Fin n) :
    shiftWeightTuple m a k = a k + m := rfl
/-- Polarized dual weight tuple $k \mapsto -a_{n - 1 - k}$ (corresponding to $D^\vee(1 - n)$). -/
@[expose] def dualWeightTuple {n : ℕ} (a : Fin n → ℤ) : Fin n → ℤ := fun k ↦ -a (Fin.rev k)
/-- Pointwise evaluation of `dualWeightTuple`. -/
@[simp] theorem dualWeightTuple_apply {n : ℕ} (a : Fin n → ℤ) (k : Fin n) :
    dualWeightTuple a k = -a (Fin.rev k) := rfl
/-- `dualWeightTuple` is an involution on weight tuples. -/
@[simp] theorem dualWeightTuple_dualWeightTuple {n : ℕ} (a : Fin n → ℤ) :
    dualWeightTuple (dualWeightTuple a) = a := funext fun _ ↦ by simp [Fin.rev_rev]
/-- Self-duality of a weight tuple is equivalent to invariance under `dualWeightTuple`. -/
theorem isSelfDualWeightTuple_iff_dualWeightTuple_eq {n : ℕ} (a : Fin n → ℤ) :
    IsSelfDualWeightTuple a ↔ dualWeightTuple a = a := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h k ↦ ?_⟩
  · have hk : a k + a (Fin.rev k) = 0 := h k; rw [dualWeightTuple_apply]; omega
  · have hk := congrFun h k; rw [dualWeightTuple_apply] at hk
    change a k + a (Fin.rev k) = 0; omega
/-- Shifting a weight tuple by $m$ shifts every `localShiftedWeight` by $m$. -/
@[simp] theorem localShiftedWeight_shiftWeightTuple {n : ℕ} (m : ℤ) (a : Fin n → ℤ) (k : Fin n) :
    localShiftedWeight (shiftWeightTuple m a) k = localShiftedWeight a k + m := by
  rw [localShiftedWeight_eq_apply, localShiftedWeight_eq_apply, shiftWeightTuple_apply]; ring
/-- Dualizing a weight tuple reflects `localShiftedWeight`:
$h_k(a^\vee) = (n - 1) - h_{n - 1 - k}(a)$. -/
theorem localShiftedWeight_dualWeightTuple {n : ℕ} (a : Fin n → ℤ) (k : Fin n) :
    localShiftedWeight (dualWeightTuple a) k =
      ((n : ℤ) - 1) - localShiftedWeight a (Fin.rev k) := by
  rw [localShiftedWeight_eq_apply, localShiftedWeight_eq_apply, dualWeightTuple_apply, Fin.val_rev]
  have hk : k.1 < n := k.2; omega
/-- Strict antitonicity of `localShiftedWeight a` for any antitone weight tuple `a`. -/
theorem strictAnti_localShiftedWeight_of_antitone {n : ℕ} {a : Fin n → ℤ} (hant : Antitone a) :
    StrictAnti (localShiftedWeight a) := fun _ _ hij ↦
  strictAnti_shiftedHodgeTateWeight_of_antitone (a := fun _ : ℂ →+* ℂ ↦ a) (τ := RingHom.id ℂ)
    hant hij
/-- In the Fontaine--Laffaille range, the shifted Hodge--Tate weights are strictly decreasing. -/
theorem strictAnti_localShiftedWeight_of_flRange {p n : ℕ} {a : Fin n → ℤ}
    (hfl : IsInFontaineLaffailleRange p a) : StrictAnti (localShiftedWeight a) :=
  strictAnti_localShiftedWeight_of_antitone hfl.1
/-- In the Fontaine--Laffaille range, the shifted Hodge--Tate weights are pairwise distinct. -/
theorem injective_localShiftedWeight_of_flRange {p n : ℕ} {a : Fin n → ℤ}
    (hfl : IsInFontaineLaffailleRange p a) : Function.Injective (localShiftedWeight a) :=
  (strictAnti_localShiftedWeight_of_flRange hfl).injective
/-- Every Fontaine--Laffaille weight tuple yields a regular Hodge filtration. -/
theorem isRegularHodgeFiltration_regularWeightFiltration_of_flRange
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {p n : ℕ}
    (b : Module.Basis (Fin n) K V) {a : Fin n → ℤ} (hfl : IsInFontaineLaffailleRange p a) :
    IsRegularHodgeFiltration (regularWeightFiltration b a) :=
  isRegularHodgeFiltration_regularWeightFiltration_of_antitone b hfl.1
/-- At positive rank $m + 1$, every shifted weight of an antitone tuple lies in $[a_m, a_0 + m]$
with maximum $h_0 = a_0 + m$ and minimum $h_m = a_m$. -/
theorem localShiftedWeight_mem_Icc_of_antitone {m : ℕ} {a : Fin (m + 1) → ℤ} (hant : Antitone a)
    (k : Fin (m + 1)) :
    a (Fin.last m) ≤ localShiftedWeight a k ∧ localShiftedWeight a k ≤ a 0 + (m : ℤ) ∧
      localShiftedWeight a (Fin.last m) = a (Fin.last m) ∧
      localShiftedWeight a 0 = a 0 + (m : ℤ) := by
  have hanti := (strictAnti_localShiftedWeight_of_antitone hant).antitone
  have h0 : localShiftedWeight a 0 = a 0 + (m : ℤ) := by
    rw [localShiftedWeight_eq_apply]; simp only [Fin.val_zero, Nat.cast_add, Nat.cast_one]; ring
  have hlast : localShiftedWeight a (Fin.last m) = a (Fin.last m) := by
    rw [localShiftedWeight_eq_apply]; simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
  exact ⟨hlast ▸ hanti (Fin.le_last k), h0 ▸ hanti (Fin.zero_le k), hlast, h0⟩
/-- **Endpoint Characterization of the Fontaine--Laffaille Range**: at positive rank $m + 1$,
`IsInFontaineLaffailleRange p a` holds iff $a$ is antitone and $\mathrm{flWeightWidth}\,a \le
p - 2$. -/
theorem isInFontaineLaffailleRange_iff_endpoints (p : ℕ) {m : ℕ} (a : Fin (m + 1) → ℤ) :
    IsInFontaineLaffailleRange p a ↔ Antitone a ∧ flWeightWidth a ≤ (p : ℤ) - 2 := by
  refine ⟨fun ⟨hant, hbd⟩ ↦ ⟨hant, hbd 0 (Fin.last m)⟩, fun ⟨hant, hw⟩ ↦ ⟨hant, fun i j ↦ ?_⟩⟩
  have hanti := (strictAnti_localShiftedWeight_of_antitone hant).antitone
  have hi := hanti (Fin.zero_le i); have hj := hanti (Fin.le_last j)
  rw [flWeightWidth_succ] at hw; omega
/-- **Fontaine--Laffaille Prime Lower Bound**: for $n \ge 1$, `IsInFontaineLaffailleRange p a`
forces $n + 1 \le p$. -/
theorem rank_add_one_le_of_flRange {p n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ}
    (hfl : IsInFontaineLaffailleRange p a) : n + 1 ≤ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h0last : a (Fin.last m) ≤ a 0 := hfl.1 (Fin.zero_le (Fin.last m))
  have hbd := ((isInFontaineLaffailleRange_iff_endpoints p a).mp hfl).2
  rw [flWeightWidth_eq_diff] at hbd; omega
/-- **Self-Dual Fontaine--Laffaille Window & Symmetry**: for an antitone self-dual tuple
$a : \mathrm{Fin}(m + 1) \to \mathbb{Z}$, $h_k + h_{m - k} = m$, $h_k \in [a_m, a_0 + m]$ with
$a_m = -a_0$, $\mathrm{flWeightWidth}\,a = 2 a_0 + m$, and
`IsInFontaineLaffailleRange p a ↔ 2 * a 0 + m ≤ p - 2`. -/
theorem selfDual_flWindow_and_symmetry (p : ℕ) {m : ℕ} {a : Fin (m + 1) → ℤ} (hant : Antitone a)
    (hsd : IsSelfDualWeightTuple a) :
    (∀ k : Fin (m + 1), localShiftedWeight a k + localShiftedWeight a (Fin.rev k) = (m : ℤ)) ∧
      (∀ k : Fin (m + 1),
        a (Fin.last m) ≤ localShiftedWeight a k ∧ localShiftedWeight a k ≤ a 0 + (m : ℤ)) ∧
      a (Fin.last m) = -a 0 ∧ flWeightWidth a = 2 * a 0 + (m : ℤ) ∧
      (IsInFontaineLaffailleRange p a ↔ 2 * a 0 + (m : ℤ) ≤ (p : ℤ) - 2) := by
  have hlast : a (Fin.last m) = -a 0 := by
    have h0 : a 0 + a (Fin.rev (0 : Fin (m + 1))) = 0 := hsd 0
    rw [show Fin.rev (0 : Fin (m + 1)) = Fin.last m by ext; simp] at h0; omega
  have hwidth : flWeightWidth a = 2 * a 0 + (m : ℤ) := by rw [flWeightWidth_eq_diff, hlast]; ring
  refine ⟨fun k ↦ by have h := localShiftedWeight_add_rev_of_selfDual hsd k; push_cast at h; omega,
    fun k ↦ ⟨(localShiftedWeight_mem_Icc_of_antitone hant k).1,
      (localShiftedWeight_mem_Icc_of_antitone hant k).2.1⟩, hlast, hwidth, ?_⟩
  rw [isInFontaineLaffailleRange_iff_endpoints, hwidth]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hant, h⟩⟩
/-- Uniform integer twisting preserves `flWeightWidth`. -/
@[simp] theorem flWeightWidth_shiftWeightTuple {n : ℕ} (m : ℤ) (a : Fin n → ℤ) :
    flWeightWidth (shiftWeightTuple m a) = flWeightWidth a := by
  cases n with
  | zero => rfl
  | succ r =>
    rw [flWeightWidth_succ, flWeightWidth_succ, localShiftedWeight_shiftWeightTuple,
      localShiftedWeight_shiftWeightTuple]; ring
/-- Uniform integer twisting preserves and reflects `IsInFontaineLaffailleRange`. -/
theorem isInFontaineLaffailleRange_shiftWeightTuple_iff (p : ℕ) {n : ℕ} (m : ℤ) (a : Fin n → ℤ) :
    IsInFontaineLaffailleRange p (shiftWeightTuple m a) ↔ IsInFontaineLaffailleRange p a :=
  ⟨fun ⟨ha, hb⟩ ↦ ⟨fun _ _ h ↦ by have := ha h; simp only [shiftWeightTuple_apply] at this; omega,
      fun i j ↦ by have := hb i j; simp only [localShiftedWeight_shiftWeightTuple] at this; omega⟩,
   fun ⟨ha, hb⟩ ↦ ⟨fun _ _ h ↦ by have := ha h; simp only [shiftWeightTuple_apply]; omega,
      fun i j ↦ by have := hb i j; simp only [localShiftedWeight_shiftWeightTuple]; omega⟩⟩
/-- Dualizing a weight tuple preserves `flWeightWidth`. -/
@[simp] theorem flWeightWidth_dualWeightTuple {n : ℕ} (a : Fin n → ℤ) :
    flWeightWidth (dualWeightTuple a) = flWeightWidth a := by
  cases n with
  | zero => rfl
  | succ r =>
    rw [flWeightWidth_succ, flWeightWidth_succ, localShiftedWeight_dualWeightTuple,
      localShiftedWeight_dualWeightTuple,
      show Fin.rev (0 : Fin (r + 1)) = Fin.last r by ext; simp,
      show Fin.rev (Fin.last r) = (0 : Fin (r + 1)) by ext; simp]; ring
/-- Dualizing a weight tuple preserves and reflects `IsInFontaineLaffailleRange`. -/
theorem isInFontaineLaffailleRange_dualWeightTuple_iff (p : ℕ) {n : ℕ} (a : Fin n → ℤ) :
    IsInFontaineLaffailleRange p (dualWeightTuple a) ↔ IsInFontaineLaffailleRange p a := by
  have hrev_anti : Antitone (dualWeightTuple a) ↔ Antitone a :=
    ⟨fun h _ _ hij ↦ by
      have h1 := h (Fin.rev_le_rev.mpr hij)
      simp only [dualWeightTuple_apply, Fin.rev_rev] at h1; omega,
     fun h _ _ hij ↦ by
      have h1 := h (Fin.rev_le_rev.mpr hij); simp only [dualWeightTuple_apply]; omega⟩
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨hrev_anti.mp ha, fun i j ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ⟨hrev_anti.mpr ha, fun i j ↦ ?_⟩⟩
  · have h := hb (Fin.rev j) (Fin.rev i)
    simp only [localShiftedWeight_dualWeightTuple, Fin.rev_rev] at h; omega
  · have h := hb (Fin.rev j) (Fin.rev i)
    simp only [localShiftedWeight_dualWeightTuple]; omega
/-- **CM Fontaine--Laffaille Regularity and Conjugate Width Law**: under
`IsCMFontaineLaffailleWeight p a`, every embedding $\tau$ induces a regular Hodge filtration,
satisfies $a_{\bar{\tau}} = a_\tau^\vee$ with identical FL width, and keeps all shifted weights
within length $\le p - 2$. -/
theorem isCMFontaineLaffailleWeight_regular_and_conj_width {E K V : Type*} [Field E]
    [DivisionRing K] [AddCommGroup V] [Module K V] {p n : ℕ} (b : Module.Basis (Fin n) K V)
    {a : (E →+* ℂ) → Fin n → ℤ} (hcm : IsCMFontaineLaffailleWeight p a) (τ : E →+* ℂ) :
    IsRegularHodgeFiltration (basisWeightFiltration b (shiftedHodgeTateWeight a τ)) ∧
      a ((starRingEnd ℂ).comp τ) = dualWeightTuple (a τ) ∧
      flWeightWidth (a ((starRingEnd ℂ).comp τ)) = flWeightWidth (a τ) ∧
      ∀ i j : Fin n, shiftedHodgeTateWeight a τ i - shiftedHodgeTateWeight a τ j ≤ (p : ℤ) - 2 := by
  have hcsd := ((isRegularCAlgebraicWeight_iff_antitone_and_conjSelfDualWeight a).mp hcm.1).2
  have hconj : a ((starRingEnd ℂ).comp τ) = dualWeightTuple (a τ) := funext fun k ↦ by
    have hk := hcsd τ (Fin.rev k); rw [Fin.rev_rev] at hk; rw [dualWeightTuple_apply]; omega
  refine ⟨isRegularHodgeFiltration_cmShiftedWeight b hcm.1 τ, hconj,
    by rw [hconj, flWeightWidth_dualWeightTuple], fun i j ↦ ?_⟩
  have hfl := (hcm.2 τ).2 i j
  rw [localShiftedWeight_eq_apply, localShiftedWeight_eq_apply] at hfl
  rw [shiftedHodgeTateWeight_apply, shiftedHodgeTateWeight_apply]; exact hfl
/-- **Torsion `FLModule` Window Bridge**: any torsion `FLModule` on $[h_m, h_0]$ for $a$ in
`IsInFontaineLaffailleRange p` has exhaustive, separated, decreasing filtration, bounded strong
divisibility over `Finset.Icc h_m h_0`, and amplitude $\le p - 2$. -/
theorem flModule_filtration_window_and_strongDiv {O₀ : Type u} [CommRing O₀] {p₀ : O₀}
    {σ : O₀ ≃+* O₀} {p m : ℕ} {a : Fin (m + 1) → ℤ} (hfl : IsInFontaineLaffailleRange p a)
    (M : FLModule O₀ p₀ σ (localShiftedWeight a (Fin.last m)) (localShiftedWeight a 0)) :
    Submodule.IsExhaustiveSeparatedDecreasing M.fil ∧
      (⨆ i ∈ Finset.Icc (localShiftedWeight a (Fin.last m)) (localShiftedWeight a 0),
        M.phiRange i) = ⊤ ∧
      localShiftedWeight a 0 - localShiftedWeight a (Fin.last m) ≤ (p : ℤ) - 2 :=
  ⟨M.isExhaustiveSeparatedDecreasing,
    M.iSup_range_phi_Icc_eq_top
      ((strictAnti_localShiftedWeight_of_flRange hfl).antitone (Fin.zero_le (Fin.last m))),
    ((isInFontaineLaffailleRange_iff_endpoints p a).mp hfl).2⟩

end WeightRangeBridge

/-! ### 2. Smooth FL Tangent Dimensions, CHT §2.4.1 Hulls, and Crystalline Comparison -/

section TangentDimensionAndSmoothHulls
/-- Relative smooth Fontaine--Laffaille lifting dimension $f \cdot \frac{n(n - 1)}{2}$ over an
unramified local field of degree $f = [K : \mathbb{Q}_p]$ at rank $n$ (CHT 2008, §2.4.1). -/
@[expose] def flRelativeDim (f n : ℕ) : ℕ := f * (n * (n - 1) / 2)
/-- Framed smooth Fontaine--Laffaille lifting-ring relative dimension
$n^2 + f \cdot \frac{n(n - 1)}{2}$ (CHT 2008, Corollary 2.4.3). -/
@[expose] def flFramedDim (f n : ℕ) : ℕ := n ^ 2 + flRelativeDim f n
/-- At rank $0$, `flRelativeDim f 0 = 0`. -/
@[simp] theorem flRelativeDim_zero_right (f : ℕ) : flRelativeDim f 0 = 0 := by simp [flRelativeDim]
/-- At rank $1$, `flRelativeDim f 1 = 0`. -/
@[simp] theorem flRelativeDim_one_right (f : ℕ) : flRelativeDim f 1 = 0 := by simp [flRelativeDim]
/-- At degree $f = 0$, `flRelativeDim 0 n = 0`. -/
@[simp] theorem flRelativeDim_zero_left (n : ℕ) : flRelativeDim 0 n = 0 := by simp [flRelativeDim]
/-- Exact natural-number divisibility $2 \mid n(n - 1)$. -/
theorem two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
/-- Exact integer divisibility $2 \mid n(n - 1)$ in $\mathbb{Z}$. -/
theorem two_dvd_int_mul_pred (n : ℕ) : (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) := by
  rcases Int.even_or_odd (n : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * ((n : ℤ) - 1), by rw [hk]; ring⟩
  · exact ⟨(n : ℤ) * k, by rw [hk]; ring⟩
/-- Exact doubled identity $2 \cdot \mathrm{flRelativeDim}\,f\,n = f \cdot n(n - 1)$. -/
theorem two_mul_flRelativeDim (f n : ℕ) : 2 * flRelativeDim f n = f * (n * (n - 1)) := by
  rw [flRelativeDim, ← mul_assoc, mul_comm 2 f, mul_assoc,
    Nat.mul_div_cancel' (two_dvd_mul_pred n)]
private lemma two_mul_flRelativeDim_int (f n : ℕ) :
    (2 : ℤ) * (flRelativeDim f n : ℤ) = (f : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by
  have h2nat := two_mul_flRelativeDim f n
  cases n with
  | zero => simp [flRelativeDim]
  | succ m =>
    have hcast : ((2 * flRelativeDim f (m + 1) : ℕ) : ℤ) = ((f * ((m + 1) * m) : ℕ) : ℤ) := by
      exact_mod_cast h2nat
    push_cast at hcast ⊢; linarith
/-- Binomial-coefficient form $\mathrm{flRelativeDim}\,f\,n = f \cdot \binom{n}{2}$. -/
theorem flRelativeDim_eq_choose (f n : ℕ) : flRelativeDim f n = f * n.choose 2 := by
  rw [flRelativeDim, Nat.choose_two_right]
/-- Additivity of `flRelativeDim` across a finite set of unramified local places. -/
theorem sum_flRelativeDim {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    ∑ v ∈ s, flRelativeDim (f v) n = flRelativeDim (∑ v ∈ s, f v) n := by
  simp only [flRelativeDim, Finset.sum_mul]
/-- **Exact Comparison with the Polarized Hodge Midpoint (`FilteredPhiAdmissibility`)**: for any
self-dual weight tuple $a$, `flRelativeDim f n = f * t_H` and `flFramedDim f n = n^2 + f * t_H`.
-/
theorem flRelativeDim_eq_mul_hodgeEndpoint_of_selfDual {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) {a : Fin n → ℤ}
    (hsd : IsSelfDualWeightTuple a) (f : ℕ) :
    (flRelativeDim f n : ℤ) = (f : ℤ) * Submodule.hodgeEndpoint (regularWeightFiltration b a) ∧
      (flFramedDim f n : ℤ) =
        (n : ℤ) ^ 2 + (f : ℤ) * Submodule.hodgeEndpoint (regularWeightFiltration b a) := by
  have hmid := (hodgeEndpoint_regularWeightFiltration_of_selfDual b hsd).1
  have h2int := two_mul_flRelativeDim_int f n
  have hrel : (flRelativeDim f n : ℤ) =
      (f : ℤ) * Submodule.hodgeEndpoint (regularWeightFiltration b a) := by
    have hmul : (2 : ℤ) * ((f : ℤ) * Submodule.hodgeEndpoint (regularWeightFiltration b a)) =
        (f : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by linear_combination (f : ℤ) * hmid
    omega
  exact ⟨hrel, by rw [flFramedDim]; push_cast; rw [hrel]⟩
/-- **Comparison with Self-Polarized Filtered $(\varphi, N)$-Module Endpoints**: for any
self-polarized module $M \simeq M^\vee(1 - \dim D)$, `flRelativeDim f (dim D)` equals both
$f \cdot t_H(M)$ and $f \cdot t_{N, v}(M)$. -/
theorem flRelativeDim_eq_mul_endpoints_of_selfPolarized {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] {M : FilteredPhiNModule p K₀ σ K D}
    {hp : (p : K₀) ≠ 0}
    (e : FilteredPhiNIso M
      (tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ))))
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) (f : ℕ) :
    (flRelativeDim f (Module.finrank K₀ D) : ℤ) = (f : ℤ) * M.hodgeEndpoint ∧
      (flRelativeDim f (Module.finrank K₀ D) : ℤ) = (f : ℤ) * M.newtonEndpoint v := by
  have hsumH := hodgeEndpoint_add_of_polarizationIso e
  have hsumN := newtonEndpoint_add_of_polarizationIso e hv
  set n := Module.finrank K₀ D
  have h2int := two_mul_flRelativeDim_int f n
  have hH2 : (2 : ℤ) * ((f : ℤ) * M.hodgeEndpoint) = (f : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by
    linear_combination (f : ℤ) * hsumH
  have hN2 : (2 : ℤ) * ((f : ℤ) * M.newtonEndpoint v) = (f : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by
    linear_combination (f : ℤ) * hsumN
  exact ⟨by omega, by omega⟩
/-- Exact identity between `NumberTheory.FontaineLaffaille.parabolicEndSubmodule` and
`GaloisDeformation.endFilZeroSubmodule` for every filtered vector space. -/
theorem parabolicEndSubmodule_eq_endFilZeroSubmodule {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (F : ℤ → Submodule k V) :
    parabolicEndSubmodule F = endFilZeroSubmodule F := by
  ext α; rw [mem_parabolicEndSubmodule_iff, mem_endFilZeroSubmodule_iff]
  exact forall_congr' fun _ ↦ Submodule.map_le_iff_le_comap
/-- Regular parabolic quotient dimension for `regularWeightFiltration b a` in the
Fontaine--Laffaille range: $\dim_k (\mathrm{End}_k(V) / \mathrm{Fil}^0\mathrm{End}_k(V)) =
n(n - 1)/2$. -/
theorem finrank_quotient_parabolic_regularWeightFiltration_of_flRange {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {p n : ℕ} (b : Module.Basis (Fin n) k V) {a : Fin n → ℤ}
    (hfl : IsInFontaineLaffailleRange p a) :
    Module.finrank k (Module.End k V ⧸ parabolicEndSubmodule (regularWeightFiltration b a)) =
      n * (n - 1) / 2 := by
  have h : Module.finrank k (Module.End k V ⧸ parabolicEndSubmodule (regularWeightFiltration b a)) =
      Fintype.card (Fin n) * (Fintype.card (Fin n) - 1) / 2 :=
    finrank_quotient_parabolic_distinct_weights
      (isAdaptedZBasis_basisWeightFiltration b (localShiftedWeight a))
      (injective_localShiftedWeight_of_flRange hfl)
  simpa only [Fintype.card_fin] using h
/-- **Fontaine--Laffaille Extension Dimension Formula in the Regular FL Range** (CHT 2008,
Lemma 2.4.3): $\dim_k \mathrm{Ext}^1_{\mathcal{MF}}(C) = \dim_k \mathrm{End}_{\mathcal{MF}}(C) +
f \cdot n(n - 1)/2$. -/
theorem finrank_extOne_of_flRange {k : Type u} [Field k] {f p n : ℕ} (C : ModPFLExtComplex k f)
    (b : ∀ τ : Fin f, Module.Basis (Fin n) k (C.space τ)) (a : Fin f → Fin n → ℤ)
    (hfl : ∀ τ : Fin f, IsInFontaineLaffailleRange p (a τ))
    (hfil : ∀ τ : Fin f, C.fil τ = regularWeightFiltration (b τ) (a τ)) :
    Module.finrank k C.extOneSpace = Module.finrank k C.endSubmodule + flRelativeDim f n :=
  C.finrank_extOne_regular (Fintype.card_fin n) b (fun τ ↦ localShiftedWeight (a τ))
    (fun τ ↦ injective_localShiftedWeight_of_flRange (hfl τ))
    (fun τ ↦ (hfil τ).symm ▸ isAdaptedZBasis_basisWeightFiltration (b τ) (localShiftedWeight (a τ)))
/-- **Framed, Polarized, and Scalar-Centralizer FL Tangent Dimension Formulas** (CHT §2.4.1):
framed dimension equals `flFramedDim f n`, trivial centralizer gives `flRelativeDim f n`, and
scalar centralizer gives `1 + flRelativeDim f n`. -/
theorem finrank_framed_flExt_of_flRange {k : Type u} [Field k] {f p n : ℕ}
    (C : ModPFLExtComplex k f) (b : ∀ τ : Fin f, Module.Basis (Fin n) k (C.space τ))
    (a : Fin f → Fin n → ℤ) (hfl : ∀ τ : Fin f, IsInFontaineLaffailleRange p (a τ))
    (hfil : ∀ τ : Fin f, C.fil τ = regularWeightFiltration (b τ) (a τ)) :
    (Module.finrank k C.endSubmodule ≤ n ^ 2 →
        (n ^ 2 - Module.finrank k C.endSubmodule) + Module.finrank k C.extOneSpace =
          flFramedDim f n) ∧
      (Module.finrank k C.endSubmodule = 0 →
        Module.finrank k C.extOneSpace = flRelativeDim f n) ∧
      (Module.finrank k C.endSubmodule = 1 →
        Module.finrank k C.extOneSpace = 1 + flRelativeDim f n) := by
  have hext := finrank_extOne_of_flRange C b a hfl hfil
  exact ⟨fun _ ↦ by rw [flFramedDim]; omega, fun h0 ↦ by rw [hext, h0, zero_add],
    fun h1 ↦ by rw [hext, h1]⟩
/-- **Regular Crystalline vs. Fontaine--Laffaille Tangent Dimension Comparison**: identifies the
parabolic quotient of a regular FL-range complex $C$ with the Bloch--Kato de Rham quotient of any
rank-$n$, degree-$f$ `CrystallineTangentComplex`, equating unframed and framed dimensions. -/
theorem fl_vs_crystalline_tangent_dim_comparison {k : Type u} [Field k] {f p n : ℕ}
    (C : ModPFLExtComplex k f) (b : ∀ τ : Fin f, Module.Basis (Fin n) k (C.space τ))
    (a : Fin f → Fin n → ℤ) (hfl : ∀ τ : Fin f, IsInFontaineLaffailleRange p (a τ))
    (hfil : ∀ τ : Fin f, C.fil τ = regularWeightFiltration (b τ) (a τ))
    {H0 Dcris HdRMod H1f : Type*} [AddCommGroup H0] [Module k H0] [FiniteDimensional k H0]
    [AddCommGroup Dcris] [Module k Dcris] [FiniteDimensional k Dcris]
    [AddCommGroup HdRMod] [Module k HdRMod] [FiniteDimensional k HdRMod]
    [AddCommGroup H1f] [Module k H1f] [FiniteDimensional k H1f]
    (D : CrystallineTangentComplex k n f H0 Dcris HdRMod H1f) :
    Module.finrank k ((∀ τ : Fin f, C.space τ →ₗ[k] C.space τ) ⧸
        piEndFilZeroSubmodule C.fil) = flRelativeDim f n ∧
      (Module.finrank k C.endSubmodule = Module.finrank k H0 →
        Module.finrank k C.extOneSpace = Module.finrank k H1f) ∧
      (Module.finrank k C.endSubmodule ≤ n ^ 2 → Module.finrank k H0 ≤ n ^ 2 →
        (n ^ 2 - Module.finrank k C.endSubmodule) + Module.finrank k C.extOneSpace =
          (n ^ 2 - Module.finrank k H0) + Module.finrank k H1f ∧
        (n ^ 2 - Module.finrank k C.endSubmodule) + Module.finrank k C.extOneSpace =
          flFramedDim f n) := by
  have hrev_adapt : ∀ τ : Fin f,
      Submodule.IsAdaptedZBasis (C.fil τ) ((b τ).reindex Fin.revPerm)
        (fun k ↦ localShiftedWeight (a τ) (Fin.rev k)) := fun τ i ↦ by
    rw [hfil τ]
    change Submodule.span k ((b τ) '' {s : Fin n | i ≤ localShiftedWeight (a τ) s}) =
      Submodule.span k (((b τ).reindex Fin.revPerm) ''
        {s : Fin n | i ≤ localShiftedWeight (a τ) (Fin.rev s)})
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply, Fin.revPerm_symm,
      Fin.revPerm_apply]
    exact ⟨fun ⟨s, hs, hv⟩ ↦ ⟨Fin.rev s, by simpa only [Fin.rev_rev] using hs,
        by simpa only [Fin.rev_rev] using hv⟩, fun ⟨s, hs, hv⟩ ↦ ⟨Fin.rev s, hs, hv⟩⟩
  have hrev_mono : ∀ τ : Fin f,
      StrictMono (fun k : Fin n ↦ localShiftedWeight (a τ) (Fin.rev k)) := fun τ _ _ hij ↦
    strictAnti_localShiftedWeight_of_flRange (hfl τ) (Fin.rev_lt_rev.mpr hij)
  have hext := finrank_extOne_of_flRange C b a hfl hfil
  refine ⟨finrank_quotient_piEndFilZeroSubmodule_of_strictMono
      (fun τ ↦ (b τ).reindex Fin.revPerm) hrev_adapt hrev_mono,
    fun h0eq ↦ by rw [hext, D.finrank_h1f_eq, h0eq]; rfl, fun hleC hleD ↦ ?_⟩
  have hfrC := (finrank_framed_flExt_of_flRange C b a hfl hfil).1 hleC
  exact ⟨hfrC.trans (D.framed_crystalline_dim_eq hleD).symm, hfrC⟩
/-- **Smooth Framed Closed-Class Fontaine--Laffaille Subfunctor**: any `closedFramedSubfunctor`
isomorphic to `maximalIdealPiFunctor Λ k (flFramedDim f n)` is formally smooth, preserves
surjective pullbacks, satisfies $(H_3)$, and has tangent and cocycle dimension `flFramedDim f n`.
-/
theorem fl_closedFramed_smooth_hull_properties {Λ : Type*} [CommRing Λ] {k : Type u} [Field k]
    [Algebra Λ k] {G : Type u} [Monoid G] {f n : ℕ} (ρ₀ : G →* GL (Fin n) k)
    (P : ∀ (A : ArtinLocalAlg Λ k), (G →* GL (Fin n) A.obj.left) → Prop)
    (hP : IsClosedRepClass ρ₀ P)
    (e : (closedFramedSubfunctor ρ₀ P hP).toFunctor ≅
      maximalIdealPiFunctor Λ k (flFramedDim f n)) :
    IsFormallySmoothFunctor (closedFramedSubfunctor ρ₀ P hP).toFunctor ∧
      PreservesSurjectivePullbacks (closedFramedSubfunctor ρ₀ P hP).toFunctor ∧
      SatisfiesH3 (closedFramedSubfunctor ρ₀ P hP).toFunctor ∧
      Module.finrank k (TangentSpace (closedFramedSubfunctor ρ₀ P hP).toFunctor) =
        flFramedDim f n ∧
      Module.finrank k (closedCocycleTangentSubmodule ρ₀ P hP) = flFramedDim f n := by
  have hdim := (tangentLinearEquiv e).finrank_eq.trans
    (finrank_tangent_maximalIdealPiFunctor Λ k (flFramedDim f n))
  exact ⟨IsFormallySmoothFunctor.of_iso
      (isFormallySmooth_maximalIdealPiFunctor Λ k (flFramedDim f n)) e.symm,
    preservesSurjectivePullbacks_closedFramedSubfunctor ρ₀ P hP,
    ⟨Module.Finite.equiv ((tangentLinearEquiv e).trans
      (maximalIdealPiTangentLinearEquiv Λ k (flFramedDim f n))).symm⟩, hdim,
    (closedFramedTangentLinearEquiv ρ₀ P hP).finrank_eq.trans hdim⟩
/-- **Smooth Unframed Closed-Class Fontaine--Laffaille Subfunctor**: under
`HasScalarCentralizer ρ₀`, `closedDeformationSubfunctor ρ₀ P hP` isomorphic to
`maximalIdealPiFunctor Λ k d` is formally smooth, satisfies $(H_1)$--$(H_4)$, and has cohomology
tangent dimension $d$. -/
theorem fl_closedDeformation_schlessinger_and_smooth {Λ : Type*} [CommRing Λ] {k : Type u}
    [Field k] [Algebra Λ k] {G : Type u} [Monoid G] {n d : ℕ} (ρ₀ : G →* GL (Fin n) k)
    (hscal : HasScalarCentralizer ρ₀)
    (P : ∀ (A : ArtinLocalAlg Λ k), (G →* GL (Fin n) A.obj.left) → Prop)
    (hP : IsClosedRepClass ρ₀ P)
    (e : (closedDeformationSubfunctor ρ₀ P hP).toFunctor ≅ maximalIdealPiFunctor Λ k d) :
    IsFormallySmoothFunctor (closedDeformationSubfunctor ρ₀ P hP).toFunctor ∧
      SatisfiesH1 (closedDeformationSubfunctor ρ₀ P hP).toFunctor ∧
      SatisfiesH2 (closedDeformationSubfunctor ρ₀ P hP).toFunctor ∧
      SatisfiesH3 (closedDeformationSubfunctor ρ₀ P hP).toFunctor ∧
      SatisfiesH4 (closedDeformationSubfunctor ρ₀ P hP).toFunctor ∧
      Module.finrank k (closedCohomologyTangentSubmodule ρ₀ P hP) = d := by
  have hdim := (tangentLinearEquiv e).finrank_eq.trans (finrank_tangent_maximalIdealPiFunctor Λ k d)
  exact ⟨IsFormallySmoothFunctor.of_iso (isFormallySmooth_maximalIdealPiFunctor Λ k d) e.symm,
    satisfiesH1_closedDeformationSubfunctor ρ₀ P hP,
    satisfiesH2_closedDeformationSubfunctor ρ₀ P hP,
    ⟨Module.Finite.equiv ((tangentLinearEquiv e).trans
      (maximalIdealPiTangentLinearEquiv Λ k d)).symm⟩,
    satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer ρ₀ P hscal hP,
    (closedDeformationTangentLinearEquiv ρ₀ P hP).finrank_eq.trans hdim⟩
/-- **Smooth Polarized Fontaine--Laffaille Subfunctor (CHT §2.4.1)**: for $r_0 =
\mathrm{chtHomOfPolarized}(\dots)$ with scalar even centralizer ($2 \ne 0$ in $k$), any strong
subfunctor $D \subseteq \mathrm{Def}^{\mathrm{pol}}_{r_0, \chi}$ isomorphic to
`maximalIdealPiFunctor Λ k (flRelativeDim f n)` is formally smooth, satisfies $(H_1)$--$(H_4)$,
and has tangent dimension `flRelativeDim f n`. -/
theorem fl_polarized_subfunctor_schlessinger_and_smooth {Λ : Type*} [CommRing Λ] {k : Type u}
    [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0) {G : Type u} [Group G] {f n : ℕ} [NeZero n]
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν₀ : G →* kˣ) (ε : kˣ)
    (ρ₀ : H →* GL (Fin n) k) (A₀ : GL (Fin n) k)
    (hpol : IsPolarizedMatrixExtension H hH c ν₀ ε ρ₀ A₀) (hscal : HasScalarCentralizer ρ₀)
    (χ : G →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ =
      CHTGroup.multiplier.comp (chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol))]
    (D : Subfunctor (polarizedDeformationFunctor (Λ := Λ)
      (chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol) χ))
    [IsStrongDeformationCondition D]
    (e : D.toFunctor ≅ maximalIdealPiFunctor Λ k (flRelativeDim f n)) :
    IsFormallySmoothFunctor D.toFunctor ∧
      SatisfiesH1 D.toFunctor ∧ SatisfiesH2 D.toFunctor ∧
      SatisfiesH3 D.toFunctor ∧ SatisfiesH4 D.toFunctor ∧
      Module.finrank k (TangentSpace D.toFunctor) = flRelativeDim f n := by
  let r₀ := chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol
  let _ : SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
    satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial χ
      (polarizedCentralizerTrivial_chtHomOfPolarized h2 hH hc ν₀ ε ρ₀ A₀ hpol hscal)
  exact ⟨IsFormallySmoothFunctor.of_iso
      (isFormallySmooth_maximalIdealPiFunctor Λ k (flRelativeDim f n)) e.symm,
    inferInstance, inferInstance,
    ⟨Module.Finite.equiv ((tangentLinearEquiv e).trans
      (maximalIdealPiTangentLinearEquiv Λ k (flRelativeDim f n))).symm⟩, inferInstance,
    (tangentLinearEquiv e).finrank_eq.trans
      (finrank_tangent_maximalIdealPiFunctor Λ k (flRelativeDim f n))⟩
/-- Any multivariate power-series ring `MvPowerSeries (Fin d) O` over an integral domain `O` is
an integral domain. -/
theorem isDomain_mvPowerSeries_fin (O : Type*) [CommRing O] [IsDomain O] (d : ℕ) :
    IsDomain (MvPowerSeries (Fin d) O) :=
  NoZeroDivisors.to_isDomain (MvPowerSeries (Fin d) O)
private theorem powerSeriesHull_domain_dvr_field_aux {O R : Type*} [CommRing O] [IsDomain O]
    [CommRing R] [Algebra O R] {d : ℕ}
    (θ : MvPowerSeries (Fin d) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ : MvPowerSeries (Fin d) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ) :
    let e := powerSeriesSmoothPresentationAlgEquiv θ hθ hsec
    Function.Bijective e ∧ IsDomain R ∧
      (IsDiscreteValuationRing O → IsRegularLocalRing R ∧ ringKrullDim R = (d + 1 : ℕ)) ∧
      (IsField O → IsRegularLocalRing R ∧ ringKrullDim R = (d : ℕ)) := by
  let e := powerSeriesSmoothPresentationAlgEquiv θ hθ hsec
  have _ := isDomain_mvPowerSeries_fin O d
  refine ⟨e.bijective, Function.Injective.isDomain e.symm.toRingHom e.symm.injective,
    fun hDVR ↦ ?_, fun hF ↦ ?_⟩
  · let _ : IsDiscreteValuationRing O := hDVR
    refine ⟨IsRegularLocalRing.of_ringEquiv e.toRingEquiv, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv,
      MvPowerSeries.ringKrullDim_of_isDiscreteValuationRing, Nat.card_fin]; push_cast; rfl
  · let _ : Field O := hF.toField
    refine ⟨IsRegularLocalRing.of_ringEquiv e.toRingEquiv, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv, MvPowerSeries.ringKrullDim_of_field O,
      Nat.card_fin]
/-- **CHT §2.4.1 Smooth Framed Fontaine--Laffaille Power-Series Hull**: any unobstructed
presentation $\mathcal{O}\llbracket X_1, \dots, X_{n^2 + f n(n - 1)/2} \rrbracket
\twoheadrightarrow R$ is an $\mathcal{O}$-algebra isomorphism; $R$ is an integral domain, and
over a DVR (resp. field) a regular local ring of Krull dimension `flFramedDim f n + 1`
(resp. `flFramedDim f n`). -/
theorem fl_powerSeriesHull_isDomain_regular_and_krullDim {O R : Type*} [CommRing O] [IsDomain O]
    [CommRing R] [Algebra O R] {f n : ℕ}
    (θ : MvPowerSeries (Fin (flFramedDim f n)) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O]
        (MvPowerSeries (Fin (flFramedDim f n)) O ⧸ mvPowerSeriesDegIdeal O (flFramedDim f n) m),
        ∀ φ : MvPowerSeries (Fin (flFramedDim f n)) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O (flFramedDim f n) m) φ) :
    let e := powerSeriesSmoothPresentationAlgEquiv θ hθ hsec
    Function.Bijective e ∧ IsDomain R ∧
      (IsDiscreteValuationRing O →
        IsRegularLocalRing R ∧ ringKrullDim R = (flFramedDim f n + 1 : ℕ)) ∧
      (IsField O → IsRegularLocalRing R ∧ ringKrullDim R = (flFramedDim f n : ℕ)) :=
  powerSeriesHull_domain_dvr_field_aux θ hθ hsec
/-- **Unframed / Polarized Smooth Fontaine--Laffaille Power-Series Hull**: domain, regularity, and
DVR Krull-dimension theorem for $R^{\mathrm{FL}} \simeq \mathcal{O}\llbracket X_1, \dots,
X_{f n(n - 1)/2} \rrbracket$. -/
theorem fl_unframed_powerSeriesHull_isDomain_regular_and_krullDim {O R : Type*} [CommRing O]
    [IsDomain O] [CommRing R] [Algebra O R] {f n : ℕ}
    (θ : MvPowerSeries (Fin (flRelativeDim f n)) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O]
        (MvPowerSeries (Fin (flRelativeDim f n)) O ⧸
          mvPowerSeriesDegIdeal O (flRelativeDim f n) m),
        ∀ φ : MvPowerSeries (Fin (flRelativeDim f n)) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O (flRelativeDim f n) m) φ) :
    let e := powerSeriesSmoothPresentationAlgEquiv θ hθ hsec
    Function.Bijective e ∧ IsDomain R ∧
      (IsDiscreteValuationRing O →
        IsRegularLocalRing R ∧ ringKrullDim R = (flRelativeDim f n + 1 : ℕ)) :=
  let h := powerSeriesHull_domain_dvr_field_aux θ hθ hsec
  ⟨h.1, h.2.1, h.2.2.1⟩

end TangentDimensionAndSmoothHulls

/-! ### 3. Smooth Component Uniqueness and Potential Diagonalizability (BLGGT Lemma 1.4.3) -/

section SmoothComponentAndPotDiag
/-- **Unique Irreducible Component of a Smooth Power-Series Hull**: over a domain $O$, any
unobstructed hull $\theta : O\llbracket X_1, \dots, X_d \rrbracket \twoheadrightarrow R$ is a
domain with unique minimal prime $\bot$, so any two $L$-points satisfy `SameIrredComponent` and
`ComponentChain`. -/
theorem sameIrredComponent_of_powerSeriesSmoothPresentation {O R L : Type*} [CommRing O]
    [IsDomain O] [CommRing R] [Algebra O R] [Field L] {d : ℕ}
    (θ : MvPowerSeries (Fin d) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ : MvPowerSeries (Fin d) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ)
    (φ₁ φ₂ : R →+* L) :
    IsDomain R ∧ minimalPrimes R = {⊥} ∧ SameIrredComponent φ₁ φ₂ ∧ ComponentChain φ₁ φ₂ := by
  let e := powerSeriesSmoothPresentationAlgEquiv θ hθ hsec
  have _ := isDomain_mvPowerSeries_fin O d
  have _ : IsDomain R := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hcomp := sameIrredComponent_of_isDomain φ₁ φ₂
  exact ⟨inferInstance, IsDomain.minimalPrimes_eq_singleton_bot R, hcomp,
    Relation.ReflTransGen.single hcomp⟩
/-- **Generic-Fiber Smooth Component Connectedness**: every two $L$-specializations of a universal
lift over an unobstructed smooth $L$-algebra hull lie on the unique irreducible component. -/
theorem sameComponentInClass_of_smoothFLLiftingRing_genericFiber {H : Type*} [Monoid H]
    {L : Type u} [Field L] {R : Type u} [CommRing R] [Algebra L R] {n d : ℕ}
    (θ : MvPowerSeries (Fin d) L →ₐ[L] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[L] (MvPowerSeries (Fin d) L ⧸ mvPowerSeriesDegIdeal L d m),
        ∀ φ : MvPowerSeries (Fin d) L,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal L d m) φ)
    {C : ∀ (S : Type u) [CommRing S] [Algebra L S], (H →* GL (Fin n) S) → Prop}
    (ρ_univ : H →* GL (Fin n) R) (hC : C R ρ_univ) (φ₁ φ₂ : R →ₐ[L] L) :
    SameComponentInClass C
        ((GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ)
        ((GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ) ∧
      ConnectsToLift C
        ((GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ)
        ((GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ) := by
  have hstep : SameComponentInClass C
      ((GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ)
      ((GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ) :=
    ⟨R, inferInstance, inferInstance, ρ_univ, φ₁, φ₂, hC,
      (sameIrredComponent_of_powerSeriesSmoothPresentation θ hθ hsec
        φ₁.toRingHom φ₂.toRingHom).2.2.1, rfl, rfl⟩
  exact ⟨hstep, Relation.ReflTransGen.single hstep⟩
private theorem injective_algebraMap_of_powerSeriesEquiv {O R : Type*} [CommRing O] [CommRing R]
    [Algebra O R] {d : ℕ} (e : MvPowerSeries (Fin d) O ≃ₐ[O] R) :
    Function.Injective (algebraMap O R) := fun a b hab ↦ by
  have heq : (MvPowerSeries.C a : MvPowerSeries (Fin d) O) = MvPowerSeries.C b :=
    e.injective ((e.commutes a).trans (hab.trans (e.commutes b).symm))
  have hc := congrArg (MvPowerSeries.constantCoeff (σ := Fin d) (R := O)) heq
  rwa [MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_C] at hc
private theorem exists_genericFiber_domain_lifting_pair {O : Type*} [CommRing O] [IsDomain O]
    {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {R : Type u} [CommRing R]
    [Algebra O R] {d : ℕ} (e : MvPowerSeries (Fin d) O ≃ₐ[O] R) (φ₁ φ₂ : R →ₐ[O] L) :
    ∃ (RL : Type u) (_ : CommRing RL) (_ : IsDomain RL) (_ : Algebra L RL)
      (ι : R →+* RL) (ψ₁ ψ₂ : RL →ₐ[L] L),
      (∀ a : O, algebraMap L RL (algebraMap O L a) = ι (algebraMap O R a)) ∧
      ψ₁.toRingHom.comp ι = φ₁.toRingHom ∧ ψ₂.toRingHom.comp ι = φ₂.toRingHom := by
  have _ := isDomain_mvPowerSeries_fin O d
  have _ : IsDomain R := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hinjO := injective_algebraMap_of_powerSeriesEquiv e
  let S : Submonoid R := Algebra.algebraMapSubmonoid R (nonZeroDivisors O)
  have hSle : S ≤ nonZeroDivisors R := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp ha (hinjO (h0.trans (map_zero (algebraMap O R)).symm))
  let RL := Localization S
  have hdomRL : IsDomain RL := IsLocalization.isDomain_localization hSle
  let ι : R →+* RL := algebraMap R RL
  have hmapUnit : ∀ a : nonZeroDivisors O, IsUnit (ι.comp (algebraMap O R) a.1) := fun a ↦
    IsLocalization.map_units (M := S) RL ⟨algebraMap O R a.1, ⟨a.1, a.2, rfl⟩⟩
  let _ : Algebra L RL := (IsLocalization.lift hmapUnit).toAlgebra
  have htoRL : ∀ u : O, algebraMap L RL (algebraMap O L u) = ι (algebraMap O R u) :=
    IsLocalization.lift_eq hmapUnit
  have hlift : ∀ φ : R →ₐ[O] L, ∃ ψ : RL →ₐ[L] L, ψ.toRingHom.comp ι = φ.toRingHom := fun φ ↦ by
    have hunitφ : ∀ s : S, IsUnit (φ.toRingHom s.1) := by
      rintro ⟨_, ⟨a, ha, rfl⟩⟩
      change IsUnit (φ (algebraMap O R a)); rw [φ.commutes a]
      exact IsUnit.mk0 _ fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp ha
        (IsFractionRing.injective O L (h0.trans (map_zero (algebraMap O L)).symm))
    let ψr : RL →+* L := IsLocalization.lift hunitφ
    have hcomm : ∀ c : L, ψr (algebraMap L RL c) = c := fun c ↦ by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors O) c
      have hmul : ψr (algebraMap L RL (c * algebraMap O L s.1)) =
          ψr (algebraMap L RL c) * ψr (algebraMap L RL (algebraMap O L s.1)) := by
        rw [map_mul, map_mul]
      have hLHS : ψr (algebraMap L RL (c * algebraMap O L s.1)) = algebraMap O L a := by
        rw [hs, htoRL a]; exact (IsLocalization.lift_eq hunitφ _).trans (φ.commutes a)
      have hRHS : ψr (algebraMap L RL (algebraMap O L s.1)) = algebraMap O L s.1 := by
        rw [htoRL s.1]; exact (IsLocalization.lift_eq hunitφ _).trans (φ.commutes s.1)
      have hs0 : algebraMap O L s.1 ≠ 0 := fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp s.2
        (IsFractionRing.injective O L (h0.trans (map_zero (algebraMap O L)).symm))
      rw [hLHS, hRHS] at hmul; exact mul_right_cancel₀ hs0 (hmul.symm.trans hs.symm)
    exact ⟨{ ψr with commutes' := hcomm }, RingHom.ext fun x ↦ IsLocalization.lift_eq hunitφ x⟩
  obtain ⟨ψ₁, hψ₁⟩ := hlift φ₁; obtain ⟨ψ₂, hψ₂⟩ := hlift φ₂
  exact ⟨RL, inferInstance, hdomRL, inferInstance, ι, ψ₁, ψ₂, htoRL, hψ₁, hψ₂⟩
/-- **Integral-to-Generic-Fiber Component Connectedness for Smooth FL Lifting Rings**: any two
$O$-algebra specializations of a universal lift on $O\llbracket X_1, \dots, X_{n^2 + f n(n - 1)/2}
\rrbracket \twoheadrightarrow R$ whose domain $L$-algebra base changes belong to a lifting-ring
class `C` connect in one step over $R[S^{-1}]$ inside `C`. -/
theorem connectsToLift_of_smoothFLLiftingRing_integral {O : Type*} [CommRing O] [IsDomain O]
    {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {R : Type u} [CommRing R]
    [Algebra O R] {H : Type*} [Monoid H] {f n : ℕ}
    (θ : MvPowerSeries (Fin (flFramedDim f n)) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O]
        (MvPowerSeries (Fin (flFramedDim f n)) O ⧸ mvPowerSeriesDegIdeal O (flFramedDim f n) m),
        ∀ φ : MvPowerSeries (Fin (flFramedDim f n)) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O (flFramedDim f n) m) φ)
    {C : ∀ (S : Type u) [CommRing S] [Algebra L S], (H →* GL (Fin n) S) → Prop}
    (ρ_univ : H →* GL (Fin n) R)
    (hC : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra L S] (ι : R →+* S),
      (∀ a : O, algebraMap L S (algebraMap O L a) = ι (algebraMap O R a)) →
      C S ((GeneralLinearGroup.map ι).comp ρ_univ))
    (φ₁ φ₂ : R →ₐ[O] L) :
    SameComponentInClass C
        ((GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ)
        ((GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ) ∧
      ConnectsToLift C
        ((GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ)
        ((GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ) := by
  obtain ⟨RL, _, _, _, ι, ψ₁, ψ₂, htoRL, hψ₁, hψ₂⟩ := exists_genericFiber_domain_lifting_pair
    (L := L) (powerSeriesSmoothPresentationAlgEquiv θ hθ hsec) φ₁ φ₂
  have hmap : ∀ (ψ : RL →ₐ[L] L) (φ : R →ₐ[O] L), ψ.toRingHom.comp ι = φ.toRingHom →
      (GeneralLinearGroup.map ψ.toRingHom).comp ((GeneralLinearGroup.map ι).comp ρ_univ) =
        (GeneralLinearGroup.map φ.toRingHom).comp ρ_univ := fun ψ φ hcomp ↦ by
    ext g i j; exact DFunLike.congr_fun hcomp ((ρ_univ g : Matrix (Fin n) (Fin n) R) i j)
  have hstep : SameComponentInClass C
      ((GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ)
      ((GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ) :=
    ⟨RL, inferInstance, inferInstance, (GeneralLinearGroup.map ι).comp ρ_univ, ψ₁, ψ₂,
      hC RL ι htoRL, sameIrredComponent_of_isDomain ψ₁.toRingHom ψ₂.toRingHom,
      hmap ψ₁ φ₁ hψ₁, hmap ψ₂ φ₂ hψ₂⟩
  exact ⟨hstep, Relation.ReflTransGen.single hstep⟩
/-- **CHT §2.4.1 / BLGGT Lemma 1.4.3 (Automatic Potential Diagonalizability of FL Lifts)**:
whenever an unobstructed smooth FL lifting ring $O\llbracket X_1, \dots, X_{n^2 + f n(n - 1)/2}
\rrbracket \xrightarrow{\sim} R$ carrying $\rho_{\mathrm{univ}}$ in a restriction-stable
crystalline / Fontaine--Laffaille lifting-ring class `(C₀, C)` admits *any* diagonal (or
potentially diagonalizable in `C`) $L$-specialization, *every* specialization connects to it in
`C₀` and is `IsPotentiallyDiagonalizable C`. -/
theorem isPotentiallyDiagonalizable_of_smoothFLLiftingRing {O : Type*} [CommRing O] [IsDomain O]
    {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {R : Type u} [CommRing R]
    [Algebra O R] {H : Type*} [Group H] {f n : ℕ}
    (θ : MvPowerSeries (Fin (flFramedDim f n)) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O]
        (MvPowerSeries (Fin (flFramedDim f n)) O ⧸ mvPowerSeriesDegIdeal O (flFramedDim f n) m),
        ∀ φ : MvPowerSeries (Fin (flFramedDim f n)) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O (flFramedDim f n) m) φ)
    {C₀ : ∀ (S : Type u) [CommRing S] [Algebra L S], (H →* GL (Fin n) S) → Prop}
    {C : ∀ (H' : Subgroup H) (S : Type u) [CommRing S] [Algebra L S],
      (H' →* GL (Fin n) S) → Prop}
    (ρ_univ : H →* GL (Fin n) R)
    (hC₀ : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra L S] (ι : R →+* S),
      (∀ a : O, algebraMap L S (algebraMap O L a) = ι (algebraMap O R a)) →
      C₀ S ((GeneralLinearGroup.map ι).comp ρ_univ))
    (hres : ∀ (H' : Subgroup H) [H'.FiniteIndex] (S : Type u) [CommRing S] [Algebra L S]
      (τ : H →* GL (Fin n) S), C₀ S τ → C H' S (τ.comp H'.subtype))
    (φ φ_diag : R →ₐ[O] L)
    (hdiag : (∃ χ : Fin n → (H →* Lˣ),
        (GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ = diagCharGL χ) ∨
      IsPotentiallyDiagonalizable C ((GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ)) :
    ConnectsToLift C₀
        ((GeneralLinearGroup.map φ.toRingHom).comp ρ_univ)
        ((GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ) ∧
      IsPotentiallyDiagonalizable C ((GeneralLinearGroup.map φ.toRingHom).comp ρ_univ) := by
  have hconn := (connectsToLift_of_smoothFLLiftingRing_integral θ hθ hsec ρ_univ hC₀ φ φ_diag).2
  have hφ : C₀ L ((GeneralLinearGroup.map φ.toRingHom).comp ρ_univ) :=
    hC₀ L φ.toRingHom fun a ↦ (φ.commutes a).symm
  have hφd : C₀ L ((GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ) :=
    hC₀ L φ_diag.toRingHom fun a ↦ (φ_diag.commutes a).symm
  have hpotd : IsPotentiallyDiagonalizable C
      ((GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ) :=
    hdiag.elim (fun ⟨χ, hχ⟩ ↦ hχ.symm ▸
      isPotentiallyDiagonalizable_diagCharGL χ (hres ⊤ L _ (hχ ▸ hφd))) id
  exact ⟨hconn, hpotd.of_connectsToLift hres hφ hconn⟩
/-- **Polarized Smooth FL Component Uniqueness and Potential Polarized Diagonalizability**:
over an unobstructed smooth polarized lifting ring carrying $r_{\mathrm{univ}}$ with even
subgroup $H$ and multiplier $\mu_O$, any two specializations connect in `fixedMultPolarizedClass`
with identical polarization sign, and existence of a `diagPolarizedCHTHom` specialization implies
both `IsPotentiallyPolarizedDiagonalizable` and even-restriction
`IsPotentiallyDiagonalizable (evenPolarizedSubgroupClass H μL)`. -/
theorem connectsToPolarizedLift_and_potDiag_of_smoothFLPolarizedRing {O : Type*} [CommRing O]
    [IsDomain O] {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {R : Type u}
    [CommRing R] [Algebra O R] {G : Type*} [Group G] {n d : ℕ}
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (μO : G →* Oˣ)
    (θ : MvPowerSeries (Fin d) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ : MvPowerSeries (Fin d) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ)
    (r_univ : G →* CHTGroup (Fin n) R) (heven : IsCHTExtension H r_univ)
    (hmult : ∀ g : G,
      CHTGroup.multiplier (r_univ g) = Units.map (algebraMap O R).toMonoidHom (μO g))
    (φ₁ φ₂ : R →ₐ[O] L) :
    let μL : G →* Lˣ := (Units.map (algebraMap O L).toMonoidHom).comp μO
    let r₁ := (CHTGroup.map φ₁.toRingHom).comp r_univ
    let r₂ := (CHTGroup.map φ₂.toRingHom).comp r_univ
    ConnectsToPolarizedLift (fixedMultPolarizedClass H μL) r₁ r₂ ∧
      chtSign c ν r₁ = chtSign c ν r₂ ∧
      (∀ (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ : Fin n → (H →* Lˣ))
        (hpair : IsPairedDiagChars H hH c ν ε π s χ),
        r₂ = diagPolarizedCHTHom hH hc ν ε π s χ hpair →
          IsPotentiallyPolarizedDiagonalizable H hH hc ν r₁ ∧
          IsPotentiallyDiagonalizable (evenPolarizedSubgroupClass H μL)
            (restrictEvenGLHom r₁ fun σ ↦
              ((isCHTExtension_iff hH hc r₁).mp
                (show evenSubgroup r₁ = H from by
                  ext γ; rw [mem_evenSubgroup_iff, MonoidHom.comp_apply, CHTGroup.map_parity]
                  exact (mem_evenSubgroup_iff (r₀ := r_univ)).symm.trans
                    (by rw [show evenSubgroup r_univ = H from heven]))).1 σ.1 σ.2)) := by
  intro μL r₁ r₂
  obtain ⟨RL, _, _, _, ι, ψ₁, ψ₂, htoRL, hψ₁, hψ₂⟩ := exists_genericFiber_domain_lifting_pair
    (L := L) (powerSeriesSmoothPresentationAlgEquiv θ hθ hsec) φ₁ φ₂
  let rRL : G →* CHTGroup (Fin n) RL := (CHTGroup.map ι).comp r_univ
  have hevRL : IsCHTExtension H rRL := by
    change evenSubgroup rRL = H; ext γ
    rw [mem_evenSubgroup_iff, MonoidHom.comp_apply, CHTGroup.map_parity]
    exact (mem_evenSubgroup_iff (r₀ := r_univ)).symm.trans
      (by rw [show evenSubgroup r_univ = H from heven])
  have hmultRL : ∀ g : G, CHTGroup.multiplier (rRL g) =
      Units.map (algebraMap L RL).toMonoidHom (μL g) := fun g ↦ Units.ext <| by
    rw [MonoidHom.comp_apply, CHTGroup.multiplier_map, hmult g]; exact (htoRL (μO g : O)).symm
  have hspec : ∀ (ψ : RL →ₐ[L] L) (φ : R →ₐ[O] L), ψ.toRingHom.comp ι = φ.toRingHom →
      (CHTGroup.map ψ.toRingHom).comp rRL = (CHTGroup.map φ.toRingHom).comp r_univ :=
    fun ψ φ hcomp ↦ MonoidHom.ext fun g ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
        ← MonoidHom.comp_apply (CHTGroup.map ψ.toRingHom), ← CHTGroup.map_comp, hcomp]
  have hstep : SameComponentPolarizedInClass (fixedMultPolarizedClass H μL) r₁ r₂ :=
    ⟨RL, inferInstance, inferInstance, rRL, ψ₁, ψ₂, ⟨hevRL, hmultRL⟩,
      sameIrredComponent_of_isDomain ψ₁.toRingHom ψ₂.toRingHom,
      hspec ψ₁ φ₁ hψ₁, hspec ψ₂ φ₂ hψ₂⟩
  have hconn := Relation.ReflTransGen.single hstep
  have hend := fixedMultPolarizedClass_endpoints hstep
  have hsign : chtSign c ν r₁ = chtSign c ν r₂ := by
    change CHTGroup.multiplier (r₁ c) * (ν c)⁻¹ = CHTGroup.multiplier (r₂ c) * (ν c)⁻¹
    rw [show CHTGroup.multiplier (r₁ c) = μL c from DFunLike.congr_fun hend.2.2.1 c,
      show CHTGroup.multiplier (r₂ c) = μL c from DFunLike.congr_fun hend.2.2.2 c]
  refine ⟨hconn, hsign, fun ε π s χ hpair hr₂ ↦ ?_⟩
  have hpot₁ := (changeOfWeight_connectsToPolarizedLift_trans hH hc ν μL hconn
    Relation.ReflTransGen.refl hend.2.2.2 hend.2.2.2).2.2
    (hr₂ ▸ isPotentiallyPolarizedDiagonalizable_diagPolarizedCHTHom hH hc ν ε π s χ hpair)
  exact ⟨hpot₁, hend.2.2.1 ▸ hpot₁.to_even_isPotentiallyDiagonalizable hH hc hend.1⟩

end SmoothComponentAndPotDiag

/-! ### 4. Polarized Fontaine--Laffaille Duality ($D^\vee(1 - n)$) and Twist Stability -/

section DualityAndTwistStability
/-- Polarized dual Hodge filtration $\mathrm{Fil}^i(V^\vee(1 - n)) = (\mathrm{Fil}^{n - i} V)^\perp
= \mathrm{shiftZFiltration}\,(\mathrm{dualZFiltration}\,F)\,(1 - n)$. -/
@[expose] def polarizedDualZFiltration {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) (n : ℕ) : ℤ → Submodule K (Module.Dual K V) :=
  shiftZFiltration (dualZFiltration F) (1 - (n : ℤ))
private lemma shiftZFiltration_apply_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) (m i : ℤ) : shiftZFiltration F m i = F (i + m) := rfl
/-- Shifting a filtration uniformly by $m \in \mathbb{Z}$ leaves `parabolicEndSubmodule`
unchanged. -/
@[simp] theorem parabolicEndSubmodule_shiftZFiltration {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (F : ℤ → Submodule k V) (m : ℤ) :
    parabolicEndSubmodule (shiftZFiltration F m) = parabolicEndSubmodule F := by
  ext α; rw [mem_parabolicEndSubmodule_iff, mem_parabolicEndSubmodule_iff]
  exact ⟨fun h i ↦ by have hi := h (i - m); rwa [shiftZFiltration_apply_eq, sub_add_cancel] at hi,
    fun h i ↦ by rw [shiftZFiltration_apply_eq]; exact h (i + m)⟩
/-- Shifting a filtration uniformly by $m \in \mathbb{Z}$ preserves and reflects regularity. -/
theorem isRegularHodgeFiltration_shiftZFiltration_iff {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite I] {F : ℤ → Submodule K V} {b : Module.Basis I K V} {w : I → ℤ}
    (hB : Submodule.IsAdaptedZBasis F b w) (m : ℤ) :
    IsRegularHodgeFiltration (shiftZFiltration F m) ↔ IsRegularHodgeFiltration F := by
  let _ := Fintype.ofFinite I
  rw [isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis
      (isAdaptedZBasis_shiftZFiltration hB m),
    isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis hB]
  exact ⟨fun h _ _ hst ↦ h (by dsimp only; omega), fun h _ _ hst ↦ h (by dsimp only at hst; omega)⟩
/-- Exact filtration identity for the polarized dual of `regularWeightFiltration b a`:
`polarizedDualZFiltration (regularWeightFiltration b a) n` equals
`regularWeightFiltration (b.dualBasis.reindex Fin.revPerm) (dualWeightTuple a)`. -/
theorem polarizedDualZFiltration_regularWeightFiltration {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (a : Fin n → ℤ) :
    polarizedDualZFiltration (regularWeightFiltration b a) n =
      regularWeightFiltration (b.dualBasis.reindex Fin.revPerm) (dualWeightTuple a) := by
  have hB : Submodule.IsAdaptedZBasis (polarizedDualZFiltration (regularWeightFiltration b a) n)
      b.dualBasis (fun s ↦ -localShiftedWeight a s - (1 - (n : ℤ))) :=
    isAdaptedZBasis_shiftZFiltration
      (isAdaptedZBasis_dualZFiltration
        (isAdaptedZBasis_basisWeightFiltration b (localShiftedWeight a))) (1 - (n : ℤ))
  funext i; rw [hB i]
  change Submodule.span K (b.dualBasis ''
      {s : Fin n | i ≤ -localShiftedWeight a s - (1 - (n : ℤ))}) =
    Submodule.span K ((b.dualBasis.reindex Fin.revPerm) ''
      {k : Fin n | i ≤ localShiftedWeight (dualWeightTuple a) k})
  congr 1; ext ψ
  simp only [Set.mem_image, Set.mem_ofPred_eq, Module.Basis.reindex_apply, Fin.revPerm_symm,
    Fin.revPerm_apply]
  refine ⟨fun ⟨s, hs, hψ⟩ ↦ ⟨Fin.rev s, ?_, by simpa only [Fin.rev_rev] using hψ⟩,
    fun ⟨k, hk, hψ⟩ ↦ ⟨Fin.rev k, ?_, hψ⟩⟩
  · rw [localShiftedWeight_dualWeightTuple, Fin.rev_rev]; omega
  · rw [localShiftedWeight_dualWeightTuple] at hk; omega
/-- Polarized dualization preserves regularity of any finite adapted filtration. -/
theorem isRegularHodgeFiltration_polarizedDualZFiltration_iff {K V I : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Finite I] {F : ℤ → Submodule K V}
    {b : Module.Basis I K V} {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w) (n : ℕ) :
    IsRegularHodgeFiltration (polarizedDualZFiltration F n) ↔ IsRegularHodgeFiltration F := by
  classical
  let _ := Fintype.ofFinite I
  have hdual : Submodule.IsAdaptedZBasis (polarizedDualZFiltration F n) b.dualBasis
      (fun s ↦ -w s - (1 - (n : ℤ))) :=
    isAdaptedZBasis_shiftZFiltration (isAdaptedZBasis_dualZFiltration hB) (1 - (n : ℤ))
  rw [isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis hdual,
    isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis hB]
  exact ⟨fun h _ _ hst ↦ h (by dsimp only; omega), fun h _ _ hst ↦ h (by dsimp only at hst; omega)⟩
/-- Endomorphism-algebra transpose equivalence $\mathrm{End}_k(V) \simeq_k \mathrm{End}_k(V^\vee)$
induced by `Module.Dual.transpose` on a finite-dimensional space with basis `b`. -/
@[expose] def dualEndLinearEquiv {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype I] [DecidableEq I] (b : Module.Basis I k V) :
    Module.End k V ≃ₗ[k] Module.End k (Module.Dual k V) where
  toFun α := Module.Dual.transpose (R := k) α
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  invFun β :=
    (LinearMap.toMatrix b b).symm ((LinearMap.toMatrix b.dualBasis b.dualBasis β).transpose)
  left_inv α := (LinearMap.toMatrix b b).injective <| by
    rw [LinearEquiv.apply_symm_apply, LinearMap.toMatrix_transpose, Matrix.transpose_transpose]
  right_inv β := (LinearMap.toMatrix b.dualBasis b.dualBasis).injective <| by
    rw [LinearMap.toMatrix_transpose, LinearEquiv.apply_symm_apply, Matrix.transpose_transpose]
/-- Canonical $k$-linear equivalence `parabolicEndSubmodule F ≃ₗ[k]
parabolicEndSubmodule (polarizedDualZFiltration F n)` induced by `Module.Dual.transpose`. -/
@[expose] def parabolicDualMapEquiv {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype I] [DecidableEq I] {F : ℤ → Submodule k V} {b : Module.Basis I k V} {w : I → ℤ}
    (hB : Submodule.IsAdaptedZBasis F b w) (n : ℕ) :
    parabolicEndSubmodule F ≃ₗ[k] parabolicEndSubmodule (polarizedDualZFiltration F n) := by
  have hmem : ∀ α : Module.End k V,
      α ∈ parabolicEndSubmodule F ↔
        dualEndLinearEquiv b α ∈ parabolicEndSubmodule (polarizedDualZFiltration F n) := fun α ↦ by
    rw [polarizedDualZFiltration, parabolicEndSubmodule_shiftZFiltration,
      mem_parabolicEndSubmodule_iff_toMatrix hB,
      mem_parabolicEndSubmodule_iff_toMatrix (isAdaptedZBasis_dualZFiltration hB)]
    change (∀ t s : I, w t < w s → LinearMap.toMatrix b b α t s = 0) ↔
      ∀ t s : I, -w t < -w s →
        LinearMap.toMatrix b.dualBasis b.dualBasis (Module.Dual.transpose (R := k) α) t s = 0
    simp_rw [LinearMap.toMatrix_transpose, Matrix.transpose_apply]
    exact ⟨fun h t s _ ↦ h s t (by omega), fun h t s _ ↦ h s t (by omega)⟩
  have hmap : (parabolicEndSubmodule F).map (dualEndLinearEquiv b).toLinearMap =
      parabolicEndSubmodule (polarizedDualZFiltration F n) := by
    ext β; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨α, hα, hβ⟩ ↦ hβ ▸ (hmem α).mp hα, fun hβ ↦
      ⟨(dualEndLinearEquiv b).symm β, (hmem _).mpr (by simpa using hβ),
        (dualEndLinearEquiv b).apply_symm_apply β⟩⟩
  exact ((dualEndLinearEquiv b).submoduleMap (parabolicEndSubmodule F)).trans
    (LinearEquiv.ofEq _ _ hmap)
private lemma comap_linearEquiv_eq_map_symm {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : W ≃ₗ[K] V) (T : Submodule K V) :
    T.comap e.toLinearMap = T.map e.symm.toLinearMap := by
  ext x; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy⟩
/-- **Polarized Dual Parabolic Quotient Dimension Invariance**: for any regular adapted basis
$(b, w)$ of rank $n$, `polarizedDualZFiltration F n` preserves the parabolic endomorphism
dimension $n(n + 1)/2$, has complementary dimension $n(n - 1)/2$, and for any model
$e_W : W \simeq_k V^\vee$ has parabolic quotient dimension $n(n - 1)/2$. -/
theorem finrank_quotient_parabolic_polarizedDual_eq {k V I : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Fintype I] {F : ℤ → Submodule k V} {b : Module.Basis I k V}
    {w : I → ℤ} (hB : Submodule.IsAdaptedZBasis F b w) (hw : Function.Injective w) (n : ℕ) :
    Module.finrank k (parabolicEndSubmodule (polarizedDualZFiltration F n)) =
        Module.finrank k (parabolicEndSubmodule F) ∧
      Module.finrank k (parabolicEndSubmodule (polarizedDualZFiltration F n)) =
        Fintype.card I * (Fintype.card I + 1) / 2 ∧
      ∀ {W : Type*} [AddCommGroup W] [Module k W] (eW : W ≃ₗ[k] Module.Dual k V),
        Module.finrank k (Module.End k W ⧸
            parabolicEndSubmodule (Submodule.pullbackZFiltration eW.toLinearMap
              (polarizedDualZFiltration F n))) =
          Fintype.card I * (Fintype.card I - 1) / 2 := by
  classical
  have hpar := (parabolicDualMapEquiv hB n).finrank_eq.symm
  refine ⟨hpar, hpar.trans (finrank_parabolicEndSubmodule_distinct_weights hB hw), ?_⟩
  intro W _ _ eW
  have hdual : Submodule.IsAdaptedZBasis (polarizedDualZFiltration F n) b.dualBasis
      (fun s ↦ -w s - (1 - (n : ℤ))) :=
    isAdaptedZBasis_shiftZFiltration (isAdaptedZBasis_dualZFiltration hB) (1 - (n : ℤ))
  have hW : Submodule.IsAdaptedZBasis
      (Submodule.pullbackZFiltration eW.toLinearMap (polarizedDualZFiltration F n))
      (b.dualBasis.map eW.symm) (fun s ↦ -w s - (1 - (n : ℤ))) := fun i ↦ by
    rw [Submodule.pullbackZFiltration_apply, hdual i, comap_linearEquiv_eq_map_symm,
      Submodule.map_span, ← Set.image_comp]; rfl
  exact finrank_quotient_parabolic_distinct_weights hW (fun _ _ hst ↦ hw (by omega))
/-- **Twisted Mod-$p$ Fontaine--Laffaille Extension Complex**: shifts every embedding filtration
`C.fil τ` uniformly by $m \in \mathbb{Z}$ with the same Frobenius conjugation map. -/
@[expose] def twistModPFLExtComplex {k : Type u} [Field k] {f : ℕ} (C : ModPFLExtComplex k f)
    (m : ℤ) : ModPFLExtComplex k f where
  space := C.space
  fil τ := shiftZFiltration (C.fil τ) m
  frobeniusEndMap :=
    C.frobeniusEndMap.comp (LinearMap.pi fun τ ↦
      (LinearEquiv.ofEq _ _ (parabolicEndSubmodule_shiftZFiltration (C.fil τ) m)).toLinearMap.comp
        (LinearMap.proj τ))
/-- Uniform weight twisting preserves both $\dim_k \mathrm{End}_{\mathcal{MF}}$ and
$\dim_k \mathrm{Ext}^1_{\mathcal{MF}}$ of any mod-$p$ Fontaine--Laffaille extension complex. -/
theorem finrank_twistModPFLExtComplex {k : Type u} [Field k] {f : ℕ} (C : ModPFLExtComplex k f)
    (m : ℤ) :
    Module.finrank k (twistModPFLExtComplex C m).endSubmodule = Module.finrank k C.endSubmodule ∧
      Module.finrank k (twistModPFLExtComplex C m).extOneSpace =
        Module.finrank k C.extOneSpace := by
  let ePar : (∀ τ : Fin f, parabolicEndSubmodule ((twistModPFLExtComplex C m).fil τ)) ≃ₗ[k]
      (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) :=
    LinearEquiv.piCongrRight fun τ ↦
      LinearEquiv.ofEq _ _ (parabolicEndSubmodule_shiftZFiltration (C.fil τ) m)
  let eEnd : (∀ τ : Fin f, Module.End k ((twistModPFLExtComplex C m).space τ)) ≃ₗ[k]
      (∀ τ : Fin f, Module.End k (C.space τ)) :=
    LinearEquiv.refl k (∀ τ : Fin f, Module.End k (C.space τ))
  have hcomm : eEnd.toLinearMap.comp (twistModPFLExtComplex C m).extTransitionMap =
      C.extTransitionMap.comp ePar.toLinearMap := LinearMap.ext fun _ ↦ rfl
  have hker : (twistModPFLExtComplex C m).endSubmodule =
      C.endSubmodule.comap ePar.toLinearMap := by
    ext α; rw [Submodule.mem_comap, ModPFLExtComplex.mem_endSubmodule_iff,
      ModPFLExtComplex.mem_endSubmodule_iff]
    have hc : (twistModPFLExtComplex C m).parabolicInclude α -
        (twistModPFLExtComplex C m).frobeniusEndMap α =
      C.parabolicInclude (ePar α) - C.frobeniusEndMap (ePar α) := LinearMap.congr_fun hcomm α
    exact ⟨fun h ↦ sub_eq_zero.mp (hc.symm.trans (sub_eq_zero.mpr h)),
      fun h ↦ sub_eq_zero.mp (hc.trans (sub_eq_zero.mpr h))⟩
  have hrange : (LinearMap.range (twistModPFLExtComplex C m).extTransitionMap).map
      eEnd.toLinearMap = LinearMap.range C.extTransitionMap := by
    rw [← LinearMap.range_comp, hcomm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact ⟨((LinearEquiv.ofEq _ _ hker).trans ((ePar.submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective ePar.surjective _)))).finrank_eq,
    (Submodule.Quotient.equiv _ _ eEnd hrange).finrank_eq⟩
/-- **Canonical Polarized Dual Mod-$p$ Fontaine--Laffaille Extension Complex** ($D^\vee(1 - n)$):
replaces $(V_\tau, F_\tau)$ by $(V_\tau^\vee, \mathrm{polarizedDualZFiltration}\,F_\tau\,n)$ and
conjugates Frobenius by `Module.Dual.transpose`. -/
@[expose] def dualModPFLExtComplex {k : Type u} [Field k] {f n : ℕ} (C : ModPFLExtComplex k f)
    (b : ∀ τ : Fin f, Module.Basis (Fin n) k (C.space τ)) (w : Fin f → Fin n → ℤ)
    (hB : ∀ τ : Fin f, Submodule.IsAdaptedZBasis (C.fil τ) (b τ) (w τ)) :
    ModPFLExtComplex k f where
  space τ := Module.Dual k (C.space τ)
  fil τ := polarizedDualZFiltration (C.fil τ) n
  frobeniusEndMap :=
    (LinearEquiv.piCongrRight fun τ ↦ dualEndLinearEquiv (b τ)).toLinearMap.comp
      (C.frobeniusEndMap.comp
        (LinearEquiv.piCongrRight fun τ ↦ (parabolicDualMapEquiv (hB τ) n).symm).toLinearMap)
/-- **Polarized Duality Preservation of $\mathrm{End}_{\mathcal{MF}}$,
$\mathrm{Ext}^1_{\mathcal{MF}}$, and FL Tangent Dimension**: `dualModPFLExtComplex` preserves
both $\dim_k \mathrm{End}_{\mathcal{MF}}$ and $\dim_k \mathrm{Ext}^1_{\mathcal{MF}}$, matching
$\dim_k \mathrm{End}_{\mathcal{MF}} + f \cdot n(n - 1)/2$ in the FL range. -/
theorem finrank_extOne_dualModPFLExtComplex_of_flRange {k : Type u} [Field k] {f p n : ℕ}
    (C : ModPFLExtComplex k f) (b : ∀ τ : Fin f, Module.Basis (Fin n) k (C.space τ))
    (a : Fin f → Fin n → ℤ) (hfl : ∀ τ : Fin f, IsInFontaineLaffailleRange p (a τ))
    (hfil : ∀ τ : Fin f, C.fil τ = regularWeightFiltration (b τ) (a τ)) :
    let hB : ∀ τ : Fin f,
        Submodule.IsAdaptedZBasis (C.fil τ) (b τ) (localShiftedWeight (a τ)) := fun τ ↦
      (hfil τ).symm ▸ isAdaptedZBasis_basisWeightFiltration (b τ) (localShiftedWeight (a τ))
    let Cdual := dualModPFLExtComplex C b (fun τ ↦ localShiftedWeight (a τ)) hB
    Module.finrank k Cdual.endSubmodule = Module.finrank k C.endSubmodule ∧
      Module.finrank k Cdual.extOneSpace = Module.finrank k C.extOneSpace ∧
      Module.finrank k Cdual.extOneSpace =
        Module.finrank k Cdual.endSubmodule + flRelativeDim f n := by
  intro hB Cdual
  let ePar : (∀ τ : Fin f, parabolicEndSubmodule (C.fil τ)) ≃ₗ[k]
      (∀ τ : Fin f, parabolicEndSubmodule (Cdual.fil τ)) :=
    LinearEquiv.piCongrRight fun τ ↦ parabolicDualMapEquiv (hB τ) n
  let eEnd : (∀ τ : Fin f, Module.End k (C.space τ)) ≃ₗ[k]
      (∀ τ : Fin f, Module.End k (Cdual.space τ)) :=
    LinearEquiv.piCongrRight fun τ ↦ dualEndLinearEquiv (b τ)
  have hcomm : Cdual.extTransitionMap.comp ePar.toLinearMap =
      eEnd.toLinearMap.comp C.extTransitionMap := by
    apply LinearMap.ext; intro α; funext τ
    change (parabolicDualMapEquiv (hB τ) n (α τ)).1 -
        dualEndLinearEquiv (b τ)
          (C.frobeniusEndMap (fun σ ↦ (parabolicDualMapEquiv (hB σ) n).symm
            (parabolicDualMapEquiv (hB σ) n (α σ))) τ) =
      dualEndLinearEquiv (b τ) ((α τ).1 - C.frobeniusEndMap α τ)
    simp only [LinearEquiv.symm_apply_apply, map_sub]; rfl
  have hker : C.endSubmodule.map ePar.toLinearMap = Cdual.endSubmodule := by
    ext β; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨α, hα, hβ⟩ ↦ ?_, fun hβ ↦ ⟨ePar.symm β, ?_, ePar.apply_symm_apply β⟩⟩
    · rw [← hβ]; change Cdual.extTransitionMap (ePar α) = 0
      have hc : Cdual.extTransitionMap (ePar α) = eEnd (C.extTransitionMap α) :=
        LinearMap.congr_fun hcomm α
      have h0 : C.extTransitionMap α = 0 := hα; rw [hc, h0, map_zero]
    · change C.extTransitionMap (ePar.symm β) = 0; apply eEnd.injective; rw [map_zero]
      have hc : Cdual.extTransitionMap (ePar (ePar.symm β)) =
          eEnd (C.extTransitionMap (ePar.symm β)) := LinearMap.congr_fun hcomm (ePar.symm β)
      rw [ePar.apply_symm_apply] at hc; exact hc.symm.trans hβ
  have hrange : (LinearMap.range C.extTransitionMap).map eEnd.toLinearMap =
      LinearMap.range Cdual.extTransitionMap := by
    rw [← LinearMap.range_comp, ← hcomm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hendEquiv := (ePar.submoduleMap C.endSubmodule).trans (LinearEquiv.ofEq _ _ hker)
  have hextEquiv := Submodule.Quotient.equiv _ _ eEnd hrange
  refine ⟨hendEquiv.finrank_eq.symm, hextEquiv.finrank_eq.symm, ?_⟩
  rw [← hextEquiv.finrank_eq, ← hendEquiv.finrank_eq]
  exact finrank_extOne_of_flRange C b a hfl hfil
/-- **Torsion FL-Module Degree Twist**: shifts $M \in \mathcal{MF}_{\mathrm{tor}}^{f, [a, b]}$ by
$m \in \mathbb{Z}$ into $\mathcal{MF}_{\mathrm{tor}}^{f, [a + m, b + m]}$, preserving width. -/
@[expose] def twistFLModule {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀} {a b : ℤ}
    (M : FLModule O₀ p₀ σ a b) (m : ℤ) : FLModule O₀ p₀ σ (a + m) (b + m) where
  carrier := M.carrier
  torsion := M.torsion
  fil i := M.fil (i - m)
  fil_antitone _ _ _ := M.fil_antitone (by omega)
  fil_top _ _ := M.fil_top _ (by omega)
  fil_bot _ _ := M.fil_bot _ (by omega)
  phi i := M.phi (i - m)
  phi_step i x := by
    let x' : M.fil (i - m + 1) := ⟨x.1, by rw [show i - m + 1 = i + 1 - m by omega]; exact x.2⟩
    have h1 := M.phi_step (i - m) x'; rwa [M.phi_congr_index (by omega) x' x rfl] at h1
  strong_divisibility y := by
    have hsub : {z | ∃ (i : ℤ) (x : M.fil i), M.phi i x = z} ⊆
        {z | ∃ (i : ℤ) (x : M.fil (i - m)), M.phi (i - m) x = z} := by
      rintro z ⟨i, x, rfl⟩
      let x' : M.fil ((i + m) - m) := ⟨x.1, by simpa only [add_sub_cancel_right] using x.2⟩
      exact ⟨i + m, x', M.phi_congr_index (by omega) x' x rfl⟩
    exact Submodule.span_mono hsub (M.strong_divisibility y)
/-- Twisting a torsion `FLModule` preserves the underlying carrier type. -/
@[simp] theorem twistFLModule_carrier {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀}
    {a b : ℤ} (M : FLModule O₀ p₀ σ a b) (m : ℤ) : (twistFLModule M m).carrier = M.carrier := rfl
/-- **Tate Twist & Polarized Dual Stability for Crystalline FL Filtered $(\varphi, N)$-Modules**:
both $M(m)$ and $M^\vee(1 - n)$ preserve crystallinity, weak admissibility, regularity, and the
Fontaine--Laffaille range at $p$. -/
theorem tateTwist_and_polarizedDual_phiN_flRange_wa {p n : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (hp : (p : K₀) ≠ 0) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) (hcris : M.IsCrystalline)
    (hW : M.IsWeaklyAdmissible v) (b : Module.Basis (Fin n) K (K ⊗[K₀] D)) {a : Fin n → ℤ}
    (hfl : IsInFontaineLaffailleRange p a)
    (hb : Submodule.IsAdaptedZBasis M.filtration b (localShiftedWeight a)) (m : ℤ) :
    ((tateTwist M hp m).IsCrystalline ∧ (tateTwist M hp m).IsWeaklyAdmissible v ∧
      IsInFontaineLaffailleRange p (shiftWeightTuple (-m) a) ∧
      Submodule.IsAdaptedZBasis (tateTwist M hp m).filtration b
        (localShiftedWeight (shiftWeightTuple (-m) a))) ∧
    ((tateTwist (dualPhiNModule M) hp (1 - (n : ℤ))).IsCrystalline ∧
      (tateTwist (dualPhiNModule M) hp (1 - (n : ℤ))).IsWeaklyAdmissible v ∧
      IsInFontaineLaffailleRange p (dualWeightTuple a) ∧
      Submodule.IsAdaptedZBasis (tateTwist (dualPhiNModule M) hp (1 - (n : ℤ))).filtration
        ((b.dualBasis.reindex Fin.revPerm).map
          (dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)).symm)
        (localShiftedWeight (dualWeightTuple a))) := by
  have hmon0 : M.monodromy = 0 := FilteredPhiNModule.isCrystalline_iff.mp hcris
  have hcris_dual : (tateTwist (dualPhiNModule M) hp (1 - (n : ℤ))).IsCrystalline :=
    FilteredPhiNModule.isCrystalline_iff.mpr <| by
      change -M.monodromy.dualMap = 0; rw [hmon0]; ext f x; simp
  have hB_tw : Submodule.IsAdaptedZBasis (tateTwist M hp m).filtration b
      (localShiftedWeight (shiftWeightTuple (-m) a)) := fun i ↦ by
    change shiftZFiltration M.filtration m i = _
    rw [isAdaptedZBasis_shiftZFiltration hb m i]
    congr 2; ext s; simp only [Set.mem_ofPred_eq, localShiftedWeight_shiftWeightTuple]; omega
  have hB_dual : Submodule.IsAdaptedZBasis
      (tateTwist (dualPhiNModule M) hp (1 - (n : ℤ))).filtration
      ((b.dualBasis.reindex Fin.revPerm).map
        (dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)).symm)
      (localShiftedWeight (dualWeightTuple a)) := by
    let eD := dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)
    have hpolFil : polarizedDualZFiltration M.filtration n =
        regularWeightFiltration (b.dualBasis.reindex Fin.revPerm) (dualWeightTuple a) := by
      rw [show M.filtration = regularWeightFiltration b a from funext hb]
      exact polarizedDualZFiltration_regularWeightFiltration b a
    intro i
    change Submodule.pullbackZFiltration eD.toLinearMap (dualZFiltration M.filtration)
        (i + (1 - (n : ℤ))) = _
    rw [Submodule.pullbackZFiltration_apply, show dualZFiltration M.filtration (i + (1 - (n : ℤ))) =
      regularWeightFiltration (b.dualBasis.reindex Fin.revPerm) (dualWeightTuple a) i from
      congrFun hpolFil i]
    change (Submodule.span K ((b.dualBasis.reindex Fin.revPerm) ''
        {s : Fin n | i ≤ localShiftedWeight (dualWeightTuple a) s})).comap eD.toLinearMap = _
    rw [comap_linearEquiv_eq_map_symm, Submodule.map_span, ← Set.image_comp]; rfl
  exact ⟨⟨FilteredPhiNModule.isCrystalline_iff.mpr hmon0,
      (isWeaklyAdmissible_tateTwist_iff M hp m hv).mpr hW,
      (isInFontaineLaffailleRange_shiftWeightTuple_iff p (-m) a).mpr hfl, hB_tw⟩,
    ⟨hcris_dual,
      (isWeaklyAdmissible_tateTwist_iff (dualPhiNModule M) hp (1 - (n : ℤ)) hv).mpr
        (isWeaklyAdmissible_dualPhiNModule hv.isSigmaInvariant hW),
      (isInFontaineLaffailleRange_dualWeightTuple_iff p a).mpr hfl, hB_dual⟩⟩
/-- **Twist and Polarized-Dual Stability of Smooth FL Component Connectedness and Potential
Diagonalizability**: for a smooth FL lifting ring carrying $\rho_{\mathrm{univ}}$ in a
restriction-stable lifting-ring class `(C₀, C)` whose twists, duals, and twisted duals land in
`(Ctw₀, Ctw)`, `(Cdual₀, Cdual)`, and `(CtwDual₀, CtwDual)`, character twists, contragredient
duals, and polarized duals preserve both `ConnectsToLift` and `IsPotentiallyDiagonalizable`. -/
theorem fl_twist_and_dual_component_potDiag_stability {O : Type*} [CommRing O] [IsDomain O]
    {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {R : Type u} [CommRing R]
    [Algebra O R] {H : Type*} [Group H] {f n : ℕ}
    (θ : MvPowerSeries (Fin (flFramedDim f n)) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m →
      ∃ s : R →ₐ[O]
        (MvPowerSeries (Fin (flFramedDim f n)) O ⧸ mvPowerSeriesDegIdeal O (flFramedDim f n) m),
        ∀ φ : MvPowerSeries (Fin (flFramedDim f n)) O,
          s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O (flFramedDim f n) m) φ)
    {C₀ Ctw₀ Cdual₀ CtwDual₀ :
      ∀ (S : Type u) [CommRing S] [Algebra L S], (H →* GL (Fin n) S) → Prop}
    {C Ctw Cdual CtwDual :
      ∀ (H' : Subgroup H) (S : Type u) [CommRing S] [Algebra L S],
        (H' →* GL (Fin n) S) → Prop}
    (ρ_univ : H →* GL (Fin n) R) (φ₁ φ₂ : R →ₐ[O] L) (ψ : H →* Lˣ)
    (hC₀ : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra L S] (ι : R →+* S),
      (∀ a : O, algebraMap L S (algebraMap O L a) = ι (algebraMap O R a)) →
      C₀ S ((GeneralLinearGroup.map ι).comp ρ_univ))
    (hres : ∀ (H' : Subgroup H) [H'.FiniteIndex] (S : Type u) [CommRing S] [Algebra L S]
      (τ : H →* GL (Fin n) S), C₀ S τ → C H' S (τ.comp H'.subtype))
    (hCtw₀ : ∀ (S : Type u) [CommRing S] [Algebra L S] (τ : H →* GL (Fin n) S),
      C₀ S τ → Ctw₀ S (charTwistGLHom ((Units.map (algebraMap L S).toMonoidHom).comp ψ) τ))
    (hCdual₀ : ∀ (S : Type u) [CommRing S] [Algebra L S] (τ : H →* GL (Fin n) S),
      C₀ S τ → Cdual₀ S (dualGLHom τ))
    (hCtwDual₀ : ∀ (S : Type u) [CommRing S] [Algebra L S] (τ : H →* GL (Fin n) S),
      Cdual₀ S τ →
        CtwDual₀ S (charTwistGLHom ((Units.map (algebraMap L S).toMonoidHom).comp ψ) τ))
    (hCtw : ∀ (H' : Subgroup H) [H'.FiniteIndex] (S : Type u) [CommRing S] [Algebra L S]
      (τ : H' →* GL (Fin n) S), C H' S τ →
      Ctw H' S (charTwistGLHom
        ((Units.map (algebraMap L S).toMonoidHom).comp (ψ.comp H'.subtype)) τ))
    (hCdual : ∀ (H' : Subgroup H) [H'.FiniteIndex] (S : Type u) [CommRing S] [Algebra L S]
      (τ : H' →* GL (Fin n) S), C H' S τ → Cdual H' S (dualGLHom τ))
    (hCtwDual : ∀ (H' : Subgroup H) [H'.FiniteIndex] (S : Type u) [CommRing S] [Algebra L S]
      (τ : H' →* GL (Fin n) S), Cdual H' S τ →
      CtwDual H' S (charTwistGLHom
        ((Units.map (algebraMap L S).toMonoidHom).comp (ψ.comp H'.subtype)) τ)) :
    let ρ₁ := (GeneralLinearGroup.map φ₁.toRingHom).comp ρ_univ
    let ρ₂ := (GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ
    ConnectsToLift Ctw₀ (charTwistGLHom ψ ρ₁) (charTwistGLHom ψ ρ₂) ∧
      ConnectsToLift Cdual₀ (dualGLHom ρ₁) (dualGLHom ρ₂) ∧
      ConnectsToLift CtwDual₀
        (charTwistGLHom ψ (dualGLHom ρ₁)) (charTwistGLHom ψ (dualGLHom ρ₂)) ∧
      (IsPotentiallyDiagonalizable C ρ₂ →
        IsPotentiallyDiagonalizable Ctw (charTwistGLHom ψ ρ₁) ∧
        IsPotentiallyDiagonalizable Cdual (dualGLHom ρ₁) ∧
        IsPotentiallyDiagonalizable CtwDual (charTwistGLHom ψ (dualGLHom ρ₁))) := by
  intro ρ₁ ρ₂
  have hconn := (connectsToLift_of_smoothFLLiftingRing_integral θ hθ hsec ρ_univ hC₀ φ₁ φ₂).2
  have hρ₁ : C₀ L ρ₁ := hC₀ L φ₁.toRingHom fun a ↦ (φ₁.commutes a).symm
  have hdu : ConnectsToLift Cdual₀ (dualGLHom ρ₁) (dualGLHom ρ₂) :=
    connectsToLift_dual hCdual₀ hconn
  refine ⟨connectsToLift_charTwist ψ hCtw₀ hconn, hdu,
    connectsToLift_charTwist ψ hCtwDual₀ hdu, fun hpot₂ ↦ ?_⟩
  have hpot₁ := hpot₂.of_connectsToLift hres hρ₁ hconn
  exact ⟨hpot₁.charTwist ψ hCtw, hpot₁.dual hCdual, (hpot₁.dual hCdual).charTwist ψ hCtwDual⟩

end DualityAndTwistStability

/-! ### 5. Concrete Smooth Polarized Witnesses (Ranks 1, 2, 3) and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness
/-- Primality fact `Fact (Nat.Prime 7)` used for mod-$7$ Fontaine--Laffaille witnesses. -/
theorem factPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
attribute [local instance] factPrimeFive factPrimeSeven
/-- **Concrete Rank-1 Smooth Fontaine--Laffaille Polarized Witness** ($n = 1$, $a = (0)$,
$h = (0)$, width $0 \le p - 2$, relative dim $0$, framed dim $1$). -/
theorem flRankOneWitness (p : ℕ) [hp : Fact p.Prime] (f : ℕ) :
    let a : Fin 1 → ℤ := ![0]
    IsInFontaineLaffailleRange p a ∧ IsSelfDualWeightTuple a ∧
      flWeightWidth a = 0 ∧ flRelativeDim f 1 = 0 ∧ flFramedDim f 1 = 1 ∧
      (polarizedRankOneExample p).IsCrystalline ∧
      (polarizedRankOneExample p).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      Module.finrank (ZMod p) (rankOneUnramifiedExtComplex (ZMod p) f (fun _ ↦ 0)).extOneSpace =
        Module.finrank (ZMod p)
          (rankOneUnramifiedExtComplex (ZMod p) f (fun _ ↦ 0)).endSubmodule ∧
      Nontrivial (rankOneZModPowFLModule p 1 le_rfl 0 0 0 le_rfl le_rfl).carrier ∧
      IsDomain (MvPowerSeries (Fin (flFramedDim f 1)) ℤ) ∧
      (∀ φ₁ φ₂ : MvPowerSeries (Fin (flFramedDim f 1)) ℤ →+* ℚ, SameIrredComponent φ₁ φ₂) := by
  intro a
  have hp2 : 2 ≤ p := hp.out.two_le
  have hfl : IsInFontaineLaffailleRange p a := (isInFontaineLaffailleRange_iff_endpoints p a).mpr
    ⟨fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
      by rw [flWeightWidth_eq_diff]; change (0 - 0) + (0 : ℤ) ≤ (p : ℤ) - 2; omega⟩
  have hspec := polarizedRankOneExample_spec p
  have _ := isDomain_mvPowerSeries_fin ℤ (flFramedDim f 1)
  exact ⟨hfl, fun k ↦ by fin_cases k; decide, by decide, flRelativeDim_one_right f,
    by simp [flFramedDim], hspec.1, hspec.2.2.2.2.1,
    finrank_extOne_rankOneUnramifiedExtComplex (ZMod p) f (fun _ ↦ 0),
    nontrivial_rankOneZModPowFLModule p 1 le_rfl 0 0 0 le_rfl le_rfl,
    inferInstance, fun φ₁ φ₂ ↦ sameIrredComponent_of_isDomain φ₁ φ₂⟩
/-- Explicit rank-$2$ regular mod-$5$ Fontaine--Laffaille extension complex over $\mathbb{F}_5^f$
with self-dual weights $a = (1, -1)$ ($h = (2, -1)$, width $3 = 5 - 2$). -/
@[expose] def flRankTwoRegularExtComplex (f : ℕ) : ModPFLExtComplex (ZMod 5) f where
  space _ := Fin 2 → ZMod 5
  fil _ := regularWeightFiltration (Pi.basisFun (ZMod 5) (Fin 2)) ![1, -1]
  frobeniusEndMap :=
    { toFun := fun α τ ↦ (α (cyclicPredFin τ)).1, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
/-- **Concrete Rank-2 Smooth Fontaine--Laffaille Polarized Witness** ($n = 2$, $p = 5$,
$a = (1, -1)$, $h = (2, -1)$, width $3 \le 5 - 2$, relative dim $f$, framed dim $4 + f$). -/
theorem flRankTwoPolarizedWitness (f : ℕ) :
    let a : Fin 2 → ℤ := ![1, -1]
    IsInFontaineLaffailleRange 5 a ∧ IsSelfDualWeightTuple a ∧
      (localShiftedWeight a = ![2, -1]) ∧ flWeightWidth a = 3 ∧
      flRelativeDim f 2 = f ∧ flFramedDim f 2 = 4 + f ∧
      ((polarizedRankTwoExample 5 1).IsCrystalline ∧
        IsRegularHodgeFiltration (polarizedRankTwoExample 5 1).filtration ∧
        (polarizedRankTwoExample 5 1).hodgeEndpoint = 1 ∧
        (polarizedRankTwoExample 5 1).IsWeaklyAdmissible (Padic.addValuation (p := 5))) ∧
      Module.finrank (ZMod 5) (flRankTwoRegularExtComplex f).extOneSpace =
        Module.finrank (ZMod 5) (flRankTwoRegularExtComplex f).endSubmodule + f ∧
      ((2 ^ 2 - Module.finrank (ZMod 5) (supersingularEllipticExtComplex (ZMod 5)).endSubmodule) +
          Module.finrank (ZMod 5) (supersingularEllipticExtComplex (ZMod 5)).extOneSpace =
        flFramedDim 1 2) ∧
      Nontrivial
        (directSumFLModule
          (rankOneZModPowFLModule 5 2 (by decide) (-1) 2 2 (by decide) le_rfl)
          (rankOneZModPowFLModule 5 2 (by decide) (-1) 2 (-1) le_rfl (by decide))).carrier ∧
      IsDomain (MvPowerSeries (Fin (flFramedDim f 2)) ℤ) ∧
      (∀ φ₁ φ₂ : MvPowerSeries (Fin (flFramedDim f 2)) ℤ →+* ℚ, SameIrredComponent φ₁ φ₂) ∧
      (∃ (H : Subgroup (Multiplicative ℤ × Multiplicative (ZMod 2))) (hH : H.index = 2)
        (c : Multiplicative ℤ × Multiplicative (ZMod 2)) (hc : c ∉ H)
        (ν : Multiplicative ℤ × Multiplicative (ZMod 2) →* ℚˣ),
        IsPotentiallyPolarizedDiagonalizable H hH hc ν rankTwoSymplecticDiagCHTHom) := by
  let a : Fin 2 → ℤ := ![1, -1]
  have hant : Antitone a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | decide | exact absurd hij (by decide)
  have hsd : IsSelfDualWeightTuple a := fun k ↦ by fin_cases k <;> decide
  have hfl := (selfDual_flWindow_and_symmetry 5 hant hsd).2.2.2.2.mpr (by decide)
  have hspec := polarizedRankTwoExample_spec 5 1
  have hext := finrank_extOne_of_flRange (flRankTwoRegularExtComplex f)
    (fun _ ↦ Pi.basisFun (ZMod 5) (Fin 2)) (fun _ ↦ a) (fun _ ↦ hfl) (fun _ ↦ rfl)
  have hrel : flRelativeDim f 2 = f := by simp [flRelativeDim]
  have hss : (2 ^ 2 - Module.finrank (ZMod 5)
      (supersingularEllipticExtComplex (ZMod 5)).endSubmodule) +
      Module.finrank (ZMod 5) (supersingularEllipticExtComplex (ZMod 5)).extOneSpace =
      flFramedDim 1 2 := by
    rw [finrank_end_supersingularEllipticExtComplex, finrank_extOne_supersingularEllipticExtComplex]
    simp [flFramedDim, flRelativeDim]
  obtain ⟨x, y, hxy⟩ :=
    nontrivial_rankOneZModPowFLModule 5 2 (by decide) (-1) 2 2 (by decide) le_rfl
  have _ := isDomain_mvPowerSeries_fin ℤ (flFramedDim f 2)
  obtain ⟨hH, hc, _, ν₂, _, _, _, hpot₂, _⟩ := diagPolarizedCHTHom_rank123_properties.2.2.2
  exact ⟨hfl, hsd, funext fun k ↦ by fin_cases k <;> decide, by decide, hrel,
    by simp [flFramedDim, hrel], ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2⟩,
    by rwa [hrel] at hext, hss, ⟨⟨(x, 0), (y, 0), fun h ↦ hxy (congrArg Prod.fst h)⟩⟩,
    inferInstance, fun φ₁ φ₂ ↦ sameIrredComponent_of_isDomain φ₁ φ₂, ⟨_, hH, _, hc, ν₂, hpot₂⟩⟩
/-- Explicit rank-$3$ regular mod-$7$ Fontaine--Laffaille extension complex over $\mathbb{F}_7^f$
with self-dual weights $a = (1, 0, -1)$ ($h = (3, 1, -1)$, width $4 \le 7 - 2$). -/
@[expose] def flRankThreeRegularExtComplex (f : ℕ) : ModPFLExtComplex (ZMod 7) f where
  space _ := Fin 3 → ZMod 7
  fil _ := regularWeightFiltration (Pi.basisFun (ZMod 7) (Fin 3)) ![1, 0, -1]
  frobeniusEndMap :=
    { toFun := fun α τ ↦ (α (cyclicPredFin τ)).1, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
/-- **Concrete Rank-3 Smooth Fontaine--Laffaille Polarized Witness** ($n = 3$, $p = 7$,
$a = (1, 0, -1)$, $h = (3, 1, -1)$, width $4 \le 7 - 2$, relative dim $3 f$, framed dim $9 + 3 f$).
-/
theorem flRankThreePolarizedWitness (f : ℕ) :
    let a : Fin 3 → ℤ := ![1, 0, -1]
    IsInFontaineLaffailleRange 7 a ∧ IsSelfDualWeightTuple a ∧
      (localShiftedWeight a = ![3, 1, -1]) ∧ flWeightWidth a = 4 ∧
      flRelativeDim f 3 = 3 * f ∧ flFramedDim f 3 = 9 + 3 * f ∧
      ((polarizedRankThreeExample 7 1).IsCrystalline ∧
        IsRegularHodgeFiltration (polarizedRankThreeExample 7 1).filtration ∧
        (polarizedRankThreeExample 7 1).hodgeEndpoint = 3 ∧
        (polarizedRankThreeExample 7 1).IsWeaklyAdmissible (Padic.addValuation (p := 7))) ∧
      Module.finrank (ZMod 7) (flRankThreeRegularExtComplex f).extOneSpace =
        Module.finrank (ZMod 7) (flRankThreeRegularExtComplex f).endSubmodule + 3 * f ∧
      IsDomain (MvPowerSeries (Fin (flFramedDim f 3)) ℤ) ∧
      (∀ φ₁ φ₂ : MvPowerSeries (Fin (flFramedDim f 3)) ℤ →+* ℚ, SameIrredComponent φ₁ φ₂) ∧
      (∃ (H : Subgroup (Multiplicative ℤ × Multiplicative (ZMod 2))) (hH : H.index = 2)
        (c : Multiplicative ℤ × Multiplicative (ZMod 2)) (hc : c ∉ H),
        IsPotentiallyPolarizedDiagonalizable H hH hc 1 rankThreeOrthogonalDiagCHTHom) := by
  let a : Fin 3 → ℤ := ![1, 0, -1]
  have hant : Antitone a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | decide | exact absurd hij (by decide)
  have hsd : IsSelfDualWeightTuple a := fun k ↦ by fin_cases k <;> decide
  have hfl := (selfDual_flWindow_and_symmetry 7 hant hsd).2.2.2.2.mpr (by decide)
  have hspec := polarizedRankThreeExample_spec 7 (w := 1) (by decide)
  have hext := finrank_extOne_of_flRange (flRankThreeRegularExtComplex f)
    (fun _ ↦ Pi.basisFun (ZMod 7) (Fin 3)) (fun _ ↦ a) (fun _ ↦ hfl) (fun _ ↦ rfl)
  have hrel : flRelativeDim f 3 = 3 * f := by rw [flRelativeDim]; norm_num; ring
  have _ := isDomain_mvPowerSeries_fin ℤ (flFramedDim f 3)
  obtain ⟨hH, hc, _, _, _, _, _, _, hpot₃⟩ := diagPolarizedCHTHom_rank123_properties.2.2.2
  exact ⟨hfl, hsd, funext fun k ↦ by fin_cases k <;> decide, by decide, hrel,
    by rw [flFramedDim, hrel]; norm_num, ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2⟩,
    by rwa [hrel] at hext, inferInstance, fun φ₁ φ₂ ↦ sameIrredComponent_of_isDomain φ₁ φ₂,
    ⟨_, hH, _, hc, hpot₃⟩⟩
/-- **Sharpness Counterexample 1a (General Small-Prime Obstruction)**: whenever $1 \le n$ and
$p \le n$, no weight tuple lies in `IsInFontaineLaffailleRange p a`. -/
theorem not_flRange_of_prime_le_rank {p n : ℕ} (hn : 1 ≤ n) (hp : p ≤ n) (a : Fin n → ℤ) :
    ¬ IsInFontaineLaffailleRange p a := fun hfl ↦ by
  have := rank_add_one_le_of_flRange hn hfl; omega
/-- **Sharpness Counterexample 1b (Boundary Prime $p = 3$ Failure for Rank-$2$ Weights)**:
$a = (1, -1)$ has width $3 > 3 - 2 = 1$, failing `IsInFontaineLaffailleRange 3` while succeeding
at $p = 5$. -/
theorem not_flRange_rankTwo_primeThree :
    let a : Fin 2 → ℤ := ![1, -1]
    Antitone a ∧ IsSelfDualWeightTuple a ∧ flWeightWidth a = 3 ∧
      ¬ IsInFontaineLaffailleRange 3 a ∧ IsInFontaineLaffailleRange 5 a := by
  let a : Fin 2 → ℤ := ![1, -1]
  have hant : Antitone a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | decide | exact absurd hij (by decide)
  have hsd : IsSelfDualWeightTuple a := fun k ↦ by fin_cases k <;> decide
  refine ⟨hant, hsd, by decide, fun hfl ↦ ?_,
    (selfDual_flWindow_and_symmetry 5 hant hsd).2.2.2.2.mpr (by decide)⟩
  have hbd := (selfDual_flWindow_and_symmetry 3 hant hsd).2.2.2.2.mp hfl
  norm_num [a] at hbd
/-- Non-regular constant-weight mod-$p$ extension complex on $k^n$ across $f$ embeddings with all
Hodge--Tate weights repeated at a single degree $r \in \mathbb{Z}$. -/
@[expose] def repeatedWeightExtComplex (k : Type u) [Field k] (f n : ℕ) (r : ℤ) :
    ModPFLExtComplex k f where
  space _ := Fin n → k
  fil _ := Submodule.stepZFiltration k (Fin n → k) r
  frobeniusEndMap :=
    { toFun := fun α τ ↦ (α (cyclicPredFin τ)).1, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
/-- **Sharpness Counterexample 2 (Non-Regular / Repeated Weights Fail the Strict $f n(n - 1)/2$
FL Tangent Formula)**: for $n \ge 2$ and $f \ge 1$, `repeatedWeightExtComplex k f n r` has
$\dim_k \mathrm{Ext}^1_{\mathcal{MF}} = \dim_k \mathrm{End}_{\mathcal{MF}} \ne
\dim_k \mathrm{End}_{\mathcal{MF}} + f n(n - 1)/2$; moreover, $a = (0, 1)$ gives colliding
shifted weights $h = (1, 1)$, failing regularity and giving parabolic quotient dimension $0 \ne 1$.
-/
theorem not_regular_flTangent_of_repeated_weights (k : Type u) [Field k] {f n : ℕ} (hf : 1 ≤ f)
    (hn : 2 ≤ n) (r : ℤ) :
    let C := repeatedWeightExtComplex k f n r
    let aBad : Fin 2 → ℤ := ![0, 1]
    (Module.finrank k C.extOneSpace = Module.finrank k C.endSubmodule ∧
      Module.finrank k C.extOneSpace ≠ Module.finrank k C.endSubmodule + flRelativeDim f n) ∧
    (localShiftedWeight aBad = ![1, 1] ∧ ¬ Function.Injective (localShiftedWeight aBad) ∧
      ¬ IsRegularHodgeFiltration (regularWeightFiltration (Pi.basisFun k (Fin 2)) aBad) ∧
      Module.finrank k (Module.End k (Fin 2 → k) ⧸
          parabolicEndSubmodule (regularWeightFiltration (Pi.basisFun k (Fin 2)) aBad)) = 0 ∧
      Module.finrank k (Module.End k (Fin 2 → k) ⧸
          parabolicEndSubmodule (regularWeightFiltration (Pi.basisFun k (Fin 2)) aBad)) ≠
        2 * (2 - 1) / 2) := by
  intro C aBad
  have hbal := C.finrank_extOne_add_finrank_parabolic
  rw [Module.finrank_pi_fintype k, Module.finrank_pi_fintype k] at hbal
  have hparTop : ∀ τ : Fin f,
      Module.finrank k (parabolicEndSubmodule (C.fil τ)) =
        Module.finrank k (Module.End k (C.space τ)) := fun _ ↦ by
    change Module.finrank k (parabolicEndSubmodule (Submodule.stepZFiltration k (Fin n → k) r)) =
      Module.finrank k (Module.End k (Fin n → k))
    rw [parabolicEndSubmodule_stepZFiltration, finrank_top]
  simp_rw [hparTop] at hbal
  have hrel_pos : 1 ≤ flRelativeDim f n := by
    have hm1 : 1 ≤ n - 1 := by omega
    have hmul : 2 ≤ n * (n - 1) := by nlinarith
    have hdiv : 1 ≤ n * (n - 1) / 2 := by omega
    rw [flRelativeDim]; nlinarith
  have hbad_h : localShiftedWeight aBad = ![1, 1] := funext fun j ↦ by fin_cases j <;> decide
  have hbad_not_inj : ¬ Function.Injective (localShiftedWeight aBad) := fun hinj ↦
    absurd (hinj (by rw [hbad_h]; decide : localShiftedWeight aBad 0 = localShiftedWeight aBad 1))
      (by decide)
  have hbad_not_reg : ¬ IsRegularHodgeFiltration
      (regularWeightFiltration (Pi.basisFun k (Fin 2)) aBad) := fun hreg ↦
    hbad_not_inj ((isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis
      (isAdaptedZBasis_basisWeightFiltration (Pi.basisFun k (Fin 2))
        (localShiftedWeight aBad))).mp hreg)
  have hbad_fil_step : regularWeightFiltration (Pi.basisFun k (Fin 2)) aBad =
      Submodule.stepZFiltration k (Fin 2 → k) 1 := by
    funext i
    change Submodule.span k
        ((Pi.basisFun k (Fin 2)) '' {s : Fin 2 | i ≤ localShiftedWeight aBad s}) =
      Submodule.stepZFiltration k (Fin 2 → k) 1 i
    rw [Submodule.stepZFiltration_apply, hbad_h]
    split_ifs with hi
    · rw [show {s : Fin 2 | i ≤ (![1, 1] : Fin 2 → ℤ) s} = Set.univ from
          Set.eq_univ_of_forall fun s ↦ by fin_cases s <;> simpa using hi,
        Set.image_univ, (Pi.basisFun k (Fin 2)).span_eq]
    · rw [show {s : Fin 2 | i ≤ (![1, 1] : Fin 2 → ℤ) s} = ∅ by ext s; fin_cases s <;> simp [hi],
        Set.image_empty, Submodule.span_empty]
  have hbad_q0 : Module.finrank k (Module.End k (Fin 2 → k) ⧸
        parabolicEndSubmodule (regularWeightFiltration (Pi.basisFun k (Fin 2)) aBad)) = 0 := by
    rw [hbad_fil_step, parabolicEndSubmodule_stepZFiltration]
    exact Module.finrank_zero_of_subsingleton
  exact ⟨⟨by omega, by omega⟩,
    ⟨hbad_h, hbad_not_inj, hbad_not_reg, hbad_q0, by rw [hbad_q0]; decide⟩⟩
/-- **Sharpness Counterexample 3 (Reducibility and Obstruction Sharpness)**:
without `IsDomain`, the two projections on $k \times k$ fail `SameIrredComponent`; and finite
$1$-dimensional tangent space does not imply formal smoothness
(`not_isFormallySmooth_truncatedDualSquare k`). -/
theorem not_sameIrredComponent_prod_field (k : Type*) [Field k] :
    ¬ SameIrredComponent (RingHom.fst k k) (RingHom.snd k k) ∧
      Module.finrank k (TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k))) = 1 ∧
      ¬ IsFormallySmoothFunctor (corepFunctor (ArtinLocalAlg.dualNumbers k k)) := by
  refine ⟨fun ⟨p, hp, h1, h2⟩ ↦ ?_, finrank_tangent_truncatedDualSquare k,
    not_isFormallySmooth_truncatedDualSquare k⟩
  have hprod : ((1 : k), (0 : k)) * ((0 : k), (1 : k)) ∈ p := by
    rw [show ((1 : k), (0 : k)) * ((0 : k), (1 : k)) = 0 from Prod.ext (mul_zero 1) (zero_mul 1)]
    exact p.zero_mem
  rcases hp.isPrime.mem_or_mem hprod with hL | hR
  · exact one_ne_zero (h1 hL : RingHom.fst k k ((1 : k), (0 : k)) = 0)
  · exact one_ne_zero (h2 hR : RingHom.snd k k ((0 : k), (1 : k)) = 0)

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
