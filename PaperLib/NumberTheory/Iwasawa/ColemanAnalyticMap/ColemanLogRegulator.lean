/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.ColemanPerrinRiou
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.KatoDualExponential
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries
public import TauCeti.Analysis.Normed.Field.RootsOfUnity
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Coleman--Perrin-Riou Regulators and Bounded-Growth Distributions

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module develops the
analytic bounded-growth algebra $\mathcal{H}_r(\Gamma)$, finite-slope admissibility
$0 \le v_p(\alpha_p) < k - 1$ (covering both ordinary and supersingular/non-ordinary primes,
including $p = 2$), the concrete Perrin-Riou--Coleman regulator homomorphism into
$\mathcal{O}_E\llbracket X \rrbracket$ and $\mathcal{H}_r(\Gamma)$, concrete instantiation of
`ColemanPerrinRiou.ColemanReciprocityBridge`, and finite-order cyclotomic character specialization
recovering Bloch--Kato dual-exponential projections with explicit Euler factors ($n = 0$) and
Gauss sums ($n \ge 1$).

## Main definitions

* `IsLogGrowthSeries`, `boundedGrowthSubring`, `temperedGrowthSpace`, `temperedAnalyticSubring`:
  ultrametric $O(\log_p^r)$-tempered distribution spaces $\mathcal{H}_0(\Gamma) \subseteq
  \mathcal{H}_r(\Gamma) \subseteq \mathcal{H}_\infty(\Gamma) \subseteq E\llbracket X \rrbracket$.
* `openDiskEvalHom`, `cyclotomicRootEvalHom`: convergent open-unit-disk evaluation ring
  homomorphisms $\mathcal{H}_\infty(E) \to E$ on $\|z\| < 1$ and at every $p$-power root-of-unity
  shift $\zeta - 1$ (including $p = 2$).
* `padicSlope`, `IsFiniteSlopeRoot`: non-archimedean slope $v_p(\alpha_p)$ and the Amice--Vélu /
  Perrin-Riou / Colmez admissibility condition $0 \le v_p(\alpha_p) < k - 1$.
* `crystallineColemanRegulator`: scalar Perrin-Riou--Coleman regulator mapping `FormalDSeries D`
  into `E⟦X⟧` via `PerrinRiouSeries.bigLogarithm`.
* `iwasawaTowerColemanHom`, `colemanReciprocityBridgeOfTower`: concrete
  $\mathcal{O}\llbracket X \rrbracket$-linear Coleman regulator assembled from a compatible
  finite-layer tower via `TauCeti.Iwasawa.iwasawaCoordinateEquiv` and its concrete instantiation
  of `ColemanPerrinRiou.ColemanReciprocityBridge`.
* `rootOfUnityAddChar`, `groupAlgebraRootEvalHom`: finite-layer additive character
  $\psi_\zeta(a) = \zeta^a$ and group-ring evaluation at $\zeta$.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. **53** (1979), 91--116.
* B. Perrin-Riou, *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. **115** (1994), 81--161.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) **148** (1998), 485--571.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*,
  Astérisque **295** (2004), 117--290, §§16--17.
* R. Pollack, *On the $p$-adic $L$-function of a modular form at a supersingular prime*,
  Duke Math. J. **118** (2003), 523--558.
-/

public section

open IsLocalRing PowerSeries Submodule
open NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries
open NumberTheory.Iwasawa.KatoSyntomic.KatoDualExponential
open PaperLib.NumberTheory.Iwasawa.KatoSelmer
open scoped Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.ColemanAnalyticMap

/-! ### Section 1: Bounded-Growth Analytic Space $\mathcal{H}_r(\Gamma)$ -/

section BoundedGrowthSpace

variable {E : Type*}

/-- Logarithmic-growth predicate of order `r` on formal power series `E⟦X⟧`: there exists `C ≥ 0`
such that `‖F.coeff n‖ ≤ C * (n + 1) ^ r` for every `n : ℕ`. At `r = 0`, this defines the bounded
power-series ring $\mathcal{H}_0(\Gamma) \supseteq \mathcal{O}_E\llbracket X \rrbracket$; at finite
slope $r = v_p(\alpha_p) < k - 1$, this is the Perrin-Riou / Colmez / Amice--Vélu space
$\mathcal{H}_r(\Gamma)$. -/
@[expose] def IsLogGrowthSeries (E : Type*) [NormedCommRing E] (r : ℝ) (F : E⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖F.coeff n‖ ≤ C * ((n : ℝ) + 1) ^ r

private theorem norm_finset_sum_le_of_forall_le {ι R : Type*} [NormedAddCommGroup R]
    [IsUltrametricDist R] (s : Finset ι) (f : ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem norm_natCast_le_one_of_ultra {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    (h1 : ‖(1 : R)‖ ≤ 1) : ∀ n : ℕ, ‖(n : R)‖ ≤ 1
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max (n : R) 1).trans
      (max_le (norm_natCast_le_one_of_ultra h1 n) h1)
/-- Monotonicity of `IsLogGrowthSeries` in the growth exponent `r`. -/
theorem isLogGrowthSeries_mono [NormedCommRing E] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {F : E⟦X⟧}
    (hF : IsLogGrowthSeries E r₁ F) : IsLogGrowthSeries E r₂ F := by
  obtain ⟨C, hC, hbound⟩ := hF
  refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hr) hC
/-- Every constant series `C a` satisfies `IsLogGrowthSeries E r` for `0 ≤ r`. -/
theorem isLogGrowthSeries_C [NormedCommRing E] {r : ℝ} (hr : 0 ≤ r) (a : E) :
    IsLogGrowthSeries E r (PowerSeries.C a) := by
  refine ⟨‖a‖, norm_nonneg a, fun n ↦ ?_⟩
  have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ r :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_C]
    exact le_mul_of_one_le_right (norm_nonneg a) hpow
  | succ m =>
    rw [PowerSeries.coeff_succ_C, norm_zero]
    exact mul_nonneg (norm_nonneg a) (by positivity)
/-- The indeterminate `X` satisfies `IsLogGrowthSeries E r` for `0 ≤ r`. -/
theorem isLogGrowthSeries_X [NormedCommRing E] {r : ℝ} (hr : 0 ≤ r) :
    IsLogGrowthSeries E r (PowerSeries.X : E⟦X⟧) := by
  refine ⟨‖(1 : E)‖, norm_nonneg 1, fun n ↦ ?_⟩
  have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ r :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact le_mul_of_one_le_right (norm_nonneg 1) hpow
  · rw [norm_zero]; exact mul_nonneg (norm_nonneg 1) (by positivity)
/-- Every polynomial coerced to `E⟦X⟧` satisfies `IsLogGrowthSeries E 0`. -/
theorem isLogGrowthSeries_zero_of_polynomial [NormedCommRing E] (P : E[X]) :
    IsLogGrowthSeries E 0 (P : E⟦X⟧) := by
  classical
  let s : Finset ℕ := Finset.range (P.natDegree + 1)
  let M : ℝ := s.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun i ↦ ‖P.coeff i‖)
  have hM0 : 0 ≤ M := (norm_nonneg (P.coeff 0)).trans
    (Finset.le_sup' (f := fun i ↦ ‖P.coeff i‖) (Finset.mem_range.mpr (Nat.succ_pos _)))
  refine ⟨M, hM0, fun n ↦ ?_⟩
  rw [Real.rpow_zero, mul_one, Polynomial.coeff_coe]
  by_cases hn : n < P.natDegree + 1
  · exact Finset.le_sup' (f := fun i ↦ ‖P.coeff i‖) (Finset.mem_range.mpr hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact hM0
/-- Ultrametric product rule for logarithmic growth: if `F` has order `r₁ ≥ 0` and `G` has
order `r₂ ≥ 0`, then `F * G` has order `r₁ + r₂` with product constant `C₁ * C₂`. -/
theorem isLogGrowthSeries_mul [NormedCommRing E] [IsUltrametricDist E] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {F G : E⟦X⟧}
    (hF : IsLogGrowthSeries E r₁ F) (hG : IsLogGrowthSeries E r₂ G) :
    IsLogGrowthSeries E (r₁ + r₂) (F * G) := by
  obtain ⟨C₁, hC₁, hF⟩ := hF
  obtain ⟨C₂, hC₂, hG⟩ := hG
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine norm_finset_sum_le_of_forall_le _ _ (mul_nonneg (mul_nonneg hC₁ hC₂) (by positivity)) ?_
  intro p hp
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hp1 : (p.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (hsum ▸ Nat.le_add_right p.1 p.2)
  have hp2 : (p.2 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (hsum ▸ Nat.le_add_left p.2 p.1)
  calc ‖F.coeff p.1 * G.coeff p.2‖
      ≤ ‖F.coeff p.1‖ * ‖G.coeff p.2‖ := norm_mul_le _ _
    _ ≤ (C₁ * ((p.1 : ℝ) + 1) ^ r₁) * (C₂ * ((p.2 : ℝ) + 1) ^ r₂) :=
        mul_le_mul (hF p.1) (hG p.2) (norm_nonneg _) (mul_nonneg hC₁ (by positivity))
    _ = (C₁ * C₂) * (((p.1 : ℝ) + 1) ^ r₁ * ((p.2 : ℝ) + 1) ^ r₂) := by ring
    _ ≤ (C₁ * C₂) * (((n : ℝ) + 1) ^ r₁ * ((n : ℝ) + 1) ^ r₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow (by positivity) hp1 hr₁)
          (Real.rpow_le_rpow (by positivity) hp2 hr₂) (by positivity) (by positivity))
          (mul_nonneg hC₁ hC₂)
    _ = (C₁ * C₂) * ((n : ℝ) + 1) ^ (r₁ + r₂) := by rw [← Real.rpow_add hn_pos]
/-- The subring $\mathcal{H}_0(\Gamma) \subseteq E\llbracket X \rrbracket$ of power series with
bounded coefficients (`IsLogGrowthSeries E 0`). -/
@[expose] def boundedGrowthSubring (E : Type*) [NormedCommRing E] [IsUltrametricDist E] :
    Subring E⟦X⟧ where
  carrier := {F | IsLogGrowthSeries E 0 F}
  zero_mem' := ⟨0, le_rfl, fun n ↦ by simp⟩
  one_mem' := by simpa using isLogGrowthSeries_C (E := E) le_rfl (1 : E)
  add_mem' := by
    rintro F G ⟨C₁, hC₁, hF⟩ ⟨C₂, hC₂, hG⟩
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun n ↦ ?_⟩
    rw [map_add, Real.rpow_zero, mul_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hF n).trans (by rw [Real.rpow_zero, mul_one]; exact le_max_left _ _))
        ((hG n).trans (by rw [Real.rpow_zero, mul_one]; exact le_max_right _ _)))
  neg_mem' := by
    rintro F ⟨C, hC, hF⟩; exact ⟨C, hC, fun n ↦ by simpa using hF n⟩
  mul_mem' := by
    intro F G hF hG
    change IsLogGrowthSeries E 0 (F * G)
    rw [← add_zero (0 : ℝ)]
    exact isLogGrowthSeries_mul (E := E) le_rfl le_rfl hF hG
/-- Membership in `boundedGrowthSubring E` is equivalent to `IsLogGrowthSeries E 0`. -/
@[simp] theorem mem_boundedGrowthSubring [NormedCommRing E] [IsUltrametricDist E] {F : E⟦X⟧} :
    F ∈ boundedGrowthSubring E ↔ IsLogGrowthSeries E 0 F := Iff.rfl
/-- The order-`r` logarithmic-growth $\mathcal{H}_0(\Gamma)$-submodule
$\mathcal{H}_r(\Gamma) \subseteq E\llbracket X \rrbracket$ for `0 ≤ r`. -/
@[expose] def temperedGrowthSpace (E : Type*) [NormedCommRing E] [IsUltrametricDist E]
    (r : ℝ) (hr : 0 ≤ r) : Submodule (boundedGrowthSubring E) E⟦X⟧ where
  carrier := {F | IsLogGrowthSeries E r F}
  zero_mem' := ⟨0, le_rfl, fun n ↦ by simp⟩
  add_mem' := by
    rintro F G ⟨C₁, hC₁, hF⟩ ⟨C₂, hC₂, hG⟩
    refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun n ↦ ?_⟩
    rw [map_add]
    have hpow : 0 ≤ ((n : ℝ) + 1) ^ r := by positivity
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hF n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))
        ((hG n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)))
  smul_mem' := by
    rintro ⟨A, hA⟩ F hF
    change IsLogGrowthSeries E r (A * F)
    rw [← zero_add r]
    exact isLogGrowthSeries_mul (E := E) le_rfl hr hA hF
/-- Membership in `temperedGrowthSpace E r hr` is equivalent to `IsLogGrowthSeries E r`. -/
@[simp] theorem mem_temperedGrowthSpace [NormedCommRing E] [IsUltrametricDist E] {r : ℝ}
    (hr : 0 ≤ r) {F : E⟦X⟧} :
    F ∈ temperedGrowthSpace E r hr ↔ IsLogGrowthSeries E r F := Iff.rfl
/-- The subring $\mathcal{H}_\infty(\Gamma) = \bigcup_{r \ge 0} \mathcal{H}_r(\Gamma)
\subseteq E\llbracket X \rrbracket$ of all tempered analytic power series. -/
@[expose] def temperedAnalyticSubring (E : Type*) [NormedCommRing E] [IsUltrametricDist E] :
    Subring E⟦X⟧ where
  carrier := {F | ∃ r : ℝ, 0 ≤ r ∧ IsLogGrowthSeries E r F}
  zero_mem' := ⟨0, le_rfl, 0, le_rfl, fun n ↦ by simp⟩
  one_mem' := ⟨0, le_rfl, mem_boundedGrowthSubring.mp (boundedGrowthSubring E).one_mem⟩
  add_mem' := by
    rintro F G ⟨r₁, hr₁, hF⟩ ⟨r₂, hr₂, hG⟩
    refine ⟨max r₁ r₂, le_max_of_le_left hr₁, ?_⟩
    exact (temperedGrowthSpace E (max r₁ r₂) (le_max_of_le_left hr₁)).add_mem
      (isLogGrowthSeries_mono (le_max_left _ _) hF)
      (isLogGrowthSeries_mono (le_max_right _ _) hG)
  neg_mem' := by
    rintro F ⟨r, hr, C, hC, hF⟩; exact ⟨r, hr, C, hC, fun n ↦ by simpa using hF n⟩
  mul_mem' := by
    rintro F G ⟨r₁, hr₁, hF⟩ ⟨r₂, hr₂, hG⟩
    exact ⟨r₁ + r₂, add_nonneg hr₁ hr₂, isLogGrowthSeries_mul hr₁ hr₂ hF hG⟩
/-- Monotonicity $\mathcal{H}_{r_1}(\Gamma) \le \mathcal{H}_{r_2}(\Gamma)$ for `r₁ ≤ r₂`. -/
theorem temperedGrowthSpace_mono [NormedCommRing E] [IsUltrametricDist E] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    temperedGrowthSpace E r₁ hr₁ ≤ temperedGrowthSpace E r₂ (hr₁.trans hr) :=
  fun _ hF ↦ isLogGrowthSeries_mono hr hF
/-- Multiplication pairs $\mathcal{H}_{r_1}(\Gamma) \times \mathcal{H}_{r_2}(\Gamma)
\to \mathcal{H}_{r_1 + r_2}(\Gamma)$. -/
theorem mul_mem_temperedGrowthSpace_add [NormedCommRing E] [IsUltrametricDist E] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {F G : E⟦X⟧}
    (hF : F ∈ temperedGrowthSpace E r₁ hr₁) (hG : G ∈ temperedGrowthSpace E r₂ hr₂) :
    F * G ∈ temperedGrowthSpace E (r₁ + r₂) (add_nonneg hr₁ hr₂) :=
  isLogGrowthSeries_mul hr₁ hr₂ hF hG
/-- Every `F ∈ temperedGrowthSpace E r hr` lies in `temperedAnalyticSubring E`. -/
theorem mem_temperedAnalyticSubring_of_temperedGrowth [NormedCommRing E] [IsUltrametricDist E]
    {r : ℝ} (hr : 0 ≤ r) {F : E⟦X⟧} (hF : F ∈ temperedGrowthSpace E r hr) :
    F ∈ temperedAnalyticSubring E :=
  ⟨r, hr, hF⟩
/-- Every `F ∈ boundedGrowthSubring E` lies in `temperedGrowthSpace E r hr` for every `0 ≤ r`. -/
theorem mem_temperedGrowthSpace_of_bounded [NormedCommRing E] [IsUltrametricDist E]
    {r : ℝ} (hr : 0 ≤ r) {F : E⟦X⟧} (hF : F ∈ boundedGrowthSubring E) :
    F ∈ temperedGrowthSpace E r hr :=
  isLogGrowthSeries_mono hr (mem_boundedGrowthSubring.mp hF)
/-- Any integral power series `F ∈ O⟦X⟧` mapped by a contractive ring homomorphism `ι : O →+* E`
(`∀ a, ‖ι a‖ ≤ 1`) lands in `boundedGrowthSubring E` (hence in every $\mathcal{H}_r(\Gamma)$). -/
theorem map_mem_boundedGrowthSubring_of_norm_le_one {O : Type*} [CommRing O]
    [NormedCommRing E] [IsUltrametricDist E] (ι : O →+* E) (hι : ∀ a : O, ‖ι a‖ ≤ 1)
    (F : O⟦X⟧) : PowerSeries.map ι F ∈ boundedGrowthSubring E :=
  ⟨1, zero_le_one, fun n ↦ by rw [PowerSeries.coeff_map, Real.rpow_zero, mul_one]; exact hι _⟩
/-- Formal differentiation preserves $\mathcal{H}_r(\Gamma)$ in any ultrametric normed ring with
`‖(1 : E)‖ ≤ 1`, because `‖(n + 1 : E)‖ ≤ 1` in non-archimedean analysis. -/
theorem derivative_mem_temperedGrowthSpace [NormedCommRing E] [IsUltrametricDist E]
    (h1 : ‖(1 : E)‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) {F : E⟦X⟧}
    (hF : F ∈ temperedGrowthSpace E r hr) :
    PowerSeries.derivative F ∈ temperedGrowthSpace E r hr := by
  obtain ⟨C, hC, hbound⟩ := hF
  refine ⟨C * (2 : ℝ) ^ r, mul_nonneg hC (by positivity), fun n ↦ ?_⟩
  rw [PowerSeries.coeff_derivative, ← Nat.cast_succ]
  have hcast : ‖((n + 1 : ℕ) : E)‖ ≤ 1 := norm_natCast_le_one_of_ultra h1 (n + 1)
  have hstep : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  calc ‖F.coeff (n + 1) * ((n + 1 : ℕ) : E)‖
      ≤ ‖F.coeff (n + 1)‖ * ‖((n + 1 : ℕ) : E)‖ := norm_mul_le _ _
    _ ≤ ‖F.coeff (n + 1)‖ * 1 := mul_le_mul_of_nonneg_left hcast (norm_nonneg _)
    _ = ‖F.coeff (n + 1)‖ := mul_one _
    _ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ r := hbound (n + 1)
    _ ≤ C * (2 * ((n : ℝ) + 1)) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hstep hr) hC
    _ = (C * (2 : ℝ) ^ r) * ((n : ℝ) + 1) ^ r := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
/-- The Mahler--Tate differential operator $D = (1 + X) \frac{d}{dX}$ preserves
$\mathcal{H}_r(\Gamma)$ with the same logarithmic growth exponent `r`. -/
theorem mahlerTwist_mem_temperedGrowthSpace [NormedCommRing E] [IsUltrametricDist E]
    (h1 : ‖(1 : E)‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) {F : E⟦X⟧}
    (hF : F ∈ temperedGrowthSpace E r hr) :
    (1 + PowerSeries.X) * PowerSeries.derivative F ∈ temperedGrowthSpace E r hr := by
  have h1X : (1 + PowerSeries.X : E⟦X⟧) ∈ boundedGrowthSubring E :=
    (boundedGrowthSubring E).add_mem (boundedGrowthSubring E).one_mem
      (mem_boundedGrowthSubring.mpr (isLogGrowthSeries_X le_rfl))
  have hmul := mul_mem_temperedGrowthSpace_add le_rfl hr
    (mem_temperedGrowthSpace_of_bounded le_rfl h1X) (derivative_mem_temperedGrowthSpace h1 hr hF)
  simpa only [zero_add] using hmul

private theorem norm_coeff_omegaSeries_one_pow_le_one [NormedCommRing E] [IsUltrametricDist E]
    (h1 : ‖(1 : E)‖ ≤ 1) (p d : ℕ) :
    ∀ n : ℕ, ‖PowerSeries.coeff n (Iwasawa.omegaSeries p E 1 ^ d)‖ ≤ 1 := by
  have hcoef : ∀ m : ℕ, ‖PowerSeries.coeff m (Iwasawa.omegaSeries p E 1)‖ ≤ 1 := by
    intro m
    rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, pow_one, map_sub, add_comm]
    have hbin : (PowerSeries.X + 1 : E⟦X⟧) ^ p =
        (((Polynomial.X + 1 : E[X]) ^ p : E[X]) : E⟦X⟧) := by simp
    rw [hbin, Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]
    have hc1 : ‖((p.choose m : ℕ) : E)‖ ≤ 1 := norm_natCast_le_one_of_ultra h1 _
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one, Nat.choose_zero_right, Nat.cast_one,
        sub_self, norm_zero]
      exact zero_le_one
    | succ k =>
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        sub_zero]
      exact hc1
  induction d with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact h1
    · rw [norm_zero]; exact zero_le_one
  | succ k ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul]
    refine norm_finset_sum_le_of_forall_le _ _ zero_le_one fun q _ ↦ ?_
    calc ‖(Iwasawa.omegaSeries p E 1 ^ k).coeff q.1 * (Iwasawa.omegaSeries p E 1).coeff q.2‖
        ≤ ‖(Iwasawa.omegaSeries p E 1 ^ k).coeff q.1‖ *
            ‖(Iwasawa.omegaSeries p E 1).coeff q.2‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (ih q.1) (hcoef q.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
/-- The cyclotomic Frobenius stretch $\varphi_{\mathrm{cyc}}(F)(X) = F((1 + X)^p - 1)$
(`scalarFrobeniusStretch E p`) preserves $\mathcal{H}_r(\Gamma)$ with the exact same growth
exponent `r` and constant `C`. -/
theorem frobeniusStretch_mem_temperedGrowthSpace [NormedCommRing E] [IsUltrametricDist E]
    (h1 : ‖(1 : E)‖ ≤ 1) (p : ℕ) {r : ℝ} (hr : 0 ≤ r) {F : E⟦X⟧}
    (hF : F ∈ temperedGrowthSpace E r hr) :
    scalarFrobeniusStretch E p F ∈ temperedGrowthSpace E r hr := by
  obtain ⟨C, hC, hbound⟩ := hF
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hsubst : PowerSeries.HasSubst (Iwasawa.omegaSeries p E 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (Iwasawa.constantCoeff_omegaSeries p E 1)
  have hval : (scalarFrobeniusStretch E p F).coeff n =
      ∑ d ∈ Finset.range (n + 1),
        F.coeff d * PowerSeries.coeff n (Iwasawa.omegaSeries p E 1 ^ d) := by
    have hcoeff_subst : PowerSeries.coeff n (scalarFrobeniusStretch E p F) =
        finsum (fun d : ℕ ↦ F.coeff d • PowerSeries.coeff n (Iwasawa.omegaSeries p E 1 ^ d)) := by
      change PowerSeries.coeff n (PowerSeries.substAlgHom hsubst F) = _
      rw [PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst' hsubst]
    rw [hcoeff_subst, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun d _ ↦ smul_eq_mul _ _
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      have hnd : ¬ d ≤ n := by omega
      obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (Iwasawa.constantCoeff_omegaSeries p E 1)
      have h0 : PowerSeries.coeff n (Iwasawa.omegaSeries p E 1 ^ d) = 0 := by
        rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul']
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnd
      exact hd (by simp [h0])
  rw [hval]
  refine norm_finset_sum_le_of_forall_le _ _ (mul_nonneg hC (by positivity)) fun d hd ↦ ?_
  have hd_le : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hd_real : (d : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hd_le
  calc ‖F.coeff d * PowerSeries.coeff n (Iwasawa.omegaSeries p E 1 ^ d)‖
      ≤ ‖F.coeff d‖ * ‖PowerSeries.coeff n (Iwasawa.omegaSeries p E 1 ^ d)‖ := norm_mul_le _ _
    _ ≤ (C * ((d : ℝ) + 1) ^ r) * 1 :=
        mul_le_mul (hbound d) (norm_coeff_omegaSeries_one_pow_le_one h1 p d n)
          (norm_nonneg _) (mul_nonneg hC (by positivity))
    _ = C * ((d : ℝ) + 1) ^ r := mul_one _
    _ ≤ C * ((n : ℝ) + 1) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd_real hr) hC
/-- Exact $X^s$-division preserves $\mathcal{H}_r(\Gamma)$ with the exact same growth exponent `r`:
if `F = X^s * G` and `F ∈ temperedGrowthSpace E r hr`, then `G ∈ temperedGrowthSpace E r hr`. -/
theorem divX_pow_mem_temperedGrowthSpace [NormedCommRing E] [IsUltrametricDist E]
    {r : ℝ} (hr : 0 ≤ r) {s : ℕ} {F G : E⟦X⟧}
    (hFG : F = PowerSeries.X ^ s * G) (hF : F ∈ temperedGrowthSpace E r hr) :
    G ∈ temperedGrowthSpace E r hr := by
  obtain ⟨C, hC, hbound⟩ := hF
  refine ⟨C * ((s : ℝ) + 1) ^ r, mul_nonneg hC (by positivity), fun n ↦ ?_⟩
  have hcoeff : F.coeff (n + s) = G.coeff n := by rw [hFG, PowerSeries.coeff_X_pow_mul]
  rw [← hcoeff]
  have hle : ((n + s : ℕ) : ℝ) + 1 ≤ ((s : ℝ) + 1) * ((n : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) s]
  calc ‖F.coeff (n + s)‖
      ≤ C * (((n + s : ℕ) : ℝ) + 1) ^ r := hbound (n + s)
    _ ≤ C * (((s : ℝ) + 1) * ((n : ℝ) + 1)) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hr) hC
    _ = (C * ((s : ℝ) + 1) ^ r) * ((n : ℝ) + 1) ^ r := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

/-! ### Section 2: Open-Unit-Disk Convergence & Cyclotomic Root Evaluation -/

/-- Absolute summability of `∑_{n ≥ 0} F_n z^n` for every tempered series `F ∈ H_∞(E)` and
every `z ∈ E` in the open unit disk `‖z‖ < 1`. -/
theorem summable_norm_coeff_mul_pow_of_tempered [NormedField E] [IsUltrametricDist E]
    {F : E⟦X⟧} (hF : F ∈ temperedAnalyticSubring E) {z : E} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖F.coeff n * z ^ n‖) := by
  obtain ⟨r, _, C, hC, hbound⟩ := hF
  let m : ℕ := Nat.ceil r
  have hrm : r ≤ (m : ℝ) := Nat.le_ceil r
  have hsum_base : Summable (fun n : ℕ ↦ ((n : ℝ) ^ m) * ‖z‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m
      (show ‖‖z‖‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hz)
  have hsum_shift : Summable (fun n : ℕ ↦ (C * (2 : ℝ) ^ m) * (((n : ℝ) ^ m) * ‖z‖ ^ n)) :=
    hsum_base.mul_left (C * (2 : ℝ) ^ m)
  have hsum_geom : Summable (fun n : ℕ ↦ C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (hsum_shift.add hsum_geom)
  intro n
  rw [norm_mul, norm_pow]
  have hcoeff : ‖F.coeff n‖ ≤ C * ((n : ℝ) + 1) ^ m := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ‖F.coeff n‖
        ≤ C * ((n : ℝ) + 1) ^ r := hbound n
      _ ≤ C * ((n : ℝ) + 1) ^ (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hrm) hC
      _ = C * ((n : ℝ) + 1) ^ m := by rw [Real.rpow_natCast]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_zero] at hcoeff ⊢
    linarith [mul_nonneg (mul_nonneg hC (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m))
      (pow_nonneg (le_refl (0 : ℝ)) m)]
  | succ k =>
    have h2 : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ m ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) h2 m
    have hmain : ‖F.coeff (k + 1)‖ * ‖z‖ ^ (k + 1) ≤
        (C * (2 : ℝ) ^ m) * ((((k + 1 : ℕ) : ℝ) ^ m) * ‖z‖ ^ (k + 1)) := by
      calc ‖F.coeff (k + 1)‖ * ‖z‖ ^ (k + 1)
          ≤ (C * (((k + 1 : ℕ) : ℝ) + 1) ^ m) * ‖z‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg z) _)
        _ ≤ (C * (2 * ((k + 1 : ℕ) : ℝ)) ^ m) * ‖z‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
              (pow_nonneg (norm_nonneg z) _)
        _ = (C * (2 : ℝ) ^ m) * ((((k + 1 : ℕ) : ℝ) ^ m) * ‖z‖ ^ (k + 1)) := by
            rw [mul_pow]; ring
    exact hmain.trans (le_add_of_nonneg_right (mul_nonneg hC (pow_nonneg (norm_nonneg z) _)))
/-- **Open-Unit-Disk Convergent Evaluation Ring Homomorphism**
`ev_z : H_∞(E) →+* E`, `F ↦ ∑' n, F_n z^n`, for every `z ∈ E` with `‖z‖ < 1` over a complete
ultrametric normed field `E`. Multiplicativity is proved via the Cauchy product of absolutely
summable series. -/
@[expose] noncomputable def openDiskEvalHom (E : Type*) [NormedField E] [IsUltrametricDist E]
    [CompleteSpace E] (z : E) (hz : ‖z‖ < 1) : temperedAnalyticSubring E →+* E where
  toFun F := ∑' n : ℕ, F.1.coeff n * z ^ n
  map_one' := by
    change ∑' n : ℕ, (1 : E⟦X⟧).coeff n * z ^ n = 1
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [PowerSeries.coeff_one, hn]
  map_mul' F G := by
    change (∑' n : ℕ, (F.1 * G.1).coeff n * z ^ n) =
      (∑' n : ℕ, F.1.coeff n * z ^ n) * (∑' n : ℕ, G.1.coeff n * z ^ n)
    have hF := summable_norm_coeff_mul_pow_of_tempered F.2 hz
    have hG := summable_norm_coeff_mul_pow_of_tempered G.2 hz
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [← hsum, pow_add]; ring
  map_zero' := by
    change ∑' n : ℕ, (0 : E⟦X⟧).coeff n * z ^ n = 0; simp
  map_add' F G := by
    change (∑' n : ℕ, (F.1 + G.1).coeff n * z ^ n) =
      (∑' n : ℕ, F.1.coeff n * z ^ n) + (∑' n : ℕ, G.1.coeff n * z ^ n)
    have hF := (summable_norm_coeff_mul_pow_of_tempered F.2 hz).of_norm
    have hG := (summable_norm_coeff_mul_pow_of_tempered G.2 hz).of_norm
    rw [← hF.tsum_add hG]
    exact tsum_congr fun n ↦ by rw [map_add, add_mul]
/-- Evaluating at `z = 0` recovers the constant coefficient `F.coeff 0`. -/
@[simp] theorem openDiskEvalHom_zero [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (F : temperedAnalyticSubring E) :
    openDiskEvalHom E 0 (by simp) F = PowerSeries.constantCoeff F.1 := by
  change ∑' n : ℕ, F.1.coeff n * (0 : E) ^ n = PowerSeries.constantCoeff F.1
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro n hn; rw [zero_pow hn, mul_zero]
/-- Evaluating the indeterminate `X` at `z` yields `z`. -/
@[simp] theorem openDiskEvalHom_X [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (z : E) (hz : ‖z‖ < 1) :
    openDiskEvalHom E z hz ⟨PowerSeries.X, 0, le_rfl, isLogGrowthSeries_X le_rfl⟩ = z := by
  change ∑' n : ℕ, (PowerSeries.X : E⟦X⟧).coeff n * z ^ n = z
  rw [tsum_eq_single 1]
  · simp
  · intro n hn
    rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hn, zero_mul]
/-- Evaluating `1 + X` at `z` yields `1 + z`. -/
theorem openDiskEvalHom_one_add_X [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (z : E) (hz : ‖z‖ < 1) :
    openDiskEvalHom E z hz
      ⟨1 + PowerSeries.X, (temperedAnalyticSubring E).add_mem (temperedAnalyticSubring E).one_mem
        ⟨0, le_rfl, isLogGrowthSeries_X le_rfl⟩⟩ = 1 + z := by
  have hsplit : (⟨1 + PowerSeries.X, (temperedAnalyticSubring E).add_mem
      (temperedAnalyticSubring E).one_mem ⟨0, le_rfl, isLogGrowthSeries_X le_rfl⟩⟩ :
      temperedAnalyticSubring E) =
      1 + ⟨PowerSeries.X, 0, le_rfl, isLogGrowthSeries_X le_rfl⟩ := Subtype.ext rfl
  rw [hsplit, map_add, map_one, openDiskEvalHom_X]
/-- Evaluating a constant series `C a` at `z` yields `a`. -/
@[simp] theorem openDiskEvalHom_C [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (z : E) (hz : ‖z‖ < 1) (a : E) :
    openDiskEvalHom E z hz ⟨PowerSeries.C a, 0, le_rfl, isLogGrowthSeries_C le_rfl a⟩ = a := by
  change ∑' n : ℕ, (PowerSeries.C a : E⟦X⟧).coeff n * z ^ n = a
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m => rw [PowerSeries.coeff_succ_C, zero_mul]
/-- Evaluating a polynomial `P : E[X]` via `openDiskEvalHom E z hz` coincides with
`Polynomial.eval z P`. -/
theorem openDiskEvalHom_polynomial [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (z : E) (hz : ‖z‖ < 1) (P : E[X]) :
    openDiskEvalHom E z hz
      ⟨(P : E⟦X⟧), 0, le_rfl, isLogGrowthSeries_zero_of_polynomial P⟩ = P.eval z := by
  change ∑' n : ℕ, ((P : E⟦X⟧).coeff n) * z ^ n = P.eval z
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_coe]
  · intro n hn
    have hlt : P.natDegree < n := by simp only [Finset.mem_range] at hn; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
/-- Evaluating `X^s * G` at `z` factors out `z^s`. -/
theorem openDiskEvalHom_X_pow_mul [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (z : E) (hz : ‖z‖ < 1) (s : ℕ) (G : temperedAnalyticSubring E) :
    openDiskEvalHom E z hz
      ⟨PowerSeries.X ^ s * G.1, (temperedAnalyticSubring E).mul_mem
        ((temperedAnalyticSubring E).pow_mem ⟨0, le_rfl, isLogGrowthSeries_X le_rfl⟩ s) G.2⟩ =
      z ^ s * openDiskEvalHom E z hz G := by
  have hmul : (⟨PowerSeries.X ^ s * G.1, (temperedAnalyticSubring E).mul_mem
      ((temperedAnalyticSubring E).pow_mem ⟨0, le_rfl, isLogGrowthSeries_X le_rfl⟩ s) G.2⟩ :
      temperedAnalyticSubring E) =
      (⟨PowerSeries.X, 0, le_rfl, isLogGrowthSeries_X le_rfl⟩ :
        temperedAnalyticSubring E) ^ s * G := Subtype.ext rfl
  rw [hmul, map_mul, map_pow, openDiskEvalHom_X]
/-- **All-Prime Cyclotomic Disk Lemma** (including $p = 2$): in any ultrametric normed field `E`
with `‖(p : E)‖ < 1`, EVERY $p^n$-th root of unity $\zeta$ (`ζ ^ (p ^ n) = 1`) satisfies
`‖ζ - 1‖ < 1`. -/
theorem norm_sub_one_lt_one_of_prime_pow_root [NormedField E] [IsUltrametricDist E]
    {p : ℕ} [hp : Fact p.Prime] (hpE : ‖(p : E)‖ < 1) {n : ℕ} {ζ : E}
    (hζ : ζ ^ (p ^ n) = 1) : ‖ζ - 1‖ < 1 := by
  by_contra hge
  push Not at hge
  have hstep : ∀ w : E, 1 ≤ ‖w‖ → 1 ≤ ‖(1 + w) ^ p - 1‖ := by
    intro w hw
    have hbin : (1 + w) ^ p - 1 =
        w ^ p + ∑ i ∈ Finset.Ico 1 p, ((p.choose i : ℕ) : E) * w ^ i := by
      rw [add_comm 1 w, add_pow, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.out.pos]
      have h0 : w ^ 0 * (1 : E) ^ (p - 0) * ((p.choose 0 : ℕ) : E) = 1 := by simp
      have hp' : w ^ p * (1 : E) ^ (p - p) * ((p.choose p : ℕ) : E) = w ^ p := by simp
      rw [h0, hp']
      have hmid : ∑ i ∈ Finset.Ico 1 p, w ^ i * (1 : E) ^ (p - i) * ((p.choose i : ℕ) : E) =
          ∑ i ∈ Finset.Ico 1 p, ((p.choose i : ℕ) : E) * w ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_comm]
      rw [hmid]; ring
    have hlt : ‖∑ i ∈ Finset.Ico 1 p, ((p.choose i : ℕ) : E) * w ^ i‖ < ‖w ^ p‖ := by
      have hB : 0 ≤ ‖(p : E)‖ * ‖w‖ ^ p := mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      have hle : ‖∑ i ∈ Finset.Ico 1 p, ((p.choose i : ℕ) : E) * w ^ i‖ ≤ ‖(p : E)‖ * ‖w‖ ^ p := by
        refine norm_finset_sum_le_of_forall_le _ _ hB fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hip : i < p := (Finset.mem_Ico.mp hi).2
        obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp.out (by omega) hip
        have hch : ‖((p.choose i : ℕ) : E)‖ ≤ ‖(p : E)‖ := by
          rw [hq, Nat.cast_mul, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_natCast_le_one_of_ultra (by simp) q)
        have hwi : ‖w‖ ^ i ≤ ‖w‖ ^ p := pow_le_pow_right₀ hw (le_of_lt hip)
        calc ‖((p.choose i : ℕ) : E) * w ^ i‖
            = ‖((p.choose i : ℕ) : E)‖ * ‖w‖ ^ i := by rw [norm_mul, norm_pow]
          _ ≤ ‖(p : E)‖ * ‖w‖ ^ p :=
              mul_le_mul hch hwi (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
      have hwp_pos : 0 < ‖w‖ ^ p := pow_pos (lt_of_lt_of_le zero_lt_one hw) p
      calc ‖∑ i ∈ Finset.Ico 1 p, ((p.choose i : ℕ) : E) * w ^ i‖
          ≤ ‖(p : E)‖ * ‖w‖ ^ p := hle
        _ < 1 * ‖w‖ ^ p := mul_lt_mul_of_pos_right hpE hwp_pos
        _ = ‖w ^ p‖ := by rw [one_mul, norm_pow]
    rw [hbin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt),
      max_eq_left (le_of_lt hlt), norm_pow]
    exact one_le_pow₀ hw
  have hind : ∀ k : ℕ, 1 ≤ ‖ζ ^ (p ^ k) - 1‖ := fun k ↦ by
    induction k with
    | zero => simpa using hge
    | succ k ih =>
      have hrew : ζ ^ (p ^ (k + 1)) - 1 = (1 + (ζ ^ (p ^ k) - 1)) ^ p - 1 := by
        rw [add_sub_cancel, ← pow_mul, pow_succ]
      rw [hrew]; exact hstep _ ih
  have hcontra := hind n
  rw [hζ, sub_self, norm_zero] at hcontra; linarith
/-- Exact ultrametric radius of a primitive $p^n$-th root of unity ($n \ge 1$, including $p = 2$):
`‖ζ - 1‖ ^ (p ^ n).totient = ‖(p : E)‖`. -/
theorem norm_sub_one_pow_totient_prime_pow [NormedField E] [IsUltrametricDist E]
    {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n) {ζ : E}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    ‖ζ - 1‖ ^ (p ^ n).totient = ‖(p : E)‖ := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rw [hζ.norm_sub_one_pow_totient]
  have hpow : p ^ n = p ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
  rw [hpow, Polynomial.eval_one_cyclotomic_prime_pow (R := E) (n - 1)]
/-- Convergent cyclotomic root-of-unity evaluation `H_∞(E) →+* E` sending `1 + X ↦ ζ` for any
$p^n$-th root of unity `ζ` in a complete ultrametric field `E` with `‖(p : E)‖ < 1`. -/
@[expose] noncomputable def cyclotomicRootEvalHom (E : Type*) [NormedField E]
    [IsUltrametricDist E] [CompleteSpace E] {p n : ℕ} [Fact p.Prime] (hpE : ‖(p : E)‖ < 1)
    (ζ : E) (hζ : ζ ^ (p ^ n) = 1) : temperedAnalyticSubring E →+* E :=
  openDiskEvalHom E (ζ - 1) (norm_sub_one_lt_one_of_prime_pow_root hpE hζ)
/-- Evaluating `1 + X` under `cyclotomicRootEvalHom` recovers the root of unity `ζ`. -/
theorem cyclotomicRootEvalHom_one_add_X [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {p n : ℕ} [Fact p.Prime] (hpE : ‖(p : E)‖ < 1) (ζ : E) (hζ : ζ ^ (p ^ n) = 1) :
    cyclotomicRootEvalHom E hpE ζ hζ
      ⟨1 + PowerSeries.X, (temperedAnalyticSubring E).add_mem (temperedAnalyticSubring E).one_mem
        ⟨0, le_rfl, isLogGrowthSeries_X le_rfl⟩⟩ = ζ := by
  rw [cyclotomicRootEvalHom, openDiskEvalHom_one_add_X, add_sub_cancel]
/-- Every $p^n$-th root of unity annihilates `ω_n(X) = (1 + X)^{p^n} - 1` under
`cyclotomicRootEvalHom`. -/
theorem cyclotomicRootEvalHom_omegaSeries [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {p n : ℕ} [Fact p.Prime] (hpE : ‖(p : E)‖ < 1) (ζ : E) (hζ : ζ ^ (p ^ n) = 1) :
    cyclotomicRootEvalHom E hpE ζ hζ
      ⟨Iwasawa.omegaSeries p E n, 0, le_rfl, mem_boundedGrowthSubring.mp <| by
        rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one]
        exact (boundedGrowthSubring E).sub_mem
          ((boundedGrowthSubring E).pow_mem
            ((boundedGrowthSubring E).add_mem (boundedGrowthSubring E).one_mem
              (mem_boundedGrowthSubring.mpr (isLogGrowthSeries_X le_rfl))) (p ^ n))
          (boundedGrowthSubring E).one_mem⟩ = 0 := by
  let x1 : temperedAnalyticSubring E :=
    ⟨1 + PowerSeries.X, (temperedAnalyticSubring E).add_mem (temperedAnalyticSubring E).one_mem
      ⟨0, le_rfl, isLogGrowthSeries_X le_rfl⟩⟩
  have heq : (⟨Iwasawa.omegaSeries p E n, 0, le_rfl, mem_boundedGrowthSubring.mp <| by
        rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one]
        exact (boundedGrowthSubring E).sub_mem
          ((boundedGrowthSubring E).pow_mem
            ((boundedGrowthSubring E).add_mem (boundedGrowthSubring E).one_mem
              (mem_boundedGrowthSubring.mpr (isLogGrowthSeries_X le_rfl))) (p ^ n))
          (boundedGrowthSubring E).one_mem⟩ : temperedAnalyticSubring E) = x1 ^ (p ^ n) - 1 :=
    Subtype.ext (Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one p E n)
  rw [heq, map_sub, map_pow, map_one, cyclotomicRootEvalHom_one_add_X, hζ, sub_self]

/-! ### Section 3: Finite-Slope Admissibility $v_p(\alpha_p) < k - 1$ (Ordinary & Supersingular) -/

/-- Non-archimedean $p$-adic slope $v_p(\alpha) = -\log \|\alpha\| / \log p$ in a normed field `E`
normalized so that `‖(p : E)‖ = (p : ℝ)⁻¹`. -/
@[expose] noncomputable def padicSlope (p : ℕ) {E : Type*} [NormedField E] (α : E) : ℝ :=
  -Real.log ‖α‖ / Real.log (p : ℝ)
/-- Amice--Vélu / Perrin-Riou / Colmez finite-slope admissibility for a weight-$k$ Frobenius root
$\alpha_p \in E$: $\alpha_p \ne 0$ and $0 \le v_p(\alpha_p) < k - 1$. Covers BOTH ordinary
($v_p(\alpha_p) = 0$) and supersingular/non-ordinary ($0 < v_p(\alpha_p) < k - 1$) primes,
including $p = 2$. -/
@[expose] def IsFiniteSlopeRoot (p k : ℕ) {E : Type*} [NormedField E] (α : E) : Prop :=
  α ≠ 0 ∧ 0 ≤ padicSlope p α ∧ padicSlope p α < (k : ℝ) - 1
/-- Slope-norm equivalence: for `p.Prime` and `α ≠ 0`, `padicSlope p α < r ↔ (p : ℝ)^(-r) < ‖α‖`. -/
theorem padicSlope_lt_iff_norm_gt [NormedField E] {p : ℕ} [hp : Fact p.Prime] {α : E}
    (hα : α ≠ 0) (r : ℝ) :
    padicSlope p α < r ↔ (p : ℝ) ^ (-r) < ‖α‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [padicSlope, div_lt_iff₀ hlogp]
  constructor
  · intro h
    have hlog : Real.log ((p : ℝ) ^ (-r)) < Real.log ‖α‖ := by
      rw [Real.log_rpow (by positivity)]; linarith
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by positivity) _) hnorm_pos).mp hlog
  · intro h
    have hlog : Real.log ((p : ℝ) ^ (-r)) < Real.log ‖α‖ :=
      (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by positivity) _) hnorm_pos).mpr h
    rw [Real.log_rpow (by positivity)] at hlog; linarith
/-- Nonnegativity of `padicSlope p α` is equivalent to integrality `‖α‖ ≤ 1` for `α ≠ 0`. -/
theorem padicSlope_nonneg_iff_norm_le_one [NormedField E] {p : ℕ} [hp : Fact p.Prime] {α : E}
    (hα : α ≠ 0) :
    0 ≤ padicSlope p α ↔ ‖α‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [padicSlope, le_div_iff₀ hlogp, zero_mul, Left.nonneg_neg_iff]
  exact Real.log_nonpos_iff (le_of_lt hnorm_pos)
/-- Exact norm reconstruction `‖α‖ = (p : ℝ) ^ (-padicSlope p α)` for `α ≠ 0`. -/
theorem norm_eq_rpow_neg_padicSlope [NormedField E] {p : ℕ} [hp : Fact p.Prime] {α : E}
    (hα : α ≠ 0) :
    ‖α‖ = (p : ℝ) ^ (-padicSlope p α) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [Real.rpow_def_of_pos (by positivity), padicSlope]
  have hexp : Real.log (p : ℝ) * -(-Real.log ‖α‖ / Real.log (p : ℝ)) = Real.log ‖α‖ := by
    field_simp
  rw [hexp, Real.exp_log hnorm_pos]
/-- Ordinary Frobenius unit (`‖α‖ = 1`) has slope `0` and satisfies `IsFiniteSlopeRoot p k α`
for every weight `k ≥ 2` and every prime `p` (including `p = 2`). -/
theorem isFiniteSlopeRoot_of_norm_eq_one [NormedField E] {p k : ℕ} (hk : 2 ≤ k)
    {α : E} (hα : ‖α‖ = 1) :
    padicSlope p α = 0 ∧ IsFiniteSlopeRoot p k α := by
  have hne : α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hα; norm_num at hα
  have hslope : padicSlope p α = 0 := by simp [padicSlope, hα]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨hslope, hne, by rw [hslope], by rw [hslope]; linarith⟩
/-- Integer prime powers `p ^ s` in a field with `‖(p : E)‖ = (p : ℝ)⁻¹` have exact slope `s`. -/
theorem padicSlope_prime_pow [NormedField E] {p : ℕ} [hp : Fact p.Prime]
    (hpnorm : ‖(p : E)‖ = (p : ℝ)⁻¹) (s : ℕ) :
    padicSlope p ((p : E) ^ s) = (s : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  rw [padicSlope, norm_pow, hpnorm, Real.log_pow, Real.log_inv]
  field_simp
/-- **Supersingular Half-Weight Slope Admissibility** (all primes `p` including `p = 2`, all
weights `k ≥ 2`): if `‖α ^ 2‖ = (p : ℝ) ^ (-((k - 1 : ℕ) : ℝ))`, then
`padicSlope p α = ((k : ℝ) - 1) / 2` and `IsFiniteSlopeRoot p k α` holds strictly. -/
theorem padicSlope_supersingular_half_weight [NormedField E] {p k : ℕ} [hp : Fact p.Prime]
    (hk : 2 ≤ k) {α : E} (hsq : ‖α ^ 2‖ = (p : ℝ) ^ (-((k - 1 : ℕ) : ℝ))) :
    padicSlope p α = ((k : ℝ) - 1) / 2 ∧ IsFiniteSlopeRoot p k α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  have hne : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num), norm_zero] at hsq
    exact ne_of_gt (Real.rpow_pos_of_pos hp_pos _) hsq.symm
  have hnorm_sq : ‖α‖ ^ 2 = (p : ℝ) ^ (-((k - 1 : ℕ) : ℝ)) := by simpa [norm_pow] using hsq
  have hlog : 2 * Real.log ‖α‖ = -((k - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have := congrArg Real.log hnorm_sq
    rw [Real.log_pow, Real.log_rpow hp_pos] at this
    simpa using this
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hslope : padicSlope p α = ((k : ℝ) - 1) / 2 := by
    rw [padicSlope]
    have hlog' : Real.log ‖α‖ = -(((k : ℝ) - 1) / 2) * Real.log (p : ℝ) := by
      rw [hcast] at hlog; linarith
    rw [hlog']; field_simp
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact ⟨hslope, hne, by rw [hslope]; linarith, by rw [hslope]; linarith⟩
/-- **Amice--Vélu / Colmez Logarithmic Growth Bound**: if `F : E⟦X⟧` satisfies the finite-slope
$\alpha_p$-stabilized bound `‖F.coeff n‖ ≤ C * ‖α‖ ^ (-(Nat.log p (n + 1) : ℤ))` for
`IsFiniteSlopeRoot p k α`, then `F` belongs to $\mathcal{H}_{v_p(\alpha)}(\Gamma)$ AND strictly
inside $\mathcal{H}_{k-1}(\Gamma)$. -/
theorem mem_temperedGrowthSpace_of_alpha_slope_bound [NormedField E] [IsUltrametricDist E]
    {p k : ℕ} [hp : Fact p.Prime] {α : E} (hα : IsFiniteSlopeRoot p k α)
    {F : E⟦X⟧} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, ‖F.coeff n‖ ≤ C * ‖α‖ ^ (-(Nat.log p (n + 1) : ℤ))) :
    F ∈ temperedGrowthSpace E (padicSlope p α) hα.2.1 ∧
      F ∈ temperedGrowthSpace E ((k : ℝ) - 1) (hα.2.1.trans (le_of_lt hα.2.2)) := by
  have hmem : F ∈ temperedGrowthSpace E (padicSlope p α) hα.2.1 := by
    refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    have hpow_le : (p : ℝ) ^ (Nat.log p (n + 1)) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self p (Nat.succ_ne_zero n)
    have hnorm : ‖α‖ = (p : ℝ) ^ (-padicSlope p α) :=
      norm_eq_rpow_neg_padicSlope (p := p) hα.1
    have h1 : ‖α‖ ^ (-(Nat.log p (n + 1) : ℤ)) =
        ((p : ℝ) ^ (Nat.log p (n + 1))) ^ (padicSlope p α) := by
      rw [hnorm, zpow_neg, zpow_natCast,
        ← Real.rpow_natCast ((p : ℝ) ^ (-padicSlope p α)),
        ← Real.rpow_mul (le_of_lt hp_pos), ← Real.rpow_neg (le_of_lt hp_pos), neg_mul, neg_neg,
        ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (le_of_lt hp_pos), mul_comm]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hpow_le hα.2.1
  exact ⟨hmem, temperedGrowthSpace_mono hα.2.1 (le_of_lt hα.2.2) hmem⟩

end BoundedGrowthSpace

/-! ### Section 4: Concrete Crystalline Perrin-Riou--Coleman Regulator -/

section CrystallineRegulator

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- **Concrete Scalar Crystalline Coleman--Perrin-Riou Regulator**: composes Perrin-Riou's
constructive `bigLogarithm M hM` with a dual-differential functional `ω : D →ₗ[K] K` to produce
an explicit formal power series in `K⟦X⟧`. -/
@[expose] noncomputable def crystallineColemanRegulator (M : CrystallinePhiModule K D)
    (hM : M.IsSlopeRegular) (ω : D →ₗ[K] K) : FormalDSeries D →ₗ[K] K⟦X⟧ where
  toFun F := PowerSeries.mk (fun n ↦ ω ((bigLogarithm M hM F).coeff n))
  map_add' F G := by
    ext n; simp only [PowerSeries.coeff_mk, map_add, FormalDSeries.add_coeff]
  map_smul' c F := by
    ext n
    simp only [PowerSeries.coeff_mk, map_smul, FormalDSeries.smul_coeff, RingHom.id_apply,
      smul_eq_mul]
/-- The `n`-th coefficient of `crystallineColemanRegulator M hM ω F` is
`ω ((bigLogarithm M hM F).coeff n)`. -/
@[simp] theorem coeff_crystallineColemanRegulator (M : CrystallinePhiModule K D)
    (hM : M.IsSlopeRegular) (ω : D →ₗ[K] K) (F : FormalDSeries D) (n : ℕ) :
    (crystallineColemanRegulator M hM ω F).coeff n = ω ((bigLogarithm M hM F).coeff n) := by
  simp [crystallineColemanRegulator]

private theorem constantCoeff_iterate_scalarTateDiff_mk (ω : D →ₗ[K] K) (m : ℕ)
    (G : FormalDSeries D) :
    PowerSeries.constantCoeff ((scalarTateDiff K)^[m] (PowerSeries.mk (fun n ↦ ω (G.coeff n)))) =
      ω (evalTwist K D m G) := by
  have hstep : ∀ (t : ℕ) (H : FormalDSeries D),
      PowerSeries.mk (fun n ↦ ω (((tateDiffOp K D)^[t] H).coeff n)) =
        (scalarTateDiff K)^[t] (PowerSeries.mk (fun n ↦ ω (H.coeff n))) := by
    intro t
    induction t with
    | zero => intro H; rfl
    | succ t ih =>
      intro H
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      ext n
      rw [PowerSeries.coeff_mk, coeff_scalarTateDiff, coeff_tateDiffOp]
      simp only [PowerSeries.coeff_mk, map_add, map_smul, smul_eq_mul]
  rw [← hstep m G, PowerSeries.constantCoeff_mk]
  have hev : evalTwist K D m G = ((tateDiffOp K D)^[m] G).coeff 0 := by
    have hpow : ∀ t : ℕ, (tateDiffOp K D ^ t) G = (tateDiffOp K D)^[t] G := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    change (((tateDiffOp K D ^ m) G).coeff 0) = _
    rw [hpow m]
  rw [hev]
/-- For an `α`-eigenvector dual functional `ω` (`∀ d, ω (M.frobenius d) = α * ω d`), the
`j`-th Mahler--Tate twist specialization (`j ≥ 1`) of `crystallineColemanRegulator M hM ω F`
recovers the exact crystalline Euler factor
`(1 - p^(-j) α)⁻¹ * (1 - p^(j - 1) α⁻¹) * ω (evalTwist K D j F)`. -/
theorem crystallineColemanRegulator_evalTwist_eigenvector (M : CrystallinePhiModule K D)
    (hM : M.IsSlopeRegular) (ω : D →ₗ[K] K) {α : K} (hα : α ≠ 0)
    (hω : ∀ d : D, ω (M.frobenius d) = α * ω d)
    {j : ℕ} (hj : 1 ≤ j) (u_j : D ≃ₗ[K] D) (hu : u_j.toLinearMap = eulerDenomEnd M j)
    (heul : 1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α ≠ 0) (F : FormalDSeries D) :
    PowerSeries.constantCoeff ((scalarTateDiff K)^[j] (crystallineColemanRegulator M hM ω F)) =
      (1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α)⁻¹ *
        (1 - M.primeUnit.val ^ (j - 1) * α⁻¹) * ω (evalTwist K D j F) := by
  have hω_inv : ∀ d : D, ω (M.frobenius.symm d) = α⁻¹ * ω d := fun d ↦ by
    have h1 := hω (M.frobenius.symm d)
    rw [M.frobenius.apply_symm_apply] at h1
    calc ω (M.frobenius.symm d) = α⁻¹ * (α * ω (M.frobenius.symm d)) := by
          rw [inv_mul_cancel_left₀ hα]
      _ = α⁻¹ * ω d := by rw [← h1]
  have hω_denom : ∀ d : D, ω (u_j d) = (1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α) * ω d := fun d ↦ by
    have h1 : u_j d = d - ((M.primeUnit⁻¹ : Kˣ).val ^ j) • M.frobenius d := by
      have h2 : u_j d = eulerDenomEnd M j d := by rw [← hu]; rfl
      exact h2
    rw [h1, map_sub, map_smul, hω, smul_eq_mul]; ring
  have hω_uinv : ∀ d : D, ω (u_j.symm d) = (1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α)⁻¹ * ω d :=
    fun d ↦ by
      have h1 := hω_denom (u_j.symm d)
      rw [u_j.apply_symm_apply] at h1
      calc ω (u_j.symm d) = (1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α)⁻¹ *
            ((1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α) * ω (u_j.symm d)) := by
            rw [inv_mul_cancel_left₀ heul]
        _ = (1 - (M.primeUnit⁻¹ : Kˣ).val ^ j * α)⁻¹ * ω d := by rw [← h1]
  have hexp : ((M.primeUnit ^ ((j : ℤ) - 1) : Kˣ).val : K) = M.primeUnit.val ^ (j - 1) := by
    have hsub : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := (Nat.cast_sub hj).symm
    rw [hsub, zpow_natCast, Units.val_pow_eq_pow_val]
  have hω_numer : ∀ d : D, ω (eulerNumerEnd M j d) =
      (1 - M.primeUnit.val ^ (j - 1) * α⁻¹) * ω d := fun d ↦ by
    change ω (d - ((M.primeUnit ^ ((j : ℤ) - 1) : Kˣ).val) • M.frobenius.symm d) = _
    rw [hexp, map_sub, map_smul, hω_inv, smul_eq_mul]; ring
  have hlhs : PowerSeries.constantCoeff ((scalarTateDiff K)^[j]
      (crystallineColemanRegulator M hM ω F)) = ω (evalTwist K D j (bigLogarithm M hM F)) :=
    constantCoeff_iterate_scalarTateDiff_mk ω j (bigLogarithm M hM F)
  rw [hlhs, evalTwist_bigLogarithm M hM hj u_j hu F]
  change ω (u_j.symm (eulerNumerEnd M j (evalTwist K D j F))) = _
  rw [hω_uinv, hω_numer, mul_assoc]
/-- **Bloch--Kato `exp*` Recovery at Critical Twists**: pairing `crystallineColemanRegulator` with
a `CrystallineDualPair` whose Frobenius coincides with `M.frobenius` recovers `bkDualExp` on
every critical twist `1 ≤ j ≤ k - 1` (`j + 1 ≤ k`). -/
theorem crystallineColemanRegulator_recovers_bkDualExp [CharZero K] {D' : Type*}
    [AddCommGroup D'] [Module K D'] (M : CrystallinePhiModule K D) (hM : M.IsSlopeRegular)
    (P : CrystallineDualPair K D D') (hphi : P.phi = M.frobenius) (hpU : P.pUnit = M.primeUnit)
    (ω : D →ₗ[K] K) {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (u_j : D ≃ₗ[K] D) (hu : u_j.toLinearMap = eulerDenomEnd M j) (F : FormalDSeries D) :
    (((j - 1).factorial : K)⁻¹) *
        PowerSeries.constantCoeff ((scalarTateDiff K)^[j] (crystallineColemanRegulator M hM ω F)) =
      (((j - 1).factorial : K)⁻¹) * ω (bkDualExp P (j : ℤ) u_j (evalTwist K D j F)) ∧
      ω (criticalRegulator M j u_j (evalTwist K D j F)) =
        (((j - 1).factorial : K)⁻¹) * ω (bkDualExp P (j : ℤ) u_j (evalTwist K D j F)) := by
  have hbk_eq : bkDualExp P (j : ℤ) u_j = syntomicTwistRegulator M j u_j := by
    ext d
    change u_j.symm (frobInvSub P (j : ℤ) d) =
      u_j.symm (d - ((M.primeUnit ^ ((j : ℤ) - 1) : Kˣ).val) • M.frobenius.symm d)
    congr 1
    rw [frobInvSub_apply, hphi, hpU]
  have hcrit := (criticalRegulator_bigLogarithm_eq M hM hj hjk u_j hu F).1
  have h1 : PowerSeries.constantCoeff ((scalarTateDiff K)^[j]
      (crystallineColemanRegulator M hM ω F)) =
      ω (bkDualExp P (j : ℤ) u_j (evalTwist K D j F)) := by
    rw [hbk_eq, ← evalTwist_bigLogarithm M hM hj u_j hu F]
    exact constantCoeff_iterate_scalarTateDiff_mk ω j (bigLogarithm M hM F)
  refine ⟨congrArg ((((j - 1).factorial : K)⁻¹) * ·) h1, ?_⟩
  rw [← hcrit, map_smul, smul_eq_mul, ← h1]
  exact congrArg ((((j - 1).factorial : K)⁻¹) * ·)
    (constantCoeff_iterate_scalarTateDiff_mk ω j (bigLogarithm M hM F)).symm

end CrystallineRegulator

/-! ### Section 5: Concrete Iwasawa-Tower Coleman Regulator & `ColemanReciprocityBridge` -/

section ConcreteTowerBridge

variable {p : ℕ} [hp : Fact p.Prime] {O : Type*} [CommRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsNoetherianRing O]
  (hp_mem : (p : O) ∈ maximalIdeal O)
  {H_Iw : Type*} [AddCommGroup H_Iw] [Module O⟦X⟧ H_Iw]
  (Φ : ∀ n : ℕ, H_Iw →+ MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))
  (hΦ_smul : ∀ (n : ℕ) (F : O⟦X⟧) (x : H_Iw),
    Φ n (F • x) = TauCeti.Iwasawa.levelCoordinate hp_mem n F * Φ n x)
  (hΦ_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (x : H_Iw),
    TauCeti.Iwasawa.levelTransition p O hmn (Φ n x) = Φ m x)
/-- **Concrete Iwasawa-Tower Coleman Regulator Homomorphism**: given an `O⟦X⟧`-module `H_Iw` and
a compatible projective family of finite-layer maps
`Φ n : H_Iw →+ MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))` equivariant with respect to
`TauCeti.Iwasawa.levelCoordinate hp_mem n`, assembles the unique genuine `O⟦X⟧`-linear Coleman
homomorphism `H_Iw →ₗ[O⟦X⟧] O⟦X⟧` via `(TauCeti.Iwasawa.iwasawaCoordinateEquiv hp_mem).symm`. -/
@[expose] noncomputable def iwasawaTowerColemanHom : H_Iw →ₗ[O⟦X⟧] O⟦X⟧ where
  toFun x := (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp_mem).symm
    ⟨fun n ↦ Φ n x, TauCeti.Iwasawa.mem_levelLimit.mpr fun _ _ hmn ↦ hΦ_compat hmn x⟩
  map_add' x y := by
    apply (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp_mem).injective
    apply Subtype.ext; funext n
    simp only [AlgEquiv.apply_symm_apply, map_add, Subalgebra.coe_add, Pi.add_apply]
  map_smul' F x := by
    apply (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp_mem).injective
    apply Subtype.ext; funext n
    simp only [AlgEquiv.apply_symm_apply, RingHom.id_apply, smul_eq_mul, map_mul,
      Subalgebra.coe_mul, Pi.mul_apply, TauCeti.Iwasawa.coe_iwasawaCoordinateEquiv_apply,
      TauCeti.Iwasawa.iwasawaCoordinate_apply]
    exact hΦ_smul n F x
/-- At every finite layer `n`, reducing `iwasawaTowerColemanHom` via `levelCoordinate` recovers
the exact layer-`n` map `Φ n`. -/
@[simp] theorem levelCoordinate_iwasawaTowerColemanHom (x : H_Iw) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp_mem n
      (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat x) = Φ n x :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp_mem
    ⟨fun k ↦ Φ k x, TauCeti.Iwasawa.mem_levelLimit.mpr fun _ _ hmn ↦ hΦ_compat hmn x⟩ n
/-- Layer-`0` constant term of `iwasawaTowerColemanHom` equals the `[0]`-coefficient of `Φ 0 x`. -/
theorem constantCoeff_iwasawaTowerColemanHom (x : H_Iw) :
    MonoidAlgebra.single (1 : Multiplicative (ZMod (p ^ 0)))
      (PowerSeries.constantCoeff (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat x)) =
      Φ 0 x := by
  rw [← TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff hp_mem]
  exact levelCoordinate_iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat x 0
/-- Injectivity criterion for `iwasawaTowerColemanHom`: injective whenever the joint kernel across
all finite layers `n` is trivial. -/
theorem iwasawaTowerColemanHom_injective (hinj : ∀ x : H_Iw, (∀ n : ℕ, Φ n x = 0) → x = 0) :
    Function.Injective (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ hinj x fun n ↦ ?_
  rw [← levelCoordinate_iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat x n, hx, map_zero]
/-- **Concrete Instantiation of `ColemanPerrinRiou.ColemanReciprocityBridge`**: wires
`iwasawaTowerColemanHom` directly into `ColemanReciprocityBridge O ϖ H1_glob H_Iw`
from a faithful finite-layer Coleman tower with `ϖ^c` cokernel bound. -/
@[expose] noncomputable def colemanReciprocityBridgeOfTower (ϖ : O)
    {H1_glob : Type*} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
    (locSing : H1_glob →ₗ[O⟦X⟧] H_Iw)
    (hinj : ∀ x : H_Iw, (∀ n : ℕ, Φ n x = 0) → x = 0) (cokerExp : ℕ)
    (hpow : ∃ x : H_Iw, ∀ n : ℕ,
      Φ n x = MonoidAlgebra.single (1 : Multiplicative (ZMod (p ^ n))) (ϖ ^ cokerExp))
    (zetaElem : H1_glob) :
    ColemanReciprocityBridge O ϖ H1_glob H_Iw where
  locSing := locSing
  colMap := iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat
  colMap_injective := iwasawaTowerColemanHom_injective hp_mem Φ hΦ_smul hΦ_compat hinj
  cokerExp := cokerExp
  pow_uniformizer_mem_range := by
    obtain ⟨x, hx⟩ := hpow
    refine ⟨x, ?_⟩
    apply (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp_mem).injective
    apply Subtype.ext; funext n
    simp only [TauCeti.Iwasawa.coe_iwasawaCoordinateEquiv_apply,
      TauCeti.Iwasawa.iwasawaCoordinate_apply, levelCoordinate_iwasawaTowerColemanHom, hx n]
    have hC : PowerSeries.C (ϖ ^ cokerExp) = (ϖ ^ cokerExp) • (1 : O⟦X⟧) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [hC, map_smul, map_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]
  zetaElem := zetaElem
/-- The `pAdicLSeries` of `colemanReciprocityBridgeOfTower` reduces at every finite layer `n`
to `Φ n (locSing zetaElem)`. -/
theorem levelCoordinate_colemanReciprocityBridgeOfTower_pAdicLSeries (ϖ : O)
    {H1_glob : Type*} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
    (locSing : H1_glob →ₗ[O⟦X⟧] H_Iw)
    (hinj : ∀ x : H_Iw, (∀ n : ℕ, Φ n x = 0) → x = 0) (cokerExp : ℕ)
    (hpow : ∃ x : H_Iw, ∀ n : ℕ,
      Φ n x = MonoidAlgebra.single (1 : Multiplicative (ZMod (p ^ n))) (ϖ ^ cokerExp))
    (zetaElem : H1_glob) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp_mem n
      (colemanReciprocityBridgeOfTower hp_mem Φ hΦ_smul hΦ_compat ϖ locSing hinj
        cokerExp hpow zetaElem).pAdicLSeries = Φ n (locSing zetaElem) :=
  levelCoordinate_iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat (locSing zetaElem) n

end ConcreteTowerBridge

section ConcreteTowerSelmerCancellation

/-- **Rubin--Kato Torsion & One-Sided Iwasawa Main Conjecture for the Concrete Tower Bridge**:
assembles `PoitouTateSelmerSequence` on `colemanReciprocityBridgeOfTower` and chains directly into
`ColemanPerrinRiou.rubinKato_cotorsion_and_charIdeal_dvd`, deducing `locSing`-injectivity,
finitely generated `O⟦X⟧`-torsion (`Module.Finite` and `Module.IsTorsion`) of $X_\infty$, and
$\mathrm{char}(X_\infty)\Lambda[1/\varpi] \mid (L_p)\Lambda[1/\varpi]$ from nonvanishing at any
single finite layer `Φ n (locSing zetaElem) ≠ 0`. -/
theorem colemanReciprocityBridgeOfTower_cotorsion_and_charIdeal_dvd
    {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (hp_mem : (p : O) ∈ maximalIdeal O) {ϖ : O} (hϖ : Irreducible ϖ)
    {H1_glob H1_loc_sing X_inf X_str : Type*}
    [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
    [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]
    [AddCommGroup X_inf] [Module O⟦X⟧ X_inf]
    [AddCommGroup X_str] [Module O⟦X⟧ X_str]
    (locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing)
    (Φ : ∀ n : ℕ, H1_loc_sing →+ MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))
    (hΦ_smul : ∀ (n : ℕ) (F : O⟦X⟧) (x : H1_loc_sing),
      Φ n (F • x) = TauCeti.Iwasawa.levelCoordinate hp_mem n F * Φ n x)
    (hΦ_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (x : H1_loc_sing),
      TauCeti.Iwasawa.levelTransition p O hmn (Φ n x) = Φ m x)
    (hinj : ∀ x : H1_loc_sing, (∀ n : ℕ, Φ n x = 0) → x = 0) (cokerExp : ℕ)
    (hpow : ∃ x : H1_loc_sing, ∀ n : ℕ,
      Φ n x = MonoidAlgebra.single (1 : Multiplicative (ZMod (p ^ n))) (ϖ ^ cokerExp))
    (zetaElem : H1_glob)
    (ptBoundary : H1_loc_sing →ₗ[O⟦X⟧] X_inf) (strictProj : X_inf →ₗ[O⟦X⟧] X_str)
    (hexact1 : Function.Exact locSing ptBoundary)
    (hexact2 : Function.Exact ptBoundary strictProj)
    (hsurj : Function.Surjective strictProj)
    [Module.Finite O⟦X⟧ X_str]
    {ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧} (hι_glob : Function.Injective ι_glob)
    (hXstr : Module.IsTorsion O⟦X⟧ X_str)
    (hLayer_ne : ∃ n : ℕ, Φ n (locSing zetaElem) ≠ 0)
    (hEuler : Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) ∣
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ (H1_glob ⧸ Submodule.span O⟦X⟧ {zetaElem}))) :
    let D := colemanReciprocityBridgeOfTower hp_mem Φ hΦ_smul hΦ_compat ϖ locSing hinj
      cokerExp hpow zetaElem
    Function.Injective locSing ∧ Module.Finite O⟦X⟧ X_inf ∧ Module.IsTorsion O⟦X⟧ X_inf ∧
      (Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf) ∣
        Ideal.span {algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) D.pAdicLSeries}) := by
  intro D
  let S : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str :=
    { toColemanReciprocityBridge := D
      ptBoundary := ptBoundary
      strictProj := strictProj
      exact_locSing_ptBoundary := hexact1
      exact_ptBoundary_strictProj := hexact2
      strictProj_surjective := hsurj }
  have hLp_ne : S.pAdicLSeries ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hLayer_ne
    have h1 := levelCoordinate_colemanReciprocityBridgeOfTower_pAdicLSeries
      hp_mem Φ hΦ_smul hΦ_compat ϖ locSing hinj cokerExp hpow zetaElem n
    rw [show D.pAdicLSeries = S.pAdicLSeries from rfl, h0, map_zero] at h1
    exact hn h1.symm
  exact rubinKato_cotorsion_and_charIdeal_dvd S hι_glob hϖ hLp_ne hXstr hEuler

end ConcreteTowerSelmerCancellation

/-! ### Section 6: Finite-Order Cyclotomic Character Specialization, Euler Factors, & Gauss Sums -/

section FiniteOrderCharacterSpecialization

/-- Additive character `ψ_ζ : ZMod N → R` attached to any `N`-th root of unity `ζ ∈ R`:
`a ↦ ζ ^ a.val`. -/
@[expose] def rootOfUnityAddChar {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (ζ : R) (hζ : ζ ^ N = 1) : AddChar (ZMod N) R where
  toFun a := ζ ^ a.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) N
    calc ζ ^ ((a.val + b.val) % N)
        = (ζ ^ N) ^ ((a.val + b.val) / N) * ζ ^ ((a.val + b.val) % N) := by
          rw [hζ, one_pow, one_mul]
      _ = ζ ^ (N * ((a.val + b.val) / N) + (a.val + b.val) % N) := by
          rw [← pow_mul, ← pow_add]
      _ = ζ ^ (a.val + b.val) := by rw [hdiv]
/-- Evaluation of `rootOfUnityAddChar` at a natural-number cast `k : ZMod N`. -/
@[simp] theorem rootOfUnityAddChar_natCast {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    (ζ : R) (hζ : ζ ^ N = 1) (k : ℕ) :
    rootOfUnityAddChar ζ hζ (k : ZMod N) = ζ ^ k := by
  change ζ ^ ((k : ZMod N).val) = ζ ^ k
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod k N
  calc ζ ^ (k % N) = (ζ ^ N) ^ (k / N) * ζ ^ (k % N) := by rw [hζ, one_pow, one_mul]
    _ = ζ ^ (N * (k / N) + k % N) := by rw [← pow_mul, ← pow_add]
    _ = ζ ^ k := by rw [hdiv]
/-- Group-algebra evaluation ring homomorphism `MonoidAlgebra O (Multiplicative (ZMod N)) →+* E`
induced by a ring homomorphism `ι : O →+* E` and an `N`-th root of unity `ζ ∈ E`, sending
`single (ofAdd a) c ↦ ι c * ζ ^ a.val`. -/
@[expose] noncomputable def groupAlgebraRootEvalHom {O E : Type*} [CommRing O] [CommRing E]
    (ι : O →+* E) {N : ℕ} [NeZero N] (ζ : E) (hζ : ζ ^ N = 1) :
    MonoidAlgebra O (Multiplicative (ZMod N)) →+* E :=
  MonoidAlgebra.liftNCRingHom ι
    { toFun := fun g ↦ rootOfUnityAddChar ζ hζ g.toAdd
      map_one' := by simp [rootOfUnityAddChar]
      map_mul' := fun g h ↦ by
        rw [toAdd_mul]
        exact (rootOfUnityAddChar ζ hζ).map_add_eq_mul' g.toAdd h.toAdd }
    (fun _ _ ↦ Commute.all _ _)
/-- Action of `groupAlgebraRootEvalHom` on a single group element `[a]`. -/
@[simp] theorem groupAlgebraRootEvalHom_single {O E : Type*} [CommRing O] [CommRing E]
    (ι : O →+* E) {N : ℕ} [NeZero N] (ζ : E) (hζ : ζ ^ N = 1) (a : ZMod N) (c : O) :
    groupAlgebraRootEvalHom ι ζ hζ (MonoidAlgebra.single (Multiplicative.ofAdd a) c) =
      ι c * ζ ^ a.val := by
  simp [groupAlgebraRootEvalHom, rootOfUnityAddChar]

private theorem monoidAlgebra_eq_sum_single {O : Type*} [CommRing O] {N : ℕ} [NeZero N]
    (g : MonoidAlgebra O (Multiplicative (ZMod N))) :
    g = ∑ a : ZMod N,
      MonoidAlgebra.single (Multiplicative.ofAdd a) (g.coeff (Multiplicative.ofAdd a)) := by
  apply MonoidAlgebra.coeff_injective
  ext b
  rw [MonoidAlgebra.coeff_sum]
  change g.coeff b = Finsupp.applyAddHom b
    (∑ a : ZMod N,
      (MonoidAlgebra.single (Multiplicative.ofAdd a) (g.coeff (Multiplicative.ofAdd a))).coeff)
  rw [map_sum, Finset.sum_eq_single b.toAdd]
  · simp [ofAdd_toAdd, MonoidAlgebra.coeff_single]
  · intro a _ hab
    change (MonoidAlgebra.single (Multiplicative.ofAdd a) _).coeff b = 0
    have hne : Multiplicative.ofAdd a ≠ b := fun h ↦ hab (by rw [← h, toAdd_ofAdd])
    rw [MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne hne.symm
  · intro hnot; exact absurd (Finset.mem_univ _) hnot
/-- **Analytic-to-Algebraic Cyclotomic Specialization Bridge**: for any complete ultrametric field
`E`, contractive ring homomorphism `ι : O →+* E` from a complete local ring `O` with `p ∈ 𝔪_O`
and `‖(p : E)‖ < 1`, and ANY $p^n$-th root of unity `ζ ∈ E`, convergent open-disk evaluation
`cyclotomicRootEvalHom E` of `PowerSeries.map ι F` agrees identically with the finite-layer
algebraic evaluation `groupAlgebraRootEvalHom ι ζ hζ (levelCoordinate hp_mem n F)`. -/
theorem openDiskEvalHom_map_eq_groupAlgebraRootEvalHom {p n : ℕ} [hp : Fact p.Prime]
    {O E : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (hp_mem : (p : O) ∈ maximalIdeal O) (ι : O →+* E) (hι : ∀ a : O, ‖ι a‖ ≤ 1)
    (hpE : ‖(p : E)‖ < 1) (ζ : E) (hζ : ζ ^ (p ^ n) = 1) (F : O⟦X⟧) :
    have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    cyclotomicRootEvalHom E hpE ζ hζ
      ⟨PowerSeries.map ι F, 0, le_rfl,
        mem_boundedGrowthSubring.mp (map_mem_boundedGrowthSubring_of_norm_le_one ι hι F)⟩ =
      groupAlgebraRootEvalHom ι ζ hζ (TauCeti.Iwasawa.levelCoordinate hp_mem n F) := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let g := TauCeti.Iwasawa.levelCoordinate hp_mem n F
  let P : O[X] := ∑ a : ZMod (p ^ n),
    Polynomial.C (g.coeff (Multiplicative.ofAdd a)) * (1 + Polynomial.X) ^ a.val
  have hP_lev : TauCeti.Iwasawa.levelCoordinate hp_mem n (P : O⟦X⟧) = g := by
    have hP_coe : (P : O⟦X⟧) = ∑ a : ZMod (p ^ n),
        PowerSeries.C (g.coeff (Multiplicative.ofAdd a)) * (1 + PowerSeries.X) ^ a.val := by
      change Polynomial.coeToPowerSeries.ringHom P = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [hP_coe, map_sum]
    have hterm : ∀ a : ZMod (p ^ n),
        TauCeti.Iwasawa.levelCoordinate hp_mem n
          (PowerSeries.C (g.coeff (Multiplicative.ofAdd a)) * (1 + PowerSeries.X) ^ a.val) =
        MonoidAlgebra.single (Multiplicative.ofAdd a) (g.coeff (Multiplicative.ofAdd a)) := by
      intro a
      rw [map_mul, TauCeti.Iwasawa.levelCoordinate_one_add_X_pow]
      have hC : PowerSeries.C (g.coeff (Multiplicative.ofAdd a)) =
          (g.coeff (Multiplicative.ofAdd a)) • (1 : O⟦X⟧) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [hC, map_smul, map_one, smul_mul_assoc, one_mul, ZMod.natCast_zmod_val,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp_rw [hterm]
    exact (monoidAlgebra_eq_sum_single g).symm
  have hker : F - (P : O⟦X⟧) ∈ RingHom.ker (TauCeti.Iwasawa.levelCoordinate hp_mem n) := by
    change TauCeti.Iwasawa.levelCoordinate hp_mem n (F - (P : O⟦X⟧)) = 0
    rw [map_sub, hP_lev, sub_self]
  rw [TauCeti.Iwasawa.ker_levelCoordinate, Ideal.mem_span_singleton] at hker
  obtain ⟨Q, hQ⟩ := hker
  have hF_eq : F = (P : O⟦X⟧) + ((1 + PowerSeries.X) ^ p ^ n - 1) * Q := by linear_combination hQ
  have hmap_poly : PowerSeries.map ι (P : O⟦X⟧) = ((P.map ι : E[X]) : E⟦X⟧) := by
    ext k; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hmap_eq : PowerSeries.map ι F =
      ((P.map ι : E[X]) : E⟦X⟧) + Iwasawa.omegaSeries p E n * PowerSeries.map ι Q := by
    rw [hF_eq, map_add, map_mul, map_sub, map_pow, map_add, map_one, PowerSeries.map_X,
      ← Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, hmap_poly]
  let pEl : temperedAnalyticSubring E :=
    ⟨((P.map ι : E[X]) : E⟦X⟧), 0, le_rfl, isLogGrowthSeries_zero_of_polynomial (P.map ι)⟩
  let wEl : temperedAnalyticSubring E :=
    ⟨Iwasawa.omegaSeries p E n, 0, le_rfl, mem_boundedGrowthSubring.mp <| by
      rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one]
      exact (boundedGrowthSubring E).sub_mem
        ((boundedGrowthSubring E).pow_mem
          ((boundedGrowthSubring E).add_mem (boundedGrowthSubring E).one_mem
            (mem_boundedGrowthSubring.mpr (isLogGrowthSeries_X le_rfl))) (p ^ n))
        (boundedGrowthSubring E).one_mem⟩
  let qEl : temperedAnalyticSubring E :=
    ⟨PowerSeries.map ι Q, 0, le_rfl,
      mem_boundedGrowthSubring.mp (map_mem_boundedGrowthSubring_of_norm_le_one ι hι Q)⟩
  have hsub : (⟨PowerSeries.map ι F, 0, le_rfl,
      mem_boundedGrowthSubring.mp (map_mem_boundedGrowthSubring_of_norm_le_one ι hι F)⟩ :
      temperedAnalyticSubring E) = pEl + wEl * qEl := Subtype.ext hmap_eq
  rw [hsub, map_add, map_mul, cyclotomicRootEvalHom_omegaSeries, zero_mul, add_zero,
    cyclotomicRootEvalHom, openDiskEvalHom_polynomial]
  have heval_P : (P.map ι).eval (ζ - 1) =
      ∑ a : ZMod (p ^ n), ι (g.coeff (Multiplicative.ofAdd a)) * ζ ^ a.val := by
    change Polynomial.evalRingHom (ζ - 1) (P.map ι) = _
    simp only [P, Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Polynomial.evalRingHom, add_sub_cancel]
  rw [heval_P]
  have hrhs : groupAlgebraRootEvalHom ι ζ hζ (TauCeti.Iwasawa.levelCoordinate hp_mem n F) =
      ∑ a : ZMod (p ^ n), ι (g.coeff (Multiplicative.ofAdd a)) * ζ ^ a.val := by
    change groupAlgebraRootEvalHom ι ζ hζ g = _
    conv_lhs => rw [monoidAlgebra_eq_sum_single g]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ groupAlgebraRootEvalHom_single ι ζ hζ a _
  exact hrhs.symm
/-- **Primitive Cyclotomic Character Gauss-Sum Orthogonality**: for every primitive Dirichlet
character `χ : DirichletCharacter E N` (`[IsDomain E]`) and every `N`-th root of unity `ζ ∈ E`,
twisting the finite-layer root evaluations `∑_{x : ZMod N} χ⁻¹(x) * ev_{ζ^x}(g)` extracts
`gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) * ∑_{b : ZMod N} χ(b) * ι(g.coeff [b])`. -/
theorem groupAlgebra_twistedRootEval_eq_gaussSum {O E : Type*} [CommRing O] [CommRing E]
    [IsDomain E] (ι : O →+* E) {N : ℕ} [NeZero N] (ζ : E) (hζ : ζ ^ N = 1)
    {χ : DirichletCharacter E N} (hχ : χ.IsPrimitive)
    (g : MonoidAlgebra O (Multiplicative (ZMod N))) :
    (∑ x : ZMod N, χ⁻¹ x * groupAlgebraRootEvalHom ι (ζ ^ x.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) g) =
      gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) *
        (∑ b : ZMod N, χ b * ι (g.coeff (Multiplicative.ofAdd b))) := by
  have heval : ∀ x : ZMod N,
      groupAlgebraRootEvalHom ι (ζ ^ x.val)
        (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) g =
      ∑ b : ZMod N, ι (g.coeff (Multiplicative.ofAdd b)) *
        (rootOfUnityAddChar ζ hζ).mulShift b x := fun x ↦ by
    conv_lhs => rw [monoidAlgebra_eq_sum_single g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [groupAlgebraRootEvalHom_single]
    congr 1
    rw [AddChar.mulShift_apply, mul_comm, ← pow_mul]
    have hmul : (x * b : ZMod N) = ((x.val * b.val : ℕ) : ZMod N) := by simp [Nat.cast_mul]
    rw [hmul, rootOfUnityAddChar_natCast]
  calc (∑ x : ZMod N, χ⁻¹ x * groupAlgebraRootEvalHom ι (ζ ^ x.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) g)
      = ∑ x : ZMod N, χ⁻¹ x * ∑ b : ZMod N,
          ι (g.coeff (Multiplicative.ofAdd b)) * (rootOfUnityAddChar ζ hζ).mulShift b x :=
        Finset.sum_congr rfl fun x _ ↦ congrArg (χ⁻¹ x * ·) (heval x)
    _ = ∑ x : ZMod N, ∑ b : ZMod N,
          ι (g.coeff (Multiplicative.ofAdd b)) *
            (χ⁻¹ x * (rootOfUnityAddChar ζ hζ).mulShift b x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : ZMod N, ∑ x : ZMod N,
          ι (g.coeff (Multiplicative.ofAdd b)) *
            (χ⁻¹ x * (rootOfUnityAddChar ζ hζ).mulShift b x) := Finset.sum_comm
    _ = ∑ b : ZMod N, ι (g.coeff (Multiplicative.ofAdd b)) *
          gaussSum χ⁻¹ ((rootOfUnityAddChar ζ hζ).mulShift b) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.mul_sum]; rfl
    _ = ∑ b : ZMod N, ι (g.coeff (Multiplicative.ofAdd b)) *
          (χ b * gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ)) :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [gaussSum_mulShift_of_isPrimitive (rootOfUnityAddChar ζ hζ) hχ.inv b, inv_inv]
    _ = gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) *
          (∑ b : ZMod N, χ b * ι (g.coeff (Multiplicative.ofAdd b))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
/-- **Finite-Order Cyclotomic Character Specialization Theorem** (Perrin-Riou 1994 Thm 3.2.3,
Colmez 1998 Thm VII.1.1, Kato Astérisque 295 Thm 16.6): for the concrete tower Coleman regulator
`col := iwasawaTowerColemanHom` over a complete local Noetherian ring `O` mapped contractively via
`ι : O →+* E` into a complete ultrametric field `E` with `‖(p : E)‖ < 1`, assuming finite-layer
specialization inputs `hexp₀` (for `expStar₀`) and `hexpLayer` (for `expStarLayer`) with parameter
`α_p : E` and `j : ℕ` (where `j - 1` is `ℕ`-subtraction, agreeing with `j - 1` for `j ≥ 1`):
1. **Unramified specialization (`n = 0`)**: evaluating at `z = 0` transfers `hexp₀`, giving
   `(1 - ((p : E)^j)⁻¹ * α_p)⁻¹ * (1 - (p : E)^(j - 1) * α_p⁻¹) * expStar₀ z`.
2. **Primitive finite-order specialization (`∀ n : ℕ`, conductor `p^n`)**: for EVERY `n : ℕ`,
   EVERY $p^n$-th root of unity `ζ ∈ E`, and EVERY primitive Dirichlet character
   `χ : DirichletCharacter E (p ^ n)`, the twisted convergent open-disk evaluation of `col(z)` at
   `ζ^x - 1` transfers `hexpLayer`, equaling `gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ)` times
   `(α_p^n)⁻¹ * (p : E)^{n * (j - 1)}` times the `χ`-weighted sum of `expStarLayer n b z`. -/
theorem colemanRegulator_spec_finiteOrderChar {p : ℕ} [hp : Fact p.Prime]
    {O E : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [IsNoetherianRing O] [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (hp_mem : (p : O) ∈ maximalIdeal O) (ι : O →+* E) (hι : ∀ a : O, ‖ι a‖ ≤ 1)
    (hpE : ‖(p : E)‖ < 1)
    {H_Iw : Type*} [AddCommGroup H_Iw] [Module O⟦X⟧ H_Iw]
    (Φ : ∀ n : ℕ, H_Iw →+ MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))
    (hΦ_smul : ∀ (n : ℕ) (F : O⟦X⟧) (x : H_Iw),
      Φ n (F • x) = TauCeti.Iwasawa.levelCoordinate hp_mem n F * Φ n x)
    (hΦ_compat : ∀ {m n : ℕ} (hmn : m ≤ n) (x : H_Iw),
      TauCeti.Iwasawa.levelTransition p O hmn (Φ n x) = Φ m x)
    {α_p : E} {j : ℕ} (expStar₀ : H_Iw → E)
    (hexp₀ : ∀ z : H_Iw,
      ι ((Φ 0 z).coeff (1 : Multiplicative (ZMod (p ^ 0)))) =
        (1 - ((p : E) ^ j)⁻¹ * α_p)⁻¹ * (1 - (p : E) ^ (j - 1) * α_p⁻¹) * expStar₀ z)
    (expStarLayer : ∀ (n : ℕ), ZMod (p ^ n) → H_Iw → E)
    (hexpLayer : ∀ (n : ℕ) (b : ZMod (p ^ n)) (z : H_Iw),
      ι ((Φ n z).coeff (Multiplicative.ofAdd b)) =
        (α_p ^ n)⁻¹ * (p : E) ^ (n * (j - 1)) * expStarLayer n b z)
    (z : H_Iw) :
    let F_E : temperedAnalyticSubring E :=
      ⟨PowerSeries.map ι (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat z), 0, le_rfl,
        mem_boundedGrowthSubring.mp (map_mem_boundedGrowthSubring_of_norm_le_one ι hι _)⟩
    openDiskEvalHom E 0 (by simp) F_E =
      (1 - ((p : E) ^ j)⁻¹ * α_p)⁻¹ * (1 - (p : E) ^ (j - 1) * α_p⁻¹) * expStar₀ z ∧
    ∀ (n : ℕ) (ζ : E) (hζ : ζ ^ (p ^ n) = 1),
      have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      ∀ (χ : DirichletCharacter E (p ^ n)), χ.IsPrimitive →
        (∑ x : ZMod (p ^ n), χ⁻¹ x *
            cyclotomicRootEvalHom E (p := p) (n := n) hpE (ζ ^ x.val)
              (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) F_E) =
          gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) * (α_p ^ n)⁻¹ * (p : E) ^ (n * (j - 1)) *
            (∑ b : ZMod (p ^ n), χ b * expStarLayer n b z) := by
  intro F_E
  refine ⟨?_, fun n ζ hζ χ hχ ↦ ?_⟩
  · rw [openDiskEvalHom_zero]
    have h0 := constantCoeff_iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat z
    have hcoef : PowerSeries.constantCoeff
        (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat z) =
        (Φ 0 z).coeff (1 : Multiplicative (ZMod (p ^ 0))) := by
      have h1 := congrArg (fun g : MonoidAlgebra O (Multiplicative (ZMod (p ^ 0))) ↦
        g.coeff (1 : Multiplicative (ZMod (p ^ 0)))) h0
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
      exact h1
    change ι (PowerSeries.constantCoeff
      (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat z)) = _
    rw [hcoef, hexp₀ z]
  · have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hterm : ∀ x : ZMod (p ^ n),
        cyclotomicRootEvalHom E (p := p) (n := n) hpE (ζ ^ x.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) F_E =
        groupAlgebraRootEvalHom ι (ζ ^ x.val)
          (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) (Φ n z) := fun x ↦ by
      rw [← levelCoordinate_iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat z n]
      exact openDiskEvalHom_map_eq_groupAlgebraRootEvalHom hp_mem ι hι hpE
        (ζ ^ x.val) (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow])
        (iwasawaTowerColemanHom hp_mem Φ hΦ_smul hΦ_compat z)
    calc (∑ x : ZMod (p ^ n), χ⁻¹ x *
            cyclotomicRootEvalHom E (p := p) (n := n) hpE (ζ ^ x.val)
              (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) F_E)
        = ∑ x : ZMod (p ^ n), χ⁻¹ x *
            groupAlgebraRootEvalHom ι (ζ ^ x.val)
              (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) (Φ n z) :=
          Finset.sum_congr rfl fun x _ ↦ congrArg (χ⁻¹ x * ·) (hterm x)
      _ = gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) *
            (∑ b : ZMod (p ^ n), χ b * ι ((Φ n z).coeff (Multiplicative.ofAdd b))) :=
          groupAlgebra_twistedRootEval_eq_gaussSum ι ζ hζ hχ (Φ n z)
      _ = gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) *
            (∑ b : ZMod (p ^ n),
              χ b * ((α_p ^ n)⁻¹ * (p : E) ^ (n * (j - 1)) * expStarLayer n b z)) := by
          congr 1
          exact Finset.sum_congr rfl fun b _ ↦ congrArg (χ b * ·) (hexpLayer n b z)
      _ = gaussSum χ⁻¹ (rootOfUnityAddChar ζ hζ) * (α_p ^ n)⁻¹ * (p : E) ^ (n * (j - 1)) *
            (∑ b : ZMod (p ^ n), χ b * expStarLayer n b z) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring

end FiniteOrderCharacterSpecialization

end PaperLib.NumberTheory.Iwasawa.ColemanAnalyticMap

end
