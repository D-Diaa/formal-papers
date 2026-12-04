/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The Banach--Nečas--Babuška Inf-Sup Well-Posedness Theorem

Establishes the Banach--Nečas--Babuška (BNB) theorem for continuous bilinear forms
`B : X →L[ℝ] Y →L[ℝ] ℝ` from a real Banach space `X` and a real reflexive Banach space `Y`
(with immediate specialization when `Y` is a real Hilbert space):

1. **Inf-sup condition (`ContinuousLinearMap.IsInfSup`)**: `0 < c` and `c * ‖u‖ ≤ ‖B u‖` for all
   `u : X`, together with its variational supremum characterization
   (`ContinuousLinearMap.isInfSup_iff_le_sSup`) and test-vector sufficiency criterion
   (`ContinuousLinearMap.isInfSup_of_forall_exists`).
2. **Closed range and injectivity**: whenever `X` is complete and `B.IsInfSup c`, the induced
   operator `B : X →L[ℝ] StrongDual ℝ Y` is injective
   (`ContinuousLinearMap.injective_of_isInfSup`) and has closed range
   (`ContinuousLinearMap.isClosedRange_of_isInfSup`).
3. **Banach--Nečas--Babuška theorem**: if `X` is a real Banach space, `Y` is a real reflexive
   Banach space (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)`), `B.IsInfSup c`,
   and `∀ y : Y, (∀ u : X, B u y = 0) → y = 0`, then `B` induces a continuous linear equivalence
   `B.equivOfInfSup : X ≃L[ℝ] StrongDual ℝ Y` with inverse norm at most `c⁻¹`, yielding unique
   solvability and stability `‖u‖ ≤ c⁻¹ * ‖f‖` for every `f : StrongDual ℝ Y`
   (`ContinuousLinearMap.banachNecasBabuska_reflexive` and
   `ContinuousLinearMap.banachNecasBabuska_hilbert`).
4. **Base-case recovery and sharpness witnesses**: coercive bilinear forms satisfy `IsInfSup`
   (`IsCoercive.isInfSup`), while the right shift and weighted diagonal operators on `ℓ²(ℕ)`
   demonstrate sharpness of the surjectivity and inf-sup hypotheses.

## Main declarations

* `ContinuousLinearMap.IsInfSup`, `ContinuousLinearMap.isInfSup_def`,
  `ContinuousLinearMap.isInfSup_iff_le_sSup`, `ContinuousLinearMap.isInfSup_of_forall_exists`
* `ContinuousLinearMap.injective_of_isInfSup`, `ContinuousLinearMap.isClosedRange_of_isInfSup`
* `ContinuousLinearMap.banachNecasBabuska_reflexive`,
  `ContinuousLinearMap.banachNecasBabuska_hilbert`,
  `ContinuousLinearMap.equivOfInfSup`, `ContinuousLinearMap.opNorm_symm_equivOfInfSup_le`
* `IsCoercive.isInfSup`
* `ContinuousLinearMap.exists_isInfSup_not_surjective_lp2`,
  `ContinuousLinearMap.exists_injective_transpose_not_isInfSup_lp2`

## Source correspondence

* Literature: A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic
  and Mixed PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Theorem 25.9;
  I. Babuška, *Error-bounds for finite element method*, Numer. Math. 16 (1971), 322–333;
  J. Nečas, *Sur une méthode pour résoudre les équations aux dérivées partielles du type
  elliptique, voisine de la variationnelle*, Ann. Scuola Norm. Sup. Pisa 16 (1962), 305–326.
-/

public section

noncomputable section

open Filter Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

universe u v

namespace ContinuousLinearMap

section Seminormed

variable {X : Type u} {Y : Type v}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous bilinear form `B : X →L[ℝ] Y →L[ℝ] ℝ` satisfies the Banach--Nečas--Babuška
inf-sup condition with constant `c > 0` if `c * ‖u‖ ≤ ‖B u‖` for every `u : X`. -/
def IsInfSup (B : X →L[ℝ] Y →L[ℝ] ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ u : X, c * ‖u‖ ≤ ‖B u‖

/-- Unfolding identity for `ContinuousLinearMap.IsInfSup`. -/
theorem isInfSup_def {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} :
    B.IsInfSup c ↔ 0 < c ∧ ∀ u : X, c * ‖u‖ ≤ ‖B u‖ :=
  Iff.rfl

/-- Positivity of the inf-sup constant. -/
theorem IsInfSup.pos {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (h : B.IsInfSup c) : 0 < c :=
  h.1

/-- Lower bound `c * ‖u‖ ≤ ‖B u‖` from `B.IsInfSup c`. -/
theorem IsInfSup.bound {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (h : B.IsInfSup c) (u : X) :
    c * ‖u‖ ≤ ‖B u‖ :=
  h.2 u

/-- Sufficiency of normalized test vectors: if `0 < c` and for every `u : X` there exists `y : Y`
with `‖y‖ ≤ 1` and `c * ‖u‖ ≤ B u y`, then `B.IsInfSup c`. -/
theorem isInfSup_of_forall_exists {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ u : X, ∃ y : Y, ‖y‖ ≤ 1 ∧ c * ‖u‖ ≤ B u y) : B.IsInfSup c := by
  refine ⟨hc, fun u ↦ ?_⟩
  obtain ⟨y, hy1, hcy⟩ := h u
  calc c * ‖u‖ ≤ B u y := hcy
    _ ≤ ‖B u y‖ := Real.le_norm_self _
    _ ≤ ‖B u‖ * ‖y‖ := (B u).le_opNorm y
    _ ≤ ‖B u‖ * 1 := mul_le_mul_of_nonneg_left hy1 (norm_nonneg _)
    _ = ‖B u‖ := mul_one _

end Seminormed

section Normed

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a nontrivial test space `Y`, `B.IsInfSup c` is equivalent to the classical variational
supremum bound `c * ‖u‖ ≤ sup_{y ≠ 0} B(u, y) / ‖y‖`. -/
theorem isInfSup_iff_le_sSup [Nontrivial Y] {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} :
    B.IsInfSup c ↔
      0 < c ∧ ∀ u : X, c * ‖u‖ ≤ sSup ((fun y : Y ↦ B u y / ‖y‖) '' {y : Y | y ≠ 0}) := by
  have hne : ({y : Y | y ≠ 0} : Set Y).Nonempty := exists_ne (0 : Y)
  have hnorm_eq (u : X) :
      ‖B u‖ = sSup ((fun y : Y ↦ B u y / ‖y‖) '' {y : Y | y ≠ 0}) := by
    have hbdd : BddAbove ((fun y : Y ↦ B u y / ‖y‖) '' {y : Y | y ≠ 0}) := by
      refine ⟨‖B u‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [div_le_iff₀ hzpos]
      exact (Real.le_norm_self _).trans ((B u).le_opNorm z)
    have hs_nonneg : 0 ≤ sSup ((fun y : Y ↦ B u y / ‖y‖) '' {y : Y | y ≠ 0}) := by
      obtain ⟨y₀, hy₀⟩ := hne
      rcases le_total 0 (B u y₀) with h0 | h0
      · exact (div_nonneg h0 (norm_nonneg _)).trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
      · have hneg : -y₀ ≠ 0 := neg_ne_zero.mpr hy₀
        have hval : 0 ≤ B u (-y₀) / ‖-y₀‖ := by
          rw [map_neg, norm_neg]
          exact div_nonneg (neg_nonneg.mpr h0) (norm_nonneg _)
        exact hval.trans (le_csSup hbdd ⟨-y₀, hneg, rfl⟩)
    apply le_antisymm
    · refine opNorm_le_bound _ hs_nonneg fun y ↦ ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨?_, (div_le_iff₀ hypos).mp (le_csSup hbdd (mem_image_of_mem _ hy))⟩
        have hneg : -y ≠ 0 := neg_ne_zero.mpr hy
        have hsup_neg := (div_le_iff₀ (by simpa using hypos)).mp
          (le_csSup hbdd (mem_image_of_mem _ hneg))
        rw [map_neg, norm_neg] at hsup_neg
        linarith
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [div_le_iff₀ hypos]
      exact (Real.le_norm_self _).trans ((B u).le_opNorm y)
  simp only [isInfSup_def, hnorm_eq]

/-- A bilinear form satisfying `IsInfSup` induces an injective operator `X →L[ℝ] StrongDual ℝ Y`. -/
theorem injective_of_isInfSup {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (h : B.IsInfSup c) :
    Function.Injective B := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hle : c * ‖u‖ ≤ 0 := by simpa [hu] using h.bound u
  have hnorm : ‖u‖ ≤ 0 := nonpos_of_mul_nonpos_right hle h.pos
  exact norm_le_zero_iff.mp hnorm

/-- When `X` is complete and `B.IsInfSup c`, the range of `B : X →L[ℝ] StrongDual ℝ Y` is closed. -/
theorem isClosedRange_of_isInfSup [CompleteSpace X] {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ}
    (h : B.IsInfSup c) : IsClosed (range B) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f z hf hlim
  choose u hu using hf
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcε : 0 < c * ε := mul_pos h.pos hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) hcε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : c * dist (u m) (u n) ≤ dist (f m) (f n) := by
      rw [dist_eq_norm, dist_eq_norm, ← hu m, ← hu n, ← map_sub]
      exact h.bound (u m - u n)
    have h2 : dist (f m) (f n) < c * ε := hN m hm n hn
    exact lt_of_mul_lt_mul_left (h1.trans_lt h2) h.pos.le
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim' : Tendsto (fun n ↦ B (u n)) atTop (𝓝 z) := by
    simpa only [hu] using hlim
  exact ⟨u₀, tendsto_nhds_unique ((B.continuous.tendsto u₀).comp hu₀) hlim'⟩

/-- **Banach--Nečas--Babuška theorem (reflexive Banach test space).** Let `X` be a real Banach
space and `Y` a real reflexive Banach space. If `B : X →L[ℝ] Y →L[ℝ] ℝ` satisfies `B.IsInfSup c`
and `∀ y : Y, (∀ u : X, B u y = 0) → y = 0`, then for every `f : StrongDual ℝ Y` there exists a
unique `u : X` such that `∀ y : Y, B u y = f y`, and `‖u‖ ≤ c⁻¹ * ‖f‖`. -/
theorem banachNecasBabuska_reflexive [CompleteSpace X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (hinf : B.IsInfSup c)
    (hsurj : ∀ y : Y, (∀ u : X, B u y = 0) → y = 0) (f : StrongDual ℝ Y) :
    ∃! u : X, (∀ y : Y, B u y = f y) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  have hclosed : IsClosed (range B) := isClosedRange_of_isInfSup hinf
  have hconv : Convex ℝ (range B) := (LinearMap.range B.toLinearMap).convex
  have hrange : range B = univ := by
    rw [eq_univ_iff_forall]
    intro z₀
    by_contra hz₀
    obtain ⟨Φ, u_sep, hΦ_range, hΦ_z₀⟩ := geometric_hahn_banach_closed_point hconv hclosed hz₀
    obtain ⟨y, hy⟩ := hrefl Φ
    have hΦ_zero : ∀ u : X, Φ (B u) = 0 := by
      intro u
      by_contra hne
      have hscale : Φ (B (((u_sep + 1) / Φ (B u)) • u)) = u_sep + 1 := by
        rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
      have hlt := hΦ_range (B (((u_sep + 1) / Φ (B u)) • u)) ⟨_, rfl⟩
      linarith
    have hy0 : y = 0 := hsurj y fun u ↦ by
      have h1 : (NormedSpace.inclusionInDoubleDual ℝ Y y) (B u) = 0 := hy.symm ▸ hΦ_zero u
      exact h1
    have hΦ0 : Φ = 0 := by rw [← hy, hy0, map_zero]
    have h0_mem : (0 : StrongDual ℝ Y) ∈ range B := ⟨0, map_zero B⟩
    have h0_lt := hΦ_range 0 h0_mem
    rw [hΦ0, zero_apply] at h0_lt hΦ_z₀
    linarith
  obtain ⟨u, hu⟩ : f ∈ range B := hrange ▸ mem_univ f
  have hnorm : ‖u‖ ≤ c⁻¹ * ‖f‖ := by
    rw [le_inv_mul_iff₀ hinf.pos, ← hu]
    exact hinf.bound u
  refine ⟨u, ⟨fun y ↦ by rw [hu], hnorm⟩, fun v ⟨hv, _⟩ ↦ ?_⟩
  apply injective_of_isInfSup hinf
  ext y
  rw [hv y, hu]

/-- The continuous linear equivalence `X ≃L[ℝ] StrongDual ℝ Y` induced by a continuous bilinear
form satisfying the Banach--Nečas--Babuška conditions. -/
def equivOfInfSup [CompleteSpace X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (hinf : B.IsInfSup c)
    (hsurj : ∀ y : Y, (∀ u : X, B u y = 0) → y = 0) :
    X ≃L[ℝ] StrongDual ℝ Y :=
  let e : X ≃ₗ[ℝ] StrongDual ℝ Y :=
    LinearEquiv.ofBijective B.toLinearMap
      ⟨injective_of_isInfSup hinf, fun f ↦ by
        obtain ⟨u, ⟨hu, _⟩, _⟩ := banachNecasBabuska_reflexive hrefl hinf hsurj f
        exact ⟨u, ContinuousLinearMap.ext hu⟩⟩
  let invCLM : StrongDual ℝ Y →L[ℝ] X :=
    e.symm.toLinearMap.mkContinuous c⁻¹ fun f ↦ by
      have happly : B (e.symm f) = f := e.apply_symm_apply f
      rw [le_inv_mul_iff₀ hinf.pos]
      exact (IsInfSup.bound hinf (e.symm f)).trans_eq (by rw [happly])
  { e with
    continuous_toFun := B.continuous
    continuous_invFun := invCLM.continuous }

/-- Operator-norm bound `‖(B.equivOfInfSup ...).symm.toContinuousLinearMap‖ ≤ c⁻¹` for the inverse
BNB solver. -/
theorem opNorm_symm_equivOfInfSup_le [CompleteSpace X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (hinf : B.IsInfSup c)
    (hsurj : ∀ y : Y, (∀ u : X, B u y = 0) → y = 0) :
    ‖(equivOfInfSup hrefl hinf hsurj).symm.toContinuousLinearMap‖ ≤ c⁻¹ := by
  refine opNorm_le_bound _ (inv_nonneg.mpr hinf.pos.le) fun f ↦ ?_
  have hu : B ((equivOfInfSup hrefl hinf hsurj).symm f) = f :=
    (equivOfInfSup hrefl hinf hsurj).apply_symm_apply f
  rw [le_inv_mul_iff₀ hinf.pos]
  exact (IsInfSup.bound hinf ((equivOfInfSup hrefl hinf hsurj).symm f)).trans_eq (by rw [hu])

end Normed

section Hilbert

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Banach--Nečas--Babuška theorem (Hilbert test space).** Specialization of
`ContinuousLinearMap.banachNecasBabuska_reflexive` when `Y` is a real Hilbert space. -/
theorem banachNecasBabuska_hilbert
    {B : X →L[ℝ] Y →L[ℝ] ℝ} {c : ℝ} (hinf : B.IsInfSup c)
    (hsurj : ∀ y : Y, (∀ u : X, B u y = 0) → y = 0) (f : StrongDual ℝ Y) :
    ∃! u : X, (∀ y : Y, B u y = f y) ∧ ‖u‖ ≤ c⁻¹ * ‖f‖ := by
  refine banachNecasBabuska_reflexive (fun Φ ↦ ?_) hinf hsurj f
  let ψ : StrongDual ℝ Y := Φ.comp (innerSL ℝ : Y →L[ℝ] StrongDual ℝ Y)
  refine ⟨(InnerProductSpace.toDual ℝ Y).symm ψ, ?_⟩
  ext g
  have hg : g = (innerSL ℝ : Y →L[ℝ] StrongDual ℝ Y) ((InnerProductSpace.toDual ℝ Y).symm g) := by
    ext z
    simp
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  change ((innerSL ℝ : Y →L[ℝ] StrongDual ℝ Y) ((InnerProductSpace.toDual ℝ Y).symm g))
      ((InnerProductSpace.toDual ℝ Y).symm ψ) =
    Φ ((innerSL ℝ : Y →L[ℝ] StrongDual ℝ Y) ((InnerProductSpace.toDual ℝ Y).symm g))
  rw [innerSL_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

end Hilbert

section BaseCaseAndSharpness

/-- Every coercive continuous bilinear form on a real normed space satisfies `IsInfSup`. -/
theorem _root_.IsCoercive.isInfSup {X : Type u} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X →L[ℝ] X →L[ℝ] ℝ} (hB : IsCoercive B) : ∃ c : ℝ, B.IsInfSup c := by
  obtain ⟨c, hc, hle⟩ := hB
  refine ⟨c, hc, fun u ↦ ?_⟩
  rcases eq_or_ne ‖u‖ 0 with hu0 | hu_ne
  · simp [hu0]
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu_ne)
    have h1 : c * ‖u‖ * ‖u‖ ≤ ‖B u‖ * ‖u‖ :=
      (hle u).trans ((Real.le_norm_self _).trans ((B u).le_opNorm u))
    exact le_of_mul_le_mul_right h1 hupos

private def rightShiftLp2 : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u :=
    ⟨fun n ↦ match n with | 0 => 0 | n + 1 => u.1 n, by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hsum : Summable (fun n : ℕ ↦ ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2
      have hshift :
          (fun n : ℕ ↦ ‖(match n with | 0 => (0 : ℝ) | m + 1 => u.1 m)‖ ^ (2 : ℝ≥0∞).toReal) =
            fun n : ℕ ↦ match n with | 0 => 0 | m + 1 => ‖u.1 m‖ ^ (2 : ℝ≥0∞).toReal := by
        ext n
        cases n <;> simp
      rw [hshift]
      exact (summable_nat_add_iff 1).mp hsum⟩
  map_add' u v := by
    ext n
    change (match n with | 0 => (0 : ℝ) | m + 1 => (u + v).1 m) =
      (match n with | 0 => (0 : ℝ) | m + 1 => u.1 m) +
        (match n with | 0 => (0 : ℝ) | m + 1 => v.1 m)
    cases n <;> simp
  map_smul' r u := by
    ext n
    change (match n with | 0 => (0 : ℝ) | m + 1 => (r • u).1 m) =
      r * (match n with | 0 => (0 : ℝ) | m + 1 => u.1 m)
    cases n <;> simp [lp.coeFn_smul]
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 1
    change (∑' n : ℕ, ‖(match n with | 0 => (0 : ℝ) | m + 1 => u.1 m)‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑' n : ℕ, ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal
    have hsum : Summable (fun n : ℕ ↦ ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2
    have hshift :
        (fun n : ℕ ↦ ‖(match n with | 0 => (0 : ℝ) | m + 1 => u.1 m)‖ ^ (2 : ℝ≥0∞).toReal) =
          fun n : ℕ ↦ match n with | 0 => 0 | m + 1 => ‖u.1 m‖ ^ (2 : ℝ≥0∞).toReal := by
      ext n
      cases n <;> simp
    have hsumm : Summable
        (fun n : ℕ ↦ match n with | 0 => (0 : ℝ) | m + 1 => ‖u.1 m‖ ^ (2 : ℝ≥0∞).toReal) :=
      (summable_nat_add_iff 1).mp hsum
    rw [hshift, hsumm.tsum_eq_zero_add, ← hsum.sum_add_tsum_nat_add 1]
    simp

/-- Sharpness witness 1: on `ℓ²(ℕ)`, the right-shift bilinear form `B(u, y) = ⟪S u, y⟫`
satisfies `IsInfSup 1`, yet fails surjectivity onto `(ℓ²)*`. -/
theorem exists_isInfSup_not_surjective_lp2 :
    ∃ B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ,
      B.IsInfSup 1 ∧
      (∃ y : lp (fun _ : ℕ ↦ ℝ) 2, y ≠ 0 ∧ ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, B u y = 0) ∧
      (∃ f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2), ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, B u ≠ f) := by
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun y ↦ ⟪rightShiftLp2 u, y⟫_ℝ
            map_add' := fun y₁ y₂ ↦ inner_add_right _ _ _
            map_smul' := fun r y ↦ by simp [inner_smul_right] }
        map_add' := fun u₁ u₂ ↦ by
          ext y
          simp [map_add, inner_add_left]
        map_smul' := fun r u ↦ by
          ext y
          simp [map_smul, inner_smul_left] }
      1
      (fun u y ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (rightShiftLp2 u) y).trans_eq
          (by rw [rightShiftLp2.norm_map]))
  have hB_apply (u y : lp (fun _ : ℕ ↦ ℝ) 2) : B u y = ⟪rightShiftLp2 u, y⟫_ℝ := rfl
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  refine ⟨B, ?_, ?_, ?_⟩
  · refine isInfSup_of_forall_exists zero_lt_one fun u ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, by simp, by simp [B]⟩
    · have hnorm : ‖rightShiftLp2 u‖ = ‖u‖ := rightShiftLp2.norm_map u
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      refine ⟨‖u‖⁻¹ • rightShiftLp2 u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hnorm,
          inv_mul_cancel₀ hpos.ne']
      · rw [hB_apply, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_mul]
        field_simp
        exact le_rfl
  · refine ⟨e₀, ?_, fun u ↦ ?_⟩
    · intro h
      have h0 : e₀.1 0 = (0 : lp (fun _ : ℕ ↦ ℝ) 2).1 0 :=
        congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x.1 0) h
      simp [e₀] at h0
    · rw [hB_apply, lp.inner_eq_tsum,
        tsum_eq_single 0 (fun n hn ↦ by simp [e₀, lp.single_apply, hn])]
      simp [e₀, rightShiftLp2]
  · let f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      LinearMap.mkContinuous
        { toFun := fun y ↦ ⟪e₀, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right _ _ _
          map_smul' := fun r y ↦ by simp [inner_smul_right] }
        ‖e₀‖
        (fun y ↦ by
          rw [Real.norm_eq_abs]
          exact abs_real_inner_le_norm e₀ y)
    refine ⟨f, fun u hBu ↦ ?_⟩
    have h1 := congrArg (fun φ ↦ φ e₀) hBu
    have hzero : B u e₀ = 0 := by
      rw [hB_apply, lp.inner_eq_tsum,
        tsum_eq_single 0 (fun n hn ↦ by simp [e₀, lp.single_apply, hn])]
      simp [e₀, rightShiftLp2]
    rw [hzero] at h1
    change (0 : ℝ) = ⟪e₀, e₀⟫_ℝ at h1
    rw [lp.inner_eq_tsum, tsum_eq_single 0 (fun n hn ↦ by simp [e₀, lp.single_apply, hn])] at h1
    simp [e₀, lp.single_apply] at h1

private def weightedDiagLp2 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun n ↦ (1 / ((n : ℝ) + 1)) * u.1 n, by
          change Memℓp _ 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          have hsum : Summable (fun n : ℕ ↦ ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal) :=
            (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv : |1 / ((n : ℝ) + 1)| ≤ 1 := by
            rw [abs_of_pos (by positivity)]
            exact div_le_one_of_le₀ hn1 (by positivity)
          calc ‖(1 / ((n : ℝ) + 1)) * u.1 n‖ ^ (2 : ℝ≥0∞).toReal
              = (|1 / ((n : ℝ) + 1)| * ‖u.1 n‖) ^ (2 : ℝ≥0∞).toReal := by
                  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            _ ≤ (1 * ‖u.1 n‖) ^ (2 : ℝ≥0∞).toReal := by gcongr
            _ = ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal := by rw [one_mul]⟩
      map_add' := fun u v ↦ by
        ext n
        exact mul_add _ _ _
      map_smul' := fun r u ↦ by
        ext n
        exact mul_left_comm _ _ _ }
    1
    (fun u ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hsum : Summable (fun n : ℕ ↦ ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2
      have hsum' :
          Summable (fun n : ℕ ↦ ‖(1 / ((n : ℝ) + 1)) * u.1 n‖ ^ (2 : ℝ≥0∞).toReal) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : |1 / ((n : ℝ) + 1)| ≤ 1 := by
          rw [abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ hn1 (by positivity)
        calc ‖(1 / ((n : ℝ) + 1)) * u.1 n‖ ^ (2 : ℝ≥0∞).toReal
            = (|1 / ((n : ℝ) + 1)| * ‖u.1 n‖) ^ (2 : ℝ≥0∞).toReal := by
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          _ ≤ (1 * ‖u.1 n‖) ^ (2 : ℝ≥0∞).toReal := by gcongr
          _ = ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal := by rw [one_mul]
      have htsum_le :
          (∑' n : ℕ, ‖(1 / ((n : ℝ) + 1)) * u.1 n‖ ^ (2 : ℝ≥0∞).toReal) ≤
            ∑' n : ℕ, ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal := by
        refine hsum'.tsum_le_tsum (fun n ↦ ?_) hsum
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : |1 / ((n : ℝ) + 1)| ≤ 1 := by
          rw [abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ hn1 (by positivity)
        calc ‖(1 / ((n : ℝ) + 1)) * u.1 n‖ ^ (2 : ℝ≥0∞).toReal
            = (|1 / ((n : ℝ) + 1)| * ‖u.1 n‖) ^ (2 : ℝ≥0∞).toReal := by
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          _ ≤ (1 * ‖u.1 n‖) ^ (2 : ℝ≥0∞).toReal := by gcongr
          _ = ‖u.1 n‖ ^ (2 : ℝ≥0∞).toReal := by rw [one_mul]
      exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum_le (by norm_num))

/-- Sharpness witness 2: on `ℓ²(ℕ)`, the compact diagonal form
`B(u, y) = ∑' n, (n + 1)⁻¹ * u n * y n` satisfies `∀ y, (∀ u, B u y = 0) → y = 0`, yet fails
the inf-sup condition `∃ c, B.IsInfSup c`. -/
theorem exists_injective_transpose_not_isInfSup_lp2 :
    ∃ B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ,
      (∀ y : lp (fun _ : ℕ ↦ ℝ) 2, (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, B u y = 0) → y = 0) ∧
      ¬ ∃ c : ℝ, B.IsInfSup c := by
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun y ↦ ⟪weightedDiagLp2 u, y⟫_ℝ
            map_add' := fun y₁ y₂ ↦ inner_add_right _ _ _
            map_smul' := fun r y ↦ by simp [inner_smul_right] }
        map_add' := fun u₁ u₂ ↦ by
          ext y
          simp [map_add, inner_add_left]
        map_smul' := fun r u ↦ by
          ext y
          simp [map_smul, inner_smul_left] }
      1
      (fun u y ↦ by
        rw [one_mul, Real.norm_eq_abs]
        calc |⟪weightedDiagLp2 u, y⟫_ℝ| ≤ ‖weightedDiagLp2 u‖ * ‖y‖ :=
              abs_real_inner_le_norm (weightedDiagLp2 u) y
          _ ≤ (‖weightedDiagLp2‖ * ‖u‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (weightedDiagLp2.le_opNorm u) (norm_nonneg _)
          _ ≤ (1 * ‖u‖) * ‖y‖ := by
              gcongr
              exact LinearMap.mkContinuous_norm_le _ zero_le_one _
          _ = ‖u‖ * ‖y‖ := by rw [one_mul])
  have hB_apply (u y : lp (fun _ : ℕ ↦ ℝ) 2) : B u y = ⟪weightedDiagLp2 u, y⟫_ℝ := rfl
  refine ⟨B, fun y hy ↦ ?_, ?_⟩
  · ext n
    have h0 := hy (lp.single 2 n (1 : ℝ))
    rw [hB_apply, lp.inner_eq_tsum,
      tsum_eq_single n (fun m hm ↦ by simp [weightedDiagLp2, lp.single_apply, hm])] at h0
    simp only [weightedDiagLp2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      lp.single_apply, Pi.single_eq_same, mul_one, RCLike.inner_apply, conj_trivial] at h0
    have hpos : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h0).resolve_right hpos
  · rintro ⟨c, hc, hbound⟩
    obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / ((n : ℝ) + 1) < c := by
      rw [one_div, inv_lt_comm₀ hn1_pos hc]
      linarith
    let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, lp.norm_single]
    have hBe_norm : ‖B e‖ ≤ 1 / ((n : ℝ) + 1) := by
      refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
      rw [hB_apply, lp.inner_eq_tsum,
        tsum_eq_single n (fun m hm ↦ by simp [e, weightedDiagLp2, lp.single_apply, hm])]
      simp only [e, weightedDiagLp2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        lp.single_apply, Pi.single_eq_same, mul_one, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, abs_mul]
      have hy_le : |y.1 n| ≤ ‖y‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y n
      have hpos_div : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [abs_of_pos hpos_div]
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hy_le hpos_div.le)
    have hcontr := (hbound e).trans hBe_norm
    rw [he_norm, mul_one] at hcontr
    linarith

end BaseCaseAndSharpness

end ContinuousLinearMap
