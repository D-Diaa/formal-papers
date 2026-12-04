/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermitian Geodesic Convexity, Chain-Homotopy Acyclicity, and Harmonic Vanishing

Following G. Voronoï (*J. Reine Angew. Math.* **133** (1908), 97–178), A. Ash (*Math. Ann.* **225**
(1977), 69–76, §2), H. Garland (*Ann. of Math.* (2) **97** (1973), 375–423), and C. Soulé
(*J. Reine Angew. Math.* **517** (1999), 199–209, §1.2), this module develops under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the convex geometry of
positive-definite Hermitian forms and chain-step acyclicity/harmonic finiteness:

1. **Positive-Definite Hermitian Cones and Interior Minimal-Set Intersection**:
   `hermQuad`, `PosHerm`, `hermMins`, `hermQuad_linComb`, `posHerm_linComb`, `hermMins_segment`,
   and `convex_hermMins`.
2. **Bounded Integral Chain Steps, Contracting Homotopies, and Garland Harmonic Vanishing**:
   `BoundedChainStep`, `stepHomology`, `cycle_eq_bdryIn`, `homology_subsingleton`, and
   `torsion_finite_stepHomology`.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic

/-! ### 1. Hermitian Minimal Sets and Bounded Chain-Step Carriers -/

/-- Real Hermitian quadratic evaluation $\mathrm{Re}(\bar{v}^{\mathsf{T}} P v)$ on `Fin N → ℂ`
(`\label{def:vt-hg-carriers}`). -/
@[expose] def hermQuad {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) : ℝ :=
  Complex.re (star v ⬝ᵥ (P *ᵥ v))

/-- Zero evaluation `hermQuad P 0 = 0` (`\label{def:vt-hg-carriers}`). -/
@[simp]
theorem hermQuad_zero {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    hermQuad P 0 = 0 := by
  simp [hermQuad]

/-- Positive-definite Hermitian matrix predicate asserting `P.IsHermitian` and strict positivity
`0 < hermQuad P v` on nonzero vectors (`\label{def:vt-hg-carriers}`). -/
@[expose] def PosHerm {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  P.IsHermitian ∧ ∀ v : Fin N → ℂ, v ≠ 0 → 0 < hermQuad P v

/-- Unfolding characterization of `PosHerm` (`\label{def:vt-hg-carriers}`). -/
theorem posHerm_iff {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    PosHerm P ↔ P.IsHermitian ∧ ∀ v : Fin N → ℂ, v ≠ 0 → 0 < hermQuad P v :=
  Iff.rfl

/-- Subset `{u ∈ U | hermQuad P u = 1}` attaining unit Hermitian norm on an ambient vector set `U`
(`\label{def:vt-hg-carriers}`). -/
@[expose] def hermMins {N : ℕ} (U : Set (Fin N → ℂ)) (P : Matrix (Fin N) (Fin N) ℂ) :
    Set (Fin N → ℂ) :=
  {u ∈ U | hermQuad P u = 1}

/-- Membership criterion for `hermMins U P` (`\label{def:vt-hg-carriers}`). -/
@[simp]
theorem mem_hermMins {N : ℕ} {U : Set (Fin N → ℂ)} {P : Matrix (Fin N) (Fin N) ℂ}
    {u : Fin N → ℂ} :
    u ∈ hermMins U P ↔ u ∈ U ∧ hermQuad P u = 1 :=
  Iff.rfl

/-- Bounded integral chain step $\mathbb{Z}^a \xrightarrow{\mathrm{bdryIn}} \mathbb{Z}^b
\xrightarrow{\mathrm{bdryOut}} \mathbb{Z}^c$ with $\ell^1$-bounded incoming columns
(`\label{def:vt-hg-carriers}`). -/
structure BoundedChainStep (a b c : ℕ) where
  /-- Incoming integer boundary matrix. -/
  bdryIn : Matrix (Fin b) (Fin a) ℤ
  /-- Outgoing integer boundary matrix. -/
  bdryOut : Matrix (Fin c) (Fin b) ℤ
  /-- Chain condition `bdryOut * bdryIn = 0`. -/
  compZero : bdryOut * bdryIn = 0
  /-- Positive $\ell^1$ column bound on `bdryIn`. -/
  colCap : ℕ
  /-- Lower bound `1 ≤ colCap`. -/
  oneLeCap : 1 ≤ colCap
  /-- Columnwise $\ell^1$ bound on `bdryIn`. -/
  colBound : ∀ j : Fin a, (∑ i : Fin b, (bdryIn i j).natAbs) ≤ colCap

/-- Integral homology quotient `ker(bdryOut) ⧸ (range(bdryIn) ∩ ker(bdryOut))` of a
`BoundedChainStep` (`\label{def:vt-hg-carriers}`). -/
@[expose] def stepHomology {a b c : ℕ} (S : BoundedChainStep a b c) : Type :=
  LinearMap.ker S.bdryOut.mulVecLin ⧸
    (LinearMap.range S.bdryIn.mulVecLin).comap (LinearMap.ker S.bdryOut.mulVecLin).subtype

/-- Abelian group structure on `stepHomology S` (`\label{def:vt-hg-carriers}`). -/
instance instStepGroup {a b c : ℕ} (S : BoundedChainStep a b c) :
    AddCommGroup (stepHomology S) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Trivial `1 × 1` identity chain step `ℤ →^{1} ℤ →^{0} ℤ` (`\label{def:vt-hg-carriers}`). -/
@[expose] def unitChainStep : BoundedChainStep 1 1 1 where
  bdryIn := 1
  bdryOut := 0
  compZero := Matrix.zero_mul 1
  colCap := 1
  oneLeCap := le_rfl
  colBound j := by
    fin_cases j
    simp [Matrix.one_apply]


/-- Real-linear evaluation of `hermQuad` on real matrix combinations `a • P + b • Q`
(`\label{prop:vt-hg-cone}`). -/
theorem hermQuad_linComb {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ)
    (v : Fin N → ℂ) :
    hermQuad (a • P + b • Q) v = a * hermQuad P v + b * hermQuad Q v := by
  change (star v ⬝ᵥ ((a • P + b • Q) *ᵥ v)).re =
    a * (star v ⬝ᵥ (P *ᵥ v)).re + b * (star v ⬝ᵥ (Q *ᵥ v)).re
  rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
    Complex.real_smul, Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

/-- Real linear combinations `a • P + b • Q` preserve `Matrix.IsHermitian`
(`\label{prop:vt-hg-cone}`). -/
theorem isHermitian_linComb {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (a b : ℝ) :
    (a • P + b • Q).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.ext_iff]
  intro i j
  have h₁ : star (P j i) = P i j := by
    simpa [conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) hP
  have h₂ : star (Q j i) = Q i j := by
    simpa [conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) hQ
  simp [conjTranspose_apply, Complex.real_smul, h₁, h₂]

/-- Nonnegative real linear combinations `a • P + b • Q` with `0 ≤ a`, `0 ≤ b`, and `0 < a + b`
preserve `PosHerm` (`\label{prop:vt-hg-cone}`). -/
theorem posHerm_linComb {N : ℕ} {P Q : Matrix (Fin N) (Fin N) ℂ}
    (hP : PosHerm P) (hQ : PosHerm Q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    PosHerm (a • P + b • Q) := by
  rw [posHerm_iff] at hP hQ ⊢
  refine ⟨isHermitian_linComb hP.1 hQ.1 a b, fun v hv ↦ ?_⟩
  have hp : 0 < hermQuad P v := hP.2 v hv
  have hq : 0 < hermQuad Q v := hQ.2 v hv
  rw [hermQuad_linComb]
  by_cases ha0 : a = 0
  · have hb_pos : 0 < b := by linarith
    nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

/-! ### 2. Interior Segment Lower Bounds and Minimal-Vector Set Intersection -/

/-- Along any interior point `(1 - t) • P + t • Q` (`0 < t < 1`), unit lower bounds on `U` are
preserved and `hermMins U ((1 - t) • P + t • Q) = hermMins U P ∩ hermMins U Q`
(`\label{thm:vt-hg-mins}`). -/
theorem hermMins_segment {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ)
    (U : Set (Fin N → ℂ)) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hPU : ∀ u ∈ U, 1 ≤ hermQuad P u) (hQU : ∀ u ∈ U, 1 ≤ hermQuad Q u) :
    (∀ u ∈ U, 1 ≤ hermQuad ((1 - t) • P + t • Q) u) ∧
      hermMins U ((1 - t) • P + t • Q) = hermMins U P ∩ hermMins U Q := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hp : 1 ≤ hermQuad P u := hPU u hu
    have hq : 1 ≤ hermQuad Q u := hQU u hu
    rw [hermQuad_linComb]
    nlinarith
  · ext u
    simp only [Set.mem_inter_iff, mem_hermMins]
    constructor
    · rintro ⟨hu, hmid⟩
      have hp : 1 ≤ hermQuad P u := hPU u hu
      have hq : 1 ≤ hermQuad Q u := hQU u hu
      rw [hermQuad_linComb] at hmid
      have hp_eq : hermQuad P u = 1 := by nlinarith
      have hq_eq : hermQuad Q u = 1 := by nlinarith
      exact ⟨⟨hu, hp_eq⟩, ⟨hu, hq_eq⟩⟩
    · rintro ⟨⟨hu, hp_eq⟩, ⟨_, hq_eq⟩⟩
      refine ⟨hu, ?_⟩
      rw [hermQuad_linComb, hp_eq, hq_eq]
      ring

/-! ### 3. Integral Contracting Homotopies and `BoundedChainStep` Acyclicity -/

/-- Every integral `bdryOut`-cycle `x` of a `BoundedChainStep` admitting homotopy matrices `H` and
`G` with `S.bdryIn * H + G * S.bdryOut = 1` satisfies `S.bdryIn *ᵥ (H *ᵥ x) = x`
(`\label{thm:vt-hg-acyclic}`). -/
theorem cycle_eq_bdryIn {a b c : ℕ} (S : BoundedChainStep a b c)
    (H : Matrix (Fin a) (Fin b) ℤ) (G : Matrix (Fin b) (Fin c) ℤ)
    (hHG : S.bdryIn * H + G * S.bdryOut = 1)
    {x : Fin b → ℤ} (hx : S.bdryOut *ᵥ x = 0) :
    S.bdryIn *ᵥ (H *ᵥ x) = x := by
  calc S.bdryIn *ᵥ (H *ᵥ x)
      = (S.bdryIn * H) *ᵥ x + G *ᵥ (S.bdryOut *ᵥ x) := by
          rw [mulVec_mulVec, hx, mulVec_zero, add_zero]
    _ = (S.bdryIn * H + G * S.bdryOut) *ᵥ x := by
          rw [mulVec_mulVec, ← add_mulVec]
    _ = (1 : Matrix (Fin b) (Fin b) ℤ) *ᵥ x := by rw [hHG]
    _ = x := one_mulVec x

/-- Integral contracting homotopy matrices `S.bdryIn * H + G * S.bdryOut = 1` force
`Subsingleton (stepHomology S)` (`\label{thm:vt-hg-acyclic}`). -/
theorem homology_subsingleton {a b c : ℕ} (S : BoundedChainStep a b c)
    (H : Matrix (Fin a) (Fin b) ℤ) (G : Matrix (Fin b) (Fin c) ℤ)
    (hHG : S.bdryIn * H + G * S.bdryOut = 1) :
    Subsingleton (stepHomology S) := by
  let B :=
    (LinearMap.range S.bdryIn.mulVecLin).comap (LinearMap.ker S.bdryOut.mulVecLin).subtype
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective B z₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective B z₂
  refine (Submodule.Quotient.eq B).mpr ?_
  rw [Submodule.mem_comap]
  have hker : S.bdryOut *ᵥ (x₁ - x₂).1 = 0 := by
    simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp (x₁ - x₂).2
  refine ⟨H *ᵥ (x₁ - x₂).1, ?_⟩
  simpa [Matrix.mulVecLin_apply] using cycle_eq_bdryIn S H G hHG hker


/-- Combined convexity of `PosHerm` and exact minimal-locus intersection along `(1 - t) • P + t • Q`
for `0 < t < 1` (`\label{thm:vt-hg-mins}`). -/
theorem convex_hermMins {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ)
    (U : Set (Fin N → ℂ)) {t : ℝ} (hP : PosHerm P) (hQ : PosHerm Q)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (hPU : ∀ u ∈ U, 1 ≤ hermQuad P u) (hQU : ∀ u ∈ U, 1 ≤ hermQuad Q u) :
    PosHerm ((1 - t) • P + t • Q) ∧
      (∀ u ∈ U, 1 ≤ hermQuad ((1 - t) • P + t • Q) u) ∧
      hermMins U ((1 - t) • P + t • Q) = hermMins U P ∩ hermMins U Q := by
  have hpos : PosHerm ((1 - t) • P + t • Q) :=
    posHerm_linComb hP hQ (by linarith) ht₀.le (by linarith)
  obtain ⟨hlow, hmins⟩ := hermMins_segment P Q U ht₀ ht₁ hPU hQU
  exact ⟨hpos, hlow, hmins⟩

/-! ### 4. Rational Orthogonal Decomposition and Positive-Definite Harmonic Vanishing -/

private theorem exists_rat_orth_decomp {b : ℕ} :
    ∀ (m : ℕ) (col : Fin m → Fin b → ℚ) (z : Fin b → ℚ),
      ∃ (y : Fin m → ℚ) (h : Fin b → ℚ),
        z = (∑ j : Fin m, y j • col j) + h ∧ ∀ j : Fin m, col j ⬝ᵥ h = 0
  | 0, _, z => ⟨Fin.elim0, z, by simp, fun j ↦ Fin.elim0 j⟩
  | m + 1, col, z => by
      let col₀ : Fin m → Fin b → ℚ := fun j ↦ col j.castSucc
      let vlast : Fin b → ℚ := col (Fin.last m)
      obtain ⟨α, w, hv, hw⟩ := exists_rat_orth_decomp m col₀ vlast
      obtain ⟨y₀, h₀, hz, hh₀⟩ := exists_rat_orth_decomp m col₀ z
      let μ : ℚ := (w ⬝ᵥ h₀) / (w ⬝ᵥ w)
      let h : Fin b → ℚ := h₀ - μ • w
      let y : Fin (m + 1) → ℚ := Fin.snoc (fun j ↦ y₀ j - μ * α j) μ
      have hw_orth : w ⬝ᵥ h = 0 := by
        by_cases hw0 : w = 0
        · simp [hw0]
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
          have hww_pos : 0 < w ⬝ᵥ w :=
            Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
              ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
          have hww_ne : w ⬝ᵥ w ≠ 0 := ne_of_gt hww_pos
          change w ⬝ᵥ (h₀ - μ • w) = 0
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hww_ne, sub_self]
      have hcol₀_orth : ∀ j : Fin m, col₀ j ⬝ᵥ h = 0 := fun j ↦ by
        change col₀ j ⬝ᵥ (h₀ - μ • w) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hh₀ j, hw j, mul_zero, sub_zero]
      refine ⟨y, h, ?_, ?_⟩
      · ext i
        have hsum : (∑ j : Fin (m + 1), y j • col j) i =
            (∑ j : Fin m, (y₀ j - μ * α j) * col₀ j i) + μ * vlast i := by
          rw [Fin.sum_univ_castSucc]
          simp [y, col₀, vlast, Finset.sum_apply]
        have hv_i : vlast i = (∑ j : Fin m, α j * col₀ j i) + w i := by
          simpa [Finset.sum_apply] using congrFun hv i
        have hz_i : z i = (∑ j : Fin m, y₀ j * col₀ j i) + h₀ i := by
          simpa [Finset.sum_apply] using congrFun hz i
        have hlin : (∑ j : Fin m, (y₀ j - μ * α j) * col₀ j i) =
            (∑ j : Fin m, y₀ j * col₀ j i) - μ * (∑ j : Fin m, α j * col₀ j i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        change z i = (∑ j : Fin (m + 1), y j • col j) i + (h₀ i - μ * w i)
        rw [hz_i, hsum, hlin, hv_i]
        ring
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ hcol₀_orth j₀) j
        change vlast ⬝ᵥ h = 0
        rw [hv, add_dotProduct, hw_orth, add_zero]
        have hsum_dot : (∑ j₀ : Fin m, α j₀ • col₀ j₀) ⬝ᵥ h =
            ∑ j₀ : Fin m, α j₀ * (col₀ j₀ ⬝ᵥ h) := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [smul_dotProduct, smul_eq_mul]
        rw [hsum_dot]
        exact Finset.sum_eq_zero fun j₀ _ ↦ by rw [hcol₀_orth j₀, mul_zero]

private theorem exists_nsmul_mem_range_of_harmonic {a b c : ℕ} (S : BoundedChainStep a b c)
    (K : Matrix (Fin b) (Fin b) ℝ)
    (hPos : ∀ v : Fin b → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (K *ᵥ v))
    (hHarm : ∀ x : Fin b → ℝ,
      (S.bdryOut.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 →
      (S.bdryIn.transpose.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 →
      x ⬝ᵥ (K *ᵥ x) ≤ 0)
    (z : Fin b → ℤ) (hz : S.bdryOut *ᵥ z = 0) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : Fin a → ℤ, S.bdryIn *ᵥ w = D • z := by
  let A_Q : Matrix (Fin b) (Fin a) ℚ := S.bdryIn.map (Int.cast : ℤ → ℚ)
  let C_Q : Matrix (Fin c) (Fin b) ℚ := S.bdryOut.map (Int.cast : ℤ → ℚ)
  let z_Q : Fin b → ℚ := fun i ↦ (z i : ℚ)
  let col : Fin a → Fin b → ℚ := fun j i ↦ A_Q i j
  obtain ⟨y, h, hz_decomp, h_orth⟩ := exists_rat_orth_decomp a col z_Q
  have hcol_eq : (∑ j : Fin a, y j • col j) = A_Q *ᵥ y := by
    ext i
    simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, mul_comm]
  rw [hcol_eq] at hz_decomp
  have hCz_zero : C_Q *ᵥ z_Q = 0 := by
    ext k
    have hzk : (S.bdryOut *ᵥ z) k = 0 := congrFun hz k
    change (∑ i : Fin b, (S.bdryOut k i : ℚ) * (z i : ℚ)) = 0
    have hcast : (∑ i : Fin b, (S.bdryOut k i : ℚ) * (z i : ℚ)) =
        (((S.bdryOut *ᵥ z) k : ℤ) : ℚ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hcast, hzk, Int.cast_zero]
  have hCA : C_Q * A_Q = 0 := by
    ext k j
    have h0 : (S.bdryOut * S.bdryIn) k j = 0 := by
      rw [S.compZero]
      rfl
    change (C_Q * A_Q) k j = 0
    have hcast : (C_Q * A_Q) k j = (((S.bdryOut * S.bdryIn) k j : ℤ) : ℚ) := by
      simp [C_Q, A_Q, Matrix.mul_apply]
    rw [hcast, h0, Int.cast_zero]
  have hCh_zero : C_Q *ᵥ h = 0 := by
    have hCz := congrArg (C_Q *ᵥ ·) hz_decomp
    rw [hCz_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec, hCA, Matrix.zero_mulVec,
      zero_add] at hCz
    exact hCz.symm
  let h_R : Fin b → ℝ := fun i ↦ (h i : ℝ)
  have hout_R : (S.bdryOut.map (Int.cast : ℤ → ℝ)) *ᵥ h_R = 0 := by
    ext k
    have hck : (C_Q *ᵥ h) k = 0 := congrFun hCh_zero k
    change (∑ i : Fin b, (S.bdryOut k i : ℝ) * (h i : ℝ)) = 0
    have hcast : (∑ i : Fin b, (S.bdryOut k i : ℝ) * (h i : ℝ)) =
        (((C_Q *ᵥ h) k : ℚ) : ℝ) := by
      simp [C_Q, Matrix.mulVec, dotProduct]
    rw [hcast, hck, Rat.cast_zero]
  have hin_R : (S.bdryIn.transpose.map (Int.cast : ℤ → ℝ)) *ᵥ h_R = 0 := by
    ext j
    have hoj : col j ⬝ᵥ h = 0 := h_orth j
    change (∑ i : Fin b, (S.bdryIn i j : ℝ) * (h i : ℝ)) = 0
    have hcast : (∑ i : Fin b, (S.bdryIn i j : ℝ) * (h i : ℝ)) =
        ((col j ⬝ᵥ h : ℚ) : ℝ) := by
      simp [col, A_Q, dotProduct]
    rw [hcast, hoj, Rat.cast_zero]
  have hh0 : h = 0 := by
    by_contra hh_ne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hh_ne
    have hhR_ne : h_R ≠ 0 := fun h0 ↦ hi₀ (Rat.cast_eq_zero.mp (congrFun h0 i₀))
    exact not_lt_of_ge (hHarm h_R hout_R hin_R) (hPos h_R hhR_ne)
  rw [hh0, add_zero] at hz_decomp
  let D : ℕ := ∏ j : Fin a, (y j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (y j).den_pos
  have hdvd : ∀ j : Fin a, ∃ m : ℕ, D = (y j).den * m :=
    fun j ↦ Finset.dvd_prod_of_mem (fun k ↦ (y k).den) (Finset.mem_univ j)
  let w : Fin a → ℤ := fun j ↦ (y j).num * Nat.cast (Classical.choose (hdvd j))
  have hw_cast : ∀ j : Fin a, (w j : ℚ) = (D : ℚ) * y j := fun j ↦ by
    let m : ℕ := Classical.choose (hdvd j)
    have hm : D = (y j).den * m := Classical.choose_spec (hdvd j)
    have hnum : y j * ((y j).den : ℚ) = ((y j).num : ℚ) := Rat.mul_den_eq_num (y j)
    change (((y j).num * (m : ℤ) : ℤ) : ℚ) = (D : ℚ) * y j
    push_cast [hm]
    rw [← hnum]
    ring
  refine ⟨D, hD_pos, w, ?_⟩
  ext i
  apply Int.cast_injective (α := ℚ)
  have hzi : (A_Q *ᵥ y) i = z_Q i := congrFun hz_decomp.symm i
  calc
    (((S.bdryIn *ᵥ w) i : ℤ) : ℚ)
        = ∑ j : Fin a, (S.bdryIn i j : ℚ) * (w j : ℚ) := by
            simp [Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin a, (D : ℚ) * ((S.bdryIn i j : ℚ) * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hw_cast j]
          ring
    _ = (D : ℚ) * (A_Q *ᵥ y) i := by
          rw [← Finset.mul_sum]
          rfl
    _ = (D : ℚ) * (z i : ℚ) := by rw [hzi]
    _ = (((D • z) i : ℤ) : ℚ) := by simp

/-- **Positive-Definite Harmonic Vanishing and Chain-Step Homology Finiteness**
(`\label{thm:vt-hg-harmonic}`): if `K : Matrix (Fin b) (Fin b) ℝ` is strictly positive on
nonzero vectors and nonpositive on real harmonic vectors (`S.bdryOut *ᵥ x = 0` and
`S.bdryInᵀ *ᵥ x = 0`), then every element of `stepHomology S` lies in `addTorsionSubgroup
(stepHomology S)`
and `stepHomology S` is `Finite`. -/
theorem torsion_finite_stepHomology {a b c : ℕ} (S : BoundedChainStep a b c)
    (K : Matrix (Fin b) (Fin b) ℝ)
    (hPos : ∀ v : Fin b → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (K *ᵥ v))
    (hHarm : ∀ x : Fin b → ℝ,
      (S.bdryOut.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 →
      (S.bdryIn.transpose.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 →
      x ⬝ᵥ (K *ᵥ x) ≤ 0) :
    (∀ z : stepHomology S, z ∈ addTorsionSubgroup (stepHomology S)) ∧ Finite (stepHomology S) := by
  let Z : Submodule ℤ (Fin b → ℤ) := LinearMap.ker S.bdryOut.mulVecLin
  let B : AddSubgroup ↥Z := ((LinearMap.range S.bdryIn.mulVecLin).comap Z.subtype).toAddSubgroup
  let q : ↥Z →+ stepHomology S := QuotientAddGroup.mk' B
  have hq_surj : Function.Surjective q := QuotientAddGroup.mk'_surjective B
  have hTors : ∀ x : stepHomology S, x ∈ addTorsionSubgroup (stepHomology S) := by
    intro x
    obtain ⟨z, rfl⟩ := hq_surj x
    have hz : S.bdryOut *ᵥ z.1 = 0 := LinearMap.mem_ker.mp z.2
    obtain ⟨D, hD_pos, w, hw⟩ := exists_nsmul_mem_range_of_harmonic S K hPos hHarm z.1 hz
    rw [mem_addTorsionSubgroup_iff]
    refine ⟨D, hD_pos, ?_⟩
    rw [← map_nsmul q D z]
    change QuotientAddGroup.mk' B (D • z) = (0 : ↥Z ⧸ B)
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨w, hw⟩
  refine ⟨hTors, ?_⟩
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian Z
  have hgZ : ∀ g : G, g.1 ∈ Z := fun g ↦ hG ▸ Submodule.subset_span g.2
  let gen : G → stepHomology S := fun g ↦ q ⟨g.1, hgZ g⟩
  have hgen_tor : ∀ g : G, ∃ n : ℕ, 0 < n ∧ n • gen g = 0 :=
    fun g ↦ mem_addTorsionSubgroup_iff.mp (hTors (gen g))
  let ord : G → ℕ := fun g ↦ Classical.choose (hgen_tor g)
  have hord_pos : ∀ g : G, 0 < ord g := fun g ↦ (Classical.choose_spec (hgen_tor g)).1
  have hord_zero : ∀ g : G, ord g • gen g = 0 := fun g ↦ (Classical.choose_spec (hgen_tor g)).2
  let eval : (∀ g : G, Fin (ord g)) → stepHomology S :=
    fun r ↦ ∑ g : G, (r g).1 • gen g
  refine Finite.of_surjective eval fun x ↦ ?_
  obtain ⟨z, rfl⟩ := hq_surj x
  have hz_span : z.1 ∈ Submodule.span ℤ (G : Set (Fin b → ℤ)) := hG.symm ▸ z.2
  obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hz_span
  have hz_eq : z = ∑ g : G, f g.1 • (⟨g.1, hgZ g⟩ : ↥Z) := by
    apply Subtype.ext
    change z.1 = (Z.subtype.toAddMonoidHom (∑ g : G, f g.1 • (⟨g.1, hgZ g⟩ : ↥Z)))
    rw [map_sum]
    have hcoe : (∑ g : G, Z.subtype.toAddMonoidHom (f g.1 • (⟨g.1, hgZ g⟩ : ↥Z))) =
        ∑ a ∈ G, f a • a := by
      rw [← Finset.sum_attach G]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      exact map_zsmul Z.subtype.toAddMonoidHom (f g.1) ⟨g.1, hgZ g⟩
    exact hf.symm.trans hcoe.symm
  let r : ∀ g : G, Fin (ord g) := fun g ↦
    have hmZ : (0 : ℤ) < (ord g : ℤ) := Nat.cast_pos.mpr (hord_pos g)
    have hnonneg : 0 ≤ f g.1 % (ord g : ℤ) := Int.emod_nonneg (f g.1) (ne_of_gt hmZ)
    have hlt : f g.1 % (ord g : ℤ) < (ord g : ℤ) := Int.emod_lt_of_pos (f g.1) hmZ
    ⟨(f g.1 % (ord g : ℤ)).toNat, (Int.toNat_lt hnonneg).mpr hlt⟩
  refine ⟨r, ?_⟩
  dsimp only [eval]
  rw [hz_eq, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_zsmul]
  have hmZ : (0 : ℤ) < (ord g : ℤ) := Nat.cast_pos.mpr (hord_pos g)
  have hnonneg : 0 ≤ f g.1 % (ord g : ℤ) := Int.emod_nonneg (f g.1) (ne_of_gt hmZ)
  have hdiv : (ord g : ℤ) * (f g.1 / (ord g : ℤ)) + f g.1 % (ord g : ℤ) = f g.1 := by
    have hmod := Int.emod_def (f g.1) (ord g : ℤ)
    linarith
  have hr_cast : ((r g).1 : ℤ) = f g.1 % (ord g : ℤ) := Int.toNat_of_nonneg hnonneg
  rw [← hdiv, add_zsmul, mul_comm (ord g : ℤ), mul_zsmul, natCast_zsmul, hord_zero g,
    zsmul_zero, zero_add, ← hr_cast, natCast_zsmul]

/-! ### 5. Concrete Rank-1 Ground Realization -/

/-- Concrete rank-`1` ground witness over `ℂ` and `ℤ` exercising `PosHerm`, `hermMins`,
`convex_hermMins`, and `homology_subsingleton` on `unitChainStep` (`\label{prop:vt-hg-ground}`). -/
theorem ground_hermitian_acyclic :
    PosHerm (((1 : ℝ) - 1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      hermMins {(fun _ : Fin 1 ↦ (1 : ℂ))}
        (((1 : ℝ) - 1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        {(fun _ : Fin 1 ↦ (1 : ℂ))} ∧
      Subsingleton (stepHomology unitChainStep) := by
  have hP : PosHerm (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [posHerm_iff]
    refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      fin_cases i
      exact h0)
    unfold hermQuad
    simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, RCLike.star_def]
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    rcases ne_or_eq (v 0).re 0 with hre | hre
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hre) (mul_self_nonneg _)
    · have him : (v 0).im ≠ 0 := fun him ↦ hv0 (Complex.ext hre him)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr him)
  have hquad : hermQuad (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ : Fin 1 ↦ (1 : ℂ)) = 1 := by
    unfold hermQuad
    simp [dotProduct]
  have hlow : ∀ u ∈ ({(fun _ : Fin 1 ↦ (1 : ℂ))} : Set (Fin 1 → ℂ)),
      1 ≤ hermQuad (1 : Matrix (Fin 1) (Fin 1) ℂ) u := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu, hquad]
  obtain ⟨hpos, _, hmins⟩ :=
    convex_hermMins (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      {(fun _ : Fin 1 ↦ (1 : ℂ))} (t := 1 / 2) hP hP (by norm_num) (by norm_num) hlow hlow
  refine ⟨hpos, ?_, ?_⟩
  · rw [hmins, Set.inter_self]
    ext u
    simp only [mem_hermMins, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hu ▸ hquad⟩⟩
  · refine homology_subsingleton unitChainStep 1 0 ?_
    change (1 : Matrix (Fin 1) (Fin 1) ℤ) * 1 + 0 * 0 = 1
    simp

end PaperLib.Algebra.KTheory.VoronoiTorsion.HermitianGeodesic

end
