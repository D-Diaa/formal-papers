/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal
public import PaperLib.NumberTheory.NumberField.CMField

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CM Weil-Number Purity and Ramanujan–Petersson Satake Unit-Circle Descent

Strictly below `PaperLib.NumberTheory.Automorphic.PolarizedGalois`, building on
`PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal` and
`PaperLib.NumberTheory.NumberField.CMField`, this module develops under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) textbook CM Weil-number archimedean purity and the
descent from Frobenius Weil purity to the generalized Ramanujan–Petersson Satake unit-circle and
trace bounds (following A. Weil (1955), P. Deligne, *Publ. Math. IHÉS* **43** (1974), L. Clozel
(1990), and S. W. Shin, *Ann. of Math.* **173** (2011)):

1. **CM Weil-number archimedean purity over any CM number field $K$**:
   `IsCMWeilNumber`, `norm_embedding_of_mul_complexConj_eq_zpow` ($m \in \mathbb{Z}$),
   `norm_embedding_of_mul_complexConj_eq_natPow` ($m \in \mathbb{N}$),
   `infinitePlace_of_mul_complexConj_eq_natPow`, unit-circle subgroup specialization at $m = 0$
   (`mem_unitCircleSubgroup_of_mul_complexConj_eq_one`), and algebraic-closure CM Weil lifting
   (`norm_algClosure_of_cmWeilNumber`).
2. **Frobenius Weil purity to Ramanujan–Petersson Satake unit-circle & trace bounds**:
   `IsWeilPureFrobPoly`, `localFrobSatakePoly`, `eval_unramifiedSatakeInvPoly`,
   `isWeilPureFrobPoly_rationalInvPoly_of_cmWeil`, local and global unit-circle theorems
   (`norm_satake_eq_one_of_weilPure`, `norm_satakeParam_eq_one`), unitary conjugation symmetry
   (`conj_satakeParam_eq_inv`), determinant norm (`norm_prod_satakeParam_eq_one`), generalized
   Ramanujan–Petersson trace bounds (`norm_sum_satake_le_of_weilPure`, `norm_sum_satakeParam_le`,
   `norm_sum_frobSatakeParam_le`), and local Euler-factor nonvanishing off the unit circle
   (`eval_unramifiedSatakeInvPoly_ne_zero_of_weilPure`,
   `eval_unramifiedSatakeInvPoly_ne_zero_of_norm_lt_one`).
3. **Borel Eisenstein sharpness counterexample without Weil purity**:
   `borelEisensteinSatake` at rank $n = 2$ for every $q \ge 2$, having trivial determinant `1`,
   self-dual Satake polynomial, and rational Frobenius polynomial
   `borelEisensteinFrobPoly q = rationalInvPoly ![(q : AlgebraicClosure ℚ), 1]`, yet failing
   `IsWeilPureFrobPoly q (2 - 1)` and strictly violating the Ramanujan–Petersson bound
   `2 < ‖∑ j : Fin 2, (borelEisensteinSatake q j : ℂ)‖` (`lt_norm_sum_borelEisensteinSatake`,
   `exists_satake_not_weilPure_gt_ramanujan`).

## Source correspondence (`RamanujanPurityDescent.tex`, `\label{sec:pra-rpd-overview}`)

- `\label{def:pra-rpd-weil-purity}`: `IsCMWeilNumber`, `isCMWeilNumber_iff`,
  `IsWeilPureFrobPoly`, `isWeilPureFrobPoly_iff`, `localFrobSatakePoly`,
  `localFrobSatakePoly_def`, `coeff_zero_localFrobSatakePoly`,
  `frobNormalizedSatakePoly_eq_localFrobSatakePoly`, `borelEisensteinSatake`,
  `borelEisensteinFrobPoly`, `coeff_zero_borelEisensteinFrobPoly`.
- `\label{thm:pra-rpd-cm-weil-purity}`: `norm_embedding_of_mul_complexConj_eq_zpow`,
  `norm_embedding_of_mul_complexConj_eq_natPow`, `infinitePlace_of_mul_complexConj_eq_natPow`,
  `IsCMWeilNumber.ne_zero`, `IsCMWeilNumber.norm_embedding`, `IsCMWeilNumber.inv_norm_embedding`,
  `mem_unitCircleSubgroup_of_mul_complexConj_eq_one`, `norm_algClosure_of_cmWeilNumber`.
- `\label{thm:pra-rpd-ramanujan-bound}`: `eval_unramifiedSatakeInvPoly`,
  `eval_unramifiedSatakeInvPoly_eq_zero_iff`, `isWeilPureFrobPoly_one`, `IsWeilPureFrobPoly.mul`,
  `isWeilPureFrobPoly_rationalInvPoly_of_cmWeil`, `norm_satake_eq_one_of_weilPure`,
  `norm_prod_satake_eq_one_of_weilPure`, `norm_sum_satake_le_of_weilPure`,
  `norm_satakeParam_eq_one`, `norm_inv_satakeParam_eq_one`, `conj_satakeParam_eq_inv`,
  `norm_prod_satakeParam_eq_one`, `norm_sum_satakeParam_le`, `norm_sum_frobSatakeParam_le`,
  `eval_unramifiedSatakeInvPoly_ne_zero_of_weilPure`,
  `eval_unramifiedSatakeInvPoly_ne_zero_of_norm_lt_one`.
- `\label{thm:pra-rpd-eisenstein-sharpness}`: `prod_borelEisensteinSatake`,
  `unramifiedSatakeInvPoly_borelEisensteinSatake_inv`, `map_borelEisensteinFrobPoly`,
  `not_isWeilPureFrobPoly_borelEisensteinFrobPoly`, `one_lt_norm_borelEisensteinSatake_zero`,
  `lt_norm_sum_borelEisensteinSatake`, `exists_satake_not_weilPure_gt_ramanujan`.
-/

public noncomputable section

open PaperLib.AutomorphicForm Complex IsDedekindDomain NumberField Polynomial
open PaperLib.CaraianiLocalGlobal
open scoped BigOperators ComplexConjugate NumberField

namespace PaperLib.RamanujanPurityDescent

/-! ### 1. CM Weil-Number Purity Over CM Number Fields -/

section CMWeilNumberPurity

/-- A CM $(q, m)$-Weil number in a CM number field $K$: an element $\beta \in K$ with $q \ge 1$
satisfying $\beta \cdot \overline{\beta} = q^m$ under the intrinsic CM complex conjugation
`IsCMField.complexConj K`. -/
@[expose] def IsCMWeilNumber {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (q m : ℕ) (β : K) : Prop :=
  1 ≤ q ∧ β * IsCMField.complexConj K β = (q : K) ^ m

/-- Definitional characterization of `IsCMWeilNumber`. -/
theorem isCMWeilNumber_iff {K : Type*} [Field K] [NumberField K] [IsCMField K]
    (q m : ℕ) (β : K) :
    IsCMWeilNumber q m β ↔ 1 ≤ q ∧ β * IsCMField.complexConj K β = (q : K) ^ m :=
  Iff.rfl

/-- **CM Weil-Number Purity Theorem ($\mathbb{Z}$-weight form)** (Weil 1955; Shimura 1971):
for any CM number field $K$, integer weight $m \in \mathbb{Z}$, integer $q \ge 1$, and $\beta \in K$
satisfying $\beta \cdot \overline{\beta} = q^m$, every complex embedding $\tau : K \to+* \mathbb{C}$
satisfies $\|\tau(\beta)\| = q^{m / 2}$. -/
theorem norm_embedding_of_mul_complexConj_eq_zpow {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {q : ℕ} (hq : 1 ≤ q) (m : ℤ) {β : K}
    (hβ : β * IsCMField.complexConj K β = (q : K) ^ m) (τ : K →+* ℂ) :
    ‖τ β‖ = (q : ℝ) ^ ((m : ℝ) / 2) := by
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := (Nat.cast_pos.mpr hq).le
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) (congrArg τ hβ)
  rw [map_mul, IsCMField.complexEmbedding_complexConj, norm_mul, Complex.norm_conj, ← sq,
    map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast] at hnorm
  have hrhs : ((q : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (q : ℝ) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_nn]
    have hmul : (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = (m : ℝ) := by norm_num
    rw [hmul, Real.rpow_intCast]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq_nn _)).mp (hnorm.trans hrhs.symm)

/-- **CM Weil-Number Purity Theorem ($\mathbb{N}$-weight form)** (Weil 1955; Deligne 1974;
Shin 2011): for any CM number field $K$, natural weight $m \in \mathbb{N}$, integer $q \ge 1$, and
$\beta \in K$ with $\beta \cdot \overline{\beta} = q^m$, every complex embedding
$\tau : K \to+* \mathbb{C}$ satisfies $\|\tau(\beta)\| = q^{m / 2}$. -/
theorem norm_embedding_of_mul_complexConj_eq_natPow {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {q : ℕ} (hq : 1 ≤ q) (m : ℕ) {β : K}
    (hβ : β * IsCMField.complexConj K β = (q : K) ^ m) (τ : K →+* ℂ) :
    ‖τ β‖ = (q : ℝ) ^ ((m : ℝ) / 2) := by
  have hβz : β * IsCMField.complexConj K β = (q : K) ^ (m : ℤ) := by rwa [zpow_natCast]
  simpa only [Int.cast_natCast] using norm_embedding_of_mul_complexConj_eq_zpow hq (m : ℤ) hβz τ

/-- Infinite-place valuation form of CM Weil-number purity: at every archimedean place
$w : \mathrm{InfinitePlace}\,K$, $w(\beta) = q^{m / 2}$. -/
theorem infinitePlace_of_mul_complexConj_eq_natPow {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {q : ℕ} (hq : 1 ≤ q) (m : ℕ) {β : K}
    (hβ : β * IsCMField.complexConj K β = (q : K) ^ m) (w : InfinitePlace K) :
    w β = (q : ℝ) ^ ((m : ℝ) / 2) := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_of_mul_complexConj_eq_natPow hq m hβ w.embedding

/-- Every CM $(q, m)$-Weil number is nonzero. -/
theorem IsCMWeilNumber.ne_zero {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {q m : ℕ} {β : K} (h : IsCMWeilNumber q m β) : β ≠ 0 := by
  intro h0
  rcases h with ⟨hq, hmul⟩
  rw [h0, zero_mul] at hmul
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact pow_ne_zero m hq0 hmul.symm

/-- Every CM $(q, m)$-Weil number has archimedean absolute value $q^{m / 2}$ under every
$\tau : K \to+* \mathbb{C}$. -/
theorem IsCMWeilNumber.norm_embedding {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {q m : ℕ} {β : K} (h : IsCMWeilNumber q m β) (τ : K →+* ℂ) :
    ‖τ β‖ = (q : ℝ) ^ ((m : ℝ) / 2) :=
  norm_embedding_of_mul_complexConj_eq_natPow h.1 m h.2 τ

/-- Reciprocal root norm $\|(\tau \beta)^{-1}\|^{-1} = q^{m / 2}$ for any CM $(q, m)$-Weil
number. -/
theorem IsCMWeilNumber.inv_norm_embedding {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {q m : ℕ} {β : K} (h : IsCMWeilNumber q m β) (τ : K →+* ℂ) :
    ‖(τ β)⁻¹‖⁻¹ = (q : ℝ) ^ ((m : ℝ) / 2) := by
  rw [norm_inv, inv_inv, h.norm_embedding τ]

/-- Weight-$0$ specialization: any unit $u \in K^\times$ in a CM number field satisfying
$u \cdot \overline{u} = 1$ belongs to `NumberField.unitCircleSubgroup K`. -/
theorem mem_unitCircleSubgroup_of_mul_complexConj_eq_one {K : Type*} [Field K] [NumberField K]
    [IsCMField K] {u : Kˣ} (hu : (u : K) * IsCMField.complexConj K (u : K) = 1) :
    u ∈ NumberField.unitCircleSubgroup K := by
  rw [NumberField.mem_unitCircleSubgroup_iff_complexEmbedding]
  intro φ
  have hu' : (u : K) * IsCMField.complexConj K (u : K) = ((1 : ℕ) : K) ^ (0 : ℕ) := by
    simpa using hu
  simpa using norm_embedding_of_mul_complexConj_eq_natPow (le_refl 1) 0 hu' φ

/-- **Algebraic-Closure CM Weil Purity**: if $x \in \overline{\mathbb{Q}}$ is the image of a CM
$(q, m)$-Weil number from some CM number field $K$, then $\|\iota(x)\| = q^{m / 2}$ under every
complex embedding $\iota : \overline{\mathbb{Q}} \to+* \mathbb{C}$. -/
theorem norm_algClosure_of_cmWeilNumber {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {q m : ℕ} {β : K} (hβ : IsCMWeilNumber q m β)
    (f : K →+* AlgebraicClosure ℚ) (ι : AlgebraicClosure ℚ →+* ℂ) :
    ‖ι (f β)‖ = (q : ℝ) ^ ((m : ℝ) / 2) :=
  hβ.norm_embedding (ι.comp f)

end CMWeilNumberPurity

/-! ### 2. Frobenius Weil Purity -> Ramanujan–Petersson Satake Unit-Circle & Trace Bounds -/

section RamanujanSatakeBounds

/-- Pointwise evaluation of `unramifiedSatakeInvPoly β` at $z \in \mathbb{C}$ as the finite Euler
product $\prod_{j = 0}^{n - 1} (1 - \beta_j z)$. -/
theorem eval_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) (z : ℂ) :
    (unramifiedSatakeInvPoly β).eval z = ∏ j : Fin n, (1 - β j * z) := by
  rw [unramifiedSatakeInvPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Root characterization for `unramifiedSatakeInvPoly β`. -/
theorem eval_unramifiedSatakeInvPoly_eq_zero_iff {n : ℕ} (β : Fin n → ℂ) (z : ℂ) :
    (unramifiedSatakeInvPoly β).eval z = 0 ↔ ∃ j : Fin n, β j * z = 1 := by
  rw [eval_unramifiedSatakeInvPoly, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, (sub_eq_zero.mp hj).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, sub_eq_zero.mpr hj.symm⟩⟩

/-- Textbook Weil purity of an inverse Frobenius polynomial $P \in \overline{\mathbb{Q}}[X]$ at
norm scale $q$ and integer weight $\mathrm{wt}$: under every complex embedding
$\iota : \overline{\mathbb{Q}} \to+* \mathbb{C}$, every nonzero root $z \in \mathbb{C}^\times$ of
$P^\iota(z) = 0$ satisfies $\|z\|^{-1} = q^{\mathrm{wt} / 2}$. -/
@[expose] def IsWeilPureFrobPoly (q wt : ℕ) (P : (AlgebraicClosure ℚ)[X]) : Prop :=
  ∀ (ι : AlgebraicClosure ℚ →+* ℂ) (z : ℂ),
    z ≠ 0 → (P.map ι).eval z = 0 → ‖z‖⁻¹ = (q : ℝ) ^ ((wt : ℝ) / 2)

/-- Definitional characterization of `IsWeilPureFrobPoly`. -/
theorem isWeilPureFrobPoly_iff (q wt : ℕ) (P : (AlgebraicClosure ℚ)[X]) :
    IsWeilPureFrobPoly q wt P ↔
      ∀ (ι : AlgebraicClosure ℚ →+* ℂ) (z : ℂ),
        z ≠ 0 → (P.map ι).eval z = 0 → ‖z‖⁻¹ = (q : ℝ) ^ ((wt : ℝ) / 2) :=
  Iff.rfl

/-- The constant polynomial $1 \in \overline{\mathbb{Q}}[X]$ is vacuously Weil-pure for any
$(q, \mathrm{wt})$. -/
theorem isWeilPureFrobPoly_one (q wt : ℕ) :
    IsWeilPureFrobPoly q wt (1 : (AlgebraicClosure ℚ)[X]) := by
  intro ι z _ hz
  simp at hz

/-- `IsWeilPureFrobPoly q wt` is closed under polynomial multiplication (isobaric direct sums of
pure Frobenius factors of identical weight). -/
theorem IsWeilPureFrobPoly.mul {q wt : ℕ} {P₁ P₂ : (AlgebraicClosure ℚ)[X]}
    (h₁ : IsWeilPureFrobPoly q wt P₁) (h₂ : IsWeilPureFrobPoly q wt P₂) :
    IsWeilPureFrobPoly q wt (P₁ * P₂) := by
  intro ι z hz h0
  rw [Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at h0
  exact h0.elim (h₁ ι z hz) (h₂ ι z hz)

/-- **CM Weil Numbers Produce Weil-Pure Frobenius Polynomials**: if each algebraic root parameter
$\beta_j \in \overline{\mathbb{Q}}$ has archimedean norm $q^{\mathrm{wt}/2}$ under every embedding
$\iota : \overline{\mathbb{Q}} \to+* \mathbb{C}$ (e.g., via `norm_algClosure_of_cmWeilNumber`),
then `rationalInvPoly β` satisfies `IsWeilPureFrobPoly q wt`. -/
theorem isWeilPureFrobPoly_rationalInvPoly_of_cmWeil {n : ℕ} (q wt : ℕ)
    (β : Fin n → AlgebraicClosure ℚ)
    (hβ : ∀ (j : Fin n) (ι : AlgebraicClosure ℚ →+* ℂ),
      ‖ι (β j)‖ = (q : ℝ) ^ ((wt : ℝ) / 2)) :
    IsWeilPureFrobPoly q wt (rationalInvPoly β) := by
  intro ι z _ h0
  rw [map_rationalInvPoly_eq_unramifiedSatakeInvPoly,
    eval_unramifiedSatakeInvPoly_eq_zero_iff] at h0
  obtain ⟨j, hj⟩ := h0
  have hnorm := congrArg (fun w : ℂ ↦ ‖w‖) hj
  rw [norm_mul, norm_one, hβ j ι] at hnorm
  exact inv_eq_of_mul_eq_one_left hnorm

/-- Local arithmetic-Frobenius-normalized Satake polynomial at norm scale $q \in \mathbb{N}$ for a
single Satake tuple $\alpha_w : \mathrm{Fin}\,n \to \mathbb{C}^\times$:
$\prod_{j = 0}^{n - 1} (1 - q^{(n - 1)/2} \alpha_{w, j} X) \in \mathbb{C}[X]$. -/
@[expose] def localFrobSatakePoly (q : ℕ) {n : ℕ} (αw : Fin n → ℂˣ) : ℂ[X] :=
  unramifiedSatakeInvPoly (fun j : Fin n ↦
    ((q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ))

/-- Definitional expansion of `localFrobSatakePoly`. -/
theorem localFrobSatakePoly_def (q : ℕ) {n : ℕ} (αw : Fin n → ℂˣ) :
    localFrobSatakePoly q αw =
      unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ)) :=
  rfl

/-- Constant-term normalization `(localFrobSatakePoly q αw).coeff 0 = 1`. -/
@[simp, grind =]
theorem coeff_zero_localFrobSatakePoly (q : ℕ) {n : ℕ} (αw : Fin n → ℂˣ) :
    (localFrobSatakePoly q αw).coeff 0 = 1 :=
  coeff_zero_unramifiedSatakeInvPoly _

/-- `CaraianiLocalGlobal.frobNormalizedSatakePoly w α` agrees definitionally with
`localFrobSatakePoly (Ideal.absNorm w.asIdeal) (α w)`. -/
theorem frobNormalizedSatakePoly_eq_localFrobSatakePoly {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    frobNormalizedSatakePoly w α = localFrobSatakePoly (Ideal.absNorm w.asIdeal) (α w) :=
  rfl

/-- **Local Ramanujan–Petersson Satake Unit-Circle Descent**: for any integer $q \ge 1$, rank
$n \in \mathbb{N}$, Satake tuple $\alpha_w : \mathrm{Fin}\,n \to \mathbb{C}^\times$, and
$P \in \overline{\mathbb{Q}}[X]$ with $P^{i_\infty} = \mathrm{localFrobSatakePoly}\,q\,\alpha_w$,
`IsWeilPureFrobPoly q (n - 1) P` forces $\|(\alpha_{w, j} : \mathbb{C})\| = 1$ for every $j$. -/
theorem norm_satake_eq_one_of_weilPure {n : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (αw : Fin n → ℂˣ) {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = localFrobSatakePoly q αw)
    (hpure : IsWeilPureFrobPoly q (n - 1) P) (j : Fin n) :
    ‖(αw j : ℂ)‖ = 1 := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos j)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := (q : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hqC : ((q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) = (r : ℂ) := by
    have hcast : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← Complex.ofReal_cpow hq_pos.le]
  let μj : ℂ := ((q : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ)
  have hμ_ne : μj ≠ 0 := by
    dsimp only [μj]; rw [hqC]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (αw j).ne_zero
  have heval : (P.map i_inf).eval μj⁻¹ = 0 := by
    rw [hP, localFrobSatakePoly_def, eval_unramifiedSatakeInvPoly_eq_zero_iff]
    exact ⟨j, mul_inv_cancel₀ hμ_ne⟩
  have hp := hpure i_inf μj⁻¹ (inv_ne_zero hμ_ne) heval
  rw [norm_inv, inv_inv] at hp
  have hnorm_μ : ‖μj‖ = r * ‖(αw j : ℂ)‖ := by
    dsimp only [μj]
    rw [hqC, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hwt : (q : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) = r := by
    dsimp only [r]; rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hnorm_μ, hwt] at hp
  exact mul_left_cancel₀ hr_pos.ne' (hp.trans (mul_one r).symm)

/-- Local determinant unit-circle consequence $\|\prod_j \alpha_{w, j}\| = 1$ under Weil purity. -/
theorem norm_prod_satake_eq_one_of_weilPure {n : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (αw : Fin n → ℂˣ) {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = localFrobSatakePoly q αw)
    (hpure : IsWeilPureFrobPoly q (n - 1) P) :
    ‖∏ j : Fin n, (αw j : ℂ)‖ = 1 := by
  rw [norm_prod]
  simp [norm_satake_eq_one_of_weilPure hq i_inf αw hP hpure]

/-- Local generalized Ramanujan–Petersson Satake trace bound $\|\sum_j \alpha_{w, j}\| \le n$ under
Weil purity. -/
theorem norm_sum_satake_le_of_weilPure {n : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (αw : Fin n → ℂˣ) {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = localFrobSatakePoly q αw)
    (hpure : IsWeilPureFrobPoly q (n - 1) P) :
    ‖∑ j : Fin n, (αw j : ℂ)‖ ≤ (n : ℝ) :=
  calc
    ‖∑ j : Fin n, (αw j : ℂ)‖
      ≤ ∑ j : Fin n, ‖(αw j : ℂ)‖ := norm_sum_le _ _
    _ = ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ norm_satake_eq_one_of_weilPure hq i_inf αw hP hpure j
    _ = (n : ℝ) := by simp

private lemma one_le_absNorm_heightOneSpectrum {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    1 ≤ Ideal.absNorm w.asIdeal :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))

/-- **Ramanujan–Petersson Satake Unit-Circle Theorem** (Deligne 1974; Clozel 1990; Shin 2011;
Caraiani 2012): at any unramified finite place $w$ of a number field $E$, if $P \in
\overline{\mathbb{Q}}[X]$ maps under $i_\infty$ to `frobNormalizedSatakePoly w α` and satisfies
`IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P`, then every Satake parameter lies on the
complex unit circle: $\|(\alpha_{w, j} : \mathbb{C})\| = 1$. -/
theorem norm_satakeParam_eq_one {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P) (j : Fin n) :
    ‖(α w j : ℂ)‖ = 1 :=
  norm_satake_eq_one_of_weilPure (one_le_absNorm_heightOneSpectrum w) i_inf (α w) hP hpure j

/-- Inverse Satake parameter unit-circle identity $\|(\alpha_{w, j}^{-1} : \mathbb{C})\| = 1$ under
Weil purity. -/
theorem norm_inv_satakeParam_eq_one {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P) (j : Fin n) :
    ‖(((α w j)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv, norm_satakeParam_eq_one i_inf w α hP hpure j, inv_one]

/-- Unitary complex-conjugation identity $\overline{\alpha_{w, j}} = \alpha_{w, j}^{-1}$ for
Weil-pure Satake parameters. -/
theorem conj_satakeParam_eq_inv {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P) (j : Fin n) :
    conj (α w j : ℂ) = (((α w j)⁻¹ : ℂˣ) : ℂ) := by
  have hz : ‖(α w j : ℂ)‖ = 1 := norm_satakeParam_eq_one i_inf w α hP hpure j
  have hne : (α w j : ℂ) ≠ 0 := (α w j).ne_zero
  rw [Units.val_inv_eq_inv_val]
  refine mul_left_cancel₀ hne ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one,
    mul_inv_cancel₀ hne]

/-- Determinant unit-circle norm $\|\prod_{j = 0}^{n - 1} \alpha_{w, j}\| = 1$ under Weil purity.
-/
theorem norm_prod_satakeParam_eq_one {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P) :
    ‖∏ j : Fin n, (α w j : ℂ)‖ = 1 :=
  norm_prod_satake_eq_one_of_weilPure (one_le_absNorm_heightOneSpectrum w) i_inf (α w) hP hpure

/-- **Generalized Ramanujan–Petersson Trace Bound**: under Weil purity of $P$ at place $w$, the
unramified Hecke–Satake trace satisfies $\|\sum_{j = 0}^{n - 1} \alpha_{w, j}\| \le n$. -/
theorem norm_sum_satakeParam_le {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P) :
    ‖∑ j : Fin n, (α w j : ℂ)‖ ≤ (n : ℝ) :=
  norm_sum_satake_le_of_weilPure (one_le_absNorm_heightOneSpectrum w) i_inf (α w) hP hpure

/-- Arithmetic-Frobenius Hecke trace bound
$\|\sum_{j = 0}^{n - 1} N(w)^{(n - 1)/2} \alpha_{w, j}\| \le n \cdot N(w)^{(n - 1)/2}$ under Weil
purity. -/
theorem norm_sum_frobSatakeParam_le {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P) :
    ‖∑ j : Fin n,
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)‖ ≤
      (n : ℝ) * (Ideal.absNorm w.asIdeal : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (one_le_absNorm_heightOneSpectrum w)
  let r : ℝ := (Ideal.absNorm w.asIdeal : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hN_pos _
  have hqC : ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) = (r : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← Complex.ofReal_cpow hN_pos.le]
  rw [← Finset.mul_sum, hqC, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_sum_satakeParam_le i_inf w α hP hpure) hr_pos.le

/-- Nonvanishing of the tempered local Euler polynomial $\prod_j (1 - \alpha_{w, j} z)$ away from
the unit circle $\|z\| = 1$. -/
theorem eval_unramifiedSatakeInvPoly_ne_zero_of_weilPure {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P)
    {z : ℂ} (hz : ‖z‖ ≠ 1) :
    (unramifiedSatakeInvPoly (fun j ↦ (α w j : ℂ))).eval z ≠ 0 := by
  intro h0
  rw [eval_unramifiedSatakeInvPoly_eq_zero_iff] at h0
  obtain ⟨j, hj⟩ := h0
  have hnorm := congrArg (fun u : ℂ ↦ ‖u‖) hj
  rw [norm_mul, norm_satakeParam_eq_one i_inf w α hP hpure j, one_mul, norm_one] at hnorm
  exact hz hnorm

/-- Nonvanishing of $\prod_j (1 - \alpha_{w, j} z)$ on the open unit disk $\|z\| < 1$ (equivalently
$z = N(w)^{-s}$ for $\mathrm{Re}(s) > 0$) under Weil purity. -/
theorem eval_unramifiedSatakeInvPoly_ne_zero_of_norm_lt_one {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (w : HeightOneSpectrum (𝓞 E)) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = frobNormalizedSatakePoly w α)
    (hpure : IsWeilPureFrobPoly (Ideal.absNorm w.asIdeal) (n - 1) P)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (unramifiedSatakeInvPoly (fun j ↦ (α w j : ℂ))).eval z ≠ 0 :=
  eval_unramifiedSatakeInvPoly_ne_zero_of_weilPure i_inf w α hP hpure hz.ne

end RamanujanSatakeBounds

/-! ### 3. Borel Eisenstein Sharpness Counterexample Without Weil Purity -/

section BorelEisensteinSharpness

/-- Non-tempered rank-$2$ Borel Eisenstein Satake tuple $(q^{1/2}, q^{-1/2})$ in
$(\mathbb{C}^\times)^2$ (using $\max(q, 1)$ so the unit tuple is total for all $q \in \mathbb{N}$
and equals $(q^{1/2}, q^{-1/2})$ whenever $q \ge 1$). -/
@[expose] def borelEisensteinSatake (q : ℕ) : Fin 2 → ℂˣ :=
  let r : ℝ := ((max q 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hr : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.le_max_right q 1)) _).ne'
  ![Units.mk0 (r : ℂ) hr, (Units.mk0 (r : ℂ) hr)⁻¹]

/-- Rational arithmetic-Frobenius inverse polynomial $(1 - q X)(1 - X) \in \overline{\mathbb{Q}}[X]$
of the rank-$2$ Borel Eisenstein series at norm scale $q$. -/
@[expose] def borelEisensteinFrobPoly (q : ℕ) : (AlgebraicClosure ℚ)[X] :=
  rationalInvPoly ![(q : AlgebraicClosure ℚ), 1]

/-- Constant-term normalization `(borelEisensteinFrobPoly q).coeff 0 = 1`. -/
@[simp, grind =]
theorem coeff_zero_borelEisensteinFrobPoly (q : ℕ) :
    (borelEisensteinFrobPoly q).coeff 0 = 1 :=
  coeff_zero_rationalInvPoly _

/-- The Borel Eisenstein Satake tuple has trivial central-character determinant
$\prod_{j \in \mathrm{Fin}\,2} \alpha_j = 1$. -/
theorem prod_borelEisensteinSatake (q : ℕ) :
    (∏ j : Fin 2, (borelEisensteinSatake q j : ℂ)) = 1 := by
  rw [Fin.prod_univ_two]
  have h1 : borelEisensteinSatake q 1 = (borelEisensteinSatake q 0)⁻¹ := rfl
  rw [h1, Units.val_inv_eq_inv_val]
  exact mul_inv_cancel₀ (borelEisensteinSatake q 0).ne_zero

/-- The Borel Eisenstein Satake tuple is self-dual: inverting its Satake parameters leaves
`unramifiedSatakeInvPoly` unchanged. -/
theorem unramifiedSatakeInvPoly_borelEisensteinSatake_inv (q : ℕ) :
    unramifiedSatakeInvPoly (fun j : Fin 2 ↦ (((borelEisensteinSatake q j)⁻¹ : ℂˣ) : ℂ)) =
      unramifiedSatakeInvPoly (fun j : Fin 2 ↦ (borelEisensteinSatake q j : ℂ)) := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Fin.prod_univ_two,
    Fin.prod_univ_two]
  have h1 : borelEisensteinSatake q 1 = (borelEisensteinSatake q 0)⁻¹ := rfl
  rw [h1, inv_inv]
  exact mul_comm _ _

/-- For every $q \ge 1$ and every embedding $i_\infty : \overline{\mathbb{Q}} \to+* \mathbb{C}$,
`borelEisensteinFrobPoly q` maps to `localFrobSatakePoly q (borelEisensteinSatake q)`. -/
theorem map_borelEisensteinFrobPoly {q : ℕ} (hq : 1 ≤ q) (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    (borelEisensteinFrobPoly q).map i_inf = localFrobSatakePoly q (borelEisensteinSatake q) := by
  have hmax : max q 1 = q := max_eq_left hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let r : ℝ := (q : ℝ) ^ (1 / 2 : ℝ)
  have hr_ne : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq_pos _).ne'
  have hqC : ((q : ℂ) ^ ((((2 : ℝ) - 1) / 2 : ℝ) : ℂ)) = (r : ℂ) := by
    have hexp : (((2 : ℝ) - 1) / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
    have hcast : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
    rw [hexp, hcast, ← Complex.ofReal_cpow hq_pos.le]
  have hr_sq : (r : ℂ) * (r : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, ← Real.rpow_natCast r 2, ← Real.rpow_mul hq_pos.le]
    have hm : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hm, Real.rpow_one]
    norm_cast
  have hb0 : (borelEisensteinSatake q 0 : ℂ) = (r : ℂ) := by
    simp [borelEisensteinSatake, hmax, r]
  have hb1 : (borelEisensteinSatake q 1 : ℂ) = (r : ℂ)⁻¹ := by
    simp [borelEisensteinSatake, hmax, r]
  rw [borelEisensteinFrobPoly, map_rationalInvPoly_eq_unramifiedSatakeInvPoly,
    localFrobSatakePoly_def]
  congr 1; funext j; fin_cases j
  · change i_inf (q : AlgebraicClosure ℚ) =
      ((q : ℂ) ^ ((((2 : ℝ) - 1) / 2 : ℝ) : ℂ)) * (borelEisensteinSatake q 0 : ℂ)
    rw [map_natCast, hqC, hb0, hr_sq]
  · change i_inf 1 =
      ((q : ℂ) ^ ((((2 : ℝ) - 1) / 2 : ℝ) : ℂ)) * (borelEisensteinSatake q 1 : ℂ)
    rw [map_one, hqC, hb1, mul_inv_cancel₀ hr_ne]

/-- For every $q \ge 2$, `borelEisensteinFrobPoly q` fails `IsWeilPureFrobPoly q (2 - 1)` (its
eigenvalues have mixed weights $2$ and $0$ rather than pure weight $1$). -/
theorem not_isWeilPureFrobPoly_borelEisensteinFrobPoly {q : ℕ} (hq : 2 ≤ q) :
    ¬ IsWeilPureFrobPoly q (2 - 1) (borelEisensteinFrobPoly q) := by
  intro hpure
  let ι : AlgebraicClosure ℚ →+* ℂ := Classical.choice inferInstance
  have heval : ((borelEisensteinFrobPoly q).map ι).eval 1 = 0 := by
    rw [borelEisensteinFrobPoly, map_rationalInvPoly_eq_unramifiedSatakeInvPoly,
      eval_unramifiedSatakeInvPoly, Fin.prod_univ_two]
    simp
  have hp := hpure ι 1 one_ne_zero heval
  rw [norm_one, inv_one] at hp
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hr_gt : (1 : ℝ) < (q : ℝ) ^ (((2 - 1 : ℕ) : ℝ) / 2) :=
    Real.one_lt_rpow hq1 (by norm_num)
  linarith

/-- For every $q \ge 2$, the first Borel Eisenstein Satake parameter strictly exceeds norm $1$:
$1 < \|(\mathrm{borelEisensteinSatake}\,q\,0 : \mathbb{C})\|$. -/
theorem one_lt_norm_borelEisensteinSatake_zero {q : ℕ} (hq : 2 ≤ q) :
    1 < ‖(borelEisensteinSatake q 0 : ℂ)‖ := by
  have hmax : max q 1 = q := max_eq_left (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hval : (borelEisensteinSatake q 0 : ℂ) = (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    simp [borelEisensteinSatake, hmax]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < q)) (by norm_num)

/-- **Sharpness of Weil Purity in the Ramanujan–Petersson Bound**: for every integer $q \ge 2$, the
rank-$2$ Borel Eisenstein Satake tuple $(q^{1/2}, q^{-1/2})$ strictly violates the Ramanujan trace
bound: $2 < \|\sum_{j \in \mathrm{Fin}\,2} \mathrm{borelEisensteinSatake}\,q\,j\|$. -/
theorem lt_norm_sum_borelEisensteinSatake {q : ℕ} (hq : 2 ≤ q) :
    (2 : ℝ) < ‖∑ j : Fin 2, (borelEisensteinSatake q j : ℂ)‖ := by
  have hmax : max q 1 = q := max_eq_left (by omega)
  let r : ℝ := (q : ℝ) ^ (1 / 2 : ℝ)
  have hr_gt : 1 < r := Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < q)) (by norm_num)
  have hr_pos : 0 < r := by linarith
  have hsum : (∑ j : Fin 2, (borelEisensteinSatake q j : ℂ)) = ((r + r⁻¹ : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two]
    simp [borelEisensteinSatake, hmax, r]
  have hgt2 : 2 < r + r⁻¹ := by
    have hdiff : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by field_simp; ring
    have hpos : 0 < (r - 1) ^ 2 / r := div_pos (sq_pos_of_pos (by linarith)) hr_pos
    linarith
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact hgt2

/-- Packaged existential sharpness theorem: for every $q \ge 2$ and embedding
$i_\infty : \overline{\mathbb{Q}} \to+* \mathbb{C}$, there exist a rank-$2$ self-dual
determinant-$1$ Satake tuple $\alpha_w$ and a rational polynomial $P \in \overline{\mathbb{Q}}[X]$
with $P^{i_\infty} = \mathrm{localFrobSatakePoly}\,q\,\alpha_w$ that fails
`IsWeilPureFrobPoly q (2 - 1) P` and strictly violates both $\|(\alpha_{w, 0} : \mathbb{C})\| = 1$
and $\|\sum_j \alpha_{w, j}\| \le 2$. -/
theorem exists_satake_not_weilPure_gt_ramanujan {q : ℕ} (hq : 2 ≤ q)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    ∃ (αw : Fin 2 → ℂˣ) (P : (AlgebraicClosure ℚ)[X]),
      (∏ j : Fin 2, (αw j : ℂ)) = 1 ∧
      unramifiedSatakeInvPoly (fun j ↦ (((αw j)⁻¹ : ℂˣ) : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ (αw j : ℂ)) ∧
      P.map i_inf = localFrobSatakePoly q αw ∧
      ¬ IsWeilPureFrobPoly q (2 - 1) P ∧
      1 < ‖(αw 0 : ℂ)‖ ∧
      (2 : ℝ) < ‖∑ j : Fin 2, (αw j : ℂ)‖ :=
  ⟨borelEisensteinSatake q, borelEisensteinFrobPoly q,
    prod_borelEisensteinSatake q,
    unramifiedSatakeInvPoly_borelEisensteinSatake_inv q,
    map_borelEisensteinFrobPoly (by omega) i_inf,
    not_isWeilPureFrobPoly_borelEisensteinFrobPoly hq,
    one_lt_norm_borelEisensteinSatake_zero hq,
    lt_norm_sum_borelEisensteinSatake hq⟩

end BorelEisensteinSharpness

end PaperLib.RamanujanPurityDescent
