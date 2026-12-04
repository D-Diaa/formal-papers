module

public import PaperLib.RingTheory.Frobenius.BracketPower.Basic
public import PaperLib.RingTheory.FrobeniusSplitting.BracketPower
public import PaperLib.RingTheory.MvPowerSeries.DifferentialOperator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Basic.Real.Pointwise
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Frobenius Thresholds, Differential-Operator Invariance, and Root Congruences

This module develops the theory of $F$-thresholds (`Ideal.nuThreshold`, `Ideal.fThreshold`) in
commutative rings of prime characteristic `p`, together with differential-operator invariance of
bracket powers (`DifferentialOperator.apply_mem_bracketPow_of_mem`) and the Mustață–Takagi–Watanabe
root congruence for Bernstein–Sato-type differential equations
(`Ideal.evalScalar_eval_nuThreshold_eq_zero`).

## Main declarations

* `DifferentialOperator.derivation_apply_mem_bracketPow_of_cast_eq_zero`,
  `DifferentialOperator.apply_mem_bracketPow_of_cast_eq_zero`,
  `DifferentialOperator.apply_mem_bracketPow_of_mem`,
  `DifferentialOperator.apply_mem_bracketPow_of_charP`,
  `DifferentialOperator.apply_mem_frobeniusBracketPow_of_mem`:
  invariance of `J.bracketPow (p ^ e)` (`1 ≤ e`) under
  `DifferentialOperator.derivationMulSubalgebra`.
* `DifferentialOperator.evalScalar`: evaluation of operator polynomials
  `P : (derivationMulSubalgebra K R)[X]` at base scalars `c : K`.
* `Ideal.nuThreshold`, `Ideal.fThreshold`: the discrete $\nu$-thresholds
  $\nu_J(g, p^e)$ and the $F$-threshold $c_J(g)$.
* `Ideal.pow_nuThreshold_notMem`, `Ideal.pow_nuThreshold_succ_mem`, `Ideal.le_nuThreshold_iff`,
  `Ideal.nuThreshold_lt_iff`, `Ideal.nuThreshold_mul_le_nuThreshold_succ`,
  `Ideal.nuThreshold_succ_add_one_le`, `Ideal.bddAbove_nuThreshold_div`,
  `Ideal.nuThreshold_div_le_fThreshold`, `Ideal.nuThreshold_div_lt_fThreshold`,
  `Ideal.fThreshold_le_nuThreshold_add_one_div`, `Ideal.nuThreshold_add_one_eq_ceil_fThreshold_mul`,
  `Ideal.fThreshold_bracketPow`: basic calculus, strict lower bound (`eq1_F`), upper bound
  (`eq2_F`), ceiling identity, and bracket-power scaling.
* `Ideal.evalScalar_eval_nuThreshold_eq_zero`: root congruence for functional equations
  $P(m) g^{m+1} = b(m) g^m$ at $m = \nu_J(g, p^e)$ (`1 ≤ e`).
* `Polynomial.nuThreshold_X_span_X`, `Polynomial.fThreshold_X_span_X`,
  `Polynomial.fThreshold_X_span_X_bracketPow`,
  `DifferentialOperator.not_apply_mem_bracketPow_zero_zmod_three`: concrete `(ZMod p)[X]`
  calculations and sharpness of `1 ≤ e`.
-/

public section

/-! ### 1. Differential-operator invariance of bracket powers and scalar evaluation -/

namespace DifferentialOperator

section BracketPowInvariance

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- Any `K`-derivation `D : Derivation K R R` preserves `J.bracketPow q` whenever `(q : R) = 0`. -/
theorem derivation_apply_mem_bracketPow_of_cast_eq_zero (q : ℕ) (hq0 : (q : R) = 0)
    (J : Ideal R) (D : Derivation K R R) {x : R} (hx : x ∈ J.bracketPow q) :
    D x ∈ J.bracketPow q := by
  rw [Ideal.bracketPow_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨h, -, rfl⟩ := hy
    rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hq0, zero_mul]
    exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact add_mem ihu ihv
  | smul r u hu ihu =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ r ihu) (Ideal.mul_mem_right (D r) _ hu)

/-- Every operator in `derivationMulSubalgebra K R` preserves `J.bracketPow q` whenever
`(q : R) = 0`. -/
theorem apply_mem_bracketPow_of_cast_eq_zero (q : ℕ) (hq0 : (q : R) = 0) (J : Ideal R)
    {P : Module.End K R} (hP : P ∈ derivationMulSubalgebra K R) {x : R}
    (hx : x ∈ J.bracketPow q) : P x ∈ J.bracketPow q := by
  revert x
  rw [derivationMulSubalgebra_def] at hP
  induction hP using Algebra.adjoin_induction with
  | mem Q hQ =>
    intro x hx
    rcases hQ with ⟨a, rfl⟩ | ⟨D, rfl⟩
    · exact Ideal.mul_mem_left _ a hx
    · exact derivation_apply_mem_bracketPow_of_cast_eq_zero q hq0 J D hx
  | algebraMap k =>
    intro x hx
    change k • x ∈ J.bracketPow q
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ (algebraMap K R k) hx
  | add P₁ P₂ _ _ ih₁ ih₂ =>
    intro x hx
    rw [LinearMap.add_apply]
    exact add_mem (ih₁ hx) (ih₂ hx)
  | mul P₁ P₂ _ _ ih₁ ih₂ =>
    intro x hx
    rw [mul_apply_eq_comp]
    exact ih₁ (ih₂ hx)

/-- **Differential-operator invariance of bracket powers ($D^{(0)}$-invariance)**: if `(p : R) = 0`
and `1 ≤ e`, then every `P ∈ derivationMulSubalgebra K R` maps `J.bracketPow (p ^ e)` into
itself. -/
theorem apply_mem_bracketPow_of_mem (p : ℕ) (hp0 : (p : R) = 0) (J : Ideal R) {e : ℕ}
    (he : 1 ≤ e) {P : Module.End K R} (hP : P ∈ derivationMulSubalgebra K R) {x : R}
    (hx : x ∈ J.bracketPow (p ^ e)) : P x ∈ J.bracketPow (p ^ e) := by
  have hpe0 : ((p ^ e : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, hp0, zero_pow (by omega)]
  exact apply_mem_bracketPow_of_cast_eq_zero (p ^ e) hpe0 J hP hx

/-- Characteristic-`p` specialization of `DifferentialOperator.apply_mem_bracketPow_of_mem`:
under `[CharP R p]` and `1 ≤ e`, every `P ∈ derivationMulSubalgebra K R` preserves
`J.bracketPow (p ^ e)`. -/
theorem apply_mem_bracketPow_of_charP (p : ℕ) [CharP R p] (J : Ideal R) {e : ℕ} (he : 1 ≤ e)
    {P : Module.End K R} (hP : P ∈ derivationMulSubalgebra K R) {x : R}
    (hx : x ∈ J.bracketPow (p ^ e)) : P x ∈ J.bracketPow (p ^ e) :=
  apply_mem_bracketPow_of_mem p (CharP.cast_eq_zero R p) J he hP hx

/-- Specialization of `DifferentialOperator.apply_mem_bracketPow_of_mem` to
`Ideal.frobeniusBracketPow`: under `[Fact p.Prime]`, `[ExpChar R p]`, `(p : R) = 0`, and `1 ≤ e`,
every `P ∈ derivationMulSubalgebra K R` preserves `J.frobeniusBracketPow p e`. -/
theorem apply_mem_frobeniusBracketPow_of_mem (p : ℕ) [Fact p.Prime] [ExpChar R p]
    (hp0 : (p : R) = 0) (J : Ideal R) {e : ℕ} (he : 1 ≤ e) {P : Module.End K R}
    (hP : P ∈ derivationMulSubalgebra K R) {x : R} (hx : x ∈ J.frobeniusBracketPow p e) :
    P x ∈ J.frobeniusBracketPow p e := by
  rw [Ideal.frobeniusBracketPow_def, ← Ideal.bracketPow_pow_eq_map_iterateFrobenius hp0] at hx ⊢
  exact apply_mem_bracketPow_of_mem p hp0 J he hP hx

end BracketPowInvariance

section EvalScalar

open Polynomial

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- Evaluation of an operator polynomial `P : (derivationMulSubalgebra K R)[X]` at a base scalar
`c : K`, returning `P.eval (algebraMap K (derivationMulSubalgebra K R) c)`. -/
noncomputable def evalScalar (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    derivationMulSubalgebra K R :=
  P.eval (algebraMap K (derivationMulSubalgebra K R) c)

/-- Definitional formula for `DifferentialOperator.evalScalar`. -/
theorem evalScalar_def (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalScalar P c = P.eval (algebraMap K (derivationMulSubalgebra K R) c) := by
  rfl

/-- Expansion of `DifferentialOperator.evalScalar` as a finite sum `∑ n, c ^ n • Pₙ`. -/
theorem evalScalar_eq_sum (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalScalar P c = P.sum fun n D ↦ c ^ n • D := by
  rw [evalScalar_def, Polynomial.eval, Polynomial.eval₂_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes (c ^ n), ← Algebra.smul_def]

@[simp, grind =]
theorem evalScalar_zero (c : K) :
    evalScalar (0 : (derivationMulSubalgebra K R)[X]) c = 0 := by
  simp [evalScalar_def]

@[simp, grind =]
theorem evalScalar_C (D : derivationMulSubalgebra K R) (c : K) :
    evalScalar (Polynomial.C D) c = D := by
  simp [evalScalar_def]

@[simp, grind =]
theorem evalScalar_X (c : K) :
    evalScalar (Polynomial.X : (derivationMulSubalgebra K R)[X]) c =
      algebraMap K (derivationMulSubalgebra K R) c := by
  simp [evalScalar_def]

@[simp, grind =]
theorem evalScalar_add (P Q : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalScalar (P + Q) c = evalScalar P c + evalScalar Q c := by
  simp [evalScalar_def]

@[simp, grind =]
theorem evalScalar_mul (P Q : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalScalar (P * Q) c = evalScalar P c * evalScalar Q c := by
  rw [evalScalar_def, Polynomial.eval, Polynomial.eval₂_mul_noncomm]
  · rfl
  · intro k
    exact (Algebra.commutes c (Q.coeff k)).symm

@[simp, grind =]
theorem evalScalar_smul (k : K) (P : (derivationMulSubalgebra K R)[X]) (c : K) :
    evalScalar (k • P) c = k • evalScalar P c := by
  rw [Algebra.smul_def, evalScalar_mul]
  simp [Algebra.smul_def]

end EvalScalar

end DifferentialOperator

/-! ### 2. `nuThreshold`, `fThreshold`, bounds, scaling, and root congruence -/

namespace Ideal

section ThresholdDefs

variable {R : Type*} [CommSemiring R]

/-- The `e`-th discrete threshold $\nu_J(g, p^e) := \sup \{ r \in \mathbb{N} \mid
g^r \notin J^{[p^e]} \}$ of `g : R` with respect to an ideal `J : Ideal R` and base `p : ℕ`. -/
noncomputable def nuThreshold (p : ℕ) (g : R) (J : Ideal R) (e : ℕ) : ℕ :=
  sSup { r : ℕ | g ^ r ∉ J.bracketPow (p ^ e) }

/-- Definitional formula for `Ideal.nuThreshold`. -/
theorem nuThreshold_def (p : ℕ) (g : R) (J : Ideal R) (e : ℕ) :
    nuThreshold p g J e = sSup { r : ℕ | g ^ r ∉ J.bracketPow (p ^ e) } := by
  rfl

/-- Under `[Fact p.Prime] [CharP R p]`, `Ideal.nuThreshold` coincides with the supremum over
`Ideal.frobeniusBracketPow`. -/
theorem nuThreshold_eq_sSup_frobeniusBracketPow (p : ℕ) [Fact p.Prime] [CharP R p]
    (g : R) (J : Ideal R) (e : ℕ) :
    nuThreshold p g J e = sSup { r : ℕ | g ^ r ∉ J.frobeniusBracketPow p e } := by
  have hchar : ExpChar R p := .prime Fact.out
  simp_rw [nuThreshold_def,
    Ideal.bracketPow_pow_eq_map_iterateFrobenius (CharP.cast_eq_zero R p),
    Ideal.frobeniusBracketPow_def]

/-- The $F$-threshold $c_J(g) := \sup_{e \ge 1} \nu_J(g, p^e) / p^e$ of `g : R` with respect to
`J : Ideal R` at base `p : ℕ`. -/
noncomputable def fThreshold (p : ℕ) (g : R) (J : Ideal R) : ℝ :=
  ⨆ e : ℕ+, (nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ)

/-- Definitional formula for `Ideal.fThreshold`. -/
theorem fThreshold_def (p : ℕ) (g : R) (J : Ideal R) :
    fThreshold p g J = ⨆ e : ℕ+, (nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ) := by
  rfl

/-- `Ideal.fThreshold p g J` is always nonnegative. -/
theorem fThreshold_nonneg (p : ℕ) (g : R) (J : Ideal R) : 0 ≤ fThreshold p g J := by
  rw [fThreshold_def]
  exact Real.iSup_nonneg fun _ ↦ by positivity

end ThresholdDefs

section NuThresholdBasic

variable {R : Type*} [CommSemiring R]

/-- When `p ≠ 0` and `g ∈ J.radical`, `{ r : ℕ | g ^ r ∉ J.bracketPow (p ^ e) }` is bounded
above. -/
theorem bddAbove_pow_notMem_bracketPow {p : ℕ} (hp : p ≠ 0) {g : R} {J : Ideal R}
    (hg : g ∈ J.radical) (e : ℕ) :
    BddAbove { r : ℕ | g ^ r ∉ J.bracketPow (p ^ e) } := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero e hp
  have hrad : g ∈ (J.bracketPow (p ^ e)).radical := by
    rwa [Ideal.radical_bracketPow J hpe]
  obtain ⟨N, hN⟩ := Ideal.mem_radical_iff.mp hrad
  refine ⟨N, fun r hr ↦ ?_⟩
  by_contra hlt
  have hNr : N ≤ r := le_of_not_ge hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNr
  apply hr
  rw [pow_add]
  exact Ideal.mul_mem_right _ _ hN

/-- When `p ≠ 0` and `J ≠ ⊤`, `0` belongs to `{ r : ℕ | g ^ r ∉ J.bracketPow (p ^ e) }`. -/
theorem nonempty_pow_notMem_bracketPow {p : ℕ} (hp : p ≠ 0) (g : R) {J : Ideal R}
    (hJ : J ≠ ⊤) (e : ℕ) :
    { r : ℕ | g ^ r ∉ J.bracketPow (p ^ e) }.Nonempty := by
  refine ⟨0, fun h0 ↦ hJ ?_⟩
  rw [pow_zero] at h0
  exact (Ideal.eq_top_iff_one J).mpr (J.bracketPow_le (pow_ne_zero e hp) h0)

/-- By maximality of `nuThreshold p g J e`, `g ^ nuThreshold p g J e ∉ J.bracketPow (p ^ e)`
whenever `p` is prime, `J ≠ ⊤`, and `g ∈ J.radical`. -/
theorem pow_nuThreshold_notMem (p : ℕ) [Fact p.Prime] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    g ^ nuThreshold p g J e ∉ J.bracketPow (p ^ e) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [nuThreshold_def]
  exact Nat.sSup_mem (nonempty_pow_notMem_bracketPow hp g hJ e)
    (bddAbove_pow_notMem_bracketPow hp hg e)

/-- One step past `nuThreshold p g J e` lands in `J.bracketPow (p ^ e)`. -/
theorem pow_nuThreshold_succ_mem (p : ℕ) [Fact p.Prime] {g : R} {J : Ideal R}
    (hg : g ∈ J.radical) (e : ℕ) :
    g ^ (nuThreshold p g J e + 1) ∈ J.bracketPow (p ^ e) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_contra hnot
  have hle : nuThreshold p g J e + 1 ≤ nuThreshold p g J e :=
    le_csSup (bddAbove_pow_notMem_bracketPow hp hg e) hnot
  omega

/-- Lower-bound characterization: `r ≤ nuThreshold p g J e ↔ g ^ r ∉ J.bracketPow (p ^ e)`. -/
theorem le_nuThreshold_iff (p : ℕ) [Fact p.Prime] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e r : ℕ) :
    r ≤ nuThreshold p g J e ↔ g ^ r ∉ J.bracketPow (p ^ e) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun hle hmem ↦ pow_nuThreshold_notMem p hJ hg e ?_, fun hnot ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add]
    exact Ideal.mul_mem_right _ _ hmem
  · exact le_csSup (bddAbove_pow_notMem_bracketPow hp hg e) hnot

/-- Upper-bound characterization: `nuThreshold p g J e < r ↔ g ^ r ∈ J.bracketPow (p ^ e)`. -/
theorem nuThreshold_lt_iff (p : ℕ) [Fact p.Prime] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e r : ℕ) :
    nuThreshold p g J e < r ↔ g ^ r ∈ J.bracketPow (p ^ e) := by
  rw [← not_le, le_nuThreshold_iff p hJ hg e r, not_not]

end NuThresholdBasic

section NuThresholdCharP

variable {R : Type*} [CommRing R]

private lemma bracketPow_pow_eq_map_powRingHom_step (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    (J : Ideal R) (e : ℕ) :
    J.bracketPow (p ^ (e + 1)) = (J.bracketPow (p ^ e)).map (TauCeti.powRingHom R p hp0) := by
  rw [← Ideal.bracketPow_eq_map_powRingHom hp0]
  simpa only [pow_one] using (Ideal.bracketPow_pow_bracketPow_pow hp0 J e 1).symm

/-- **Bracket-power shift for `nuThreshold`** under `(p : R) = 0`:
`nuThreshold p g (J.bracketPow (p ^ d)) e = nuThreshold p g J (d + e)`. -/
theorem nuThreshold_bracketPow_pow_of_cast_eq_zero (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    (g : R) (J : Ideal R) (d e : ℕ) :
    nuThreshold p g (J.bracketPow (p ^ d)) e = nuThreshold p g J (d + e) := by
  simp_rw [nuThreshold_def, Ideal.bracketPow_pow_bracketPow_pow hp0]

/-- **Bracket-power shift for `nuThreshold`**: when `[CharP R p]`,
`nuThreshold p g (J.bracketPow (p ^ d)) e = nuThreshold p g J (d + e)`. -/
theorem nuThreshold_bracketPow_pow (p : ℕ) [Fact p.Prime] [CharP R p] (g : R) (J : Ideal R)
    (d e : ℕ) :
    nuThreshold p g (J.bracketPow (p ^ d)) e = nuThreshold p g J (d + e) :=
  nuThreshold_bracketPow_pow_of_cast_eq_zero p (CharP.cast_eq_zero R p) g J d e

/-- **Single-step bracket-power shift for `nuThreshold`**:
`nuThreshold p g (J.bracketPow p) e = nuThreshold p g J (e + 1)`. -/
theorem nuThreshold_bracketPow (p : ℕ) [Fact p.Prime] [CharP R p] (g : R) (J : Ideal R)
    (e : ℕ) :
    nuThreshold p g (J.bracketPow p) e = nuThreshold p g J (e + 1) := by
  simpa only [pow_one, Nat.add_comm 1 e] using nuThreshold_bracketPow_pow p g J 1 e

/-- **Flat-Frobenius lower recurrence for `nuThreshold`** via `TauCeti.powRingHom`: if
`TauCeti.powRingHom R p hp0` is flat, then `p * nuThreshold p g J e ≤ nuThreshold p g J (e + 1)`.
-/
theorem nuThreshold_mul_le_nuThreshold_succ_of_flat (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    (hflat : (TauCeti.powRingHom R p hp0).Flat) {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    p * nuThreshold p g J e ≤ nuThreshold p g J (e + 1) := by
  rw [le_nuThreshold_iff p hJ hg (e + 1)]
  intro hmem
  apply pow_nuThreshold_notMem p hJ hg e
  have hcomap_surj : Function.Surjective (PrimeSpectrum.comap (TauCeti.powRingHom R p hp0)) :=
    fun P ↦ ⟨P, PrimeSpectrum.ext <| Ideal.ext fun x ↦ by
      change TauCeti.powRingHom R p hp0 x ∈ P.asIdeal ↔ x ∈ P.asIdeal
      rw [TauCeti.powRingHom_apply]
      exact P.2.pow_mem_iff_mem p (Fact.out : p.Prime).pos⟩
  have hff : (TauCeti.powRingHom R p hp0).FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hflat, hcomap_surj⟩
  rw [bracketPow_pow_eq_map_powRingHom_step p hp0 J e] at hmem
  have hpow_mem : TauCeti.powRingHom R p hp0 (g ^ nuThreshold p g J e) ∈
      (J.bracketPow (p ^ e)).map (TauCeti.powRingHom R p hp0) := by
    rwa [TauCeti.powRingHom_apply, ← pow_mul, mul_comm (nuThreshold p g J e) p]
  have hback := @Ideal.comap_map_eq_self_of_faithfullyFlat R R _ _
    (TauCeti.powRingHom R p hp0).toAlgebra hff (J.bracketPow (p ^ e))
  exact hback ▸ hpow_mem

/-- **Flat-Frobenius lower recurrence for `nuThreshold`**: if `(frobenius R p).Flat`, then
`p * nuThreshold p g J e ≤ nuThreshold p g J (e + 1)`. -/
theorem nuThreshold_mul_le_nuThreshold_succ_of_flat_frobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical)
    (e : ℕ) :
    p * nuThreshold p g J e ≤ nuThreshold p g J (e + 1) := by
  have hchar : ExpChar R p := .prime Fact.out
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  have hflat' : (TauCeti.powRingHom R p hp0).Flat := by
    rwa [TauCeti.powRingHom_eq_frobenius hp0]
  exact nuThreshold_mul_le_nuThreshold_succ_of_flat p hp0 hflat' hJ hg e

/-- **Regular-ring lower recurrence for `nuThreshold`**: over a regular ring `R` of prime
characteristic `p`, `p * nuThreshold p g J e ≤ nuThreshold p g J (e + 1)`. -/
theorem nuThreshold_mul_le_nuThreshold_succ (p : ℕ) [Fact p.Prime] [CharP R p] [IsRegularRing R]
    {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    p * nuThreshold p g J e ≤ nuThreshold p g J (e + 1) := by
  have hchar : ExpChar R p := .prime Fact.out
  exact nuThreshold_mul_le_nuThreshold_succ_of_flat_frobenius p
    (TauCeti.IsRegularRing.flat_frobenius p) hJ hg e

private lemma nuThreshold_pow_mul_le_nuThreshold_add_of_flat (p : ℕ) [Fact p.Prime]
    (hp0 : (p : R) = 0) (hflat : (TauCeti.powRingHom R p hp0).Flat) {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e d : ℕ) :
    p ^ d * nuThreshold p g J e ≤ nuThreshold p g J (e + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      p ^ (d + 1) * nuThreshold p g J e = p * (p ^ d * nuThreshold p g J e) := by
        rw [pow_succ', mul_assoc]
      _ ≤ p * nuThreshold p g J (e + d) := Nat.mul_le_mul_left p ih
      _ ≤ nuThreshold p g J (e + d + 1) :=
        nuThreshold_mul_le_nuThreshold_succ_of_flat p hp0 hflat hJ hg (e + d)

/-- **Unconditional upper recurrence for `nuThreshold`** under `(p : R) = 0`:
`nuThreshold p g J (e + 1) + 1 ≤ p * (nuThreshold p g J e + 1)`. -/
theorem nuThreshold_succ_add_one_le_of_cast_eq_zero (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    nuThreshold p g J (e + 1) + 1 ≤ p * (nuThreshold p g J e + 1) := by
  rw [← Nat.lt_iff_add_one_le, nuThreshold_lt_iff p hJ hg (e + 1)]
  have hstep : (J.bracketPow (p ^ e)).bracketPow p = J.bracketPow (p ^ (e + 1)) := by
    simpa only [pow_one] using Ideal.bracketPow_pow_bracketPow_pow hp0 J e 1
  rw [← hstep, mul_comm p, pow_mul]
  exact Ideal.pow_mem_bracketPow (pow_nuThreshold_succ_mem p hg e) p

/-- **Unconditional upper recurrence for `nuThreshold`** (no flatness required): in characteristic
`p`, `nuThreshold p g J (e + 1) + 1 ≤ p * (nuThreshold p g J e + 1)`. -/
theorem nuThreshold_succ_add_one_le (p : ℕ) [Fact p.Prime] [CharP R p] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    nuThreshold p g J (e + 1) + 1 ≤ p * (nuThreshold p g J e + 1) :=
  nuThreshold_succ_add_one_le_of_cast_eq_zero p (CharP.cast_eq_zero R p) hJ hg e

/-- **Iterated upper recurrence for `nuThreshold`** under `(p : R) = 0`:
`nuThreshold p g J (e + d) + 1 ≤ p ^ d * (nuThreshold p g J e + 1)`. -/
theorem nuThreshold_add_add_one_le_of_cast_eq_zero (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e d : ℕ) :
    nuThreshold p g J (e + d) + 1 ≤ p ^ d * (nuThreshold p g J e + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      nuThreshold p g J (e + (d + 1)) + 1
          = nuThreshold p g J ((e + d) + 1) + 1 := rfl
      _ ≤ p * (nuThreshold p g J (e + d) + 1) :=
          nuThreshold_succ_add_one_le_of_cast_eq_zero p hp0 hJ hg (e + d)
      _ ≤ p * (p ^ d * (nuThreshold p g J e + 1)) := Nat.mul_le_mul_left p ih
      _ = p ^ (d + 1) * (nuThreshold p g J e + 1) := by rw [pow_succ', mul_assoc]

/-- **Iterated upper recurrence for `nuThreshold`**:
`nuThreshold p g J (e + d) + 1 ≤ p ^ d * (nuThreshold p g J e + 1)`. -/
theorem nuThreshold_add_add_one_le (p : ℕ) [Fact p.Prime] [CharP R p] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e d : ℕ) :
    nuThreshold p g J (e + d) + 1 ≤ p ^ d * (nuThreshold p g J e + 1) :=
  nuThreshold_add_add_one_le_of_cast_eq_zero p (CharP.cast_eq_zero R p) hJ hg e d

private lemma nuThreshold_add_one_div_le_of_le (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0) {g : R}
    {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) {e k : ℕ} (hek : e ≤ k) :
    (nuThreshold p g J k + 1 : ℝ) / (p : ℝ) ^ k ≤
      (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hek
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp_pos e
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hnat := nuThreshold_add_add_one_le_of_cast_eq_zero p hp0 hJ hg e d
  have hreal : (nuThreshold p g J (e + d) : ℝ) + 1 ≤
      (p : ℝ) ^ d * ((nuThreshold p g J e : ℝ) + 1) := by exact_mod_cast hnat
  rw [pow_add, mul_comm ((p : ℝ) ^ e)]
  calc
    ((nuThreshold p g J (e + d) : ℝ) + 1) / ((p : ℝ) ^ d * (p : ℝ) ^ e)
        ≤ ((p : ℝ) ^ d * ((nuThreshold p g J e : ℝ) + 1)) / ((p : ℝ) ^ d * (p : ℝ) ^ e) :=
          div_le_div_of_nonneg_right hreal (mul_pos hpd_pos hpe_pos).le
    _ = ((nuThreshold p g J e : ℝ) + 1) / (p : ℝ) ^ e :=
          mul_div_mul_left _ _ hpd_pos.ne'

/-- Explicit uniform upper bound for the $F$-threshold sequence: for all `e ≥ 1`,
`(nuThreshold p g J e : ℝ) / p ^ e ≤ (nuThreshold p g J 1 + 1 : ℝ) / p`. -/
theorem nuThreshold_div_le_one_add_one_div_p (p : ℕ) [Fact p.Prime] [CharP R p] {g : R}
    {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) {e : ℕ} (he : 1 ≤ e) :
    (nuThreshold p g J e : ℝ) / (p : ℝ) ^ e ≤ (nuThreshold p g J 1 + 1 : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h1 : (nuThreshold p g J e : ℝ) / (p : ℝ) ^ e ≤
      (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e :=
    div_le_div_of_nonneg_right (by linarith) (pow_pos hp_pos e).le
  have h2 := nuThreshold_add_one_div_le_of_le p (CharP.cast_eq_zero R p) hJ hg he
  simpa only [pow_one] using h1.trans h2

/-- The defining sequence `(nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ)` for `e : ℕ+` is
bounded above under `(p : R) = 0`. -/
theorem bddAbove_nuThreshold_div_of_cast_eq_zero (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) :
    BddAbove (Set.range fun e : ℕ+ ↦ (nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ)) :=
  ⟨(nuThreshold p g J 1 + 1 : ℝ) / (p : ℝ), by
    rintro _ ⟨e, rfl⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have h1 : (nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ) ≤
        (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ (e : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (pow_pos hp_pos (e : ℕ)).le
    have h2 := nuThreshold_add_one_div_le_of_le p hp0 hJ hg e.pos
    simpa only [pow_one] using h1.trans h2⟩

/-- The defining sequence `(nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ)` for `e : ℕ+` is
bounded above. -/
theorem bddAbove_nuThreshold_div (p : ℕ) [Fact p.Prime] [CharP R p] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) :
    BddAbove (Set.range fun e : ℕ+ ↦ (nuThreshold p g J e : ℝ) / (p : ℝ) ^ (e : ℕ)) :=
  bddAbove_nuThreshold_div_of_cast_eq_zero p (CharP.cast_eq_zero R p) hJ hg

/-- Every normalized threshold `(nuThreshold p g J e : ℝ) / (p : ℝ) ^ e` (`1 ≤ e`) is bounded
above by `fThreshold p g J`. -/
theorem nuThreshold_div_le_fThreshold (p : ℕ) [Fact p.Prime] [CharP R p] {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) {e : ℕ} (he : 1 ≤ e) :
    (nuThreshold p g J e : ℝ) / (p : ℝ) ^ e ≤ fThreshold p g J := by
  let e' : ℕ+ := ⟨e, he⟩
  exact le_ciSup (bddAbove_nuThreshold_div p hJ hg) e'

end NuThresholdCharP

section FThresholdBounds

variable {R : Type*} [CommRing R]

/-- **Strict lower bound (`eq1_F`)**: in a regular ring `R` of prime characteristic `p`, if
`J ≠ ⊤`, `g ∈ J.radical`, and `g` is a non-zero-divisor, then
`(nuThreshold p g J e : ℝ) / (p : ℝ) ^ e < fThreshold p g J` for every `e : ℕ`. -/
theorem nuThreshold_div_lt_fThreshold (p : ℕ) [Fact p.Prime] [CharP R p] [IsRegularRing R]
    {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (hg_nzd : g ∈ nonZeroDivisors R)
    (e : ℕ) :
    (nuThreshold p g J e : ℝ) / (p : ℝ) ^ e < fThreshold p g J := by
  have hchar : ExpChar R p := .prime Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let r : ℕ := nuThreshold p g J e
  suffices hstrict : ∃ d : ℕ, 1 ≤ d ∧ p ^ d * r < nuThreshold p g J (e + d) by
    obtain ⟨d, hd, hlt⟩ := hstrict
    have hed : 1 ≤ e + d := by omega
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (e + d) := pow_pos hp_pos (e + d)
    have hlt_real : ((p ^ d * r : ℕ) : ℝ) < (nuThreshold p g J (e + d) : ℝ) := by
      exact_mod_cast hlt
    have hdiv_lt : (r : ℝ) / (p : ℝ) ^ e < (nuThreshold p g J (e + d) : ℝ) / (p : ℝ) ^ (e + d) := by
      calc
        (r : ℝ) / (p : ℝ) ^ e = ((p : ℝ) ^ d * (r : ℝ)) / ((p : ℝ) ^ d * (p : ℝ) ^ e) :=
          (mul_div_mul_left _ _ (pow_pos hp_pos d).ne').symm
        _ = ((p ^ d * r : ℕ) : ℝ) / (p : ℝ) ^ (e + d) := by
          rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_comm ((p : ℝ) ^ e)]
        _ < (nuThreshold p g J (e + d) : ℝ) / (p : ℝ) ^ (e + d) :=
          div_lt_div_of_pos_right hlt_real hpow_pos
    exact hdiv_lt.trans_le (nuThreshold_div_le_fThreshold p hJ hg hed)
  by_contra hno
  push Not at hno
  let I : Ideal R := J.bracketPow (p ^ e)
  let L : Ideal R := Ideal.span {g ^ r}
  let K : Ideal R := I.colon (L : Set R)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ K := htop ▸ Submodule.mem_top
    dsimp only [K, L] at h1
    rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact pow_nuThreshold_notMem p hJ hg e h1
  have hg_mem_pow : ∀ d : ℕ, g ∈ K ^ d := fun d ↦ by
    cases d with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ d =>
      let n : ℕ := d + 1
      have hn_nu : nuThreshold p g J (e + n) ≤ p ^ n * r := hno n (by omega)
      have hg_mem_br : g ^ (p ^ n * r + 1) ∈ J.bracketPow (p ^ (e + n)) :=
        (nuThreshold_lt_iff p hJ hg (e + n) (p ^ n * r + 1)).mp (by omega)
      have hg_colon : g ∈ K.bracketPow (p ^ n) := by
        rw [show K = I.colon (L : Set R) from rfl, IsRegularRing.colon_bracketPow_pow p I L n,
          show I.bracketPow (p ^ n) = J.bracketPow (p ^ (e + n)) from
            Ideal.bracketPow_pow_bracketPow_pow (CharP.cast_eq_zero R p) J e n,
          show L.bracketPow (p ^ n) = Ideal.span {(g ^ r) ^ (p ^ n)} from
            Ideal.span_singleton_bracketPow (g ^ r) (p ^ n),
          Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, ← pow_mul,
          mul_comm r (p ^ n), ← pow_succ']
        exact hg_mem_br
      have hn_le : n ≤ p ^ n :=
        Nat.le_trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le le_rfl
      exact Ideal.pow_le_pow_right hn_le (K.bracketPow_le_pow (p ^ n) hg_colon)
  obtain ⟨m, hm_max, hKm⟩ := Ideal.exists_le_maximal K hK_ne_top
  have hm_prime : m.IsPrime := hm_max.isPrime
  let Rm := Localization.AtPrime m
  have : IsNoetherianRing Rm := IsLocalization.isNoetherianRing m.primeCompl Rm inferInstance
  let mLoc : Ideal Rm := m.map (algebraMap R Rm)
  have hmLoc_ne_top : mLoc ≠ ⊤ := by
    change m.map (algebraMap R Rm) ≠ ⊤
    rw [Localization.AtPrime.map_eq_maximalIdeal]
    exact (IsLocalRing.maximalIdeal.isMaximal Rm).ne_top
  have hg_iInf : algebraMap R Rm g ∈ ⨅ d : ℕ, mLoc ^ d := by
    rw [Ideal.mem_iInf]
    intro d
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (algebraMap R Rm) (Ideal.pow_right_mono hKm d (hg_mem_pow d))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing mLoc hmLoc_ne_top, Ideal.mem_bot] at hg_iInf
  obtain ⟨⟨s, hs⟩, hsg⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl Rm g).mp hg_iInf
  have hs0 : s = 0 := (mem_nonZeroDivisors_iff.mp hg_nzd).2 s hsg
  exact hs (by rw [hs0]; exact m.zero_mem)

/-- **Flat-Frobenius upper bound (`eq2_F`)** via `TauCeti.powRingHom`: if
`TauCeti.powRingHom R p hp0` is flat, `J ≠ ⊤`, and `g ∈ J.radical`, then
`fThreshold p g J ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e` for every `e : ℕ`. -/
theorem fThreshold_le_nuThreshold_add_one_div_of_flat (p : ℕ) [Fact p.Prime]
    (hp0 : (p : R) = 0) (hflat : (TauCeti.powRingHom R p hp0).Flat) {g : R} {J : Ideal R}
    (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    fThreshold p g J ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ciSup_le fun k ↦ ?_
  by_cases hek : e ≤ (k : ℕ)
  · have h1 : (nuThreshold p g J k : ℝ) / (p : ℝ) ^ (k : ℕ) ≤
        (nuThreshold p g J k + 1 : ℝ) / (p : ℝ) ^ (k : ℕ) :=
      div_le_div_of_nonneg_right (by linarith) (pow_pos hp_pos (k : ℕ)).le
    exact h1.trans (nuThreshold_add_one_div_le_of_le p hp0 hJ hg hek)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hek)
    have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (k : ℕ) := pow_pos hp_pos (k : ℕ)
    have hnat : p ^ d * nuThreshold p g J k ≤ nuThreshold p g J e := by
      simpa [← hd] using nuThreshold_pow_mul_le_nuThreshold_add_of_flat p hp0 hflat hJ hg k d
    have hreal : (p : ℝ) ^ d * (nuThreshold p g J k : ℝ) ≤ (nuThreshold p g J e : ℝ) := by
      exact_mod_cast hnat
    calc
      (nuThreshold p g J k : ℝ) / (p : ℝ) ^ (k : ℕ)
          = ((p : ℝ) ^ d * (nuThreshold p g J k : ℝ)) / ((p : ℝ) ^ d * (p : ℝ) ^ (k : ℕ)) :=
            (mul_div_mul_left _ _ hpd_pos.ne').symm
      _ = ((p : ℝ) ^ d * (nuThreshold p g J k : ℝ)) / (p : ℝ) ^ e := by
          rw [← pow_add, add_comm d (k : ℕ), ← hd]
      _ ≤ (nuThreshold p g J e : ℝ) / (p : ℝ) ^ e :=
          div_le_div_of_nonneg_right hreal (pow_pos hp_pos e).le
      _ ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos hp_pos e).le

/-- **Flat-Frobenius upper bound (`eq2_F`)**: if `(frobenius R p).Flat`, `J ≠ ⊤`, and
`g ∈ J.radical`, then `fThreshold p g J ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e`. -/
theorem fThreshold_le_nuThreshold_add_one_div_of_flat_frobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical)
    (e : ℕ) :
    fThreshold p g J ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e := by
  have hchar : ExpChar R p := .prime Fact.out
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  have hflat' : (TauCeti.powRingHom R p hp0).Flat := by
    rwa [TauCeti.powRingHom_eq_frobenius hp0]
  exact fThreshold_le_nuThreshold_add_one_div_of_flat p hp0 hflat' hJ hg e

/-- **Regular-ring upper bound (`eq2_F`)**: in a regular ring `R` of prime characteristic `p`,
if `J ≠ ⊤` and `g ∈ J.radical`, then
`fThreshold p g J ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e` for every `e : ℕ`. -/
theorem fThreshold_le_nuThreshold_add_one_div (p : ℕ) [Fact p.Prime] [CharP R p] [IsRegularRing R]
    {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (e : ℕ) :
    fThreshold p g J ≤ (nuThreshold p g J e + 1 : ℝ) / (p : ℝ) ^ e := by
  have hchar : ExpChar R p := .prime Fact.out
  exact fThreshold_le_nuThreshold_add_one_div_of_flat_frobenius p
    (TauCeti.IsRegularRing.flat_frobenius p) hJ hg e

/-- **Ceiling identity (`eq_nu`, Mustață–Takagi–Watanabe Prop. 1.9)**: in a regular ring `R` of
prime characteristic `p`, if `J ≠ ⊤`, `g ∈ J.radical`, and `g ∈ nonZeroDivisors R`, then
`(nuThreshold p g J e : ℤ) + 1 = ⌈fThreshold p g J * (p : ℝ) ^ e⌉` for every `e : ℕ`. -/
theorem nuThreshold_add_one_eq_ceil_fThreshold_mul (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsRegularRing R] {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical)
    (hg_nzd : g ∈ nonZeroDivisors R) (e : ℕ) :
    (nuThreshold p g J e : ℤ) + 1 = ⌈fThreshold p g J * (p : ℝ) ^ e⌉ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp_pos e
  have hlt := (div_lt_iff₀ hpe_pos).mp
    (nuThreshold_div_lt_fThreshold p hJ hg hg_nzd e)
  have hle := (le_div_iff₀ hpe_pos).mp
    (fThreshold_le_nuThreshold_add_one_div p hJ hg e)
  refine (Int.ceil_eq_iff.mpr ?_).symm
  push_cast
  exact ⟨by linarith, hle⟩

/-- **Bracket-power scaling via `TauCeti.powRingHom` (BMS1 Prop. 3.4(1))**: if
`TauCeti.powRingHom R p hp0` is flat, `J ≠ ⊤`, and `g ∈ J.radical`, then
`fThreshold p g (J.bracketPow p) = (p : ℝ) * fThreshold p g J`. -/
theorem fThreshold_bracketPow_of_flat (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    (hflat : (TauCeti.powRingHom R p hp0).Flat) {g : R} {J : Ideal R} (hJ : J ≠ ⊤)
    (hg : g ∈ J.radical) :
    fThreshold p g (J.bracketPow p) = (p : ℝ) * fThreshold p g J := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnu_shift : ∀ k : ℕ, nuThreshold p g (J.bracketPow p) k = nuThreshold p g J (k + 1) := by
    intro k
    simpa only [pow_one, Nat.add_comm 1 k] using
      nuThreshold_bracketPow_pow_of_cast_eq_zero p hp0 g J 1 k
  have hbdd := bddAbove_nuThreshold_div_of_cast_eq_zero p hp0 hJ hg
  have hbdd_shift : BddAbove (Set.range fun k : ℕ+ ↦
      (nuThreshold p g J ((k : ℕ) + 1) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    let k1 : ℕ+ := ⟨(k : ℕ) + 1, Nat.succ_pos _⟩
    exact hM (Set.mem_range_self k1)
  have hsup_eq : (⨆ k : ℕ+, (nuThreshold p g J ((k : ℕ) + 1) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1)) =
      fThreshold p g J := by
    refine le_antisymm (ciSup_le fun k ↦ ?_) (ciSup_le fun k ↦ ?_)
    · let k1 : ℕ+ := ⟨(k : ℕ) + 1, Nat.succ_pos _⟩
      exact le_ciSup hbdd k1
    · rcases eq_or_ne (k : ℕ) 1 with hk1 | hk_ne
      · have hmul : p * nuThreshold p g J 1 ≤ nuThreshold p g J 2 :=
          nuThreshold_mul_le_nuThreshold_succ_of_flat p hp0 hflat hJ hg 1
        have hmul_real : (p : ℝ) * (nuThreshold p g J 1 : ℝ) ≤ (nuThreshold p g J 2 : ℝ) := by
          exact_mod_cast hmul
        have hdiv : (nuThreshold p g J 1 : ℝ) / (p : ℝ) ^ (1 : ℕ) ≤
            (nuThreshold p g J 2 : ℝ) / (p : ℝ) ^ (2 : ℕ) := by
          calc
            (nuThreshold p g J 1 : ℝ) / (p : ℝ) ^ (1 : ℕ)
                = ((p : ℝ) * (nuThreshold p g J 1 : ℝ)) / ((p : ℝ) * (p : ℝ)) := by
                  rw [pow_one, mul_div_mul_left _ _ hp_pos.ne']
            _ ≤ (nuThreshold p g J 2 : ℝ) / (p : ℝ) ^ (2 : ℕ) := by
                rw [sq]; exact div_le_div_of_nonneg_right hmul_real (mul_pos hp_pos hp_pos).le
        rw [hk1]
        exact hdiv.trans (le_ciSup hbdd_shift (1 : ℕ+))
      · have hk2 : 2 ≤ (k : ℕ) := by have := k.pos; omega
        let k0 : ℕ+ := ⟨(k : ℕ) - 1, by omega⟩
        have hk_eq : (k0 : ℕ) + 1 = (k : ℕ) := by simp [k0]; omega
        simpa [hk_eq] using le_ciSup hbdd_shift k0
  rw [fThreshold_def]
  calc
    ⨆ k : ℕ+, (nuThreshold p g (J.bracketPow p) k : ℝ) / (p : ℝ) ^ (k : ℕ)
        = ⨆ k : ℕ+, (p : ℝ) *
            ((nuThreshold p g J ((k : ℕ) + 1) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1)) := by
          refine iSup_congr fun k ↦ ?_
          rw [hnu_shift, pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ hp_pos.ne']
    _ = (p : ℝ) * ⨆ k : ℕ+,
          (nuThreshold p g J ((k : ℕ) + 1) : ℝ) / (p : ℝ) ^ ((k : ℕ) + 1) :=
        (Real.mul_iSup_of_nonneg hp_pos.le _).symm
    _ = (p : ℝ) * fThreshold p g J := by rw [hsup_eq]

/-- **Bracket-power scaling under flat Frobenius (BMS1 Prop. 3.4(1))**: if `(frobenius R p).Flat`,
`J ≠ ⊤`, and `g ∈ J.radical`, then `fThreshold p g (J.bracketPow p) = (p : ℝ) * fThreshold p g J`.
-/
theorem fThreshold_bracketPow_of_flat_frobenius (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) :
    fThreshold p g (J.bracketPow p) = (p : ℝ) * fThreshold p g J := by
  have hchar : ExpChar R p := .prime Fact.out
  have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
  have hflat' : (TauCeti.powRingHom R p hp0).Flat := by
    rwa [TauCeti.powRingHom_eq_frobenius hp0]
  exact fThreshold_bracketPow_of_flat p hp0 hflat' hJ hg

/-- **Bracket-power scaling (BMS1 Prop. 3.4(1))**: in a regular ring `R` of prime characteristic
`p`, if `J ≠ ⊤` and `g ∈ J.radical`, then
`fThreshold p g (J.bracketPow p) = (p : ℝ) * fThreshold p g J`. -/
theorem fThreshold_bracketPow (p : ℕ) [Fact p.Prime] [CharP R p] [IsRegularRing R] {g : R}
    {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) :
    fThreshold p g (J.bracketPow p) = (p : ℝ) * fThreshold p g J := by
  have hchar : ExpChar R p := .prime Fact.out
  exact fThreshold_bracketPow_of_flat_frobenius p (TauCeti.IsRegularRing.flat_frobenius p) hJ hg

/-- **Iterated bracket-power scaling**: in a regular ring `R` of prime characteristic `p`,
if `J ≠ ⊤` and `g ∈ J.radical`, then
`fThreshold p g (J.bracketPow (p ^ d)) = (p : ℝ) ^ d * fThreshold p g J`. -/
theorem fThreshold_bracketPow_pow (p : ℕ) [Fact p.Prime] [CharP R p] [IsRegularRing R] {g : R}
    {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical) (d : ℕ) :
    fThreshold p g (J.bracketPow (p ^ d)) = (p : ℝ) ^ d * fThreshold p g J := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp0d : p ^ d ≠ 0 := pow_ne_zero d (Fact.out : p.Prime).ne_zero
    have hJd_ne : J.bracketPow (p ^ d) ≠ ⊤ := fun htop ↦
      hJ (eq_top_iff.mpr (htop.ge.trans (J.bracketPow_le hp0d)))
    have hJd_rad : g ∈ (J.bracketPow (p ^ d)).radical := by
      rwa [Ideal.radical_bracketPow J hp0d]
    have hstep : J.bracketPow (p ^ (d + 1)) = (J.bracketPow (p ^ d)).bracketPow p := by
      simpa only [pow_one] using
        (Ideal.bracketPow_pow_bracketPow_pow (CharP.cast_eq_zero R p) J d 1).symm
    rw [hstep, fThreshold_bracketPow p hJd_ne hJd_rad, ih, pow_succ', mul_assoc]

end FThresholdBounds

section RootCongruence

open Polynomial

/-- **Mustață–Takagi–Watanabe root congruence (MTW Prop. 3.11)**: for a field `K`, a commutative
`K`-algebra `R` of prime characteristic `p`, `J ≠ ⊤`, `g ∈ J.radical`, `1 ≤ e`, and any operator
polynomial `P : (DifferentialOperator.derivationMulSubalgebra K R)[X]` satisfying
`(evalScalar P (m : K) : Module.End K R) (g ^ (m + 1)) = b.eval (m : K) • g ^ m` at
`m = nuThreshold p g J e`, the scalar polynomial `b : K[X]` vanishes at `(m : K)`. -/
theorem evalScalar_eval_nuThreshold_eq_zero {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (p : ℕ) [Fact p.Prime] [CharP R p] {g : R} {J : Ideal R} (hJ : J ≠ ⊤) (hg : g ∈ J.radical)
    (P : (DifferentialOperator.derivationMulSubalgebra K R)[X]) (b : K[X]) {e : ℕ}
    (he : 1 ≤ e)
    (hrel : (DifferentialOperator.evalScalar P (nuThreshold p g J e : K) : Module.End K R)
        (g ^ (nuThreshold p g J e + 1)) =
      b.eval (nuThreshold p g J e : K) • g ^ nuThreshold p g J e) :
    b.eval (nuThreshold p g J e : K) = 0 := by
  by_contra hb0
  let m : ℕ := nuThreshold p g J e
  have hmem_succ : g ^ (m + 1) ∈ J.bracketPow (p ^ e) := pow_nuThreshold_succ_mem p hg e
  have hmem_apply :
      (DifferentialOperator.evalScalar P (m : K) : Module.End K R) (g ^ (m + 1)) ∈
        J.bracketPow (p ^ e) :=
    DifferentialOperator.apply_mem_bracketPow_of_charP p J he
      (DifferentialOperator.evalScalar P (m : K)).2 hmem_succ
  rw [hrel] at hmem_apply
  have hm_mem : g ^ m ∈ J.bracketPow (p ^ e) := by
    have heq : g ^ m =
        algebraMap K R (b.eval (m : K))⁻¹ * (b.eval (m : K) • g ^ m) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ hmem_apply
  exact pow_nuThreshold_notMem p hJ hg e hm_mem

end RootCongruence

end Ideal

/-! ### 3. Concrete `(ZMod p)[X]` witnesses and sharpness at `e = 0` -/

section Witnesses

open scoped Polynomial

namespace Polynomial

private lemma span_X_ne_top_zmod (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(Polynomial.X : (ZMod p)[X])} : Ideal (ZMod p)[X]) ≠ ⊤ := by
  intro htop
  have h1 : (1 : (ZMod p)[X]) ∈ Ideal.span {(Polynomial.X : (ZMod p)[X])} :=
    htop ▸ Submodule.mem_top
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
  have hev := congrArg (Polynomial.eval (0 : ZMod p)) hq
  simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact one_ne_zero hev

private lemma X_mem_radical_span_X_zmod (p : ℕ) :
    (Polynomial.X : (ZMod p)[X]) ∈ (Ideal.span {(Polynomial.X : (ZMod p)[X])}).radical :=
  Ideal.le_radical (Ideal.subset_span rfl)

private lemma X_pow_mem_span_X_pow_iff {p : ℕ} [Fact p.Prime] (q r : ℕ) :
    (Polynomial.X : (ZMod p)[X]) ^ r ∈ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ q} ↔
      q ≤ r := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hqr ↦ ?_⟩
  · by_contra hrq
    have hc := congrArg (fun g : (ZMod p)[X] ↦ g.coeff r) hf
    rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul', ite_eq_right hrq] at hc
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact one_ne_zero hc
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hqr
    exact ⟨Polynomial.X ^ k, by rw [pow_add]⟩

/-- For any prime `p` and `e : ℕ`, the discrete threshold of `X` with respect to `(X)` in
`(ZMod p)[X]` is `nuThreshold p X (Ideal.span {X}) e = p ^ e - 1`. -/
theorem nuThreshold_X_span_X (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Ideal.nuThreshold p (Polynomial.X : (ZMod p)[X])
        (Ideal.span {(Polynomial.X : (ZMod p)[X])}) e = p ^ e - 1 := by
  have hp_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hne := span_X_ne_top_zmod p
  have hrad := X_mem_radical_span_X_zmod p
  have hle : p ^ e - 1 ≤ Ideal.nuThreshold p (Polynomial.X : (ZMod p)[X])
      (Ideal.span {(Polynomial.X : (ZMod p)[X])}) e := by
    rw [Ideal.le_nuThreshold_iff p hne hrad e, Ideal.span_singleton_bracketPow,
      X_pow_mem_span_X_pow_iff]
    omega
  have hlt : Ideal.nuThreshold p (Polynomial.X : (ZMod p)[X])
      (Ideal.span {(Polynomial.X : (ZMod p)[X])}) e < p ^ e := by
    rw [Ideal.nuThreshold_lt_iff p hne hrad e, Ideal.span_singleton_bracketPow,
      X_pow_mem_span_X_pow_iff]
  omega

/-- For any prime `p`, the $F$-threshold of `X` with respect to `(X)` in `(ZMod p)[X]` is
`fThreshold p X (Ideal.span {X}) = 1`. -/
theorem fThreshold_X_span_X (p : ℕ) [Fact p.Prime] :
    Ideal.fThreshold p (Polynomial.X : (ZMod p)[X])
        (Ideal.span {(Polynomial.X : (ZMod p)[X])}) = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hne := span_X_ne_top_zmod p
  have hrad := X_mem_radical_span_X_zmod p
  have hle_one : Ideal.fThreshold p (Polynomial.X : (ZMod p)[X])
      (Ideal.span {(Polynomial.X : (ZMod p)[X])}) ≤ 1 := by
    refine ciSup_le fun e ↦ ?_
    rw [nuThreshold_X_span_X]
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) := pow_pos hp_pos (e : ℕ)
    refine (div_le_one hpow_pos).mpr ?_
    have hle_nat : p ^ (e : ℕ) - 1 ≤ p ^ (e : ℕ) := Nat.sub_le _ _
    exact_mod_cast hle_nat
  refine le_antisymm ?_ hle_one |>.symm
  by_contra hlt
  have hlt' : Ideal.fThreshold p (Polynomial.X : (ZMod p)[X])
      (Ideal.span {(Polynomial.X : (ZMod p)[X])}) < 1 := lt_of_not_ge hlt
  let δ : ℝ := 1 - Ideal.fThreshold p (Polynomial.X : (ZMod p)[X])
      (Ideal.span {(Polynomial.X : (ZMod p)[X])})
  have hδ : 0 < δ := sub_pos.mpr hlt'
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let e : ℕ+ := ⟨max n 1, by omega⟩
  have he_lt_pow : (n : ℝ) < (p : ℝ) ^ (e : ℕ) := by
    have h1 : n < p ^ (e : ℕ) :=
      lt_of_le_of_lt (le_max_left n 1) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    exact_mod_cast h1
  have hinv_lt : 1 / δ < (p : ℝ) ^ (e : ℕ) := hn.trans he_lt_pow
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) := pow_pos hp_pos (e : ℕ)
  have h1_lt : 1 < (p : ℝ) ^ (e : ℕ) * δ := (div_lt_iff₀ hδ).mp hinv_lt
  have hrec_lt : 1 / (p : ℝ) ^ (e : ℕ) < δ := (div_lt_iff₀' hpow_pos).mpr h1_lt
  have hbound := Ideal.nuThreshold_div_le_fThreshold p hne hrad e.pos
  rw [nuThreshold_X_span_X] at hbound
  have h1_pow : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow (e : ℕ) p (Fact.out : p.Prime).pos
  have hcast_sub : ((p ^ (e : ℕ) - 1 : ℕ) : ℝ) = (p : ℝ) ^ (e : ℕ) - 1 := by
    rw [Nat.cast_sub h1_pow, Nat.cast_pow, Nat.cast_one]
  rw [hcast_sub, sub_div, div_self hpow_pos.ne'] at hbound
  linarith

/-- Bracket-power scaling witness on the regular polynomial ring `(ZMod p)[X]`:
`fThreshold p X ((Ideal.span {X}).bracketPow p) = p`. -/
theorem fThreshold_X_span_X_bracketPow (p : ℕ) [Fact p.Prime] :
    Ideal.fThreshold p (Polynomial.X : (ZMod p)[X])
        ((Ideal.span {(Polynomial.X : (ZMod p)[X])}).bracketPow p) = (p : ℝ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsRegularRing (ZMod p)[X] := inferInstance
  rw [Ideal.fThreshold_bracketPow p (span_X_ne_top_zmod p) (X_mem_radical_span_X_zmod p),
    fThreshold_X_span_X, mul_one]

/-- Concrete witness of the Mustață–Takagi–Watanabe root congruence on `(ZMod p)[X]`:
the differential equation `∂_X(X^{m+1}) = (m + 1) X^m` at `m = nuThreshold p X (Ideal.span {X}) e`
(`1 ≤ e`) forces `(X + 1).eval (m : ZMod p) = 0`. -/
theorem eval_root_congruence_X_span_X (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) :
    let m := Ideal.nuThreshold p (Polynomial.X : (ZMod p)[X])
      (Ideal.span {(Polynomial.X : (ZMod p)[X])}) e
    (Polynomial.X + 1 : (ZMod p)[X]).eval (m : ZMod p) = 0 := by
  intro m
  let dX : DifferentialOperator.derivationMulSubalgebra (ZMod p) (ZMod p)[X] :=
    ⟨(Polynomial.derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]).toLinearMap,
      DifferentialOperator.derivation_mem_derivationMulSubalgebra _⟩
  have hrel : (DifferentialOperator.evalScalar (Polynomial.C dX) (m : ZMod p) :
        Module.End (ZMod p) (ZMod p)[X]) (Polynomial.X ^ (m + 1)) =
      (Polynomial.X + 1 : (ZMod p)[X]).eval (m : ZMod p) • (Polynomial.X : (ZMod p)[X]) ^ m := by
    rw [DifferentialOperator.evalScalar_C]
    change Polynomial.derivative ((Polynomial.X : (ZMod p)[X]) ^ (m + 1)) = _
    rw [Polynomial.derivative_X_pow_succ, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Algebra.smul_def, Polynomial.algebraMap_eq]
  exact Ideal.evalScalar_eval_nuThreshold_eq_zero p (span_X_ne_top_zmod p)
    (X_mem_radical_span_X_zmod p) (Polynomial.C dX) (Polynomial.X + 1) he hrel

end Polynomial

namespace DifferentialOperator

/-- **Sharpness of `1 ≤ e` in `apply_mem_bracketPow_of_mem` at `p = 3`**: on `(ZMod 3)[X]`, the
derivation `Polynomial.derivative'` belongs to `derivationMulSubalgebra`, `X` belongs to
`(Ideal.span {X}).bracketPow (3 ^ 0)`, yet `∂_X(X) = 1` does not belong to
`(Ideal.span {X}).bracketPow (3 ^ 0)`. -/
theorem not_apply_mem_bracketPow_zero_zmod_three :
    let J : Ideal (ZMod 3)[X] := Ideal.span {(Polynomial.X : (ZMod 3)[X])}
    let D : Module.End (ZMod 3) (ZMod 3)[X] :=
      (Polynomial.derivative' : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X]).toLinearMap
    D ∈ derivationMulSubalgebra (ZMod 3) (ZMod 3)[X] ∧
      (Polynomial.X : (ZMod 3)[X]) ∈ J.bracketPow (3 ^ 0) ∧
      D (Polynomial.X : (ZMod 3)[X]) ∉ J.bracketPow (3 ^ 0) := by
  intro J D
  refine ⟨derivation_mem_derivationMulSubalgebra _, ?_, ?_⟩
  · rw [pow_zero, Ideal.bracketPow_one]
    exact Ideal.subset_span rfl
  · rw [pow_zero, Ideal.bracketPow_one]
    change Polynomial.derivative (Polynomial.X : (ZMod 3)[X]) ∉ J
    rw [Polynomial.derivative_X]
    intro h1
    exact Polynomial.span_X_ne_top_zmod 3 ((Ideal.eq_top_iff_one J).mpr h1)

/-- **Sharpness of `1 ≤ e` in `apply_mem_bracketPow_of_mem` for every prime `p`**: on
`(ZMod p)[X]`, `Polynomial.derivative'` maps `X ∈ (Ideal.span {X}).bracketPow (p ^ 0)` outside
`(Ideal.span {X}).bracketPow (p ^ 0)`. -/
theorem not_apply_mem_bracketPow_zero_zmod_prime (p : ℕ) [Fact p.Prime] :
    let J : Ideal (ZMod p)[X] := Ideal.span {(Polynomial.X : (ZMod p)[X])}
    let D : Module.End (ZMod p) (ZMod p)[X] :=
      (Polynomial.derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]).toLinearMap
    D ∈ derivationMulSubalgebra (ZMod p) (ZMod p)[X] ∧
      (Polynomial.X : (ZMod p)[X]) ∈ J.bracketPow (p ^ 0) ∧
      D (Polynomial.X : (ZMod p)[X]) ∉ J.bracketPow (p ^ 0) := by
  intro J D
  refine ⟨derivation_mem_derivationMulSubalgebra _, ?_, ?_⟩
  · rw [pow_zero, Ideal.bracketPow_one]
    exact Ideal.subset_span rfl
  · rw [pow_zero, Ideal.bracketPow_one]
    change Polynomial.derivative (Polynomial.X : (ZMod p)[X]) ∉ J
    rw [Polynomial.derivative_X]
    intro h1
    exact Polynomial.span_X_ne_top_zmod p ((Ideal.eq_top_iff_one J).mpr h1)

end DifferentialOperator

end Witnesses

end
