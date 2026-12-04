/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Dimension
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Tableau
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Explicit Low-Rank Casselman–Shalika Formulas and Ramanujan–Deligne Bounds

In low rank, the unramified Casselman–Shalika Whittaker evaluation turns diagonal torus matrix
coefficients into explicit symmetric polynomials, Hecke three-term recurrences, and sharp
Ramanujan–Deligne bounds governed by Weyl dimensions. This module establishes:

1. **General-rank torus exponents and Laurent Schur characters**: `weylTwoRhoExponent`,
   `coweightBaseDiagram`, `laurentSchurComplex`, and agreement of bounded semistandard tableau
   counts with `TauCeti.weylDimension`.
2. **Explicit $\mathrm{GL}_1$ and $\mathrm{GL}_2$ Whittaker formulas and Hecke recurrences**:
   `gl1WhittakerValue`, `gl2WhittakerValue`, `oneRowDiagram`, agreement with
   `TauCeti.diagramSchurPoly 2`, `mul_geom_sum_gl2`, the Hecke $T_p$ recurrence across all
   $d \in \mathbb{N}$, and unitary, Steinberg, and traceless specializations.
3. **Explicit $\mathrm{GL}_3$ Schur–Whittaker identities**: exact evaluations of
   `TauCeti.diagramSchurPoly 3` on $(0,0,0)$, $(1,0,0)$, $(1,1,0)$, $(1,1,1)$, $(2,0,0)$, and the
   adjoint diagram $(2,1,0)$, together with Bump's $\mathrm{GL}_3$ Hecke defect identity.
4. **General-rank Ramanujan–Deligne bounds and non-tempered sharpness**: `IsTemperedSatake`,
   `IsThetaBoundedSatake`, the general-rank Schur triangle bound, tempered Whittaker bounds and
   saturation at $(1,\dots,1)$, prime witnesses at $p = 5, 7$, and non-tempered sharpness theorems.

All results are proved unconditionally under standard Lean axioms.

## References

- W. Casselman and J. Shalika (1980), *Compos. Math.* 41, 207–231.
- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge Univ. Press, §§4.6–4.7.
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika (1983), *Amer. J. Math.* 105, 367–464.
-/

public section

namespace PaperLib.Automorphic.ExplicitRankSpecializations

open Finset MvPolynomial

/-! ### 1. General-Rank Torus Exponents, Base Diagrams, and Laurent Schur Values -/

/-- The Weyl pairing $\langle 2\rho, \lambda \rangle = \sum_{i=0}^{n-1} (n - 1 - 2i)\lambda_i$
controlling the Borel modular prefactor on $\mathrm{GL}_n$. -/
@[expose] def weylTwoRhoExponent {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- Unfolding formula for `weylTwoRhoExponent`. -/
theorem weylTwoRhoExponent_def {n : ℕ} (lam : Fin n → ℤ) :
    weylTwoRhoExponent lam = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i := rfl

/-- Adding a constant central shift to every coordinate leaves `weylTwoRhoExponent` invariant. -/
theorem weylTwoRhoExponent_add_const {n : ℕ} (lam : Fin n → ℤ) (c : ℤ) :
    weylTwoRhoExponent (fun i => lam i + c) = weylTwoRhoExponent lam := by
  have hzero : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) = 0 := by
    have hrefl : ∑ i : Fin n, (i : ℤ) = ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i : ℤ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < n := i.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hsplit : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) =
        ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)) - ∑ i : Fin n, (i : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, ← hrefl, sub_self]
  rw [weylTwoRhoExponent_def, weylTwoRhoExponent_def]
  have hexp : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (lam i + c)) =
      (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i) +
        (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) * c := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp, hzero, zero_mul, add_zero]

private lemma sum_Ioi_fin_eq_sum_ite {n : ℕ} (a : Fin n) (g : Fin n → ℤ) :
    (∑ j ∈ Finset.Ioi a, g j) = ∑ j : Fin n, if a < j then g j else 0 := by
  have hfilter : Finset.Ioi a = Finset.univ.filter (fun j : Fin n => a < j) := by
    ext j
    simp [Finset.mem_Ioi]
  rw [hfilter, Finset.sum_filter]

/-- Positive-root expansion of `weylTwoRhoExponent` on $\mathrm{GL}_n$. -/
theorem weylTwoRhoExponent_eq_sum_roots {n : ℕ} (lam : Fin n → ℤ) :
    weylTwoRhoExponent lam = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (lam i - lam j) := by
  induction n with
  | zero => simp [weylTwoRhoExponent_def]
  | succ m ih =>
    rw [weylTwoRhoExponent_def, Fin.sum_univ_castSucc]
    have hlast_c : ((m + 1 : ℕ) : ℤ) - 1 - 2 * ((Fin.last m : Fin (m + 1)) : ℤ) = -(m : ℤ) := by
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring
    have hsplit : (∑ i : Fin m, (((m + 1 : ℕ) : ℤ) - 1 - 2 * (i.castSucc : ℤ)) * lam i.castSucc) +
          (((m + 1 : ℕ) : ℤ) - 1 - 2 * ((Fin.last m : Fin (m + 1)) : ℤ)) * lam (Fin.last m) =
        weylTwoRhoExponent (fun i : Fin m => lam i.castSucc) +
          ∑ i : Fin m, (lam i.castSucc - lam (Fin.last m)) := by
      rw [hlast_c, weylTwoRhoExponent_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hterm : (∑ i : Fin m, (((m + 1 : ℕ) : ℤ) - 1 - 2 * (i.castSucc : ℤ)) * lam i.castSucc) =
          (∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ)) * lam i.castSucc) +
            ∑ i : Fin m, lam i.castSucc := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [hterm]
      ring
    rw [hsplit, ih (fun i : Fin m => lam i.castSucc), Fin.sum_univ_castSucc]
    have hlast0 : (∑ j ∈ Finset.Ioi (Fin.last m), (lam (Fin.last m) - lam j)) = 0 := by
      rw [sum_Ioi_fin_eq_sum_ite]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (Fin.le_last j))
    rw [hlast0, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_Ioi_fin_eq_sum_ite i, sum_Ioi_fin_eq_sum_ite i.castSucc, Fin.sum_univ_castSucc,
      ite_eq_left (Fin.castSucc_lt_last i)]
    refine congrArg (· + (lam i.castSucc - lam (Fin.last m))) (Finset.sum_congr rfl fun _ _ => ?_)
    simp [Fin.castSucc_lt_castSucc_iff]

/-- On a dominant coweight (`Antitone lam`), $\langle 2\rho, \lambda \rangle$ is nonnegative. -/
theorem weylTwoRhoExponent_nonneg {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    0 ≤ weylTwoRhoExponent lam := by
  rw [weylTwoRhoExponent_eq_sum_roots]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
  have hle : lam j ≤ lam i := hlam (Finset.mem_Ioi.mp hj).le
  omega

/-- On $\mathrm{GL}_1$, $\langle 2\rho, \lambda \rangle = 0$. -/
@[simp]
theorem weylTwoRhoExponent_fin_one (lam : Fin 1 → ℤ) : weylTwoRhoExponent lam = 0 := by
  simp [weylTwoRhoExponent_def]

/-- On $\mathrm{GL}_2$, $\langle 2\rho, (a, b) \rangle = a - b$. -/
@[simp]
theorem weylTwoRhoExponent_fin_two (a b : ℤ) : weylTwoRhoExponent ![a, b] = a - b := by
  rw [weylTwoRhoExponent_def, Fin.sum_univ_two]
  simp
  ring

/-- On $\mathrm{GL}_3$, $\langle 2\rho, (a, b, c) \rangle = 2(a - c)$. -/
@[simp]
theorem weylTwoRhoExponent_fin_three (a b c : ℤ) : weylTwoRhoExponent ![a, b, c] = 2 * (a - c) := by
  rw [weylTwoRhoExponent_def, Fin.sum_univ_three]
  simp
  ring

/-- The polynomial base Young diagram $\mu(\lambda)$ attached to a dominant coweight $\lambda$. -/
@[expose] def coweightBaseDiagram {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) : YoungDiagram :=
  TauCeti.DominantWeight.detShiftShape ⟨lam, hlam⟩

/-- Unfolding formula for `coweightBaseDiagram`. -/
theorem coweightBaseDiagram_def {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) :
    coweightBaseDiagram lam hlam = TauCeti.DominantWeight.detShiftShape ⟨lam, hlam⟩ := rfl

/-- For a diagram $\mu$ with at most $n$ rows, `#BoundedSSYT n μ` equals `weylDimension`. -/
theorem card_boundedSSYT_eq_weylDimension (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    Nat.card (TauCeti.BoundedSSYT n μ) = TauCeti.weylDimension (TauCeti.weightOfShape n μ) := by
  rw [← TauCeti.card_gtPattern_topRow_eq_card_ssyt n μ hμ,
    ← TauCeti.GTPattern.card_topRow_eq_weylDimension]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun _ => ?_)
  simp only [funext_iff, TauCeti.weightOfShape_apply]

/-- For every dominant coweight $\lambda$, `#BoundedSSYT n (coweightBaseDiagram lam hlam)` equals
`TauCeti.weylDimension ⟨lam, hlam⟩`. -/
theorem card_boundedSSYT_coweightBaseDiagram_eq_weylDimension {n : ℕ} (lam : Fin n → ℤ)
    (hlam : Antitone lam) :
    Nat.card (TauCeti.BoundedSSYT n (coweightBaseDiagram lam hlam)) =
      TauCeti.weylDimension ⟨lam, hlam⟩ := by
  rw [coweightBaseDiagram_def,
    card_boundedSSYT_eq_weylDimension n _
      (TauCeti.DominantWeight.colLen_zero_detShiftShape_le ⟨lam, hlam⟩),
    TauCeti.DominantWeight.weightOfShape_detShiftShape, TauCeti.weylDimension_shift]

/-- The complex Laurent Schur character $s_\lambda(\alpha_0, \dots, \alpha_{n-1})$ of a dominant
coweight $\lambda$, twisting the Schur polynomial of `coweightBaseDiagram` by $\det(\alpha)^m$. -/
@[expose] noncomputable def laurentSchurComplex {n : ℕ} (alpha : Fin n → ℂ) (lam : Fin n → ℤ)
    (hlam : Antitone lam) : ℂ :=
  (∏ i : Fin n, alpha i) ^ (TauCeti.DominantWeight.detShift ⟨lam, hlam⟩) *
    MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ (coweightBaseDiagram lam hlam))

/-- Unfolding formula for `laurentSchurComplex`. -/
theorem laurentSchurComplex_def {n : ℕ} (alpha : Fin n → ℂ) (lam : Fin n → ℤ)
    (hlam : Antitone lam) :
    laurentSchurComplex alpha lam hlam =
      (∏ i : Fin n, alpha i) ^ (TauCeti.DominantWeight.detShift ⟨lam, hlam⟩) *
        MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ (coweightBaseDiagram lam hlam)) := rfl

/-- At the zero coweight, `laurentSchurComplex` evaluates to `1`. -/
@[simp]
theorem laurentSchurComplex_zero {n : ℕ} (alpha : Fin n → ℂ) :
    laurentSchurComplex alpha (fun _ => 0) antitone_const = 1 := by
  have hdet : TauCeti.DominantWeight.detShift (⟨fun _ : Fin n => (0 : ℤ), antitone_const⟩) = 0 := by
    cases n with
    | zero => rfl
    | succ _ => rfl
  have hbot : coweightBaseDiagram (fun _ : Fin n => (0 : ℤ)) antitone_const = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i => ?_)
    rw [YoungDiagram.rowLen_bot]
    by_cases hi : i < n
    · have hr :=
        TauCeti.DominantWeight.rowLen_detShiftShape
          (⟨fun _ : Fin n => (0 : ℤ), antitone_const⟩) ⟨i, hi⟩
      rw [coweightBaseDiagram_def]
      simpa [hdet] using hr
    · exact TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le _ (Nat.le_of_not_lt hi)
  rw [laurentSchurComplex_def, hdet, zpow_zero, one_mul, hbot, TauCeti.diagramSchurPoly_bot,
    map_one]

/-- On the coweight of a Young diagram $\mu$ with at most $n$ rows, `laurentSchurComplex` agrees
unconditionally with `eval alpha (diagramSchurPoly n ℂ μ)`. -/
theorem laurentSchurComplex_of_diagram_eq_eval {n : ℕ} (alpha : Fin n → ℂ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) :
    laurentSchurComplex alpha (TauCeti.weightOfShape n μ).1 (TauCeti.weightOfShape n μ).2 =
      MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ) := by
  set l : TauCeti.DominantWeight n := TauCeti.weightOfShape n μ
  have hdet_nonneg : 0 ≤ l.detShift :=
    (TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift l).mp
      (TauCeti.isPolynomial_weightOfShape n μ)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, l.detShift = (c : ℤ) :=
    ⟨l.detShift.toNat, (Int.toNat_of_nonneg hdet_nonneg).symm⟩
  have hrow : ∀ j < n, μ.rowLen j = l.detShiftShape.rowLen j + c := by
    intro j hj
    have hshape : l.detShiftShape.rowLen j = (l.1 ⟨j, hj⟩ - l.detShift).toNat :=
      TauCeti.DominantWeight.rowLen_detShiftShape l ⟨j, hj⟩
    have hval : l.1 ⟨j, hj⟩ = (μ.rowLen j : ℤ) := TauCeti.weightOfShape_apply n μ ⟨j, hj⟩
    have hle := TauCeti.DominantWeight.detShift_le l ⟨j, hj⟩
    rw [hval, hc] at hshape hle
    omega
  rw [laurentSchurComplex_def, coweightBaseDiagram_def,
    TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ
      l.colLen_zero_detShiftShape_le hμ hrow,
    hc, zpow_natCast, map_mul, map_pow, map_prod]
  simp only [MvPolynomial.eval_X]

/-- Evaluating `laurentSchurComplex` at all ones counts the bounded semistandard tableaux. -/
@[simp]
theorem laurentSchurComplex_eval_ones {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) :
    laurentSchurComplex (fun _ : Fin n => (1 : ℂ)) lam hlam =
      (Nat.card (TauCeti.BoundedSSYT n (coweightBaseDiagram lam hlam)) : ℂ) := by
  rw [laurentSchurComplex_def, Finset.prod_const_one, one_zpow, one_mul,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT]

/-! ### 2. Explicit GL1 and GL2 Casselman–Shalika Formulas and Hecke Recurrence -/

private lemma finOne_antitone {α : Type*} [Preorder α] (m : α) : Antitone ![m] := by
  intro i j _
  rw [Subsingleton.elim i j]

/-- Unramified spherical Whittaker value on $\mathrm{GL}_1$:
$W_{\mathrm{GL}_1}(\alpha; m) = \alpha^m$. -/
@[expose] noncomputable def gl1WhittakerValue (alpha : ℂ) (m : ℤ) : ℂ := alpha ^ m

/-- Unfolding formula for `gl1WhittakerValue`. -/
theorem gl1WhittakerValue_def (alpha : ℂ) (m : ℤ) : gl1WhittakerValue alpha m = alpha ^ m := rfl

/-- Normalization $W_{\mathrm{GL}_1}(\alpha; 0) = 1$. -/
@[simp]
theorem gl1WhittakerValue_zero (alpha : ℂ) : gl1WhittakerValue alpha 0 = 1 := zpow_zero alpha

/-- Multiplicativity of `gl1WhittakerValue` for $\alpha \neq 0$. -/
theorem gl1WhittakerValue_add {alpha : ℂ} (halpha : alpha ≠ 0) (m k : ℤ) :
    gl1WhittakerValue alpha (m + k) = gl1WhittakerValue alpha m * gl1WhittakerValue alpha k :=
  zpow_add₀ halpha m k

/-- Agreement of `gl1WhittakerValue` with `laurentSchurComplex` on $\mathrm{GL}_1$. -/
theorem gl1WhittakerValue_eq_laurentSchurComplex (alpha : ℂ) (m : ℤ) :
    gl1WhittakerValue alpha m =
      laurentSchurComplex ![alpha] ![m] (fun i j _ => by rw [Subsingleton.elim i j]) := by
  have hbot : coweightBaseDiagram ![m] (finOne_antitone m) = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun k => ?_)
    rw [YoungDiagram.rowLen_bot]
    by_cases hk : k < 1
    · have hk0 : k = 0 := by omega
      subst hk0
      have hr :=
        TauCeti.DominantWeight.rowLen_detShiftShape ⟨![m], finOne_antitone m⟩ (0 : Fin 1)
      rw [coweightBaseDiagram_def]
      simpa [TauCeti.DominantWeight.detShift_succ] using hr
    · exact TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le _ (Nat.le_of_not_lt hk)
  change gl1WhittakerValue alpha m = laurentSchurComplex ![alpha] ![m] (finOne_antitone m)
  rw [laurentSchurComplex_def, hbot, TauCeti.diagramSchurPoly_bot, map_one, mul_one]
  simp [gl1WhittakerValue_def, TauCeti.DominantWeight.detShift_succ]

/-- Unit-circle preservation of `gl1WhittakerValue` for $\|\alpha\| = 1$. -/
theorem norm_gl1WhittakerValue_of_norm_eq_one {alpha : ℂ} (h : ‖alpha‖ = 1) (m : ℤ) :
    ‖gl1WhittakerValue alpha m‖ = 1 := by
  rw [gl1WhittakerValue_def, norm_zpow, h, one_zpow]

/-- Explicit unramified Casselman–Shalika spherical Whittaker function on $\mathrm{GL}_2$ at a
coweight $(a, b) \in \mathbb{Z}^2$: vanishes for $a < b$, and for $b \le a$ with $d = a - b \ge 0$
equals $(q^{1/2})^{-(a - b)} (\alpha_0 \alpha_1)^b \sum_{k=0}^d \alpha_0^k \alpha_1^{d - k}$. -/
@[expose] noncomputable def gl2WhittakerValue (q_half alpha0 alpha1 : ℂ) (a b : ℤ) : ℂ :=
  if a < b then 0
  else
    let d := (a - b).toNat
    q_half ^ (-(a - b)) * (alpha0 * alpha1) ^ b *
      ∑ k ∈ Finset.range (d + 1), alpha0 ^ k * alpha1 ^ (d - k)

/-- Non-dominant vanishing of `gl2WhittakerValue` when $a < b$. -/
@[simp]
theorem gl2WhittakerValue_of_lt (q_half alpha0 alpha1 : ℂ) {a b : ℤ} (hab : a < b) :
    gl2WhittakerValue q_half alpha0 alpha1 a b = 0 := ite_eq_left hab

/-- Dominant-chamber formula for `gl2WhittakerValue` when $b \le a$. -/
theorem gl2WhittakerValue_of_le (q_half alpha0 alpha1 : ℂ) {a b : ℤ} (hab : b ≤ a) :
    gl2WhittakerValue q_half alpha0 alpha1 a b =
      q_half ^ (-(a - b)) * (alpha0 * alpha1) ^ b *
        ∑ k ∈ Finset.range ((a - b).toNat + 1),
          alpha0 ^ k * alpha1 ^ ((a - b).toNat - k) := ite_eq_right (not_lt.mpr hab)

/-- At $(a, b) = (-1, 0)$, `gl2WhittakerValue` vanishes by non-dominance. -/
theorem gl2WhittakerValue_neg_one_zero (q_half alpha0 alpha1 : ℂ) :
    gl2WhittakerValue q_half alpha0 alpha1 (-1) 0 = 0 :=
  gl2WhittakerValue_of_lt q_half alpha0 alpha1 (by omega)

/-- Spherical normalization $W_{\mathrm{GL}_2}(q^{1/2}, \alpha_0, \alpha_1; 0, 0) = 1$. -/
@[simp]
theorem gl2WhittakerValue_zero_zero (q_half alpha0 alpha1 : ℂ) :
    gl2WhittakerValue q_half alpha0 alpha1 0 0 = 1 := by
  rw [gl2WhittakerValue_of_le q_half alpha0 alpha1 le_rfl]
  simp

/-- Weyl-group symmetry of `gl2WhittakerValue` under swapping $\alpha_0$ and $\alpha_1$. -/
theorem gl2WhittakerValue_comm (q_half alpha0 alpha1 : ℂ) (a b : ℤ) :
    gl2WhittakerValue q_half alpha1 alpha0 a b = gl2WhittakerValue q_half alpha0 alpha1 a b := by
  rcases lt_or_ge a b with hab | hab
  · rw [gl2WhittakerValue_of_lt _ _ _ hab, gl2WhittakerValue_of_lt _ _ _ hab]
  · rw [gl2WhittakerValue_of_le _ _ _ hab, gl2WhittakerValue_of_le _ _ _ hab]
    set d := (a - b).toNat
    have hsum : (∑ k ∈ Finset.range (d + 1), alpha1 ^ k * alpha0 ^ (d - k)) =
        ∑ k ∈ Finset.range (d + 1), alpha0 ^ k * alpha1 ^ (d - k) := by
      rw [← Finset.sum_range_reflect (fun k => alpha1 ^ k * alpha0 ^ (d - k)) (d + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show d + 1 - 1 - k = d - k by omega, show d - (d - k) = k by omega, mul_comm]
    rw [mul_comm alpha1 alpha0, hsum]

/-- Central-character shift equivariance of `gl2WhittakerValue` along $(a + c, b + c)$. -/
theorem gl2WhittakerValue_add_const (q_half alpha0 alpha1 : ℂ) (hdet : alpha0 * alpha1 ≠ 0)
    (a b c : ℤ) :
    gl2WhittakerValue q_half alpha0 alpha1 (a + c) (b + c) =
      (alpha0 * alpha1) ^ c * gl2WhittakerValue q_half alpha0 alpha1 a b := by
  rcases lt_or_ge a b with hab | hab
  · rw [gl2WhittakerValue_of_lt _ _ _ (by omega : a + c < b + c),
      gl2WhittakerValue_of_lt _ _ _ hab, mul_zero]
  · rw [gl2WhittakerValue_of_le _ _ _ (by omega : b + c ≤ a + c),
      gl2WhittakerValue_of_le _ _ _ hab, show a + c - (b + c) = a - b by omega, zpow_add₀ hdet b c]
    ring

/-- Antitonicity of a two-entry tuple `![a, b]` when `b ≤ a`. -/
theorem finTwo_antitone {α : Type*} [Preorder α] {a b : α} (hab : b ≤ a) : Antitone ![a, b] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
  · fin_cases j
    · exact absurd hij (by simp)
    · exact le_rfl

/-- The single-row Young diagram $\mu_{(d, 0)}$ with row lengths $(d, 0)$ on $\mathrm{Fin}\,2$. -/
@[expose] def oneRowDiagram (d : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![d, 0] (finTwo_antitone (Nat.zero_le d))

/-- First row length of `oneRowDiagram d`. -/
@[simp]
theorem rowLen_oneRowDiagram_zero (d : ℕ) : (oneRowDiagram d).rowLen 0 = d := by
  simpa [oneRowDiagram] using
    YoungDiagram.rowLen_ofRowLensFin ![d, 0] (finTwo_antitone (Nat.zero_le d)) (0 : Fin 2)

/-- Second row length of `oneRowDiagram d`. -/
@[simp]
theorem rowLen_oneRowDiagram_one (d : ℕ) : (oneRowDiagram d).rowLen 1 = 0 := by
  simpa [oneRowDiagram] using
    YoungDiagram.rowLen_ofRowLensFin ![d, 0] (finTwo_antitone (Nat.zero_le d)) (1 : Fin 2)

/-- `oneRowDiagram d` has column height at most $1$. -/
theorem colLen_oneRowDiagram_le_one (d : ℕ) : (oneRowDiagram d).colLen 0 ≤ 1 := by
  by_contra hlt
  have hpos : 0 < (oneRowDiagram d).rowLen 1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
  rw [rowLen_oneRowDiagram_one] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- `oneRowDiagram d` has $d$ cells. -/
@[simp]
theorem card_oneRowDiagram (d : ℕ) : (oneRowDiagram d).card = d := by
  rw [oneRowDiagram, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  simp

/-- For $b \le a$, the $\mathrm{GL}_2$ base diagram of $(a, b)$ is `oneRowDiagram (a - b).toNat`. -/
theorem coweightBaseDiagram_fin_two_eq_oneRowDiagram {a b : ℤ} (hab : b ≤ a) :
    coweightBaseDiagram ![a, b] (finTwo_antitone hab) = oneRowDiagram (a - b).toNat := by
  refine YoungDiagram.rowLen_injective (funext fun k => ?_)
  match k with
  | 0 =>
    have hr := TauCeti.DominantWeight.rowLen_detShiftShape ⟨![a, b], finTwo_antitone hab⟩ 0
    rw [rowLen_oneRowDiagram_zero, coweightBaseDiagram_def]
    simpa [TauCeti.DominantWeight.detShift_succ, show Fin.last 1 = (1 : Fin 2) from rfl] using hr
  | 1 =>
    have hr := TauCeti.DominantWeight.rowLen_detShiftShape ⟨![a, b], finTwo_antitone hab⟩ 1
    rw [rowLen_oneRowDiagram_one, coweightBaseDiagram_def]
    simpa [TauCeti.DominantWeight.detShift_succ, show Fin.last 1 = (1 : Fin 2) from rfl] using hr
  | k + 2 =>
    have hk2 : 2 ≤ k + 2 := by omega
    rw [coweightBaseDiagram_def, TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le _ hk2,
      oneRowDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hk2]

/-- **Two-variable Schur evaluation on `oneRowDiagram d`**: over every commutative semiring $R$,
`TauCeti.diagramSchurPoly 2 R (oneRowDiagram d)` evaluates at `![alpha0, alpha1]` to
$\sum_{k=0}^d \alpha_0^k \alpha_1^{d - k}$. -/
theorem eval_diagramSchurPoly_oneRowDiagram {R : Type*} [CommSemiring R] (alpha0 alpha1 : R)
    (d : ℕ) :
    MvPolynomial.eval ![alpha0, alpha1] (TauCeti.diagramSchurPoly 2 R (oneRowDiagram d)) =
      ∑ k ∈ Finset.range (d + 1), alpha0 ^ k * alpha1 ^ (d - k) := by
  rw [TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one (colLen_oneRowDiagram_le_one d),
    card_oneRowDiagram, TauCeti.eval_hsymm_fin_two]
  simp

/-- **Exact agreement of `gl2WhittakerValue` with `TauCeti.diagramSchurPoly 2 ℂ`** for $b \le a$. -/
theorem gl2WhittakerValue_eq_diagramSchurPoly (q_half alpha0 alpha1 : ℂ) {a b : ℤ} (hab : b ≤ a) :
    gl2WhittakerValue q_half alpha0 alpha1 a b =
      q_half ^ (-(a - b)) * (alpha0 * alpha1) ^ b *
        MvPolynomial.eval ![alpha0, alpha1]
          (TauCeti.diagramSchurPoly 2 ℂ (oneRowDiagram (a - b).toNat)) := by
  rw [gl2WhittakerValue_of_le q_half alpha0 alpha1 hab,
    eval_diagramSchurPoly_oneRowDiagram alpha0 alpha1 (a - b).toNat]

/-- **Exact agreement of `gl2WhittakerValue` with `laurentSchurComplex`** on $\mathrm{GL}_2$. -/
theorem gl2WhittakerValue_eq_laurentSchurComplex (q_half alpha0 alpha1 : ℂ) {a b : ℤ}
    (hab : b ≤ a) :
    gl2WhittakerValue q_half alpha0 alpha1 a b =
      q_half ^ (-weylTwoRhoExponent ![a, b]) *
        laurentSchurComplex ![alpha0, alpha1] ![a, b] (finTwo_antitone hab) := by
  rw [gl2WhittakerValue_eq_diagramSchurPoly q_half alpha0 alpha1 hab,
    weylTwoRhoExponent_fin_two, laurentSchurComplex_def,
    coweightBaseDiagram_fin_two_eq_oneRowDiagram hab, Fin.prod_univ_two,
    TauCeti.DominantWeight.detShift_succ, show Fin.last 1 = (1 : Fin 2) from rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma geom_sum_gl2_succ {R : Type*} [CommSemiring R] (x y : R) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 2), x ^ k * y ^ (d + 1 - k)) =
      y * (∑ k ∈ Finset.range (d + 1), x ^ k * y ^ (d - k)) + x ^ (d + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  refine congrArg (· + x ^ (d + 1)) (Finset.sum_congr rfl fun k hk => ?_)
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - k = d - k + 1 by omega, pow_succ]
  ring

/-- **Divided-difference geometric identity** on $\mathrm{GL}_2$:
$(\alpha_0 - \alpha_1) \sum_{k=0}^d \alpha_0^k \alpha_1^{d - k}
= \alpha_0^{d + 1} - \alpha_1^{d + 1}$. -/
theorem mul_geom_sum_gl2 {R : Type*} [CommRing R] (alpha0 alpha1 : R) (d : ℕ) :
    (alpha0 - alpha1) * (∑ k ∈ Finset.range (d + 1), alpha0 ^ k * alpha1 ^ (d - k)) =
      alpha0 ^ (d + 1) - alpha1 ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [geom_sum_gl2_succ, mul_add, ← mul_assoc (alpha0 - alpha1) alpha1,
      mul_comm (alpha0 - alpha1) alpha1, mul_assoc alpha1, ih]
    ring

/-- **Regular Weyl-quotient formula for `gl2WhittakerValue`** when $b \le a$ and
$\alpha_0 - \alpha_1 \neq 0$. -/
theorem gl2WhittakerValue_eq_div_of_sub_ne_zero (q_half alpha0 alpha1 : ℂ) {a b : ℤ}
    (hab : b ≤ a) (hdiff : alpha0 - alpha1 ≠ 0) :
    gl2WhittakerValue q_half alpha0 alpha1 a b =
      q_half ^ (-(a - b)) * (alpha0 * alpha1) ^ b *
        ((alpha0 ^ ((a - b).toNat + 1) - alpha1 ^ ((a - b).toNat + 1)) / (alpha0 - alpha1)) := by
  have hdiv : (∑ k ∈ Finset.range ((a - b).toNat + 1),
      alpha0 ^ k * alpha1 ^ ((a - b).toNat - k)) =
      (alpha0 ^ ((a - b).toNat + 1) - alpha1 ^ ((a - b).toNat + 1)) / (alpha0 - alpha1) := by
    rw [eq_div_iff hdiff, mul_comm]
    exact mul_geom_sum_gl2 alpha0 alpha1 (a - b).toNat
  rw [gl2WhittakerValue_of_le q_half alpha0 alpha1 hab, hdiv]

/-- Polynomial three-term recurrence $s_{m+2}(\alpha_0, \alpha_1)
+ \alpha_0 \alpha_1 s_m(\alpha_0, \alpha_1) = (\alpha_0 + \alpha_1) s_{m+1}(\alpha_0, \alpha_1)$. -/
theorem geom_sum_gl2_three_term {R : Type*} [CommSemiring R] (alpha0 alpha1 : R) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 3), alpha0 ^ k * alpha1 ^ (m + 2 - k)) +
        alpha0 * alpha1 * (∑ k ∈ Finset.range (m + 1), alpha0 ^ k * alpha1 ^ (m - k)) =
      (alpha0 + alpha1) * (∑ k ∈ Finset.range (m + 2), alpha0 ^ k * alpha1 ^ (m + 1 - k)) := by
  rw [geom_sum_gl2_succ alpha0 alpha1 (m + 1), geom_sum_gl2_succ alpha0 alpha1 m]
  ring

/-- **Classical $\mathrm{GL}_2$ Hecke $T_p$ recurrence** in unnormalized $q = (q^{1/2})^2$ form:
for every $d \in \mathbb{N}$ (including $d = 0$, where $W(-1, 0) = 0$ by non-dominant vanishing),
$q W(d + 1, 0) + \alpha_0 \alpha_1 W(d - 1, 0) = q^{1/2} (\alpha_0 + \alpha_1) W(d, 0)$. -/
theorem gl2WhittakerValue_hecke_recurrence {q_half : ℂ} (hq : q_half ≠ 0) (alpha0 alpha1 : ℂ)
    (d : ℕ) :
    q_half ^ 2 * gl2WhittakerValue q_half alpha0 alpha1 ((d : ℤ) + 1) 0 +
        (alpha0 * alpha1) * gl2WhittakerValue q_half alpha0 alpha1 ((d : ℤ) - 1) 0 =
      q_half * (alpha0 + alpha1) * gl2WhittakerValue q_half alpha0 alpha1 (d : ℤ) 0 := by
  cases d with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_sub]
    rw [gl2WhittakerValue_neg_one_zero, mul_zero, add_zero, gl2WhittakerValue_zero_zero, mul_one,
      gl2WhittakerValue_of_le q_half alpha0 alpha1 (by omega : (0 : ℤ) ≤ 1)]
    have hpow : q_half ^ 2 * q_half ^ (-((1 : ℤ) - 0)) = q_half := by
      rw [← zpow_natCast q_half 2, ← zpow_add₀ hq, Nat.cast_ofNat,
        show (2 : ℤ) + -((1 : ℤ) - 0) = 1 by omega, zpow_one]
    have hsum : (∑ k ∈ Finset.range (((1 : ℤ) - 0).toNat + 1),
        alpha0 ^ k * alpha1 ^ (((1 : ℤ) - 0).toNat - k)) = alpha1 + alpha0 := by
      simp [Finset.sum_range_succ]
    rw [zpow_zero, mul_one, ← mul_assoc, hpow, hsum]
    ring
  | succ m =>
    rw [gl2WhittakerValue_of_le q_half alpha0 alpha1 (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1),
      gl2WhittakerValue_of_le q_half alpha0 alpha1 (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1),
      gl2WhittakerValue_of_le q_half alpha0 alpha1 (by omega : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ))]
    simp only [sub_zero, zpow_zero, mul_one]
    rw [show (((m + 1 : ℕ) : ℤ) + 1).toNat = m + 2 by omega,
      show (((m + 1 : ℕ) : ℤ) - 1).toNat = m by omega,
      show ((m + 1 : ℕ) : ℤ).toNat = m + 1 by omega]
    have hp1 : q_half ^ 2 * q_half ^ (-(((m + 1 : ℕ) : ℤ) + 1)) = q_half ^ (-(m : ℤ)) := by
      rw [← zpow_natCast q_half 2, ← zpow_add₀ hq,
        show ((2 : ℕ) : ℤ) + -(((m + 1 : ℕ) : ℤ) + 1) = -(m : ℤ) by omega]
    have hp2 : -(((m + 1 : ℕ) : ℤ) - 1) = -(m : ℤ) := by omega
    have hp3 : q_half * q_half ^ (-((m + 1 : ℕ) : ℤ)) = q_half ^ (-(m : ℤ)) := by
      have hadd := zpow_add₀ hq 1 (-((m + 1 : ℕ) : ℤ))
      rw [zpow_one, show (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega] at hadd
      exact hadd.symm
    linear_combination
      (∑ k ∈ Finset.range (m + 3), alpha0 ^ k * alpha1 ^ (m + 2 - k)) * hp1 -
        (alpha0 + alpha1) *
          (∑ k ∈ Finset.range (m + 2), alpha0 ^ k * alpha1 ^ (m + 1 - k)) * hp3 +
        q_half ^ (-(m : ℤ)) * geom_sum_gl2_three_term alpha0 alpha1 m +
        (alpha0 * alpha1 * ∑ k ∈ Finset.range (m + 1), alpha0 ^ k * alpha1 ^ (m - k)) *
          congrArg (q_half ^ ·) hp2

/-- **Normalized $\mathrm{GL}_2$ Hecke recurrence** across all $d \in \mathbb{N}$:
$q^{1/2} W(d + 1, 0) + q^{-1/2} \alpha_0 \alpha_1 W(d - 1, 0) = (\alpha_0 + \alpha_1) W(d, 0)$. -/
theorem gl2WhittakerValue_hecke_recurrence_inv {q_half : ℂ} (hq : q_half ≠ 0) (alpha0 alpha1 : ℂ)
    (d : ℕ) :
    q_half * gl2WhittakerValue q_half alpha0 alpha1 ((d : ℤ) + 1) 0 +
        q_half⁻¹ * (alpha0 * alpha1) * gl2WhittakerValue q_half alpha0 alpha1 ((d : ℤ) - 1) 0 =
      (alpha0 + alpha1) * gl2WhittakerValue q_half alpha0 alpha1 (d : ℤ) 0 := by
  refine mul_left_cancel₀ hq ?_
  linear_combination
    gl2WhittakerValue_hecke_recurrence hq alpha0 alpha1 d +
      (alpha0 * alpha1) * gl2WhittakerValue q_half alpha0 alpha1 ((d : ℤ) - 1) 0 *
        mul_inv_cancel₀ hq

/-- **Unitary degenerate specialization** at $(\alpha_0, \alpha_1) = (1, 1)$:
$W_{\mathrm{GL}_2}(q^{1/2}, 1, 1; d, 0) = (d + 1) (q^{1/2})^{-d}$. -/
@[simp]
theorem gl2WhittakerValue_ones (q_half : ℂ) (d : ℕ) :
    gl2WhittakerValue q_half 1 1 (d : ℤ) 0 = (d + 1 : ℂ) * q_half ^ (-(d : ℤ)) := by
  rw [gl2WhittakerValue_of_le q_half 1 1 (Nat.cast_nonneg d)]
  simp only [sub_zero, Int.toNat_natCast, zpow_zero, mul_one, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- **Trivial-representation / Steinberg Satake specialization** at
$(\alpha_0, \alpha_1) = (q^{1/2}, q^{-1/2})$. -/
theorem gl2WhittakerValue_steinberg_satake {q_half : ℂ} (hq : q_half ≠ 0) (d : ℕ) :
    gl2WhittakerValue q_half q_half q_half⁻¹ (d : ℤ) 0 =
      q_half ^ (-(d : ℤ)) * ∑ k ∈ Finset.range (d + 1), q_half ^ (2 * (k : ℤ) - (d : ℤ)) := by
  rw [gl2WhittakerValue_of_le q_half q_half q_half⁻¹ (Nat.cast_nonneg d)]
  simp only [sub_zero, Int.toNat_natCast, zpow_zero, mul_one]
  refine congrArg (q_half ^ (-(d : ℤ)) * ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [inv_pow, ← zpow_neg_one, ← zpow_natCast q_half (d - k), ← zpow_mul, ← zpow_natCast q_half k,
    ← zpow_add₀ hq]
  congr 1
  omega

/-- **Unnormalized Borel Satake specialization** at $(\alpha_0, \alpha_1) = ((q^{1/2})^2, 1)$. -/
theorem gl2WhittakerValue_borel_unnormalized (q_half : ℂ) (d : ℕ) :
    gl2WhittakerValue q_half (q_half ^ 2) 1 (d : ℤ) 0 =
      q_half ^ (-(d : ℤ)) * ∑ k ∈ Finset.range (d + 1), q_half ^ (2 * k) := by
  rw [gl2WhittakerValue_of_le q_half (q_half ^ 2) 1 (Nat.cast_nonneg d)]
  simp only [sub_zero, Int.toNat_natCast, zpow_zero, mul_one, one_pow]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => (pow_mul _ _ _).symm)

private lemma alt_geom_sum_gl2 {R : Type*} [CommRing R] (u : R) :
    ∀ m : ℕ,
      (∑ k ∈ Finset.range (2 * m + 1), u ^ k * (-u) ^ (2 * m - k)) = u ^ (2 * m) ∧
        (∑ k ∈ Finset.range (2 * m + 2), u ^ k * (-u) ^ (2 * m + 1 - k)) = 0
  | 0 => ⟨by simp, by simp [Finset.sum_range_succ]⟩
  | m + 1 => by
    obtain ⟨_, ih_odd⟩ := alt_geom_sum_gl2 u m
    have heven : (∑ k ∈ Finset.range (2 * (m + 1) + 1), u ^ k * (-u) ^ (2 * (m + 1) - k)) =
        u ^ (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      change (∑ k ∈ Finset.range (2 * m + 1 + 2), u ^ k * (-u) ^ (2 * m + 1 + 1 - k)) =
        u ^ (2 * m + 2)
      rw [geom_sum_gl2_succ u (-u) (2 * m + 1), ih_odd, mul_zero, zero_add]
    refine ⟨heven, ?_⟩
    rw [geom_sum_gl2_succ u (-u) (2 * (m + 1)), heven]
    ring

/-- **Traceless odd-degree vanishing**: at $(\alpha_0, \alpha_1) = (q^{1/2}, -q^{1/2})$,
$W_{\mathrm{GL}_2}(q^{1/2}, q^{1/2}, -q^{1/2}; 2m + 1, 0) = 0$. -/
theorem gl2WhittakerValue_traceless_odd (q_half : ℂ) (m : ℕ) :
    gl2WhittakerValue q_half q_half (-q_half) ((2 * m + 1 : ℕ) : ℤ) 0 = 0 := by
  rw [gl2WhittakerValue_of_le q_half q_half (-q_half) (Nat.cast_nonneg _)]
  simp only [sub_zero, Int.toNat_natCast, zpow_zero, mul_one]
  rw [(alt_geom_sum_gl2 q_half m).2, mul_zero]

/-- **Traceless even-degree constancy**: for $q^{1/2} \neq 0$,
$W_{\mathrm{GL}_2}(q^{1/2}, q^{1/2}, -q^{1/2}; 2m, 0) = 1$. -/
theorem gl2WhittakerValue_traceless_even {q_half : ℂ} (hq : q_half ≠ 0) (m : ℕ) :
    gl2WhittakerValue q_half q_half (-q_half) ((2 * m : ℕ) : ℤ) 0 = 1 := by
  rw [gl2WhittakerValue_of_le q_half q_half (-q_half) (Nat.cast_nonneg _)]
  simp only [sub_zero, Int.toNat_natCast, zpow_zero, mul_one]
  rw [(alt_geom_sum_gl2 q_half m).1, ← zpow_natCast q_half (2 * m), ← zpow_add₀ hq,
    neg_add_cancel, zpow_zero]

/-! ### 3. Explicit GL3 Schur–Whittaker Identities and Bump's Adjoint Formula -/

/-- Antitonicity of a three-entry tuple `![a, b, c]` when `b ≤ a` and `c ≤ b`. -/
theorem finThree_antitone {α : Type*} [Preorder α] {a b c : α} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone ![a, b, c] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact le_rfl
    · exact hab
    · exact hbc.trans hab
  · fin_cases j
    · exact absurd hij (by simp)
    · exact le_rfl
    · exact hbc
  · fin_cases j
    · exact absurd hij (by simp)
    · exact absurd hij (by simp)
    · exact le_rfl

/-- Trivial Young diagram $(0, 0, 0)$ for $\mathrm{GL}_3$. -/
@[expose] def trivialDiagram3 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![0, 0, 0] (finThree_antitone le_rfl le_rfl)

/-- Standard-representation Young diagram $(1, 0, 0)$ for $\mathrm{GL}_3$. -/
@[expose] def standardDiagram3 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1, 0, 0] (finThree_antitone (by omega) le_rfl)

/-- Exterior-square Young diagram $(1, 1, 0)$ for $\mathrm{GL}_3$. -/
@[expose] def exteriorDiagram3 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1, 1, 0] (finThree_antitone le_rfl (by omega))

/-- Determinant Young diagram $(1, 1, 1)$ for $\mathrm{GL}_3$. -/
@[expose] def detDiagram3 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1, 1, 1] (finThree_antitone le_rfl le_rfl)

/-- Symmetric-square Young diagram $(2, 0, 0)$ for $\mathrm{GL}_3$. -/
@[expose] def symSquareDiagram3 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 0, 0] (finThree_antitone (by omega) le_rfl)

/-- Adjoint-representation Young diagram $(2, 1, 0)$ for $\mathrm{GL}_3$. -/
@[expose] def adjointDiagram3 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![2, 1, 0] (finThree_antitone (by omega) (by omega))

private noncomputable def det3Poly (a b c : ℕ) : MvPolynomial (Fin 3) ℤ :=
  (X 0) ^ a * (X 1) ^ b * (X 2) ^ c - (X 0) ^ a * (X 1) ^ c * (X 2) ^ b -
    (X 0) ^ b * (X 1) ^ a * (X 2) ^ c + (X 0) ^ b * (X 1) ^ c * (X 2) ^ a +
    (X 0) ^ c * (X 1) ^ a * (X 2) ^ b - (X 0) ^ c * (X 1) ^ b * (X 2) ^ a

private lemma alternant_three_eq_det3Poly (α : Fin 3 → ℕ) :
    TauCeti.alternant (Fin 3) ℤ α = det3Poly (α 0) (α 1) (α 2) := by
  rw [TauCeti.alternant_def, Matrix.det_fin_three, det3Poly]
  simp only [Matrix.of_apply]

private lemma eval_ofRowLensFin_three_eq {R : Type*} [CommSemiring R] {a b c : ℕ}
    (hab : b ≤ a) (hbc : c ≤ b) (P : MvPolynomial (Fin 3) ℕ)
    (hP : MvPolynomial.map (Nat.castRingHom ℤ) P * det3Poly 2 1 0 = det3Poly (a + 2) (b + 1) c)
    (x y z : R) :
    MvPolynomial.eval ![x, y, z]
        (TauCeti.diagramSchurPoly 3 R
          (YoungDiagram.ofRowLensFin ![a, b, c] (finThree_antitone hab hbc))) =
      MvPolynomial.eval ![x, y, z] (MvPolynomial.map (Nat.castRingHom R) P) := by
  let hf := finThree_antitone hab hbc
  let μ := YoungDiagram.ofRowLensFin ![a, b, c] hf
  have hbeta : (fun j : Fin 3 => μ.betaNumber 3 j) = ![a + 2, b + 1, c] := by
    funext j
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofRowLensFin ![a, b, c] hf j]
    fin_cases j
    · simp
    · simp
    · simp
  have hint : TauCeti.diagramSchurPoly 3 ℤ μ = MvPolynomial.map (Nat.castRingHom ℤ) P := by
    refine mul_right_cancel₀
      (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 3)) ?_
    have hbi :=
      TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) 3 μ
        (YoungDiagram.colLen_zero_ofRowLensFin_le ![a, b, c] hf)
    rw [hbi, hbeta, alternant_three_eq_det3Poly, alternant_three_eq_det3Poly]
    exact hP.symm
  have hnat : TauCeti.diagramSchurPoly 3 ℕ μ = P := by
    refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    rw [TauCeti.map_diagramSchurPoly]
    exact hint
  rw [← TauCeti.map_diagramSchurPoly (R := ℕ) (Nat.castRingHom R), hnat]

/-- **$\mathrm{GL}_3$ trivial Schur evaluation**: $s_{(0,0,0)}(x, y, z) = 1$. -/
@[simp]
theorem eval_diagramSchurPoly_trivialDiagram3 {R : Type*} [CommSemiring R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R trivialDiagram3) = 1 := by
  rw [trivialDiagram3, eval_ofRowLensFin_three_eq le_rfl le_rfl 1 (by simp [det3Poly])]
  simp

/-- **$\mathrm{GL}_3$ standard Schur evaluation**: $s_{(1,0,0)}(x, y, z) = x + y + z$. -/
@[simp]
theorem eval_diagramSchurPoly_standardDiagram3 {R : Type*} [CommSemiring R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R standardDiagram3) = x + y + z := by
  rw [standardDiagram3, eval_ofRowLensFin_three_eq (by omega) le_rfl (X 0 + X 1 + X 2) (by
    simp only [det3Poly, map_add, MvPolynomial.map_X]
    ring)]
  simp

/-- **$\mathrm{GL}_3$ exterior-square Schur evaluation**:
$s_{(1,1,0)}(x, y, z) = xy + xz + yz$. -/
@[simp]
theorem eval_diagramSchurPoly_exteriorDiagram3 {R : Type*} [CommSemiring R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R exteriorDiagram3) =
      x * y + x * z + y * z := by
  rw [exteriorDiagram3, eval_ofRowLensFin_three_eq le_rfl (by omega)
      (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) (by
    simp only [det3Poly, map_add, map_mul, MvPolynomial.map_X]
    ring)]
  simp

/-- **$\mathrm{GL}_3$ determinant Schur evaluation**: $s_{(1,1,1)}(x, y, z) = xyz$. -/
@[simp]
theorem eval_diagramSchurPoly_detDiagram3 {R : Type*} [CommSemiring R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R detDiagram3) = x * y * z := by
  rw [detDiagram3, eval_ofRowLensFin_three_eq le_rfl le_rfl (X 0 * X 1 * X 2) (by
    simp only [det3Poly, map_mul, MvPolynomial.map_X]
    ring)]
  simp

/-- **$\mathrm{GL}_3$ symmetric-square Schur evaluation**:
$s_{(2,0,0)}(x, y, z) = x^2 + y^2 + z^2 + xy + xz + yz$. -/
@[simp]
theorem eval_diagramSchurPoly_symSquareDiagram3 {R : Type*} [CommSemiring R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R symSquareDiagram3) =
      x ^ 2 + y ^ 2 + z ^ 2 + x * y + x * z + y * z := by
  rw [symSquareDiagram3, eval_ofRowLensFin_three_eq (by omega) le_rfl
      (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2) (by
    simp only [det3Poly, map_add, map_mul, map_pow, MvPolynomial.map_X]
    ring)]
  simp

/-- **$\mathrm{GL}_3$ adjoint Schur evaluation**:
$s_{(2,1,0)}(x, y, z) = (x + y)(x + z)(y + z)$ over every commutative semiring $R$. -/
@[simp]
theorem eval_diagramSchurPoly_adjointDiagram3 {R : Type*} [CommSemiring R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R adjointDiagram3) =
      (x + y) * (x + z) * (y + z) := by
  rw [adjointDiagram3, eval_ofRowLensFin_three_eq (by omega) (by omega)
      ((X 0 + X 1) * (X 0 + X 2) * (X 1 + X 2)) (by
    simp only [det3Poly, map_add, map_mul, MvPolynomial.map_X]
    ring)]
  simp

/-- **Bump's $\mathrm{GL}_3$ Pieri / Jacobi–Trudi adjoint decomposition**:
$s_{(2,1,0)}(x, y, z) = s_{(1,0,0)}(x, y, z)\,s_{(1,1,0)}(x, y, z) - s_{(1,1,1)}(x, y, z)$. -/
theorem eval_diagramSchurPoly_adjointDiagram3_eq_pieri {R : Type*} [CommRing R] (x y z : R) :
    MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R adjointDiagram3) =
      MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R standardDiagram3) *
        MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R exteriorDiagram3) -
      MvPolynomial.eval ![x, y, z] (TauCeti.diagramSchurPoly 3 R detDiagram3) := by
  rw [eval_diagramSchurPoly_adjointDiagram3, eval_diagramSchurPoly_standardDiagram3,
    eval_diagramSchurPoly_exteriorDiagram3, eval_diagramSchurPoly_detDiagram3]
  ring

/-- The adjoint diagram $(2, 1, 0)$ admits $8$ bounded semistandard tableaux in $\{0, 1, 2\}$. -/
theorem card_boundedSSYT_adjointDiagram3 :
    Nat.card (TauCeti.BoundedSSYT 3 adjointDiagram3) = 8 := by
  have hones : (fun _ : Fin 3 => (1 : ℕ)) = ![1, 1, 1] := by ext i; fin_cases i <;> rfl
  have heval := TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (R := ℕ) 3 adjointDiagram3
  rw [hones, eval_diagramSchurPoly_adjointDiagram3] at heval
  simpa using heval.symm

/-- Explicit unramified Casselman–Shalika spherical Whittaker function on $\mathrm{GL}_3$ at
$(a, b, c) \in \mathbb{Z}^3$: vanishes outside $c \le b \le a$, and on the dominant cone equals
$(q^{1/2})^{-2(a - c)} s_{(a, b, c)}(\alpha_0, \alpha_1, \alpha_2)$. -/
@[expose] noncomputable def gl3WhittakerValue (q_half alpha0 alpha1 alpha2 : ℂ) (a b c : ℤ) : ℂ :=
  if hdom : c ≤ b ∧ b ≤ a then
    q_half ^ (-weylTwoRhoExponent ![a, b, c]) *
      laurentSchurComplex ![alpha0, alpha1, alpha2] ![a, b, c] (finThree_antitone hdom.2 hdom.1)
  else 0

/-- Non-dominant vanishing of `gl3WhittakerValue` outside $c \le b \le a$. -/
theorem gl3WhittakerValue_of_not_dominant (q_half alpha0 alpha1 alpha2 : ℂ) {a b c : ℤ}
    (h : ¬ (c ≤ b ∧ b ≤ a)) :
    gl3WhittakerValue q_half alpha0 alpha1 alpha2 a b c = 0 := dite_eq_right h

/-- Dominant evaluation of `gl3WhittakerValue` on diagram coweights $(a, b, c) \in \mathbb{N}^3$
with $c \le b \le a$. -/
theorem gl3WhittakerValue_of_diagram (q_half alpha0 alpha1 alpha2 : ℂ) {a b c : ℕ}
    (hab : b ≤ a) (hbc : c ≤ b) :
    gl3WhittakerValue q_half alpha0 alpha1 alpha2 a b c =
      q_half ^ (-(2 * ((a : ℤ) - (c : ℤ)))) *
        MvPolynomial.eval ![alpha0, alpha1, alpha2]
          (TauCeti.diagramSchurPoly 3 ℂ
            (YoungDiagram.ofRowLensFin ![a, b, c] (finThree_antitone hab hbc))) := by
  have hdom : (c : ℤ) ≤ (b : ℤ) ∧ (b : ℤ) ≤ (a : ℤ) :=
    ⟨Int.ofNat_le.mpr hbc, Int.ofNat_le.mpr hab⟩
  rw [gl3WhittakerValue, dite_eq_left hdom, weylTwoRhoExponent_fin_three]
  congr 1
  let μ := YoungDiagram.ofRowLensFin ![a, b, c] (finThree_antitone hab hbc)
  have hvec : (![(a : ℤ), (b : ℤ), (c : ℤ)] : Fin 3 → ℤ) = (TauCeti.weightOfShape 3 μ).1 := by
    funext i
    rw [TauCeti.weightOfShape_apply, YoungDiagram.rowLen_ofRowLensFin ![a, b, c] _ i]
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hEq : ∀ (w : Fin 3 → ℤ) (hw : Antitone w), ![(a : ℤ), (b : ℤ), (c : ℤ)] = w →
      laurentSchurComplex ![alpha0, alpha1, alpha2] ![(a : ℤ), (b : ℤ), (c : ℤ)]
        (finThree_antitone hdom.2 hdom.1) =
        laurentSchurComplex ![alpha0, alpha1, alpha2] w hw := by
    rintro _ _ rfl
    rfl
  rw [hEq _ (TauCeti.weightOfShape 3 μ).2 hvec]
  exact laurentSchurComplex_of_diagram_eq_eval ![alpha0, alpha1, alpha2] μ
    (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)

/-- Spherical normalization $W_{\mathrm{GL}_3}(q^{1/2}, x, y, z; 0, 0, 0) = 1$. -/
@[simp]
theorem gl3WhittakerValue_zero (q_half x y z : ℂ) :
    gl3WhittakerValue q_half x y z 0 0 0 = 1 := by
  have h := gl3WhittakerValue_of_diagram q_half x y z (a := 0) (b := 0) (c := 0) le_rfl le_rfl
  rw [← trivialDiagram3, eval_diagramSchurPoly_trivialDiagram3] at h
  simpa using h

/-- Standard Hecke coweight $(1, 0, 0)$ evaluation on $\mathrm{GL}_3$. -/
theorem gl3WhittakerValue_standard (q_half x y z : ℂ) :
    gl3WhittakerValue q_half x y z 1 0 0 = q_half ^ (-2 : ℤ) * (x + y + z) := by
  have h := gl3WhittakerValue_of_diagram q_half x y z (a := 1) (b := 0) (c := 0) (by omega) le_rfl
  rw [← standardDiagram3, eval_diagramSchurPoly_standardDiagram3] at h
  simpa using h

/-- Exterior-square coweight $(1, 1, 0)$ evaluation on $\mathrm{GL}_3$. -/
theorem gl3WhittakerValue_exterior (q_half x y z : ℂ) :
    gl3WhittakerValue q_half x y z 1 1 0 = q_half ^ (-2 : ℤ) * (x * y + x * z + y * z) := by
  have h := gl3WhittakerValue_of_diagram q_half x y z (a := 1) (b := 1) (c := 0) le_rfl (by omega)
  rw [← exteriorDiagram3, eval_diagramSchurPoly_exteriorDiagram3] at h
  simpa using h

/-- Determinant coweight $(1, 1, 1)$ evaluation on $\mathrm{GL}_3$. -/
theorem gl3WhittakerValue_det (q_half x y z : ℂ) :
    gl3WhittakerValue q_half x y z 1 1 1 = x * y * z := by
  have h := gl3WhittakerValue_of_diagram q_half x y z (a := 1) (b := 1) (c := 1) le_rfl le_rfl
  rw [← detDiagram3, eval_diagramSchurPoly_detDiagram3] at h
  simpa using h

/-- **Adjoint coweight $(2, 1, 0)$ evaluation on $\mathrm{GL}_3$** (Bump §4.6):
$W_{\mathrm{GL}_3}(q^{1/2}, x, y, z; 2, 1, 0) = q^{-2} (x + y)(x + z)(y + z)$. -/
theorem gl3WhittakerValue_adjoint (q_half x y z : ℂ) :
    gl3WhittakerValue q_half x y z 2 1 0 =
      q_half ^ (-4 : ℤ) * ((x + y) * (x + z) * (y + z)) := by
  have h :=
    gl3WhittakerValue_of_diagram q_half x y z (a := 2) (b := 1) (c := 0) (by omega) (by omega)
  rw [← adjointDiagram3, eval_diagramSchurPoly_adjointDiagram3] at h
  simpa using h

/-- **Bump's $\mathrm{GL}_3$ multiplicative-defect Whittaker relation** at $(2, 1, 0)$:
for $q^{1/2} \neq 0$ and $q = (q^{1/2})^2$,
$q^2 W(2, 1, 0) = q^2 W(1, 0, 0) W(1, 1, 0) - W(1, 1, 1)$. -/
theorem gl3WhittakerValue_adjoint_hecke_defect {q_half : ℂ} (hq : q_half ≠ 0) (x y z : ℂ) :
    (q_half ^ 2) ^ 2 * gl3WhittakerValue q_half x y z 2 1 0 =
      (q_half ^ 2) ^ 2 * gl3WhittakerValue q_half x y z 1 0 0 *
          gl3WhittakerValue q_half x y z 1 1 0 -
        gl3WhittakerValue q_half x y z 1 1 1 := by
  rw [gl3WhittakerValue_adjoint, gl3WhittakerValue_standard, gl3WhittakerValue_exterior,
    gl3WhittakerValue_det]
  have hp4 : (q_half ^ 2) ^ 2 * q_half ^ (-4 : ℤ) = 1 := by
    have h4 : (q_half ^ 2) ^ 2 = q_half ^ (4 : ℤ) := by
      rw [← pow_mul]
      rfl
    rw [h4, ← zpow_add₀ hq, add_neg_cancel, zpow_zero]
  have h22 : q_half ^ (-2 : ℤ) * q_half ^ (-2 : ℤ) = q_half ^ (-4 : ℤ) := by
    rw [← zpow_add₀ hq]
    norm_num
  linear_combination
    ((x + y) * (x + z) * (y + z)) * hp4 -
      (q_half ^ 2) ^ 2 * ((x + y + z) * (x * y + x * z + y * z)) * h22 -
      ((x + y + z) * (x * y + x * z + y * z)) * hp4

/-! ### 4. General-Rank Ramanujan–Deligne Temperedness Bound and Saturation -/

/-- A Satake parameter tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ is **tempered** when every
Satake root lies on the unit circle. -/
@[expose] def IsTemperedSatake {n : ℕ} (alpha : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖alpha i‖ = 1

/-- A Satake parameter tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ is **$\theta$-bounded**
with respect to residue cardinality $q$ when $\|\alpha_i\| \le q^\theta$ for every $i$. -/
@[expose] def IsThetaBoundedSatake {n : ℕ} (q theta : ℝ) (alpha : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖alpha i‖ ≤ q ^ theta

/-- Unconditional producer: the all-ones Satake tuple is tempered in every rank $n$. -/
theorem isTemperedSatake_ones (n : ℕ) :
    IsTemperedSatake (fun _ : Fin n => (1 : ℂ)) := fun _ => norm_one

/-- Unconditional producer: imaginary-axis exponentials $\exp(i \theta_j)$ are tempered. -/
private theorem isTemperedSatake_exp_witness {n : ℕ} (angles : Fin n → ℝ) :
    IsTemperedSatake (fun j : Fin n => Complex.exp ((angles j : ℂ) * Complex.I)) :=
  fun j => Complex.norm_exp_ofReal_mul_I (angles j)

private lemma norm_eq_one_of_normSq_eq_one {z : ℂ} (hz : Complex.normSq z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hz]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- Unconditional producer: the Pythagorean $\mathrm{GL}_2$ pair $((3 + 4i)/5, (3 - 4i)/5)$ is
tempered. -/
private theorem isTemperedSatake_gl2_pythagorean_witness :
    IsTemperedSatake ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5] := by
  intro j
  fin_cases j
  · refine norm_eq_one_of_normSq_eq_one ?_
    change Complex.normSq ((3 + 4 * Complex.I) / 5) = 1
    rw [map_div₀, Complex.normSq_apply, Complex.normSq_ofNat]
    simp
    norm_num
  · refine norm_eq_one_of_normSq_eq_one ?_
    change Complex.normSq ((3 - 4 * Complex.I) / 5) = 1
    rw [map_div₀, Complex.normSq_apply, Complex.normSq_ofNat]
    simp
    norm_num

/-- Unconditional producer: the unitary $\mathrm{GL}_3$ Satake triple $(1, i, -i)$ is tempered. -/
private theorem isTemperedSatake_gl3_unitary_witness :
    IsTemperedSatake ![1, Complex.I, -Complex.I] := by
  intro j
  fin_cases j
  · exact norm_one
  · exact Complex.norm_I
  · simp [Complex.norm_I]

/-- Every tempered Satake tuple is $\theta$-bounded for $1 \le q$ and $0 \le \theta$. -/
theorem isThetaBoundedSatake_of_isTemperedSatake {n : ℕ} {q theta : ℝ} {alpha : Fin n → ℂ}
    (hq : 1 ≤ q) (htheta : 0 ≤ theta) (htemp : IsTemperedSatake alpha) :
    IsThetaBoundedSatake q theta alpha := fun i => (htemp i).trans_le (Real.one_le_rpow hq htheta)

/-- Unconditional producer: the all-ones Satake tuple is $\theta$-bounded when $1 \le q$ and
$0 \le \theta$. -/
theorem isThetaBoundedSatake_ones (n : ℕ) {q theta : ℝ} (hq : 1 ≤ q) (htheta : 0 ≤ theta) :
    IsThetaBoundedSatake q theta (fun _ : Fin n => (1 : ℂ)) :=
  isThetaBoundedSatake_of_isTemperedSatake hq htheta (isTemperedSatake_ones n)

/-- Unconditional producer: for $1 \le q$ and $0 \le \theta$, $(q^\theta, q^{-\theta})$ satisfies
`IsThetaBoundedSatake q theta`. -/
private theorem isThetaBoundedSatake_split_witness {q theta : ℝ} (hq : 1 ≤ q) (htheta : 0 ≤ theta) :
    IsThetaBoundedSatake q theta ![((q ^ theta : ℝ) : ℂ), ((q ^ (-theta) : ℝ) : ℂ)] := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  intro i
  fin_cases i
  · change ‖((q ^ theta : ℝ) : ℂ)‖ ≤ q ^ theta
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le theta)]
  · change ‖((q ^ (-theta) : ℝ) : ℂ)‖ ≤ q ^ theta
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le (-theta))]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

/-- **General-rank Schur triangle bound**: for every rank $n \in \mathbb{N}$, every Young diagram
$\mu$, and every tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ bounded entrywise by $M \ge 0$,
$\|s_\mu(\alpha)\| \le \#\mathrm{BoundedSSYT}_n(\mu) \cdot M^{|\mu|}$. -/
theorem norm_eval_diagramSchurPoly_le_card_mul_pow {n : ℕ} (μ : YoungDiagram)
    {alpha : Fin n → ℂ} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i : Fin n, ‖alpha i‖ ≤ M) :
    ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)‖ ≤
      (Nat.card (TauCeti.BoundedSSYT n μ) : ℝ) * M ^ μ.card := by
  rw [← abs_of_nonneg hM, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ T : TauCeti.BoundedSSYT n μ,
      ‖∏ i : Fin n, alpha i ^ TauCeti.BoundedSSYT.weight T i‖ ≤ |M| ^ μ.card := by
    intro T
    rw [norm_prod, ← TauCeti.BoundedSSYT.sum_weight T, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg (alpha i)) ((hbound i).trans (le_abs_self M)) _
  refine (Finset.sum_le_sum fun T _ => hterm T).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- **$\theta$-bounded Schur growth estimate**: if $0 < q$ and `IsThetaBoundedSatake q theta alpha`,
then $\|s_\mu(\alpha)\| \le \#\mathrm{BoundedSSYT}_n(\mu) \cdot q^{\theta |\mu|}$. -/
theorem norm_eval_diagramSchurPoly_le_of_isThetaBoundedSatake {n : ℕ} (μ : YoungDiagram)
    {q theta : ℝ} {alpha : Fin n → ℂ} (hq : 0 < q) (htheta : IsThetaBoundedSatake q theta alpha) :
    ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)‖ ≤
      (Nat.card (TauCeti.BoundedSSYT n μ) : ℝ) * q ^ (theta * (μ.card : ℝ)) := by
  rw [Real.rpow_mul hq.le, Real.rpow_natCast]
  exact norm_eval_diagramSchurPoly_le_card_mul_pow μ (Real.rpow_nonneg hq.le theta) htheta

/-- For tempered Satake parameters, $\|s_\mu(\alpha)\| \le \#\mathrm{BoundedSSYT}_n(\mu)$. -/
theorem norm_eval_diagramSchurPoly_le_of_isTemperedSatake {n : ℕ} (μ : YoungDiagram)
    {alpha : Fin n → ℂ} (htemp : IsTemperedSatake alpha) :
    ‖MvPolynomial.eval alpha (TauCeti.diagramSchurPoly n ℂ μ)‖ ≤
      (Nat.card (TauCeti.BoundedSSYT n μ) : ℝ) := by
  simpa using norm_eval_diagramSchurPoly_le_card_mul_pow μ zero_le_one fun i => le_of_eq (htemp i)

/-- For tempered Satake parameters,
$\|s_\lambda(\alpha)\| \le \#\mathrm{BoundedSSYT}_n(\mu(\lambda))$. -/
theorem norm_laurentSchurComplex_le_of_isTemperedSatake {n : ℕ} {alpha : Fin n → ℂ}
    (htemp : IsTemperedSatake alpha) (lam : Fin n → ℤ) (hlam : Antitone lam) :
    ‖laurentSchurComplex alpha lam hlam‖ ≤
      (Nat.card (TauCeti.BoundedSSYT n (coweightBaseDiagram lam hlam)) : ℝ) := by
  rw [laurentSchurComplex_def, norm_mul, norm_zpow, norm_prod,
    Finset.prod_eq_one (fun i _ => htemp i), one_zpow, one_mul]
  exact norm_eval_diagramSchurPoly_le_of_isTemperedSatake (coweightBaseDiagram lam hlam) htemp

/-- **General-rank Ramanujan–Deligne tempered Casselman–Shalika bound**: for $0 < q$, tempered
$\alpha : \mathrm{Fin}\,n \to \mathbb{C}$, and any dominant coweight $\lambda$,
$\|q^{-\langle 2\rho, \lambda \rangle / 2} s_\lambda(\alpha)\| \le
q^{-\langle 2\rho, \lambda \rangle / 2} \#\mathrm{BoundedSSYT}_n(\mu(\lambda))$. -/
theorem norm_whittaker_le_of_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 0 < q)
    {alpha : Fin n → ℂ} (htemp : IsTemperedSatake alpha) (lam : Fin n → ℤ) (hlam : Antitone lam) :
    ‖((q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) : ℝ) : ℂ) * laurentSchurComplex alpha lam hlam‖ ≤
      q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) *
        (Nat.card (TauCeti.BoundedSSYT n (coweightBaseDiagram lam hlam)) : ℝ) := by
  have hpos : 0 < q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) :=
    Real.rpow_pos_of_pos hq (-(weylTwoRhoExponent lam : ℝ) / 2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left
    (norm_laurentSchurComplex_le_of_isTemperedSatake htemp lam hlam) hpos.le

/-- **Weyl-dimension form of the tempered Casselman–Shalika bound**. -/
theorem norm_whittaker_le_weylDimension_of_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 0 < q)
    {alpha : Fin n → ℂ} (htemp : IsTemperedSatake alpha) (lam : Fin n → ℤ) (hlam : Antitone lam) :
    ‖((q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) : ℝ) : ℂ) * laurentSchurComplex alpha lam hlam‖ ≤
      q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) * (TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) := by
  rw [← Nat.cast_inj (R := ℝ).mpr
    (card_boundedSSYT_coweightBaseDiagram_eq_weylDimension lam hlam)]
  exact norm_whittaker_le_of_isTemperedSatake hq htemp lam hlam

/-- **Pointwise saturation of the tempered Casselman–Shalika bound** at $\alpha = (1, \dots, 1)$. -/
theorem norm_whittaker_ones_eq_card_boundedSSYT {n : ℕ} {q : ℝ} (hq : 0 < q)
    (lam : Fin n → ℤ) (hlam : Antitone lam) :
    ‖((q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) : ℝ) : ℂ) *
        laurentSchurComplex (fun _ : Fin n => (1 : ℂ)) lam hlam‖ =
      q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) *
        (Nat.card (TauCeti.BoundedSSYT n (coweightBaseDiagram lam hlam)) : ℝ) := by
  have hpos : 0 < q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) :=
    Real.rpow_pos_of_pos hq (-(weylTwoRhoExponent lam : ℝ) / 2)
  rw [laurentSchurComplex_eval_ones, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    Complex.norm_natCast]

private lemma sqrt_zpow_neg_nat {q : ℝ} (hq : 0 < q) (d : ℕ) :
    (Real.sqrt q) ^ (-(d : ℤ)) = q ^ (-(d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (q ^ ((1 : ℝ) / 2)) (-(d : ℤ)), ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring

/-! ### 5. Concrete Witnesses at p = 5, 7 and Non-Tempered Sharpness Results -/

private lemma norm_sqrt_zpow_neg_two {p : ℝ} (hp : 0 < p) :
    ((Real.sqrt p : ℂ) ^ (-2 : ℤ)) = ((p⁻¹ : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt p : ℂ) ^ 2) = (p : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hp.le
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, hsq, Complex.ofReal_inv]

/-- **Concrete $p = 5$ tempered $\mathrm{GL}_2$ witness**: the Pythagorean pair
$((3 + 4i)/5, (3 - 4i)/5)$ is tempered, achieves $W(\sqrt{5}, \alpha_0, \alpha_1; 2, 0) = 11 / 125$,
and lies strictly below $3 / 5$. -/
private theorem gl2WhittakerValue_p5_tempered_witness :
    IsTemperedSatake ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5] ∧
      gl2WhittakerValue (Real.sqrt 5 : ℂ)
          ((3 + 4 * Complex.I) / 5) ((3 - 4 * Complex.I) / 5) 2 0 = (11 / 125 : ℂ) ∧
      ‖gl2WhittakerValue (Real.sqrt 5 : ℂ)
          ((3 + 4 * Complex.I) / 5) ((3 - 4 * Complex.I) / 5) 2 0‖ < 3 / 5 := by
  have heq : gl2WhittakerValue (Real.sqrt 5 : ℂ)
      ((3 + 4 * Complex.I) / 5) ((3 - 4 * Complex.I) / 5) 2 0 = ((11 / 125 : ℝ) : ℂ) := by
    rw [gl2WhittakerValue_of_le _ _ _ (by omega : (0 : ℤ) ≤ 2)]
    simp only [sub_zero, zpow_zero, mul_one]
    rw [show (2 : ℤ).toNat = 2 from rfl, norm_sqrt_zpow_neg_two (by norm_num : (0 : ℝ) < 5),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hsum : ((3 + 4 * Complex.I) / 5) ^ 0 * (((3 - 4 * Complex.I) / 5) ^ (2 - 0)) +
          ((3 + 4 * Complex.I) / 5) ^ 1 * (((3 - 4 * Complex.I) / 5) ^ (2 - 1)) +
          ((3 + 4 * Complex.I) / 5) ^ 2 * (((3 - 4 * Complex.I) / 5) ^ (2 - 2)) =
        (27 + 16 * Complex.I ^ 2) / 25 := by ring
    rw [hsum, Complex.I_sq]
    push_cast
    norm_num
  refine ⟨isTemperedSatake_gl2_pythagorean_witness, ?_, ?_⟩
  · rw [heq]
    push_cast
    norm_num
  · rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 125)]
    norm_num

/-- For every real $q > 0$ and $d \in \mathbb{N}$, the $\mathrm{GL}_2$ Whittaker value at
$(\sqrt{q}, q^{-1/2})$ equals $\sum_{j=0}^d q^{-j}$. -/
theorem gl2WhittakerValue_steinberg_real_eq_sum {q : ℝ} (hq : 0 < q) (d : ℕ) :
    gl2WhittakerValue (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) ((Real.sqrt q : ℂ)⁻¹) (d : ℤ) 0 =
      ((∑ j ∈ Finset.range (d + 1), q ^ (-(j : ℤ)) : ℝ) : ℂ) := by
  have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hq)
  rw [gl2WhittakerValue_steinberg_satake hsq_ne d, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun j => q ^ (-(j : ℤ))) (d + 1), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 - 1 - k = d - k by omega, ← zpow_add₀ hsq_ne,
    show -(d : ℤ) + (2 * (k : ℤ) - (d : ℤ)) = ((2 : ℕ) : ℤ) * (-((d - k : ℕ) : ℤ)) by omega,
    zpow_mul, zpow_natCast]
  have hsq : ((Real.sqrt q : ℂ) ^ 2) = (q : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hq.le
  rw [hsq]
  norm_cast

/-- **Concrete $p = 5$ non-tempered $\mathrm{GL}_2$ witness**: at $\alpha = (\sqrt{5}, 5^{-1/2})$,
$W(1, 0) = 6/5$, $W(2, 0) = 31/25$, and $\|W(2, 0)\| = 31/25 > 3/5 = (2 + 1) \cdot 5^{-1}$. -/
private theorem gl2WhittakerValue_p5_nontempered_witness :
    gl2WhittakerValue (Real.sqrt 5 : ℂ) (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ)⁻¹) 1 0 =
        (6 / 5 : ℂ) ∧
      gl2WhittakerValue (Real.sqrt 5 : ℂ) (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ)⁻¹) 2 0 =
        (31 / 25 : ℂ) ∧
      (3 / 5 : ℝ) <
        ‖gl2WhittakerValue (Real.sqrt 5 : ℂ) (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ)⁻¹) 2 0‖ := by
  have h1 := gl2WhittakerValue_steinberg_real_eq_sum (by norm_num : (0 : ℝ) < 5) 1
  have h2 := gl2WhittakerValue_steinberg_real_eq_sum (by norm_num : (0 : ℝ) < 5) 2
  norm_num [Finset.sum_range_succ] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have h2r : (31 / 25 : ℂ) = ((31 / 25 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2, h2r, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 25)]
  norm_num

/-- **Concrete $p = 7$ non-tempered $\mathrm{GL}_2$ witness**: at $\alpha = (\sqrt{7}, 7^{-1/2})$,
$W(1, 0) = 8/7$, $W(2, 0) = 57/49$, and $\|W(2, 0)\| = 57/49 > 3/7 = (2 + 1) \cdot 7^{-1}$. -/
private theorem gl2WhittakerValue_p7_nontempered_witness :
    gl2WhittakerValue (Real.sqrt 7 : ℂ) (Real.sqrt 7 : ℂ) ((Real.sqrt 7 : ℂ)⁻¹) 1 0 =
        (8 / 7 : ℂ) ∧
      gl2WhittakerValue (Real.sqrt 7 : ℂ) (Real.sqrt 7 : ℂ) ((Real.sqrt 7 : ℂ)⁻¹) 2 0 =
        (57 / 49 : ℂ) ∧
      (3 / 7 : ℝ) <
        ‖gl2WhittakerValue (Real.sqrt 7 : ℂ) (Real.sqrt 7 : ℂ) ((Real.sqrt 7 : ℂ)⁻¹) 2 0‖ := by
  have h1 := gl2WhittakerValue_steinberg_real_eq_sum (by norm_num : (0 : ℝ) < 7) 1
  have h2 := gl2WhittakerValue_steinberg_real_eq_sum (by norm_num : (0 : ℝ) < 7) 2
  norm_num [Finset.sum_range_succ] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have h2r : (57 / 49 : ℂ) = ((57 / 49 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2, h2r, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 57 / 49)]
  norm_num

/-- **Concrete $p = 7$ $\mathrm{GL}_3$ adjoint witnesses**: at $(2, 1, 0)$ for $p = 7$, the
all-ones tempered parameter achieves $8 / 49$, while $(1, i, -i)$ vanishes. -/
private theorem gl3WhittakerValue_p7_adjoint_witness :
    gl3WhittakerValue (Real.sqrt 7 : ℂ) 1 1 1 2 1 0 = (8 / 49 : ℂ) ∧
      gl3WhittakerValue (Real.sqrt 7 : ℂ) 1 Complex.I (-Complex.I) 2 1 0 = 0 := by
  constructor
  · rw [gl3WhittakerValue_adjoint]
    have hsq : ((Real.sqrt 7 : ℂ) ^ 2) = (7 : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    norm_num
  · rw [gl3WhittakerValue_adjoint]
    simp

/-- **Uniform non-decay at the trivial-representation Satake point**: for every real $q > 0$ and
every $d \in \mathbb{N}$, $\|W_{\mathrm{GL}_2}(\sqrt{q}, \sqrt{q}, q^{-1/2}; d, 0)\| \ge 1$. -/
theorem one_le_norm_gl2WhittakerValue_steinberg_real {q : ℝ} (hq : 0 < q) (d : ℕ) :
    1 ≤
      ‖gl2WhittakerValue (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) ((Real.sqrt q : ℂ)⁻¹) (d : ℤ) 0‖ := by
  rw [gl2WhittakerValue_steinberg_real_eq_sum hq d]
  have hge1 : 1 ≤ ∑ j ∈ Finset.range (d + 1), q ^ (-(j : ℤ)) := by
    have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    simpa using Finset.single_le_sum (f := fun j : ℕ => q ^ (-(j : ℤ)))
      (fun j _ => zpow_nonneg hq.le (-(j : ℤ))) h0
  rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hge1)]
  exact hge1

/-- **Quantitative violation of Ramanujan–Deligne decay at $d = 4$**: for every $q \ge 4$,
$(4 + 1) q^{-4/2} \le 5 / 16 < 1 \le \|W_{\mathrm{GL}_2}(\sqrt{q}, \sqrt{q}, q^{-1/2}; 4, 0)\|$. -/
theorem gl2WhittakerValue_steinberg_violates_ramanujan_at_four {q : ℝ} (hq : 4 ≤ q) :
    (4 + 1 : ℝ) * q ^ (-(4 : ℝ) / 2) ≤ 5 / 16 ∧
      (4 + 1 : ℝ) * q ^ (-(4 : ℝ) / 2) <
        ‖gl2WhittakerValue (Real.sqrt q : ℂ) (Real.sqrt q : ℂ) ((Real.sqrt q : ℂ)⁻¹) 4 0‖ := by
  have hq0 : 0 < q := by linarith
  have hrpow : q ^ (-2 : ℝ) ≤ 1 / 16 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq0.le, Real.rpow_natCast,
      show (1 / 16 : ℝ) = ((4 : ℝ) ^ 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hbound : (4 + 1 : ℝ) * q ^ (-(4 : ℝ) / 2) ≤ 5 / 16 := by
    rw [show (-(4 : ℝ) / 2) = (-2 : ℝ) by norm_num]
    linarith
  have hge1 := one_le_norm_gl2WhittakerValue_steinberg_real hq0 4
  exact ⟨hbound, by linarith⟩

private lemma quadratic_bernoulli_lower {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n + 1 : ℝ) * δ + (n : ℝ) * (n + 1 : ℝ) / 2 * δ ^ 2 ≤ (1 + δ) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have hmul : (1 + (n + 1 : ℝ) * δ + (n : ℝ) * (n + 1 : ℝ) / 2 * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ (n + 2) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (quadratic_bernoulli_lower hδ n) (by linarith)
    have hstep : 1 + ((n + 1 : ℕ) + 1 : ℝ) * δ +
          ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1 : ℝ) / 2 * δ ^ 2 ≤
        (1 + (n + 1 : ℝ) * δ + (n : ℝ) * (n + 1 : ℝ) / 2 * δ ^ 2) * (1 + δ) := by
      push_cast
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) * δ ^ 3 := by positivity
      linarith
    exact hstep.trans hmul

/-- **General $\theta > 0$ sharpness theorem**: for every residue parameter $q > 1$ and every
non-tempered exponent $\theta > 0$, the $\theta$-bounded split Satake pair
$\alpha = (q^\theta, q^{-\theta})$ is not tempered and strictly violates the Ramanujan–Deligne
$(d + 1) q^{-d/2}$ bound at some dominant coweight $(d, 0)$. -/
theorem exists_gl2WhittakerValue_theta_violates_ramanujan {q theta : ℝ} (hq : 1 < q)
    (htheta : 0 < theta) :
    IsThetaBoundedSatake q theta ![((q ^ theta : ℝ) : ℂ), ((q ^ (-theta) : ℝ) : ℂ)] ∧
      ¬ IsTemperedSatake ![((q ^ theta : ℝ) : ℂ), ((q ^ (-theta) : ℝ) : ℂ)] ∧
      ∃ d : ℕ,
        (d + 1 : ℝ) * q ^ (-(d : ℝ) / 2) <
          ‖gl2WhittakerValue (Real.sqrt q : ℂ)
            ((q ^ theta : ℝ) : ℂ) ((q ^ (-theta) : ℝ) : ℂ) (d : ℤ) 0‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hgt1 : 1 < q ^ theta := Real.one_lt_rpow hq htheta
  refine ⟨isThetaBoundedSatake_split_witness hq.le htheta.le, ?_, ?_⟩
  · intro htemp
    have h0 := htemp 0
    change ‖((q ^ theta : ℝ) : ℂ)‖ = 1 at h0
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le theta)] at h0
    linarith
  · set δ : ℝ := q ^ theta - 1
    have hδ : 0 < δ := sub_pos.mpr hgt1
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ ^ 2)
    use n + 1
    set d : ℕ := n + 1
    have hd_grow : (d + 1 : ℝ) < (q ^ theta) ^ d := by
      have hbern := quadratic_bernoulli_lower hδ.le n
      rw [show 1 + δ = q ^ theta by simp [δ]] at hbern
      have hquad : (n + 1 : ℝ) < (n : ℝ) * (n + 1 : ℝ) / 2 * δ ^ 2 := by
        have hn_mul : 2 < (n : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hn
        have _hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        nlinarith
      have hpos_lin : 0 < (n + 1 : ℝ) * δ := by positivity
      push_cast [d]
      linarith
    have hreal_val :
        gl2WhittakerValue (Real.sqrt q : ℂ)
            ((q ^ theta : ℝ) : ℂ) ((q ^ (-theta) : ℝ) : ℂ) (d : ℤ) 0 =
          ((q ^ (-(d : ℝ) / 2) * ∑ k ∈ Finset.range (d + 1),
              (q ^ theta) ^ k * (q ^ (-theta)) ^ (d - k) : ℝ) : ℂ) := by
      rw [gl2WhittakerValue_of_le _ _ _ (Nat.cast_nonneg d)]
      simp only [sub_zero, Int.toNat_natCast, zpow_zero, mul_one]
      have hsqrt : ((Real.sqrt q : ℂ) ^ (-(d : ℤ))) = ((q ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← sqrt_zpow_neg_nat hq0 d]
        norm_cast
      rw [hsqrt]
      norm_cast
    have hsum_ge : (q ^ theta) ^ d ≤
        ∑ k ∈ Finset.range (d + 1), (q ^ theta) ^ k * (q ^ (-theta)) ^ (d - k) := by
      have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
      simpa using Finset.single_le_sum
        (f := fun k : ℕ => (q ^ theta) ^ k * (q ^ (-theta)) ^ (d - k))
        (fun k _ => mul_nonneg (pow_nonneg (Real.rpow_pos_of_pos hq0 theta).le k)
          (pow_nonneg (Real.rpow_pos_of_pos hq0 (-theta)).le (d - k))) hmem
    have hpref_pos : 0 < q ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hq0 _
    have hprod_pos : 0 < q ^ (-(d : ℝ) / 2) *
        ∑ k ∈ Finset.range (d + 1), (q ^ theta) ^ k * (q ^ (-theta)) ^ (d - k) :=
      mul_pos hpref_pos (lt_of_lt_of_le (pow_pos (Real.rpow_pos_of_pos hq0 theta) d) hsum_ge)
    rw [hreal_val, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le]
    calc
      (d + 1 : ℝ) * q ^ (-(d : ℝ) / 2)
        < (q ^ theta) ^ d * q ^ (-(d : ℝ) / 2) := mul_lt_mul_of_pos_right hd_grow hpref_pos
      _ = q ^ (-(d : ℝ) / 2) * (q ^ theta) ^ d := mul_comm _ _
      _ ≤ q ^ (-(d : ℝ) / 2) *
            ∑ k ∈ Finset.range (d + 1), (q ^ theta) ^ k * (q ^ (-theta)) ^ (d - k) :=
          mul_le_mul_of_nonneg_left hsum_ge hpref_pos.le

end PaperLib.Automorphic.ExplicitRankSpecializations
