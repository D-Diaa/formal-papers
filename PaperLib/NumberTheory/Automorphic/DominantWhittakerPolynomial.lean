/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.NumberTheory.Automorphic.PadicIwasawaCoweight
public import PaperLib.NumberTheory.Automorphic.SphericalWhittakerSupport
public import PaperLib.NumberTheory.Automorphic.RankTwoJacquet
public import PaperLib.NumberTheory.Automorphic.WeylBialternantSum
public import PaperLib.NumberTheory.Automorphic.DemazureWhittakerOperator
public import PaperLib.NumberTheory.Automorphic.ShintaniPieriRecurrence
public import PaperLib.NumberTheory.Automorphic.ContragredientWhittakerDual

@[expose] public section

/-!
# The Shintani–Casselman–Shalika Formula for Spherical Whittaker Functions

This module synthesizes the group-level non-Archimedean Iwasawa theory, unipotent Mackey
support, Weyl rational bialternant sum, Demazure–Lusztig–Whittaker operators, Shintani's
minuscule Hecke–Pieri uniqueness theorem, the rank-2 Haar-measure Jacquet Whittaker integral,
and Cartan–Weyl contragredient duality into the canonical spherical Whittaker function
`sphericalWhittakerGL` on $\mathrm{GL}_n(K)$.

## Main Definitions

* `Automorphic.DominantWhittaker.dominantCharacterEval`: extension of the algebraic
  $\mathrm{GL}_n$ Laurent Schur character $\chi_\mu(\alpha)$ by zero outside the dominant cone
  `Antitone μ`.
* `Automorphic.DominantWhittaker.coweightWhittakerVal`: half-modulus-weighted torus Whittaker
  value $\delta_{B_n}^{1/2}(\mu)\,\widetilde{\chi}_\mu(\alpha)$ on $\mathbb{Z}^n$.
* `Automorphic.DominantWhittaker.effectiveWhittakerVal`: polynomial-cutoff Whittaker value
  $\delta_{B_n}^{1/2}(\mu)\,s_\mu^{\mathrm{tot}}(\beta)$ supported on effective dominant
  coweights $\mu_0 \ge \dots \ge \mu_{n-1} \ge 0$.
* `Automorphic.DominantWhittaker.sphericalWhittakerGL`: the canonical normalized unramified
  spherical Whittaker function $W_\alpha^0 : \mathrm{GL}_n(K) \to R$ constructed globally via
  refined Iwasawa factorization $G_n = N_n(K) A_\varpi K_0$.

## Main Theorems

* `Automorphic.DominantWhittaker.genericUnipotentChar_eq_of_coweightDiag_mul_eq`: Mackey
  double-coset compatibility proving $W_\alpha^0$ is well-defined independent of the choice of
  Iwasawa factorization on $N_n(K) \varpi^\mu \mathrm{GL}_n(\mathcal{O}_K)$.
* `Automorphic.DominantWhittaker.isSphericalWhittaker_sphericalWhittakerGL` and
  `Automorphic.DominantWhittaker.eq_sphericalWhittakerGL_of_coweightDiag`: membership of
  $W_\alpha^0$ in the spherical Whittaker submodule, normalization $W_\alpha^0(1) = 1$, explicit
  Casselman–Shalika torus formula, and global uniqueness on $\mathrm{GL}_n(K)$.
* `Automorphic.DominantWhittaker.sphericalWhittakerGL_mul_bottomRowSchwartz_eq_schur` and
  `Automorphic.DominantWhittaker.sphericalWhittakerGL_mirabolicEmbed_natCast`: effective
  polynomial Schur formulas under bottom-row Schwartz cutoff and mirabolic restriction.
* Five-way unification with `WeylBialternant`, `DemazureWhittaker`, `ShintaniPieri`,
  `RankTwoJacquet`, and `ContragredientDual`, together with sharpness counterexamples and
  explicit $\mathbb{Q}_p$ witnesses.

## References

* [W. Casselman and J. Shalika, *The unramified principal series of p-adic groups II:
  The Whittaker function*, Compos. Math. 41 (1980), 207–231]
* [T. Shintani, *On an explicit formula for class-1 Whittaker functions on $\mathrm{GL}_n$
  over $\mathfrak{P}$-adic fields*, Proc. Japan Acad. 52 (1976), 180–182]
* [H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin-Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464]
-/

namespace Automorphic.DominantWhittaker

open scoped BigOperators ValuativeRel MatrixGroups
open MvPolynomial MeasureTheory

/-! ### 1. Dominant Laurent Schur Character Extension and Torus Whittaker Values -/

section TorusCharacters

/-- Extension $\widetilde{\chi}_\mu(\alpha)$ of the algebraic $\mathrm{GL}_n$ Laurent Schur
character to all integer coweights $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$, equal to
`WeylBialternant.laurentSchurEval ⟨μ, h⟩ α` when `h : Antitone μ` and `0` otherwise
(`\label{def:dw-dominant-char-eval}`). -/
noncomputable def dominantCharacterEval {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (μ : Fin n → ℤ) : R :=
  if h : Antitone μ then WeylBialternant.laurentSchurEval ⟨μ, h⟩ α else 0

/-- Half-modulus-weighted spherical Whittaker torus value
$W_{\mathrm{tor}}(q^{1/2}, \alpha; \mu) = \delta_{B_n}^{1/2}(\mu)\,\widetilde{\chi}_\mu(\alpha)$
(`\label{def:dw-dominant-char-eval}`). -/
noncomputable def coweightWhittakerVal {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin n → Rˣ) (μ : Fin n → ℤ) : R :=
  (PadicIwasawa.borelHalfModulus qSqrt μ : R) * dominantCharacterEval α μ

/-- Effective polynomial Whittaker torus value
$W_{\mathrm{eff}}(q^{1/2}, \beta; \mu) = \delta_{B_n}^{1/2}(\mu)\,s_\mu^{\mathrm{tot}}(\beta)$,
supported on dominant nonnegative coweights $\mu_0 \ge \dots \ge \mu_{n-1} \ge 0$
(`\label{def:dw-dominant-char-eval}`). -/
noncomputable def effectiveWhittakerVal {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (β : Fin n → R) (μ : Fin n → ℤ) : R :=
  (PadicIwasawa.borelHalfModulus qSqrt μ : R) * WeylBialternant.totalSchurOnInt μ β

/-- On a dominant coweight `Antitone μ`, `dominantCharacterEval` evaluates
`WeylBialternant.laurentSchurEval` (`\label{lem:dw-dominant-char-props}`). -/
theorem dominantCharacterEval_of_antitone {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    dominantCharacterEval α μ = WeylBialternant.laurentSchurEval ⟨μ, hμ⟩ α :=
  dite_eq_left hμ

/-- Outside the dominant chamber, `dominantCharacterEval` vanishes identically
(`\label{lem:dw-dominant-char-props}`). -/
@[simp]
theorem dominantCharacterEval_of_not_antitone {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) {μ : Fin n → ℤ} (hμ : ¬ Antitone μ) :
    dominantCharacterEval α μ = 0 :=
  dite_eq_right hμ

/-- Compatibility of `dominantCharacterEval` with `ShintaniPieri.schurWhittaker` on
$\mathbb{N}^n$. -/
theorem dominantCharacterEval_natCast {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (l : Fin n → ℕ) :
    dominantCharacterEval α (fun i => (l i : ℤ)) =
      ShintaniPieri.schurWhittaker (fun i => (α i : R)) l := by
  by_cases hl : Antitone l
  · have hlz : Antitone (fun i : Fin n => (l i : ℤ)) := fun _ _ hij => Int.ofNat_le.mpr (hl hij)
    rw [dominantCharacterEval_of_antitone α hlz,
      WeylBialternant.laurentSchurEval_natCast_eq_dominantSchurEval l hl α,
      WeylBialternant.dominantSchurEval_def, ShintaniPieri.schurWhittaker_of_antitone _ hl]
  · have hnz : ¬ Antitone (fun i : Fin n => (l i : ℤ)) :=
      fun hz => hl fun _ _ hij => Int.ofNat_le.mp (hz hij)
    rw [dominantCharacterEval_of_not_antitone α hnz,
      ShintaniPieri.schurWhittaker_of_not_antitone _ hl]

/-- On every `l : TauCeti.DominantWeight n`, `dominantCharacterEval` agrees with
`ContragredientDual.dualLaurentSchurEval` (`\label{lem:dw-dominant-char-props}`). -/
theorem dominantCharacterEval_eq_dualLaurentSchurEval {R : Type*} [CommRing R] {n : ℕ}
    (l : TauCeti.DominantWeight n) (α : Fin n → Rˣ) :
    dominantCharacterEval α l.1 = ContragredientDual.dualLaurentSchurEval l α := by
  rw [dominantCharacterEval_of_antitone α l.2, WeylBialternant.laurentSchurEval_def,
    ContragredientDual.dualLaurentSchurEval_def]

/-- Normalization `dominantCharacterEval α 0 = 1` (`\label{lem:dw-dominant-char-props}`). -/
@[simp]
theorem dominantCharacterEval_zero {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → Rˣ) :
    dominantCharacterEval α (0 : Fin n → ℤ) = 1 := by
  have h0 : (0 : Fin n → ℤ) = fun i => ((0 : Fin n → ℕ) i : ℤ) := rfl
  rw [h0, dominantCharacterEval_natCast, ShintaniPieri.schurWhittaker_zero]

/-- Weyl-group (`Equiv.Perm (Fin n)`) invariance of `dominantCharacterEval` in the Satake
parameters (`\label{lem:dw-dominant-char-props}`). -/
theorem dominantCharacterEval_comp_perm {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    dominantCharacterEval (α ∘ w) μ = dominantCharacterEval α μ := by
  by_cases hμ : Antitone μ
  · rw [dominantCharacterEval_of_antitone _ hμ, dominantCharacterEval_of_antitone _ hμ,
      WeylBialternant.laurentSchurEval_comp_perm]
  · simp [hμ]

/-- Central shift equivariance of `dominantCharacterEval` under $\mu \mapsto \mu + (m, \dots, m)$
(`\label{lem:dw-dominant-char-props}`). -/
theorem dominantCharacterEval_add_const {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (μ : Fin n → ℤ) (m : ℤ) :
    dominantCharacterEval α (fun i => μ i + m) =
      (((∏ i, α i) ^ m : Rˣ) : R) * dominantCharacterEval α μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hμ0 : (fun i : Fin 0 => μ i + m) = 0 := Subsingleton.elim _ _
    have hμ1 : μ = 0 := Subsingleton.elim _ _
    rw [hμ0, hμ1, dominantCharacterEval_zero]
    simp
  · by_cases hμ : Antitone μ
    · have hμm : Antitone (fun i : Fin n => μ i + m) := fun i j hij => by
        have hle := hμ hij
        dsimp only
        omega
      rw [dominantCharacterEval_of_antitone α hμm, dominantCharacterEval_of_antitone α hμ]
      exact WeylBialternant.laurentSchurEval_shift hn ⟨μ, hμ⟩ m α
    · have hμm : ¬ Antitone (fun i : Fin n => μ i + m) :=
        fun hm => hμ fun i j hij => le_of_add_le_add_right (hm hij)
      rw [dominantCharacterEval_of_not_antitone α hμm,
        dominantCharacterEval_of_not_antitone α hμ, mul_zero]

/-- `dominantCharacterEval α` solves Shintani's Laurent Hecke–Pieri system on $\mathbb{Z}^n$
(`\label{thm:dw-five-way-unification}`). -/
theorem isLaurentPieriSol_dominantCharacterEval {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) :
    ShintaniPieri.IsLaurentPieriSol α (dominantCharacterEval α) := by
  rw [ShintaniPieri.isLaurentPieriSol_iff]
  refine ⟨fun l hl => dominantCharacterEval_of_not_antitone α hl,
    dominantCharacterEval_zero α, ?_⟩
  intro k hk1 hkn l hl
  let d : TauCeti.DominantWeight n := ⟨l, hl⟩
  let p : Fin n → ℕ := fun i => d.detShiftShape.rowLen i
  have hp : Antitone p := fun _ _ hij => d.detShiftShape.rowLen_anti _ _ hij
  have hl_eq : l = fun i : Fin n => (p i : ℤ) + d.detShift :=
    funext fun i => (TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift d i).symm
  have hterm : ∀ ε : Fin n → ℕ,
      dominantCharacterEval α (fun i => l i + (ε i : ℤ)) =
        (((∏ i, α i) ^ d.detShift : Rˣ) : R) *
          ShintaniPieri.schurWhittaker (fun i => (α i : R)) (p + ε) := fun ε => by
    have hfun : (fun i : Fin n => l i + (ε i : ℤ)) =
        fun i => (((p + ε) i : ℕ) : ℤ) + d.detShift :=
      funext fun i => by
        rw [hl_eq]
        simp only [Pi.add_apply, Nat.cast_add]
        ring
    rw [hfun, dominantCharacterEval_add_const, dominantCharacterEval_natCast]
  have hpieri := ((ShintaniPieri.isShintaniPieriSol_iff _ _).mp
    (ShintaniPieri.isShintaniPieriSol_schurWhittaker (fun i => (α i : R)))).2.2 k hk1 hkn p hp
  have hl_val : dominantCharacterEval α l =
      (((∏ i, α i) ^ d.detShift : Rˣ) : R) *
        ShintaniPieri.schurWhittaker (fun i => (α i : R)) p := by
    conv_lhs => rw [hl_eq]
    rw [dominantCharacterEval_add_const, dominantCharacterEval_natCast]
  calc
    MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
        dominantCharacterEval α l
        = (((∏ i, α i) ^ d.detShift : Rˣ) : R) *
            (MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
              ShintaniPieri.schurWhittaker (fun i => (α i : R)) p) := by
          rw [hl_val]
          ring
    _ = (((∏ i, α i) ^ d.detShift : Rˣ) : R) *
          ∑ ε ∈ ShintaniPieri.minusculeVectors n k,
            ShintaniPieri.schurWhittaker (fun i => (α i : R)) (p + ε) := by rw [hpieri]
    _ = ∑ ε ∈ ShintaniPieri.minusculeVectors n k,
          dominantCharacterEval α (fun i => l i + (ε i : ℤ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ε _ => (hterm ε).symm

/-- Pointwise agreement of `dominantCharacterEval` with `ShintaniPieri.shintaniLaurentEval`
across all integer coweights $\mu \in \mathbb{Z}^n$, deduced from Shintani's Laurent Pieri
uniqueness theorem (`\label{lem:dw-dominant-char-props}`). -/
theorem dominantCharacterEval_eq_shintaniLaurentEval {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) (μ : Fin n → ℤ) :
    dominantCharacterEval α μ = ShintaniPieri.shintaniLaurentEval α μ :=
  ShintaniPieri.eq_shintaniLaurentEval_of_isLaurentPieriSol
    (isLaurentPieriSol_dominantCharacterEval α) μ

/-- Normalization `coweightWhittakerVal qSqrt α 0 = 1` (`\label{lem:dw-dominant-char-props}`). -/
@[simp]
theorem coweightWhittakerVal_zero {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin n → Rˣ) :
    coweightWhittakerVal qSqrt α (0 : Fin n → ℤ) = 1 := by
  simp [coweightWhittakerVal]

/-- Non-dominant vanishing of `coweightWhittakerVal` (`\label{lem:dw-dominant-char-props}`). -/
@[simp]
theorem coweightWhittakerVal_of_not_antitone {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {μ : Fin n → ℤ} (hμ : ¬ Antitone μ) :
    coweightWhittakerVal qSqrt α μ = 0 := by
  simp [coweightWhittakerVal, hμ]

/-- Central shift equivariance of `coweightWhittakerVal`: because $2\rho$ has trace zero,
$\delta_{B_n}^{1/2}(\mu + m\mathbf{1}) = \delta_{B_n}^{1/2}(\mu)$. -/
theorem coweightWhittakerVal_add_const {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin n → Rˣ) (μ : Fin n → ℤ) (m : ℤ) :
    coweightWhittakerVal qSqrt α (fun i => μ i + m) =
      (((∏ i, α i) ^ m : Rˣ) : R) * coweightWhittakerVal qSqrt α μ := by
  have hmod : PadicIwasawa.borelHalfModulus qSqrt (fun i => μ i + m) =
      PadicIwasawa.borelHalfModulus qSqrt μ := by
    have hsplit : (fun i : Fin n => μ i + m) = μ + fun _ : Fin n => m := rfl
    rw [hsplit, PadicIwasawa.borelHalfModulus_add, PadicIwasawa.borelHalfModulus_const, mul_one]
  rw [coweightWhittakerVal, coweightWhittakerVal, hmod, dominantCharacterEval_add_const]
  ring

/-- On dominant nonnegative coweights `l : Fin n → ℕ`, `coweightWhittakerVal` evaluates the
classical Schur polynomial $s_l(\alpha)$ times $\delta_{B_n}^{1/2}(l)$
(`\label{lem:dw-dominant-char-props}`). -/
theorem coweightWhittakerVal_natCast {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (α : Fin n → Rˣ) (l : Fin n → ℕ) (hl : Antitone l) :
    coweightWhittakerVal qSqrt α (fun i => (l i : ℤ)) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
        MvPolynomial.eval (fun i => (α i : R))
          (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) := by
  have hlz : Antitone (fun i : Fin n => (l i : ℤ)) := fun _ _ hij => Int.ofNat_le.mpr (hl hij)
  rw [coweightWhittakerVal, dominantCharacterEval_of_antitone α hlz,
    WeylBialternant.laurentSchurEval_natCast_eq_dominantSchurEval l hl α,
    WeylBialternant.dominantSchurEval_def]

/-- Normalization `effectiveWhittakerVal qSqrt β 0 = 1`. -/
@[simp]
theorem effectiveWhittakerVal_zero {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (β : Fin n → R) :
    effectiveWhittakerVal qSqrt β (0 : Fin n → ℤ) = 1 := by
  have h0 : (0 : Fin n → ℤ) = fun i => ((0 : Fin n → ℕ) i : ℤ) := rfl
  rw [effectiveWhittakerVal, PadicIwasawa.borelHalfModulus_zero, Units.val_one, one_mul, h0,
    WeylBialternant.totalSchurOnInt_natCast 0 antitone_const β,
    WeylBialternant.dominantSchurEval_zero]

/-- On dominant nonnegative coweights `l : Fin n → ℕ`, `effectiveWhittakerVal` agrees with
`coweightWhittakerVal` for invertible parameters. -/
theorem effectiveWhittakerVal_natCast {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (β : Fin n → R) (l : Fin n → ℕ) (hl : Antitone l) :
    effectiveWhittakerVal qSqrt β (fun i => (l i : ℤ)) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
        MvPolynomial.eval β
          (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) := by
  rw [effectiveWhittakerVal, WeylBialternant.totalSchurOnInt_natCast l hl β,
    WeylBialternant.dominantSchurEval_def]

end TorusCharacters

/-! ### 2. Subgroup Alignment and Mackey Double-Coset Compatibility on $\mathrm{GL}_n(K)$ -/

section MackeyCompatibility

/-- Membership equivalence between `PadicIwasawa.upperUnipotentGL` and
`WhittakerSupport.upperUnipotentSubgroup` (`\label{lem:dw-mackey-well-defined}`). -/
theorem mem_whittakerUnipotent_iff {K : Type*} [CommRing K] {n : ℕ} {g : GL (Fin n) K} :
    g ∈ PadicIwasawa.upperUnipotentGL K n ↔ g ∈ WhittakerSupport.upperUnipotentSubgroup K n := by
  rw [PadicIwasawa.mem_upperUnipotentGL_iff, WhittakerSupport.mem_upperUnipotentSubgroup_iff,
    Matrix.isUpperUnitriangular_def]
  rfl

/-- Equality of the integral compact open subgroups `PadicIwasawa.integralGL K n` and
`WhittakerSupport.integralGL K n` (`\label{lem:dw-mackey-well-defined}`). -/
theorem whittakerIntegralGL_eq (K : Type*) [Field K] [ValuativeRel K] (n : ℕ) :
    PadicIwasawa.integralGL K n = WhittakerSupport.integralGL K n := by
  ext g
  exact PadicIwasawa.mem_integralGL_iff_exists

/-- Compatibility of `PadicIwasawa.coweightDiag` with `WhittakerSupport.diagTorus`
(`\label{lem:dw-mackey-well-defined}`). -/
theorem coweightDiag_eq_whittakerDiagTorus {K : Type*} [CommRing K] {n : ℕ}
    (ϖ : Kˣ) (μ : Fin n → ℤ) :
    PadicIwasawa.coweightDiag ϖ μ = WhittakerSupport.diagTorus (fun i => ϖ ^ (μ i)) := by
  apply Units.ext
  ext i j
  simp [PadicIwasawa.coweightDiag_apply, WhittakerSupport.diagTorus_apply]

/-- Equality of `PadicIwasawa.borelHalfModulus` with `ShintaniPieri.modularHalfDensity`. -/
theorem coe_borelHalfModulus_eq_modularHalfDensity {R : Type*} [CommRing R] {n : ℕ}
    (qSqrt : Rˣ) (μ : Fin n → ℤ) :
    (PadicIwasawa.borelHalfModulus qSqrt μ : R) = ShintaniPieri.modularHalfDensity qSqrt μ :=
  rfl

private theorem coweightDiag_inv_mul_mul_apply {K : Type*} [CommRing K] {n : ℕ}
    (ϖ : Kˣ) (μ : Fin n → ℤ) (u : GL (Fin n) K) (r s : Fin n) :
    ((((PadicIwasawa.coweightDiag ϖ μ)⁻¹ * u * PadicIwasawa.coweightDiag ϖ μ : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) r s) =
      ((ϖ ^ (-μ r) : Kˣ) : K) * (u : Matrix (Fin n) (Fin n) K) r s * ((ϖ ^ (μ s) : Kˣ) : K) := by
  rw [← PadicIwasawa.coweightDiag_neg, Units.val_mul, Units.val_mul, Matrix.mul_apply,
    Finset.sum_eq_single s]
  · rw [PadicIwasawa.coweightDiag_apply, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [PadicIwasawa.coweightDiag_apply, ite_eq_left rfl, Pi.neg_apply]
    · intro l _ hlr
      rw [PadicIwasawa.coweightDiag_apply, ite_eq_right (Ne.symm hlr), zero_mul]
    · exact fun hm => False.elim (hm (Finset.mem_univ r))
  · intro l _ hls
    rw [PadicIwasawa.coweightDiag_apply, ite_eq_right hls, mul_zero]
  · exact fun hm => False.elim (hm (Finset.mem_univ s))

/-- **Mackey Double-Coset Compatibility Lemma**: if $u_1 \varpi^\mu k_1 = u_2 \varpi^\mu k_2$ with
$u_1, u_2 \in N_n(K)$ and $k_1, k_2 \in \mathrm{GL}_n(\mathcal{O}_K)$, and if $\psi$ vanishes on
$\mathcal{O}_K$, then on dominant $\mu$ one has $\psi_N(u_1) = \psi_N(u_2)$, and for ALL
$\mu \in \mathbb{Z}^n$ one has
$\psi_N(u_1)\,W_{\mathrm{tor}}(q^{1/2}, \alpha; \mu) =
  \psi_N(u_2)\,W_{\mathrm{tor}}(q^{1/2}, \alpha; \mu)$
(`\label{lem:dw-mackey-well-defined}`). -/
theorem genericUnipotentChar_eq_of_coweightDiag_mul_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ)
    {u₁ u₂ : WhittakerSupport.upperUnipotentSubgroup K n} {k₁ k₂ : GL (Fin n) K}
    (hk₁ : k₁ ∈ WhittakerSupport.integralGL K n) (hk₂ : k₂ ∈ WhittakerSupport.integralGL K n)
    {μ : Fin n → ℤ}
    (heq : u₁.1 * PadicIwasawa.coweightDiag ϖ μ * k₁ =
      u₂.1 * PadicIwasawa.coweightDiag ϖ μ * k₂) :
    (WhittakerSupport.genericUnipotentChar ψ u₁ : R) * coweightWhittakerVal qSqrt α μ =
      (WhittakerSupport.genericUnipotentChar ψ u₂ : R) * coweightWhittakerVal qSqrt α μ := by
  by_cases hanti : Antitone μ
  · set u : WhittakerSupport.upperUnipotentSubgroup K n := u₂⁻¹ * u₁
    set a : GL (Fin n) K := PadicIwasawa.coweightDiag ϖ μ
    have hconj : a⁻¹ * u.1 * a = k₂ * k₁⁻¹ := by
      change a⁻¹ * (u₂.1⁻¹ * u₁.1) * a = k₂ * k₁⁻¹
      calc
        a⁻¹ * (u₂.1⁻¹ * u₁.1) * a
            = a⁻¹ * u₂.1⁻¹ * (u₁.1 * a * k₁) * k₁⁻¹ := by group
        _ = a⁻¹ * u₂.1⁻¹ * (u₂.1 * a * k₂) * k₁⁻¹ := by rw [heq]
        _ = k₂ * k₁⁻¹ := by group
    have hconj_mem : a⁻¹ * u.1 * a ∈ WhittakerSupport.integralGL K n := by
      rw [hconj]
      exact Subgroup.mul_mem _ hk₂ (Subgroup.inv_mem _ hk₁)
    have hchar_u : WhittakerSupport.genericUnipotentChar ψ u = 1 := by
      rw [WhittakerSupport.genericUnipotentChar_apply]
      apply Finset.prod_eq_one
      intro i _
      set r := WhittakerSupport.superdiagRow i
      set s := WhittakerSupport.superdiagCol i
      have hrs : r < s := WhittakerSupport.superdiagRow_lt_superdiagCol i
      have hle_μ : μ s ≤ μ r := hanti hrs.le
      have hent : (((a⁻¹ * u.1 * a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s) ∈ 𝒪[K] :=
        (WhittakerSupport.mem_integralGL_iff_entries.mp hconj_mem).1 r s
      rw [coweightDiag_inv_mul_mul_apply] at hent
      have hpow_int : ((ϖ ^ (μ r - μ s) : Kˣ) : K) ∈ 𝒪[K] := by
        rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
          TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
          toAdd_ofAdd]
        omega
      have hprod_int : ((ϖ ^ (μ r - μ s) : Kˣ) : K) *
          (((ϖ ^ (-μ r) : Kˣ) : K) * ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s *
            ((ϖ ^ (μ s) : Kˣ) : K)) ∈ 𝒪[K] :=
        𝒪[K].mul_mem hpow_int hent
      have hcancel : ((ϖ ^ (μ r - μ s) : Kˣ) : K) *
          (((ϖ ^ (-μ r) : Kˣ) : K) * ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s *
            ((ϖ ^ (μ s) : Kˣ) : K)) =
          ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s := by
        have hunit : ϖ ^ (μ r - μ s) * ϖ ^ (-μ r) * ϖ ^ (μ s) = 1 := by
          rw [← zpow_add, ← zpow_add]
          have hexp : μ r - μ s + -μ r + μ s = 0 := by omega
          rw [hexp, zpow_zero]
        have hval := congrArg (Units.val : Kˣ → K) hunit
        simp only [Units.val_mul, Units.val_one] at hval
        calc
          ((ϖ ^ (μ r - μ s) : Kˣ) : K) *
              (((ϖ ^ (-μ r) : Kˣ) : K) *
                ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s *
                ((ϖ ^ (μ s) : Kˣ) : K))
              = (((ϖ ^ (μ r - μ s) : Kˣ) : K) * ((ϖ ^ (-μ r) : Kˣ) : K) *
                  ((ϖ ^ (μ s) : Kˣ) : K)) *
                  ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s := by ring
          _ = 1 * ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s := by rw [hval]
          _ = ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s := one_mul _
      rw [hcancel] at hprod_int
      exact hψ _ hprod_int
    have hu₁_eq : u₁ = u₂ * u := Subtype.ext (mul_inv_cancel_left u₂.1 u₁.1).symm
    have hchar_eq : WhittakerSupport.genericUnipotentChar ψ u₁ =
        WhittakerSupport.genericUnipotentChar ψ u₂ := by
      rw [hu₁_eq, map_mul, hchar_u, mul_one]
    rw [hchar_eq]
  · simp [hanti]

end MackeyCompatibility

/-! ### 3. The Canonical Spherical Whittaker Function on $\mathrm{GL}_n(K)$ -/

section SphericalWhittakerGroup

/-- **Canonical Normalized Unramified Spherical Whittaker Function**
$W_\alpha^0 : \mathrm{GL}_n(K) \to R$ constructed globally via refined Iwasawa factorization
$g = u \cdot \varpi^{\lambda_K(g)} \cdot k$ (`\label{def:dw-spherical-whittaker-gl}`). -/
noncomputable def sphericalWhittakerGL {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    (ϖ : Kˣ) (ψ : Multiplicative K →* Rˣ) (qSqrt : Rˣ) (α : Fin n → Rˣ)
    (g : GL (Fin n) K) : R :=
  @dite R
    (∃ u : WhittakerSupport.upperUnipotentSubgroup K n,
      ∃ k ∈ WhittakerSupport.integralGL K n,
        g = u.1 * PadicIwasawa.coweightDiag ϖ (PadicIwasawa.iwasawaCoweight K g) * k)
    (Classical.propDecidable _)
    (fun h =>
      (WhittakerSupport.genericUnipotentChar ψ h.choose : R) *
        coweightWhittakerVal qSqrt α (PadicIwasawa.iwasawaCoweight K g))
    (fun _ => 0)

private theorem exists_whittaker_iwasawa {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) (g : GL (Fin n) K) :
    ∃ u : WhittakerSupport.upperUnipotentSubgroup K n,
      ∃ k ∈ WhittakerSupport.integralGL K n,
        g = u.1 * PadicIwasawa.coweightDiag ϖ (PadicIwasawa.iwasawaCoweight K g) * k := by
  obtain ⟨u₀, hu₀, k₀, hk₀, hg⟩ :=
    PadicIwasawa.exists_mem_upperUnipotent_coweightDiag_mem_integralGL hϖ g
  refine ⟨⟨u₀, mem_whittakerUnipotent_iff.mp hu₀⟩, k₀, ?_, hg⟩
  rwa [← whittakerIntegralGL_eq K n]

/-- **Iwasawa Evaluation Formula for `sphericalWhittakerGL`**: on *any* factorization
$g = u \cdot \varpi^\mu \cdot k$ with $u \in N_n(K)$ and $k \in \mathrm{GL}_n(\mathcal{O}_K)$,
$W_\alpha^0(g) = \psi_N(u)\,W_{\mathrm{tor}}(q^{1/2}, \alpha; \mu)$
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_eq_of_iwasawa {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {g : GL (Fin n) K}
    (u : WhittakerSupport.upperUnipotentSubgroup K n) {k : GL (Fin n) K}
    (hk : k ∈ WhittakerSupport.integralGL K n) {μ : Fin n → ℤ}
    (hg : g = u.1 * PadicIwasawa.coweightDiag ϖ μ * k) :
    sphericalWhittakerGL ϖ ψ qSqrt α g =
      (WhittakerSupport.genericUnipotentChar ψ u : R) * coweightWhittakerVal qSqrt α μ := by
  have hk_pi : k ∈ PadicIwasawa.integralGL K n := (whittakerIntegralGL_eq K n).symm ▸ hk
  have hu_pi : u.1 ∈ PadicIwasawa.upperUnipotentGL K n := mem_whittakerUnipotent_iff.mpr u.2
  have hμ_eq : PadicIwasawa.iwasawaCoweight K g = μ := by
    rw [hg, PadicIwasawa.iwasawaCoweight_mul_integralGL _ hk_pi,
      PadicIwasawa.iwasawaCoweight_upperUnipotent_mul hu_pi,
      PadicIwasawa.iwasawaCoweight_coweightDiag hϖ μ]
  have hex : ∃ u' : WhittakerSupport.upperUnipotentSubgroup K n,
      ∃ k' ∈ WhittakerSupport.integralGL K n,
        g = u'.1 * PadicIwasawa.coweightDiag ϖ (PadicIwasawa.iwasawaCoweight K g) * k' :=
    exists_whittaker_iwasawa hϖ g
  rw [sphericalWhittakerGL, dite_eq_left hex]
  obtain ⟨k', hk', hg'⟩ := hex.choose_spec
  have hg'' : g = hex.choose.1 * PadicIwasawa.coweightDiag ϖ μ * k' :=
    hg'.trans (congrArg (fun ν => hex.choose.1 * PadicIwasawa.coweightDiag ϖ ν * k') hμ_eq)
  have hgoal := genericUnipotentChar_eq_of_coweightDiag_mul_eq hϖ hψ qSqrt α hk' hk
    (hg''.symm.trans hg)
  exact (congrArg (fun ν => (WhittakerSupport.genericUnipotentChar ψ hex.choose : R) *
    coweightWhittakerVal qSqrt α ν) hμ_eq).trans hgoal

/-- **`sphericalWhittakerGL` is a genuine spherical Whittaker function** on $\mathrm{GL}_n(K)$:
left $(N_n(K), \psi_N)$-equivariant and right $\mathrm{GL}_n(\mathcal{O}_K)$-invariant
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem isSphericalWhittaker_sphericalWhittakerGL {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) :
    WhittakerSupport.IsSphericalWhittaker ψ (sphericalWhittakerGL ϖ ψ qSqrt α) := by
  refine ⟨fun u g => ?_, fun g k hk => ?_⟩
  · obtain ⟨u₀, k₀, hk₀, hg₀⟩ := exists_whittaker_iwasawa hϖ g
    have hug : u.1 * g = (u * u₀).1 *
        PadicIwasawa.coweightDiag ϖ (PadicIwasawa.iwasawaCoweight K g) * k₀ := by
      change u.1 * g = (u.1 * u₀.1) * _ * k₀
      conv_lhs => rw [hg₀]
      group
    rw [sphericalWhittakerGL_eq_of_iwasawa hϖ hψ qSqrt α (u * u₀) hk₀ hug,
      sphericalWhittakerGL_eq_of_iwasawa hϖ hψ qSqrt α u₀ hk₀ hg₀, map_mul, Units.val_mul,
      mul_assoc]
  · obtain ⟨u₀, k₀, hk₀, hg₀⟩ := exists_whittaker_iwasawa hϖ g
    have hgk : g * k = u₀.1 *
        PadicIwasawa.coweightDiag ϖ (PadicIwasawa.iwasawaCoweight K g) * (k₀ * k) := by
      conv_lhs => rw [hg₀]
      group
    rw [sphericalWhittakerGL_eq_of_iwasawa hϖ hψ qSqrt α u₀ (Subgroup.mul_mem _ hk₀ hk) hgk,
      sphericalWhittakerGL_eq_of_iwasawa hϖ hψ qSqrt α u₀ hk₀ hg₀]

/-- `sphericalWhittakerGL` belongs to `WhittakerSupport.sphericalWhittakerSubmodule`
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_mem_submodule {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) :
    sphericalWhittakerGL ϖ ψ qSqrt α ∈
      WhittakerSupport.sphericalWhittakerSubmodule K n R ψ :=
  isSphericalWhittaker_sphericalWhittakerGL hϖ hψ qSqrt α

/-- **Torus Evaluation of `sphericalWhittakerGL`**: on every coweight torus element $\varpi^\mu$,
$W_\alpha^0(\varpi^\mu) = W_{\mathrm{tor}}(q^{1/2}, \alpha; \mu)$
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_coweightDiag {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) (μ : Fin n → ℤ) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ μ) =
      coweightWhittakerVal qSqrt α μ := by
  have hfac : PadicIwasawa.coweightDiag ϖ μ =
      (1 : WhittakerSupport.upperUnipotentSubgroup K n).1 *
        PadicIwasawa.coweightDiag ϖ μ * 1 := by
    simp
  rw [sphericalWhittakerGL_eq_of_iwasawa hϖ hψ qSqrt α 1 (Subgroup.one_mem _) hfac, map_one,
    Units.val_one, one_mul]

/-- **Normalization $W_\alpha^0(1) = 1$** (`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) :
    sphericalWhittakerGL ϖ ψ qSqrt α (1 : GL (Fin n) K) = 1 := by
  rw [← PadicIwasawa.coweightDiag_zero ϖ, sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α 0,
    coweightWhittakerVal_zero]

/-- **Casselman–Shalika Dominant Torus Formula**: on any dominant coweight `Antitone μ`,
$W_\alpha^0(\varpi^\mu) = \delta_{B_n}^{1/2}(\mu)\,\chi_\mu(\alpha)$
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_coweightDiag_of_antitone {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ μ) =
      (PadicIwasawa.borelHalfModulus qSqrt μ : R) *
        WeylBialternant.laurentSchurEval ⟨μ, hμ⟩ α := by
  rw [sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α μ, coweightWhittakerVal,
    dominantCharacterEval_of_antitone α hμ]

/-- **Casselman–Shalika Non-Dominant Torus Vanishing**: outside the dominant chamber,
$W_\alpha^0(\varpi^\mu) = 0$ (`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_coweightDiag_of_not_antitone {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {μ : Fin n → ℤ} (hμ : ¬ Antitone μ) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ μ) = 0 := by
  rw [sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α μ,
    coweightWhittakerVal_of_not_antitone qSqrt α hμ]

/-- **Casselman–Shalika Schur Polynomial Formula**: for every dominant
$l : \mathrm{Fin}\,n \to \mathbb{N}$,
$W_\alpha^0(\varpi^l) = \delta_{B_n}^{1/2}(l)\,s_l(\alpha_0, \dots, \alpha_{n-1})$
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem sphericalWhittakerGL_coweightDiag_natCast {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) (l : Fin n → ℕ) (hl : Antitone l) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ (fun i => (l i : ℤ))) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
        MvPolynomial.eval (fun i => (α i : R))
          (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) := by
  rw [sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α,
    coweightWhittakerVal_natCast qSqrt α l hl]

/-- **Global Uniqueness of Spherical Whittaker Functions on $\mathrm{GL}_n(K)$**: over an integral
domain $R$ with conductor-zero $\psi$, any spherical Whittaker function $W$ whose values on
dominant torus elements $\varpi^\lambda$ equal $\delta_{B_n}^{1/2}(\lambda)\,\chi_\lambda(\alpha)$
coincides with `sphericalWhittakerGL ϖ ψ qSqrt α` everywhere on $\mathrm{GL}_n(K)$
(`\label{thm:dw-casselman-shalika-gl}`). -/
theorem eq_sphericalWhittakerGL_of_coweightDiag {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : WhittakerSupport.HasConductorZero K ψ)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {W : GL (Fin n) K → R}
    (hW : WhittakerSupport.IsSphericalWhittaker ψ W)
    (hdom : ∀ l : TauCeti.DominantWeight n,
      W (PadicIwasawa.coweightDiag ϖ l.1) =
        (PadicIwasawa.borelHalfModulus qSqrt l.1 : R) *
          WeylBialternant.laurentSchurEval l α) :
    W = sphericalWhittakerGL ϖ ψ qSqrt α := by
  funext g
  obtain ⟨u, k, hk, hg⟩ := exists_whittaker_iwasawa hϖ g
  set μ := PadicIwasawa.iwasawaCoweight K g
  have htor : W (PadicIwasawa.coweightDiag ϖ μ) = coweightWhittakerVal qSqrt α μ := by
    by_cases hanti : Antitone μ
    · rw [hdom ⟨μ, hanti⟩, coweightWhittakerVal, dominantCharacterEval_of_antitone α hanti]
    · rw [coweightDiag_eq_whittakerDiagTorus,
        WhittakerSupport.sphericalWhittaker_eq_zero_of_not_antitone hψ hϖ hW hanti,
        coweightWhittakerVal_of_not_antitone qSqrt α hanti]
  rw [sphericalWhittakerGL_eq_of_iwasawa hϖ (fun _ hx => hψ.map_ofAdd_mem_integer hx)
    qSqrt α u hk hg, ← htor]
  calc
    W g = W ((u.1 * PadicIwasawa.coweightDiag ϖ μ) * k) := by rw [hg]
    _ = W (u.1 * PadicIwasawa.coweightDiag ϖ μ) := hW.map_mul_integral _ hk
    _ = (WhittakerSupport.genericUnipotentChar ψ u : R) *
          W (PadicIwasawa.coweightDiag ϖ μ) := hW.map_unipotent_mul u _

end SphericalWhittakerGroup

/-! ### 4. Effective Polynomial Cutoffs: Bottom-Row Schwartz Indicator and Mirabolic Embedding -/

section EffectiveCutoffs

/-- **Effective Schwartz-Cutoff Casselman–Shalika Identity**: multiplying $W_\alpha^0(\varpi^\mu)$
on $\mathrm{GL}_{n+1}(K)$ by `PadicIwasawa.bottomRowSchwartz` yields `effectiveWhittakerVal` for
every integer coweight $\mu \in \mathbb{Z}^{n+1}$
(`\label{thm:dw-effective-schwartz-mirabolic}`). -/
theorem sphericalWhittakerGL_mul_bottomRowSchwartz_coweightDiag {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (μ : Fin (n + 1) → ℤ) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ μ) *
        PadicIwasawa.bottomRowSchwartz R (PadicIwasawa.coweightDiag ϖ μ) =
      effectiveWhittakerVal qSqrt (fun i => (α i : R)) μ := by
  by_cases hanti : Antitone μ
  · by_cases hlast : 0 ≤ μ (Fin.last n)
    · have hib : PadicIwasawa.IsIntegralBottomRow (PadicIwasawa.coweightDiag ϖ μ) :=
        (PadicIwasawa.isIntegralBottomRow_coweightDiag_iff hϖ μ).mpr hlast
      have hpoly : TauCeti.DominantWeight.IsPolynomial ⟨μ, hanti⟩ :=
        (TauCeti.DominantWeight.isPolynomial_def ⟨μ, hanti⟩).mpr fun i =>
          hlast.trans (hanti (Fin.le_last i))
      rw [PadicIwasawa.bottomRowSchwartz_eq_one_of_isIntegralBottomRow R hib, mul_one,
        sphericalWhittakerGL_coweightDiag_of_antitone hϖ hψ qSqrt α hanti,
        effectiveWhittakerVal,
        WeylBialternant.totalSchurOnInt_eq_laurentSchurEval_of_isPolynomial ⟨μ, hanti⟩ hpoly α]
    · have hnib : ¬ PadicIwasawa.IsIntegralBottomRow (PadicIwasawa.coweightDiag ϖ μ) := by
        rwa [PadicIwasawa.isIntegralBottomRow_coweightDiag_iff hϖ μ]
      have hneg : μ (Fin.last n) < 0 := lt_of_not_ge hlast
      rw [PadicIwasawa.bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R hnib, mul_zero,
        effectiveWhittakerVal, WeylBialternant.totalSchurOnInt_eq_zero_of_neg hneg, mul_zero]
  · rw [sphericalWhittakerGL_coweightDiag_of_not_antitone hϖ hψ qSqrt α hanti, zero_mul,
      effectiveWhittakerVal, WeylBialternant.totalSchurOnInt_eq_zero_of_not_antitone hanti,
      mul_zero]

/-- Explicit Schur polynomial evaluation of $W_\alpha^0(\varpi^l)\,\Phi_0(\varpi^l)$ on dominant
nonnegative coweights $l : \mathrm{Fin}\,(n + 1) \to \mathbb{N}$
(`\label{thm:dw-effective-schwartz-mirabolic}`). -/
theorem sphericalWhittakerGL_mul_bottomRowSchwartz_eq_schur {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (l : Fin (n + 1) → ℕ) (hl : Antitone l) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ (fun i => (l i : ℤ))) *
        PadicIwasawa.bottomRowSchwartz R (PadicIwasawa.coweightDiag ϖ (fun i => (l i : ℤ))) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
        MvPolynomial.eval (fun i => (α i : R))
          (TauCeti.diagramSchurPoly (n + 1) R (YoungDiagram.ofRowLensFin l hl)) := by
  rw [sphericalWhittakerGL_mul_bottomRowSchwartz_coweightDiag hϖ hψ qSqrt α,
    effectiveWhittakerVal_natCast qSqrt _ l hl]

/-- Vanishing of $W_\alpha^0(\varpi^\mu)\,\Phi_0(\varpi^\mu)$ whenever $\mu \in \mathbb{Z}^{n+1}$
fails to be both dominant and entrywise nonnegative
(`\label{thm:dw-effective-schwartz-mirabolic}`). -/
theorem sphericalWhittakerGL_mul_bottomRowSchwartz_of_not_effective {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) {μ : Fin (n + 1) → ℤ}
    (hμ : ¬ (Antitone μ ∧ ∀ i : Fin (n + 1), 0 ≤ μ i)) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ μ) *
        PadicIwasawa.bottomRowSchwartz R (PadicIwasawa.coweightDiag ϖ μ) = 0 := by
  rw [sphericalWhittakerGL_mul_bottomRowSchwartz_coweightDiag hϖ hψ qSqrt α μ,
    effectiveWhittakerVal]
  by_cases hanti : Antitone μ
  · have hnot_nonneg : ¬ ∀ i : Fin (n + 1), 0 ≤ μ i := fun hall => hμ ⟨hanti, hall⟩
    rw [not_forall] at hnot_nonneg
    obtain ⟨i, hi⟩ := hnot_nonneg
    rw [WeylBialternant.totalSchurOnInt_eq_zero_of_neg (lt_of_not_ge hi), mul_zero]
  · rw [WeylBialternant.totalSchurOnInt_eq_zero_of_not_antitone hanti, mul_zero]

/-- Mirabolic torus restriction of `sphericalWhittakerGL`: evaluating along
`WhittakerSupport.mirabolicEmbed K n` evaluates at the zero-padded coweight `Fin.snoc μ 0`
(`\label{thm:dw-effective-schwartz-mirabolic}`). -/
theorem sphericalWhittakerGL_mirabolicEmbed_coweightDiag {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (μ : Fin n → ℤ) :
    sphericalWhittakerGL ϖ ψ qSqrt α
        (WhittakerSupport.mirabolicEmbed K n (PadicIwasawa.coweightDiag ϖ μ)) =
      coweightWhittakerVal qSqrt α (Fin.snoc μ 0) := by
  change sphericalWhittakerGL ϖ ψ qSqrt α
      (TauCeti.glBlockSucc K n (PadicIwasawa.coweightDiag ϖ μ)) = _
  rw [PadicIwasawa.glBlockSucc_coweightDiag, sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α]

/-- Vanishing of the mirabolic restriction $W_\alpha^0(\mathrm{diag}(\varpi^\mu, 1))$ whenever
$\mu \in \mathbb{Z}^n$ fails to be dominant and entrywise nonnegative
(`\label{thm:dw-effective-schwartz-mirabolic}`). -/
theorem sphericalWhittakerGL_mirabolicEmbed_of_not_effective {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) {μ : Fin n → ℤ}
    (hμ : ¬ (Antitone μ ∧ ∀ i : Fin n, 0 ≤ μ i)) :
    sphericalWhittakerGL ϖ ψ qSqrt α
        (WhittakerSupport.mirabolicEmbed K n (PadicIwasawa.coweightDiag ϖ μ)) = 0 := by
  rw [sphericalWhittakerGL_mirabolicEmbed_coweightDiag hϖ hψ qSqrt α μ]
  have hnot : ¬ Antitone (Fin.snoc μ (0 : ℤ)) := by
    rw [WhittakerSupport.antitone_snoc_zero_iff]
    exact hμ
  exact coweightWhittakerVal_of_not_antitone qSqrt α hnot

/-- Explicit Schur polynomial formula for the mirabolic restriction
$W_\alpha^0(\mathrm{diag}(\varpi^l, 1))$ on dominant $l : \mathrm{Fin}\,n \to \mathbb{N}$,
exhibiting the codimension-one modular shift $(q^{1/2})^{-\sum_i l_i}$
(`\label{thm:dw-effective-schwartz-mirabolic}`). -/
theorem sphericalWhittakerGL_mirabolicEmbed_natCast {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin (n + 1) → Rˣ) (l : Fin n → ℕ) (hl : Antitone l) :
    ∃ hsnoc : Antitone (Fin.snoc l 0),
      sphericalWhittakerGL ϖ ψ qSqrt α
          (WhittakerSupport.mirabolicEmbed K n
            (PadicIwasawa.coweightDiag ϖ (fun i => (l i : ℤ)))) =
        (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
          ((qSqrt ^ (-∑ i : Fin n, (l i : ℤ)) : Rˣ) : R) *
          MvPolynomial.eval (fun i => (α i : R))
            (TauCeti.diagramSchurPoly (n + 1) R
              (YoungDiagram.ofRowLensFin (Fin.snoc l 0) hsnoc)) := by
  have hsnoc_z : Antitone (Fin.snoc (fun i : Fin n => (l i : ℤ)) 0) :=
    WhittakerSupport.antitone_snoc_zero_iff.mpr
      ⟨fun _ _ hij => Int.ofNat_le.mpr (hl hij), fun i => Int.natCast_nonneg (l i)⟩
  have hcast : Fin.snoc (fun i : Fin n => (l i : ℤ)) 0 =
      fun j => ((Fin.snoc (α := fun _ => ℕ) l 0 j : ℕ) : ℤ) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hsnoc : Antitone (Fin.snoc l 0) := fun i j hij => by
    have hz := hsnoc_z hij
    rw [hcast] at hz
    exact Int.ofNat_le.mp hz
  refine ⟨hsnoc, ?_⟩
  rw [sphericalWhittakerGL_mirabolicEmbed_coweightDiag hϖ hψ qSqrt α, hcast,
    coweightWhittakerVal_natCast qSqrt α (Fin.snoc l 0) hsnoc, ← hcast,
    PadicIwasawa.borelHalfModulus_snoc_zero, Units.val_mul, mul_assoc]

end EffectiveCutoffs

/-! ### 5. Master Five-Way Unification of the Casselman–Shalika Formula -/

section FiveWayUnification

/-- **(1a) Equivalence with Casselman–Shalika Rational Weyl Sum**: over any field $F$ and for
regular parameters $\alpha : \mathrm{Fin}\,n \to F^\times$, $W_\alpha^0(\varpi^\lambda)$ equals
$\delta_{B_n}^{1/2}(\lambda)$ times `WeylBialternant.casselmanShalikaWeylSum α l.1`
(`\label{thm:dw-five-way-unification}`). -/
theorem sphericalWhittakerGL_eq_casselmanShalikaWeylSum {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {F : Type*} [Field F]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Fˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Fˣ) {α : Fin n → Fˣ} (hα : Function.Injective α) (l : TauCeti.DominantWeight n) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ l.1) =
      (PadicIwasawa.borelHalfModulus qSqrt l.1 : F) *
        WeylBialternant.casselmanShalikaWeylSum α l.1 := by
  rw [sphericalWhittakerGL_coweightDiag_of_antitone hϖ hψ qSqrt α l.2,
    WeylBialternant.casselmanShalikaWeylSum_eq_laurentSchurEval hα l]

/-- **(1b) Equivalence with Unnormalized Jacquet–Gindikin–Karpelevich Weyl Sum**: multiplying
$W_\alpha^0(\varpi^\lambda)$ by $\prod_{i < j} (1 - q^{-1} \alpha_i / \alpha_j)$ yields
$\delta_{B_n}^{1/2}(\lambda)$ times `WeylBialternant.unnormalizedJacquetWeylSum`
(`\label{thm:dw-five-way-unification}`). -/
theorem unnormalizedJacquetWeylSum_mul_sphericalWhittakerGL {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {F : Type*} [Field F] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Fˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Fˣ) (qInv : F) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (l : TauCeti.DominantWeight n) :
    (PadicIwasawa.borelHalfModulus qSqrt l.1 : F) *
        WeylBialternant.unnormalizedJacquetWeylSum qInv α l.1 =
      WeylBialternant.gindikinKarpelevichNum qInv α *
        sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ l.1) := by
  rw [WeylBialternant.unnormalizedJacquetWeylSum_eq_mul_laurentSchurEval qInv hα l,
    sphericalWhittakerGL_coweightDiag_of_antitone hϖ hψ qSqrt α l.2]
  ring

/-- **(2a) Demazure–Whittaker Deformed Bialternant Factorization**: multiplying
$W_\alpha^0(\varpi^l)$ by `DemazureWhittaker.gindikinPoly v n` and `weylDenomProd` evaluates
`DemazureWhittaker.casselmanShalikaPoly v * DemazureWhittaker.vandermondePoly n`
(`\label{thm:dw-five-way-unification}`). -/
theorem casselmanShalikaPoly_eval_mul_sphericalWhittakerGL {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (v : R) (α : Fin n → Rˣ) (l : Fin n → ℕ) (hl : Antitone l) :
    MvPolynomial.eval (fun i => (α i : R)) (DemazureWhittaker.gindikinPoly v n) *
        sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ (fun i => (l i : ℤ))) *
        WeylBialternant.weylDenomProd (fun i => (α i : R)) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
        MvPolynomial.eval (fun i => (α i : R))
          (DemazureWhittaker.casselmanShalikaPoly v (YoungDiagram.ofRowLensFin l hl) *
            DemazureWhittaker.vandermondePoly n) := by
  have hb : MvPolynomial.eval (fun i => (α i : R))
      (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) *
      WeylBialternant.weylDenomProd (fun i => (α i : R)) =
      MvPolynomial.eval (fun i => (α i : R))
        (∑ w : Equiv.Perm (Fin n),
          Equiv.Perm.sign w • ∏ i : Fin n, X (w i) ^ (l i + (n - 1 - (i : ℕ)))) := by
    rw [← WeylBialternant.dominantSchurEval_def,
      WeylBialternant.dominantSchurEval_mul_weylDenomProd l hl, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Units.smul_def, map_prod, WeylBialternant.staircaseExp_apply]
  rw [DemazureWhittaker.casselmanShalikaPoly_mul_vandermondePoly v l hl, map_mul,
    sphericalWhittakerGL_coweightDiag_natCast hϖ hψ qSqrt α l hl]
  calc
    MvPolynomial.eval (fun i => (α i : R)) (DemazureWhittaker.gindikinPoly v n) *
        ((PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
          MvPolynomial.eval (fun i => (α i : R))
            (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl))) *
        WeylBialternant.weylDenomProd (fun i => (α i : R))
        = (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
            (MvPolynomial.eval (fun i => (α i : R)) (DemazureWhittaker.gindikinPoly v n) *
              (MvPolynomial.eval (fun i => (α i : R))
                (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) *
                WeylBialternant.weylDenomProd (fun i => (α i : R)))) := by ring
    _ = (PadicIwasawa.borelHalfModulus qSqrt (fun i => (l i : ℤ)) : R) *
          (MvPolynomial.eval (fun i => (α i : R)) (DemazureWhittaker.gindikinPoly v n) *
            MvPolynomial.eval (fun i => (α i : R))
              (∑ w : Equiv.Perm (Fin n),
                Equiv.Perm.sign w • ∏ i : Fin n, X (w i) ^ (l i + (n - 1 - (i : ℕ))))) := by
          rw [hb]

/-- **(2b) Rank-$2$ Isobaric Demazure Generation of $W_\alpha^0(\varpi^{(m_1, m_2)})$**
(`\label{thm:dw-five-way-unification}`). -/
theorem sphericalWhittakerGL_rankTwo_demazure {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin 2 → Rˣ) {m₁ m₂ : ℕ} (hwt : Antitone ![m₁, m₂]) :
    sphericalWhittakerGL ϖ ψ qSqrt α
        (PadicIwasawa.coweightDiag ϖ (fun i => (![m₁, m₂] i : ℤ))) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (![m₁, m₂] i : ℤ)) : R) *
        MvPolynomial.eval (fun i => (α i : R))
          (DemazureWhittaker.isobaricDemazure (0 : Fin (2 - 1))
            ((X 0 : MvPolynomial (Fin 2) R) ^ m₁ * X 1 ^ m₂)) := by
  rw [sphericalWhittakerGL_coweightDiag_natCast hϖ hψ qSqrt α ![m₁, m₂] hwt,
    DemazureWhittaker.isobaricDemazure_rankTwo_eq_schur hwt]

/-- **(2c) Rank-$3$ Longest-Word Isobaric Demazure Generation of $W_\alpha^0(\varpi^l)$**
(`\label{thm:dw-five-way-unification}`). -/
theorem sphericalWhittakerGL_rankThree_demazure {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin 3 → Rˣ) (wt : Fin 3 → ℕ) (hwt : Antitone wt) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ (fun i => (wt i : ℤ))) =
      (PadicIwasawa.borelHalfModulus qSqrt (fun i => (wt i : ℤ)) : R) *
        MvPolynomial.eval (fun i => (α i : R))
          (DemazureWhittaker.isobaricDemazure (0 : Fin (3 - 1))
            (DemazureWhittaker.isobaricDemazure (1 : Fin (3 - 1))
              (DemazureWhittaker.isobaricDemazure (0 : Fin (3 - 1))
                (∏ i : Fin 3, (X i : MvPolynomial (Fin 3) R) ^ wt i)))) := by
  rw [sphericalWhittakerGL_coweightDiag_natCast hϖ hψ qSqrt α wt hwt,
    DemazureWhittaker.isobaricDemazure_longest_finThree_eq_schur wt hwt]

/-- **(3b) Unipotent Coset-Weighted Hecke–Pieri Eigenvalue Equation for `sphericalWhittakerGL`**:
summing $q^{\mathrm{cosetDim}(\varepsilon)}\,W_\alpha^0(\varpi^{\mu + \varepsilon})$ over
$\varepsilon \in \mathrm{minusculeVectors}\,n\,k$ yields
$(q^{1/2})^{k(n-k)}\,e_k(\alpha)\,W_\alpha^0(\varpi^\mu)$
(`\label{thm:dw-five-way-unification}`). -/
theorem heckeCosetSum_sphericalWhittakerGL_coweightDiag {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n k : ℕ}
    {R : Type*} [CommRing R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    (∑ ε ∈ ShintaniPieri.minusculeVectors n k,
        ((qSqrt : R) ^ 2) ^ ShintaniPieri.cosetDim ε *
          sphericalWhittakerGL ϖ ψ qSqrt α
            (PadicIwasawa.coweightDiag ϖ (fun i => μ i + (ε i : ℤ)))) =
      (qSqrt : R) ^ (k * (n - k)) *
        MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin n) R k) *
        sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ μ) := by
  have hstep : ∀ ν : Fin n → ℤ,
      sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ ν) =
        ShintaniPieri.modularHalfDensity qSqrt ν *
          ShintaniPieri.shintaniLaurentEval α ν := fun ν => by
    rw [sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α ν, coweightWhittakerVal,
      coe_borelHalfModulus_eq_modularHalfDensity, dominantCharacterEval_eq_shintaniLaurentEval]
  simp_rw [hstep]
  rw [ShintaniPieri.heckeCosetSum_modularHalfDensity_eq,
    ← ShintaniPieri.eval_esymm_mul_shintaniLaurentEval α k μ hμ]
  ring

/-- **(3c) Group-Level Shintani Hecke–Pieri Uniqueness Characterization**: over an integral domain
$R$ with conductor-zero $\psi$, any spherical Whittaker function $W : \mathrm{GL}_n(K) \to R$
whose half-modulus-rescaled torus values solve `ShintaniPieri.IsLaurentPieriSol α` equals
`sphericalWhittakerGL ϖ ψ qSqrt α` on all of $\mathrm{GL}_n(K)$
(`\label{thm:dw-five-way-unification}`). -/
theorem eq_sphericalWhittakerGL_of_heckePieri {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : WhittakerSupport.HasConductorZero K ψ)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) {W : GL (Fin n) K → R}
    (hW : WhittakerSupport.IsSphericalWhittaker ψ W)
    (hpieri : ShintaniPieri.IsLaurentPieriSol α
      (fun μ => (((PadicIwasawa.borelHalfModulus qSqrt μ)⁻¹ : Rˣ) : R) *
        W (PadicIwasawa.coweightDiag ϖ μ))) :
    W = sphericalWhittakerGL ϖ ψ qSqrt α := by
  refine eq_sphericalWhittakerGL_of_coweightDiag hϖ hψ qSqrt α hW fun l => ?_
  have hsol := ShintaniPieri.eq_shintaniLaurentEval_of_isLaurentPieriSol hpieri l.1
  rw [← dominantCharacterEval_eq_shintaniLaurentEval,
    dominantCharacterEval_of_antitone α l.2] at hsol
  calc
    W (PadicIwasawa.coweightDiag ϖ l.1)
        = (PadicIwasawa.borelHalfModulus qSqrt l.1 : R) *
            ((((PadicIwasawa.borelHalfModulus qSqrt l.1)⁻¹ : Rˣ) : R) *
              W (PadicIwasawa.coweightDiag ϖ l.1)) := by
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    _ = (PadicIwasawa.borelHalfModulus qSqrt l.1 : R) *
          WeylBialternant.laurentSchurEval l α := by rw [hsol]

/-- **(4) Exact Rank-$2$ Agreement with the Improper Haar Jacquet Whittaker Integral**: for a
non-Archimedean local field $K$ with Borel additive Haar measure $\mu$, uniformizer $\varpi$,
conductor-zero $\psi_0 : K \to \mathbb{C}$, and regular Satake parameters
$\alpha_0 \ne q \alpha_1$ in $\mathbb{C}^\times$, `sphericalWhittakerGL` coincides on all
dominant nonnegative coweights $(m_1, m_2)$ with `RankTwoJacquet.normalizedWhittaker`
(`\label{thm:dw-five-way-unification}`). -/
theorem sphericalWhittakerGL_eq_rankTwo_normalizedWhittaker {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* ℂˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    {ψ₀ : AddChar K ℂ} (hψ₀ : RankTwoJacquet.IsConductorZeroAddChar K ψ₀)
    (α : Fin 2 → ℂˣ) (hreg : (α 0 : ℂ) ≠ (Nat.card 𝓀[K] : ℂ) * (α 1 : ℂ))
    {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) :
    sphericalWhittakerGL ϖ ψ
        (Units.mk0 (RankTwoJacquet.qSqrt K) RankTwoJacquet.qSqrt_ne_zero) α
        (PadicIwasawa.coweightDiag ϖ ![(m₁ : ℤ), (m₂ : ℤ)]) =
      RankTwoJacquet.normalizedWhittaker μ ϖ ψ₀ (α 0 : ℂ) (α 1 : ℂ) (m₁ : ℤ) (m₂ : ℤ) := by
  have hcast_vec : (![(m₁ : ℤ), (m₂ : ℤ)] : Fin 2 → ℤ) = fun i => (![m₁, m₂] i : ℤ) := by
    funext i
    fin_cases i
    · rfl
    · rfl
  have hα_vec : (fun i : Fin 2 => (α i : ℂ)) = ![(α 0 : ℂ), (α 1 : ℂ)] := by
    funext i
    fin_cases i
    · rfl
    · rfl
  have hanti : Antitone ![m₁, m₂] := RankTwoJacquet.antitone_twoRow hm
  set qUnit : ℂˣ := Units.mk0 (RankTwoJacquet.qSqrt K) RankTwoJacquet.qSqrt_ne_zero
  have hmod : (PadicIwasawa.borelHalfModulus qUnit (fun i => (![m₁, m₂] i : ℤ)) : ℂ) =
      RankTwoJacquet.qSqrt K ^ (-((m₁ : ℤ) - (m₂ : ℤ))) := by
    rw [PadicIwasawa.borelHalfModulus_def, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    congr 1
    simp only [Fin.sum_univ_two, PadicIwasawa.weylTwoRhoWeight_def, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hcast_vec, sphericalWhittakerGL_coweightDiag_natCast hϖ hψ qUnit α ![m₁, m₂] hanti,
    hmod, hα_vec,
    RankTwoJacquet.normalizedWhittaker_natCast_eq_schur μ hϖ hψ₀ (α 0).ne_zero (α 1).ne_zero
      hreg hm]
  rfl

/-- **(5a) Cartan–Weyl Contragredient Torus Duality**: for every dominant weight
`l : TauCeti.DominantWeight n`, evaluating $W_\alpha^0$ at the contragredient dominant weight
`ContragredientDual.dualDominantWeight l` ($-w_0 \lambda$) equals evaluating $W_{\alpha^{-1}}^0$
at $\lambda$ (`\label{thm:dw-five-way-unification}`). -/
theorem sphericalWhittakerGL_dualDominantWeight {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*} [CommRing R]
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* Rˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : Rˣ) (α : Fin n → Rˣ) (l : TauCeti.DominantWeight n) :
    sphericalWhittakerGL ϖ ψ qSqrt α
        (PadicIwasawa.coweightDiag ϖ (ContragredientDual.dualDominantWeight l).1) =
      sphericalWhittakerGL ϖ ψ qSqrt (fun i => (α i)⁻¹)
        (PadicIwasawa.coweightDiag ϖ l.1) := by
  have hmod : PadicIwasawa.borelHalfModulus qSqrt (ContragredientDual.dualDominantWeight l).1 =
      PadicIwasawa.borelHalfModulus qSqrt l.1 := by
    rw [PadicIwasawa.borelHalfModulus_def, PadicIwasawa.borelHalfModulus_def]
    congr 2
    exact ContragredientDual.sum_twoRho_mul_dualDominantWeight l
  rw [sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α,
    sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt (fun i => (α i)⁻¹),
    coweightWhittakerVal, coweightWhittakerVal, hmod,
    dominantCharacterEval_eq_dualLaurentSchurEval (ContragredientDual.dualDominantWeight l) α,
    dominantCharacterEval_eq_dualLaurentSchurEval l (fun i => (α i)⁻¹),
    ContragredientDual.dualLaurentSchurEval_dualDominantWeight l α]

/-- **(5b) Unitary Contragredient Positivity on $\mathrm{GL}_n(K)$**: when complex Satake
parameters satisfy $|\alpha_i| = 1$, multiplying $W_\alpha^0(\varpi^\lambda)$ by
$W_\alpha^0(\varpi^{-w_0 \lambda})$ yields $\delta_{B_n}(\lambda)\,|\chi_\lambda(\alpha)|^2$
(`\label{thm:dw-five-way-unification}`). -/
theorem sphericalWhittakerGL_dual_unitary_normSq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* ℂˣ} (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (qSqrt : ℂˣ) (α : Fin n → ℂˣ) (hunit : ∀ i : Fin n, ‖(α i : ℂ)‖ = 1)
    (l : TauCeti.DominantWeight n) :
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ l.1) *
        sphericalWhittakerGL ϖ ψ qSqrt α
          (PadicIwasawa.coweightDiag ϖ (ContragredientDual.dualDominantWeight l).1) =
      (((PadicIwasawa.borelHalfModulus qSqrt l.1) ^ 2 : ℂˣ) : ℂ) *
        (Complex.normSq (WeylBialternant.laurentSchurEval l α) : ℂ) := by
  have hmod : PadicIwasawa.borelHalfModulus qSqrt (ContragredientDual.dualDominantWeight l).1 =
      PadicIwasawa.borelHalfModulus qSqrt l.1 := by
    rw [PadicIwasawa.borelHalfModulus_def, PadicIwasawa.borelHalfModulus_def]
    congr 2
    exact ContragredientDual.sum_twoRho_mul_dualDominantWeight l
  have hchar_eq : ContragredientDual.dualLaurentSchurEval l α =
      WeylBialternant.laurentSchurEval l α := by
    rw [ContragredientDual.dualLaurentSchurEval_def, WeylBialternant.laurentSchurEval_def]
  have hnorm := (ContragredientDual.mul_dualLaurentSchurEval_dualDominantWeight_eq_normSq
    l α hunit).1
  rw [sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α l.1,
    sphericalWhittakerGL_coweightDiag hϖ hψ qSqrt α (ContragredientDual.dualDominantWeight l).1,
    coweightWhittakerVal, coweightWhittakerVal, hmod,
    dominantCharacterEval_eq_dualLaurentSchurEval l α,
    dominantCharacterEval_eq_dualLaurentSchurEval (ContragredientDual.dualDominantWeight l) α,
    Units.val_pow_eq_pow_val]
  calc
    (PadicIwasawa.borelHalfModulus qSqrt l.1 : ℂ) *
        ContragredientDual.dualLaurentSchurEval l α *
        ((PadicIwasawa.borelHalfModulus qSqrt l.1 : ℂ) *
          ContragredientDual.dualLaurentSchurEval (ContragredientDual.dualDominantWeight l) α)
        = (PadicIwasawa.borelHalfModulus qSqrt l.1 : ℂ) ^ 2 *
            (ContragredientDual.dualLaurentSchurEval l α *
              ContragredientDual.dualLaurentSchurEval
                (ContragredientDual.dualDominantWeight l) α) := by ring
    _ = (PadicIwasawa.borelHalfModulus qSqrt l.1 : ℂ) ^ 2 *
          (Complex.normSq (WeylBialternant.laurentSchurEval l α) : ℂ) := by
          rw [hnorm, hchar_eq]

end FiveWayUnification

/-! ### 6. Sharpness Counterexamples and Concrete $\mathbb{Q}_p$ Witnesses -/

section SharpnessAndPadicWitnesses

/-- **Sharpness (1) — Non-Dominant Breakdown of the Formal Weyl Sum**: on $\mathrm{GL}_2$ with
regular parameters $\alpha : \mathrm{Fin}\,2 \to F^\times$ at the non-dominant coweight $(0, 2)$,
`coweightWhittakerVal` vanishes whereas `WeylBialternant.casselmanShalikaWeylSum` is
$-\alpha_0\alpha_1 \ne 0$ (`\label{prop:dw-sharpness-and-padic}`). -/
theorem weylSum_ne_coweightWhittaker_off_dominant {F : Type*} [Field F]
    (qSqrt : Fˣ) {α : Fin 2 → Fˣ} (hα : Function.Injective α) :
    coweightWhittakerVal qSqrt α ![0, 2] = 0 ∧
      WeylBialternant.casselmanShalikaWeylSum α ![0, 2] ≠ 0 := by
  have hnot : ¬ Antitone (![0, 2] : Fin 2 → ℤ) := by
    intro h
    have h01 : (![0, 2] : Fin 2 → ℤ) 1 ≤ (![0, 2] : Fin 2 → ℤ) 0 :=
      h (show (0 : Fin 2) ≤ 1 by decide)
    norm_num at h01
  exact ⟨coweightWhittakerVal_of_not_antitone qSqrt α hnot,
    (WeylBialternant.casselmanShalikaWeylSum_fin2_ne_totalSchurOnInt hα).1⟩

/-- **Sharpness (2) — Steinberg Pole Obstruction**: at $\alpha_0 = q \alpha_1$ on
$\mathrm{GL}_2(K)$,
the unnormalized Haar Jacquet Whittaker integral vanishes identically across all $(m_1, m_2)$,
whereas the normalized `sphericalWhittakerGL` satisfies $W_\alpha^0(1) = 1$
(`\label{prop:dw-sharpness-and-padic}`). -/
theorem steinberg_jacquet_vanishing_obstruction {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    {ψ : Multiplicative K →* ℂˣ} (hψ : WhittakerSupport.HasConductorZero K ψ)
    {ψ₀ : AddChar K ℂ} (hψ₀ : RankTwoJacquet.IsConductorZeroAddChar K ψ₀)
    (qSqrt α₂ : ℂˣ) :
    let qUnit : ℂˣ := Units.mk0 (Nat.card 𝓀[K] : ℂ) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let α_st : Fin 2 → ℂˣ := ![qUnit * α₂, α₂]
    sphericalWhittakerGL ϖ ψ qSqrt α_st 1 = 1 ∧
      ∀ m₁ m₂ : ℤ,
        RankTwoJacquet.jacquetWhittakerIntegral μ ϖ ψ₀ (α_st 0 : ℂ) (α_st 1 : ℂ) m₁ m₂ = 0 := by
  dsimp only
  refine ⟨sphericalWhittakerGL_one hϖ (fun _ hx => hψ.map_ofAdd_mem_integer hx) qSqrt _,
    fun m₁ m₂ => ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Units.val_mk0]
  exact RankTwoJacquet.jacquetWhittakerIntegral_eq_zero_of_steinberg μ hϖ hψ₀ α₂.ne_zero m₁ m₂

/-- **Sharpness (3) — Necessity of All $n$ Minuscule Hecke–Pieri Equations**: omitting the $k = 1$
minuscule Pieri equation on $\mathrm{GL}_2$ destroys uniqueness even among non-dominant-vanishing
normalized functions satisfying the $k = 2$ central Pieri equation
(`\label{prop:dw-sharpness-and-padic}`). -/
theorem heckePieri_incomplete_not_unique {R : Type*} [CommRing R] [Nontrivial R]
    (α : Fin 2 → Rˣ) :
    ∃ F : (Fin 2 → ℕ) → R,
      F ≠ ShintaniPieri.schurWhittaker (fun i => (α i : R)) ∧
        (∀ l : Fin 2 → ℕ, ¬ Antitone l → F l = 0) ∧
        F 0 = 1 ∧
        (∀ l : Fin 2 → ℕ, Antitone l →
          MvPolynomial.eval (fun i => (α i : R)) (MvPolynomial.esymm (Fin 2) R 2) * F l =
            ∑ ε ∈ ShintaniPieri.minusculeVectors 2 2, F (l + ε)) :=
  ShintaniPieri.not_unique_without_first_pieri (fun i => (α i : R))

/-- **Concrete $\mathbb{Q}_p$ Witness in Rank $2$**: unconditional spherical Whittaker function on
$\mathrm{GL}_2(\mathbb{Q}_p)$ for every prime $p$ with explicit evaluations at $1$, $(0, 1)$, and
$(2, 0)$ at complex Satake parameters $(1, i)$ (`\label{prop:dw-sharpness-and-padic}`). -/
theorem padic_sphericalWhittakerGL_gl2_witness (p : ℕ) [Fact p.Prime] (qSqrt : ℂˣ) :
    let ϖ := PadicIwasawa.padicUniformizer p
    let ψ := WhittakerSupport.padicConductorZeroChar p
    let α : Fin 2 → ℂˣ := ![1, Units.mk0 Complex.I Complex.I_ne_zero]
    WhittakerSupport.IsSphericalWhittaker ψ (sphericalWhittakerGL ϖ ψ qSqrt α) ∧
      sphericalWhittakerGL ϖ ψ qSqrt α 1 = 1 ∧
      sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ ![0, 1]) = 0 ∧
      sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ ![2, 0]) =
        ((qSqrt ^ (-2 : ℤ) : ℂˣ) : ℂ) * Complex.I := by
  dsimp only
  have hϖ := PadicIwasawa.isUniformizer_padicUniformizer p
  have hψ : ∀ x ∈ 𝒪[ℚ_[p]],
      (WhittakerSupport.padicConductorZeroChar p) (Multiplicative.ofAdd x) = 1 :=
    fun _ hx =>
      (WhittakerSupport.hasConductorZero_padicConductorZeroChar p).map_ofAdd_mem_integer hx
  refine ⟨isSphericalWhittaker_sphericalWhittakerGL hϖ hψ qSqrt _,
    sphericalWhittakerGL_one hϖ hψ qSqrt _, ?_, ?_⟩
  · have hnot : ¬ Antitone (![0, 1] : Fin 2 → ℤ) := by
      intro h
      have h01 : (![0, 1] : Fin 2 → ℤ) 1 ≤ (![0, 1] : Fin 2 → ℤ) 0 :=
        h (show (0 : Fin 2) ≤ 1 by decide)
      norm_num at h01
    exact sphericalWhittakerGL_coweightDiag_of_not_antitone hϖ hψ qSqrt _ hnot
  · have hcast : (![2, 0] : Fin 2 → ℤ) = fun j => ((![2, 0] : Fin 2 → ℕ) j : ℤ) := by
      funext j
      fin_cases j
      · rfl
      · rfl
    have hanti : Antitone (![2, 0] : Fin 2 → ℕ) :=
      RankTwoJacquet.antitone_twoRow (by decide : 0 ≤ 2)
    let α₀ : Fin 2 → ℂˣ := ![1, Units.mk0 Complex.I Complex.I_ne_zero]
    have hschur : MvPolynomial.eval (fun j => (α₀ j : ℂ))
        (TauCeti.diagramSchurPoly 2 ℂ (YoungDiagram.ofRowLensFin ![2, 0] hanti)) =
        Complex.I := by
      have hsw := ShintaniPieri.schurWhittaker_fin_two_two_zero (fun j => (α₀ j : ℂ))
      rw [ShintaniPieri.schurWhittaker_of_antitone _ hanti] at hsw
      rw [hsw]
      simp [α₀]
    have hmod : (PadicIwasawa.borelHalfModulus qSqrt
        (fun j => ((![2, 0] : Fin 2 → ℕ) j : ℤ)) : ℂ) = ((qSqrt ^ (-2 : ℤ) : ℂˣ) : ℂ) := by
      rw [PadicIwasawa.borelHalfModulus_def]
      congr 2
    rw [hcast, sphericalWhittakerGL_coweightDiag_natCast hϖ hψ qSqrt α₀ ![2, 0] hanti, hschur, hmod]

/-- **Concrete $\mathbb{Q}_p$ Adjoint Witness in Rank $3$**: unconditional evaluation of
`sphericalWhittakerGL` and `effectiveWhittakerVal` on $\mathrm{GL}_3(\mathbb{Q}_p)$ at the
adjoint dominant coweight $(2, 1, 0)$ (`\label{prop:dw-sharpness-and-padic}`). -/
theorem padic_sphericalWhittakerGL_gl3_adjoint_witness (p : ℕ) [Fact p.Prime] (qSqrt : ℂˣ) :
    let ϖ := PadicIwasawa.padicUniformizer p
    let ψ := WhittakerSupport.padicConductorZeroChar p
    let α : Fin 3 → ℂˣ := ![1, 1, 1]
    sphericalWhittakerGL ϖ ψ qSqrt α (PadicIwasawa.coweightDiag ϖ ![2, 1, 0]) =
        ((qSqrt ^ (-4 : ℤ) : ℂˣ) : ℂ) * 8 ∧
      effectiveWhittakerVal qSqrt (![1, 1, 1] : Fin 3 → ℂ) ![2, 1, 0] =
        ((qSqrt ^ (-4 : ℤ) : ℂˣ) : ℂ) * 8 := by
  dsimp only
  have hϖ := PadicIwasawa.isUniformizer_padicUniformizer p
  have hψ : ∀ x ∈ 𝒪[ℚ_[p]],
      (WhittakerSupport.padicConductorZeroChar p) (Multiplicative.ofAdd x) = 1 :=
    fun _ hx =>
      (WhittakerSupport.hasConductorZero_padicConductorZeroChar p).map_ofAdd_mem_integer hx
  have hcast : (![2, 1, 0] : Fin 3 → ℤ) = fun j => ((![2, 1, 0] : Fin 3 → ℕ) j : ℤ) := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · rfl
  have hanti : Antitone (![2, 1, 0] : Fin 3 → ℕ) := by decide
  have hα_coe : (fun j : Fin 3 => ((![1, 1, 1] : Fin 3 → ℂˣ) j : ℂ)) =
      (![1, 1, 1] : Fin 3 → ℂ) := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · rfl
  have hschur : MvPolynomial.eval (![1, 1, 1] : Fin 3 → ℂ)
      (TauCeti.diagramSchurPoly 3 ℂ (YoungDiagram.ofRowLensFin ![2, 1, 0] hanti)) = 8 := by
    have hsw := ShintaniPieri.schurWhittaker_fin_three_adjoint (![1, 1, 1] : Fin 3 → ℂ)
    rw [ShintaniPieri.schurWhittaker_of_antitone _ hanti] at hsw
    rw [hsw]
    norm_num
  have hmod : (PadicIwasawa.borelHalfModulus qSqrt
      (fun j => ((![2, 1, 0] : Fin 3 → ℕ) j : ℤ)) : ℂ) = ((qSqrt ^ (-4 : ℤ) : ℂˣ) : ℂ) := by
    rw [PadicIwasawa.borelHalfModulus_def]
    congr 2
  refine ⟨?_, ?_⟩
  · rw [hcast, sphericalWhittakerGL_coweightDiag_natCast hϖ hψ qSqrt _ ![2, 1, 0] hanti,
      hα_coe, hschur, hmod]
  · rw [hcast, effectiveWhittakerVal_natCast qSqrt _ ![2, 1, 0] hanti, hschur, hmod]

end SharpnessAndPadicWitnesses

end Automorphic.DominantWhittaker

