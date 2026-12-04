/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.KerPsiTwists
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.CyclotomicWachFrobenius
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Perrin-Riou Big Exponential Map and Bloch–Kato Specialization Formulas

This module develops Perrin-Riou's big exponential map in the unramified crystalline and
Tate-twist setting over $\mathbb{Q}_p$, combining the bounded $\psi$-kernel module
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$, the formal differential-Frobenius
lifting operator $\Omega^{\mathrm{form}}_{M, h} = (1 - \Phi_M)^{-1} \circ \Delta_h$, and the
exact specialization maps $\Omega^{\mathrm{spec}}_{M, h, j}$ into $D_{\mathrm{cris}}(M(j))$
and Bloch–Kato exponential / dual exponential cohomology.

## Main Definitions

* `SyntomicRegulator.IwasawaKerPsi`: the Iwasawa analytic module
  $D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$ with its $\Gamma =
  \mathbb{Z}_p^\times$-action
  `iwasawaGammaAct`, $\mathbb{Z}$-indexed cyclotomic differential twists `iwasawaZPowPartial`,
  Iwasawa involution `iwasawaInvolution`, and twist evaluations `iwasawaEvalTwist`.
* `SyntomicRegulator.perrinRiouFormalBigExp`: the formal big exponential map
  $\Omega^{\mathrm{form}}_{M, h} = (1 - \Phi_M)^{-1} \circ \Delta_h$ on
  $D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$.
* `SyntomicRegulator.perrinRiouFactor` and `SyntomicRegulator.perrinRiouSpec`: the canonical
  factorial/sign normalization and specialization operator $\Omega^{\mathrm{spec}}_{M, h, j}$
  interpolating the exponential regime ($h + j \ge 1$) and the dual exponential regime
  ($h + j \le 0$).
* `SyntomicRegulator.perrinRiouBlochKatoExpSpec`: Perrin-Riou specialization factored through
  the canonical quotient exponential `Submodule.liftQ` (and paired via `LinearMap.dualMap`).

## Main Theorems

* `SyntomicRegulator.perrinRiouFormalBigExp_succ`: height-shift formula
  $\Omega^{\mathrm{form}}_{M, h + 1}(g) = (\nabla - h)\,\Omega^{\mathrm{form}}_{M, h}(g)$.
* `SyntomicRegulator.perrinRiouFormalBigExp_tateTwist`: exact Tate-twist compatibility
  $\Omega^{\mathrm{form}}_{M(k), h + k}(g) = \log(1 + X)^k \cdot \Omega^{\mathrm{form}}_{M,
  h}(\partial^k g)$.
* `SyntomicRegulator.perrinRiouSpec_gammaAct` and `SyntomicRegulator.perrinRiouSpec_tateTwist`:
  $\Gamma$-equivariance and exact $\mathbb{Z}$-indexed Tate-twist compatibility
  $\Omega^{\mathrm{spec}}_{M(k), h + k, j}(g) = \Omega^{\mathrm{spec}}_{M, h, j + k}(\partial^k g)$.
* `SyntomicRegulator.perrinRiouSpec_tateDual_pairing` and
  `SyntomicRegulator.perrinRiouBlochKatoDualExpSpec_pairing`: exact Euler-factor and factorial
  cancellation between $(M, h, j)$ and $(M^*(1), 1 - h, -j)$, compatible with the dual exponential
  `(LinearMap.dualMap _).comp B`.
* `SyntomicRegulator.perrinRiouBigExp_tate_witness` and
  `SyntomicRegulator.perrinRiouBigExp_rankTwo_witness`: explicit crystalline weakly-admissible
  non-vacuity witnesses for $\mathbb{Q}_p(1)$ and the rank-two module $D_{1, p}$ at positive
  and nonpositive Tate twists.

## References

* B. Perrin-Riou, *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115 (1994), 81–161.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148 (1998), 485–571.
* L. Berger, *Bloch and Kato's exponential map: three explicit formulas*,
  Doc. Math. Extra Vol. Kazuya Kato (2003), 99–129.
* D. Loeffler and S. L. Zerbes, *Iwasawa theory and $p$-adic $L$-functions over
  $\mathbb{Z}_p^2$-extensions*, Int. J. Number Theory 10 (2014), 2045–2095.
-/

open scoped TensorProduct PowerSeries

namespace SyntomicRegulator

public section

noncomputable section

/-! ### 1. The Iwasawa analytic module $D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi =
  0}$ -/

section IwasawaKerPsiModule

variable (p : ℕ) [hp : Fact p.Prime]
variable (D : Type*) [AddCommGroup D] [Module ℚ_[p] D]

/-- The Iwasawa analytic $\psi = 0$ module
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$
attached to a $\mathbb{Q}_p$-vector space $D$ (such as $D_{\mathrm{cris}}(V)$). -/
abbrev IwasawaKerPsi : Type _ := D ⊗[ℚ_[p]] kerPsiBounded p

private def kerPsiToPowerSeries : kerPsiBounded p →ₗ[ℚ_[p]] ℚ_[p]⟦X⟧ where
  toFun f := (f.1.1 : ℚ_[p]⟦X⟧)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical $\mathbb{Q}_p$-linear embedding
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0} \hookrightarrow
D \otimes_{\mathbb{Q}_p} \mathbb{Q}_p\llbracket X \rrbracket$. -/
def iwasawaKerPsiEmbed : IwasawaKerPsi p D →ₗ[ℚ_[p]] D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧ :=
  TensorProduct.map LinearMap.id (kerPsiToPowerSeries p)

@[simp]
theorem iwasawaKerPsiEmbed_tmul (d : D) (f : kerPsiBounded p) :
    iwasawaKerPsiEmbed p D (d ⊗ₜ[ℚ_[p]] f) = d ⊗ₜ[ℚ_[p]] (f.1.1 : ℚ_[p]⟦X⟧) := by
  rfl

/-- The $\Gamma = \mathbb{Z}_p^\times$-action $\mathrm{id}_D \otimes \sigma_u$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def iwasawaGammaAct (u : ℤ_[p]ˣ) : IwasawaKerPsi p D →ₗ[ℚ_[p]] IwasawaKerPsi p D :=
  TensorProduct.map LinearMap.id (gammaActKerPsi p u).toLinearMap

@[simp]
theorem iwasawaGammaAct_tmul (u : ℤ_[p]ˣ) (d : D) (f : kerPsiBounded p) :
    iwasawaGammaAct p D u (d ⊗ₜ[ℚ_[p]] f) = d ⊗ₜ[ℚ_[p]] gammaActKerPsi p u f := by
  rfl

@[simp]
theorem iwasawaGammaAct_one (g : IwasawaKerPsi p D) :
    iwasawaGammaAct p D 1 g = g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f => simp [gammaActKerPsi_one]
  | add x y ihx ihy => simp [ihx, ihy]

theorem iwasawaGammaAct_mul (u v : ℤ_[p]ˣ) (g : IwasawaKerPsi p D) :
    iwasawaGammaAct p D (u * v) g = iwasawaGammaAct p D u (iwasawaGammaAct p D v g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f => simp [gammaActKerPsi_mul]
  | add x y ihx ihy => simp [ihx, ihy]

/-- The $\mathbb{Z}$-indexed cyclotomic differential twist $\mathrm{id}_D \otimes \partial^j$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def iwasawaZPowPartial (j : ℤ) : IwasawaKerPsi p D →ₗ[ℚ_[p]] IwasawaKerPsi p D :=
  TensorProduct.map LinearMap.id (zpowPartialKerPsi p j).toLinearMap

@[simp]
theorem iwasawaZPowPartial_tmul (j : ℤ) (d : D) (f : kerPsiBounded p) :
    iwasawaZPowPartial p D j (d ⊗ₜ[ℚ_[p]] f) = d ⊗ₜ[ℚ_[p]] zpowPartialKerPsi p j f := by
  rfl

@[simp]
theorem iwasawaZPowPartial_zero (g : IwasawaKerPsi p D) :
    iwasawaZPowPartial p D 0 g = g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f => simp [zpowPartialKerPsi_zero]
  | add x y ihx ihy => simp [ihx, ihy]

theorem iwasawaZPowPartial_add (j₁ j₂ : ℤ) :
    iwasawaZPowPartial p D (j₁ + j₂) =
      (iwasawaZPowPartial p D j₁).comp (iwasawaZPowPartial p D j₂) := by
  apply TensorProduct.ext'
  intro d f
  simp [zpowPartialKerPsi_add_apply]

theorem iwasawaZPowPartial_add_apply (j₁ j₂ : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaZPowPartial p D (j₁ + j₂) g =
      iwasawaZPowPartial p D j₁ (iwasawaZPowPartial p D j₂ g) := by
  rw [iwasawaZPowPartial_add, LinearMap.comp_apply]

/-- For every natural number $k \in \mathbb{N}$, embedding $\partial^k g$ into
$D \otimes_{\mathbb{Q}_p} \mathbb{Q}_p\llbracket X \rrbracket$ matches iterating the formal
Mahler derivation $\partial = (1 + X)\frac{d}{dX}$ $k$ times. -/
theorem iwasawaKerPsiEmbed_zpowPartial_nat (k : ℕ) (g : IwasawaKerPsi p D) :
    iwasawaKerPsiEmbed p D (iwasawaZPowPartial p D (k : ℤ) g) =
      (cyclotomicPartial D)^[k] (iwasawaKerPsiEmbed p D g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [iwasawaZPowPartial_tmul, iwasawaKerPsiEmbed_tmul, zpowPartialKerPsi_ofNat]
    generalize (f.1.1 : ℚ_[p]⟦X⟧) = s
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, cyclotomicPartial_tmul]
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy, map_add]
    clear ihx ihy
    generalize iwasawaKerPsiEmbed p D x = a
    generalize iwasawaKerPsiEmbed p D y = b
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ← ih, map_add]

/-- The Iwasawa involution $\mathrm{id}_D \otimes \iota$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$. -/
def iwasawaInvolution : IwasawaKerPsi p D →ₗ[ℚ_[p]] IwasawaKerPsi p D :=
  TensorProduct.map LinearMap.id (iwasawaInvolutionKerPsi p).toLinearMap

@[simp]
theorem iwasawaInvolution_tmul (d : D) (f : kerPsiBounded p) :
    iwasawaInvolution p D (d ⊗ₜ[ℚ_[p]] f) = d ⊗ₜ[ℚ_[p]] iwasawaInvolutionKerPsi p f := by
  rfl

theorem iwasawaInvolution_involutive (g : IwasawaKerPsi p D) :
    iwasawaInvolution p D (iwasawaInvolution p D g) = g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f => simp [iwasawaInvolutionKerPsi_involutive]
  | add x y ihx ihy => simp [ihx, ihy]

/-- Evaluation at $X = 0$ on $D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$,
sending $d \otimes f \mapsto f(0) \cdot d$. -/
def iwasawaEvalZero : IwasawaKerPsi p D →ₗ[ℚ_[p]] D :=
  (cyclotomicEvalZero D).comp (iwasawaKerPsiEmbed p D)

@[simp]
theorem iwasawaEvalZero_tmul (d : D) (f : kerPsiBounded p) :
    iwasawaEvalZero p D (d ⊗ₜ[ℚ_[p]] f) = PowerSeries.constantCoeff (f.1.1 : ℚ_[p]⟦X⟧) • d := by
  simp [iwasawaEvalZero]

theorem iwasawaEvalZero_eq_cyclotomicEvalZero (g : IwasawaKerPsi p D) :
    iwasawaEvalZero p D g = cyclotomicEvalZero D (iwasawaKerPsiEmbed p D g) := by
  rfl

/-- Twist-$j$ evaluation $g \mapsto (\partial^{-j} g)(0)$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$, supplying the canonical input to
Perrin-Riou's specialization map at Tate twist $j \in \mathbb{Z}$. -/
def iwasawaEvalTwist (j : ℤ) : IwasawaKerPsi p D →ₗ[ℚ_[p]] D :=
  (iwasawaEvalZero p D).comp (iwasawaZPowPartial p D (-j))

theorem iwasawaEvalTwist_def (j : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaEvalTwist p D j g = iwasawaEvalZero p D (iwasawaZPowPartial p D (-j) g) := by
  rfl

@[simp]
theorem iwasawaEvalTwist_tmul (j : ℤ) (d : D) (f : kerPsiBounded p) :
    iwasawaEvalTwist p D j (d ⊗ₜ[ℚ_[p]] f) =
      PowerSeries.constantCoeff ((zpowPartialKerPsi p (-j) f).1.1 : ℚ_[p]⟦X⟧) • d := by
  simp [iwasawaEvalTwist]

/-- $\Gamma$-equivariance of $\partial^k$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$:
$\partial^k(\sigma_u g) = u^k \cdot \sigma_u(\partial^k g)$. -/
theorem iwasawaZPowPartial_gammaAct (u : ℤ_[p]ˣ) (k : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaZPowPartial p D k (iwasawaGammaAct p D u g) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ k • iwasawaGammaAct p D u (iwasawaZPowPartial p D k g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [iwasawaGammaAct_tmul, iwasawaZPowPartial_tmul, gammaActKerPsi_zpowPartial,
      TensorProduct.tmul_smul]
  | add x y ihx ihy => simp [ihx, ihy, smul_add]

/-- Conjugation of $\partial^k$ by the Iwasawa involution $\iota$:
$\iota(\partial^k g) = \partial^{-k}(\iota g)$. -/
theorem iwasawaInvolution_zpowPartial (k : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaInvolution p D (iwasawaZPowPartial p D k g) =
      iwasawaZPowPartial p D (-k) (iwasawaInvolution p D g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f => simp [iwasawaInvolutionKerPsi_zpowPartial]
  | add x y ihx ihy => simp [ihx, ihy]

/-- Conjugation of the $\Gamma$-action by the Iwasawa involution $\iota$:
$\iota(\sigma_u g) = \sigma_{u^{-1}}(\iota g)$. -/
theorem iwasawaInvolution_gammaAct (u : ℤ_[p]ˣ) (g : IwasawaKerPsi p D) :
    iwasawaInvolution p D (iwasawaGammaAct p D u g) =
      iwasawaGammaAct p D u⁻¹ (iwasawaInvolution p D g) := by
  induction g using TensorProduct.inductionOn with
  | tmul d f => simp [iwasawaInvolutionKerPsi_gammaAct]
  | add x y ihx ihy => simp [ihx, ihy]

/-- $\Gamma$-equivariance of twist-$j$ evaluation:
$\mathrm{ev}_{-j}(\sigma_u g) = u^{-j} \cdot \mathrm{ev}_{-j}(g)$. -/
theorem iwasawaEvalTwist_gammaAct (u : ℤ_[p]ˣ) (j : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaEvalTwist p D j (iwasawaGammaAct p D u g) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ (-j) • iwasawaEvalTwist p D j g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [iwasawaGammaAct_tmul, iwasawaEvalTwist_tmul,
      constantCoeff_zpowPartialKerPsi_gammaActKerPsi, mul_smul]
  | add x y ihx ihy => simp [ihx, ihy, smul_add]

/-- Differential twist shift of `iwasawaEvalTwist`:
$\mathrm{ev}_{-j}(\partial^k g) = \mathrm{ev}_{-(j - k)}(g)$. -/
theorem iwasawaEvalTwist_zpowPartial (j k : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaEvalTwist p D j (iwasawaZPowPartial p D k g) = iwasawaEvalTwist p D (j - k) g := by
  rw [iwasawaEvalTwist_def, iwasawaEvalTwist_def, ← iwasawaZPowPartial_add_apply]
  congr 2
  ring

/-- Involution symmetry of `iwasawaEvalTwist`:
$\mathrm{ev}_{-j}(\iota g) = \mathrm{ev}_{j}(g)$. -/
theorem iwasawaEvalTwist_involution (j : ℤ) (g : IwasawaKerPsi p D) :
    iwasawaEvalTwist p D j (iwasawaInvolution p D g) = iwasawaEvalTwist p D (-j) g := by
  induction g using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [iwasawaInvolution_tmul, iwasawaEvalTwist_tmul,
      constantCoeff_zpowPartialKerPsi_iwasawaInvolutionKerPsi, neg_neg]
  | add x y ihx ihy => simp [ihx, ihy]

end IwasawaKerPsiModule

/-! ### 2. Formal Perrin-Riou Big Exponential Map $\Omega^{\mathrm{form}}_{M, h}$ -/

section FormalBigExp

variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplication by $\log(1 + X)^k$ on
$D \otimes_{\mathbb{Q}_p} \mathbb{Q}_p\llbracket X \rrbracket$,
representing the canonical Fontaine Tate-twist shift $t^k$ in logarithmic coordinates. -/
def cyclotomicLogPowMul (D : Type*) [AddCommGroup D] [Module ℚ_[p] D] (k : ℕ) :
    D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧ →ₗ[ℚ_[p]] D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧ :=
  TensorProduct.map LinearMap.id (LinearMap.mulLeft ℚ_[p] (PowerSeries.log ℚ_[p] ^ k))

variable {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]

@[simp]
theorem cyclotomicLogPowMul_tmul (k : ℕ) (d : D) (f : ℚ_[p]⟦X⟧) :
    cyclotomicLogPowMul D k (d ⊗ₜ[ℚ_[p]] f) = d ⊗ₜ[ℚ_[p]] (PowerSeries.log ℚ_[p] ^ k * f) := by
  rfl

/-- Compatibility of the Frobenius on the Tate twist $M(k)$ with multiplication by $\log(1 + X)^k$:
$\Phi_{M(k)}(\log(1 + X)^k \cdot H) = \log(1 + X)^k \cdot \Phi_M(H)$. -/
theorem cyclotomicFrob_tateTwist_logPowMul
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (k : ℕ) (hp0 : (p : ℚ_[p]) ≠ 0) (H : D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧) :
    cyclotomicFrob (tateTwist M (k : ℤ) hp0) (cyclotomicLogPowMul D k H) =
      cyclotomicLogPowMul D k (cyclotomicFrob M H) := by
  induction H using TensorProduct.inductionOn with
  | tmul d f =>
    simp only [cyclotomicLogPowMul_tmul, cyclotomicFrob_tmul, tateTwist_frobenius_apply,
      map_mul, map_pow, frobSeries_log, smul_pow]
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_mul_assoc, TensorProduct.tmul_smul,
      smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hp0), one_smul]
  | add x y ihx ihy => simp [ihx, ihy]

theorem cyclotomicLogCoeff_logPowMul_of_lt (k : ℕ) {n : ℕ} (hn : n < k)
    (H : D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧) :
    cyclotomicLogCoeff D n (cyclotomicLogPowMul D k H) = 0 := by
  induction H using TensorProduct.inductionOn with
  | tmul d f =>
    have hcoeff : PowerSeries.coeff n (PowerSeries.X ^ k * expCoordEquiv ℚ_[p] f) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : x.1 ≠ k := by
        have hsum := Finset.mem_antidiagonal.mp hx
        omega
      simp [PowerSeries.coeff_X_pow, hne]
    simp only [cyclotomicLogPowMul_tmul, cyclotomicLogCoeff_tmul, map_mul, map_pow,
      expCoordEquiv_log, hcoeff, zero_smul]
  | add x y ihx ihy => simp [ihx, ihy]

theorem cyclotomicLogCoeff_logPowMul_of_ge (k : ℕ) {n : ℕ} (hn : k ≤ n)
    (H : D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧) :
    cyclotomicLogCoeff D n (cyclotomicLogPowMul D k H) = cyclotomicLogCoeff D (n - k) H := by
  induction H using TensorProduct.inductionOn with
  | tmul d f =>
    have hcoeff : PowerSeries.coeff n (PowerSeries.X ^ k * expCoordEquiv ℚ_[p] f) =
        PowerSeries.coeff (n - k) (expCoordEquiv ℚ_[p] f) := by
      have hsub : n = n - k + k := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hsub]
      rw [mul_comm, PowerSeries.coeff_mul_X_pow]
    simp only [cyclotomicLogPowMul_tmul, cyclotomicLogCoeff_tmul, map_mul, map_pow,
      expCoordEquiv_log, hcoeff]
  | add x y ihx ihy => simp [ihx, ihy]

variable [FiniteDimensional ℚ_[p] D]

/-- The formal Perrin-Riou big exponential map
$\Omega^{\mathrm{form}}_{M, h}(g) = (1 - \Phi_M)^{-1}(\Delta_h(g))$ on
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$ for a finite-dimensional
filtered $(\varphi, N)$-module $M$ and height $h \in \mathbb{N}$. -/
def perrinRiouFormalBigExp
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ))) :
    IwasawaKerPsi p D →ₗ[ℚ_[p]] D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧ :=
  (oneSubFrobInv M h hinv).comp ((cyclotomicDelta D h).comp (iwasawaKerPsiEmbed p D))

theorem perrinRiouFormalBigExp_apply
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (g : IwasawaKerPsi p D) :
    perrinRiouFormalBigExp M h hinv g =
      oneSubFrobInv M h hinv (cyclotomicDelta D h (iwasawaKerPsiEmbed p D g)) := by
  rfl

/-- Exact Frobenius equation satisfied by $\Omega^{\mathrm{form}}_{M, h}$:
$(1 - \Phi_M)(\Omega^{\mathrm{form}}_{M, h}(g)) = \Delta_h(g)$. -/
theorem one_sub_frob_perrinRiouFormalBigExp
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (g : IwasawaKerPsi p D) :
    perrinRiouFormalBigExp M h hinv g - cyclotomicFrob M (perrinRiouFormalBigExp M h hinv g) =
      cyclotomicDelta D h (iwasawaKerPsiEmbed p D g) :=
  one_sub_frob_oneSubFrobInv M h hinv fun n hn ↦
    cyclotomicLogCoeff_delta_eq_zero_of_lt D h n hn _

theorem cyclotomicLogCoeff_perrinRiouFormalBigExp_of_lt
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {n : ℕ} (hn : n < h) (g : IwasawaKerPsi p D) :
    cyclotomicLogCoeff D n (perrinRiouFormalBigExp M h hinv g) = 0 :=
  cyclotomicLogCoeff_oneSubFrobInv_of_lt M h hinv hn _

theorem cyclotomicLogCoeff_perrinRiouFormalBigExp_of_ge
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {n : ℕ} (hn : h ≤ n) (g : IwasawaKerPsi p D) :
    cyclotomicLogCoeff D n (perrinRiouFormalBigExp M h hinv g) =
      (n.descFactorial h : ℚ_[p]) •
        (LinearEquiv.ofBijective _ (hinv n hn)).symm
          (cyclotomicLogCoeff D n (iwasawaKerPsiEmbed p D g)) := by
  rw [perrinRiouFormalBigExp_apply, cyclotomicLogCoeff_oneSubFrobInv_of_ge M h hinv hn,
    cyclotomicLogCoeff_delta, map_smul]

private theorem factorial_sub_mul_descFactorial {n h : ℕ} (hn : h ≤ n) :
    (n - h).factorial * n.descFactorial h = n.factorial := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hle : h ≤ n := Nat.le_of_succ_le hn
    have hpos : 0 < n - h := Nat.sub_pos_of_lt hn
    have hsub : n - (h + 1) = n - h - 1 := by omega
    rw [Nat.descFactorial_succ, ← mul_assoc, hsub, mul_comm (n - h - 1).factorial (n - h),
      Nat.mul_factorial_pred hpos.ne', ih hle]

/-- Exact factorial relation between the $n$-th logarithmic Taylor coefficient of
$\Omega^{\mathrm{form}}_{M, h}(g)$ and the $n$-th Mahler evaluation $(\partial^n g)(0)$:
$(n - h)! \cdot [t^n]\,\Omega^{\mathrm{form}}_{M, h}(g) = (1 - p^n \varphi_D)^{-1}((\partial^n
g)(0))$
for all $n \ge h$. -/
theorem factorial_smul_cyclotomicLogCoeff_perrinRiouFormalBigExp
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    {n : ℕ} (hn : h ≤ n) (g : IwasawaKerPsi p D) :
    ((n - h).factorial : ℚ_[p]) • cyclotomicLogCoeff D n (perrinRiouFormalBigExp M h hinv g) =
      (LinearEquiv.ofBijective _ (hinv n hn)).symm
        (iwasawaEvalZero p D (iwasawaZPowPartial p D (n : ℤ) g)) := by
  rw [cyclotomicLogCoeff_perrinRiouFormalBigExp_of_ge M h hinv hn, smul_smul,
    iwasawaEvalZero_eq_cyclotomicEvalZero, iwasawaKerPsiEmbed_zpowPartial_nat,
    cyclotomicEvalZero_iterate_partial, map_smul]
  have hfac : ((n - h).factorial : ℚ_[p]) * (n.descFactorial h : ℚ_[p]) =
      (n.factorial : ℚ_[p]) := by
    exact_mod_cast factorial_sub_mul_descFactorial hn
  rw [hfac]

/-- Height-shift identity for the formal big exponential map:
$\Omega^{\mathrm{form}}_{M, h + 1}(g) = (\nabla - h)\,\Omega^{\mathrm{form}}_{M, h}(g)$. -/
theorem perrinRiouFormalBigExp_succ
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h : ℕ) (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (hinv' : ∀ n ≥ h + 1, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (g : IwasawaKerPsi p D) :
    perrinRiouFormalBigExp M (h + 1) hinv' g =
      (cyclotomicNabla D - (h : ℚ_[p]) • LinearMap.id :
          D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧ →ₗ[ℚ_[p]] D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧)
        (perrinRiouFormalBigExp M h hinv g) :=
  oneSubFrobInv_delta_comm_nabla M h hinv hinv' (iwasawaKerPsiEmbed p D g)

omit [FiniteDimensional ℚ_[p] D] in
private theorem iterate_cyclotomicPartial_tmul (k : ℕ) (d : D) (f : ℚ_[p]⟦X⟧) :
    (cyclotomicPartial D)^[k] (d ⊗ₜ[ℚ_[p]] f) =
      d ⊗ₜ[ℚ_[p]] (PowerSeries.mahlerDerivation ℚ_[p])^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cyclotomicPartial_tmul]

omit [FiniteDimensional ℚ_[p] D] in
private theorem iterate_cyclotomicPartial_add (k : ℕ) (x y : D ⊗[ℚ_[p]] ℚ_[p]⟦X⟧) :
    (cyclotomicPartial D)^[k] (x + y) =
      (cyclotomicPartial D)^[k] x + (cyclotomicPartial D)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

/-- Exact Tate-twist compatibility of the formal Perrin-Riou big exponential map:
$\Omega^{\mathrm{form}}_{M(k), h + k}(g) =
  \log(1 + X)^k \cdot \Omega^{\mathrm{form}}_{M, h}(\partial^k g)$. -/
theorem perrinRiouFormalBigExp_tateTwist
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h k : ℕ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hinv : ∀ n ≥ h, Function.Bijective (eulerFactorPos M (n : ℤ)))
    (hinvTwist : ∀ n ≥ h + k, Function.Bijective (eulerFactorPos (tateTwist M (k : ℤ) hp0) (n : ℤ)))
    (g : IwasawaKerPsi p D) :
    perrinRiouFormalBigExp (tateTwist M (k : ℤ) hp0) (h + k) hinvTwist g =
      cyclotomicLogPowMul D k (perrinRiouFormalBigExp M h hinv (iwasawaZPowPartial p D (k : ℤ) g))
        := by
  symm
  apply oneSubFrobInv_unique (tateTwist M (k : ℤ) hp0) (h + k) hinvTwist
  · rw [cyclotomicFrob_tateTwist_logPowMul, ← map_sub, one_sub_frob_perrinRiouFormalBigExp,
      iwasawaKerPsiEmbed_zpowPartial_nat]
    simp only [LinearMap.comp_apply]
    generalize iwasawaKerPsiEmbed p D g = s
    induction s using TensorProduct.inductionOn with
    | tmul d f =>
      rw [iterate_cyclotomicPartial_tmul, cyclotomicDelta_tmul, cyclotomicLogPowMul_tmul,
        cyclotomicDelta_tmul, mellinDelta_eq_log_pow_mul_iterate_mahlerDerivation,
        mellinDelta_eq_log_pow_mul_iterate_mahlerDerivation,
        ← mul_assoc, ← pow_add, add_comm k h, ← Function.iterate_add_apply]
    | add x y ihx ihy =>
      rw [iterate_cyclotomicPartial_add, map_add, map_add, map_add, ihx, ihy]
  · intro n hn
    by_cases hnk : n < k
    · exact cyclotomicLogCoeff_logPowMul_of_lt k hnk _
    · rw [cyclotomicLogCoeff_logPowMul_of_ge k (not_lt.mp hnk)]
      exact cyclotomicLogCoeff_perrinRiouFormalBigExp_of_lt M h hinv (by omega) _

end FormalBigExp

/-! ### 3. Perrin-Riou Specialization Maps and Bloch–Kato Compatibility -/

section Specialization

variable (p : ℕ) [hp : Fact p.Prime]

/-- The canonical Perrin-Riou factorial/sign normalization factor at height $h \in \mathbb{Z}$
and Tate twist $j \in \mathbb{Z}$:
$(h + j - 1)!$ in the exponential regime ($h + j \ge 1$) and
$(-1)^{-h - j} / (-h - j)!$ in the dual exponential regime ($h + j \le 0$). -/
def perrinRiouFactor (h j : ℤ) : ℚ_[p] :=
  if 1 ≤ h + j then
    (((h + j - 1).toNat.factorial : ℕ) : ℚ_[p])
  else
    (-1 : ℚ_[p]) ^ (-h - j).toNat / (((-h - j).toNat.factorial : ℕ) : ℚ_[p])

theorem perrinRiouFactor_of_pos {h j : ℤ} (hhj : 1 ≤ h + j) :
    perrinRiouFactor p h j = (((h + j - 1).toNat.factorial : ℕ) : ℚ_[p]) := by
  simp [perrinRiouFactor, hhj]

theorem perrinRiouFactor_of_nonpos {h j : ℤ} (hhj : h + j ≤ 0) :
    perrinRiouFactor p h j =
      (-1 : ℚ_[p]) ^ (-h - j).toNat / (((-h - j).toNat.factorial : ℕ) : ℚ_[p]) := by
  have hnot : ¬ (1 ≤ h + j) := by omega
  simp [perrinRiouFactor, hnot]

theorem perrinRiouFactor_ne_zero (h j : ℤ) : perrinRiouFactor p h j ≠ 0 := by
  unfold perrinRiouFactor
  split_ifs with h1
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · exact div_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem perrinRiouFactor_add_twist (h j k : ℤ) :
    perrinRiouFactor p (h + k) j = perrinRiouFactor p h (j + k) := by
  unfold perrinRiouFactor
  have hsum : h + k + j = h + (j + k) := by ring
  have hneg : -(h + k) - j = -h - (j + k) := by ring
  rw [hsum, hneg]

theorem perrinRiouFactor_succ_of_pos {h j : ℤ} (hhj : 1 ≤ h + j) :
    perrinRiouFactor p (h + 1) j = ((h + j : ℤ) : ℚ_[p]) * perrinRiouFactor p h j := by
  rw [perrinRiouFactor_of_pos p (by omega), perrinRiouFactor_of_pos p hhj]
  have hn : (h + 1 + j - 1).toNat = (h + j - 1).toNat + 1 := by omega
  rw [hn, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  have hcast : ((h + j - 1).toNat + 1 : ℕ) = (h + j).toNat := by omega
  rw [hcast]
  have hnonneg : 0 ≤ h + j := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]

theorem perrinRiouFactor_succ_of_le_neg_one {h j : ℤ} (hhj : h + j ≤ -1) :
    perrinRiouFactor p (h + 1) j = ((h + j : ℤ) : ℚ_[p]) * perrinRiouFactor p h j := by
  rw [perrinRiouFactor_of_nonpos p (by omega), perrinRiouFactor_of_nonpos p (by omega)]
  set m : ℕ := (-(h + 1) - j).toNat with hm_def
  have hpred : (-h - j).toNat = m + 1 := by omega
  have hhj_eq : ((h + j : ℤ) : ℚ_[p]) = -(((m + 1 : ℕ) : ℚ_[p])) := by
    have : h + j = -((m + 1 : ℕ) : ℤ) := by omega
    rw [this]; push_cast; rfl
  rw [hpred, hhj_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hm1_ne : (((m + 1 : ℕ) : ℚ_[p])) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac_ne : ((m.factorial : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1_ne, hfac_ne]

/-- The duality sign $\varepsilon(h, j) \in \{\pm 1\}$ arising from pairing the Perrin-Riou
normalization factors at $(1 - h, -j)$ and $(h, j)$. -/
def perrinRiouDualSign (h j : ℤ) : ℚ_[p] :=
  if 1 ≤ h + j then
    (-1 : ℚ_[p]) ^ (h + j - 1).toNat
  else
    (-1 : ℚ_[p]) ^ (-h - j).toNat

theorem perrinRiouDualSign_of_pos {h j : ℤ} (hhj : 1 ≤ h + j) :
    perrinRiouDualSign p h j = (-1 : ℚ_[p]) ^ (h + j - 1).toNat := by
  simp [perrinRiouDualSign, hhj]

theorem perrinRiouDualSign_of_nonpos {h j : ℤ} (hhj : h + j ≤ 0) :
    perrinRiouDualSign p h j = (-1 : ℚ_[p]) ^ (-h - j).toNat := by
  have hnot : ¬ (1 ≤ h + j) := by omega
  simp [perrinRiouDualSign, hnot]

theorem perrinRiouDualSign_sq (h j : ℤ) : perrinRiouDualSign p h j ^ 2 = 1 := by
  unfold perrinRiouDualSign
  split_ifs <;> rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem perrinRiouDualSign_ne_zero (h j : ℤ) : perrinRiouDualSign p h j ≠ 0 := by
  intro h0
  have hsq := perrinRiouDualSign_sq p h j
  rw [h0, zero_pow (by norm_num)] at hsq
  exact zero_ne_one hsq

/-- Exact factorial cancellation between dual heights and twists $(1 - h, -j)$ and $(h, j)$:
`perrinRiouFactor p (1 - h) (-j) * perrinRiouFactor p h j = perrinRiouDualSign p h j`. -/
theorem perrinRiouFactor_dual_mul (h j : ℤ) :
    perrinRiouFactor p (1 - h) (-j) * perrinRiouFactor p h j = perrinRiouDualSign p h j := by
  by_cases hhj : 1 ≤ h + j
  · rw [perrinRiouFactor_of_nonpos p (by omega), perrinRiouFactor_of_pos p hhj,
      perrinRiouDualSign_of_pos p hhj]
    have heq : -(1 - h) - (-j) = h + j - 1 := by ring
    rw [heq]
    have hfac : (((h + j - 1).toNat.factorial : ℕ) : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact div_mul_cancel₀ _ hfac
  · push Not at hhj
    have hle : h + j ≤ 0 := by omega
    rw [perrinRiouFactor_of_pos p (by omega), perrinRiouFactor_of_nonpos p hle,
      perrinRiouDualSign_of_nonpos p hle]
    have heq : 1 - h + -j - 1 = -h - j := by ring
    rw [heq]
    have hfac : (((-h - j).toNat.factorial : ℕ) : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_div_cancel₀ _ hfac

variable {p}
variable {D : Type*} [AddCommGroup D] [Module ℚ_[p] D]

/-- Exact Tate-twist shift of the Perrin-Riou local Euler factor operator:
$E_{M(k), j} = E_{M, j + k}$ for all $j, k \in \mathbb{Z}$. -/
theorem perrinRiouEulerOp_tateTwist
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (k j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij' : Function.Bijective (eulerFactorPos (tateTwist (tateTwist M k hp0) j hp0) 0))
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M (j + k) hp0) 0)) :
    perrinRiouEulerOp (tateTwist M k hp0) j hp0 hbij' = perrinRiouEulerOp M (j + k) hp0 hbij := by
  have hM : tateTwist (tateTwist M k hp0) j hp0 = tateTwist M (j + k) hp0 := by
    rw [tateTwist_add, add_comm]
  ext v
  simp only [perrinRiouEulerOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hsymm :
      (LinearEquiv.ofBijective _ hbij').symm v = (LinearEquiv.ofBijective _ hbij).symm v := by
    apply hbij.1
    have h1 : eulerFactorPos (tateTwist M (j + k) hp0) 0
        ((LinearEquiv.ofBijective _ hbij').symm v) = v := by
      rw [← hM]
      exact (LinearEquiv.ofBijective _ hbij').apply_symm_apply v
    have h2 : eulerFactorPos (tateTwist M (j + k) hp0) 0
        ((LinearEquiv.ofBijective _ hbij).symm v) = v :=
      (LinearEquiv.ofBijective _ hbij).apply_symm_apply v
    exact h1.trans h2.symm
  rw [hsymm, hM]

/-- Perrin-Riou specialization operator $\Omega^{\mathrm{spec}}_{M, h, j}$ from
$D \otimes_{\mathbb{Q}_p} \Lambda_{\mathbb{Q}_p}^{\psi = 0}$ into $D_{\mathrm{cris}}(M(j))$:
$$g \longmapsto c_{h, j} \cdot E_{M, j}\bigl((\partial^{-j} g)(0)\bigr),$$
interpolating the Bloch–Kato exponential regime ($h + j \ge 1$) and the dual exponential regime
($h + j \le 0$). -/
def perrinRiouSpec
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0)) :
    IwasawaKerPsi p D →ₗ[ℚ_[p]] D :=
  perrinRiouFactor p h j • ((perrinRiouEulerOp M j hp0 hbij).comp (iwasawaEvalTwist p D j))

theorem perrinRiouSpec_apply
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (g : IwasawaKerPsi p D) :
    perrinRiouSpec M h j hp0 hbij g =
      perrinRiouFactor p h j • perrinRiouEulerOp M j hp0 hbij (iwasawaEvalTwist p D j g) := by
  rfl

/-- $\Gamma$-equivariance of Perrin-Riou's specialization map:
$\Omega^{\mathrm{spec}}_{M, h, j}(\sigma_u g) =
  u^{-j} \cdot \Omega^{\mathrm{spec}}_{M, h, j}(g)$. -/
theorem perrinRiouSpec_gammaAct
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (u : ℤ_[p]ˣ) (g : IwasawaKerPsi p D) :
    perrinRiouSpec M h j hp0 hbij (iwasawaGammaAct p D u g) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ (-j) • perrinRiouSpec M h j hp0 hbij g := by
  rw [perrinRiouSpec_apply, perrinRiouSpec_apply, iwasawaEvalTwist_gammaAct, map_smul, smul_comm]

/-- Exact $\mathbb{Z}$-indexed Tate-twist compatibility of Perrin-Riou's specialization map:
$\Omega^{\mathrm{spec}}_{M(k), h + k, j}(g) =
  \Omega^{\mathrm{spec}}_{M, h, j + k}(\partial^k g)$. -/
theorem perrinRiouSpec_tateTwist
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j k : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij' : Function.Bijective (eulerFactorPos (tateTwist (tateTwist M k hp0) j hp0) 0))
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M (j + k) hp0) 0))
    (g : IwasawaKerPsi p D) :
    perrinRiouSpec (tateTwist M k hp0) (h + k) j hp0 hbij' g =
      perrinRiouSpec M h (j + k) hp0 hbij (iwasawaZPowPartial p D k g) := by
  rw [perrinRiouSpec_apply, perrinRiouSpec_apply, perrinRiouFactor_add_twist,
    perrinRiouEulerOp_tateTwist M k j hp0 hbij' hbij, iwasawaEvalTwist_zpowPartial,
    add_sub_cancel_right]

theorem perrinRiouSpec_succ_of_pos
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {h j : ℤ} (hhj : 1 ≤ h + j) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (g : IwasawaKerPsi p D) :
    perrinRiouSpec M (h + 1) j hp0 hbij g =
      ((h + j : ℤ) : ℚ_[p]) • perrinRiouSpec M h j hp0 hbij g := by
  rw [perrinRiouSpec_apply, perrinRiouSpec_apply, perrinRiouFactor_succ_of_pos p hhj, mul_smul]

theorem perrinRiouSpec_succ_of_le_neg_one
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {h j : ℤ} (hhj : h + j ≤ -1) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (g : IwasawaKerPsi p D) :
    perrinRiouSpec M (h + 1) j hp0 hbij g =
      ((h + j : ℤ) : ℚ_[p]) • perrinRiouSpec M h j hp0 hbij g := by
  rw [perrinRiouSpec_apply, perrinRiouSpec_apply, perrinRiouFactor_succ_of_le_neg_one p hhj,
    mul_smul]

/-- Bloch–Kato exponential specialization of Perrin-Riou's map into $H^1$, factoring through
the canonical quotient exponential `Submodule.liftQ fil0 δ hfil`. -/
def perrinRiouBlochKatoExpSpec {H1 : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (fil0 : Submodule ℚ_[p] D) (δ : D →ₗ[ℚ_[p]] H1) (hfil : fil0 ≤ LinearMap.ker δ) :
    IwasawaKerPsi p D →ₗ[ℚ_[p]] H1 :=
  (Submodule.liftQ fil0 δ hfil).comp
    ((Submodule.mkQ fil0).comp (perrinRiouSpec M h j hp0 hbij))

theorem perrinRiouBlochKatoExpSpec_apply {H1 : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (fil0 : Submodule ℚ_[p] D) (δ : D →ₗ[ℚ_[p]] H1) (hfil : fil0 ≤ LinearMap.ker δ)
    (g : IwasawaKerPsi p D) :
    perrinRiouBlochKatoExpSpec M h j hp0 hbij fil0 δ hfil g =
      Submodule.liftQ fil0 δ hfil
        (Submodule.Quotient.mk (perrinRiouSpec M h j hp0 hbij g)) := by
  rfl

/-- Exact Bloch–Kato exponential specialization formula in the positive regime ($h + j \ge 1$):
$$\Omega^{\mathrm{BK}}_{M, h, j}(g) =
  (h + j - 1)! \cdot \exp_{M(j)}\bigl([E_{M, j}((\partial^{-j} g)(0))]\bigr).$$ -/
theorem perrinRiouBlochKatoExpSpec_of_pos {H1 : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    {h j : ℤ} (hhj : 1 ≤ h + j) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (fil0 : Submodule ℚ_[p] D) (δ : D →ₗ[ℚ_[p]] H1) (hfil : fil0 ≤ LinearMap.ker δ)
    (g : IwasawaKerPsi p D) :
    perrinRiouBlochKatoExpSpec M h j hp0 hbij fil0 δ hfil g =
      (((h + j - 1).toNat.factorial : ℕ) : ℚ_[p]) •
        Submodule.liftQ fil0 δ hfil
          (Submodule.Quotient.mk (perrinRiouEulerOp M j hp0 hbij (iwasawaEvalTwist p D j g))) := by
  rw [perrinRiouBlochKatoExpSpec_apply, perrinRiouSpec_apply, perrinRiouFactor_of_pos p hhj,
    Submodule.liftQ_apply, Submodule.liftQ_apply, map_smul]

theorem perrinRiouBlochKatoExpSpec_gammaAct {H1 : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (fil0 : Submodule ℚ_[p] D) (δ : D →ₗ[ℚ_[p]] H1) (hfil : fil0 ≤ LinearMap.ker δ)
    (u : ℤ_[p]ˣ) (g : IwasawaKerPsi p D) :
    perrinRiouBlochKatoExpSpec M h j hp0 hbij fil0 δ hfil (iwasawaGammaAct p D u g) =
      ((u : ℤ_[p]) : ℚ_[p]) ^ (-j) •
        perrinRiouBlochKatoExpSpec M h j hp0 hbij fil0 δ hfil g := by
  rw [perrinRiouBlochKatoExpSpec_apply, perrinRiouBlochKatoExpSpec_apply, perrinRiouSpec_gammaAct,
    Submodule.liftQ_apply, Submodule.liftQ_apply, map_smul]

/-- Exact Euler-factor and factorial cancellation when pairing Perrin-Riou specializations for
$(M^*(1), 1 - h, -j)$ and $(M, h, j)$:
$$\bigl\langle \Omega^{\mathrm{spec}}_{M^*(1), 1 - h, -j}(g^*),\;
\Omega^{\mathrm{spec}}_{M, h, j}(g) \bigr\rangle_{D^*, D}
= \varepsilon(h, j) \cdot \bigl\langle \mathrm{ev}_j(g^*),\; \mathrm{ev}_{-j}(g) \bigr\rangle_{D^*,
  D}.$$ -/
theorem perrinRiouSpec_tateDual_pairing [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    (perrinRiouSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual gDual)
        (perrinRiouSpec M h j hp0 hbij g) =
      perrinRiouDualSign p h j *
        (iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) gDual) (iwasawaEvalTwist p D j g) := by
  rw [perrinRiouSpec_apply, perrinRiouSpec_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, perrinRiouFactor_dual_mul,
    tateDualPhiModule_eulerOp_adjoint M j hp0 hbij hbijDual]

/-- Involution form of `perrinRiouSpec_tateDual_pairing`: both sides are evaluated at the same
twist $-j$ after applying the Iwasawa involution $\iota$ to $g$. -/
theorem perrinRiouSpec_tateDual_pairing_involution [FiniteDimensional ℚ_[p] D]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) (g : IwasawaKerPsi p D) :
    (perrinRiouSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual gDual)
        (perrinRiouSpec M h j hp0 hbij g) =
      perrinRiouDualSign p h j *
        (iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) gDual)
          (iwasawaEvalTwist p D (-j) (iwasawaInvolution p D g)) := by
  rw [perrinRiouSpec_tateDual_pairing, iwasawaEvalTwist_involution, neg_neg]

/-- Compatibility of the dual exponential `(LinearMap.dualMap _).comp B` with Perrin-Riou
specialization: if a local cohomology class $z \in H^1$ satisfies the dual exponential formula
$\exp^*_{M(j)}(z)(\ell) = \langle \ell,\, \Omega^{\mathrm{spec}}_{M, h, j}(g) \rangle$
relative to a local Tate pairing $B : H^1 \times H^1_{\mathrm{dual}} \to \mathbb{Q}_p$, then
pairing $z$ against $\Omega^{\mathrm{BK}}_{M^*(1), 1 - h, -j}(g^*)$ cancels all Euler factors
and factorials up to $\varepsilon(h, j)$. -/
theorem perrinRiouBlochKatoDualExpSpec_pairing [FiniteDimensional ℚ_[p] D]
    {H1 H1Dual : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    [AddCommGroup H1Dual] [Module ℚ_[p] H1Dual]
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] D)
    (h j : ℤ) (hp0 : (p : ℚ_[p]) ≠ 0)
    (hbij : Function.Bijective (eulerFactorPos (tateTwist M j hp0) 0))
    (hbijDual :
      Function.Bijective (eulerFactorPos (tateTwist (tateDualPhiModule M hp0) (-j) hp0) 0))
    (B : H1 →ₗ[ℚ_[p]] H1Dual →ₗ[ℚ_[p]] ℚ_[p])
    (fil0Dual : Submodule ℚ_[p] (Module.Dual ℚ_[p] D))
    (δDual : Module.Dual ℚ_[p] D →ₗ[ℚ_[p]] H1Dual)
    (hfilDual : fil0Dual ≤ LinearMap.ker δDual)
    {z : H1} {g : IwasawaKerPsi p D}
    (hdual : ∀ ℓ : Module.Dual ℚ_[p] D,
      ((LinearMap.dualMap (Submodule.liftQ fil0Dual δDual hfilDual)).comp B) z
          (Submodule.Quotient.mk ℓ) =
        ℓ (perrinRiouSpec M h j hp0 hbij g))
    (gDual : IwasawaKerPsi p (Module.Dual ℚ_[p] D)) :
    B z (perrinRiouBlochKatoExpSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual
          fil0Dual δDual hfilDual gDual) =
      perrinRiouDualSign p h j *
        (iwasawaEvalTwist p (Module.Dual ℚ_[p] D) (-j) gDual) (iwasawaEvalTwist p D j g) := by
  have hspec := hdual (perrinRiouSpec (tateDualPhiModule M hp0) (1 - h) (-j) hp0 hbijDual gDual)
  rw [LinearMap.comp_apply, LinearMap.dualMap_apply] at hspec
  rw [perrinRiouBlochKatoExpSpec_apply, hspec, perrinRiouSpec_tateDual_pairing]

end Specialization

/-! ### 4. Instantiated Non-Vacuity Witnesses ($\mathbb{Q}_p(1)$ and Rank-Two $D_{1, p}$) -/

section Witnesses

private theorem padic_zpow_ne_one' (p : ℕ) [hp : Fact p.Prime] {k : ℤ} (hk : k ≠ 0) :
    (p : ℚ_[p]) ^ k ≠ 1 := by
  intro h
  have hnorm : ‖(p : ℚ_[p]) ^ k‖ = ‖(1 : ℚ_[p])‖ := congrArg norm h
  rw [norm_zpow, Padic.norm_p, norm_one] at hnorm
  have h1 : ((p : ℝ)⁻¹) ^ k = 1 := hnorm
  rw [inv_zpow'] at h1
  have hgt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hne : (p : ℝ) ^ (-k) ≠ 1 := by
    rcases lt_or_gt_of_ne (neg_ne_zero.mpr hk) with hlt | hgt0
    · exact ne_of_lt (zpow_lt_one_of_neg₀ hgt hlt)
    · exact ne_of_gt (one_lt_zpow₀ hgt hgt0)
  exact hne h1

private theorem bijective_one_sub_smul_id' {K : Type*} [Field K] {c : K} (hc : 1 - c ≠ 0) :
    Function.Bijective (LinearMap.id - c • LinearMap.id : K →ₗ[K] K) := by
  have happ : ∀ x : K, (LinearMap.id - c • LinearMap.id : K →ₗ[K] K) x = (1 - c) * x := fun x ↦ by
    simp [sub_mul]
  constructor
  · intro x y hxy; rw [happ, happ] at hxy; exact mul_left_cancel₀ hc hxy
  · intro y; exact ⟨(1 - c)⁻¹ * y, by rw [happ, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩

private theorem coe_unitsZPowCharacter (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) (k : ℤ) :
    ((unitsZPowCharacter p k u : ℤ_[p]) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) ^ k := by
  have hchar : unitsZPowCharacter p k u = ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]) :=
    unitsZPowCharacter_apply p k u
  rw [hchar]
  have hmap := congrArg (Units.val : ℚ_[p]ˣ → ℚ_[p])
    (map_zpow (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom) u k)
  rw [Units.val_zpow_eq_zpow_val] at hmap
  exact hmap

/-- Explicit non-vacuity witness for Perrin-Riou's big exponential map on the Tate module
$\mathbb{Q}_p(1)$ ($h = 1$) at $g = 1 \otimes \delta_{1 + p}$: verifies exact nonzero
specializations in both the exponential regime ($j = 2$) and the dual exponential regime
($j = -2$), together with the $n = 2$ formal logarithmic Taylor coefficient. -/
theorem perrinRiouBigExp_tate_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0) (u : ℤ_[p]ˣ)
      (hbij2 : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) 2 hp0) 0))
      (hbijNeg2 : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) (-2) hp0) 0))
      (hinv : ∀ n : ℕ, n ≥ 2 → Function.Bijective (eulerFactorPos (tatePhiModule p 1) (n : ℤ))),
      (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let g : IwasawaKerPsi p ℚ_[p] :=
        (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      perrinRiouSpec (tatePhiModule p 1) 1 2 hp0 hbij2 g =
        2 * ((1 - (p : ℚ_[p]) ^ (2 : ℤ)) / (1 - (p : ℚ_[p]) ^ (-3 : ℤ))) *
          (1 + (p : ℚ_[p])) ^ (-2 : ℤ) ∧
      perrinRiouSpec (tatePhiModule p 1) 1 2 hp0 hbij2 g ≠ 0 ∧
      perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbijNeg2 g =
        -(((1 - (p : ℚ_[p]) ^ (-2 : ℤ)) / (1 - (p : ℚ_[p]))) *
          (1 + (p : ℚ_[p])) ^ (2 : ℤ)) ∧
      perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbijNeg2 g ≠ 0 ∧
      cyclotomicLogCoeff ℚ_[p] 2 (perrinRiouFormalBigExp (tatePhiModule p 1) 2 hinv g) =
        (1 - (p : ℚ_[p]))⁻¹ * (1 + (p : ℚ_[p])) ^ (2 : ℤ) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rcases kerPsiTwists_dirac_witness p with ⟨u, hu_int, -⟩
  have hu_val : ((u : ℤ_[p]) : ℚ_[p]) = 1 + (p : ℚ_[p]) := by rw [hu_int]; push_cast; rfl
  have hu_ne : (1 + (p : ℚ_[p])) ≠ 0 := by
    rw [← hu_val]; exact PadicInt.coe_ne_zero.mpr u.ne_zero
  rcases tatePhiModule_one_witness p with ⟨hp0', hbij2', _, _, _, heuler2⟩
  have hbij2 : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) 2 hp0) 0) :=
    hbij2'
  have hbijNeg2 : Function.Bijective (eulerFactorPos (tateTwist (tatePhiModule p 1) (-2) hp0) 0)
    := by
    have h1 : eulerFactorPos (tateTwist (tatePhiModule p 1) (-2) hp0) 0 =
        (LinearMap.id - (p : ℚ_[p]) • LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) := by
      apply LinearMap.ext; intro x
      simp only [eulerFactorPos_apply, zpow_zero, tateTwist_frobenius_apply,
        tatePhiModule_frobenius_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hp0]
      norm_num
    rw [h1]
    exact bijective_one_sub_smul_id' (sub_ne_zero.mpr
      (by simpa using (padic_zpow_ne_one' p (k := 1) one_ne_zero).symm))
  have hinv : ∀ n : ℕ, n ≥ 2 → Function.Bijective (eulerFactorPos (tatePhiModule p 1) (n : ℤ)) := by
    intro n hn
    have h1 : eulerFactorPos (tatePhiModule p 1) (n : ℤ) =
        (LinearMap.id - ((p : ℚ_[p]) ^ ((n : ℤ) - 1)) • LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) := by
      apply LinearMap.ext; intro x
      simp only [eulerFactorPos_apply, tatePhiModule_frobenius_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hp0]
      rw [show (n : ℤ) + (-1 : ℤ) = (n : ℤ) - 1 by omega]
    rw [h1]
    exact bijective_one_sub_smul_id' (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)
  refine ⟨hp0, u, hbij2, hbijNeg2, hinv, hu_int, ?_⟩
  dsimp only
  set f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
  set g : IwasawaKerPsi p ℚ_[p] := (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] f
  have heval : ∀ j : ℤ, iwasawaEvalTwist p ℚ_[p] j g = (1 + (p : ℚ_[p])) ^ (-j) := fun j ↦ by
    rw [iwasawaEvalTwist_tmul, constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi,
      AbstractMeasure.dirac_apply, smul_eq_mul, mul_one]
    exact (coe_unitsZPowCharacter p u (-j)).trans (by rw [hu_val])
  have hspec2 : perrinRiouSpec (tatePhiModule p 1) 1 2 hp0 hbij2 g =
      2 * ((1 - (p : ℚ_[p]) ^ (2 : ℤ)) / (1 - (p : ℚ_[p]) ^ (-3 : ℤ))) *
        (1 + (p : ℚ_[p])) ^ (-2 : ℤ) := by
    rw [perrinRiouSpec_apply, heval 2, perrinRiouFactor_of_pos p (by omega)]
    have heul : perrinRiouEulerOp (tatePhiModule p 1) 2 hp0 hbij2 ((1 + (p : ℚ_[p])) ^ (-2 : ℤ)) =
        ((1 + (p : ℚ_[p])) ^ (-2 : ℤ)) *
          ((1 - (p : ℚ_[p]) ^ (2 : ℤ)) / (1 - (p : ℚ_[p]) ^ (-3 : ℤ))) := by
      have hsm : ((1 + (p : ℚ_[p])) ^ (-2 : ℤ)) = ((1 + (p : ℚ_[p])) ^ (-2 : ℤ)) • (1 : ℚ_[p]) := by
        simp
      conv_lhs => rw [hsm]
      rw [map_smul, heuler2, smul_eq_mul]
    rw [heul]
    norm_num [Nat.factorial]
    ring
  have hspec2_ne : perrinRiouSpec (tatePhiModule p 1) 1 2 hp0 hbij2 g ≠ 0 := by
    rw [hspec2]
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (zpow_ne_zero (-2 : ℤ) hu_ne)
    exact div_ne_zero (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)
      (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)
  have heig : (tatePhiModule p 1).frobenius (1 : ℚ_[p]) =
    ((p : ℚ_[p]) ^ (-1 : ℤ)) • (1 : ℚ_[p]) := by
    rw [tatePhiModule_frobenius_apply]; simp
  have hspecNeg2 : perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbijNeg2 g =
      -(((1 - (p : ℚ_[p]) ^ (-2 : ℤ)) / (1 - (p : ℚ_[p]))) *
        (1 + (p : ℚ_[p])) ^ (2 : ℤ)) := by
    rw [perrinRiouSpec_apply, heval (-2), perrinRiouFactor_of_nonpos p (by omega)]
    have hsm : (1 + (p : ℚ_[p])) ^ (-(-2 : ℤ)) = ((1 + (p : ℚ_[p])) ^ (2 : ℤ)) • (1 : ℚ_[p]) := by
      simp
    rw [hsm, map_smul, perrinRiouEulerOp_eigenvector (tatePhiModule p 1) (-2) hp0 hbijNeg2 heig]
    simp only [smul_eq_mul, mul_one, zpow_neg_one, inv_inv]
    rw [show (p : ℚ_[p]) ^ ((-2 : ℤ) - 1) * (p : ℚ_[p]) = (p : ℚ_[p]) ^ (-2 : ℤ) by
        rw [← zpow_add_one₀ hp0]; norm_num,
      show (p : ℚ_[p]) ^ (-(-2 : ℤ)) * (p : ℚ_[p])⁻¹ = (p : ℚ_[p]) by
        rw [neg_neg, ← zpow_neg_one, ← zpow_add₀ hp0]; norm_num]
    norm_num [Nat.factorial]
    ring
  have hspecNeg2_ne : perrinRiouSpec (tatePhiModule p 1) 1 (-2) hp0 hbijNeg2 g ≠ 0 := by
    rw [hspecNeg2]
    refine neg_ne_zero.mpr (mul_ne_zero ?_ (zpow_ne_zero (2 : ℤ) hu_ne))
    exact div_ne_zero (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)
      (sub_ne_zero.mpr (by simpa using (padic_zpow_ne_one' p (k := 1) one_ne_zero).symm))
  have hlog2 : cyclotomicLogCoeff ℚ_[p] 2 (perrinRiouFormalBigExp (tatePhiModule p 1) 2 hinv g) =
      (1 - (p : ℚ_[p]))⁻¹ * (1 + (p : ℚ_[p])) ^ (2 : ℤ) := by
    have hfac := factorial_smul_cyclotomicLogCoeff_perrinRiouFormalBigExp
      (tatePhiModule p 1) 2 hinv (le_refl 2) g
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_smul] at hfac
    rw [hfac]
    have hev2 : iwasawaEvalZero p ℚ_[p] (iwasawaZPowPartial p ℚ_[p] ((2 : ℕ) : ℤ) g) =
        (1 + (p : ℚ_[p])) ^ (2 : ℤ) := by
      have := heval (-2)
      rwa [iwasawaEvalTwist_def, neg_neg] at this
    rw [hev2]
    apply (hinv 2 (le_refl 2)).1
    have happ := (LinearEquiv.ofBijective _ (hinv 2 (le_refl 2))).apply_symm_apply
      ((1 + (p : ℚ_[p])) ^ (2 : ℤ))
    dsimp only [LinearEquiv.ofBijective_apply] at happ
    rw [happ, eulerFactorPos_apply, tatePhiModule_frobenius_apply, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ hp0, show ((2 : ℕ) : ℤ) + (-1 : ℤ) = 1 by norm_num, zpow_one]
    have h1p : (1 - (p : ℚ_[p])) ≠ 0 :=
      sub_ne_zero.mpr (by simpa using (padic_zpow_ne_one' p (k := 1) one_ne_zero).symm)
    calc (1 + (p : ℚ_[p])) ^ (2 : ℤ)
        = (1 - (p : ℚ_[p])) * ((1 - (p : ℚ_[p]))⁻¹ * (1 + (p : ℚ_[p])) ^ (2 : ℤ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h1p, one_mul]
      _ = (1 - (p : ℚ_[p]))⁻¹ * (1 + (p : ℚ_[p])) ^ (2 : ℤ) -
          (p : ℚ_[p]) * ((1 - (p : ℚ_[p]))⁻¹ * (1 + (p : ℚ_[p])) ^ (2 : ℤ)) := by ring
  exact ⟨hspec2, hspec2_ne, hspecNeg2, hspecNeg2_ne, hlog2⟩

/-- Explicit non-vacuity witness for Perrin-Riou's big exponential map on the rank-two unramified
crystalline weakly-admissible module $D_{1, p}$ (distinct eigenvalues $\alpha = 1$, $\beta = p$)
at height $h = 1$: verifies exact Euler-factor specializations at both positive twist $j = 2$
(nonzero on the $\alpha = 1$ eigenline, exact exceptional zero on the $\beta = p$ eigenline) and
nonpositive twist $j = -1$ (nonzero on both eigenlines). -/
theorem perrinRiouBigExp_rankTwo_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (hp0 : (p : ℚ_[p]) ≠ 0) (u : ℤ_[p]ˣ)
      (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]))
      (hbij2 : Function.Bijective (eulerFactorPos (tateTwist M 2 hp0) 0))
      (hbijNeg1 : Function.Bijective (eulerFactorPos (tateTwist M (-1) hp0) 0)),
      M = rankTwoUnramifiedPhiModule p ℚ_[p] 1 (Units.mk0 (p : ℚ_[p]) hp0) ∧
      M.monodromy = 0 ∧
      M.IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
      (u : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      let f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
      let g₁ : IwasawaKerPsi p (Fin 2 → ℚ_[p]) := ![(1 : ℚ_[p]), 0] ⊗ₜ[ℚ_[p]] f
      let g₂ : IwasawaKerPsi p (Fin 2 → ℚ_[p]) := ![(0 : ℚ_[p]), 1] ⊗ₜ[ℚ_[p]] f
      perrinRiouSpec M 1 2 hp0 hbij2 g₁ =
        (2 * ((1 - (p : ℚ_[p])) / (1 - (p : ℚ_[p]) ^ (-2 : ℤ))) *
          (1 + (p : ℚ_[p])) ^ (-2 : ℤ)) • ![(1 : ℚ_[p]), 0] ∧
      perrinRiouSpec M 1 2 hp0 hbij2 g₁ ≠ 0 ∧
      perrinRiouSpec M 1 2 hp0 hbij2 g₂ = 0 ∧
      perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₁ =
        (((1 - (p : ℚ_[p]) ^ (-2 : ℤ)) / (1 - (p : ℚ_[p]))) *
          (1 + (p : ℚ_[p]))) • ![(1 : ℚ_[p]), 0] ∧
      perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₁ ≠ 0 ∧
      perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₂ =
        (((1 - (p : ℚ_[p]) ^ (-3 : ℤ)) / (1 - (p : ℚ_[p]) ^ (2 : ℤ))) *
          (1 + (p : ℚ_[p]))) • ![(0 : ℚ_[p]), 1] ∧
      perrinRiouSpec M 1 (-1) hp0 hbijNeg1 g₂ ≠ 0 := by
  rcases rankTwoUnramifiedPhiModule_padic_witness p with
    ⟨hp0, M, hbij2, hbijNeg1, hM, hcris, hwa, he2_1, he2_2, heN1_1, heN1_2⟩
  rcases kerPsiTwists_dirac_witness p with ⟨u, hu_int, -⟩
  have hu_val : ((u : ℤ_[p]) : ℚ_[p]) = 1 + (p : ℚ_[p]) := by rw [hu_int]; push_cast; rfl
  have hu_ne : (1 + (p : ℚ_[p])) ≠ 0 := by
    rw [← hu_val]; exact PadicInt.coe_ne_zero.mpr u.ne_zero
  refine ⟨hp0, u, M, hbij2, hbijNeg1, hM, hcris, hwa, hu_int, ?_⟩
  dsimp only
  set f := ofUnitsMeasureKerPsi p (AbstractMeasure.dirac ℤ_[p] u)
  have hconst : ∀ j : ℤ, PowerSeries.constantCoeff ((zpowPartialKerPsi p (-j) f).1.1 : ℚ_[p]⟦X⟧) =
      (1 + (p : ℚ_[p])) ^ (-j) := fun j ↦ by
    rw [constantCoeff_zpowPartialKerPsi_ofUnitsMeasureKerPsi, AbstractMeasure.dirac_apply]
    exact (coe_unitsZPowCharacter p u (-j)).trans (by rw [hu_val])
  have hv1_ne : ![(1 : ℚ_[p]), 0] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hv2_ne : ![(0 : ℚ_[p]), 1] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have h1p : (1 - (p : ℚ_[p])) ≠ 0 :=
    sub_ne_zero.mpr (by simpa using (padic_zpow_ne_one' p (k := 1) one_ne_zero).symm)
  have h2_1 : perrinRiouSpec M 1 2 hp0 hbij2 (![(1 : ℚ_[p]), 0] ⊗ₜ[ℚ_[p]] f) =
      (2 * ((1 - (p : ℚ_[p])) / (1 - (p : ℚ_[p]) ^ (-2 : ℤ))) *
        (1 + (p : ℚ_[p])) ^ (-2 : ℤ)) • ![(1 : ℚ_[p]), 0] := by
    rw [perrinRiouSpec_apply, iwasawaEvalTwist_tmul, hconst 2, map_smul, he2_1,
      perrinRiouFactor_of_pos p (by omega), smul_smul, smul_smul]
    congr 1; norm_num [Nat.factorial]; ring
  have h2_1_ne : perrinRiouSpec M 1 2 hp0 hbij2 (![(1 : ℚ_[p]), 0] ⊗ₜ[ℚ_[p]] f) ≠ 0 := by
    rw [h2_1]
    refine smul_ne_zero ?_ hv1_ne
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (div_ne_zero h1p (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)))
      (zpow_ne_zero (-2 : ℤ) hu_ne)
  have h2_2 : perrinRiouSpec M 1 2 hp0 hbij2 (![(0 : ℚ_[p]), 1] ⊗ₜ[ℚ_[p]] f) = 0 := by
    rw [perrinRiouSpec_apply, iwasawaEvalTwist_tmul, hconst 2, map_smul, he2_2, smul_zero,
      smul_zero]
  have hN1_1 : perrinRiouSpec M 1 (-1) hp0 hbijNeg1 (![(1 : ℚ_[p]), 0] ⊗ₜ[ℚ_[p]] f) =
      (((1 - (p : ℚ_[p]) ^ (-2 : ℤ)) / (1 - (p : ℚ_[p]))) *
        (1 + (p : ℚ_[p]))) • ![(1 : ℚ_[p]), 0] := by
    rw [perrinRiouSpec_apply, iwasawaEvalTwist_tmul, hconst (-1), map_smul, heN1_1,
      perrinRiouFactor_of_nonpos p (by omega), smul_smul, smul_smul]
    congr 1; norm_num [Nat.factorial]; ring
  have hN1_1_ne : perrinRiouSpec M 1 (-1) hp0 hbijNeg1 (![(1 : ℚ_[p]), 0] ⊗ₜ[ℚ_[p]] f) ≠ 0 := by
    rw [hN1_1]
    refine smul_ne_zero ?_ hv1_ne
    exact mul_ne_zero
      (div_ne_zero (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm) h1p) hu_ne
  have hN1_2 : perrinRiouSpec M 1 (-1) hp0 hbijNeg1 (![(0 : ℚ_[p]), 1] ⊗ₜ[ℚ_[p]] f) =
      (((1 - (p : ℚ_[p]) ^ (-3 : ℤ)) / (1 - (p : ℚ_[p]) ^ (2 : ℤ))) *
        (1 + (p : ℚ_[p]))) • ![(0 : ℚ_[p]), 1] := by
    rw [perrinRiouSpec_apply, iwasawaEvalTwist_tmul, hconst (-1), map_smul, heN1_2,
      perrinRiouFactor_of_nonpos p (by omega), smul_smul, smul_smul]
    congr 1; norm_num [Nat.factorial]; ring
  have hN1_2_ne : perrinRiouSpec M 1 (-1) hp0 hbijNeg1 (![(0 : ℚ_[p]), 1] ⊗ₜ[ℚ_[p]] f) ≠ 0 := by
    rw [hN1_2]
    refine smul_ne_zero ?_ hv2_ne
    exact mul_ne_zero
      (div_ne_zero (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)
        (sub_ne_zero.mpr (padic_zpow_ne_one' p (by omega)).symm)) hu_ne
  exact ⟨h2_1, h2_1_ne, h2_2, hN1_1, hN1_1_ne, hN1_2, hN1_2_ne⟩

end Witnesses

end

end

end SyntomicRegulator
