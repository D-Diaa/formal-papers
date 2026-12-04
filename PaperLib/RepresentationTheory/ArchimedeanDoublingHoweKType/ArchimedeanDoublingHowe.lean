/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.ArchimedeanDoublingGamma
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.GaussianSiegelSection
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.SignedWeightBijection
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.UnitaryHoweDuality
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.IndefiniteUnitaryGroup
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.HoweInfinitesimalCharacter
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.HuaMatrixBall
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.SiegelInducedSection
public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import PaperLib.Geometry.BoundedSymmetricDomain.MatrixBall
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir
public import Mathlib.Algebra.Lie.OfAssociative

import Mathlib.Tactic.FinCases

/-!
# Archimedean Doubling Integrals and Unitary Howe $K$-Type Synthesis

This synthesis module unites the archimedean doubling and Howe
$(\mathrm{U}(p, q), \mathrm{U}(r, s))$ lowest $K$-type foundations across the folder under the
standard Lean axioms:

1. **Rank-one doubling zeta integral** `ArchimedeanDoubling.doublingZetaIntegral`: the integral
   over the complex unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1` against the
   self-dual measure $2^q\,dZ$, evaluated explicitly as Hua's gamma ratio
   `huaGammaRatio 1 q (s + (l + 1 + q)/2)` and linked directly to the Gaussian Siegel section
   `siegelScalarSection 1 q n`.
2. **Godement normalization and nonvanishing** `ArchimedeanDoubling.godementNormalizedDoubling`:
   cancellation of the Siegel-Godement gamma factor against the denominator of Hua's ratio yields
   the scalar holomorphic $L$-factor `scalarHolomorphicLFactor 1 q l s`, together with
   nonvanishing throughout the closed right half-plane $\mathrm{Re}(s) \ge 0$ when
   $\mathrm{Re}(l) \ge q$.
3. **Combined Howe $K$-type and doubling theorem**
   `ArchimedeanDoubling.howeThetaCorrespondence_casimir_and_doubling`: simultaneously certifies
   joint-harmonic highest-weight vectors for all four compact factors, the quadratic Casimir
   transfer identity, the Siegel Levi property of the diagonal doubling embedding, and the
   archimedean doubling $L$-factor evaluation, witnessed concretely on $(\mathrm{U}(1, 1),
   \mathrm{U}(1, 1))$.
4. **Higher-rank doubling, Hua matrix-ball, and Howe infinitesimal-character synthesis**
   `ArchimedeanDoubling.higherRankDoubling_howeCorrespondence_synthesis`: unites minimal Howe
   degree, universal enveloping algebra Casimir transfer, central weight action, continuous
   $(-m, l - m)$-type Siegel induced sections and right $K_{p+q}$-equivariance, the exact
   matrix-ball doubling pairing on $I_{p, q}$, self-dual Hua ball integration, and
   Godement-normalized $L$-factor nonvanishing for $\mathrm{Re}(s) > -1/2$, with an explicit
   rank-$(2, 1)$ / $(\mathrm{U}(2, 1), \mathrm{U}(2, 1))$ witness
   `ArchimedeanDoubling.witness_higherRankDoubling_howe_u21`.
-/

namespace ArchimedeanDoubling

open scoped ENNReal
open MeasureTheory Metric Set UnitaryHoweDuality

public section

/-! ### 1. Rank-One Doubling Zeta Integral and Godement Normalization -/

section DoublingZeta

/-- **Rank-one archimedean doubling zeta integral**:
$$\mathcal{Z}_{1,q}(l, s) := \int_{B^q_{\mathbb{C}}} (1 - \|Z\|^2)^{s + (l + 1 - q)/2 - 1} \,
(2^q \, dZ).$$
For $\mathrm{Re}(s) > (q - \mathrm{Re}(l) - 1)/2$ and $q \ge 1$, this equals Hua's gamma ratio
$\Gamma_{\mathbb{C}}(s + (l + 1 - q)/2) / \Gamma_{\mathbb{C}}(s + (l + 1 + q)/2)$. -/
noncomputable def doublingZetaIntegral (q : ℕ) (l s : ℂ) : ℂ :=
  ∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1,
    (Complex.unitBallGenericNorm Z Z) ^ (s + (l + 1 + (q : ℂ)) / 2 - (q : ℂ) - 1)
      ∂(((2 : ℝ≥0∞) ^ q) • volume)

theorem doublingZetaIntegral_def (q : ℕ) (l s : ℂ) :
    doublingZetaIntegral q l s =
      ∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1,
        (Complex.unitBallGenericNorm Z Z) ^ (s + (l + 1 + (q : ℂ)) / 2 - (q : ℂ) - 1)
          ∂(((2 : ℝ≥0∞) ^ q) • volume) := by rfl

/-- **Evaluation of the rank-one doubling zeta integral**: for $q \ge 1$ and
$\mathrm{Re}(s) > (q - \mathrm{Re}(l) - 1)/2$,
$$\mathcal{Z}_{1,q}(l, s) = \mathrm{huaGammaRatio}\ 1\ q\bigl(s + \tfrac{l + 1 + q}{2}\bigr).$$ -/
theorem doublingZetaIntegral_eq_huaGammaRatio {q : ℕ} [NeZero q] {l s : ℂ}
    (hs : ((q : ℝ) - l.re - 1) / 2 < s.re) :
    doublingZetaIntegral q l s = huaGammaRatio 1 q (s + (l + 1 + (q : ℂ)) / 2) := by
  have hs' : (q : ℝ) < (s + (l + 1 + (q : ℂ)) / 2).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re]
    linarith
  exact integral_unitBall_genericNorm_selfDual (q := q) hs'

/-- **Gaussian Siegel section integral identity**: integrating the Gaussian Siegel section
$\Phi_{1,q,n}$ against the twisting factor $(1 - \|Z\|^2)^{s + (l + 1 + q)/2 - q - 1 + n}$
over the unit ball recovers $\pi^n \cdot \mathcal{Z}_{1,q}(l, s)$. -/
theorem setIntegral_siegelScalarSection_mul_genericNorm (q n : ℕ) (l s : ℂ) :
    ∫ Z in Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1,
        siegelScalarSection 1 q n (Matrix.of fun _ j ↦ Z.ofLp j) *
          (Complex.unitBallGenericNorm Z Z) ^
            (s + (l + 1 + (q : ℂ)) / 2 - (q : ℂ) - 1 + (n : ℂ))
        ∂(((2 : ℝ≥0∞) ^ q) • volume) =
      (Real.pi : ℂ) ^ n * doublingZetaIntegral q l s := by
  let α : ℂ := s + (l + 1 + (q : ℂ)) / 2 - (q : ℂ) - 1
  have hcongr : EqOn
      (fun Z : EuclideanSpace ℂ (Fin q) ↦
        siegelScalarSection 1 q n (Matrix.of fun _ j ↦ Z.ofLp j) *
          (Complex.unitBallGenericNorm Z Z) ^ (α + (n : ℂ)))
      (fun Z : EuclideanSpace ℂ (Fin q) ↦
        (Real.pi : ℂ) ^ n * (Complex.unitBallGenericNorm Z Z) ^ α)
      (Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) := fun Z hZ ↦ by
    dsimp only
    rw [siegelScalarSection_rowMatrix_eq_unitBallGenericNorm n hZ, mul_assoc]
    congr 1
    have hpos : 0 < 1 - ‖Z‖ ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hZ
      nlinarith [norm_nonneg Z]
    have hne : Complex.unitBallGenericNorm Z Z ≠ 0 := by
      rw [unitBallGenericNorm_self_eq]
      have hreal : 1 - ((‖Z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖Z‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [← Complex.cpow_add _ _ hne]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_ball hcongr, integral_const_mul]
  rfl

/-- **Godement-normalized rank-one doubling zeta integral**: product of the Siegel-Godement
normalizing gamma factor $\Gamma_{\mathbb{C}, 1+q}(s + (l + 1 + q)/2)$ with the rank-one
doubling zeta integral $\mathcal{Z}_{1,q}(l, s)$. -/
noncomputable def godementNormalizedDoubling (q : ℕ) (l s : ℂ) : ℂ :=
  siegelGodementFactor (1 + q) l s * doublingZetaIntegral q l s

theorem godementNormalizedDoubling_def (q : ℕ) (l s : ℂ) :
    godementNormalizedDoubling q l s =
      siegelGodementFactor (1 + q) l s * doublingZetaIntegral q l s := by rfl

/-- **Archimedean doubling $L$-factor identity**: for $q \ge 1$ and
$\mathrm{Re}(s) > (q - \mathrm{Re}(l) - 1)/2$, the Godement-normalized doubling integral equals
the scalar holomorphic $L$-factor for $\mathrm{U}(1, q)$:
$$\Gamma_{\mathbb{C}, 1+q}\bigl(s + \tfrac{l + 1 + q}{2}\bigr) \, \mathcal{Z}_{1,q}(l, s)
= L_{\mathrm{hol}, (1,q)}(l, s).$$ -/
theorem godementNormalizedDoubling_eq {q : ℕ} [NeZero q] {l s : ℂ}
    (hs : ((q : ℝ) - l.re - 1) / 2 < s.re) :
    godementNormalizedDoubling q l s = scalarHolomorphicLFactor 1 q l s := by
  have h1 : ((1 : ℕ) : ℝ) - 1 < (s + (l + ((1 : ℕ) : ℂ) + (q : ℂ)) / 2).re := by
    have hre : (s + (l + ((1 : ℕ) : ℂ) + (q : ℂ)) / 2).re = s.re + (l.re + 1 + q) / 2 := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Nat.cast_one,
        Complex.one_re]
    have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos q)
    linarith
  have hp : multivariateComplexGamma 1 (s + (l + ((1 : ℕ) : ℂ) + (q : ℂ)) / 2) ≠ 0 :=
    multivariateComplexGamma_ne_zero_of_lt_re h1
  have hzeta_eq : doublingZetaIntegral q l s =
      huaGammaRatio 1 q (s + (l + ((1 : ℕ) : ℂ) + (q : ℂ)) / 2) := by
    simpa only [Nat.cast_one] using doublingZetaIntegral_eq_huaGammaRatio hs
  rw [godementNormalizedDoubling_def, hzeta_eq]
  exact siegelGodementFactor_mul_huaGammaRatio (p := 1) (q := q) (l := l) (s := s) hp

/-- **Nonvanishing in the right half-plane $\mathrm{Re}(s) \ge 0$**: for $q \ge 1$ and scalar
weight parameter $l \in \mathbb{C}$ with $\mathrm{Re}(l) \ge q$, every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) \ge 0$ lies strictly in the domain of convergence, and the Godement-normalized
doubling integral, raw doubling zeta integral, and Siegel-Godement factor are all nonzero. -/
theorem archimedeanDoubling_nonvanishing_re_ge_zero {q : ℕ} [NeZero q] {l s : ℂ}
    (hl : (q : ℝ) ≤ l.re) (hs : 0 ≤ s.re) :
    godementNormalizedDoubling q l s = scalarHolomorphicLFactor 1 q l s ∧
    godementNormalizedDoubling q l s ≠ 0 ∧
    doublingZetaIntegral q l s ≠ 0 ∧
    siegelGodementFactor (1 + q) l s ≠ 0 := by
  have hconv : ((q : ℝ) - l.re - 1) / 2 < s.re := by linarith
  have hbnd : (((1 : ℕ) : ℝ) + (q : ℝ) - l.re) / 2 - 1 < s.re := by
    rw [Nat.cast_one]; linarith
  have heq := godementNormalizedDoubling_eq (q := q) hconv
  have hL : scalarHolomorphicLFactor 1 q l s ≠ 0 :=
    scalarHolomorphicLFactor_ne_zero_of_lt_re (p := 1) (q := q) (l := l) (s := s) hbnd
  have hG : siegelGodementFactor (1 + q) l s ≠ 0 :=
    siegelGodementFactor_ne_zero_of_lt_re (p := 1) (q := q) (l := l) (s := s) hbnd
  have hZ : doublingZetaIntegral q l s ≠ 0 := by
    intro h0
    apply hL
    rw [← heq, godementNormalizedDoubling_def, h0, mul_zero]
  exact ⟨heq, by rw [heq]; exact hL, hZ, hG⟩

end DoublingZeta

/-! ### 2. Howe $K$-Type Correspondence and Archimedean Doubling Synthesis -/

section HoweDoublingSynthesis

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **Archimedean doubling and unitary Howe $K$-type synthesis theorem**: combines for arbitrary
signatures $(p, q)$ and $(r, s)$ ($q \ge 1$) with admissible $K$-type weight `w`:
1. `howeHighestWeightPoly p q r s w` is a nonzero joint harmonic in Fock space;
2. it is a simultaneous highest-weight vector for all four compact factors $\mathfrak{gl}_p$,
   $\mathfrak{gl}_q$, $\mathfrak{gl}_r$, $\mathfrak{gl}_s$;
3. its quadratic Casimir eigenvalue on $\mathfrak{gl}_p$ and the Casimir difference
   `howeCasimirPQ - howeCasimirRS` match the signed bipartition formula;
4. the doubling embedding sends $(g, g)$ into the Siegel Levi subgroup of
   `PaperLib.Matrix.hyperbolicUnitaryGroup (p + q) ℂ`;
5. the Godement-normalized rank-one doubling zeta integral evaluates to
   `scalarHolomorphicLFactor 1 q l z`. -/
theorem howeThetaCorrespondence_casimir_and_doubling (p q r s : ℕ) [NeZero q]
    (w : AdmissibleKWeights p q r s) (g : indefiniteUnitaryGroup p q) {l z : ℂ}
    (hz : ((q : ℝ) - l.re - 1) / 2 < z.re) :
    (howeHighestWeightPoly p q r s w ≠ 0 ∧
      howeHighestWeightPoly p q r s w ∈ jointHarmonicsSubmodule p q r s) ∧
    ((@TauCeti.IsGlHighestWeightVector ℂ _ (Fin p) _ _ _ _ _ _ (howeLieRingModulePQPos p q r s))
        (howeWeightPQPos p q r s w) (howeHighestWeightPoly p q r s w) ∧
      (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin q) _ _ _ _ _ _ (howeLieRingModulePQNeg p q r s))
        (howeWeightPQNeg p q r s w) (howeHighestWeightPoly p q r s w) ∧
      (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin r) _ _ _ _ _ _ (howeLieRingModuleRSPos p q r s))
        (howeWeightRSPos p q r s w) (howeHighestWeightPoly p q r s w) ∧
      (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin s) _ _ _ _ _ _ (howeLieRingModuleRSNeg p q r s))
        (howeWeightRSNeg p q r s w) (howeHighestWeightPoly p q r s w)) ∧
    ((howeCasimirPQ p q r s w - howeCasimirRS p q r s w =
        ((q : ℂ) - s) * ((posPart w.posWeight).card : ℂ) +
          ((q : ℂ) - r) * ((negPart w.posWeight).card : ℂ) +
          ((p : ℂ) - s) * ((negPart w.negWeight).card : ℂ) +
          ((p : ℂ) - r) * ((posPart w.negWeight).card : ℂ) +
          (((p : ℂ) + q) * ((r : ℂ) - s) ^ 2 - ((r : ℂ) + s) * ((p : ℂ) - q) ^ 2) / 4) ∧
      ((@TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin p) (Fin p) ℂ) _ _ _
          (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) _ _
          (howeLieRingModulePQPos p q r s) (howeLieModulePQPos p q r s))
          (TauCeti.glCasimir ℂ (Fin p)) (howeHighestWeightPoly p q r s w) =
        howeCasimirPQPos p q r s w • howeHighestWeightPoly p q r s w)) ∧
    (((indefiniteUnitaryEquivHyperbolicUnitary (p + q) (doublingEmbedding p q (g, g)) :
          Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ)).toBlocks₂₁ = 0 ∧
      ((indefiniteUnitaryEquivHyperbolicUnitary (p + q) (doublingEmbedding p q (g, g)) :
          Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ)).toBlocks₁₂ = 0) ∧
    godementNormalizedDoubling q l z = scalarHolomorphicLFactor 1 q l z := by
  refine ⟨⟨howeHighestWeightPoly_ne_zero p q r s w,
      howeHighestWeightPoly_mem_jointHarmonicsSubmodule p q r s w⟩,
    ⟨isGlHighestWeightVector_howeHighestWeightPoly_pqPos p q r s w,
      isGlHighestWeightVector_howeHighestWeightPoly_pqNeg p q r s w,
      isGlHighestWeightVector_howeHighestWeightPoly_rsPos p q r s w,
      isGlHighestWeightVector_howeHighestWeightPoly_rsNeg p q r s w⟩,
    ⟨howeCasimirPQ_sub_howeCasimirRS_eq p q r s w,
      howeCasimirPQPos_eigenvalue p q r s w⟩,
    ⟨(indefiniteUnitaryEquivHyperbolicUnitary_doublingEmbedding_diag p q g).1,
      (indefiniteUnitaryEquivHyperbolicUnitary_doublingEmbedding_diag p q g).2.1⟩,
    godementNormalizedDoubling_eq hz⟩

end HoweDoublingSynthesis

/-! ### 3. Non-Vacuity Witness -/

section Witness

private lemma fin1_colLen_zero_of_rowLen_zero {μ : YoungDiagram} (h0 : μ.rowLen 0 = 0) :
    μ.colLen 0 = 0 := by
  by_contra hne
  have := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  omega

/-- Concrete end-to-end non-vacuity witness on $(\mathrm{U}(1, 1), \mathrm{U}(1, 1))$: exhibits a
non-compact boost $g \notin K_{1,1}$, a non-trivial admissible lowest $K$-type weight `w` with
`w.posWeight = ![1]`, and parameters $l = 2$, $z = 1$ in the region $\mathrm{Re}(l) \ge 1$,
$\mathrm{Re}(z) \ge 0$, verifying joint-harmonicity, Casimir transfer, Siegel Levi embedding,
`doublingZetaIntegral 1 2 1 = Real.pi`, and nonvanishing of `godementNormalizedDoubling 1 2 1`. -/
theorem witness_archimedean_doubling_howe_u11 :
    ∃ (w : AdmissibleKWeights 1 1 1 1) (g : indefiniteUnitaryGroup 1 1),
      g ∉ maximalCompactSubgroup 1 1 ∧
      w.posWeight.1 = ![1] ∧
      howeHighestWeightPoly 1 1 1 1 w ≠ 0 ∧
      howeHighestWeightPoly 1 1 1 1 w ∈ jointHarmonicsSubmodule 1 1 1 1 ∧
      howeCasimirPQ 1 1 1 1 w - howeCasimirRS 1 1 1 1 w = 0 ∧
      ((indefiniteUnitaryEquivHyperbolicUnitary 2 (doublingEmbedding 1 1 (g, g)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).toBlocks₂₁ = 0 ∧
      doublingZetaIntegral 1 2 1 = (Real.pi : ℂ) ∧
      godementNormalizedDoubling 1 2 1 = scalarHolomorphicLFactor 1 1 2 1 ∧
      godementNormalizedDoubling 1 2 1 ≠ 0 := by
  obtain ⟨g, hgK, _, _, _⟩ := witness_doubling_embedding_u11
  let lp : TauCeti.DominantWeight 1 := ⟨![1], fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl⟩
  have hnr0 : (negPart lp).rowLen 0 = 0 := by simpa [lp] using negPart_rowLen lp 0
  have hzp0 : (posPart (0 : TauCeti.DominantWeight 1)).rowLen 0 = 0 := by
    simpa using posPart_rowLen (0 : TauCeti.DominantWeight 1) 0
  have hzn0 : (negPart (0 : TauCeti.DominantWeight 1)).rowLen 0 = 0 := by
    simpa using negPart_rowLen (0 : TauCeti.DominantWeight 1) 0
  have hpos_col : (posPart lp).colLen 0 ≤ 1 := posPart_colLen_zero_le lp
  have hneg_col : (negPart lp).colLen 0 = 0 := fin1_colLen_zero_of_rowLen_zero hnr0
  have hz_pos := fin1_colLen_zero_of_rowLen_zero hzp0
  have hz_neg := fin1_colLen_zero_of_rowLen_zero hzn0
  let w : AdmissibleKWeights 1 1 1 1 :=
    { posWeight := lp
      negWeight := 0
      colLen_sum_pos_le := by omega
      colLen_sum_neg_le := by omega }
  have hsyn := howeThetaCorrespondence_casimir_and_doubling 1 1 1 1 w g
    (l := 2) (z := 1) (by norm_num)
  have hnv := archimedeanDoubling_nonvanishing_re_ge_zero (q := 1) (l := 2) (s := 1)
    (by norm_num) (by norm_num)
  have hzeta : doublingZetaIntegral 1 2 1 = (Real.pi : ℂ) := by
    rw [doublingZetaIntegral_eq_huaGammaRatio (q := 1) (l := 2) (s := 1) (by norm_num)]
    have hsum : (1 : ℂ) + (2 + 1 + ((1 : ℕ) : ℂ)) / 2 = 3 := by norm_num
    rw [hsum, huaGammaRatio_one_one (s := 3) (fun n heq ↦ by
      have hre := congrArg Complex.re heq
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) n])]
    norm_num
  have hcas : howeCasimirPQ 1 1 1 1 w - howeCasimirRS 1 1 1 1 w = 0 := by
    rw [hsyn.2.2.1.1]
    simp
  exact ⟨w, g, hgK, rfl, hsyn.1.1, hsyn.1.2, hcas, hsyn.2.2.2.1.1, hzeta, hnv.1, hnv.2.1⟩

end Witness

/-! ### 4. Higher-Rank Doubling Pairing, Hua Evaluation, and Howe Synthesis -/

section HigherRankSynthesis

/-- **Higher-rank archimedean doubling and Howe infinitesimal-character synthesis**: unites for
arbitrary signatures $(p, q)$ and $(r, s)$, admissible $K$-type `w`, $g_1 \in \mathrm{U}(p, q)$,
integers $l \ge p + q$, $k, m \in \mathbb{Z}$ with $2 \mid (l - k)$, and $\mathrm{Re}(z) > -1/2$:
1. `howeHighestWeightPoly p q r s w` lies in the joint harmonics of exact minimal particle sector
   `howeMinDegree p q r s w`, achieves the minimal degree among all nonzero simultaneous
   highest-weight vectors for $\mathfrak{gl}_p \oplus \mathfrak{gl}_q$, satisfies the exact Howe
   Casimir transfer between `casimirPQ` and `casimirRS`, and transforms under `centralPQ` by its
   central weight sum;
2. `siegelScalarKTypeSection (p + q) (-m) (l - m) z` lies in
   `SiegelInducedSpace (p + q) (l - 2 * m) z` and is right $K_{p+q}$-equivariant with character
   $(\det u_1)^{-m} (\det u_2)^{l - m}$;
3. the Siegel coordinate $Z = g_{1,11}^{-1} g_{1,12}$ lies in $I_{p, q}$ and satisfies
   $\Phi_{m, l}(g_1)\,f_{z, -m, l - m}(h) = \det(1 - Z Z^*)^{z + (l + p + q)/2}$;
4. `doublingBallZetaIntegral p q l z` evaluates to `huaGammaRatio p q (z + (l + p + q) / 2)`,
   normalizes against `siegelGodementFactor` and `doublingNormalizingFactor` to the holomorphic
   $L$-factor quotient, is nonzero for $\mathrm{Re}(z) > -1/2$, and `contractiveMatrixBall p q` has
   exact Hua volume. -/
theorem higherRankDoubling_howeCorrespondence_synthesis (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) (g₁ : indefiniteUnitaryGroup p q)
    {m l k : ℤ} {z : ℂ} (hl : ((p + q : ℕ) : ℤ) ≤ l) (hk : 2 ∣ l - k)
    (hz : -(1 / 2 : ℝ) < z.re) :
    (howeHighestWeightPoly p q r s w ∈
        jointHarmonicsSubmodule p q r s ⊓
          particleSector (ModeIndex p q r s) (howeMinDegree p q r s w) ∧
      (∀ {d : ℕ} {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ},
        P ∈ particleSector (ModeIndex p q r s) d →
        (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin p) _ _ _ _ _ _
          (howeLieRingModulePQPos p q r s)) (howeWeightPQPos p q r s w) P →
        (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin q) _ _ _ _ _ _
          (howeLieRingModulePQNeg p q r s)) (howeWeightPQNeg p q r s w) P →
        howeMinDegree p q r s w ≤ d) ∧
      (∀ {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ} (lamPQ : ℂ),
        fockRep (ModeIndex p q r s) (casimirPQ p q r s) P = lamPQ • P →
        fockRep (ModeIndex p q r s) (casimirRS p q r s) P =
          (lamPQ - ((p + q : ℂ) * (r + s : ℂ) *
            ((r + s : ℂ) - (p + q : ℂ))) / 4) • P) ∧
      fockRep (ModeIndex p q r s) (centralPQ p q r s)
          (howeHighestWeightPoly p q r s w) =
        ((∑ i : Fin p, howeWeightPQPos p q r s w i) +
          (∑ j : Fin q, howeWeightPQNeg p q r s w j)) •
          howeHighestWeightPoly p q r s w) ∧
    (siegelScalarKTypeSection (p + q) (-m) (l - m) z ∈
        SiegelInducedSpace (p + q) (l - 2 * m) z ∧
      ∀ (h : PaperLib.Matrix.hyperbolicUnitaryGroup (p + q) ℂ)
        (kk : PaperLib.Matrix.hyperbolicCompactSubgroup (p + q) ℂ),
        siegelScalarKTypeSection (p + q) (-m) (l - m) z (h * kk.1) =
          ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd (p + q) kk).1 :
            Matrix (Fin (p + q)) (Fin (p + q)) ℂ).det ^ (-m) *
            ((PaperLib.Matrix.hyperbolicCompactMulEquivUnitaryProd (p + q) kk).2 :
              Matrix (Fin (p + q)) (Fin (p + q)) ℂ).det ^ (l - m) *
            siegelScalarKTypeSection (p + q) (-m) (l - m) z h) ∧
    (let h := indefiniteUnitaryEquivHyperbolicUnitary (p + q)
      (doublingEmbedding p q (g₁, 1))
    let Z : EuclideanSpace ℂ (Fin p × Fin q) :=
      (toRectMatrix p q).symm (g₁.1.toBlocks₁₁⁻¹ * g₁.1.toBlocks₁₂)
    Z ∈ contractiveMatrixBall p q ∧
      holomorphicDiscreteMatrixCoeff p q m l g₁ *
          siegelScalarKTypeSection (p + q) (-m) (l - m) z h =
        (rectGenericNorm p q Z Z) ^ (z + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2)) ∧
    (doublingBallZetaIntegral p q (l : ℂ) z =
        huaGammaRatio p q (z + ((l : ℂ) + (p : ℂ) + (q : ℂ)) / 2) ∧
      doublingBallZetaIntegral p q (l : ℂ) z *
          siegelGodementFactor (p + q) (l : ℂ) z /
          doublingNormalizingFactor (p + q) k z =
        scalarHolomorphicLFactor p q (l : ℂ) z /
          doublingNormalizingFactor (p + q) k z ∧
      siegelGodementFactor (p + q) (l : ℂ) z /
          doublingNormalizingFactor (p + q) k z =
        ∏ j : Fin (p + q),
          (2 * (2 : ℂ) ^ (-(z + ((l : ℂ) + ((p + q : ℕ) : ℂ)) / 2 - (j : ℂ))) *
            (Real.pi : ℂ) ^
              (-((Int.toNat ((l - (j : ℤ) - Int.emod (k + (j : ℤ)) 2) / 2) : ℕ) : ℂ)) *
            ∏ m : Fin (Int.toNat ((l - (j : ℤ) - Int.emod (k + (j : ℤ)) 2) / 2)),
              (z + (((p + q : ℕ) : ℂ) - (j : ℂ) + (Int.emod (k + (j : ℤ)) 2 : ℂ)) / 2 +
                (m : ℂ))) ∧
      doublingBallZetaIntegral p q (l : ℂ) z *
          siegelGodementFactor (p + q) (l : ℂ) z /
          doublingNormalizingFactor (p + q) k z ≠ 0 ∧
      volume.real (contractiveMatrixBall p q) =
        Real.pi ^ (p * q) * (∏ i : Fin p, (Nat.factorial i.1 : ℝ)) /
          (∏ i : Fin p, (Nat.factorial (q + i.1) : ℝ))) := by
  have hl_re : ((p : ℝ) + (q : ℝ)) ≤ (l : ℝ) := by
    have : ((p + q : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    simpa [Nat.cast_add] using this
  have hconv : ((p : ℝ) + (q : ℝ) - (l : ℂ).re) / 2 - 1 < z.re := by
    rw [Complex.intCast_re]
    linarith
  have hmem : siegelScalarKTypeSection (p + q) (-m) (l - m) z ∈
      SiegelInducedSpace (p + q) (l - 2 * m) z := by
    have h0 := siegelScalarKTypeSection_mem_SiegelInducedSpace (p + q) (-m) (l - m) z
    rwa [show -m + (l - m) = l - 2 * m by ring] at h0
  have hgod := doublingBallZetaIntegral_mul_godement_div_normalizing (p := p) (q := q)
    hl hk hz
  have hne := doublingBallZetaIntegral_mul_godement_div_normalizing_ne_zero (p := p) (q := q)
    (l := (l : ℂ)) (k := k) hconv hz
  refine ⟨⟨⟨howeHighestWeightPoly_mem_jointHarmonicsSubmodule p q r s w,
        howeHighestWeightPoly_mem_particleSector_minDegree p q r s w⟩,
      fun hPd hPos hNeg ↦ howeMinDegree_le_of_isGlHighestWeightVector_pq w hPd hPos hNeg,
      fun lamPQ hPQ ↦ howe_infinitesimal_character_match p q r s lamPQ hPQ,
      centralPQ_eigenvalue_howeHighestWeightPoly p q r s w⟩,
    ⟨hmem, fun h kk ↦ siegelScalarKTypeSection_right_compact (p + q) (-m) (l - m) z h kk⟩,
    doubling_pairing_eq_rectGenericNorm_cpow p q m l z g₁,
    ⟨doublingBallZetaIntegral_eq_huaGammaRatio hconv, hgod.1, hgod.2, hne,
      volumeReal_contractiveMatrixBall p q⟩⟩

/-- Concrete higher-rank non-vacuity witness on $(\mathrm{U}(2, 1), \mathrm{U}(2, 1))$ and the
rank-$(2, 1)$ / $(2, 2)$ matrix balls: exhibits an admissible degree-$2$ Howe $K$-type with
nonzero Casimir shift `-1`, a non-compact boost $g_1 \notin K_{2,1}$, exact pairing `(16/25)^(7/2)`,
ball volume `Real.pi ^ 2 / 2` on $I_{2, 1}$, and identification with `Complex.matrixTwoBall`. -/
theorem witness_higherRankDoubling_howe_u21 :
    ∃ (w : AdmissibleKWeights 2 1 2 1) (g₁ : indefiniteUnitaryGroup 2 1),
      w.posWeight.1 = ![1, -1] ∧
      w.negWeight.1 = ![0] ∧
      howeMinDegree 2 1 2 1 w = 2 ∧
      howeHighestWeightPoly 2 1 2 1 w ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) 2 ∧
      howeCasimirPQ 2 1 2 1 w - howeCasimirRS 2 1 2 1 w = -1 ∧
      g₁ ∉ maximalCompactSubgroup 2 1 ∧
      (toRectMatrix 2 1).symm (g₁.1.toBlocks₁₁⁻¹ * g₁.1.toBlocks₁₂) ∈ contractiveMatrixBall 2 1 ∧
      holomorphicDiscreteMatrixCoeff 2 1 1 4 g₁ *
          siegelScalarKTypeSection 3 (-1) 3 0
            (indefiniteUnitaryEquivHyperbolicUnitary 3 (doublingEmbedding 2 1 (g₁, 1))) =
        ((16 / 25 : ℝ) : ℂ) ^ ((7 : ℂ) / 2) ∧
      doublingBallZetaIntegral 2 1 (4 : ℂ) 0 * siegelGodementFactor 3 (4 : ℂ) 0 /
          doublingNormalizingFactor 3 2 0 ≠ 0 ∧
      volume.real (contractiveMatrixBall 2 1) = Real.pi ^ 2 / 2 ∧
      contractiveMatrixBall 2 2 = Complex.matrixTwoBall ∧
      volume.real Complex.matrixTwoBall = Real.pi ^ 4 / 12 := by
  obtain ⟨_, _, hw2, _⟩ := witness_howe_table_u21_u21
  obtain ⟨w, hwp, hwn, hmd, hmem, _, _, _, _, _, _, hcd⟩ := hw2
  obtain ⟨g₁, hgK, _, hZm, _, hpair, _, hne⟩ := witness_doubling_siegel_ktype_pairing
  have hsyn := higherRankDoubling_howeCorrespondence_synthesis 2 1 2 1 w g₁
    (m := 1) (l := 4) (k := 2) (z := 0) (by norm_num) ⟨1, by norm_num⟩ (by norm_num)
  have hvol21 : volume.real (contractiveMatrixBall 2 1) = Real.pi ^ 2 / 2 := by
    rw [hsyn.2.2.2.2.2.2.2, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num
  obtain ⟨hm22, hvol22, _⟩ := witness_matrixTwoBall_hua_integral
  exact ⟨w, g₁, hwp, hwn, hmd, hmem, hcd, hgK, hZm, hpair, hne, hvol21, hm22, hvol22⟩

end HigherRankSynthesis

end

end ArchimedeanDoubling
