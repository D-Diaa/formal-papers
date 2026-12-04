/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelModuliStack
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelShimuraVar

import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faltings--Chai Toroidal Compactification and Arithmetic $q$-Expansion Principle

Formalizes the cone decomposition of the positive-semidefinite symmetric cone
$\mathrm{Sym}^2_+(\mathbb{R})$ (Voronoi first reduction and Minkowski-reduced cones), the
toroidal and Baily--Borel boundary strata of the genus-$2$ Siegel threefold $\mathcal{A}_{2,N}$,
the subcanonical extension $\mathcal{E}_{k_1,k_2}^{\mathrm{sub}} = \mathcal{E}_{k_1,k_2}(-D)$
characterizing cusp forms via vanishing along the boundary divisor $D$, and the algebraic
Faltings--Chai $q$-expansion principle over $\mathbb{Z}[1/N]$ with base-change compatibility
modulo $\ell^r$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Positive-Semidefinite Cone $\mathrm{Sym}^2_+(\mathbb{R})$, Voronoi First Reduction, and
   Minkowski Reduction**: proves Sylvester's algebraic criteria for positive-semidefiniteness and
   positive-definiteness, convex-cone closure, $\mathrm{GL}_2$-congruence determinant invariance,
   unimodularity ($\det = 1$) and exact determinant law
   $\det(\lambda_1 E_1 + \lambda_2 E_2 + \lambda_3 E_3) = \lambda_1\lambda_2 + \lambda_1\lambda_3
   + \lambda_2\lambda_3$ of the principal Voronoi cone $\sigma_{\mathrm{Vor}}$, inclusion of
   Minkowski-reduced forms, and an unconditional integral $\mathrm{SL}_2(\mathbb{Z})$ /
   $\mathrm{GL}_2(\mathbb{Z})$ reduction theorem landing every integral positive-definite form in
   $\sigma_{\mathrm{Mink}}$ and $\sigma_{\mathrm{Vor}} \cap \sigma_{\mathrm{Mink}}$.
2. **Toroidal Boundary Strata and Subcanonical Extension $\mathcal{E}_{k_1,k_2}(-D)$**:
   models the interior $\mathcal{A}_{2,N}$, $1$-dimensional Klingen cusps $\mathcal{A}_{1,N}$,
   and $0$-dimensional Siegel cusps with exact toroidal divisor codimension $1$ and Baily--Borel
   codimension $\ge 2$; formalizes half-integral symmetric lattices
   $\mathrm{Sym}^2(\mathbb{Z})^\vee$, proves that every rank-$\le 1$ boundary form lies in the
   $\mathrm{SL}_2(\mathbb{Z})$-orbit of $(g, 0, 0)$, and characterizes the subcanonical extension
   $\mathcal{E}_{k_1,k_2}(-D)$ via vanishing along $D$ and vanishing of the Klingen boundary
   restriction.
3. **Algebraic Faltings--Chai $q$-Expansion Principle over $\mathbb{Z}[1/N]$ and Mod $\ell^r$**:
   constructs the injective base change $\mathbb{Z}[1/N] \hookrightarrow \mathbb{Q}$ and the
   canonical tower of reductions $\mathbb{Z}[1/N] \to \mathbb{Z}/\ell^r\mathbb{Z}$ for primes
   $\ell \nmid N$, proves exact kernel characterization $\ker(\mathrm{red}_{\ell^r}) =
   \ell^r \cdot \mathbb{Z}[1/N]$ and $\ell$-adic separation, establishes base-change compatibility
   and congruence divisibility on formal vector-valued $q$-expansions, and proves that for every
   $\ell$-saturated $\mathbb{Z}[1/N]$-submodule $M$ of formal $q$-expansions, the induced
   reduction $M / \ell^r M \to \mathrm{QExp}(\mathbb{Z}/\ell^r\mathbb{Z})$ is injective for every
   $r \ge 0$.
4. **Zero-Hypothesis Ground Realizations and 4-Way Sharpness Suite**: instantiates explicit
   Voronoi/Minkowski reductions and weight-$(6, 3)$ ($m = 2$, rank $4$) cuspidal vs Eisenstein
   $q$-expansions over $\mathbb{Z}[1/3]$ reduced to $\mathbb{Z}/11\mathbb{Z}$ and
   $\mathbb{Z}/121\mathbb{Z}$, paired with a four-way sharpness suite (indefinite form with
   positive diagonal, boundary rank-$1$ form killed by Siegel $\Phi$ but not cuspidal, bad prime
   $\ell \mid N$ obstruction, and mod-$\ell$ injectivity failure without $\ell$-saturation).

## Main definitions

* `torCompEvalQuad`, `torCompDet`, `TorCompIsPsd`, `TorCompIsPosDef`, `torCompVoronoiE1`,
  `torCompVoronoiE2`, `torCompVoronoiE3`, `torCompVoronoiCoords`, `torCompVoronoiFromCoords`,
  `torCompVoronoiMat`, `TorCompInVoronoiCone`, `TorCompInMinkowskiCone`, `torCompIntToRealSym2`.
* `TorCompBoundaryStratum`, `torCompTorusRank`, `torCompAbelianGenus`, `torCompBailyBorelDim`,
  `torCompToroidalDim`, `torCompToroidalCodim`, `torCompBlowdownFiberDim`.
* `TorCompHalfIntSym`, `torCompHalfIntDisc`, `TorCompHalfIntIsPsd`, `TorCompHalfIntIsPosDef`,
  `torCompHalfIntToSym2Real`, `torCompHalfIntAction`.
* `TorCompQExp`, `TorCompIsCanonicalSec`, `TorCompVanishesOnBoundaryD`,
  `TorCompIsSubcanonicalSec`, `torCompSiegelPhi`, `torCompKlingenRes`,
  `torCompCanonicalSubmodule`, `torCompSubcanonicalSubmodule`.
* `torCompToRat`, `torCompRedModPrimePow`, `torCompBaseChangeQExp`, `TorCompIsEllSaturated`,
  `torCompGroundCuspExp`, `torCompGroundEisExp`, `torCompSharpnessRankOneExp`,
  `torCompSharpnessUnsatExp`, `torCompSharpnessUnsatMod`.

## Main results

* `torComp_sylvester_psd_and_posDef`, `torComp_voronoi_unimodular_and_minkowski`,
  `torComp_sl2_minkowski_and_voronoi_reduction`.
* `torComp_boundary_strata_geometry`, `torComp_halfInt_action_and_sylvester`,
  `torComp_rankLeOne_sl2_orbit`, `torComp_subcanonical_iff_vanishing_on_D`.
* `torComp_toRat_injective`, `torComp_ker_redModPrimePow`, `torComp_redModPrimePow_compat`,
  `torComp_baseRing_ellAdic_sep`, `torComp_baseChangeQExp_preserves`,
  `torComp_qExpansion_principle`, `torComp_qExpansion_saturated_mod_injective`.
* `torComp_ground_realizations_m2_ell11`, `torComp_sharpness_four_way`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. IV--V.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Math. Soc.
  Monogr. Ser. **36**, Princeton Univ. Press, 2013, doi:10.23943/princeton/9780691156545.001.0001,
  Ch. 5--7.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Springer, Berlin, 2008, doi:10.1007/978-3-540-74119-0.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.

## Tags

toroidal compactification, Voronoi reduction, Minkowski cone, Siegel cusp, Klingen cusp,
subcanonical extension, cusp form, q-expansion principle, Faltings-Chai, base change
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Positive-Semidefinite Cone $\mathrm{Sym}^2_+(\mathbb{R})$, Voronoi & Minkowski Cones -/

section SymmetricConeAndReduction

/-- Evaluation of the binary quadratic form $q_T(x, y) = a x^2 + 2 b x y + c y^2$ attached to
$T = \begin{pmatrix} a & b \\ b & c \end{pmatrix} \in \mathrm{Sym}^2(\mathbb{R})$. -/
@[expose]
def torCompEvalQuad (T : ShimVarSym2 ℝ) (x y : ℝ) : ℝ :=
  T.z11 * x ^ 2 + 2 * T.z12 * x * y + T.z22 * y ^ 2

/-- Determinant $\det(T) = a c - b^2$ of a symmetric $2 \times 2$ matrix over any commutative
ring $R$. -/
@[expose]
def torCompDet {R : Type*} [CommRing R] (T : ShimVarSym2 R) : R :=
  T.z11 * T.z22 - T.z12 ^ 2

/-- Positive-semidefiniteness predicate $T \in \mathrm{Sym}^2_+(\mathbb{R})$. -/
@[expose]
def TorCompIsPsd (T : ShimVarSym2 ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ torCompEvalQuad T x y

/-- Strict positive-definiteness predicate $T \in \mathrm{Sym}^2_{>0}(\mathbb{R})$. -/
@[expose]
def TorCompIsPosDef (T : ShimVarSym2 ℝ) : Prop :=
  ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < torCompEvalQuad T x y

/-- Casts an integral symmetric $2 \times 2$ matrix into `ShimVarSym2 ℝ`. -/
@[expose]
def torCompIntToRealSym2 (T : ShimVarSym2 ℤ) : ShimVarSym2 ℝ :=
  ⟨(T.z11 : ℝ), (T.z12 : ℝ), (T.z22 : ℝ)⟩

/-- Sylvester's algebraic criteria for `TorCompIsPsd` and `TorCompIsPosDef`, convex-cone closure,
and congruence determinant invariance $\det(g T g^{\mathsf{T}}) = (\det g)^2 \det(T)$. -/
theorem torComp_sylvester_psd_and_posDef :
    (∀ T : ShimVarSym2 ℝ,
      TorCompIsPsd T ↔ 0 ≤ T.z11 ∧ 0 ≤ T.z22 ∧ 0 ≤ torCompDet T) ∧
      (∀ T : ShimVarSym2 ℝ,
        TorCompIsPosDef T ↔ 0 < T.z11 ∧ 0 < torCompDet T) ∧
      (∀ T : ShimVarSym2 ℝ, TorCompIsPosDef T → 0 < T.z22) ∧
      (∀ T₁ T₂ : ShimVarSym2 ℝ, TorCompIsPsd T₁ → TorCompIsPsd T₂ → TorCompIsPsd (T₁ + T₂)) ∧
      (∀ (c : ℝ) (T : ShimVarSym2 ℝ), 0 ≤ c → TorCompIsPsd T → TorCompIsPsd (c • T)) ∧
      (∀ T₁ T₂ : ShimVarSym2 ℝ, TorCompIsPosDef T₁ → TorCompIsPsd T₂ →
        TorCompIsPosDef (T₁ + T₂)) ∧
      (∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (T : ShimVarSym2 ℤ),
        torCompDet (shimVarSym2Action g T) = g.det ^ 2 * torCompDet T) := by
  have hpsd : ∀ T : ShimVarSym2 ℝ,
      TorCompIsPsd T ↔ 0 ≤ T.z11 ∧ 0 ≤ T.z22 ∧ 0 ≤ torCompDet T := by
    intro T
    constructor
    · intro h
      have ha : 0 ≤ T.z11 := by simpa [torCompEvalQuad] using h 1 0
      have hc : 0 ≤ T.z22 := by simpa [torCompEvalQuad] using h 0 1
      refine ⟨ha, hc, ?_⟩
      by_cases ha0 : T.z11 = 0
      · have hb0 : T.z12 = 0 := by
          by_contra hbne
          have hbad := h (-(T.z22 + 1) / (2 * T.z12)) 1
          have h2ne : 2 * T.z12 ≠ 0 := mul_ne_zero two_ne_zero hbne
          have hval : torCompEvalQuad T (-(T.z22 + 1) / (2 * T.z12)) 1 = -1 := by
            simp only [torCompEvalQuad, ha0, zero_mul, zero_add, mul_one, one_pow]
            have hmul : 2 * T.z12 * (-(T.z22 + 1) / (2 * T.z12)) = -(T.z22 + 1) :=
              mul_div_cancel₀ _ h2ne
            linarith
          linarith
        simp [torCompDet, ha0, hb0]
      · have hapos : 0 < T.z11 := lt_of_le_of_ne ha (Ne.symm ha0)
        have hspec := h (-T.z12) T.z11
        have hident : torCompEvalQuad T (-T.z12) T.z11 = T.z11 * torCompDet T := by
          simp only [torCompEvalQuad, torCompDet]
          ring
        rw [hident] at hspec
        nlinarith
    · rintro ⟨ha, hc, hdet⟩ x y
      by_cases ha0 : T.z11 = 0
      · have hb0 : T.z12 = 0 := by
          have : -T.z12 ^ 2 ≥ 0 := by simpa [torCompDet, ha0] using hdet
          nlinarith [sq_nonneg T.z12]
        simp only [torCompEvalQuad, ha0, hb0, zero_mul, mul_zero, zero_add]
        exact mul_nonneg hc (sq_nonneg y)
      · have hapos : 0 < T.z11 := lt_of_le_of_ne ha (Ne.symm ha0)
        have hident :
            T.z11 * torCompEvalQuad T x y =
              (T.z11 * x + T.z12 * y) ^ 2 + torCompDet T * y ^ 2 := by
          simp only [torCompEvalQuad, torCompDet]
          ring
        have hnonneg : 0 ≤ T.z11 * torCompEvalQuad T x y := by
          rw [hident]
          nlinarith [sq_nonneg (T.z11 * x + T.z12 * y), mul_nonneg hdet (sq_nonneg y)]
        nlinarith
  have hposdef : ∀ T : ShimVarSym2 ℝ,
      TorCompIsPosDef T ↔ 0 < T.z11 ∧ 0 < torCompDet T := by
    intro T
    constructor
    · intro h
      have ha : 0 < T.z11 := by simpa [torCompEvalQuad] using h 1 0 (Or.inl one_ne_zero)
      have hspec := h (-T.z12) T.z11 (Or.inr (ne_of_gt ha))
      have hident : torCompEvalQuad T (-T.z12) T.z11 = T.z11 * torCompDet T := by
        simp only [torCompEvalQuad, torCompDet]
        ring
      rw [hident] at hspec
      exact ⟨ha, by nlinarith⟩
    · rintro ⟨ha, hdet⟩ x y hxy
      have hident :
          T.z11 * torCompEvalQuad T x y =
            (T.z11 * x + T.z12 * y) ^ 2 + torCompDet T * y ^ 2 := by
        simp only [torCompEvalQuad, torCompDet]
        ring
      have hpos : 0 < T.z11 * torCompEvalQuad T x y := by
        rw [hident]
        by_cases hy : y = 0
        · subst hy
          have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
          have hne : T.z11 * x ≠ 0 := mul_ne_zero (ne_of_gt ha) hx
          nlinarith [sq_pos_of_ne_zero hne]
        · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
          nlinarith [sq_nonneg (T.z11 * x + T.z12 * y), mul_pos hdet hy2]
      nlinarith
  refine ⟨hpsd, hposdef, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    simpa [torCompEvalQuad] using hT 0 1 (Or.inr one_ne_zero)
  · intro T₁ T₂ h₁ h₂ x y
    have hadd : torCompEvalQuad (T₁ + T₂) x y =
        torCompEvalQuad T₁ x y + torCompEvalQuad T₂ x y := by
      change (T₁.z11 + T₂.z11) * x ^ 2 + 2 * (T₁.z12 + T₂.z12) * x * y +
          (T₁.z22 + T₂.z22) * y ^ 2 = _
      simp only [torCompEvalQuad]
      ring
    rw [hadd]
    exact add_nonneg (h₁ x y) (h₂ x y)
  · intro c T hc hT x y
    have hsmul : torCompEvalQuad (c • T) x y = c * torCompEvalQuad T x y := by
      have hs := shimVar_sym2_smul_fields c T
      simp only [torCompEvalQuad, hs.1, hs.2.1, hs.2.2, smul_eq_mul]
      ring
    rw [hsmul]
    exact mul_nonneg hc (hT x y)
  · intro T₁ T₂ h₁ h₂ x y hxy
    have hadd : torCompEvalQuad (T₁ + T₂) x y =
        torCompEvalQuad T₁ x y + torCompEvalQuad T₂ x y := by
      change (T₁.z11 + T₂.z11) * x ^ 2 + 2 * (T₁.z12 + T₂.z12) * x * y +
          (T₁.z22 + T₂.z22) * y ^ 2 = _
      simp only [torCompEvalQuad]
      ring
    rw [hadd]
    linarith [h₁ x y hxy, h₂ x y]
  · intro g T
    have hf := shimVar_sym2Action_fields g T
    rw [Matrix.det_fin_two]
    simp only [torCompDet, hf.1, hf.2.1, hf.2.2]
    ring

/-- First primitive rank-$1$ generator $E_1 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ of
Voronoi's first perfect cone $\sigma_{\mathrm{Vor}}$. -/
@[expose]
def torCompVoronoiE1 {R : Type*} [CommRing R] : ShimVarSym2 R := ⟨1, 0, 0⟩

/-- Second primitive rank-$1$ generator $E_2 = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ of
Voronoi's first perfect cone $\sigma_{\mathrm{Vor}}$. -/
@[expose]
def torCompVoronoiE2 {R : Type*} [CommRing R] : ShimVarSym2 R := ⟨0, 0, 1⟩

/-- Third primitive rank-$1$ generator $E_3 = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ of
Voronoi's first perfect cone $\sigma_{\mathrm{Vor}}$ (corresponding to $(x - y)^2$). -/
@[expose]
def torCompVoronoiE3 {R : Type*} [CommRing R] : ShimVarSym2 R := ⟨1, -1, 1⟩

/-- Voronoi simplicial coordinates $(\lambda_1, \lambda_2, \lambda_3) = (a + b, c + b, -b)$
expanding $T = \lambda_1 E_1 + \lambda_2 E_2 + \lambda_3 E_3$. -/
@[expose]
def torCompVoronoiCoords {R : Type*} [CommRing R] (T : ShimVarSym2 R) : Fin 3 → R :=
  ![T.z11 + T.z12, T.z22 + T.z12, -T.z12]

/-- Reconstructs a symmetric matrix $\lambda_1 E_1 + \lambda_2 E_2 + \lambda_3 E_3$ from its
Voronoi coordinates. -/
@[expose]
def torCompVoronoiFromCoords {R : Type*} [CommRing R] (lam : Fin 3 → R) : ShimVarSym2 R :=
  ⟨lam 0 + lam 2, -lam 2, lam 1 + lam 2⟩

/-- Unimodular $3 \times 3$ change-of-basis matrix mapping standard `ShimVarSym2` coordinates
$(a, b, c)$ to Voronoi coordinates $(a + b, c + b, -b)$. -/
@[expose]
def torCompVoronoiMat (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 1 then -1
    else 0

/-- Membership in the principal Voronoi first-reduction cone $\sigma_{\mathrm{Vor}}$
(Selling's obtuse superbase inequalities $a + b \ge 0$, $c + b \ge 0$, $-b \ge 0$). -/
@[expose]
def TorCompInVoronoiCone (T : ShimVarSym2 ℝ) : Prop :=
  0 ≤ T.z11 + T.z12 ∧ 0 ≤ T.z22 + T.z12 ∧ 0 ≤ -T.z12

/-- Membership in the Minkowski-reduced cone $\sigma_{\mathrm{Mink}}$ ($2|b| \le a \le c$). -/
@[expose]
def TorCompInMinkowskiCone (T : ShimVarSym2 ℝ) : Prop :=
  2 * |T.z12| ≤ T.z11 ∧ T.z11 ≤ T.z22

/-- Unimodularity, determinant formula, positive-definiteness, and Minkowski comparison for
Voronoi's principal cone $\sigma_{\mathrm{Vor}}$:
1. `torCompVoronoiCoords` and `torCompVoronoiFromCoords` are mutual inverses over any
   commutative ring $R$, matching $\lambda_1 E_1 + \lambda_2 E_2 + \lambda_3 E_3$ with unimodular
   transition matrix determinant $\det = 1$.
2. $\det(\lambda_1 E_1 + \lambda_2 E_2 + \lambda_3 E_3) =
   \lambda_1 \lambda_2 + \lambda_1 \lambda_3 + \lambda_2 \lambda_3$.
3. Every $T \in \sigma_{\mathrm{Vor}}$ is positive-semidefinite, and $T$ is strictly
   positive-definite in the interior ($\lambda_1, \lambda_2, \lambda_3 > 0$).
4. Every Minkowski-reduced form $T \in \sigma_{\mathrm{Mink}}$ is positive-semidefinite with
   $\det(T) \ge \frac{3}{4} a^2$, lies in $\sigma_{\mathrm{Vor}}$ whenever $b \le 0$, and is
   mapped into $\sigma_{\mathrm{Vor}} \cap \sigma_{\mathrm{Mink}}$ by $\mathrm{diag}(1, -1)$
   when $b > 0$. -/
theorem torComp_voronoi_unimodular_and_minkowski (R : Type*) [CommRing R] :
    (∀ T : ShimVarSym2 R, torCompVoronoiFromCoords (torCompVoronoiCoords T) = T) ∧
      (∀ lam : Fin 3 → R, torCompVoronoiCoords (torCompVoronoiFromCoords lam) = lam) ∧
      (∀ lam : Fin 3 → R,
        torCompVoronoiFromCoords lam =
          lam 0 • torCompVoronoiE1 + lam 1 • torCompVoronoiE2 + lam 2 • torCompVoronoiE3) ∧
      (torCompVoronoiMat R).det = 1 ∧
      (∀ lam : Fin 3 → R,
        torCompDet (torCompVoronoiFromCoords lam) =
          lam 0 * lam 1 + lam 0 * lam 2 + lam 1 * lam 2) ∧
      (∀ T : ShimVarSym2 ℝ, TorCompInVoronoiCone T → TorCompIsPsd T) ∧
      (∀ T : ShimVarSym2 ℝ,
        0 < T.z11 + T.z12 → 0 < T.z22 + T.z12 → 0 < -T.z12 → TorCompIsPosDef T) ∧
      (∀ T : ShimVarSym2 ℝ, TorCompInMinkowskiCone T →
        TorCompIsPsd T ∧ (3 / 4 : ℝ) * T.z11 ^ 2 ≤ torCompDet T ∧
          (T.z12 ≤ 0 → TorCompInVoronoiCone T)) := by
  have hsylv := torComp_sylvester_psd_and_posDef
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    ext <;> dsimp [torCompVoronoiFromCoords, torCompVoronoiCoords] <;> ring
  · intro lam
    ext i
    fin_cases i <;> dsimp [torCompVoronoiFromCoords, torCompVoronoiCoords] <;> ring
  · intro lam
    ext
    · change lam 0 + lam 2 = lam 0 * 1 + lam 1 * 0 + lam 2 * 1; ring
    · change -lam 2 = lam 0 * 0 + lam 1 * 0 + lam 2 * (-1); ring
    · change lam 1 + lam 2 = lam 0 * 0 + lam 1 * 1 + lam 2 * 1; ring
  · rw [Matrix.det_fin_three]
    simp [torCompVoronoiMat]
  · intro lam
    dsimp [torCompDet, torCompVoronoiFromCoords]
    ring
  · intro T ⟨h1, h2, h3⟩
    rw [hsylv.1]
    have hdet : torCompDet T =
        (T.z11 + T.z12) * (T.z22 + T.z12) + (T.z11 + T.z12) * (-T.z12) +
          (T.z22 + T.z12) * (-T.z12) := by
      simp only [torCompDet]
      ring
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hdet]
    nlinarith
  · intro T h1 h2 h3
    rw [hsylv.2.1]
    have hdet : torCompDet T =
        (T.z11 + T.z12) * (T.z22 + T.z12) + (T.z11 + T.z12) * (-T.z12) +
          (T.z22 + T.z12) * (-T.z12) := by
      simp only [torCompDet]
      ring
    refine ⟨by linarith, ?_⟩
    rw [hdet]
    nlinarith
  · intro T ⟨habs, hac⟩
    have ha0 : 0 ≤ T.z11 := by linarith [abs_nonneg T.z12]
    have hb1 : -T.z11 ≤ 2 * T.z12 := by linarith [neg_abs_le T.z12]
    have hb2 : 2 * T.z12 ≤ T.z11 := by linarith [le_abs_self T.z12]
    have hdet_lb : (3 / 4 : ℝ) * T.z11 ^ 2 ≤ torCompDet T := by
      simp only [torCompDet]
      have hsq : (2 * T.z12) ^ 2 ≤ T.z11 ^ 2 := by nlinarith
      nlinarith
    refine ⟨(hsylv.1 T).mpr ⟨ha0, by linarith, by nlinarith [sq_nonneg T.z11]⟩, hdet_lb, ?_⟩
    intro hbneg
    exact ⟨by linarith, by linarith, by linarith⟩

private def torCompMat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma torCompMat2_det (a b c d : ℤ) :
    (torCompMat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  simp [torCompMat2]

private lemma torComp_sl2_minkowski_reduction_aux :
    ∀ (n : ℕ) (T : ShimVarSym2 ℤ),
      T.z11.toNat ≤ n →
      0 < T.z11 →
      0 < torCompDet T →
      ∃ γ : Matrix (Fin 2) (Fin 2) ℤ,
        γ.det = 1 ∧ TorCompInMinkowskiCone (torCompIntToRealSym2 (shimVarSym2Action γ T)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hle ha hdet
    let q : ℤ := (2 * T.z12 + T.z11) / (2 * T.z11)
    let U : Matrix (Fin 2) (Fin 2) ℤ := torCompMat2 1 0 (-q) 1
    have hUdet : U.det = 1 := by simp [U, torCompMat2_det]
    let T' : ShimVarSym2 ℤ := shimVarSym2Action U T
    have hUT := shimVar_sym2Action_fields U T
    have hT'_11 : T'.z11 = T.z11 := by
      dsimp only [T']
      rw [hUT.1]
      simp [U, torCompMat2]
    have hT'_12 : T'.z12 = T.z12 - q * T.z11 := by
      dsimp only [T']
      rw [hUT.2.1]
      simp only [U, torCompMat2, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
      ring
    have hT'_det : torCompDet T' = torCompDet T := by
      have hd := (torComp_sylvester_psd_and_posDef).2.2.2.2.2.2 U T
      rw [hUdet, one_pow, one_mul] at hd
      exact hd
    have h2a_pos : (0 : ℤ) < 2 * T.z11 := by omega
    have hrem_nonneg : 0 ≤ (2 * T.z12 + T.z11) % (2 * T.z11) :=
      Int.emod_nonneg _ (ne_of_gt h2a_pos)
    have hrem_lt : (2 * T.z12 + T.z11) % (2 * T.z11) < 2 * T.z11 :=
      Int.emod_lt_of_pos _ h2a_pos
    have hdiv : 2 * T.z11 * q + (2 * T.z12 + T.z11) % (2 * T.z11) = 2 * T.z12 + T.z11 :=
      Int.mul_ediv_add_emod (2 * T.z12 + T.z11) (2 * T.z11)
    have hbnd_lo : -T.z11 ≤ 2 * T'.z12 := by rw [hT'_12]; linarith
    have hbnd_hi : 2 * T'.z12 ≤ T.z11 := by rw [hT'_12]; linarith
    have hT'_22_pos : 0 < T'.z22 := by
      have : 0 < T'.z11 * T'.z22 - T'.z12 ^ 2 := by rw [← torCompDet, hT'_det]; exact hdet
      rw [hT'_11] at this
      nlinarith [sq_nonneg T'.z12]
    by_cases hca : T'.z11 ≤ T'.z22
    · refine ⟨U, hUdet, ?_, ?_⟩
      · have hloR : -(T'.z11 : ℝ) ≤ 2 * (T'.z12 : ℝ) := by
          rw [hT'_11]; exact_mod_cast hbnd_lo
        have hhiR : 2 * (T'.z12 : ℝ) ≤ (T'.z11 : ℝ) := by
          rw [hT'_11]; exact_mod_cast hbnd_hi
        have habs : |(T'.z12 : ℝ)| ≤ (T'.z11 : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        change 2 * |(T'.z12 : ℝ)| ≤ (T'.z11 : ℝ)
        linarith
      · change (T'.z11 : ℝ) ≤ (T'.z22 : ℝ)
        exact_mod_cast hca
    · let S : Matrix (Fin 2) (Fin 2) ℤ := torCompMat2 0 (-1) 1 0
      have hSdet : S.det = 1 := by simp [S, torCompMat2_det]
      let T'' : ShimVarSym2 ℤ := shimVarSym2Action S T'
      have hT''_11 : T''.z11 = T'.z22 := by
        dsimp only [T'']
        rw [(shimVar_sym2Action_fields S T').1]
        simp [S, torCompMat2]
      have hT''_det : 0 < torCompDet T'' := by
        have hd := (torComp_sylvester_psd_and_posDef).2.2.2.2.2.2 S T'
        rw [hSdet, one_pow, one_mul, hT'_det] at hd
        rw [hd]
        exact hdet
      have hlt : T''.z11.toNat < n := by rw [hT''_11]; omega
      rcases ih T''.z11.toNat hlt T'' le_rfl (by rw [hT''_11]; exact hT'_22_pos) hT''_det with
        ⟨γ₁, hγ₁det, hγ₁red⟩
      refine ⟨γ₁ * (S * U), ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, hγ₁det, hSdet, hUdet]
        ring
      · have hact : shimVarSym2Action (γ₁ * (S * U)) T = shimVarSym2Action γ₁ T'' := by
          have hcomp : ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ) (X : ShimVarSym2 ℤ),
              shimVarSym2Action (A * B) X = shimVarSym2Action A (shimVarSym2Action B X) := by
            intro A B X
            apply (shimVarSym2EquivFin3 ℤ).injective
            rw [(shimVar_sym2Action_eq_congr (A * B) X).2,
              (shimVar_sym2Action_eq_congr A _).2,
              (shimVar_sym2Action_eq_congr B X).2,
              (shimVar_sym2Mat_hom (R := ℤ)).2 A B, Matrix.mulVec_mulVec]
          rw [hcomp γ₁ (S * U) T, hcomp S U T]
        rw [hact]
        exact hγ₁red

/-- Integral Gauss--Minkowski and Voronoi first-reduction theorem: every positive-definite
integral binary symmetric form $T \in \mathrm{Sym}^2_{>0}(\mathbb{Z})$ is
$\mathrm{SL}_2(\mathbb{Z})$-equivalent to a Minkowski-reduced form in $\sigma_{\mathrm{Mink}}$
and $\mathrm{GL}_2(\mathbb{Z})$-equivalent to a form in
$\sigma_{\mathrm{Vor}} \cap \sigma_{\mathrm{Mink}}$. -/
theorem torComp_sl2_minkowski_and_voronoi_reduction (T : ShimVarSym2 ℤ)
    (ha : 0 < T.z11) (hdet : 0 < torCompDet T) :
    (∃ γ : Matrix (Fin 2) (Fin 2) ℤ,
      γ.det = 1 ∧ TorCompInMinkowskiCone (torCompIntToRealSym2 (shimVarSym2Action γ T))) ∧
      (∃ γ : Matrix (Fin 2) (Fin 2) ℤ,
        (γ.det = 1 ∨ γ.det = -1) ∧
          TorCompInVoronoiCone (torCompIntToRealSym2 (shimVarSym2Action γ T)) ∧
          TorCompInMinkowskiCone (torCompIntToRealSym2 (shimVarSym2Action γ T))) := by
  rcases torComp_sl2_minkowski_reduction_aux T.z11.toNat T le_rfl ha hdet with
    ⟨γ, hγdet, hmink⟩
  refine ⟨⟨γ, hγdet, hmink⟩, ?_⟩
  let T₁ := shimVarSym2Action γ T
  by_cases hb : T₁.z12 ≤ 0
  · refine ⟨γ, Or.inl hγdet, ?_, hmink⟩
    have hbR : (torCompIntToRealSym2 T₁).z12 ≤ 0 := by
      change (T₁.z12 : ℝ) ≤ 0
      exact_mod_cast hb
    exact ((torComp_voronoi_unimodular_and_minkowski ℝ).2.2.2.2.2.2.2 _ hmink).2.2 hbR
  · let F : Matrix (Fin 2) (Fin 2) ℤ := torCompMat2 1 0 0 (-1)
    have hFdet : F.det = -1 := by simp [F, torCompMat2_det]
    have hcomp : shimVarSym2Action (F * γ) T = shimVarSym2Action F T₁ := by
      apply (shimVarSym2EquivFin3 ℤ).injective
      rw [(shimVar_sym2Action_eq_congr (F * γ) T).2,
        (shimVar_sym2Action_eq_congr F T₁).2,
        (shimVar_sym2Action_eq_congr γ T).2,
        (shimVar_sym2Mat_hom (R := ℤ)).2 F γ, Matrix.mulVec_mulVec]
    have hFT₁ : shimVarSym2Action F T₁ = ⟨T₁.z11, -T₁.z12, T₁.z22⟩ := by
      have hf := shimVar_sym2Action_fields F T₁
      ext
      · rw [hf.1]; simp [F, torCompMat2]
      · rw [hf.2.1]; simp [F, torCompMat2]
      · rw [hf.2.2]; simp [F, torCompMat2]
    have hminkF : TorCompInMinkowskiCone (torCompIntToRealSym2 (shimVarSym2Action (F * γ) T)) := by
      rw [hcomp, hFT₁]
      simpa [TorCompInMinkowskiCone, torCompIntToRealSym2, abs_neg] using hmink
    have hbneg : (torCompIntToRealSym2 (shimVarSym2Action (F * γ) T)).z12 ≤ 0 := by
      rw [hcomp, hFT₁]
      change ((-T₁.z12 : ℤ) : ℝ) ≤ 0
      have : (-T₁.z12 : ℤ) ≤ 0 := by omega
      exact_mod_cast this
    refine ⟨F * γ, Or.inr (by rw [Matrix.det_mul, hFdet, hγdet]; ring), ?_, hminkF⟩
    exact ((torComp_voronoi_unimodular_and_minkowski ℝ).2.2.2.2.2.2.2 _ hminkF).2.2 hbneg

end SymmetricConeAndReduction

/-! ### 2. Toroidal Boundary Strata and Subcanonical Extension $\mathcal{E}_{k_1,k_2}(-D)$ -/

section BoundaryStrataAndSubcanonical

/-- The three boundary strata of the toroidal and Baily--Borel compactifications of the genus-$2$
Siegel modular threefold $\mathcal{A}_{2,N}$. -/
inductive TorCompBoundaryStratum : Type
  /-- Open Siegel threefold interior $\mathcal{A}_{2,N}$ (torus rank $0$, dimension $3$). -/
  | interior
  /-- $1$-dimensional Klingen cusp stratum $\mathcal{A}_{1,N}$ (torus rank $1$). -/
  | klingenCusp
  /-- $0$-dimensional Siegel cusp stratum (torus rank $2$). -/
  | siegelCusp
  deriving DecidableEq, Repr

/-- Rank $t \in \{0, 1, 2\}$ of the degenerating torus part on each boundary stratum. -/
@[expose]
def torCompTorusRank : TorCompBoundaryStratum → ℕ
  | .interior => 0
  | .klingenCusp => 1
  | .siegelCusp => 2

/-- Genus $g' \in \{2, 1, 0\}$ of the surviving abelian quotient on each boundary stratum. -/
@[expose]
def torCompAbelianGenus : TorCompBoundaryStratum → ℕ
  | .interior => 2
  | .klingenCusp => 1
  | .siegelCusp => 0

/-- Dimension $\frac{g'(g' + 1)}{2} \in \{3, 1, 0\}$ of the Baily--Borel minimal compactification
stratum ($\mathcal{A}_{2,N}$, $\mathcal{A}_{1,N}$, or a point). -/
@[expose]
def torCompBailyBorelDim : TorCompBoundaryStratum → ℕ
  | .interior => 3
  | .klingenCusp => 1
  | .siegelCusp => 0

/-- Dimension of the preimage stratum inside the smooth toroidal compactification
$\overline{\mathcal{A}}_{2,N}^{\mathrm{tor}}$: $3$ on the interior and pure dimension $2$
(divisor $D$) over every boundary cusp. -/
@[expose]
def torCompToroidalDim : TorCompBoundaryStratum → ℕ
  | .interior => 3
  | .klingenCusp => 2
  | .siegelCusp => 2

/-- Codimension of each stratum inside $\overline{\mathcal{A}}_{2,N}^{\mathrm{tor}}$: $0$ on
the interior and $1$ on the boundary divisor $D$. -/
@[expose]
def torCompToroidalCodim (s : TorCompBoundaryStratum) : ℕ :=
  3 - torCompToroidalDim s

/-- Fiber dimension of the blowdown morphism
$\pi : \overline{\mathcal{A}}_{2,N}^{\mathrm{tor}} \to \mathcal{A}_{2,N}^*$ over each
Baily--Borel stratum ($0$ on the interior, $1$ over Klingen cusps $\mathcal{A}_{1,N}$, and $2$
over Siegel cusps). -/
@[expose]
def torCompBlowdownFiberDim : TorCompBoundaryStratum → ℕ
  | .interior => 0
  | .klingenCusp => 1
  | .siegelCusp => 2

/-- Exact dimension and codimension laws for the toroidal compactification
$\overline{\mathcal{A}}_{2,N}^{\mathrm{tor}}$, the Baily--Borel compactification
$\mathcal{A}_{2,N}^*$, and the boundary divisor $D$. -/
theorem torComp_boundary_strata_geometry (s : TorCompBoundaryStratum) :
    torCompTorusRank s + torCompAbelianGenus s = 2 ∧
      torCompBailyBorelDim s = torCompAbelianGenus s * (torCompAbelianGenus s + 1) / 2 ∧
      torCompBailyBorelDim s + torCompBlowdownFiberDim s = torCompToroidalDim s ∧
      (torCompToroidalCodim s = 1 ↔ s ≠ .interior) ∧
      (2 ≤ 3 - torCompBailyBorelDim s ↔ s ≠ .interior) := by
  cases s <;> decide

/-- Half-integral symmetric $2 \times 2$ matrix $T = \begin{pmatrix} n & r/2 \\ r/2 & m
\end{pmatrix} \in \mathrm{Sym}^2(\mathbb{Z})^\vee$ indexing Fourier coefficients of genus-$2$
Siegel modular forms. -/
@[ext]
structure TorCompHalfIntSym : Type where
  /-- Top-left integer entry $n$. -/
  n : ℤ
  /-- Twice the off-diagonal half-integer entry $r = 2 b$. -/
  r : ℤ
  /-- Bottom-right integer entry $m$. -/
  m : ℤ
  deriving DecidableEq, Repr

/-- Scaled determinant $4 \det(T) = 4 n m - r^2 \in \mathbb{Z}$ of a half-integral symmetric
matrix $T = (n, r/2, m)$. -/
@[expose]
def torCompHalfIntDisc (T : TorCompHalfIntSym) : ℤ :=
  4 * T.n * T.m - T.r ^ 2

/-- Half-integral positive-semidefiniteness condition $T \ge 0$. -/
@[expose]
def TorCompHalfIntIsPsd (T : TorCompHalfIntSym) : Prop :=
  0 ≤ T.n ∧ 0 ≤ T.m ∧ 0 ≤ torCompHalfIntDisc T

/-- Half-integral strict positive-definiteness condition $T > 0$. -/
@[expose]
def TorCompHalfIntIsPosDef (T : TorCompHalfIntSym) : Prop :=
  0 < T.n ∧ 0 < torCompHalfIntDisc T

/-- Embeds a half-integral symmetric matrix $T = (n, r/2, m)$ into `ShimVarSym2 ℝ`. -/
@[expose]
noncomputable def torCompHalfIntToSym2Real (T : TorCompHalfIntSym) : ShimVarSym2 ℝ :=
  ⟨(T.n : ℝ), (T.r : ℝ) / 2, (T.m : ℝ)⟩

/-- Integral congruence action $T \mapsto g T g^{\mathsf{T}}$ of $M_2(\mathbb{Z})$ preserving the
half-integral dual lattice $\mathrm{Sym}^2(\mathbb{Z})^\vee$. -/
@[expose]
def torCompHalfIntAction (g : Matrix (Fin 2) (Fin 2) ℤ) (T : TorCompHalfIntSym) :
    TorCompHalfIntSym :=
  ⟨g 0 0 * g 0 0 * T.n + g 0 0 * g 0 1 * T.r + g 0 1 * g 0 1 * T.m,
   2 * g 0 0 * g 1 0 * T.n + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * T.r + 2 * g 0 1 * g 1 1 * T.m,
   g 1 0 * g 1 0 * T.n + g 1 0 * g 1 1 * T.r + g 1 1 * g 1 1 * T.m⟩

/-- Exact compatibility of `TorCompHalfIntIsPsd`, `TorCompHalfIntIsPosDef`, and
`torCompHalfIntAction` with real Sylvester criteria and determinant scaling. -/
theorem torComp_halfInt_action_and_sylvester :
    (∀ T : TorCompHalfIntSym,
      TorCompHalfIntIsPsd T ↔ TorCompIsPsd (torCompHalfIntToSym2Real T)) ∧
      (∀ T : TorCompHalfIntSym,
        TorCompHalfIntIsPosDef T ↔ TorCompIsPosDef (torCompHalfIntToSym2Real T)) ∧
      (∀ T : TorCompHalfIntSym,
        TorCompHalfIntIsPosDef T ↔ TorCompHalfIntIsPsd T ∧ torCompHalfIntDisc T ≠ 0) ∧
      (∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (T : TorCompHalfIntSym),
        torCompHalfIntDisc (torCompHalfIntAction g T) = g.det ^ 2 * torCompHalfIntDisc T) := by
  have hsylv := torComp_sylvester_psd_and_posDef
  have hdetR : ∀ T : TorCompHalfIntSym,
      torCompDet (torCompHalfIntToSym2Real T) = (torCompHalfIntDisc T : ℝ) / 4 := by
    intro T
    simp only [torCompDet, torCompHalfIntToSym2Real, torCompHalfIntDisc]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    rw [hsylv.1, hdetR, TorCompHalfIntIsPsd]
    dsimp only [torCompHalfIntToSym2Real]
    constructor
    · rintro ⟨hn, hm, hd⟩
      refine ⟨by exact_mod_cast hn, by exact_mod_cast hm, ?_⟩
      have hdR : (0 : ℝ) ≤ (torCompHalfIntDisc T : ℝ) := by exact_mod_cast hd
      linarith
    · rintro ⟨hn, hm, hd⟩
      refine ⟨by exact_mod_cast hn, by exact_mod_cast hm, ?_⟩
      have hdR : (0 : ℝ) ≤ (torCompHalfIntDisc T : ℝ) := by linarith
      exact_mod_cast hdR
  · intro T
    rw [hsylv.2.1, hdetR, TorCompHalfIntIsPosDef]
    dsimp only [torCompHalfIntToSym2Real]
    constructor
    · rintro ⟨hn, hd⟩
      refine ⟨by exact_mod_cast hn, ?_⟩
      have hdR : (0 : ℝ) < (torCompHalfIntDisc T : ℝ) := by exact_mod_cast hd
      linarith
    · rintro ⟨hn, hd⟩
      refine ⟨by exact_mod_cast hn, ?_⟩
      have hdR : (0 : ℝ) < (torCompHalfIntDisc T : ℝ) := by linarith
      exact_mod_cast hdR
  · intro T
    constructor
    · rintro ⟨hn, hd⟩
      have hm : 0 ≤ T.m := by
        have : 0 < 4 * T.n * T.m - T.r ^ 2 := hd
        nlinarith [sq_nonneg T.r]
      exact ⟨⟨le_of_lt hn, hm, le_of_lt hd⟩, ne_of_gt hd⟩
    · rintro ⟨⟨hn, _, hd⟩, hne⟩
      have hdpos : 0 < torCompHalfIntDisc T := lt_of_le_of_ne hd (Ne.symm hne)
      have hnpos : 0 < T.n := by
        by_contra hle
        have hn0 : T.n = 0 := by omega
        have : 0 < -(T.r ^ 2) := by simpa [torCompHalfIntDisc, hn0] using hdpos
        nlinarith [sq_nonneg T.r]
      exact ⟨hnpos, hdpos⟩
  · intro g T
    rw [Matrix.det_fin_two]
    simp only [torCompHalfIntDisc, torCompHalfIntAction]
    ring

/-- Boundary rank-$\le 1$ orbit theorem: every degenerate half-integral positive-semidefinite
matrix $T$ ($\det(T) = 0$) lies in the $\mathrm{SL}_2(\mathbb{Z})$-orbit of a Klingen boundary
index $\langle g_0, 0, 0 \rangle$ ($g_0 \in \mathbb{N}$). -/
theorem torComp_rankLeOne_sl2_orbit (T : TorCompHalfIntSym)
    (hpsd : TorCompHalfIntIsPsd T) (hdeg : torCompHalfIntDisc T = 0) :
    ∃ (g₀ : ℕ) (γ : Matrix (Fin 2) (Fin 2) ℤ),
      γ.det = 1 ∧ torCompHalfIntAction γ ⟨(g₀ : ℤ), 0, 0⟩ = T := by
  have heq : 4 * T.n * T.m = T.r ^ 2 := by
    have : 4 * T.n * T.m - T.r ^ 2 = 0 := hdeg
    linarith
  by_cases hn0 : T.n = 0
  · have hr0 : T.r = 0 := by
      have : T.r ^ 2 = 0 := by rw [hn0] at heq; linarith
      exact sq_eq_zero_iff.mp this
    let S : Matrix (Fin 2) (Fin 2) ℤ := torCompMat2 0 (-1) 1 0
    refine ⟨T.m.toNat, S, by simp [S, torCompMat2_det], ?_⟩
    have hmcast : (T.m.toNat : ℤ) = T.m := Int.toNat_of_nonneg hpsd.2.1
    ext <;> simp [torCompHalfIntAction, S, torCompMat2, hn0, hr0, hmcast]
  · have hnpos : 0 < T.n := lt_of_le_of_ne hpsd.1 (Ne.symm hn0)
    have h2r : (2 : ℤ) ∣ T.r := by
      rcases Int.even_or_odd T.r with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨b, by linarith⟩
      · exfalso
        have hodd : 4 * (T.n * T.m) = 4 * (b ^ 2 + b) + 1 := by
          have : 4 * (T.n * T.m) = T.r ^ 2 := by linarith
          rw [this, hb]
          ring
        omega
    rcases h2r with ⟨b, hb⟩
    have hnb : T.n * T.m = b ^ 2 := by
      have : 4 * (T.n * T.m) = 4 * b ^ 2 := by rw [hb] at heq; linarith
      linarith
    let d : ℕ := Int.gcd T.n b
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
      hn0 (Int.gcd_eq_zero_iff.mp hd0).1
    have hdn : (d : ℤ) ∣ T.n := Int.gcd_dvd_left T.n b
    have hdb : (d : ℤ) ∣ b := Int.gcd_dvd_right T.n b
    rcases hdn with ⟨p, hp⟩
    rcases hdb with ⟨q, hq⟩
    have hppos : 0 < p := by nlinarith
    have hgcd1 : Int.gcd p q = 1 := by
      have hmul : Int.gcd ((d : ℤ) * p) ((d : ℤ) * q) = d * Int.gcd p q := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      have hd_eq : d = d * Int.gcd p q := by
        calc
          d = Int.gcd T.n b := rfl
          _ = Int.gcd ((d : ℤ) * p) ((d : ℤ) * q) := by rw [hp, hq]
          _ = d * Int.gcd p q := hmul
      exact Nat.eq_of_mul_eq_mul_left hdpos (by simpa using hd_eq.symm)
    have hcop_pq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
    have hcop_pq2 : IsCoprime p (q ^ 2) := hcop_pq.pow_right
    have hpm : p * T.m = (d : ℤ) * q ^ 2 := by
      have hfull : (d : ℤ) * (p * T.m) = (d : ℤ) * ((d : ℤ) * q ^ 2) := by
        calc
          (d : ℤ) * (p * T.m) = T.n * T.m := by rw [hp]; ring
          _ = b ^ 2 := hnb
          _ = (d : ℤ) * ((d : ℤ) * q ^ 2) := by rw [hq]; ring
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (ne_of_gt hdpos)) hfull
    have hpd : p ∣ (d : ℤ) := hcop_pq2.dvd_of_dvd_mul_right ⟨T.m, by linarith⟩
    rcases hpd with ⟨g, hg⟩
    have hgpos : 0 < g := by nlinarith
    have htm : T.m = g * q ^ 2 := by
      have : p * T.m = p * (g * q ^ 2) := by rw [hpm, hg]; ring
      exact mul_left_cancel₀ (ne_of_gt hppos) this
    let u : ℤ := Int.gcdA p q
    let v : ℤ := Int.gcdB p q
    have hbez : p * u + q * v = 1 := by
      have := Int.gcd_eq_gcd_ab p q
      rw [hgcd1] at this
      simpa [u, v] using this.symm
    let γ : Matrix (Fin 2) (Fin 2) ℤ := torCompMat2 p (-v) q u
    refine ⟨g.toNat, γ, ?_, ?_⟩
    · simp only [γ, torCompMat2_det]
      linarith
    · have hgcast : (g.toNat : ℤ) = g := Int.toNat_of_nonneg (le_of_lt hgpos)
      ext
      · simp only [torCompHalfIntAction, γ, torCompMat2, Matrix.of_apply, ↓reduceIte,
          Fin.reduceEq, hgcast, hp, hg]
        ring
      · simp only [torCompHalfIntAction, γ, torCompMat2, Matrix.of_apply, ↓reduceIte,
          Fin.reduceEq, hgcast, hb, hq, hg]
        ring
      · simp only [torCompHalfIntAction, γ, torCompMat2, Matrix.of_apply, ↓reduceIte,
          Fin.reduceEq, hgcast, htm]
        ring

/-- Formal vector-valued genus-$2$ Siegel $q$-expansion of fiber rank $d$ over a ring $R$,
indexed by half-integral symmetric matrices $T \in \mathrm{Sym}^2(\mathbb{Z})^\vee$. -/
abbrev TorCompQExp (d : ℕ) (R : Type*) : Type _ :=
  TorCompHalfIntSym → (Fin d → R)

/-- Canonical extension condition $\mathcal{E}_{k_1,k_2}$: holomorphy across the toroidal boundary
divisor $D$, meaning all Fourier coefficients with non-PSD index $T \notin \mathrm{Sym}^2_+$
vanish. -/
@[expose]
def TorCompIsCanonicalSec {d : ℕ} {R : Type*} [Zero R] (f : TorCompQExp d R) : Prop :=
  ∀ T : TorCompHalfIntSym, ¬ TorCompHalfIntIsPsd T → f T = 0

/-- Vanishing along the toroidal boundary divisor $D$: all Fourier coefficients indexed by
degenerate PSD matrices $T \ge 0$ with $\det(T) = 0$ vanish. -/
@[expose]
def TorCompVanishesOnBoundaryD {d : ℕ} {R : Type*} [Zero R] (f : TorCompQExp d R) : Prop :=
  ∀ T : TorCompHalfIntSym, TorCompHalfIntIsPsd T → torCompHalfIntDisc T = 0 → f T = 0

/-- Subcanonical extension condition $\mathcal{E}_{k_1,k_2}^{\mathrm{sub}} =
\mathcal{E}_{k_1,k_2}(-D)$ characterizing cusp forms: supported strictly on positive-definite
half-integral indices $T > 0$. -/
@[expose]
def TorCompIsSubcanonicalSec {d : ℕ} {R : Type*} [Zero R] (f : TorCompQExp d R) : Prop :=
  ∀ T : TorCompHalfIntSym, ¬ TorCompHalfIntIsPosDef T → f T = 0

/-- Siegel $\Phi$-operator extracting the constant term $a(0, 0, 0)$ at the $0$-dimensional
Siegel cusp. -/
@[expose]
def torCompSiegelPhi {d : ℕ} {R : Type*} (f : TorCompQExp d R) : Fin d → R :=
  f ⟨0, 0, 0⟩

/-- Klingen boundary restriction extracting the rank-$\le 1$ Fourier coefficients $a(k, 0, 0)$
along the $1$-dimensional Klingen cusp $\mathcal{A}_{1,N}$. -/
@[expose]
def torCompKlingenRes {d : ℕ} {R : Type*} (f : TorCompQExp d R) (k : ℕ) : Fin d → R :=
  f ⟨(k : ℤ), 0, 0⟩

/-- $R$-submodule of canonical holomorphic formal $q$-expansions of fiber rank $d$. -/
@[expose]
def torCompCanonicalSubmodule (d : ℕ) (R : Type*) [CommRing R] :
    Submodule R (TorCompQExp d R) where
  carrier := {f | TorCompIsCanonicalSec f}
  add_mem' {f g} hf hg T hT := by
    change f T + g T = 0
    rw [hf T hT, hg T hT, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf T hT := by
    change c • f T = 0
    rw [hf T hT, smul_zero]

/-- $R$-submodule of subcanonical (cuspidal) formal $q$-expansions $\mathcal{E}(-D)$ of fiber
rank $d$. -/
@[expose]
def torCompSubcanonicalSubmodule (d : ℕ) (R : Type*) [CommRing R] :
    Submodule R (TorCompQExp d R) where
  carrier := {f | TorCompIsSubcanonicalSec f}
  add_mem' {f g} hf hg T hT := by
    change f T + g T = 0
    rw [hf T hT, hg T hT, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf T hT := by
    change c • f T = 0
    rw [hf T hT, smul_zero]

/-- Characterization of the subcanonical extension $\mathcal{E}_{k_1,k_2}^{\mathrm{sub}} =
\mathcal{E}_{k_1,k_2}(-D)$:
1. A formal $q$-expansion is subcanonical iff it is canonical and vanishes along $D$.
2. `torCompSubcanonicalSubmodule d R ≤ torCompCanonicalSubmodule d R`.
3. For any $\mathrm{SL}_2(\mathbb{Z})$-equivariant canonical section $f$, $f$ is subcanonical
   (cuspidal) if and only if its Klingen boundary restriction `torCompKlingenRes f` vanishes
   identically (which in particular forces `torCompSiegelPhi f = 0`). -/
theorem torComp_subcanonical_iff_vanishing_on_D (d : ℕ) (R : Type*) [CommRing R] :
    (∀ f : TorCompQExp d R,
      TorCompIsSubcanonicalSec f ↔ TorCompIsCanonicalSec f ∧ TorCompVanishesOnBoundaryD f) ∧
      torCompSubcanonicalSubmodule d R ≤ torCompCanonicalSubmodule d R ∧
      (∀ f : TorCompQExp d R,
        TorCompIsCanonicalSec f →
        (∀ (γ : Matrix (Fin 2) (Fin 2) ℤ) (T : TorCompHalfIntSym),
          γ.det = 1 → (f (torCompHalfIntAction γ T) = 0 ↔ f T = 0)) →
        (TorCompIsSubcanonicalSec f ↔ ∀ k : ℕ, torCompKlingenRes f k = 0)) := by
  have hiff : ∀ f : TorCompQExp d R,
      TorCompIsSubcanonicalSec f ↔ TorCompIsCanonicalSec f ∧ TorCompVanishesOnBoundaryD f := by
    intro f
    have hpd := (torComp_halfInt_action_and_sylvester).2.2.1
    constructor
    · intro hsub
      refine ⟨fun T hnotpsd ↦ hsub T fun hpos ↦ hnotpsd ((hpd T).mp hpos).1,
        fun T _ hdisc ↦ hsub T fun hpos ↦ ((hpd T).mp hpos).2 hdisc⟩
    · rintro ⟨hcan, hvan⟩ T hnotpos
      by_cases hpsd : TorCompHalfIntIsPsd T
      · have hdisc : torCompHalfIntDisc T = 0 := by
          by_contra hne
          exact hnotpos ((hpd T).mpr ⟨hpsd, hne⟩)
        exact hvan T hpsd hdisc
      · exact hcan T hpsd
  refine ⟨hiff, fun f hf ↦ ((hiff f).mp hf).1, ?_⟩
  intro f hcan hequiv
  constructor
  · intro hsub k
    have hpsd : TorCompHalfIntIsPsd ⟨(k : ℤ), 0, 0⟩ := by
      refine ⟨Int.natCast_nonneg k, le_rfl, ?_⟩
      simp [torCompHalfIntDisc]
    have hdisc : torCompHalfIntDisc ⟨(k : ℤ), 0, 0⟩ = 0 := by
      simp [torCompHalfIntDisc]
    exact ((hiff f).mp hsub).2 ⟨(k : ℤ), 0, 0⟩ hpsd hdisc
  · intro hklingen
    rw [hiff]
    refine ⟨hcan, fun T hpsd hdisc ↦ ?_⟩
    rcases torComp_rankLeOne_sl2_orbit T hpsd hdisc with ⟨g₀, γ, hdet, hact⟩
    rw [← hact, hequiv γ ⟨(g₀ : ℤ), 0, 0⟩ hdet]
    exact hklingen g₀

end BoundaryStrataAndSubcanonical

/-! ### 3. Algebraic Faltings--Chai $q$-Expansion Principle over $\mathbb{Z}[1/N]$ -/

section QExpansionPrinciple

/-- Canonical inclusion homomorphism $\mathbb{Z}[1/N] \hookrightarrow \mathbb{Q}$ for $N \ne 0$. -/
@[expose]
noncomputable def torCompToRat (N : ℕ) (hN : N ≠ 0) : modStackBaseRing N →+* ℚ :=
  IsLocalization.Away.lift (x := (N : ℤ)) (g := Int.castRingHom ℚ) <| by
    have hne : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN
    exact isUnit_iff_ne_zero.mpr hne

/-- The canonical embedding $\mathbb{Z}[1/N] \hookrightarrow \mathbb{Q}$ ($N \ne 0$) is
injective. -/
theorem torComp_toRat_injective (N : ℕ) (hN : N ≠ 0) :
    Function.Injective (torCompToRat N hN) := by
  intro x y hxy
  rcases IsLocalization.mk'_surjective (Submonoid.powers (N : ℤ)) x with ⟨⟨a, s⟩, rfl⟩
  rcases IsLocalization.mk'_surjective (Submonoid.powers (N : ℤ)) y with ⟨⟨b, t⟩, rfl⟩
  have hlift : ∀ (c : ℤ) (u : Submonoid.powers (N : ℤ)),
      torCompToRat N hN (IsLocalization.mk' (modStackBaseRing N) c u) * ((u : ℤ) : ℚ) =
        (c : ℚ) := by
    intro c u
    have hmul := IsLocalization.mk'_spec (M := Submonoid.powers (N : ℤ))
      (S := modStackBaseRing N) c u
    have hmap := congrArg (torCompToRat N hN) hmul
    have halg : ∀ z : ℤ, torCompToRat N hN (algebraMap ℤ (modStackBaseRing N) z) = (z : ℚ) := by
      intro z
      simp [torCompToRat]
    rw [map_mul, halg, halg] at hmap
    exact hmap
  have hcrossQ : (a : ℚ) * ((t : ℤ) : ℚ) = (b : ℚ) * ((s : ℤ) : ℚ) := by
    calc
      (a : ℚ) * ((t : ℤ) : ℚ)
          = torCompToRat N hN (IsLocalization.mk' (modStackBaseRing N) a s) *
              ((s : ℤ) : ℚ) * ((t : ℤ) : ℚ) := by rw [hlift a s]
      _ = torCompToRat N hN (IsLocalization.mk' (modStackBaseRing N) b t) *
              ((t : ℤ) : ℚ) * ((s : ℤ) : ℚ) := by rw [hxy]; ring
      _ = (b : ℚ) * ((s : ℤ) : ℚ) := by rw [hlift b t]
  have hcrossZ : a * (t : ℤ) = b * (s : ℤ) := by exact_mod_cast hcrossQ
  rw [IsLocalization.mk'_eq_iff_eq]
  simpa [mul_comm] using congrArg (algebraMap ℤ (modStackBaseRing N)) hcrossZ

/-- Canonical reduction ring homomorphism $\mathbb{Z}[1/N] \to \mathbb{Z}/\ell^r\mathbb{Z}$ for
every prime $\ell \nmid N$ and every $r \in \mathbb{N}$. -/
@[expose]
noncomputable def torCompRedModPrimePow (N ℓ r : ℕ) (hℓ : Nat.Prime ℓ) (hndvd : ¬ ℓ ∣ N) :
    modStackBaseRing N →+* ZMod (ℓ ^ r) :=
  IsLocalization.Away.lift (x := (N : ℤ)) (g := Int.castRingHom (ZMod (ℓ ^ r))) <| by
    have hcop : Nat.Coprime N (ℓ ^ r) := ((hℓ.coprime_iff_not_dvd.mpr hndvd).symm).pow_right r
    have hunit : IsUnit ((N : ℕ) : ZMod (ℓ ^ r)) := (ZMod.isUnit_iff_coprime N (ℓ ^ r)).mpr hcop
    simpa using hunit

/-- Exact base-change compatibility in the mod-$\ell^r$ reduction tower: composing
$\mathbb{Z}[1/N] \to \mathbb{Z}/\ell^{r_2}\mathbb{Z}$ with the canonical projection
$\mathbb{Z}/\ell^{r_2}\mathbb{Z} \to \mathbb{Z}/\ell^{r_1}\mathbb{Z}$ ($r_1 \le r_2$) yields
`torCompRedModPrimePow N ℓ r₁`. -/
theorem torComp_redModPrimePow_compat (N ℓ r₁ r₂ : ℕ) (hle : r₁ ≤ r₂)
    (hℓ : Nat.Prime ℓ) (hndvd : ¬ ℓ ∣ N) :
    (ZMod.castHom (pow_dvd_pow ℓ hle) (ZMod (ℓ ^ r₁))).comp
        (torCompRedModPrimePow N ℓ r₂ hℓ hndvd) =
      torCompRedModPrimePow N ℓ r₁ hℓ hndvd := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ))
  ext
  simp [torCompRedModPrimePow]

/-- Exact kernel characterization of reduction $\mathbb{Z}[1/N] \to \mathbb{Z}/\ell^r\mathbb{Z}$
for primes $\ell \nmid N$: an element $x \in \mathbb{Z}[1/N]$ vanishes modulo $\ell^r$ if and only
if $x = \ell^r y$ for some (unique) $y \in \mathbb{Z}[1/N]$. -/
theorem torComp_ker_redModPrimePow (N ℓ r : ℕ) (hℓ : Nat.Prime ℓ) (hndvd : ¬ ℓ ∣ N)
    (x : modStackBaseRing N) :
    torCompRedModPrimePow N ℓ r hℓ hndvd x = 0 ↔
      ∃ y : modStackBaseRing N, x = ((ℓ ^ r : ℕ) : modStackBaseRing N) * y := by
  have halg : ∀ z : ℤ,
      torCompRedModPrimePow N ℓ r hℓ hndvd (algebraMap ℤ (modStackBaseRing N) z) =
        (z : ZMod (ℓ ^ r)) := by
    intro z
    simp [torCompRedModPrimePow]
  constructor
  · intro hx
    rcases IsLocalization.mk'_surjective (Submonoid.powers (N : ℤ)) x with ⟨⟨a, s⟩, rfl⟩
    have hmul := IsLocalization.mk'_spec (M := Submonoid.powers (N : ℤ))
      (S := modStackBaseRing N) a s
    have hmap := congrArg (torCompRedModPrimePow N ℓ r hℓ hndvd) hmul
    rw [map_mul, hx, zero_mul, halg a] at hmap
    have hdvd : ((ℓ ^ r : ℕ) : ℤ) ∣ a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd a (ℓ ^ r)).mp hmap.symm
    rcases hdvd with ⟨c, hc⟩
    refine ⟨IsLocalization.mk' (modStackBaseRing N) c s, ?_⟩
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hspec := IsLocalization.mk'_spec (M := Submonoid.powers (N : ℤ))
      (S := modStackBaseRing N) c s
    calc
      algebraMap ℤ (modStackBaseRing N) a
          = algebraMap ℤ (modStackBaseRing N) (((ℓ ^ r : ℕ) : ℤ) * c) := by rw [hc]
      _ = ((ℓ ^ r : ℕ) : modStackBaseRing N) * algebraMap ℤ (modStackBaseRing N) c := by
            rw [map_mul]
            simp
      _ = ((ℓ ^ r : ℕ) : modStackBaseRing N) *
            (IsLocalization.mk' (modStackBaseRing N) c s *
              algebraMap ℤ (modStackBaseRing N) (s : ℤ)) := by rw [hspec]
      _ = ((ℓ ^ r : ℕ) : modStackBaseRing N) * IsLocalization.mk' (modStackBaseRing N) c s *
            algebraMap ℤ (modStackBaseRing N) (s : ℤ) := by ring
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- $\ell$-adic separation of $\mathbb{Z}[1/N]$ for primes $\ell \nmid N$: any element vanishing
modulo $\ell^r$ for all $r \in \mathbb{N}$ equals $0$. -/
theorem torComp_baseRing_ellAdic_sep (N ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hndvd : ¬ ℓ ∣ N)
    (x : modStackBaseRing N)
    (hall : ∀ r : ℕ, torCompRedModPrimePow N ℓ r hℓ hndvd x = 0) :
    x = 0 := by
  rcases IsLocalization.mk'_surjective (Submonoid.powers (N : ℤ)) x with ⟨⟨a, s⟩, rfl⟩
  have ha0 : a = 0 := by
    by_contra hane
    have hr := hall (a.natAbs + 1)
    have hmul := IsLocalization.mk'_spec (M := Submonoid.powers (N : ℤ))
      (S := modStackBaseRing N) a s
    have halg : torCompRedModPrimePow N ℓ (a.natAbs + 1) hℓ hndvd
        (algebraMap ℤ (modStackBaseRing N) a) = (a : ZMod (ℓ ^ (a.natAbs + 1))) := by
      simp [torCompRedModPrimePow]
    have hmap := congrArg (torCompRedModPrimePow N ℓ (a.natAbs + 1) hℓ hndvd) hmul
    rw [map_mul, hr, zero_mul, halg] at hmap
    have hdvd : ((ℓ ^ (a.natAbs + 1) : ℕ) : ℤ) ∣ a :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd a (ℓ ^ (a.natAbs + 1))).mp hmap.symm
    have hndvdN : ℓ ^ (a.natAbs + 1) ∣ a.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hle : ℓ ^ (a.natAbs + 1) ≤ a.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hane) hndvdN
    have hpow_gt : a.natAbs < ℓ ^ (a.natAbs + 1) := by
      have h2 : 2 ≤ ℓ := hℓ.two_le
      have hpow2 : a.natAbs + 1 < 2 ^ (a.natAbs + 1) := Nat.lt_two_pow_self
      have hmono : 2 ^ (a.natAbs + 1) ≤ ℓ ^ (a.natAbs + 1) := Nat.pow_le_pow_left h2 _
      omega
    omega
  dsimp only
  rw [ha0, IsLocalization.mk'_zero]

/-- Coefficientwise base change of formal vector-valued $q$-expansions along a ring homomorphism
$\varphi : R \to S$. -/
@[expose]
def torCompBaseChangeQExp {d : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (f : TorCompQExp d R) : TorCompQExp d S :=
  fun T i ↦ φ (f T i)

/-- $\ell$-saturation predicate for a $\mathbb{Z}[1/N]$-submodule $M$ of formal $q$-expansions:
if $\ell \cdot f \in M$, then $f \in M$. -/
@[expose]
def TorCompIsEllSaturated {d N : ℕ} (ℓ : ℕ)
    (M : Submodule (modStackBaseRing N) (TorCompQExp d (modStackBaseRing N))) : Prop :=
  ∀ f : TorCompQExp d (modStackBaseRing N),
    ((ℓ : ℕ) : modStackBaseRing N) • f ∈ M → f ∈ M

/-- Base change along any ring homomorphism $\varphi : R \to S$ preserves canonical holomorphy,
subcanonical cuspidality, the Siegel $\Phi$-operator, and the Klingen boundary restriction. -/
theorem torComp_baseChangeQExp_preserves {d : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (f : TorCompQExp d R) :
    (TorCompIsCanonicalSec f → TorCompIsCanonicalSec (torCompBaseChangeQExp φ f)) ∧
      (TorCompIsSubcanonicalSec f → TorCompIsSubcanonicalSec (torCompBaseChangeQExp φ f)) ∧
      torCompSiegelPhi (torCompBaseChangeQExp φ f) = (fun i ↦ φ (torCompSiegelPhi f i)) ∧
      (∀ k : ℕ, torCompKlingenRes (torCompBaseChangeQExp φ f) k =
        fun i ↦ φ (torCompKlingenRes f k i)) := by
  refine ⟨?_, ?_, rfl, fun _ ↦ rfl⟩
  · intro hf T hT
    ext i
    change φ (f T i) = 0
    rw [hf T hT]
    exact map_zero φ
  · intro hf T hT
    ext i
    change φ (f T i) = 0
    rw [hf T hT]
    exact map_zero φ

/-- Algebraic Faltings--Chai $q$-expansion principle over $\mathbb{Z}[1/N]$ and modulo $\ell^r$:
1. Base change $\mathbb{Z}[1/N] \hookrightarrow \mathbb{Q}$ is injective on formal $q$-expansions
   ($N \ne 0$).
2. For every prime $\ell \nmid N$ and $r \in \mathbb{N}$, a formal $q$-expansion $f$ over
   $\mathbb{Z}[1/N]$ vanishes modulo $\ell^r$ iff $f = \ell^r \cdot g$ for an integral
   $q$-expansion $g$ over $\mathbb{Z}[1/N]$.
3. Base change commutes with the mod-$\ell^r$ reduction tower, and vanishing modulo $\ell^r$ for
   all $r \in \mathbb{N}$ implies $f = 0$ over $\mathbb{Z}[1/N]$. -/
theorem torComp_qExpansion_principle (d N ℓ : ℕ) (hN : N ≠ 0) (hℓ : Nat.Prime ℓ)
    (hndvd : ¬ ℓ ∣ N) :
    Function.Injective (torCompBaseChangeQExp (d := d) (torCompToRat N hN)) ∧
      (∀ (r : ℕ) (f : TorCompQExp d (modStackBaseRing N)),
        torCompBaseChangeQExp (torCompRedModPrimePow N ℓ r hℓ hndvd) f = 0 ↔
          ∃ g : TorCompQExp d (modStackBaseRing N),
            f = ((ℓ ^ r : ℕ) : modStackBaseRing N) • g) ∧
      (∀ (r₁ r₂ : ℕ) (hle : r₁ ≤ r₂) (f : TorCompQExp d (modStackBaseRing N)),
        torCompBaseChangeQExp (ZMod.castHom (pow_dvd_pow ℓ hle) (ZMod (ℓ ^ r₁)))
            (torCompBaseChangeQExp (torCompRedModPrimePow N ℓ r₂ hℓ hndvd) f) =
          torCompBaseChangeQExp (torCompRedModPrimePow N ℓ r₁ hℓ hndvd) f) ∧
      (∀ f : TorCompQExp d (modStackBaseRing N),
        (∀ r : ℕ, torCompBaseChangeQExp (torCompRedModPrimePow N ℓ r hℓ hndvd) f = 0) →
        f = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g hfg
    ext T i
    exact torComp_toRat_injective N hN (congrArg (fun h : TorCompQExp d ℚ ↦ h T i) hfg)
  · intro r f
    constructor
    · intro hzero
      have hcoeff : ∀ T i,
          ∃ y : modStackBaseRing N, f T i = ((ℓ ^ r : ℕ) : modStackBaseRing N) * y := by
        intro T i
        have hTi : torCompRedModPrimePow N ℓ r hℓ hndvd (f T i) = 0 :=
          congrArg (fun h : TorCompQExp d (ZMod (ℓ ^ r)) ↦ h T i) hzero
        exact (torComp_ker_redModPrimePow N ℓ r hℓ hndvd (f T i)).mp hTi
      refine ⟨fun T i ↦ Classical.choose (hcoeff T i), ?_⟩
      ext T i
      exact Classical.choose_spec (hcoeff T i)
    · rintro ⟨g, rfl⟩
      ext T i
      change torCompRedModPrimePow N ℓ r hℓ hndvd
          (((ℓ ^ r : ℕ) : modStackBaseRing N) * g T i) = 0
      exact (torComp_ker_redModPrimePow N ℓ r hℓ hndvd _).mpr ⟨g T i, rfl⟩
  · intro r₁ r₂ hle f
    ext T i
    have hc := torComp_redModPrimePow_compat N ℓ r₁ r₂ hle hℓ hndvd
    exact congrArg (fun φ : modStackBaseRing N →+* ZMod (ℓ ^ r₁) ↦ φ (f T i)) hc
  · intro f hall
    ext T i
    exact torComp_baseRing_ellAdic_sep N ℓ hℓ hndvd (f T i) fun r ↦
      congrArg (fun h : TorCompQExp d (ZMod (ℓ ^ r)) ↦ h T i) (hall r)

/-- Faltings--Chai mod-$\ell^r$ injectivity on $\ell$-saturated submodules of formal
$q$-expansions over $\mathbb{Z}[1/N]$: if $M \le \mathrm{TorCompQExp}\,d\,(\mathbb{Z}[1/N])$ is
$\ell$-saturated and $\ell \nmid N$, then for every $r \in \mathbb{N}$ and $f \in M$, the
reduction of $f$ modulo $\ell^r$ vanishes iff $f \in \ell^r M$ (so the induced map
$M / \ell^r M \to \mathrm{TorCompQExp}\,d\,(\mathbb{Z}/\ell^r\mathbb{Z})$ is injective). -/
theorem torComp_qExpansion_saturated_mod_injective (d N ℓ : ℕ) (hN : N ≠ 0) (hℓ : Nat.Prime ℓ)
    (hndvd : ¬ ℓ ∣ N)
    (M : Submodule (modStackBaseRing N) (TorCompQExp d (modStackBaseRing N)))
    (hsat : TorCompIsEllSaturated ℓ M) :
    ∀ (r : ℕ) (f : TorCompQExp d (modStackBaseRing N)), f ∈ M →
      (torCompBaseChangeQExp (torCompRedModPrimePow N ℓ r hℓ hndvd) f = 0 ↔
        ∃ g ∈ M, f = ((ℓ ^ r : ℕ) : modStackBaseRing N) • g) := by
  have hprinc := torComp_qExpansion_principle d N ℓ hN hℓ hndvd
  have hsat_pow : ∀ (r : ℕ) (g : TorCompQExp d (modStackBaseRing N)),
      ((ℓ ^ r : ℕ) : modStackBaseRing N) • g ∈ M → g ∈ M := by
    intro r
    induction r with
    | zero =>
      intro g hg
      simpa using hg
    | succ r ih =>
      intro g hg
      have hsplit : ((ℓ ^ (r + 1) : ℕ) : modStackBaseRing N) • g =
          ((ℓ : ℕ) : modStackBaseRing N) • (((ℓ ^ r : ℕ) : modStackBaseRing N) • g) := by
        rw [pow_succ', Nat.cast_mul, mul_smul]
      rw [hsplit] at hg
      exact ih g (hsat _ hg)
  intro r f hfM
  constructor
  · intro hzero
    rcases (hprinc.2.1 r f).mp hzero with ⟨g, rfl⟩
    exact ⟨g, hsat_pow r g hfM, rfl⟩
  · rintro ⟨g, _, rfl⟩
    exact (hprinc.2.1 r _).mpr ⟨g, rfl⟩

end QExpansionPrinciple

/-! ### 4. Zero-Hypothesis Ground Realizations and 4-Way Sharpness Suite -/

section GroundAndSharpness

/-- Concrete rank-$4$ (regular weight $(6, 3)$, $m = 2$) cuspidal (subcanonical) formal
$q$-expansion over $\mathbb{Z}[1/3]$, supported at the positive-definite index
$T_0 = \langle 1, 0, 1 \rangle$ ($\det = 1$). -/
@[expose]
def torCompGroundCuspExp : TorCompQExp 4 (modStackBaseRing 3) :=
  fun T i ↦ if T = ⟨1, 0, 1⟩ ∧ i = 0 then 1 else 0

/-- Concrete rank-$4$ canonical non-cuspidal (Eisenstein-type) formal $q$-expansion over
$\mathbb{Z}[1/3]$, supported at $\langle 0, 0, 0 \rangle$ and $\langle 1, 0, 0 \rangle$. -/
@[expose]
def torCompGroundEisExp : TorCompQExp 4 (modStackBaseRing 3) :=
  fun T i ↦ if (T = ⟨0, 0, 0⟩ ∨ T = ⟨1, 0, 0⟩) ∧ i = 0 then 1 else 0

/-- Zero-hypothesis ground realizations at regular weight $(6, 3)$ ($m = 2$, rank $4$), level
$N = 3$, and good-reduction prime $\ell = 11$ ($r = 1, 2$):
1. Explicit Voronoi/Minkowski reduction of $\langle 2, -1, 2 \rangle \in \sigma_{\mathrm{Vor}}
   \cap \sigma_{\mathrm{Mink}}$ (Voronoi coordinates $(1, 1, 1)$, $\det = 3$) and
   $\mathrm{SL}_2(\mathbb{Z})$-reduction of $\langle 5, 7, 10 \rangle$.
2. `torCompGroundCuspExp` lies in $\mathcal{E}_{6,3}(-D)$, reduces compatibly to
   $\mathbb{Z}/11\mathbb{Z}$ and $\mathbb{Z}/121\mathbb{Z}$ with nonzero reduction at both levels,
   and agrees under the tower projection $\mathbb{Z}/121\mathbb{Z} \to \mathbb{Z}/11\mathbb{Z}$.
3. `torCompGroundEisExp` witnesses strict containment
   $\mathcal{E}_{6,3}(-D) \subsetneq \mathcal{E}_{6,3}$. -/
theorem torComp_ground_realizations_m2_ell11 :
    (TorCompInVoronoiCone (torCompIntToRealSym2 ⟨2, -1, 2⟩) ∧
      TorCompInMinkowskiCone (torCompIntToRealSym2 ⟨2, -1, 2⟩) ∧
      torCompVoronoiCoords (⟨2, -1, 2⟩ : ShimVarSym2 ℤ) = ![1, 1, 1] ∧
      torCompDet (⟨2, -1, 2⟩ : ShimVarSym2 ℤ) = 3) ∧
      (∃ γ : Matrix (Fin 2) (Fin 2) ℤ,
        γ.det = 1 ∧
          TorCompInMinkowskiCone (torCompIntToRealSym2 (shimVarSym2Action γ ⟨5, 7, 10⟩))) ∧
      TorCompIsSubcanonicalSec torCompGroundCuspExp ∧
      (torCompBaseChangeQExp (torCompRedModPrimePow 3 11 1 (by norm_num) (by decide))
          torCompGroundCuspExp ≠ 0 ∧
        torCompBaseChangeQExp (torCompRedModPrimePow 3 11 2 (by norm_num) (by decide))
          torCompGroundCuspExp ≠ 0 ∧
        torCompBaseChangeQExp (ZMod.castHom (pow_dvd_pow 11 (by decide : 1 ≤ 2)) (ZMod (11 ^ 1)))
          (torCompBaseChangeQExp (torCompRedModPrimePow 3 11 2 (by norm_num) (by decide))
            torCompGroundCuspExp) =
          torCompBaseChangeQExp (torCompRedModPrimePow 3 11 1 (by norm_num) (by decide))
            torCompGroundCuspExp) ∧
      (TorCompIsCanonicalSec torCompGroundEisExp ∧ ¬ TorCompIsSubcanonicalSec torCompGroundEisExp) ∧
      torCompSubcanonicalSubmodule 4 (modStackBaseRing 3) <
        torCompCanonicalSubmodule 4 (modStackBaseRing 3) := by
  have h11 : Nat.Prime 11 := by norm_num
  have hndvd : ¬ 11 ∣ 3 := by decide
  have hcusp : TorCompIsSubcanonicalSec torCompGroundCuspExp := by
    intro T hnotpos
    have hne : T ≠ ⟨1, 0, 1⟩ := by
      intro hEq
      subst hEq
      exact hnotpos ⟨by decide, by decide⟩
    ext i
    simp [torCompGroundCuspExp, hne]
  have heis_can : TorCompIsCanonicalSec torCompGroundEisExp := by
    intro T hnotpsd
    have hne0 : T ≠ ⟨0, 0, 0⟩ := by
      intro hEq; subst hEq
      exact hnotpsd ⟨le_rfl, le_rfl, by decide⟩
    have hne1 : T ≠ ⟨1, 0, 0⟩ := by
      intro hEq; subst hEq
      exact hnotpsd ⟨by decide, le_rfl, by decide⟩
    ext i
    simp [torCompGroundEisExp, hne0, hne1]
  have heis_not_sub : ¬ TorCompIsSubcanonicalSec torCompGroundEisExp := by
    intro hsub
    have h0 := hsub ⟨0, 0, 0⟩ (by intro h; exact lt_irrefl (0 : ℤ) h.1)
    have hval := congrArg (fun v : Fin 4 → modStackBaseRing 3 ↦ v 0) h0
    have h10 : (1 : modStackBaseRing 3) = 0 := by simpa [torCompGroundEisExp] using hval
    have hred := congrArg (torCompRedModPrimePow 3 11 1 h11 hndvd) h10
    rw [map_one, map_zero] at hred
    exact absurd hred (by decide)
  refine ⟨?_, ?_, hcusp, ?_, ⟨heis_can, heis_not_sub⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, by decide⟩
    · simp only [TorCompInVoronoiCone, torCompIntToRealSym2]
      norm_num
    · simp only [TorCompInMinkowskiCone, torCompIntToRealSym2]
      norm_num
    · ext i
      fin_cases i <;> decide
  · exact (torComp_sl2_minkowski_and_voronoi_reduction ⟨5, 7, 10⟩ (by decide) (by decide)).1
  · refine ⟨?_, ?_, ?_⟩
    · intro hzero
      have hval := congrArg (fun h : TorCompQExp 4 (ZMod (11 ^ 1)) ↦ h ⟨1, 0, 1⟩ 0) hzero
      have h10 : (1 : ZMod (11 ^ 1)) = 0 := by
        simpa [torCompBaseChangeQExp, torCompGroundCuspExp] using hval
      exact absurd h10 (by decide)
    · intro hzero
      have hval := congrArg (fun h : TorCompQExp 4 (ZMod (11 ^ 2)) ↦ h ⟨1, 0, 1⟩ 0) hzero
      have h10 : (1 : ZMod (11 ^ 2)) = 0 := by
        simpa [torCompBaseChangeQExp, torCompGroundCuspExp] using hval
      exact absurd h10 (by decide)
    · exact (torComp_qExpansion_principle 4 3 11 (by decide) h11 hndvd).2.2.1
        1 2 (by decide) torCompGroundCuspExp
  · refine lt_of_le_of_ne (torComp_subcanonical_iff_vanishing_on_D 4 (modStackBaseRing 3)).2.1 ?_
    intro heq
    have hmem : torCompGroundEisExp ∈ torCompSubcanonicalSubmodule 4 (modStackBaseRing 3) := by
      rw [heq]
      exact heis_can
    exact heis_not_sub hmem

/-- Concrete rank-$1$ boundary formal $q$-expansion supported at $\langle 1, 2, 1 \rangle$
($\det = 0$), witnessing that vanishing of the Siegel $\Phi$-operator does not imply
subcanonical cuspidality. -/
@[expose]
def torCompSharpnessRankOneExp : TorCompQExp 1 ℤ :=
  fun T _ ↦ if T = ⟨1, 2, 1⟩ then 1 else 0

/-- Concrete $11$-multiple of `torCompGroundCuspExp` over $\mathbb{Z}[1/3]$ used to test
saturation sharpness modulo $11$. -/
@[expose]
def torCompSharpnessUnsatExp : TorCompQExp 4 (modStackBaseRing 3) :=
  ((11 : ℕ) : modStackBaseRing 3) • torCompGroundCuspExp

/-- Unsaturated $\mathbb{Z}[1/3]$-submodule spanned by `torCompSharpnessUnsatExp`. -/
@[expose]
def torCompSharpnessUnsatMod :
    Submodule (modStackBaseRing 3) (TorCompQExp 4 (modStackBaseRing 3)) :=
  Submodule.span (modStackBaseRing 3) {torCompSharpnessUnsatExp}

/-- Four-way sharpness suite for toroidal compactification and the arithmetic $q$-expansion
principle:
1. **Indefinite form obstruction**: $T = \langle 1, 2, 1 \rangle \in \mathrm{Sym}^2(\mathbb{R})$
   has positive diagonal entries $a = c = 1 > 0$ yet $\det(T) = -3 < 0$ and $q_T(1, -1) = -2 < 0$,
   so $T \notin \mathrm{Sym}^2_+(\mathbb{R})$.
2. **Rank-$1$ Klingen boundary obstruction**: `torCompSharpnessRankOneExp` (supported at the
   degenerate rank-$1$ half-integral form $\langle 1, 2, 1 \rangle$, $\det = 0$) is canonical AND
   has zero Siegel constant term (`torCompSiegelPhi = 0`), yet is NOT subcanonical, proving
   vanishing at the $0$-dimensional Siegel cusp alone does not characterize cusp forms.
3. **Bad prime $\ell \mid N$ obstruction**: no ring homomorphism $\mathbb{Z}[1/3] \to
   \mathbb{Z}/9\mathbb{Z}$ exists, showing $\ell \nmid N$ is necessary for mod-$\ell^r$ base change.
4. **Saturation sharpness**: on the unsaturated submodule `torCompSharpnessUnsatMod`, the element
   `torCompSharpnessUnsatExp` vanishes modulo $11$ yet does not lie in $11 \cdot M$, proving
   $\ell$-saturation is sharp for mod-$\ell^r$ $q$-expansion injectivity. -/
theorem torComp_sharpness_four_way :
    (0 < (⟨1, 2, 1⟩ : ShimVarSym2 ℝ).z11 ∧
      0 < (⟨1, 2, 1⟩ : ShimVarSym2 ℝ).z22 ∧
      torCompDet (⟨1, 2, 1⟩ : ShimVarSym2 ℝ) = -3 ∧
      ¬ TorCompIsPsd ⟨1, 2, 1⟩) ∧
      (TorCompIsCanonicalSec torCompSharpnessRankOneExp ∧
        torCompSiegelPhi torCompSharpnessRankOneExp = 0 ∧
        ¬ TorCompIsSubcanonicalSec torCompSharpnessRankOneExp) ∧
      IsEmpty (modStackBaseRing 3 →+* ZMod 9) ∧
      (torCompSharpnessUnsatExp ∈ torCompSharpnessUnsatMod ∧
        torCompBaseChangeQExp (torCompRedModPrimePow 3 11 1 (by norm_num) (by decide))
          torCompSharpnessUnsatExp = 0 ∧
        ¬ ∃ g ∈ torCompSharpnessUnsatMod,
          torCompSharpnessUnsatExp = ((11 : ℕ) : modStackBaseRing 3) • g) := by
  have h11 : Nat.Prime 11 := by norm_num
  have hndvd : ¬ 11 ∣ 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num [torCompDet], ?_⟩
    intro hpsd
    have hval := hpsd 1 (-1)
    norm_num [torCompEvalQuad] at hval
  · refine ⟨?_, ?_, ?_⟩
    · intro T hnotpsd
      have hne : T ≠ ⟨1, 2, 1⟩ := by
        intro hEq; subst hEq
        exact hnotpsd ⟨by decide, by decide, by decide⟩
      ext i
      simp [torCompSharpnessRankOneExp, hne]
    · ext i
      fin_cases i
      decide
    · intro hsub
      have h0 := hsub ⟨1, 2, 1⟩ (by intro h; have := h.2; norm_num [torCompHalfIntDisc] at this)
      have hval := congrArg (fun v : Fin 1 → ℤ ↦ v 0) h0
      norm_num [torCompSharpnessRankOneExp] at hval
  · refine ⟨fun φ ↦ ?_⟩
    have hunit : IsUnit (algebraMap ℤ (modStackBaseRing 3) (3 : ℤ)) :=
      IsLocalization.Away.algebraMap_isUnit (3 : ℤ)
    have hunit9 : IsUnit (φ (algebraMap ℤ (modStackBaseRing 3) (3 : ℤ))) := hunit.map φ
    have hcast : φ (algebraMap ℤ (modStackBaseRing 3) (3 : ℤ)) = (3 : ZMod 9) := by
      have h1 : algebraMap ℤ (modStackBaseRing 3) (3 : ℤ) = ((3 : ℕ) : modStackBaseRing 3) := by
        simp
      rw [h1, map_natCast]
      rfl
    rw [hcast] at hunit9
    rcases hunit9 with ⟨u, hu⟩
    have hsq : ((3 : ZMod 9) * (3 : ZMod 9)) = 0 := by decide
    have h10 : (1 : ZMod 9) = 0 := by
      calc
        (1 : ZMod 9) = (u⁻¹ : (ZMod 9)ˣ).val * (u⁻¹ : (ZMod 9)ˣ).val * ((u : ZMod 9) * u) := by
          have : (u⁻¹ : (ZMod 9)ˣ).val * (u : ZMod 9) = 1 := Units.inv_mul u
          calc
            (1 : ZMod 9) = 1 * 1 := by ring
            _ = ((u⁻¹ : (ZMod 9)ˣ).val * (u : ZMod 9)) *
                ((u⁻¹ : (ZMod 9)ˣ).val * (u : ZMod 9)) := by rw [this]
            _ = _ := by ring
        _ = (u⁻¹ : (ZMod 9)ˣ).val * (u⁻¹ : (ZMod 9)ˣ).val * ((3 : ZMod 9) * 3) := by rw [hu]
        _ = 0 := by rw [hsq, mul_zero]
    exact absurd h10 (by decide)
  · refine ⟨Submodule.subset_span (Set.mem_singleton torCompSharpnessUnsatExp), ?_, ?_⟩
    · exact ((torComp_qExpansion_principle 4 3 11 (by decide) h11 hndvd).2.1 1
        torCompSharpnessUnsatExp).mpr
        ⟨torCompGroundCuspExp, rfl⟩
    · rintro ⟨g, hgM, hgEq⟩
      rcases Submodule.mem_span_singleton.mp hgM with ⟨c, rfl⟩
      have hcoeff : torCompSharpnessUnsatExp ⟨1, 0, 1⟩ 0 =
          ((11 : ℕ) : modStackBaseRing 3) * (c * torCompSharpnessUnsatExp ⟨1, 0, 1⟩ 0) :=
        congrArg (fun h : TorCompQExp 4 (modStackBaseRing 3) ↦ h ⟨1, 0, 1⟩ 0) hgEq
      have hf0_val : torCompSharpnessUnsatExp ⟨1, 0, 1⟩ 0 = ((11 : ℕ) : modStackBaseRing 3) := by
        simp [torCompSharpnessUnsatExp, torCompGroundCuspExp]
      rw [hf0_val] at hcoeff
      have hrat := congrArg (torCompToRat 3 (by decide)) hcoeff
      have h11_rat : torCompToRat 3 (by decide) ((11 : ℕ) : modStackBaseRing 3) = (11 : ℚ) := by
        rw [map_natCast]
        norm_num
      rw [map_mul, map_mul, h11_rat] at hrat
      have hc_rat : torCompToRat 3 (by decide) c = (1 : ℚ) / 11 := by
        linarith
      have hc11 : ((11 : ℕ) : modStackBaseRing 3) * c = 1 := by
        apply torComp_toRat_injective 3 (by decide)
        rw [map_mul, h11_rat, hc_rat, map_one]
        norm_num
      have hred := congrArg (torCompRedModPrimePow 3 11 1 h11 hndvd) hc11
      rw [map_mul, map_natCast, map_one] at hred
      have h11z : ((11 : ℕ) : ZMod (11 ^ 1)) = 0 := by decide
      rw [h11z, zero_mul] at hred
      exact absurd hred (by decide)

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
