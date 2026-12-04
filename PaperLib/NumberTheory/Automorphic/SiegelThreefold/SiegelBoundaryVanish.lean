/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Ideal.Maximal
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBggComplex
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBoundaryCohom
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHarderPink

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Eisenstein Stratum Isolation and Vanishing on Genus-2 Siegel Threefolds

Boundary Eisenstein stratum isolation for the genus-$2$ Siegel threefold $Y_B(N)$ at regular weight
$(2m + 2, 3)$ ($m \ge 1$, $V_{2m - 1, 0}$) with odd Dirichlet character $\psi$, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-Parabolic Kostant Table ($\partial_B, \partial_{\mathrm{Kl}}, \partial_{\mathrm{Si}}$)**:
   Siegel/Klingen Kostant weights, Borel cosets, even/odd $\mathrm{GL}_2$-weights ($2m+2$ vs.
   $2m+3$), and non-anti-dominance of length-$3$ Borel elements.
2. **Constructive $\mathrm{Sym}^d(R^2)$, Central $-I_2$ Parity, and Congruence $H^0$-Vanishing**:
   explicit right $\mathrm{Mat}_2(R)$-action, $-I_2$-parity $(-1)^d$, and
   $(\mathrm{Sym}^d(K^2))^{\Gamma(N)} = 0$ ($d, N \ge 1$).
3. **Odd-$\psi$ Spinor Satake Eigensystem**:
   Siegel $1+2+1$ vs. Klingen $2+2$ spinor polynomials and Ramanujan--Petersson cusp separation.
4. **Localized Boundary Exact Sequence and Siegel Stratum Isolation**:
   localizes `BndCohomLongSeq`, Mayer--Vietoris, and Baily--Borel sequences at $\mathfrak{m}$,
   isolating $\partial_{\mathrm{Si}}$ and deducing $0 \to H^3_{!,\mathfrak{m}} \to
   H^3(Y_B)_{\mathfrak{m}} \to H^3(\partial_{\mathrm{Si}})_{\mathfrak{m}}$.
5. **Ground Realizations ($m = 1, 2$) and Sharpness Counterexamples**:
   realizations at $(4, 3)$ and $(6, 3)$, plus sharpness for even $\psi$ and $m = 0$ ($(2, 3)$).

## References

* G. Harder, *Eisenstein cohomology of arithmetic groups*, Invent. Math. **89** (1987), 37--118.
* R. Pink, *On $\ell$-adic sheaves on Shimura varieties*, Math. Ann. **292** (1992), 197--240.
* J. Schwermer, *Kohomologie arithmetisch definierter Gruppen*, LNM **988**, Springer, 1983.
* R. Taylor, *On the $\ell$-adic cohomology of Siegel threefolds*, Invent. Math. **114** (1993).
* C. Skinner and E. Urban, *Vanishing of $L$-functions*, ICM Vol. II, EMS, Zurich, 2006, 473--500.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$*, LNM **1968**, Springer, Berlin, 2009.

## Tags

Siegel modular threefold, boundary cohomology, Borel stratum, Klingen parabolic, Siegel parabolic,
Kostant theorem, Eisenstein maximal ideal, localized exact sequence
-/

public section

open Matrix Polynomial
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma bndVanish_fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  rcases q with ⟨_ | _ | _ | _ | k, hq⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-! ### 1. Three-Parabolic Kostant Table -/

section KostantBoundaryTable

/-- **Degree-2 and Degree-3 Leray Bidegrees for All Three Parabolic Strata**:
on `.borel`, $\mathrm{cd}(Y_B) = 0$ forces $(0, 3)$ and $(0, 2)$; on `.klingen` and `.siegel`,
$\mathrm{cd}(Y_P) = 1$ and $\dim \mathfrak{u}_P = 3$ force $\{(1, 2), (0, 3)\}$ and
$\{(1, 1), (0, 2)\}$. -/
theorem bndVanish_leray_deg3_bidegrees (P : BndCohomParabolic) :
    (∀ p q : ℕ, p ≤ bndCohomLeviCohomDim .borel → p + q = 3 → p = 0 ∧ q = 3) ∧
      (∀ p q : ℕ, p ≤ bndCohomLeviCohomDim .borel → p + q = 2 → p = 0 ∧ q = 2) ∧
      (P ≠ .borel → ∀ p q : ℕ, p ≤ bndCohomLeviCohomDim P → p + q = 3 →
        q ≤ bndCohomUnipDim P ∧ ((p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 3))) ∧
      (P ≠ .borel → ∀ p q : ℕ, p ≤ bndCohomLeviCohomDim P → p + q = 2 →
        q ≤ bndCohomUnipDim P ∧ ((p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2))) := by
  refine ⟨fun p q hp hsum ↦ by change p ≤ 0 at hp; omega,
    fun p q hp hsum ↦ by change p ≤ 0 at hp; omega,
    fun hP p q hp hsum ↦ ?_, fun hP p q hp hsum ↦ ?_⟩ <;>
    cases P with
    | borel => exact False.elim (hP rfl)
    | klingen => change p ≤ 1 at hp; change q ≤ 3 ∧ _; omega
    | siegel => change p ≤ 1 at hp; change q ≤ 3 ∧ _; omega

/-- **Exact Siegel Kostant Shifted Weights**: for all $\lambda = (a, b) \in \mathbb{Z}^2$,
`bndCohomKostantSiegel q` yields $(a, b)$, $(a, -b - 2)$, $(b - 1, -a - 3)$, $(-b - 3, -a - 3)$. -/
theorem bndVanish_shiftedAct_siegel_all (a b : ℤ) :
    bndCohomShiftedAct (bndCohomKostantSiegel 0) ![a, b] = ![a, b] ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 1) ![a, b] = ![a, -b - 2] ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 2) ![a, b] = ![b - 1, -a - 3] ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 3) ![a, b] = ![-b - 3, -a - 3] := by
  have hm : bndCohomKostantSiegel 0 = Matrix.of ![![1, 0], ![0, 1]] ∧
      bndCohomKostantSiegel 1 = Matrix.of ![![1, 0], ![0, -1]] ∧
      bndCohomKostantSiegel 2 = Matrix.of ![![0, 1], ![-1, 0]] ∧
      bndCohomKostantSiegel 3 = Matrix.of ![![0, -1], ![-1, 0]] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hsh : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      bndCohomShiftedAct M ![a, b] = M.mulVec (![a, b] + ![2, 1]) - ![2, 1] := fun _ ↦ rfl
  exact ⟨by rw [hsh, hm.1]; ext i; fin_cases i <;> simp,
    by rw [hsh, hm.2.1]; ext i; fin_cases i <;> simp; ring,
    by rw [hsh, hm.2.2.1]; ext i; fin_cases i <;> simp <;> ring,
    by rw [hsh, hm.2.2.2]; ext i; fin_cases i <;> simp <;> ring⟩

/-- **Regular-Weight $(2m + 2, 3)$ Siegel Kostant Table and BGG Compatibility**:
evaluating `bndCohomShiftedAct (bndCohomKostantSiegel q)` at `bndCohomRegWeight m` yields
$(2m - 1, 0)$, $(2m - 1, -2)$, $(-1, -2m - 2)$, $(-3, -2m - 2)$, agreeing with
`bggCompDotAct (bggCompKostant q) (bggCompRegLocal m)`. -/
theorem bndVanish_shiftedAct_siegel_regWeight (m : ℕ) :
    bndCohomShiftedAct (bndCohomKostantSiegel 0) (bndCohomAlgWeight (bndCohomRegWeight m)) =
        ![2 * (m : ℤ) - 1, 0] ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 1) (bndCohomAlgWeight (bndCohomRegWeight m)) =
        ![2 * (m : ℤ) - 1, -2] ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 2) (bndCohomAlgWeight (bndCohomRegWeight m)) =
        ![-1, -(2 * (m : ℤ)) - 2] ∧
      bndCohomShiftedAct (bndCohomKostantSiegel 3) (bndCohomAlgWeight (bndCohomRegWeight m)) =
        ![-3, -(2 * (m : ℤ)) - 2] ∧
      (∀ q : Fin 4,
        bndCohomShiftedAct (bndCohomKostantSiegel q) (bndCohomAlgWeight (bndCohomRegWeight m)) 0 =
            (bggCompDotAct (bggCompKostant q) (bggCompRegLocal m)).w1 ∧
          bndCohomShiftedAct (bndCohomKostantSiegel q)
              (bndCohomAlgWeight (bndCohomRegWeight m)) 1 =
            (bggCompDotAct (bggCompKostant q) (bggCompRegLocal m)).w2) := by
  have hall := bndVanish_shiftedAct_siegel_all (2 * (m : ℤ) - 1) 0
  have hwt : bndCohomAlgWeight (bndCohomRegWeight m) = ![2 * (m : ℤ) - 1, 0] := by
    ext i; fin_cases i
    · change ((2 * m + 2 : ℕ) : ℤ) - 3 = 2 * (m : ℤ) - 1; push_cast; ring
    · rfl
  have hreg : bggCompRegLocal m = ⟨2 * (m : ℤ) - 1, 0⟩ :=
    BggCompWeight.ext (by change ((2 * m + 2 : ℕ) : ℤ) - 3 = 2 * (m : ℤ) - 1; push_cast; ring) rfl
  rw [hwt]
  have h1 : bndCohomShiftedAct (bndCohomKostantSiegel 1) ![2 * (m : ℤ) - 1, 0] =
      ![2 * (m : ℤ) - 1, -2] := by rw [hall.2.1]; ext i; fin_cases i <;> simp
  have h2 : bndCohomShiftedAct (bndCohomKostantSiegel 2) ![2 * (m : ℤ) - 1, 0] =
      ![-1, -(2 * (m : ℤ)) - 2] := by rw [hall.2.2.1]; ext i; fin_cases i <;> simp; ring
  have h3 : bndCohomShiftedAct (bndCohomKostantSiegel 3) ![2 * (m : ℤ) - 1, 0] =
      ![-3, -(2 * (m : ℤ)) - 2] := by rw [hall.2.2.2]; ext i; fin_cases i <;> simp; ring
  refine ⟨hall.1, h1, h2, h3, fun q ↦ ?_⟩
  rw [hreg]; have hd := bggComp_dotAct_laws.2.2.1 ⟨2 * (m : ℤ) - 1, 0⟩
  rcases bndVanish_fin4_cases q with rfl | rfl | rfl | rfl
  · rw [hall.1, hd.1]; exact ⟨rfl, rfl⟩
  · rw [h1, hd.2.1]; exact ⟨rfl, by norm_num⟩
  · rw [h2, hd.2.2.1]; exact ⟨by norm_num, by dsimp; ring⟩
  · rw [h3, hd.2.2.2]; exact ⟨by norm_num, by dsimp; ring⟩

/-- $\mathrm{GL}_2$ symmetric-power degree $(w_q^Q \bullet \lambda)_1$ on the Klingen Levi. -/
@[expose] def bndVanishKlingenSymDeg (w : BndCohomSiegelWeight) (q : Fin 4) : ℤ :=
  bndCohomShiftedAct (bndCohomKostantKlingen q) (bndCohomAlgWeight w) 1

/-- $\mathrm{GL}_2$ symmetric-power degree $(w_q^P \bullet \lambda)_0 - (w_q^P \bullet \lambda)_1$
on the Siegel Levi. -/
@[expose] def bndVanishSiegelSymDeg (w : BndCohomSiegelWeight) (q : Fin 4) : ℤ :=
  bndCohomShiftedAct (bndCohomKostantSiegel q) (bndCohomAlgWeight w) 0 -
    bndCohomShiftedAct (bndCohomKostantSiegel q) (bndCohomAlgWeight w) 1

/-- Elliptic $\mathrm{GL}_2$ modular weight $d + 2$ on the $q$-th Klingen Kostant piece. -/
@[expose] def bndVanishKlingenModWeight (w : BndCohomSiegelWeight) (q : Fin 4) : ℤ :=
  bndVanishKlingenSymDeg w q + 2

/-- Elliptic $\mathrm{GL}_2$ modular weight $d + 2$ on the $q$-th Siegel Kostant piece. -/
@[expose] def bndVanishSiegelModWeight (w : BndCohomSiegelWeight) (q : Fin 4) : ℤ :=
  bndVanishSiegelSymDeg w q + 2

/-- **Even/Odd $\mathrm{GL}_2$ Modular Weight Dichotomy at $(2m + 2, 3)$**:
for $m \ge 1$ at `w = bndCohomRegWeight m`, Klingen degree-$3$ pieces have even degrees $2m$
(weight $2m + 2$) and $0$; Siegel degree-$3$ pieces have odd degrees $2m + 1$ (weight $2m + 3$)
and $2m - 1 \ge 1$; degree-$2$ Levi pieces have strictly positive degrees $2m \ge 2$ and
$2m + 1 \ge 3$. -/
theorem bndVanish_stratum_weight_and_parity_dichotomy {m : ℕ} (hm : 1 ≤ m) :
    let w := bndCohomRegWeight m
    (bndVanishKlingenSymDeg w 2 = 2 * (m : ℤ) ∧ Even (bndVanishKlingenSymDeg w 2) ∧
      bndVanishKlingenModWeight w 2 = 2 * (m : ℤ) + 2 ∧ Even (bndVanishKlingenModWeight w 2) ∧
      bndVanishKlingenSymDeg w 3 = 0 ∧ Even (bndVanishKlingenSymDeg w 3)) ∧
    (bndVanishSiegelSymDeg w 2 = 2 * (m : ℤ) + 1 ∧ Odd (bndVanishSiegelSymDeg w 2) ∧
      bndVanishSiegelModWeight w 2 = 2 * (m : ℤ) + 3 ∧ Odd (bndVanishSiegelModWeight w 2) ∧
      bndVanishSiegelSymDeg w 3 = 2 * (m : ℤ) - 1 ∧ Odd (bndVanishSiegelSymDeg w 3) ∧
      1 ≤ bndVanishSiegelSymDeg w 3) ∧
    (bndVanishKlingenSymDeg w 1 = 2 * (m : ℤ) ∧ 2 ≤ bndVanishKlingenSymDeg w 1 ∧
      bndVanishSiegelSymDeg w 1 = 2 * (m : ℤ) + 1 ∧ 3 ≤ bndVanishSiegelSymDeg w 1) := by
  have hk := bndCohom_shiftedAct_klingen_regWeight m
  have hs := bndVanish_shiftedAct_siegel_regWeight m
  have hk1 : bndVanishKlingenSymDeg (bndCohomRegWeight m) 1 = 2 * (m : ℤ) := by
    dsimp only [bndVanishKlingenSymDeg]; rw [hk.2.1]; rfl
  have hk2 : bndVanishKlingenSymDeg (bndCohomRegWeight m) 2 = 2 * (m : ℤ) := by
    dsimp only [bndVanishKlingenSymDeg]; rw [hk.2.2.1]; rfl
  have hk3 : bndVanishKlingenSymDeg (bndCohomRegWeight m) 3 = 0 := by
    dsimp only [bndVanishKlingenSymDeg]; rw [hk.2.2.2]; rfl
  have hs1 : bndVanishSiegelSymDeg (bndCohomRegWeight m) 1 = 2 * (m : ℤ) + 1 := by
    dsimp only [bndVanishSiegelSymDeg]; rw [hs.2.1]; dsimp; ring
  have hs2 : bndVanishSiegelSymDeg (bndCohomRegWeight m) 2 = 2 * (m : ℤ) + 1 := by
    dsimp only [bndVanishSiegelSymDeg]; rw [hs.2.2.1]; dsimp; ring
  have hs3 : bndVanishSiegelSymDeg (bndCohomRegWeight m) 3 = 2 * (m : ℤ) - 1 := by
    dsimp only [bndVanishSiegelSymDeg]; rw [hs.2.2.2.1]; dsimp; ring
  refine ⟨⟨hk2, ⟨m, by omega⟩, by dsimp [bndVanishKlingenModWeight]; rw [hk2],
      ⟨(m : ℤ) + 1, by dsimp [bndVanishKlingenModWeight]; rw [hk2]; ring⟩,
      hk3, ⟨0, by omega⟩⟩,
    ⟨hs2, ⟨m, by omega⟩, by dsimp [bndVanishSiegelModWeight]; rw [hs2]; ring,
      ⟨(m : ℤ) + 1, by dsimp [bndVanishSiegelModWeight]; rw [hs2]; ring⟩,
      hs3, ⟨(m : ℤ) - 1, by omega⟩, by omega⟩, ⟨hk1, by omega, hs1, by omega⟩⟩

/-- Borel Hodge weight $\frac{(a + b) - ((w \bullet \lambda)_0 + (w \bullet \lambda)_1)}{2}$. -/
@[expose] def bndVanishBorelHodgeWt (w : BggCompWeyl) (μ : BggCompWeight) : ℤ :=
  ((μ.w1 + μ.w2) - ((bggCompDotAct w μ).w1 + (bggCompDotAct w μ).w2)) / 2

/-- Strict Borel anti-dominant convergence cone $\{v \in \mathbb{Z}^2 \mid v_0 < v_1 < 0\}$. -/
@[expose] def BndVanishIsBorelAntiDom (v : BggCompWeight) : Prop := v.w1 < v.w2 ∧ v.w2 < 0

private lemma bndVanish_weylAct_explicit (a b : ℤ) :
    bggCompWeylAct .e ⟨a, b⟩ = ⟨a, b⟩ ∧ bggCompWeylAct .s1 ⟨a, b⟩ = ⟨b, a⟩ ∧
      bggCompWeylAct .s2 ⟨a, b⟩ = ⟨a, -b⟩ ∧ bggCompWeylAct .s1s2 ⟨a, b⟩ = ⟨-b, a⟩ ∧
      bggCompWeylAct .s2s1 ⟨a, b⟩ = ⟨b, -a⟩ ∧ bggCompWeylAct .s1s2s1 ⟨a, b⟩ = ⟨-a, b⟩ ∧
      bggCompWeylAct .s2s1s2 ⟨a, b⟩ = ⟨-b, -a⟩ ∧ bggCompWeylAct .wMax ⟨a, b⟩ = ⟨-a, -b⟩ :=
  ⟨BggCompWeight.ext (by change 1 * a + 0 * b = a; ring) (by change 0 * a + 1 * b = b; ring),
   BggCompWeight.ext (by change 0 * a + 1 * b = b; ring) (by change 1 * a + 0 * b = a; ring),
   BggCompWeight.ext (by change 1 * a + 0 * b = a; ring) (by change 0 * a + (-1) * b = -b; ring),
   BggCompWeight.ext (by change 0 * a + (-1) * b = -b; ring) (by change 1 * a + 0 * b = a; ring),
   BggCompWeight.ext (by change 0 * a + 1 * b = b; ring) (by change (-1) * a + 0 * b = -a; ring),
   BggCompWeight.ext (by change (-1) * a + 0 * b = -a; ring) (by change 0 * a + 1 * b = b; ring),
   BggCompWeight.ext (by change 0 * a + (-1) * b = -b; ring)
     (by change (-1) * a + 0 * b = -a; ring),
   BggCompWeight.ext (by change (-1) * a + 0 * b = -a; ring)
     (by change 0 * a + (-1) * b = -b; ring)⟩

private lemma bndVanish_dotAct_explicit (a b : ℤ) :
    bggCompDotAct .e ⟨a, b⟩ = ⟨a, b⟩ ∧ bggCompDotAct .s1 ⟨a, b⟩ = ⟨b - 1, a + 1⟩ ∧
      bggCompDotAct .s2 ⟨a, b⟩ = ⟨a, -b - 2⟩ ∧ bggCompDotAct .s1s2 ⟨a, b⟩ = ⟨-b - 3, a + 1⟩ ∧
      bggCompDotAct .s2s1 ⟨a, b⟩ = ⟨b - 1, -a - 3⟩ ∧ bggCompDotAct .s1s2s1 ⟨a, b⟩ = ⟨-a - 4, b⟩ ∧
      bggCompDotAct .s2s1s2 ⟨a, b⟩ = ⟨-b - 3, -a - 3⟩ ∧
      bggCompDotAct .wMax ⟨a, b⟩ = ⟨-a - 4, -b - 2⟩ := by
  have hw := bndVanish_weylAct_explicit (a + 2) (b + 1)
  have hdot : ∀ w : BggCompWeyl,
      bggCompDotAct w ⟨a, b⟩ = bggCompWeylAct w ⟨a + 2, b + 1⟩ - ⟨2, 1⟩ := fun _ ↦ rfl
  have hsub : ∀ x y u v : ℤ,
      (⟨x, y⟩ - ⟨u, v⟩ : BggCompWeight) = ⟨x - u, y - v⟩ := fun _ _ _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hdot]; simp only [hw, hsub]; exact BggCompWeight.ext (by ring) (by ring))

/-- **Complete Borel Weyl Coset Classification, Universal Weight Parity, and Non-Anti-Dominance**:
on $W(C_2)$ at $\lambda = (2m - 1, 0)$ ($m \ge 1$), length-$2$ and length-$3$ elements match the
Levi cosets $s_1 w_q^P = w_{q+1}^Q$ and $s_2 w_q^Q = w_{q+1}^P$, every shifted weight has
`(w • λ).w1` odd and `.w2` even, only `wMax` (length $4$) lies in the Borel anti-dominant cone,
and Borel Hodge weights take the four exact values $0, 1, 2m + 1, 2m + 2$. -/
theorem bndVanish_borel_weyl_coset_and_antiDom {m : ℕ} (hm : 1 ≤ m) :
    (∀ w : BggCompWeyl, bggCompWeylLen w = 2 ↔ w = .s1s2 ∨ w = .s2s1) ∧
      (∀ w : BggCompWeyl, bggCompWeylLen w = 3 ↔ w = .s1s2s1 ∨ w = .s2s1s2) ∧
      (bndCohomRefl1 * bndCohomKostantSiegel 1 = bndCohomKostantKlingen 2 ∧
        bndCohomRefl2 * bndCohomKostantKlingen 1 = bndCohomKostantSiegel 2 ∧
        bndCohomRefl1 * bndCohomKostantSiegel 2 = bndCohomKostantKlingen 3 ∧
        bndCohomRefl2 * bndCohomKostantKlingen 2 = bndCohomKostantSiegel 3) ∧
      (∀ w : BggCompWeyl,
        Odd (bggCompDotAct w (bggCompRegLocal m)).w1 ∧
          Even (bggCompDotAct w (bggCompRegLocal m)).w2) ∧
      (∀ w : BggCompWeyl,
        BndVanishIsBorelAntiDom (bggCompWeylAct w (bggCompRegLocal m + bggCompRho)) ↔
          w = .wMax) ∧
      (bndVanishBorelHodgeWt .e (bggCompRegLocal m) = 0 ∧
        bndVanishBorelHodgeWt .s1 (bggCompRegLocal m) = 0 ∧
        bndVanishBorelHodgeWt .s2 (bggCompRegLocal m) = 1 ∧
        bndVanishBorelHodgeWt .s1s2 (bggCompRegLocal m) = 1 ∧
        bndVanishBorelHodgeWt .s2s1 (bggCompRegLocal m) = 2 * (m : ℤ) + 1 ∧
        bndVanishBorelHodgeWt .s1s2s1 (bggCompRegLocal m) = 2 * (m : ℤ) + 1 ∧
        bndVanishBorelHodgeWt .s2s1s2 (bggCompRegLocal m) = 2 * (m : ℤ) + 2 ∧
        bndVanishBorelHodgeWt .wMax (bggCompRegLocal m) = 2 * (m : ℤ) + 2) := by
  have hlen : bggCompWeylLen .e = 0 ∧ bggCompWeylLen .s1 = 1 ∧ bggCompWeylLen .s2 = 1 ∧
      bggCompWeylLen .s1s2 = 2 ∧ bggCompWeylLen .s2s1 = 2 ∧ bggCompWeylLen .s1s2s1 = 3 ∧
      bggCompWeylLen .s2s1s2 = 3 ∧ bggCompWeylLen .wMax = 4 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hreg : bggCompRegLocal m = ⟨2 * (m : ℤ) - 1, 0⟩ := (bggComp_dotAct_regWeight m hm).1
  have hrho : bggCompRegLocal m + bggCompRho = ⟨2 * (m : ℤ) + 1, 1⟩ := by
    rw [hreg]; exact BggCompWeight.ext (by change (2 * (m : ℤ) - 1) + 2 = _; ring) rfl
  have hd := bndVanish_dotAct_explicit (2 * (m : ℤ) - 1) 0
  have hw := bndVanish_weylAct_explicit (2 * (m : ℤ) + 1) 1
  refine ⟨fun w ↦ by cases w <;> simp [hlen], fun w ↦ by cases w <;> simp [hlen],
    by refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl),
    fun w ↦ ?_, fun w ↦ ?_, ?_⟩
  · rw [hreg]; cases w
    · rw [hd.1]; exact ⟨⟨(m : ℤ) - 1, by ring⟩, ⟨0, by ring⟩⟩
    · rw [hd.2.1]; exact ⟨⟨-1, by ring⟩, ⟨m, by ring⟩⟩
    · rw [hd.2.2.1]; exact ⟨⟨(m : ℤ) - 1, by ring⟩, ⟨-1, by ring⟩⟩
    · rw [hd.2.2.2.1]; exact ⟨⟨-2, by ring⟩, ⟨m, by ring⟩⟩
    · rw [hd.2.2.2.2.1]; exact ⟨⟨-1, by ring⟩, ⟨-(m : ℤ) - 1, by ring⟩⟩
    · rw [hd.2.2.2.2.2.1]; exact ⟨⟨-(m : ℤ) - 2, by ring⟩, ⟨0, by ring⟩⟩
    · rw [hd.2.2.2.2.2.2.1]; exact ⟨⟨-2, by ring⟩, ⟨-(m : ℤ) - 1, by ring⟩⟩
    · rw [hd.2.2.2.2.2.2.2]; exact ⟨⟨-(m : ℤ) - 2, by ring⟩, ⟨-1, by ring⟩⟩
  · rw [hrho]; cases w <;>
      simp only [BndVanishIsBorelAntiDom, hw, reduceCtorEq, iff_false, iff_true] <;> omega
  · rw [hreg]; dsimp only [bndVanishBorelHodgeWt]
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; omega)

end KostantBoundaryTable

/-! ### 2. Constructive $\mathrm{Sym}^d(R^2)$, Central $-I_2$ Parity, and $H^0$-Vanishing -/

section SymPowerParityAndH0Vanish

private lemma bndVanish_coeff_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R n) f s

/-- Homogeneous degree-$d$ binary polynomial space $\mathrm{Sym}^d(R^2)$ as polynomials in $R[X]$
with coefficients vanishing above degree $d$. -/
@[expose] def bndVanishSymSpace (R : Type*) [CommRing R] (d : ℕ) : Submodule R R[X] where
  carrier := {P : R[X] | ∀ n : ℕ, d < n → P.coeff n = 0}
  zero_mem' _ _ := Polynomial.coeff_zero _
  add_mem' hP hQ n hn := by rw [Polynomial.coeff_add, hP n hn, hQ n hn, add_zero]
  smul_mem' c _ hP n hn := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hP n hn, mul_zero]

/-- Membership criterion for `bndVanishSymSpace R d`. -/
theorem bndVanish_mem_symSpace_iff {R : Type*} [CommRing R] {d : ℕ} {P : R[X]} :
    P ∈ bndVanishSymSpace R d ↔ ∀ n : ℕ, d < n → P.coeff n = 0 := Iff.rfl

private lemma bndVanish_symSpace_sum_eq {R : Type*} [CommRing R] {d : ℕ}
    (P : bndVanishSymSpace R d) :
    (∑ j ∈ Finset.range (d + 1), Polynomial.C (P.1.coeff j) * Polynomial.X ^ j) = P.1 := by
  ext n; rw [bndVanish_coeff_sum]
  by_cases hn : n < d + 1
  · rw [Finset.sum_eq_single n]; · simp
    · intro j _ hjn
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd h.symm hjn
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hn))
  · rw [Finset.sum_eq_zero]; · exact (P.2 n (by omega)).symm
    · intro j hj; have := Finset.mem_range.mp hj
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; intro h; omega

/-- Explicit coordinate isomorphism $\mathrm{Sym}^d(R^2) \simeq_R R^{d + 1}$. -/
@[expose] noncomputable def bndVanishSymEquiv (R : Type*) [CommRing R] (d : ℕ) :
    bndVanishSymSpace R d ≃ₗ[R] (Fin (d + 1) → R) where
  toFun P j := P.1.coeff j.1
  invFun v :=
    ⟨∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.1, fun n hn ↦ by
      rw [bndVanish_coeff_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; intro h; have := j.2; omega⟩
  left_inv P := by
    apply Subtype.ext
    change (∑ j : Fin (d + 1), Polynomial.C (P.1.coeff j.1) * Polynomial.X ^ j.1) = P.1
    rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ Polynomial.C (P.1.coeff j) * Polynomial.X ^ j)]
    exact bndVanish_symSpace_sum_eq P
  right_inv v := by
    ext i; change (∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.1).coeff i.1 = v i
    rw [bndVanish_coeff_sum, Finset.sum_eq_single i]; · simp
    · intro j _ hji; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      exact fun h ↦ absurd (Fin.ext h.symm) hji
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i))
  map_add' P Q := by ext j; exact Polynomial.coeff_add P.1 Q.1 j.1
  map_smul' c P := by ext j; simp [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

/-- Evaluation of `bndVanishSymEquiv`. -/
@[simp] theorem bndVanishSymEquiv_apply {R : Type*} [CommRing R] (d : ℕ)
    (P : bndVanishSymSpace R d) (j : Fin (d + 1)) : bndVanishSymEquiv R d P j = P.1.coeff j.1 := rfl

/-- Exact dimension $\dim_K \mathrm{Sym}^d(K^2) = d + 1$ over any field $K$. -/
theorem bndVanish_finrank_symSpace (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (bndVanishSymSpace K d) = d + 1 := by
  rw [(bndVanishSymEquiv K d).finrank_eq, Module.finrank_fin_fun]

private lemma bndVanish_coeff_lin_pow_zero {R : Type*} [CommRing R] (a b : R) (k n : ℕ)
    (hn : k < n) : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).coeff n = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_C_mul_le a Polynomial.X) Polynomial.natDegree_X_le)
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
  have := le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k h1); omega

private lemma bndVanish_coeff_lin_pow_top {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    ((Polynomial.C a * Polynomial.X + 1) ^ d).coeff d = a ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h0 : ((Polynomial.C a * Polynomial.X + 1) ^ k).coeff (k + 1) = 0 := by
      have h := bndVanish_coeff_lin_pow_zero a (1 : R) k (k + 1) (Nat.lt_succ_self k)
      simpa only [map_one] using h
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, h0, add_zero,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih, pow_succ]

/-- Explicit $R$-linear right $\mathrm{Mat}_2(R)$-action $P \mapsto P \cdot g$ on
$\mathrm{Sym}^d(R^2)$, satisfying $(P \cdot g) \cdot h = P \cdot (g h)$. -/
@[expose] noncomputable def bndVanishSymAct (R : Type*) [CommRing R] (d : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) : Module.End R (bndVanishSymSpace R d) where
  toFun P :=
    ⟨∑ j ∈ Finset.range (d + 1), Polynomial.C (P.1.coeff j) *
        (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 0 1)) ^ j *
        (Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1)) ^ (d - j), fun n hn ↦ by
      rw [bndVanish_coeff_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul, Finset.sum_eq_zero, mul_zero]
      intro x hx; have hxn : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : j < x.1
      · rw [bndVanish_coeff_lin_pow_zero _ _ _ _ hx1, zero_mul]
      · rw [bndVanish_coeff_lin_pow_zero _ _ _ _ (by omega : d - j < x.2), mul_zero]⟩
  map_add' P Q := by
    apply Subtype.ext
    change (∑ j ∈ Finset.range (d + 1), Polynomial.C ((P.1 + Q.1).coeff j) * _ * _) =
      (∑ j ∈ Finset.range (d + 1), Polynomial.C (P.1.coeff j) * _ * _) +
        (∑ j ∈ Finset.range (d + 1), Polynomial.C (Q.1.coeff j) * _ * _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_add, map_add]; ring
  map_smul' c P := by
    apply Subtype.ext
    change (∑ j ∈ Finset.range (d + 1), Polynomial.C ((c • P.1).coeff j) * _ * _) =
      c • (∑ j ∈ Finset.range (d + 1), Polynomial.C (P.1.coeff j) * _ * _)
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, map_mul, Polynomial.smul_eq_C_mul]; ring

/-- Underlying polynomial formula for the right action `bndVanishSymAct` ($P \cdot g$). -/
@[simp] theorem bndVanishSymAct_val {R : Type*} [CommRing R] (d : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (P : bndVanishSymSpace R d) :
    (bndVanishSymAct R d g P).1 =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.1.coeff j) *
        (Polynomial.C (g 0 0) * Polynomial.X + Polynomial.C (g 0 1)) ^ j *
        (Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1)) ^ (d - j) := rfl

/-- **Identity and Central $-I_2$ Action on $\mathrm{Sym}^d(R^2)$**: $I_2$ acts as the identity and
$-I_2 \in \mathrm{SL}_2(R)$ acts by the exact parity scalar $(-1)^d$. -/
theorem bndVanish_symAct_neg_one (R : Type*) [CommRing R] (d : ℕ) :
    bndVanishSymAct R d (1 : Matrix (Fin 2) (Fin 2) R) = LinearMap.id ∧
      bndVanishSymAct R d (-(1 : Matrix (Fin 2) (Fin 2) R)) = ((-1 : R) ^ d) • LinearMap.id := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧ (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 :=
    ⟨Matrix.one_apply_eq 0, Matrix.one_apply_ne (fun h ↦ by cases h),
      Matrix.one_apply_ne (fun h ↦ by cases h), Matrix.one_apply_eq 1⟩
  constructor
  · apply LinearMap.ext; intro P; apply Subtype.ext
    rw [bndVanishSymAct_val, LinearMap.id_apply, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
    simp only [map_one, map_zero, one_mul, add_zero, zero_mul, zero_add, one_pow, mul_one]
    exact bndVanish_symSpace_sum_eq P
  · apply LinearMap.ext; intro P; apply Subtype.ext
    rw [bndVanishSymAct_val, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul_of_tower]
    simp only [Matrix.neg_apply, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, neg_zero]
    rw [Polynomial.smul_eq_C_mul]; conv_rhs => rw [← bndVanish_symSpace_sum_eq P]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [map_zero, add_zero, zero_mul, zero_add, map_neg, map_one, neg_one_mul]
    have hpow : (-Polynomial.X : R[X]) ^ j * (-1 : R[X]) ^ (d - j) =
        (-1 : R[X]) ^ d * Polynomial.X ^ j := by
      rw [neg_pow, mul_right_comm, ← pow_add, show j + (d - j) = d by omega]
    rw [mul_assoc, hpow, map_pow, map_neg, map_one]; ring

/-- Central-character $\varepsilon$-isotypic submodule $\{v \in M \mid \sigma(v) = \varepsilon v\}$.
-/
@[expose] def bndVanishParitySub {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (σ : Module.End R M) (ε : R) : Submodule R M := LinearMap.ker (σ - ε • LinearMap.id)

/-- Membership criterion for `bndVanishParitySub`. -/
@[simp] theorem bndVanish_mem_paritySub_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (σ : Module.End R M) (ε : R) (v : M) :
    v ∈ bndVanishParitySub σ ε ↔ σ v = ε • v := by
  simp only [bndVanishParitySub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- **Central $-I_2$ Parity Vanishing Principle**: if $2 \in R^\times$ and $\sigma = \eta \cdot
\mathrm{id}$ with $\eta \in R^\times$, then `bndVanishParitySub σ (-η) = ⊥` and
`bndVanishParitySub σ η = ⊤`. -/
theorem bndVanish_parity_eigenspace_eq_bot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (σ : Module.End R M) (η : R) (hact : σ = η • LinearMap.id) :
    (IsUnit (2 : R) → IsUnit η → bndVanishParitySub σ (-η) = ⊥) ∧
      bndVanishParitySub σ η = ⊤ := by
  constructor
  · intro h2 hη; rw [Submodule.eq_bot_iff]; intro v hv
    rw [bndVanish_mem_paritySub_iff, hact, LinearMap.smul_apply, LinearMap.id_apply] at hv
    have h2η : (2 * η) • v = 0 := by
      rw [two_mul, add_smul, ← sub_neg_eq_add, ← neg_smul, sub_eq_zero]; exact hv
    obtain ⟨u, hu⟩ := h2.mul hη
    have hv0 : v = ((u⁻¹ : Rˣ) : R) • ((u : R) • v) := by rw [smul_smul, Units.inv_mul, one_smul]
    rw [hu, h2η, smul_zero] at hv0; exact hv0
  · rw [Submodule.eq_top_iff']; intro v; simp [hact]

/-- **Klingen vs. Siegel Odd-Character Parity Separation on $\mathrm{Sym}^d(R^2)$**:
when $2 \in R^\times$, the odd-character ($-1$) isotypic submodule vanishes on both Klingen
degree-$3$ coefficients ($\mathrm{Sym}^{2m}$ and $\mathrm{Sym}^0$) and equals $\top$ on the Siegel
$(1, 2)$ coefficient $\mathrm{Sym}^{2m + 1}$. -/
theorem bndVanish_klingen_vs_siegel_odd_char_parity (R : Type*) [CommRing R]
    (h2 : IsUnit (2 : R)) (m : ℕ) :
    bndVanishParitySub (bndVanishSymAct R (2 * m) (-(1 : Matrix (Fin 2) (Fin 2) R))) (-1) = ⊥ ∧
      bndVanishParitySub (bndVanishSymAct R 0 (-(1 : Matrix (Fin 2) (Fin 2) R))) (-1) = ⊥ ∧
      bndVanishParitySub
        (bndVanishSymAct R (2 * m + 1) (-(1 : Matrix (Fin 2) (Fin 2) R))) (-1) = ⊤ := by
  have heven : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hodd : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven, one_mul]
  have hkl2 := (bndVanish_symAct_neg_one R (2 * m)).2; rw [heven] at hkl2
  have hkl0 := (bndVanish_symAct_neg_one R 0).2; rw [pow_zero] at hkl0
  have hsi := (bndVanish_symAct_neg_one R (2 * m + 1)).2; rw [hodd] at hsi
  exact ⟨(bndVanish_parity_eigenspace_eq_bot _ 1 hkl2).1 h2 isUnit_one,
    (bndVanish_parity_eigenspace_eq_bot _ 1 hkl0).1 h2 isUnit_one,
    (bndVanish_parity_eigenspace_eq_bot _ (-1) hsi).2⟩

/-- Upper unipotent congruence generator $U_+(N) \in \Gamma(N) \le \mathrm{SL}_2(R)$. -/
@[expose] def bndVanishUpperUnip (R : Type*) [CommRing R] (N : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![1, (N : R); 0, 1]

/-- Lower unipotent congruence generator $U_-(N) \in \Gamma(N) \le \mathrm{SL}_2(R)$. -/
@[expose] def bndVanishLowerUnip (R : Type*) [CommRing R] (N : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; (N : R), 1]

/-- Right action of $U_+(N)$ on $\mathrm{Sym}^d(R^2)$: $(P \cdot U_+(N))(X) = P(X + N)$. -/
theorem bndVanish_symAct_upperUnip {R : Type*} [CommRing R] (d N : ℕ)
    (P : bndVanishSymSpace R d) :
    (bndVanishSymAct R d (bndVanishUpperUnip R N) P).1 =
      P.1.comp (Polynomial.X + Polynomial.C (N : R)) := by
  rw [bndVanishSymAct_val]
  have h : bndVanishUpperUnip R N 0 0 = 1 ∧ bndVanishUpperUnip R N 0 1 = (N : R) ∧
      bndVanishUpperUnip R N 1 0 = 0 ∧ bndVanishUpperUnip R N 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [map_one, map_zero, one_mul, zero_mul, zero_add, one_pow, mul_one]
  conv_rhs => rw [← bndVanish_symSpace_sum_eq P]
  rw [Polynomial.sum_comp]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]

/-- Right action of $U_-(N)$ on `C c ∈ Sym^d(R^2)`: $(c \cdot U_-(N))(X) = c (N X + 1)^d$. -/
theorem bndVanish_symAct_lowerUnip_C {R : Type*} [CommRing R] (d N : ℕ) (c : R) :
    (bndVanishSymAct R d (bndVanishLowerUnip R N)
      ⟨Polynomial.C c, fun n hn ↦ Polynomial.coeff_C_of_ne_zero (by omega)⟩).1 =
      Polynomial.C c * (Polynomial.C (N : R) * Polynomial.X + 1) ^ d := by
  rw [bndVanishSymAct_val]
  have h : bndVanishLowerUnip R N 0 0 = 1 ∧ bndVanishLowerUnip R N 0 1 = 0 ∧
      bndVanishLowerUnip R N 1 0 = (N : R) ∧ bndVanishLowerUnip R N 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, Finset.sum_eq_single 0]; · simp
  · intro j _ hj0; rw [Polynomial.coeff_C_of_ne_zero hj0, map_zero, zero_mul, zero_mul]
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos d)))

/-- **Principal Congruence $H^0$-Vanishing on $\mathrm{Sym}^d(K^2)$ ($d \ge 1$)**:
over any characteristic-$0$ field $K$, for every $d \ge 1$ and $N \ge 1$, the only vector in
$\mathrm{Sym}^d(K^2)$ fixed by $U_+(N)$ and $U_-(N)$ is $0$. Conversely, at $d = 0$, the constant
$1 \in \mathrm{Sym}^0(K^2)$ is nonzero and fixed by every $2 \times 2$ matrix. -/
theorem bndVanish_sym_congruence_invariants_eq_bot (K : Type*) [Field K] [CharZero K]
    {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (∀ P : bndVanishSymSpace K d,
      bndVanishSymAct K d (bndVanishUpperUnip K N) P = P →
      bndVanishSymAct K d (bndVanishLowerUnip K N) P = P → P = 0) ∧
    (∃ P0 : bndVanishSymSpace K 0, P0 ≠ 0 ∧
      ∀ g : Matrix (Fin 2) (Fin 2) K, bndVanishSymAct K 0 g P0 = P0) := by
  constructor
  · intro P hUp hLo
    have hcomp : P.1.comp (Polynomial.X + Polynomial.C (N : K)) = P.1 := by
      rw [← bndVanish_symAct_upperUnip d N P, hUp]
    have heval : ∀ k : ℕ, P.1.eval ((k : K) * (N : K)) = P.1.eval 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hs : P.1.eval (((k : K) + 1) * (N : K)) =
            (P.1.comp (Polynomial.X + Polynomial.C (N : K))).eval ((k : K) * (N : K)) := by
          rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          congr 1; ring
        rw [Nat.cast_succ, hs, hcomp, ih]
    have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinf : Set.Infinite {x : K | (P.1 - Polynomial.C (P.1.eval 0)).IsRoot x} :=
      (Set.infinite_range_of_injective (fun _ _ h ↦
        Nat.cast_injective (mul_right_cancel₀ hN0 h))).mono (by
        rintro _ ⟨k, rfl⟩
        change (P.1 - Polynomial.C (P.1.eval 0)).IsRoot ((k : K) * (N : K))
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, heval k, sub_self])
    have hPconst : P.1 = Polynomial.C (P.1.eval 0) :=
      sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
    set c : K := P.1.eval 0
    have hPeq : P = ⟨Polynomial.C c, fun n hn ↦ Polynomial.coeff_C_of_ne_zero (by omega)⟩ :=
      Subtype.ext hPconst
    rw [hPeq] at hLo
    have hLoVal := congrArg Subtype.val hLo; rw [bndVanish_symAct_lowerUnip_C] at hLoVal
    have hcoeff := congrArg (fun Q : K[X] ↦ Q.coeff d) hLoVal
    rw [Polynomial.coeff_C_mul, bndVanish_coeff_lin_pow_top,
      Polynomial.coeff_C_of_ne_zero (by omega)] at hcoeff
    have hc0 : c = 0 := (mul_eq_zero.mp hcoeff).resolve_right (pow_ne_zero d hN0)
    apply Subtype.ext; rw [hPconst, hc0, map_zero]; rfl
  · refine ⟨⟨1, fun n hn ↦ by simp [Polynomial.coeff_one, show n ≠ 0 by omega]⟩, ?_, fun g ↦ ?_⟩
    · intro h0; have h10 := congrArg (fun Q : bndVanishSymSpace K 0 ↦ Q.1.coeff 0) h0; simp at h10
    · apply Subtype.ext; rw [bndVanishSymAct_val]; simp

end SymPowerParityAndH0Vanish

/-! ### 3. Odd-$\psi$ Spinor Satake Eigensystem and Siegel vs. Klingen Euler Factorizations -/

section SatakeAndSpinorSeparation

/-- Canonical odd-$\psi$ boundary Eisenstein Satake $4$-tuple
$(1,\, q,\, \psi(q) q^{2m + 1},\, \psi(q) q^{2m + 2})$ at regular weight $(2m + 2, 3)$. -/
@[expose] def bndVanishEisSatake {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) : Fin 4 → R :=
  harderPinkSatakeRoot (2 * m + 2) 3 1 ψq q

/-- Coordinate $0$ of `bndVanishEisSatake`: $1$. -/
@[simp] theorem bndVanishEisSatake_zero {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) :
    bndVanishEisSatake m ψq q 0 = 1 := rfl
/-- Coordinate $1$ of `bndVanishEisSatake`: $q$. -/
@[simp] theorem bndVanishEisSatake_one {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) :
    bndVanishEisSatake m ψq q 1 = (q : R) := by
  change (q : R) ^ (3 - 2) * ((1 : Rˣ) : R) = (q : R); simp
/-- Coordinate $2$ of `bndVanishEisSatake`: $\psi(q) q^{2m + 1}$. -/
@[simp] theorem bndVanishEisSatake_two {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) :
    bndVanishEisSatake m ψq q 2 = (q : R) ^ (2 * m + 1) * (ψq : R) := rfl
/-- Coordinate $3$ of `bndVanishEisSatake`: $\psi(q) q^{2m + 2}$. -/
@[simp] theorem bndVanishEisSatake_three {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) :
    bndVanishEisSatake m ψq q 3 = (q : R) ^ (2 * m + 2) * (ψq : R) := by
  change (q : R) ^ (2 * m + 2 + 3 - 3) * ((1 : Rˣ) : R) * (ψq : R) = _; simp

/-- Canonical boundary Eisenstein $T(q)$-eigenvalue $(1 + q)(1 + \psi(q) q^{2m + 1})$. -/
@[expose] def bndVanishEisTq {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) : R :=
  harderPinkKlingenTq m 1 ψq q

/-- Expanded and factorized forms of `bndVanishEisTq`. -/
theorem bndVanishEisTq_eq {R : Type*} [CommRing R] (m : ℕ) (ψq : Rˣ) (q : ℕ) :
    bndVanishEisTq m ψq q =
        1 + (q : R) + (q : R) ^ (2 * m + 1) * (ψq : R) + (q : R) ^ (2 * m + 2) * (ψq : R) ∧
      bndVanishEisTq m ψq q = (1 + (q : R)) * (1 + (q : R) ^ (2 * m + 1) * (ψq : R)) := by
  have hmul : bndVanishEisTq m ψq q = (1 + (q : R)) * (1 + (q : R) ^ (2 * m + 1) * (ψq : R)) := by
    simpa only [bndVanishEisTq, Units.val_one, mul_one] using
      (harderPink_klingenTq_eq_mul m (1 : Rˣ) ψq q).2
  have hpow : (q : R) * (q : R) ^ (2 * m + 1) = (q : R) ^ (2 * m + 2) := (pow_succ' _ _).symm
  exact ⟨by rw [hmul]; linear_combination (ψq : R) * hpow, hmul⟩

/-- Siegel parabolic (`1 + 2 + 1`) quartic spinor Euler polynomial at weight $2m + 3$. -/
@[expose] noncomputable def bndVanishSiegelSpinorPoly {R : Type*} [CommRing R]
    (m : ℕ) (ψq : Rˣ) (q : ℕ) (aq : R) : R[X] :=
  (1 - Polynomial.C aq * Polynomial.X +
      Polynomial.C ((q : R) ^ (2 * m + 2) * (ψq : R)) * Polynomial.X ^ 2) *
    (1 - Polynomial.C (q : R) * Polynomial.X) *
    (1 - Polynomial.C ((q : R) ^ (2 * m + 1) * (ψq : R)) * Polynomial.X)

/-- Klingen parabolic (`2 + 2`) quartic spinor Euler polynomial at weight $2m + 2$. -/
@[expose] noncomputable def bndVanishKlingenSpinorPoly {R : Type*} [CommRing R]
    (m : ℕ) (χq : Rˣ) (q : ℕ) (cq : R) : R[X] :=
  (1 - Polynomial.C cq * Polynomial.X +
      Polynomial.C ((q : R) ^ (2 * m + 1) * (χq : R)) * Polynomial.X ^ 2) *
    (1 - Polynomial.C ((q : R) * cq) * Polynomial.X +
      Polynomial.C ((q : R) ^ (2 * m + 3) * (χq : R)) * Polynomial.X ^ 2)

/-- **Siegel Parabolic Odd Weight-$(2m + 3)$ Eisenstein Spinor Matching**:
at $a_q = 1 + \psi(q) q^{2m + 2}$, `bndVanishSiegelSpinorPoly` equals
`harderPinkSpinorPoly m 1 ψq q` with linear coefficient `-(bndVanishEisTq m ψq q)` and symplectic
pairing $\beta_0 \beta_3 = \beta_1 \beta_2 = \sigma$. -/
theorem bndVanish_siegel_eisenstein_matches_satake {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) (ψq : Rˣ) (q : ℕ) :
    let aq : R := 1 + (q : R) ^ (2 * m + 2) * (ψq : R)
    bndVanishSiegelSpinorPoly m ψq q aq = harderPinkSpinorPoly m 1 ψq q ∧
      (bndVanishSiegelSpinorPoly m ψq q aq).coeff 1 = -bndVanishEisTq m ψq q ∧
      bndVanishEisSatake m ψq q 0 * bndVanishEisSatake m ψq q 3 =
        harderPinkSimilitude (2 * m + 2) 3 1 ψq q ∧
      bndVanishEisSatake m ψq q 1 * bndVanishEisSatake m ψq q 2 =
        harderPinkSimilitude (2 * m + 2) 3 1 ψq q := by
  dsimp only
  have hsf := harderPink_spinorPoly_expand_and_factor (R := R) hm (1 : Rˣ) ψq q
  have hpair := harderPink_satake_symplectic_pairing (R := R) (k1 := 2 * m + 2) (k2 := 3)
    le_rfl (by omega) 1 ψq q
  have hpoly : bndVanishSiegelSpinorPoly m ψq q (1 + (q : R) ^ (2 * m + 2) * (ψq : R)) =
      harderPinkSpinorPoly m 1 ψq q := by
    rw [hsf.2]; dsimp only [bndVanishSiegelSpinorPoly]
    simp only [Units.val_one, mul_one, map_add, map_one, map_mul]; ring
  refine ⟨hpoly, ?_, hpair.1, hpair.2⟩
  rw [hpoly, hsf.1]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 3 by omega,
    show (1 : ℕ) ≠ 4 by omega, ↓reduceIte]
  dsimp only [bndVanishEisTq]; ring

/-- **Klingen Parabolic Even Weight-$(2m + 2)$ Eisenstein Spinor Matching**:
at $c_q = 1 + \chi(q) q^{2m + 1}$, `bndVanishKlingenSpinorPoly` equals
`harderPinkSpinorPoly m 1 χq q`, isolating $-I_2$-parity as the separator between Klingen (even)
and Siegel (odd). -/
theorem bndVanish_klingen_eisenstein_even_matches {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) (χq : Rˣ) (q : ℕ) :
    let cq : R := 1 + (q : R) ^ (2 * m + 1) * (χq : R)
    bndVanishKlingenSpinorPoly m χq q cq = harderPinkSpinorPoly m 1 χq q ∧
      (bndVanishKlingenSpinorPoly m χq q cq).coeff 1 = -bndVanishEisTq m χq q := by
  dsimp only
  have hfac := (harderPink_spinorPoly_expand_and_factor (R := R) hm (1 : Rˣ) χq q).2
  have hpow2 : (q : R) * (q : R) ^ (2 * m + 1) = (q : R) ^ (2 * m + 2) := (pow_succ' _ _).symm
  have hpow3 : (q : R) * (q : R) ^ (2 * m + 2) = (q : R) ^ (2 * m + 3) := (pow_succ' _ _).symm
  have hpoly : bndVanishKlingenSpinorPoly m χq q (1 + (q : R) ^ (2 * m + 1) * (χq : R)) =
      harderPinkSpinorPoly m 1 χq q := by
    rw [hfac]; dsimp only [bndVanishKlingenSpinorPoly]
    have hq2 : (q : R) * (1 + (q : R) ^ (2 * m + 1) * (χq : R)) =
        (q : R) + (q : R) ^ (2 * m + 2) * (χq : R) := by linear_combination (χq : R) * hpow2
    have hq3 : (q : R) ^ (2 * m + 3) * (χq : R) =
        (q : R) * ((q : R) ^ (2 * m + 2) * (χq : R)) := by linear_combination -(χq : R) * hpow3
    rw [hq2, hq3]; simp only [Units.val_one, mul_one, map_add, map_one, map_mul]; ring
  refine ⟨hpoly, ?_⟩
  rw [hpoly, ← (bndVanish_siegel_eisenstein_matches_satake hm χq q).1]
  exact (bndVanish_siegel_eisenstein_matches_satake hm χq q).2.1

/-- **Ramanujan--Petersson Spectral Separation**: for all $m \ge 1$, $q \ge 2$, and
$\psi_q^2 = 1$, tempered cusp-form eigenvalues in weights $2m + 2$ ($c_q^2 \le 4 q^{2m + 1}$) and
$2m + 3$ ($a_q^2 \le 4 q^{2m + 2}$) are strictly separated from the Eisenstein $T(q)$ eigenvalue. -/
theorem bndVanish_cuspidal_ramanujan_separation {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) {ψq : K} (hψ : ψq ^ 2 = 1) :
    (∀ cq : K, cq ^ 2 ≤ 4 * (q : K) ^ (2 * m + 1) →
      cq ≠ 1 + (q : K) ^ (2 * m + 1) * ψq ∧
        (1 + (q : K)) * cq ≠ (1 + (q : K)) * (1 + (q : K) ^ (2 * m + 1) * ψq)) ∧
    (∀ aq : K, aq ^ 2 ≤ 4 * (q : K) ^ (2 * m + 2) →
      aq ≠ 1 + (q : K) ^ (2 * m + 2) * ψq ∧
        aq + (q : K) + (q : K) ^ (2 * m + 1) * ψq ≠
          1 + (q : K) + (q : K) ^ (2 * m + 1) * ψq + (q : K) ^ (2 * m + 2) * ψq) := by
  have hq2 : (2 : K) ≤ (q : K) := by exact_mod_cast hq
  have h1q : (1 : K) + (q : K) ≠ 0 := by linarith
  have hpm : ψq = 1 ∨ ψq = -1 := sq_eq_one_iff.mp hψ
  have hpow1 : (8 : K) ≤ (q : K) ^ (2 * m + 1) := by
    exact_mod_cast le_trans (show 8 ≤ 2 ^ 3 by norm_num)
      (le_trans (Nat.pow_le_pow_left hq 3) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hpow2 : (16 : K) ≤ (q : K) ^ (2 * m + 2) := by
    exact_mod_cast le_trans (show 16 ≤ 2 ^ 4 by norm_num)
      (le_trans (Nat.pow_le_pow_left hq 4) (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨fun cq hcq ↦ ?_, fun aq haq ↦ ?_⟩
  · have hne : cq ≠ 1 + (q : K) ^ (2 * m + 1) * ψq := fun heq ↦ by
      rw [heq] at hcq; rcases hpm with rfl | rfl <;> nlinarith
    exact ⟨hne, fun hmul ↦ hne (mul_left_cancel₀ h1q hmul)⟩
  · have hne : aq ≠ 1 + (q : K) ^ (2 * m + 2) * ψq := fun heq ↦ by
      rw [heq] at haq; rcases hpm with rfl | rfl <;> nlinarith
    exact ⟨hne, fun hsum ↦ hne (by linear_combination hsum)⟩

/-- The four Satake $q$-exponents $(0, 1, 2m + 1, 2m + 2)$ at weight $(2m + 2, 3)$. -/
@[expose] def bndVanishSatakeExp (m : ℕ) : Fin 4 → ℕ := ![0, 1, 2 * m + 1, 2 * m + 2]

/-- **Strict Separation of Satake Exponents and BGG Hodge Jumps**: `bndVanishSatakeExp m` matches
`bggCompHodgeJumps (bggCompRegLocal m)` and is strictly increasing iff $1 \le m$. -/
theorem bndVanish_satake_exponents_strictMono_iff (m : ℕ) :
    (∀ j : Fin 4, (bndVanishSatakeExp m j : ℤ) = bggCompHodgeJumps (bggCompRegLocal m) j) ∧
      (StrictMono (bndVanishSatakeExp m) ↔ 1 ≤ m) := by
  have hj := (bggComp_hodgeJumps_symm_and_strictMono.2.2 m).1
  refine ⟨fun j ↦ ?_, ⟨fun hmono ↦ ?_, fun hm ⟨i, hi⟩ ⟨j, hj'⟩ hij ↦ ?_⟩⟩
  · rw [hj]; rcases bndVanish_fin4_cases j with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · change ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1; push_cast; ring
    · change ((2 * m + 2 : ℕ) : ℤ) = 2 * (m : ℤ) + 2; push_cast; ring
  · have h12 : bndVanishSatakeExp m 1 < bndVanishSatakeExp m 2 :=
      hmono (show (1 : Fin 4) < 2 by simp [Fin.lt_def])
    change 1 < 2 * m + 1 at h12; omega
  · have hlt : i < j := hij
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      (try omega) <;> (dsimp [bndVanishSatakeExp]; omega)

end SatakeAndSpinorSeparation

/-! ### 4. Localized Boundary Cohomology Long Exact Sequence and Siegel Stratum Isolation -/

/-- Pure-data three-stratum Borel--Serre Mayer--Vietoris sequence assembling $H^3(\partial Y)$
from $\partial_{\mathrm{Si}}$, $\partial_{\mathrm{Kl}}$, and $\partial_B$. -/
@[ext]
structure BndVanishMayerVietorisSeq (𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B : Type*) [CommRing 𝕋]
    [AddCommGroup H2Si] [Module 𝕋 H2Si] [AddCommGroup H2Kl] [Module 𝕋 H2Kl]
    [AddCommGroup H2B] [Module 𝕋 H2B] [AddCommGroup B3] [Module 𝕋 B3]
    [AddCommGroup H3Si] [Module 𝕋 H3Si] [AddCommGroup H3Kl] [Module 𝕋 H3Kl]
    [AddCommGroup H3B] [Module 𝕋 H3B] where
  /-- Degree-$2$ Borel restriction $H^2(\partial_{\mathrm{Si}}) \oplus H^2(\partial_{\mathrm{Kl}})
  \to H^2(\partial_B)$. -/
  res2 : H2Si × H2Kl →ₗ[𝕋] H2B
  /-- Mayer--Vietoris connecting map $\delta_{\mathrm{MV}} : H^2(\partial_B) \to H^3(\partial)$. -/
  deltaMV : H2B →ₗ[𝕋] B3
  /-- Restriction $\pi_{\mathrm{Si}} : H^3(\partial Y) \to H^3(\partial_{\mathrm{Si}})$. -/
  projSi : B3 →ₗ[𝕋] H3Si
  /-- Restriction $\pi_{\mathrm{Kl}} : H^3(\partial Y) \to H^3(\partial_{\mathrm{Kl}})$. -/
  projKl : B3 →ₗ[𝕋] H3Kl
  /-- Degree-$3$ Borel compatibility $H^3(\partial_{\mathrm{Si}}) \oplus H^3(\partial_{\mathrm{Kl}})
  \to H^3(\partial_B)$. -/
  res3 : H3Si × H3Kl →ₗ[𝕋] H3B

/-- Two-stratum Baily--Borel excision sequence ($u_! u^* \to \mathrm{id} \to i_* i^*$)
$S^2 \xrightarrow{\delta_{\mathrm{BB}}} K^3 \xrightarrow{u_!} B^3 \xrightarrow{i^*} S^3
\xrightarrow{\delta_{\mathrm{BB}}'} K^4$ for closed $i : \partial_{\mathrm{Si}} \hookrightarrow
\partial Y^*$ and open $u : \partial_{\mathrm{Kl}}^\circ \hookrightarrow \partial Y^*$. -/
@[ext]
structure BndVanishBailyBorelSeq (𝕋 S2 K3 B3 S3 K4 : Type*) [CommRing 𝕋]
    [AddCommGroup S2] [Module 𝕋 S2] [AddCommGroup K3] [Module 𝕋 K3]
    [AddCommGroup B3] [Module 𝕋 B3] [AddCommGroup S3] [Module 𝕋 S3]
    [AddCommGroup K4] [Module 𝕋 K4] where
  /-- Excision coboundary $\delta_{\mathrm{BB}} : H^2(\partial_{\mathrm{Si}}) \to K^3$. -/
  deltaPre : S2 →ₗ[𝕋] K3
  /-- Open Klingen extension-by-zero $u_! : H^3_c(\partial_{\mathrm{Kl}}^\circ) \to B^3$. -/
  klingenExt : K3 →ₗ[𝕋] B3
  /-- Closed Siegel restriction $i^* : H^3(\partial Y^*) \to H^3(\partial_{\mathrm{Si}})$. -/
  siegelRes : B3 →ₗ[𝕋] S3
  /-- Excision coboundary $\delta_{\mathrm{BB}}' : H^3(\partial_{\mathrm{Si}}) \to K^4$. -/
  deltaPost : S3 →ₗ[𝕋] K4

section LocalizedBoundaryIsolation

variable {𝕋 : Type*} [CommRing 𝕋]

/-- Localization of a `𝕋`-linear map `f : M →ₗ[𝕋] N` at a prime ideal `m : Ideal 𝕋`. -/
@[expose] noncomputable def bndVanishLocMap {M N : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup M] [Module 𝕋 M] [AddCommGroup N] [Module 𝕋 N] (f : M →ₗ[𝕋] N) :
    LocalizedModule.AtPrime m M →ₗ[𝕋] LocalizedModule.AtPrime m N :=
  IsLocalizedModule.map m.primeCompl
    (LocalizedModule.mkLinearMap m.primeCompl M) (LocalizedModule.mkLinearMap m.primeCompl N) f

/-- Evaluation of `bndVanishLocMap` on a fraction `LocalizedModule.mk x s`. -/
@[simp] theorem bndVanishLocMap_mk {M N : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup M] [Module 𝕋 M] [AddCommGroup N] [Module 𝕋 N]
    (f : M →ₗ[𝕋] N) (x : M) (s : m.primeCompl) :
    bndVanishLocMap m f (LocalizedModule.mk x s) = LocalizedModule.mk (f x) s :=
  IsLocalizedModule.map_LocalizedModules m.primeCompl f x s

/-- Functoriality of `bndVanishLocMap` on compositions. -/
theorem bndVanishLocMap_comp {M N P : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup M] [Module 𝕋 M] [AddCommGroup N] [Module 𝕋 N]
    [AddCommGroup P] [Module 𝕋 P] (g : N →ₗ[𝕋] P) (f : M →ₗ[𝕋] N) :
    bndVanishLocMap m (g.comp f) = (bndVanishLocMap m g).comp (bndVanishLocMap m f) := by
  apply LinearMap.ext; intro z; refine LocalizedModule.induction_on (fun x s ↦ ?_) z
  simp only [bndVanishLocMap_mk, LinearMap.comp_apply]

private lemma bndVanish_locMap_exact {A B C : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup A] [Module 𝕋 A] [AddCommGroup B] [Module 𝕋 B] [AddCommGroup C] [Module 𝕋 C]
    {f : A →ₗ[𝕋] B} {g : B →ₗ[𝕋] C} (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (bndVanishLocMap m f) = LinearMap.ker (bndVanishLocMap m g) := by
  have hex : Function.Exact f g := fun y ↦ by
    change y ∈ LinearMap.ker g ↔ y ∈ LinearMap.range f; rw [h]
  ext y; exact (LocalizedModule.map_exact m.primeCompl f g hex y).symm

variable {B2 Hc H3 B3 Hc4 : Type*}
  [AddCommGroup B2] [Module 𝕋 B2] [AddCommGroup Hc] [Module 𝕋 Hc]
  [AddCommGroup H3] [Module 𝕋 H3] [AddCommGroup B3] [Module 𝕋 B3]
  [AddCommGroup Hc4] [Module 𝕋 Hc4]

/-- Localization of `BndCohomLongSeq 𝕋` at a prime (e.g. Eisenstein maximal) ideal `m`. -/
@[expose] noncomputable def bndVanishLocLongSeq (m : Ideal 𝕋) [m.IsPrime]
    (S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4) :
    BndCohomLongSeq 𝕋 (LocalizedModule.AtPrime m B2) (LocalizedModule.AtPrime m Hc)
      (LocalizedModule.AtPrime m H3) (LocalizedModule.AtPrime m B3)
      (LocalizedModule.AtPrime m Hc4) where
  delta2 := bndVanishLocMap m S.delta2
  forgetSupp := bndVanishLocMap m S.forgetSupp
  resBdry := bndVanishLocMap m S.resBdry
  delta3 := bndVanishLocMap m S.delta3

/-- Projection `delta2` of `bndVanishLocLongSeq`. -/
@[simp] theorem bndVanishLocLongSeq_delta2 (m : Ideal 𝕋) [m.IsPrime]
    (S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4) :
    (bndVanishLocLongSeq m S).delta2 = bndVanishLocMap m S.delta2 := rfl
/-- Projection `forgetSupp` of `bndVanishLocLongSeq`. -/
@[simp] theorem bndVanishLocLongSeq_forgetSupp (m : Ideal 𝕋) [m.IsPrime]
    (S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4) :
    (bndVanishLocLongSeq m S).forgetSupp = bndVanishLocMap m S.forgetSupp := rfl
/-- Projection `resBdry` of `bndVanishLocLongSeq`. -/
@[simp] theorem bndVanishLocLongSeq_resBdry (m : Ideal 𝕋) [m.IsPrime]
    (S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4) :
    (bndVanishLocLongSeq m S).resBdry = bndVanishLocMap m S.resBdry := rfl
/-- Projection `delta3` of `bndVanishLocLongSeq`. -/
@[simp] theorem bndVanishLocLongSeq_delta3 (m : Ideal 𝕋) [m.IsPrime]
    (S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4) :
    (bndVanishLocLongSeq m S).delta3 = bndVanishLocMap m S.delta3 := rfl

/-- **Exactness of Localization on `BndCohomLongSeq`**: localizing an exact boundary cohomology
long exact sequence at any prime ideal `m` preserves exactness. -/
theorem bndVanish_locLongSeq_exact (m : Ideal 𝕋) [m.IsPrime]
    {S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4} (hex : BndCohomIsExactLongSeq S) :
    BndCohomIsExactLongSeq (bndVanishLocLongSeq m S) :=
  ⟨bndVanish_locMap_exact m hex.1, bndVanish_locMap_exact m hex.2.1,
    bndVanish_locMap_exact m hex.2.2⟩

/-- **Annihilator-Outside-$\mathfrak{m}$ Vanishing Criterion**: any `𝕋`-module `M` annihilated by
an element `t ∉ m` vanishes (`Subsingleton`) upon localization at `m`. -/
theorem bndVanish_localized_subsingleton_of_annihilator {M : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup M] [Module 𝕋 M] {t : 𝕋} (ht : t ∉ m) (hann : ∀ x : M, t • x = 0) :
    Subsingleton (LocalizedModule.AtPrime m M) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ LocalizedModule.induction_on (fun x s ↦ ?_) z
  rw [← LocalizedModule.zero_mk (1 : m.primeCompl), LocalizedModule.mk_eq]
  refine ⟨⟨t, ht⟩, ?_⟩; change t • (1 : 𝕋) • x = t • (s : 𝕋) • (0 : M)
  rw [one_smul, hann x, smul_zero, smul_zero]

variable {H2Si H2Kl H2B H3Si H3Kl H3B : Type*}
  [AddCommGroup H2Si] [Module 𝕋 H2Si] [AddCommGroup H2Kl] [Module 𝕋 H2Kl]
  [AddCommGroup H2B] [Module 𝕋 H2B] [AddCommGroup H3Si] [Module 𝕋 H3Si]
  [AddCommGroup H3Kl] [Module 𝕋 H3Kl] [AddCommGroup H3B] [Module 𝕋 H3B]

/-- Exactness predicate for `BndVanishMayerVietorisSeq`. -/
@[expose] def BndVanishIsExactMV
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) : Prop :=
  LinearMap.range MV.res2 = LinearMap.ker MV.deltaMV ∧
    LinearMap.range MV.deltaMV = LinearMap.ker (MV.projSi.prod MV.projKl) ∧
    LinearMap.range (MV.projSi.prod MV.projKl) = LinearMap.ker MV.res3

/-- Canonical `𝕋`-linear equivalence
`AtPrime m (M × N) ≃ₗ[𝕋] AtPrime m M × AtPrime m N`. -/
@[expose] noncomputable def bndVanishLocProdEquiv {M N : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup M] [Module 𝕋 M] [AddCommGroup N] [Module 𝕋 N] :
    LocalizedModule.AtPrime m (M × N) ≃ₗ[𝕋]
      LocalizedModule.AtPrime m M × LocalizedModule.AtPrime m N :=
  LinearEquiv.ofBijective
    ((bndVanishLocMap m (LinearMap.fst 𝕋 M N)).prod (bndVanishLocMap m (LinearMap.snd 𝕋 M N)))
    ⟨by
      rw [injective_iff_map_eq_zero]; intro z hz
      refine LocalizedModule.induction_on (fun p s hz ↦ ?_) z hz
      change (bndVanishLocMap m (LinearMap.fst 𝕋 M N) (LocalizedModule.mk p s),
        bndVanishLocMap m (LinearMap.snd 𝕋 M N) (LocalizedModule.mk p s)) = (0, 0) at hz
      rw [bndVanishLocMap_mk, bndVanishLocMap_mk] at hz
      have h1 : LocalizedModule.mk p.1 s = 0 := congrArg Prod.fst hz
      have h2 : LocalizedModule.mk p.2 s = 0 := congrArg Prod.snd hz
      rw [← LocalizedModule.zero_mk (1 : m.primeCompl), LocalizedModule.mk_eq] at h1 h2 ⊢
      rcases h1 with ⟨u₁, hu₁⟩; rcases h2 with ⟨u₂, hu₂⟩; refine ⟨u₁ * u₂, ?_⟩
      change (u₁.1 * u₂.1) • (1 : 𝕋) • p = (u₁.1 * u₂.1) • s.1 • (0 : M × N)
      rw [smul_zero, smul_zero, one_smul]
      have h1' : u₁.1 • p.1 = 0 := by
        change u₁.1 • (1 : 𝕋) • p.1 = u₁.1 • s.1 • (0 : M) at hu₁; simpa using hu₁
      have h2' : u₂.1 • p.2 = 0 := by
        change u₂.1 • (1 : 𝕋) • p.2 = u₂.1 • s.1 • (0 : N) at hu₂; simpa using hu₂
      exact Prod.ext
        (by change (u₁.1 * u₂.1) • p.1 = 0; rw [mul_comm u₁.1 u₂.1, mul_smul, h1', smul_zero])
        (by change (u₁.1 * u₂.1) • p.2 = 0; rw [mul_smul, h2', smul_zero]),
    fun ⟨z₁, z₂⟩ ↦ LocalizedModule.induction_on (fun x₁ s₁ ↦
      LocalizedModule.induction_on (fun x₂ s₂ ↦
        ⟨LocalizedModule.mk (s₂.1 • x₁, s₁.1 • x₂) (s₁ * s₂), by
          change (bndVanishLocMap m (LinearMap.fst 𝕋 M N) _,
            bndVanishLocMap m (LinearMap.snd 𝕋 M N) _) = _
          rw [bndVanishLocMap_mk, bndVanishLocMap_mk]
          exact Prod.ext (LocalizedModule.mk_cancel_common_right s₁ s₂ x₁)
            (LocalizedModule.mk_cancel_common_left s₁ s₂ x₂)⟩) z₂) z₁⟩

/-- Evaluation of `bndVanishLocProdEquiv` on a fraction. -/
@[simp] theorem bndVanishLocProdEquiv_mk {M N : Type*} (m : Ideal 𝕋) [m.IsPrime]
    [AddCommGroup M] [Module 𝕋 M] [AddCommGroup N] [Module 𝕋 N] (x : M × N) (s : m.primeCompl) :
    bndVanishLocProdEquiv m (LocalizedModule.mk x s) =
      (LocalizedModule.mk x.1 s, LocalizedModule.mk x.2 s) :=
  Prod.ext (bndVanishLocMap_mk m (LinearMap.fst 𝕋 M N) x s)
    (bndVanishLocMap_mk m (LinearMap.snd 𝕋 M N) x s)

/-- Localization of `BndVanishMayerVietorisSeq` at a prime ideal `m`. -/
@[expose] noncomputable def bndVanishLocMVSeq (m : Ideal 𝕋) [m.IsPrime]
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) :
    BndVanishMayerVietorisSeq 𝕋 (LocalizedModule.AtPrime m H2Si) (LocalizedModule.AtPrime m H2Kl)
      (LocalizedModule.AtPrime m H2B) (LocalizedModule.AtPrime m B3)
      (LocalizedModule.AtPrime m H3Si) (LocalizedModule.AtPrime m H3Kl)
      (LocalizedModule.AtPrime m H3B) where
  res2 := (bndVanishLocMap m MV.res2).comp (bndVanishLocProdEquiv m).symm.toLinearMap
  deltaMV := bndVanishLocMap m MV.deltaMV
  projSi := bndVanishLocMap m MV.projSi
  projKl := bndVanishLocMap m MV.projKl
  res3 := (bndVanishLocMap m MV.res3).comp (bndVanishLocProdEquiv m).symm.toLinearMap

/-- Projection `res2` of `bndVanishLocMVSeq`. -/
@[simp] theorem bndVanishLocMVSeq_res2 (m : Ideal 𝕋) [m.IsPrime]
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) :
    (bndVanishLocMVSeq m MV).res2 =
      (bndVanishLocMap m MV.res2).comp (bndVanishLocProdEquiv m).symm.toLinearMap := rfl
/-- Projection `deltaMV` of `bndVanishLocMVSeq`. -/
@[simp] theorem bndVanishLocMVSeq_deltaMV (m : Ideal 𝕋) [m.IsPrime]
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) :
    (bndVanishLocMVSeq m MV).deltaMV = bndVanishLocMap m MV.deltaMV := rfl
/-- Projection `projSi` of `bndVanishLocMVSeq`. -/
@[simp] theorem bndVanishLocMVSeq_projSi (m : Ideal 𝕋) [m.IsPrime]
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) :
    (bndVanishLocMVSeq m MV).projSi = bndVanishLocMap m MV.projSi := rfl
/-- Projection `projKl` of `bndVanishLocMVSeq`. -/
@[simp] theorem bndVanishLocMVSeq_projKl (m : Ideal 𝕋) [m.IsPrime]
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) :
    (bndVanishLocMVSeq m MV).projKl = bndVanishLocMap m MV.projKl := rfl
/-- Projection `res3` of `bndVanishLocMVSeq`. -/
@[simp] theorem bndVanishLocMVSeq_res3 (m : Ideal 𝕋) [m.IsPrime]
    (MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B) :
    (bndVanishLocMVSeq m MV).res3 =
      (bndVanishLocMap m MV.res3).comp (bndVanishLocProdEquiv m).symm.toLinearMap := rfl

/-- Exactness preservation of `bndVanishLocMVSeq` under localization. -/
theorem bndVanish_locMVSeq_exact (m : Ideal 𝕋) [m.IsPrime]
    {MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B}
    (hex : BndVanishIsExactMV MV) : BndVanishIsExactMV (bndVanishLocMVSeq m MV) := by
  have hprod_eq : (bndVanishLocMVSeq m MV).projSi.prod (bndVanishLocMVSeq m MV).projKl =
      (bndVanishLocProdEquiv m).toLinearMap.comp
        (bndVanishLocMap m (MV.projSi.prod MV.projKl)) := by
    apply LinearMap.ext; intro z; refine LocalizedModule.induction_on (fun x s ↦ ?_) z
    simp [bndVanishLocMVSeq]
  have he1 := bndVanish_locMap_exact m hex.1; have he2 := bndVanish_locMap_exact m hex.2.1
  have he3 := bndVanish_locMap_exact m hex.2.2
  refine ⟨by rw [bndVanishLocMVSeq_res2, bndVanishLocMVSeq_deltaMV,
      LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (bndVanishLocProdEquiv m).symm.surjective), he1],
    by rw [hprod_eq, LinearMap.ker_comp_of_ker_eq_bot _
        (LinearMap.ker_eq_bot.mpr (bndVanishLocProdEquiv m).injective)]; exact he2, ?_⟩
  rw [hprod_eq]; ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
    bndVanishLocMVSeq, LinearEquiv.coe_coe]
  refine ⟨by rintro ⟨z, rfl⟩; rw [(bndVanishLocProdEquiv m).symm_apply_apply]
             exact LinearMap.mem_ker.mp (he3 ▸ LinearMap.mem_range_self _ z),
    fun hy ↦ ?_⟩
  rcases (he3.symm ▸ LinearMap.mem_ker.mpr hy : (bndVanishLocProdEquiv m).symm y ∈
      LinearMap.range (bndVanishLocMap m (MV.projSi.prod MV.projKl))) with ⟨z, hz⟩
  exact ⟨z, by rw [hz, (bndVanishLocProdEquiv m).apply_symm_apply]⟩

/-- **Main Three-Stratum Borel/Klingen Vanishing and Localized Siegel Stratum Isolation Theorem**:
at any prime/maximal ideal `m : Ideal 𝕋` where the Borel coboundary vanishes and `H3Kl` is
annihilated outside `m`, we obtain `(MV.deltaMV)_m = 0`, `Subsingleton (H3Kl)_m`, injectivity of
`(MV.projSi)_m`, and the canonical localized exact sequence
$0 \to H^3_{!, \mathfrak{m}} \hookrightarrow H^3(Y_B)_{\mathfrak{m}} \to
H^3(\partial_{\mathrm{Si}})_{\mathfrak{m}}$. -/
theorem bndVanish_mv_siegel_isolation_localized (m : Ideal 𝕋) [m.IsPrime]
    {S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4} (hexS : BndCohomIsExactLongSeq S)
    {MV : BndVanishMayerVietorisSeq 𝕋 H2Si H2Kl H2B B3 H3Si H3Kl H3B}
    (hexMV : BndVanishIsExactMV MV)
    (hBorel : Function.Surjective MV.res2 ∨ ∃ tB : 𝕋, tB ∉ m ∧ ∀ x : H2B, tB • x = 0)
    (hKling : ∃ tKl : 𝕋, tKl ∉ m ∧ ∀ x : H3Kl, tKl • x = 0) :
    let Sloc := bndVanishLocLongSeq m S
    let MVloc := bndVanishLocMVSeq m MV
    let resSiLoc := MVloc.projSi.comp Sloc.resBdry
    MVloc.deltaMV = 0 ∧ Subsingleton (LocalizedModule.AtPrime m H3Kl) ∧
      Function.Injective MVloc.projSi ∧ Function.Injective (bndCohomInterior Sloc).subtype ∧
      bndCohomInterior Sloc = LinearMap.ker resSiLoc ∧
      LinearMap.range (bndCohomInterior Sloc).subtype = LinearMap.ker resSiLoc ∧
      ((∃ t2 : 𝕋, t2 ∉ m ∧ ∀ x : B2, t2 • x = 0) →
        Function.Injective Sloc.forgetSupp ∧
          LinearMap.range Sloc.forgetSupp = LinearMap.ker resSiLoc) ∧
      ((∃ tB3 : 𝕋, tB3 ∉ m ∧ ∀ x : H3B, tB3 • x = 0) → Function.Bijective MVloc.projSi) := by
  dsimp only
  have hexSloc := bndVanish_locLongSeq_exact m hexS
  have hexMVloc := bndVanish_locMVSeq_exact m hexMV
  rcases hKling with ⟨tKl, htKl, hannKl⟩
  have hSubKl := bndVanish_localized_subsingleton_of_annihilator m htKl hannKl
  have hdelta0 : (bndVanishLocMVSeq m MV).deltaMV = 0 := by
    rcases hBorel with hsurj | ⟨tB, htB, hannB⟩
    · have hMV0 : MV.deltaMV = 0 :=
        LinearMap.ker_eq_top.mp (by rw [← hexMV.1, LinearMap.range_eq_top.mpr hsurj])
      apply LinearMap.ext; intro z
      refine LocalizedModule.induction_on (fun x s ↦ ?_) z; simp [hMV0]
    · have _ := bndVanish_localized_subsingleton_of_annihilator m htB hannB
      apply LinearMap.ext; intro z; rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  have hInjSi : Function.Injective (bndVanishLocMVSeq m MV).projSi := by
    rw [injective_iff_map_eq_zero]; intro b hb
    have hker : b ∈ LinearMap.ker
        ((bndVanishLocMVSeq m MV).projSi.prod (bndVanishLocMVSeq m MV).projKl) :=
      Prod.ext hb (Subsingleton.elim _ 0)
    rw [← hexMVloc.2.1, hdelta0, LinearMap.range_zero] at hker; exact hker
  have hKerEq : bndCohomInterior (bndVanishLocLongSeq m S) =
      LinearMap.ker ((bndVanishLocMVSeq m MV).projSi.comp (bndVanishLocLongSeq m S).resBdry) := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hInjSi)]
    exact (bndCohom_interior_eq_ker_resBdry hexSloc).1
  refine ⟨hdelta0, hSubKl, hInjSi, Subtype.val_injective, hKerEq,
    by rw [Submodule.range_subtype, hKerEq], ?_, ?_⟩
  · rintro ⟨t2, ht2, hann2⟩
    have _ := bndVanish_localized_subsingleton_of_annihilator m ht2 hann2
    have hd2 : (bndVanishLocLongSeq m S).delta2 = 0 := by
      apply LinearMap.ext; intro z; rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
    exact ⟨(bndCohom_forgetSupp_injective_iff hexSloc).1.mpr hd2, hKerEq⟩
  · rintro ⟨tB3, htB3, hannB3⟩
    have _ := bndVanish_localized_subsingleton_of_annihilator m htB3 hannB3
    refine ⟨hInjSi, fun y ↦ ?_⟩
    have hker3 : (y, (0 : LocalizedModule.AtPrime m H3Kl)) ∈
        LinearMap.ker (bndVanishLocMVSeq m MV).res3 := Subsingleton.elim _ 0
    rw [← hexMVloc.2.2] at hker3; rcases hker3 with ⟨b, hb⟩; exact ⟨b, congrArg Prod.fst hb⟩

variable {S2 K3 S3 K4 : Type*}
  [AddCommGroup S2] [Module 𝕋 S2] [AddCommGroup K3] [Module 𝕋 K3]
  [AddCommGroup S3] [Module 𝕋 S3] [AddCommGroup K4] [Module 𝕋 K4]

/-- Exactness predicate for `BndVanishBailyBorelSeq`. -/
@[expose] def BndVanishIsExactBB (BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4) : Prop :=
  LinearMap.range BB.deltaPre = LinearMap.ker BB.klingenExt ∧
    LinearMap.range BB.klingenExt = LinearMap.ker BB.siegelRes ∧
    LinearMap.range BB.siegelRes = LinearMap.ker BB.deltaPost

/-- Localization of `BndVanishBailyBorelSeq` at a prime ideal `m`. -/
@[expose] noncomputable def bndVanishLocBBSeq (m : Ideal 𝕋) [m.IsPrime]
    (BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4) :
    BndVanishBailyBorelSeq 𝕋 (LocalizedModule.AtPrime m S2) (LocalizedModule.AtPrime m K3)
      (LocalizedModule.AtPrime m B3) (LocalizedModule.AtPrime m S3)
      (LocalizedModule.AtPrime m K4) where
  deltaPre := bndVanishLocMap m BB.deltaPre
  klingenExt := bndVanishLocMap m BB.klingenExt
  siegelRes := bndVanishLocMap m BB.siegelRes
  deltaPost := bndVanishLocMap m BB.deltaPost

/-- Projection `deltaPre` of `bndVanishLocBBSeq`. -/
@[simp] theorem bndVanishLocBBSeq_deltaPre (m : Ideal 𝕋) [m.IsPrime]
    (BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4) :
    (bndVanishLocBBSeq m BB).deltaPre = bndVanishLocMap m BB.deltaPre := rfl
/-- Projection `klingenExt` of `bndVanishLocBBSeq`. -/
@[simp] theorem bndVanishLocBBSeq_klingenExt (m : Ideal 𝕋) [m.IsPrime]
    (BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4) :
    (bndVanishLocBBSeq m BB).klingenExt = bndVanishLocMap m BB.klingenExt := rfl
/-- Projection `siegelRes` of `bndVanishLocBBSeq`. -/
@[simp] theorem bndVanishLocBBSeq_siegelRes (m : Ideal 𝕋) [m.IsPrime]
    (BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4) :
    (bndVanishLocBBSeq m BB).siegelRes = bndVanishLocMap m BB.siegelRes := rfl
/-- Projection `deltaPost` of `bndVanishLocBBSeq`. -/
@[simp] theorem bndVanishLocBBSeq_deltaPost (m : Ideal 𝕋) [m.IsPrime]
    (BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4) :
    (bndVanishLocBBSeq m BB).deltaPost = bndVanishLocMap m BB.deltaPost := rfl

/-- **Pink Baily--Borel Localized Siegel Stratum Isomorphism and Exact Sequence**:
when $H^3_c(\partial_{\mathrm{Kl}}^\circ)$ and $H^4_c(\partial_{\mathrm{Kl}}^\circ)$ vanish
outside `m`, `BBloc.siegelRes` ($i^*_{\mathfrak{m}}$) gives
$H^3(\partial Y^*)_{\mathfrak{m}} \xrightarrow{\sim} H^3(\partial_{\mathrm{Si}})_{\mathfrak{m}}$
and $0 \to H^3_{!, \mathfrak{m}} \to H^3(Y_B)_{\mathfrak{m}} \to
H^3(\partial_{\mathrm{Si}})_{\mathfrak{m}}$. -/
theorem bndVanish_bb_siegel_isolation_localized (m : Ideal 𝕋) [m.IsPrime]
    {S : BndCohomLongSeq 𝕋 B2 Hc H3 B3 Hc4} (hexS : BndCohomIsExactLongSeq S)
    {BB : BndVanishBailyBorelSeq 𝕋 S2 K3 B3 S3 K4} (hexBB : BndVanishIsExactBB BB)
    (hK3 : ∃ t3 : 𝕋, t3 ∉ m ∧ ∀ x : K3, t3 • x = 0)
    (hK4 : ∃ t4 : 𝕋, t4 ∉ m ∧ ∀ x : K4, t4 • x = 0) :
    let Sloc := bndVanishLocLongSeq m S
    let BBloc := bndVanishLocBBSeq m BB
    let resSiLoc := BBloc.siegelRes.comp Sloc.resBdry
    BndVanishIsExactBB BBloc ∧ Subsingleton (LocalizedModule.AtPrime m K3) ∧
      Subsingleton (LocalizedModule.AtPrime m K4) ∧ Function.Bijective BBloc.siegelRes ∧
      (∃ eSi : LocalizedModule.AtPrime m B3 ≃ₗ[𝕋] LocalizedModule.AtPrime m S3,
        eSi.toLinearMap = BBloc.siegelRes) ∧
      Function.Injective (bndCohomInterior Sloc).subtype ∧
      bndCohomInterior Sloc = LinearMap.ker resSiLoc ∧
      LinearMap.range (bndCohomInterior Sloc).subtype = LinearMap.ker resSiLoc := by
  have hexBBloc : BndVanishIsExactBB (bndVanishLocBBSeq m BB) :=
    ⟨bndVanish_locMap_exact m hexBB.1, bndVanish_locMap_exact m hexBB.2.1,
      bndVanish_locMap_exact m hexBB.2.2⟩
  rcases hK3 with ⟨t3, ht3, hann3⟩; rcases hK4 with ⟨t4, ht4, hann4⟩
  have hSubK3 := bndVanish_localized_subsingleton_of_annihilator m ht3 hann3
  have hSubK4 := bndVanish_localized_subsingleton_of_annihilator m ht4 hann4
  have hinj : Function.Injective (bndVanishLocBBSeq m BB).siegelRes := by
    rw [← LinearMap.ker_eq_bot, ← hexBBloc.2.1, LinearMap.range_eq_bot]
    exact LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  have hsurj : Function.Surjective (bndVanishLocBBSeq m BB).siegelRes := by
    rw [← LinearMap.range_eq_top, hexBBloc.2.2, LinearMap.ker_eq_top]
    exact LinearMap.ext fun _ ↦ Subsingleton.elim _ 0
  have hKerEq := (LinearMap.ker_comp_of_ker_eq_bot (bndVanishLocLongSeq m S).resBdry
    (LinearMap.ker_eq_bot.mpr hinj)).trans
    (bndCohom_interior_eq_ker_resBdry (bndVanish_locLongSeq_exact m hexS)).1.symm
  exact ⟨hexBBloc, hSubK3, hSubK4, ⟨hinj, hsurj⟩,
    ⟨LinearEquiv.ofBijective (bndVanishLocBBSeq m BB).siegelRes ⟨hinj, hsurj⟩, rfl⟩,
    Subtype.val_injective, hKerEq.symm, by rw [Submodule.range_subtype, hKerEq]⟩

end LocalizedBoundaryIsolation

/-! ### 5. Constructive Ground Realizations ($m = 1, 2$) and Sharpness Counterexamples -/

section GroundAndSharpness

/-- Odd-$\psi$ Eisenstein maximal ideal $\ker(\mathrm{pr}_1) \subset \mathbb{Q}^2$. -/
@[expose] def bndVanishOddEisIdeal : Ideal (ℚ × ℚ) := RingHom.ker (RingHom.fst ℚ ℚ)
/-- Even-$\chi$ Klingen maximal ideal $\ker(\mathrm{pr}_2) \subset \mathbb{Q}^2$. -/
@[expose] def bndVanishEvenKlingIdeal : Ideal (ℚ × ℚ) := RingHom.ker (RingHom.snd ℚ ℚ)
/-- Maximality of `bndVanishOddEisIdeal`. -/
@[expose] instance bndVanishOddEisIdeal_isMaximal : bndVanishOddEisIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (RingHom.fst ℚ ℚ) fun x ↦ ⟨(x, 0), rfl⟩
/-- Maximality of `bndVanishEvenKlingIdeal`. -/
@[expose] instance bndVanishEvenKlingIdeal_isMaximal : bndVanishEvenKlingIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (RingHom.snd ℚ ℚ) fun y ↦ ⟨(0, y), rfl⟩

/-- Projection onto the odd-$\psi$ Siegel summand $\mathbb{Q} \times \{0\}$. -/
@[expose] def bndVanishProjSi : (ℚ × ℚ) →ₗ[ℚ × ℚ] bndVanishEvenKlingIdeal where
  toFun p := ⟨(p.1, 0), rfl⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (mul_zero _).symm)
/-- Evaluation of `bndVanishProjSi`. -/
@[simp] theorem bndVanishProjSi_apply (p : ℚ × ℚ) : (bndVanishProjSi p).1 = (p.1, 0) := rfl

/-- Projection onto the even-$\chi$ Klingen summand $\{0\} \times \mathbb{Q}$. -/
@[expose] def bndVanishProjKl : (ℚ × ℚ) →ₗ[ℚ × ℚ] bndVanishOddEisIdeal where
  toFun p := ⟨(0, p.2), rfl⟩
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm rfl)
  map_smul' _ _ := Subtype.ext (Prod.ext (mul_zero _).symm rfl)
/-- Evaluation of `bndVanishProjKl`. -/
@[simp] theorem bndVanishProjKl_apply (p : ℚ × ℚ) : (bndVanishProjKl p).1 = (0, p.2) := rfl

/-- Constructive ground boundary long exact sequence over $\mathbb{Q} \times \mathbb{Q}$. -/
@[expose] def bndVanishGroundLongSeq :
    BndCohomLongSeq (ℚ × ℚ) (⊥ : Submodule (ℚ × ℚ) (ℚ × ℚ)) bndVanishEvenKlingIdeal
      (bndVanishEvenKlingIdeal × (ℚ × ℚ)) (ℚ × ℚ) (⊥ : Submodule (ℚ × ℚ) (ℚ × ℚ)) where
  delta2 := 0
  forgetSupp := LinearMap.inl (ℚ × ℚ) bndVanishEvenKlingIdeal (ℚ × ℚ)
  resBdry := LinearMap.snd (ℚ × ℚ) bndVanishEvenKlingIdeal (ℚ × ℚ)
  delta3 := 0

/-- Constructive ground Mayer--Vietoris sequence over $\mathbb{Q} \times \mathbb{Q}$. -/
@[expose] def bndVanishGroundMV :
    BndVanishMayerVietorisSeq (ℚ × ℚ) bndVanishEvenKlingIdeal bndVanishOddEisIdeal (ℚ × ℚ)
      (ℚ × ℚ) bndVanishEvenKlingIdeal bndVanishOddEisIdeal (⊥ : Submodule (ℚ × ℚ) (ℚ × ℚ)) where
  res2 := (Submodule.subtype bndVanishEvenKlingIdeal).coprod
    (Submodule.subtype bndVanishOddEisIdeal)
  deltaMV := 0
  projSi := bndVanishProjSi
  projKl := bndVanishProjKl
  res3 := 0

/-- Constructive ground Pink Baily--Borel excision sequence over $\mathbb{Q} \times \mathbb{Q}$. -/
@[expose] def bndVanishGroundBB :
    BndVanishBailyBorelSeq (ℚ × ℚ) (⊥ : Submodule (ℚ × ℚ) (ℚ × ℚ)) bndVanishOddEisIdeal
      (ℚ × ℚ) bndVanishEvenKlingIdeal bndVanishOddEisIdeal where
  deltaPre := 0
  klingenExt := Submodule.subtype bndVanishOddEisIdeal
  siegelRes := bndVanishProjSi
  deltaPost := 0

private lemma bndVanish_ground_exact_and_nontriv :
    BndCohomIsExactLongSeq bndVanishGroundLongSeq ∧ BndVanishIsExactMV bndVanishGroundMV ∧
      BndVanishIsExactBB bndVanishGroundBB ∧ Function.Surjective bndVanishGroundMV.res2 ∧
      Nontrivial (LocalizedModule.AtPrime bndVanishOddEisIdeal bndVanishEvenKlingIdeal) ∧
      Nontrivial (LocalizedModule.AtPrime bndVanishEvenKlingIdeal bndVanishOddEisIdeal) := by
  have hres2 : Function.Surjective bndVanishGroundMV.res2 := fun p ↦
    ⟨(⟨(p.1, 0), rfl⟩, ⟨(0, p.2), rfl⟩), Prod.ext (add_zero p.1) (zero_add p.2)⟩
  have hexS : BndCohomIsExactLongSeq bndVanishGroundLongSeq :=
    ⟨by simp [bndVanishGroundLongSeq],
     by ext ⟨x, y⟩; simp [bndVanishGroundLongSeq, eq_comm],
     by simp [bndVanishGroundLongSeq]⟩
  have hexMV : BndVanishIsExactMV bndVanishGroundMV :=
    ⟨by rw [LinearMap.range_eq_top.mpr hres2, show bndVanishGroundMV.deltaMV = 0 from rfl,
          LinearMap.ker_zero],
     by rw [show bndVanishGroundMV.deltaMV = 0 from rfl, LinearMap.range_zero, eq_comm,
          LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
        intro p hp
        exact Prod.ext (congrArg (fun z : bndVanishEvenKlingIdeal ↦ z.1.1) (congrArg Prod.fst hp))
          (congrArg (fun z : bndVanishOddEisIdeal ↦ z.1.2) (congrArg Prod.snd hp)),
     by rw [show bndVanishGroundMV.res3 = 0 from rfl, LinearMap.ker_zero, LinearMap.range_eq_top]
        rintro ⟨x, y⟩; exact ⟨(x.1.1, y.1.2), Prod.ext (Subtype.ext (Prod.ext rfl x.2.symm))
          (Subtype.ext (Prod.ext y.2.symm rfl))⟩⟩
  have hexBB : BndVanishIsExactBB bndVanishGroundBB :=
    ⟨by simp [bndVanishGroundBB],
     by ext p; simp only [LinearMap.mem_range, LinearMap.mem_ker, bndVanishGroundBB,
          Submodule.coe_subtype]
        exact ⟨by rintro ⟨x, rfl⟩; exact Subtype.ext (Prod.ext x.2 rfl),
          fun hp ↦ ⟨⟨p, congrArg (fun z : bndVanishEvenKlingIdeal ↦ z.1.1) hp⟩, rfl⟩⟩,
     by simpa [bndVanishGroundBB] using LinearMap.range_eq_top.mpr
          fun y : bndVanishEvenKlingIdeal ↦ ⟨y.1, Subtype.ext (Prod.ext rfl y.2.symm)⟩⟩
  have hntOdd :
      Nontrivial (LocalizedModule.AtPrime bndVanishOddEisIdeal bndVanishEvenKlingIdeal) :=
    ⟨⟨LocalizedModule.mk ⟨(1, 0), rfl⟩ 1, 0, fun h ↦ by
      rw [← LocalizedModule.zero_mk (1 : bndVanishOddEisIdeal.primeCompl),
        LocalizedModule.mk_eq] at h
      rcases h with ⟨u, hu⟩
      have h1 : u.1.1 * (1 * 1) = u.1.1 * (1 * 0) := congrArg (fun z ↦ z.1.1) hu
      simp only [mul_one, mul_zero] at h1; exact u.2 h1⟩⟩
  have hntEven :
      Nontrivial (LocalizedModule.AtPrime bndVanishEvenKlingIdeal bndVanishOddEisIdeal) :=
    ⟨⟨LocalizedModule.mk ⟨(0, 1), rfl⟩ 1, 0, fun h ↦ by
      rw [← LocalizedModule.zero_mk (1 : bndVanishEvenKlingIdeal.primeCompl),
        LocalizedModule.mk_eq] at h
      rcases h with ⟨u, hu⟩
      have h2 : u.1.2 * (1 * 1) = u.1.2 * (1 * 0) := congrArg (fun z ↦ z.1.2) hu
      simp only [mul_one, mul_zero] at h2; exact u.2 h2⟩⟩
  exact ⟨hexS, hexMV, hexBB, hres2, hntOdd, hntEven⟩

/-- **Constructive Ground Realizations at $m = 1$ (Weight $(4, 3)$) and $m = 2$ (Weight $(6, 3)$)**:
verifies regular weights, Weyl dimensions ($4$ and $20$), even/odd Klingen vs. Siegel weights,
Satake $4$-tuples and $T(3)$-eigenvalues ($-104$ and $-968$) at $\psi(3) = -1$, exactness of the
ground sequences, and localized Siegel stratum isolation at `bndVanishOddEisIdeal` with nontrivial
surviving Siegel and interior modules. -/
theorem bndVanish_ground_m1_m2 :
    (BndCohomIsStrictRegular (bndCohomRegWeight 1) ∧ bggCompWeylDim (bggCompRegLocal 1) = 4 ∧
      bndVanishKlingenModWeight (bndCohomRegWeight 1) 2 = 4 ∧
      bndVanishSiegelModWeight (bndCohomRegWeight 1) 2 = 5 ∧
      bndVanishSiegelSymDeg (bndCohomRegWeight 1) 3 = 1 ∧
      bndVanishEisSatake 1 (-1 : ℚˣ) 3 = ![1, 3, -27, -81] ∧
      bndVanishEisTq 1 (-1 : ℚˣ) 3 = -104 ∧ StrictMono (bndVanishSatakeExp 1)) ∧
    (BndCohomIsStrictRegular (bndCohomRegWeight 2) ∧ bggCompWeylDim (bggCompRegLocal 2) = 20 ∧
      bndVanishKlingenModWeight (bndCohomRegWeight 2) 2 = 6 ∧
      bndVanishSiegelModWeight (bndCohomRegWeight 2) 2 = 7 ∧
      bndVanishSiegelSymDeg (bndCohomRegWeight 2) 3 = 3 ∧
      bndVanishEisSatake 2 (-1 : ℚˣ) 3 = ![1, 3, -243, -729] ∧
      bndVanishEisTq 2 (-1 : ℚˣ) 3 = -968 ∧ StrictMono (bndVanishSatakeExp 2)) ∧
    (BndCohomIsExactLongSeq bndVanishGroundLongSeq ∧
      BndVanishIsExactMV bndVanishGroundMV ∧ BndVanishIsExactBB bndVanishGroundBB ∧
      Subsingleton (LocalizedModule.AtPrime bndVanishOddEisIdeal bndVanishOddEisIdeal) ∧
      Nontrivial (LocalizedModule.AtPrime bndVanishOddEisIdeal bndVanishEvenKlingIdeal) ∧
      Function.Bijective (bndVanishLocMVSeq bndVanishOddEisIdeal bndVanishGroundMV).projSi ∧
      Function.Bijective (bndVanishLocBBSeq bndVanishOddEisIdeal bndVanishGroundBB).siegelRes ∧
      bndCohomInterior (bndVanishLocLongSeq bndVanishOddEisIdeal bndVanishGroundLongSeq) =
        LinearMap.ker ((bndVanishLocMVSeq bndVanishOddEisIdeal bndVanishGroundMV).projSi.comp
          (bndVanishLocLongSeq bndVanishOddEisIdeal bndVanishGroundLongSeq).resBdry) ∧
      bndCohomInterior (bndVanishLocLongSeq bndVanishOddEisIdeal bndVanishGroundLongSeq) =
        LinearMap.ker ((bndVanishLocBBSeq bndVanishOddEisIdeal bndVanishGroundBB).siegelRes.comp
          (bndVanishLocLongSeq bndVanishOddEisIdeal bndVanishGroundLongSeq).resBdry)) := by
  have hd1 := bndVanish_stratum_weight_and_parity_dichotomy (m := 1) le_rfl
  have hd2 := bndVanish_stratum_weight_and_parity_dichotomy (m := 2) (by omega)
  have hgr := bndVanish_ground_exact_and_nontriv
  have hannKl : ∃ t : ℚ × ℚ, t ∉ bndVanishOddEisIdeal ∧ ∀ x : bndVanishOddEisIdeal, t • x = 0 :=
    ⟨(1, 0), by simp [bndVanishOddEisIdeal], fun x ↦ by
      have hx : x.1.1 = 0 := x.2; exact Subtype.ext (Prod.ext (by simp [hx]) (by simp))⟩
  have hannBot : ∃ t : ℚ × ℚ, t ∉ bndVanishOddEisIdeal ∧
      ∀ x : (⊥ : Submodule (ℚ × ℚ) (ℚ × ℚ)), t • x = 0 :=
    ⟨(1, 0), by simp [bndVanishOddEisIdeal], fun _ ↦ Subsingleton.elim _ 0⟩
  have hmv := bndVanish_mv_siegel_isolation_localized bndVanishOddEisIdeal hgr.1 hgr.2.1
    (Or.inl hgr.2.2.2.1) hannKl
  have hbb := bndVanish_bb_siegel_isolation_localized bndVanishOddEisIdeal hgr.1 hgr.2.2.1
    hannKl hannKl
  refine ⟨⟨(bndCohom_regWeight_isStrictRegular (m := 1) le_rfl).1,
      by rw [bggComp_weylDim_div_six_and_reg.2.2.2.1 1 le_rfl]; rfl,
      by norm_num [hd1.1.2.2.1], by norm_num [hd1.2.1.2.2.1], by norm_num [hd1.2.1.2.2.2.2.1],
      by ext j; rcases bndVanish_fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num,
      by rw [(bndVanishEisTq_eq 1 (-1 : ℚˣ) 3).2]; norm_num,
      (bndVanish_satake_exponents_strictMono_iff 1).2.mpr le_rfl⟩,
    ⟨(bndCohom_regWeight_isStrictRegular (m := 2) (by omega)).1,
      by rw [bggComp_weylDim_div_six_and_reg.2.2.2.1 2 (by omega)]; rfl,
      by norm_num [hd2.1.2.2.1], by norm_num [hd2.2.1.2.2.1], by norm_num [hd2.2.1.2.2.2.2.1],
      by ext j; rcases bndVanish_fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num,
      by rw [(bndVanishEisTq_eq 2 (-1 : ℚˣ) 3).2]; norm_num,
      (bndVanish_satake_exponents_strictMono_iff 2).2.mpr (by omega)⟩,
    ⟨hgr.1, hgr.2.1, hgr.2.2.1, hmv.2.1, hgr.2.2.2.2.1, hmv.2.2.2.2.2.2.2 hannBot,
      hbb.2.2.2.1, hmv.2.2.2.2.1, hbb.2.2.2.2.2.2.1⟩⟩

/-- **Sharpness (a): Failure of Klingen Vanishing for an Even Character $\psi$**:
for $\psi(-1) = +1$, the $+1$-isotypic subspace equals $\top$ on Klingen $\mathrm{Sym}^{2m}(R^2)$
and $\bot$ on Siegel $\mathrm{Sym}^{2m + 1}(R^2)$, the Klingen $2 + 2$ spinor polynomial matches
`harderPinkSpinorPoly`, and localizing at `bndVanishEvenKlingIdeal` preserves Klingen while
killing Siegel. -/
theorem bndVanish_sharpness_even_char (R : Type*) [CommRing R] (h2 : IsUnit (2 : R))
    {m : ℕ} (hm : 1 ≤ m) (χq : Rˣ) (q : ℕ) :
    bndVanishParitySub (bndVanishSymAct R (2 * m) (-(1 : Matrix (Fin 2) (Fin 2) R))) 1 = ⊤ ∧
      bndVanishParitySub (bndVanishSymAct R (2 * m + 1) (-(1 : Matrix (Fin 2) (Fin 2) R))) 1 = ⊥ ∧
      bndVanishKlingenSpinorPoly m χq q (1 + (q : R) ^ (2 * m + 1) * (χq : R)) =
        harderPinkSpinorPoly m 1 χq q ∧
      Nontrivial (LocalizedModule.AtPrime bndVanishEvenKlingIdeal bndVanishOddEisIdeal) ∧
      Subsingleton (LocalizedModule.AtPrime bndVanishEvenKlingIdeal bndVanishEvenKlingIdeal) := by
  have heven : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hodd : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, heven, one_mul]
  have hkl := (bndVanish_symAct_neg_one R (2 * m)).2; rw [heven] at hkl
  have hsi := (bndVanish_symAct_neg_one R (2 * m + 1)).2; rw [hodd] at hsi
  exact ⟨(bndVanish_parity_eigenspace_eq_bot _ 1 hkl).2,
    by simpa only [neg_neg] using
      (bndVanish_parity_eigenspace_eq_bot _ (-1 : R) hsi).1 h2 isUnit_one.neg,
    (bndVanish_klingen_eisenstein_even_matches hm χq q).1,
    bndVanish_ground_exact_and_nontriv.2.2.2.2.2,
    bndVanish_localized_subsingleton_of_annihilator bndVanishEvenKlingIdeal
      (t := (0, 1)) (by simp [bndVanishEvenKlingIdeal]) fun x ↦ by
        have hx : x.1.2 = 0 := x.2; exact Subtype.ext (Prod.ext (by simp) (by simp [hx]))⟩

/-- **Sharpness (b): Failure at Irregular Weight $m = 0$ ($(2, 3)$)**:
at $m = 0$, weight $(2, 3)$ fails dominance ($k_1 = 2 < 3 = k_2$, `¬ BggCompIsGDom`,
`bggCompWeylDim = 0`), Satake exponents $(0, 1, 2m + 1, 2m + 2) = (0, 1, 1, 2)$ collide at indices
$1, 2$ with value $1 = 1$, Klingen $(1, 2)$ collapses to $\mathrm{Sym}^0$ with a nonzero
$\mathrm{Mat}_2(\mathbb{Q})$-invariant, Siegel $(0, 3)$ drops to $-1$, and Ramanujan fails. -/
theorem bndVanish_sharpness_irregular_m0 :
    (bndCohomRegWeight 0).k1 < (bndCohomRegWeight 0).k2 ∧ ¬ BggCompIsGDom (bggCompRegLocal 0) ∧
      bggCompWeylDim (bggCompRegLocal 0) = 0 ∧
      bndVanishSatakeExp 0 1 = bndVanishSatakeExp 0 2 ∧ ¬ StrictMono (bndVanishSatakeExp 0) ∧
      bndVanishKlingenSymDeg (bndCohomRegWeight 0) 2 = 0 ∧
      bndVanishSiegelSymDeg (bndCohomRegWeight 0) 3 = -1 ∧
      (∃ P0 : bndVanishSymSpace ℚ 0, P0 ≠ 0 ∧
        ∀ g : Matrix (Fin 2) (Fin 2) ℚ, bndVanishSymAct ℚ 0 g P0 = P0) ∧
      (1 + (2 : ℚ) ^ (2 * 0 + 1) * (-1)) ^ 2 ≤ 4 * (2 : ℚ) ^ (2 * 0 + 1) := by
  have hm0 := bggComp_sharpness_m0_collapse
  refine ⟨by change 2 < 3; omega, hm0.2.1, hm0.2.2.2.2.1, rfl,
    fun hsm ↦ by have := (bndVanish_satake_exponents_strictMono_iff 0).2.mp hsm; omega,
    by rw [bndVanishKlingenSymDeg, (bndCohom_shiftedAct_klingen_regWeight 0).2.2.1]; rfl,
    by dsimp only [bndVanishSiegelSymDeg]
       rw [(bndVanish_shiftedAct_siegel_regWeight 0).2.2.2.1]; norm_num,
    (bndVanish_sym_congruence_invariants_eq_bot ℚ (d := 1) (N := 1) le_rfl le_rfl).2,
    by norm_num⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
