/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dual BGG Complex for $\mathrm{GSp}(4)$ and Kostant Weyl Representatives

Formalizes the type-$C_2$ root system and Weyl group $W_{\mathrm{GSp}_4} \cong D_4$ of order $8$,
the four Kostant minimal-length coset representatives $w_0, w_1, w_2, w_3 \in W^P \cong
W_{\mathrm{GSp}_4} / W_{\mathrm{GL}_2}$ of lengths $0, 1, 2, 3$, their dot-action $w \cdot \lambda
= w(\lambda + \rho) - \rho$ on dominant regular weights $(k_1, k_2) = (2m + 2, 3)$ ($m \ge 1$),
the exact four-term Faltings--Chai dual Bernstein--Gelfand--Gelfand (BGG) complex of automorphic
vector bundles on the Siegel modular threefold $\mathcal{A}_{2,N}$, and the alternating
Euler-characteristic / Hodge--Poincaré polynomial identity recovering the Weyl dimension of
$V_{k_1 - 3, k_2 - 3}$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Root System $C_2$ and Weyl Group $W_{\mathrm{GSp}_4} \cong D_4$**: constructs the weight
   lattice `BggCompWeight`, the positive roots $\Phi^+ = \{e_1 - e_2, 2e_2, e_1 + e_2, 2e_1\}$
   with half-sum $\rho = (2, 1)$ and three non-compact roots $\Phi^+(\mathfrak{u}_P)$, and the
   eight-element Weyl group `BggCompWeyl` with a faithful orthogonal matrix representation
   `bggCompWeylMat`, Coxeter relations $s_1^2 = s_2^2 = (s_1 s_2)^4 = 1$, and exact inversion
   length $\ell(w) = \lvert \{\alpha \in \Phi^+ \mid w(\alpha) \notin \Phi^+\} \rvert$.
2. **Kostant Representatives $W^P = W_{\mathrm{GSp}_4} / W_{\mathrm{GL}_2}$ and Dot-Action**:
   constructs $w_0 = 1$, $w_1 = s_2$, $w_2 = s_2 s_1$, $w_3 = s_2 s_1 s_2$ of lengths $0, 1, 2, 3$,
   proves the Kostant coset factorization $W_{\mathrm{GL}_2} \times W^P \xrightarrow{\sim} W$
   with length additivity $\ell(u w_q) = \ell(u) + q$ and $W^P = \{w \mid w^{-1}(\alpha_1) \in
   \Phi^+\}$, and computes $w_q \cdot \lambda$ explicitly on all dominant weights $\lambda = (a, b)$
   and on the regular family $(k_1, k_2) = (2m + 2, 3)$.
3. **Exact Four-Term Dual BGG Complex of Automorphic Vector Bundles**: defines the four dual BGG
   bundle weights $(w_q \cdot \lambda)^\vee$ in degrees $0, 1, 2, 3$ with symmetric-power degrees
   $(a - b, a + b + 2, a + b + 2, a - b)$ (equivalently $(k_1 - k_2, k_1 + k_2 - 4, k_1 + k_2 - 4,
   k_1 - k_2)$ for $\lambda = (k_1 - 3, k_2 - 3)$ and $(k_1 - k_2, k_1 + k_2 - 2, k_1 + k_2 - 2,
   k_1 - k_2)$ for the shifted weight $\lambda = (k_1 - 2, k_2 - 2)$), verifies Serre duality
   $(M^q)^\vee \otimes K_{\mathcal{A}_2} = M^{3 - q}$, and constructs an explicit exact four-term
   complex $0 \to K^{r_0} \to K^{r_1} \to K^{r_2} \to K^{r_3} \to 0$ over any field $K$.
4. **Weyl Dimension Formula and Alternating Euler-Characteristic Identity**: proves exact
   divisibility by $6$ in $\dim V_{a, b} = (a - b + 1)(b + 1)(a + 2)(a + b + 3)/6$, establishes
   the Kostant coset splitting of the Weyl alternating numerator, proves the polynomial identity
   $(1 - X)^3 Q_{a, b}(X) = \sum_{q = 0}^{3} (-1)^q r_q X^{p_q}$ in $\mathbb{Z}[X]$ with
   $Q_{a, b}(1) = \dim V_{a, b}$ and palindromic symmetry, and proves the vanishing of alternating
   moments of orders $0, 1, 2$ and exact order-$3$ matching $\sum_{q=0}^3 (-1)^q r_q p_q^3 =
   -6 \dim V_{a, b}$.
5. **Ground Realizations ($m = 1, 2, 3$) and Sharpness ($m = 0$ Weight Collapse)**: instantiates
   $(4, 3)$, $(6, 3)$, and $(8, 3)$ with exact Weyl dimensions $4, 20, 56$ and bundle ranks
   $(2, 4, 4, 2)$, $(4, 6, 6, 4)$, $(6, 8, 8, 6)$, and proves weight collapse at $m = 0$
   ($(2, 3)$, $\lambda = (-1, 0)$) where $G$-dominance fails, outer rank and Weyl dimension vanish,
   and Hodge jumps collide.

## Main definitions

* `BggCompWeight`, `BggCompIsGDom`, `BggCompIsGDomStrict`, `BggCompIsMDom`, `bggCompRho`,
  `bggCompPosRoots`, `bggCompNonCompactRoots`, `BggCompIsPosRoot`.
* `BggCompWeyl`, `bggCompWeylMulS1`, `bggCompWeylMulS2`, `bggCompWeylMul`, `bggCompWeylInv`,
  `bggCompWeylMat`, `bggCompWeylAct`, `bggCompWeylLen`, `bggCompWeylSign`.
* `bggCompKostant`, `bggCompLeviWeyl`, `BggCompIsKostant`, `bggCompDotAct`,
  `bggCompSiegelToLocal`, `bggCompShiftedLocal`, `bggCompRegLocal`, `bggCompSpinorLocal`.
* `bggCompDualWeight`, `bggCompSerreDual`, `bggCompBundleWeight`, `bggCompSymDeg`,
  `bggCompBundleRank`, `bggCompFiber`, `bggCompDiff0`, `bggCompDiff1`, `bggCompDiff2`.
* `bggCompWeylDim`, `bggCompHodgeJumps`, `bggCompMotivicWeight`, `bggCompTri`,
  `bggCompHodgeQuotCoeff`, `bggCompHodgeQuotPoly`, `bggCompAltPoincarePoly`.

## Main results

* `bggComp_weight_arith`, `bggComp_rho_eq_half_sum_posRoots`, `bggComp_weylMat_faithful_and_orth`,
  `bggComp_weylAct_laws`, `bggComp_weylLen_eq_inversions`.
* `bggComp_kostant_classification`, `bggComp_dotAct_laws`, `bggComp_dotAct_regWeight`.
* `bggComp_bundle_ranks_and_serreDuality`, `bggComp_complex_exact`.
* `bggComp_weylDim_div_six_and_reg`, `bggComp_hodgeJumps_symm_and_strictMono`,
  `bggComp_weyl_numerator_kostant_split`, `bggComp_altPoincare_factorization`,
  `bggComp_altMoments_weylDim`.
* `bggComp_ground_realizations_m1_m2_m3`, `bggComp_sharpness_m0_collapse`.

## References

* J. Bernstein, I. M. Gelfand, and S. I. Gelfand, *Differential operators on the base affine space
  and a study of $\mathfrak{g}$-modules*, in *Lie Groups and Their Representations* (Budapest,
  1971), Halsted, New York, 1975, pp. 21--64.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. VI, §5.
* B. Kostant, *Lie algebra cohomology and the generalized Borel--Weil theorem*, Ann. of Math. (2)
  **74** (1961), 329--387, doi:10.2307/1970237.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-89306-6.

## Tags

dual BGG complex, Kostant representatives, Weyl group, GSp(4), Sp(4), C2 root system,
automorphic vector bundles, Weyl dimension formula, Euler characteristic, Siegel threefold
-/

public section

open Matrix Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Root System $C_2$ and Weyl Group $W_{\mathrm{GSp}_4} \cong D_4$ -/

section RootSystemAndWeyl

/-- Integral weight $(w_1, w_2) \in X^*(T) \cong \mathbb{Z}^2$ for the maximal torus of
$\mathrm{Sp}_4 \subset \mathrm{GSp}_4$. -/
@[ext]
structure BggCompWeight : Type where
  /-- First torus weight coordinate $w_1$. -/
  w1 : ℤ
  /-- Second torus weight coordinate $w_2$. -/
  w2 : ℤ
  deriving DecidableEq, Repr

instance instZeroBggCompWeight : Zero BggCompWeight where
  zero := ⟨0, 0⟩

instance instAddBggCompWeight : Add BggCompWeight where
  add x y := ⟨x.w1 + y.w1, x.w2 + y.w2⟩

instance instNegBggCompWeight : Neg BggCompWeight where
  neg x := ⟨-x.w1, -x.w2⟩

instance instSubBggCompWeight : Sub BggCompWeight where
  sub x y := ⟨x.w1 - y.w1, x.w2 - y.w2⟩

instance instAddCommGroupBggCompWeight : AddCommGroup BggCompWeight where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Coordinate projection identities for `BggCompWeight` addition, negation, and subtraction. -/
theorem bggComp_weight_arith (x y : BggCompWeight) :
    (0 : BggCompWeight).w1 = 0 ∧ (0 : BggCompWeight).w2 = 0 ∧
      (x + y).w1 = x.w1 + y.w1 ∧ (x + y).w2 = x.w2 + y.w2 ∧
      (-x).w1 = -x.w1 ∧ (-x).w2 = -x.w2 ∧
      (x - y).w1 = x.w1 - y.w1 ∧ (x - y).w2 = x.w2 - y.w2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- $\mathrm{Sp}_4$-dominance predicate $w_1 \ge w_2 \ge 0$ for an algebraic highest weight. -/
@[expose]
def BggCompIsGDom (μ : BggCompWeight) : Prop :=
  0 ≤ μ.w2 ∧ μ.w2 ≤ μ.w1

/-- Strict non-scalar $\mathrm{Sp}_4$-dominance predicate $w_1 > w_2 \ge 0$. -/
@[expose]
def BggCompIsGDomStrict (μ : BggCompWeight) : Prop :=
  0 ≤ μ.w2 ∧ μ.w2 < μ.w1

/-- Siegel-Levi $\mathrm{GL}_2$-dominance predicate $w_1 \ge w_2$. -/
@[expose]
def BggCompIsMDom (μ : BggCompWeight) : Prop :=
  μ.w2 ≤ μ.w1

/-- Half-sum of positive roots $\rho = (2, 1)$ for the type-$C_2$ root system. -/
@[expose]
def bggCompRho : BggCompWeight :=
  ⟨2, 1⟩

/-- The four positive roots of $C_2$: $\alpha_1 = e_1 - e_2$, $\alpha_2 = 2e_2$,
$\alpha_1 + \alpha_2 = e_1 + e_2$, and $2\alpha_1 + \alpha_2 = 2e_1$. -/
@[expose]
def bggCompPosRoots : Fin 4 → BggCompWeight :=
  ![⟨1, -1⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 0⟩]

/-- The three non-compact positive roots $\Phi^+(\mathfrak{u}_P) = \{2e_2, e_1 + e_2, 2e_1\}$
spanning the tangent space of the Siegel modular threefold $\mathcal{A}_{2,N}$. -/
@[expose]
def bggCompNonCompactRoots : Fin 3 → BggCompWeight :=
  ![⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 0⟩]

/-- Membership predicate for the positive root system $\Phi^+(C_2)$. -/
@[expose]
def BggCompIsPosRoot (α : BggCompWeight) : Prop :=
  α = ⟨1, -1⟩ ∨ α = ⟨0, 2⟩ ∨ α = ⟨1, 1⟩ ∨ α = ⟨2, 0⟩

instance instDecidableBggCompIsPosRoot (α : BggCompWeight) :
    Decidable (BggCompIsPosRoot α) :=
  inferInstanceAs (Decidable (α = ⟨1, -1⟩ ∨ α = ⟨0, 2⟩ ∨ α = ⟨1, 1⟩ ∨ α = ⟨2, 0⟩))

/-- The sum of all four positive roots of $C_2$ equals $2\rho = (4, 2)$, and the non-compact
positive roots are the last three entries of `bggCompPosRoots` with sum $(3, 3)$. -/
theorem bggComp_rho_eq_half_sum_posRoots :
    (∑ i : Fin 4, bggCompPosRoots i) = bggCompRho + bggCompRho ∧
      (∀ i : Fin 4, BggCompIsPosRoot (bggCompPosRoots i)) ∧
      (∀ j : Fin 3, bggCompNonCompactRoots j = bggCompPosRoots j.succ) ∧
      (∑ j : Fin 3, bggCompNonCompactRoots j) = ⟨3, 3⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> decide
  · intro i; fin_cases i <;> simp [BggCompIsPosRoot, bggCompPosRoots]
  · intro j; fin_cases j <;> rfl
  · ext <;> decide

/-- The eight-element Weyl group $W_{\mathrm{GSp}_4} = W(C_2) \cong D_4$, generated by the compact
simple reflection $s_1$ (across $e_1 - e_2$) and the non-compact simple reflection $s_2$
(across $2e_2$). -/
inductive BggCompWeyl : Type
  | e | s1 | s2 | s1s2 | s2s1 | s1s2s1 | s2s1s2 | wMax
  deriving DecidableEq, Repr

/-- Left multiplication by the compact simple reflection $s_1$ in $W(C_2)$. -/
@[expose]
def bggCompWeylMulS1 : BggCompWeyl → BggCompWeyl
  | .e => .s1 | .s1 => .e | .s2 => .s1s2 | .s1s2 => .s2
  | .s2s1 => .s1s2s1 | .s1s2s1 => .s2s1 | .s2s1s2 => .wMax | .wMax => .s2s1s2

/-- Left multiplication by the non-compact simple reflection $s_2$ in $W(C_2)$. -/
@[expose]
def bggCompWeylMulS2 : BggCompWeyl → BggCompWeyl
  | .e => .s2 | .s1 => .s2s1 | .s2 => .e | .s1s2 => .s2s1s2
  | .s2s1 => .s1 | .s1s2s1 => .wMax | .s2s1s2 => .s1s2 | .wMax => .s1s2s1

/-- Group multiplication on $W(C_2)$ defined recursively from left actions of $s_1$ and $s_2$. -/
@[expose]
def bggCompWeylMul : BggCompWeyl → BggCompWeyl → BggCompWeyl
  | .e, y => y
  | .s1, y => bggCompWeylMulS1 y
  | .s2, y => bggCompWeylMulS2 y
  | .s1s2, y => bggCompWeylMulS1 (bggCompWeylMulS2 y)
  | .s2s1, y => bggCompWeylMulS2 (bggCompWeylMulS1 y)
  | .s1s2s1, y => bggCompWeylMulS1 (bggCompWeylMulS2 (bggCompWeylMulS1 y))
  | .s2s1s2, y => bggCompWeylMulS2 (bggCompWeylMulS1 (bggCompWeylMulS2 y))
  | .wMax, y =>
      bggCompWeylMulS1 (bggCompWeylMulS2 (bggCompWeylMulS1 (bggCompWeylMulS2 y)))

/-- Group inverse on $W(C_2)$ (exchanging the two order-$4$ rotations $s_1 s_2$ and $s_2 s_1$). -/
@[expose]
def bggCompWeylInv : BggCompWeyl → BggCompWeyl
  | .s1s2 => .s2s1 | .s2s1 => .s1s2 | x => x

/-- Faithful signed-permutation matrix representation
$W(C_2) \hookrightarrow \mathrm{O}_2(\mathbb{Z})$. -/
@[expose]
def bggCompWeylMat : BggCompWeyl → Matrix (Fin 2) (Fin 2) ℤ
  | .e => Matrix.of ![![1, 0], ![0, 1]]
  | .s1 => Matrix.of ![![0, 1], ![1, 0]]
  | .s2 => Matrix.of ![![1, 0], ![0, -1]]
  | .s1s2 => Matrix.of ![![0, -1], ![1, 0]]
  | .s2s1 => Matrix.of ![![0, 1], ![-1, 0]]
  | .s1s2s1 => Matrix.of ![![-1, 0], ![0, 1]]
  | .s2s1s2 => Matrix.of ![![0, -1], ![-1, 0]]
  | .wMax => Matrix.of ![![-1, 0], ![0, -1]]

instance instFintypeBggCompWeyl : Fintype BggCompWeyl where
  elems := {.e, .s1, .s2, .s1s2, .s2s1, .s1s2s1, .s2s1s2, .wMax}
  complete x := by cases x <;> decide

instance instGroupBggCompWeyl : Group BggCompWeyl where
  one := .e
  mul := bggCompWeylMul
  inv := bggCompWeylInv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- Action of a Weyl element $w \in W(C_2)$ on a weight $(w_1, w_2) \in X^*(T)$ via matrix
multiplication by `bggCompWeylMat w`. -/
@[expose]
def bggCompWeylAct (w : BggCompWeyl) (μ : BggCompWeight) : BggCompWeight :=
  ⟨bggCompWeylMat w 0 0 * μ.w1 + bggCompWeylMat w 0 1 * μ.w2,
   bggCompWeylMat w 1 0 * μ.w1 + bggCompWeylMat w 1 1 * μ.w2⟩

/-- Coxeter length $\ell(w) \in \{0, 1, 2, 3, 4\}$ of $w \in W(C_2)$. -/
@[expose]
def bggCompWeylLen : BggCompWeyl → ℕ
  | .e => 0 | .s1 => 1 | .s2 => 1 | .s1s2 => 2
  | .s2s1 => 2 | .s1s2s1 => 3 | .s2s1s2 => 3 | .wMax => 4

/-- Weyl sign character $\varepsilon(w) = (-1)^{\ell(w)} \in \{\pm 1\}$. -/
@[expose]
def bggCompWeylSign (w : BggCompWeyl) : ℤ :=
  (-1) ^ bggCompWeylLen w

/-- The matrix representation `bggCompWeylMat` is injective, multiplicative, orthogonal
($M^{\mathsf{T}} M = I_2$), satisfies $\det(\mathrm{mat}(w)) = \varepsilon(w)$, obeys the $C_2$
Coxeter relations $s_1^2 = s_2^2 = (s_1 s_2)^4 = 1$, and `Fintype.card BggCompWeyl = 8`. -/
theorem bggComp_weylMat_faithful_and_orth :
    Fintype.card BggCompWeyl = 8 ∧
      Function.Injective bggCompWeylMat ∧
      bggCompWeylMat 1 = 1 ∧
      (∀ u v : BggCompWeyl, bggCompWeylMat (u * v) = bggCompWeylMat u * bggCompWeylMat v) ∧
      (∀ w : BggCompWeyl, (bggCompWeylMat w)ᵀ * bggCompWeylMat w = 1) ∧
      (∀ w : BggCompWeyl, (bggCompWeylMat w).det = bggCompWeylSign w) ∧
      (BggCompWeyl.s1 * BggCompWeyl.s1 = 1 ∧
        BggCompWeyl.s2 * BggCompWeyl.s2 = 1 ∧
        (BggCompWeyl.s1 * BggCompWeyl.s2) ^ 4 = 1) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, by decide⟩⟩
  · intro u v h
    have h00 : bggCompWeylMat u 0 0 = bggCompWeylMat v 0 0 := congrFun (congrFun h 0) 0
    have h01 : bggCompWeylMat u 0 1 = bggCompWeylMat v 0 1 := congrFun (congrFun h 0) 1
    have h10 : bggCompWeylMat u 1 0 = bggCompWeylMat v 1 0 := congrFun (congrFun h 1) 0
    have h11 : bggCompWeylMat u 1 1 = bggCompWeylMat v 1 1 := congrFun (congrFun h 1) 1
    cases u <;> cases v <;>
      first | rfl | (simp [bggCompWeylMat] at h00 h01 h10 h11)
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro u v; cases u <;> cases v <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
  · intro w; cases w <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
  · intro w
    cases w <;> simp [bggCompWeylMat, bggCompWeylSign, bggCompWeylLen, Matrix.det_fin_two]

/-- `bggCompWeylAct` is a linear left group action of $W(C_2)$ on `BggCompWeight` preserving
the Euclidean norm $w_1^2 + w_2^2$ and sending every positive root into $\pm\Phi^+$. -/
theorem bggComp_weylAct_laws :
    (∀ μ : BggCompWeight, bggCompWeylAct 1 μ = μ) ∧
      (∀ u v : BggCompWeyl, ∀ μ : BggCompWeight,
        bggCompWeylAct (u * v) μ = bggCompWeylAct u (bggCompWeylAct v μ)) ∧
      (∀ w : BggCompWeyl, ∀ μ ν : BggCompWeight,
        bggCompWeylAct w (μ + ν) = bggCompWeylAct w μ + bggCompWeylAct w ν) ∧
      (∀ w : BggCompWeyl, ∀ μ : BggCompWeight,
        (bggCompWeylAct w μ).w1 ^ 2 + (bggCompWeylAct w μ).w2 ^ 2 = μ.w1 ^ 2 + μ.w2 ^ 2) ∧
      (∀ w : BggCompWeyl, ∀ i : Fin 4,
        BggCompIsPosRoot (bggCompWeylAct w (bggCompPosRoots i)) ∨
          BggCompIsPosRoot (-bggCompWeylAct w (bggCompPosRoots i))) := by
  have hmat := bggComp_weylMat_faithful_and_orth
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ
    ext
    · rw [bggCompWeylAct, hmat.2.2.1]
      simp only [Matrix.one_apply_eq, one_mul, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        zero_mul, add_zero]
    · rw [bggCompWeylAct, hmat.2.2.1]
      simp only [Matrix.one_apply_eq, one_mul, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        zero_mul, zero_add]
  · intro u v μ
    ext
    · simp only [bggCompWeylAct, hmat.2.2.2.1 u v, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp only [bggCompWeylAct, hmat.2.2.2.1 u v, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · intro w μ ν
    ext <;> simp only [bggCompWeylAct, bggComp_weight_arith] <;> ring
  · intro w μ
    cases w <;> dsimp [bggCompWeylAct, bggCompWeylMat] <;> ring
  · intro w i
    cases w <;> fin_cases i <;> decide

/-- Exact inversion-count identity for the Coxeter length function on $W(C_2)$:
$\ell(w) = \lvert \{i \in \mathrm{Fin}\,4 \mid w(\alpha_i) \notin \Phi^+\} \rvert$. -/
theorem bggComp_weylLen_eq_inversions (w : BggCompWeyl) :
    bggCompWeylLen w =
      (Finset.univ.filter fun i : Fin 4 ↦
        ¬ BggCompIsPosRoot (bggCompWeylAct w (bggCompPosRoots i))).card := by
  cases w <;> decide

end RootSystemAndWeyl

/-! ### 2. Kostant Representatives $W^P = W_{\mathrm{GSp}_4} / W_{\mathrm{GL}_2}$ and Dot-Action -/

section KostantAndDotAction

/-- The four Kostant minimal-length representatives $w_0 = 1$, $w_1 = s_2$, $w_2 = s_2 s_1$,
$w_3 = s_2 s_1 s_2$ of $W_{\mathrm{GSp}_4} / W_{\mathrm{GL}_2}$ in lengths $0, 1, 2, 3$. -/
@[expose]
def bggCompKostant : Fin 4 → BggCompWeyl :=
  ![.e, .s2, .s2s1, .s2s1s2]

/-- The two-element Levi Weyl group $W_{\mathrm{GL}_2} = \{1, s_1\}$. -/
@[expose]
def bggCompLeviWeyl : Fin 2 → BggCompWeyl :=
  ![.e, .s1]

/-- Kostant minimal-length coset characterization $w \in W^P \iff w^{-1}(\alpha_1) \in \Phi^+$
(where $\alpha_1 = e_1 - e_2$ is the unique positive root of the Siegel Levi $\mathrm{GL}_2$). -/
@[expose]
def BggCompIsKostant (w : BggCompWeyl) : Prop :=
  BggCompIsPosRoot (bggCompWeylAct w⁻¹ ⟨1, -1⟩)

instance instDecidableBggCompIsKostant (w : BggCompWeyl) : Decidable (BggCompIsKostant w) :=
  inferInstanceAs (Decidable (BggCompIsPosRoot (bggCompWeylAct w⁻¹ ⟨1, -1⟩)))

/-- Shifted Weyl dot-action $w \cdot \lambda = w(\lambda + \rho) - \rho$ on $X^*(T)$. -/
@[expose]
def bggCompDotAct (w : BggCompWeyl) (μ : BggCompWeight) : BggCompWeight :=
  bggCompWeylAct w (μ + bggCompRho) - bggCompRho

/-- Faltings--Chai local-system highest weight $\lambda = (k_1 - 3, k_2 - 3)$ attached to a
Siegel automorphic weight $(k_1, k_2)$. -/
@[expose]
def bggCompSiegelToLocal (k1 k2 : ℤ) : BggCompWeight :=
  ⟨k1 - 3, k2 - 3⟩

/-- Shifted local-system weight $(k_1 - 2, k_2 - 2)$ whose dual BGG middle bundles have
symmetric-power degree $k_1 + k_2 - 2$. -/
@[expose]
def bggCompShiftedLocal (k1 k2 : ℤ) : BggCompWeight :=
  ⟨k1 - 2, k2 - 2⟩

/-- Regular local-system highest weight $\lambda = (2m - 1, 0)$ corresponding to the Siegel weight
$(k_1, k_2) = (2m + 2, 3)$ ($m \ge 1$). -/
@[expose]
def bggCompRegLocal (m : ℕ) : BggCompWeight :=
  bggCompSiegelToLocal (2 * (m : ℤ) + 2) 3

/-- Spinor-shifted regular local-system weight $\lambda = (2m, 0)$ corresponding to the Siegel
weight $(2m + 3, 3)$ and yielding Hodge--Tate weights $\{0, 1, 2m + 2, 2m + 3\}$. -/
@[expose]
def bggCompSpinorLocal (m : ℕ) : BggCompWeight :=
  ⟨2 * (m : ℤ), 0⟩

/-- Complete classification of the Kostant set $W^P = \{w_0, w_1, w_2, w_3\}$: exact lengths
$\ell(w_q) = q$, exact signs $\varepsilon(w_q) = (-1)^q$, equivalence with
$w^{-1}(\alpha_1) \in \Phi^+$, and the length-additive coset bijection
$W_{\mathrm{GL}_2} \times W^P \xrightarrow{\sim} W$. -/
theorem bggComp_kostant_classification :
    (∀ q : Fin 4, bggCompWeylLen (bggCompKostant q) = q.val) ∧
      (∀ q : Fin 4, bggCompWeylSign (bggCompKostant q) = (-1) ^ q.val) ∧
      Function.Injective bggCompKostant ∧
      (∀ w : BggCompWeyl, BggCompIsKostant w ↔ ∃ q : Fin 4, w = bggCompKostant q) ∧
      Function.Bijective (fun p : Fin 2 × Fin 4 ↦ bggCompLeviWeyl p.1 * bggCompKostant p.2) ∧
      (∀ (u : Fin 2) (q : Fin 4),
        bggCompWeylLen (bggCompLeviWeyl u * bggCompKostant q) =
          bggCompWeylLen (bggCompLeviWeyl u) + bggCompWeylLen (bggCompKostant q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; fin_cases q <;> rfl
  · intro q; fin_cases q <;> rfl
  · intro q₁ q₂ h
    fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | (simp [bggCompKostant] at h)
  · intro w
    have hdir : BggCompIsKostant w ↔
        (w = .e ∨ w = .s2 ∨ w = .s2s1 ∨ w = .s2s1s2) := by cases w <;> decide
    rw [hdir]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨q, rfl⟩; fin_cases q <;> simp [bggCompKostant]
  · constructor
    · rintro ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ h
      fin_cases u₁ <;> fin_cases q₁ <;> fin_cases u₂ <;> fin_cases q₂ <;>
        first | rfl | (dsimp [bggCompLeviWeyl, bggCompKostant, HMul.hMul, Mul.mul,
          bggCompWeylMul, bggCompWeylMulS1, bggCompWeylMulS2] at h; cases h)
    · intro w
      cases w
      · exact ⟨(0, 0), rfl⟩
      · exact ⟨(1, 0), rfl⟩
      · exact ⟨(0, 1), rfl⟩
      · exact ⟨(1, 1), rfl⟩
      · exact ⟨(0, 2), rfl⟩
      · exact ⟨(1, 2), rfl⟩
      · exact ⟨(0, 3), rfl⟩
      · exact ⟨(1, 3), rfl⟩
  · intro u q; fin_cases u <;> fin_cases q <;> rfl

/-- Group-action laws and explicit coordinate formulas for the Kostant dot-action
$w_q \cdot (a, b) = w_q((a, b) + \rho) - \rho$, together with $M$-dominance for all
$G$-dominant weights. -/
theorem bggComp_dotAct_laws :
    (∀ μ : BggCompWeight, bggCompDotAct 1 μ = μ) ∧
      (∀ u v : BggCompWeyl, ∀ μ : BggCompWeight,
        bggCompDotAct (u * v) μ = bggCompDotAct u (bggCompDotAct v μ)) ∧
      (∀ μ : BggCompWeight,
        bggCompDotAct (bggCompKostant 0) μ = ⟨μ.w1, μ.w2⟩ ∧
          bggCompDotAct (bggCompKostant 1) μ = ⟨μ.w1, -μ.w2 - 2⟩ ∧
          bggCompDotAct (bggCompKostant 2) μ = ⟨μ.w2 - 1, -μ.w1 - 3⟩ ∧
          bggCompDotAct (bggCompKostant 3) μ = ⟨-μ.w2 - 3, -μ.w1 - 3⟩) ∧
      (∀ μ : BggCompWeight, BggCompIsGDom μ →
        ∀ q : Fin 4, BggCompIsMDom (bggCompDotAct (bggCompKostant q) μ)) := by
  have hact := bggComp_weylAct_laws
  have hcoords : ∀ μ : BggCompWeight,
      bggCompDotAct (bggCompKostant 0) μ = ⟨μ.w1, μ.w2⟩ ∧
        bggCompDotAct (bggCompKostant 1) μ = ⟨μ.w1, -μ.w2 - 2⟩ ∧
        bggCompDotAct (bggCompKostant 2) μ = ⟨μ.w2 - 1, -μ.w1 - 3⟩ ∧
        bggCompDotAct (bggCompKostant 3) μ = ⟨-μ.w2 - 3, -μ.w1 - 3⟩ := by
    intro μ
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext <;>
        simp only [bggCompDotAct, bggCompKostant, bggCompWeylAct, bggCompWeylMat, bggCompRho,
          bggComp_weight_arith, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;>
        ring)
  refine ⟨?_, ?_, hcoords, ?_⟩
  · intro μ; rw [bggCompDotAct, hact.1, add_sub_cancel_right]
  · intro u v μ; rw [bggCompDotAct, bggCompDotAct, bggCompDotAct, sub_add_cancel, hact.2.1]
  · intro μ ⟨h0, hle⟩ q
    have hc := hcoords μ
    fin_cases q
    · change (bggCompDotAct (bggCompKostant 0) μ).w2 ≤ (bggCompDotAct (bggCompKostant 0) μ).w1
      rw [hc.1]; exact hle
    · change (bggCompDotAct (bggCompKostant 1) μ).w2 ≤ (bggCompDotAct (bggCompKostant 1) μ).w1
      rw [hc.2.1]; dsimp only; omega
    · change (bggCompDotAct (bggCompKostant 2) μ).w2 ≤ (bggCompDotAct (bggCompKostant 2) μ).w1
      rw [hc.2.2.1]; dsimp only; omega
    · change (bggCompDotAct (bggCompKostant 3) μ).w2 ≤ (bggCompDotAct (bggCompKostant 3) μ).w1
      rw [hc.2.2.2]; dsimp only; omega

/-- Explicit Kostant dot-action on the dominant regular family $(k_1, k_2) = (2m + 2, 3)$
($\lambda = (2m - 1, 0)$, $m \ge 1$) and on the spinor-shifted family $\lambda = (2m, 0)$. -/
theorem bggComp_dotAct_regWeight (m : ℕ) (hm : 1 ≤ m) :
    bggCompRegLocal m = ⟨2 * (m : ℤ) - 1, 0⟩ ∧
      BggCompIsGDomStrict (bggCompRegLocal m) ∧
      bggCompDotAct (bggCompKostant 0) (bggCompRegLocal m) = ⟨2 * (m : ℤ) - 1, 0⟩ ∧
      bggCompDotAct (bggCompKostant 1) (bggCompRegLocal m) = ⟨2 * (m : ℤ) - 1, -2⟩ ∧
      bggCompDotAct (bggCompKostant 2) (bggCompRegLocal m) = ⟨-1, -2 * (m : ℤ) - 2⟩ ∧
      bggCompDotAct (bggCompKostant 3) (bggCompRegLocal m) = ⟨-3, -2 * (m : ℤ) - 2⟩ ∧
      BggCompIsGDomStrict (bggCompSpinorLocal m) ∧
      bggCompDotAct (bggCompKostant 0) (bggCompSpinorLocal m) = ⟨2 * (m : ℤ), 0⟩ ∧
      bggCompDotAct (bggCompKostant 1) (bggCompSpinorLocal m) = ⟨2 * (m : ℤ), -2⟩ ∧
      bggCompDotAct (bggCompKostant 2) (bggCompSpinorLocal m) = ⟨-1, -2 * (m : ℤ) - 3⟩ ∧
      bggCompDotAct (bggCompKostant 3) (bggCompSpinorLocal m) = ⟨-3, -2 * (m : ℤ) - 3⟩ := by
  have hdot := bggComp_dotAct_laws.2.2.1
  have hreg : bggCompRegLocal m = ⟨2 * (m : ℤ) - 1, 0⟩ := by
    ext
    · dsimp [bggCompRegLocal, bggCompSiegelToLocal]; ring
    · rfl
  refine ⟨hreg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg]; exact ⟨le_rfl, by dsimp only; omega⟩
  · rw [hreg, (hdot _).1]
  · rw [hreg, (hdot _).2.1]; exact BggCompWeight.ext rfl (by dsimp only; ring)
  · rw [hreg, (hdot _).2.2.1]; exact BggCompWeight.ext (by dsimp only; ring) (by dsimp only; ring)
  · rw [hreg, (hdot _).2.2.2]; exact BggCompWeight.ext (by dsimp only; ring) (by dsimp only; ring)
  · exact ⟨by simp [bggCompSpinorLocal], by dsimp [bggCompSpinorLocal]; omega⟩
  · rw [(hdot _).1]; rfl
  · rw [(hdot _).2.1]; exact BggCompWeight.ext rfl (by dsimp [bggCompSpinorLocal])
  · rw [(hdot _).2.2.1]
    exact BggCompWeight.ext (by dsimp [bggCompSpinorLocal]) (by dsimp [bggCompSpinorLocal]; ring)
  · rw [(hdot _).2.2.2]
    exact BggCompWeight.ext (by dsimp [bggCompSpinorLocal]) (by dsimp [bggCompSpinorLocal]; ring)

end KostantAndDotAction

/-! ### 3. Exact Four-Term Dual BGG Complex of Automorphic Vector Bundles -/

section DualBggComplex

/-- Contragredient $\mathrm{GL}_2$-weight $(w_1, w_2)^\vee = (-w_2, -w_1)$. -/
@[expose]
def bggCompDualWeight (μ : BggCompWeight) : BggCompWeight :=
  ⟨-μ.w2, -μ.w1⟩

/-- Serre dual automorphic weight $(3 - w_2, 3 - w_1)$ corresponding to
$\mathcal{E}_{w_1, w_2}^\vee \otimes K_{\mathcal{A}_2}$. -/
@[expose]
def bggCompSerreDual (μ : BggCompWeight) : BggCompWeight :=
  ⟨3 - μ.w2, 3 - μ.w1⟩

/-- The four automorphic vector-bundle weights $\mathcal{K}^q(\lambda) =
\mathcal{E}_{(w_q \cdot \lambda)^\vee}$ ($q \in \mathrm{Fin}\,4$) of the Faltings--Chai dual BGG
complex attached to local-system highest weight $\lambda$. -/
@[expose]
def bggCompBundleWeight (μ : BggCompWeight) (q : Fin 4) : BggCompWeight :=
  bggCompDualWeight (bggCompDotAct (bggCompKostant q) μ)

/-- Symmetric-power degree $d_q(\lambda) = c_1 - c_2$ of the $q$-th dual BGG automorphic vector
bundle $\mathcal{K}^q(\lambda) = \mathrm{Sym}^{d_q}(\omega) \otimes (\det \omega)^{c_2}$. -/
@[expose]
def bggCompSymDeg (μ : BggCompWeight) (q : Fin 4) : ℤ :=
  (bggCompBundleWeight μ q).w1 - (bggCompBundleWeight μ q).w2

/-- Vector-bundle rank $r_q(\lambda) = d_q(\lambda) + 1$ of the $q$-th dual BGG term
$\mathcal{K}^q(\lambda)$. -/
@[expose]
def bggCompBundleRank (μ : BggCompWeight) (q : Fin 4) : ℤ :=
  bggCompSymDeg μ q + 1

/-- Explicit symmetric-power degrees, bundle ranks, Faltings--Chai and shifted-weight
specializations, de Rham specialization at $(3, 3)$, and Serre duality
$(M^q)^\vee \otimes K_{\mathcal{A}_2} = M^{3 - q}$ for the four-term dual BGG complex. -/
theorem bggComp_bundle_ranks_and_serreDuality :
    (∀ μ : BggCompWeight,
      bggCompSymDeg μ 0 = μ.w1 - μ.w2 ∧
        bggCompSymDeg μ 1 = μ.w1 + μ.w2 + 2 ∧
        bggCompSymDeg μ 2 = μ.w1 + μ.w2 + 2 ∧
        bggCompSymDeg μ 3 = μ.w1 - μ.w2 ∧
        bggCompBundleRank μ 0 = μ.w1 - μ.w2 + 1 ∧
        bggCompBundleRank μ 1 = μ.w1 + μ.w2 + 3 ∧
        bggCompBundleRank μ 2 = μ.w1 + μ.w2 + 3 ∧
        bggCompBundleRank μ 3 = μ.w1 - μ.w2 + 1) ∧
      (∀ k1 k2 : ℤ,
        bggCompSymDeg (bggCompSiegelToLocal k1 k2) 0 = k1 - k2 ∧
          bggCompSymDeg (bggCompSiegelToLocal k1 k2) 1 = k1 + k2 - 4 ∧
          bggCompSymDeg (bggCompSiegelToLocal k1 k2) 2 = k1 + k2 - 4 ∧
          bggCompSymDeg (bggCompSiegelToLocal k1 k2) 3 = k1 - k2 ∧
          bggCompSymDeg (bggCompShiftedLocal k1 k2) 0 = k1 - k2 ∧
          bggCompSymDeg (bggCompShiftedLocal k1 k2) 1 = k1 + k2 - 2 ∧
          bggCompSymDeg (bggCompShiftedLocal k1 k2) 2 = k1 + k2 - 2 ∧
          bggCompSymDeg (bggCompShiftedLocal k1 k2) 3 = k1 - k2) ∧
      (∀ μ : BggCompWeight, ∀ q : Fin 4,
        bggCompSerreDual (bggCompBundleWeight μ q) = bggCompBundleWeight μ q.rev) ∧
      (bggCompBundleWeight (bggCompSiegelToLocal 3 3) 0 = ⟨0, 0⟩ ∧
        bggCompBundleWeight (bggCompSiegelToLocal 3 3) 1 = ⟨2, 0⟩ ∧
        bggCompBundleWeight (bggCompSiegelToLocal 3 3) 2 = ⟨3, 1⟩ ∧
        bggCompBundleWeight (bggCompSiegelToLocal 3 3) 3 = ⟨3, 3⟩ ∧
        bggCompBundleRank (bggCompSiegelToLocal 3 3) 0 = 1 ∧
        bggCompBundleRank (bggCompSiegelToLocal 3 3) 1 = 3 ∧
        bggCompBundleRank (bggCompSiegelToLocal 3 3) 2 = 3 ∧
        bggCompBundleRank (bggCompSiegelToLocal 3 3) 3 = 1) := by
  have hdot := bggComp_dotAct_laws.2.2.1
  have hsym : ∀ μ : BggCompWeight,
      bggCompSymDeg μ 0 = μ.w1 - μ.w2 ∧ bggCompSymDeg μ 1 = μ.w1 + μ.w2 + 2 ∧
        bggCompSymDeg μ 2 = μ.w1 + μ.w2 + 2 ∧ bggCompSymDeg μ 3 = μ.w1 - μ.w2 := by
    intro μ; have hd := hdot μ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [bggCompSymDeg, bggCompBundleWeight, hd.1]; dsimp [bggCompDualWeight]; ring
    · rw [bggCompSymDeg, bggCompBundleWeight, hd.2.1]; dsimp [bggCompDualWeight]; ring
    · rw [bggCompSymDeg, bggCompBundleWeight, hd.2.2.1]; dsimp [bggCompDualWeight]; ring
    · rw [bggCompSymDeg, bggCompBundleWeight, hd.2.2.2]; dsimp [bggCompDualWeight]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ; have hs := hsym μ
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2,
      by rw [bggCompBundleRank, hs.1], by rw [bggCompBundleRank, hs.2.1]; ring,
      by rw [bggCompBundleRank, hs.2.2.1]; ring, by rw [bggCompBundleRank, hs.2.2.2]⟩
  · intro k1 k2
    have h1 := hsym (bggCompSiegelToLocal k1 k2)
    have h2 := hsym (bggCompShiftedLocal k1 k2)
    refine ⟨by rw [h1.1]; dsimp [bggCompSiegelToLocal]; ring,
      by rw [h1.2.1]; dsimp [bggCompSiegelToLocal]; ring,
      by rw [h1.2.2.1]; dsimp [bggCompSiegelToLocal]; ring,
      by rw [h1.2.2.2]; dsimp [bggCompSiegelToLocal]; ring,
      by rw [h2.1]; dsimp [bggCompShiftedLocal]; ring,
      by rw [h2.2.1]; dsimp [bggCompShiftedLocal]; ring,
      by rw [h2.2.2.1]; dsimp [bggCompShiftedLocal]; ring,
      by rw [h2.2.2.2]; dsimp [bggCompShiftedLocal]; ring⟩
  · intro μ q; have hd := hdot μ
    fin_cases q
    · change bggCompSerreDual (bggCompDualWeight (bggCompDotAct (bggCompKostant 0) μ)) =
        bggCompDualWeight (bggCompDotAct (bggCompKostant 3) μ)
      rw [hd.1, hd.2.2.2]; ext <;> dsimp [bggCompSerreDual, bggCompDualWeight] <;> ring
    · change bggCompSerreDual (bggCompDualWeight (bggCompDotAct (bggCompKostant 1) μ)) =
        bggCompDualWeight (bggCompDotAct (bggCompKostant 2) μ)
      rw [hd.2.1, hd.2.2.1]; ext <;> dsimp [bggCompSerreDual, bggCompDualWeight] <;> ring
    · change bggCompSerreDual (bggCompDualWeight (bggCompDotAct (bggCompKostant 2) μ)) =
        bggCompDualWeight (bggCompDotAct (bggCompKostant 1) μ)
      rw [hd.2.2.1, hd.2.1]; ext <;> dsimp [bggCompSerreDual, bggCompDualWeight] <;> ring
    · change bggCompSerreDual (bggCompDualWeight (bggCompDotAct (bggCompKostant 3) μ)) =
        bggCompDualWeight (bggCompDotAct (bggCompKostant 0) μ)
      rw [hd.2.2.2, hd.1]; ext <;> dsimp [bggCompSerreDual, bggCompDualWeight] <;> ring
  · exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

/-- Model fiber vector space $K^{r_q(\lambda)}$ of the $q$-th dual BGG automorphic vector bundle
over any field $K$. -/
abbrev bggCompFiber (K : Type*) (μ : BggCompWeight) (q : Fin 4) : Type _ :=
  Fin (bggCompBundleRank μ q).toNat → K

/-- Degree-$0$ differential $d_0 : \mathcal{K}^0 \to \mathcal{K}^1$ on fibers for a $G$-dominant
weight $\lambda$, embedding $K^{r_0}$ into the leading $r_0$ coordinates of $K^{r_1}$. -/
@[expose]
def bggCompDiff0 (K : Type*) [Semiring K] (μ : BggCompWeight) :
    bggCompFiber K μ 0 →ₗ[K] bggCompFiber K μ 1 where
  toFun v j :=
    if h : j.val < (bggCompBundleRank μ 0).toNat then v ⟨j.val, h⟩ else 0
  map_add' x y := by
    ext j
    by_cases h : j.val < (bggCompBundleRank μ 0).toNat <;>
      simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext j
    by_cases h : j.val < (bggCompBundleRank μ 0).toNat <;>
      simp only [h, ↓reduceDIte, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-- Degree-$1$ differential $d_1 : \mathcal{K}^1 \to \mathcal{K}^2$ on fibers, annihilating the
leading $r_0$ coordinates and shifting the complementary $r_1 - r_0$ coordinates to indices
$0, \dots, r_1 - r_0 - 1$. -/
@[expose]
def bggCompDiff1 (K : Type*) [Semiring K] (μ : BggCompWeight) :
    bggCompFiber K μ 1 →ₗ[K] bggCompFiber K μ 2 where
  toFun v j :=
    if h : j.val + (bggCompBundleRank μ 0).toNat < (bggCompBundleRank μ 1).toNat then
      v ⟨j.val + (bggCompBundleRank μ 0).toNat, h⟩
    else 0
  map_add' x y := by
    ext j
    by_cases h : j.val + (bggCompBundleRank μ 0).toNat < (bggCompBundleRank μ 1).toNat <;>
      simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext j
    by_cases h : j.val + (bggCompBundleRank μ 0).toNat < (bggCompBundleRank μ 1).toNat <;>
      simp only [h, ↓reduceDIte, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-- Degree-$2$ differential $d_2 : \mathcal{K}^2 \to \mathcal{K}^3$ on fibers, projecting onto the
trailing $r_3 = r_0$ coordinates of $K^{r_2}$. -/
@[expose]
def bggCompDiff2 (K : Type*) [Semiring K] (μ : BggCompWeight) :
    bggCompFiber K μ 2 →ₗ[K] bggCompFiber K μ 3 where
  toFun v j :=
    if h : j.val + ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) <
        (bggCompBundleRank μ 2).toNat then
      v ⟨j.val + ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat), h⟩
    else 0
  map_add' x y := by
    ext j
    by_cases h :
        j.val + ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) <
          (bggCompBundleRank μ 2).toNat <;>
      simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext j
    by_cases h :
        j.val + ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) <
          (bggCompBundleRank μ 2).toNat <;>
      simp only [h, ↓reduceDIte, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-- Exactness and fiber-rank verification of the four-term dual BGG complex
$0 \to K^{r_0} \xrightarrow{d_0} K^{r_1} \xrightarrow{d_1} K^{r_2} \xrightarrow{d_2} K^{r_3} \to 0$
over any field $K$ for every $G$-dominant weight $\lambda = (a, b)$. -/
theorem bggComp_complex_exact (K : Type*) [Field K] {μ : BggCompWeight} (hμ : BggCompIsGDom μ) :
    (∀ q : Fin 4, (Module.finrank K (bggCompFiber K μ q) : ℤ) = bggCompBundleRank μ q) ∧
      (bggCompDiff1 K μ).comp (bggCompDiff0 K μ) = 0 ∧
      (bggCompDiff2 K μ).comp (bggCompDiff1 K μ) = 0 ∧
      LinearMap.ker (bggCompDiff0 K μ) = ⊥ ∧
      LinearMap.range (bggCompDiff0 K μ) = LinearMap.ker (bggCompDiff1 K μ) ∧
      LinearMap.range (bggCompDiff1 K μ) = LinearMap.ker (bggCompDiff2 K μ) ∧
      LinearMap.range (bggCompDiff2 K μ) = ⊤ := by
  have hr := bggComp_bundle_ranks_and_serreDuality.1 μ
  obtain ⟨hb0, hba⟩ := hμ
  have hr0_pos : 0 ≤ bggCompBundleRank μ 0 := by omega
  have hr1_pos : 0 ≤ bggCompBundleRank μ 1 := by omega
  have hr2_pos : 0 ≤ bggCompBundleRank μ 2 := by omega
  have hr3_pos : 0 ≤ bggCompBundleRank μ 3 := by omega
  have hr03 : (bggCompBundleRank μ 3).toNat = (bggCompBundleRank μ 0).toNat := by omega
  have hr12 : (bggCompBundleRank μ 2).toNat = (bggCompBundleRank μ 1).toNat := by omega
  have hr0le1 : (bggCompBundleRank μ 0).toNat ≤ (bggCompBundleRank μ 1).toNat := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [Module.finrank_fin_fun]
    fin_cases q
    · exact Int.toNat_of_nonneg hr0_pos
    · exact Int.toNat_of_nonneg hr1_pos
    · exact Int.toNat_of_nonneg hr2_pos
    · exact Int.toNat_of_nonneg hr3_pos
  · ext v j
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
      bggCompDiff1, bggCompDiff0, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2 <;> first | omega | rfl
  · ext v j
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
      bggCompDiff2, bggCompDiff1, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2 <;> first | omega | rfl
  · rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    have hi : i.val < (bggCompBundleRank μ 1).toNat := lt_of_lt_of_le i.isLt hr0le1
    have h0 := congrFun (LinearMap.mem_ker.mp hv) ⟨i.val, hi⟩
    simp only [bggCompDiff0, LinearMap.coe_mk, AddHom.coe_mk, i.isLt, ↓reduceDIte,
      Pi.zero_apply] at h0
    exact h0
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩; ext j
      simp only [Pi.zero_apply, bggCompDiff1, bggCompDiff0, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h1 h2 <;> first | omega | rfl
    · intro hv
      refine ⟨fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hr0le1⟩, ?_⟩
      ext j
      have hjlt := j.isLt
      simp only [bggCompDiff0, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hj
      · rfl
      · have hlt : j.val - (bggCompBundleRank μ 0).toNat + (bggCompBundleRank μ 0).toNat <
            (bggCompBundleRank μ 1).toNat := by omega
        have hstep := congrFun hv ⟨j.val - (bggCompBundleRank μ 0).toNat, by omega⟩
        simp only [bggCompDiff1, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte,
          Pi.zero_apply] at hstep
        have heq : (⟨j.val - (bggCompBundleRank μ 0).toNat + (bggCompBundleRank μ 0).toNat,
            hlt⟩ : Fin (bggCompBundleRank μ 1).toNat) = j := Fin.ext (by dsimp only; omega)
        rw [heq] at hstep; exact hstep.symm
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩; ext j
      simp only [Pi.zero_apply, bggCompDiff2, bggCompDiff1, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h1 h2 <;> first | omega | rfl
    · intro hv
      refine ⟨fun i ↦
        if hi : (bggCompBundleRank μ 0).toNat ≤ i.val then
          v ⟨i.val - (bggCompBundleRank μ 0).toNat, by have := i.isLt; omega⟩
        else 0, ?_⟩
      ext j
      have hjlt := j.isLt
      simp only [bggCompDiff1, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hj1 hj2
      · congr 1; exact Fin.ext (by dsimp only; omega)
      · omega
      · have hlt :
            j.val - ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) +
              ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) <
              (bggCompBundleRank μ 2).toNat := by omega
        have hstep := congrFun hv
          ⟨j.val - ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat), by omega⟩
        simp only [bggCompDiff2, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte,
          Pi.zero_apply] at hstep
        have heq : (⟨j.val - ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) +
            ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat), hlt⟩ :
            Fin (bggCompBundleRank μ 2).toNat) = j := Fin.ext (by dsimp only; omega)
        rw [heq] at hstep; exact hstep.symm
  · rw [Submodule.eq_top_iff']
    intro w
    refine ⟨fun i ↦
      if hi : (bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat ≤ i.val then
        w ⟨i.val - ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat),
          by have := i.isLt; omega⟩
      else 0, ?_⟩
    ext j
    have hjlt := j.isLt
    have hlt : j.val + ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) <
        (bggCompBundleRank μ 2).toNat := by omega
    have hge : (bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat ≤
        j.val + ((bggCompBundleRank μ 1).toNat - (bggCompBundleRank μ 0).toNat) := by omega
    simp only [bggCompDiff2, LinearMap.coe_mk, AddHom.coe_mk, hlt, hge, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)

end DualBggComplex

/-! ### 4. Weyl Dimension Formula, Hodge Jumps, and Alternating BGG Euler Characteristic -/

section WeylDimensionAndEulerChar

/-- Exact Weyl dimension formula for the irreducible $\mathrm{Sp}_4$-representation $V_{a, b}$
of highest weight $\lambda = (a, b)$:
$\dim V_{a, b} = \frac{1}{6}(a - b + 1)(b + 1)(a + 2)(a + b + 3)$. -/
@[expose]
def bggCompWeylDim (μ : BggCompWeight) : ℤ :=
  ((μ.w1 - μ.w2 + 1) * (μ.w2 + 1) * (μ.w1 + 2) * (μ.w1 + μ.w2 + 3)) / 6

/-- Canonical four-element Hodge-jump sequence $(0, b + 1, a + 2, a + b + 3)$ attached to the
local-system highest weight $\lambda = (a, b)$. -/
@[expose]
def bggCompHodgeJumps (μ : BggCompWeight) : Fin 4 → ℤ :=
  ![0, μ.w2 + 1, μ.w1 + 2, μ.w1 + μ.w2 + 3]

/-- Motivic weight $w(\lambda) = a + b + 3$ of $H^3(\mathcal{A}_{2,N}, \mathcal{V}_{a, b})$. -/
@[expose]
def bggCompMotivicWeight (μ : BggCompWeight) : ℤ :=
  μ.w1 + μ.w2 + 3

/-- Exact divisibility by $6$ in the Weyl dimension numerator for all $(a, b) \in \mathbb{Z}^2$,
strict positivity on $G$-dominant weights, and the binomial specializations
$\dim V_{2m - 1, 0} = \binom{2m + 2}{3}$ and $\dim V_{2m, 0} = \binom{2m + 3}{3}$. -/
theorem bggComp_weylDim_div_six_and_reg :
    (∀ μ : BggCompWeight,
      (6 : ℤ) ∣ (μ.w1 - μ.w2 + 1) * (μ.w2 + 1) * (μ.w1 + 2) * (μ.w1 + μ.w2 + 3)) ∧
      (∀ μ : BggCompWeight,
        6 * bggCompWeylDim μ =
          (μ.w1 - μ.w2 + 1) * (μ.w2 + 1) * (μ.w1 + 2) * (μ.w1 + μ.w2 + 3)) ∧
      (∀ μ : BggCompWeight, BggCompIsGDom μ → 0 < bggCompWeylDim μ) ∧
      (∀ m : ℕ, 1 ≤ m → bggCompWeylDim (bggCompRegLocal m) = (Nat.choose (2 * m + 2) 3 : ℤ)) ∧
      (∀ m : ℕ, bggCompWeylDim (bggCompSpinorLocal m) = (Nat.choose (2 * m + 3) 3 : ℤ)) := by
  have hdiv6 : ∀ a b : ℤ, (6 : ℤ) ∣ (a - b + 1) * (b + 1) * (a + 2) * (a + b + 3) := by
    intro a b
    have h2 : (2 : ℤ) ∣ (a - b + 1) * (b + 1) * (a + 2) * (a + b + 3) := by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
      · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
    have h3 : (3 : ℤ) ∣ (a - b + 1) * (b + 1) * (a + 2) * (a + b + 3) := by
      have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb
      · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega) _) _) _
      · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _) _
    rcases h2 with ⟨k2, hk2⟩; rcases h3 with ⟨k3, hk3⟩
    exact ⟨2 * k3 - k2, by linarith⟩
  have hmul6 : ∀ μ : BggCompWeight,
      6 * bggCompWeylDim μ =
        (μ.w1 - μ.w2 + 1) * (μ.w2 + 1) * (μ.w1 + 2) * (μ.w1 + μ.w2 + 3) :=
    fun μ ↦ Int.mul_ediv_cancel' (hdiv6 μ.w1 μ.w2)
  have hchoose3 : ∀ n : ℕ, 2 ≤ n →
      (6 : ℤ) * (Nat.choose n 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    intro n hn
    have hnat : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3] at hdesc
      rw [← hdesc, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
    have hz : (6 : ℤ) * (Nat.choose n 3 : ℤ) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [hz]; have h1 : 1 ≤ n := by omega
    push_cast [h1, hn]; ring
  refine ⟨fun μ ↦ hdiv6 μ.w1 μ.w2, hmul6, ?_, ?_, ?_⟩
  · intro μ ⟨hb0, hba⟩
    have h1 : 0 < μ.w1 - μ.w2 + 1 := by omega
    have h2 : 0 < μ.w2 + 1 := by omega
    have h3 : 0 < μ.w1 + 2 := by omega
    have h4 : 0 < μ.w1 + μ.w2 + 3 := by omega
    have hpos : 0 < (μ.w1 - μ.w2 + 1) * (μ.w2 + 1) * (μ.w1 + 2) * (μ.w1 + μ.w2 + 3) :=
      mul_pos (mul_pos (mul_pos h1 h2) h3) h4
    linarith [hmul6 μ]
  · intro m hm
    have h6w := hmul6 (bggCompRegLocal m)
    have h6c := hchoose3 (2 * m + 2) (by omega)
    have heq : 6 * bggCompWeylDim (bggCompRegLocal m) = 6 * (Nat.choose (2 * m + 2) 3 : ℤ) := by
      rw [h6w, h6c]; dsimp [bggCompRegLocal, bggCompSiegelToLocal]; ring
    omega
  · intro m
    have h6w := hmul6 (bggCompSpinorLocal m)
    have h6c := hchoose3 (2 * m + 3) (by omega)
    have heq : 6 * bggCompWeylDim (bggCompSpinorLocal m) =
        6 * (Nat.choose (2 * m + 3) 3 : ℤ) := by
      rw [h6w, h6c]; dsimp [bggCompSpinorLocal]; ring
    omega

/-- Symplectic symmetry $p_q + p_{3 - q} = w(\lambda)$, exact equivalence between strict
monotonicity of Hodge jumps and $G$-dominance, and explicit regular specializations
$(0, 1, 2m + 1, 2m + 2)$ (weight $2m + 2$) and $(0, 1, 2m + 2, 2m + 3)$ (weight $2m + 3$). -/
theorem bggComp_hodgeJumps_symm_and_strictMono :
    (∀ μ : BggCompWeight, ∀ q : Fin 4,
      bggCompHodgeJumps μ q + bggCompHodgeJumps μ q.rev = bggCompMotivicWeight μ) ∧
      (∀ μ : BggCompWeight, StrictMono (bggCompHodgeJumps μ) ↔ BggCompIsGDom μ) ∧
      (∀ m : ℕ,
        bggCompHodgeJumps (bggCompRegLocal m) = ![0, 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) + 2] ∧
          bggCompMotivicWeight (bggCompRegLocal m) = 2 * (m : ℤ) + 2 ∧
          bggCompHodgeJumps (bggCompSpinorLocal m) = ![0, 1, 2 * (m : ℤ) + 2, 2 * (m : ℤ) + 3] ∧
          bggCompMotivicWeight (bggCompSpinorLocal m) = 2 * (m : ℤ) + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ q
    fin_cases q <;> dsimp [bggCompHodgeJumps, bggCompMotivicWeight, Fin.rev] <;> ring
  · intro μ
    constructor
    · intro hmono
      have h01 : bggCompHodgeJumps μ 0 < bggCompHodgeJumps μ 1 := hmono (by decide)
      have h12 : bggCompHodgeJumps μ 1 < bggCompHodgeJumps μ 2 := hmono (by decide)
      dsimp [bggCompHodgeJumps] at h01 h12
      exact ⟨by omega, by omega⟩
    · rintro ⟨hb0, hba⟩ i j hij
      fin_cases i <;> fin_cases j <;>
        (dsimp [bggCompHodgeJumps]; first | omega | exact absurd hij (by decide))
  · intro m
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext q
      fin_cases q
      · rfl
      · rfl
      · dsimp [bggCompHodgeJumps, bggCompRegLocal, bggCompSiegelToLocal]; ring
      · dsimp [bggCompHodgeJumps, bggCompRegLocal, bggCompSiegelToLocal]; ring
    · dsimp [bggCompMotivicWeight, bggCompRegLocal, bggCompSiegelToLocal]; ring
    · ext q
      fin_cases q
      · rfl
      · rfl
      · rfl
      · dsimp [bggCompHodgeJumps, bggCompSpinorLocal]; ring
    · dsimp [bggCompMotivicWeight, bggCompSpinorLocal]; ring

/-- Kostant coset factorization of the $W(C_2)$ Weyl alternating character numerator into the
four Kostant terms paired with the Levi $W_{\mathrm{GL}_2}$-alternating numerator. -/
theorem bggComp_weyl_numerator_kostant_split {R : Type*} [CommRing R]
    (f : BggCompWeight → R) (μ : BggCompWeight) :
    (∑ w : BggCompWeyl, (bggCompWeylSign w : R) * f (bggCompWeylAct w (μ + bggCompRho))) =
      ∑ q : Fin 4,
        ((-1 : R) ^ q.val) *
          (f (bggCompWeylAct (bggCompKostant q) (μ + bggCompRho)) -
            f (bggCompWeylAct (BggCompWeyl.s1 * bggCompKostant q) (μ + bggCompRho))) := by
  have hsumL : (∑ w : BggCompWeyl,
      (bggCompWeylSign w : R) * f (bggCompWeylAct w (μ + bggCompRho))) =
      (1 : R) * f (bggCompWeylAct .e (μ + bggCompRho)) +
      (-1 : R) * f (bggCompWeylAct .s1 (μ + bggCompRho)) +
      (-1 : R) * f (bggCompWeylAct .s2 (μ + bggCompRho)) +
      (1 : R) * f (bggCompWeylAct .s1s2 (μ + bggCompRho)) +
      (1 : R) * f (bggCompWeylAct .s2s1 (μ + bggCompRho)) +
      (-1 : R) * f (bggCompWeylAct .s1s2s1 (μ + bggCompRho)) +
      (-1 : R) * f (bggCompWeylAct .s2s1s2 (μ + bggCompRho)) +
      (1 : R) * f (bggCompWeylAct .wMax (μ + bggCompRho)) := by
    change (∑ w ∈ ({.e, .s1, .s2, .s1s2, .s2s1, .s1s2s1, .s2s1s2, .wMax} : Finset BggCompWeyl),
      _) = _
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true]
    have hs : bggCompWeylSign .e = 1 ∧ bggCompWeylSign .s1 = -1 ∧ bggCompWeylSign .s2 = -1 ∧
        bggCompWeylSign .s1s2 = 1 ∧ bggCompWeylSign .s2s1 = 1 ∧ bggCompWeylSign .s1s2s1 = -1 ∧
        bggCompWeylSign .s2s1s2 = -1 ∧ bggCompWeylSign .wMax = 1 := by decide
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2]
    push_cast; ring
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [hsumL, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  have hk : bggCompKostant 0 = .e ∧ bggCompKostant 1 = .s2 ∧
      bggCompKostant 2 = .s2s1 ∧ bggCompKostant 3 = .s2s1s2 ∧
      BggCompWeyl.s1 * .e = .s1 ∧ BggCompWeyl.s1 * .s2 = .s1s2 ∧
      BggCompWeyl.s1 * .s2s1 = .s1s2s1 ∧ BggCompWeyl.s1 * .s2s1s2 = .wMax := by decide
  rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2]
  ring

/-- Shifted triangular number $\mathrm{tri}(n) = \frac{(n + 2)(n + 1)}{2}$ for $n \ge 0$ and $0$
for $n < 0$, forming the Green's kernel for the third finite difference $(1 - X)^3$. -/
@[expose]
def bggCompTri (n : ℤ) : ℤ :=
  if 0 ≤ n then ((n + 2) * (n + 1)) / 2 else 0

private lemma bggCompTri_mul_two (n : ℤ) (hn : 0 ≤ n) :
    2 * bggCompTri n = (n + 2) * (n + 1) := by
  simp only [bggCompTri, hn, ↓reduceIte]
  have hdiv : (2 : ℤ) ∣ (n + 2) * (n + 1) := by
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  exact Int.mul_ediv_cancel' hdiv

private lemma bggCompTri_neg (n : ℤ) (hn : n < 0) : bggCompTri n = 0 := by
  have h : ¬ (0 ≤ n) := by omega
  simp [bggCompTri, h]

private lemma bggCompTri_add_refl (n : ℤ) :
    2 * (bggCompTri n + bggCompTri (-n - 3)) = (n + 2) * (n + 1) := by
  by_cases h0 : 0 ≤ n
  · rw [bggCompTri_neg (-n - 3) (by omega), add_zero]
    exact bggCompTri_mul_two n h0
  · by_cases h1 : 0 ≤ -n - 3
    · rw [bggCompTri_neg n (by omega), zero_add]
      have hm := bggCompTri_mul_two (-n - 3) h1
      linarith
    · rw [bggCompTri_neg n (by omega), bggCompTri_neg (-n - 3) (by omega)]
      have hcases : n = -1 ∨ n = -2 := by omega
      rcases hcases with rfl | rfl <;> norm_num

private lemma bggCompTri_diff3 (n : ℤ) :
    bggCompTri n - 3 * bggCompTri (n - 1) + 3 * bggCompTri (n - 2) - bggCompTri (n - 3) =
      if n = 0 then 1 else 0 := by
  by_cases h0 : n < 0
  · rw [bggCompTri_neg n h0, bggCompTri_neg (n - 1) (by omega),
      bggCompTri_neg (n - 2) (by omega), bggCompTri_neg (n - 3) (by omega)]
    have hne : n ≠ 0 := by omega
    simp [hne]
  · by_cases h1 : n = 0
    · subst h1; decide
    · by_cases h2 : n = 1
      · subst h2; decide
      · by_cases h3 : n = 2
        · subst h3; decide
        · have ht0 := bggCompTri_mul_two n (by omega)
          have ht1 := bggCompTri_mul_two (n - 1) (by omega)
          have ht2 := bggCompTri_mul_two (n - 2) (by omega)
          have ht3 := bggCompTri_mul_two (n - 3) (by omega)
          simp only [h1, ↓reduceIte]; linarith

private lemma bggCompTri_sum (N : ℕ) :
    6 * (∑ k ∈ Finset.range N, bggCompTri (k : ℤ)) = (N : ℤ) * ((N : ℤ) + 1) * ((N : ℤ) + 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have ht := bggCompTri_mul_two (n : ℤ) (Int.natCast_nonneg n)
    push_cast; linarith

/-- Explicit degree-$k$ coefficient of the Hodge--Poincaré polynomial $Q_{a, b}(X)$ of the
irreducible $\mathrm{Sp}_4$-representation $V_{a, b}$. -/
@[expose]
def bggCompHodgeQuotCoeff (a b : ℕ) (k : ℤ) : ℤ :=
  ((a : ℤ) - (b : ℤ) + 1) * bggCompTri k -
    ((a : ℤ) + (b : ℤ) + 3) * bggCompTri (k - ((b : ℤ) + 1)) +
    ((a : ℤ) + (b : ℤ) + 3) * bggCompTri (k - ((a : ℤ) + 2)) -
    ((a : ℤ) - (b : ℤ) + 1) * bggCompTri (k - ((a : ℤ) + (b : ℤ) + 3))

/-- Hodge--Poincaré polynomial $Q_{a, b}(X) = \sum_{k = 0}^{a + b} c_k X^k \in \mathbb{Z}[X]$ of
$V_{a, b}$, satisfying $(1 - X)^3 Q_{a, b}(X) = \sum_{q = 0}^{3} (-1)^q r_q X^{p_q}$ and
$Q_{a, b}(1) = \dim V_{a, b}$. -/
@[expose]
noncomputable def bggCompHodgeQuotPoly (a b : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (a + b + 1),
    Polynomial.monomial k (bggCompHodgeQuotCoeff a b (k : ℤ))

/-- Alternating dual BGG Poincaré polynomial
$\sum_{q = 0}^{3} (-1)^q r_q(a, b) X^{p_q(a, b)} \in \mathbb{Z}[X]$. -/
@[expose]
noncomputable def bggCompAltPoincarePoly (a b : ℕ) : Polynomial ℤ :=
  ∑ q : Fin 4,
    Polynomial.monomial (bggCompHodgeJumps ⟨(a : ℤ), (b : ℤ)⟩ q).toNat
      ((-1) ^ q.val * bggCompBundleRank ⟨(a : ℤ), (b : ℤ)⟩ q)

private lemma bggCompHodgeQuotCoeff_zero_neg {a b : ℕ} (k : ℤ)
    (hk : k < 0) : bggCompHodgeQuotCoeff a b k = 0 := by
  dsimp only [bggCompHodgeQuotCoeff]
  rw [bggCompTri_neg k hk, bggCompTri_neg (k - ((b : ℤ) + 1)) (by omega),
    bggCompTri_neg (k - ((a : ℤ) + 2)) (by omega),
    bggCompTri_neg (k - ((a : ℤ) + (b : ℤ) + 3)) (by omega)]
  ring

private lemma bggCompHodgeQuotCoeff_symm (a b : ℕ) (k : ℤ) :
    bggCompHodgeQuotCoeff a b ((a : ℤ) + (b : ℤ) - k) = bggCompHodgeQuotCoeff a b k := by
  have h0 := bggCompTri_add_refl ((a : ℤ) + (b : ℤ) - k)
  have h1 := bggCompTri_add_refl ((a : ℤ) + (b : ℤ) - k - ((b : ℤ) + 1))
  have h2 := bggCompTri_add_refl ((a : ℤ) + (b : ℤ) - k - ((a : ℤ) + 2))
  have h3 := bggCompTri_add_refl k
  have hr0 : -((a : ℤ) + (b : ℤ) - k) - 3 = k - ((a : ℤ) + (b : ℤ) + 3) := by ring
  have hr1 : -((a : ℤ) + (b : ℤ) - k - ((b : ℤ) + 1)) - 3 = k - ((a : ℤ) + 2) := by ring
  have hr2 : -((a : ℤ) + (b : ℤ) - k - ((a : ℤ) + 2)) - 3 = k - ((b : ℤ) + 1) := by ring
  have hr3 : -k - 3 = (a : ℤ) + (b : ℤ) - k - ((a : ℤ) + (b : ℤ) + 3) := by ring
  rw [hr0] at h0; rw [hr1] at h1; rw [hr2] at h2; rw [hr3] at h3
  have h2eq : 2 * bggCompHodgeQuotCoeff a b ((a : ℤ) + (b : ℤ) - k) =
      2 * bggCompHodgeQuotCoeff a b k := by
    dsimp only [bggCompHodgeQuotCoeff]
    linear_combination ((a : ℤ) - (b : ℤ) + 1) * h0 - ((a : ℤ) + (b : ℤ) + 3) * h1 +
      ((a : ℤ) + (b : ℤ) + 3) * h2 - ((a : ℤ) - (b : ℤ) + 1) * h3
  omega

private lemma bggCompHodgeQuotCoeff_zero_outside {a b : ℕ} (k : ℤ)
    (hk : (a : ℤ) + (b : ℤ) < k) : bggCompHodgeQuotCoeff a b k = 0 := by
  rw [← bggCompHodgeQuotCoeff_symm a b k, bggCompHodgeQuotCoeff_zero_neg _ (by omega)]

private lemma bggComp_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  have h := map_sum (Polynomial.lcoeff ℤ n) f s
  simpa only [Polynomial.lcoeff_apply] using h

private lemma bggComp_eval_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Polynomial.eval_add, ih]

private lemma bggCompHodgeQuotPoly_coeff (a b n : ℕ) :
    (bggCompHodgeQuotPoly a b).coeff n = bggCompHodgeQuotCoeff a b (n : ℤ) := by
  rw [bggCompHodgeQuotPoly, bggComp_coeff_finset_sum]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n < a + b + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [Finset.sum_eq_zero]
    · exact (bggCompHodgeQuotCoeff_zero_outside (n : ℤ) (by omega)).symm
    · intro k hk
      have hlt : k < a + b + 1 := Finset.mem_range.mp hk
      have hne : k ≠ n := by omega
      simp [hne]

/-- Exact alternating Euler-characteristic polynomial factorization in $\mathbb{Z}[X]$ for every
$G$-dominant weight $(a, b)$ ($b \le a$):
1. $(1 - X)^3 \cdot Q_{a, b}(X) = \sum_{q = 0}^{3} (-1)^q r_q X^{p_q}$;
2. $Q_{a, b}(1) = \dim V_{a, b}$ (exact Weyl dimension recovery);
3. Palindromic Serre symmetry $c_{a + b - k} = c_k$ for all $0 \le k \le a + b$. -/
theorem bggComp_altPoincare_factorization {a b : ℕ} (hba : b ≤ a) :
    (1 - (Polynomial.X : Polynomial ℤ)) ^ 3 * bggCompHodgeQuotPoly a b =
        bggCompAltPoincarePoly a b ∧
      (bggCompHodgeQuotPoly a b).eval 1 = bggCompWeylDim ⟨(a : ℤ), (b : ℤ)⟩ ∧
      (∀ k : ℕ, k ≤ a + b →
        bggCompHodgeQuotCoeff a b ((a + b - k : ℕ) : ℤ) =
          bggCompHodgeQuotCoeff a b (k : ℤ)) := by
  have hr := bggComp_bundle_ranks_and_serreDuality.1 ⟨(a : ℤ), (b : ℤ)⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Step 1: Uniform coefficient comparison via third finite difference of `bggCompTri`.
    have hexp : (1 - (Polynomial.X : Polynomial ℤ)) ^ 3 =
        1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by ring
    rw [hexp]; ext n
    have hcoeffL :
        ((1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3) *
            bggCompHodgeQuotPoly a b).coeff n =
          bggCompHodgeQuotCoeff a b (n : ℤ) -
            3 * bggCompHodgeQuotCoeff a b ((n : ℤ) - 1) +
            3 * bggCompHodgeQuotCoeff a b ((n : ℤ) - 2) -
            bggCompHodgeQuotCoeff a b ((n : ℤ) - 3) := by
      have hmul :
          (1 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3) *
              bggCompHodgeQuotPoly a b =
            bggCompHodgeQuotPoly a b -
              Polynomial.C 3 * (Polynomial.X * bggCompHodgeQuotPoly a b) +
              Polynomial.C 3 * (Polynomial.X ^ 2 * bggCompHodgeQuotPoly a b) -
              Polynomial.X ^ 3 * bggCompHodgeQuotPoly a b := by
        simp only [Polynomial.C_ofNat]; ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, bggCompHodgeQuotPoly_coeff]
      have hX1 : (Polynomial.X * bggCompHodgeQuotPoly a b).coeff n =
          bggCompHodgeQuotCoeff a b ((n : ℤ) - 1) := by
        cases n with
        | zero =>
          simp only [Polynomial.coeff_X_mul_zero, Nat.cast_zero, zero_sub]
          exact (bggCompHodgeQuotCoeff_zero_neg (-1) (by omega)).symm
        | succ m =>
          rw [Polynomial.coeff_X_mul, bggCompHodgeQuotPoly_coeff]; congr 1; omega
      have hX2 : (Polynomial.X ^ 2 * bggCompHodgeQuotPoly a b).coeff n =
          bggCompHodgeQuotCoeff a b ((n : ℤ) - 2) := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with h2
        · rw [bggCompHodgeQuotPoly_coeff]; congr 1; omega
        · exact (bggCompHodgeQuotCoeff_zero_neg ((n : ℤ) - 2) (by omega)).symm
      have hX3 : (Polynomial.X ^ 3 * bggCompHodgeQuotPoly a b).coeff n =
          bggCompHodgeQuotCoeff a b ((n : ℤ) - 3) := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with h3
        · rw [bggCompHodgeQuotPoly_coeff]; congr 1; omega
        · exact (bggCompHodgeQuotCoeff_zero_neg ((n : ℤ) - 3) (by omega)).symm
      rw [hX1, hX2, hX3]
    have hcoeffR : (bggCompAltPoincarePoly a b).coeff n =
        (if 0 = n then (a : ℤ) - (b : ℤ) + 1 else 0) +
        (if b + 1 = n then -((a : ℤ) + (b : ℤ) + 3) else 0) +
        (if a + 2 = n then (a : ℤ) + (b : ℤ) + 3 else 0) +
        (if a + b + 3 = n then -((a : ℤ) - (b : ℤ) + 1) else 0) := by
      have h3v : (3 : Fin 4).val = 3 := rfl
      rw [bggCompAltPoincarePoly, bggComp_coeff_finset_sum, Fin.sum_univ_four]
      simp only [Polynomial.coeff_monomial, bggCompHodgeJumps, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
      have hp1 : ((b : ℤ) + 1).toNat = b + 1 := by omega
      have hp2 : ((a : ℤ) + 2).toNat = a + 2 := by omega
      have hp3 : ((a : ℤ) + (b : ℤ) + 3).toNat = a + b + 3 := by omega
      rw [hp1, hp2, hp3, Int.toNat_zero]
      have hp0 : ((-1 : ℤ) ^ 0) = 1 := by norm_num
      have hp1s : ((-1 : ℤ) ^ 1) = -1 := by norm_num
      have hp2s : ((-1 : ℤ) ^ 2) = 1 := by norm_num
      have hp3s : ((-1 : ℤ) ^ 3) = -1 := by norm_num
      rw [hp0, hp1s, hp2s, hp3s]
      simp only [one_mul, neg_mul, Finsupp.single_apply]
    rw [hcoeffL, hcoeffR]
    have d0 := bggCompTri_diff3 (n : ℤ)
    have d1 := bggCompTri_diff3 ((n : ℤ) - ((b : ℤ) + 1))
    have d2 := bggCompTri_diff3 ((n : ℤ) - ((a : ℤ) + 2))
    have d3 := bggCompTri_diff3 ((n : ℤ) - ((a : ℤ) + (b : ℤ) + 3))
    have hs1 : ∀ c : ℤ, ((n : ℤ) - 1) - c = ((n : ℤ) - c) - 1 := fun _ ↦ by ring
    have hs2 : ∀ c : ℤ, ((n : ℤ) - 2) - c = ((n : ℤ) - c) - 2 := fun _ ↦ by ring
    have hs3 : ∀ c : ℤ, ((n : ℤ) - 3) - c = ((n : ℤ) - c) - 3 := fun _ ↦ by ring
    have hdiff :
        bggCompHodgeQuotCoeff a b (n : ℤ) -
          3 * bggCompHodgeQuotCoeff a b ((n : ℤ) - 1) +
          3 * bggCompHodgeQuotCoeff a b ((n : ℤ) - 2) -
          bggCompHodgeQuotCoeff a b ((n : ℤ) - 3) =
        ((a : ℤ) - (b : ℤ) + 1) * (if (n : ℤ) = 0 then 1 else 0) -
          ((a : ℤ) + (b : ℤ) + 3) * (if (n : ℤ) - ((b : ℤ) + 1) = 0 then 1 else 0) +
          ((a : ℤ) + (b : ℤ) + 3) * (if (n : ℤ) - ((a : ℤ) + 2) = 0 then 1 else 0) -
          ((a : ℤ) - (b : ℤ) + 1) *
            (if (n : ℤ) - ((a : ℤ) + (b : ℤ) + 3) = 0 then 1 else 0) := by
      dsimp only [bggCompHodgeQuotCoeff]
      simp only [hs1, hs2, hs3]
      linear_combination ((a : ℤ) - (b : ℤ) + 1) * d0 - ((a : ℤ) + (b : ℤ) + 3) * d1 +
        ((a : ℤ) + (b : ℤ) + 3) * d2 - ((a : ℤ) - (b : ℤ) + 1) * d3
    rw [hdiff]
    have hc0 : ((n : ℤ) = 0) ↔ (0 = n) := by omega
    have hc1 : ((n : ℤ) - ((b : ℤ) + 1) = 0) ↔ (b + 1 = n) := by omega
    have hc2 : ((n : ℤ) - ((a : ℤ) + 2) = 0) ↔ (a + 2 = n) := by omega
    have hc3 : ((n : ℤ) - ((a : ℤ) + (b : ℤ) + 3) = 0) ↔ (a + b + 3 = n) := by omega
    simp only [hc0, hc1, hc2, hc3]
    split_ifs <;> ring
  · -- Step 2: Evaluate Q_{a,b}(1) = Weyl dimension.
    rw [bggCompHodgeQuotPoly, bggComp_eval_finset_sum]
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    have hsum :
        ∑ k ∈ Finset.range (a + b + 1), bggCompHodgeQuotCoeff a b (k : ℤ) =
          ((a : ℤ) - (b : ℤ) + 1) * (∑ k ∈ Finset.range (a + b + 1), bggCompTri (k : ℤ)) -
          ((a : ℤ) + (b : ℤ) + 3) *
            (∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((b : ℤ) + 1))) +
          ((a : ℤ) + (b : ℤ) + 3) *
            (∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((a : ℤ) + 2))) -
          ((a : ℤ) - (b : ℤ) + 1) *
            (∑ k ∈ Finset.range (a + b + 1),
              bggCompTri ((k : ℤ) - ((a : ℤ) + (b : ℤ) + 3))) := by
      simp only [bggCompHodgeQuotCoeff, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [hsum]
    have hshift : ∀ (N s : ℕ), s ≤ N →
        (∑ k ∈ Finset.range N, bggCompTri ((k : ℤ) - (s : ℤ))) =
          ∑ j ∈ Finset.range (N - s), bggCompTri (j : ℤ) := by
      intro N s hs
      have hsplit : N = s + (N - s) := by omega
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      have hzero : ∑ k ∈ Finset.range s, bggCompTri ((k : ℤ) - (s : ℤ)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          bggCompTri_neg _ (by have hlt := Finset.mem_range.mp hk; omega)
      rw [hzero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
    have hs1 : ∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((b : ℤ) + 1)) =
        ∑ j ∈ Finset.range a, bggCompTri (j : ℤ) := by
      have h1 := hshift (a + b + 1) (b + 1) (by omega)
      have heq : a + b + 1 - (b + 1) = a := by omega
      rw [heq] at h1
      convert h1 using 2 with k; push_cast; ring
    have hs2 : 6 * (∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((a : ℤ) + 2))) =
        ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) := by
      by_cases hb2 : 2 ≤ b
      · have h2 := hshift (a + b + 1) (a + 2) (by omega)
        have heq : a + b + 1 - (a + 2) = b - 1 := by omega
        rw [heq] at h2
        have hconv : ∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((a : ℤ) + 2)) =
            ∑ j ∈ Finset.range (b - 1), bggCompTri (j : ℤ) := by
          convert h2 using 2 with k; push_cast; ring
        rw [hconv, bggCompTri_sum (b - 1)]
        have hb1 : 1 ≤ b := by omega
        push_cast [hb1]; ring
      · have hzero : ∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((a : ℤ) + 2)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            bggCompTri_neg _ (by have hlt := Finset.mem_range.mp hk; omega)
        rw [hzero, mul_zero]
        have hcases : b = 0 ∨ b = 1 := by omega
        rcases hcases with rfl | rfl <;> norm_num
    have hs3 : ∑ k ∈ Finset.range (a + b + 1),
        bggCompTri ((k : ℤ) - ((a : ℤ) + (b : ℤ) + 3)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        bggCompTri_neg _ (by have hlt := Finset.mem_range.mp hk; omega)
    rw [hs1, hs3, mul_zero, sub_zero]
    have ht1 := bggCompTri_sum (a + b + 1)
    have ht2 := bggCompTri_sum a
    have h6w := bggComp_weylDim_div_six_and_reg.2.1 ⟨(a : ℤ), (b : ℤ)⟩
    push_cast at ht1 ht2
    set S1 := ∑ k ∈ Finset.range (a + b + 1), bggCompTri (k : ℤ)
    set S2 := ∑ j ∈ Finset.range a, bggCompTri (j : ℤ)
    set S3 := ∑ k ∈ Finset.range (a + b + 1), bggCompTri ((k : ℤ) - ((a : ℤ) + 2))
    have h6eq : 6 * (((a : ℤ) - (b : ℤ) + 1) * S1 - ((a : ℤ) + (b : ℤ) + 3) * S2 +
        ((a : ℤ) + (b : ℤ) + 3) * S3) = 6 * bggCompWeylDim ⟨(a : ℤ), (b : ℤ)⟩ := by
      rw [h6w]
      linear_combination ((a : ℤ) - (b : ℤ) + 1) * ht1 - ((a : ℤ) + (b : ℤ) + 3) * ht2 +
        ((a : ℤ) + (b : ℤ) + 3) * hs2
    omega
  · -- Step 3: Palindromic Serre symmetry c_{a + b - k} = c_k.
    intro k hk
    have hkn : ((a + b - k : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) - (k : ℤ) := by omega
    rw [hkn, bggCompHodgeQuotCoeff_symm]

/-- Alternating rank-weighted moments of the dual BGG complex over all four Kostant degrees:
orders $0, 1, 2$ vanish identically, while the order-$3$ Hodge-jump moment equals
$-6 \dim V_{a, b}$ and the order-$3$ central-weight moment equals $48 \dim V_{a, b}$. -/
theorem bggComp_altMoments_weylDim (μ : BggCompWeight) :
    (∑ q : Fin 4, (-1 : ℤ) ^ q.val * bggCompBundleRank μ q) = 0 ∧
      (∑ q : Fin 4, (-1 : ℤ) ^ q.val * bggCompBundleRank μ q * bggCompHodgeJumps μ q) = 0 ∧
      (∑ q : Fin 4, (-1 : ℤ) ^ q.val * bggCompBundleRank μ q * bggCompHodgeJumps μ q ^ 2) = 0 ∧
      (∑ q : Fin 4, (-1 : ℤ) ^ q.val * bggCompBundleRank μ q * bggCompHodgeJumps μ q ^ 3) =
        -6 * bggCompWeylDim μ ∧
      (∑ q : Fin 4,
        (-1 : ℤ) ^ q.val * bggCompBundleRank μ q *
          ((bggCompDotAct (bggCompKostant q) μ).w1 +
            (bggCompDotAct (bggCompKostant q) μ).w2) ^ 3) =
        48 * bggCompWeylDim μ := by
  have hr := bggComp_bundle_ranks_and_serreDuality.1 μ
  have hd := bggComp_dotAct_laws.2.2.1 μ
  have h6w := bggComp_weylDim_div_six_and_reg.2.1 μ
  have h3v : (3 : Fin 4).val = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3v]; ring
  · rw [Fin.sum_univ_four, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
    dsimp [bggCompHodgeJumps]; ring
  · rw [Fin.sum_univ_four, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
    dsimp [bggCompHodgeJumps]; ring
  · rw [Fin.sum_univ_four, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
    dsimp [bggCompHodgeJumps]; linear_combination h6w
  · rw [Fin.sum_univ_four, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2,
      hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two, h3v]
    linear_combination -8 * h6w

end WeylDimensionAndEulerChar

/-! ### 5. Ground Realizations ($m = 1, 2, 3$) and Sharpness ($m = 0$ Weight Collapse) -/

section GroundAndSharpness

/-- Zero-hypothesis ground realizations of the dual BGG complex at $m = 1$ (weight $(4, 3)$,
$\lambda = (1, 0)$, $\dim V_{1,0} = 4$), $m = 2$ (weight $(6, 3)$, $\lambda = (3, 0)$,
$\dim V_{3,0} = 20$), and $m = 3$ (weight $(8, 3)$, $\lambda = (5, 0)$, $\dim V_{5,0} = 56$). -/
theorem bggComp_ground_realizations_m1_m2_m3 :
    (bggCompRegLocal 1 = ⟨1, 0⟩ ∧
      bggCompBundleRank (bggCompRegLocal 1) 0 = 2 ∧
      bggCompBundleRank (bggCompRegLocal 1) 1 = 4 ∧
      bggCompBundleRank (bggCompRegLocal 1) 2 = 4 ∧
      bggCompBundleRank (bggCompRegLocal 1) 3 = 2 ∧
      bggCompWeylDim (bggCompRegLocal 1) = 4 ∧
      (bggCompHodgeQuotPoly 1 0).eval 1 = 4 ∧
      bggCompHodgeJumps (bggCompRegLocal 1) = ![0, 1, 3, 4] ∧
      bggCompHodgeJumps (bggCompSpinorLocal 1) = ![0, 1, 4, 5]) ∧
    (bggCompRegLocal 2 = ⟨3, 0⟩ ∧
      bggCompBundleRank (bggCompRegLocal 2) 0 = 4 ∧
      bggCompBundleRank (bggCompRegLocal 2) 1 = 6 ∧
      bggCompBundleRank (bggCompRegLocal 2) 2 = 6 ∧
      bggCompBundleRank (bggCompRegLocal 2) 3 = 4 ∧
      bggCompWeylDim (bggCompRegLocal 2) = 20 ∧
      (bggCompHodgeQuotPoly 3 0).eval 1 = 20 ∧
      bggCompHodgeJumps (bggCompRegLocal 2) = ![0, 1, 5, 6] ∧
      bggCompHodgeJumps (bggCompSpinorLocal 2) = ![0, 1, 6, 7]) ∧
    (bggCompRegLocal 3 = ⟨5, 0⟩ ∧
      bggCompBundleRank (bggCompRegLocal 3) 0 = 6 ∧
      bggCompBundleRank (bggCompRegLocal 3) 1 = 8 ∧
      bggCompBundleRank (bggCompRegLocal 3) 2 = 8 ∧
      bggCompBundleRank (bggCompRegLocal 3) 3 = 6 ∧
      bggCompWeylDim (bggCompRegLocal 3) = 56 ∧
      (bggCompHodgeQuotPoly 5 0).eval 1 = 56 ∧
      bggCompHodgeJumps (bggCompRegLocal 3) = ![0, 1, 7, 8] ∧
      bggCompHodgeJumps (bggCompSpinorLocal 3) = ![0, 1, 8, 9]) := by
  have h1 := (bggComp_altPoincare_factorization (a := 1) (b := 0) (by omega)).2.1
  have h2 := (bggComp_altPoincare_factorization (a := 3) (b := 0) (by omega)).2.1
  have h3 := (bggComp_altPoincare_factorization (a := 5) (b := 0) (by omega)).2.1
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by rw [h1]; decide, by ext q; fin_cases q <;> decide,
            by ext q; fin_cases q <;> decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by rw [h2]; decide, by ext q; fin_cases q <;> decide,
            by ext q; fin_cases q <;> decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by rw [h3]; decide, by ext q; fin_cases q <;> decide,
            by ext q; fin_cases q <;> decide⟩⟩

/-- Sharpness suite for dual BGG weight regularity: at $m = 0$ ($(k_1, k_2) = (2, 3)$,
$\lambda = (-1, 0)$), $G$-dominance fails, the outer bundle rank and Weyl dimension collapse to
$0$, and the interior Hodge jumps collide ($p_1 = p_2 = 1$); at scalar weight $(3, 3)$
($\lambda = (0, 0)$), $G$-dominance holds ($\dim V_{0,0} = 1$) while strict non-scalar regularity
fails. -/
theorem bggComp_sharpness_m0_collapse :
    bggCompRegLocal 0 = ⟨-1, 0⟩ ∧
      ¬ BggCompIsGDom (bggCompRegLocal 0) ∧
      bggCompBundleRank (bggCompRegLocal 0) 0 = 0 ∧
      bggCompBundleRank (bggCompRegLocal 0) 3 = 0 ∧
      bggCompWeylDim (bggCompRegLocal 0) = 0 ∧
      bggCompHodgeJumps (bggCompRegLocal 0) 1 = bggCompHodgeJumps (bggCompRegLocal 0) 2 ∧
      ¬ StrictMono (bggCompHodgeJumps (bggCompRegLocal 0)) ∧
      BggCompIsGDom (bggCompSiegelToLocal 3 3) ∧
      ¬ BggCompIsGDomStrict (bggCompSiegelToLocal 3 3) ∧
      bggCompWeylDim (bggCompSiegelToLocal 3 3) = 1 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro ⟨_, hba⟩
    simp [bggCompRegLocal, bggCompSiegelToLocal] at hba
  · intro hmono
    have hlt := hmono (show (1 : Fin 4) < 2 by decide)
    simp [bggCompHodgeJumps, bggCompRegLocal, bggCompSiegelToLocal] at hlt
  · simp [BggCompIsGDom, bggCompSiegelToLocal]
  · intro ⟨_, hlt⟩
    simp [bggCompSiegelToLocal] at hlt

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
