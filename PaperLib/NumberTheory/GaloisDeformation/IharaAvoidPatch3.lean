module

public import PaperLib.NumberTheory.GaloisDeformation.UnipotLocalCompn
public import PaperLib.NumberTheory.ModularityLifting.Patching
public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.RingTheory.CohenMacaulay.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Ihara-Avoidance Simultaneous Dual Taylor–Wiles Patching Transfer

This module formalizes the algebraic core of Taylor's Ihara-avoidance simultaneous dual
Taylor–Wiles patching method for polarized unitary and general linear Galois deformations of rank
$n \ge 2$ (and specifically $n = 3$ for $\mathrm{U}(3)$), following R. Taylor (2008, *Publ. Math.
IHÉS* 108, 183–239, Section 4, Theorem 4.1) and J. Thorne (2012, *J. Inst. Math. Jussieu* 11,
855–920, Section 6, Theorem 6.8).

Rather than invoking an Ihara level-lowering lemma for $\mathrm{U}(3)$ (with Jordan partition
components $(3)$, $(2, 1)$, $(1, 1, 1)$), the method patches two problems simultaneously over the
diamond power-series ring $S_\infty = \mathcal{O}\llbracket y_0, \dots, y_{r-1}\rrbracket$:
1. The unipotent ring $R_{1, \infty}$ carrying $c \ge 2$ generic irreducible components
   $\mathcal{C}_0, \dots, \mathcal{C}_{c-1}$ and patched automorphic module $M_{1, \infty}$,
2. An auxiliary irreducible tamely ramified ring $R_{\chi, \infty}$ carrying patched automorphic
   module $M_{\chi, \infty}$ of generic multiplicity $\mu_\chi \ge 1$ from an automorphic tame lift,
3. Mod-$\varpi$ congruences identifying $M_{1, \infty} / \varpi M_{1, \infty} \cong M_{\chi, \infty}
   / \varpi M_{\chi, \infty}$ and matching the special-fiber cycles of $R_{1, \infty} / \varpi$ and
   $R_{\chi, \infty} / \varpi$ along every minimal prime $\overline{\mathfrak{p}}$.

## Main declarations

* `DiamondPatchFrame`, `locDefDim`, `framingDim`, `IsDimBalanced`, `IsBalancedFrame`,
  `patched_flat_of_isCohenMacaulay`, `patched_free_of_isCohenMacaulay`: local framed dimension
  $n^2$, variable balance $r + 1 = g + |S| n^2$, and miracle flatness / freeness over $S_\infty$.
* `CycleSpecChart`, `rowCycleSum`, `unipRingCycle`, `modSpecCycle`, `IsCycleBalanced`,
  `IsCompNondegen`, `IsMultBounded`, `IsLowerCascade`, `IsUpperCascade`: special-fiber cycle
  specialization matrices and unipotent-versus-tame cycle balance equations.
* `cycle_defect_sum_eq_zero`, `unipMult_eq_tameMult_of_rowCycleSum`,
  `pos_unipMult_of_pos_tameMult`, `unipMult_eq_tameMult_of_dichotomy`,
  `chart_unipMult_eq_compDeg_mul`, `ihara_avoid_support_transfer`: Taylor–Thorne component-matching
  transfer theorem forcing $\mu_1(j) = \mu_\chi$ (and $\mu_1(j) = d_j \mu_\chi$).
* `mulVec_injective_of_det_ne_zero`, `chart_unipMult_eq_of_det_ne_zero`,
  `chart_unipMult_eq_of_isLowerCascade`, `chart_unipMult_eq_of_isUpperCascade`,
  `unipMult_eq_tameMult_of_lowerTriangular`, `unipMult_eq_tameMult_of_upperTriangular`:
  triangular Jordan-filtration cascade transfer without assuming $\mu_1(j) \le \mu_\chi$.
* `annihilator_le_ker_of_compMap`, `annihilator_eq_bot_of_pos_mult`,
  `ihara_avoid_annihilator_eq_bot`, `ihara_avoid_ker_eq_nilradical`, `iharaHeckeEquiv`,
  `nonminimal_lift_factors_hecke`: full faithfulness on reduced $R_{1, \infty}$, descent to
  $R_1 / \sqrt{0} \cong \mathbb{T}_1$, and automorphy of non-minimal $\ell$-adic lifts.
* `kroneckerSpecMat`, `kroneckerChart`, `isCycleBalanced_kroneckerChart`,
  `isCompNondegen_kroneckerChart`, `isMultBounded_kroneckerChart`, `det_kroneckerChart_specMat`,
  `piSpecMatrix`, `piTameVec`, `sum_piSpecMatrix_eq_piTameVec`, `exists_one_le_piSpecMatrix`,
  `multiPlace_unipMult_eq_tameMult`: multi-place Kronecker and finite-product cycle propagation.
* `steinbergCompIdeal`, `naivePatch_annihilator_obstruction`, `ghostColChart`,
  `ghostColChart_vanish_mult`, `exists_zeroColumn_vanish_mult`, `rankDefChart`,
  `rankDefChart_vanish_mult`, `exists_posRankDef_nonuniform_mult`: hypothesis sharpness
  obstructions.
* `u3PairFrame`, `u4TripleFrame`, `u3KostkaChart`, `u3UpperChart`, `u3PairChart`: closed
  $\mathrm{U}(3)$ and $\mathrm{U}(4)$ ground realizations with exact determinants and support.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.IharaAvoidPatch3

/-! ### 1. Polarized Unitary Patching Dimension Balance and Power-Series Diamond Algebras -/

section DimensionBalance

/-- Local completed framed deformation relative dimension $d_{\mathrm{loc}}(n) = n^2$ at a split
Taylor–Wiles or Ihara place $v \in \Sigma$ for a polarized unitary group $\mathrm{U}(n)$. -/
def locDefDim (n : ℕ) : ℕ := n ^ 2

/-- Definitional unfolding of `locDefDim`. -/
@[scoped simp]
theorem locDefDim_apply (n : ℕ) : locDefDim n = n ^ 2 := rfl

/-- For rank $n = 3$ ($\mathrm{U}(3)$), the local framed deformation relative dimension is $9$. -/
theorem locDefDim_three : locDefDim 3 = 9 := by simp [locDefDim]

/-- For rank $n = 4$ ($\mathrm{U}(4)$), the local framed deformation relative dimension is $16$. -/
theorem locDefDim_four : locDefDim 4 = 16 := by simp [locDefDim]

/-- Whenever $1 \le n$, the local framed deformation dimension $d_{\mathrm{loc}}(n)$ is strictly
positive. -/
theorem locDefDim_pos {n : ℕ} (hn : 1 ≤ n) : 0 < locDefDim n := by
  rw [locDefDim_apply]
  exact Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

/-- For every rank $n \ge 2$, the local framed deformation dimension satisfies $4 \le n^2$. -/
theorem four_le_locDefDim {n : ℕ} (hn : 2 ≤ n) : 4 ≤ locDefDim n := by
  rw [locDefDim_apply]
  nlinarith

/-- Total local-plus-Taylor–Wiles framing generator count $g + |S| \cdot n^2$ before quotienting by
overall scalar centralizer $\mathbb{G}_m$. -/
def framingDim (g cardS n : ℕ) : ℕ := g + cardS * locDefDim n

/-- Definitional unfolding of `framingDim`. -/
@[scoped simp]
theorem framingDim_apply (g cardS n : ℕ) : framingDim g cardS n = g + cardS * locDefDim n := rfl

/-- Polarized unitary Taylor–Wiles patching dimension balance: rank $n \ge 2$, at least one
framing place $|S| \ge 1$, and diamond variable count $r$ satisfying $r + 1 = g + |S| \cdot n^2$. -/
def IsDimBalanced (r g cardS n : ℕ) : Prop :=
  2 ≤ n ∧ 1 ≤ cardS ∧ r + 1 = framingDim g cardS n

/-- Characterization of `IsDimBalanced` in terms of the guarded subtraction
$r = (g + |S| \cdot n^2) - 1$. -/
theorem isDimBalanced_iff_sub {r g cardS n : ℕ} (hn : 2 ≤ n) (hS : 1 ≤ cardS)
    (hpos : 1 ≤ g + cardS * locDefDim n) :
    IsDimBalanced r g cardS n ↔ r = (g + cardS * locDefDim n) - 1 := by
  unfold IsDimBalanced
  rw [framingDim_apply]
  constructor
  · rintro ⟨_, _, heq⟩
    omega
  · intro hr
    refine ⟨hn, hS, ?_⟩
    omega

/-- Under `IsDimBalanced r g cardS n`, the diamond power-series variable count satisfies $r \ge 3$
(and $r \ge 8$ when $n = 3$). -/
theorem three_le_of_isDimBalanced {r g cardS n : ℕ} (h : IsDimBalanced r g cardS n) :
    3 ≤ r := by
  rcases h with ⟨hn, hS, heq⟩
  have hloc : 4 ≤ locDefDim n := four_le_locDefDim hn
  have hmul : 4 ≤ cardS * locDefDim n := by nlinarith
  rw [framingDim_apply] at heq
  omega

/-- Numerical framing parameters of a polarized unitary Taylor–Wiles patching tower: rank $n$,
number of bad framing places $|\Sigma|$, number of Taylor–Wiles primes $g$ per level, power-series
diamond dimension $r$, and finite-level congruence exponent $N$ ($q_v \equiv 1 \pmod{\ell^N}$). -/
structure DiamondPatchFrame where
  /-- Unitary group rank $n$. -/
  rank : ℕ
  /-- Cardinality $|\Sigma|$ of the finite set of framing places. -/
  badPlaces : ℕ
  /-- Number $g$ of Taylor–Wiles primes at each patching level. -/
  twPrimes : ℕ
  /-- Number $r$ of formal power-series variables in $S_\infty$. -/
  diamondVars : ℕ
  /-- Congruence exponent $N$ for finite diamond quotients $(\mathbb{Z}/\ell^N\mathbb{Z})^g$. -/
  congExp : ℕ

/-- Extensionality for `DiamondPatchFrame`. -/
@[scoped ext]
theorem diamondPatchFrame_ext {F₁ F₂ : DiamondPatchFrame}
    (hrank : F₁.rank = F₂.rank) (hbad : F₁.badPlaces = F₂.badPlaces)
    (htw : F₁.twPrimes = F₂.twPrimes) (hvars : F₁.diamondVars = F₂.diamondVars)
    (hcong : F₁.congExp = F₂.congExp) : F₁ = F₂ := by
  cases F₁
  cases F₂
  simp only [DiamondPatchFrame.mk.injEq]
  exact ⟨hrank, hbad, htw, hvars, hcong⟩

/-- Total framing locus dimension $g + |\Sigma| \cdot n^2$ of a `DiamondPatchFrame`. -/
def frameLocusDim (F : DiamondPatchFrame) : ℕ := framingDim F.twPrimes F.badPlaces F.rank

/-- Total $\ell$-power exponent $N \cdot g$ of the finite Taylor–Wiles diamond group
$\Delta_{Q_N} \cong (\mathbb{Z}/\ell^N\mathbb{Z})^g$ attached to `F`. -/
def frameQuotExp (F : DiamondPatchFrame) : ℕ := F.congExp * F.twPrimes

/-- Unfolding of `frameLocusDim`. -/
@[scoped simp]
theorem frameLocusDim_apply (F : DiamondPatchFrame) :
    frameLocusDim F = F.twPrimes + F.badPlaces * locDefDim F.rank := rfl

/-- Unfolding of `frameQuotExp`. -/
@[scoped simp]
theorem frameQuotExp_apply (F : DiamondPatchFrame) :
    frameQuotExp F = F.congExp * F.twPrimes := rfl

/-- Well-formedness and polarized unitary dimension balance for a `DiamondPatchFrame`:
$n \ge 2$, $|\Sigma| \ge 1$, $N \ge 2$ with positive Taylor–Wiles prime count reflected in
$2 \le N \cdot g$, and $r + 1 = g + |\Sigma| \cdot n^2$. -/
def IsBalancedFrame (F : DiamondPatchFrame) : Prop :=
  2 ≤ F.rank ∧ 1 ≤ F.badPlaces ∧ 2 ≤ frameQuotExp F ∧ F.diamondVars + 1 = frameLocusDim F

/-- Every `IsBalancedFrame` induces `IsDimBalanced` on its numerical parameters. -/
theorem isDimBalanced_of_isBalancedFrame {F : DiamondPatchFrame} (hF : IsBalancedFrame F) :
    IsDimBalanced F.diamondVars F.twPrimes F.badPlaces F.rank :=
  ⟨hF.1, hF.2.1, hF.2.2.2⟩

/-- Every `IsBalancedFrame` has strictly positive Taylor–Wiles prime count $1 \le g$ and
congruence exponent $1 \le N$. -/
theorem pos_twPrimes_of_isBalancedFrame {F : DiamondPatchFrame} (hF : IsBalancedFrame F) :
    1 ≤ F.twPrimes ∧ 1 ≤ F.congExp := by
  rcases hF with ⟨_, _, hq, _⟩
  rw [frameQuotExp_apply] at hq
  have hne_tw : F.twPrimes ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    omega
  have hne_cg : F.congExp ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hq
    omega
  omega

/-- Over a residue field $k$, the special-fiber diamond algebra
$S_\infty / (\varpi) \cong k\llbracket y_0, \dots, y_{r-1} \rrbracket$ attached to a balanced
`DiamondPatchFrame` is a regular local ring of Krull dimension $r = \mathrm{diamondVars}(F)$
satisfying $\dim(S_\infty / (\varpi)) + 1 = g + |\Sigma| \cdot n^2$. -/
theorem diamond_specialFiber_krullDim (k : Type*) [Field k] {F : DiamondPatchFrame}
    (hF : IsBalancedFrame F) :
    IsRegularLocalRing (MvPowerSeries (Fin F.diamondVars) k) ∧
      ringKrullDim (MvPowerSeries (Fin F.diamondVars) k) = F.diamondVars ∧
      F.diamondVars + 1 = F.twPrimes + F.badPlaces * F.rank ^ 2 := by
  refine ⟨MvPowerSeries.isRegularLocalRing_of_field k (Fin F.diamondVars),
    MvPowerSeries.ringKrullDim_fin_of_field k F.diamondVars, ?_⟩
  have hbal := hF.2.2.2
  rwa [frameLocusDim_apply, locDefDim_apply] at hbal

/-- **Miracle flatness of Cohen–Macaulay patched algebras over $S_\infty$**: if $\mathcal{O}$ is a
regular local ring and a local Noetherian Cohen–Macaulay $S_\infty$-algebra $R_\infty$ over
$S_\infty = \mathcal{O}\llbracket y_0, \dots, y_{r-1} \rrbracket$ satisfies the fiber-dimension
formula $\dim R_\infty = \dim S_\infty + \dim(R_\infty / \mathfrak{m}_{S_\infty} R_\infty)$, then
$R_\infty$ is flat over $S_\infty$. -/
theorem patched_flat_of_isCohenMacaulay (O : Type*) [CommRing O] [IsRegularLocalRing O] (r : ℕ)
    (R_inf : Type*) [CommRing R_inf] [IsLocalRing R_inf] [IsNoetherianRing R_inf]
    [Algebra (MvPowerSeries (Fin r) O) R_inf]
    [IsLocalHom (algebraMap (MvPowerSeries (Fin r) O) R_inf)]
    (hCM : Module.IsCohenMacaulay R_inf R_inf)
    (hdim : ringKrullDim R_inf = ringKrullDim (MvPowerSeries (Fin r) O) +
      ringKrullDim (R_inf ⧸ Ideal.map (algebraMap (MvPowerSeries (Fin r) O) R_inf)
        (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O)))) :
    Module.Flat (MvPowerSeries (Fin r) O) R_inf := by
  have hreg : IsRegularLocalRing (MvPowerSeries (Fin r) O) :=
    MvPowerSeries.isRegularLocalRing_fin r O
  exact TauCeti.Algebra.flat_of_isCohenMacaulay hCM hdim

/-- **Auslander–Buchsbaum / miracle-flatness freeness over $S_\infty$**: under the hypotheses of
`patched_flat_of_isCohenMacaulay`, if $R_\infty$ is also finitely generated as an $S_\infty$-module,
then $R_\infty$ is a free $S_\infty$-module. -/
theorem patched_free_of_isCohenMacaulay (O : Type*) [CommRing O] [IsRegularLocalRing O] (r : ℕ)
    (R_inf : Type*) [CommRing R_inf] [IsLocalRing R_inf] [IsNoetherianRing R_inf]
    [Algebra (MvPowerSeries (Fin r) O) R_inf]
    [IsLocalHom (algebraMap (MvPowerSeries (Fin r) O) R_inf)]
    [Module.Finite (MvPowerSeries (Fin r) O) R_inf]
    (hCM : Module.IsCohenMacaulay R_inf R_inf)
    (hdim : ringKrullDim R_inf = ringKrullDim (MvPowerSeries (Fin r) O) +
      ringKrullDim (R_inf ⧸ Ideal.map (algebraMap (MvPowerSeries (Fin r) O) R_inf)
        (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O)))) :
    Module.Free (MvPowerSeries (Fin r) O) R_inf := by
  have hreg : IsRegularLocalRing (MvPowerSeries (Fin r) O) :=
    MvPowerSeries.isRegularLocalRing_fin r O
  have hflat : Module.Flat (MvPowerSeries (Fin r) O) R_inf :=
    patched_flat_of_isCohenMacaulay O r R_inf hCM hdim
  exact Module.free_of_flat_of_isLocalRing

/-- Every diamond coordinate $y_i$ belongs to the augmentation ideal $\mathfrak{a}_\infty$ of
$S_\infty = \mathcal{O}\llbracket y_0, \dots, y_{r-1} \rrbracket$, and the quotient
$S_\infty / \mathfrak{a}_\infty$ is $\mathcal{O}$-algebra isomorphic to $\mathcal{O}$. -/
theorem diamond_augIdeal_quotient (O : Type*) [CommRing O] (r : ℕ) :
    (∀ i : Fin r, (MvPowerSeries.X i : MvPowerSeries (Fin r) O) ∈ MvPowerSeries.augIdeal O r) ∧
      Nonempty ((MvPowerSeries (Fin r) O ⧸ MvPowerSeries.augIdeal O r) ≃ₐ[O] O) :=
  ⟨fun i ↦ MvPowerSeries.X_mem_augIdeal i, ⟨MvPowerSeries.quotientAugIdealAlgEquiv O r⟩⟩

end DimensionBalance

/-! ### 2. Special-Fiber Cycle Multiplicity Calculus on Irreducible Components -/

section CycleCalculus

/-- Unweighted row sum $\sum_{j : \mathrm{Fin}\,c} A_{\mathfrak{p}, j}$ of a special-fiber
specialization matrix $A$ along minimal special-fiber prime $\overline{\mathfrak{p}}$. -/
def rowCycleSum {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (p : Fin s) : ℕ := ∑ j : Fin c, A p j

/-- Weighted ring special-fiber cycle multiplicity $\sum_{j : \mathrm{Fin}\,c} A_{\mathfrak{p}, j}
d_j$ of $R_{1, \infty} / \varpi$ along $\overline{\mathfrak{p}}$, where $d_j$ is the generic
multiplicity of irreducible component $\mathcal{C}_j$. -/
def unipRingCycle {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (d : Fin c → ℕ) (p : Fin s) : ℕ :=
  ∑ j : Fin c, A p j * d j

/-- Module special-fiber cycle multiplicity $\sum_{j : \mathrm{Fin}\,c} A_{\mathfrak{p}, j}
\mu_1(j)$ of $M_{1, \infty} / \varpi M_{1, \infty}$ along $\overline{\mathfrak{p}}$. -/
def modSpecCycle {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (μ : Fin c → ℕ) (p : Fin s) : ℕ :=
  ∑ j : Fin c, A p j * μ j

/-- Unfolding of `rowCycleSum`. -/
@[scoped simp]
theorem rowCycleSum_apply {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (p : Fin s) :
    rowCycleSum A p = ∑ j : Fin c, A p j := rfl

/-- Unfolding of `unipRingCycle`. -/
@[scoped simp]
theorem unipRingCycle_apply {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (d : Fin c → ℕ) (p : Fin s) :
    unipRingCycle A d p = ∑ j : Fin c, A p j * d j := rfl

/-- Unfolding of `modSpecCycle`. -/
@[scoped simp]
theorem modSpecCycle_apply {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (μ : Fin c → ℕ) (p : Fin s) :
    modSpecCycle A μ p = ∑ j : Fin c, A p j * μ j := rfl

/-- For generically reduced $R_{1, \infty}$ ($d_j = 1$ for all $j$), `unipRingCycle` reduces to
`rowCycleSum`. -/
theorem unipRingCycle_ones {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (p : Fin s) :
    unipRingCycle A (fun _ ↦ 1) p = rowCycleSum A p := by simp [unipRingCycle, rowCycleSum]

/-- Special-fiber Hilbert–Samuel cycle specialization chart for simultaneous dual Taylor–Wiles
patching between a $c$-component unipotent ring $R_{1, \infty}$ and an irreducible tame ring
$R_{\chi, \infty}$ along $s$ minimal primes of the common special fiber. -/
structure CycleSpecChart (s c : ℕ) where
  /-- Non-negative specialization matrix $A_{\mathfrak{p}, j}$ of generic component $\mathcal{C}_j$
  along special-fiber minimal prime $\overline{\mathfrak{p}}$. -/
  specMat : Matrix (Fin s) (Fin c) ℕ
  /-- Generic intrinsic multiplicity / degree $d_j$ of component $\mathcal{C}_j$. -/
  compDeg : Fin c → ℕ
  /-- Special-fiber cycle multiplicity $b_{\mathfrak{p}}$ of $R_{\chi, \infty} / \varpi$. -/
  tameCycle : Fin s → ℕ
  /-- Generic automorphic multiplicity $\mu_1(j)$ of $M_{1, \infty}$ along $\mathcal{C}_j$. -/
  unipMult : Fin c → ℕ
  /-- Generic automorphic multiplicity $\mu_\chi$ of $M_{\chi, \infty}$ on $R_{\chi, \infty}$. -/
  tameMult : ℕ

/-- Extensionality for `CycleSpecChart`. -/
@[scoped ext]
theorem cycleSpecChart_ext {s c : ℕ} {C₁ C₂ : CycleSpecChart s c}
    (hA : C₁.specMat = C₂.specMat) (hd : C₁.compDeg = C₂.compDeg)
    (hb : C₁.tameCycle = C₂.tameCycle) (hμ₁ : C₁.unipMult = C₂.unipMult)
    (hμχ : C₁.tameMult = C₂.tameMult) : C₁ = C₂ := by
  cases C₁
  cases C₂
  simp only [CycleSpecChart.mk.injEq]
  exact ⟨hA, hd, hb, hμ₁, hμχ⟩

/-- Special-fiber ring cycle of $R_{1, \infty} / \varpi$ attached to a `CycleSpecChart`. -/
def chartRingCycle {s c : ℕ} (C : CycleSpecChart s c) (p : Fin s) : ℕ :=
  unipRingCycle C.specMat C.compDeg p

/-- Special-fiber module cycle of $M_{1, \infty} / \varpi M_{1, \infty}$ attached to a
`CycleSpecChart`. -/
def chartModCycle {s c : ℕ} (C : CycleSpecChart s c) (p : Fin s) : ℕ :=
  modSpecCycle C.specMat C.unipMult p

/-- Unfolding of `chartRingCycle`. -/
@[scoped simp]
theorem chartRingCycle_apply {s c : ℕ} (C : CycleSpecChart s c) (p : Fin s) :
    chartRingCycle C p = ∑ j : Fin c, C.specMat p j * C.compDeg j := rfl

/-- Unfolding of `chartModCycle`. -/
@[scoped simp]
theorem chartModCycle_apply {s c : ℕ} (C : CycleSpecChart s c) (p : Fin s) :
    chartModCycle C p = ∑ j : Fin c, C.specMat p j * C.unipMult j := rfl

/-- Simultaneous unipotent-versus-tame ring and module special-fiber cycle balance on a reducible
unipotent ring ($c \ge 2$ components) with positive generic component degrees $d_j \ge 1$:
$\sum_j A_{\mathfrak{p}, j} d_j = b_{\mathfrak{p}}$ and
$\sum_j A_{\mathfrak{p}, j} \mu_1(j) = b_{\mathfrak{p}} \mu_\chi$ for all $\mathfrak{p}$. -/
def IsCycleBalanced {s c : ℕ} (C : CycleSpecChart s c) : Prop :=
  2 ≤ c ∧ (∀ j : Fin c, 1 ≤ C.compDeg j) ∧
    (∀ p : Fin s, chartRingCycle C p = C.tameCycle p) ∧
    ∀ p : Fin s, chartModCycle C p = C.tameCycle p * C.tameMult

/-- Non-degeneracy of special-fiber reductions: every generic irreducible component $\mathcal{C}_j$
of $R_{1, \infty}$ specializes with multiplicity $A_{\mathfrak{p}, j} \ge 1$ to at least one
minimal prime $\overline{\mathfrak{p}}$ of the special fiber. -/
def IsCompNondegen {s c : ℕ} (C : CycleSpecChart s c) : Prop :=
  ∀ j : Fin c, ∃ p : Fin s, 1 ≤ C.specMat p j

/-- Generic Hecke / deformation multiplicity bound $\mu_1(j) \le d_j \cdot \mu_\chi$ on every
irreducible component $\mathcal{C}_j$ of $R_{1, \infty}$. -/
def IsMultBounded {s c : ℕ} (C : CycleSpecChart s c) : Prop :=
  ∀ j : Fin c, C.unipMult j ≤ C.compDeg j * C.tameMult

/-- Lower-triangular Jordan specialization cascade on $c$ matched minimal primes with strictly
positive diagonal multiplicities $A_{j, j} \ge 1$. -/
def IsLowerCascade {c : ℕ} (C : CycleSpecChart c c) : Prop :=
  C.specMat.IsLowerTriangular ∧ ∀ j : Fin c, 1 ≤ C.specMat j j

/-- Upper-triangular Jordan specialization cascade on $c$ matched minimal primes with strictly
positive diagonal multiplicities $A_{j, j} \ge 1$. -/
def IsUpperCascade {c : ℕ} (C : CycleSpecChart c c) : Prop :=
  C.specMat.IsUpperTriangular ∧ ∀ j : Fin c, 1 ≤ C.specMat j j

/-- Under `IsCycleBalanced C`, substituting $b_{\mathfrak{p}} = \sum_j A_{\mathfrak{p}, j} d_j$
identifies the unipotent module cycle directly with $\sum_j A_{\mathfrak{p}, j} d_j \mu_\chi$. -/
theorem chartModCycle_eq_sum_compDeg_mul {s c : ℕ} {C : CycleSpecChart s c}
    (hbal : IsCycleBalanced C) (p : Fin s) :
    chartModCycle C p = ∑ j : Fin c, C.specMat p j * (C.compDeg j * C.tameMult) := by
  rcases hbal with ⟨_, _, hring, hmod⟩
  rw [hmod p, ← hring p, chartRingCycle_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end CycleCalculus

/-! ### 3. Taylor's Ihara-Avoidance Component-Matching Transfer Theorem -/

section TransferTheorem

/-- **Unweighted special-fiber integer defect vanishing**: if
$\sum_j A_{\mathfrak{p}, j} = b_{\mathfrak{p}}$ and
$\sum_j A_{\mathfrak{p}, j} \mu_1(j) = b_{\mathfrak{p}} \mu_\chi$, then
$\sum_j A_{\mathfrak{p}, j} (\mu_\chi - \mu_1(j)) = 0$ in $\mathbb{Z}$ at every special-fiber
minimal prime $\overline{\mathfrak{p}}$. -/
theorem cycle_defect_sum_eq_zero {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ) (b : Fin s → ℕ)
    (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hring : ∀ p : Fin s, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin s, modSpecCycle A μ₁ p = b p * μχ) (p : Fin s) :
    ∑ j : Fin c, (A p j : ℤ) * ((μχ : ℤ) - (μ₁ j : ℤ)) = 0 := by
  have hr_int : (∑ j : Fin c, (A p j : ℤ)) = (b p : ℤ) := by
    exact_mod_cast hring p
  have hm_int : (∑ j : Fin c, (A p j : ℤ) * (μ₁ j : ℤ)) = (b p : ℤ) * (μχ : ℤ) := by
    exact_mod_cast hmod p
  have hsub :
      (∑ j : Fin c, (A p j : ℤ) * ((μχ : ℤ) - (μ₁ j : ℤ))) =
        (∑ j : Fin c, (A p j : ℤ)) * (μχ : ℤ) - ∑ j : Fin c, (A p j : ℤ) * (μ₁ j : ℤ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub, hr_int, hm_int, sub_self]

/-- **Taylor's Ihara-avoidance unweighted component-matching theorem** (Taylor 2008, Thm. 4.1 and
Thorne 2012, Thm. 6.8): under $\sum_j A_{\mathfrak{p}, j} = b_{\mathfrak{p}}$,
$\sum_j A_{\mathfrak{p}, j} \mu_1(j) = b_{\mathfrak{p}} \mu_\chi$, component special-fiber
non-degeneracy ($\forall j, \exists \mathfrak{p}, 1 \le A_{\mathfrak{p}, j}$), and
$\mu_1(j) \le \mu_\chi$, every irreducible component $j$ satisfies $\mu_1(j) = \mu_\chi$. -/
theorem unipMult_eq_tameMult_of_rowCycleSum {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ)
    (b : Fin s → ℕ) (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hring : ∀ p : Fin s, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin s, modSpecCycle A μ₁ p = b p * μχ)
    (hnondeg : ∀ j : Fin c, ∃ p : Fin s, 1 ≤ A p j)
    (hbdd : ∀ j : Fin c, μ₁ j ≤ μχ) :
    ∀ j : Fin c, μ₁ j = μχ := by
  intro j
  obtain ⟨p, hp⟩ := hnondeg j
  have hsum :
      (∑ k : Fin c, A p k * (μχ - μ₁ k)) + modSpecCycle A μ₁ p = rowCycleSum A p * μχ := by
    rw [modSpecCycle_apply, rowCycleSum_apply, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Nat.mul_add, Nat.sub_add_cancel (hbdd k)]
  rw [hring p, hmod p] at hsum
  have hzero : (∑ k : Fin c, A p k * (μχ - μ₁ k)) = 0 := by omega
  have hterm := (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j)
  have hle := hbdd j
  rcases mul_eq_zero.mp hterm with hA0 | hsub0
  · omega
  · omega

/-- **Full unweighted automorphic support transfer**: under the hypotheses of
`unipMult_eq_tameMult_of_rowCycleSum`, if the auxiliary irreducible tame patched module is
nontrivial ($1 \le \mu_\chi$), then every irreducible component $j$ of $R_{1, \infty}$ has strictly
positive automorphic multiplicity $1 \le \mu_1(j)$. -/
theorem pos_unipMult_of_pos_tameMult {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ)
    (b : Fin s → ℕ) (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hring : ∀ p : Fin s, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin s, modSpecCycle A μ₁ p = b p * μχ)
    (hnondeg : ∀ j : Fin c, ∃ p : Fin s, 1 ≤ A p j)
    (hbdd : ∀ j : Fin c, μ₁ j ≤ μχ) (hpos : 1 ≤ μχ) :
    ∀ j : Fin c, 1 ≤ μ₁ j := by
  intro j
  rw [unipMult_eq_tameMult_of_rowCycleSum A b μ₁ μχ hring hmod hnondeg hbdd j]
  exact hpos

/-- **Generic Hecke dichotomy corollary**: when generic Hecke semisimplicity / multiplicity one
constrains each component multiplicity to $\mu_1(j) \in \{0, \mu_\chi\}$, special-fiber cycle
matching and component non-degeneracy force $\mu_1(j) = \mu_\chi$ on every component. -/
theorem unipMult_eq_tameMult_of_dichotomy {s c : ℕ} (A : Matrix (Fin s) (Fin c) ℕ)
    (b : Fin s → ℕ) (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hring : ∀ p : Fin s, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin s, modSpecCycle A μ₁ p = b p * μχ)
    (hnondeg : ∀ j : Fin c, ∃ p : Fin s, 1 ≤ A p j)
    (hdich : ∀ j : Fin c, μ₁ j = 0 ∨ μ₁ j = μχ) :
    ∀ j : Fin c, μ₁ j = μχ := by
  refine unipMult_eq_tameMult_of_rowCycleSum A b μ₁ μχ hring hmod hnondeg fun j ↦ ?_
  rcases hdich j with h0 | heq
  · omega
  · omega

/-- **Weighted defect vanishing on `CycleSpecChart`**: under `IsCycleBalanced C` and
`IsMultBounded C`, $\sum_j A_{\mathfrak{p}, j} (d_j \mu_\chi - \mu_1(j)) = 0$ for every
$\mathfrak{p}$. -/
theorem chart_defect_sum_eq_zero {s c : ℕ} {C : CycleSpecChart s c}
    (hbal : IsCycleBalanced C) (hbdd : IsMultBounded C) (p : Fin s) :
    ∑ j : Fin c, C.specMat p j * (C.compDeg j * C.tameMult - C.unipMult j) = 0 := by
  have hpoint : ∀ j : Fin c,
      C.specMat p j * (C.compDeg j * C.tameMult - C.unipMult j) +
        C.specMat p j * C.unipMult j =
      C.specMat p j * (C.compDeg j * C.tameMult) := by
    intro j
    rw [← Nat.mul_add, Nat.sub_add_cancel (hbdd j)]
  have hsum :
      (∑ j : Fin c, C.specMat p j * (C.compDeg j * C.tameMult - C.unipMult j)) +
        chartModCycle C p =
      ∑ j : Fin c, C.specMat p j * (C.compDeg j * C.tameMult) := by
    rw [chartModCycle_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpoint j
  rw [chartModCycle_eq_sum_compDeg_mul hbal p] at hsum
  omega

/-- **Weighted Taylor–Thorne component-matching theorem**: for any `CycleSpecChart` satisfying
`IsCycleBalanced`, `IsCompNondegen`, and `IsMultBounded`, every irreducible component $j$ of
$R_{1, \infty}$ satisfies $\mu_1(j) = d_j \cdot \mu_\chi$. -/
theorem chart_unipMult_eq_compDeg_mul {s c : ℕ} {C : CycleSpecChart s c}
    (hbal : IsCycleBalanced C) (hnondeg : IsCompNondegen C) (hbdd : IsMultBounded C) :
    ∀ j : Fin c, C.unipMult j = C.compDeg j * C.tameMult := by
  intro j
  obtain ⟨p, hp⟩ := hnondeg j
  have hzero := chart_defect_sum_eq_zero hbal hbdd p
  have hterm : C.specMat p j * (C.compDeg j * C.tameMult - C.unipMult j) = 0 :=
    (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j)
  have hsub : C.compDeg j * C.tameMult - C.unipMult j = 0 := by
    rcases mul_eq_zero.mp hterm with hA0 | hsub0
    · omega
    · exact hsub0
  have hle := hbdd j
  omega

/-- **Weighted full support transfer across all irreducible components**: if `C` satisfies
`IsCycleBalanced`, `IsCompNondegen`, and `IsMultBounded` with $1 \le \mu_\chi$, then every
component $j \in \mathrm{Fin}\,c$ satisfies $\mu_1(j) = d_j \mu_\chi$ and $1 \le \mu_1(j)$. -/
theorem ihara_avoid_support_transfer {s c : ℕ} {C : CycleSpecChart s c}
    (hbal : IsCycleBalanced C) (hnondeg : IsCompNondegen C) (hbdd : IsMultBounded C)
    (htame : 1 ≤ C.tameMult) :
    (∀ j : Fin c, C.unipMult j = C.compDeg j * C.tameMult) ∧
      (∀ j : Fin c, 1 ≤ C.unipMult j) := by
  have heq := chart_unipMult_eq_compDeg_mul hbal hnondeg hbdd
  refine ⟨heq, fun j ↦ ?_⟩
  rw [heq j]
  exact Nat.mul_pos (hbal.2.1 j) htame

end TransferTheorem

/-! ### 4. Triangular Jordan-Filtration Cascade Without Multiplicity Upper Bounds -/

section TriangularCascade

/-- Over any commutative integral domain $R$, a square matrix $M$ with $\det M \neq 0$ acts
injectively on column vectors via `Matrix.mulVec` (proved via adjugate cancellation). -/
theorem mulVec_injective_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [IsDomain R] {M : Matrix n n R} (hdet : M.det ≠ 0) :
    Function.Injective M.mulVec := by
  intro u v huv
  have hadj : (M.adjugate * M).mulVec u = (M.adjugate * M).mulVec v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  ext j
  have hj : M.det * u j = M.det * v j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj j
  exact mul_left_cancel₀ hdet hj

/-- Private helper translating `IsCycleBalanced` on a square `CycleSpecChart` into an integer
`Matrix.mulVec` identity. -/
private theorem int_mulVec_eq_of_isCycleBalanced {c : ℕ} {C : CycleSpecChart c c}
    (hbal : IsCycleBalanced C) :
    (C.specMat.map (Nat.cast : ℕ → ℤ)).mulVec (fun j ↦ (C.unipMult j : ℤ)) =
      (C.specMat.map (Nat.cast : ℕ → ℤ)).mulVec
        (fun j ↦ ((C.compDeg j * C.tameMult : ℕ) : ℤ)) := by
  ext p
  have hp := chartModCycle_eq_sum_compDeg_mul hbal p
  rw [chartModCycle_apply] at hp
  have hp_int :
      ((∑ j : Fin c, C.specMat p j * C.unipMult j : ℕ) : ℤ) =
        ((∑ j : Fin c, C.specMat p j * (C.compDeg j * C.tameMult) : ℕ) : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) hp
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hp_int

/-- **Non-singular specialization uniqueness without upper bounds**: if a square `CycleSpecChart`
satisfies `IsCycleBalanced` and its integer specialization matrix has nonzero determinant, then
$\mu_1(j) = d_j \mu_\chi$ holds unconditionally without assuming `IsMultBounded`. -/
theorem chart_unipMult_eq_of_det_ne_zero {c : ℕ} {C : CycleSpecChart c c}
    (hbal : IsCycleBalanced C)
    (hdet : (C.specMat.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    ∀ j : Fin c, C.unipMult j = C.compDeg j * C.tameMult := by
  have hvec := mulVec_injective_of_det_ne_zero hdet (int_mulVec_eq_of_isCycleBalanced hbal)
  intro j
  exact Nat.cast_inj.mp (congrFun hvec j)

/-- Any `IsLowerCascade` chart has strictly positive integer determinant
$1 \le \det(A) = \prod_j A_{j, j}$ and satisfies `IsCompNondegen`. -/
theorem det_pos_and_nondegen_of_isLowerCascade {c : ℕ} {C : CycleSpecChart c c}
    (hlow : IsLowerCascade C) :
    (C.specMat.map (Nat.cast : ℕ → ℤ)).det = ∏ j : Fin c, (C.specMat j j : ℤ) ∧
      1 ≤ (C.specMat.map (Nat.cast : ℕ → ℤ)).det ∧ IsCompNondegen C := by
  rcases hlow with ⟨htri, hdiag⟩
  have htri_int : (C.specMat.map (Nat.cast : ℕ → ℤ)).IsLowerTriangular := by
    intro i j hij
    simp [Matrix.map_apply, htri hij]
  have hdet_eq : (C.specMat.map (Nat.cast : ℕ → ℤ)).det = ∏ j : Fin c, (C.specMat j j : ℤ) := by
    rw [Matrix.det_of_isLowerTriangular _ htri_int]
    simp [Matrix.map_apply]
  have hpos_nat : 1 ≤ ∏ j : Fin c, C.specMat j j := Finset.one_le_prod fun j _ ↦ hdiag j
  have hpos_prod : (1 : ℤ) ≤ ∏ j : Fin c, (C.specMat j j : ℤ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hpos_nat
  refine ⟨hdet_eq, hdet_eq ▸ hpos_prod, fun j ↦ ⟨j, hdiag j⟩⟩

/-- Any `IsUpperCascade` chart has strictly positive integer determinant
$1 \le \det(A) = \prod_j A_{j, j}$ and satisfies `IsCompNondegen`. -/
theorem det_pos_and_nondegen_of_isUpperCascade {c : ℕ} {C : CycleSpecChart c c}
    (hupp : IsUpperCascade C) :
    (C.specMat.map (Nat.cast : ℕ → ℤ)).det = ∏ j : Fin c, (C.specMat j j : ℤ) ∧
      1 ≤ (C.specMat.map (Nat.cast : ℕ → ℤ)).det ∧ IsCompNondegen C := by
  rcases hupp with ⟨htri, hdiag⟩
  have htri_int : (C.specMat.map (Nat.cast : ℕ → ℤ)).IsUpperTriangular := by
    intro i j hij
    simp [Matrix.map_apply, htri hij]
  have hdet_eq : (C.specMat.map (Nat.cast : ℕ → ℤ)).det = ∏ j : Fin c, (C.specMat j j : ℤ) := by
    rw [Matrix.det_of_isUpperTriangular htri_int]
    simp [Matrix.map_apply]
  have hpos_nat : 1 ≤ ∏ j : Fin c, C.specMat j j := Finset.one_le_prod fun j _ ↦ hdiag j
  have hpos_prod : (1 : ℤ) ≤ ∏ j : Fin c, (C.specMat j j : ℤ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hpos_nat
  refine ⟨hdet_eq, hdet_eq ▸ hpos_prod, fun j ↦ ⟨j, hdiag j⟩⟩

/-- **Lower-triangular Jordan cascade transfer theorem**: if `C` satisfies `IsCycleBalanced` and
`IsLowerCascade`, then $\mu_1(j) = d_j \mu_\chi$ holds for all $j$ without assuming
`IsMultBounded`. -/
theorem chart_unipMult_eq_of_isLowerCascade {c : ℕ} {C : CycleSpecChart c c}
    (hbal : IsCycleBalanced C) (hlow : IsLowerCascade C) :
    ∀ j : Fin c, C.unipMult j = C.compDeg j * C.tameMult := by
  have hdet_pos := (det_pos_and_nondegen_of_isLowerCascade hlow).2.1
  refine chart_unipMult_eq_of_det_ne_zero hbal ?_
  linarith

/-- **Upper-triangular Jordan cascade transfer theorem**: if `C` satisfies `IsCycleBalanced` and
`IsUpperCascade`, then $\mu_1(j) = d_j \mu_\chi$ holds for all $j$ without assuming
`IsMultBounded`. -/
theorem chart_unipMult_eq_of_isUpperCascade {c : ℕ} {C : CycleSpecChart c c}
    (hbal : IsCycleBalanced C) (hupp : IsUpperCascade C) :
    ∀ j : Fin c, C.unipMult j = C.compDeg j * C.tameMult := by
  have hdet_pos := (det_pos_and_nondegen_of_isUpperCascade hupp).2.1
  refine chart_unipMult_eq_of_det_ne_zero hbal ?_
  linarith

/-- Unweighted lower-triangular cascade transfer theorem forcing $\mu_1(j) = \mu_\chi$ without any
upper bound on $\mu_1$. -/
theorem unipMult_eq_tameMult_of_lowerTriangular {c : ℕ} (hc : 2 ≤ c)
    (A : Matrix (Fin c) (Fin c) ℕ) (b : Fin c → ℕ) (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hlow : A.IsLowerTriangular) (hdiag : ∀ j : Fin c, 1 ≤ A j j)
    (hring : ∀ p : Fin c, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin c, modSpecCycle A μ₁ p = b p * μχ) :
    ∀ j : Fin c, μ₁ j = μχ := by
  let C : CycleSpecChart c c := ⟨A, fun _ ↦ 1, b, μ₁, μχ⟩
  have hbal : IsCycleBalanced C :=
    ⟨hc, fun _ ↦ le_rfl, fun p ↦ by simpa [C, chartRingCycle, unipRingCycle_ones] using hring p,
      hmod⟩
  exact fun j ↦ by simpa [C] using chart_unipMult_eq_of_isLowerCascade hbal ⟨hlow, hdiag⟩ j

/-- Unweighted upper-triangular cascade transfer theorem forcing $\mu_1(j) = \mu_\chi$ without any
upper bound on $\mu_1$. -/
theorem unipMult_eq_tameMult_of_upperTriangular {c : ℕ} (hc : 2 ≤ c)
    (A : Matrix (Fin c) (Fin c) ℕ) (b : Fin c → ℕ) (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hupp : A.IsUpperTriangular) (hdiag : ∀ j : Fin c, 1 ≤ A j j)
    (hring : ∀ p : Fin c, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin c, modSpecCycle A μ₁ p = b p * μχ) :
    ∀ j : Fin c, μ₁ j = μχ := by
  let C : CycleSpecChart c c := ⟨A, fun _ ↦ 1, b, μ₁, μχ⟩
  have hbal : IsCycleBalanced C :=
    ⟨hc, fun _ ↦ le_rfl, fun p ↦ by simpa [C, chartRingCycle, unipRingCycle_ones] using hring p,
      hmod⟩
  exact fun j ↦ by simpa [C] using chart_unipMult_eq_of_isUpperCascade hbal ⟨hupp, hdiag⟩ j

end TriangularCascade

/-! ### 5. Full Faithfulness on Reduced $R_{1, \infty}$ and Automorphy of Non-Minimal Lifts -/

section NonMinimalSpecialization

/-- If $D$ is an integral domain, $\kappa : R_\infty \to+* D$ is a ring homomorphism, and
$\psi : M_\infty \to+ (\mathrm{Fin}\,m \to D)$ is a $\kappa$-semilinear map with a nonzero element
in its image, then $\mathrm{Ann}_{R_\infty}(M_\infty) \le \ker(\kappa)$. -/
theorem annihilator_le_ker_of_compMap {R_inf M_inf D : Type*} [CommRing R_inf]
    [AddCommGroup M_inf] [Module R_inf M_inf] [CommRing D] [IsDomain D] {m : ℕ}
    (κ : R_inf →+* D) (ψ : M_inf →+ (Fin m → D))
    (hsemi : ∀ (r : R_inf) (x : M_inf), ψ (r • x) = κ r • ψ x)
    (hnez : ∃ x : M_inf, ψ x ≠ 0) :
    Module.annihilator R_inf M_inf ≤ RingHom.ker κ := by
  intro r hr
  obtain ⟨x, hx⟩ := hnez
  rw [RingHom.mem_ker]
  have hrx : r • x = 0 := Module.mem_annihilator.mp hr x
  have hsmul : κ r • ψ x = 0 := by
    rw [← hsemi r x, hrx, map_zero]
  by_contra hκ
  apply hx
  ext i
  have hi : κ r * ψ x i = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hsmul i
  rcases mul_eq_zero.mp hi with h0 | hpsi0
  · exact False.elim (hκ h0)
  · exact hpsi0

/-- **Full faithfulness across all irreducible components**: if $R_{1, \infty}$ embeds into a
finite product of integral domains $\prod_{j : \mathrm{Fin}\,c} D_j$ via component projections
$\kappa_j : R_{1, \infty} \to+* D_j$ and every component $j$ carries a generically nontrivial
$\kappa_j$-semilinear specialization $\psi_j : M_{1, \infty} \to+ (\mathrm{Fin}\,(\mu_1(j)) \to
D_j)$ whenever $1 \le \mu_1(j)$, then $1 \le \mu_1(j)$ for all $j$ forces
$\mathrm{Ann}_{R_{1, \infty}}(M_{1, \infty}) = \bot$ and `FaithfulSMul R_inf M_inf`. -/
theorem annihilator_eq_bot_of_pos_mult {c : ℕ} {R_inf M_inf : Type*} [CommRing R_inf]
    [AddCommGroup M_inf] [Module R_inf M_inf] {D : Fin c → Type*}
    [∀ j, CommRing (D j)] [∀ j, IsDomain (D j)] (μ₁ : Fin c → ℕ)
    (κ : ∀ j : Fin c, R_inf →+* D j)
    (hinj : Function.Injective fun (r : R_inf) (j : Fin c) ↦ κ j r)
    (ψ : ∀ j : Fin c, M_inf →+ (Fin (μ₁ j) → D j))
    (hsemi : ∀ (j : Fin c) (r : R_inf) (x : M_inf), ψ j (r • x) = κ j r • ψ j x)
    (hgen : ∀ j : Fin c, 1 ≤ μ₁ j → ∃ x : M_inf, ψ j x ≠ 0)
    (hpos : ∀ j : Fin c, 1 ≤ μ₁ j) :
    Module.annihilator R_inf M_inf = ⊥ ∧ FaithfulSMul R_inf M_inf := by
  have hann : Module.annihilator R_inf M_inf = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    rw [Submodule.mem_bot]
    apply hinj
    ext j
    have hker := annihilator_le_ker_of_compMap (κ j) (ψ j) (hsemi j) (hgen j (hpos j)) hr
    simpa [RingHom.mem_ker] using hker
  refine ⟨hann, ⟨fun {r₁ r₂} h ↦ ?_⟩⟩
  have hsub : r₁ - r₂ ∈ Module.annihilator R_inf M_inf := by
    rw [Module.mem_annihilator]
    intro x
    rw [sub_smul, h x, sub_self]
  rw [hann, Submodule.mem_bot] at hsub
  exact sub_eq_zero.mp hsub

/-- **Combined Ihara-avoidance annihilator vanishing theorem**: combining special-fiber cycle
matching (`rowCycleSum A = b`, `modSpecCycle A μ₁ = b * μχ`), component non-degeneracy,
$\mu_1(j) \le \mu_\chi$, and $1 \le \mu_\chi$ yields $\mathrm{Ann}_{R_{1, \infty}}(M_{1, \infty})
= \bot$ on reduced $R_{1, \infty} \hookrightarrow \prod_{j : \mathrm{Fin}\,c} D_j$. -/
theorem ihara_avoid_annihilator_eq_bot {s c : ℕ} {R_inf M_inf : Type*} [CommRing R_inf]
    [AddCommGroup M_inf] [Module R_inf M_inf] {D : Fin c → Type*}
    [∀ j, CommRing (D j)] [∀ j, IsDomain (D j)]
    (A : Matrix (Fin s) (Fin c) ℕ) (b : Fin s → ℕ) (μ₁ : Fin c → ℕ) (μχ : ℕ)
    (hring : ∀ p : Fin s, rowCycleSum A p = b p)
    (hmod : ∀ p : Fin s, modSpecCycle A μ₁ p = b p * μχ)
    (hnondeg : ∀ j : Fin c, ∃ p : Fin s, 1 ≤ A p j)
    (hbdd : ∀ j : Fin c, μ₁ j ≤ μχ) (htame : 1 ≤ μχ)
    (κ : ∀ j : Fin c, R_inf →+* D j)
    (hinj : Function.Injective fun (r : R_inf) (j : Fin c) ↦ κ j r)
    (ψ : ∀ j : Fin c, M_inf →+ (Fin (μ₁ j) → D j))
    (hsemi : ∀ (j : Fin c) (r : R_inf) (x : M_inf), ψ j (r • x) = κ j r • ψ j x)
    (hgen : ∀ j : Fin c, 1 ≤ μ₁ j → ∃ x : M_inf, ψ j x ≠ 0) :
    Module.annihilator R_inf M_inf = ⊥ := by
  have hpos := pos_unipMult_of_pos_tameMult A b μ₁ μχ hring hmod hnondeg hbdd htame
  exact (annihilator_eq_bot_of_pos_mult μ₁ κ hinj ψ hsemi hgen hpos).1

section HeckeDescent

variable {O R_inf R₁ T₁ M_inf M₁ : Type*}
  [CommRing O] [CommRing R_inf] [Algebra O R_inf] [CommRing R₁] [Algebra O R₁]
  [CommRing T₁] [IsReduced T₁] [Algebra O T₁]
  [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
  [AddCommGroup M₁] [Module T₁ M₁]

/-- **Coinvariant Hecke kernel identity under full patched support**: when
$\mathrm{Ann}_{R_{1, \infty}}(M_{1, \infty}) = \bot$, specializing along a surjective
$\mathcal{O}$-algebra map $\pi : R_{1, \infty} \twoheadrightarrow R_1$ onto $R_1$ with Hecke
quotient $\varphi : R_1 \toₐ[\mathcal{O}] \mathbb{T}_1$ acting on $M_1$ via injective coinvariant
embedding forces $\ker(\varphi) = \sqrt{0}_{R_1}$. -/
theorem ihara_avoid_ker_eq_nilradical
    (π : R_inf →ₐ[O] R₁) (hπ : Function.Surjective π) (φ : R₁ →ₐ[O] T₁)
    (hann : Module.annihilator R_inf M_inf = ⊥)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M₁)
    (hι : Function.Injective ι)
    (hinter : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) :
    RingHom.ker φ.toRingHom = nilradical R₁ :=
  AlgHom.patching_ker_eq_nilradical π hπ φ
    (le_of_eq_of_le (congrArg (Ideal.map π.toRingHom) hann) (le_of_eq_of_le Ideal.map_bot bot_le))
    ι hι hinter

/-- **Reduced unipotent $R^{\mathrm{red}}_1 \xrightarrow{\sim} \mathbb{T}_1$ isomorphism**: under
$\mathrm{Ann}_{R_{1, \infty}}(M_{1, \infty}) = \bot$ and a surjective Hecke map
$\varphi : R_1 \twoheadrightarrow \mathbb{T}_1$ onto reduced $\mathbb{T}_1$, the reduced unipotent
deformation ring $R_1 / \sqrt{0}_{R_1}$ is $\mathcal{O}$-algebra isomorphic to $\mathbb{T}_1$. -/
noncomputable def iharaHeckeEquiv
    (π : R_inf →ₐ[O] R₁) (hπ : Function.Surjective π)
    (φ : R₁ →ₐ[O] T₁) (hφ : Function.Surjective φ)
    (hann : Module.annihilator R_inf M_inf = ⊥)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M₁)
    (hι : Function.Injective ι)
    (hinter : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m)) :
    (R₁ ⧸ nilradical R₁) ≃ₐ[O] T₁ :=
  AlgHom.patchingReducedAlgEquiv π hπ φ hφ
    (le_of_eq_of_le (congrArg (Ideal.map π.toRingHom) hann) (le_of_eq_of_le Ideal.map_bot bot_le))
    ι hι hinter

/-- Action of `iharaHeckeEquiv` on quotient classes modulo $\sqrt{0}_{R_1}$. -/
@[scoped simp]
theorem iharaHeckeEquiv_mk
    (π : R_inf →ₐ[O] R₁) (hπ : Function.Surjective π)
    (φ : R₁ →ₐ[O] T₁) (hφ : Function.Surjective φ)
    (hann : Module.annihilator R_inf M_inf = ⊥)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M₁)
    (hι : Function.Injective ι)
    (hinter : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m))
    (r : R₁) :
    iharaHeckeEquiv π hπ φ hφ hann ι hι hinter (Ideal.Quotient.mk (nilradical R₁) r) =
      φ r := rfl

/-- **Automorphy factorization for arbitrary non-minimal $\ell$-adic Galois lifts**: under the
hypotheses of `iharaHeckeEquiv`, EVERY $\mathcal{O}$-algebra point
$\xi : R_1 \toₐ[\mathcal{O}] L$ valued in a reduced commutative $\mathcal{O}$-algebra $L$ (lying on
ANY minimal or non-minimal irreducible component of $R_{1, \infty}$) factors uniquely through the
automorphic Hecke algebra $\mathbb{T}_1$. -/
theorem nonminimal_lift_factors_hecke {L : Type*} [CommRing L] [IsReduced L] [Algebra O L]
    (π : R_inf →ₐ[O] R₁) (hπ : Function.Surjective π)
    (φ : R₁ →ₐ[O] T₁) (hφ : Function.Surjective φ)
    (hann : Module.annihilator R_inf M_inf = ⊥)
    (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M₁)
    (hι : Function.Injective ι)
    (hinter : ∀ (x : R_inf) (m : M_inf),
      ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m))
    (ξ : R₁ →ₐ[O] L) :
    ∃! ψ_hecke : T₁ →ₐ[O] L, ψ_hecke.comp φ = ξ := by
  let e := iharaHeckeEquiv π hπ φ hφ hann ι hι hinter
  have hnil : ∀ r ∈ nilradical R₁, ξ r = 0 := fun r hr ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.mp hr
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow, hn, map_zero])
  let ξbar : (R₁ ⧸ nilradical R₁) →ₐ[O] L := Ideal.Quotient.liftₐ (nilradical R₁) ξ hnil
  refine ⟨ξbar.comp e.symm.toAlgHom, ?_, ?_⟩
  · ext r
    have hsymm : e.symm (φ r) = Ideal.Quotient.mk (nilradical R₁) r := e.symm_apply_eq.mpr rfl
    change ξbar (e.symm (φ r)) = ξ r
    rw [hsymm]
    rfl
  · intro ψ' hψ'
    ext t
    obtain ⟨r, rfl⟩ := hφ t
    have hsymm : e.symm (φ r) = Ideal.Quotient.mk (nilradical R₁) r := e.symm_apply_eq.mpr rfl
    change ψ' (φ r) = ξbar (e.symm (φ r))
    rw [hsymm]
    exact AlgHom.congr_fun hψ' r

end HeckeDescent

end NonMinimalSpecialization

/-! ### 6. Multi-Place Kronecker and Finite-Product Cycle Propagation Across $\Sigma$ -/

section MultiPlacePropagation

/-- Reindexed Kronecker product of two special-fiber specialization matrices along
`finProdFinEquiv`. -/
def kroneckerSpecMat {s₁ c₁ s₂ c₂ : ℕ} (A₁ : Matrix (Fin s₁) (Fin c₁) ℕ)
    (A₂ : Matrix (Fin s₂) (Fin c₂) ℕ) : Matrix (Fin (s₁ * s₂)) (Fin (c₁ * c₂)) ℕ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A₁ A₂)

/-- Entry evaluation of `kroneckerSpecMat` on `finProdFinEquiv` indices. -/
@[scoped simp]
theorem kroneckerSpecMat_apply {s₁ c₁ s₂ c₂ : ℕ} (A₁ : Matrix (Fin s₁) (Fin c₁) ℕ)
    (A₂ : Matrix (Fin s₂) (Fin c₂) ℕ) (p₁ : Fin s₁) (p₂ : Fin s₂)
    (j₁ : Fin c₁) (j₂ : Fin c₂) :
    kroneckerSpecMat A₁ A₂ (finProdFinEquiv (p₁, p₂)) (finProdFinEquiv (j₁, j₂)) =
      A₁ p₁ j₁ * A₂ p₂ j₂ := by
  simp [kroneckerSpecMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- Two-place Kronecker tensor product of `CycleSpecChart`s combining local special-fiber cycle
specializations at two bad places $v_1, v_2 \in \Sigma$. -/
def kroneckerChart {s₁ c₁ s₂ c₂ : ℕ} (C₁ : CycleSpecChart s₁ c₁)
    (C₂ : CycleSpecChart s₂ c₂) : CycleSpecChart (s₁ * s₂) (c₁ * c₂) where
  specMat := kroneckerSpecMat C₁.specMat C₂.specMat
  compDeg := fun k ↦ C₁.compDeg (finProdFinEquiv.symm k).1 * C₂.compDeg (finProdFinEquiv.symm k).2
  tameCycle := fun p ↦
    C₁.tameCycle (finProdFinEquiv.symm p).1 * C₂.tameCycle (finProdFinEquiv.symm p).2
  unipMult := fun k ↦
    C₁.unipMult (finProdFinEquiv.symm k).1 * C₂.unipMult (finProdFinEquiv.symm k).2
  tameMult := C₁.tameMult * C₂.tameMult

/-- Private bilinear factorization of sums over `Fin (c₁ * c₂)` for `kroneckerSpecMat`. -/
private theorem sum_kroneckerSpecMat_mul {s₁ c₁ s₂ c₂ : ℕ}
    (A₁ : Matrix (Fin s₁) (Fin c₁) ℕ) (A₂ : Matrix (Fin s₂) (Fin c₂) ℕ)
    (u₁ : Fin c₁ → ℕ) (u₂ : Fin c₂ → ℕ) (p : Fin (s₁ * s₂)) :
    (∑ k : Fin (c₁ * c₂),
      kroneckerSpecMat A₁ A₂ p k *
        (u₁ (finProdFinEquiv.symm k).1 * u₂ (finProdFinEquiv.symm k).2)) =
      (∑ j₁ : Fin c₁, A₁ (finProdFinEquiv.symm p).1 j₁ * u₁ j₁) *
        (∑ j₂ : Fin c₂, A₂ (finProdFinEquiv.symm p).2 j₂ * u₂ j₂) := by
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, kroneckerSpecMat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- `kroneckerChart` preserves `IsCycleBalanced` across two bad places. -/
theorem isCycleBalanced_kroneckerChart {s₁ c₁ s₂ c₂ : ℕ} {C₁ : CycleSpecChart s₁ c₁}
    {C₂ : CycleSpecChart s₂ c₂} (h₁ : IsCycleBalanced C₁) (h₂ : IsCycleBalanced C₂) :
    IsCycleBalanced (kroneckerChart C₁ C₂) := by
  rcases h₁ with ⟨hc₁, hd₁, hr₁, hm₁⟩
  rcases h₂ with ⟨hc₂, hd₂, hr₂, hm₂⟩
  refine ⟨by nlinarith, fun k ↦ Nat.mul_pos (hd₁ _) (hd₂ _), fun p ↦ ?_, fun p ↦ ?_⟩
  · simp only [chartRingCycle_apply, kroneckerChart]
    rw [sum_kroneckerSpecMat_mul, ← chartRingCycle_apply, ← chartRingCycle_apply, hr₁, hr₂]
  · simp only [chartModCycle_apply, kroneckerChart]
    rw [sum_kroneckerSpecMat_mul, ← chartModCycle_apply, ← chartModCycle_apply, hm₁, hm₂]
    ring

/-- `kroneckerChart` preserves `IsCompNondegen` across two bad places. -/
theorem isCompNondegen_kroneckerChart {s₁ c₁ s₂ c₂ : ℕ} {C₁ : CycleSpecChart s₁ c₁}
    {C₂ : CycleSpecChart s₂ c₂} (h₁ : IsCompNondegen C₁) (h₂ : IsCompNondegen C₂) :
    IsCompNondegen (kroneckerChart C₁ C₂) := by
  intro k
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨p₁, hp₁⟩ := h₁ j₁
  obtain ⟨p₂, hp₂⟩ := h₂ j₂
  refine ⟨finProdFinEquiv (p₁, p₂), ?_⟩
  simp only [kroneckerChart, kroneckerSpecMat_apply]
  exact Nat.mul_pos hp₁ hp₂

/-- `kroneckerChart` preserves `IsMultBounded` across two bad places. -/
theorem isMultBounded_kroneckerChart {s₁ c₁ s₂ c₂ : ℕ} {C₁ : CycleSpecChart s₁ c₁}
    {C₂ : CycleSpecChart s₂ c₂} (h₁ : IsMultBounded C₁) (h₂ : IsMultBounded C₂) :
    IsMultBounded (kroneckerChart C₁ C₂) := by
  intro k
  simp only [kroneckerChart]
  have hb₁ := h₁ (finProdFinEquiv.symm k).1
  have hb₂ := h₂ (finProdFinEquiv.symm k).2
  have hmul := Nat.mul_le_mul hb₁ hb₂
  have hrhs :
      (C₁.compDeg (finProdFinEquiv.symm k).1 * C₁.tameMult) *
          (C₂.compDeg (finProdFinEquiv.symm k).2 * C₂.tameMult) =
        (C₁.compDeg (finProdFinEquiv.symm k).1 * C₂.compDeg (finProdFinEquiv.symm k).2) *
          (C₁.tameMult * C₂.tameMult) := by
    ring
  rwa [hrhs] at hmul

/-- Exact integer determinant law $\det(A_1 \otimes A_2) = (\det A_1)^{c_2} (\det A_2)^{c_1}$ for
square `kroneckerChart` specialization matrices. -/
theorem det_kroneckerChart_specMat {c₁ c₂ : ℕ} (C₁ : CycleSpecChart c₁ c₁)
    (C₂ : CycleSpecChart c₂ c₂) :
    ((kroneckerChart C₁ C₂).specMat.map (Nat.cast : ℕ → ℤ)).det =
      (C₁.specMat.map (Nat.cast : ℕ → ℤ)).det ^ c₂ *
        (C₂.specMat.map (Nat.cast : ℕ → ℤ)).det ^ c₁ := by
  have hmap :
      (kroneckerChart C₁ C₂).specMat.map (Nat.cast : ℕ → ℤ) =
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kroneckerMap (· * ·) (C₁.specMat.map (Nat.cast : ℕ → ℤ))
            (C₂.specMat.map (Nat.cast : ℕ → ℤ))) := by
    ext p k
    simp [kroneckerChart, kroneckerSpecMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
  rw [hmap, Matrix.det_reindex_self, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]

/-- Global multi-place special-fiber specialization matrix
$\prod_{v \in \Sigma} A^{(v)}_{p_v, j_v}$ attached to a finite index type $\iota$ of bad places. -/
def piSpecMatrix {ι : Type*} [Fintype ι] {P J : ι → Type*}
    (A : ∀ v : ι, Matrix (P v) (J v) ℕ) : Matrix (∀ v, P v) (∀ v, J v) ℕ :=
  Matrix.of fun p j ↦ ∏ v : ι, A v (p v) (j v)

/-- Global multi-place tame special-fiber cycle vector $\prod_{v \in \Sigma} b^{(v)}_{p_v}$. -/
def piTameVec {ι : Type*} [Fintype ι] {P : ι → Type*}
    (b : ∀ v : ι, P v → ℕ) (p : ∀ v, P v) : ℕ := ∏ v : ι, b v (p v)

/-- Entry evaluation of `piSpecMatrix`. -/
@[scoped simp]
theorem piSpecMatrix_apply {ι : Type*} [Fintype ι] {P J : ι → Type*}
    (A : ∀ v : ι, Matrix (P v) (J v) ℕ) (p : ∀ v, P v) (j : ∀ v, J v) :
    piSpecMatrix A p j = ∏ v : ι, A v (p v) (j v) := rfl

/-- Evaluation of `piTameVec`. -/
@[scoped simp]
theorem piTameVec_apply {ι : Type*} [Fintype ι] {P : ι → Type*}
    (b : ∀ v : ι, P v → ℕ) (p : ∀ v, P v) : piTameVec b p = ∏ v : ι, b v (p v) := rfl

/-- **Multi-place special-fiber cycle identity**: if $\sum_{j_v} A^{(v)}_{p_v, j_v} = b^{(v)}_{p_v}$
at every $v \in \Sigma$, then $\sum_j \prod_v A^{(v)}_{p_v, j_v} = \prod_v b^{(v)}_{p_v}$. -/
theorem sum_piSpecMatrix_eq_piTameVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P J : ι → Type*} [∀ v, Fintype (J v)]
    (A : ∀ v : ι, Matrix (P v) (J v) ℕ) (b : ∀ v : ι, P v → ℕ)
    (hloc : ∀ (v : ι) (pv : P v), (∑ jv : J v, A v pv jv) = b v pv) (p : ∀ v, P v) :
    (∑ j : ∀ v, J v, piSpecMatrix A p j) = piTameVec b p := by
  simp only [piSpecMatrix_apply, piTameVec_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun v _ ↦ hloc v (p v)

/-- **Multi-place component non-degeneracy**: local component non-degeneracy at every $v \in \Sigma$
implies global component non-degeneracy for `piSpecMatrix`. -/
theorem exists_one_le_piSpecMatrix {ι : Type*} [Fintype ι] {P J : ι → Type*}
    (A : ∀ v : ι, Matrix (P v) (J v) ℕ)
    (hnondeg : ∀ (v : ι) (jv : J v), ∃ pv : P v, 1 ≤ A v pv jv) (j : ∀ v, J v) :
    ∃ p : ∀ v, P v, 1 ≤ piSpecMatrix A p j := by
  choose p hp using fun v ↦ hnondeg v (j v)
  exact ⟨p, (piSpecMatrix_apply A p j).symm ▸ Finset.one_le_prod fun v _ ↦ hp v⟩

/-- **Multi-place Taylor–Thorne component-matching theorem across a finite set $\Sigma$ of bad
places**: local cycle balance and component non-degeneracy at every $v \in \Sigma$, global
mod-$\varpi$ module cycle matching, and $\mu_1(j) \le \mu_\chi$ force $\mu_1(j) = \mu_\chi$. -/
theorem multiPlace_unipMult_eq_tameMult {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P J : ι → Type*} [∀ v, Fintype (J v)]
    (A : ∀ v : ι, Matrix (P v) (J v) ℕ) (b : ∀ v : ι, P v → ℕ)
    (μ₁ : (∀ v, J v) → ℕ) (μχ : ℕ)
    (hloc : ∀ (v : ι) (pv : P v), (∑ jv : J v, A v pv jv) = b v pv)
    (hnondeg : ∀ (v : ι) (jv : J v), ∃ pv : P v, 1 ≤ A v pv jv)
    (hmod : ∀ p : ∀ v, P v, (∑ j : ∀ v, J v, piSpecMatrix A p j * μ₁ j) = piTameVec b p * μχ)
    (hbdd : ∀ j : ∀ v, J v, μ₁ j ≤ μχ) :
    ∀ j : ∀ v, J v, μ₁ j = μχ := by
  intro j
  obtain ⟨p, hp⟩ := exists_one_le_piSpecMatrix A hnondeg j
  have hsum :
      (∑ j' : ∀ v, J v, piSpecMatrix A p j' * (μχ - μ₁ j')) +
        (∑ j' : ∀ v, J v, piSpecMatrix A p j' * μ₁ j') =
      (∑ j' : ∀ v, J v, piSpecMatrix A p j') * μχ := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← Nat.mul_add, Nat.sub_add_cancel (hbdd j')]
  rw [sum_piSpecMatrix_eq_piTameVec A b hloc p, hmod p] at hsum
  have hdef0 : (∑ j' : ∀ v, J v, piSpecMatrix A p j' * (μχ - μ₁ j')) = 0 := by omega
  have hterm := (Finset.sum_eq_zero_iff.mp hdef0) j (Finset.mem_univ j)
  have hle := hbdd j
  rcases mul_eq_zero.mp hterm with hA0 | hsub0
  · omega
  · omega

end MultiPlacePropagation

/-! ### 7. Hypothesis Sharpness Obstructions -/

section SharpnessObstructions

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Kernel ideal of the Steinberg ($j = 0$, partition $(3)$) coordinate projection on the reduced
$3$-component $\mathrm{U}(3)$ ring $\mathbb{Z}^3$, isolating a module supported solely on the
minimal component while missing the non-minimal components $(2, 1)$ and $(1, 1, 1)$. -/
def steinbergCompIdeal : Ideal (Fin 3 → ℤ) :=
  RingHom.ker (Pi.evalRingHom (fun _ : Fin 3 ↦ ℤ) 0)

/-- Membership in `steinbergCompIdeal` means vanishing on the minimal component $j = 0$. -/
@[scoped simp]
theorem mem_steinbergCompIdeal_iff (r : Fin 3 → ℤ) :
    r ∈ steinbergCompIdeal ↔ r 0 = 0 :=
  Iff.rfl

/-- **Sharpness (a) — Failure of naive single-ring patching without $R_{\chi, \infty}$**: on the
reduced $3$-component ring $\mathbb{Z}^3$, the nonzero cyclic module $\mathbb{Z}^3 /
\mathrm{steinbergCompIdeal}$ supported on component $0$ ($\mu_1 = (1, 0, 0)$, total rank $1 > 0$)
has nonzero annihilator $\mathrm{steinbergCompIdeal} \neq \bot$ and fails to be contained in the
kernel of either non-minimal component projection $j = 1$ or $j = 2$. -/
theorem naivePatch_annihilator_obstruction :
    Nontrivial ((Fin 3 → ℤ) ⧸ steinbergCompIdeal) ∧
      Module.annihilator (Fin 3 → ℤ) ((Fin 3 → ℤ) ⧸ steinbergCompIdeal) ≠ ⊥ ∧
      ¬ (Module.annihilator (Fin 3 → ℤ) ((Fin 3 → ℤ) ⧸ steinbergCompIdeal) ≤
          RingHom.ker (Pi.evalRingHom (fun _ : Fin 3 ↦ ℤ) 1)) ∧
      ¬ (Module.annihilator (Fin 3 → ℤ) ((Fin 3 → ℤ) ⧸ steinbergCompIdeal) ≤
          RingHom.ker (Pi.evalRingHom (fun _ : Fin 3 ↦ ℤ) 2)) := by
  have hann :
      Module.annihilator (Fin 3 → ℤ) ((Fin 3 → ℤ) ⧸ steinbergCompIdeal) = steinbergCompIdeal := by
    ext r
    rw [Module.mem_annihilator]
    constructor
    · intro hr
      have h1 : Ideal.Quotient.mk steinbergCompIdeal (r * 1) = 0 :=
        hr (Ideal.Quotient.mk steinbergCompIdeal 1)
      rw [mul_one] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    · intro hr m
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
      have hmem : r * x ∈ steinbergCompIdeal := steinbergCompIdeal.mul_mem_right x hr
      change Ideal.Quotient.mk steinbergCompIdeal (r * x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let e12 : Fin 3 → ℤ := ![0, 1, 1]
  have he12_mem : e12 ∈ steinbergCompIdeal := by simp [e12, mem_steinbergCompIdeal_iff]
  have he12_ne : e12 ≠ 0 := fun h0 ↦ by
    have h1 : e12 1 = 0 := congrFun h0 1
    simp [e12] at h1
  refine ⟨⟨⟨Ideal.Quotient.mk steinbergCompIdeal 1, 0, fun h10 ↦ ?_⟩⟩, ?_, ?_, ?_⟩
  · have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h10
    simp [mem_steinbergCompIdeal_iff] at hmem
  · rw [hann]
    intro hbot
    rw [hbot] at he12_mem
    exact he12_ne he12_mem
  · rw [hann]
    intro hle1
    have hker1 := hle1 he12_mem
    simp [e12, RingHom.mem_ker] at hker1
  · rw [hann]
    intro hle2
    have hker2 := hle2 he12_mem
    simp [e12, RingHom.mem_ker] at hker2

private theorem nat_le {a b : ℕ} (h : a - b = 0) : a ≤ b := Nat.le_of_sub_eq_zero h

private theorem rowSum2_eq {s : ℕ} {A : Matrix (Fin s) (Fin 2) ℕ} {b : Fin s → ℕ} {p : Fin s}
    (h : A p 0 + A p 1 = b p) : rowCycleSum A p = b p := by
  rwa [rowCycleSum_apply, Fin.sum_univ_two]

private theorem modSum2_eq {s : ℕ} {A : Matrix (Fin s) (Fin 2) ℕ} {μ : Fin 2 → ℕ} {k : ℕ}
    {p : Fin s} (h : A p 0 * μ 0 + A p 1 * μ 1 = k) : modSpecCycle A μ p = k := by
  rwa [modSpecCycle_apply, Fin.sum_univ_two]

private theorem rowSum3_eq {s : ℕ} {A : Matrix (Fin s) (Fin 3) ℕ} {b : Fin s → ℕ} {p : Fin s}
    (h : A p 0 + A p 1 + A p 2 = b p) : rowCycleSum A p = b p := by
  rwa [rowCycleSum_apply, Fin.sum_univ_three]

private theorem modSum3_eq {s : ℕ} {A : Matrix (Fin s) (Fin 3) ℕ} {μ : Fin 3 → ℕ} {k : ℕ}
    {p : Fin s} (h : A p 0 * μ 0 + A p 1 * μ 1 + A p 2 * μ 2 = k) : modSpecCycle A μ p = k := by
  rwa [modSpecCycle_apply, Fin.sum_univ_three]

private theorem chartRing3_eq {s : ℕ} {C : CycleSpecChart s 3} {p : Fin s}
    (h : C.specMat p 0 * C.compDeg 0 + C.specMat p 1 * C.compDeg 1 +
      C.specMat p 2 * C.compDeg 2 = C.tameCycle p) : chartRingCycle C p = C.tameCycle p := by
  rwa [chartRingCycle_apply, Fin.sum_univ_three]

private theorem chartMod3_eq {s : ℕ} {C : CycleSpecChart s 3} {p : Fin s}
    (h : C.specMat p 0 * C.unipMult 0 + C.specMat p 1 * C.unipMult 1 +
      C.specMat p 2 * C.unipMult 2 = C.tameCycle p * C.tameMult) :
    chartModCycle C p = C.tameCycle p * C.tameMult := by
  rwa [chartModCycle_apply, Fin.sum_univ_three]

private theorem fin_not_lt {n : ℕ} {i j : Fin n} (h : j.val - i.val = 0) : ¬ i < j :=
  fun hij ↦ Nat.not_lt.mpr (Nat.le_of_sub_eq_zero h) (Fin.lt_def.mp hij)

/-- Explicit $2 \times 3$ `CycleSpecChart` with a ghost component at $j_0 = 2$ whose special-fiber
column vanishes identically ($A_{\mathfrak{p}, 2} = 0$ for all $\mathfrak{p}$). -/
def ghostColChart : CycleSpecChart 2 3 :=
  ⟨Matrix.of ![![1, 2, 0], ![2, 1, 0]], ![1, 2, 3], ![5, 4], ![2, 4, 0], 2⟩

/-- `ghostColChart` satisfies `IsCycleBalanced`. -/
theorem isCycleBalanced_ghostColChart : IsCycleBalanced ghostColChart :=
  ⟨nat_le rfl,
    fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl),
    fin2_all (chartRing3_eq rfl) (chartRing3_eq rfl),
    fin2_all (chartMod3_eq rfl) (chartMod3_eq rfl)⟩

/-- `ghostColChart` satisfies `IsMultBounded`. -/
theorem isMultBounded_ghostColChart : IsMultBounded ghostColChart :=
  fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl)

/-- **Sharpness (b) — Failure when a ghost component has zero special-fiber cycle**:
`ghostColChart` satisfies `IsCycleBalanced`, `IsMultBounded`, and $1 \le \mu_\chi$, yet fails
`IsCompNondegen` and has vanishing automorphic multiplicity $\mu_1(2) = 0 < d_2 \mu_\chi = 6$. -/
theorem ghostColChart_vanish_mult :
    ¬ IsCompNondegen ghostColChart ∧
      1 ≤ ghostColChart.tameMult ∧
      ghostColChart.unipMult 2 = 0 ∧
      ghostColChart.unipMult 2 < ghostColChart.compDeg 2 * ghostColChart.tameMult := by
  refine ⟨?_, nat_le rfl, rfl, nat_le rfl⟩
  intro hnondeg
  obtain ⟨p, hp⟩ := hnondeg 2
  have hall : ∀ q : Fin 2, ghostColChart.specMat q 2 = 0 :=
    fin2_all rfl rfl
  rw [hall p] at hp
  omega

/-- Unweighted sharpness of component non-degeneracy: an explicit $2 \times 3$ matrix $A$ with
zero third column satisfies $\sum_j A_{\mathfrak{p}, j} = b_{\mathfrak{p}}$,
$\sum_j A_{\mathfrak{p}, j} \mu_1(j) = b_{\mathfrak{p}} \mu_\chi$, and $\mu_1(j) \le \mu_\chi = 1$,
yet $\mu_1(2) = 0 \neq \mu_\chi$. -/
theorem exists_zeroColumn_vanish_mult :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℕ) (b : Fin 2 → ℕ) (μ₁ : Fin 3 → ℕ),
      (∀ p : Fin 2, rowCycleSum A p = b p) ∧
      (∀ p : Fin 2, modSpecCycle A μ₁ p = b p * 1) ∧
      (∀ j : Fin 3, μ₁ j ≤ 1) ∧ μ₁ 2 = 0 :=
  ⟨Matrix.of ![![1, 2, 0], ![2, 1, 0]], ![3, 3], ![1, 1, 0],
    fin2_all (rowSum3_eq rfl) (rowSum3_eq rfl),
    fin2_all (modSum3_eq rfl) (modSum3_eq rfl),
    fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl),
    rfl⟩

/-- Explicit strictly positive rank-deficient $2 \times 3$ `CycleSpecChart` omitting the upper
bound `IsMultBounded` and triangular prime isolation. -/
def rankDefChart : CycleSpecChart 2 3 :=
  ⟨Matrix.of ![![1, 1, 1], ![2, 2, 2]], ![1, 2, 3], ![6, 12], ![6, 6, 0], 2⟩

/-- `rankDefChart` satisfies both `IsCycleBalanced` and `IsCompNondegen`. -/
theorem isCycleBalanced_rankDefChart :
    IsCycleBalanced rankDefChart ∧ IsCompNondegen rankDefChart :=
  ⟨⟨nat_le rfl,
      fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl),
      fin2_all (chartRing3_eq rfl) (chartRing3_eq rfl),
      fin2_all (chartMod3_eq rfl) (chartMod3_eq rfl)⟩,
    fin3_all ⟨0, nat_le rfl⟩ ⟨0, nat_le rfl⟩ ⟨0, nat_le rfl⟩⟩

/-- **Sharpness (c) — Failure without multiplicity upper bound or triangular isolation**:
`rankDefChart` has strictly positive specialization entries $1 \le A_{\mathfrak{p}, j}$ everywhere,
satisfies `IsCycleBalanced` and $1 \le \mu_\chi$, yet violates `IsMultBounded` and vanishes at
component $2$ ($\mu_1(2) = 0$). -/
theorem rankDefChart_vanish_mult :
    ¬ IsMultBounded rankDefChart ∧
      (∀ (p : Fin 2) (j : Fin 3), 1 ≤ rankDefChart.specMat p j) ∧
      1 ≤ rankDefChart.tameMult ∧ rankDefChart.unipMult 2 = 0 := by
  refine ⟨?_, fin2_all
    (fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl))
    (fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl)), nat_le rfl, rfl⟩
  intro hbdd
  have h0 := hbdd 0
  simp [rankDefChart] at h0

/-- Unweighted $2 \times 2$ positive rank-deficient obstruction: $A = \begin{pmatrix} 1 & 1 \\
2 & 2 \end{pmatrix}$ has all entries $\ge 1$ and satisfies $\sum_j A_{\mathfrak{p}, j} =
b_{\mathfrak{p}}$ and $\sum_j A_{\mathfrak{p}, j} \mu_1(j) = b_{\mathfrak{p}} \cdot 1$ for
$\mu_1 = (2, 0)$, yet $\mu_1(1) = 0 \neq 1$. -/
theorem exists_posRankDef_nonuniform_mult :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℕ) (b : Fin 2 → ℕ) (μ₁ : Fin 2 → ℕ),
      (∀ (p j : Fin 2), 1 ≤ A p j) ∧
      (∀ p : Fin 2, rowCycleSum A p = b p) ∧
      (∀ p : Fin 2, modSpecCycle A μ₁ p = b p * 1) ∧ μ₁ 1 = 0 :=
  ⟨Matrix.of ![![1, 1], ![2, 2]], ![2, 4], ![2, 0],
    fin2_all (fin2_all (nat_le rfl) (nat_le rfl)) (fin2_all (nat_le rfl) (nat_le rfl)),
    fin2_all (rowSum2_eq rfl) (rowSum2_eq rfl),
    fin2_all (modSum2_eq rfl) (modSum2_eq rfl),
    rfl⟩

end SharpnessObstructions

/-! ### 8. Closed $\mathrm{U}(3)$ Partition Realizations and $9$-Component Ground Theorems -/

section GroundRealizations

/-- Closed two-place $\mathrm{U}(3)$ `DiamondPatchFrame` ($n = 3$, $|\Sigma| = 2$, $g = 4$,
$r = 21$ diamond variables, congruence exponent $N = 5$). -/
def u3PairFrame : DiamondPatchFrame := ⟨3, 2, 4, 21, 5⟩

/-- Closed three-place $\mathrm{U}(4)$ `DiamondPatchFrame` ($n = 4$, $|\Sigma| = 3$, $g = 6$,
$r = 53$ diamond variables, congruence exponent $N = 7$). -/
def u4TripleFrame : DiamondPatchFrame := ⟨4, 3, 6, 53, 7⟩

/-- `u3PairFrame` has locus dimension $22$, finite diamond group exponent $20$, and satisfies
`IsBalancedFrame`. -/
theorem isBalancedFrame_u3PairFrame :
    frameLocusDim u3PairFrame = 22 ∧ frameQuotExp u3PairFrame = 20 ∧
      IsBalancedFrame u3PairFrame :=
  ⟨rfl, rfl, ⟨nat_le rfl, nat_le rfl, nat_le rfl, rfl⟩⟩

/-- `u4TripleFrame` has locus dimension $54$, finite diamond group exponent $42$, and satisfies
`IsBalancedFrame`. -/
theorem isBalancedFrame_u4TripleFrame :
    frameLocusDim u4TripleFrame = 54 ∧ frameQuotExp u4TripleFrame = 42 ∧
      IsBalancedFrame u4TripleFrame :=
  ⟨rfl, rfl, ⟨nat_le rfl, nat_le rfl, nat_le rfl, rfl⟩⟩

/-- Exact special-fiber Krull dimensions of the rational diamond power-series algebras attached to
`u3PairFrame` ($21$) and `u4TripleFrame` ($53$). -/
theorem krullDim_u3PairFrame_and_u4TripleFrame :
    ringKrullDim (MvPowerSeries (Fin u3PairFrame.diamondVars) ℚ) = 21 ∧
      ringKrullDim (MvPowerSeries (Fin u4TripleFrame.diamondVars) ℚ) = 53 :=
  ⟨MvPowerSeries.ringKrullDim_rat 21, MvPowerSeries.ringKrullDim_rat 53⟩

/-- Closed $3 \times 3$ lower-triangular Kostka / Springer specialization chart for $\mathrm{U}(3)$
unipotent partitions $(3)$, $(2, 1)$, and $(1, 1, 1)$ with specialization matrix
$\begin{pmatrix} 1 & 0 & 0 \\ 1 & 2 & 0 \\ 1 & 3 & 6 \end{pmatrix}$. -/
def u3KostkaChart : CycleSpecChart 3 3 :=
  ⟨Matrix.of ![![1, 0, 0], ![1, 2, 0], ![1, 3, 6]], ![1, 2, 3], ![1, 5, 25], ![2, 4, 6], 2⟩

/-- Closed $3 \times 3$ upper-unitriangular Jordan-closure specialization chart for $\mathrm{U}(3)$
with specialization matrix $\begin{pmatrix} 1 & 2 & 3 \\ 0 & 1 & 2 \\ 0 & 0 & 1 \end{pmatrix}$. -/
def u3UpperChart : CycleSpecChart 3 3 :=
  ⟨Matrix.of ![![1, 2, 3], ![0, 1, 2], ![0, 0, 1]], ![2, 3, 5], ![23, 13, 5], ![6, 9, 15], 3⟩

/-- Closed two-place $3 \times 3 = 9$-component $\mathrm{U}(3) \times \mathrm{U}(3)$ patched
specialization chart obtained as the Kronecker product of `u3KostkaChart` and `u3UpperChart`. -/
def u3PairChart : CycleSpecChart 9 9 := kroneckerChart u3KostkaChart u3UpperChart

/-- `u3KostkaChart` satisfies `IsCycleBalanced`, `IsLowerCascade`, `IsCompNondegen`, and
`IsMultBounded`. -/
theorem invariants_u3KostkaChart :
    IsCycleBalanced u3KostkaChart ∧ IsLowerCascade u3KostkaChart ∧
      IsCompNondegen u3KostkaChart ∧ IsMultBounded u3KostkaChart := by
  have hbal : IsCycleBalanced u3KostkaChart :=
    ⟨nat_le rfl, fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl),
      fin3_all (chartRing3_eq rfl) (chartRing3_eq rfl) (chartRing3_eq rfl),
      fin3_all (chartMod3_eq rfl) (chartMod3_eq rfl) (chartMod3_eq rfl)⟩
  have hlow : IsLowerCascade u3KostkaChart :=
    ⟨fin3_all
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl)) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl)) (fun _ ↦ rfl))
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl))),
      fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl)⟩
  exact ⟨hbal, hlow, (det_pos_and_nondegen_of_isLowerCascade hlow).2.2,
    fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl)⟩

/-- Exact determinant $\det(A_{\mathrm{Kostka}}) = 1 \cdot 2 \cdot 6 = 12$ and positive support
transfer across all $3$ unipotent partition components of `u3KostkaChart`. -/
theorem det_and_support_u3KostkaChart :
    (u3KostkaChart.specMat.map Int.ofNat).det = 12 ∧
      (∀ j : Fin 3, 1 ≤ u3KostkaChart.unipMult j) := by
  have hinv := invariants_u3KostkaChart
  have hdet_prod := (det_pos_and_nondegen_of_isLowerCascade hinv.2.1).1
  have hdet : (u3KostkaChart.specMat.map Int.ofNat).det = 12 := by
    change (u3KostkaChart.specMat.map (Nat.cast : ℕ → ℤ)).det = 12
    rw [hdet_prod, Fin.prod_univ_three]
    rfl
  exact ⟨hdet, (ihara_avoid_support_transfer hinv.1 hinv.2.2.1 hinv.2.2.2 (nat_le rfl)).2⟩

/-- `u3UpperChart` satisfies `IsCycleBalanced`, `IsUpperCascade`, `IsCompNondegen`, and
`IsMultBounded`. -/
theorem invariants_u3UpperChart :
    IsCycleBalanced u3UpperChart ∧ IsUpperCascade u3UpperChart ∧
      IsCompNondegen u3UpperChart ∧ IsMultBounded u3UpperChart := by
  have hbal : IsCycleBalanced u3UpperChart :=
    ⟨nat_le rfl, fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl),
      fin3_all (chartRing3_eq rfl) (chartRing3_eq rfl) (chartRing3_eq rfl),
      fin3_all (chartMod3_eq rfl) (chartMod3_eq rfl) (chartMod3_eq rfl)⟩
  have hupp : IsUpperCascade u3UpperChart :=
    ⟨fin3_all
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl)))
        (fin3_all (fun _ ↦ rfl) (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl)))
        (fin3_all (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd h (fin_not_lt rfl))),
      fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl)⟩
  exact ⟨hbal, hupp, (det_pos_and_nondegen_of_isUpperCascade hupp).2.2,
    fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl)⟩

/-- Exact determinant $\det(A_{\mathrm{Upper}}) = 1$ and positive support transfer across all $3$
components of `u3UpperChart`. -/
theorem det_and_support_u3UpperChart :
    (u3UpperChart.specMat.map Int.ofNat).det = 1 ∧
      (∀ j : Fin 3, 1 ≤ u3UpperChart.unipMult j) := by
  have hinv := invariants_u3UpperChart
  have hdet_prod := (det_pos_and_nondegen_of_isUpperCascade hinv.2.1).1
  have hdet : (u3UpperChart.specMat.map Int.ofNat).det = 1 := by
    change (u3UpperChart.specMat.map (Nat.cast : ℕ → ℤ)).det = 1
    rw [hdet_prod, Fin.prod_univ_three]
    rfl
  exact ⟨hdet, (ihara_avoid_support_transfer hinv.1 hinv.2.2.1 hinv.2.2.2 (nat_le rfl)).2⟩

/-- **Two-place $9$-component $\mathrm{U}(3) \times \mathrm{U}(3)$ ground theorem**: `u3PairChart`
satisfies `IsCycleBalanced`, `IsCompNondegen`, and `IsMultBounded`, has exact specialization
determinant $12^3 \cdot 1^3 = 1728$, and carries strictly positive automorphic multiplicity
$1 \le \mu_1(k)$ across all $9$ global irreducible components $k \in \mathrm{Fin}\,9$. -/
theorem det_and_support_u3PairChart :
    (u3PairChart.specMat.map Int.ofNat).det = 1728 ∧
      IsCycleBalanced u3PairChart ∧ IsCompNondegen u3PairChart ∧
      (∀ k : Fin 9, 1 ≤ u3PairChart.unipMult k) := by
  have hK := invariants_u3KostkaChart
  have hU := invariants_u3UpperChart
  have hbal : IsCycleBalanced u3PairChart := isCycleBalanced_kroneckerChart hK.1 hU.1
  have hnondeg : IsCompNondegen u3PairChart := isCompNondegen_kroneckerChart hK.2.2.1 hU.2.2.1
  have hbdd : IsMultBounded u3PairChart := isMultBounded_kroneckerChart hK.2.2.2 hU.2.2.2
  have hdet : (u3PairChart.specMat.map Int.ofNat).det = 1728 := by
    change (u3PairChart.specMat.map (Nat.cast : ℕ → ℤ)).det = 1728
    unfold u3PairChart
    rw [det_kroneckerChart_specMat]
    have hdK : (u3KostkaChart.specMat.map (Nat.cast : ℕ → ℤ)).det = 12 :=
      det_and_support_u3KostkaChart.1
    have hdU : (u3UpperChart.specMat.map (Nat.cast : ℕ → ℤ)).det = 1 :=
      det_and_support_u3UpperChart.1
    rw [hdK, hdU]
    norm_num
  exact ⟨hdet, hbal, hnondeg, (ihara_avoid_support_transfer hbal hnondeg hbdd (nat_le rfl)).2⟩

/-- Closed rank-$2$-per-component faithful $\mathbb{Z}^3$-module realization on the $3$-component
$\mathrm{U}(3)$ ring $\mathbb{Z}^3$: when $\mu_\chi = 2$ transfers $\mu_1 = (2, 2, 2)$ via the
unweighted Kostka specialization matrix $\begin{pmatrix} 1 & 0 & 0 \\ 1 & 2 & 0 \\ 1 & 3 & 6
\end{pmatrix}$, the patched module $\prod_{j : \mathrm{Fin}\,3} (\mathrm{Fin}\,2 \to \mathbb{Z})$
has vanishing annihilator $\mathrm{Ann}_{\mathbb{Z}^3}(M) = \bot$. -/
theorem u3ThreeComp_faithful_module :
    Module.annihilator (Fin 3 → ℤ) (Fin 3 → Fin 2 → ℤ) = ⊥ := by
  let μvec : Fin 3 → ℕ := ![2, 2, 2]
  have heq : ∀ j : Fin 3, μvec j = 2 :=
    unipMult_eq_tameMult_of_lowerTriangular (nat_le rfl)
      (Matrix.of ![![1, 0, 0], ![1, 2, 0], ![1, 3, 6]]) ![1, 3, 10] μvec 2
      (fin3_all
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl)) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl)) (fun _ ↦ rfl))
        (fin3_all (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl))
          (fun h ↦ absurd h (fin_not_lt rfl))))
      (fin3_all (nat_le rfl) (nat_le rfl) (nat_le rfl))
      (fin3_all (rowSum3_eq rfl) (rowSum3_eq rfl) (rowSum3_eq rfl))
      (fin3_all (modSum3_eq rfl) (modSum3_eq rfl) (modSum3_eq rfl))
  have hpos : ∀ j : Fin 3, 1 ≤ μvec j := fun j ↦ by
    rw [heq j]
    omega
  let ψmap : ∀ j : Fin 3, (Fin 3 → Fin 2 → ℤ) →+ (Fin (μvec j) → ℤ) := fun j ↦
    { toFun := fun m i ↦ m j ⟨i.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact (annihilator_eq_bot_of_pos_mult (D := fun _ ↦ ℤ) μvec
    (fun j ↦ Pi.evalRingHom (fun _ : Fin 3 ↦ ℤ) j)
    (fun {r₁ r₂} h ↦ funext fun j ↦ congrFun h j)
    ψmap
    (fun _ _ _ ↦ rfl)
    (fun j _ ↦ ⟨fun k _ ↦ if k = j then 1 else 0, by
      intro h0
      have hidx : 0 < μvec j := by
        rw [heq j]
        omega
      have h1 := congrFun h0 ⟨0, hidx⟩
      simp [ψmap] at h1⟩)
    hpos).1

/-- Springer flag-multiplicity identification on the trivial-partition row of `u3KostkaChart`:
the bottom row $(1, 3, 6)$ of `u3KostkaChart.specMat` matches the local Jordan flag
multiplicities `flagMult [3] = 1`, `flagMult [2, 1] = 3`, and
`flagMult (List.replicate 3 1) = 6`. -/
theorem u3KostkaChart_bottomRow_eq_flagMult :
    u3KostkaChart.specMat 2 0 = UnipotLocalCompn.flagMult [3] ∧
      u3KostkaChart.specMat 2 1 = UnipotLocalCompn.flagMult [2, 1] ∧
      u3KostkaChart.specMat 2 2 = UnipotLocalCompn.flagMult (List.replicate 3 1) :=
  ⟨UnipotLocalCompn.flagMult_small_ranks.2.2.1.symm,
    UnipotLocalCompn.flagMult_small_ranks.2.2.2.symm,
    (UnipotLocalCompn.flagMult_replicate_one 3).symm⟩

/-- Local-to-global $\mathrm{U}(3)$ Ihara-avoidance synthesis combining local mod-$3$ reduction of
twisted `tameNineThree` to regular unipotent monodromy, balanced rank-$3$ special-fiber local
cycles, positive global Kostka specialization support, and faithful patched $\mathbb{Z}^3$-module
annihilator vanishing. -/
theorem u3LocalGlobal_iharaAvoid_synthesis :
    UnipotLocalCompn.IsUnipotentLift
      (UnipotLocalCompn.mapTameMonodromy (ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3))
        UnipotLocalCompn.tameNineThree) ∧
      UnipotLocalCompn.IsBalancedCycle UnipotLocalCompn.cycleIntThree ∧
      (∀ j : Fin 3, 1 ≤ u3KostkaChart.unipMult j) ∧
      Module.annihilator (Fin 3 → ℤ) (Fin 3 → Fin 2 → ℤ) = ⊥ :=
  ⟨UnipotLocalCompn.tameNineThree_modThree_regular.1,
    UnipotLocalCompn.isBalancedCycle_cycleIntThree.2.1,
    det_and_support_u3KostkaChart.2,
    u3ThreeComp_faithful_module⟩

end GroundRealizations

end NumberTheory.GaloisDeformation.IharaAvoidPatch3
