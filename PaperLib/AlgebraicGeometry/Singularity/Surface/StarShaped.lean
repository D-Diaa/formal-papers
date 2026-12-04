module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.DualLattice
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung
import PaperLib.LowDimTopology.Plumbing.HirzebruchJungDuality

/-!
# Star-Shaped Resolution Graphs, Seifert Invariants, and Lipman-Cone Domination

This module develops the (under standard Lean axioms) algebraic theory of negative-definite
**star-shaped resolution graphs** specified by Seifert invariants `(b₀, g; {(α_j, ω_j)}_{j=1}^ν)`
on the canonical vertex carrier
`PaperLib.SurfaceSingularity.SeifertStarVertex len := Option (Σ j : Fin ν, Fin (len j))`.
Each leg `j` carries the Hirzebruch–Jung minus continued-fraction chain `hjExpand (α j) (ω j)` of
rational curves (`g = 0`), while the central vertex `v₀ = none` carries self-intersection `-b₀` and
arbitrary genus `g ≥ 0`.

## Main declarations

* `PaperLib.SurfaceSingularity.ResolutionGraph.nonneg_of_interR_nonpos`: real Lipman-cone
  nonnegativity from dual-basis positivity.
* `PaperLib.SurfaceSingularity.SeifertStarVertex`: canonical star-shaped graph vertex type
  `Option (Σ j : Fin ν, Fin (len j))`.
* `PaperLib.SurfaceSingularity.SeifertStarGraph`: negative-definite star-shaped resolution graph
  specification `(b₀, g; {(α_j, ω_j)}_j)` with `0 < ω_j < α_j`, `gcd(α_j, ω_j) = 1`, and negative
  orbifold Euler number `e = -b₀ + ∑ ω_j / α_j < 0`.
* `PaperLib.SurfaceSingularity.SeifertStarGraph.orbifoldEuler`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.orbifoldChi`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.logDiscrepancyNeg`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.discriminantOrder`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.discriminantOrderNat`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.alphaLcm`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.centralOrder`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.centralOrderNat`:
  Seifert numerical invariants `e, χ, 𝔯 = χ / e, |H| = |e| ∏ α_j, α = lcm α_j, 𝔬 = |e| α`.
* `PaperLib.SurfaceSingularity.SeifertStarGraph.resolutionGraph`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.resolutionGraph_isConnected`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.centralVertex`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.resolutionGraph_interMatrix_leg_ne`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.interQ_basisCycle_central`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.interQ_basisCycle_leg`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.interQ_canonicalCycle_sub_reducedCycle_leg`:
  associated `ResolutionGraph`, connectivity, and explicit neighbor pairing formulas.
* `PaperLib.SurfaceSingularity.SeifertStarGraph.dualBasis_centralVertex_apply_central`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.dualBasis_centralVertex_apply_leg`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.isIntegralCycle_nat_smul_dualBasis_iff`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.addOrderOf_dualBasis_centralVertex`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.centralCycle`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.ofCycle_centralCycle`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.centralCycle_mem_lipmanCone`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.canonicalCycle_apply_central`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.canonicalCycle_apply_leg`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.det_neg_resolutionGraph_interMatrix`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.natAbs_det_resolutionGraph_interMatrix`:
  closed-form continuant expressions for `E_{v₀}^*`, `F = 𝔬 E_{v₀}^*`, `Z_K`, exact discriminant
  order `|det(I)| = |H|`, and exact order `𝔬` of `[E_{v₀}^*]` in `H = L' / L`.
* `PaperLib.SurfaceSingularity.SeifertStarGraph.effectiveCycleAt_le_iff_central_le`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.effectiveCycleAt_centralCycle_le_iff_central_le`:
  central-vertex Lipman-cone domination `L(c) ≤ s ↔ L(c)_{v₀} ≤ s_{v₀}`.
* `PaperLib.SurfaceSingularity.lauferSeifertStarGraph`,
  `PaperLib.SurfaceSingularity.brieskornE8SeifertStarGraph`:
  concrete non-vacuity witnesses for the Laufer weakly elliptic graph (`g = 1`) and the Brieskorn
  `E₈` rational double point (`g = 0`).

## References

* P. Orlik and P. Wagreich, *Isolated Singularities of Algebraic Surfaces with $\mathbb{C}^*$
  Action*, Ann. of Math. 93 (1971), no. 2, 205–228, doi:10.2307/1970772.
* H. Pinkham, *Normal surface singularities with $\mathbb{C}^*$ action*, Math. Ann. 227 (1977),
  183–193, doi:10.1007/bf01350195.
* I. Dolgachev, *On the link space of a Gorenstein quasihomogeneous surface singularity*, Math.
  Ann. 265 (1983), 529–540, doi:10.1007/bf01455952.
* A. Némethi, *Normal Surface Singularities*, Springer, Cham, 2022,
  doi:10.1007/978-3-031-06753-2.
-/

public section

open AlgebraicGeometry
open scoped Matrix

namespace PaperLib.SurfaceSingularity

section RealLipmanCone

namespace ResolutionGraph

/-- Real Lipman-cone nonnegativity: on any resolution graph `G`, if a real cycle `C : ι → ℝ`
satisfies `∑ i, C i * G.interMatrix i j ≤ 0` for every vertex `j`, then `0 ≤ C i` everywhere. -/
theorem nonneg_of_interR_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : AlgebraicGeometry.ResolutionGraph ι) {C : ι → ℝ}
    (hC : ∀ j : ι, ∑ i : ι, C i * (G.interMatrix i j : ℝ) ≤ 0) (i : ι) : 0 ≤ C i := by
  have hdual : ∀ k : ι,
      ∑ j : ι, (G.dualBasis i j : ℝ) * (G.interMatrix j k : ℝ) = if k = i then -1 else 0 := by
    intro k
    have hq := G.interQ_dualBasis_basisCycle i k
    rw [G.interQ_basisCycle_right] at hq
    have hr := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, apply_ite (Rat.cast : ℚ → ℝ),
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero] using hr
  have hneg_eq : -C i =
      ∑ j : ι, (G.dualBasis i j : ℝ) * (∑ k : ι, C k * (G.interMatrix k j : ℝ)) := by
    calc -C i
        = ∑ k : ι, C k * (if k = i then (-1 : ℝ) else 0) := by simp
      _ = ∑ k : ι, C k * ∑ j : ι, (G.dualBasis i j : ℝ) * (G.interMatrix j k : ℝ) := by
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hdual k]
      _ = ∑ k : ι, ∑ j : ι, (G.dualBasis i j : ℝ) * (C k * (G.interMatrix k j : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [G.interMatrix_isSymm.apply j k]; ring
      _ = ∑ j : ι, (G.dualBasis i j : ℝ) * (∑ k : ι, C k * (G.interMatrix k j : ℝ)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hnonpos : -C i ≤ 0 := by
    rw [hneg_eq]
    exact Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.mpr (G.dualBasis_nonneg i j)) (hC j)
  linarith

end ResolutionGraph

end RealLipmanCone

/-- Canonical vertex type for a star-shaped graph with `ν` legs of lengths `len j`: `none` is
the central vertex, and `some ⟨j, k⟩` is the `k`-th vertex along leg `j`. -/
abbrev SeifertStarVertex {ν : ℕ} (len : Fin ν → ℕ) : Type :=
  Option (Σ j : Fin ν, Fin (len j))

/-- A negative-definite **star-shaped resolution graph** specified by Seifert invariants
`(b₀, g; {(α_j, ω_j)}_{j=1}^ν)` with central self-intersection `-b₀`, central genus `g`,
`ν` Hirzebruch–Jung legs determined by coprime pairs `0 < ω_j < α_j`, and negative orbifold Euler
number `e = -b₀ + ∑ ω_j / α_j < 0`. -/
@[ext] structure SeifertStarGraph (ν : ℕ) where
  /-- Negative of the central self-intersection (`E_{v₀}^2 = -b₀ < 0`). -/
  b₀ : ℕ
  /-- Genus `g ≥ 0` of the central exceptional curve `E_{v₀}`. -/
  centralGenus : ℕ
  /-- Denominators `α_j` of the Seifert leg invariants `(α_j, ω_j)`. -/
  α : Fin ν → ℕ
  /-- Numerators `ω_j` of the Seifert leg invariants `(α_j, ω_j)`. -/
  ω : Fin ν → ℕ
  /-- Strict positivity `0 < ω_j` of every Seifert numerator. -/
  ω_pos : ∀ j : Fin ν, 0 < ω j
  /-- Strict bound `ω_j < α_j` on every leg. -/
  ω_lt_α : ∀ j : Fin ν, ω j < α j
  /-- Coprimality `gcd(α_j, ω_j) = 1` on every leg. -/
  coprime : ∀ j : Fin ν, Nat.Coprime (α j) (ω j)
  /-- Negativity of the orbifold Euler number `e = -b₀ + ∑ ω_j / α_j < 0`. -/
  orbifoldEuler_neg : -(b₀ : ℚ) + ∑ j : Fin ν, (ω j : ℚ) / (α j : ℚ) < 0

namespace SeifertStarGraph

section NumericalInvariants

variable {ν : ℕ} (S : SeifertStarGraph ν)

/-- Every Seifert denominator satisfies `2 ≤ α_j`. -/
theorem two_le_α (j : Fin ν) : 2 ≤ S.α j := by
  have := S.ω_pos j; have := S.ω_lt_α j; omega

/-- Every Seifert denominator is strictly positive (`0 < α_j`). -/
theorem α_pos (j : Fin ν) : 0 < S.α j := by
  have := S.two_le_α j; omega

/-- The central negative self-intersection `b₀` is strictly positive (`0 < b₀`). -/
theorem b₀_pos : 0 < S.b₀ := by
  have hsum : 0 ≤ ∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbQ : (0 : ℚ) < (S.b₀ : ℚ) := by linarith [S.orbifoldEuler_neg]
  exact_mod_cast hbQ

/-- The **orbifold Euler number** `e = -b₀ + ∑ j, ω_j / α_j < 0`. -/
def orbifoldEuler : ℚ :=
  -(S.b₀ : ℚ) + ∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ)

theorem orbifoldEuler_def :
    S.orbifoldEuler = -(S.b₀ : ℚ) + ∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ) := by rfl

theorem orbifoldEuler_lt_zero : S.orbifoldEuler < 0 := S.orbifoldEuler_neg

theorem neg_orbifoldEuler_pos : 0 < -S.orbifoldEuler := neg_pos.mpr S.orbifoldEuler_neg

theorem orbifoldEuler_ne_zero : S.orbifoldEuler ≠ 0 := S.orbifoldEuler_neg.ne

/-- The **orbifold Euler characteristic** `χ = 2 - 2g - ∑ j, (α_j - 1) / α_j`. -/
def orbifoldChi : ℚ :=
  (2 - 2 * (S.centralGenus : ℤ) : ℚ) - ∑ j : Fin ν, ((S.α j : ℚ) - 1) / (S.α j : ℚ)

theorem orbifoldChi_def :
    S.orbifoldChi =
      (2 - 2 * (S.centralGenus : ℤ) : ℚ) - ∑ j : Fin ν, ((S.α j : ℚ) - 1) / (S.α j : ℚ) := by rfl

/-- The rational invariant `𝔯 = χ / e` (whose negative `-𝔯` is the log discrepancy). -/
def logDiscrepancyNeg : ℚ := S.orbifoldChi / S.orbifoldEuler

theorem logDiscrepancyNeg_def : S.logDiscrepancyNeg = S.orbifoldChi / S.orbifoldEuler := by rfl

/-- The rational **discriminant order** `|H| = |e| * ∏ j, α_j`. -/
def discriminantOrder : ℚ := (-S.orbifoldEuler) * ∏ j : Fin ν, (S.α j : ℚ)

theorem discriminantOrder_def :
    S.discriminantOrder = (-S.orbifoldEuler) * ∏ j : Fin ν, (S.α j : ℚ) := by rfl

theorem prod_α_pos : 0 < ∏ j : Fin ν, S.α j :=
  Finset.prod_pos fun j _ ↦ S.α_pos j

theorem discriminantOrder_pos : 0 < S.discriminantOrder :=
  mul_pos S.neg_orbifoldEuler_pos (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (S.α_pos j))

/-- The natural-number **discriminant order**
`|H| = b₀ * ∏_j α_j - ∑_j ω_j * ∏_{k ≠ j} α_k ∈ ℕ_{> 0}`. -/
def discriminantOrderNat : ℕ :=
  S.b₀ * (∏ j : Fin ν, S.α j) - ∑ j : Fin ν, S.ω j * ∏ k ∈ Finset.univ.erase j, S.α k

theorem discriminantOrderNat_def :
    S.discriminantOrderNat =
      S.b₀ * (∏ j : Fin ν, S.α j) -
        ∑ j : Fin ν, S.ω j * ∏ k ∈ Finset.univ.erase j, S.α k := by rfl

private lemma discriminantOrder_eq_nat_sub_rat :
    S.discriminantOrder =
      ((S.b₀ * (∏ j : Fin ν, S.α j) : ℕ) : ℚ) -
        ((∑ j : Fin ν, S.ω j * ∏ k ∈ Finset.univ.erase j, S.α k : ℕ) : ℚ) := by
  rw [discriminantOrder_def, orbifoldEuler_def]
  have hterm : ∀ j : Fin ν,
      ((S.ω j : ℚ) / (S.α j : ℚ)) * (∏ k : Fin ν, (S.α k : ℚ)) =
        (S.ω j : ℚ) * ∏ k ∈ Finset.univ.erase j, (S.α k : ℚ) := fun j ↦ by
    have hα : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (S.α k : ℚ)) (Finset.mem_univ j),
      ← mul_assoc, div_mul_cancel₀ _ hα]
  calc (-(-(S.b₀ : ℚ) + ∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ))) * ∏ k : Fin ν, (S.α k : ℚ)
      = (S.b₀ : ℚ) * (∏ k : Fin ν, (S.α k : ℚ)) -
          (∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ)) * (∏ k : Fin ν, (S.α k : ℚ)) := by ring
    _ = (S.b₀ : ℚ) * (∏ k : Fin ν, (S.α k : ℚ)) -
          ∑ j : Fin ν, ((S.ω j : ℚ) / (S.α j : ℚ)) * (∏ k : Fin ν, (S.α k : ℚ)) := by
          rw [Finset.sum_mul]
    _ = (S.b₀ : ℚ) * (∏ k : Fin ν, (S.α k : ℚ)) -
          ∑ j : Fin ν, (S.ω j : ℚ) * ∏ k ∈ Finset.univ.erase j, (S.α k : ℚ) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ((S.b₀ * (∏ j : Fin ν, S.α j) : ℕ) : ℚ) -
          ((∑ j : Fin ν, S.ω j * ∏ k ∈ Finset.univ.erase j, S.α k : ℕ) : ℚ) := by
          push_cast; rfl

/-- Exact cast identity `(S.discriminantOrderNat : ℚ) = S.discriminantOrder`. -/
theorem discriminantOrderNat_cast_eq : (S.discriminantOrderNat : ℚ) = S.discriminantOrder := by
  have hdiff := S.discriminantOrder_eq_nat_sub_rat
  have hpos := S.discriminantOrder_pos
  have hltQ : ((∑ j : Fin ν, S.ω j * ∏ k ∈ Finset.univ.erase j, S.α k : ℕ) : ℚ) <
      ((S.b₀ * (∏ j : Fin ν, S.α j) : ℕ) : ℚ) := by linarith
  have hle : ∑ j : Fin ν, S.ω j * ∏ k ∈ Finset.univ.erase j, S.α k ≤
      S.b₀ * (∏ j : Fin ν, S.α j) := le_of_lt (Nat.cast_lt.mp hltQ)
  rw [discriminantOrderNat_def, Nat.cast_sub hle, hdiff]

/-- Strict positivity of `S.discriminantOrderNat`. -/
theorem discriminantOrderNat_pos : 0 < S.discriminantOrderNat := by
  have h : (0 : ℚ) < (S.discriminantOrderNat : ℚ) := by
    rw [S.discriminantOrderNat_cast_eq]; exact S.discriminantOrder_pos
  exact_mod_cast h

/-- The least common multiple `α = lcm_j α_j` of the Seifert denominators. -/
def alphaLcm : ℕ := (Finset.univ : Finset (Fin ν)).lcm S.α

theorem alphaLcm_def : S.alphaLcm = (Finset.univ : Finset (Fin ν)).lcm S.α := by rfl

/-- Every Seifert denominator `α_j` divides `S.alphaLcm`. -/
theorem dvd_alphaLcm (j : Fin ν) : S.α j ∣ S.alphaLcm :=
  Finset.dvd_lcm (Finset.mem_univ j)

/-- Strict positivity `0 < S.alphaLcm`. -/
theorem alphaLcm_pos : 0 < S.alphaLcm :=
  Nat.pos_of_ne_zero (by
    rw [alphaLcm_def, Finset.lcm_ne_zero_iff]
    intro j _
    exact (S.α_pos j).ne')

/-- The rational **central order** `𝔬 = |e| * α`. -/
def centralOrder : ℚ := (-S.orbifoldEuler) * (S.alphaLcm : ℚ)

theorem centralOrder_def : S.centralOrder = (-S.orbifoldEuler) * (S.alphaLcm : ℚ) := by rfl

theorem centralOrder_pos : 0 < S.centralOrder :=
  mul_pos S.neg_orbifoldEuler_pos (Nat.cast_pos.mpr S.alphaLcm_pos)

/-- The natural-number **central order** `𝔬 = b₀ * α - ∑_j ω_j * (α / α_j) ∈ ℕ_{> 0}`, equal to
the order of `[E_{v₀}^*]` in the discriminant group `H = L' / L`. -/
def centralOrderNat : ℕ :=
  S.b₀ * S.alphaLcm - ∑ j : Fin ν, S.ω j * (S.alphaLcm / S.α j)

theorem centralOrderNat_def :
    S.centralOrderNat = S.b₀ * S.alphaLcm - ∑ j : Fin ν, S.ω j * (S.alphaLcm / S.α j) := by rfl

private lemma centralOrder_eq_nat_sub_rat :
    S.centralOrder =
      ((S.b₀ * S.alphaLcm : ℕ) : ℚ) -
        ((∑ j : Fin ν, S.ω j * (S.alphaLcm / S.α j) : ℕ) : ℚ) := by
  rw [centralOrder_def, orbifoldEuler_def]
  have hterm : ∀ j : Fin ν,
      ((S.ω j : ℚ) / (S.α j : ℚ)) * (S.alphaLcm : ℚ) =
        (S.ω j : ℚ) * ((S.alphaLcm / S.α j : ℕ) : ℚ) := fun j ↦ by
    have hα : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
    rw [Nat.cast_div (S.dvd_alphaLcm j) hα]; ring
  calc (-(-(S.b₀ : ℚ) + ∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ))) * (S.alphaLcm : ℚ)
      = (S.b₀ : ℚ) * (S.alphaLcm : ℚ) -
          (∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ)) * (S.alphaLcm : ℚ) := by ring
    _ = (S.b₀ : ℚ) * (S.alphaLcm : ℚ) -
          ∑ j : Fin ν, ((S.ω j : ℚ) / (S.α j : ℚ)) * (S.alphaLcm : ℚ) := by
          rw [Finset.sum_mul]
    _ = (S.b₀ : ℚ) * (S.alphaLcm : ℚ) -
          ∑ j : Fin ν, (S.ω j : ℚ) * ((S.alphaLcm / S.α j : ℕ) : ℚ) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ((S.b₀ * S.alphaLcm : ℕ) : ℚ) -
          ((∑ j : Fin ν, S.ω j * (S.alphaLcm / S.α j) : ℕ) : ℚ) := by
          push_cast; rfl

/-- Exact cast identity `(S.centralOrderNat : ℚ) = S.centralOrder`. -/
theorem centralOrderNat_cast_eq : (S.centralOrderNat : ℚ) = S.centralOrder := by
  have hdiff := S.centralOrder_eq_nat_sub_rat
  have hpos := S.centralOrder_pos
  have hltQ : ((∑ j : Fin ν, S.ω j * (S.alphaLcm / S.α j) : ℕ) : ℚ) <
      ((S.b₀ * S.alphaLcm : ℕ) : ℚ) := by linarith
  have hle : ∑ j : Fin ν, S.ω j * (S.alphaLcm / S.α j) ≤ S.b₀ * S.alphaLcm :=
    le_of_lt (Nat.cast_lt.mp hltQ)
  rw [centralOrderNat_def, Nat.cast_sub hle, hdiff]

/-- Strict positivity of `S.centralOrderNat`. -/
theorem centralOrderNat_pos : 0 < S.centralOrderNat := by
  have h : (0 : ℚ) < (S.centralOrderNat : ℚ) := by
    rw [S.centralOrderNat_cast_eq]; exact S.centralOrder_pos
  exact_mod_cast h

end NumericalInvariants

section ResolutionGraphConstruction

variable {ν : ℕ} (S : SeifertStarGraph ν)

/-- The Hirzebruch–Jung minus continued-fraction list `hjExpand (α_j) (ω_j)` of leg `j`. -/
def legExpand (j : Fin ν) : List ℤ := TauCeti.hjExpand (S.α j) (S.ω j)

theorem legExpand_ne_nil (j : Fin ν) : S.legExpand j ≠ [] :=
  TauCeti.hjExpand_ne_nil (S.ω_pos j) (S.ω_lt_α j) (S.coprime j)

theorem two_le_of_mem_legExpand (j : Fin ν) {x : ℤ} (hx : x ∈ S.legExpand j) : 2 ≤ x :=
  TauCeti.two_le_of_mem_hjExpand (S.ω_pos j) (S.ω_lt_α j) (S.coprime j) hx

theorem minusContinuant_legExpand (j : Fin ν) :
    TauCeti.minusContinuant (S.legExpand j) = (S.α j : ℤ) :=
  TauCeti.minusContinuant_hjExpand (S.ω_pos j) (S.ω_lt_α j) (S.coprime j)

theorem minusContinuant_tail_legExpand (j : Fin ν) :
    TauCeti.minusContinuant (S.legExpand j).tail = (S.ω j : ℤ) :=
  TauCeti.minusContinuant_tail_hjExpand (S.ω_pos j) (S.ω_lt_α j) (S.coprime j)

/-- Number of curves on leg `j`, equal to `(hjExpand (α_j) (ω_j)).length`. -/
def legLen (j : Fin ν) : ℕ := (TauCeti.hjExpand (S.α j) (S.ω j)).length

theorem length_legExpand (j : Fin ν) : (S.legExpand j).length = S.legLen j := by rfl

theorem legLen_pos (j : Fin ν) : 0 < S.legLen j :=
  List.length_pos_of_ne_nil (S.legExpand_ne_nil j)

/-- The underlying Hirzebruch–Jung star-shaped plumbing graph `hjStarPlumbing b₀ α ω`. -/
def plumbing : TauCeti.PlumbingGraph (SeifertStarVertex S.legLen) :=
  TauCeti.hjStarPlumbing (S.b₀ : ℤ) S.α S.ω

private lemma plumbing_def : S.plumbing = TauCeti.hjStarPlumbing (S.b₀ : ℤ) S.α S.ω := rfl

/-- Negative definiteness of the underlying star-shaped plumbing graph. -/
theorem plumbing_isNegativeDefinite : S.plumbing.IsNegativeDefinite :=
  TauCeti.hjStarPlumbing_isNegativeDefinite S.ω_pos S.ω_lt_α S.coprime
    (by push_cast; linarith [S.orbifoldEuler_neg])

private lemma posDef_map_intCast_rat {V : Type*} [Finite V] {M : Matrix V V ℤ}
    (hM : M.PosDef) : (M.map (Int.cast : ℤ → ℚ)).PosDef := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isHermitian_iff_isSymm.mp hM.1).map (Int.cast : ℤ → ℚ)
  · let d : ℕ := ∏ v : V, (x v).den
    have hd_pos : 0 < d := Finset.prod_pos fun v _ ↦ (x v).den_pos
    have hdQ_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
    let y : V → ℤ := fun v ↦ (x v).num * ((d / (x v).den : ℕ) : ℤ)
    have hy_cast : ∀ v : V, (y v : ℚ) = (d : ℚ) * x v := fun v ↦ by
      have hdvd : (x v).den ∣ d := Finset.dvd_prod_of_mem (fun w ↦ (x w).den) (Finset.mem_univ v)
      have hden_ne : ((x v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x v).den_pos.ne'
      simp only [y, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne, ← mul_div_assoc, mul_comm ((x v).num : ℚ), mul_div_assoc,
        Rat.num_div_den]
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| funext fun v ↦
      (mul_eq_zero.mp (by rw [← hy_cast v, hy0]; simp)).resolve_left hdQ_pos.ne'
    have hposQ : (0 : ℚ) < ((y ⬝ᵥ M *ᵥ y : ℤ) : ℚ) :=
      Int.cast_pos.mpr (by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hy_ne)
    have hscale : ((y ⬝ᵥ M *ᵥ y : ℤ) : ℚ) =
        (d : ℚ) ^ 2 * (star x ⬝ᵥ (M.map (Int.cast : ℤ → ℚ)) *ᵥ x) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum,
        Int.cast_mul, hy_cast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hscale] at hposQ
    exact pos_of_mul_pos_right hposQ (sq_nonneg (d : ℚ))

/-- The weighted **dual resolution graph** `S.resolutionGraph` associated with the Seifert
invariants `S`, with intersection matrix `S.plumbing.intersectionMatrix`, central genus
`S.centralGenus`, and genus `0` on all leg curves. -/
def resolutionGraph : AlgebraicGeometry.ResolutionGraph (SeifertStarVertex S.legLen) where
  interMatrix := S.plumbing.intersectionMatrix
  genus := fun
    | none => S.centralGenus
    | some _ => 0
  interMatrix_isSymm := S.plumbing.intersectionMatrix_isSymm
  interMatrix_diag_neg v := by
    rw [S.plumbing.intersectionMatrix_diag]
    exact TauCeti.PlumbingGraph.IsNegativeDefinite.weight_neg S.plumbing
      S.plumbing_isNegativeDefinite v
  interMatrix_offDiag_nonneg u v huv := by
    rw [S.plumbing.intersectionMatrix_apply_of_ne huv]
    split_ifs <;> omega
  neg_interMatrix_posDef := by
    have hneg : -(S.plumbing.intersectionMatrix.map (Int.cast : ℤ → ℚ)) =
        (-S.plumbing.intersectionMatrix).map (Int.cast : ℤ → ℚ) := by
      ext i j; simp
    rw [hneg]
    exact posDef_map_intCast_rat
      (S.plumbing.isNegativeDefinite_iff.mp S.plumbing_isNegativeDefinite)

@[simp] theorem resolutionGraph_interMatrix :
    S.resolutionGraph.interMatrix = S.plumbing.intersectionMatrix := by rfl

@[simp, grind =] theorem resolutionGraph_genus_none :
    S.resolutionGraph.genus none = S.centralGenus := by rfl

@[simp, grind =] theorem resolutionGraph_genus_some (p : Σ j : Fin ν, Fin (S.legLen j)) :
    S.resolutionGraph.genus (some p) = 0 := by rfl

/-- The distinguished **central vertex** `v₀ = none` of `S.resolutionGraph`. -/
def centralVertex : SeifertStarVertex S.legLen := none

theorem centralVertex_def : S.centralVertex = none := by rfl

@[simp] theorem resolutionGraph_interMatrix_central_central :
    S.resolutionGraph.interMatrix S.centralVertex S.centralVertex = -(S.b₀ : ℤ) := by
  rw [resolutionGraph_interMatrix, centralVertex_def, S.plumbing.intersectionMatrix_diag]
  change (TauCeti.hjStarPlumbing (S.b₀ : ℤ) S.α S.ω).weight none = -(S.b₀ : ℤ)
  rw [TauCeti.hjStarPlumbing_def, TauCeti.starPlumbing_weight_none]

@[simp] theorem resolutionGraph_interMatrix_leg_diag (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.interMatrix (some ⟨j, k⟩) (some ⟨j, k⟩) =
      -(S.legExpand j)[k.1]'(Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm) := by
  rw [resolutionGraph_interMatrix, S.plumbing.intersectionMatrix_diag]
  dsimp only [legLen, legExpand] at k ⊢
  rw [plumbing_def, TauCeti.hjStarPlumbing_def, TauCeti.starPlumbing_weight_some]; rfl

/-- The unweighted dual graph of `S.resolutionGraph` coincides with `S.plumbing.toSimpleGraph`. -/
theorem resolutionGraph_dualGraph :
    S.resolutionGraph.dualGraph = S.plumbing.toSimpleGraph := by
  ext u v
  rw [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, resolutionGraph_interMatrix]
  constructor
  · rintro ⟨huv, hpos⟩
    rw [S.plumbing.intersectionMatrix_apply_of_ne huv] at hpos
    by_contra hnot
    rw [ite_eq_right hnot] at hpos
    omega
  · intro hadj
    exact ⟨hadj.ne, by rw [S.plumbing.intersectionMatrix_of_adj hadj]; omega⟩

/-- Every star-shaped resolution graph is connected. -/
theorem resolutionGraph_isConnected : S.resolutionGraph.IsConnected := by
  rw [AlgebraicGeometry.ResolutionGraph.isConnected_iff, S.resolutionGraph_dualGraph, plumbing_def,
    TauCeti.hjStarPlumbing_def]
  exact TauCeti.starPlumbing_connected _ _ _

/-- `S.resolutionGraph` is minimal whenever `centralGenus = 0` implies `2 ≤ b₀`. -/
theorem resolutionGraph_isMinimal_of (h : S.centralGenus = 0 → 2 ≤ S.b₀) :
    S.resolutionGraph.IsMinimal := by
  intro v hv
  cases v with
  | none =>
    have hb := h hv
    have hd := S.resolutionGraph_interMatrix_central_central
    rw [centralVertex_def] at hd
    rw [hd]; omega
  | some p =>
    rcases p with ⟨j, k⟩
    rw [S.resolutionGraph_interMatrix_leg_diag]
    have h2 : 2 ≤ (S.legExpand j)[k.1]'(Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm) :=
      S.two_le_of_mem_legExpand j (List.getElem_mem _)
    omega

private lemma interMatrix_central_leg (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.interMatrix (some ⟨j, k⟩) none = if k.1 = 0 then 1 else 0 := by
  rw [resolutionGraph_interMatrix, S.plumbing.intersectionMatrix_apply_of_ne (by simp)]
  dsimp only [legLen] at k ⊢
  rw [plumbing_def, TauCeti.hjStarPlumbing_def]
  simp only [TauCeti.starPlumbing_adj_some_none]

private lemma interMatrix_leg_central (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.interMatrix none (some ⟨j, k⟩) = if k.1 = 0 then 1 else 0 := by
  rw [S.resolutionGraph.interMatrix_isSymm.apply, S.interMatrix_central_leg]

/-- Off-diagonal intersection pairing between two distinct leg vertices `some ⟨j₁, k₁⟩` and
`some ⟨j₂, k₂⟩`. -/
theorem resolutionGraph_interMatrix_leg_ne {j₁ j₂ : Fin ν} {k₁ : Fin (S.legLen j₁)}
    {k₂ : Fin (S.legLen j₂)} (hne : (⟨j₁, k₁⟩ : Σ j : Fin ν, Fin (S.legLen j)) ≠ ⟨j₂, k₂⟩) :
    S.resolutionGraph.interMatrix (some ⟨j₁, k₁⟩) (some ⟨j₂, k₂⟩) =
      if j₁ = j₂ ∧ (k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1) then 1 else 0 := by
  rw [resolutionGraph_interMatrix,
    S.plumbing.intersectionMatrix_apply_of_ne (by intro h; exact hne (Option.some.inj h))]
  dsimp only [legLen] at k₁ k₂ hne ⊢
  rw [plumbing_def, TauCeti.hjStarPlumbing_def]
  simp only [TauCeti.starPlumbing_adj_some_some]

/-- Explicit pairing of any rational cycle `x` with the central basis curve `E_{v₀}`. -/
theorem interQ_basisCycle_central (x : SeifertStarVertex S.legLen → ℚ) :
    S.resolutionGraph.interQ x (ofCycle (basisCycle S.centralVertex)) =
      -(S.b₀ : ℚ) * x none + ∑ j : Fin ν, x (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) := by
  rw [S.resolutionGraph.interQ_basisCycle_right, Fintype.sum_option, Fintype.sum_sigma,
    centralVertex_def]
  have hdiag : S.resolutionGraph.interMatrix none none = -(S.b₀ : ℤ) :=
    S.resolutionGraph_interMatrix_central_central
  rw [hdiag, Int.cast_neg, Int.cast_natCast, mul_comm (x none)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, S.legLen_pos j⟩]
  · rw [S.interMatrix_central_leg]; simp
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    rw [S.interMatrix_central_leg]; simp [hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit pairing of any rational cycle `x` with a leg basis curve `E_{j, k}`. -/
theorem interQ_basisCycle_leg (x : SeifertStarVertex S.legLen → ℚ)
    (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.interQ x (ofCycle (basisCycle (some ⟨j, k⟩))) =
      (if k.1 = 0 then x none else x (some ⟨j, ⟨k.1 - 1, by omega⟩⟩)) -
        ((S.legExpand j)[k.1]'(Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm) : ℚ) *
          x (some ⟨j, k⟩) +
        (if h1 : k.1 + 1 < S.legLen j then x (some ⟨j, ⟨k.1 + 1, h1⟩⟩) else 0) := by
  let hkLt : k.1 < (S.legExpand j).length := Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm
  rw [S.resolutionGraph.interQ_basisCycle_right, Fintype.sum_option, Fintype.sum_sigma]
  have hnone : x none * (S.resolutionGraph.interMatrix none (some ⟨j, k⟩) : ℚ) =
      if k.1 = 0 then x none else 0 := by
    rw [S.interMatrix_leg_central]; split_ifs <;> simp
  have houter : (∑ j' : Fin ν, ∑ k' : Fin (S.legLen j'),
      x (some ⟨j', k'⟩) * (S.resolutionGraph.interMatrix (some ⟨j', k'⟩) (some ⟨j, k⟩) : ℚ)) =
      ∑ k' : Fin (S.legLen j),
        x (some ⟨j, k'⟩) * (S.resolutionGraph.interMatrix (some ⟨j, k'⟩) (some ⟨j, k⟩) : ℚ) := by
    rw [Finset.sum_eq_single j]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      have hne : (⟨j', k'⟩ : Σ i : Fin ν, Fin (S.legLen i)) ≠ ⟨j, k⟩ := fun h ↦
        hj' (congrArg Sigma.fst h)
      rw [S.resolutionGraph_interMatrix_leg_ne hne, ite_eq_right (fun h ↦ hj' h.1)]; simp
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hnone, houter]
  have hterm : ∀ k' : Fin (S.legLen j),
      x (some ⟨j, k'⟩) * (S.resolutionGraph.interMatrix (some ⟨j, k'⟩) (some ⟨j, k⟩) : ℚ) =
        (if k' = k then -((S.legExpand j)[k.1]'hkLt : ℚ) * x (some ⟨j, k⟩) else 0) +
        (if k'.1 + 1 = k.1 then x (some ⟨j, k'⟩) else 0) +
        (if k.1 + 1 = k'.1 then x (some ⟨j, k'⟩) else 0) := fun k' ↦ by
    by_cases hkk : k' = k
    · subst hkk
      rw [S.resolutionGraph_interMatrix_leg_diag]; simp only [↓reduceIte, Int.cast_neg]
      simp [mul_comm]
    · have hne : (⟨j, k'⟩ : Σ i : Fin ν, Fin (S.legLen i)) ≠ ⟨j, k⟩ := fun h ↦
        hkk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [S.resolutionGraph_interMatrix_leg_ne hne]
      by_cases hl : k'.1 + 1 = k.1
      · have hr : ¬ (k.1 + 1 = k'.1) := by omega
        simp [hkk, hl, hr]
      · by_cases hr : k.1 + 1 = k'.1
        · simp [hkk, hl, hr]
        · simp [hkk, hl, hr]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_diag : (∑ k' : Fin (S.legLen j),
      if k' = k then -((S.legExpand j)[k.1]'hkLt : ℚ) * x (some ⟨j, k⟩) else 0) =
      -((S.legExpand j)[k.1]'hkLt : ℚ) * x (some ⟨j, k⟩) := by simp
  have hsum_left : (∑ k' : Fin (S.legLen j), if k'.1 + 1 = k.1 then x (some ⟨j, k'⟩) else 0) =
      if h0 : k.1 = 0 then 0 else x (some ⟨j, ⟨k.1 - 1, by omega⟩⟩) := by
    by_cases h0 : k.1 = 0
    · rw [dite_eq_left h0]
      exact Finset.sum_eq_zero fun k' _ ↦ by simp [h0]
    · rw [dite_eq_right h0]
      rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      · intro k' _ hk'
        have hne : k'.1 + 1 ≠ k.1 := fun heq ↦ hk' (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_right : (∑ k' : Fin (S.legLen j), if k.1 + 1 = k'.1 then x (some ⟨j, k'⟩) else 0) =
      if h1 : k.1 + 1 < S.legLen j then x (some ⟨j, ⟨k.1 + 1, h1⟩⟩) else 0 := by
    by_cases h1 : k.1 + 1 < S.legLen j
    · rw [dite_eq_left h1]
      rw [Finset.sum_eq_single ⟨k.1 + 1, h1⟩]
      · simp
      · intro k' _ hk'
        have hne : k.1 + 1 ≠ k'.1 := fun heq ↦ hk' (Fin.ext heq.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right h1]
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      have hne : k.1 + 1 ≠ k'.1 := by have := k'.2; omega
      simp [hne]
  rw [hsum_diag, hsum_left, hsum_right]
  by_cases h0 : k.1 = 0 <;> simp [h0] <;> ring

/-- Pairing of `Z_K - E` with the central curve `E_{v₀}` equals `2 - 2g - ν`. -/
theorem interQ_canonicalCycle_sub_reducedCycle_central :
    S.resolutionGraph.interQ
        (S.resolutionGraph.canonicalCycle - ofCycle (reducedCycle Finset.univ))
        (ofCycle (basisCycle S.centralVertex)) =
      (2 - 2 * (S.centralGenus : ℚ)) - (ν : ℚ) := by
  rw [S.resolutionGraph.interQ_sub_left, S.resolutionGraph.interQ_canonicalCycle_basisCycle,
    S.interQ_basisCycle_central]
  rw [S.resolutionGraph_interMatrix_central_central, centralVertex_def,
    S.resolutionGraph_genus_none]
  simp only [ofCycle_apply, reducedCycle_apply, Finset.mem_univ, ↓reduceIte, Int.cast_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- Pairing of `Z_K - E` with any leg curve `E_{j, k}` equals `0` at interior leg vertices
(`k + 1 < legLen j`) and `1` at end leg vertices (`k + 1 = legLen j`). -/
theorem interQ_canonicalCycle_sub_reducedCycle_leg (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.interQ
        (S.resolutionGraph.canonicalCycle - ofCycle (reducedCycle Finset.univ))
        (ofCycle (basisCycle (some ⟨j, k⟩))) =
      if k.1 + 1 < S.legLen j then 0 else 1 := by
  rw [S.resolutionGraph.interQ_sub_left, S.resolutionGraph.interQ_canonicalCycle_basisCycle,
    S.interQ_basisCycle_leg, S.resolutionGraph_interMatrix_leg_diag,
    S.resolutionGraph_genus_some]
  simp only [ofCycle_apply, reducedCycle_apply, Finset.mem_univ, ↓reduceIte, Int.cast_one,
    Nat.cast_zero, mul_zero, sub_zero, mul_one, Int.cast_add, Int.cast_neg, Int.cast_ofNat]
  split_ifs <;> ring

/-- For every non-central vertex `v ≠ v₀`, `(Z_K - E, E_v) ≥ 0`. -/
theorem interQ_canonicalCycle_sub_reducedCycle_nonneg_of_ne_central
    {v : SeifertStarVertex S.legLen} (hv : v ≠ S.centralVertex) :
    0 ≤ S.resolutionGraph.interQ
      (S.resolutionGraph.canonicalCycle - ofCycle (reducedCycle Finset.univ))
      (ofCycle (basisCycle v)) := by
  cases v with
  | none => exact absurd rfl hv
  | some p =>
    rcases p with ⟨j, k⟩
    rw [S.interQ_canonicalCycle_sub_reducedCycle_leg j k]
    split_ifs <;> norm_num

end ResolutionGraphConstruction

section ContinuantClosedForms

variable {ν : ℕ} (S : SeifertStarGraph ν)

private lemma minusContinuant_drop_recurrence (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    TauCeti.minusContinuant (l.drop k) -
        l[k] * TauCeti.minusContinuant (l.drop (k + 1)) +
        (if k + 1 < l.length then TauCeti.minusContinuant (l.drop (k + 2)) else 0) = 0 := by
  by_cases h1 : k + 1 < l.length
  · rw [ite_eq_left h1, List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons h1,
      TauCeti.minusContinuant_cons_cons]
    ring
  · rw [ite_eq_right h1]
    have hdrop1 : l.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hdrop0 : l.drop k = [l[k]] := by rw [List.drop_eq_getElem_cons hk, hdrop1]
    rw [hdrop0, hdrop1, TauCeti.minusContinuant_singleton, TauCeti.minusContinuant_nil]
    ring

private lemma minusContinuant_take_recurrence (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    (if k = 0 then 0 else TauCeti.minusContinuant (l.take (k - 1))) -
        l[k] * TauCeti.minusContinuant (l.take k) +
        TauCeti.minusContinuant (l.take (k + 1)) = 0 := by
  by_cases h0 : k = 0
  · subst h0
    have htake1 : l.take 1 = [l[0]] := by
      cases l with
      | nil => simp at hk
      | cons a rest => simp
    simp [htake1]
  · rw [ite_eq_right h0]
    have hrev1 : (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
      rw [List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have hk1 : k - 1 < l.length := by omega
    have htakek : l.take k = l.take (k - 1) ++ [l[k - 1]] := by
      have heq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [heq]
      exact List.take_succ_eq_append_getElem hk1
    have hrev0 : (l.take k).reverse = l[k - 1] :: (l.take (k - 1)).reverse := by
      rw [htakek, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [← TauCeti.minusContinuant_reverse (l.take (k + 1)), hrev1,
      ← TauCeti.minusContinuant_reverse (l.take k), hrev0,
      TauCeti.minusContinuant_cons_cons, TauCeti.minusContinuant_reverse]
    ring

private def dualBasisCentralVec : SeifertStarVertex S.legLen → ℚ
  | none => 1 / (-S.orbifoldEuler)
  | some ⟨j, k⟩ =>
      (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) /
        (S.α j : ℚ) / (-S.orbifoldEuler)

private lemma dualBasis_centralVertex_eq_vec :
    S.resolutionGraph.dualBasis S.centralVertex = S.dualBasisCentralVec := by
  refine S.resolutionGraph.eq_of_forall_interQ_basisCycle_eq fun v ↦ ?_
  rw [S.resolutionGraph.interQ_dualBasis_basisCycle]
  have he_ne : S.orbifoldEuler ≠ 0 := S.orbifoldEuler_ne_zero
  cases v with
  | none =>
    rw [← centralVertex_def, ite_eq_left rfl, S.interQ_basisCycle_central]
    have hleg0 : ∀ j : Fin ν,
        S.dualBasisCentralVec (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) =
          (S.ω j : ℚ) / (S.α j : ℚ) / (-S.orbifoldEuler) := fun j ↦ by
      simp only [dualBasisCentralVec, zero_add]
      rw [List.drop_one, S.minusContinuant_tail_legExpand j, Int.cast_natCast]
    simp_rw [hleg0, ← Finset.sum_div]
    simp only [dualBasisCentralVec]
    have heq : -(S.b₀ : ℚ) * (1 / -S.orbifoldEuler) +
        (∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ)) / -S.orbifoldEuler =
        S.orbifoldEuler / (-S.orbifoldEuler) := by
      rw [orbifoldEuler_def]; field_simp; ring
    rw [heq, div_neg, div_self he_ne]
  | some p =>
    rcases p with ⟨j, k⟩
    rw [ite_eq_right (by simp [centralVertex_def]), S.interQ_basisCycle_leg]
    have hα_ne : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
    have hleft :
        (if k.1 = 0 then S.dualBasisCentralVec none
          else S.dualBasisCentralVec (some ⟨j, ⟨k.1 - 1, by omega⟩⟩)) =
        (TauCeti.minusContinuant ((S.legExpand j).drop k.1) : ℚ) /
          (S.α j : ℚ) / (-S.orbifoldEuler) := by
      by_cases h0 : k.1 = 0
      · rw [ite_eq_left h0, h0, List.drop_zero, S.minusContinuant_legExpand j, Int.cast_natCast]
        simp only [dualBasisCentralVec]; field_simp
      · rw [ite_eq_right h0]
        simp only [dualBasisCentralVec, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hright :
        (if h1 : k.1 + 1 < S.legLen j
          then S.dualBasisCentralVec (some ⟨j, ⟨k.1 + 1, h1⟩⟩) else 0) =
        (if k.1 + 1 < S.legLen j
          then (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 2)) : ℚ) else 0) /
          (S.α j : ℚ) / (-S.orbifoldEuler) := by
      by_cases h1 : k.1 + 1 < S.legLen j <;> simp [h1, dualBasisCentralVec]
    rw [hleft, hright]
    simp only [dualBasisCentralVec]
    let hkLt : k.1 < (S.legExpand j).length := Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm
    have hrec := congrArg (Int.cast : ℤ → ℚ) (minusContinuant_drop_recurrence (S.legExpand j) hkLt)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ),
      Int.cast_zero, S.length_legExpand j] at hrec
    have hfactor :
        (TauCeti.minusContinuant ((S.legExpand j).drop k.1) : ℚ) / (S.α j : ℚ) / -S.orbifoldEuler -
          ((S.legExpand j)[k.1]'hkLt : ℚ) *
            ((TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) /
              (S.α j : ℚ) / -S.orbifoldEuler) +
          (if k.1 + 1 < S.legLen j
            then (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 2)) : ℚ) else 0) /
            (S.α j : ℚ) / -S.orbifoldEuler =
        ((TauCeti.minusContinuant ((S.legExpand j).drop k.1) : ℚ) -
          ((S.legExpand j)[k.1]'hkLt : ℚ) *
            (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) +
          (if k.1 + 1 < S.legLen j
            then (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 2)) : ℚ) else 0)) /
          ((S.α j : ℚ) * (-S.orbifoldEuler)) := by
      field_simp; ring
    rw [hfactor, hrec, zero_div]

/-- The central coordinate of `E_{v₀}^*` equals `1 / (-e)`. -/
theorem dualBasis_centralVertex_apply_central :
    S.resolutionGraph.dualBasis S.centralVertex S.centralVertex = 1 / (-S.orbifoldEuler) := by
  rw [S.dualBasis_centralVertex_eq_vec, centralVertex_def]; rfl

/-- The central coordinate of `E_{v₀}^*` equals `(∏_j α_j) / |H|`. -/
theorem dualBasis_centralVertex_apply_central_eq_div_discriminantOrder :
    S.resolutionGraph.dualBasis S.centralVertex S.centralVertex =
      (∏ j : Fin ν, (S.α j : ℚ)) / S.discriminantOrder := by
  rw [S.dualBasis_centralVertex_apply_central, discriminantOrder_def]
  have hprod : (∏ j : Fin ν, (S.α j : ℚ)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (S.α_pos j)).ne'
  field_simp

/-- The leg coordinate of `E_{v₀}^*` at `some ⟨j, k⟩` equals
`minusContinuant ((S.legExpand j).drop (k + 1)) / (α_j * (-e))`. -/
theorem dualBasis_centralVertex_apply_leg (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.dualBasis S.centralVertex (some ⟨j, k⟩) =
      (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) /
        (S.α j : ℚ) / (-S.orbifoldEuler) := by
  rw [S.dualBasis_centralVertex_eq_vec]; rfl

/-- The canonical integral central cycle `F = 𝔬 E_{v₀}^*`, given explicitly by `α = lcm_j α_j`
at the central vertex and `K((legExpand j).drop (k + 1)) * (α / α_j)` on leg `j`. -/
def centralCycle : ExceptionalCycle (SeifertStarVertex S.legLen)
  | none => (S.alphaLcm : ℤ)
  | some ⟨j, k⟩ =>
      TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) * ((S.alphaLcm / S.α j : ℕ) : ℤ)

@[simp, grind =] theorem centralCycle_apply_central :
    S.centralCycle S.centralVertex = (S.alphaLcm : ℤ) := by rfl

@[simp, grind =] theorem centralCycle_apply_leg (j : Fin ν) (k : Fin (S.legLen j)) :
    S.centralCycle (some ⟨j, k⟩) =
      TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) *
        ((S.alphaLcm / S.α j : ℕ) : ℤ) := by rfl

/-- Exact rational identity `ofCycle S.centralCycle = (S.centralOrderNat : ℚ) • E_{v₀}^*`. -/
theorem ofCycle_centralCycle :
    ofCycle S.centralCycle =
      (S.centralOrderNat : ℚ) • S.resolutionGraph.dualBasis S.centralVertex := by
  have he_ne : S.orbifoldEuler ≠ 0 := S.orbifoldEuler_ne_zero
  ext v
  simp only [ofCycle_apply, Pi.smul_apply, smul_eq_mul, S.centralOrderNat_cast_eq, centralOrder_def]
  cases v with
  | none =>
    rw [← centralVertex_def, S.centralCycle_apply_central,
      S.dualBasis_centralVertex_apply_central, Int.cast_natCast]
    field_simp
  | some p =>
    rcases p with ⟨j, k⟩
    rw [S.centralCycle_apply_leg, S.dualBasis_centralVertex_apply_leg]
    have hα_ne : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (S.dvd_alphaLcm j) hα_ne]
    field_simp

/-- Multiplying `E_{v₀}^*` by `S.centralOrderNat` produces an integral cycle. -/
theorem centralOrderNat_smul_dualBasis_isIntegral :
    IsIntegralCycle ((S.centralOrderNat : ℚ) • S.resolutionGraph.dualBasis S.centralVertex) := by
  rw [← S.ofCycle_centralCycle]
  exact isIntegralCycle_ofCycle S.centralCycle

/-- Exact integrality characterization for natural multiples of `E_{v₀}^*`:
`(n : ℚ) • E_{v₀}^*` is integral if and only if `S.centralOrderNat ∣ n`. -/
theorem isIntegralCycle_nat_smul_dualBasis_iff (n : ℕ) :
    IsIntegralCycle ((n : ℚ) • S.resolutionGraph.dualBasis S.centralVertex) ↔
      S.centralOrderNat ∣ n := by
  refine ⟨fun hint ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hint S.centralVertex
    simp only [Pi.smul_apply, smul_eq_mul, S.dualBasis_centralVertex_apply_central] at hm
    have he_pos : 0 < -S.orbifoldEuler := S.neg_orbifoldEuler_pos
    have hm_nn : 0 ≤ m := by
      have hmQ : (0 : ℚ) ≤ (m : ℚ) := by
        rw [← hm]; exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg zero_le_one he_pos.le)
      exact_mod_cast hmQ
    set mN : ℕ := m.toNat
    have hmN : (mN : ℤ) = m := Int.toNat_of_nonneg hm_nn
    have hα_dvd : ∀ j : Fin ν, S.α j ∣ mN := fun j ↦ by
      have hlen : 0 < S.legLen j := S.legLen_pos j
      let endIdx : Fin (S.legLen j) := ⟨S.legLen j - 1, by omega⟩
      obtain ⟨r, hr⟩ := hint (some ⟨j, endIdx⟩)
      simp only [Pi.smul_apply, smul_eq_mul, S.dualBasis_centralVertex_apply_leg] at hr
      have hdrop : (S.legExpand j).drop (endIdx.1 + 1) = [] :=
        List.drop_eq_nil_of_le (by rw [S.length_legExpand j]; dsimp [endIdx]; omega)
      rw [hdrop, TauCeti.minusContinuant_nil, Int.cast_one] at hr
      have hdiv : (n : ℚ) * (1 / (S.α j : ℚ) / -S.orbifoldEuler) = (mN : ℚ) / (S.α j : ℚ) := by
        have hmnQ : (n : ℚ) * (1 / -S.orbifoldEuler) = (mN : ℚ) := by
          rw [hm, ← hmN, Int.cast_natCast]
        have hα_ne : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
        calc (n : ℚ) * (1 / (S.α j : ℚ) / -S.orbifoldEuler)
            = ((n : ℚ) * (1 / -S.orbifoldEuler)) / (S.α j : ℚ) := by field_simp
          _ = (mN : ℚ) / (S.α j : ℚ) := by rw [hmnQ]
      rw [hdiv] at hr
      have hr_nn : 0 ≤ r := by
        have hrQ : (0 : ℚ) ≤ (r : ℚ) := by
          rw [← hr]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact_mod_cast hrQ
      set rN : ℕ := r.toNat
      have hrN : (rN : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hmulQ : (mN : ℚ) = (S.α j : ℚ) * (rN : ℚ) := by
        have hα_ne : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
        have hr' : (mN : ℚ) / (S.α j : ℚ) = (rN : ℚ) := by rw [hr, ← hrN, Int.cast_natCast]
        exact (div_eq_iff hα_ne).mp hr' |>.trans (mul_comm _ _)
      exact ⟨rN, by exact_mod_cast hmulQ⟩
    have hlcm_dvd : S.alphaLcm ∣ mN := Finset.lcm_dvd fun j _ ↦ hα_dvd j
    obtain ⟨t, ht⟩ := hlcm_dvd
    have hn_eqQ : (n : ℚ) = (S.centralOrderNat : ℚ) * (t : ℚ) := by
      rw [S.centralOrderNat_cast_eq, centralOrder_def]
      have h1 : (n : ℚ) * (1 / -S.orbifoldEuler) = (mN : ℚ) := by
        rw [hm, ← hmN, Int.cast_natCast]
      have hm' : (n : ℚ) = (-S.orbifoldEuler) * (mN : ℚ) := by
        rw [← h1, mul_one_div, mul_div_cancel₀ _ he_pos.ne']
      rw [hm', ht, Nat.cast_mul]; ring
    exact ⟨t, by exact_mod_cast hn_eqQ⟩
  · rintro ⟨t, rfl⟩
    rw [mul_comm, Nat.cast_mul, mul_smul]
    have hcast : ((t : ℚ) • ((S.centralOrderNat : ℚ) • S.resolutionGraph.dualBasis S.centralVertex))
        = (t : ℤ) • ((S.centralOrderNat : ℚ) • S.resolutionGraph.dualBasis S.centralVertex) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    rw [hcast]
    exact S.centralOrderNat_smul_dualBasis_isIntegral.zsmul (t : ℤ)

/-- The additive order of `[E_{v₀}^*]` in the discriminant group `H = L' / L` equals
`S.centralOrderNat` (`𝔬 = |e| * α`). -/
theorem addOrderOf_dualBasis_centralVertex :
    addOrderOf
        (QuotientAddGroup.mk (s := S.resolutionGraph.integralSubgroup)
          ⟨S.resolutionGraph.dualBasis S.centralVertex,
            S.resolutionGraph.dualBasis_mem_dualLattice S.centralVertex⟩) =
      S.centralOrderNat := by
  refine addOrderOf_eq_iff S.centralOrderNat_pos |>.mpr ⟨?_, fun m hm_lt hm_pos hzero ↦ ?_⟩
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AlgebraicGeometry.ResolutionGraph.mem_integralSubgroup]
    change IsIntegralCycle (S.centralOrderNat • S.resolutionGraph.dualBasis S.centralVertex)
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact S.centralOrderNat_smul_dualBasis_isIntegral
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AlgebraicGeometry.ResolutionGraph.mem_integralSubgroup] at hzero
    change IsIntegralCycle (m • S.resolutionGraph.dualBasis S.centralVertex) at hzero
    rw [← Nat.cast_smul_eq_nsmul ℚ, S.isIntegralCycle_nat_smul_dualBasis_iff] at hzero
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hm_pos hzero) hm_lt

/-- Exact intersection pairing of `F = S.centralCycle` with every basis curve `E_v`. -/
theorem interQ_centralCycle_basisCycle (v : SeifertStarVertex S.legLen) :
    S.resolutionGraph.interQ (ofCycle S.centralCycle) (ofCycle (basisCycle v)) =
      if v = S.centralVertex then -(S.centralOrderNat : ℚ) else 0 := by
  rw [S.ofCycle_centralCycle, S.resolutionGraph.interQ_smul_left,
    S.resolutionGraph.interQ_dualBasis_basisCycle]
  split_ifs <;> ring

/-- The integral central cycle `F = 𝔬 E_{v₀}^*` lies in the integral Lipman cone `𝒮`. -/
theorem centralCycle_mem_lipmanCone : S.centralCycle ∈ S.resolutionGraph.lipmanCone := by
  rw [← S.resolutionGraph.ofCycle_mem_ratLipmanCone_iff]
  intro v
  rw [S.interQ_centralCycle_basisCycle]
  split_ifs
  · exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Every coordinate of `S.centralCycle` is strictly positive (`0 < F v`). -/
theorem centralCycle_pos (v : SeifertStarVertex S.legLen) : 0 < S.centralCycle v := by
  have hq : (0 : ℚ) < (S.centralCycle v : ℚ) := by
    change (0 : ℚ) < ofCycle S.centralCycle v
    rw [S.ofCycle_centralCycle, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr S.centralOrderNat_pos)
      (S.resolutionGraph.dualBasis_pos_of_isConnected S.resolutionGraph_isConnected
        S.centralVertex v)
  exact_mod_cast hq

/-- `S.centralCycle` is nonzero. -/
theorem centralCycle_ne_zero : S.centralCycle ≠ 0 := fun h0 ↦ by
  have h := S.centralCycle_pos S.centralVertex
  rw [h0] at h
  exact lt_irrefl 0 h

private def canonicalCycleVec : SeifertStarVertex S.legLen → ℚ
  | none => 1 + S.logDiscrepancyNeg
  | some ⟨j, k⟩ =>
      1 + S.logDiscrepancyNeg *
          (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) / (S.α j : ℚ) -
        (TauCeti.minusContinuant ((S.legExpand j).take k.1) : ℚ) / (S.α j : ℚ)

private lemma canonicalCycle_eq_vec : S.resolutionGraph.canonicalCycle = S.canonicalCycleVec := by
  refine S.resolutionGraph.eq_of_forall_interQ_basisCycle_eq fun v ↦ ?_
  let w : SeifertStarVertex S.legLen → ℚ := fun u ↦ match u with
    | none => S.logDiscrepancyNeg
    | some ⟨j, k⟩ =>
        S.logDiscrepancyNeg *
            (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) / (S.α j : ℚ) -
          (TauCeti.minusContinuant ((S.legExpand j).take k.1) : ℚ) / (S.α j : ℚ)
  have hsub : S.canonicalCycleVec = ofCycle (reducedCycle Finset.univ) + w := by
    ext u
    cases u with
    | none => simp [canonicalCycleVec, w]
    | some p => rcases p with ⟨j, k⟩; simp [canonicalCycleVec, w]; ring
  suffices hw : S.resolutionGraph.interQ w (ofCycle (basisCycle v)) =
      S.resolutionGraph.interQ
        (S.resolutionGraph.canonicalCycle - ofCycle (reducedCycle Finset.univ))
        (ofCycle (basisCycle v)) by
    rw [hsub, S.resolutionGraph.interQ_add_left, hw, S.resolutionGraph.interQ_sub_left]; ring
  cases v with
  | none =>
    rw [← centralVertex_def, S.interQ_canonicalCycle_sub_reducedCycle_central,
      S.interQ_basisCycle_central]
    have hleg0 : ∀ j : Fin ν,
        w (some ⟨j, ⟨0, S.legLen_pos j⟩⟩) =
          S.logDiscrepancyNeg * (S.ω j : ℚ) / (S.α j : ℚ) - 1 / (S.α j : ℚ) := fun j ↦ by
      simp only [w, zero_add, List.take_zero, TauCeti.minusContinuant_nil, Int.cast_one]
      rw [List.drop_one, S.minusContinuant_tail_legExpand j, Int.cast_natCast]
    simp_rw [hleg0, Finset.sum_sub_distrib]
    have hmul_sum : (∑ j : Fin ν, S.logDiscrepancyNeg * (S.ω j : ℚ) / (S.α j : ℚ)) =
        S.logDiscrepancyNeg * ∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_chi : (∑ j : Fin ν, ((S.α j : ℚ) - 1) / (S.α j : ℚ)) +
        (∑ j : Fin ν, 1 / (S.α j : ℚ)) = (ν : ℚ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin ν, ((S.α j : ℚ) - 1) / (S.α j : ℚ) + 1 / (S.α j : ℚ) = 1 := fun j ↦ by
        have hα : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
        field_simp; ring
      simp_rw [h1]; simp
    have hre : -(S.b₀ : ℚ) * S.logDiscrepancyNeg +
        S.logDiscrepancyNeg * (∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ)) = S.orbifoldChi := by
      calc -(S.b₀ : ℚ) * S.logDiscrepancyNeg +
              S.logDiscrepancyNeg * (∑ j : Fin ν, (S.ω j : ℚ) / (S.α j : ℚ))
          = S.logDiscrepancyNeg * S.orbifoldEuler := by rw [orbifoldEuler_def]; ring
        _ = S.orbifoldChi := div_mul_cancel₀ _ S.orbifoldEuler_ne_zero
    simp only [w]
    rw [hmul_sum, ← add_sub_assoc, hre, orbifoldChi_def]
    push_cast; linarith
  | some p =>
    rcases p with ⟨j, k⟩
    rw [S.interQ_canonicalCycle_sub_reducedCycle_leg j k, S.interQ_basisCycle_leg]
    have hα_ne : (S.α j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.α_pos j).ne'
    have hleft :
        (if k.1 = 0 then w none else w (some ⟨j, ⟨k.1 - 1, by omega⟩⟩)) =
        S.logDiscrepancyNeg * (TauCeti.minusContinuant ((S.legExpand j).drop k.1) : ℚ) /
            (S.α j : ℚ) -
          (if k.1 = 0 then 0 else (TauCeti.minusContinuant ((S.legExpand j).take (k.1 - 1)) : ℚ)) /
            (S.α j : ℚ) := by
      by_cases h0 : k.1 = 0
      · rw [ite_eq_left h0, ite_eq_left h0, h0, List.drop_zero, S.minusContinuant_legExpand j,
          Int.cast_natCast]
        simp only [w]; field_simp; ring
      · rw [ite_eq_right h0, ite_eq_right h0]
        simp only [w, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    have hright :
        (if h1 : k.1 + 1 < S.legLen j then w (some ⟨j, ⟨k.1 + 1, h1⟩⟩) else 0) =
        S.logDiscrepancyNeg *
            (if k.1 + 1 < S.legLen j
              then (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 2)) : ℚ) else 0) /
            (S.α j : ℚ) -
          (if k.1 + 1 < S.legLen j
            then (TauCeti.minusContinuant ((S.legExpand j).take (k.1 + 1)) : ℚ) else 0) /
            (S.α j : ℚ) := by
      by_cases h1 : k.1 + 1 < S.legLen j <;> simp [h1, w]
    rw [hleft, hright]
    simp only [w]
    let hkLt : k.1 < (S.legExpand j).length := Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm
    have hdrop := congrArg (Int.cast : ℤ → ℚ) (minusContinuant_drop_recurrence (S.legExpand j) hkLt)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ),
      Int.cast_zero, S.length_legExpand j] at hdrop
    have htake := congrArg (Int.cast : ℤ → ℚ) (minusContinuant_take_recurrence (S.legExpand j) hkLt)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ),
      Int.cast_zero] at htake
    set q0 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).drop k.1) : ℚ)
    set q1 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ)
    set q2 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 2)) : ℚ)
    set p0 : ℚ :=
      if k.1 = 0 then 0 else (TauCeti.minusContinuant ((S.legExpand j).take (k.1 - 1)) : ℚ)
    set p1 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).take k.1) : ℚ)
    set p2 : ℚ := (TauCeti.minusContinuant ((S.legExpand j).take (k.1 + 1)) : ℚ)
    set bk : ℚ := ((S.legExpand j)[k.1]'hkLt : ℚ)
    by_cases h1 : k.1 + 1 < S.legLen j
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
      rw [ite_eq_left h1] at hdrop
      have hcomb :
          S.logDiscrepancyNeg * q0 / (S.α j : ℚ) - p0 / (S.α j : ℚ) -
            bk * (S.logDiscrepancyNeg * q1 / (S.α j : ℚ) - p1 / (S.α j : ℚ)) +
            (S.logDiscrepancyNeg * q2 / (S.α j : ℚ) - p2 / (S.α j : ℚ)) =
          (S.logDiscrepancyNeg * (q0 - bk * q1 + q2) - (p0 - bk * p1 + p2)) / (S.α j : ℚ) := by
        field_simp; ring
      rw [hcomb, hdrop, htake]; ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
      rw [ite_eq_right h1] at hdrop
      have hp2 : p2 = (S.α j : ℚ) := by
        dsimp only [p2]
        rw [List.take_of_length_le (by rw [S.length_legExpand j]; have := k.2; omega),
          S.minusContinuant_legExpand j, Int.cast_natCast]
      rw [hp2] at htake
      have hcomb :
          S.logDiscrepancyNeg * q0 / (S.α j : ℚ) - p0 / (S.α j : ℚ) -
            bk * (S.logDiscrepancyNeg * q1 / (S.α j : ℚ) - p1 / (S.α j : ℚ)) +
            (S.logDiscrepancyNeg * 0 / (S.α j : ℚ) - 0 / (S.α j : ℚ)) =
          (S.logDiscrepancyNeg * (q0 - bk * q1 + 0) - (p0 - bk * p1 + (S.α j : ℚ)) +
            (S.α j : ℚ)) / (S.α j : ℚ) := by
        field_simp; ring
      rw [hcomb, hdrop, htake]; field_simp; ring

/-- The central coordinate `k₀` of the canonical cycle `Z_K` equals `1 + 𝔯 = 1 + χ / e`. -/
theorem canonicalCycle_apply_central :
    S.resolutionGraph.canonicalCycle S.centralVertex = 1 + S.logDiscrepancyNeg := by
  rw [S.canonicalCycle_eq_vec, centralVertex_def]; rfl

/-- The leg coordinate of the canonical cycle `Z_K` at `some ⟨j, k⟩` equals
`1 + 𝔯 * K((legExpand j).drop (k + 1)) / α_j - K((legExpand j).take k) / α_j`. -/
theorem canonicalCycle_apply_leg (j : Fin ν) (k : Fin (S.legLen j)) :
    S.resolutionGraph.canonicalCycle (some ⟨j, k⟩) =
      1 + S.logDiscrepancyNeg *
          (TauCeti.minusContinuant ((S.legExpand j).drop (k.1 + 1)) : ℚ) / (S.α j : ℚ) -
        (TauCeti.minusContinuant ((S.legExpand j).take k.1) : ℚ) / (S.α j : ℚ) := by
  rw [S.canonicalCycle_eq_vec]; rfl

private lemma det_sigma_blockDiagonal :
    ∀ {r : ℕ} (len : Fin r → ℕ) (B : ∀ i : Fin r, Matrix (Fin (len i)) (Fin (len i)) ℤ),
      (Matrix.of fun (a b : Σ i : Fin r, Fin (len i)) ↦
        if h : a.1 = b.1 then B a.1 a.2 (h ▸ b.2) else 0).det =
        ∏ i : Fin r, (B i).det
  | 0, len, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have : IsEmpty (Σ i : Fin 0, Fin (len i)) := ⟨fun x ↦ Fin.elim0 x.1⟩
    exact Matrix.det_isEmpty
  | r + 1, len, B => by
    let e : (Σ i : Fin (r + 1), Fin (len i)) ≃
        Fin (len 0) ⊕ (Σ i : Fin r, Fin (len i.succ)) :=
      { toFun := fun ⟨i, k⟩ ↦
          Fin.cases
            (motive := fun j ↦ Fin (len j) → Fin (len 0) ⊕ (Σ i' : Fin r, Fin (len i'.succ)))
            Sum.inl (fun i' k' ↦ Sum.inr ⟨i', k'⟩) i k
        invFun := fun
          | Sum.inl k => ⟨0, k⟩
          | Sum.inr ⟨i', k'⟩ => ⟨i'.succ, k'⟩
        left_inv := fun ⟨i, k⟩ ↦ by
          cases i using Fin.cases with
          | zero => rfl
          | succ i' => rfl
        right_inv := fun x ↦ by rcases x with k | ⟨i', k'⟩ <;> rfl }
    let M : Matrix (Σ i : Fin (r + 1), Fin (len i)) (Σ i : Fin (r + 1), Fin (len i)) ℤ :=
      Matrix.of fun a b ↦ if h : a.1 = b.1 then B a.1 a.2 (h ▸ b.2) else 0
    let Mtail : Matrix (Σ i : Fin r, Fin (len i.succ)) (Σ i : Fin r, Fin (len i.succ)) ℤ :=
      Matrix.of fun a b ↦ if h : a.1 = b.1 then B a.1.succ a.2 (h ▸ b.2) else 0
    have hsub : M.submatrix e.symm e.symm = Matrix.fromBlocks (B 0) 0 0 Mtail := by
      ext x y
      rcases x with k₁ | ⟨i₁, k₁⟩ <;> rcases y with k₂ | ⟨i₂, k₂⟩
      · simp [M, e]
      · simp [M, e, (Fin.succ_ne_zero i₂).symm]
      · simp [M, e, Fin.succ_ne_zero i₁]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, M, Mtail, Matrix.of_apply, e]
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · have hne : i₁.succ ≠ i₂.succ := fun h ↦ hi (Fin.succ_injective _ h)
          simp [hi, hne]
    calc M.det = (M.submatrix e.symm e.symm).det := (Matrix.det_submatrix_equiv_self e.symm M).symm
      _ = (Matrix.fromBlocks (B 0) 0 0 Mtail).det := by rw [hsub]
      _ = (B 0).det * Mtail.det := Matrix.det_fromBlocks_zero₂₁ _ _ _
      _ = (B 0).det * ∏ i : Fin r, (B i.succ).det := by
            rw [det_sigma_blockDiagonal (fun i ↦ len i.succ) (fun i ↦ B i.succ)]
      _ = ∏ i : Fin (r + 1), (B i).det := (Fin.prod_univ_succ (fun i ↦ (B i).det)).symm

private lemma adjugate_neg_interMatrix_central :
    (-S.resolutionGraph.interMatrix).adjugate S.centralVertex S.centralVertex =
      ∏ j : Fin ν, (S.α j : ℤ) := by
  let M : Matrix (SeifertStarVertex S.legLen) (SeifertStarVertex S.legLen) ℤ :=
    -S.resolutionGraph.interMatrix
  change M.adjugate none none = ∏ j : Fin ν, (S.α j : ℤ)
  rw [Matrix.adjugate_apply]
  let e : SeifertStarVertex S.legLen ≃ Unit ⊕ (Σ j : Fin ν, Fin (S.legLen j)) :=
    Equiv.optionEquivSumPUnit _ |>.trans (Equiv.sumComm _ _)
  let hkLt : ∀ (j : Fin ν) (k : Fin (S.legLen j)), k.1 < (S.legExpand j).length :=
    fun j k ↦ Nat.lt_of_lt_of_eq k.2 (S.length_legExpand j).symm
  let B : ∀ j : Fin ν, Matrix (Fin (S.legLen j)) (Fin (S.legLen j)) ℤ := fun j ↦
    -(TauCeti.linearPlumbing
      (fun k : Fin (S.legLen j) ↦ -(S.legExpand j)[k.1]'(hkLt j k))).intersectionMatrix
  let Mlegs : Matrix (Σ j : Fin ν, Fin (S.legLen j)) (Σ j : Fin ν, Fin (S.legLen j)) ℤ :=
    Matrix.of fun a b ↦ if h : a.1 = b.1 then B a.1 a.2 (h ▸ b.2) else 0
  let C : Matrix (Σ j : Fin ν, Fin (S.legLen j)) Unit ℤ :=
    Matrix.of fun a _ ↦ M (some a) none
  have hsub : (M.updateRow none (Pi.single none 1)).submatrix e.symm e.symm =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 C Mlegs := by
    ext x y
    rcases x with ⟨⟩ | ⟨j₁, k₁⟩ <;> rcases y with ⟨⟩ | ⟨j₂, k₂⟩
    · simp [e]
    · simp [e]
    · simp [e, C]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, Equiv.symm_trans_apply,
        Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr, Equiv.optionEquivSumPUnit_symm_inl,
        Matrix.updateRow_ne (Option.some_ne_none _), Mlegs, Matrix.of_apply, M, Matrix.neg_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceDIte, B, Matrix.neg_apply]
        congr 1
        by_cases hk : k₁ = k₂
        · subst hk
          rw [S.resolutionGraph_interMatrix_leg_diag,
            TauCeti.PlumbingGraph.intersectionMatrix_diag, TauCeti.linearPlumbing_weight]
        · have hne : (⟨j₁, k₁⟩ : Σ i : Fin ν, Fin (S.legLen i)) ≠ ⟨j₁, k₂⟩ := fun h ↦
            hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          rw [S.resolutionGraph_interMatrix_leg_ne hne,
            TauCeti.PlumbingGraph.intersectionMatrix_apply_of_ne _ hk]
          exact if_congr (by simp [TauCeti.linearPlumbing_adj]) rfl rfl
      · rw [dite_eq_right hj]
        have hne : (⟨j₁, k₁⟩ : Σ i : Fin ν, Fin (S.legLen i)) ≠ ⟨j₂, k₂⟩ := fun h ↦
          hj (congrArg Sigma.fst h)
        rw [S.resolutionGraph_interMatrix_leg_ne hne, ite_eq_right (fun h ↦ hj h.1), neg_zero]
  have hdetB : ∀ j : Fin ν, (B j).det = (S.α j : ℤ) := fun j ↦ by
    dsimp only [B]
    rw [TauCeti.det_neg_linearPlumbing_intersectionMatrix]
    have hofFn : List.ofFn (fun k : Fin (S.legLen j) ↦ -(-(S.legExpand j)[k.1]'(hkLt j k))) =
        S.legExpand j :=
      List.ext_getElem (by simp [S.length_legExpand j]) fun i _ _ ↦ by simp
    rw [hofFn, S.minusContinuant_legExpand j]
  calc (M.updateRow none (Pi.single none 1)).det
      = ((M.updateRow none (Pi.single none 1)).submatrix e.symm e.symm).det :=
          (Matrix.det_submatrix_equiv_self e.symm _).symm
    _ = (Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 C Mlegs).det := by rw [hsub]
    _ = (1 : Matrix Unit Unit ℤ).det * Mlegs.det := Matrix.det_fromBlocks_zero₁₂ _ _ _
    _ = Mlegs.det := by rw [Matrix.det_one, one_mul]
    _ = ∏ j : Fin ν, (B j).det := det_sigma_blockDiagonal S.legLen B
    _ = ∏ j : Fin ν, (S.α j : ℤ) := Finset.prod_congr rfl fun j _ ↦ hdetB j

/-- The determinant of `-S.resolutionGraph.interMatrix` equals the positive integer
`S.discriminantOrderNat` (`|H| = |e| * ∏_j α_j`). -/
theorem det_neg_resolutionGraph_interMatrix :
    (-S.resolutionGraph.interMatrix).det = (S.discriminantOrderNat : ℤ) := by
  let M : Matrix (SeifertStarVertex S.legLen) (SeifertStarVertex S.legLen) ℤ :=
    -S.resolutionGraph.interMatrix
  let MQ : Matrix (SeifertStarVertex S.legLen) (SeifertStarVertex S.legLen) ℚ :=
    -S.resolutionGraph.interMatrix.map (Int.cast : ℤ → ℚ)
  have hMQ_eq : MQ = M.map (Int.cast : ℤ → ℚ) := by
    ext i j; simp only [MQ, M, Matrix.neg_apply, Matrix.map_apply, Int.cast_neg]
  have hMQ_det : MQ.det = (M.det : ℚ) := by
    rw [hMQ_eq]; exact ((Int.castRingHom ℚ).map_det M).symm
  have hMQ_adj : MQ.adjugate = M.adjugate.map (Int.cast : ℤ → ℚ) := by
    rw [hMQ_eq]; exact ((Int.castRingHom ℚ).map_adjugate M).symm
  have hinv_apply : MQ⁻¹ S.centralVertex S.centralVertex =
      (M.adjugate S.centralVertex S.centralVertex : ℚ) / (M.det : ℚ) := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hMQ_det, hMQ_adj, Matrix.map_apply,
      Ring.inverse_eq_inv']
    ring
  have hdb : MQ⁻¹ S.centralVertex S.centralVertex = 1 / (-S.orbifoldEuler) := by
    rw [← S.resolutionGraph.dualBasis_apply, S.dualBasis_centralVertex_apply_central]
  rw [hdb, S.adjugate_neg_interMatrix_central] at hinv_apply
  have hdet_ne : (M.det : ℚ) ≠ 0 := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
      S.resolutionGraph.isStieltjes_neg_interMatrix.isUnit
    rw [← hMQ_det]; exact hunit.ne_zero
  have he_ne : -S.orbifoldEuler ≠ 0 := S.neg_orbifoldEuler_pos.ne'
  have hdetQ : (M.det : ℚ) = (S.discriminantOrderNat : ℚ) := by
    rw [S.discriminantOrderNat_cast_eq, discriminantOrder_def]
    rw [div_eq_div_iff he_ne hdet_ne, one_mul] at hinv_apply
    rw [hinv_apply]; push_cast; ring
  exact_mod_cast hdetQ

/-- The absolute value of `det(S.resolutionGraph.interMatrix)` equals `S.discriminantOrderNat`. -/
theorem natAbs_det_resolutionGraph_interMatrix :
    S.resolutionGraph.interMatrix.det.natAbs = S.discriminantOrderNat := by
  have hneg : (-S.resolutionGraph.interMatrix).det =
      (-1) ^ Fintype.card (SeifertStarVertex S.legLen) * S.resolutionGraph.interMatrix.det :=
    Matrix.det_neg _
  rw [S.det_neg_resolutionGraph_interMatrix] at hneg
  have habs := congrArg Int.natAbs hneg
  simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul] at habs
  exact habs.symm

end ContinuantClosedForms

section LipmanConeDomination

variable {ν : ℕ} (S : SeifertStarGraph ν)

/-- **Central-vertex Lipman-cone domination**: for any rational cycle `F` orthogonal to every leg
curve (`∀ v ≠ v₀, (F, E_v) = 0`), any real parameter `c : ℝ`, and any `s ∈ 𝒮` in the integral
Lipman cone of `S.resolutionGraph`, we have `L(c) ≤ s` if and only if `L(c)_{v₀} ≤ s_{v₀}`. -/
theorem effectiveCycleAt_le_iff_central_le {F : SeifertStarVertex S.legLen → ℚ}
    (hF : ∀ v ≠ S.centralVertex, S.resolutionGraph.interQ F (ofCycle (basisCycle v)) = 0)
    (c : ℝ) {s : ExceptionalCycle (SeifertStarVertex S.legLen)}
    (hs : s ∈ S.resolutionGraph.lipmanCone) :
    S.resolutionGraph.effectiveCycleAt F c ≤ s ↔
      S.resolutionGraph.effectiveCycleAt F c S.centralVertex ≤ s S.centralVertex := by
  refine ⟨fun h ↦ h S.centralVertex, fun h0 ↦ ?_⟩
  let G := S.resolutionGraph
  let v₀ := S.centralVertex
  let r : ℝ := (s v₀ : ℝ) - ((G.canonicalCycle v₀ : ℝ) + c * (F v₀ : ℝ)) + 1
  have hr_pos : 0 < r := by
    have hlt := Int.lt_floor_add_one ((G.canonicalCycle v₀ : ℝ) + c * (F v₀ : ℝ))
    have hle : ((G.effectiveCycleAt F c v₀ : ℤ) : ℝ) ≤ (s v₀ : ℝ) := Int.cast_le.mpr h0
    simp only [AlgebraicGeometry.ResolutionGraph.effectiveCycleAt_apply] at hle
    dsimp only [r]
    linarith
  have hd_pos : (0 : ℝ) < (G.dualBasis v₀ v₀ : ℝ) := Rat.cast_pos.mpr (G.dualBasis_diag_pos v₀)
  let r' : ℝ := r / (G.dualBasis v₀ v₀ : ℝ)
  have hr'_pos : 0 < r' := div_pos hr_pos hd_pos
  let C : SeifertStarVertex S.legLen → ℝ := fun v ↦
    (s v : ℝ) - (G.canonicalCycle v : ℝ) - c * (F v : ℝ) + 1 - r' * (G.dualBasis v₀ v : ℝ)
  have hCv₀ : C v₀ = 0 := by
    dsimp only [C, r']
    rw [div_mul_cancel₀ _ hd_pos.ne']
    dsimp only [r]
    ring
  have hC_pair : ∀ v ≠ v₀, ∑ u, C u * (G.interMatrix u v : ℝ) ≤ 0 := fun v hv ↦ by
    have hsplit : (∑ u, C u * (G.interMatrix u v : ℝ)) =
        (G.inter s (basisCycle v) : ℝ) -
        (G.interQ (G.canonicalCycle - ofCycle (reducedCycle Finset.univ))
          (ofCycle (basisCycle v)) : ℝ) -
        c * (G.interQ F (ofCycle (basisCycle v)) : ℝ) -
        r' * (G.interQ (G.dualBasis v₀) (ofCycle (basisCycle v)) : ℝ) := by
      rw [G.inter_basisCycle_right, G.interQ_basisCycle_right, G.interQ_basisCycle_right,
        G.interQ_basisCycle_right]
      simp only [Pi.sub_apply, ofCycle_apply, reducedCycle_apply, Finset.mem_univ, ↓reduceIte,
        Int.cast_one, Int.cast_sum, Int.cast_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
        Rat.cast_one, Rat.cast_intCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [C]; ring
    rw [hsplit]
    have hs_le : (G.inter s (basisCycle v) : ℝ) ≤ 0 := Int.cast_nonpos.mpr (hs v)
    have hzk_ge : (0 : ℝ) ≤
        (G.interQ (G.canonicalCycle - ofCycle (reducedCycle Finset.univ))
          (ofCycle (basisCycle v)) : ℝ) :=
      Rat.cast_nonneg.mpr (S.interQ_canonicalCycle_sub_reducedCycle_nonneg_of_ne_central hv)
    have hF0 : (G.interQ F (ofCycle (basisCycle v)) : ℝ) = 0 := by rw [hF v hv, Rat.cast_zero]
    have hdb0 : (G.interQ (G.dualBasis v₀) (ofCycle (basisCycle v)) : ℝ) = 0 := by
      rw [G.interQ_dualBasis_basisCycle, ite_eq_right hv, Rat.cast_zero]
    rw [hF0, hdb0]
    linarith
  let B : Finset (SeifertStarVertex S.legLen) := Finset.univ.erase v₀
  have hC_nn_B : ∀ u : ↥B, 0 ≤ C u.1 :=
    ResolutionGraph.nonneg_of_interR_nonpos (G.restrict B) (C := fun u : ↥B ↦ C u.1) fun v ↦ by
      have hv_ne : v.1 ≠ v₀ := (Finset.mem_erase.mp v.2).1
      have hsum_eq : (∑ u : ↥B, C u.1 * (((G.restrict B).interMatrix u v : ℤ) : ℝ)) =
          ∑ u, C u * (G.interMatrix u v.1 : ℝ) := by
        simp only [AlgebraicGeometry.ResolutionGraph.restrict_interMatrix]
        rw [Finset.sum_coe_sort B (fun u ↦ C u * (G.interMatrix u v.1 : ℝ))]
        have hadd := Finset.add_sum_erase Finset.univ
          (fun u ↦ C u * (G.interMatrix u v.1 : ℝ)) (Finset.mem_univ v₀)
        rw [hCv₀, zero_mul, zero_add] at hadd
        exact hadd
      rw [hsum_eq]
      exact hC_pair v.1 hv_ne
  intro v
  have hCv : 0 ≤ C v := by
    by_cases hv : v = v₀
    · rw [hv, hCv₀]
    · exact hC_nn_B ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
  have hdb_pos : (0 : ℝ) < (G.dualBasis v₀ v : ℝ) :=
    Rat.cast_pos.mpr (G.dualBasis_pos_of_isConnected S.resolutionGraph_isConnected v₀ v)
  have hfl : ((G.effectiveCycleAt F c v : ℤ) : ℝ) ≤ (G.canonicalCycle v : ℝ) + c * (F v : ℝ) :=
    Int.floor_le _
  have hstrict : ((G.effectiveCycleAt F c v - 1 : ℤ) : ℝ) < (s v : ℝ) := by
    push_cast
    have hprod_pos : 0 < r' * (G.dualBasis v₀ v : ℝ) := mul_pos hr'_pos hdb_pos
    dsimp only [C] at hCv
    linarith
  exact Int.sub_one_lt_iff.mp (Int.cast_lt.mp hstrict)

/-- **Central-vertex Lipman-cone domination for `F = 𝔬 E_{v₀}^*`**: for every `c : ℝ` and every
`s ∈ 𝒮`, `L(c) ≤ s` if and only if `L(c)_{v₀} ≤ s_{v₀}`. -/
theorem effectiveCycleAt_centralCycle_le_iff_central_le (c : ℝ)
    {s : ExceptionalCycle (SeifertStarVertex S.legLen)}
    (hs : s ∈ S.resolutionGraph.lipmanCone) :
    S.resolutionGraph.effectiveCycleAt (ofCycle S.centralCycle) c ≤ s ↔
      S.resolutionGraph.effectiveCycleAt (ofCycle S.centralCycle) c S.centralVertex ≤
        s S.centralVertex :=
  S.effectiveCycleAt_le_iff_central_le
    (fun v hv ↦ by rw [S.interQ_centralCycle_basisCycle, ite_eq_right hv]) c hs

end LipmanConeDomination

end SeifertStarGraph

section NonvacuityWitnesses

/-- The Laufer weakly elliptic star-shaped resolution graph (`b₀ = 1, g = 1, ν = 1, α = [3],
ω = [2]`), with central curve of genus `1` and self-intersection `-1` attached to an `A₂` leg
`(-2, -2)`. -/
@[expose] def lauferSeifertStarGraph : SeifertStarGraph 1 where
  b₀ := 1
  centralGenus := 1
  α := ![3]
  ω := ![2]
  ω_pos j := by fin_cases j; decide
  ω_lt_α j := by fin_cases j; decide
  coprime j := by fin_cases j; decide
  orbifoldEuler_neg := by simp; norm_num

/-- The Brieskorn `(2, 3, 5)` (`E₈`) star-shaped resolution graph (`b₀ = 2, g = 0, ν = 3,
α = [2, 3, 5], ω = [1, 2, 4]`), a minimal rational double point with `Z_K = 0`. -/
@[expose] def brieskornE8SeifertStarGraph : SeifertStarGraph 3 where
  b₀ := 2
  centralGenus := 0
  α := ![2, 3, 5]
  ω := ![1, 2, 4]
  ω_pos j := by fin_cases j <;> decide
  ω_lt_α j := by fin_cases j <;> decide
  coprime j := by fin_cases j <;> decide
  orbifoldEuler_neg := by simp [Fin.sum_univ_three]; norm_num

/- Concrete non-vacuity witnesses for `SeifertStarGraph`:
* `lauferSeifertStarGraph` (`g = 1`) has `e = -1/3`, `χ = -2/3`, `𝔯 = 2`, `k₀ = 3`, `α = 3`,
  `𝔬 = 1`, `|H| = 1`, and `F_{v₀} = 3`;
* `brieskornE8SeifertStarGraph` (`g = 0`) has `e = -1/30`, `χ = 1/30`, `𝔯 = -1`, `k₀ = 0`,
  `α = 30`, `𝔬 = 1`, and `|H| = 1`. -/
example :
    (lauferSeifertStarGraph.orbifoldEuler = -1 / 3 ∧
      lauferSeifertStarGraph.logDiscrepancyNeg = 2 ∧
      lauferSeifertStarGraph.resolutionGraph.canonicalCycle lauferSeifertStarGraph.centralVertex =
        3 ∧
      lauferSeifertStarGraph.alphaLcm = 3 ∧
      lauferSeifertStarGraph.centralOrderNat = 1 ∧
      lauferSeifertStarGraph.discriminantOrderNat = 1) ∧
    (brieskornE8SeifertStarGraph.orbifoldEuler = -1 / 30 ∧
      brieskornE8SeifertStarGraph.logDiscrepancyNeg = -1 ∧
      brieskornE8SeifertStarGraph.resolutionGraph.canonicalCycle
        brieskornE8SeifertStarGraph.centralVertex = 0 ∧
      brieskornE8SeifertStarGraph.alphaLcm = 30 ∧
      brieskornE8SeifertStarGraph.centralOrderNat = 1 ∧
      brieskornE8SeifertStarGraph.discriminantOrderNat = 1) := by
  have hl_e : lauferSeifertStarGraph.orbifoldEuler = -1 / 3 := by
    rw [SeifertStarGraph.orbifoldEuler_def]; simp [lauferSeifertStarGraph]; norm_num
  have hl_chi : lauferSeifertStarGraph.orbifoldChi = -2 / 3 := by
    rw [SeifertStarGraph.orbifoldChi_def]; simp [lauferSeifertStarGraph]; norm_num
  have hl_r : lauferSeifertStarGraph.logDiscrepancyNeg = 2 := by
    rw [SeifertStarGraph.logDiscrepancyNeg_def, hl_chi, hl_e]; norm_num
  have hl_k0 : lauferSeifertStarGraph.resolutionGraph.canonicalCycle
      lauferSeifertStarGraph.centralVertex = 3 := by
    rw [lauferSeifertStarGraph.canonicalCycle_apply_central, hl_r]; norm_num
  have hl_lcm : lauferSeifertStarGraph.alphaLcm = 3 := by
    rw [SeifertStarGraph.alphaLcm_def]; decide
  have hl_ord : lauferSeifertStarGraph.centralOrderNat = 1 := by
    have hq : (lauferSeifertStarGraph.centralOrderNat : ℚ) = 1 := by
      rw [lauferSeifertStarGraph.centralOrderNat_cast_eq, SeifertStarGraph.centralOrder_def,
        hl_e, hl_lcm]; norm_num
    exact_mod_cast hq
  have hl_disc : lauferSeifertStarGraph.discriminantOrderNat = 1 := by
    have hq : (lauferSeifertStarGraph.discriminantOrderNat : ℚ) = 1 := by
      rw [lauferSeifertStarGraph.discriminantOrderNat_cast_eq,
        SeifertStarGraph.discriminantOrder_def, hl_e]
      simp [lauferSeifertStarGraph]
    exact_mod_cast hq
  have hb_e : brieskornE8SeifertStarGraph.orbifoldEuler = -1 / 30 := by
    rw [SeifertStarGraph.orbifoldEuler_def]
    simp [brieskornE8SeifertStarGraph, Fin.sum_univ_three]; norm_num
  have hb_chi : brieskornE8SeifertStarGraph.orbifoldChi = 1 / 30 := by
    rw [SeifertStarGraph.orbifoldChi_def]
    simp [brieskornE8SeifertStarGraph, Fin.sum_univ_three]; norm_num
  have hb_r : brieskornE8SeifertStarGraph.logDiscrepancyNeg = -1 := by
    rw [SeifertStarGraph.logDiscrepancyNeg_def, hb_chi, hb_e]; norm_num
  have hb_k0 : brieskornE8SeifertStarGraph.resolutionGraph.canonicalCycle
      brieskornE8SeifertStarGraph.centralVertex = 0 := by
    rw [brieskornE8SeifertStarGraph.canonicalCycle_apply_central, hb_r]; norm_num
  have hb_lcm : brieskornE8SeifertStarGraph.alphaLcm = 30 := by
    rw [SeifertStarGraph.alphaLcm_def]; decide
  have hb_ord : brieskornE8SeifertStarGraph.centralOrderNat = 1 := by
    have hq : (brieskornE8SeifertStarGraph.centralOrderNat : ℚ) = 1 := by
      rw [brieskornE8SeifertStarGraph.centralOrderNat_cast_eq, SeifertStarGraph.centralOrder_def,
        hb_e, hb_lcm]; norm_num
    exact_mod_cast hq
  have hb_disc : brieskornE8SeifertStarGraph.discriminantOrderNat = 1 := by
    have hq : (brieskornE8SeifertStarGraph.discriminantOrderNat : ℚ) = 1 := by
      rw [brieskornE8SeifertStarGraph.discriminantOrderNat_cast_eq,
        SeifertStarGraph.discriminantOrder_def, hb_e]
      simp [brieskornE8SeifertStarGraph, Fin.prod_univ_three]; norm_num
    exact_mod_cast hq
  exact ⟨⟨hl_e, hl_r, hl_k0, hl_lcm, hl_ord, hl_disc⟩,
    ⟨hb_e, hb_r, hb_k0, hb_lcm, hb_ord, hb_disc⟩⟩

end NonvacuityWitnesses

end PaperLib.SurfaceSingularity
