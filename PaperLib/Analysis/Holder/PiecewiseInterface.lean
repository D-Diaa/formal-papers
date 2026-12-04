module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Piecewise Hölder Spaces, $C^{1+\alpha}$ Interface Calculus, and Piecewise Calderón–Zygmund Bounds

This module develops two-sided domain partitions and piecewise $\alpha$-Hölder spaces
$C^{\alpha}_{\mathrm{pw}, D}(X, F)$ across an interface $\partial D$, Banach-algebra product and
Nemytskii composition estimates, global $C^{\alpha}$ embeddings, bi-Lipschitz flow pullbacks,
Arzelà–Ascoli compactness on one-sided compact sets, $C^{1+\alpha}$ non-self-intersecting interface
geometry and level-set scales, two-sided jump and average calculus with exact product rule, and the
canonical piecewise Calderón–Zygmund continuity statement on $\mathbb{R}^2$ with base cases
under standard Lean axioms and sharpness counterexamples.

For pointwise total maps $g : X \to F$, the partition restricts $g$ to $D$ and $D^c$: on an open
domain $D$ and complete codomain $F$, an $\alpha$-Hölder map on $D$ extends uniquely to
$\overline{D}$ with identical $\alpha$-Hölder seminorm, while restricting to $D$ and $D^c$ avoids
forcing equality of inner and outer traces along $\partial D = \overline{D} \cap D^c$.

## Main declarations

* `TauCeti.HolderSpace.supNorm`, `TauCeti.HolderSpace.pwHolderSeminorm`,
  `TauCeti.HolderSpace.pwHolderNorm`, `TauCeti.HolderSpace.MemPiecewiseHolder`: uniform supremum
  norm, piecewise $\alpha$-Hölder seminorm/norm, and membership predicate with linear, product, and
  Lipschitz/$C^1$ Nemytskii composition bounds.
* `TauCeti.HolderSpace.memPiecewiseHolder_of_memHolder`,
  `TauCeti.HolderSpace.pwHolderSeminorm_le_two_mul_nnHolderNorm`,
  `TauCeti.HolderSpace.pwHolderSeminorm_comp_lipschitz_le`,
  `TauCeti.HolderSpace.isCompact_closure_restrict_of_pwHolderNorm_le`: global $C^{\alpha}$
  embedding, bi-Lipschitz flow pullback, and Arzelà–Ascoli compactness.
* `TauCeti.HolderSpace.IsNonSelfIntersectingCurve`, `TauCeti.HolderSpace.levelSetScale`,
  `TauCeti.HolderSpace.curveComplexity`, `TauCeti.HolderSpace.interfaceJump`,
  `TauCeti.HolderSpace.interfaceAvg`, `TauCeti.HolderSpace.interfaceJump_mul`: $C^{1+\alpha}$
  interface geometry, level-set scale $\ell_{\varphi}$, curve complexity factor, two-sided normal
  jump and average, and exact jump product rule.
* `TauCeti.HolderSpace.PiecewiseCZContinuityStatement`,
  `TauCeti.HolderSpace.memPiecewiseHolder_unitBallIndicator`,
  `TauCeti.HolderSpace.not_continuous_unitBallIndicator`,
  `TauCeti.HolderSpace.piecewiseCZContinuityStatement_zero`,
  `TauCeti.HolderSpace.not_isNonSelfIntersectingCurve_figureEight`: canonical piecewise
  Calderón–Zygmund continuity statement and (under standard Lean axioms) strict-inclusion,
  zero-operator, and
  figure-eight sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.HolderSpace

/-! ### 1. Two-Sided Domain Partition & Piecewise Hölder Space $C^\alpha_{\mathrm{pw},D}$ -/

section SupNorm

variable {X F : Type*} [NormedAddCommGroup F]

/-- The uniform supremum norm `⨆ x, ‖g x‖` of `g : X → F` (`supNorm 0 = 0` unconditionally). -/
def supNorm (g : X → F) : ℝ := ⨆ x : X, ‖g x‖

/-- Definitional unfolding of `TauCeti.HolderSpace.supNorm`. -/
theorem supNorm_def (g : X → F) : supNorm g = ⨆ x : X, ‖g x‖ := rfl

/-- The uniform supremum norm of the zero map is `0`. -/
@[simp, grind =]
theorem supNorm_zero : supNorm (0 : X → F) = 0 := by
  rw [supNorm_def]; simp only [Pi.zero_apply, norm_zero]
  rcases isEmpty_or_nonempty X with _ | _; · exact Real.iSup_of_isEmpty _
  · exact ciSup_const

/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg (g : X → F) : 0 ≤ supNorm g := Real.iSup_nonneg fun x ↦ norm_nonneg (g x)

/-- Pointwise norm bound `‖g x‖ ≤ supNorm g` when the norms of `g` are bounded above. -/
theorem norm_le_supNorm {g : X → F} (hbdd : BddAbove (Set.range fun x ↦ ‖g x‖)) (x : X) :
    ‖g x‖ ≤ supNorm g := le_ciSup hbdd x

/-- Least upper bound characterization of `supNorm`. -/
theorem supNorm_le {g : X → F} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖g x‖ ≤ M) : supNorm g ≤ M :=
  Real.iSup_le hM hM0

/-- Pointwise bound `‖g x‖ ≤ M` everywhere yields `BddAbove (Set.range fun x ↦ ‖g x‖)`. -/
theorem bddAbove_range_norm_of_le {g : X → F} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    BddAbove (Set.range fun x ↦ ‖g x‖) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

/-- Constant functions on a nonempty domain have `supNorm` equal to the norm of their value. -/
@[simp, grind =]
theorem supNorm_const (X : Type*) [Nonempty X] (c : F) : supNorm (Function.const X c) = ‖c‖ :=
  @ciSup_const ℝ X _ _ ‖c‖

/-- Negation invariance of `supNorm`. -/
@[simp, grind =]
theorem supNorm_neg (g : X → F) : supNorm (-g) = supNorm g := by
  simp only [supNorm_def, Pi.neg_apply, norm_neg]

/-- Triangle inequality for `supNorm` on bounded functions. -/
theorem supNorm_add_le {g h : X → F}
    (hg : BddAbove (Set.range fun x ↦ ‖g x‖)) (hh : BddAbove (Set.range fun x ↦ ‖h x‖)) :
    supNorm (g + h) ≤ supNorm g + supNorm h :=
  supNorm_le (add_nonneg (supNorm_nonneg g) (supNorm_nonneg h)) fun x ↦
    (norm_add_le (g x) (h x)).trans (add_le_add (norm_le_supNorm hg x) (norm_le_supNorm hh x))

/-- Scalar homogeneity of `supNorm` on bounded functions. -/
theorem supNorm_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (c : 𝕜) {g : X → F} (hg : BddAbove (Set.range fun x ↦ ‖g x‖)) :
    supNorm (c • g) = ‖c‖ * supNorm g := by
  rcases isEmpty_or_nonempty X with _ | _; · simp [supNorm_def]
  refine le_antisymm (supNorm_le (mul_nonneg (norm_nonneg c) (supNorm_nonneg g)) fun x ↦ by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_le_supNorm hg x) (norm_nonneg c)) ?_
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hc_pos
  · rw [← hc0, zero_mul]; exact supNorm_nonneg _
  · rw [← le_div_iff₀' hc_pos]
    have hcbdd := bddAbove_range_norm_of_le (g := c • g) (M := ‖c‖ * supNorm g) fun y ↦ by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_supNorm hg y) (norm_nonneg c)
    refine supNorm_le (div_nonneg (supNorm_nonneg _) hc_pos.le) fun x ↦ ?_
    rw [le_div_iff₀' hc_pos, ← norm_smul]; exact norm_le_supNorm hcbdd x

/-- Submultiplicativity of `supNorm` on a non-unital normed ring. -/
theorem supNorm_mul_le {A : Type*} [NonUnitalNormedRing A] {g h : X → A}
    (hg : BddAbove (Set.range fun x ↦ ‖g x‖)) (hh : BddAbove (Set.range fun x ↦ ‖h x‖)) :
    supNorm (g * h) ≤ supNorm g * supNorm h :=
  supNorm_le (mul_nonneg (supNorm_nonneg g) (supNorm_nonneg h)) fun x ↦
    (norm_mul_le (g x) (h x)).trans
      (mul_le_mul (norm_le_supNorm hg x) (norm_le_supNorm hh x) (norm_nonneg _) (supNorm_nonneg g))

end SupNorm

section PiecewiseHolder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]

/-- The homogeneous piecewise `α`-Hölder seminorm across `D ⊆ X`: `[g]_{C^α(D)} + [g]_{C^α(Dᶜ)}`. -/
def pwHolderSeminorm (α : ℝ≥0) (D : Set X) (g : X → F) : ℝ :=
  (nnHolderNorm α (Set.domRestrict D g) : ℝ) + (nnHolderNorm α (Set.domRestrict Dᶜ g) : ℝ)

/-- Definitional unfolding of `TauCeti.HolderSpace.pwHolderSeminorm`. -/
theorem pwHolderSeminorm_def (α : ℝ≥0) (D : Set X) (g : X → F) :
    pwHolderSeminorm α D g =
      (nnHolderNorm α (Set.domRestrict D g) : ℝ) + (nnHolderNorm α (Set.domRestrict Dᶜ g) : ℝ) :=
  rfl

/-- Evaluation formula for `TauCeti.HolderSpace.pwHolderSeminorm`. -/
theorem pwHolderSeminorm_apply (α : ℝ≥0) (D : Set X) (g : X → F) :
    pwHolderSeminorm α D g =
      (nnHolderNorm α (Set.domRestrict D g) : ℝ) + (nnHolderNorm α (Set.domRestrict Dᶜ g) : ℝ) :=
  rfl

/-- Constant functions have zero piecewise Hölder seminorm. -/
@[simp, grind =]
theorem pwHolderSeminorm_const (α : ℝ≥0) (D : Set X) (c : F) :
    pwHolderSeminorm α D (Function.const X c) = 0 := by
  have h1 : Set.domRestrict D (Function.const X c) = Function.const D c := rfl
  have h2 : Set.domRestrict Dᶜ (Function.const X c) = Function.const (Dᶜ : Set X) c := rfl
  simp [pwHolderSeminorm_def, h1, h2]

/-- The zero function has zero piecewise Hölder seminorm. -/
@[simp, grind =]
theorem pwHolderSeminorm_zero (α : ℝ≥0) (D : Set X) : pwHolderSeminorm α D (0 : X → F) = 0 :=
  pwHolderSeminorm_const α D 0

/-- Nonnegativity of `pwHolderSeminorm`. -/
theorem pwHolderSeminorm_nonneg (α : ℝ≥0) (D : Set X) (g : X → F) : 0 ≤ pwHolderSeminorm α D g :=
  add_nonneg NNReal.zero_le_coe NNReal.zero_le_coe

/-- The inhomogeneous piecewise `α`-Hölder norm `supNorm g + pwHolderSeminorm α D g`. -/
def pwHolderNorm (α : ℝ≥0) (D : Set X) (g : X → F) : ℝ := supNorm g + pwHolderSeminorm α D g

/-- Definitional unfolding of `TauCeti.HolderSpace.pwHolderNorm`. -/
theorem pwHolderNorm_def (α : ℝ≥0) (D : Set X) (g : X → F) :
    pwHolderNorm α D g = supNorm g + pwHolderSeminorm α D g := rfl

/-- The inhomogeneous piecewise `α`-Hölder norm of `0` is `0`. -/
@[simp, grind =]
theorem pwHolderNorm_zero (α : ℝ≥0) (D : Set X) : pwHolderNorm α D (0 : X → F) = 0 := by
  simp [pwHolderNorm_def]

/-- Nonnegativity of `pwHolderNorm`. -/
theorem pwHolderNorm_nonneg (α : ℝ≥0) (D : Set X) (g : X → F) : 0 ≤ pwHolderNorm α D g :=
  add_nonneg (supNorm_nonneg g) (pwHolderSeminorm_nonneg α D g)

/-- `supNorm g` is controlled by `pwHolderNorm α D g`. -/
theorem supNorm_le_pwHolderNorm (α : ℝ≥0) (D : Set X) (g : X → F) :
    supNorm g ≤ pwHolderNorm α D g := le_add_of_nonneg_right (pwHolderSeminorm_nonneg α D g)

/-- `pwHolderSeminorm α D g` is controlled by `pwHolderNorm α D g`. -/
theorem pwHolderSeminorm_le_pwHolderNorm (α : ℝ≥0) (D : Set X) (g : X → F) :
    pwHolderSeminorm α D g ≤ pwHolderNorm α D g := le_add_of_nonneg_left (supNorm_nonneg g)

/-- Membership in `C^α_{pw,D}(X, F)`: `g` is `α`-Hölder on `D` and `Dᶜ`, and bounded on `X`. -/
def MemPiecewiseHolder (α : ℝ≥0) (D : Set X) (g : X → F) : Prop :=
  MemHolder α (Set.domRestrict D g) ∧
    MemHolder α (Set.domRestrict Dᶜ g) ∧ BddAbove (Set.range fun x ↦ ‖g x‖)

/-- Definitional unfolding of `TauCeti.HolderSpace.MemPiecewiseHolder`. -/
theorem memPiecewiseHolder_def (α : ℝ≥0) (D : Set X) (g : X → F) :
    MemPiecewiseHolder α D g = (MemHolder α (Set.domRestrict D g) ∧
      MemHolder α (Set.domRestrict Dᶜ g) ∧ BddAbove (Set.range fun x ↦ ‖g x‖)) := rfl

/-- Characterization of `MemPiecewiseHolder`. -/
@[simp, grind =]
theorem memPiecewiseHolder_iff {α : ℝ≥0} {D : Set X} {g : X → F} :
    MemPiecewiseHolder α D g ↔ MemHolder α (Set.domRestrict D g) ∧
      MemHolder α (Set.domRestrict Dᶜ g) ∧ BddAbove (Set.range fun x ↦ ‖g x‖) := Iff.rfl

/-- Constant functions belong to `MemPiecewiseHolder α D`. -/
theorem memPiecewiseHolder_const (α : ℝ≥0) (D : Set X) (c : F) :
    MemPiecewiseHolder α D (Function.const X c) :=
  ⟨memHolder_const, memHolder_const, bddAbove_range_norm_of_le (M := ‖c‖) fun _ ↦ le_rfl⟩

/-- The zero function belongs to `MemPiecewiseHolder α D`. -/
theorem memPiecewiseHolder_zero (α : ℝ≥0) (D : Set X) : MemPiecewiseHolder α D (0 : X → F) :=
  memPiecewiseHolder_const α D 0

namespace MemPiecewiseHolder

/-- Addition closure of `MemPiecewiseHolder`. -/
theorem add {α : ℝ≥0} {D : Set X} {g h : X → F}
    (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    MemPiecewiseHolder α D (g + h) :=
  ⟨hg.1.add hh.1, hg.2.1.add hh.2.1,
    bddAbove_range_norm_of_le (M := supNorm g + supNorm h) fun x ↦
      (norm_add_le (g x) (h x)).trans
        (add_le_add (norm_le_supNorm hg.2.2 x) (norm_le_supNorm hh.2.2 x))⟩

/-- Scalar-multiplication closure of `MemPiecewiseHolder`. -/
theorem smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {α : ℝ≥0} {D : Set X} (c : 𝕜) {g : X → F} (hg : MemPiecewiseHolder α D g) :
    MemPiecewiseHolder α D (c • g) :=
  ⟨hg.1.smul, hg.2.1.smul,
    bddAbove_range_norm_of_le (M := ‖c‖ * supNorm g) fun x ↦ (norm_smul_le c (g x)).trans
      (mul_le_mul_of_nonneg_left (norm_le_supNorm hg.2.2 x) (norm_nonneg c))⟩

/-- Negation closure of `MemPiecewiseHolder`. -/
theorem neg {α : ℝ≥0} {D : Set X} {g : X → F} (hg : MemPiecewiseHolder α D g) :
    MemPiecewiseHolder α D (-g) :=
  ⟨let ⟨C, hC⟩ := hg.1; ⟨C, fun x y ↦ by simpa [edist_neg_neg] using hC x y⟩,
    let ⟨C, hC⟩ := hg.2.1; ⟨C, fun x y ↦ by simpa [edist_neg_neg] using hC x y⟩,
    bddAbove_range_norm_of_le (M := supNorm g) fun x ↦ by
      simpa only [Pi.neg_apply, norm_neg] using norm_le_supNorm hg.2.2 x⟩

/-- Subtraction closure of `MemPiecewiseHolder`. -/
theorem sub {α : ℝ≥0} {D : Set X} {g h : X → F}
    (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    MemPiecewiseHolder α D (g - h) := sub_eq_add_neg g h ▸ hg.add hh.neg

end MemPiecewiseHolder

/-- Triangle inequality for `pwHolderSeminorm`. -/
theorem pwHolderSeminorm_add_le {α : ℝ≥0} {D : Set X} {g h : X → F}
    (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    pwHolderSeminorm α D (g + h) ≤ pwHolderSeminorm α D g + pwHolderSeminorm α D h := by
  rw [pwHolderSeminorm_def, pwHolderSeminorm_def, pwHolderSeminorm_def]
  have h1 : (nnHolderNorm α (Set.domRestrict D (g + h)) : ℝ) ≤
      nnHolderNorm α (Set.domRestrict D g) + nnHolderNorm α (Set.domRestrict D h) := by
    exact_mod_cast hg.1.nnHolderNorm_add_le hh.1
  have h2 : (nnHolderNorm α (Set.domRestrict Dᶜ (g + h)) : ℝ) ≤
      nnHolderNorm α (Set.domRestrict Dᶜ g) + nnHolderNorm α (Set.domRestrict Dᶜ h) := by
    exact_mod_cast hg.2.1.nnHolderNorm_add_le hh.2.1
  linarith

/-- Triangle inequality for `pwHolderNorm`. -/
theorem pwHolderNorm_add_le {α : ℝ≥0} {D : Set X} {g h : X → F}
    (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    pwHolderNorm α D (g + h) ≤ pwHolderNorm α D g + pwHolderNorm α D h := by
  rw [pwHolderNorm_def, pwHolderNorm_def, pwHolderNorm_def]
  linarith [supNorm_add_le hg.2.2 hh.2.2, pwHolderSeminorm_add_le hg hh]

/-- Scalar homogeneity of `pwHolderSeminorm`. -/
theorem pwHolderSeminorm_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (c : 𝕜) {α : ℝ≥0} {D : Set X} {g : X → F} (hg : MemPiecewiseHolder α D g) :
    pwHolderSeminorm α D (c • g) = ‖c‖ * pwHolderSeminorm α D g := by
  rw [pwHolderSeminorm_def, pwHolderSeminorm_def]
  have h1 : Set.domRestrict D (c • g) = c • Set.domRestrict D g := rfl
  have h2 : Set.domRestrict Dᶜ (c • g) = c • Set.domRestrict Dᶜ g := rfl
  rw [h1, h2, hg.1.nnHolderNorm_smul c, hg.2.1.nnHolderNorm_smul c]; push_cast; ring

/-- Scalar homogeneity of `pwHolderNorm`. -/
theorem pwHolderNorm_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (c : 𝕜) {α : ℝ≥0} {D : Set X} {g : X → F} (hg : MemPiecewiseHolder α D g) :
    pwHolderNorm α D (c • g) = ‖c‖ * pwHolderNorm α D g := by
  rw [pwHolderNorm_def, pwHolderNorm_def, supNorm_smul c hg.2.2, pwHolderSeminorm_smul c hg]; ring

end PiecewiseHolder

section ProductAndNemytskii

variable {X : Type*} [MetricSpace X]

private lemma holderWith_domRestrict_mul {A : Type*} [NonUnitalNormedRing A]
    {α : ℝ≥0} (s : Set X) {g h : X → A} (hg : MemHolder α (Set.domRestrict s g))
    (hh : MemHolder α (Set.domRestrict s h)) (hgbdd : BddAbove (Set.range fun x ↦ ‖g x‖))
    (hhbdd : BddAbove (Set.range fun x ↦ ‖h x‖)) :
    HolderWith ((supNorm g).toNNReal * nnHolderNorm α (Set.domRestrict s h) +
      (supNorm h).toNNReal * nnHolderNorm α (Set.domRestrict s g)) α
      (Set.domRestrict s (g * h)) := fun x y ↦ by
  have hsplit : g x * h x - g y * h y = g x * (h x - h y) + (g x - g y) * h y := by
    rw [mul_sub, sub_mul]; abel
  have h1 := mul_le_mul (norm_le_supNorm hgbdd x.1)
    (by simpa [dist_eq_norm] using hh.holderWith.dist_le x y) (norm_nonneg _) (supNorm_nonneg g)
  have h2 := mul_le_mul (by simpa [dist_eq_norm] using hg.holderWith.dist_le x y)
    (norm_le_supNorm hhbdd y.1) (norm_nonneg _) (by positivity)
  have hle : dist (g x * h x) (g y * h y) ≤
      (supNorm g * nnHolderNorm α (Set.domRestrict s h) +
        supNorm h * nnHolderNorm α (Set.domRestrict s g)) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm, hsplit]
    linarith [norm_add_le (g x * (h x - h y)) ((g x - g y) * h y),
      norm_mul_le (g x) (h x - h y), norm_mul_le (g x - g y) (h y)]
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hle.trans_eq (by simp [Real.coe_toNNReal _ (supNorm_nonneg _)]))

/-- Pointwise multiplication closure of `MemPiecewiseHolder` in any non-unital normed ring. -/
theorem MemPiecewiseHolder.mul {A : Type*} [NonUnitalNormedRing A] {α : ℝ≥0} {D : Set X}
    {g h : X → A} (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    MemPiecewiseHolder α D (g * h) :=
  ⟨(holderWith_domRestrict_mul D hg.1 hh.1 hg.2.2 hh.2.2).memHolder,
    (holderWith_domRestrict_mul Dᶜ hg.2.1 hh.2.1 hg.2.2 hh.2.2).memHolder,
    bddAbove_range_norm_of_le (M := supNorm g * supNorm h) fun x ↦
      (norm_mul_le (g x) (h x)).trans <|
        mul_le_mul (norm_le_supNorm hg.2.2 x) (norm_le_supNorm hh.2.2 x)
          (norm_nonneg _) (supNorm_nonneg g)⟩

/-- Quantitative Leibniz bound for `pwHolderSeminorm` of a product `g * h`. -/
theorem pwHolderSeminorm_mul_le {A : Type*} [NonUnitalNormedRing A] {α : ℝ≥0} {D : Set X}
    {g h : X → A} (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    pwHolderSeminorm α D (g * h) ≤
      supNorm g * pwHolderSeminorm α D h + supNorm h * pwHolderSeminorm α D g := by
  have h1R : (nnHolderNorm α (Set.domRestrict D (g * h)) : ℝ) ≤
      supNorm g * nnHolderNorm α (Set.domRestrict D h) +
        supNorm h * nnHolderNorm α (Set.domRestrict D g) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (supNorm_nonneg _)] using
      NNReal.coe_le_coe.mpr (holderWith_domRestrict_mul D hg.1 hh.1 hg.2.2 hh.2.2).nnholderNorm_le
  have h2R : (nnHolderNorm α (Set.domRestrict Dᶜ (g * h)) : ℝ) ≤
      supNorm g * nnHolderNorm α (Set.domRestrict Dᶜ h) +
        supNorm h * nnHolderNorm α (Set.domRestrict Dᶜ g) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (supNorm_nonneg _)] using
      NNReal.coe_le_coe.mpr
        (holderWith_domRestrict_mul Dᶜ hg.2.1 hh.2.1 hg.2.2 hh.2.2).nnholderNorm_le
  rw [pwHolderSeminorm_def, pwHolderSeminorm_def, pwHolderSeminorm_def]; linarith

/-- Sharp Banach-algebra submultiplicative bound for `pwHolderNorm`:
`pwHolderNorm α D (g * h) ≤ pwHolderNorm α D g * pwHolderNorm α D h`. -/
theorem pwHolderNorm_mul_le {A : Type*} [NonUnitalNormedRing A] {α : ℝ≥0} {D : Set X}
    {g h : X → A} (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    pwHolderNorm α D (g * h) ≤ pwHolderNorm α D g * pwHolderNorm α D h := by
  rw [pwHolderNorm_def, pwHolderNorm_def, pwHolderNorm_def]
  nlinarith [supNorm_mul_le hg.2.2 hh.2.2, pwHolderSeminorm_mul_le hg hh,
    mul_nonneg (pwHolderSeminorm_nonneg α D g) (pwHolderSeminorm_nonneg α D h)]

/-- Product bound with explicit factor `2`:
`pwHolderNorm α D (g * h) ≤ 2 * pwHolderNorm α D g * pwHolderNorm α D h`. -/
theorem pwHolderNorm_mul_le_two_mul {A : Type*} [NonUnitalNormedRing A] {α : ℝ≥0} {D : Set X}
    {g h : X → A} (hg : MemPiecewiseHolder α D g) (hh : MemPiecewiseHolder α D h) :
    pwHolderNorm α D (g * h) ≤ 2 * pwHolderNorm α D g * pwHolderNorm α D h :=
  (pwHolderNorm_mul_le hg hh).trans <| by
    linarith [mul_nonneg (pwHolderNorm_nonneg α D g) (pwHolderNorm_nonneg α D h)]

/-- Autonomous Lipschitz Nemytskii postcomposition preserves `MemPiecewiseHolder`. -/
theorem MemPiecewiseHolder.comp_lipschitz {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {L α : ℝ≥0} {D : Set X} {f : F → G} {g : X → F}
    (hf : LipschitzWith L f) (hg : MemPiecewiseHolder α D g) :
    MemPiecewiseHolder α D (f ∘ g) := by
  have h1 := hf.holderWith.comp hg.1.holderWith; rw [one_mul] at h1
  have h2 := hf.holderWith.comp hg.2.1.holderWith; rw [one_mul] at h2
  refine ⟨h1.memHolder, h2.memHolder, bddAbove_range_norm_of_le (M := ‖f 0‖ + L * supNorm g)
    fun x ↦ ?_⟩
  change ‖f (g x)‖ ≤ ‖f 0‖ + L * supNorm g
  have hdist : ‖f (g x) - f 0‖ ≤ (L : ℝ) * ‖g x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hf.dist_le_mul (g x) 0
  have htri : ‖f (g x)‖ ≤ ‖f 0‖ + ‖f (g x) - f 0‖ := by
    simpa only [add_comm (‖f 0‖), sub_add_cancel] using norm_add_le (f (g x) - f 0) (f 0)
  linarith [mul_le_mul_of_nonneg_left (norm_le_supNorm hg.2.2 x) L.coe_nonneg]

/-- Quantitative seminorm bound for Lipschitz Nemytskii postcomposition:
`pwHolderSeminorm α D (f ∘ g) ≤ L * pwHolderSeminorm α D g`. -/
theorem pwHolderSeminorm_comp_left_lipschitz_le {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {L α : ℝ≥0} {D : Set X} {f : F → G} {g : X → F}
    (hf : LipschitzWith L f) (hg : MemPiecewiseHolder α D g) :
    pwHolderSeminorm α D (f ∘ g) ≤ L * pwHolderSeminorm α D g := by
  have h1 := hf.holderWith.comp hg.1.holderWith
  have h2 := hf.holderWith.comp hg.2.1.holderWith
  rw [NNReal.coe_one, NNReal.rpow_one, one_mul] at h1 h2
  rw [pwHolderSeminorm_def, pwHolderSeminorm_def]
  have h1R : (nnHolderNorm α (Set.domRestrict D (f ∘ g)) : ℝ) ≤
      L * nnHolderNorm α (Set.domRestrict D g) := by exact_mod_cast h1.nnholderNorm_le
  have h2R : (nnHolderNorm α (Set.domRestrict Dᶜ (f ∘ g)) : ℝ) ≤
      L * nnHolderNorm α (Set.domRestrict Dᶜ g) := by exact_mod_cast h2.nnholderNorm_le
  linarith

/-- `C¹` Nemytskii postcomposition: if `f : F → G` is differentiable with `‖fderiv ℝ f y‖₊ ≤ L`
everywhere, then `f ∘ g` belongs to `MemPiecewiseHolder α D` with seminorm `≤ L * [g]_{pw,D}`. -/
theorem pwHolderSeminorm_comp_fderiv_le {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L α : ℝ≥0} {D : Set X} {f : F → G} {g : X → F}
    (hf : Differentiable ℝ f) (hDf : ∀ y : F, ‖fderiv ℝ f y‖₊ ≤ L)
    (hg : MemPiecewiseHolder α D g) :
    MemPiecewiseHolder α D (f ∘ g) ∧
      pwHolderSeminorm α D (f ∘ g) ≤ L * pwHolderSeminorm α D g :=
  let hlip := lipschitzWith_of_nnNorm_fderiv_le hf hDf
  ⟨hg.comp_lipschitz hlip, pwHolderSeminorm_comp_left_lipschitz_le hlip hg⟩

end ProductAndNemytskii

/-! ### 2. Global $C^\alpha$ Embedding, Flow Pullback, & Arzelà–Ascoli Compactness -/

section EmbeddingPullbackCompactness

variable {X X' F : Type*} [MetricSpace X] [MetricSpace X'] [NormedAddCommGroup F]

/-- Every globally `α`-Hölder bounded function belongs to `MemPiecewiseHolder α D`. -/
theorem memPiecewiseHolder_of_memHolder {α : ℝ≥0} (D : Set X) {g : X → F}
    (hg : MemHolder α g) (hbdd : BddAbove (Set.range fun x ↦ ‖g x‖)) :
    MemPiecewiseHolder α D g :=
  ⟨(HolderWith.restrict_iff.mpr (hg.holderWith.holderOnWith D)).memHolder,
    (HolderWith.restrict_iff.mpr (hg.holderWith.holderOnWith Dᶜ)).memHolder, hbdd⟩

/-- **Global `C^α` seminorm bound**: `pwHolderSeminorm α D g ≤ 2 * nnHolderNorm α g`. -/
theorem pwHolderSeminorm_le_two_mul_nnHolderNorm {α : ℝ≥0} (D : Set X) {g : X → F}
    (hg : MemHolder α g) : pwHolderSeminorm α D g ≤ 2 * (nnHolderNorm α g : ℝ) := by
  have h1 : (nnHolderNorm α (Set.domRestrict D g) : ℝ) ≤ nnHolderNorm α g := by
    exact_mod_cast (HolderWith.restrict_iff.mpr (hg.holderWith.holderOnWith D)).nnholderNorm_le
  have h2 : (nnHolderNorm α (Set.domRestrict Dᶜ g) : ℝ) ≤ nnHolderNorm α g := by
    exact_mod_cast (HolderWith.restrict_iff.mpr (hg.holderWith.holderOnWith Dᶜ)).nnholderNorm_le
  rw [pwHolderSeminorm_def]; linarith

/-- Every `g : HolderSpace α X F` belongs to `MemPiecewiseHolder α D` with
`pwHolderNorm α D (g : X → F) ≤ 2 * ‖g‖`. -/
theorem pwHolderNorm_coe_holderSpace_le [NormedSpace ℝ F] {α : ℝ≥0} (D : Set X)
    (g : HolderSpace α X F) :
    MemPiecewiseHolder α D (g : X → F) ∧ pwHolderNorm α D (g : X → F) ≤ 2 * ‖g‖ := by
  have hmem : MemHolder α (g : X → F) := coe_toBoundedContinuousFunction g ▸ g.memHolder
  refine ⟨memPiecewiseHolder_of_memHolder D hmem
    (bddAbove_range_norm_of_le (M := ‖g‖) fun x ↦ g.norm_apply_le x), ?_⟩
  have hsup : supNorm (g : X → F) ≤ ‖g.toBoundedContinuousFunction‖ :=
    supNorm_le (norm_nonneg _) fun x ↦ by
      simpa only [toBoundedContinuousFunction_apply] using
        g.toBoundedContinuousFunction.norm_coe_le_norm x
  have hsemi := pwHolderSeminorm_le_two_mul_nnHolderNorm D hmem
  rw [pwHolderNorm_def, norm_def, coe_toBoundedContinuousFunction]
  linarith [norm_nonneg g.toBoundedContinuousFunction]

private lemma holderOnWith_comp_lipschitz {L α : ℝ≥0} {s₀ : Set X'} {s : Set X}
    {Φ : X' → X} {g : X → F} (hΦ : LipschitzWith L Φ) (hs : MapsTo Φ s₀ s)
    (hg : MemHolder α (Set.domRestrict s g)) :
    HolderOnWith (nnHolderNorm α (Set.domRestrict s g) * L ^ (α : ℝ)) α (g ∘ Φ) s₀ := by
  have hcomp := (HolderWith.restrict_iff.mp hg.holderWith).comp (hΦ.holderWith.holderOnWith s₀) hs
  rwa [mul_one] at hcomp

/-- **Flow pullback regularity**: if `Φ : X' → X` is `L`-Lipschitz mapping `D₀ → D` and `D₀ᶜ → Dᶜ`,
then `g ↦ g ∘ Φ` maps `MemPiecewiseHolder α D` into `MemPiecewiseHolder α D₀`. -/
theorem MemPiecewiseHolder.comp_flow_lipschitz {L α : ℝ≥0} {D₀ : Set X'} {D : Set X}
    {Φ : X' → X} {g : X → F} (hΦ : LipschitzWith L Φ)
    (hd : MapsTo Φ D₀ D) (hco : MapsTo Φ D₀ᶜ Dᶜ) (hg : MemPiecewiseHolder α D g) :
    MemPiecewiseHolder α D₀ (g ∘ Φ) :=
  ⟨(HolderWith.restrict_iff.mpr (holderOnWith_comp_lipschitz hΦ hd hg.1)).memHolder,
    (HolderWith.restrict_iff.mpr (holderOnWith_comp_lipschitz hΦ hco hg.2.1)).memHolder,
    bddAbove_range_norm_of_le (M := supNorm g) fun x ↦ norm_le_supNorm hg.2.2 (Φ x)⟩

/-- **Flow pullback seminorm bound**: if `Φ : X' → X` is `L`-Lipschitz mapping `D₀ → D` and
`D₀ᶜ → Dᶜ`, then `pwHolderSeminorm α D₀ (g ∘ Φ) ≤ L ^ (α : ℝ) * pwHolderSeminorm α D g`. -/
theorem pwHolderSeminorm_comp_lipschitz_le {L α : ℝ≥0} {D₀ : Set X'} {D : Set X}
    {Φ : X' → X} {g : X → F} (hΦ : LipschitzWith L Φ)
    (hd : MapsTo Φ D₀ D) (hco : MapsTo Φ D₀ᶜ Dᶜ) (hg : MemPiecewiseHolder α D g) :
    pwHolderSeminorm α D₀ (g ∘ Φ) ≤ (L : ℝ) ^ (α : ℝ) * pwHolderSeminorm α D g := by
  have h1' : (nnHolderNorm α (Set.domRestrict D₀ (g ∘ Φ)) : ℝ) ≤
      nnHolderNorm α (Set.domRestrict D g) * (L : ℝ) ^ (α : ℝ) := by
    simpa only [NNReal.coe_mul, NNReal.coe_rpow] using NNReal.coe_le_coe.mpr
      (HolderWith.restrict_iff.mpr (holderOnWith_comp_lipschitz hΦ hd hg.1)).nnholderNorm_le
  have h2' : (nnHolderNorm α (Set.domRestrict D₀ᶜ (g ∘ Φ)) : ℝ) ≤
      nnHolderNorm α (Set.domRestrict Dᶜ g) * (L : ℝ) ^ (α : ℝ) := by
    simpa only [NNReal.coe_mul, NNReal.coe_rpow] using NNReal.coe_le_coe.mpr
      (HolderWith.restrict_iff.mpr (holderOnWith_comp_lipschitz hΦ hco hg.2.1)).nnholderNorm_le
  rw [pwHolderSeminorm_def, pwHolderSeminorm_def]; linarith

/-- **Arzelà–Ascoli relative compactness on compact one-sided subsets**: on any compact subset `K`
contained in `D` or `Dᶜ`, any family in `C^α_{pw,D}(X, F)` (`0 < α`, `[ProperSpace F]`) with
`pwHolderNorm α D g ≤ R` has compact uniform closure in `K →ᵇ F`. -/
theorem isCompact_closure_restrict_of_pwHolderNorm_le [ProperSpace F]
    {α : ℝ≥0} (hα : 0 < α) {D K : Set X} (hK : IsCompact K)
    (hside : K ⊆ D ∨ K ⊆ Dᶜ) (R : ℝ) :
    IsCompact (closure {f : K →ᵇ F | ∃ (g : X → F), MemPiecewiseHolder α D g ∧
      pwHolderNorm α D g ≤ R ∧ ∀ x : K, f x = g x}) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M : ℝ := max R 0
  refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : F) M)
    (isCompact_closedBall 0 M) _
    (fun f x ⟨g, hg, hR, hfg⟩ ↦ by
      rw [mem_closedBall_zero_iff, hfg x]
      exact (norm_le_supNorm hg.2.2 x.1).trans ((supNorm_le_pwHolderNorm α D g).trans
        (hR.trans (le_max_left R 0)))) ?_
  refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ M * t ^ (α : ℝ)) ?_ _ ?_
  · have htend := (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr α.coe_nonneg)).tendsto
    simpa only [Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne'), mul_zero] using htend.const_mul M
  · rintro x y ⟨f, g, hg, hR, hfg⟩
    rw [Subtype.coe_mk, hfg x, hfg y]
    have hbd := (pwHolderSeminorm_le_pwHolderNorm α D g).trans (hR.trans (le_max_left R 0))
    rcases hside with hd | hco
    · have hle : (nnHolderNorm α (Set.domRestrict D g) : ℝ) ≤ pwHolderSeminorm α D g := by
        rw [pwHolderSeminorm_def]; exact le_add_of_nonneg_right NNReal.zero_le_coe
      exact (hg.1.holderWith.dist_le ⟨x.1, hd x.2⟩ ⟨y.1, hd y.2⟩).trans
        (mul_le_mul_of_nonneg_right (hle.trans hbd) (Real.rpow_nonneg dist_nonneg _))
    · have hle : (nnHolderNorm α (Set.domRestrict Dᶜ g) : ℝ) ≤ pwHolderSeminorm α D g := by
        rw [pwHolderSeminorm_def]; exact le_add_of_nonneg_left NNReal.zero_le_coe
      exact (hg.2.1.holderWith.dist_le ⟨x.1, hco x.2⟩ ⟨y.1, hco y.2⟩).trans
        (mul_le_mul_of_nonneg_right (hle.trans hbd) (Real.rpow_nonneg dist_nonneg _))

end EmbeddingPullbackCompactness

/-! ### 3. $C^{1+\alpha}$ Interface Geometry, Level-Set Scale $\ell_\varphi$, & Jump Calculus -/

section InterfaceGeometry

variable {E : Type*} [NormedAddCommGroup E]

/-- Quantitative non-self-intersection (bi-Lipschitz chord-arc lower bound) for an interface
parameterization `γ : ℝ → E`: `0 < c_γ` and `∀ s s', c_γ⁻¹ * |s - s'| ≤ ‖γ s - γ s'‖`. -/
def IsNonSelfIntersectingCurve (γ : ℝ → E) (c_γ : ℝ) : Prop :=
  0 < c_γ ∧ ∀ s s' : ℝ, c_γ⁻¹ * |s - s'| ≤ ‖γ s - γ s'‖

/-- Definitional unfolding of `TauCeti.HolderSpace.IsNonSelfIntersectingCurve`. -/
theorem isNonSelfIntersectingCurve_def (γ : ℝ → E) (c_γ : ℝ) :
    IsNonSelfIntersectingCurve γ c_γ = (0 < c_γ ∧ ∀ s s' : ℝ, c_γ⁻¹ * |s - s'| ≤ ‖γ s - γ s'‖) :=
  rfl

/-- Characterization of `IsNonSelfIntersectingCurve`. -/
@[simp, grind =]
theorem isNonSelfIntersectingCurve_iff {γ : ℝ → E} {c_γ : ℝ} :
    IsNonSelfIntersectingCurve γ c_γ ↔ 0 < c_γ ∧ ∀ s s' : ℝ, c_γ⁻¹ * |s - s'| ≤ ‖γ s - γ s'‖ :=
  Iff.rfl

/-- Every curve satisfying `IsNonSelfIntersectingCurve` is globally injective. -/
theorem IsNonSelfIntersectingCurve.injective {γ : ℝ → E} {c_γ : ℝ}
    (hγ : IsNonSelfIntersectingCurve γ c_γ) : Function.Injective γ := fun s s' hss' ↦ by
  have hle := hγ.2 s s'; rw [hss', sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle (inv_pos.mpr hγ.1)) (abs_nonneg _)))

/-- Non-vacuity witness: parametrization along a nonzero vector `v ≠ 0` satisfies
`IsNonSelfIntersectingCurve (fun s ↦ s • v) ‖v‖⁻¹`. -/
theorem isNonSelfIntersectingCurve_smul_of_ne_zero [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    IsNonSelfIntersectingCurve (fun s : ℝ ↦ s • v) ‖v‖⁻¹ :=
  ⟨inv_pos.mpr (norm_pos_iff.mpr hv), fun s s' ↦ by
    rw [inv_inv, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]⟩

/-- Intrinsic level-set scale `ℓ_φ`: `1` when `α = 0 ∨ normGradAlpha = 0`, and
`min 1 ((infGrad / normGradAlpha) ^ (1 / α))` otherwise. -/
def levelSetScale (α : ℝ≥0) (infGrad normGradAlpha : ℝ) : ℝ :=
  if α = 0 ∨ normGradAlpha = 0 then 1 else min 1 ((infGrad / normGradAlpha) ^ (1 / (α : ℝ)))

/-- Definitional unfolding of `TauCeti.HolderSpace.levelSetScale`. -/
theorem levelSetScale_def (α : ℝ≥0) (infGrad normGradAlpha : ℝ) :
    levelSetScale α infGrad normGradAlpha =
      if α = 0 ∨ normGradAlpha = 0 then 1
      else min 1 ((infGrad / normGradAlpha) ^ (1 / (α : ℝ))) := rfl

/-- `levelSetScale` is always bounded above by `1`. -/
theorem levelSetScale_le_one (α : ℝ≥0) (infGrad normGradAlpha : ℝ) :
    levelSetScale α infGrad normGradAlpha ≤ 1 := by
  rw [levelSetScale_def]; split_ifs; · exact le_rfl
  · exact min_le_left 1 _

/-- Strict positivity of `levelSetScale` whenever `0 < infGrad` and `0 ≤ normGradAlpha`. -/
theorem levelSetScale_pos (α : ℝ≥0) {infGrad normGradAlpha : ℝ}
    (hinf : 0 < infGrad) (hnorm : 0 ≤ normGradAlpha) :
    0 < levelSetScale α infGrad normGradAlpha := by
  rw [levelSetScale_def]; split_ifs with h; · exact one_pos
  rw [not_or] at h
  have hpos : 0 < normGradAlpha := lt_of_le_of_ne hnorm (Ne.symm h.2)
  exact lt_min one_pos (Real.rpow_pos_of_pos (div_pos hinf hpos) _)

/-- Geometric complexity factor `(1 + arcLen) * P.eval (supDeriv + c_γ) * holderDeriv` governing
singular integral boundary commutators on a `C^{1+α}` curve. -/
def curveComplexity (P : Polynomial ℝ) (arcLen supDeriv c_γ holderDeriv : ℝ) : ℝ :=
  (1 + arcLen) * P.eval (supDeriv + c_γ) * holderDeriv

/-- Definitional unfolding of `TauCeti.HolderSpace.curveComplexity`. -/
theorem curveComplexity_def (P : Polynomial ℝ) (arcLen supDeriv c_γ holderDeriv : ℝ) :
    curveComplexity P arcLen supDeriv c_γ holderDeriv =
      (1 + arcLen) * P.eval (supDeriv + c_γ) * holderDeriv := rfl

/-- Nonnegativity of `curveComplexity` for polynomials with nonnegative coefficients. -/
theorem curveComplexity_nonneg {P : Polynomial ℝ} (hP : ∀ k, 0 ≤ P.coeff k)
    {arcLen supDeriv c_γ holderDeriv : ℝ} (harc : 0 ≤ arcLen) (hsup : 0 ≤ supDeriv)
    (hc : 0 ≤ c_γ) (hhold : 0 ≤ holderDeriv) :
    0 ≤ curveComplexity P arcLen supDeriv c_γ holderDeriv := by
  rw [curveComplexity_def]
  have heval : 0 ≤ P.eval (supDeriv + c_γ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (pow_nonneg (add_nonneg hsup hc) k)
  exact mul_nonneg (mul_nonneg (by linarith) heval) hhold

end InterfaceGeometry

section InterfaceJumpCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- Two-sided normal jump `⟦g⟧(σ) = lim_{r → 0⁺} (g(σ + r n₀) - g(σ - r n₀))`. -/
def interfaceJump (g : E → F) (n₀ : E) (σ : E) : F :=
  limUnder (𝓝[>] (0 : ℝ)) fun r : ℝ ↦ g (σ + r • n₀) - g (σ - r • n₀)

/-- Definitional unfolding of `TauCeti.HolderSpace.interfaceJump`. -/
theorem interfaceJump_def (g : E → F) (n₀ : E) (σ : E) :
    interfaceJump g n₀ σ =
      limUnder (𝓝[>] (0 : ℝ)) fun r : ℝ ↦ g (σ + r • n₀) - g (σ - r • n₀) := rfl

/-- Two-sided normal average `⟨g⟩(σ) = (1/2) lim_{r → 0⁺} (g(σ + r n₀) + g(σ - r n₀))`. -/
def interfaceAvg [NormedSpace ℝ F] (g : E → F) (n₀ : E) (σ : E) : F :=
  (2 : ℝ)⁻¹ • limUnder (𝓝[>] (0 : ℝ)) fun r : ℝ ↦ g (σ + r • n₀) + g (σ - r • n₀)

/-- Definitional unfolding of `TauCeti.HolderSpace.interfaceAvg`. -/
theorem interfaceAvg_def [NormedSpace ℝ F] (g : E → F) (n₀ : E) (σ : E) :
    interfaceAvg g n₀ σ =
      (2 : ℝ)⁻¹ • limUnder (𝓝[>] (0 : ℝ)) fun r : ℝ ↦ g (σ + r • n₀) + g (σ - r • n₀) := rfl

/-- Evaluation of `interfaceJump` when both one-sided limits `gPlus` and `gMinus` exist. -/
theorem interfaceJump_eq_of_tendsto {g : E → F} {n₀ σ : E} {gPlus gMinus : F}
    (hpos : Tendsto (fun r : ℝ ↦ g (σ + r • n₀)) (𝓝[>] 0) (𝓝 gPlus))
    (hneg : Tendsto (fun r : ℝ ↦ g (σ - r • n₀)) (𝓝[>] 0) (𝓝 gMinus)) :
    interfaceJump g n₀ σ = gPlus - gMinus := (hpos.sub hneg).limUnder_eq

/-- Evaluation of `interfaceAvg` when both one-sided limits `gPlus` and `gMinus` exist. -/
theorem interfaceAvg_eq_of_tendsto [NormedSpace ℝ F] {g : E → F} {n₀ σ : E} {gPlus gMinus : F}
    (hpos : Tendsto (fun r : ℝ ↦ g (σ + r • n₀)) (𝓝[>] 0) (𝓝 gPlus))
    (hneg : Tendsto (fun r : ℝ ↦ g (σ - r • n₀)) (𝓝[>] 0) (𝓝 gMinus)) :
    interfaceAvg g n₀ σ = (2 : ℝ)⁻¹ • (gPlus + gMinus) := by
  rw [interfaceAvg_def, (hpos.add hneg).limUnder_eq]

private lemma tendsto_ray (σ v : E) : Tendsto (fun r : ℝ ↦ σ + r • v) (𝓝[>] (0 : ℝ)) (𝓝 σ) := by
  have hcont : Continuous fun r : ℝ ↦ σ + r • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [zero_smul, add_zero] at ht

/-- Every function continuous at `σ` has zero jump and average equal to `g σ`. -/
theorem interfaceJump_and_avg_of_continuousAt [NormedSpace ℝ F] {g : E → F} {σ : E}
    (hg : ContinuousAt g σ) (n₀ : E) :
    interfaceJump g n₀ σ = 0 ∧ interfaceAvg g n₀ σ = g σ := by
  have hpos := hg.tendsto.comp (tendsto_ray σ n₀)
  have hneg : Tendsto (fun r : ℝ ↦ g (σ - r • n₀)) (𝓝[>] 0) (𝓝 (g σ)) :=
    (hg.tendsto.comp (tendsto_ray σ (-n₀))).congr fun r ↦ by simp [sub_eq_add_neg]
  refine ⟨by rw [interfaceJump_eq_of_tendsto hpos hneg, sub_self], ?_⟩
  rw [interfaceAvg_eq_of_tendsto hpos hneg, ← two_smul ℝ (g σ), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **Exact jump product rule**: in any normed `ℝ`-algebra `A`, when `a, b : E → A` admit one-sided
limits along `σ ± r • n₀` as `r → 0⁺`,
`⟦a * b⟧(σ) = ⟨a⟩(σ) * ⟦b⟧(σ) + ⟦a⟧(σ) * ⟨b⟩(σ)`. -/
theorem interfaceJump_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {a b : E → A} {n₀ σ : E} {aPlus aMinus bPlus bMinus : A}
    (hapos : Tendsto (fun r : ℝ ↦ a (σ + r • n₀)) (𝓝[>] 0) (𝓝 aPlus))
    (haneg : Tendsto (fun r : ℝ ↦ a (σ - r • n₀)) (𝓝[>] 0) (𝓝 aMinus))
    (hbpos : Tendsto (fun r : ℝ ↦ b (σ + r • n₀)) (𝓝[>] 0) (𝓝 bPlus))
    (hbneg : Tendsto (fun r : ℝ ↦ b (σ - r • n₀)) (𝓝[>] 0) (𝓝 bMinus)) :
    interfaceJump (a * b) n₀ σ =
      interfaceAvg a n₀ σ * interfaceJump b n₀ σ + interfaceJump a n₀ σ * interfaceAvg b n₀ σ := by
  rw [interfaceJump_eq_of_tendsto (hapos.mul hbpos) (haneg.mul hbneg),
    interfaceAvg_eq_of_tendsto hapos haneg, interfaceJump_eq_of_tendsto hbpos hbneg,
    interfaceJump_eq_of_tendsto hapos haneg, interfaceAvg_eq_of_tendsto hbpos hbneg,
    smul_mul_assoc, mul_smul_comm, ← smul_add]
  have hexpand : (aPlus + aMinus) * (bPlus - bMinus) + (aPlus - aMinus) * (bPlus + bMinus) =
      (2 : ℝ) • (aPlus * bPlus - aMinus * bMinus) := by rw [two_smul]; noncomm_ring
  rw [hexpand, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end InterfaceJumpCalculus

/-! ### 4. Canonical Piecewise Calderón–Zygmund Continuity Property & Sharpness (Lean with standard
axioms) -/

section PiecewiseCZAndSharpness

/-- Canonical statement of piecewise Calderón–Zygmund continuity on `ℝ²`: for
exponent `α ∈ (0, 1)` and `p ∈ [1, ∞)`, there exist `C > 0` and a polynomial `P` with nonnegative
coefficients such that for every domain `D ⊆ ℝ²`, unit normal field `n₀`, scale `ℓ_φ > 0`,
geometric interface parameters `(arcLen, supDeriv, c_γ, holderDeriv)`, and
`g ∈ L^p(ℝ²) ∩ C^α_{pw,D}(ℝ²)` with bounded `L^p(∂D, ℋ¹)` boundary jump, `T g ∈ C^α_{pw,D}(ℝ²)`
with quantitative control by bulk norms plus `ℓ_φ` and `curveComplexity` jump terms. -/
def PiecewiseCZContinuityStatement {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (T : (EuclideanSpace ℝ (Fin 2) → F) → (EuclideanSpace ℝ (Fin 2) → G))
    (α : ℝ≥0) (p : ℝ) : Prop :=
  0 < α → α < 1 → 1 ≤ p →
    ∃ (C : ℝ) (P : Polynomial ℝ), 0 < C ∧ (∀ k, 0 ≤ P.coeff k) ∧
      ∀ (D : Set (EuclideanSpace ℝ (Fin 2)))
        (n₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (ℓ_φ arcLen supDeriv c_γ holderDeriv : ℝ),
        0 < ℓ_φ → 0 ≤ arcLen → 0 ≤ supDeriv → 0 < c_γ → 0 ≤ holderDeriv →
        ∀ g : EuclideanSpace ℝ (Fin 2) → F,
          MemLp g (ENNReal.ofReal p) volume → MemPiecewiseHolder α D g →
          MemLp (fun σ ↦ interfaceJump g (n₀ σ) σ) (ENNReal.ofReal p)
            (μH[1].restrict (frontier D)) →
          BddAbove (Set.range fun σ : frontier D ↦ ‖interfaceJump g (n₀ σ) σ‖) →
          MemPiecewiseHolder α D (T g) ∧
            pwHolderNorm α D (T g) ≤
              C * ((eLpNorm g (ENNReal.ofReal p) volume).toReal + pwHolderNorm α D g +
                ℓ_φ ^ (-(1 / p)) * (eLpNorm (fun σ ↦ interfaceJump g (n₀ σ) σ)
                  (ENNReal.ofReal p) (μH[1].restrict (frontier D))).toReal) +
              C * supNorm (fun σ : frontier D ↦ interfaceJump g (n₀ σ) σ) *
                (ℓ_φ ^ (-(α : ℝ)) + curveComplexity P arcLen supDeriv c_γ holderDeriv)

/-- Definitional unfolding of `TauCeti.HolderSpace.PiecewiseCZContinuityStatement`. -/
theorem piecewiseCZContinuityStatement_def {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (T : (EuclideanSpace ℝ (Fin 2) → F) → (EuclideanSpace ℝ (Fin 2) → G))
    (α : ℝ≥0) (p : ℝ) :
    PiecewiseCZContinuityStatement T α p = (0 < α → α < 1 → 1 ≤ p →
      ∃ (C : ℝ) (P : Polynomial ℝ), 0 < C ∧ (∀ k, 0 ≤ P.coeff k) ∧
        ∀ (D : Set (EuclideanSpace ℝ (Fin 2)))
          (n₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (ℓ_φ arcLen supDeriv c_γ holderDeriv : ℝ),
          0 < ℓ_φ → 0 ≤ arcLen → 0 ≤ supDeriv → 0 < c_γ → 0 ≤ holderDeriv →
          ∀ g : EuclideanSpace ℝ (Fin 2) → F,
            MemLp g (ENNReal.ofReal p) volume → MemPiecewiseHolder α D g →
            MemLp (fun σ ↦ interfaceJump g (n₀ σ) σ) (ENNReal.ofReal p)
              (μH[1].restrict (frontier D)) →
            BddAbove (Set.range fun σ : frontier D ↦ ‖interfaceJump g (n₀ σ) σ‖) →
            MemPiecewiseHolder α D (T g) ∧
              pwHolderNorm α D (T g) ≤
                C * ((eLpNorm g (ENNReal.ofReal p) volume).toReal + pwHolderNorm α D g +
                  ℓ_φ ^ (-(1 / p)) * (eLpNorm (fun σ ↦ interfaceJump g (n₀ σ) σ)
                    (ENNReal.ofReal p) (μH[1].restrict (frontier D))).toReal) +
                C * supNorm (fun σ : frontier D ↦ interfaceJump g (n₀ σ) σ) *
                  (ℓ_φ ^ (-(α : ℝ)) + curveComplexity P arcLen supDeriv c_γ holderDeriv)) := rfl

/-- Base case (under standard Lean axioms): the zero operator unconditionally satisfies
`PiecewiseCZContinuityStatement`
for every `α` and `p`. -/
theorem piecewiseCZContinuityStatement_zero {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (α : ℝ≥0) (p : ℝ) :
    PiecewiseCZContinuityStatement (0 : (EuclideanSpace ℝ (Fin 2) → F) →
      (EuclideanSpace ℝ (Fin 2) → G)) α p := fun _ _ _ ↦
  ⟨1, 0, one_pos, fun k ↦ by simp, fun D n₀ ℓ_φ arcLen supDeriv c_γ holderDeriv
      hℓ harc hsup hc hhold g _ _ _ _ ↦
    ⟨memPiecewiseHolder_zero α D, by
      rw [Pi.zero_apply, pwHolderNorm_zero]
      have hcomp := curveComplexity_nonneg (P := 0) (fun k ↦ by simp) harc hsup hc.le hhold
      have hterm1 : 0 ≤ (eLpNorm g (ENNReal.ofReal p) volume).toReal + pwHolderNorm α D g +
          ℓ_φ ^ (-(1 / p)) * (eLpNorm (fun σ ↦ interfaceJump g (n₀ σ) σ)
            (ENNReal.ofReal p) (μH[1].restrict (frontier D))).toReal :=
        add_nonneg (add_nonneg ENNReal.toReal_nonneg (pwHolderNorm_nonneg α D g))
          (mul_nonneg (Real.rpow_nonneg hℓ.le _) ENNReal.toReal_nonneg)
      have hterm2 : 0 ≤ supNorm (fun σ : frontier D ↦ interfaceJump g (n₀ σ) σ) *
          (ℓ_φ ^ (-(α : ℝ)) + curveComplexity 0 arcLen supDeriv c_γ holderDeriv) :=
        mul_nonneg (supNorm_nonneg _) (add_nonneg (Real.rpow_nonneg hℓ.le _) hcomp)
      linarith⟩⟩

/-- Characteristic indicator `𝟏_{B(0, 1)} : ℝ² → ℝ` of the open unit ball in `ℝ²`. -/
def unitBallIndicator : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1

/-- Definitional unfolding of `TauCeti.HolderSpace.unitBallIndicator`. -/
theorem unitBallIndicator_def :
    unitBallIndicator = (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1 := rfl

/-- **Strict inclusion witness (`C^α(ℝ²) ⊊ C^α_{pw, B(0, 1)}(ℝ²)` — piecewise regularity)**:
the indicator of `B(0, 1)` belongs to `MemPiecewiseHolder α (Metric.ball 0 1)` with vanishing
piecewise Hölder seminorm `pwHolderSeminorm α (Metric.ball 0 1) = 0`. -/
theorem memPiecewiseHolder_unitBallIndicator (α : ℝ≥0) :
    MemPiecewiseHolder α (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) unitBallIndicator ∧
      pwHolderSeminorm α (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) unitBallIndicator = 0 := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have h_in : Set.domRestrict B unitBallIndicator = Function.const B (1 : ℝ) := by
    ext ⟨x, hx⟩; exact Set.indicator_of_mem hx 1
  have h_out : Set.domRestrict Bᶜ unitBallIndicator = Function.const (Bᶜ : Set _) (0 : ℝ) := by
    ext ⟨x, hx⟩; exact Set.indicator_of_notMem hx 1
  refine ⟨⟨h_in ▸ memHolder_const, h_out ▸ memHolder_const,
    bddAbove_range_norm_of_le (M := 1) fun x ↦ ?_⟩, ?_⟩
  · rw [unitBallIndicator_def]; by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx]; simp
  · rw [pwHolderSeminorm_def, h_in, h_out, nnHolderNorm_const, nnHolderNorm_const]; simp

/-- **Strict inclusion witness (`C^α(ℝ²) ⊊ C^α_{pw, B(0, 1)}(ℝ²)` — global discontinuity)**:
`unitBallIndicator` is discontinuous on `ℝ²` (hence outside `C^α(ℝ²)` for every `0 < α`). -/
theorem not_continuous_unitBallIndicator : ¬ Continuous unitBallIndicator := by
  intro hcont
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_notMem : e₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_ball, dist_zero_right, he₀_norm]
  have hval_e₀ : unitBallIndicator e₀ = 0 := Set.indicator_of_notMem he₀_notMem 1
  have hseq : Tendsto (fun n : ℕ ↦ ((1 - ((n : ℝ) + 2)⁻¹) • e₀)) atTop (𝓝 e₀) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [sub_zero, one_smul] using ht.smul (tendsto_const_nhds (x := e₀))
  have hmem_n (n : ℕ) : (1 - ((n : ℝ) + 2)⁻¹) • e₀ ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    rw [abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))]
    linarith [inv_pos.mpr hpos]
  have heq : (unitBallIndicator ∘ fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • e₀) = fun _ ↦ (1 : ℝ) :=
    funext fun n ↦ Set.indicator_of_mem (hmem_n n) (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hlim1 : Tendsto (unitBallIndicator ∘ fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • e₀)
      atTop (𝓝 1) := heq ▸ tendsto_const_nhds
  have hlim0 : Tendsto (unitBallIndicator ∘ fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • e₀)
      atTop (𝓝 0) := hval_e₀ ▸ (hcont.tendsto e₀).comp hseq
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- The Gerono figure-eight curve `t ↦ (sin t, sin (2 t))` in `ℝ²`. -/
def figureEightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin t, Real.sin (2 * t)]

/-- Definitional unfolding of `TauCeti.HolderSpace.figureEightCurve`. -/
theorem figureEightCurve_def (t : ℝ) :
    figureEightCurve t = WithLp.toLp 2 ![Real.sin t, Real.sin (2 * t)] := rfl

/-- **Figure-eight sharpness witness**: `figureEightCurve` is smooth yet self-intersects at `0`
and `π`, hence fails `IsNonSelfIntersectingCurve` for every constant `c_γ : ℝ`. -/
theorem not_isNonSelfIntersectingCurve_figureEight (c_γ : ℝ) :
    ¬ IsNonSelfIntersectingCurve figureEightCurve c_γ := fun hγ ↦
  Real.pi_ne_zero.symm <| hγ.injective <| by ext i; fin_cases i <;> simp [figureEightCurve_def]

end PiecewiseCZAndSharpness

end TauCeti.HolderSpace
