module

public import PaperLib.Analysis.HarmonicAnalysis.DiscreteEnergy.ThickenedEnergy
public import PaperLib.Analysis.TwoEndsFurstenberg.TwoEnds
public import PaperLib.Topology.MetricSpace.SeparatedSet

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Truncated Parabolic Cylinder and Parabola Discretized 3-Energy Conjectures

This module formalizes the canonical (under standard Lean axioms) open conjectures for the
discretized $(3, \delta)$-additive energy of $\delta$-separated Katz–Tao sets on the truncated
parabolic cylinder $\mathcal{Y} = \{(x, x^2, z) : x, z \in [0, 1]\} \subset \mathbb{R}^3$ and on
the truncated parabola $\mathbb{P}^1_{\mathrm{tr}} = \{(x, x^2) : x \in [0, 1]\} \subset
\mathbb{R}^2$ (Orponen; Demeter), together with the reduction (under standard Lean axioms) theorem
showing that the parabolic cylinder 3-energy conjecture implies the parabola 3-energy conjecture.

In accordance with PaperLib open-conjecture conventions, both conjectures are defined strictly as
(under standard Lean axioms) `Prop` predicates with explicit `_def` / `_iff` unfolding lemmas and
zero axioms or `megatheorem`s.

## Main definitions

- `PaperLib.Metric.truncatedParabola`:
  the truncated parabola $\{(x, x^2) : x \in [0, 1]\} \subset \mathbb{R}^2$.
- `PaperLib.Metric.truncatedParabolicCylinder`:
  the truncated parabolic cylinder $\{(x, x^2, z) : x, z \in [0, 1]\} \subset \mathbb{R}^3$.
- `PaperLib.Metric.ParabolicCylinderThreeEnergyConjecture`:
  open discretized $(3, \delta)$-energy conjecture on the truncated parabolic cylinder for
  $1 < d \le 2$.
- `PaperLib.Metric.ParabolaThreeEnergyConjecture`:
  open discretized $(3, \delta)$-energy conjecture on the truncated parabola for $0 < s \le 1$.

## Main results

- `PaperLib.Metric.parabolaThreeEnergyConjecture_of_parabolicCylinderThreeEnergyConjecture`:
  unmarked (under standard Lean axioms) conditional theorem proving that
  `PaperLib.Metric.ParabolicCylinderThreeEnergyConjecture` implies
  `PaperLib.Metric.ParabolaThreeEnergyConjecture` via product lifting with a $\delta$-arithmetic
  progression in the flat $z$-direction.
- `PaperLib.Metric.origin_mem_truncatedParabola`,
  `PaperLib.Metric.one_one_mem_truncatedParabola`,
  `PaperLib.Metric.origin_mem_truncatedParabolicCylinder`,
  `PaperLib.Metric.one_one_one_mem_truncatedParabolicCylinder`:
  explicit boundary-point membership results.

## References

- J. Bourgain, *On the Erdős–Volkmann and Katz–Tao ring conjectures*, Geom. Funct. Anal. 13
  (2003), 334–365 (DOI: 10.1007/s000390300008).
- J. Bourgain, *The discretized sum-product and projection theorems*, J. Anal. Math. 112 (2010),
  193–236 (DOI: 10.1007/s11854-010-0028-x).
- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ Decoupling Conjecture*, Ann. of Math.
  (2) 182 (2015), 351–389 (DOI: 10.4007/annals.2015.182.1.9).
- T. Orponen and P. Shmerkin, *On the Hausdorff dimension of Furstenberg sets and orthogonal
  projections in the plane*, Duke Math. J. 172 (2023), 3559–3632
  (DOI: 10.1215/00127094-2022-0103).
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces: Fractals and Rectifiability*,
  Cambridge University Press, 1995 (DOI: 10.1017/cbo9780511623813).
- J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001
  (DOI: 10.1007/978-1-4613-0131-8).
-/

public section

open Function Metric Real Set
open scoped BigOperators

namespace PaperLib.Metric

/-! ### Truncated parabola and truncated parabolic cylinder -/

section Surfaces

/-- The truncated parabola $\{(x, x^2) : x \in [0, 1]\} \subset \mathbb{R}^2$. -/
def truncatedParabola : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = p 0 ^ 2}

/-- Definitional unfolding of `PaperLib.Metric.truncatedParabola`. -/
lemma truncatedParabola_def :
    truncatedParabola = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = p 0 ^ 2} :=
  by rfl

/-- Membership characterization for `PaperLib.Metric.truncatedParabola`. -/
@[grind =]
lemma mem_truncatedParabola_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ truncatedParabola ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = p 0 ^ 2 := by
  rfl

/-- The truncated parabolic cylinder $\{(x, x^2, z) : x, z \in [0, 1]\} \subset \mathbb{R}^3$. -/
def truncatedParabolicCylinder : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = p 0 ^ 2 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `PaperLib.Metric.truncatedParabolicCylinder`. -/
lemma truncatedParabolicCylinder_def :
    truncatedParabolicCylinder =
      {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = p 0 ^ 2 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `PaperLib.Metric.truncatedParabolicCylinder`. -/
@[grind =]
lemma mem_truncatedParabolicCylinder_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ truncatedParabolicCylinder ↔
      p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = p 0 ^ 2 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

end Surfaces

/-! ### Canonical open 3-energy conjectures -/

section Conjectures

/-- **Discretized 3-energy conjecture for the truncated parabolic cylinder**:
for every $1 < d \le 2$, every Katz–Tao constant $C > 0$, every tolerance factor $C_* > 0$,
and every $\varepsilon > 0$, there exists $K > 0$ such that for every $\delta \in (0, 1]$ and
every finite $\delta$-separated Katz–Tao $(\delta, d, C)$-set $S \subset \mathcal{Y}$,
$\mathrm{E}_{3, C_* \delta}(S) \le K \delta^{-\varepsilon} \max\{\delta^{-(3d + 2)},
\delta^{-(5d - 1)}\}$. -/
def ParabolicCylinderThreeEnergyConjecture : Prop :=
  ∀ d : ℝ, 1 < d → d ≤ 2 →
  ∀ C : ℝ, 0 < C →
  ∀ Cstar : ℝ, 0 < Cstar →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : ℝ, 0 < K ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
      (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ truncatedParabolicCylinder →
      IsSeparatedBy δ (S : Set (EuclideanSpace ℝ (Fin 3))) →
      IsKatzTaoSet δ d C (S : Set (EuclideanSpace ℝ (Fin 3))) →
      (thickenedThreeEnergy (Cstar * δ) S : ℝ) ≤
        K * δ ^ (-ε) * max (δ ^ (-(3 * d + 2))) (δ ^ (-(5 * d - 1)))

/-- Definitional unfolding of `PaperLib.Metric.ParabolicCylinderThreeEnergyConjecture`. -/
lemma parabolicCylinderThreeEnergyConjecture_def :
    ParabolicCylinderThreeEnergyConjecture =
      (∀ d : ℝ, 1 < d → d ≤ 2 →
        ∀ C : ℝ, 0 < C →
        ∀ Cstar : ℝ, 0 < Cstar →
        ∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, 0 < K ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
            (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ truncatedParabolicCylinder →
            IsSeparatedBy δ (S : Set (EuclideanSpace ℝ (Fin 3))) →
            IsKatzTaoSet δ d C (S : Set (EuclideanSpace ℝ (Fin 3))) →
            (thickenedThreeEnergy (Cstar * δ) S : ℝ) ≤
              K * δ ^ (-ε) * max (δ ^ (-(3 * d + 2))) (δ ^ (-(5 * d - 1)))) := by
  rfl

/-- Logical characterization of `PaperLib.Metric.ParabolicCylinderThreeEnergyConjecture`. -/
@[grind =]
lemma parabolicCylinderThreeEnergyConjecture_iff :
    ParabolicCylinderThreeEnergyConjecture ↔
      (∀ d : ℝ, 1 < d → d ≤ 2 →
        ∀ C : ℝ, 0 < C →
        ∀ Cstar : ℝ, 0 < Cstar →
        ∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, 0 < K ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
            (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ truncatedParabolicCylinder →
            IsSeparatedBy δ (S : Set (EuclideanSpace ℝ (Fin 3))) →
            IsKatzTaoSet δ d C (S : Set (EuclideanSpace ℝ (Fin 3))) →
            (thickenedThreeEnergy (Cstar * δ) S : ℝ) ≤
              K * δ ^ (-ε) * max (δ ^ (-(3 * d + 2))) (δ ^ (-(5 * d - 1)))) := by
  rfl

/-- **Discretized 3-energy conjecture for the truncated parabola** (Orponen):
for every $0 < s \le 1$, every Katz–Tao constant $C > 0$, every tolerance factor $C_* > 0$,
and every $\varepsilon > 0$, there exists $K > 0$ such that for every $\delta \in (0, 1]$ and
every finite $\delta$-separated Katz–Tao $(\delta, s, C)$-set
$A \subset \{(x, x^2) : x \in [0, 1]\}$,
$\mathrm{E}_{3, C_* \delta}(A) \le K \delta^{-\varepsilon} \max\{\delta^{-3s},
\delta^{-(5s - 1)}\}$. -/
def ParabolaThreeEnergyConjecture : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 →
  ∀ C : ℝ, 0 < C →
  ∀ Cstar : ℝ, 0 < Cstar →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : ℝ, 0 < K ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ truncatedParabola →
      IsSeparatedBy δ (A : Set (EuclideanSpace ℝ (Fin 2))) →
      IsKatzTaoSet δ s C (A : Set (EuclideanSpace ℝ (Fin 2))) →
      (thickenedThreeEnergy (Cstar * δ) A : ℝ) ≤
        K * δ ^ (-ε) * max (δ ^ (-(3 * s))) (δ ^ (-(5 * s - 1)))

/-- Definitional unfolding of `PaperLib.Metric.ParabolaThreeEnergyConjecture`. -/
lemma parabolaThreeEnergyConjecture_def :
    ParabolaThreeEnergyConjecture =
      (∀ s : ℝ, 0 < s → s ≤ 1 →
        ∀ C : ℝ, 0 < C →
        ∀ Cstar : ℝ, 0 < Cstar →
        ∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, 0 < K ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
            (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ truncatedParabola →
            IsSeparatedBy δ (A : Set (EuclideanSpace ℝ (Fin 2))) →
            IsKatzTaoSet δ s C (A : Set (EuclideanSpace ℝ (Fin 2))) →
            (thickenedThreeEnergy (Cstar * δ) A : ℝ) ≤
              K * δ ^ (-ε) * max (δ ^ (-(3 * s))) (δ ^ (-(5 * s - 1)))) := by
  rfl

/-- Logical characterization of `PaperLib.Metric.ParabolaThreeEnergyConjecture`. -/
@[grind =]
lemma parabolaThreeEnergyConjecture_iff :
    ParabolaThreeEnergyConjecture ↔
      (∀ s : ℝ, 0 < s → s ≤ 1 →
        ∀ C : ℝ, 0 < C →
        ∀ Cstar : ℝ, 0 < Cstar →
        ∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, 0 < K ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
            (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ truncatedParabola →
            IsSeparatedBy δ (A : Set (EuclideanSpace ℝ (Fin 2))) →
            IsKatzTaoSet δ s C (A : Set (EuclideanSpace ℝ (Fin 2))) →
            (thickenedThreeEnergy (Cstar * δ) A : ℝ) ≤
              K * δ ^ (-ε) * max (δ ^ (-(3 * s))) (δ ^ (-(5 * s - 1)))) := by
  rfl

end Conjectures

/-! ### Conditional reduction: parabolic cylinder implies parabola -/

section Reduction

/-- Lift a point `(x, y) ∈ ℝ²` and a height `z ∈ ℝ` to `(x, y, z) ∈ ℝ³`. -/
private noncomputable def liftCylinder (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1, z]

/-- Project `(x, y, z) ∈ ℝ³` onto `(x, y) ∈ ℝ²`. -/
private noncomputable def projXY (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0, q 1]

private lemma liftCylinder_apply_zero (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftCylinder p z 0 = p 0 :=
  rfl

private lemma liftCylinder_apply_one (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftCylinder p z 1 = p 1 :=
  rfl

private lemma liftCylinder_apply_two (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftCylinder p z 2 = z :=
  rfl

private lemma liftCylinder_inj {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {z₁ z₂ : ℝ}
    (h : liftCylinder p₁ z₁ = liftCylinder p₂ z₂) : p₁ = p₂ ∧ z₁ = z₂ := by
  have h0 : p₁ 0 = p₂ 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : p₁ 1 = p₂ 1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : z₁ = z₂ := congrFun (congrArg WithLp.ofLp h) 2
  refine ⟨?_, h2⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_sq_liftCylinder_sub (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    ‖liftCylinder p₁ z₁ - liftCylinder p₂ z₂‖ ^ 2 = ‖p₁ - p₂‖ ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    liftCylinder_apply_zero, liftCylinder_apply_one, liftCylinder_apply_two]

private lemma dist_projXY_le (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) :
    dist (projXY q₁) (projXY q₂) ≤ dist q₁ q₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖projXY q₁ - projXY q₂‖ ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      projXY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (q₁ 2 - q₂ 2)]
  nlinarith [norm_nonneg (projXY q₁ - projXY q₂), norm_nonneg (q₁ - q₂)]

private lemma abs_sub_two_le_dist (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) :
    |q₁ 2 - q₂ 2| ≤ dist q₁ q₂ := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (q₁ - q₂) (2 : Fin 3)
  simpa [Real.norm_eq_abs] using h

/-- Exact 3-energy lower bound for the integer range `{0, ..., m - 1}` (of size `m ≥ 1`):
by Cauchy–Schwarz on triple sums in `{0, ..., 3m - 3}`, the exact 3-energy is at least
`m ^ 6 / (3 * m)` (hence `3 * exactThreeEnergy (Finset.range m) ≥ m ^ 5`). -/
private lemma card_pow_five_le_three_mul_exactThreeEnergy_range {m : ℕ} (hm : 1 ≤ m) :
    m ^ 5 ≤ 3 * exactThreeEnergy ((Finset.range m).image (fun k : ℕ ↦ (k : ℝ))) := by
  set Z : Finset ℝ := (Finset.range m).image (fun k : ℕ ↦ (k : ℝ))
  have hZcard : Z.card = m := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  set S3 : Finset ℝ := (Z ×ˢ Z ×ˢ Z).image fun t ↦ t.1 + t.2.1 + t.2.2
  have hS3_sub : S3 ⊆ (Finset.range (3 * m)).image (fun k : ℕ ↦ (k : ℝ)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, b, c⟩, hmem, rfl⟩
    simp only [Finset.mem_product, Z, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, ⟨k, hk, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨i + j + k, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast
    ring
  have hS3_card : S3.card ≤ 3 * m := by
    calc
      S3.card ≤ ((Finset.range (3 * m)).image (fun k : ℕ ↦ (k : ℝ))).card :=
        Finset.card_le_card hS3_sub
      _ = 3 * m := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsum_counts :
      ∑ q ∈ S3, ((Z ×ˢ Z ×ˢ Z).filter fun t ↦ t.1 + t.2.1 + t.2.2 = q).card = m ^ 3 := by
    have hpart :
        ∑ q ∈ S3, ((Z ×ˢ Z ×ˢ Z).filter fun t ↦ t.1 + t.2.1 + t.2.2 = q).card =
          (Z ×ˢ Z ×ˢ Z).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, S3, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, ht, _⟩ ↦ ht, fun ht ↦ ⟨t.1 + t.2.1 + t.2.2, ⟨t, ht, rfl⟩, ht, rfl⟩⟩
      · intro q₁ _ q₂ _ hne
        refine Finset.disjoint_left.mpr fun t h1 h2 ↦ ?_
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hpart, Finset.card_product, Finset.card_product, hZcard]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S3
    (fun _ ↦ (1 : ℝ))
    (fun q ↦ (((Z ×ˢ Z ×ˢ Z).filter fun t ↦ t.1 + t.2.1 + t.2.2 = q).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_real :
      ∑ q ∈ S3, (((Z ×ˢ Z ×ˢ Z).filter fun t ↦ t.1 + t.2.1 + t.2.2 = q).card : ℝ) =
        (m : ℝ) ^ 3 := by
    exact_mod_cast hsum_counts
  have hE_real :
      ∑ q ∈ S3, (((Z ×ˢ Z ×ˢ Z).filter fun t ↦ t.1 + t.2.1 + t.2.2 = q).card : ℝ) ^ 2 =
        (exactThreeEnergy Z : ℝ) := by
    rw [exactThreeEnergy_eq_sum_sq]
    push_cast
    rfl
  rw [hsum_real, hE_real] at hcs
  have hS3_le : (S3.card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hS3_card
  have hE_nonneg : (0 : ℝ) ≤ (exactThreeEnergy Z : ℝ) := Nat.cast_nonneg _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hineq : (m : ℝ) ^ 6 ≤ (3 * (m : ℝ)) * (exactThreeEnergy Z : ℝ) := by
    have hpow6 : (m : ℝ) ^ 6 = ((m : ℝ) ^ 3) ^ 2 := by ring
    rw [hpow6]
    exact hcs.trans (mul_le_mul_of_nonneg_right hS3_le hE_nonneg)
  have hineq5 : (m : ℝ) ^ 5 ≤ 3 * (exactThreeEnergy Z : ℝ) := by
    nlinarith [pow_succ (m : ℝ) 5]
  exact_mod_cast hineq5

/-- **Unmarked (under standard Lean axioms) conditional reduction**: the discretized 3-energy
conjecture on the truncated parabolic cylinder
(`PaperLib.Metric.ParabolicCylinderThreeEnergyConjecture`) implies the discretized 3-energy
conjecture on the truncated parabola (`PaperLib.Metric.ParabolaThreeEnergyConjecture`).

The proof lifts any $\delta$-separated Katz–Tao $(\delta, s, C)$-set $A$ on the truncated parabola
to the product $S = A \times Z \subset \mathcal{Y}$ with the $\delta$-arithmetic progression
$Z = \{k \delta : 0 \le k \le \lfloor 1 / \delta \rfloor\} \subset [0, 1]$, verifies that $S$ is
$\delta$-separated and Katz–Tao $(\delta, s + 1, 3 C)$, and pairs every thickened additive
6-tuple in $A$ with every exact additive 6-tuple in $Z$. -/
theorem parabolaThreeEnergyConjecture_of_parabolicCylinderThreeEnergyConjecture :
    ParabolicCylinderThreeEnergyConjecture → ParabolaThreeEnergyConjecture := by
  intro hCyl s hs0 hs1 C hC Cstar hCstar ε hε
  have hd1 : 1 < s + 1 := by linarith
  have hd2 : s + 1 ≤ 2 := by linarith
  have hC' : 0 < 3 * C := by linarith
  obtain ⟨K, hKpos, hK⟩ := hCyl (s + 1) hd1 hd2 (3 * C) hC' Cstar hCstar ε hε
  refine ⟨3 * K, by positivity, ?_⟩
  intro δ hδ0 hδ1 A hA_sub hA_sep hA_kt
  classical
  set m : ℕ := ⌊1 / δ⌋₊ + 1
  have hm_ge : (1 : ℝ) / δ ≤ (m : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / δ)
    exact_mod_cast h.le
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_delta : ∀ k : ℕ, k < m → (k : ℝ) * δ ≤ 1 := by
    intro k hk
    have hk_le : k ≤ ⌊1 / δ⌋₊ := Nat.lt_succ_iff.mp hk
    have hk_real : (k : ℝ) ≤ 1 / δ :=
      (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (by positivity))
    exact (le_div_iff₀ hδ0).mp hk_real
  let Znat : Finset ℝ := (Finset.range m).image (fun k : ℕ ↦ (k : ℝ))
  let Z : Finset ℝ := (Finset.range m).image (fun k : ℕ ↦ (k : ℝ) * δ)
  let S : Finset (EuclideanSpace ℝ (Fin 3)) :=
    (A ×ˢ Z).image (fun q ↦ liftCylinder q.1 q.2)
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ truncatedParabolicCylinder := by
    intro q hq
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_product] at hq
    rcases hq with ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
    have ha' : a ∈ truncatedParabola := hA_sub ha
    rw [mem_truncatedParabola_iff] at ha'
    rw [mem_truncatedParabolicCylinder_iff, liftCylinder_apply_zero, liftCylinder_apply_one,
      liftCylinder_apply_two]
    refine ⟨ha'.1, ha'.2, ?_⟩
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    exact ⟨by positivity, hm_delta k (Finset.mem_range.mp hk)⟩
  have hS_sep : IsSeparatedBy δ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_product] at hq₁ hq₂
    rcases hq₁ with ⟨⟨a₁, z₁⟩, ⟨ha₁, hz₁⟩, rfl⟩
    rcases hq₂ with ⟨⟨a₂, z₂⟩, ⟨ha₂, hz₂⟩, rfl⟩
    have hsq := norm_sq_liftCylinder_sub a₁ a₂ z₁ z₂
    rw [dist_eq_norm]
    by_cases ha_eq : a₁ = a₂
    · subst ha_eq
      have hz_ne : z₁ ≠ z₂ := fun hz ↦ hne (by rw [hz])
      rcases Finset.mem_image.mp hz₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨k₂, _, rfl⟩
      have hk_ne : k₁ ≠ k₂ := fun hk ↦ hz_ne (by rw [hk])
      have habs_int : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hk_ne))
        exact_mod_cast h1
      have hdz : δ ≤ |(k₁ : ℝ) * δ - (k₂ : ℝ) * δ| := by
        have hfac : (k₁ : ℝ) * δ - (k₂ : ℝ) * δ = ((k₁ : ℝ) - (k₂ : ℝ)) * δ := by ring
        rw [hfac, abs_mul, abs_of_pos hδ0]
        nlinarith
      have hsq_ge :
          δ ^ 2 ≤ ‖liftCylinder a₁ ((k₁ : ℝ) * δ) - liftCylinder a₁ ((k₂ : ℝ) * δ)‖ ^ 2 := by
        rw [hsq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
        have hpow := pow_le_pow_left₀ hδ0.le hdz 2
        rwa [sq_abs] at hpow
      nlinarith [norm_nonneg (liftCylinder a₁ ((k₁ : ℝ) * δ) - liftCylinder a₁ ((k₂ : ℝ) * δ))]
    · have hda : δ ≤ ‖a₁ - a₂‖ := by
        simpa only [dist_eq_norm] using hA_sep ha₁ ha₂ ha_eq
      have hsq_ge : δ ^ 2 ≤ ‖liftCylinder a₁ z₁ - liftCylinder a₂ z₂‖ ^ 2 := by
        rw [hsq]
        nlinarith [pow_le_pow_left₀ hδ0.le hda 2, sq_nonneg (z₁ - z₂)]
      nlinarith [norm_nonneg (liftCylinder a₁ z₁ - liftCylinder a₂ z₂)]
  have hS_kt : IsKatzTaoSet δ (s + 1) (3 * C) (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨S.finite_toSet, ?_⟩
    intro x r hr
    set A_loc : Finset (EuclideanSpace ℝ (Fin 2)) :=
      A.filter fun a ↦ dist a (projXY x) ≤ r
    set Z_loc : Finset ℝ := Z.filter fun z ↦ |z - x 2| ≤ r
    have hsub_fin :
        ((S : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.closedBall x r) ⊆
          (((A_loc ×ˢ Z_loc).image fun q ↦ liftCylinder q.1 q.2) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
      intro q hq
      rcases hq with ⟨hqS, hqB⟩
      simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_product] at hqS
      rcases hqS with ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
      rw [Metric.mem_closedBall] at hqB
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
        A_loc, Z_loc]
      refine ⟨(a, z), ⟨⟨ha, ?_⟩, ⟨hz, ?_⟩⟩, rfl⟩
      · have hproj : projXY (liftCylinder a z) = a := by
          ext i
          fin_cases i <;> rfl
        rw [← hproj]
        exact (dist_projXY_le (liftCylinder a z) x).trans hqB
      · have htwo : (liftCylinder a z) 2 = z := rfl
        rw [← htwo]
        exact (abs_sub_two_le_dist (liftCylinder a z) x).trans hqB
    have hncard_le :
        (((S : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.closedBall x r).ncard : ℝ) ≤
          (A_loc.card : ℝ) * (Z_loc.card : ℝ) := by
      have h1 : ((S : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.closedBall x r).ncard ≤
          ((A_loc ×ˢ Z_loc).image fun q ↦ liftCylinder q.1 q.2).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_fin (Finset.finite_toSet _)
      have h2 : ((A_loc ×ˢ Z_loc).image fun q ↦ liftCylinder q.1 q.2).card ≤
          A_loc.card * Z_loc.card := by
        exact (Finset.card_image_le).trans (by rw [Finset.card_product])
      exact_mod_cast h1.trans h2
    have hA_loc_le : (A_loc.card : ℝ) ≤ C * (r / δ) ^ s := by
      have hset : (A_loc : Set (EuclideanSpace ℝ (Fin 2))) =
          (A : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall (projXY x) r := by
        ext a
        simp [A_loc, Metric.mem_closedBall]
      have hcard_eq : A_loc.card =
          ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall (projXY x) r).ncard := by
        rw [← hset, Set.ncard_coe_finset]
      rw [hcard_eq]
      exact hA_kt.ncard_inter_closedBall_le (projXY x) hr
    have hZ_loc_le : (Z_loc.card : ℝ) ≤ 3 * (r / δ) := by
      set lo : ℤ := ⌈(x 2 - r) / δ⌉
      set hi : ℤ := ⌊(x 2 + r) / δ⌋
      have hsub_Z : Z_loc ⊆ (Finset.Icc lo hi).image (fun k : ℤ ↦ (k : ℝ) * δ) := by
        intro z hz
        simp only [Z_loc, Finset.mem_filter, Z, Finset.mem_image] at hz
        rcases hz with ⟨⟨k, _, rfl⟩, habs⟩
        rw [abs_le] at habs
        refine Finset.mem_image.mpr ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨?_, ?_⟩, by norm_cast⟩
        · exact Int.ceil_le.mpr ((div_le_iff₀ hδ0).mpr (by norm_cast; linarith))
        · exact Int.le_floor.mpr ((le_div_iff₀ hδ0).mpr (by norm_cast; linarith))
      have hcard_le : Z_loc.card ≤ (Finset.Icc lo hi).card :=
        (Finset.card_le_card hsub_Z).trans Finset.card_image_le
      by_cases hle : lo ≤ hi
      · have hIcc : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ hi + 1 - lo := by omega
          have hcast : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
          have hcastR : (((hi + 1 - lo).toNat : ℤ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
            exact_mod_cast hcast
          rw [Int.cast_natCast] at hcastR
          linarith
        have hlo_ge : (x 2 - r) / δ ≤ (lo : ℝ) := Int.le_ceil _
        have hhi_le : (hi : ℝ) ≤ (x 2 + r) / δ := Int.floor_le _
        have h1 : 1 ≤ r / δ := (one_le_div hδ0).mpr hr
        have hcardR : (Z_loc.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
          rw [← hIcc]
          exact_mod_cast hcard_le
        have hdiff : (x 2 + r) / δ - (x 2 - r) / δ = 2 * (r / δ) := by ring
        linarith
      · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hle
        rw [hempty, Finset.card_empty] at hcard_le
        have hzero : Z_loc.card = 0 := Nat.eq_zero_of_le_zero hcard_le
        rw [hzero, Nat.cast_zero]
        have hr_pos : 0 < r := hδ0.trans_le hr
        positivity
    calc
      (((S : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.closedBall x r).ncard : ℝ)
        ≤ (A_loc.card : ℝ) * (Z_loc.card : ℝ) := hncard_le
      _ ≤ (C * (r / δ) ^ s) * (3 * (r / δ)) :=
          mul_le_mul hA_loc_le hZ_loc_le (Nat.cast_nonneg _)
            (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg (hδ0.le.trans hr) hδ0.le) s))
      _ = (3 * C) * (r / δ) ^ (s + 1) := by
          have hrdiv_pos : 0 < r / δ := div_pos (hδ0.trans_le hr) hδ0
          rw [Real.rpow_add hrdiv_pos, Real.rpow_one]
          ring
  have hE_prod :
      thickenedThreeEnergy (Cstar * δ) A * exactThreeEnergy Znat ≤
        thickenedThreeEnergy (Cstar * δ) S := by
    rw [thickenedThreeEnergy_def, exactThreeEnergy_def, thickenedThreeEnergy_def]
    let fA := @Finset.filter (Fin 6 → EuclideanSpace ℝ (Fin 2))
      (fun p ↦ ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ≤ Cstar * δ)
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin 6 ↦ A)
    let fZ := @Finset.filter (Fin 6 → ℝ)
      (fun z ↦ z 0 + z 1 + z 2 = z 3 + z 4 + z 5)
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin 6 ↦ Znat)
    let fS := @Finset.filter (Fin 6 → EuclideanSpace ℝ (Fin 3))
      (fun q ↦ ‖q 0 + q 1 + q 2 - q 3 - q 4 - q 5‖ ≤ Cstar * δ)
      (Classical.decPred _) (Fintype.piFinset fun _ : Fin 6 ↦ S)
    change fA.card * fZ.card ≤ fS.card
    rw [← Finset.card_product]
    let Φ : (Fin 6 → EuclideanSpace ℝ (Fin 2)) × (Fin 6 → ℝ) →
        (Fin 6 → EuclideanSpace ℝ (Fin 3)) :=
      fun pq i ↦ liftCylinder (pq.1 i) (pq.2 i * δ)
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · rintro ⟨p, z⟩ hpz
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        Fintype.mem_piFinset, fA, fZ, fS] at hpz ⊢
      rcases hpz with ⟨⟨hpA, hpnorm⟩, ⟨hzZ, hzeq⟩⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [S, Finset.mem_image, Finset.mem_product, Φ]
        refine ⟨(p i, z i * δ), ⟨hpA i, ?_⟩, rfl⟩
        rcases Finset.mem_image.mp (hzZ i) with ⟨k, hk, hkz⟩
        exact Finset.mem_image.mpr ⟨k, hk, by rw [hkz]⟩
      · have hnorm_eq :
            ‖Φ (p, z) 0 + Φ (p, z) 1 + Φ (p, z) 2 - Φ (p, z) 3 - Φ (p, z) 4 - Φ (p, z) 5‖ ^ 2 =
              ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply,
            Real.norm_eq_abs, sq_abs, Φ, liftCylinder_apply_zero, liftCylinder_apply_one,
            liftCylinder_apply_two]
          have hzt :
              z 0 * δ + z 1 * δ + z 2 * δ - z 3 * δ - z 4 * δ - z 5 * δ = 0 := by
            have : (z 0 + z 1 + z 2) - (z 3 + z 4 + z 5) = 0 := sub_eq_zero.mpr hzeq
            calc
              z 0 * δ + z 1 * δ + z 2 * δ - z 3 * δ - z 4 * δ - z 5 * δ
                = ((z 0 + z 1 + z 2) - (z 3 + z 4 + z 5)) * δ := by ring
              _ = 0 := by rw [this, zero_mul]
          rw [hzt, zero_pow two_ne_zero, add_zero]
        have hnorm :
            ‖Φ (p, z) 0 + Φ (p, z) 1 + Φ (p, z) 2 - Φ (p, z) 3 - Φ (p, z) 4 - Φ (p, z) 5‖ =
              ‖p 0 + p 1 + p 2 - p 3 - p 4 - p 5‖ := by
          nlinarith [norm_nonneg
            (Φ (p, z) 0 + Φ (p, z) 1 + Φ (p, z) 2 - Φ (p, z) 3 - Φ (p, z) 4 - Φ (p, z) 5),
            norm_nonneg (p 0 + p 1 + p 2 - p 3 - p 4 - p 5)]
        rw [hnorm]
        exact hpnorm
    · rintro ⟨p₁, z₁⟩ _ ⟨p₂, z₂⟩ _ hΦ
      have hpoint : ∀ i : Fin 6, p₁ i = p₂ i ∧ z₁ i * δ = z₂ i * δ := fun i ↦
        liftCylinder_inj (congrFun hΦ i)
      exact Prod.ext (funext fun i ↦ (hpoint i).1)
        (funext fun i ↦ mul_right_cancel₀ hδ0.ne' (hpoint i).2)
  have hZ_lower : (m : ℝ) ^ 5 ≤ 3 * (exactThreeEnergy Znat : ℝ) := by
    exact_mod_cast card_pow_five_le_three_mul_exactThreeEnergy_range hm_pos
  have hdelta_pow_five : δ ^ (-5 : ℝ) ≤ (m : ℝ) ^ 5 := by
    have hinv : δ ^ (-5 : ℝ) = (1 / δ) ^ 5 := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ0.le, Real.rpow_natCast,
        one_div, inv_pow]
    rw [hinv]
    exact pow_le_pow_left₀ (by positivity) hm_ge 5
  have hcyl_bound := hK δ hδ0 hδ1 S hS_sub hS_sep hS_kt
  have hprod_real :
      (thickenedThreeEnergy (Cstar * δ) A : ℝ) * (exactThreeEnergy Znat : ℝ) ≤
        (thickenedThreeEnergy (Cstar * δ) S : ℝ) := by
    exact_mod_cast hE_prod
  have hmul :
      (thickenedThreeEnergy (Cstar * δ) A : ℝ) * δ ^ (-5 : ℝ) ≤
        3 * (K * δ ^ (-ε) * max (δ ^ (-(3 * (s + 1) + 2))) (δ ^ (-(5 * (s + 1) - 1)))) := by
    calc
      (thickenedThreeEnergy (Cstar * δ) A : ℝ) * δ ^ (-5 : ℝ)
        ≤ (thickenedThreeEnergy (Cstar * δ) A : ℝ) * (m : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left hdelta_pow_five (Nat.cast_nonneg _)
      _ ≤ (thickenedThreeEnergy (Cstar * δ) A : ℝ) * (3 * (exactThreeEnergy Znat : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ_lower (Nat.cast_nonneg _)
      _ = 3 * ((thickenedThreeEnergy (Cstar * δ) A : ℝ) * (exactThreeEnergy Znat : ℝ)) := by ring
      _ ≤ 3 * (thickenedThreeEnergy (Cstar * δ) S : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_real (by norm_num)
      _ ≤ 3 * (K * δ ^ (-ε) * max (δ ^ (-(3 * (s + 1) + 2))) (δ ^ (-(5 * (s + 1) - 1)))) :=
          mul_le_mul_of_nonneg_left hcyl_bound (by norm_num)
  have hmax_factor :
      max (δ ^ (-(3 * (s + 1) + 2))) (δ ^ (-(5 * (s + 1) - 1))) =
        max (δ ^ (-(3 * s))) (δ ^ (-(5 * s - 1))) * δ ^ (-5 : ℝ) := by
    have h1 : δ ^ (-(3 * (s + 1) + 2)) = δ ^ (-(3 * s)) * δ ^ (-5 : ℝ) := by
      rw [← Real.rpow_add hδ0]
      congr 1
      ring
    have h2 : δ ^ (-(5 * (s + 1) - 1)) = δ ^ (-(5 * s - 1)) * δ ^ (-5 : ℝ) := by
      rw [← Real.rpow_add hδ0]
      congr 1
      ring
    rw [h1, h2, max_mul_of_nonneg _ _ (Real.rpow_nonneg hδ0.le _)]
  rw [hmax_factor] at hmul
  have hpow_pos : 0 < δ ^ (-5 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  have hmul' :
      (thickenedThreeEnergy (Cstar * δ) A : ℝ) * δ ^ (-5 : ℝ) ≤
        ((3 * K) * δ ^ (-ε) * max (δ ^ (-(3 * s))) (δ ^ (-(5 * s - 1)))) * δ ^ (-5 : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hmul' hpow_pos

end Reduction

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- The origin `(0, 0)` belongs to `PaperLib.Metric.truncatedParabola`. -/
theorem origin_mem_truncatedParabola :
    (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ truncatedParabola := by
  rw [mem_truncatedParabola_iff]
  norm_num

/-- The endpoint `(1, 1)` belongs to `PaperLib.Metric.truncatedParabola`. -/
theorem one_one_mem_truncatedParabola :
    (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ truncatedParabola := by
  rw [mem_truncatedParabola_iff]
  norm_num

/-- Separation witness: `(1, 0)` does not belong to `PaperLib.Metric.truncatedParabola`. -/
private theorem notMem_truncatedParabola_witness :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉ truncatedParabola := by
  rw [mem_truncatedParabola_iff]
  norm_num

/-- The origin `(0, 0, 0)` belongs to `PaperLib.Metric.truncatedParabolicCylinder`. -/
theorem origin_mem_truncatedParabolicCylinder :
    (WithLp.toLp 2 ![0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ truncatedParabolicCylinder := by
  rw [mem_truncatedParabolicCylinder_iff]
  norm_num

/-- The corner `(1, 1, 1)` belongs to `PaperLib.Metric.truncatedParabolicCylinder`. -/
theorem one_one_one_mem_truncatedParabolicCylinder :
    (WithLp.toLp 2 ![1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∈ truncatedParabolicCylinder := by
  rw [mem_truncatedParabolicCylinder_iff]
  norm_num

/-- Separation witness: `(1, 0, 0)` does not belong to
`PaperLib.Metric.truncatedParabolicCylinder`. -/
private theorem notMem_truncatedParabolicCylinder_witness :
    (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ truncatedParabolicCylinder := by
  rw [mem_truncatedParabolicCylinder_iff]
  norm_num

end Witnesses

end PaperLib.Metric
