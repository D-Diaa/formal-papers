module

public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Weighted Function Spaces, Weighted Oscillation Seminorms, and Hairer–Mattingly Equivalence

Weighted $L^p$ membership, weighted supremum norms, weighted oscillation seminorms, the
Hairer–Mattingly seminorm equivalence, and Japanese-bracket power weights on normed spaces.

## Main Definitions

* `WeightedFunctionSpace.MemWeightedLp`: weighted $L^p$ membership of $g : X \to F$.
* `WeightedFunctionSpace.HasWeightedSupBound` / `WeightedFunctionSpace.weightedSupNorm`:
  boundedness and norm $\|u\|_{L^\infty(w)} = \sup_{x \in X} |w(x)| \|u(x)\|$.
* `WeightedFunctionSpace.HasWeightedOscBound` / `WeightedFunctionSpace.weightedOscSeminorm`:
  boundedness and seminorm $[u]_w = \sup_{x, y \in X} |u(x) - u(y)| / (w(x) + w(y))$.
* `WeightedFunctionSpace.japaneseWeight`: Japanese-bracket weight $\langle x \rangle^k$.

## Main Results

* `WeightedFunctionSpace.exists_shift_weightedSupNorm_eq_weightedOscSeminorm`,
  `WeightedFunctionSpace.sInf_weightedSupNorm_add_const_eq_weightedOscSeminorm`, and
  `WeightedFunctionSpace.iInf_weightedSupNorm_add_const_eq_weightedOscSeminorm`: Hairer–Mattingly
  equivalence $\inf_c \|u + c\|_{L^\infty(w^{-1})} = [u]_w$.
* `WeightedFunctionSpace.weightedOscSeminorm_id_japaneseWeight_one` and
  `WeightedFunctionSpace.weightedSupNorm_id_japaneseWeight_neg_one`: concrete evaluations on
  $\mathbb{R}$.

## Axioms

All results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace WeightedFunctionSpace

open MeasureTheory Set
open scoped ENNReal Pointwise

private theorem sSup_insert_zero_range_mul {α : Type*} {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    sSup (insert (0 : ℝ) (Set.range fun a ↦ c * f a)) =
      c * sSup (insert (0 : ℝ) (Set.range f)) := by
  have hSet : insert (0 : ℝ) (Set.range fun a ↦ c * f a) = c • insert (0 : ℝ) (Set.range f) := by
    ext y; constructor
    · rintro (rfl | ⟨a, rfl⟩)
      exacts [⟨0, Set.mem_insert 0 _, by simp⟩, ⟨f a, Set.mem_insert_of_mem 0 ⟨a, rfl⟩, rfl⟩]
    · rintro ⟨z, rfl | ⟨a, rfl⟩, rfl⟩
      exacts [by simp, Set.mem_insert_of_mem 0 ⟨a, rfl⟩]
  rw [hSet, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-! ### Weighted $L^p$ membership -/

section WeightedLp

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weighted $L^p$ membership: $x \mapsto \varphi(x) \cdot g(x)$ belongs to $L^p(\mu)$. -/
def MemWeightedLp (p : ℝ≥0∞) (φ : X → ℝ) (μ : Measure X) (g : X → F) : Prop :=
  MemLp (fun x ↦ φ x • g x) p μ

/-- Functional definition of `MemWeightedLp`. -/
theorem memWeightedLp_def (p : ℝ≥0∞) (φ : X → ℝ) (μ : Measure X) :
    MemWeightedLp (F := F) p φ μ = fun g ↦ MemLp (fun x ↦ φ x • g x) p μ := by rfl

/-- Characterization of `MemWeightedLp` in terms of `MeasureTheory.MemLp`. -/
@[simp, grind =] theorem memWeightedLp_iff (p : ℝ≥0∞) (φ : X → ℝ) (μ : Measure X) (g : X → F) :
    MemWeightedLp p φ μ g ↔ MemLp (fun x ↦ φ x • g x) p μ := Iff.rfl

/-- The zero function belongs to every weighted $L^p$ space. -/
theorem memWeightedLp_zero (p : ℝ≥0∞) (φ : X → ℝ) (μ : Measure X) :
    MemWeightedLp p φ μ (0 : X → F) := by rw [memWeightedLp_iff]; simp

/-- Weighted $L^p$ membership is closed under addition. -/
theorem MemWeightedLp.add {p : ℝ≥0∞} {φ : X → ℝ} {μ : Measure X} {f g : X → F}
    (hf : MemWeightedLp p φ μ f) (hg : MemWeightedLp p φ μ g) :
    MemWeightedLp p φ μ (f + g) := by
  rw [memWeightedLp_iff] at hf hg ⊢
  convert hf.add hg using 1; ext x; simp [Pi.add_apply, smul_add]

/-- Weighted $L^p$ membership is closed under negation. -/
theorem MemWeightedLp.neg {p : ℝ≥0∞} {φ : X → ℝ} {μ : Measure X} {f : X → F}
    (hf : MemWeightedLp p φ μ f) : MemWeightedLp p φ μ (-f) := by
  rw [memWeightedLp_iff] at hf ⊢
  convert hf.neg using 1; ext x; simp [Pi.neg_apply, smul_neg]

/-- Weighted $L^p$ membership is closed under subtraction. -/
theorem MemWeightedLp.sub {p : ℝ≥0∞} {φ : X → ℝ} {μ : Measure X} {f g : X → F}
    (hf : MemWeightedLp p φ μ f) (hg : MemWeightedLp p φ μ g) :
    MemWeightedLp p φ μ (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Weighted $L^p$ membership is closed under real scalar multiplication. -/
theorem MemWeightedLp.smul {p : ℝ≥0∞} {φ : X → ℝ} {μ : Measure X} {f : X → F}
    (c : ℝ) (hf : MemWeightedLp p φ μ f) : MemWeightedLp p φ μ (c • f) := by
  rw [memWeightedLp_iff] at hf ⊢
  convert hf.const_smul c using 1; ext x; rw [Pi.smul_apply, Pi.smul_apply, smul_comm]

end WeightedLp

/-! ### Weighted supremum norm -/

section WeightedSupNorm

variable {X F : Type*} [SeminormedAddCommGroup F]

/-- Boundedness predicate for the weighted supremum norm of $u : X \to F$ with weight $w$. -/
def HasWeightedSupBound (w : X → ℝ) (u : X → F) : Prop :=
  BddAbove (Set.range fun x ↦ |w x| * ‖u x‖)

/-- Functional definition of `HasWeightedSupBound`. -/
theorem hasWeightedSupBound_def (w : X → ℝ) :
    HasWeightedSupBound (F := F) w = fun u ↦ BddAbove (Set.range fun x ↦ |w x| * ‖u x‖) := by rfl

/-- Characterization of `HasWeightedSupBound`. -/
@[simp, grind =] theorem hasWeightedSupBound_iff (w : X → ℝ) (u : X → F) :
    HasWeightedSupBound w u ↔ BddAbove (Set.range fun x ↦ |w x| * ‖u x‖) := Iff.rfl

/-- Weighted supremum norm $\|u\|_{L^\infty(w)} = \sup_{x \in X} |w(x)| \|u(x)\|$. -/
noncomputable def weightedSupNorm (w : X → ℝ) (u : X → F) : ℝ :=
  sSup (insert 0 (Set.range fun x ↦ |w x| * ‖u x‖))

/-- Functional definition of `weightedSupNorm`. -/
theorem weightedSupNorm_def (w : X → ℝ) :
    weightedSupNorm (F := F) w =
      fun u ↦ sSup (insert 0 (Set.range fun x ↦ |w x| * ‖u x‖)) := by rfl

/-- Pointwise evaluation formula for `weightedSupNorm`. -/
theorem weightedSupNorm_apply (w : X → ℝ) (u : X → F) :
    weightedSupNorm w u = sSup (insert 0 (Set.range fun x ↦ |w x| * ‖u x‖)) := by rfl

/-- The weighted supremum norm is always nonnegative. -/
theorem weightedSupNorm_nonneg (w : X → ℝ) (u : X → F) : 0 ≤ weightedSupNorm w u := by
  rw [weightedSupNorm_apply]
  exact Real.sSup_nonneg (by rintro y (rfl | ⟨x, rfl⟩); exacts [le_rfl, by positivity])

/-- Pointwise bound $|w(x)| \|u(x)\| \le \|u\|_{L^\infty(w)}$ under `HasWeightedSupBound`. -/
theorem mul_norm_le_weightedSupNorm {w : X → ℝ} {u : X → F}
    (hu : HasWeightedSupBound w u) (x : X) : |w x| * ‖u x‖ ≤ weightedSupNorm w u := by
  rw [weightedSupNorm_apply]
  exact le_csSup ((hasWeightedSupBound_iff w u).mp hu |>.insert 0)
    (Set.mem_insert_of_mem 0 ⟨x, rfl⟩)

/-- Upper bound criterion for `weightedSupNorm`. -/
theorem weightedSupNorm_le {w : X → ℝ} {u : X → F} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, |w x| * ‖u x‖ ≤ M) : weightedSupNorm w u ≤ M := by
  rw [weightedSupNorm_apply]
  exact csSup_le (Set.insert_nonempty 0 _) (by rintro y (rfl | ⟨x, rfl⟩); exacts [hM, h x])

/-- Uniform upper bound implies `HasWeightedSupBound`. -/
theorem hasWeightedSupBound_of_forall_le {w : X → ℝ} {u : X → F} {M : ℝ}
    (h : ∀ x, |w x| * ‖u x‖ ≤ M) : HasWeightedSupBound w u := by
  rw [hasWeightedSupBound_iff]; exact ⟨M, by rintro _ ⟨x, rfl⟩; exact h x⟩

/-- The weighted supremum norm of the zero function vanishes. -/
@[simp] theorem weightedSupNorm_zero (w : X → ℝ) : weightedSupNorm w (0 : X → F) = 0 :=
  le_antisymm (weightedSupNorm_le le_rfl fun x ↦ by simp) (weightedSupNorm_nonneg w 0)

/-- The weighted supremum norm is invariant under negation. -/
@[simp] theorem weightedSupNorm_neg (w : X → ℝ) (u : X → F) :
    weightedSupNorm w (-u) = weightedSupNorm w u := by
  simp only [weightedSupNorm_apply, Pi.neg_apply, norm_neg]

private theorem mul_norm_add_le_weightedSupNorm_add {w : X → ℝ} {u v : X → F}
    (hu : HasWeightedSupBound w u) (hv : HasWeightedSupBound w v) (x : X) :
    |w x| * ‖(u + v) x‖ ≤ weightedSupNorm w u + weightedSupNorm w v := by
  have h1 := mul_le_mul_of_nonneg_left (norm_add_le (u x) (v x)) (abs_nonneg (w x))
  rw [mul_add] at h1; rw [Pi.add_apply]
  linarith [mul_norm_le_weightedSupNorm hu x, mul_norm_le_weightedSupNorm hv x]

/-- Subadditivity of `HasWeightedSupBound`. -/
theorem HasWeightedSupBound.add {w : X → ℝ} {u v : X → F}
    (hu : HasWeightedSupBound w u) (hv : HasWeightedSupBound w v) :
    HasWeightedSupBound w (u + v) :=
  hasWeightedSupBound_of_forall_le (mul_norm_add_le_weightedSupNorm_add hu hv)

/-- Negation preserves `HasWeightedSupBound`. -/
theorem HasWeightedSupBound.neg {w : X → ℝ} {u : X → F}
    (hu : HasWeightedSupBound w u) : HasWeightedSupBound w (-u) := by
  simpa [hasWeightedSupBound_iff, Pi.neg_apply, norm_neg] using hu

/-- Subtraction preserves `HasWeightedSupBound`. -/
theorem HasWeightedSupBound.sub {w : X → ℝ} {u v : X → F}
    (hu : HasWeightedSupBound w u) (hv : HasWeightedSupBound w v) :
    HasWeightedSupBound w (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Triangle inequality for the weighted supremum norm. -/
theorem weightedSupNorm_add_le {w : X → ℝ} {u v : X → F}
    (hu : HasWeightedSupBound w u) (hv : HasWeightedSupBound w v) :
    weightedSupNorm w (u + v) ≤ weightedSupNorm w u + weightedSupNorm w v :=
  weightedSupNorm_le (add_nonneg (weightedSupNorm_nonneg w u) (weightedSupNorm_nonneg w v))
    (mul_norm_add_le_weightedSupNorm_add hu hv)

/-- Scalar multiplication preserves `HasWeightedSupBound`. -/
theorem HasWeightedSupBound.smul [NormedSpace ℝ F] {w : X → ℝ} {u : X → F}
    (c : ℝ) (hu : HasWeightedSupBound w u) : HasWeightedSupBound w (c • u) :=
  hasWeightedSupBound_of_forall_le (M := |c| * weightedSupNorm w u) fun x ↦ by
    have h := mul_le_mul_of_nonneg_left (mul_norm_le_weightedSupNorm hu x) (abs_nonneg c)
    simpa [Pi.smul_apply, norm_smul, mul_left_comm] using h

/-- Positive homogeneity of the weighted supremum norm under real scalar multiplication. -/
theorem weightedSupNorm_smul [NormedSpace ℝ F] (w : X → ℝ) (c : ℝ) (u : X → F) :
    weightedSupNorm w (c • u) = |c| * weightedSupNorm w u := by
  have hfun : (fun x ↦ |w x| * ‖(c • u) x‖) = fun x ↦ |c| * (|w x| * ‖u x‖) := by
    ext x; simp [Pi.smul_apply, norm_smul]; ring
  rw [weightedSupNorm_apply, weightedSupNorm_apply, hfun,
    sSup_insert_zero_range_mul (abs_nonneg c)]

end WeightedSupNorm

section WeightedSupNormDefinite

/-- Definiteness of the weighted supremum norm for a nowhere-vanishing weight on a normed group. -/
theorem weightedSupNorm_eq_zero_iff {X F : Type*} [NormedAddCommGroup F]
    {w : X → ℝ} (hw : ∀ x, w x ≠ 0) {u : X → F} (hu : HasWeightedSupBound w u) :
    weightedSupNorm w u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ weightedSupNorm_zero w⟩
  ext x
  have heq : |w x| * ‖u x‖ = 0 :=
    le_antisymm (h0 ▸ mul_norm_le_weightedSupNorm hu x) (by positivity)
  exact norm_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (abs_ne_zero.mpr (hw x)))

end WeightedSupNormDefinite

/-! ### Weighted oscillation seminorm -/

section WeightedOscSeminorm

variable {X : Type*}

/-- Boundedness predicate for the weighted oscillation seminorm of $u : X \to \mathbb{R}$. -/
def HasWeightedOscBound (w : X → ℝ) (u : X → ℝ) : Prop :=
  BddAbove (Set.range fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2))

/-- Functional definition of `HasWeightedOscBound`. -/
theorem hasWeightedOscBound_def (w : X → ℝ) :
    HasWeightedOscBound w =
      fun u ↦ BddAbove (Set.range fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2)) := by rfl

/-- Characterization of `HasWeightedOscBound`. -/
@[simp, grind =] theorem hasWeightedOscBound_iff (w : X → ℝ) (u : X → ℝ) :
    HasWeightedOscBound w u ↔
      BddAbove (Set.range fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2)) := Iff.rfl

/-- Weighted oscillation seminorm $[u]_w = \sup_{x, y \in X} |u(x) - u(y)| / (w(x) + w(y))$. -/
noncomputable def weightedOscSeminorm (w : X → ℝ) (u : X → ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2)))

/-- Functional definition of `weightedOscSeminorm`. -/
theorem weightedOscSeminorm_def (w : X → ℝ) :
    weightedOscSeminorm w = fun u ↦
      sSup (insert 0 (Set.range fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2))) := by rfl

/-- Pointwise evaluation formula for `weightedOscSeminorm`. -/
theorem weightedOscSeminorm_apply (w : X → ℝ) (u : X → ℝ) :
    weightedOscSeminorm w u =
      sSup (insert 0 (Set.range fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2))) := by rfl

/-- The weighted oscillation seminorm is always nonnegative. -/
theorem weightedOscSeminorm_nonneg (w : X → ℝ) (u : X → ℝ) : 0 ≤ weightedOscSeminorm w u := by
  rw [weightedOscSeminorm_apply]
  by_cases hbdd : BddAbove (insert (0 : ℝ) (Set.range fun p : X × X ↦
      |u p.1 - u p.2| / (w p.1 + w p.2)))
  exacts [le_csSup hbdd (Set.mem_insert 0 _), by rw [Real.sSup_of_not_bddAbove hbdd]]

/-- Quotient bound $|u(x) - u(y)| / (w(x) + w(y)) \le [u]_w$ under `HasWeightedOscBound`. -/
theorem abs_sub_div_le_weightedOscSeminorm {w u : X → ℝ} (hu : HasWeightedOscBound w u) (x y : X) :
    |u x - u y| / (w x + w y) ≤ weightedOscSeminorm w u := by
  rw [weightedOscSeminorm_apply]
  exact le_csSup ((hasWeightedOscBound_iff w u).mp hu |>.insert 0)
    (Set.mem_insert_of_mem 0 ⟨(x, y), rfl⟩)

/-- Multiplicative oscillation bound $|u(x) - u(y)| \le [u]_w (w(x) + w(y))$ for $w > 0$. -/
theorem abs_sub_le_weightedOscSeminorm_mul {w : X → ℝ} (hw : ∀ x, 0 < w x) {u : X → ℝ}
    (hu : HasWeightedOscBound w u) (x y : X) :
    |u x - u y| ≤ weightedOscSeminorm w u * (w x + w y) :=
  (div_le_iff₀ (add_pos (hw x) (hw y))).mp (abs_sub_div_le_weightedOscSeminorm hu x y)

/-- Upper bound criterion for `weightedOscSeminorm`. -/
theorem weightedOscSeminorm_le {w : X → ℝ} (hw : ∀ x, 0 < w x) {u : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y, |u x - u y| ≤ M * (w x + w y)) : weightedOscSeminorm w u ≤ M := by
  rw [weightedOscSeminorm_apply]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨⟨x, y⟩, rfl⟩); exacts [hM, (div_le_iff₀ (add_pos (hw x) (hw y))).mpr (h x y)]

/-- Uniform oscillation bound implies `HasWeightedOscBound`. -/
theorem hasWeightedOscBound_of_forall_le {w : X → ℝ} (hw : ∀ x, 0 < w x) {u : X → ℝ} {M : ℝ}
    (h : ∀ x y, |u x - u y| ≤ M * (w x + w y)) : HasWeightedOscBound w u := by
  rw [hasWeightedOscBound_iff]
  exact ⟨M, by rintro _ ⟨⟨x, y⟩, rfl⟩; exact (div_le_iff₀ (add_pos (hw x) (hw y))).mpr (h x y)⟩

/-- The weighted oscillation seminorm of any constant function is zero. -/
@[simp] theorem weightedOscSeminorm_const (w : X → ℝ) (c : ℝ) :
    weightedOscSeminorm w (fun _ ↦ c) = 0 := by
  refine le_antisymm ?_ (weightedOscSeminorm_nonneg w _)
  rw [weightedOscSeminorm_apply]
  exact csSup_le (Set.insert_nonempty 0 _)
    (by rintro r (rfl | ⟨⟨x, y⟩, rfl⟩); exacts [le_rfl, by simp])

/-- Adding a constant does not change the weighted oscillation seminorm. -/
@[simp] theorem weightedOscSeminorm_add_const (w : X → ℝ) (u : X → ℝ) (c : ℝ) :
    weightedOscSeminorm w (fun x ↦ u x + c) = weightedOscSeminorm w u := by
  simp only [weightedOscSeminorm_apply, add_sub_add_right_eq_sub]

private theorem oscQuot_neg (w u : X → ℝ) :
    (fun p : X × X ↦ |(-u) p.1 - (-u) p.2| / (w p.1 + w p.2)) =
      fun p : X × X ↦ |u p.1 - u p.2| / (w p.1 + w p.2) := by
  ext ⟨x, y⟩; simp only [Pi.neg_apply]; rw [show -u x - -u y = -(u x - u y) by ring, abs_neg]

/-- Negation does not change the weighted oscillation seminorm. -/
@[simp] theorem weightedOscSeminorm_neg (w : X → ℝ) (u : X → ℝ) :
    weightedOscSeminorm w (-u) = weightedOscSeminorm w u := by
  simp only [weightedOscSeminorm_apply, oscQuot_neg]

/-- Positive homogeneity of the weighted oscillation seminorm under real scalar multiplication. -/
theorem weightedOscSeminorm_smul (w : X → ℝ) (c : ℝ) (u : X → ℝ) :
    weightedOscSeminorm w (c • u) = |c| * weightedOscSeminorm w u := by
  have hfun : (fun p : X × X ↦ |(c • u) p.1 - (c • u) p.2| / (w p.1 + w p.2)) =
      fun p : X × X ↦ |c| * (|u p.1 - u p.2| / (w p.1 + w p.2)) := by
    ext ⟨x, y⟩; simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sub, abs_mul, mul_div_assoc]
  rw [weightedOscSeminorm_apply, weightedOscSeminorm_apply, hfun,
    sSup_insert_zero_range_mul (abs_nonneg c)]

private theorem abs_sub_add_le_weightedOscSeminorm_add {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {u v : X → ℝ} (hu : HasWeightedOscBound w u) (hv : HasWeightedOscBound w v) (x y : X) :
    |(u + v) x - (u + v) y| ≤
      (weightedOscSeminorm w u + weightedOscSeminorm w v) * (w x + w y) := by
  have h1 : |(u + v) x - (u + v) y| ≤ |u x - u y| + |v x - v y| := by
    simpa [Pi.add_apply, add_sub_add_comm] using abs_add_le (u x - u y) (v x - v y)
  linarith [abs_sub_le_weightedOscSeminorm_mul hw hu x y,
    abs_sub_le_weightedOscSeminorm_mul hw hv x y]

/-- Triangle inequality for the weighted oscillation seminorm with a strictly positive weight. -/
theorem weightedOscSeminorm_add_le {w : X → ℝ} (hw : ∀ x, 0 < w x) {u v : X → ℝ}
    (hu : HasWeightedOscBound w u) (hv : HasWeightedOscBound w v) :
    weightedOscSeminorm w (u + v) ≤ weightedOscSeminorm w u + weightedOscSeminorm w v :=
  weightedOscSeminorm_le hw
    (add_nonneg (weightedOscSeminorm_nonneg w u) (weightedOscSeminorm_nonneg w v))
    (abs_sub_add_le_weightedOscSeminorm_add hw hu hv)

/-- Symmetry of the weighted oscillation seminorm of a difference: $[u - v]_w = [v - u]_w$. -/
theorem weightedOscSeminorm_sub_comm (w : X → ℝ) (u v : X → ℝ) :
    weightedOscSeminorm w (u - v) = weightedOscSeminorm w (v - u) := by
  rw [← neg_sub u v, weightedOscSeminorm_neg]

/-- Subadditivity of `HasWeightedOscBound` for a strictly positive weight. -/
theorem HasWeightedOscBound.add {w : X → ℝ} (hw : ∀ x, 0 < w x) {u v : X → ℝ}
    (hu : HasWeightedOscBound w u) (hv : HasWeightedOscBound w v) :
    HasWeightedOscBound w (u + v) :=
  hasWeightedOscBound_of_forall_le hw (abs_sub_add_le_weightedOscSeminorm_add hw hu hv)

/-- Negation preserves `HasWeightedOscBound`. -/
theorem HasWeightedOscBound.neg {w : X → ℝ} {u : X → ℝ}
    (hu : HasWeightedOscBound w u) : HasWeightedOscBound w (-u) := by
  rw [hasWeightedOscBound_iff] at hu ⊢; rwa [oscQuot_neg]

/-- Adding a constant preserves `HasWeightedOscBound`. -/
theorem HasWeightedOscBound.add_const {w : X → ℝ} {u : X → ℝ}
    (hu : HasWeightedOscBound w u) (c : ℝ) : HasWeightedOscBound w (fun x ↦ u x + c) := by
  simpa [hasWeightedOscBound_iff, add_sub_add_right_eq_sub] using hu

private theorem abs_sub_le_weightedSupNorm_inv_mul {w : X → ℝ} (hw : ∀ x, 0 < w x) {u : X → ℝ}
    (hu : HasWeightedSupBound (fun x ↦ (w x)⁻¹) u) (x y : X) :
    |u x - u y| ≤ weightedSupNorm (fun x ↦ (w x)⁻¹) u * (w x + w y) := by
  have hbound : ∀ z : X, |u z| ≤ weightedSupNorm (fun x ↦ (w x)⁻¹) u * w z := fun z ↦ by
    have h1 := mul_norm_le_weightedSupNorm hu z
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw z))] at h1
    exact (div_le_iff₀ (hw z)).mp (by simpa [div_eq_inv_mul] using h1)
  linarith [abs_sub (u x) (u y), hbound x, hbound y]

/-- Boundedness in $L^\infty(w^{-1})$ implies finite $w$-weighted oscillation and
$[u]_w \le \|u\|_{L^\infty(w^{-1})}$. -/
theorem hasWeightedOscBound_of_hasWeightedSupBound_inv {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {u : X → ℝ} (hu : HasWeightedSupBound (fun x ↦ (w x)⁻¹) u) :
    HasWeightedOscBound w u ∧ weightedOscSeminorm w u ≤ weightedSupNorm (fun x ↦ (w x)⁻¹) u :=
  ⟨hasWeightedOscBound_of_forall_le hw (abs_sub_le_weightedSupNorm_inv_mul hw hu),
    weightedOscSeminorm_le hw (weightedSupNorm_nonneg _ _)
      (abs_sub_le_weightedSupNorm_inv_mul hw hu)⟩

/-- Comparison $[u]_w \le \|u + c\|_{L^\infty(w^{-1})}$ for every $w^{-1}$-bounded shift $c$. -/
theorem weightedOscSeminorm_le_weightedSupNorm_add_const {w : X → ℝ} (hw : ∀ x, 0 < w x)
    {u : X → ℝ} (c : ℝ) (huc : HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)) :
    weightedOscSeminorm w u ≤ weightedSupNorm (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c) := by
  rw [← weightedOscSeminorm_add_const w u c]
  exact (hasWeightedOscBound_of_hasWeightedSupBound_inv hw huc).2

/-! ### Hairer–Mattingly seminorm equivalence -/

/-- Hairer–Mattingly optimal-shift theorem: for $w > 0$ on nonempty $X$ and $u$ with finite
$w$-weighted oscillation, there exists $c \in \mathbb{R}$ with $\|u + c\|_{L^\infty(w^{-1})} =
[u]_w$. -/
theorem exists_shift_weightedSupNorm_eq_weightedOscSeminorm [Nonempty X]
    {w : X → ℝ} (hw : ∀ x, 0 < w x) {u : X → ℝ} (hu : HasWeightedOscBound w u) :
    ∃ c : ℝ, HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c) ∧
      weightedSupNorm (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c) = weightedOscSeminorm w u := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set M := weightedOscSeminorm w u
  have hpair : ∀ x y : X, u x - M * w x ≤ u y + M * w y := fun x y ↦ by
    linarith [(abs_le.mp (abs_sub_le_weightedOscSeminorm_mul hw hu x y)).2]
  set S : Set ℝ := Set.range fun x : X ↦ u x - M * w x
  have hS_ne : S.Nonempty := ⟨u x₀ - M * w x₀, ⟨x₀, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨u x₀ + M * w x₀, by rintro _ ⟨x, rfl⟩; exact hpair x x₀⟩
  set a := sSup S
  have hbound : ∀ x : X, |(w x)⁻¹| * ‖u x + -a‖ ≤ M := fun x ↦ by
    have h1 : u x - M * w x ≤ a := le_csSup hS_bdd ⟨x, rfl⟩
    have h2 : a ≤ u x + M * w x := csSup_le hS_ne (by rintro _ ⟨z, rfl⟩; exact hpair z x)
    have habs : |u x + -a| ≤ M * w x := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw x))]
    simpa [div_eq_inv_mul] using (div_le_iff₀ (hw x)).mpr habs
  have hsup := hasWeightedSupBound_of_forall_le hbound
  exact ⟨-a, hsup, le_antisymm (weightedSupNorm_le (weightedOscSeminorm_nonneg w u) hbound)
    (weightedOscSeminorm_le_weightedSupNorm_add_const hw (-a) hsup)⟩

/-- Hairer–Mattingly variational identity for arbitrary $w > 0$: the infimum of
$\|u + c\|_{L^\infty(w^{-1})}$ over $w^{-1}$-bounded shifts $c$ equals $[u]_w$. -/
theorem sInf_weightedSupNorm_add_const_eq_weightedOscSeminorm [Nonempty X]
    {w : X → ℝ} (hw : ∀ x, 0 < w x) {u : X → ℝ} (hu : HasWeightedOscBound w u) :
    sInf ((fun c : ℝ ↦ weightedSupNorm (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)) ''
      {c : ℝ | HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)}) =
      weightedOscSeminorm w u := by
  obtain ⟨c₀, hc₀_bdd, hc₀_eq⟩ := exists_shift_weightedSupNorm_eq_weightedOscSeminorm hw hu
  set T : Set ℝ := (fun c : ℝ ↦ weightedSupNorm (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)) ''
    {c : ℝ | HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)}
  have hT_lb : ∀ y ∈ T, weightedOscSeminorm w u ≤ y := by
    rintro _ ⟨c, hc_bdd, rfl⟩; exact weightedOscSeminorm_le_weightedSupNorm_add_const hw c hc_bdd
  refine le_antisymm ?_ (le_csInf ⟨_, c₀, hc₀_bdd, rfl⟩ hT_lb)
  rw [← hc₀_eq]; exact csInf_le ⟨weightedOscSeminorm w u, hT_lb⟩ ⟨c₀, hc₀_bdd, rfl⟩

/-- Hairer–Mattingly variational identity for a weight uniformly bounded below by $\delta > 0$:
$\inf_{c \in \mathbb{R}} \|u + c\|_{L^\infty(w^{-1})} = [u]_w$. -/
theorem iInf_weightedSupNorm_add_const_eq_weightedOscSeminorm [Nonempty X]
    {w : X → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : ∀ x, δ ≤ w x) {u : X → ℝ}
    (hu : HasWeightedOscBound w u) :
    sInf (Set.range fun c : ℝ ↦ weightedSupNorm (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)) =
      weightedOscSeminorm w u := by
  have hw_pos : ∀ x, 0 < w x := fun x ↦ lt_of_lt_of_le hδ (hw x)
  obtain ⟨c₀, hc₀_bdd, _⟩ := exists_shift_weightedSupNorm_eq_weightedOscSeminorm hw_pos hu
  have hall : ∀ c : ℝ, HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c) := fun c ↦ by
    have hconst : HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun _ : X ↦ c - c₀) :=
      hasWeightedSupBound_of_forall_le (M := δ⁻¹ * |c - c₀|) fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos x))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hw x)) (abs_nonneg _)
    have hsum := hc₀_bdd.add hconst
    have hEq : (fun x : X ↦ u x + c₀) + (fun _ : X ↦ c - c₀) = fun x ↦ u x + c := by
      ext x; simp only [Pi.add_apply]; ring
    rwa [hEq] at hsum
  have hset : {c : ℝ | HasWeightedSupBound (fun x ↦ (w x)⁻¹) (fun x ↦ u x + c)} = Set.univ :=
    Set.eq_univ_of_forall hall
  have hmain := sInf_weightedSupNorm_add_const_eq_weightedOscSeminorm hw_pos hu
  rwa [hset, Set.image_univ] at hmain

end WeightedOscSeminorm

/-! ### Japanese-bracket power weights -/

section JapaneseWeight

open TauCeti.PDE

variable {E : Type*} [NormedAddCommGroup E]

/-- Japanese-bracket power weight $\langle x \rangle^k = (1 + \|x\|^2)^{k/2}$. -/
noncomputable def japaneseWeight (k : ℝ) (x : E) : ℝ := japaneseBracket x ^ k

/-- Pointwise evaluation formula for `japaneseWeight`. -/
@[simp, grind =] theorem japaneseWeight_apply (k : ℝ) (x : E) :
    japaneseWeight k x = japaneseBracket x ^ k := by rfl

/-- Functional definition of `japaneseWeight`. -/
theorem japaneseWeight_def (k : ℝ) :
    japaneseWeight (E := E) k = fun x ↦ japaneseBracket x ^ k := by rfl

/-- The Japanese-bracket weight $\langle x \rangle^k$ is strictly positive. -/
theorem japaneseWeight_pos (k : ℝ) (x : E) : 0 < japaneseWeight k x :=
  Real.rpow_pos_of_pos (japaneseBracket_pos x) k

/-- The Japanese-bracket weight $\langle x \rangle^k$ is nonnegative. -/
theorem japaneseWeight_nonneg (k : ℝ) (x : E) : 0 ≤ japaneseWeight k x :=
  (japaneseWeight_pos k x).le

/-- Lower bound $1 \le \langle x \rangle^k$ for every nonnegative exponent $k \ge 0$. -/
theorem one_le_japaneseWeight {k : ℝ} (hk : 0 ≤ k) (x : E) : 1 ≤ japaneseWeight k x :=
  Real.one_le_rpow (one_le_japaneseBracket x) hk

/-- Reciprocal identity $\langle x \rangle^{-k} = (\langle x \rangle^k)^{-1}$. -/
theorem japaneseWeight_neg (k : ℝ) (x : E) : japaneseWeight (-k) x = (japaneseWeight k x)⁻¹ :=
  Real.rpow_neg (japaneseBracket_nonneg x) k

/-- Zero-exponent evaluation $\langle x \rangle^0 = 1$. -/
theorem japaneseWeight_zero (x : E) : japaneseWeight 0 x = 1 := Real.rpow_zero (japaneseBracket x)

/-- Exponent additivity $\langle x \rangle^{k_1 + k_2} = \langle x \rangle^{k_1}
\langle x \rangle^{k_2}$. -/
theorem japaneseWeight_add (k₁ k₂ : ℝ) (x : E) :
    japaneseWeight (k₁ + k₂) x = japaneseWeight k₁ x * japaneseWeight k₂ x :=
  Real.rpow_add (japaneseBracket_pos x) k₁ k₂

/-- Monotonicity of $\langle x \rangle^k$ in the exponent $k$. -/
theorem japaneseWeight_mono {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (x : E) :
    japaneseWeight k₁ x ≤ japaneseWeight k₂ x :=
  Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hk

/-- Continuity of the Japanese-bracket power weight $x \mapsto \langle x \rangle^k$. -/
theorem continuous_japaneseWeight (k : ℝ) : Continuous (japaneseWeight (E := E) k) :=
  continuous_japaneseBracket_rpow k

/-- Measurability of the Japanese-bracket power weight $x \mapsto \langle x \rangle^k$. -/
theorem measurable_japaneseWeight [MeasurableSpace E] [OpensMeasurableSpace E] (k : ℝ) :
    Measurable (japaneseWeight (E := E) k) := (continuous_japaneseWeight k).measurable

end JapaneseWeight

/-! ### Concrete evaluations on $\mathbb{R}$ -/

section Examples

open TauCeti.PDE

private theorem abs_sub_le_japaneseWeight_one_add (x y : ℝ) :
    |(id : ℝ → ℝ) x - id y| ≤
      1 * (japaneseWeight (E := ℝ) 1 x + japaneseWeight (E := ℝ) 1 y) := by
  simp only [id_eq, one_mul, japaneseWeight_apply, Real.rpow_one]
  exact (abs_sub x y).trans <| add_le_add
    (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x)
    (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket y)

private theorem exists_div_japaneseBracket_gt {r : ℝ} (hr : r < 1) :
    ∃ x : ℝ, 0 < x ∧ r < x / japaneseBracket x := by
  by_cases hr0 : r ≤ 0
  · exact ⟨1, zero_lt_one, lt_of_le_of_lt hr0 (div_pos zero_lt_one (japaneseBracket_pos (1 : ℝ)))⟩
  · push Not at hr0
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    set x := r / Real.sqrt (1 - r ^ 2) + 1
    have hx_pos : 0 < x := by positivity
    refine ⟨x, hx_pos, (lt_div_iff₀ (japaneseBracket_pos x)).mpr ?_⟩
    have hlt_sq : (r * japaneseBracket x) ^ 2 < x ^ 2 := by
      rw [mul_pow, japaneseBracket_sq, Real.norm_eq_abs, sq_abs]
      have hsqrt : (r / Real.sqrt (1 - r ^ 2)) ^ 2 = r ^ 2 / (1 - r ^ 2) := by
        rw [div_pow, Real.sq_sqrt h1r.le]
      have hkey : r ^ 2 / (1 - r ^ 2) < x ^ 2 := by
        nlinarith [hsqrt, show 0 < r / Real.sqrt (1 - r ^ 2) by positivity]
      nlinarith [(div_lt_iff₀ h1r).mp hkey]
    nlinarith [mul_nonneg hr0.le (japaneseBracket_nonneg x)]

/-- The identity map on $\mathbb{R}$ has a finite $\langle \cdot \rangle^1$-oscillation bound. -/
theorem hasWeightedOscBound_id_japaneseWeight_one :
    HasWeightedOscBound (japaneseWeight (E := ℝ) 1) id :=
  hasWeightedOscBound_of_forall_le (japaneseWeight_pos 1) abs_sub_le_japaneseWeight_one_add

/-- Non-degenerate evaluation: $[\mathrm{id}_{\mathbb{R}}]_{\langle \cdot \rangle^1} = 1$. -/
theorem weightedOscSeminorm_id_japaneseWeight_one :
    weightedOscSeminorm (japaneseWeight (E := ℝ) 1) id = 1 := by
  refine le_antisymm
    (weightedOscSeminorm_le (japaneseWeight_pos 1) zero_le_one abs_sub_le_japaneseWeight_one_add) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx_pos, hx_gt⟩ := exists_div_japaneseBracket_gt hlt
  have hle := abs_sub_div_le_weightedOscSeminorm hasWeightedOscBound_id_japaneseWeight_one x (-x)
  have hbr_neg : japaneseBracket (-x) = japaneseBracket x := by simp [japaneseBracket_apply]
  have hquot : |id x - id (-x)| / (japaneseWeight 1 x + japaneseWeight 1 (-x)) =
      x / japaneseBracket x := by
    simp only [id_eq, japaneseWeight_apply, Real.rpow_one, hbr_neg, sub_neg_eq_add]
    rw [show x + x = 2 * x by ring, abs_of_pos (by linarith : 0 < 2 * x),
      show japaneseBracket x + japaneseBracket x = 2 * japaneseBracket x by ring]
    field_simp
  linarith

/-- Non-degenerate evaluation: $\|\mathrm{id}_{\mathbb{R}}\|_{L^\infty(\langle \cdot \rangle^{-1})}
= 1$. -/
theorem weightedSupNorm_id_japaneseWeight_neg_one :
    weightedSupNorm (japaneseWeight (E := ℝ) (-1)) id = 1 := by
  have hbound : ∀ x : ℝ, |japaneseWeight (-1) x| * ‖(id : ℝ → ℝ) x‖ ≤ 1 := fun x ↦ by
    rw [id_eq, Real.norm_eq_abs, abs_of_pos (japaneseWeight_pos (-1) x),
      japaneseWeight_neg, japaneseWeight_apply, Real.rpow_one]
    have hdiv : |x| / japaneseBracket x ≤ 1 := (div_le_one (japaneseBracket_pos x)).mpr
      (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x)
    simpa [div_eq_inv_mul] using hdiv
  have hinv : japaneseWeight (E := ℝ) (-1) = fun x ↦ (japaneseWeight (E := ℝ) 1 x)⁻¹ :=
    funext fun x ↦ japaneseWeight_neg 1 x
  have hbdd : HasWeightedSupBound (fun x ↦ (japaneseWeight (E := ℝ) 1 x)⁻¹) id :=
    hinv ▸ hasWeightedSupBound_of_forall_le hbound
  have hlo := (hasWeightedOscBound_of_hasWeightedSupBound_inv (japaneseWeight_pos 1) hbdd).2
  rw [weightedOscSeminorm_id_japaneseWeight_one, ← hinv] at hlo
  exact le_antisymm (weightedSupNorm_le zero_le_one hbound) hlo

/-- Witness: $\mathrm{id}_{\mathbb{R}}$ lies in the $\langle \cdot \rangle^k$-weighted $L^p$ space
of a Dirac measure. -/
theorem memWeightedLp_id_dirac (p : ℝ≥0∞) (k : ℝ) (x₀ : ℝ) :
    MemWeightedLp p (japaneseWeight k) (Measure.dirac x₀) id := by
  rw [memWeightedLp_iff]; exact memLp_dirac eNorm_lt_top

/-- Negative sharpness witness: $\mathrm{id}_{\mathbb{R}}$ does not have a finite
$\langle \cdot \rangle^0$-weighted oscillation bound. -/
theorem not_hasWeightedOscBound_japaneseWeight_zero_id :
    ¬ HasWeightedOscBound (japaneseWeight (E := ℝ) 0) id := by
  rw [hasWeightedOscBound_iff]
  rintro ⟨M, hM⟩
  have hmem := hM ⟨(|M| + 1, -(|M| + 1)), rfl⟩
  simp only [id_eq, japaneseWeight_zero, sub_neg_eq_add] at hmem
  have hpos : |(|M| + 1) + (|M| + 1)| / ((1 : ℝ) + 1) = |M| + 1 := by
    rw [abs_of_nonneg (by positivity)]
    ring
  rw [hpos] at hmem
  linarith [le_abs_self M]

end Examples

end WeightedFunctionSpace
