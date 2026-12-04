module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.Field

/-!
# Real-Valued Lipschitz Functions, Supremum Norm, and Density Replacement

This module develops real-valued Lipschitz and bounded Lipschitz functions on pseudometric spaces,
their supremum norm `PaperLib.MeasureTheory.supNorm` and optimal Lipschitz constant
`PaperLib.MeasureTheory.lipConst`, distance `PaperLib.MeasureTheory.distFinset` to finite subsets,
and finite-set density replacement bounds.

## Main definitions

- `PaperLib.MeasureTheory.supNorm`: supremum norm $\|f\|_\infty = \max(0, \sup_{x \in E} |f(x)|)$.
- `PaperLib.MeasureTheory.lipConst`: Lipschitz constant
  $\mathrm{Lip}(\pi) = \max(0, \sup_{(x, y) \in E \times E} |\pi(x) - \pi(y)| / d(x, y))$.
- `PaperLib.MeasureTheory.IsLip`, `PaperLib.MeasureTheory.IsBoundedLip`: predicates for
  $\mathrm{Lip}(E, \mathbb{R})$ and $\mathrm{Lip}_b(E, \mathbb{R})$ with vector-space, lattice,
  and algebra closure.
- `PaperLib.MeasureTheory.distFinset`: distance $d(x, Q) = \min_{q \in Q} d(x, q)$ to a finite set.

## Main results

- `PaperLib.MeasureTheory.abs_sub_le_lipConst_mul_dist`: optimal Lipschitz inequality
  $|\pi(x) - \pi(y)| \le \mathrm{Lip}(\pi) d(x, y)$.
- `PaperLib.MeasureTheory.IsBoundedLip.mul`: algebra closure of $\mathrm{Lip}_b(E, \mathbb{R})$.
- `PaperLib.MeasureTheory.abs_sub_le_add_lipConst_mul_dist`,
  `PaperLib.MeasureTheory.abs_sub_le_inf'_add_lipConst_mul_dist`,
  `PaperLib.MeasureTheory.abs_sub_le_distFinset`: density replacement inequalities.

## References

- N. Weaver, *Lipschitz Algebras*, World Scientific, 1999,
  <https://doi.org/10.1142/4100>.
- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
-/

namespace PaperLib.MeasureTheory

public section

section SupNorm

open Set

variable {E : Type*}

private lemma real_iSup_le {ι : Sort*} {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, f i ≤ C) :
    (⨆ i, f i) ≤ C := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa [ciSup_of_empty] using hC
  · exact ciSup_le hf

private lemma real_exists_lt_of_lt_iSup {ι : Sort*} {f : ι → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : a < ⨆ i, f i) : ∃ i, a < f i := by
  by_contra! hle
  exact (real_iSup_le ha hle).not_gt h

private lemma real_iSup_mul_of_nonneg {ι : Sort*} {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    (⨆ i, c * f i) = c * ⨆ i, f i := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · rcases isEmpty_or_nonempty ι with _ | _
    · simp
    · by_cases hbdd : BddAbove (range f)
      · have hbdd' : BddAbove (range fun i ↦ c * f i) := by
          rcases hbdd with ⟨M, hM⟩
          exact ⟨c * M, by rintro _ ⟨i, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) hc⟩
        refine le_antisymm (ciSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd i) hc) ?_
        rw [← le_div_iff₀' hpos]
        exact ciSup_le fun i ↦ (le_div_iff₀' hpos).mpr (le_ciSup hbdd' i)
      · have hnbdd' : ¬ BddAbove (range fun i ↦ c * f i) := by
          rintro ⟨M, hM⟩
          refine hbdd ⟨M / c, ?_⟩
          rintro _ ⟨i, rfl⟩
          exact (le_div_iff₀' hpos).mpr (hM ⟨i, rfl⟩)
        simp only [iSup, Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd',
          mul_zero]

/-- The supremum norm $\|f\|_\infty = \max(0, \sup_{x \in E} |f(x)|)$ of $f : E \to \mathbb{R}$. -/
@[expose] noncomputable def supNorm (f : E → ℝ) : ℝ :=
  max 0 (⨆ x : E, |f x|)

/-- The supremum norm `supNorm f` is nonnegative. -/
lemma supNorm_nonneg (f : E → ℝ) : 0 ≤ supNorm f :=
  le_max_left 0 _

/-- If $M \ge 0$ and $|f(x)| \le M$ for all $x \in E$, then $\|f\|_\infty \le M$. -/
lemma supNorm_le {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x : E, |f x| ≤ M) :
    supNorm f ≤ M :=
  max_le hM (real_iSup_le hM h)

/-- If $|f|$ is bounded above on $E$, then $|f(x)| \le \|f\|_\infty$ for every $x \in E$. -/
lemma abs_le_supNorm {f : E → ℝ} (hf : BddAbove (range fun x : E ↦ |f x|)) (x : E) :
    |f x| ≤ supNorm f :=
  (le_ciSup hf x).trans (le_max_right 0 _)

/-- The supremum norm of the zero function is $0$. -/
@[simp]
lemma supNorm_zero : supNorm (0 : E → ℝ) = 0 :=
  le_antisymm (supNorm_le le_rfl fun _ ↦ by simp) (supNorm_nonneg _)

/-- The supremum norm of the constant zero function is $0$ (including on empty types). -/
lemma supNorm_const_zero : supNorm (fun _ : E ↦ (0 : ℝ)) = 0 :=
  supNorm_zero

/-- On a nonempty type $E$, the supremum norm of a constant function $c$ equals $|c|$. -/
@[simp]
lemma supNorm_const [Nonempty E] (c : ℝ) : supNorm (fun _ : E ↦ c) = |c| := by
  apply le_antisymm (supNorm_le (abs_nonneg c) fun _ ↦ le_rfl)
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact abs_le_supNorm ⟨|c|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ x₀

/-- Negation preserves the supremum norm. -/
@[simp]
lemma supNorm_neg (f : E → ℝ) : supNorm (fun x ↦ -f x) = supNorm f := by
  simp [supNorm]

/-- Taking pointwise absolute value preserves the supremum norm. -/
@[simp]
lemma supNorm_abs (f : E → ℝ) : supNorm (fun x ↦ |f x|) = supNorm f := by
  simp [supNorm]

/-- Scaling a function by $c \in \mathbb{R}$ scales its supremum norm by $|c|$. -/
@[simp]
lemma supNorm_smul (c : ℝ) (f : E → ℝ) : supNorm (fun x ↦ c * f x) = |c| * supNorm f := by
  simp only [supNorm, abs_mul, real_iSup_mul_of_nonneg (abs_nonneg c),
    mul_max_of_nonneg _ _ (abs_nonneg c), mul_zero]

/-- Triangle inequality for `supNorm` on functions with bounded absolute value. -/
lemma supNorm_add_le {f g : E → ℝ}
    (hf : BddAbove (range fun x : E ↦ |f x|))
    (hg : BddAbove (range fun x : E ↦ |g x|)) :
    supNorm (fun x ↦ f x + g x) ≤ supNorm f + supNorm g :=
  supNorm_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_supNorm hf x) (abs_le_supNorm hg x))

/-- Difference triangle inequality for `supNorm` on functions with bounded absolute value. -/
lemma supNorm_sub_le {f g : E → ℝ}
    (hf : BddAbove (range fun x : E ↦ |f x|))
    (hg : BddAbove (range fun x : E ↦ |g x|)) :
    supNorm (fun x ↦ f x - g x) ≤ supNorm f + supNorm g :=
  supNorm_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x ↦
    (abs_sub (f x) (g x)).trans (add_le_add (abs_le_supNorm hf x) (abs_le_supNorm hg x))

/-- Submultiplicativity of `supNorm` on functions with bounded absolute value. -/
lemma supNorm_mul_le {f g : E → ℝ}
    (hf : BddAbove (range fun x : E ↦ |f x|))
    (hg : BddAbove (range fun x : E ↦ |g x|)) :
    supNorm (fun x ↦ f x * g x) ≤ supNorm f * supNorm g :=
  supNorm_le (mul_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_le_supNorm hf x) (abs_le_supNorm hg x) (abs_nonneg _) (supNorm_nonneg f)

/-- If $\|f\|_\infty > 0$ and $0 < \varepsilon \le \|f\|_\infty$, there exists $x \in E$ with
$\|f\|_\infty - \varepsilon < |f(x)|$. -/
lemma exists_abs_gt_sub_of_supNorm_pos {f : E → ℝ} (hM : 0 < supNorm f)
    {ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ supNorm f) :
    ∃ x : E, supNorm f - ε < |f x| := by
  have hsup : supNorm f = ⨆ x : E, |f x| := by
    unfold supNorm at hM ⊢
    rcases max_choice 0 (⨆ x : E, |f x|) with h0 | h1
    · linarith
    · exact h1
  exact real_exists_lt_of_lt_iSup (sub_nonneg.mpr hεM) (hsup ▸ sub_lt_self _ hε)

end SupNorm

section Lipschitz

open Set

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a c - max b d| ≤ max |a - b| |c - d| := by
  have h (u v w z : ℝ) : max u w - max v z ≤ max |u - v| |w - z| := by
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith [le_max_left v z, le_max_left |u - v| |w - z|, le_abs_self (u - v)],
      by linarith [le_max_right v z, le_max_right |u - v| |w - z|, le_abs_self (w - z)]⟩
  rw [abs_sub_le_iff]
  exact ⟨h a b c d, by simpa [abs_sub_comm] using h b a d c⟩

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a c - min b d| ≤ max |a - b| |c - d| := by
  have h (u v w z : ℝ) : min u w - min v z ≤ max |u - v| |w - z| := by
    rcases le_total v z with hvz | hvz
    · rw [min_eq_left hvz]
      linarith [min_le_left u w, le_max_left |u - v| |w - z|, le_abs_self (u - v)]
    · rw [min_eq_right hvz]
      linarith [min_le_right u w, le_max_right |u - v| |w - z|, le_abs_self (w - z)]
  rw [abs_sub_le_iff]
  exact ⟨h a b c d, by simpa [abs_sub_comm] using h b a d c⟩

variable {E : Type*} [PseudoMetricSpace E]

/-- The Lipschitz constant $\mathrm{Lip}(\pi) = \max(0, \sup_{x, y \in E} |\pi(x) - \pi(y)| /
d(x, y))$ on a pseudometric space $E$. -/
@[expose] noncomputable def lipConst (π : E → ℝ) : ℝ :=
  max 0 (⨆ p : E × E, |π p.1 - π p.2| / dist p.1 p.2)

/-- A function $\pi : E \to \mathbb{R}$ on a pseudometric space $E$ is Lipschitz if there exists
$C \ge 0$ with $|\pi(x) - \pi(y)| \le C d(x, y)$ for all $x, y \in E$. -/
@[expose] def IsLip (π : E → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ x y : E, |π x - π y| ≤ C * dist x y

/-- Characterization of `IsLip`. -/
lemma isLip_iff (π : E → ℝ) :
    IsLip π ↔ ∃ C ≥ 0, ∀ x y : E, |π x - π y| ≤ C * dist x y :=
  Iff.rfl

/-- `IsLip π` holds if and only if `LipschitzWith K π` holds for some $K : \mathbb{R}_{\ge 0}$. -/
lemma isLip_iff_exists_lipschitzWith (π : E → ℝ) :
    IsLip π ↔ ∃ K : NNReal, LipschitzWith K π := by
  constructor
  · rintro ⟨C, hC0, hC⟩
    refine ⟨⟨C, hC0⟩, (lipschitzWith_iff_dist_le_mul (K := ⟨C, hC0⟩)).mpr fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    exact hC x y
  · rintro ⟨K, hK⟩
    exact ⟨K, K.coe_nonneg, fun x y ↦ by simpa [Real.dist_eq] using hK.dist_le_mul x y⟩

/-- The Lipschitz constant `lipConst π` is nonnegative. -/
lemma lipConst_nonneg (π : E → ℝ) : 0 ≤ lipConst π :=
  le_max_left 0 _

private lemma div_dist_le_of_lip_bound {π : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : E, |π x - π y| ≤ C * dist x y) (p : E × E) :
    |π p.1 - π p.2| / dist p.1 p.2 ≤ C := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p.1) (y := p.2)) with h0 | hpos
  · rw [← h0, div_zero]; exact hC
  · exact (div_le_iff₀ hpos).mpr (h p.1 p.2)

/-- If $C \ge 0$ satisfies $|\pi(x) - \pi(y)| \le C d(x, y)$ for all $x, y \in E$, then
$\mathrm{Lip}(\pi) \le C$. -/
lemma lipConst_le {π : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : E, |π x - π y| ≤ C * dist x y) :
    lipConst π ≤ C :=
  max_le hC (real_iSup_le hC (div_dist_le_of_lip_bound hC h))

/-- For a Lipschitz function $\pi$, every difference quotient $|\pi(x) - \pi(y)| / d(x, y)$ is
at most `lipConst π`. -/
lemma div_dist_le_lipConst {π : E → ℝ} (hπ : IsLip π) (x y : E) :
    |π x - π y| / dist x y ≤ lipConst π := by
  rcases hπ with ⟨C, hC, h⟩
  have hbdd : BddAbove (range fun p : E × E ↦ |π p.1 - π p.2| / dist p.1 p.2) :=
    ⟨C, by rintro _ ⟨p, rfl⟩; exact div_dist_le_of_lip_bound hC h p⟩
  exact (le_ciSup hbdd (x, y)).trans (le_max_right 0 _)

/-- For a Lipschitz function $\pi$, $|\pi(x) - \pi(y)| \le \mathrm{Lip}(\pi) d(x, y)$. -/
lemma abs_sub_le_lipConst_mul_dist {π : E → ℝ} (hπ : IsLip π) (x y : E) :
    |π x - π y| ≤ lipConst π * dist x y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · rcases hπ with ⟨C, _, h⟩
    have hxy := h x y
    rw [← h0, mul_zero] at hxy
    exact hxy.trans (by simp [← h0])
  · exact (div_le_iff₀ hpos).mp (div_dist_le_lipConst hπ x y)

/-- If a Lipschitz function $\pi$ has $\mathrm{Lip}(\pi) = 0$, then $\pi$ is constant. -/
lemma eq_of_lipConst_eq_zero {π : E → ℝ} (hπ : IsLip π) (h0 : lipConst π = 0) (x y : E) :
    π x = π y := by
  have h := abs_sub_le_lipConst_mul_dist hπ x y
  rw [h0, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- The Lipschitz constant of a constant function is $0$. -/
@[simp]
lemma lipConst_const (c : ℝ) : lipConst (fun _ : E ↦ c) = 0 :=
  le_antisymm (lipConst_le le_rfl fun _ _ ↦ by simp) (lipConst_nonneg _)

/-- The Lipschitz constant of the zero function is $0$. -/
@[simp]
lemma lipConst_zero : lipConst (0 : E → ℝ) = 0 :=
  lipConst_const 0

/-- Negation preserves the Lipschitz constant. -/
@[simp]
lemma lipConst_neg (π : E → ℝ) : lipConst (fun x ↦ -π x) = lipConst π := by
  have h (p : E × E) : |-π p.1 - -π p.2| = |π p.1 - π p.2| := by
    rw [neg_sub_neg, abs_sub_comm]
  simp only [lipConst, h]

/-- Scaling a function by $c \in \mathbb{R}$ scales its Lipschitz constant by $|c|$. -/
@[simp]
lemma lipConst_smul (c : ℝ) (π : E → ℝ) : lipConst (fun x ↦ c * π x) = |c| * lipConst π := by
  have h (p : E × E) :
      |c * π p.1 - c * π p.2| / dist p.1 p.2 = |c| * (|π p.1 - π p.2| / dist p.1 p.2) := by
    rw [← mul_sub, abs_mul, mul_div_assoc]
  simp only [lipConst, h, real_iSup_mul_of_nonneg (abs_nonneg c),
    mul_max_of_nonneg _ _ (abs_nonneg c), mul_zero]

private lemma abs_add_sub_add_le_lipConst {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂)
    (x y : E) : |(π₁ x + π₂ x) - (π₁ y + π₂ y)| ≤ (lipConst π₁ + lipConst π₂) * dist x y := by
  calc |(π₁ x + π₂ x) - (π₁ y + π₂ y)|
      = |(π₁ x - π₁ y) + (π₂ x - π₂ y)| := by ring_nf
    _ ≤ |π₁ x - π₁ y| + |π₂ x - π₂ y| := abs_add_le _ _
    _ ≤ lipConst π₁ * dist x y + lipConst π₂ * dist x y :=
        add_le_add (abs_sub_le_lipConst_mul_dist h₁ x y) (abs_sub_le_lipConst_mul_dist h₂ x y)
    _ = (lipConst π₁ + lipConst π₂) * dist x y := by ring

/-- Constant functions are Lipschitz. -/
lemma isLip_const (c : ℝ) : IsLip (fun _ : E ↦ c) :=
  ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- The zero function is Lipschitz. -/
lemma isLip_zero : IsLip (0 : E → ℝ) :=
  isLip_const 0

/-- The pointwise sum of two Lipschitz functions is Lipschitz. -/
lemma IsLip.add {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    IsLip (fun x ↦ π₁ x + π₂ x) :=
  ⟨lipConst π₁ + lipConst π₂, add_nonneg (lipConst_nonneg π₁) (lipConst_nonneg π₂),
    abs_add_sub_add_le_lipConst h₁ h₂⟩

/-- Scaling a Lipschitz function preserves `IsLip`. -/
lemma IsLip.smul {π : E → ℝ} (c : ℝ) (hπ : IsLip π) : IsLip (fun x ↦ c * π x) :=
  ⟨|c| * lipConst π, mul_nonneg (abs_nonneg c) (lipConst_nonneg π), fun x y ↦ by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist hπ x y) (abs_nonneg c)⟩

/-- Pointwise negation preserves `IsLip`. -/
lemma IsLip.neg {π : E → ℝ} (hπ : IsLip π) : IsLip (fun x ↦ -π x) := by
  simpa using hπ.smul (-1)

/-- Pointwise subtraction preserves `IsLip`. -/
lemma IsLip.sub {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    IsLip (fun x ↦ π₁ x - π₂ x) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pointwise absolute value preserves `IsLip`. -/
lemma IsLip.abs {π : E → ℝ} (hπ : IsLip π) : IsLip (fun x ↦ |π x|) :=
  ⟨lipConst π, lipConst_nonneg π, fun x y ↦
    (abs_abs_sub_abs_le (π x) (π y)).trans (abs_sub_le_lipConst_mul_dist hπ x y)⟩

/-- Pointwise maximum of two Lipschitz functions is Lipschitz. -/
lemma IsLip.max {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    IsLip (fun x ↦ Max.max (π₁ x) (π₂ x)) :=
  ⟨Max.max (lipConst π₁) (lipConst π₂), le_max_of_le_left (lipConst_nonneg π₁), fun x y ↦ by
    refine (abs_max_sub_max_le (π₁ x) (π₁ y) (π₂ x) (π₂ y)).trans ?_
    rw [max_mul_of_nonneg _ _ dist_nonneg]
    exact max_le_max (abs_sub_le_lipConst_mul_dist h₁ x y) (abs_sub_le_lipConst_mul_dist h₂ x y)⟩

/-- Pointwise minimum of two Lipschitz functions is Lipschitz. -/
lemma IsLip.min {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    IsLip (fun x ↦ Min.min (π₁ x) (π₂ x)) :=
  ⟨Max.max (lipConst π₁) (lipConst π₂), le_max_of_le_left (lipConst_nonneg π₁), fun x y ↦ by
    refine (abs_min_sub_min_le (π₁ x) (π₁ y) (π₂ x) (π₂ y)).trans ?_
    rw [max_mul_of_nonneg _ _ dist_nonneg]
    exact max_le_max (abs_sub_le_lipConst_mul_dist h₁ x y) (abs_sub_le_lipConst_mul_dist h₂ x y)⟩

/-- Taking the absolute value of a Lipschitz function does not increase `lipConst`. -/
lemma lipConst_abs_le {π : E → ℝ} (hπ : IsLip π) :
    lipConst (fun x ↦ |π x|) ≤ lipConst π :=
  lipConst_le (lipConst_nonneg π) fun x y ↦
    (abs_abs_sub_abs_le (π x) (π y)).trans (abs_sub_le_lipConst_mul_dist hπ x y)

/-- Subadditivity of `lipConst` under pointwise addition. -/
lemma lipConst_add_le {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    lipConst (fun x ↦ π₁ x + π₂ x) ≤ lipConst π₁ + lipConst π₂ :=
  lipConst_le (add_nonneg (lipConst_nonneg π₁) (lipConst_nonneg π₂))
    (abs_add_sub_add_le_lipConst h₁ h₂)

/-- Subadditivity of `lipConst` under pointwise subtraction. -/
lemma lipConst_sub_le {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    lipConst (fun x ↦ π₁ x - π₂ x) ≤ lipConst π₁ + lipConst π₂ := by
  simpa [sub_eq_add_neg, lipConst_neg] using lipConst_add_le h₁ h₂.neg

/-- Upper bound on `lipConst` of a pointwise maximum. -/
lemma lipConst_max_le {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    lipConst (fun x ↦ max (π₁ x) (π₂ x)) ≤ max (lipConst π₁) (lipConst π₂) :=
  lipConst_le (le_max_of_le_left (lipConst_nonneg π₁)) fun x y ↦ by
    refine (abs_max_sub_max_le (π₁ x) (π₁ y) (π₂ x) (π₂ y)).trans ?_
    rw [max_mul_of_nonneg _ _ dist_nonneg]
    exact max_le_max (abs_sub_le_lipConst_mul_dist h₁ x y) (abs_sub_le_lipConst_mul_dist h₂ x y)

/-- Upper bound on `lipConst` of a pointwise minimum. -/
lemma lipConst_min_le {π₁ π₂ : E → ℝ} (h₁ : IsLip π₁) (h₂ : IsLip π₂) :
    lipConst (fun x ↦ min (π₁ x) (π₂ x)) ≤ max (lipConst π₁) (lipConst π₂) :=
  lipConst_le (le_max_of_le_left (lipConst_nonneg π₁)) fun x y ↦ by
    refine (abs_min_sub_min_le (π₁ x) (π₁ y) (π₂ x) (π₂ y)).trans ?_
    rw [max_mul_of_nonneg _ _ dist_nonneg]
    exact max_le_max (abs_sub_le_lipConst_mul_dist h₁ x y) (abs_sub_le_lipConst_mul_dist h₂ x y)

/-- Every Lipschitz function is continuous. -/
lemma IsLip.continuous {π : E → ℝ} (hπ : IsLip π) : Continuous π :=
  let ⟨_, hK⟩ := (isLip_iff_exists_lipschitzWith π).mp hπ; hK.continuous

/-- If $\mathrm{Lip}(\pi) > 0$ and $0 < \varepsilon \le \mathrm{Lip}(\pi)$, there exist
$x, y \in E$ with $\mathrm{Lip}(\pi) - \varepsilon < |\pi(x) - \pi(y)| / d(x, y)$. -/
lemma exists_div_dist_gt_sub_of_lipConst_pos {π : E → ℝ} (hL : 0 < lipConst π)
    {ε : ℝ} (hε : 0 < ε) (hεL : ε ≤ lipConst π) :
    ∃ x y : E, lipConst π - ε < |π x - π y| / dist x y := by
  have hsup : lipConst π = ⨆ p : E × E, |π p.1 - π p.2| / dist p.1 p.2 := by
    unfold lipConst at hL ⊢
    rcases max_choice 0 (⨆ p : E × E, |π p.1 - π p.2| / dist p.1 p.2) with h0 | h1
    · linarith
    · exact h1
  have hlt : lipConst π - ε < ⨆ p : E × E, |π p.1 - π p.2| / dist p.1 p.2 := by
    rw [← hsup]; exact sub_lt_self _ hε
  obtain ⟨⟨x, y⟩, hxy⟩ := real_exists_lt_of_lt_iSup (sub_nonneg.mpr hεL) hlt
  exact ⟨x, y, hxy⟩

end Lipschitz

section BoundedLip

open Set

variable {E : Type*} [PseudoMetricSpace E]

/-- A real-valued function on a pseudometric space $E$ is bounded Lipschitz if it is Lipschitz and
uniformly bounded in absolute value. -/
@[expose] def IsBoundedLip (f : E → ℝ) : Prop :=
  IsLip f ∧ ∃ M ≥ 0, ∀ x : E, |f x| ≤ M

/-- Characterization of `IsBoundedLip`. -/
lemma isBoundedLip_iff (f : E → ℝ) :
    IsBoundedLip f ↔ IsLip f ∧ ∃ M ≥ 0, ∀ x : E, |f x| ≤ M :=
  Iff.rfl

/-- Every bounded Lipschitz function is Lipschitz. -/
lemma IsBoundedLip.isLip {f : E → ℝ} (hf : IsBoundedLip f) : IsLip f :=
  hf.1

/-- Every bounded Lipschitz function admits a nonnegative uniform bound. -/
lemma IsBoundedLip.exists_bound {f : E → ℝ} (hf : IsBoundedLip f) :
    ∃ M ≥ 0, ∀ x : E, |f x| ≤ M :=
  hf.2

/-- The range of $|f|$ for a bounded Lipschitz function $f$ is bounded above. -/
lemma IsBoundedLip.bddAbove_abs {f : E → ℝ} (hf : IsBoundedLip f) :
    BddAbove (range fun x : E ↦ |f x|) := by
  rcases hf.2 with ⟨M, _, hM⟩
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

/-- For a bounded Lipschitz function $f$, $|f(x)| \le \|f\|_\infty$ for every $x \in E$. -/
lemma IsBoundedLip.abs_le_supNorm {f : E → ℝ} (hf : IsBoundedLip f) (x : E) :
    |f x| ≤ supNorm f :=
  PaperLib.MeasureTheory.abs_le_supNorm hf.bddAbove_abs x

/-- Every bounded Lipschitz function is continuous. -/
lemma IsBoundedLip.continuous {f : E → ℝ} (hf : IsBoundedLip f) : Continuous f :=
  hf.1.continuous

/-- If a bounded Lipschitz function $f$ has $\|f\|_\infty = 0$, then $f = 0$. -/
lemma IsBoundedLip.eq_zero_of_supNorm_eq_zero {f : E → ℝ} (hf : IsBoundedLip f)
    (h0 : supNorm f = 0) : f = 0 := by
  ext x
  have h := hf.abs_le_supNorm x
  rw [h0, abs_nonpos_iff] at h
  exact h

/-- If a bounded Lipschitz function $f$ has positive Lipschitz constant, then $\|f\|_\infty > 0$. -/
lemma IsBoundedLip.supNorm_pos_of_lipConst_pos {f : E → ℝ} (hf : IsBoundedLip f)
    (hL : 0 < lipConst f) : 0 < supNorm f := by
  by_contra! hle
  have hfeq : f = 0 := hf.eq_zero_of_supNorm_eq_zero (le_antisymm hle (supNorm_nonneg f))
  rw [hfeq, lipConst_zero] at hL
  exact lt_irrefl 0 hL

/-- Constant functions are bounded Lipschitz. -/
lemma isBoundedLip_const (c : ℝ) : IsBoundedLip (fun _ : E ↦ c) :=
  ⟨isLip_const c, |c|, abs_nonneg c, fun _ ↦ le_rfl⟩

/-- The zero function is bounded Lipschitz. -/
lemma isBoundedLip_zero : IsBoundedLip (0 : E → ℝ) :=
  isBoundedLip_const 0

/-- The pointwise sum of two bounded Lipschitz functions is bounded Lipschitz. -/
lemma IsBoundedLip.add {f₁ f₂ : E → ℝ} (h₁ : IsBoundedLip f₁) (h₂ : IsBoundedLip f₂) :
    IsBoundedLip (fun x ↦ f₁ x + f₂ x) :=
  ⟨h₁.1.add h₂.1, supNorm f₁ + supNorm f₂,
    add_nonneg (supNorm_nonneg f₁) (supNorm_nonneg f₂), fun x ↦
    (abs_add_le (f₁ x) (f₂ x)).trans (add_le_add (h₁.abs_le_supNorm x) (h₂.abs_le_supNorm x))⟩

/-- Scaling a bounded Lipschitz function preserves `IsBoundedLip`. -/
lemma IsBoundedLip.smul {f : E → ℝ} (c : ℝ) (hf : IsBoundedLip f) :
    IsBoundedLip (fun x ↦ c * f x) :=
  ⟨hf.1.smul c, |c| * supNorm f, mul_nonneg (abs_nonneg c) (supNorm_nonneg f), fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.abs_le_supNorm x) (abs_nonneg c)⟩

/-- Pointwise negation preserves `IsBoundedLip`. -/
lemma IsBoundedLip.neg {f : E → ℝ} (hf : IsBoundedLip f) : IsBoundedLip (fun x ↦ -f x) := by
  simpa using hf.smul (-1)

/-- Pointwise subtraction preserves `IsBoundedLip`. -/
lemma IsBoundedLip.sub {f₁ f₂ : E → ℝ} (h₁ : IsBoundedLip f₁) (h₂ : IsBoundedLip f₂) :
    IsBoundedLip (fun x ↦ f₁ x - f₂ x) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pointwise product of two bounded Lipschitz functions is bounded Lipschitz. -/
lemma IsBoundedLip.mul {f₁ f₂ : E → ℝ} (h₁ : IsBoundedLip f₁) (h₂ : IsBoundedLip f₂) :
    IsBoundedLip (fun x ↦ f₁ x * f₂ x) := by
  refine ⟨⟨supNorm f₁ * lipConst f₂ + supNorm f₂ * lipConst f₁,
    add_nonneg (mul_nonneg (supNorm_nonneg f₁) (lipConst_nonneg f₂))
      (mul_nonneg (supNorm_nonneg f₂) (lipConst_nonneg f₁)), fun x y ↦ ?_⟩,
    supNorm f₁ * supNorm f₂, mul_nonneg (supNorm_nonneg f₁) (supNorm_nonneg f₂), fun x ↦ ?_⟩
  · calc |f₁ x * f₂ x - f₁ y * f₂ y|
        = |f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y| := by ring_nf
      _ ≤ |f₁ x| * |f₂ x - f₂ y| + |f₁ x - f₁ y| * |f₂ y| := by
          simpa [abs_mul] using abs_add_le (f₁ x * (f₂ x - f₂ y)) ((f₁ x - f₁ y) * f₂ y)
      _ ≤ supNorm f₁ * (lipConst f₂ * dist x y) + (lipConst f₁ * dist x y) * supNorm f₂ :=
          add_le_add
            (mul_le_mul (h₁.abs_le_supNorm x) (abs_sub_le_lipConst_mul_dist h₂.1 x y)
              (abs_nonneg _) (supNorm_nonneg f₁))
            (mul_le_mul (abs_sub_le_lipConst_mul_dist h₁.1 x y) (h₂.abs_le_supNorm y)
              (abs_nonneg _) (mul_nonneg (lipConst_nonneg f₁) dist_nonneg))
      _ = (supNorm f₁ * lipConst f₂ + supNorm f₂ * lipConst f₁) * dist x y := by ring
  · rw [abs_mul]
    exact mul_le_mul (h₁.abs_le_supNorm x) (h₂.abs_le_supNorm x) (abs_nonneg _) (supNorm_nonneg f₁)

/-- Pointwise absolute value preserves `IsBoundedLip`. -/
lemma IsBoundedLip.abs {f : E → ℝ} (hf : IsBoundedLip f) : IsBoundedLip (fun x ↦ |f x|) :=
  ⟨hf.1.abs, supNorm f, supNorm_nonneg f, fun x ↦ by simpa using hf.abs_le_supNorm x⟩

/-- Pointwise maximum of two bounded Lipschitz functions is bounded Lipschitz. -/
lemma IsBoundedLip.max {f₁ f₂ : E → ℝ} (h₁ : IsBoundedLip f₁) (h₂ : IsBoundedLip f₂) :
    IsBoundedLip (fun x ↦ Max.max (f₁ x) (f₂ x)) :=
  ⟨h₁.1.max h₂.1, Max.max (supNorm f₁) (supNorm f₂), le_max_of_le_left (supNorm_nonneg f₁),
    fun x ↦ by
      dsimp only
      rcases le_total (f₁ x) (f₂ x) with h | h
      · rw [max_eq_right h]; exact (h₂.abs_le_supNorm x).trans (le_max_right _ _)
      · rw [max_eq_left h]; exact (h₁.abs_le_supNorm x).trans (le_max_left _ _)⟩

/-- Pointwise minimum of two bounded Lipschitz functions is bounded Lipschitz. -/
lemma IsBoundedLip.min {f₁ f₂ : E → ℝ} (h₁ : IsBoundedLip f₁) (h₂ : IsBoundedLip f₂) :
    IsBoundedLip (fun x ↦ Min.min (f₁ x) (f₂ x)) :=
  ⟨h₁.1.min h₂.1, Max.max (supNorm f₁) (supNorm f₂), le_max_of_le_left (supNorm_nonneg f₁),
    fun x ↦ by
      dsimp only
      rcases le_total (f₁ x) (f₂ x) with h | h
      · rw [min_eq_left h]; exact (h₁.abs_le_supNorm x).trans (le_max_left _ _)
      · rw [min_eq_right h]; exact (h₂.abs_le_supNorm x).trans (le_max_right _ _)⟩

/-- The identity function on $\mathbb{R}$ is Lipschitz. -/
theorem isLip_id_real : IsLip (id : ℝ → ℝ) :=
  ⟨1, zero_le_one, fun _ _ ↦ by simp [Real.dist_eq]⟩

/-- The identity function on $\mathbb{R}$ is not bounded Lipschitz. -/
theorem not_isBoundedLip_id_real : ¬ IsBoundedLip (id : ℝ → ℝ) := by
  rintro ⟨_, M, hM0, hM⟩
  have h1 := hM (M + 1)
  simp only [id_eq, abs_of_pos (by linarith : 0 < M + 1)] at h1
  linarith

/-- Non-vacuity witness: there exists a Lipschitz function on $\mathbb{R}$. -/
theorem exists_isLip_real : ∃ f : ℝ → ℝ, IsLip f :=
  ⟨id, isLip_id_real⟩

/-- Non-tautology witness: the squaring function on $\mathbb{R}$ is not globally Lipschitz. -/
theorem exists_not_isLip_real : ∃ f : ℝ → ℝ, ¬ IsLip f := by
  refine ⟨fun x : ℝ ↦ x ^ 2, ?_⟩
  rintro ⟨C, hC0, hC⟩
  have h1 := hC (C + 1) 0
  have hpos : 0 < C + 1 := by linarith
  dsimp only at h1
  rw [sq, zero_pow two_ne_zero, sub_zero, Real.dist_eq, sub_zero,
    abs_of_pos (mul_pos hpos hpos), abs_of_pos hpos] at h1
  nlinarith

/-- Non-vacuity witness on $\mathbb{R}$: $x \mapsto \max(-1, \min(x, 1))$ is bounded Lipschitz and
non-constant. -/
theorem exists_isBoundedLip_nonconst_real :
    ∃ f : ℝ → ℝ, IsBoundedLip f ∧ ∃ x y : ℝ, f x ≠ f y := by
  refine ⟨fun x : ℝ ↦ max (-1) (min x 1), ?_, 0, 1, by norm_num⟩
  refine ⟨(isLip_const (-1)).max (isLip_id_real.min (isLip_const 1)), 1, zero_le_one, fun x ↦ ?_⟩
  rw [abs_le]
  exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_right x 1)⟩

/-- Non-tautology witness: there exists a function on $\mathbb{R}$ that is not bounded
Lipschitz. -/
theorem exists_not_isBoundedLip_real : ∃ f : ℝ → ℝ, ¬ IsBoundedLip f :=
  ⟨id, not_isBoundedLip_id_real⟩

end BoundedLip

section DistFinsetAndDensityReplacement

variable {E : Type*} [PseudoMetricSpace E]

/-- Distance $d(x, Q) = \min_{q \in Q} d(x, q)$ from $x \in E$ to a finite subset $Q \subset E$
(defaulting to $0$ when $Q = \emptyset$). -/
@[expose] noncomputable def distFinset (x : E) (Q : Finset E) : ℝ :=
  if hQ : Q.Nonempty then Q.inf' hQ (fun q ↦ dist x q) else 0

/-- For nonempty $Q$, `distFinset x Q = Q.inf' hQ (fun q ↦ dist x q)`. -/
lemma distFinset_eq_inf' (x : E) {Q : Finset E} (hQ : Q.Nonempty) :
    distFinset x Q = Q.inf' hQ (fun q ↦ dist x q) := by
  simp [distFinset, hQ]

/-- The distance to the empty finite set is $0$. -/
@[simp]
lemma distFinset_empty (x : E) : distFinset x ∅ = 0 := by
  simp [distFinset]

/-- The distance to a singleton finite set $\{q\}$ equals $d(x, q)$. -/
@[simp]
lemma distFinset_singleton (x q : E) : distFinset x {q} = dist x q := by
  simp [distFinset]

/-- `distFinset x Q` is nonnegative. -/
lemma distFinset_nonneg (x : E) (Q : Finset E) : 0 ≤ distFinset x Q := by
  by_cases hQ : Q.Nonempty
  · rw [distFinset_eq_inf' x hQ, Finset.le_inf'_iff]; exact fun _ _ ↦ dist_nonneg
  · simp [distFinset, hQ]

/-- For every $q \in Q$, `distFinset x Q ≤ dist x q`. -/
lemma distFinset_le_dist (x : E) {Q : Finset E} {q : E} (hq : q ∈ Q) :
    distFinset x Q ≤ dist x q := by
  rw [distFinset_eq_inf' x ⟨q, hq⟩]
  exact Finset.inf'_le (fun q' ↦ dist x q') hq

/-- If $x \in Q$, then `distFinset x Q = 0`. -/
lemma distFinset_eq_zero_of_mem {x : E} {Q : Finset E} (hx : x ∈ Q) :
    distFinset x Q = 0 :=
  le_antisymm ((distFinset_le_dist x hx).trans_eq (dist_self x)) (distFinset_nonneg x Q)

/-- Triangle inequality for `distFinset`: $d(x, Q) \le d(x, y) + d(y, Q)$. -/
lemma distFinset_le_dist_add_distFinset (x y : E) (Q : Finset E) :
    distFinset x Q ≤ dist x y + distFinset y Q := by
  by_cases hQ : Q.Nonempty
  · rw [← sub_le_iff_le_add', distFinset_eq_inf' y hQ, Finset.le_inf'_iff]
    exact fun q hq ↦ by linarith [distFinset_le_dist x hq, dist_triangle x y q]
  · simp [distFinset, hQ, dist_nonneg]

/-- The map $x \mapsto d(x, Q)$ is $1$-Lipschitz. -/
lemma abs_distFinset_sub_le (x y : E) (Q : Finset E) :
    |distFinset x Q - distFinset y Q| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨by linarith [distFinset_le_dist_add_distFinset x y Q],
    by linarith [distFinset_le_dist_add_distFinset y x Q, dist_comm x y]⟩

/-- The map $x \mapsto d(x, Q)$ is Lipschitz. -/
lemma isLip_distFinset (Q : Finset E) : IsLip (fun x : E ↦ distFinset x Q) :=
  ⟨1, zero_le_one, fun x y ↦ by simpa using abs_distFinset_sub_le x y Q⟩

/-- The map $x \mapsto d(x, Q)$ is continuous. -/
lemma continuous_distFinset (Q : Finset E) : Continuous (fun x : E ↦ distFinset x Q) :=
  (isLip_distFinset Q).continuous

/-- Monotonicity of `distFinset` under inclusion of nonempty finite sets. -/
lemma distFinset_anti (x : E) {Q₁ Q₂ : Finset E} (hQ₁ : Q₁.Nonempty) (hsub : Q₁ ⊆ Q₂) :
    distFinset x Q₂ ≤ distFinset x Q₁ := by
  rw [distFinset_eq_inf' x (hQ₁.mono hsub), distFinset_eq_inf' x hQ₁, Finset.le_inf'_iff]
  exact fun q hq ↦ Finset.inf'_le (fun q' ↦ dist x q') (hsub hq)

/-- Pointwise density replacement inequality: for Lipschitz $\pi, \pi' : E \to \mathbb{R}$ and
$x, q \in E$, $|\pi(x) - \pi'(x)| \le |\pi(q) - \pi'(q)| +
(\mathrm{Lip}(\pi) + \mathrm{Lip}(\pi')) d(x, q)$. -/
theorem abs_sub_le_add_lipConst_mul_dist {π π' : E → ℝ} (hπ : IsLip π) (hπ' : IsLip π')
    (x q : E) :
    |π x - π' x| ≤ |π q - π' q| + (lipConst π + lipConst π') * dist x q := by
  have h1 := abs_sub_le_lipConst_mul_dist hπ x q
  have h2 : |π' q - π' x| ≤ lipConst π' * dist x q := by
    rw [dist_comm]; exact abs_sub_le_lipConst_mul_dist hπ' q x
  have h3 := abs_add_le (π x - π q) (π q - π' q)
  have h4 : |π x - π' x| ≤ |π x - π q + (π q - π' q)| + |π' q - π' x| := by
    have heq : π x - π' x = (π x - π q + (π q - π' q)) + (π' q - π' x) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith

/-- Finite-set density replacement inequality: for Lipschitz $\pi, \pi' : E \to \mathbb{R}$ and
nonempty finite $Q \subset E$, $|\pi(x) - \pi'(x)| \le \min_{q \in Q} (|\pi(q) - \pi'(q)| +
(\mathrm{Lip}(\pi) + \mathrm{Lip}(\pi')) d(x, q))$. -/
theorem abs_sub_le_inf'_add_lipConst_mul_dist {π π' : E → ℝ} (hπ : IsLip π) (hπ' : IsLip π')
    (Q : Finset E) (hQ : Q.Nonempty) (x : E) :
    |π x - π' x| ≤
      Q.inf' hQ fun q ↦ |π q - π' q| + (lipConst π + lipConst π') * dist x q :=
  (Finset.le_inf'_iff _ _).mpr fun q _ ↦ abs_sub_le_add_lipConst_mul_dist hπ hπ' x q

/-- Density replacement bound via `distFinset`: if $|\pi(q) - \pi'(q)| \le \varepsilon$ on a
nonempty finite set $Q$, then
$|\pi(x) - \pi'(x)| \le \varepsilon + (\mathrm{Lip}(\pi) + \mathrm{Lip}(\pi')) d(x, Q)$. -/
theorem abs_sub_le_distFinset {π π' : E → ℝ} (hπ : IsLip π) (hπ' : IsLip π')
    {Q : Finset E} (hQ : Q.Nonempty) {ε : ℝ} (hε : ∀ q ∈ Q, |π q - π' q| ≤ ε) (x : E) :
    |π x - π' x| ≤ ε + (lipConst π + lipConst π') * distFinset x Q := by
  obtain ⟨q, hq, hdist⟩ := Finset.exists_mem_eq_inf' hQ (fun q ↦ dist x q)
  rw [distFinset_eq_inf' x hQ, hdist]
  calc |π x - π' x|
      ≤ |π q - π' q| + (lipConst π + lipConst π') * dist x q :=
        abs_sub_le_add_lipConst_mul_dist hπ hπ' x q
    _ ≤ ε + (lipConst π + lipConst π') * dist x q := by gcongr; exact hε q hq

end DistFinsetAndDensityReplacement

end

end PaperLib.MeasureTheory
