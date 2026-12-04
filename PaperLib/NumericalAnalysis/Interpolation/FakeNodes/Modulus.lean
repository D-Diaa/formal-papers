module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-!
# Moduli of Continuity and Piecewise-Lipschitz Discontinuity Jumps

Generalized local and global moduli of continuity on real normed spaces (permitting non-vanishing
limits as $\delta \to 0^+$ so discontinuous piecewise-regular signals are covered), boundary jump
functionals across partitioned subdomains, and sharp global modulus bounds for Lipschitz and
piecewise-Lipschitz functions on convex domains.

## Main declarations

- **Local and global moduli of continuity**: `PaperLib.NumericalAnalysis.HasLocalModulusOn`,
  `PaperLib.NumericalAnalysis.HasLocalModulusOn.nonneg`,
  `PaperLib.NumericalAnalysis.HasLocalModulusOn.bound`,
  `PaperLib.NumericalAnalysis.HasLocalModulusOn.mono`,
  `PaperLib.NumericalAnalysis.HasLocalModulusOn.mono_set`,
  `PaperLib.NumericalAnalysis.HasGlobalModulusOn`,
  `PaperLib.NumericalAnalysis.HasGlobalModulusOn.nonneg`,
  `PaperLib.NumericalAnalysis.HasGlobalModulusOn.bound`,
  `PaperLib.NumericalAnalysis.HasGlobalModulusOn.hasLocalModulusOn`,
  `PaperLib.NumericalAnalysis.HasGlobalModulusOn.mono`,
  `PaperLib.NumericalAnalysis.HasGlobalModulusOn.mono_set`,
  `PaperLib.NumericalAnalysis.localToGlobalModulus`,
  `PaperLib.NumericalAnalysis.localToGlobalModulus_empty`,
  `PaperLib.NumericalAnalysis.localToGlobalModulus_nonneg`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_localToGlobalModulus`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_localToGlobalModulus_min`,
  `PaperLib.NumericalAnalysis.exists_globalModulusOn_of_bounded_local`.
- **Discontinuity jumps across subdomains**: `PaperLib.NumericalAnalysis.boundaryJumpSet`,
  `PaperLib.NumericalAnalysis.boundaryJumpSet_nonneg`,
  `PaperLib.NumericalAnalysis.discontinuityJump`,
  `PaperLib.NumericalAnalysis.discontinuityJump_comm`,
  `PaperLib.NumericalAnalysis.discontinuityJump_nonneg`,
  `PaperLib.NumericalAnalysis.discontinuityJump_empty_left`,
  `PaperLib.NumericalAnalysis.discontinuityJump_empty_right`,
  `PaperLib.NumericalAnalysis.discontinuityJump_self_of_continuousOn`,
  `PaperLib.NumericalAnalysis.discontinuityJump_eq_zero_of_disjoint_frontier`,
  `PaperLib.NumericalAnalysis.bddAbove_boundaryJumpSet_union`,
  `PaperLib.NumericalAnalysis.bddAbove_boundaryJumpSet_union_of_isBounded_lipschitz`.
- **Lipschitz and piecewise-Lipschitz global moduli**:
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_of_lipschitz`,
  `PaperLib.NumericalAnalysis.tendsto_lipschitzOn_closure`,
  `PaperLib.NumericalAnalysis.tendsto_lipschitzOn_frontier`,
  `PaperLib.NumericalAnalysis.discontinuityJump_self_of_lipschitz`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_piecewise_lipschitz_two_of_bdd`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_piecewise_lipschitz_two`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_piecewise_lipschitz_two_add`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_piecewise_lipschitz_of_bdd`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_piecewise_lipschitz`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_piecewise_lipschitz_mul`.
- **Concrete step-function and non-convex sharpness witnesses**:
  `PaperLib.NumericalAnalysis.unitStepHalf`,
  `PaperLib.NumericalAnalysis.discontinuityJump_unitStepHalf`,
  `PaperLib.NumericalAnalysis.hasGlobalModulusOn_unitStepHalf`,
  `PaperLib.NumericalAnalysis.not_hasGlobalModulusOn_unitStepHalf_zero`,
  `PaperLib.NumericalAnalysis.twoComponentStep`,
  `PaperLib.NumericalAnalysis.discontinuityJump_twoComponentStep`,
  `PaperLib.NumericalAnalysis.lipschitz_twoComponentStep_left`,
  `PaperLib.NumericalAnalysis.lipschitz_twoComponentStep_right`,
  `PaperLib.NumericalAnalysis.not_convex_twoComponentDomain`,
  `PaperLib.NumericalAnalysis.not_hasGlobalModulusOn_twoComponentStep_zero`.
-/

public section

open Filter Topology

namespace PaperLib.NumericalAnalysis

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private lemma abs_sub_le_add_three (a b c d : ℝ) :
    |a - d| ≤ |a - b| + (|b - c| + |c - d|) := by
  calc
    |a - d| = |(a - b) + ((b - c) + (c - d))| := by ring_nf
    _ ≤ |a - b| + |(b - c) + (c - d)| := abs_add_le _ _
    _ ≤ |a - b| + (|b - c| + |c - d|) := add_le_add le_rfl (abs_add_le _ _)

/-! ### Section 1: Local and Global Moduli of Continuity -/

section LocalToGlobalSup

variable {E : Type*}

/-- Supremum of a family of pointwise moduli $\omega_{x_0}(\delta)$ over $x_0 \in \Omega$. -/
noncomputable def localToGlobalModulus (ω : E → ℝ → ℝ) (Ω : Set E) (δ : ℝ) : ℝ :=
  sSup ((fun x₀ ↦ ω x₀ δ) '' Ω)

lemma localToGlobalModulus_def (ω : E → ℝ → ℝ) (Ω : Set E) (δ : ℝ) :
    localToGlobalModulus ω Ω δ = sSup ((fun x₀ ↦ ω x₀ δ) '' Ω) := by rfl

@[simp, grind =]
lemma localToGlobalModulus_empty (ω : E → ℝ → ℝ) (δ : ℝ) :
    localToGlobalModulus ω ∅ δ = 0 := by
  rw [localToGlobalModulus_def, Set.image_empty, Real.sSup_empty]

/-- If $\omega_{x_0}(\delta) \ge 0$ for every $x_0 \in \Omega$, then the supremum modulus
`localToGlobalModulus ω Ω δ` is nonnegative. -/
theorem localToGlobalModulus_nonneg {ω : E → ℝ → ℝ} {Ω : Set E} {δ : ℝ}
    (hω : ∀ x₀ ∈ Ω, 0 ≤ ω x₀ δ) :
    0 ≤ localToGlobalModulus ω Ω δ := by
  rw [localToGlobalModulus_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  exact hω x₀ hx₀

end LocalToGlobalSup

section Moduli

variable {E : Type*} [NormedAddCommGroup E]

/-- Generalized local modulus of continuity of $f : E \to \mathbb{R}$ on $\Omega \subseteq E$ at
$x_0 \in E$: $\omega(\delta) \ge 0$ for all $\delta > 0$, and $|f(x) - f(x_0)| \le \omega(\delta)$
for all $x \in \Omega$ with $\|x - x_0\| \le \delta$. No $\lim_{\delta \to 0^+} \omega(\delta) = 0$
requirement is imposed, allowing discontinuous piecewise-continuous functions. -/
def HasLocalModulusOn (f : E → ℝ) (Ω : Set E) (x₀ : E) (ω : ℝ → ℝ) : Prop :=
  (∀ δ > 0, 0 ≤ ω δ) ∧ ∀ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ ≤ δ → |f x - f x₀| ≤ ω δ

lemma hasLocalModulusOn_def (f : E → ℝ) (Ω : Set E) (x₀ : E) (ω : ℝ → ℝ) :
    HasLocalModulusOn f Ω x₀ ω =
      ((∀ δ > 0, 0 ≤ ω δ) ∧ ∀ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ ≤ δ → |f x - f x₀| ≤ ω δ) := by rfl

@[grind =]
lemma hasLocalModulusOn_iff {f : E → ℝ} {Ω : Set E} {x₀ : E} {ω : ℝ → ℝ} :
    HasLocalModulusOn f Ω x₀ ω ↔
      (∀ δ > 0, 0 ≤ ω δ) ∧ ∀ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ ≤ δ → |f x - f x₀| ≤ ω δ := Iff.rfl

/-- Every local modulus of continuity is nonnegative on $(0, \infty)$. -/
theorem HasLocalModulusOn.nonneg {f : E → ℝ} {Ω : Set E} {x₀ : E} {ω : ℝ → ℝ}
    (h : HasLocalModulusOn f Ω x₀ ω) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ ω δ :=
  h.1 δ hδ

/-- Pointwise oscillation bound of a local modulus of continuity. -/
theorem HasLocalModulusOn.bound {f : E → ℝ} {Ω : Set E} {x₀ : E} {ω : ℝ → ℝ}
    (h : HasLocalModulusOn f Ω x₀ ω) {δ : ℝ} (hδ : 0 < δ) {x : E} (hx : x ∈ Ω)
    (hdist : ‖x - x₀‖ ≤ δ) :
    |f x - f x₀| ≤ ω δ :=
  h.2 δ hδ x hx hdist

/-- Upward monotonicity of local moduli in the bounding function $\omega$. -/
theorem HasLocalModulusOn.mono {f : E → ℝ} {Ω : Set E} {x₀ : E} {ω₁ ω₂ : ℝ → ℝ}
    (h : HasLocalModulusOn f Ω x₀ ω₁) (hω : ∀ δ > 0, ω₁ δ ≤ ω₂ δ) :
    HasLocalModulusOn f Ω x₀ ω₂ :=
  ⟨fun δ hδ ↦ (h.1 δ hδ).trans (hω δ hδ),
    fun δ hδ x hx hdist ↦ (h.2 δ hδ x hx hdist).trans (hω δ hδ)⟩

/-- Restriction of a local modulus of continuity to a subset $\Omega_1 \subseteq \Omega_2$. -/
theorem HasLocalModulusOn.mono_set {f : E → ℝ} {Ω₁ Ω₂ : Set E} {x₀ : E} {ω : ℝ → ℝ}
    (h : HasLocalModulusOn f Ω₂ x₀ ω) (hΩ : Ω₁ ⊆ Ω₂) :
    HasLocalModulusOn f Ω₁ x₀ ω :=
  ⟨h.1, fun δ hδ x hx hdist ↦ h.2 δ hδ x (hΩ hx) hdist⟩

/-- Generalized global modulus of continuity of $f : E \to \mathbb{R}$ on $\Omega \subseteq E$:
$\omega(\delta) \ge 0$ for all $\delta > 0$, and $|f(x) - f(y)| \le \omega(\delta)$ for all
$x, y \in \Omega$ with $\|x - y\| \le \delta$. -/
def HasGlobalModulusOn (f : E → ℝ) (Ω : Set E) (ω : ℝ → ℝ) : Prop :=
  (∀ δ > 0, 0 ≤ ω δ) ∧ ∀ δ > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ δ → |f x - f y| ≤ ω δ

lemma hasGlobalModulusOn_def (f : E → ℝ) (Ω : Set E) (ω : ℝ → ℝ) :
    HasGlobalModulusOn f Ω ω =
      ((∀ δ > 0, 0 ≤ ω δ) ∧ ∀ δ > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ δ → |f x - f y| ≤ ω δ) := by rfl

@[grind =]
lemma hasGlobalModulusOn_iff {f : E → ℝ} {Ω : Set E} {ω : ℝ → ℝ} :
    HasGlobalModulusOn f Ω ω ↔
      (∀ δ > 0, 0 ≤ ω δ) ∧ ∀ δ > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ δ → |f x - f y| ≤ ω δ := Iff.rfl

/-- Every global modulus of continuity is nonnegative on $(0, \infty)$. -/
theorem HasGlobalModulusOn.nonneg {f : E → ℝ} {Ω : Set E} {ω : ℝ → ℝ}
    (h : HasGlobalModulusOn f Ω ω) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ ω δ :=
  h.1 δ hδ

/-- Pairwise oscillation bound of a global modulus of continuity. -/
theorem HasGlobalModulusOn.bound {f : E → ℝ} {Ω : Set E} {ω : ℝ → ℝ}
    (h : HasGlobalModulusOn f Ω ω) {δ : ℝ} (hδ : 0 < δ) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hdist : ‖x - y‖ ≤ δ) :
    |f x - f y| ≤ ω δ :=
  h.2 δ hδ x hx y hy hdist

/-- Every global modulus of continuity on $\Omega$ restricts to a local modulus at any point
$x_0 \in \Omega$. -/
theorem HasGlobalModulusOn.hasLocalModulusOn {f : E → ℝ} {Ω : Set E} {ω : ℝ → ℝ}
    (h : HasGlobalModulusOn f Ω ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    HasLocalModulusOn f Ω x₀ ω :=
  ⟨h.1, fun δ hδ x hx hdist ↦ h.2 δ hδ x hx x₀ hx₀ hdist⟩

/-- Upward monotonicity of global moduli in the bounding function $\omega$. -/
theorem HasGlobalModulusOn.mono {f : E → ℝ} {Ω : Set E} {ω₁ ω₂ : ℝ → ℝ}
    (h : HasGlobalModulusOn f Ω ω₁) (hω : ∀ δ > 0, ω₁ δ ≤ ω₂ δ) :
    HasGlobalModulusOn f Ω ω₂ :=
  ⟨fun δ hδ ↦ (h.1 δ hδ).trans (hω δ hδ),
    fun δ hδ x hx y hy hdist ↦ (h.2 δ hδ x hx y hy hdist).trans (hω δ hδ)⟩

/-- Restriction of a global modulus of continuity to a subset $\Omega_1 \subseteq \Omega_2$. -/
theorem HasGlobalModulusOn.mono_set {f : E → ℝ} {Ω₁ Ω₂ : Set E} {ω : ℝ → ℝ}
    (h : HasGlobalModulusOn f Ω₂ ω) (hΩ : Ω₁ ⊆ Ω₂) :
    HasGlobalModulusOn f Ω₁ ω :=
  ⟨h.1, fun δ hδ x hx y hy hdist ↦ h.2 δ hδ x (hΩ hx) y (hΩ hy) hdist⟩

/-- If $\Omega$ is nonempty and a family of local moduli $\omega_{x_0}$ ($x_0 \in \Omega$) is
pointwise bounded above for every $\delta > 0$, then `localToGlobalModulus ω Ω` is a global modulus
of continuity on $\Omega$. -/
theorem hasGlobalModulusOn_localToGlobalModulus {f : E → ℝ} {Ω : Set E} {ω : E → ℝ → ℝ}
    (hΩ : Ω.Nonempty) (hloc : ∀ x₀ ∈ Ω, HasLocalModulusOn f Ω x₀ (ω x₀))
    (hbdd : ∀ δ > 0, BddAbove ((fun x₀ ↦ ω x₀ δ) '' Ω)) :
    HasGlobalModulusOn f Ω (localToGlobalModulus ω Ω) := by
  refine ⟨fun δ hδ ↦ ?_, fun δ hδ x hx y hy hdist ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hΩ
    exact ((hloc x₀ hx₀).nonneg hδ).trans (le_csSup (hbdd δ hδ) ⟨x₀, hx₀, rfl⟩)
  · exact ((hloc y hy).bound hδ hx hdist).trans (le_csSup (hbdd δ hδ) ⟨y, hy, rfl⟩)

/-- If $|f(x)| \le M$ on $\Omega$ ($M \ge 0$) and every $x_0 \in \Omega$ admits a local modulus
$\omega_{x_0}$, then clamping each $\omega_{x_0}(\delta)$ by $2 M$ produces a finite global modulus
on $\Omega$ without requiring the raw family $\omega_{x_0}(\delta)$ to be bounded above. -/
theorem hasGlobalModulusOn_localToGlobalModulus_min {f : E → ℝ} {Ω : Set E} {ω : E → ℝ → ℝ}
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Ω, |f x| ≤ M)
    (hloc : ∀ x₀ ∈ Ω, HasLocalModulusOn f Ω x₀ (ω x₀)) :
    HasGlobalModulusOn f Ω (localToGlobalModulus (fun x₀ δ ↦ min (ω x₀ δ) (2 * M)) Ω) := by
  refine ⟨fun δ hδ ↦ ?_, fun δ hδ x hx y hy hdist ↦ ?_⟩
  · refine localToGlobalModulus_nonneg fun x₀ hx₀ ↦ le_min ((hloc x₀ hx₀).nonneg hδ) ?_
    linarith
  · have hbdd : BddAbove ((fun x₀ ↦ min (ω x₀ δ) (2 * M)) '' Ω) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨x₀, -, rfl⟩
      exact min_le_right _ _
    have h1 : |f x - f y| ≤ ω y δ := (hloc y hy).bound hδ hx hdist
    have h2 : |f x - f y| ≤ 2 * M := by
      calc
        |f x - f y| ≤ |f x| + |f y| := abs_sub_le_add_abs (f x) (f y)
        _ ≤ M + M := add_le_add (hM x hx) (hM y hy)
        _ = 2 * M := by ring
    exact (le_min h1 h2).trans (le_csSup hbdd ⟨y, hy, rfl⟩)

/-- Every bounded function on $\Omega$ admitting a local modulus of continuity at each point of
$\Omega$ admits a finite global modulus of continuity on $\Omega$ bounded above by $2 M$. -/
theorem exists_globalModulusOn_of_bounded_local {f : E → ℝ} {Ω : Set E} {ω : E → ℝ → ℝ}
    (hM : ∃ M ≥ 0, ∀ x ∈ Ω, |f x| ≤ M)
    (hloc : ∀ x₀ ∈ Ω, HasLocalModulusOn f Ω x₀ (ω x₀)) :
    ∃ ω' : ℝ → ℝ, HasGlobalModulusOn f Ω ω' := by
  obtain ⟨M, hM₀, hMf⟩ := hM
  exact ⟨localToGlobalModulus (fun x₀ δ ↦ min (ω x₀ δ) (2 * M)) Ω,
    hasGlobalModulusOn_localToGlobalModulus_min hM₀ hMf hloc⟩

end Moduli

/-! ### Section 2: Discontinuity Jumps Across Partitioned Subdomains -/

section DiscontinuityJump

variable {E : Type*} [NormedAddCommGroup E]

/-- Directed boundary jump set $J_{A, B}(f)$ of $f : E \to \mathbb{R}$ from $A$ onto
$(\mathrm{frontier}\, A) \cap B$: the set of all limits $\lim_{x \to y,\, x \in A} |f(x) - f(y)|$
over $y \in (\mathrm{frontier}\, A) \cap B$. -/
def boundaryJumpSet (f : E → ℝ) (A B : Set E) : Set ℝ :=
  {l : ℝ | ∃ y ∈ frontier A ∩ B, Filter.Tendsto (fun x ↦ |f x - f y|) (nhdsWithin y A) (nhds l)}

lemma boundaryJumpSet_def (f : E → ℝ) (A B : Set E) :
    boundaryJumpSet f A B =
      {l : ℝ | ∃ y ∈ frontier A ∩ B,
        Filter.Tendsto (fun x ↦ |f x - f y|) (nhdsWithin y A) (nhds l)} := by rfl

@[grind =]
lemma mem_boundaryJumpSet_iff {f : E → ℝ} {A B : Set E} {l : ℝ} :
    l ∈ boundaryJumpSet f A B ↔
      ∃ y ∈ frontier A ∩ B,
        Filter.Tendsto (fun x ↦ |f x - f y|) (nhdsWithin y A) (nhds l) := Iff.rfl

/-- Every element of `boundaryJumpSet f A B` is nonnegative. -/
theorem boundaryJumpSet_nonneg {f : E → ℝ} {A B : Set E} {l : ℝ}
    (hl : l ∈ boundaryJumpSet f A B) :
    0 ≤ l := by
  obtain ⟨y, ⟨hy_fr, -⟩, htend⟩ := hl
  have hne : (nhdsWithin y A).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy_fr)
  exact ge_of_tendsto htend (Eventually.of_forall fun x ↦ abs_nonneg (f x - f y))

@[simp, grind =]
lemma boundaryJumpSet_empty_left (f : E → ℝ) (B : Set E) :
    boundaryJumpSet f ∅ B = ∅ := by
  ext l
  simp [mem_boundaryJumpSet_iff, frontier_empty]

@[simp, grind =]
lemma boundaryJumpSet_empty_right (f : E → ℝ) (A : Set E) :
    boundaryJumpSet f A ∅ = ∅ := by
  ext l
  simp [mem_boundaryJumpSet_iff]

/-- Symmetric discontinuity jump $D(A, B) = \sup (J_{A, B}(f) \cup J_{B, A}(f))$ between two
subsets $A, B \subseteq E$. -/
noncomputable def discontinuityJump (f : E → ℝ) (A B : Set E) : ℝ :=
  sSup (boundaryJumpSet f A B ∪ boundaryJumpSet f B A)

lemma discontinuityJump_def (f : E → ℝ) (A B : Set E) :
    discontinuityJump f A B = sSup (boundaryJumpSet f A B ∪ boundaryJumpSet f B A) := by rfl

/-- Symmetry of the discontinuity jump $D(A, B) = D(B, A)$. -/
theorem discontinuityJump_comm (f : E → ℝ) (A B : Set E) :
    discontinuityJump f A B = discontinuityJump f B A := by
  rw [discontinuityJump_def, discontinuityJump_def, Set.union_comm]

/-- The discontinuity jump $D(A, B)$ is always nonnegative. -/
theorem discontinuityJump_nonneg (f : E → ℝ) (A B : Set E) :
    0 ≤ discontinuityJump f A B := by
  rw [discontinuityJump_def]
  refine Real.sSup_nonneg ?_
  rintro l (hl | hl) <;> exact boundaryJumpSet_nonneg hl

@[simp, grind =]
lemma discontinuityJump_empty_left (f : E → ℝ) (B : Set E) :
    discontinuityJump f ∅ B = 0 := by
  rw [discontinuityJump_def, boundaryJumpSet_empty_left, boundaryJumpSet_empty_right,
    Set.empty_union, Real.sSup_empty]

@[simp, grind =]
lemma discontinuityJump_empty_right (f : E → ℝ) (A : Set E) :
    discontinuityJump f A ∅ = 0 := by
  rw [discontinuityJump_comm, discontinuityJump_empty_left]

/-- If $f$ is continuous on $A$, then its self-jump $D(A, A)$ vanishes. -/
theorem discontinuityJump_self_of_continuousOn {f : E → ℝ} {A : Set E}
    (hf : ContinuousOn f A) :
    discontinuityJump f A A = 0 := by
  rw [discontinuityJump_def, Set.union_self]
  have hsub : boundaryJumpSet f A A ⊆ {0} := by
    rintro l ⟨y, ⟨hy_fr, hyA⟩, htend⟩
    have hne : (nhdsWithin y A).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy_fr)
    have h0 : Filter.Tendsto (fun x ↦ |f x - f y|) (nhdsWithin y A) (nhds 0) := by
      simpa [sub_self] using ((hf y hyA).sub (continuousWithinAt_const (b := f y))).abs.tendsto
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique htend h0)
  rcases Set.subset_singleton_iff_eq.mp hsub with h | h
  · rw [h, Real.sSup_empty]
  · rw [h, csSup_singleton]

private lemma frontier_inter_eq_empty_of_disjoint_frontier {A B : Set E}
    (hAB : Disjoint A B) (hfr : frontier A ∩ frontier B = ∅) :
    frontier A ∩ B = ∅ := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy_frA, hyB⟩
  have hy_not_intB : y ∉ interior B := by
    intro hy_intB
    have hne : (interior B ∩ A).Nonempty :=
      mem_closure_iff.mp (frontier_subset_closure hy_frA) (interior B) isOpen_interior hy_intB
    obtain ⟨z, hz_intB, hzA⟩ := hne
    exact Set.disjoint_left.mp hAB hzA (interior_subset hz_intB)
  have hy_frB : y ∈ frontier B := ⟨subset_closure hyB, hy_not_intB⟩
  have hmem : y ∈ frontier A ∩ frontier B := ⟨hy_frA, hy_frB⟩
  rw [hfr] at hmem
  exact hmem

/-- If $A$ and $B$ are disjoint and have disjoint frontiers, then $D(A, B) = 0$. -/
theorem discontinuityJump_eq_zero_of_disjoint_frontier (f : E → ℝ) {A B : Set E}
    (hAB : Disjoint A B) (hfr : frontier A ∩ frontier B = ∅) :
    discontinuityJump f A B = 0 := by
  have h1 : frontier A ∩ B = ∅ := frontier_inter_eq_empty_of_disjoint_frontier hAB hfr
  have h2 : frontier B ∩ A = ∅ :=
    frontier_inter_eq_empty_of_disjoint_frontier hAB.symm (by rwa [Set.inter_comm])
  have hempty1 : boundaryJumpSet f A B = ∅ := by
    ext l
    simp [mem_boundaryJumpSet_iff, h1]
  have hempty2 : boundaryJumpSet f B A = ∅ := by
    ext l
    simp [mem_boundaryJumpSet_iff, h2]
  rw [discontinuityJump_def, hempty1, hempty2, Set.empty_union, Real.sSup_empty]

private lemma bddAbove_boundaryJumpSet_of_abs_le {f : E → ℝ} {A B : Set E} {M : ℝ}
    (hM : ∀ x ∈ A ∪ B, |f x| ≤ M) {l : ℝ} (hl : l ∈ boundaryJumpSet f A B) :
    l ≤ 2 * M := by
  obtain ⟨y, ⟨hy_fr, hyB⟩, htend⟩ := hl
  have hne : (nhdsWithin y A).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy_fr)
  have hev : ∀ᶠ x in nhdsWithin y A, |f x - f y| ≤ 2 * M := by
    refine eventually_nhdsWithin_of_forall fun x hxA ↦ ?_
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub_le_add_abs (f x) (f y)
      _ ≤ M + M := add_le_add (hM x (Or.inl hxA)) (hM y (Or.inr hyB))
      _ = 2 * M := by ring
  exact le_of_tendsto htend hev

/-- If $f$ is bounded on $A \cup B$, then $J_{A, B}(f) \cup J_{B, A}(f)$ is bounded above. -/
theorem bddAbove_boundaryJumpSet_union {f : E → ℝ} {A B : Set E}
    (hM : ∃ M, ∀ x ∈ A ∪ B, |f x| ≤ M) :
    BddAbove (boundaryJumpSet f A B ∪ boundaryJumpSet f B A) := by
  obtain ⟨M, hM⟩ := hM
  refine ⟨2 * M, ?_⟩
  rintro l (hl | hl)
  · exact bddAbove_boundaryJumpSet_of_abs_le hM hl
  · refine bddAbove_boundaryJumpSet_of_abs_le ?_ hl
    rwa [Set.union_comm]

private lemma exists_abs_le_of_isBounded_lipschitz {f : E → ℝ} {A : Set E} {k : ℝ}
    (hbdd : Bornology.IsBounded A) (hk : 0 ≤ k)
    (hlip : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ k * ‖x - y‖) :
    ∃ M ≥ 0, ∀ x ∈ A, |f x| ≤ M := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hR₀ : 0 ≤ R := (norm_nonneg x₀).trans (hR x₀ hx₀)
    refine ⟨|f x₀| + k * (2 * R), by positivity, fun x hx ↦ ?_⟩
    have hdist : ‖x - x₀‖ ≤ 2 * R := by
      calc
        ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
        _ ≤ R + R := add_le_add (hR x hx) (hR x₀ hx₀)
        _ = 2 * R := by ring
    have hfx : |f x| ≤ |f x₀| + |f x - f x₀| := by simpa using abs_add_le (f x₀) (f x - f x₀)
    have hlip_le : |f x - f x₀| ≤ k * (2 * R) :=
      (hlip x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_left hdist hk)
    exact hfx.trans (add_le_add le_rfl hlip_le)

/-- If $A$ and $B$ are bounded subsets and $f$ is Lipschitz on $A$ and Lipschitz on $B$, then
$J_{A, B}(f) \cup J_{B, A}(f)$ is bounded above. -/
theorem bddAbove_boundaryJumpSet_union_of_isBounded_lipschitz {f : E → ℝ} {A B : Set E}
    {kA kB : ℝ} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hkA : 0 ≤ kA) (hkB : 0 ≤ kB)
    (hlipA : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ kA * ‖x - y‖)
    (hlipB : ∀ x ∈ B, ∀ y ∈ B, |f x - f y| ≤ kB * ‖x - y‖) :
    BddAbove (boundaryJumpSet f A B ∪ boundaryJumpSet f B A) := by
  obtain ⟨MA, -, hMA⟩ := exists_abs_le_of_isBounded_lipschitz hA hkA hlipA
  obtain ⟨MB, -, hMB⟩ := exists_abs_le_of_isBounded_lipschitz hB hkB hlipB
  refine bddAbove_boundaryJumpSet_union ⟨max MA MB, ?_⟩
  rintro x (hxA | hxB)
  · exact (hMA x hxA).trans (le_max_left _ _)
  · exact (hMB x hxB).trans (le_max_right _ _)

end DiscontinuityJump

/-! ### Section 3: Lipschitz and Piecewise-Lipschitz Global Moduli -/

section LipschitzHelpers

variable {E : Type*} [NormedAddCommGroup E]

/-- Every $K$-Lipschitz function on $\Omega$ ($K \ge 0$) admits the linear global modulus
$\omega(\delta) = K \delta$ on $\Omega$. -/
theorem hasGlobalModulusOn_of_lipschitz {f : E → ℝ} {Ω : Set E} {K : ℝ}
    (hK : 0 ≤ K) (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ K * ‖x - y‖) :
    HasGlobalModulusOn f Ω (fun δ ↦ K * δ) :=
  ⟨fun _ hδ ↦ mul_nonneg hK hδ.le,
    fun _ _ x hx y hy hxy ↦ (hf x hx y hy).trans (mul_le_mul_of_nonneg_left hxy hK)⟩

/-- If $f : E \to \mathbb{R}$ is $k$-Lipschitz on $A$ ($k \ge 0$) and $y \in \overline{A}$, then
$\lim_{x \to y,\, x \in A} f(x)$ exists in $\mathbb{R}$. -/
theorem tendsto_lipschitzOn_closure {f : E → ℝ} {A : Set E} {k : ℝ} {y : E}
    (hk : 0 ≤ k) (hlip : ∀ x₁ ∈ A, ∀ x₂ ∈ A, |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖)
    (hy : y ∈ closure A) :
    ∃ c : ℝ, Filter.Tendsto f (nhdsWithin y A) (nhds c) := by
  have hne : (nhdsWithin y A).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  have hcauchy : Cauchy (Filter.map f (nhdsWithin y A)) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map f, fun ε hε ↦ ?_⟩
    have hk1 : 0 < k + 1 := by linarith
    let r : ℝ := ε / (2 * (k + 1))
    have hr : 0 < r := div_pos hε (by positivity)
    refine ⟨f '' (A ∩ Metric.ball y r), Filter.image_mem_map ?_, ?_⟩
    · exact inter_mem_nhdsWithin A (Metric.ball_mem_nhds y hr)
    · rintro _ ⟨x₁, ⟨hx₁A, hx₁_ball⟩, rfl⟩ _ ⟨x₂, ⟨hx₂A, hx₂_ball⟩, rfl⟩
      have hdist : ‖x₁ - x₂‖ < 2 * r := by
        have h1 : ‖x₁ - y‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx₁_ball
        have h2 : ‖y - x₂‖ < r := by
          simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hx₂_ball
        calc
          ‖x₁ - x₂‖ = ‖(x₁ - y) + (y - x₂)‖ := by abel_nf
          _ ≤ ‖x₁ - y‖ + ‖y - x₂‖ := norm_add_le _ _
          _ < r + r := add_lt_add h1 h2
          _ = 2 * r := by ring
      rw [Real.dist_eq]
      calc
        |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖ := hlip x₁ hx₁A x₂ hx₂A
        _ ≤ (k + 1) * ‖x₁ - x₂‖ := by nlinarith [norm_nonneg (x₁ - x₂)]
        _ < (k + 1) * (2 * r) := mul_lt_mul_of_pos_left hdist hk1
        _ = ε := by
          dsimp [r]
          field_simp [hk1.ne']
  exact CompleteSpace.complete hcauchy

/-- If $f : E \to \mathbb{R}$ is $k$-Lipschitz on $A$ ($k \ge 0$) and $y \in \overline{A}$, then
$\lim_{x \to y,\, x \in A} |f(x) - f(y)|$ exists in $\mathbb{R}$. -/
theorem tendsto_lipschitzOn_frontier {f : E → ℝ} {A : Set E} {k : ℝ} {y : E}
    (hk : 0 ≤ k) (hlip : ∀ x₁ ∈ A, ∀ x₂ ∈ A, |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖)
    (hy : y ∈ closure A) :
    ∃ l : ℝ, Filter.Tendsto (fun x ↦ |f x - f y|) (nhdsWithin y A) (nhds l) := by
  obtain ⟨c, hc⟩ := tendsto_lipschitzOn_closure hk hlip hy
  exact ⟨|c - f y|, (hc.sub tendsto_const_nhds).abs⟩

private lemma continuousOn_of_lipschitzOn {f : E → ℝ} {A : Set E} {k : ℝ}
    (hk : 0 ≤ k) (hlip : ∀ x₁ ∈ A, ∀ x₂ ∈ A, |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖) :
    ContinuousOn f A := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hk1 : 0 < k + 1 := by linarith
  refine ⟨ε / (k + 1), div_pos hε hk1, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hxy
  calc
    |f y - f x| ≤ k * ‖y - x‖ := hlip y hy x hx
    _ ≤ (k + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (k + 1) * (ε / (k + 1)) := mul_lt_mul_of_pos_left hxy hk1
    _ = ε := mul_div_cancel₀ ε hk1.ne'

/-- If $f$ is $k$-Lipschitz on $A$ ($k \ge 0$), then its self-jump $D(A, A)$ vanishes. -/
theorem discontinuityJump_self_of_lipschitz {f : E → ℝ} {A : Set E} {k : ℝ}
    (hk : 0 ≤ k) (hlip : ∀ x₁ ∈ A, ∀ x₂ ∈ A, |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖) :
    discontinuityJump f A A = 0 :=
  discontinuityJump_self_of_continuousOn (continuousOn_of_lipschitzOn hk hlip)

private lemma abs_sub_le_of_tendsto_closure_lipschitz {f : E → ℝ} {A : Set E} {k : ℝ}
    (hlip : ∀ x₁ ∈ A, ∀ x₂ ∈ A, |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖)
    {z₁ z₂ : E} {c₁ c₂ : ℝ} (hz₁ : z₁ ∈ closure A) (hz₂ : z₂ ∈ closure A)
    (hc₁ : Filter.Tendsto f (nhdsWithin z₁ A) (nhds c₁))
    (hc₂ : Filter.Tendsto f (nhdsWithin z₂ A) (nhds c₂)) :
    |c₁ - c₂| ≤ k * ‖z₁ - z₂‖ := by
  have hne₁ : (nhdsWithin z₁ A).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₁
  have hne₂ : (nhdsWithin z₂ A).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₂
  have hstep1 : ∀ u ∈ A, |f u - c₂| ≤ k * ‖u - z₂‖ := by
    intro u hu
    have hlhs : Filter.Tendsto (fun v ↦ |f u - f v|) (nhdsWithin z₂ A) (nhds |f u - c₂|) :=
      (tendsto_const_nhds.sub hc₂).abs
    have hrhs : Filter.Tendsto (fun v ↦ k * ‖u - v‖) (nhdsWithin z₂ A) (nhds (k * ‖u - z₂‖)) := by
      have hv : Filter.Tendsto (fun v : E ↦ v) (nhdsWithin z₂ A) (nhds z₂) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hv).norm
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (eventually_nhdsWithin_of_forall fun v hv ↦ hlip u hu v hv)
  have hlhs : Filter.Tendsto (fun u ↦ |f u - c₂|) (nhdsWithin z₁ A) (nhds |c₁ - c₂|) :=
    (hc₁.sub tendsto_const_nhds).abs
  have hrhs : Filter.Tendsto (fun u ↦ k * ‖u - z₂‖) (nhdsWithin z₁ A) (nhds (k * ‖z₁ - z₂‖)) := by
    have hu : Filter.Tendsto (fun u : E ↦ u) (nhdsWithin z₁ A) (nhds z₁) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (hu.sub tendsto_const_nhds).norm
  exact le_of_tendsto_of_tendsto hlhs hrhs (eventually_nhdsWithin_of_forall hstep1)

private lemma eq_apply_of_mem_of_tendsto_lipschitz {f : E → ℝ} {A : Set E} {k : ℝ}
    (hk : 0 ≤ k) (hlip : ∀ x₁ ∈ A, ∀ x₂ ∈ A, |f x₁ - f x₂| ≤ k * ‖x₁ - x₂‖)
    {z : E} {c : ℝ} (hz : z ∈ A) (hc : Filter.Tendsto f (nhdsWithin z A) (nhds c)) :
    c = f z := by
  have hne : (nhdsWithin z A).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hz)
  have hcont : Filter.Tendsto f (nhdsWithin z A) (nhds (f z)) :=
    (continuousOn_of_lipschitzOn hk hlip z hz).tendsto
  exact tendsto_nhds_unique hc hcont

private lemma abs_sub_le_discontinuityJump_of_tendsto {f : E → ℝ} {A B : Set E}
    (hdisj : Disjoint A B) (hbdd : BddAbove (boundaryJumpSet f A B ∪ boundaryJumpSet f B A))
    {z : E} {c : ℝ} (hzA : z ∈ closure A) (hzB : z ∈ B)
    (hc : Filter.Tendsto f (nhdsWithin z A) (nhds c)) :
    |c - f z| ≤ discontinuityJump f A B := by
  have hz_not_intA : z ∉ interior A := fun hz_int ↦
    Set.disjoint_left.mp hdisj (interior_subset hz_int) hzB
  have hz_fr : z ∈ frontier A ∩ B := ⟨⟨hzA, hz_not_intA⟩, hzB⟩
  have hmem : |c - f z| ∈ boundaryJumpSet f A B ∪ boundaryJumpSet f B A :=
    Or.inl ⟨z, hz_fr, (hc.sub tendsto_const_nhds).abs⟩
  exact le_csSup hbdd hmem

private lemma image_mem_closure_of_mem_closure {γ : ℝ → E} (hγ : Continuous γ)
    {T : Set ℝ} {Ωj : Set E} {s : ℝ} (hs : s ∈ closure T) (hT : ∀ t ∈ T, γ t ∈ Ωj) :
    γ s ∈ closure Ωj := by
  have hsub : γ '' closure T ⊆ closure Ωj := by
    calc
      γ '' closure T ⊆ closure (γ '' T) := image_closure_subset_closure_image hγ
      _ ⊆ closure Ωj := closure_mono (Set.image_subset_iff.mpr hT)
  exact hsub ⟨s, hs, rfl⟩

private lemma exists_bdd_on_union_of_isBounded_lipschitz {m : ℕ} (hm : 1 ≤ m) {f : E → ℝ}
    {Ω : Set E} {Ωi : Fin m → Set E} {k : Fin m → ℝ}
    (hΩ : (⋃ i, Ωi i) = Ω) (hbdd : Bornology.IsBounded Ω)
    (hk : ∀ i, 0 ≤ k i)
    (hlip : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖) :
    ∃ M, ∀ x ∈ Ω, |f x| ≤ M := by
  have hpiece : ∀ i, ∃ M ≥ 0, ∀ x ∈ Ωi i, |f x| ≤ M := fun i ↦
    exists_abs_le_of_isBounded_lipschitz
      (hbdd.subset (hΩ ▸ Set.subset_iUnion Ωi i)) (hk i) (hlip i)
  choose Mi _ hMi using hpiece
  refine ⟨Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ Mi, fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hΩ.symm ▸ hx)
  exact (hMi i x hxi).trans (Finset.le_sup' Mi (Finset.mem_univ i))

end LipschitzHelpers

section PiecewiseLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma segment_norm_sub (x y : E) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    ‖((1 - s₁) • x + s₁ • y) - ((1 - s₂) • x + s₂ • y)‖ = (s₂ - s₁) * ‖x - y‖ := by
  have hsub : ((1 - s₁) • x + s₁ • y) - ((1 - s₂) • x + s₂ • y) = (s₂ - s₁) • (x - y) := by
    module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]

private lemma continuous_segment_map (x y : E) :
    Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma segment_exit_step {f : E → ℝ} {Ωj : Set E} {kj K₀ : ℝ}
    (hkj : 0 ≤ kj) (hlipj : ∀ u ∈ Ωj, ∀ v ∈ Ωj, |f u - f v| ≤ kj * ‖u - v‖)
    (hKj : kj ≤ K₀) (x y : E) {s t₀ cj : ℝ} (hs0 : 0 ≤ s) (ht₀_s : s ≤ t₀) (ht₀_1 : t₀ ≤ 1)
    (hγt₀ : (1 - t₀) • x + t₀ • y ∈ Ωj)
    (hγs_clos : (1 - s) • x + s • y ∈ closure Ωj)
    (hcj : Filter.Tendsto f (nhdsWithin ((1 - s) • x + s • y) Ωj) (nhds cj)) :
    ∃ s' ∈ Set.Icc (0 : ℝ) 1, ∃ c' : ℝ,
      t₀ ≤ s' ∧
      (1 - s') • x + s' • y ∈ closure Ωj ∧
      Filter.Tendsto f (nhdsWithin ((1 - s') • x + s' • y) Ωj) (nhds c') ∧
      |cj - c'| ≤ K₀ * ((s' - s) * ‖x - y‖) ∧
      ∀ t ∈ Set.Ioc s' 1, (1 - t) • x + t • y ∉ Ωj := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let Tj : Set ℝ := {t ∈ Set.Icc s 1 | γ t ∈ Ωj}
  have ht₀_Tj : t₀ ∈ Tj := ⟨⟨ht₀_s, ht₀_1⟩, hγt₀⟩
  have hTj_ne : Tj.Nonempty := ⟨t₀, ht₀_Tj⟩
  have hTj_bdd : BddAbove Tj := ⟨1, fun _ ht ↦ ht.1.2⟩
  let s' : ℝ := sSup Tj
  have ht₀_s' : t₀ ≤ s' := le_csSup hTj_bdd ht₀_Tj
  have hss' : s ≤ s' := ht₀_s.trans ht₀_s'
  have hs'1 : s' ≤ 1 := csSup_le hTj_ne fun _ ht ↦ ht.1.2
  have hγs'_clos : γ s' ∈ closure Ωj :=
    image_mem_closure_of_mem_closure (continuous_segment_map x y)
      (csSup_mem_closure hTj_ne hTj_bdd) fun _ ht ↦ ht.2
  obtain ⟨c', hc'⟩ := tendsto_lipschitzOn_closure hkj hlipj hγs'_clos
  have hseg : |cj - c'| ≤ K₀ * ((s' - s) * ‖x - y‖) := by
    have h1 := abs_sub_le_of_tendsto_closure_lipschitz hlipj hγs_clos hγs'_clos hcj hc'
    rw [segment_norm_sub x y hss'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hKj (by positivity))
  refine ⟨s', ⟨hs0.trans hss', hs'1⟩, c', ht₀_s', hγs'_clos, hc', hseg, fun t ht hmem ↦ ?_⟩
  have ht_Tj : t ∈ Tj := ⟨⟨hss'.trans ht.1.le, ht.2⟩, hmem⟩
  exact (le_csSup hTj_bdd ht_Tj).not_gt ht.1

private lemma piecewise_lipschitz_inductive_step {m : ℕ} {f : E → ℝ}
    {Ωi : Fin m → Set E} {k : Fin m → ℝ} {K₀ D₀ : ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (Ωi i) (Ωi j))
    (hk : ∀ i, 0 ≤ k i)
    (hlip : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖)
    (hbdd : ∀ i j, BddAbove (boundaryJumpSet f (Ωi i) (Ωi j) ∪ boundaryJumpSet f (Ωi j) (Ωi i)))
    (hK₀ : ∀ i, k i ≤ K₀) (hD₀_nonneg : 0 ≤ D₀)
    (hD₀ : ∀ i j, discontinuityJump f (Ωi i) (Ωi j) ≤ D₀)
    (x y : E) :
    ∀ (n : ℕ) (U : Finset (Fin m)), U.card = n →
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (i_prev : Fin m) (c : ℝ),
        i_prev ∉ U →
        (1 - s) • x + s • y ∈ closure (Ωi i_prev) →
        Filter.Tendsto f (nhdsWithin ((1 - s) • x + s • y) (Ωi i_prev)) (nhds c) →
        (∀ t ∈ Set.Icc s 1, (1 - t) • x + t • y ∈ Ωi i_prev ∨
          ∃ j ∈ U, (1 - t) • x + t • y ∈ Ωi j) →
        (∀ t ∈ Set.Ioc s 1, ∃ j ∈ U, (1 - t) • x + t • y ∈ Ωi j) →
        |c - f y| ≤ K₀ * ((1 - s) * ‖x - y‖) + (n : ℝ) * D₀ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := continuous_segment_map x y
  have hγ1 : γ 1 = y := by simp [γ]
  intro n
  induction n with
  | zero =>
    intro U hU s hs i_prev c _ _ htend hcov_cc hcov_oc
    obtain rfl := Finset.card_eq_zero.mp hU
    have hs1 : s = 1 := by
      by_contra hne
      obtain ⟨j, hj, -⟩ := hcov_oc 1 ⟨lt_of_le_of_ne hs.2 hne, le_rfl⟩
      exact Finset.notMem_empty j hj
    subst hs1
    have hy_mem : y ∈ Ωi i_prev := by
      rcases hcov_cc 1 ⟨le_rfl, le_rfl⟩ with h | ⟨j, hj, -⟩
      · simpa [hγ1] using h
      · exact False.elim (Finset.notMem_empty j hj)
    have hcy : c = f y :=
      eq_apply_of_mem_of_tendsto_lipschitz (hk i_prev) (hlip i_prev) hy_mem
        (by simpa [hγ1] using htend)
    simp [hcy]
  | succ n ih =>
    intro U hU s hs i_prev c hi_prev hclos htend hcov_cc hcov_oc
    by_cases hs1 : s = 1
    · subst hs1
      rcases hcov_cc 1 ⟨le_rfl, le_rfl⟩ with hy_prev | ⟨j, hjU, hy_j⟩
      · have hy_mem : y ∈ Ωi i_prev := by simpa [hγ1] using hy_prev
        have hcy : c = f y :=
          eq_apply_of_mem_of_tendsto_lipschitz (hk i_prev) (hlip i_prev) hy_mem
            (by simpa [hγ1] using htend)
        have hpos : 0 ≤ ((n + 1 : ℕ) : ℝ) * D₀ := by positivity
        simpa [hcy, γ] using hpos
      · have hij : i_prev ≠ j := fun h ↦ hi_prev (h ▸ hjU)
        have hy_mem : y ∈ Ωi j := by simpa [hγ1] using hy_j
        have hjump : |c - f y| ≤ D₀ :=
          (abs_sub_le_discontinuityJump_of_tendsto (hdisj hij) (hbdd i_prev j)
            (by simpa [hγ1] using hclos) hy_mem (by simpa [hγ1] using htend)).trans (hD₀ i_prev j)
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hle : D₀ ≤ ((n + 1 : ℕ) : ℝ) * D₀ := by
          simpa using mul_le_mul_of_nonneg_right h1 hD₀_nonneg
        simpa [γ] using hjump.trans hle
    · have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
      by_cases hmemU : ∃ j ∈ U, γ s ∈ Ωi j
      · obtain ⟨j, hjU, hγs_j⟩ := hmemU
        have hij : i_prev ≠ j := fun h ↦ hi_prev (h ▸ hjU)
        have hjump : |c - f (γ s)| ≤ D₀ :=
          (abs_sub_le_discontinuityJump_of_tendsto (hdisj hij) (hbdd i_prev j)
            hclos hγs_j htend).trans (hD₀ i_prev j)
        obtain ⟨s', hs'_Icc, c', hss', hγs'_clos, hc', hseg, hnot_mem⟩ :=
          segment_exit_step (hk j) (hlip j) (hK₀ j) x y hs.1 le_rfl hslt.le hγs_j
            (subset_closure hγs_j) (continuousOn_of_lipschitzOn (hk j) (hlip j) (γ s) hγs_j).tendsto
        let U' : Finset (Fin m) := U.erase j
        have hU'_card : U'.card = n := by rw [Finset.card_erase_of_mem hjU, hU]; rfl
        have hcov_cc' : ∀ t ∈ Set.Icc s' 1, γ t ∈ Ωi j ∨ ∃ r ∈ U', γ t ∈ Ωi r := by
          intro t ht
          by_cases hts : t = s
          · exact Or.inl (hts ▸ hγs_j)
          · obtain ⟨r, hrU, htr⟩ := hcov_oc t ⟨lt_of_le_of_ne (hss'.trans ht.1) (Ne.symm hts), ht.2⟩
            exact if hrj : r = j then Or.inl (hrj ▸ htr)
              else Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrj, hrU⟩, htr⟩
        have hcov_oc' : ∀ t ∈ Set.Ioc s' 1, ∃ r ∈ U', γ t ∈ Ωi r := by
          intro t ht
          obtain ⟨r, hrU, htr⟩ := hcov_oc t ⟨hss'.trans_lt ht.1, ht.2⟩
          exact ⟨r, Finset.mem_erase.mpr ⟨fun hrj ↦ hnot_mem t ht (hrj ▸ htr), hrU⟩, htr⟩
        have hih := ih U' hU'_card s' hs'_Icc j c' (Finset.notMem_erase j U) hγs'_clos hc'
          hcov_cc' hcov_oc'
        calc
          |c - f y| ≤ |c - f (γ s)| + (|f (γ s) - c'| + |c' - f y|) :=
            abs_sub_le_add_three c (f (γ s)) c' (f y)
          _ ≤ D₀ + (K₀ * ((s' - s) * ‖x - y‖) + (K₀ * ((1 - s') * ‖x - y‖) + (n : ℝ) * D₀)) :=
            add_le_add hjump (add_le_add hseg hih)
          _ = K₀ * ((1 - s) * ‖x - y‖) + ((n + 1 : ℕ) : ℝ) * D₀ := by push_cast; ring
      · have hγs_prev : γ s ∈ Ωi i_prev :=
          (hcov_cc s ⟨le_rfl, hslt.le⟩).resolve_right hmemU
        have hc_eq : c = f (γ s) :=
          eq_apply_of_mem_of_tendsto_lipschitz (hk i_prev) (hlip i_prev) hγs_prev htend
        have hs_mem_clos : s ∈ closure (⋃ j ∈ U, {t ∈ Set.Ioc s 1 | γ t ∈ Ωi j}) := by
          refine closure_mono (s := Set.Ioc s 1) (fun t ht ↦ ?_) ?_
          · obtain ⟨j, hjU, htj⟩ := hcov_oc t ht
            exact Set.mem_biUnion hjU ⟨ht, htj⟩
          · rw [closure_Ioc hslt.ne]; exact ⟨le_rfl, hslt.le⟩
        rw [Finset.closure_biUnion] at hs_mem_clos
        obtain ⟨j, hjU, hs_clos_j⟩ := Set.mem_iUnion₂.mp hs_mem_clos
        have hij : j ≠ i_prev := fun h ↦ hi_prev (h ▸ hjU)
        have hγs_clos_j : γ s ∈ closure (Ωi j) :=
          image_mem_closure_of_mem_closure hγ_cont hs_clos_j fun _ ht ↦ ht.2
        obtain ⟨cj, hcj⟩ := tendsto_lipschitzOn_closure (hk j) (hlip j) hγs_clos_j
        have hjump : |c - cj| ≤ D₀ := by
          rw [hc_eq, abs_sub_comm]
          exact (abs_sub_le_discontinuityJump_of_tendsto (hdisj hij) (hbdd j i_prev)
            hγs_clos_j hγs_prev hcj).trans (hD₀ j i_prev)
        have hS_ne : ({t ∈ Set.Ioc s 1 | γ t ∈ Ωi j}).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty.mp hempty, closure_empty] at hs_clos_j
          exact hs_clos_j
        obtain ⟨t₁, ht₁_Ioc, hγt₁_j⟩ := hS_ne
        obtain ⟨s', hs'_Icc, c', ht₁_s', hγs'_clos, hc', hseg, hnot_mem⟩ :=
          segment_exit_step (hk j) (hlip j) (hK₀ j) x y hs.1 ht₁_Ioc.1.le ht₁_Ioc.2 hγt₁_j
            hγs_clos_j hcj
        have hss'_lt : s < s' := ht₁_Ioc.1.trans_le ht₁_s'
        let U' : Finset (Fin m) := U.erase j
        have hU'_card : U'.card = n := by rw [Finset.card_erase_of_mem hjU, hU]; rfl
        have hcov_cc' : ∀ t ∈ Set.Icc s' 1, γ t ∈ Ωi j ∨ ∃ r ∈ U', γ t ∈ Ωi r := by
          intro t ht
          obtain ⟨r, hrU, htr⟩ := hcov_oc t ⟨hss'_lt.trans_le ht.1, ht.2⟩
          exact if hrj : r = j then Or.inl (hrj ▸ htr)
            else Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrj, hrU⟩, htr⟩
        have hcov_oc' : ∀ t ∈ Set.Ioc s' 1, ∃ r ∈ U', γ t ∈ Ωi r := by
          intro t ht
          obtain ⟨r, hrU, htr⟩ := hcov_oc t ⟨hss'_lt.trans ht.1, ht.2⟩
          exact ⟨r, Finset.mem_erase.mpr ⟨fun hrj ↦ hnot_mem t ht (hrj ▸ htr), hrU⟩, htr⟩
        have hih := ih U' hU'_card s' hs'_Icc j c' (Finset.notMem_erase j U) hγs'_clos hc'
          hcov_cc' hcov_oc'
        calc
          |c - f y| ≤ |c - cj| + (|cj - c'| + |c' - f y|) :=
            abs_sub_le_add_three c cj c' (f y)
          _ ≤ D₀ + (K₀ * ((s' - s) * ‖x - y‖) + (K₀ * ((1 - s') * ‖x - y‖) + (n : ℝ) * D₀)) :=
            add_le_add hjump (add_le_add hseg hih)
          _ = K₀ * ((1 - s) * ‖x - y‖) + ((n + 1 : ℕ) : ℝ) * D₀ := by push_cast; ring

/-- Sharp global modulus of continuity on a convex domain $\Omega = \bigcup_{i=1}^m \Omega_i$
partitioned into $m \ge 1$ pairwise disjoint subsets on each of which $f$ is $k_i$-Lipschitz and
globally bounded on $\Omega$: with $K_0 = \max_i k_i$ and $D_0 = \max_{i, j} D(\Omega_i, \Omega_j)$,
$f$ admits the global modulus $\omega(\delta) = K_0 \delta + (m - 1) D_0$. -/
theorem hasGlobalModulusOn_piecewise_lipschitz_of_bdd {m : ℕ} (hm : 1 ≤ m) {f : E → ℝ}
    {Ω : Set E} {Ωi : Fin m → Set E} {k : Fin m → ℝ}
    (hconv : Convex ℝ Ω) (hΩ : (⋃ i, Ωi i) = Ω)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ωi i) (Ωi j))
    (hf_bdd : ∃ M, ∀ x ∈ Ω, |f x| ≤ M)
    (hk : ∀ i, 0 ≤ k i)
    (hlip : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖) :
    let K₀ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ k
    let D₀ := Finset.univ.sup' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
      (fun p : Fin m × Fin m ↦ discontinuityJump f (Ωi p.1) (Ωi p.2))
    HasGlobalModulusOn f Ω (fun δ ↦ K₀ * δ + ((m - 1 : ℕ) : ℝ) * D₀) := by
  intro K₀ D₀
  have i0 : Fin m := ⟨0, hm⟩
  have hK₀_le : ∀ i, k i ≤ K₀ := fun i ↦ Finset.le_sup' k (Finset.mem_univ i)
  have hK₀_nonneg : 0 ≤ K₀ := (hk i0).trans (hK₀_le i0)
  have hD₀_le : ∀ i j, discontinuityJump f (Ωi i) (Ωi j) ≤ D₀ := fun i j ↦
    Finset.le_sup' (fun p : Fin m × Fin m ↦ discontinuityJump f (Ωi p.1) (Ωi p.2))
      (Finset.mem_univ (i, j))
  have hD₀_nonneg : 0 ≤ D₀ := (discontinuityJump_nonneg f (Ωi i0) (Ωi i0)).trans (hD₀_le i0 i0)
  obtain ⟨M, hM⟩ := hf_bdd
  have hbdd_jump : ∀ i j,
      BddAbove (boundaryJumpSet f (Ωi i) (Ωi j) ∪ boundaryJumpSet f (Ωi j) (Ωi i)) := by
    intro i j
    refine bddAbove_boundaryJumpSet_union ⟨M, ?_⟩
    rintro z (hz | hz)
    · exact hM z (hΩ ▸ Set.mem_iUnion.mpr ⟨i, hz⟩)
    · exact hM z (hΩ ▸ Set.mem_iUnion.mpr ⟨j, hz⟩)
  refine ⟨fun δ hδ ↦ by positivity, fun δ _ x hx y hy hxy ↦ ?_⟩
  obtain ⟨i_start, hx_start⟩ := Set.mem_iUnion.mp (hΩ.symm ▸ hx)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hx0_mem : γ 0 ∈ Ωi i_start := by simpa [hγ0] using hx_start
  obtain ⟨s₀, hs₀_Icc, c₀, _, hγs₀_clos, hc₀, hseg0, hnot_mem0⟩ :=
    segment_exit_step (hk i_start) (hlip i_start) (hK₀_le i_start) x y le_rfl le_rfl zero_le_one
      hx0_mem (subset_closure hx0_mem)
      (continuousOn_of_lipschitzOn (hk i_start) (hlip i_start) (γ 0) hx0_mem).tendsto
  let U₀ : Finset (Fin m) := Finset.univ.erase i_start
  have hU₀_card : U₀.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i_start), Finset.card_univ, Fintype.card_fin]
  have hcov_cc : ∀ t ∈ Set.Icc s₀ 1, γ t ∈ Ωi i_start ∨ ∃ j ∈ U₀, γ t ∈ Ωi j := by
    intro t ht
    obtain ⟨j, htj⟩ := Set.mem_iUnion.mp (hΩ.symm ▸ hγ_mem t ⟨hs₀_Icc.1.trans ht.1, ht.2⟩)
    exact if hji : j = i_start then Or.inl (hji ▸ htj)
      else Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, htj⟩
  have hcov_oc : ∀ t ∈ Set.Ioc s₀ 1, ∃ j ∈ U₀, γ t ∈ Ωi j := by
    intro t ht
    obtain ⟨j, htj⟩ := Set.mem_iUnion.mp (hΩ.symm ▸ hγ_mem t ⟨hs₀_Icc.1.trans ht.1.le, ht.2⟩)
    exact ⟨j, Finset.mem_erase.mpr ⟨fun hji ↦ hnot_mem0 t ht (hji ▸ htj), Finset.mem_univ j⟩, htj⟩
  have hrem := piecewise_lipschitz_inductive_step hdisj hk hlip hbdd_jump hK₀_le hD₀_nonneg hD₀_le
    x y (m - 1) U₀ hU₀_card s₀ hs₀_Icc i_start c₀ (Finset.notMem_erase i_start _)
    hγs₀_clos hc₀ hcov_cc hcov_oc
  have hseg0' : |f x - c₀| ≤ K₀ * (s₀ * ‖x - y‖) := by simpa [hγ0] using hseg0
  calc
    |f x - f y| = |(f x - c₀) + (c₀ - f y)| := by ring_nf
    _ ≤ |f x - c₀| + |c₀ - f y| := abs_add_le _ _
    _ ≤ K₀ * (s₀ * ‖x - y‖) + (K₀ * ((1 - s₀) * ‖x - y‖) + ((m - 1 : ℕ) : ℝ) * D₀) :=
      add_le_add hseg0' hrem
    _ = K₀ * ‖x - y‖ + ((m - 1 : ℕ) : ℝ) * D₀ := by ring
    _ ≤ K₀ * δ + ((m - 1 : ℕ) : ℝ) * D₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hxy hK₀_nonneg) le_rfl

/-- Sharp global modulus of continuity on a bounded convex domain
$\Omega = \bigcup_{i=1}^m \Omega_i$ partitioned into $m \ge 1$ pairwise disjoint subsets on each
of which $f$ is $k_i$-Lipschitz: with $K_0 = \max_i k_i$ and
$D_0 = \max_{i, j} D(\Omega_i, \Omega_j)$, $f$ admits the global modulus
$\omega(\delta) = K_0 \delta + (m - 1) D_0$. -/
theorem hasGlobalModulusOn_piecewise_lipschitz {m : ℕ} (hm : 1 ≤ m) {f : E → ℝ}
    {Ω : Set E} {Ωi : Fin m → Set E} {k : Fin m → ℝ}
    (hconv : Convex ℝ Ω) (hΩ : (⋃ i, Ωi i) = Ω)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ωi i) (Ωi j))
    (hbdd : Bornology.IsBounded Ω)
    (hk : ∀ i, 0 ≤ k i)
    (hlip : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖) :
    let K₀ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ k
    let D₀ := Finset.univ.sup' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
      (fun p : Fin m × Fin m ↦ discontinuityJump f (Ωi p.1) (Ωi p.2))
    HasGlobalModulusOn f Ω (fun δ ↦ K₀ * δ + ((m - 1 : ℕ) : ℝ) * D₀) :=
  hasGlobalModulusOn_piecewise_lipschitz_of_bdd hm hconv hΩ hdisj
    (exists_bdd_on_union_of_isBounded_lipschitz hm hΩ hbdd hk hlip) hk hlip

/-- Coarse linear-in-$m$ global modulus of continuity $\omega(\delta) = (m K_0) \delta + m D_0$
for a piecewise-Lipschitz function on a bounded convex domain partitioned into $m \ge 1$ pairwise
disjoint subdomains. -/
theorem hasGlobalModulusOn_piecewise_lipschitz_mul {m : ℕ} (hm : 1 ≤ m) {f : E → ℝ}
    {Ω : Set E} {Ωi : Fin m → Set E} {k : Fin m → ℝ}
    (hconv : Convex ℝ Ω) (hΩ : (⋃ i, Ωi i) = Ω)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ωi i) (Ωi j))
    (hbdd : Bornology.IsBounded Ω)
    (hk : ∀ i, 0 ≤ k i)
    (hlip : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖) :
    let K₀ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ k
    let D₀ := Finset.univ.sup' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
      (fun p : Fin m × Fin m ↦ discontinuityJump f (Ωi p.1) (Ωi p.2))
    HasGlobalModulusOn f Ω (fun δ ↦ ((m : ℝ) * K₀) * δ + (m : ℝ) * D₀) := by
  intro K₀ D₀
  have hsharp := hasGlobalModulusOn_piecewise_lipschitz hm hconv hΩ hdisj hbdd hk hlip
  dsimp only at hsharp
  have i0 : Fin m := ⟨0, hm⟩
  have hK₀ : 0 ≤ K₀ := (hk i0).trans (Finset.le_sup' k (Finset.mem_univ i0))
  have hD₀ : 0 ≤ D₀ :=
    (discontinuityJump_nonneg f (Ωi i0) (Ωi i0)).trans
      (Finset.le_sup' (fun p : Fin m × Fin m ↦ discontinuityJump f (Ωi p.1) (Ωi p.2))
        (Finset.mem_univ (i0, i0)))
  refine hsharp.mono fun δ hδ ↦ ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have h1 : K₀ * δ ≤ ((m : ℝ) * K₀) * δ := by
    have : 1 * K₀ ≤ (m : ℝ) * K₀ := mul_le_mul_of_nonneg_right hm1 hK₀
    simpa using mul_le_mul_of_nonneg_right this hδ.le
  have h2 : ((m - 1 : ℕ) : ℝ) * D₀ ≤ (m : ℝ) * D₀ :=
    mul_le_mul_of_nonneg_right hm_sub hD₀
  exact add_le_add h1 h2

/-- Sharp two-subdomain piecewise-Lipschitz global modulus
$\omega(\delta) = \max(k_1, k_2)\,\delta + D(\Omega_1, \Omega_2)$ on a convex domain
$\Omega = \Omega_1 \cup \Omega_2$ when $f$ is bounded on $\Omega$. -/
theorem hasGlobalModulusOn_piecewise_lipschitz_two_of_bdd {f : E → ℝ} {Ω Ω₁ Ω₂ : Set E}
    {k₁ k₂ : ℝ} (hconv : Convex ℝ Ω) (hΩ : Ω = Ω₁ ∪ Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hf_bdd : ∃ M, ∀ x ∈ Ω, |f x| ≤ M) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hlip₁ : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, |f x - f y| ≤ k₁ * ‖x - y‖)
    (hlip₂ : ∀ x ∈ Ω₂, ∀ y ∈ Ω₂, |f x - f y| ≤ k₂ * ‖x - y‖) :
    HasGlobalModulusOn f Ω (fun δ ↦ max k₁ k₂ * δ + discontinuityJump f Ω₁ Ω₂) := by
  let Ωi : Fin 2 → Set E := fun i ↦ if i = 0 then Ω₁ else Ω₂
  let k : Fin 2 → ℝ := fun i ↦ if i = 0 then k₁ else k₂
  have hΩi : (⋃ i, Ωi i) = Ω := by
    ext x
    simp [Ωi, Fin.exists_fin_two, hΩ]
  have hdisj_i : Pairwise fun i j ↦ Disjoint (Ωi i) (Ωi j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hij rfl)
  have hk_i : ∀ i, 0 ≤ k i := by
    intro i
    fin_cases i <;> simp [k, hk₁, hk₂]
  have hlip_i : ∀ i, ∀ x ∈ Ωi i, ∀ y ∈ Ωi i, |f x - f y| ≤ k i * ‖x - y‖ := by
    intro i
    fin_cases i
    · exact hlip₁
    · exact hlip₂
  have hgen := hasGlobalModulusOn_piecewise_lipschitz_of_bdd (by decide : 1 ≤ 2) hconv hΩi hdisj_i
    hf_bdd hk_i hlip_i
  dsimp only at hgen
  refine hgen.mono fun δ hδ ↦ ?_
  have hK_le : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ k ≤ max k₁ k₂ := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left k₁ k₂
    · exact le_max_right k₁ k₂
  have hD_le : Finset.univ.sup' ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), Finset.mem_univ _⟩
      (fun p : Fin 2 × Fin 2 ↦ discontinuityJump f (Ωi p.1) (Ωi p.2)) ≤
      discontinuityJump f Ω₁ Ω₂ := by
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change discontinuityJump f Ω₁ Ω₁ ≤ discontinuityJump f Ω₁ Ω₂
      rw [discontinuityJump_self_of_lipschitz hk₁ hlip₁]
      exact discontinuityJump_nonneg f Ω₁ Ω₂
    · exact le_rfl
    · change discontinuityJump f Ω₂ Ω₁ ≤ discontinuityJump f Ω₁ Ω₂
      rw [discontinuityJump_comm]
    · change discontinuityJump f Ω₂ Ω₂ ≤ discontinuityJump f Ω₁ Ω₂
      rw [discontinuityJump_self_of_lipschitz hk₂ hlip₂]
      exact discontinuityJump_nonneg f Ω₁ Ω₂
  have h1 : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ k * δ ≤ max k₁ k₂ * δ :=
    mul_le_mul_of_nonneg_right hK_le hδ.le
  simpa using add_le_add h1 hD_le

/-- Sharp two-subdomain piecewise-Lipschitz global modulus
$\omega(\delta) = \max(k_1, k_2)\,\delta + D(\Omega_1, \Omega_2)$ on a bounded convex domain
$\Omega = \Omega_1 \cup \Omega_2$. -/
theorem hasGlobalModulusOn_piecewise_lipschitz_two {f : E → ℝ} {Ω Ω₁ Ω₂ : Set E}
    {k₁ k₂ : ℝ} (hconv : Convex ℝ Ω) (hΩ : Ω = Ω₁ ∪ Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hbdd : Bornology.IsBounded Ω) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hlip₁ : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, |f x - f y| ≤ k₁ * ‖x - y‖)
    (hlip₂ : ∀ x ∈ Ω₂, ∀ y ∈ Ω₂, |f x - f y| ≤ k₂ * ‖x - y‖) :
    HasGlobalModulusOn f Ω (fun δ ↦ max k₁ k₂ * δ + discontinuityJump f Ω₁ Ω₂) := by
  obtain ⟨M₁, -, hM₁⟩ := exists_abs_le_of_isBounded_lipschitz
    (hbdd.subset (hΩ ▸ Set.subset_union_left)) hk₁ hlip₁
  obtain ⟨M₂, -, hM₂⟩ := exists_abs_le_of_isBounded_lipschitz
    (hbdd.subset (hΩ ▸ Set.subset_union_right)) hk₂ hlip₂
  refine hasGlobalModulusOn_piecewise_lipschitz_two_of_bdd hconv hΩ hdisj ⟨max M₁ M₂, ?_⟩
    hk₁ hk₂ hlip₁ hlip₂
  intro x hx
  rw [hΩ] at hx
  rcases hx with hx₁ | hx₂
  · exact (hM₁ x hx₁).trans (le_max_left _ _)
  · exact (hM₂ x hx₂).trans (le_max_right _ _)

/-- Additive two-subdomain piecewise-Lipschitz global modulus
$\omega(\delta) = (k_1 + k_2)\,\delta + D(\Omega_1, \Omega_2)$ on a bounded convex domain
$\Omega = \Omega_1 \cup \Omega_2$. -/
theorem hasGlobalModulusOn_piecewise_lipschitz_two_add {f : E → ℝ} {Ω Ω₁ Ω₂ : Set E}
    {k₁ k₂ : ℝ} (hconv : Convex ℝ Ω) (hΩ : Ω = Ω₁ ∪ Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hbdd : Bornology.IsBounded Ω) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hlip₁ : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, |f x - f y| ≤ k₁ * ‖x - y‖)
    (hlip₂ : ∀ x ∈ Ω₂, ∀ y ∈ Ω₂, |f x - f y| ≤ k₂ * ‖x - y‖) :
    HasGlobalModulusOn f Ω (fun δ ↦ (k₁ + k₂) * δ + discontinuityJump f Ω₁ Ω₂) := by
  refine (hasGlobalModulusOn_piecewise_lipschitz_two hconv hΩ hdisj hbdd hk₁ hk₂ hlip₁ hlip₂).mono
    fun δ hδ ↦ ?_
  have hmax : max k₁ k₂ ≤ k₁ + k₂ := max_le (by linarith) (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_right hmax hδ.le) le_rfl

end PiecewiseLipschitz

/-! ### Section 4: Concrete Step-Function and Non-Convex Sharpness Witnesses -/

section Witnesses

/-- Unit jump step function on $\mathbb{R}$ jumping from $0$ on $(-\infty, 1/2]$ to $1$ on
$(1/2, \infty)$. -/
noncomputable def unitStepHalf (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0 else 1

lemma unitStepHalf_def (x : ℝ) :
    unitStepHalf x = if x ≤ 1 / 2 then 0 else 1 := by rfl

lemma unitStepHalf_of_le {x : ℝ} (hx : x ≤ 1 / 2) :
    unitStepHalf x = 0 := by
  rw [unitStepHalf_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

lemma unitStepHalf_of_gt {x : ℝ} (hx : 1 / 2 < x) :
    unitStepHalf x = 1 := by
  rw [unitStepHalf_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le_of_gt hx)

/-- On $[0, 1] = [0, 1/2] \cup (1/2, 1]$, the discontinuity jump of `unitStepHalf` equals $1$. -/
theorem discontinuityJump_unitStepHalf :
    discontinuityJump unitStepHalf (Set.Icc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) = 1 := by
  have hfr₁ : frontier (Set.Icc (0 : ℝ) (1 / 2)) ∩ Set.Ioc (1 / 2 : ℝ) 1 = ∅ := by
    rw [frontier_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioc,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, h1, _⟩ <;> norm_num at h1
  have hfr₂ : frontier (Set.Ioc (1 / 2 : ℝ) 1) ∩ Set.Icc (0 : ℝ) (1 / 2) = {1 / 2} := by
    rw [frontier_Ioc (by norm_num : (1 / 2 : ℝ) < 1)]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro ⟨rfl | rfl, _, hhalf⟩
      · rfl
      · norm_num at hhalf
    · rintro rfl
      exact ⟨Or.inl rfl, by norm_num, le_rfl⟩
  have hJ₁ : boundaryJumpSet unitStepHalf (Set.Icc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) =
      ∅ := by
    ext l
    simp only [mem_boundaryJumpSet_iff, hfr₁, Set.mem_empty_iff_false, false_and, exists_false]
  have hJ₂ : boundaryJumpSet unitStepHalf (Set.Ioc (1 / 2 : ℝ) 1) (Set.Icc (0 : ℝ) (1 / 2)) =
      {1} := by
    ext l
    simp only [mem_boundaryJumpSet_iff, hfr₂, Set.mem_singleton_iff, exists_eq_left]
    have hne : (nhdsWithin (1 / 2 : ℝ) (Set.Ioc (1 / 2 : ℝ) 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      exact ⟨le_rfl, by norm_num⟩
    have hev : (fun x ↦ |unitStepHalf x - unitStepHalf (1 / 2)|) =ᶠ[
        nhdsWithin (1 / 2 : ℝ) (Set.Ioc (1 / 2 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
      refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      dsimp only
      rw [unitStepHalf_of_gt hx.1, unitStepHalf_of_le le_rfl]
      norm_num
    have htend1 : Filter.Tendsto (fun x ↦ |unitStepHalf x - unitStepHalf (1 / 2)|)
        (nhdsWithin (1 / 2 : ℝ) (Set.Ioc (1 / 2 : ℝ) 1)) (nhds 1) :=
      tendsto_const_nhds.congr' hev.symm
    exact ⟨fun hl ↦ tendsto_nhds_unique hl htend1, fun hl ↦ hl ▸ htend1⟩
  rw [discontinuityJump_def, hJ₁, hJ₂, Set.empty_union, csSup_singleton]

/-- On $[0, 1]$, `unitStepHalf` admits the constant global modulus $\omega(\delta) = 1$. -/
theorem hasGlobalModulusOn_unitStepHalf :
    HasGlobalModulusOn unitStepHalf (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases le_or_gt x (1 / 2) with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hx1⟩
    · rintro (⟨hx0, hxh⟩ | ⟨hxh, hx1⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.2, hx₂.1]
  have h := hasGlobalModulusOn_piecewise_lipschitz_two (f := unitStepHalf)
    (convex_Icc (0 : ℝ) 1) hunion hdisj (Metric.isBounded_Icc 0 1) le_rfl le_rfl
    (fun x hx y hy ↦ by simp [unitStepHalf_of_le hx.2, unitStepHalf_of_le hy.2])
    (fun x hx y hy ↦ by simp [unitStepHalf_of_gt hx.1, unitStepHalf_of_gt hy.1])
  rw [discontinuityJump_unitStepHalf] at h
  simpa using h

/-- `unitStepHalf` on $[0, 1]$ does not admit the zero global modulus $\omega(\delta) = 0$. -/
theorem not_hasGlobalModulusOn_unitStepHalf_zero :
    ¬ HasGlobalModulusOn unitStepHalf (Set.Icc (0 : ℝ) 1) (fun _ ↦ 0) := by
  intro h
  have hbound := h.bound (by norm_num : (0 : ℝ) < 1)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (by norm_num : ‖(1 / 2 : ℝ) - 1‖ ≤ 1)
  rw [unitStepHalf_of_le le_rfl, unitStepHalf_of_gt (by norm_num : (1 / 2 : ℝ) < 1)] at hbound
  norm_num at hbound

/-- Step function on the disconnected two-component domain $[0, 1] \cup [2, 3]$ taking value $0$
on $(-\infty, 1]$ and $5$ on $(1, \infty)$. -/
noncomputable def twoComponentStep (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else 5

lemma twoComponentStep_def (x : ℝ) :
    twoComponentStep x = if x ≤ 1 then 0 else 5 := by rfl

@[simp, grind =]
lemma twoComponentStep_of_le {x : ℝ} (hx : x ≤ 1) :
    twoComponentStep x = 0 := by simp [twoComponentStep_def, hx]

@[simp, grind =]
lemma twoComponentStep_of_gt {x : ℝ} (hx : 1 < x) :
    twoComponentStep x = 5 := by simp [twoComponentStep_def, not_le_of_gt hx]

/-- On the separated components $\Omega_1 = [0, 1]$ and $\Omega_2 = [2, 3]$, the boundary
discontinuity jump $D(\Omega_1, \Omega_2)$ of `twoComponentStep` vanishes. -/
theorem discontinuityJump_twoComponentStep :
    discontinuityJump twoComponentStep (Set.Icc (0 : ℝ) 1) (Set.Icc (2 : ℝ) 3) = 0 := by
  refine discontinuityJump_eq_zero_of_disjoint_frontier twoComponentStep ?_ ?_
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.2, hx₂.1]
  · rw [frontier_Icc (by norm_num : (0 : ℝ) ≤ 1), frontier_Icc (by norm_num : (2 : ℝ) ≤ 3)]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, h | h⟩ <;> norm_num at h

/-- `twoComponentStep` is $0$-Lipschitz on $\Omega_1 = [0, 1]$. -/
theorem lipschitz_twoComponentStep_left :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |twoComponentStep x - twoComponentStep y| ≤ 0 * ‖x - y‖ := by
  intro x hx y hy
  simp [twoComponentStep_of_le hx.2, twoComponentStep_of_le hy.2]

/-- `twoComponentStep` is $0$-Lipschitz on $\Omega_2 = [2, 3]$. -/
theorem lipschitz_twoComponentStep_right :
    ∀ x ∈ Set.Icc (2 : ℝ) 3, ∀ y ∈ Set.Icc (2 : ℝ) 3,
      |twoComponentStep x - twoComponentStep y| ≤ 0 * ‖x - y‖ := by
  intro x hx y hy
  have hx1 : 1 < x := by linarith [hx.1]
  have hy1 : 1 < y := by linarith [hy.1]
  simp [twoComponentStep_of_gt hx1, twoComponentStep_of_gt hy1]

/-- The two-component union $[0, 1] \cup [2, 3]$ is not convex in $\mathbb{R}$. -/
theorem not_convex_twoComponentDomain :
    ¬ Convex ℝ (Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3) := by
  intro hconv
  have hmid := hconv (Or.inl ⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1 ∪ Set.Icc 2 3)
    (Or.inr ⟨le_rfl, by norm_num⟩ : (2 : ℝ) ∈ Set.Icc 0 1 ∪ Set.Icc 2 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rcases hmid with ⟨_, h1⟩ | ⟨h2, _⟩
  · norm_num at h1
  · norm_num at h2

/-- Convexity-sharpness witness: on the non-convex bounded domain $\Omega = [0, 1] \cup [2, 3]$,
`twoComponentStep` is $0$-Lipschitz on both $\Omega_1 = [0, 1]$ and $\Omega_2 = [2, 3]$ and
satisfies $D(\Omega_1, \Omega_2) = 0$, yet fails to admit the modulus $\omega(\delta) = 0$. -/
theorem not_hasGlobalModulusOn_twoComponentStep_zero :
    ¬ HasGlobalModulusOn twoComponentStep (Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3)
      (fun _ ↦ 0) := by
  intro h
  have hbound := h.bound (by norm_num : (0 : ℝ) < 1)
    (Or.inl ⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1 ∪ Set.Icc 2 3)
    (Or.inr ⟨le_rfl, by norm_num⟩ : (2 : ℝ) ∈ Set.Icc 0 1 ∪ Set.Icc 2 3)
    (by norm_num : ‖(1 : ℝ) - 2‖ ≤ 1)
  rw [twoComponentStep_of_le le_rfl, twoComponentStep_of_gt (by norm_num : (1 : ℝ) < 2)] at hbound
  norm_num at hbound

end Witnesses

end PaperLib.NumericalAnalysis
