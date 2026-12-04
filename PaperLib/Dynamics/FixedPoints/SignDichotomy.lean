module

public import PaperLib.Dynamics.FixedPoints.OrientedMap
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Instances.Sign

/-!
# Topological Component Sign Dichotomy

This module formalizes the topological component sign dichotomy for continuous functions into
linearly ordered topological spaces on preconnected and connected complements of their zero loci,
bridges global sign constancy and exclusive sign dichotomy to `Dynamics.OrientedMap` orientation
functions outside `Dynamics.OrientedMap.orientZeroLocus`, proves volume-density sign cancellation in
strict ordered rings and constancy of continuous $\{-1, 1\}$-valued functions on open real
intervals, and provides concrete non-vacuity and non-tautology witnesses on $\mathbb{R}$ via
`Dynamics.OrientedMap.foldMap`.

## Main declarations

- `Dynamics.IsGloballyNonnegOn`, `Dynamics.IsGloballyNonposOn`: global non-negativity and
  non-positivity predicates on subsets $A \subseteq X$.
- `Dynamics.sign_eq_on_diff_zeroLocus_of_isPreconnected`,
  `Dynamics.isGloballyNonnegOn_or_nonpos_of_isPreconnected_diff`,
  `Dynamics.xor_nonneg_nonpos_of_isConnected_diff_zeroLocus`: constancy of `SignType.sign` on
  preconnected complements of zero loci and exclusive component sign dichotomy on connected
  complements.
- `Dynamics.OrientedMap.sign_orientFun_eq_on_diff_orientZeroLocus`,
  `Dynamics.OrientedMap.xor_nonneg_nonpos_orientFun_of_isConnected_diff`: specialization to the
  character orientation function and orientation zero locus of an `OrientedMap`.
- `Dynamics.sign_mul_density_eq_sign`, `Dynamics.isConst_of_continuousOn_Ioo`: sign cancellation
  against a non-vanishing ambient volume density and constancy of continuous $\{-1, 1\}$-valued
  functions on open real intervals.
-/

@[expose] public section

namespace Dynamics

section ComponentSignDichotomy

variable {X R : Type*}

/-- A function $\Phi : X \to R$ is globally non-negative on a subset $A \subseteq X$ if
$0 \le \Phi(x)$ for all $x \in A$. -/
def IsGloballyNonnegOn [Zero R] [LE R] (Φ : X → R) (A : Set X) : Prop :=
  ∀ x ∈ A, 0 ≤ Φ x

/-- Definitional equality for `Dynamics.IsGloballyNonnegOn`. -/
theorem isGloballyNonnegOn_def [Zero R] [LE R] (Φ : X → R) (A : Set X) :
    IsGloballyNonnegOn Φ A = ∀ x ∈ A, 0 ≤ Φ x :=
  rfl

/-- Characterization of `Dynamics.IsGloballyNonnegOn` as pointwise non-negativity on $A$. -/
@[simp, grind =]
theorem isGloballyNonnegOn_iff [Zero R] [LE R] (Φ : X → R) (A : Set X) :
    IsGloballyNonnegOn Φ A ↔ ∀ x ∈ A, 0 ≤ Φ x :=
  Iff.rfl

/-- A function $\Phi : X \to R$ is globally non-positive on a subset $A \subseteq X$ if
$\Phi(x) \le 0$ for all $x \in A$. -/
def IsGloballyNonposOn [Zero R] [LE R] (Φ : X → R) (A : Set X) : Prop :=
  ∀ x ∈ A, Φ x ≤ 0

/-- Definitional equality for `Dynamics.IsGloballyNonposOn`. -/
theorem isGloballyNonposOn_def [Zero R] [LE R] (Φ : X → R) (A : Set X) :
    IsGloballyNonposOn Φ A = ∀ x ∈ A, Φ x ≤ 0 :=
  rfl

/-- Characterization of `Dynamics.IsGloballyNonposOn` as pointwise non-positivity on $A$. -/
@[simp, grind =]
theorem isGloballyNonposOn_iff [Zero R] [LE R] (Φ : X → R) (A : Set X) :
    IsGloballyNonposOn Φ A ↔ ∀ x ∈ A, Φ x ≤ 0 :=
  Iff.rfl

/-- If $A \setminus \{x \in X \mid \Phi(x) = 0\}$ is connected, then $\Phi$ is not identically zero
on $A$. -/
theorem exists_ne_zero_of_isConnected_diff_zeroLocus [TopologicalSpace X] [Zero R]
    {Φ : X → R} {A : Set X} (hconn : IsConnected (A \ {x : X | Φ x = 0})) :
    ∃ x ∈ A, Φ x ≠ 0 := by
  rcases hconn.nonempty with ⟨x, hxA, hxZ⟩
  exact ⟨x, hxA, hxZ⟩

/-- If $A \setminus \{x \in X \mid \Phi(x) = 0\}$ is connected, then $\Phi$ cannot be simultaneously
globally non-negative and globally non-positive on $A$. -/
theorem not_isGloballyNonnegOn_and_nonpos_of_isConnected_diff
    [TopologicalSpace X] [Zero R] [PartialOrder R] {Φ : X → R} {A : Set X}
    (hconn : IsConnected (A \ {x : X | Φ x = 0})) :
    ¬ (IsGloballyNonnegOn Φ A ∧ IsGloballyNonposOn Φ A) := by
  rintro ⟨hnonneg, hnonpos⟩
  rcases exists_ne_zero_of_isConnected_diff_zeroLocus hconn with ⟨x, hxA, hxne⟩
  exact hxne (le_antisymm (hnonpos x hxA) (hnonneg x hxA))

/-- If $\Phi : X \to R$ into a linearly ordered topological space is continuous on $A$ and
$A \setminus \{x \mid \Phi(x) = 0\}$ is preconnected, then `SignType.sign (Φ x)` is constant on
$A \setminus \{x \mid \Phi(x) = 0\}$. -/
theorem sign_eq_on_diff_zeroLocus_of_isPreconnected
    [TopologicalSpace X] [TopologicalSpace R] [LinearOrder R] [OrderTopology R] [Zero R]
    {Φ : X → R} {A : Set X} (hcont : ContinuousOn Φ A)
    (hpre : IsPreconnected (A \ {x : X | Φ x = 0}))
    {x y : X} (hx : x ∈ A \ {z : X | Φ z = 0}) (hy : y ∈ A \ {z : X | Φ z = 0}) :
    SignType.sign (Φ x) = SignType.sign (Φ y) := by
  have hsc : ContinuousOn (fun z ↦ SignType.sign (Φ z)) (A \ {z : X | Φ z = 0}) := fun z hz ↦
    (continuousAt_sign_of_ne_zero hz.2).comp_continuousWithinAt
      ((hcont z hz.1).mono Set.sdiff_subset)
  exact (hpre.image _ hsc).subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)

/-- If $\Phi : X \to R$ is continuous on $A$ and $A \setminus \{x \mid \Phi(x) = 0\}$ is
preconnected, then $\Phi$ cannot take both strictly positive and strictly negative values on $A$. -/
theorem not_pos_and_neg_of_isPreconnected_diff
    [TopologicalSpace X] [TopologicalSpace R] [LinearOrder R] [OrderTopology R] [Zero R]
    {Φ : X → R} {A : Set X} (hcont : ContinuousOn Φ A)
    (hpre : IsPreconnected (A \ {x : X | Φ x = 0}))
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hpos : 0 < Φ x) (hneg : Φ y < 0) :
    False := by
  have hs := sign_eq_on_diff_zeroLocus_of_isPreconnected hcont hpre
    ⟨hx, ne_of_gt hpos⟩ ⟨hy, ne_of_lt hneg⟩
  rw [sign_pos hpos, sign_neg hneg] at hs
  exact absurd hs (by decide)

/-- If $\Phi : X \to R$ is continuous on $A$ and $A \setminus \{x \mid \Phi(x) = 0\}$ is
preconnected, then $\Phi$ is either globally non-negative on $A$ or globally non-positive on $A$. -/
theorem isGloballyNonnegOn_or_nonpos_of_isPreconnected_diff
    [TopologicalSpace X] [TopologicalSpace R] [LinearOrder R] [OrderTopology R] [Zero R]
    {Φ : X → R} {A : Set X} (hcont : ContinuousOn Φ A)
    (hpre : IsPreconnected (A \ {x : X | Φ x = 0})) :
    IsGloballyNonnegOn Φ A ∨ IsGloballyNonposOn Φ A := by
  by_cases h : ∃ x ∈ A, 0 < Φ x
  · rcases h with ⟨x, hxA, hxpos⟩
    refine Or.inl fun y hyA ↦ ?_
    by_contra hlt
    push Not at hlt
    exact not_pos_and_neg_of_isPreconnected_diff hcont hpre hxA hyA hxpos hlt
  · push Not at h
    exact Or.inr h

/-- Component sign dichotomy: if $\Phi : X \to R$ is continuous on $A$ and
$A \setminus \{x \mid \Phi(x) = 0\}$ is connected, then exclusively either $\Phi \ge 0$ on all of
$A$ or $\Phi \le 0$ on all of $A$. -/
theorem xor_nonneg_nonpos_of_isConnected_diff_zeroLocus
    [TopologicalSpace X] [TopologicalSpace R] [LinearOrder R] [OrderTopology R] [Zero R]
    {Φ : X → R} {A : Set X} (hcont : ContinuousOn Φ A)
    (hconn : IsConnected (A \ {x : X | Φ x = 0})) :
    Xor (IsGloballyNonnegOn Φ A) (IsGloballyNonposOn Φ A) := by
  have hnot := not_isGloballyNonnegOn_and_nonpos_of_isConnected_diff hconn
  rcases isGloballyNonnegOn_or_nonpos_of_isPreconnected_diff hcont hconn.isPreconnected with h | h
  · exact Or.inl ⟨h, fun h' ↦ hnot ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' ↦ hnot ⟨h', h⟩⟩

/-- Multiplying a non-vanishing ambient volume density $\omega_0 : X \to R$ in a strict ordered ring
by $\Phi$ yields a density $\Phi \cdot \omega_0$ whose sign relative to $\omega_0$ equals
`SignType.sign (Φ x)` everywhere on $X$. -/
theorem sign_mul_density_eq_sign [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (Φ ω₀ : X → R) {x : X} (hω : ω₀ x ≠ 0) :
    SignType.sign (Φ x * ω₀ x) * SignType.sign (ω₀ x) = SignType.sign (Φ x) := by
  rw [sign_mul, mul_assoc, SignType.mul_self_of_ne_zero (sign_ne_zero.mpr hω), mul_one]

/-- On any open interval $(a, b) \subseteq \mathbb{R}$, every continuous function
$\varepsilon : \mathbb{R} \to \mathbb{R}$ taking values in $\{-1, 1\}$ on $(a, b)$ is constant on
$(a, b)$. -/
theorem isConst_of_continuousOn_Ioo {a b : ℝ}
    {ε : ℝ → ℝ} (hcont : ContinuousOn ε (Set.Ioo a b))
    (hval : ∀ θ ∈ Set.Ioo a b, ε θ = 1 ∨ ε θ = -1)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ioo a b) (hθ₂ : θ₂ ∈ Set.Ioo a b) :
    ε θ₁ = ε θ₂ := by
  have hnz : ε θ₁ ≠ 0 := by rcases hval θ₁ hθ₁ with h | h <;> simp [h]
  have hs := sign_eq_on_diff_zeroLocus_of_isPreconnected hcont
    (by
      have heq : Set.Ioo a b \ {θ : ℝ | ε θ = 0} = Set.Ioo a b := by
        ext θ
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro hθ h0
        rcases hval θ hθ with h | h <;> linarith
      rw [heq]
      exact isPreconnected_Ioo)
    ⟨hθ₁, hnz⟩
    ⟨hθ₂, by rcases hval θ₂ hθ₂ with h | h <;> simp [h]⟩
  rcases hval θ₁ hθ₁ with h1 | h1 <;> rcases hval θ₂ hθ₂ with h2 | h2
  · exact h1.trans h2.symm
  · rw [h1, h2, sign_one, sign_neg (by norm_num)] at hs
    exact absurd hs (by decide)
  · rw [h1, h2, sign_neg (by norm_num), sign_one] at hs
    exact absurd hs (by decide)
  · exact h1.trans h2.symm

end ComponentSignDichotomy

namespace OrientedMap

/-- For an oriented map $M : X \to Y$ on a topological space $X$, if `M.orientFun` is continuous on
$A$ and $A \setminus M.\mathrm{orientZeroLocus}$ is preconnected, then
`SignType.sign (M.orientFun x)` is constant on $A \setminus M.\mathrm{orientZeroLocus}$. -/
theorem sign_orientFun_eq_on_diff_orientZeroLocus {X Y : Type*} [TopologicalSpace X]
    (M : OrientedMap X Y) {A : Set X} (hcont : ContinuousOn M.orientFun A)
    (hpre : IsPreconnected (A \ M.orientZeroLocus))
    {x y : X} (hx : x ∈ A \ M.orientZeroLocus) (hy : y ∈ A \ M.orientZeroLocus) :
    SignType.sign (M.orientFun x) = SignType.sign (M.orientFun y) := by
  rw [M.orientZeroLocus_def] at hpre hx hy
  exact sign_eq_on_diff_zeroLocus_of_isPreconnected hcont hpre hx hy

/-- Exclusive sign dichotomy for `M.orientFun` on subsets $A \subseteq X$ such that
$A \setminus M.\mathrm{orientZeroLocus}$ is connected and `M.orientFun` is continuous on $A$. -/
theorem xor_nonneg_nonpos_orientFun_of_isConnected_diff {X Y : Type*} [TopologicalSpace X]
    (M : OrientedMap X Y) {A : Set X} (hcont : ContinuousOn M.orientFun A)
    (hconn : IsConnected (A \ M.orientZeroLocus)) :
    Xor (IsGloballyNonnegOn M.orientFun A) (IsGloballyNonposOn M.orientFun A) := by
  rw [M.orientZeroLocus_def] at hconn
  exact xor_nonneg_nonpos_of_isConnected_diff_zeroLocus hcont hconn

/-- On $[1, \infty)$, the orientation function $\Phi(x) = x - 1$ of `OrientedMap.foldMap` is
globally non-negative. -/
theorem isGloballyNonnegOn_foldMap_orientFun_Ici :
    IsGloballyNonnegOn foldMap.orientFun (Set.Ici 1) := by
  intro x hx
  rw [foldMap_orientFun]
  exact sub_nonneg.mpr hx

/-- On $\mathbb{R}$, the orientation function $\Phi(x) = x - 1$ of `OrientedMap.foldMap` is not
globally non-negative. -/
theorem not_isGloballyNonnegOn_foldMap_orientFun_univ :
    ¬ IsGloballyNonnegOn foldMap.orientFun Set.univ := by
  intro h
  have h0 : (0 : ℝ) ≤ foldMap.orientFun 0 := h 0 (Set.mem_univ 0)
  rw [foldMap_orientFun] at h0
  norm_num at h0

/-- On $(-\infty, 1]$, the orientation function $\Phi(x) = x - 1$ of `OrientedMap.foldMap` is
globally non-positive. -/
theorem isGloballyNonposOn_foldMap_orientFun_Iic :
    IsGloballyNonposOn foldMap.orientFun (Set.Iic 1) := by
  intro x hx
  rw [foldMap_orientFun]
  exact sub_nonpos.mpr hx

/-- On $\mathbb{R}$, the orientation function $\Phi(x) = x - 1$ of `OrientedMap.foldMap` is not
globally non-positive. -/
theorem not_isGloballyNonposOn_foldMap_orientFun_univ :
    ¬ IsGloballyNonposOn foldMap.orientFun Set.univ := by
  intro h
  have h2 : foldMap.orientFun 2 ≤ 0 := h 2 (Set.mem_univ 2)
  rw [foldMap_orientFun] at h2
  norm_num at h2

end OrientedMap

section SignDichotomyWitnesses

/-- Positive non-vacuity witness for `IsGloballyNonnegOn` on $\mathbb{R}$ with a non-vanishing point
in the domain subset. -/
theorem exists_isGloballyNonnegOn :
    ∃ (Φ : ℝ → ℝ) (A : Set ℝ), (∃ x ∈ A, Φ x ≠ 0) ∧ IsGloballyNonnegOn Φ A := by
  refine ⟨OrientedMap.foldMap.orientFun, Set.Ici 1, ⟨2, one_le_two, ?_⟩,
    OrientedMap.isGloballyNonnegOn_foldMap_orientFun_Ici⟩
  rw [OrientedMap.foldMap_orientFun]
  norm_num

/-- Negative non-tautology witness for `IsGloballyNonnegOn` on $\mathbb{R}$. -/
theorem exists_not_isGloballyNonnegOn :
    ∃ (Φ : ℝ → ℝ) (A : Set ℝ), ¬ IsGloballyNonnegOn Φ A :=
  ⟨OrientedMap.foldMap.orientFun, Set.univ,
    OrientedMap.not_isGloballyNonnegOn_foldMap_orientFun_univ⟩

/-- Positive non-vacuity witness for `IsGloballyNonposOn` on $\mathbb{R}$ with a non-vanishing point
in the domain subset. -/
theorem exists_isGloballyNonposOn :
    ∃ (Φ : ℝ → ℝ) (A : Set ℝ), (∃ x ∈ A, Φ x ≠ 0) ∧ IsGloballyNonposOn Φ A := by
  refine ⟨OrientedMap.foldMap.orientFun, Set.Iic 1, ⟨0, zero_le_one, ?_⟩,
    OrientedMap.isGloballyNonposOn_foldMap_orientFun_Iic⟩
  rw [OrientedMap.foldMap_orientFun]
  norm_num

/-- Negative non-tautology witness for `IsGloballyNonposOn` on $\mathbb{R}$. -/
theorem exists_not_isGloballyNonposOn :
    ∃ (Φ : ℝ → ℝ) (A : Set ℝ), ¬ IsGloballyNonposOn Φ A :=
  ⟨OrientedMap.foldMap.orientFun, Set.univ,
    OrientedMap.not_isGloballyNonposOn_foldMap_orientFun_univ⟩

end SignDichotomyWitnesses

end Dynamics
