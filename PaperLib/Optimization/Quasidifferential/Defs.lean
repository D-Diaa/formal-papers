module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Quasidifferentials, Weak-* Compactness, Optimality, and Steepest Descent

Foundational quasidifferential calculus in real normed, Banach, and inner product spaces under
standard Lean axioms:

1. **Right-hand directional derivatives**: `HasRightDirDeriv` and `rightDirDeriv`, uniqueness,
   Fréchet-derivative specialization, linearity rules, positive homogeneity in the direction, and
   nonnegativity at local minimizers.
2. **Weak-* compactness and support functionals**: `IsWeakStarCompact` in `StrongDual ℝ E`, weak-*
   compactness and attainment of directional suprema and infima, weak-* and norm closedness,
   uniform norm boundedness on Banach spaces via Banach–Steinhaus, and closure under singletons,
   negation, addition, and finite unions.
3. **Quasidifferentiability definitions and Hilbert equivalence**: `HasQuasidiffAt`,
   `HasInnerQuasidiffAt`, `HasUnifQuasidiffAt`, `HasAbsUnifQuasidiffOn`, and the canonical
   homeomorphism `weakSpaceHomeomorphWeakDual` yielding
   `hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt`.
4. **Uniformity, Demyanov–Dolgopolik optimality, and Hilbert steepest descent**: uniform
   quasidifferentiability from local Lipschitz continuity, the necessary and sufficient inclusion
   `-K_p ⊆ K_m` via Hahn–Banach separation in `WeakDual ℝ E`, strict descent direction
   construction in arbitrary Hilbert spaces when `-W ⊈ V`, and finite-dimensional max-min steepest
   descent attainment.
5. **Non-vacuity witnesses**: explicit quasidifferentials on `ℝ` (`|·|` and `-|·|`), in
   `EuclideanSpace ℝ (Fin 2)` (`|x₀| - |x₁|`), and an absolutely uniformly quasidifferentiable
   family on `[0, 1]`.

## Main declarations

- `VariationalAnalysis.HasRightDirDeriv`, `VariationalAnalysis.rightDirDeriv`,
  `HasFDerivAt.hasRightDirDeriv`, `VariationalAnalysis.HasRightDirDeriv.smul_dir`,
  `VariationalAnalysis.HasRightDirDeriv.nonneg_of_isLocalMin`.
- `VariationalAnalysis.IsWeakStarCompact`, `VariationalAnalysis.IsWeakStarCompact.isClosed`,
  `VariationalAnalysis.IsWeakStarCompact.isBounded`,
  `VariationalAnalysis.IsWeakStarCompact.exists_mem_eval_eq_sSup`,
  `VariationalAnalysis.IsWeakStarCompact.exists_mem_eval_eq_sInf`.
- `VariationalAnalysis.HasQuasidiffAt`, `VariationalAnalysis.HasInnerQuasidiffAt`,
  `VariationalAnalysis.weakSpaceHomeomorphWeakDual`,
  `VariationalAnalysis.hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt`,
  `VariationalAnalysis.HasUnifQuasidiffAt`, `VariationalAnalysis.HasAbsUnifQuasidiffOn`.
- `VariationalAnalysis.HasQuasidiffAt.hasUnifQuasidiffAt_of_bounded`,
  `VariationalAnalysis.HasQuasidiffAt.hasUnifQuasidiffAt_of_lipschitzOn`,
  `VariationalAnalysis.HasQuasidiffAt.neg_superdiff_subset_subdiff_of_isLocalMin`,
  `VariationalAnalysis.HasQuasidiffAt.rightDirDeriv_nonneg_of_neg_superdiff_subset`,
  `VariationalAnalysis.HasInnerQuasidiffAt.rightDirDeriv_descent_le`,
  `VariationalAnalysis.HasInnerQuasidiffAt.exists_strictDescent_of_not_neg_subset`,
  `VariationalAnalysis.HasInnerQuasidiffAt.exists_maxMin_descent`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Right-Hand Directional Derivatives -/

section RightDirDeriv

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `φ : E → ℝ` has right-hand directional derivative `d` at `x` in
direction `g`, meaning `(φ (x + α • g) - φ x) / α → d` as `α → 0⁺`. -/
def HasRightDirDeriv (φ : E → ℝ) (x g : E) (d : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) (𝓝[>] 0) (𝓝 d)

/-- The right-hand directional derivative of `φ : E → ℝ` at `x` in direction `g`. -/
noncomputable def rightDirDeriv (φ : E → ℝ) (x g : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α)

/-- Definitional unfolding of `VariationalAnalysis.HasRightDirDeriv`. -/
theorem hasRightDirDeriv_def (φ : E → ℝ) (x g : E) (d : ℝ) :
    HasRightDirDeriv φ x g d =
      Tendsto (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) (𝓝[>] 0) (𝓝 d) := rfl

/-- Logical characterization of `VariationalAnalysis.HasRightDirDeriv`. -/
@[simp, grind =] theorem hasRightDirDeriv_iff {φ : E → ℝ} {x g : E} {d : ℝ} :
    HasRightDirDeriv φ x g d ↔
      Tendsto (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) (𝓝[>] 0) (𝓝 d) := Iff.rfl

/-- Definitional unfolding of `VariationalAnalysis.rightDirDeriv`. -/
theorem rightDirDeriv_def (φ : E → ℝ) (x g : E) :
    rightDirDeriv φ x g = limUnder (𝓝[>] (0 : ℝ)) (fun α : ℝ ↦ (φ (x + α • g) - φ x) / α) := rfl

/-- Uniqueness of the right-hand directional derivative. -/
theorem HasRightDirDeriv.unique {φ : E → ℝ} {x g : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDeriv φ x g d₁) (h₂ : HasRightDirDeriv φ x g d₂) : d₁ = d₂ :=
  tendsto_nhds_unique (hasRightDirDeriv_iff.1 h₁) (hasRightDirDeriv_iff.1 h₂)

/-- A `HasRightDirDeriv` witness determines the value of `rightDirDeriv`. -/
theorem HasRightDirDeriv.rightDirDeriv_eq {φ : E → ℝ} {x g : E} {d : ℝ}
    (h : HasRightDirDeriv φ x g d) : rightDirDeriv φ x g = d :=
  (hasRightDirDeriv_iff.1 h).limUnder_eq

/-- A Fréchet derivative `L` at `x` yields right-hand directional derivative `L g` in every
direction `g`. -/
theorem _root_.HasFDerivAt.hasRightDirDeriv {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt φ L x) (g : E) : HasRightDirDeriv φ x g (L g) := by
  rw [hasRightDirDeriv_iff, Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun α : ℝ ↦ x + α • g) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun α : ℝ ↦ x + α • g) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  set δ : ℝ := ε / (‖g‖ + 1)
  have hδ : 0 < δ := by positivity
  have ho := (hf.isLittleO.comp_tendsto htend).bound hδ
  filter_upwards [ho, self_mem_nhdsWithin] with α hα (hα_pos : 0 < α)
  rw [Real.dist_eq]
  have hnorm : ‖φ (x + α • g) - φ x - L (α • g)‖ ≤ δ * (α * ‖g‖) := by
    simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le] using hα
  rw [L.map_smul, smul_eq_mul, Real.norm_eq_abs] at hnorm
  have hquot : (φ (x + α • g) - φ x) / α - L g = (φ (x + α • g) - φ x - α * L g) / α := by
    field_simp [hα_pos.ne']
  rw [hquot, abs_div, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]
  calc |φ (x + α • g) - φ x - α * L g| ≤ δ * (α * ‖g‖) := hnorm
    _ = α * (δ * ‖g‖) := by ring
    _ < α * ε := by
      refine mul_lt_mul_of_pos_left ?_ hα_pos
      have hden : 0 < ‖g‖ + 1 := by positivity
      calc δ * ‖g‖ = (ε * ‖g‖) / (‖g‖ + 1) := by dsimp [δ]; ring
        _ < (ε * (‖g‖ + 1)) / (‖g‖ + 1) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (lt_add_one _) hε) hden
        _ = ε := mul_div_cancel_right₀ ε hden.ne'
    _ = ε * α := mul_comm α ε

/-- Under `HasFDerivAt φ L x`, `rightDirDeriv φ x g = L g`. -/
theorem _root_.HasFDerivAt.rightDirDeriv_eq {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt φ L x) (g : E) : rightDirDeriv φ x g = L g :=
  (hf.hasRightDirDeriv g).rightDirDeriv_eq

/-- Additivity of right-hand directional derivatives. -/
theorem HasRightDirDeriv.add {φ₁ φ₂ : E → ℝ} {x g : E} {d₁ d₂ : ℝ}
    (h₁ : HasRightDirDeriv φ₁ x g d₁) (h₂ : HasRightDirDeriv φ₂ x g d₂) :
    HasRightDirDeriv (φ₁ + φ₂) x g (d₁ + d₂) := by
  refine (Filter.Tendsto.add (hasRightDirDeriv_iff.1 h₁) (hasRightDirDeriv_iff.1 h₂)).congr
    fun α ↦ ?_
  simp [Pi.add_apply, add_sub_add_comm, add_div]

/-- Constant scalar multiplication of functions preserves right-hand directional derivatives. -/
theorem HasRightDirDeriv.const_mul {φ : E → ℝ} {x g : E} {d : ℝ}
    (h : HasRightDirDeriv φ x g d) (c : ℝ) :
    HasRightDirDeriv (fun y ↦ c * φ y) x g (c * d) := by
  refine (Filter.Tendsto.const_mul c (hasRightDirDeriv_iff.1 h)).congr fun α ↦ ?_
  ring

/-- Negation of functions negates right-hand directional derivatives. -/
theorem HasRightDirDeriv.neg {φ : E → ℝ} {x g : E} {d : ℝ}
    (h : HasRightDirDeriv φ x g d) : HasRightDirDeriv (-φ) x g (-d) := by
  refine (Filter.Tendsto.neg (hasRightDirDeriv_iff.1 h)).congr fun α ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- The right-hand directional derivative in the zero direction is always `0`. -/
theorem hasRightDirDeriv_zero_dir (φ : E → ℝ) (x : E) : HasRightDirDeriv φ x 0 0 := by
  refine tendsto_const_nhds.congr fun α ↦ ?_
  simp

/-- The value of `rightDirDeriv` in the zero direction is `0`. -/
@[simp] theorem rightDirDeriv_zero_dir (φ : E → ℝ) (x : E) : rightDirDeriv φ x 0 = 0 :=
  (hasRightDirDeriv_zero_dir φ x).rightDirDeriv_eq

/-- Every constant function has zero right-hand directional derivative. -/
theorem hasRightDirDeriv_const (c : ℝ) (x g : E) : HasRightDirDeriv (fun _ ↦ c) x g 0 := by
  refine tendsto_const_nhds.congr fun α ↦ ?_
  simp

/-- `rightDirDeriv` of a constant function is `0`. -/
@[simp] theorem rightDirDeriv_const (c : ℝ) (x g : E) : rightDirDeriv (fun _ ↦ c) x g = 0 :=
  (hasRightDirDeriv_const c x g).rightDirDeriv_eq

/-- Positive homogeneity of `HasRightDirDeriv` in the direction `g` for `0 < c`. -/
theorem HasRightDirDeriv.smul_dir {φ : E → ℝ} {x g : E} {d c : ℝ}
    (h : HasRightDirDeriv φ x g d) (hc : 0 < c) :
    HasRightDirDeriv φ x (c • g) (c * d) := by
  have hmul : Tendsto (fun α : ℝ ↦ α * c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const c
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      exact mul_pos hα hc
  refine (Filter.Tendsto.const_mul c ((hasRightDirDeriv_iff.1 h).comp hmul)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  dsimp [Function.comp_apply]
  rw [smul_smul]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0, hα.ne']

/-- Nonnegative homogeneity of `HasRightDirDeriv` in the direction `g`. -/
theorem HasRightDirDeriv.smul_dir_nonneg {φ : E → ℝ} {x g : E} {d c : ℝ}
    (h : HasRightDirDeriv φ x g d) (hc : 0 ≤ c) :
    HasRightDirDeriv φ x (c • g) (c * d) := by
  rcases hc.eq_or_lt with rfl | hpos
  · rw [zero_smul, zero_mul]
    exact hasRightDirDeriv_zero_dir φ x
  · exact h.smul_dir hpos

/-- At a local minimizer `x`, every right-hand directional derivative is nonnegative. -/
theorem HasRightDirDeriv.nonneg_of_isLocalMin {φ : E → ℝ} {x g : E} {d : ℝ}
    (hmin : IsLocalMin φ x) (h : HasRightDirDeriv φ x g d) : 0 ≤ d := by
  have htend : Tendsto (fun α : ℝ ↦ x + α • g) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun α : ℝ ↦ x + α • g) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 ≤ (φ (x + α • g) - φ x) / α := by
    filter_upwards [htend.eventually hmin, self_mem_nhdsWithin] with α hα hα_pos
    exact div_nonneg (sub_nonneg.2 hα) (le_of_lt hα_pos)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hasRightDirDeriv_iff.1 h) hev

/-- At a local minimizer `x`, if `HasRightDirDeriv φ x g d` holds then `0 ≤ rightDirDeriv φ x g`. -/
theorem HasRightDirDeriv.rightDirDeriv_nonneg_of_isLocalMin {φ : E → ℝ} {x g : E} {d : ℝ}
    (hmin : IsLocalMin φ x) (h : HasRightDirDeriv φ x g d) : 0 ≤ rightDirDeriv φ x g := by
  rw [h.rightDirDeriv_eq]
  exact h.nonneg_of_isLocalMin hmin

end RightDirDeriv

/-! ### Weak-* Compactness and Support Functionals -/

section WeakStarCompact

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weak-* compactness of a set `K ⊆ StrongDual ℝ E`, defined as compactness of its image
under `StrongDual.toWeakDual` in `WeakDual ℝ E`. -/
def IsWeakStarCompact (K : Set (StrongDual ℝ E)) : Prop :=
  IsCompact (StrongDual.toWeakDual '' K)

/-- Definitional unfolding of `VariationalAnalysis.IsWeakStarCompact`. -/
theorem isWeakStarCompact_def (K : Set (StrongDual ℝ E)) :
    IsWeakStarCompact K = IsCompact (StrongDual.toWeakDual '' K) := rfl

/-- Logical characterization of `VariationalAnalysis.IsWeakStarCompact`. -/
@[simp, grind =] theorem isWeakStarCompact_iff {K : Set (StrongDual ℝ E)} :
    IsWeakStarCompact K ↔ IsCompact (StrongDual.toWeakDual '' K) := Iff.rfl

/-- Preimage characterization of `VariationalAnalysis.IsWeakStarCompact` via
`WeakDual.toStrongDual`. -/
theorem isWeakStarCompact_iff_preimage {K : Set (StrongDual ℝ E)} :
    IsWeakStarCompact K ↔ IsCompact ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' K) := by
  have heq : StrongDual.toWeakDual '' K = (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' K := by
    ext ξ
    exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ hv, fun hξ ↦ ⟨WeakDual.toStrongDual ξ, hξ, rfl⟩⟩
  rw [isWeakStarCompact_iff, heq]

/-- Evaluation at any `g : E` maps a weak-* compact set to a compact subset of `ℝ`. -/
theorem IsWeakStarCompact.image_eval_isCompact {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) (g : E) :
    IsCompact ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  have heq : (fun v : StrongDual ℝ E ↦ v g) '' K =
      (fun ξ : WeakDual ℝ E ↦ ξ g) '' (StrongDual.toWeakDual '' K) := by
    ext r; simp [Set.mem_image]
  rw [heq]
  exact hK.image (WeakDual.eval_continuous g)

/-- Evaluation at any `g : E` is bounded above on a weak-* compact set. -/
theorem IsWeakStarCompact.bddAbove_eval {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) (g : E) :
    BddAbove ((fun v : StrongDual ℝ E ↦ v g) '' K) :=
  (hK.image_eval_isCompact g).bddAbove

/-- Evaluation at any `g : E` is bounded below on a weak-* compact set. -/
theorem IsWeakStarCompact.bddBelow_eval {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) (g : E) :
    BddBelow ((fun v : StrongDual ℝ E ↦ v g) '' K) :=
  (hK.image_eval_isCompact g).bddBelow

/-- On a nonempty weak-* compact set `K`, every directional evaluation attains its supremum. -/
theorem IsWeakStarCompact.exists_mem_eval_eq_sSup {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) (hKne : K.Nonempty) (g : E) :
    ∃ v ∈ K, v g = sSup ((fun u : StrongDual ℝ E ↦ u g) '' K) :=
  (hK.image_eval_isCompact g).isClosed.csSup_mem (hKne.image _) (hK.bddAbove_eval g)

/-- On a nonempty weak-* compact set `K`, every directional evaluation attains its infimum. -/
theorem IsWeakStarCompact.exists_mem_eval_eq_sInf {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) (hKne : K.Nonempty) (g : E) :
    ∃ w ∈ K, w g = sInf ((fun u : StrongDual ℝ E ↦ u g) '' K) :=
  (hK.image_eval_isCompact g).isClosed.csInf_mem (hKne.image _) (hK.bddBelow_eval g)

/-- The weak-* image of a weak-* compact set is closed in `WeakDual ℝ E`. -/
theorem IsWeakStarCompact.isClosed_toWeakDual {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) : IsClosed (StrongDual.toWeakDual '' K) :=
  IsCompact.isClosed hK

/-- Every weak-* compact subset of `StrongDual ℝ E` is norm-closed in `StrongDual ℝ E`. -/
theorem IsWeakStarCompact.isClosed {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) : IsClosed K := by
  have heq : StrongDual.toWeakDual ⁻¹' (StrongDual.toWeakDual '' K) = K := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, StrongDual.toWeakDual_inj, exists_eq_right]
  rw [← heq]
  exact hK.isClosed_toWeakDual.preimage NormedSpace.Dual.toWeakDual_continuous

/-- In a Banach space, every weak-* compact subset of `StrongDual ℝ E` is operator-norm bounded
by the Banach–Steinhaus uniform boundedness principle. -/
theorem IsWeakStarCompact.isBounded [CompleteSpace E] {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) : Bornology.IsBounded K := by
  have hpt : ∀ x : E, ∃ C : ℝ, ∀ i : K, ‖(i : StrongDual ℝ E) x‖ ≤ C := fun x ↦ by
    obtain ⟨C, hC⟩ := (hK.image_eval_isCompact x).isBounded.exists_norm_le
    exact ⟨C, fun i ↦ hC ((i : StrongDual ℝ E) x) ⟨i.1, i.2, rfl⟩⟩
  obtain ⟨C', hC'⟩ :=
    @banach_steinhaus E ℝ ℝ ℝ _ _ _ _ _ _ (RingHom.id ℝ) _ K _ (fun i ↦ i.1) hpt
  refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).2 ⟨C', fun v hv ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hC' ⟨v, hv⟩

/-- The empty set is weak-* compact. -/
theorem isWeakStarCompact_empty : IsWeakStarCompact (∅ : Set (StrongDual ℝ E)) := by simp

/-- Every singleton in `StrongDual ℝ E` is weak-* compact. -/
theorem isWeakStarCompact_singleton (v : StrongDual ℝ E) :
    IsWeakStarCompact ({v} : Set (StrongDual ℝ E)) := by simp

/-- Negation preserves weak-* compactness. -/
theorem IsWeakStarCompact.neg {K : Set (StrongDual ℝ E)}
    (hK : IsWeakStarCompact K) : IsWeakStarCompact (-K) := by
  have heq : StrongDual.toWeakDual '' (-K) = -(StrongDual.toWeakDual '' K) := by
    ext ξ
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨-v, hv, DFunLike.ext _ _ fun y ↦ by simp⟩
    · rintro ⟨v, hv, hη⟩
      refine ⟨-v, by simpa using hv, ?_⟩
      calc StrongDual.toWeakDual (-v) = -StrongDual.toWeakDual v := map_neg _ v
        _ = -(-ξ) := by rw [hη]
        _ = ξ := neg_neg ξ
  rw [isWeakStarCompact_iff, heq]
  exact IsCompact.neg hK

/-- Minkowski addition preserves weak-* compactness. -/
theorem IsWeakStarCompact.add {K₁ K₂ : Set (StrongDual ℝ E)}
    (h₁ : IsWeakStarCompact K₁) (h₂ : IsWeakStarCompact K₂) :
    IsWeakStarCompact (K₁ + K₂) := by
  have heq : StrongDual.toWeakDual '' (K₁ + K₂) =
      (StrongDual.toWeakDual '' K₁) + (StrongDual.toWeakDual '' K₂) := by
    ext ξ
    simp only [Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨v, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨StrongDual.toWeakDual v₁, ⟨v₁, hv₁, rfl⟩, StrongDual.toWeakDual v₂, ⟨v₂, hv₂, rfl⟩,
        (StrongDual.toWeakDual.map_add v₁ v₂).symm⟩
    · rintro ⟨η₁, ⟨v₁, hv₁, rfl⟩, η₂, ⟨v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨v₁ + v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, map_add _ _ _⟩
  rw [isWeakStarCompact_iff, heq]
  exact IsCompact.add h₁ h₂

/-- Binary union preserves weak-* compactness. -/
theorem IsWeakStarCompact.union {K₁ K₂ : Set (StrongDual ℝ E)}
    (h₁ : IsWeakStarCompact K₁) (h₂ : IsWeakStarCompact K₂) :
    IsWeakStarCompact (K₁ ∪ K₂) := by
  rw [isWeakStarCompact_iff, Set.image_union]
  exact IsCompact.union h₁ h₂

end WeakStarCompact

/-! ### Quasidifferentiability Definitions and Hilbert Equivalence -/

section QuasidiffDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quasidifferentiability of `φ : E → ℝ` at `x` with quasidifferential `[K_m, K_p]` in
`StrongDual ℝ E`. -/
def HasQuasidiffAt (φ : E → ℝ) (x : E) (K_m K_p : Set (StrongDual ℝ E)) : Prop :=
  K_m.Nonempty ∧ Convex ℝ K_m ∧ IsWeakStarCompact K_m ∧
    K_p.Nonempty ∧ Convex ℝ K_p ∧ IsWeakStarCompact K_p ∧
    ∀ g : E, HasRightDirDeriv φ x g
      (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) +
        sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p))

/-- Definitional unfolding of `VariationalAnalysis.HasQuasidiffAt`. -/
theorem hasQuasidiffAt_def (φ : E → ℝ) (x : E) (K_m K_p : Set (StrongDual ℝ E)) :
    HasQuasidiffAt φ x K_m K_p =
      (K_m.Nonempty ∧ Convex ℝ K_m ∧ IsWeakStarCompact K_m ∧
        K_p.Nonempty ∧ Convex ℝ K_p ∧ IsWeakStarCompact K_p ∧
        ∀ g : E, HasRightDirDeriv φ x g
          (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) +
            sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p))) := rfl

/-- Logical characterization of `VariationalAnalysis.HasQuasidiffAt`. -/
@[simp, grind =] theorem hasQuasidiffAt_iff {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)} :
    HasQuasidiffAt φ x K_m K_p ↔
      K_m.Nonempty ∧ Convex ℝ K_m ∧ IsWeakStarCompact K_m ∧
        K_p.Nonempty ∧ Convex ℝ K_p ∧ IsWeakStarCompact K_p ∧
        ∀ g : E, HasRightDirDeriv φ x g
          (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) +
            sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p)) := Iff.rfl

/-- The subdifferential component `K_m` of a quasidifferential is nonempty. -/
theorem HasQuasidiffAt.subdiff_nonempty {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasQuasidiffAt φ x K_m K_p) : K_m.Nonempty := h.1

/-- The subdifferential component `K_m` of a quasidifferential is convex. -/
theorem HasQuasidiffAt.subdiff_convex {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasQuasidiffAt φ x K_m K_p) : Convex ℝ K_m := h.2.1

/-- The subdifferential component `K_m` of a quasidifferential is weak-* compact. -/
theorem HasQuasidiffAt.subdiff_isWeakStarCompact {φ : E → ℝ} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} (h : HasQuasidiffAt φ x K_m K_p) :
    IsWeakStarCompact K_m := h.2.2.1

/-- The superdifferential component `K_p` of a quasidifferential is nonempty. -/
theorem HasQuasidiffAt.superdiff_nonempty {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasQuasidiffAt φ x K_m K_p) : K_p.Nonempty := h.2.2.2.1

/-- The superdifferential component `K_p` of a quasidifferential is convex. -/
theorem HasQuasidiffAt.superdiff_convex {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasQuasidiffAt φ x K_m K_p) : Convex ℝ K_p := h.2.2.2.2.1

/-- The superdifferential component `K_p` of a quasidifferential is weak-* compact. -/
theorem HasQuasidiffAt.superdiff_isWeakStarCompact {φ : E → ℝ} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} (h : HasQuasidiffAt φ x K_m K_p) :
    IsWeakStarCompact K_p := h.2.2.2.2.2.1

/-- Directional derivative representation of `HasQuasidiffAt`. -/
theorem HasQuasidiffAt.hasRightDirDeriv {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasQuasidiffAt φ x K_m K_p) (g : E) :
    HasRightDirDeriv φ x g
      (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) +
        sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p)) := h.2.2.2.2.2.2 g

/-- Formula for `rightDirDeriv` under `HasQuasidiffAt`. -/
theorem HasQuasidiffAt.rightDirDeriv_eq {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasQuasidiffAt φ x K_m K_p) (g : E) :
    rightDirDeriv φ x g =
      sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) +
        sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p) :=
  (h.hasRightDirDeriv g).rightDirDeriv_eq

/-- Uniform quasidifferentiability of `φ : E → ℝ` at `x` with quasidifferential `[K_m, K_p]`. -/
def HasUnifQuasidiffAt (φ : E → ℝ) (x : E) (K_m K_p : Set (StrongDual ℝ E)) : Prop :=
  HasQuasidiffAt φ x K_m K_p ∧
    ∀ g : E, ∀ ε > 0, ∃ δ > 0, ∃ α₀ > 0,
      ∀ g' ∈ Metric.ball g δ, ∀ α ∈ Set.Ioo 0 α₀,
        |((φ (x + α • g') - φ x) / α) -
          (sSup ((fun v : StrongDual ℝ E ↦ v g') '' K_m) +
            sInf ((fun w : StrongDual ℝ E ↦ w g') '' K_p))| < ε

/-- Definitional unfolding of `VariationalAnalysis.HasUnifQuasidiffAt`. -/
theorem hasUnifQuasidiffAt_def (φ : E → ℝ) (x : E) (K_m K_p : Set (StrongDual ℝ E)) :
    HasUnifQuasidiffAt φ x K_m K_p =
      (HasQuasidiffAt φ x K_m K_p ∧
        ∀ g : E, ∀ ε > 0, ∃ δ > 0, ∃ α₀ > 0,
          ∀ g' ∈ Metric.ball g δ, ∀ α ∈ Set.Ioo 0 α₀,
            |((φ (x + α • g') - φ x) / α) -
              (sSup ((fun v : StrongDual ℝ E ↦ v g') '' K_m) +
                sInf ((fun w : StrongDual ℝ E ↦ w g') '' K_p))| < ε) := rfl

/-- Logical characterization of `VariationalAnalysis.HasUnifQuasidiffAt`. -/
@[simp, grind =] theorem hasUnifQuasidiffAt_iff {φ : E → ℝ} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} :
    HasUnifQuasidiffAt φ x K_m K_p ↔
      HasQuasidiffAt φ x K_m K_p ∧
        ∀ g : E, ∀ ε > 0, ∃ δ > 0, ∃ α₀ > 0,
          ∀ g' ∈ Metric.ball g δ, ∀ α ∈ Set.Ioo 0 α₀,
            |((φ (x + α • g') - φ x) / α) -
              (sSup ((fun v : StrongDual ℝ E ↦ v g') '' K_m) +
                sInf ((fun w : StrongDual ℝ E ↦ w g') '' K_p))| < ε := Iff.rfl

/-- Uniform quasidifferentiability implies pointwise quasidifferentiability. -/
theorem HasUnifQuasidiffAt.hasQuasidiffAt {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (h : HasUnifQuasidiffAt φ x K_m K_p) : HasQuasidiffAt φ x K_m K_p := h.1

/-- Absolute uniform quasidifferentiability of `ψ : E → ℝ → ℝ` along `ξ : ℝ → E` on `[a, b]`
with quasidifferentials `[K_m t, K_p t]`. -/
def HasAbsUnifQuasidiffOn (ψ : E → ℝ → ℝ) (ξ : ℝ → E) (a b : ℝ)
    (K_m K_p : ℝ → Set (StrongDual ℝ E)) : Prop :=
  (∀ t ∈ Set.Icc a b, HasQuasidiffAt (fun y ↦ ψ y t) (ξ t) (K_m t) (K_p t)) ∧
    ∀ g : ℝ → E, (∃ M, ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ M) → ∀ ε > 0, ∃ α₀ > 0,
      ∀ α ∈ Set.Ioo 0 α₀, ∀ t ∈ Set.Icc a b,
        |((ψ (ξ t + α • g t) t - ψ (ξ t) t) / α) -
          (sSup ((fun v : StrongDual ℝ E ↦ v (g t)) '' K_m t) +
            sInf ((fun w : StrongDual ℝ E ↦ w (g t)) '' K_p t))| < ε

/-- Definitional unfolding of `VariationalAnalysis.HasAbsUnifQuasidiffOn`. -/
theorem hasAbsUnifQuasidiffOn_def (ψ : E → ℝ → ℝ) (ξ : ℝ → E) (a b : ℝ)
    (K_m K_p : ℝ → Set (StrongDual ℝ E)) :
    HasAbsUnifQuasidiffOn ψ ξ a b K_m K_p =
      ((∀ t ∈ Set.Icc a b, HasQuasidiffAt (fun y ↦ ψ y t) (ξ t) (K_m t) (K_p t)) ∧
        ∀ g : ℝ → E, (∃ M, ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ M) → ∀ ε > 0, ∃ α₀ > 0,
          ∀ α ∈ Set.Ioo 0 α₀, ∀ t ∈ Set.Icc a b,
            |((ψ (ξ t + α • g t) t - ψ (ξ t) t) / α) -
              (sSup ((fun v : StrongDual ℝ E ↦ v (g t)) '' K_m t) +
                sInf ((fun w : StrongDual ℝ E ↦ w (g t)) '' K_p t))| < ε) := rfl

/-- Logical characterization of `VariationalAnalysis.HasAbsUnifQuasidiffOn`. -/
@[simp, grind =] theorem hasAbsUnifQuasidiffOn_iff {ψ : E → ℝ → ℝ} {ξ : ℝ → E} {a b : ℝ}
    {K_m K_p : ℝ → Set (StrongDual ℝ E)} :
    HasAbsUnifQuasidiffOn ψ ξ a b K_m K_p ↔
      (∀ t ∈ Set.Icc a b, HasQuasidiffAt (fun y ↦ ψ y t) (ξ t) (K_m t) (K_p t)) ∧
        ∀ g : ℝ → E, (∃ M, ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ M) → ∀ ε > 0, ∃ α₀ > 0,
          ∀ α ∈ Set.Ioo 0 α₀, ∀ t ∈ Set.Icc a b,
            |((ψ (ξ t + α • g t) t - ψ (ξ t) t) / α) -
              (sSup ((fun v : StrongDual ℝ E ↦ v (g t)) '' K_m t) +
                sInf ((fun w : StrongDual ℝ E ↦ w (g t)) '' K_p t))| < ε := Iff.rfl

/-- Extracting pointwise quasidifferentiability from `HasAbsUnifQuasidiffOn`. -/
theorem HasAbsUnifQuasidiffOn.hasQuasidiffAt {ψ : E → ℝ → ℝ} {ξ : ℝ → E} {a b : ℝ}
    {K_m K_p : ℝ → Set (StrongDual ℝ E)} (h : HasAbsUnifQuasidiffOn ψ ξ a b K_m K_p)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasQuasidiffAt (fun y ↦ ψ y t) (ξ t) (K_m t) (K_p t) := h.1 t ht

end QuasidiffDefs

section InnerQuasidiffDefs

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner quasidifferentiability of `φ : H → ℝ` at `x` with inner quasidifferential `[V, W]` in
a real inner product space `H`. -/
def HasInnerQuasidiffAt (φ : H → ℝ) (x : H) (V W : Set H) : Prop :=
  V.Nonempty ∧ Convex ℝ V ∧ IsCompact (toWeakSpace ℝ H '' V) ∧
    W.Nonempty ∧ Convex ℝ W ∧ IsCompact (toWeakSpace ℝ H '' W) ∧
    ∀ g : H, HasRightDirDeriv φ x g
      (sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) + sInf ((fun w : H ↦ ⟪w, g⟫_ℝ) '' W))

/-- Definitional unfolding of `VariationalAnalysis.HasInnerQuasidiffAt`. -/
theorem hasInnerQuasidiffAt_def (φ : H → ℝ) (x : H) (V W : Set H) :
    HasInnerQuasidiffAt φ x V W =
      (V.Nonempty ∧ Convex ℝ V ∧ IsCompact (toWeakSpace ℝ H '' V) ∧
        W.Nonempty ∧ Convex ℝ W ∧ IsCompact (toWeakSpace ℝ H '' W) ∧
        ∀ g : H, HasRightDirDeriv φ x g
          (sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) + sInf ((fun w : H ↦ ⟪w, g⟫_ℝ) '' W))) := rfl

/-- Logical characterization of `VariationalAnalysis.HasInnerQuasidiffAt`. -/
@[simp, grind =] theorem hasInnerQuasidiffAt_iff {φ : H → ℝ} {x : H} {V W : Set H} :
    HasInnerQuasidiffAt φ x V W ↔
      V.Nonempty ∧ Convex ℝ V ∧ IsCompact (toWeakSpace ℝ H '' V) ∧
        W.Nonempty ∧ Convex ℝ W ∧ IsCompact (toWeakSpace ℝ H '' W) ∧
        ∀ g : H, HasRightDirDeriv φ x g
          (sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) + sInf ((fun w : H ↦ ⟪w, g⟫_ℝ) '' W)) := Iff.rfl

/-- The subdifferential component `V` of an inner quasidifferential is nonempty. -/
theorem HasInnerQuasidiffAt.subdiff_nonempty {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) : V.Nonempty := h.1

/-- The subdifferential component `V` of an inner quasidifferential is convex. -/
theorem HasInnerQuasidiffAt.subdiff_convex {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) : Convex ℝ V := h.2.1

/-- The subdifferential component `V` of an inner quasidifferential is weakly compact. -/
theorem HasInnerQuasidiffAt.subdiff_isCompact_toWeakSpace {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) : IsCompact (toWeakSpace ℝ H '' V) := h.2.2.1

/-- The superdifferential component `W` of an inner quasidifferential is nonempty. -/
theorem HasInnerQuasidiffAt.superdiff_nonempty {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) : W.Nonempty := h.2.2.2.1

/-- The superdifferential component `W` of an inner quasidifferential is convex. -/
theorem HasInnerQuasidiffAt.superdiff_convex {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) : Convex ℝ W := h.2.2.2.2.1

/-- The superdifferential component `W` of an inner quasidifferential is weakly compact. -/
theorem HasInnerQuasidiffAt.superdiff_isCompact_toWeakSpace {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) : IsCompact (toWeakSpace ℝ H '' W) := h.2.2.2.2.2.1

/-- Directional derivative representation of `HasInnerQuasidiffAt`. -/
theorem HasInnerQuasidiffAt.hasRightDirDeriv {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) (g : H) :
    HasRightDirDeriv φ x g
      (sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) + sInf ((fun w : H ↦ ⟪w, g⟫_ℝ) '' W)) :=
  h.2.2.2.2.2.2 g

/-- Formula for `rightDirDeriv` under `HasInnerQuasidiffAt`. -/
theorem HasInnerQuasidiffAt.rightDirDeriv_eq {φ : H → ℝ} {x : H} {V W : Set H}
    (h : HasInnerQuasidiffAt φ x V W) (g : H) :
    rightDirDeriv φ x g =
      sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) + sInf ((fun w : H ↦ ⟪w, g⟫_ℝ) '' W) :=
  (h.hasRightDirDeriv g).rightDirDeriv_eq

/-- For a weakly compact set `V ⊆ H`, `{⟪v, g⟫_ℝ | v ∈ V}` is compact in `ℝ`. -/
theorem isCompact_image_inner_of_isCompact_toWeakSpace {V : Set H}
    (hV : IsCompact (toWeakSpace ℝ H '' V)) (g : H) :
    IsCompact ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) := by
  have heq : (fun v : H ↦ ⟪v, g⟫_ℝ) '' V =
      (fun u : WeakSpace ℝ H ↦ (innerSL ℝ g) ((toWeakSpace ℝ H).symm u)) ''
        (toWeakSpace ℝ H '' V) := by
    ext r; simp [Set.mem_image, real_inner_comm]
  rw [heq]
  exact hV.image (WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) (innerSL ℝ g))

/-- For a weakly compact set `V ⊆ H`, `{⟪v, g⟫_ℝ | v ∈ V}` is bounded above. -/
theorem bddAbove_image_inner_of_isCompact_toWeakSpace {V : Set H}
    (hV : IsCompact (toWeakSpace ℝ H '' V)) (g : H) :
    BddAbove ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) :=
  (isCompact_image_inner_of_isCompact_toWeakSpace hV g).bddAbove

/-- For a weakly compact set `V ⊆ H`, `{⟪v, g⟫_ℝ | v ∈ V}` is bounded below. -/
theorem bddBelow_image_inner_of_isCompact_toWeakSpace {V : Set H}
    (hV : IsCompact (toWeakSpace ℝ H '' V)) (g : H) :
    BddBelow ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) :=
  (isCompact_image_inner_of_isCompact_toWeakSpace hV g).bddBelow

end InnerQuasidiffDefs

section HilbertEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every weakly compact subset of a normed inner product space is norm-closed. -/
theorem isClosed_of_isCompact_toWeakSpace {V : Set H}
    (hV : IsCompact (toWeakSpace ℝ H '' V)) : IsClosed V := by
  have hcl : IsClosed (toWeakSpace ℝ H '' V) := IsCompact.isClosed hV
  have heq : (toWeakSpaceCLM ℝ H) ⁻¹' (toWeakSpace ℝ H '' V) = V := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, toWeakSpaceCLM_eq_toWeakSpace,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  rw [← heq]
  exact hcl.preimage (toWeakSpaceCLM ℝ H).continuous

/-- In a finite-dimensional real inner product space, every weakly compact subset is compact. -/
theorem isCompact_of_isCompact_toWeakSpace [FiniteDimensional ℝ H] {V : Set H}
    (hV : IsCompact (toWeakSpace ℝ H '' V)) : IsCompact V := by
  let b := stdOrthonormalBasis ℝ H
  have hcont : Continuous (fun u : WeakSpace ℝ H ↦ (toWeakSpace ℝ H).symm u) := by
    have hsum : (fun u : WeakSpace ℝ H ↦ (toWeakSpace ℝ H).symm u) =
        fun u : WeakSpace ℝ H ↦ ∑ i : Fin (Module.finrank ℝ H),
          ⟪b i, (toWeakSpace ℝ H).symm u⟫_ℝ • b i := by
      ext u; exact (b.sum_repr' ((toWeakSpace ℝ H).symm u)).symm
    rw [hsum]
    have hi : ∀ i : Fin (Module.finrank ℝ H),
        Continuous fun u : WeakSpace ℝ H ↦ ⟪b i, (toWeakSpace ℝ H).symm u⟫_ℝ • b i := fun i ↦
      (WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) (innerSL ℝ (b i))).smul
        continuous_const
    suffices ∀ s : Finset (Fin (Module.finrank ℝ H)),
        Continuous fun u : WeakSpace ℝ H ↦ ∑ i ∈ s, ⟪b i, (toWeakSpace ℝ H).symm u⟫_ℝ • b i from
      this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hi a).add ih
  simpa [Set.image_image] using hV.image hcont

variable [CompleteSpace H]

/-- Canonical homeomorphism between `WeakSpace ℝ H` and `WeakDual ℝ H` on a real Hilbert space
induced by the Riesz representation isomorphism `InnerProductSpace.toDual ℝ H`. -/
noncomputable def weakSpaceHomeomorphWeakDual : WeakSpace ℝ H ≃ₜ WeakDual ℝ H where
  toFun u := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm u))
  invFun ξ := toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ξ))
  left_inv u := by simp
  right_inv ξ := by simp
  continuous_toFun := by
    refine WeakDual.continuous_of_continuous_eval fun y ↦ ?_
    have heq : (fun u : WeakSpace ℝ H ↦
        (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm u))) y) =
        fun u : WeakSpace ℝ H ↦ (InnerProductSpace.toDual ℝ H y) ((toWeakSpace ℝ H).symm u) := by
      ext u; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [heq]
    exact WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) (InnerProductSpace.toDual ℝ H y)
  continuous_invFun := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f ↦ ?_
    have heq : (fun ξ : WeakDual ℝ H ↦
        (topDualPairing ℝ H).flip
          (toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ξ))) f) =
        fun ξ : WeakDual ℝ H ↦ ξ ((InnerProductSpace.toDual ℝ H).symm f) := by
      ext ξ
      change f ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ξ)) =
        ξ ((InnerProductSpace.toDual ℝ H).symm f)
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [heq]
    exact WeakDual.eval_continuous ((InnerProductSpace.toDual ℝ H).symm f)

/-- Forward evaluation formula for `VariationalAnalysis.weakSpaceHomeomorphWeakDual`. -/
@[simp, grind =] theorem weakSpaceHomeomorphWeakDual_apply (u : H) :
    weakSpaceHomeomorphWeakDual (toWeakSpace ℝ H u) =
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H u) := rfl

/-- Inverse evaluation formula for `VariationalAnalysis.weakSpaceHomeomorphWeakDual`. -/
@[simp, grind =] theorem weakSpaceHomeomorphWeakDual_symm_apply (ξ : StrongDual ℝ H) :
    weakSpaceHomeomorphWeakDual.symm (StrongDual.toWeakDual ξ) =
      toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm ξ) := rfl

private noncomputable def toDualLinearEquiv : H ≃ₗ[ℝ] StrongDual ℝ H where
  toFun := InnerProductSpace.toDual ℝ H
  invFun := (InnerProductSpace.toDual ℝ H).symm
  map_add' := map_add _
  map_smul' c x := by simp
  left_inv := (InnerProductSpace.toDual ℝ H).left_inv
  right_inv := (InnerProductSpace.toDual ℝ H).right_inv

private lemma convex_image_toDual_iff {S : Set H} :
    Convex ℝ (InnerProductSpace.toDual ℝ H '' S) ↔ Convex ℝ S := by
  have him : InnerProductSpace.toDual ℝ H '' S = (toDualLinearEquiv (H := H)) '' S := rfl
  rw [him]
  refine ⟨fun h ↦ ?_, fun h ↦ h.linear_image (toDualLinearEquiv (H := H)).toLinearMap⟩
  have hpre : (toDualLinearEquiv (H := H)) ⁻¹' ((toDualLinearEquiv (H := H)) '' S) = S := by
    ext x; simp
  rw [← hpre]
  exact h.linear_preimage (toDualLinearEquiv (H := H)).toLinearMap

private lemma isWeakStarCompact_image_toDual_iff {S : Set H} :
    IsWeakStarCompact (InnerProductSpace.toDual ℝ H '' S) ↔ IsCompact (toWeakSpace ℝ H '' S) := by
  have heq : StrongDual.toWeakDual '' (InnerProductSpace.toDual ℝ H '' S) =
      (weakSpaceHomeomorphWeakDual (H := H)) '' (toWeakSpace ℝ H '' S) := by
    ext ξ; simp only [Set.mem_image, exists_exists_and_eq_and, weakSpaceHomeomorphWeakDual_apply]
  rw [isWeakStarCompact_iff, heq]
  exact weakSpaceHomeomorphWeakDual.isCompact_image

/-- On a real Hilbert space, `HasQuasidiffAt` on Riesz-dualized sets `toDual '' V`, `toDual '' W`
is equivalent to `HasInnerQuasidiffAt` on `V`, `W`. -/
theorem hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt {φ : H → ℝ} {x : H} {V W : Set H} :
    HasQuasidiffAt φ x (InnerProductSpace.toDual ℝ H '' V) (InnerProductSpace.toDual ℝ H '' W) ↔
      HasInnerQuasidiffAt φ x V W := by
  have him_eval : ∀ (S : Set H) (g : H),
      (fun v : StrongDual ℝ H ↦ v g) '' (InnerProductSpace.toDual ℝ H '' S) =
        (fun v : H ↦ ⟪v, g⟫_ℝ) '' S := fun S g ↦ by
    ext r; simp only [Set.mem_image, exists_exists_and_eq_and, InnerProductSpace.toDual_apply_apply]
  simp only [hasQuasidiffAt_iff, hasInnerQuasidiffAt_iff, Set.image_nonempty,
    convex_image_toDual_iff, isWeakStarCompact_image_toDual_iff, him_eval]

end HilbertEquiv

/-! ### Uniform Quasidifferentiability, Optimality, and Steepest Descent -/

section OptimalityAndDescent

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_sSup_eval_sub_le {K : Set (StrongDual ℝ E)} (hK : IsWeakStarCompact K)
    (hKne : K.Nonempty) {M : ℝ} (hM : ∀ v ∈ K, ‖v‖ ≤ M) (g g' : E) :
    |sSup ((fun v : StrongDual ℝ E ↦ v g') '' K) -
        sSup ((fun v : StrongDual ℝ E ↦ v g) '' K)| ≤ M * ‖g' - g‖ := by
  have hle : ∀ a b : E,
      sSup ((fun v : StrongDual ℝ E ↦ v a) '' K) -
        sSup ((fun v : StrongDual ℝ E ↦ v b) '' K) ≤ M * ‖a - b‖ := fun a b ↦ by
    refine sub_le_iff_le_add'.2 (csSup_le (hKne.image _) ?_)
    rintro _ ⟨v, hv, rfl⟩
    have hv_b : v b ≤ sSup ((fun u : StrongDual ℝ E ↦ u b) '' K) :=
      le_csSup (hK.bddAbove_eval b) ⟨v, hv, rfl⟩
    have hdiff : v a - v b ≤ M * ‖a - b‖ := calc
      v a - v b = v (a - b) := (map_sub v a b).symm
      _ ≤ ‖v (a - b)‖ := Real.le_norm_self _
      _ ≤ ‖v‖ * ‖a - b‖ := v.le_opNorm (a - b)
      _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right (hM v hv) (norm_nonneg _)
    linarith
  refine abs_sub_le_iff.2 ⟨hle g' g, ?_⟩
  simpa [norm_sub_rev] using hle g g'

private lemma abs_sInf_eval_sub_le {K : Set (StrongDual ℝ E)} (hK : IsWeakStarCompact K)
    (hKne : K.Nonempty) {M : ℝ} (hM : ∀ w ∈ K, ‖w‖ ≤ M) (g g' : E) :
    |sInf ((fun w : StrongDual ℝ E ↦ w g') '' K) -
        sInf ((fun w : StrongDual ℝ E ↦ w g) '' K)| ≤ M * ‖g' - g‖ := by
  have hle : ∀ a b : E,
      sInf ((fun w : StrongDual ℝ E ↦ w a) '' K) -
        sInf ((fun w : StrongDual ℝ E ↦ w b) '' K) ≤ M * ‖a - b‖ := fun a b ↦ by
    refine sub_le_comm.1 (le_csInf (hKne.image _) ?_)
    rintro _ ⟨w, hw, rfl⟩
    have hw_a : sInf ((fun u : StrongDual ℝ E ↦ u a) '' K) ≤ w a :=
      csInf_le (hK.bddBelow_eval a) ⟨w, hw, rfl⟩
    have hdiff : w a - w b ≤ M * ‖a - b‖ := calc
      w a - w b = w (a - b) := (map_sub w a b).symm
      _ ≤ ‖w (a - b)‖ := Real.le_norm_self _
      _ ≤ ‖w‖ * ‖a - b‖ := w.le_opNorm (a - b)
      _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg _)
    linarith
  refine abs_sub_le_iff.2 ⟨hle g' g, ?_⟩
  simpa [norm_sub_rev] using hle g g'

/-- If `φ` is quasidifferentiable at `x` with norm-bounded quasidifferential components `K_m`,
`K_p` and locally Lipschitz near `x`, then `φ` is uniformly quasidifferentiable at `x`. -/
theorem HasQuasidiffAt.hasUnifQuasidiffAt_of_bounded {φ : E → ℝ} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} (hφ : HasQuasidiffAt φ x K_m K_p)
    (hm : Bornology.IsBounded K_m) (hp : Bornology.IsBounded K_p)
    (hlip : ∃ L : ℝ≥0, ∃ r > 0, LipschitzOnWith L φ (Metric.ball x r)) :
    HasUnifQuasidiffAt φ x K_m K_p := by
  refine ⟨hφ, fun g ε hε ↦ ?_⟩
  rcases hlip with ⟨L, r, hr, hL⟩
  obtain ⟨M₁, hM₁⟩ := hm.exists_norm_le
  obtain ⟨M₂, hM₂⟩ := hp.exists_norm_le
  set M₁' := max M₁ 0
  set M₂' := max M₂ 0
  have hM₁' : ∀ v ∈ K_m, ‖v‖ ≤ M₁' := fun v hv ↦ (hM₁ v hv).trans (le_max_left _ _)
  have hM₂' : ∀ w ∈ K_p, ‖w‖ ≤ M₂' := fun w hw ↦ (hM₂ w hw).trans (le_max_left _ _)
  set M : ℝ := M₁' + M₂'
  have hM0 : 0 ≤ M := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let S : E → ℝ := fun h ↦
    sSup ((fun v : StrongDual ℝ E ↦ v h) '' K_m) +
      sInf ((fun w : StrongDual ℝ E ↦ w h) '' K_p)
  have hdir := Metric.tendsto_nhds.1 (hφ.hasRightDirDeriv g) (ε / 3) (by positivity)
  obtain ⟨α₁, hα₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hdir
  set δ : ℝ := min 1 (ε / (3 * ((L : ℝ) + M + 1)))
  have hδ : 0 < δ := by positivity
  set R : ℝ := ‖g‖ + 1
  have hR : 0 < R := by positivity
  set α₀ : ℝ := min α₁ (r / R)
  refine ⟨δ, hδ, α₀, lt_min hα₁ (div_pos hr hR), fun g' hg' α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hα_lt_rR : α < r / R := hα.2.trans_le (min_le_right _ _)
  have hg'_dist : ‖g' - g‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hg'
  have hball : ∀ h : E, ‖h‖ < R → x + α • h ∈ Metric.ball x r := fun h hh ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hα_pos.le]
    calc α * ‖h‖ < (r / R) * R := mul_lt_mul_of_nonneg hα_lt_rR hh hα_pos.le (norm_nonneg _)
      _ = r := div_mul_cancel₀ r hR.ne'
  have hg'_norm : ‖g'‖ < R := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have htri : ‖g'‖ ≤ ‖g' - g‖ + ‖g‖ := by
      calc ‖g'‖ = ‖(g' - g) + g‖ := by abel_nf
        _ ≤ ‖g' - g‖ + ‖g‖ := norm_add_le _ _
    linarith
  have hq_diff :
      |(φ (x + α • g') - φ x) / α - (φ (x + α • g) - φ x) / α| ≤ (L : ℝ) * ‖g' - g‖ := by
    have hd := hL.dist_le_mul (x + α • g') (hball g' hg'_norm) (x + α • g) (hball g (lt_add_one _))
    have hlip_diff : |φ (x + α • g') - φ (x + α • g)| ≤ (L : ℝ) * (α * ‖g' - g‖) := by
      simpa [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hα_pos.le] using hd
    have heq : (φ (x + α • g') - φ x) / α - (φ (x + α • g) - φ x) / α =
        (φ (x + α • g') - φ (x + α • g)) / α := by ring
    rw [heq, abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
    linarith
  have hS_diff : |S g - S g'| ≤ M * ‖g' - g‖ := by
    have h1 := abs_sSup_eval_sub_le hφ.subdiff_isWeakStarCompact hφ.subdiff_nonempty hM₁' g g'
    have h2 := abs_sInf_eval_sub_le hφ.superdiff_isWeakStarCompact hφ.superdiff_nonempty hM₂' g g'
    have hsum : S g - S g' =
        -(sSup ((fun v : StrongDual ℝ E ↦ v g') '' K_m) -
            sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m)) +
          -(sInf ((fun w : StrongDual ℝ E ↦ w g') '' K_p) -
            sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p)) := by
      dsimp [S]; ring
    calc |S g - S g'|
        ≤ |-(sSup ((fun v : StrongDual ℝ E ↦ v g') '' K_m) -
              sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m))| +
            |-(sInf ((fun w : StrongDual ℝ E ↦ w g') '' K_p) -
              sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p))| := by
          rw [hsum]; exact abs_add_le _ _
      _ = |sSup ((fun v : StrongDual ℝ E ↦ v g') '' K_m) -
              sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m)| +
            |sInf ((fun w : StrongDual ℝ E ↦ w g') '' K_p) -
              sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p)| := by
          simp only [abs_neg]
      _ ≤ M₁' * ‖g' - g‖ + M₂' * ‖g' - g‖ := add_le_add h1 h2
      _ = M * ‖g' - g‖ := (add_mul M₁' M₂' ‖g' - g‖).symm
  have h0_diff : |(φ (x + α • g) - φ x) / α - S g| < ε / 3 := by
    simpa [Metric.mem_ball, Real.dist_eq, S] using hsub₁ ⟨hα_pos, hα.2.trans_le (min_le_left _ _)⟩
  have hLM_bound : ((L : ℝ) + M) * ‖g' - g‖ < ε / 3 := by
    have hden : 0 < (L : ℝ) + M + 1 := by positivity
    calc ((L : ℝ) + M) * ‖g' - g‖
        ≤ ((L : ℝ) + M) * δ := mul_le_mul_of_nonneg_left hg'_dist.le (by positivity)
      _ ≤ ((L : ℝ) + M) * (ε / (3 * ((L : ℝ) + M + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < ((L : ℝ) + M + 1) * (ε / (3 * ((L : ℝ) + M + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 3 := by field_simp [hden.ne']
  have hsum_id : (φ (x + α • g') - φ x) / α - S g' =
      (((φ (x + α • g') - φ x) / α - (φ (x + α • g) - φ x) / α) +
        ((φ (x + α • g) - φ x) / α - S g)) + (S g - S g') := by ring
  have htri : |((φ (x + α • g') - φ x) / α) - S g'| ≤
      |(φ (x + α • g') - φ x) / α - (φ (x + α • g) - φ x) / α| +
        |(φ (x + α • g) - φ x) / α - S g| + |S g - S g'| := by
    rw [hsum_id]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- In a Banach space, every locally Lipschitz quasidifferentiable function is uniformly
quasidifferentiable. -/
theorem HasQuasidiffAt.hasUnifQuasidiffAt_of_lipschitzOn [CompleteSpace E]
    {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p)
    (hlip : ∃ L : ℝ≥0, ∃ r > 0, LipschitzOnWith L φ (Metric.ball x r)) :
    HasUnifQuasidiffAt φ x K_m K_p :=
  hφ.hasUnifQuasidiffAt_of_bounded hφ.subdiff_isWeakStarCompact.isBounded
    hφ.superdiff_isWeakStarCompact.isBounded hlip

/-- Demyanov–Dolgopolik necessary optimality condition: at a local minimizer `x` of a
quasidifferentiable function `φ` with quasidifferential `[K_m, K_p]`, we have `-K_p ⊆ K_m`. -/
theorem HasQuasidiffAt.neg_superdiff_subset_subdiff_of_isLocalMin {φ : E → ℝ} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} (hφ : HasQuasidiffAt φ x K_m K_p)
    (hmin : IsLocalMin φ x) : -K_p ⊆ K_m := by
  by_contra hnot
  rcases Set.not_subset.1 hnot with ⟨u, hu_neg, hu_notin⟩
  have hw : -u ∈ K_p := by simpa [Set.mem_neg] using hu_neg
  set w : StrongDual ℝ E := -u
  have hnegw_notin : -w ∉ K_m := by simpa [w] using hu_notin
  have hdisj : Disjoint ({StrongDual.toWeakDual (-w)} : Set (WeakDual ℝ E))
      (StrongDual.toWeakDual '' K_m) := by
    refine Set.disjoint_singleton_left.2 ?_
    rintro ⟨v, hv, heq⟩
    exact hnegw_notin ((StrongDual.toWeakDual_inj v (-w)).1 heq ▸ hv)
  have hconv_m : Convex ℝ (StrongDual.toWeakDual '' K_m) :=
    hφ.subdiff_convex.linear_image (StrongDual.toWeakDual (𝕜 := ℝ) (E := E)).toLinearMap
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  obtain ⟨f, u₀, v₀, hfw, huv, hfK⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton (StrongDual.toWeakDual (-w))) isCompact_singleton
    hconv_m hφ.subdiff_isWeakStarCompact.isClosed_toWeakDual hdisj
  obtain ⟨g, hg⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) (-f)
  have heval : ∀ ξ : WeakDual ℝ E, (-f) ξ = ξ g := fun ξ ↦ (DFunLike.congr_fun hg ξ).symm
  have hw_lt : w g < v₀ := by
    have h1 : f (StrongDual.toWeakDual (-w)) < u₀ := hfw _ rfl
    have h2 : (-w) g = (-f) (StrongDual.toWeakDual (-w)) :=
      (heval (StrongDual.toWeakDual (-w))).symm
    have h3 : (-w) g = -(w g) := rfl
    have h4 : (-f) (StrongDual.toWeakDual (-w)) = -f (StrongDual.toWeakDual (-w)) := rfl
    linarith
  have hKm_lt : ∀ v ∈ K_m, v g < -v₀ := fun v hv ↦ by
    have h1 : v₀ < f (StrongDual.toWeakDual v) := hfK _ ⟨v, hv, rfl⟩
    have h2 : v g = (-f) (StrongDual.toWeakDual v) := (heval (StrongDual.toWeakDual v)).symm
    have h3 : (-f) (StrongDual.toWeakDual v) = -f (StrongDual.toWeakDual v) := rfl
    linarith
  have hsup_le : sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) ≤ -v₀ := by
    refine csSup_le (hφ.subdiff_nonempty.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hKm_lt v hv).le
  have hinf_le : sInf ((fun w' : StrongDual ℝ E ↦ w' g) '' K_p) ≤ w g :=
    csInf_le (hφ.superdiff_isWeakStarCompact.bddBelow_eval g) ⟨w, hw, rfl⟩
  have hnonneg : 0 ≤ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) +
      sInf ((fun w' : StrongDual ℝ E ↦ w' g) '' K_p) :=
    (hφ.hasRightDirDeriv g).nonneg_of_isLocalMin hmin
  linarith

/-- Demyanov–Dolgopolik sufficient first-order condition: `-K_p ⊆ K_m` implies every
right-hand directional derivative of `φ` at `x` is nonnegative. -/
theorem HasQuasidiffAt.rightDirDeriv_nonneg_of_neg_superdiff_subset {φ : E → ℝ} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} (hφ : HasQuasidiffAt φ x K_m K_p)
    (hsub : -K_p ⊆ K_m) (g : E) : 0 ≤ rightDirDeriv φ x g := by
  rw [hφ.rightDirDeriv_eq g]
  have hle_inf : -sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) ≤
      sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p) := by
    refine le_csInf (hφ.superdiff_nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hnegw : -w ∈ K_m := hsub (by simpa [Set.mem_neg] using hw)
    have hsup : (-w) g ≤ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m) :=
      le_csSup (hφ.subdiff_isWeakStarCompact.bddAbove_eval g) ⟨-w, hnegw, rfl⟩
    have heq : (-w) g = -(w g) := rfl
    linarith
  linarith

end OptimalityAndDescent

section InnerOptimalityAndDescent

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Demyanov–Dolgopolik sufficient condition for an inner quasidifferential `[V, W]`: `-W ⊆ V`
implies every right-hand directional derivative of `φ` at `x` is nonnegative. -/
theorem HasInnerQuasidiffAt.rightDirDeriv_nonneg_of_neg_superdiff_subset {φ : H → ℝ} {x : H}
    {V W : Set H} (hφ : HasInnerQuasidiffAt φ x V W) (hsub : -W ⊆ V) (g : H) :
    0 ≤ rightDirDeriv φ x g := by
  rw [hφ.rightDirDeriv_eq g]
  have hle_inf : -sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) ≤ sInf ((fun w : H ↦ ⟪w, g⟫_ℝ) '' W) := by
    refine le_csInf (hφ.superdiff_nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hnegw : -w ∈ V := hsub (by simpa [Set.mem_neg] using hw)
    have hsup : ⟪-w, g⟫_ℝ ≤ sSup ((fun v : H ↦ ⟪v, g⟫_ℝ) '' V) :=
      le_csSup (bddAbove_image_inner_of_isCompact_toWeakSpace hφ.subdiff_isCompact_toWeakSpace g)
        ⟨-w, hnegw, rfl⟩
    rw [inner_neg_left] at hsup
    linarith
  linarith

/-- Steepest-descent directional bound in an inner product space: if `w₀ ∈ W` and `v₀ ∈ V`
minimize `v ↦ ‖v + w₀‖ ^ 2` over `V`, then `G := -(v₀ + w₀)` satisfies
`rightDirDeriv φ x G ≤ -‖v₀ + w₀‖ ^ 2`. -/
theorem HasInnerQuasidiffAt.rightDirDeriv_descent_le {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) {w₀ v₀ : H} (hw : w₀ ∈ W) (hv : v₀ ∈ V)
    (hmin : ∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2) :
    rightDirDeriv φ x (-(v₀ + w₀)) ≤ -‖v₀ + w₀‖ ^ 2 := by
  set G : H := -(v₀ + w₀)
  have hvar : ∀ v ∈ V, 0 ≤ ⟪v₀ + w₀, v - v₀⟫_ℝ := fun v hv' ↦ by
    by_contra hlt
    push Not at hlt
    set a : ℝ := ⟪v₀ + w₀, v - v₀⟫_ℝ
    set b : ℝ := ‖v - v₀‖ ^ 2
    set t : ℝ := min (1 / 2) (-a / (b + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.2 hlt) (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hmem : (1 - t) • v₀ + t • v ∈ V :=
      hφ.subdiff_convex hv hv' (sub_nonneg.2 ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    have hsq : ‖(1 - t) • v₀ + t • v + w₀‖ ^ 2 = ‖v₀ + w₀‖ ^ 2 + 2 * t * a + t ^ 2 * b := by
      have heq : (1 - t) • v₀ + t • v + w₀ = (v₀ + w₀) + t • (v - v₀) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow]
      dsimp [a, b]; ring
    have hle := hmin ((1 - t) • v₀ + t • v) hmem
    rw [hsq] at hle
    have hneg_quad : 2 * a + t * b < 0 := by
      have htb : t * (b + 1) ≤ -a := (le_div_iff₀ (by positivity : 0 < b + 1)).1 (min_le_right _ _)
      nlinarith
    have hpos_quad : 0 ≤ t * (2 * a + t * b) := by
      have hdiff : 0 ≤ 2 * t * a + t ^ 2 * b := by linarith
      linarith [show t * (2 * a + t * b) = 2 * t * a + t ^ 2 * b by ring]
    exact not_lt_of_ge hpos_quad (mul_neg_of_pos_of_neg ht_pos hneg_quad)
  have hsup_le : sSup ((fun v : H ↦ ⟪v, G⟫_ℝ) '' V) ≤ ⟪v₀, G⟫_ℝ := by
    refine csSup_le (hφ.subdiff_nonempty.image _) ?_
    rintro _ ⟨v, hv', rfl⟩
    have h1 := hvar v hv'
    have h2 : ⟪v, G⟫_ℝ - ⟪v₀, G⟫_ℝ = -⟪v₀ + w₀, v - v₀⟫_ℝ := by
      dsimp [G]; rw [← inner_sub_left, inner_neg_right, real_inner_comm]
    linarith
  have hinf_le : sInf ((fun w : H ↦ ⟪w, G⟫_ℝ) '' W) ≤ ⟪w₀, G⟫_ℝ :=
    csInf_le (bddBelow_image_inner_of_isCompact_toWeakSpace hφ.superdiff_isCompact_toWeakSpace G)
      ⟨w₀, hw, rfl⟩
  rw [hφ.rightDirDeriv_eq G]
  have hsum : ⟪v₀, G⟫_ℝ + ⟪w₀, G⟫_ℝ = -‖v₀ + w₀‖ ^ 2 := by
    dsimp [G]; rw [← inner_add_left, inner_neg_right, real_inner_self_eq_norm_sq]
  linarith

/-- If `v₀ ∈ V`, `w₀ ∈ W` minimize `v ↦ ‖v + w₀‖ ^ 2` over `V` and `0 < ‖v₀ + w₀‖`, then
`-(v₀ + w₀)` is a strict descent direction (`rightDirDeriv φ x (-(v₀ + w₀)) < 0`). -/
theorem HasInnerQuasidiffAt.rightDirDeriv_descent_lt_zero {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) {w₀ v₀ : H} (hw : w₀ ∈ W) (hv : v₀ ∈ V)
    (hmin : ∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2) (hpos : 0 < ‖v₀ + w₀‖) :
    rightDirDeriv φ x (-(v₀ + w₀)) < 0 :=
  (hφ.rightDirDeriv_descent_le hw hv hmin).trans_lt (neg_lt_zero.2 (sq_pos_of_pos hpos))

end InnerOptimalityAndDescent

section HilbertOptimalityAndDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Demyanov–Dolgopolik necessary optimality condition for an inner quasidifferential `[V, W]`
on a real Hilbert space: if `x` is a local minimizer of `φ`, then `-W ⊆ V`. -/
theorem HasInnerQuasidiffAt.neg_superdiff_subset_subdiff_of_isLocalMin {φ : H → ℝ} {x : H}
    {V W : Set H} (hφ : HasInnerQuasidiffAt φ x V W) (hmin : IsLocalMin φ x) : -W ⊆ V := by
  have hqd := hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ
  have hsub := hqd.neg_superdiff_subset_subdiff_of_isLocalMin hmin
  intro u hu
  rcases Set.mem_neg.1 hu with hw
  have hmem : InnerProductSpace.toDual ℝ H u ∈ -(InnerProductSpace.toDual ℝ H '' W) := by
    rw [Set.mem_neg, ← map_neg]; exact ⟨-u, hw, rfl⟩
  rcases hsub hmem with ⟨v, hv, hv_eq⟩
  exact ((InnerProductSpace.toDual ℝ H).injective hv_eq) ▸ hv

/-- Existence of a strict steepest-descent direction in any real Hilbert space whenever the
Demyanov–Dolgopolik condition `-W ⊆ V` fails: there exist `w₀ ∈ W` and `v₀ ∈ V` minimizing
`v ↦ ‖v + w₀‖ ^ 2` over `V` with `rightDirDeriv φ x (-(v₀ + w₀)) ≤ -‖v₀ + w₀‖ ^ 2 < 0`. -/
theorem HasInnerQuasidiffAt.exists_strictDescent_of_not_neg_subset {φ : H → ℝ} {x : H}
    {V W : Set H} (hφ : HasInnerQuasidiffAt φ x V W) (hnot : ¬ (-W ⊆ V)) :
    ∃ w₀ ∈ W, ∃ v₀ ∈ V, (∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2) ∧
      0 < ‖v₀ + w₀‖ ^ 2 ∧ rightDirDeriv φ x (-(v₀ + w₀)) ≤ -‖v₀ + w₀‖ ^ 2 ∧
      rightDirDeriv φ x (-(v₀ + w₀)) < 0 := by
  rcases Set.not_subset.1 hnot with ⟨u, hu_neg, hu_notin⟩
  have hw₀ : -u ∈ W := by simpa [Set.mem_neg] using hu_neg
  set w₀ : H := -u
  have hnegw_notin : -w₀ ∉ V := by simpa [w₀] using hu_notin
  have hV_closed : IsClosed V := isClosed_of_isCompact_toWeakSpace hφ.subdiff_isCompact_toWeakSpace
  obtain ⟨v₀, hv₀, hv₀_min⟩ := exists_norm_eq_iInf_of_complete_convex hφ.subdiff_nonempty
    hV_closed.isComplete hφ.subdiff_convex (-w₀)
  have hmin : ∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2 := fun v hv ↦ by
    have hnorm : ‖v₀ + w₀‖ ≤ ‖v + w₀‖ := by
      have h1 : ‖(-w₀) - v₀‖ = ‖v₀ + w₀‖ := by rw [← norm_neg]; congr 1; abel
      have h2 : ‖(-w₀) - v‖ = ‖v + w₀‖ := by rw [← norm_neg]; congr 1; abel
      rw [← h1, hv₀_min, ← h2]
      exact ciInf_le (f := fun z : V ↦ ‖(-w₀) - (z : H)‖)
        ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨v, hv⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hne : v₀ + w₀ ≠ 0 := fun h0 ↦ hnegw_notin (by
    have hvw : -w₀ = v₀ := by calc -w₀ = -w₀ + (v₀ + w₀) := by rw [h0, add_zero]
      _ = v₀ := by abel
    exact hvw ▸ hv₀)
  have hpos_sq : 0 < ‖v₀ + w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  have hle := hφ.rightDirDeriv_descent_le hw₀ hv₀ hmin
  exact ⟨w₀, hw₀, v₀, hv₀, hmin, hpos_sq, hle, hle.trans_lt (neg_lt_zero.2 hpos_sq)⟩

end HilbertOptimalityAndDescent

section FiniteDimMaxMinDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Exact finite-dimensional max-min attainment for `max_{w ∈ W} min_{v ∈ V} ‖v + w‖ ^ 2`:
there exist `w₀ ∈ W` and `v₀ ∈ V` attaining the outer maximum and inner minimum, and satisfying
`rightDirDeriv φ x (-(v₀ + w₀)) ≤ -‖v₀ + w₀‖ ^ 2`. -/
theorem HasInnerQuasidiffAt.exists_maxMin_descent {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) :
    ∃ w₀ ∈ W, ∃ v₀ ∈ V,
      (∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2) ∧
      (∀ w ∈ W, ∃ u ∈ V, (∀ v ∈ V, ‖u + w‖ ^ 2 ≤ ‖v + w‖ ^ 2) ∧
        ‖u + w‖ ^ 2 ≤ ‖v₀ + w₀‖ ^ 2) ∧
      (∀ w ∈ W, (⨅ v : V, ‖(v : H) + w‖ ^ 2) ≤ ‖v₀ + w₀‖ ^ 2) ∧
      rightDirDeriv φ x (-(v₀ + w₀)) ≤ -‖v₀ + w₀‖ ^ 2 := by
  let _ : Nonempty V := hφ.subdiff_nonempty.to_subtype
  have hV_closed : IsClosed V := isClosed_of_isCompact_toWeakSpace hφ.subdiff_isCompact_toWeakSpace
  have hW_comp : IsCompact W :=
    isCompact_of_isCompact_toWeakSpace hφ.superdiff_isCompact_toWeakSpace
  have hcont : Continuous (fun w : H ↦ Metric.infDist (-w) V) :=
    (Metric.lipschitz_infDist_pt V).continuous.comp continuous_neg
  obtain ⟨w₀, hw₀, hw₀_max⟩ :=
    hW_comp.exists_isMaxOn hφ.superdiff_nonempty hcont.continuousOn
  have hex_proj : ∀ w : H, ∃ u ∈ V, (∀ v ∈ V, ‖u + w‖ ≤ ‖v + w‖) ∧
      ‖u + w‖ = Metric.infDist (-w) V := fun w ↦ by
    obtain ⟨u, hu, hu_min⟩ := exists_norm_eq_iInf_of_complete_convex hφ.subdiff_nonempty
      hV_closed.isComplete hφ.subdiff_convex (-w)
    have hnorm_eq : ∀ z : H, ‖(-w) - z‖ = ‖z + w‖ := fun z ↦ by
      rw [← norm_neg]; congr 1; abel
    have hmin_le : ∀ v ∈ V, ‖u + w‖ ≤ ‖v + w‖ := fun v hv ↦ by
      rw [← hnorm_eq u, hu_min, ← hnorm_eq v]
      exact ciInf_le (f := fun z : V ↦ ‖(-w) - (z : H)‖)
        ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨v, hv⟩
    have hinf_eq : ‖u + w‖ = Metric.infDist (-w) V := by
      have hdist_le : Metric.infDist (-w) V ≤ ‖u + w‖ := by
        rw [← dist_neg_eq_add_norm]; exact Metric.infDist_le_dist_of_mem hu
      have hle_dist : ‖u + w‖ ≤ Metric.infDist (-w) V := by
        rw [Metric.infDist_eq_iInf]
        refine le_ciInf fun v ↦ ?_
        rw [dist_eq_norm, hnorm_eq]; exact hmin_le v.1 v.2
      exact le_antisymm hle_dist hdist_le
    exact ⟨u, hu, hmin_le, hinf_eq⟩
  obtain ⟨v₀, hv₀, hv₀_min, hv₀_inf⟩ := hex_proj w₀
  have hv₀_min_sq : ∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2 := fun v hv ↦
    pow_le_pow_left₀ (norm_nonneg _) (hv₀_min v hv) 2
  refine ⟨w₀, hw₀, v₀, hv₀, hv₀_min_sq, fun w hw ↦ ?_, fun w hw ↦ ?_,
    hφ.rightDirDeriv_descent_le hw₀ hv₀ hv₀_min_sq⟩
  · obtain ⟨u, hu, hu_min, hu_inf⟩ := hex_proj w
    refine ⟨u, hu, fun v hv ↦ pow_le_pow_left₀ (norm_nonneg _) (hu_min v hv) 2, ?_⟩
    have hle_inf : ‖u + w‖ ≤ ‖v₀ + w₀‖ := by rw [hu_inf, hv₀_inf]; exact hw₀_max hw
    exact pow_le_pow_left₀ (norm_nonneg _) hle_inf 2
  · obtain ⟨u, hu, _, hu_inf⟩ := hex_proj w
    have hiInf_le : (⨅ v : V, ‖(v : H) + w‖ ^ 2) ≤ ‖u + w‖ ^ 2 :=
      ciInf_le (f := fun v : V ↦ ‖(v : H) + w‖ ^ 2)
        ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩ ⟨u, hu⟩
    have hle_inf : ‖u + w‖ ≤ ‖v₀ + w₀‖ := by rw [hu_inf, hv₀_inf]; exact hw₀_max hw
    exact hiInf_le.trans (pow_le_pow_left₀ (norm_nonneg _) hle_inf 2)
where
  dist_neg_eq_add_norm (a b : H) : dist (-a) b = ‖b + a‖ := by
    rw [dist_eq_norm, ← norm_neg]; congr 1; abel

/-- When `-W ⊈ V` in a finite-dimensional real inner product space, any max-min solution
`(w₀, v₀)` from `exists_maxMin_descent` yields a strict steepest-descent direction `-(v₀ + w₀)`. -/
theorem HasInnerQuasidiffAt.exists_maxMin_strictDescent_of_not_neg_subset {φ : H → ℝ} {x : H}
    {V W : Set H} (hφ : HasInnerQuasidiffAt φ x V W) (hnot : ¬ (-W ⊆ V)) :
    ∃ w₀ ∈ W, ∃ v₀ ∈ V,
      (∀ v ∈ V, ‖v₀ + w₀‖ ^ 2 ≤ ‖v + w₀‖ ^ 2) ∧
      (∀ w ∈ W, ∃ u ∈ V, (∀ v ∈ V, ‖u + w‖ ^ 2 ≤ ‖v + w‖ ^ 2) ∧
        ‖u + w‖ ^ 2 ≤ ‖v₀ + w₀‖ ^ 2) ∧
      (∀ w ∈ W, (⨅ v : V, ‖(v : H) + w‖ ^ 2) ≤ ‖v₀ + w₀‖ ^ 2) ∧
      0 < ‖v₀ + w₀‖ ^ 2 ∧
      rightDirDeriv φ x (-(v₀ + w₀)) ≤ -‖v₀ + w₀‖ ^ 2 ∧
      rightDirDeriv φ x (-(v₀ + w₀)) < 0 := by
  obtain ⟨w₀, hw₀, v₀, hv₀, hv₀_min, hmax_ex, hmax_iInf, hdesc⟩ := hφ.exists_maxMin_descent
  rcases Set.not_subset.1 hnot with ⟨u, hu_neg, hu_notin⟩
  have hw_mem : -u ∈ W := by simpa [Set.mem_neg] using hu_neg
  obtain ⟨u₀, hu₀, _, hu₀_le⟩ := hmax_ex (-u) hw_mem
  have hne : u₀ + (-u) ≠ 0 := fun h0 ↦ hu_notin (by
    have hu_eq : u = u₀ := by calc u = u + (u₀ + -u) := by rw [h0, add_zero]
      _ = u₀ := by abel
    exact hu_eq ▸ hu₀)
  have hpos : 0 < ‖v₀ + w₀‖ ^ 2 := (sq_pos_of_pos (norm_pos_iff.2 hne)).trans_le hu₀_le
  exact ⟨w₀, hw₀, v₀, hv₀, hv₀_min, hmax_ex, hmax_iInf, hpos, hdesc,
    hdesc.trans_lt (neg_lt_zero.2 hpos)⟩

end FiniteDimMaxMinDescent

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private lemma real_inner_eq_mul_comm (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply', conj_trivial]

private lemma inner_le_abs_of_mem_Icc (g : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    ⟪v, g⟫_ℝ ≤ |g| := by
  rw [real_inner_eq_mul_comm]
  calc v * g ≤ |v * g| := le_abs_self _
    _ = |v| * |g| := abs_mul v g
    _ ≤ 1 * |g| := mul_le_mul_of_nonneg_right (abs_le.2 hv) (abs_nonneg g)
    _ = |g| := one_mul _

private lemma bddAbove_Icc_neg_one_one_mul (g : ℝ) :
    BddAbove ((fun v : ℝ ↦ ⟪v, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1) :=
  ⟨|g|, by rintro _ ⟨v, hv, rfl⟩; exact inner_le_abs_of_mem_Icc g hv⟩

private lemma sSup_Icc_neg_one_one_mul (g : ℝ) :
    sSup ((fun v : ℝ ↦ ⟪v, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1) = |g| := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact inner_le_abs_of_mem_Icc g hv
  · rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg]
      simpa using le_csSup (bddAbove_Icc_neg_one_one_mul g)
        ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rw [abs_of_nonpos hg]
      simpa using le_csSup (bddAbove_Icc_neg_one_one_mul g)
        ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma sInf_Icc_neg_one_one_mul (g : ℝ) :
    sInf ((fun w : ℝ ↦ ⟪w, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1) = -|g| := by
  have heq : (fun w : ℝ ↦ ⟪w, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1 =
      -((fun v : ℝ ↦ ⟪v, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨-w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, by simp⟩
    · rintro ⟨v, hv, hv_eq⟩
      refine ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
      linarith [show ⟪-v, g⟫_ℝ = -⟪v, g⟫_ℝ by simp]
  rw [heq, Real.sInf_neg, sSup_Icc_neg_one_one_mul]

/-- Positive inner quasidifferential witness: `abs : ℝ → ℝ` at `0` has inner quasidifferential
`[Set.Icc (-1) 1, {0}]`. -/
theorem hasInnerQuasidiffAt_abs_zero :
    HasInnerQuasidiffAt (abs : ℝ → ℝ) 0 (Set.Icc (-1 : ℝ) 1) {0} := by
  refine ⟨⟨0, by norm_num, by norm_num⟩, convex_Icc (-1) 1,
    isCompact_Icc.image (toWeakSpaceCLM ℝ ℝ).continuous,
    ⟨0, rfl⟩, convex_singleton 0, by simp, fun g ↦ ?_⟩
  have hinf : sInf ((fun w : ℝ ↦ ⟪w, g⟫_ℝ) '' ({0} : Set ℝ)) = 0 := by simp
  rw [sSup_Icc_neg_one_one_mul, hinf, add_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp [abs_mul, abs_of_pos hα, mul_div_cancel_left₀ _ hα.ne']

/-- Positive normed quasidifferential witness: `abs : ℝ → ℝ` at `0` has quasidifferential
`[toDual ℝ ℝ '' Set.Icc (-1) 1, {0}]`. -/
theorem hasQuasidiffAt_abs_zero :
    HasQuasidiffAt (abs : ℝ → ℝ) 0
      (InnerProductSpace.toDual ℝ ℝ '' Set.Icc (-1 : ℝ) 1) {0} := by
  have him : ({(0 : StrongDual ℝ ℝ)} : Set (StrongDual ℝ ℝ)) =
      InnerProductSpace.toDual ℝ ℝ '' {0} := by simp
  rw [him]
  exact hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hasInnerQuasidiffAt_abs_zero

/-- Uniform quasidifferentiability witness: `abs : ℝ → ℝ` is uniformly quasidifferentiable at
`0`. -/
theorem hasUnifQuasidiffAt_abs_zero :
    HasUnifQuasidiffAt (abs : ℝ → ℝ) 0
      (InnerProductSpace.toDual ℝ ℝ '' Set.Icc (-1 : ℝ) 1) {0} :=
  hasQuasidiffAt_abs_zero.hasUnifQuasidiffAt_of_lipschitzOn
    ⟨1, 1, zero_lt_one, (lipschitzWith_one_norm (E := ℝ)).lipschitzOnWith⟩

/-- `0` is a local minimizer of `abs : ℝ → ℝ`, and `[Set.Icc (-1) 1, {0}]` satisfies the
Demyanov–Dolgopolik optimality condition `-{0} ⊆ Set.Icc (-1) 1`. -/
theorem isLocalMin_and_optimality_abs_zero :
    IsLocalMin (abs : ℝ → ℝ) 0 ∧ -({0} : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨Eventually.of_forall fun y ↦ by simp, fun y hy ↦ ?_⟩
  have hy0 : y = 0 := by simpa using hy
  rw [hy0]
  exact ⟨by norm_num, by norm_num⟩

/-- Negative inner quasidifferential witness on `ℝ`: `x ↦ -|x|` at `0` has inner quasidifferential
`[{0}, Set.Icc (-1) 1]`, violating `-W ⊆ V` and exhibiting strict steepest descent in direction
`-1`. -/
theorem neg_abs_zero_steepest_descent_witness :
    HasInnerQuasidiffAt (fun x : ℝ ↦ -|x|) 0 {0} (Set.Icc (-1 : ℝ) 1) ∧
      ¬ (-(Set.Icc (-1 : ℝ) 1) ⊆ ({0} : Set ℝ)) ∧
      rightDirDeriv (fun x : ℝ ↦ -|x|) 0 (-1) = -1 ∧
      ¬ IsLocalMin (fun x : ℝ ↦ -|x|) 0 := by
  have hqd : HasInnerQuasidiffAt (fun x : ℝ ↦ -|x|) 0 {0} (Set.Icc (-1 : ℝ) 1) := by
    refine ⟨⟨0, rfl⟩, convex_singleton 0, by simp,
      ⟨0, by norm_num, by norm_num⟩, convex_Icc (-1) 1,
      isCompact_Icc.image (toWeakSpaceCLM ℝ ℝ).continuous, fun g ↦ ?_⟩
    have hsup : sSup ((fun v : ℝ ↦ ⟪v, g⟫_ℝ) '' ({0} : Set ℝ)) = 0 := by simp
    rw [hsup, sInf_Icc_neg_one_one_mul, zero_add]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp [abs_mul, abs_of_pos hα, neg_div, mul_div_cancel_left₀ _ hα.ne']
  have hnot_sub : ¬ (-(Set.Icc (-1 : ℝ) 1) ⊆ ({0} : Set ℝ)) := by
    intro hsub
    have h0 : (1 : ℝ) = 0 := hsub (by simp only [Set.mem_neg, Set.mem_Icc]; norm_num)
    norm_num at h0
  have hdir : rightDirDeriv (fun x : ℝ ↦ -|x|) 0 (-1) = -1 := by
    rw [hqd.rightDirDeriv_eq (-1)]
    have hsup : sSup ((fun v : ℝ ↦ ⟪v, (-1 : ℝ)⟫_ℝ) '' ({0} : Set ℝ)) = 0 := by simp
    rw [hsup, sInf_Icc_neg_one_one_mul]
    norm_num
  have hnot_min : ¬ IsLocalMin (fun x : ℝ ↦ -|x|) 0 := fun hmin ↦ by
    have hnn := (hqd.hasRightDirDeriv (-1)).nonneg_of_isLocalMin hmin
    rw [← hqd.rightDirDeriv_eq (-1), hdir] at hnn
    norm_num at hnn
  exact ⟨hqd, hnot_sub, hdir, hnot_min⟩

/-- Two-dimensional non-singleton quasidifferential witness on `EuclideanSpace ℝ (Fin 2)`:
`φ x = |x 0| - |x 1|` at `0` has inner quasidifferential `[V, W]` consisting of two orthogonal
segments along the coordinate axes, fails `-W ⊆ V`, and admits strict steepest descent `G = -e₁`
with directional derivative `-1`. -/
theorem euclidean_fin_two_quasidiff_descent_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let V : Set (EuclideanSpace ℝ (Fin 2)) := (fun c : ℝ ↦ c • e₀) '' Set.Icc (-1) 1
    let W : Set (EuclideanSpace ℝ (Fin 2)) := (fun c : ℝ ↦ c • e₁) '' Set.Icc (-1) 1
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| - |x 1|
    HasInnerQuasidiffAt φ 0 V W ∧ ¬ (-W ⊆ V) ∧ rightDirDeriv φ 0 (-e₁) = -1 := by
  intro e₀ e₁ V W φ
  have he0 : ∀ g : EuclideanSpace ℝ (Fin 2), ⟪e₀, g⟫_ℝ = g 0 := fun g ↦ by
    simp [e₀, PiLp.inner_apply, Fin.sum_univ_two]
  have he1 : ∀ g : EuclideanSpace ℝ (Fin 2), ⟪e₁, g⟫_ℝ = g 1 := fun g ↦ by
    simp [e₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hV_sup : ∀ g : EuclideanSpace ℝ (Fin 2), sSup ((fun v ↦ ⟪v, g⟫_ℝ) '' V) = |g 0| :=
    fun g ↦ by
      have him : (fun v ↦ ⟪v, g⟫_ℝ) '' V = (fun c : ℝ ↦ ⟪c, g 0⟫_ℝ) '' Set.Icc (-1 : ℝ) 1 := by
        ext r
        simp only [V, Set.mem_image, exists_exists_and_eq_and, inner_smul_left, he0,
          real_inner_eq_mul_comm, conj_trivial]
      rw [him, sSup_Icc_neg_one_one_mul]
  have hW_inf : ∀ g : EuclideanSpace ℝ (Fin 2), sInf ((fun w ↦ ⟪w, g⟫_ℝ) '' W) = -|g 1| :=
    fun g ↦ by
      have him : (fun w ↦ ⟪w, g⟫_ℝ) '' W = (fun c : ℝ ↦ ⟪c, g 1⟫_ℝ) '' Set.Icc (-1 : ℝ) 1 := by
        ext r
        simp only [W, Set.mem_image, exists_exists_and_eq_and, inner_smul_left, he1,
          real_inner_eq_mul_comm, conj_trivial]
      rw [him, sInf_Icc_neg_one_one_mul]
  have hqd : HasInnerQuasidiffAt φ 0 V W := by
    refine ⟨⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ e₀⟩⟩,
      (convex_Icc (-1) 1).linear_image (LinearMap.smulRight (LinearMap.id (R := ℝ)) e₀),
      (isCompact_Icc.image (continuous_id.smul continuous_const)).image
        (toWeakSpaceCLM ℝ _).continuous,
      ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ e₁⟩⟩,
      (convex_Icc (-1) 1).linear_image (LinearMap.smulRight (LinearMap.id (R := ℝ)) e₁),
      (isCompact_Icc.image (continuous_id.smul continuous_const)).image
        (toWeakSpaceCLM ℝ _).continuous,
      fun g ↦ ?_⟩
    rw [hV_sup, hW_inf, ← sub_eq_add_neg]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp only [φ, zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, abs_zero, sub_zero,
      abs_mul, abs_of_pos hα]
    field_simp [hα.ne']
  have hnot_sub : ¬ (-W ⊆ V) := by
    intro hsub
    have hmem : -e₁ ∈ -W := by
      rw [Set.mem_neg, neg_neg]
      exact ⟨1, ⟨by norm_num, by norm_num⟩, one_smul ℝ e₁⟩
    rcases hsub hmem with ⟨c, _, hc⟩
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
    simp [e₀, e₁] at hcoord
  have hdir : rightDirDeriv φ 0 (-e₁) = -1 := by
    rw [hqd.rightDirDeriv_eq (-e₁), hV_sup, hW_inf]
    simp [e₁]
  exact ⟨hqd, hnot_sub, hdir⟩

private lemma hasRightDirDeriv_abs_add_mul_zero (t g : ℝ) :
    HasRightDirDeriv (fun y : ℝ ↦ |y| + t * y) 0 g (|g| + t * g) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [zero_add, smul_eq_mul, abs_zero, mul_zero, add_zero, sub_zero, abs_mul,
    abs_of_pos hα]
  field_simp [hα.ne']

/-- Non-vacuity witness for `HasAbsUnifQuasidiffOn`: `ψ y t = |y| + t * y` is absolutely
uniformly quasidifferentiable along `ξ t = 0` on `[0, 1]`. -/
theorem hasAbsUnifQuasidiffOn_abs_add_mul_zero :
    HasAbsUnifQuasidiffOn (fun y t : ℝ ↦ |y| + t * y) (fun _ ↦ 0) 0 1
      (fun t ↦ InnerProductSpace.toDual ℝ ℝ '' Set.Icc (t - 1) (t + 1))
      (fun _ ↦ {0}) := by
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasQuasidiffAt (fun y : ℝ ↦ |y| + t * y) 0
        (InnerProductSpace.toDual ℝ ℝ '' Set.Icc (t - 1) (t + 1)) {0} := fun t _ ↦ by
    have him : ({(0 : StrongDual ℝ ℝ)} : Set (StrongDual ℝ ℝ)) =
        InnerProductSpace.toDual ℝ ℝ '' {0} := by simp
    rw [him, hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt]
    have hsup : ∀ g : ℝ, sSup ((fun v : ℝ ↦ ⟪v, g⟫_ℝ) '' Set.Icc (t - 1) (t + 1)) =
        |g| + t * g := fun g ↦ by
      have himg : (fun v : ℝ ↦ ⟪v, g⟫_ℝ) '' Set.Icc (t - 1) (t + 1) =
          (OrderIso.addRight (t * g)) '' ((fun u : ℝ ↦ ⟪u, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1) := by
        ext r
        simp only [Set.mem_image, Set.mem_Icc, real_inner_eq_mul_comm, OrderIso.addRight_apply]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨(v - t) * g, ⟨v - t, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u + t, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩
      have hne : ((fun u : ℝ ↦ ⟪u, g⟫_ℝ) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
        ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩⟩
      rw [himg, ← (OrderIso.addRight (t * g)).map_csSup' hne (bddAbove_Icc_neg_one_one_mul g),
        OrderIso.addRight_apply, sSup_Icc_neg_one_one_mul]
    refine ⟨⟨t, by linarith, by linarith⟩, convex_Icc _ _,
      isCompact_Icc.image (toWeakSpaceCLM ℝ ℝ).continuous,
      ⟨0, rfl⟩, convex_singleton 0, by simp, fun g ↦ ?_⟩
    have hinf : sInf ((fun w : ℝ ↦ ⟪w, g⟫_ℝ) '' ({0} : Set ℝ)) = 0 := by simp
    rw [hsup, hinf, add_zero]
    exact hasRightDirDeriv_abs_add_mul_zero t g
  refine ⟨hpt, fun g _ ε hε ↦ ⟨1, zero_lt_one, fun α hα t ht ↦ ?_⟩⟩
  have hsup_eq : sSup ((fun v : StrongDual ℝ ℝ ↦ v (g t)) ''
        (InnerProductSpace.toDual ℝ ℝ '' Set.Icc (t - 1) (t + 1))) +
      sInf ((fun w : StrongDual ℝ ℝ ↦ w (g t)) '' ({0} : Set (StrongDual ℝ ℝ))) =
      |g t| + t * g t :=
    ((hpt t ht).hasRightDirDeriv (g t)).unique (hasRightDirDeriv_abs_add_mul_zero t (g t))
  rw [hsup_eq]
  have hquot : (|0 + α • g t| + t * (0 + α • g t) - (|0| + t * 0)) / α = |g t| + t * g t := by
    simp only [zero_add, smul_eq_mul, abs_zero, mul_zero, add_zero, sub_zero, abs_mul,
      abs_of_pos hα.1]
    field_simp [hα.1.ne']
  rw [hquot, sub_self, abs_zero]
  exact hε

end Witnesses

end VariationalAnalysis
