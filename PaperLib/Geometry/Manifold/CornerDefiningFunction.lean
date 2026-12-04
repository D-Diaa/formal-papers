module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model Corner Strata, Boundary Defining Functions, and Polyhomogeneous Index Sets

Foundational geometry and analysis for smooth manifolds with corners and asymptotic boundary
expansions, verified under standard Lean axioms:

1. **Model orthants `ℝ^N_k` and `l`-corner strata `∂_l ℝ^N_k`**: defines `orthantSet N k`,
   `cornerIndex N k`, and `cornerStratum N k l`, proves pairwise disjointness, stratum partition of
   `ℝ^N_k`, characterization of the interior `∂_0 ℝ^N_k` and boundary `ℝ^N_k \ ∂_0 ℝ^N_k`, and
   nonemptiness of all four corner strata `0, 1, 2, 3` on the unit cube `[0, 1]^3`.
2. **Local and global boundary defining functions on manifolds with corners**: defines
   `IsLocalBoundaryDefiningFunction` and `IsGlobalBoundaryDefiningFunction` for arbitrary
   `ModelWithCorners ℝ E H`, proves positivity away from the boundary locus, stability under
   multiplication by positive smooth factors (including `ρ ↦ ρ * (2 + ρ)`), refutes `ρ ↦ ρ ^ 2`,
   and proves smooth boundary-quotient vanishing and L'Hôpital positivity on `ℝ`.
3. **Polyhomogeneous index sets**: defines `IsPolyhomogeneousIndexSet` on `Set (ℝ × ℕ)` and the
   generated index set `minimalPolyhomogeneousIndexSet r k`, proving local finiteness below every
   real threshold, logarithmic downward closure, integral shift closure, and minimality.

## Main declarations

- `ManifoldCorner.orthantSet`, `ManifoldCorner.cornerIndex`, `ManifoldCorner.cornerStratum`,
  `ManifoldCorner.disjoint_cornerStratum`, `ManifoldCorner.biUnion_cornerStratum_eq_orthantSet`,
  `ManifoldCorner.cornerStratum_zero_eq`, `ManifoldCorner.unitCube3_cornerStratum_nonempty`.
- `ManifoldCorner.IsLocalBoundaryDefiningFunction`,
  `ManifoldCorner.IsGlobalBoundaryDefiningFunction`,
  `ManifoldCorner.IsLocalBoundaryDefiningFunction.pos_of_notMem`,
  `ManifoldCorner.IsLocalBoundaryDefiningFunction.mul_pos_smooth`,
  `ManifoldCorner.IsLocalBoundaryDefiningFunction.mul_two_add`,
  `ManifoldCorner.not_isLocalBoundaryDefiningFunction_sq`,
  `ManifoldCorner.HasSmoothBoundaryQuotient`,
  `ManifoldCorner.HasSmoothBoundaryQuotient.apply_zero`,
  `ManifoldCorner.HasSmoothBoundaryQuotient.quotient_zero_pos_of_deriv_pos`.
- `ManifoldCorner.IsPolyhomogeneousIndexSet`, `ManifoldCorner.minimalPolyhomogeneousIndexSet`,
  `ManifoldCorner.isPolyhomogeneousIndexSet_minimal`,
  `ManifoldCorner.minimalPolyhomogeneousIndexSet_subset`,
  `ManifoldCorner.not_isPolyhomogeneousIndexSet_univ`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ManifoldCorner

/-! ### 1. Model Orthants `ℝ^N_k` and `l`-Corner Strata -/

/-- The **model orthant** `ℝ^N_k = [0, ∞)^k × ℝ^{N - k}` inside `EuclideanSpace ℝ (Fin N)`,
requiring the first `k` coordinates to be nonnegative. -/
def orthantSet (N k : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ j : Fin N, j.val < k → 0 ≤ x j}

theorem orthantSet_def (N k : ℕ) :
    orthantSet N k = {x | ∀ j : Fin N, j.val < k → 0 ≤ x j} := by rfl

@[simp, grind =]
theorem mem_orthantSet_iff {N k : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ orthantSet N k ↔ ∀ j : Fin N, j.val < k → 0 ≤ x j := by rfl

/-- Number of active boundary hyperplanes `{j < k | x_j = 0}` containing `x`. -/
def cornerIndex (N k : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ j.val < k ∧ x j = 0).card

theorem cornerIndex_def (N k : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    cornerIndex N k x = (Finset.univ.filter fun j : Fin N ↦ j.val < k ∧ x j = 0).card := by rfl

/-- `cornerIndex N k x` never exceeds `min N k`. -/
theorem cornerIndex_le_min (N k : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    cornerIndex N k x ≤ min N k := by
  rw [cornerIndex_def]
  refine le_min ?_ ?_
  · calc (Finset.univ.filter fun j : Fin N ↦ j.val < k ∧ x j = 0).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := Fintype.card_fin N
  · calc (Finset.univ.filter fun j : Fin N ↦ j.val < k ∧ x j = 0).card
        ≤ (Finset.univ.filter fun j : Fin N ↦ j.val < k).card :=
          Finset.card_le_card fun j hj ↦ by simp_all
      _ ≤ (Finset.range k).card := by
          refine Finset.card_le_card_of_injOn Fin.val
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) ?_
          intro a _ b _ hab; exact Fin.ext hab
      _ = k := Finset.card_range k

/-- The **`l`-corner stratum** `∂_l ℝ^N_k = {x ∈ ℝ^N_k | cornerIndex N k x = l}`. -/
def cornerStratum (N k l : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ orthantSet N k | cornerIndex N k x = l}

theorem cornerStratum_def (N k l : ℕ) :
    cornerStratum N k l = {x ∈ orthantSet N k | cornerIndex N k x = l} := by rfl

@[simp, grind =]
theorem mem_cornerStratum_iff {N k l : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ cornerStratum N k l ↔ x ∈ orthantSet N k ∧ cornerIndex N k x = l := by rfl

/-- Distinct corner codimensions yield disjoint corner strata. -/
theorem disjoint_cornerStratum {N k l₁ l₂ : ℕ} (h : l₁ ≠ l₂) :
    Disjoint (cornerStratum N k l₁) (cornerStratum N k l₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact h (hx₁.2.symm.trans hx₂.2)

/-- The strata `∂_l ℝ^N_k` for `0 ≤ l ≤ min N k` partition `ℝ^N_k`. -/
theorem biUnion_cornerStratum_eq_orthantSet (N k : ℕ) :
    (⋃ l ≤ min N k, cornerStratum N k l) = orthantSet N k := by
  ext x
  simp only [mem_iUnion, mem_cornerStratum_iff, exists_prop]
  exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨cornerIndex N k x, cornerIndex_le_min N k x, hx, rfl⟩⟩

/-- The `0`-corner stratum `∂_0 ℝ^N_k` is the open interior `{x | ∀ j < k, 0 < x_j}`. -/
theorem cornerStratum_zero_eq (N k : ℕ) :
    cornerStratum N k 0 = {x | ∀ j : Fin N, j.val < k → 0 < x j} := by
  ext x
  simp only [mem_cornerStratum_iff, mem_orthantSet_iff, cornerIndex_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, not_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hnn, hne⟩ j hj ↦ lt_of_le_of_ne (hnn j hj) (Ne.symm (hne hj)),
    fun hpos ↦ ⟨fun j hj ↦ (hpos j hj).le, fun {_} hj ↦ (hpos _ hj).ne'⟩⟩

/-- On the unit cube `[0, 1]^3 ⊆ ℝ^3_3`, every `l`-corner stratum (`l = 0, 1, 2, 3`) is nonempty. -/
theorem unitCube3_cornerStratum_nonempty (l : Fin 4) :
    ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x ∈ cornerStratum 3 3 l.val := by
  refine ⟨WithLp.toLp 2 (fun i : Fin 3 ↦ if i.val < l.val then (0 : ℝ) else (1 / 2 : ℝ)), ?_, ?_⟩
  · intro i
    change (if i.val < l.val then (0 : ℝ) else (1 / 2 : ℝ)) ∈ Set.Icc 0 1
    split_ifs <;> constructor <;> norm_num
  · rw [mem_cornerStratum_iff, mem_orthantSet_iff]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · change 0 ≤ if j.val < l.val then (0 : ℝ) else (1 / 2 : ℝ)
      split_ifs <;> norm_num
    · rw [cornerIndex_def]
      have hflt : (Finset.univ.filter fun j : Fin 3 ↦
          j.val < 3 ∧ (WithLp.toLp 2 (fun i : Fin 3 ↦
            if i.val < l.val then (0 : ℝ) else (1 / 2 : ℝ)) : EuclideanSpace ℝ (Fin 3)) j = 0) =
          Finset.univ.filter (fun j : Fin 3 ↦ j.val < l.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt]
        change (if j.val < l.val then (0 : ℝ) else (1 / 2 : ℝ)) = 0 ↔ j.val < l.val
        split_ifs with hj <;> simp [hj]
      rw [hflt]
      fin_cases l <;> decide

/-! ### 2. Local and Global Boundary Defining Functions on Manifolds with Corners -/

section BoundaryDefiningFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A **local boundary defining function** of a boundary locus `B ⊆ M` on a domain `U ⊆ M`:
`U ∩ B` is nonempty, `ρ` is `C^∞` and nonnegative on `U`, `U ∩ B` is the exact zero locus of `ρ`
on `U`, and the scalar differential `mvfderiv I ρ p` is nonzero at every `p ∈ U ∩ B`. -/
structure IsLocalBoundaryDefiningFunction (U B : Set M) (ρ : M → ℝ) : Prop where
  /-- `U` meets the boundary locus `B`. -/
  inter_nonempty : (U ∩ B).Nonempty
  /-- `ρ` is smooth (`C^∞`) on `U`. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) ∞ ρ U
  /-- `ρ` is nonnegative on `U`. -/
  nonneg_on : ∀ p ∈ U, 0 ≤ ρ p
  /-- On `U`, `ρ` vanishes precisely on `B`. -/
  zero_iff_mem : ∀ p ∈ U, ρ p = 0 ↔ p ∈ B
  /-- `dρ_p ≠ 0` at every boundary point `p ∈ U ∩ B`. -/
  mvfderiv_ne_zero : ∀ p ∈ U ∩ B, mvfderiv I ρ p ≠ 0

theorem isLocalBoundaryDefiningFunction_iff {U B : Set M} {ρ : M → ℝ} :
    IsLocalBoundaryDefiningFunction I U B ρ ↔
      (U ∩ B).Nonempty ∧ ContMDiffOn I 𝓘(ℝ) ∞ ρ U ∧ (∀ p ∈ U, 0 ≤ ρ p) ∧
        (∀ p ∈ U, ρ p = 0 ↔ p ∈ B) ∧ (∀ p ∈ U ∩ B, mvfderiv I ρ p ≠ 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- A **global boundary defining function** of `B ⊆ M` is a local boundary defining function on
`Set.univ`. -/
def IsGlobalBoundaryDefiningFunction (B : Set M) (ρ : M → ℝ) : Prop :=
  IsLocalBoundaryDefiningFunction I Set.univ B ρ

theorem isGlobalBoundaryDefiningFunction_def (B : Set M) (ρ : M → ℝ) :
    IsGlobalBoundaryDefiningFunction I B ρ ↔
      IsLocalBoundaryDefiningFunction I Set.univ B ρ := by rfl

@[simp, grind =]
theorem isGlobalBoundaryDefiningFunction_iff (B : Set M) (ρ : M → ℝ) :
    IsGlobalBoundaryDefiningFunction I B ρ ↔
      B.Nonempty ∧ ContMDiff I 𝓘(ℝ) ∞ ρ ∧ (∀ p, 0 ≤ ρ p) ∧
        (∀ p, ρ p = 0 ↔ p ∈ B) ∧ (∀ p ∈ B, mvfderiv I ρ p ≠ 0) := by
  rw [isGlobalBoundaryDefiningFunction_def, isLocalBoundaryDefiningFunction_iff, univ_inter,
    contMDiffOn_univ]
  simp

/-- A local boundary defining function is strictly positive on `U \ B`. -/
theorem IsLocalBoundaryDefiningFunction.pos_of_notMem {I : ModelWithCorners ℝ E H}
    {U B : Set M} {ρ : M → ℝ} (hρ : IsLocalBoundaryDefiningFunction I U B ρ)
    {p : M} (hpU : p ∈ U) (hpB : p ∉ B) : 0 < ρ p :=
  lt_of_le_of_ne (hρ.nonneg_on p hpU) (Ne.symm ((hρ.zero_iff_mem p hpU).not.mpr hpB))

section SmoothManifold

variable [IsManifold I ∞ M]

/-- Multiplying a local boundary defining function `ρ` on an open set `U` by a positive smooth
function `Θ` preserves `IsLocalBoundaryDefiningFunction`. -/
theorem IsLocalBoundaryDefiningFunction.mul_pos_smooth {I : ModelWithCorners ℝ E H}
    {U B : Set M} {ρ Θ : M → ℝ} (hU : IsOpen U)
    (hρ : IsLocalBoundaryDefiningFunction I U B ρ)
    (hΘ : ContMDiffOn I 𝓘(ℝ) ∞ Θ U) (hΘ_pos : ∀ p ∈ U, 0 < Θ p) :
    IsLocalBoundaryDefiningFunction I U B (fun p ↦ Θ p * ρ p) where
  inter_nonempty := hρ.inter_nonempty
  contMDiffOn := ContMDiffOn.mul hΘ hρ.contMDiffOn
  nonneg_on p hp := mul_nonneg (hΘ_pos p hp).le (hρ.nonneg_on p hp)
  zero_iff_mem p hp := by
    rw [mul_eq_zero, or_iff_right (hΘ_pos p hp).ne', hρ.zero_iff_mem p hp]
  mvfderiv_ne_zero p hp := by
    rcases hp with ⟨hpU, hpB⟩
    have hρ0 : ρ p = 0 := (hρ.zero_iff_mem p hpU).mpr hpB
    have hdΘ : MDiffAt Θ p :=
      (hΘ.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
    have hdρ : MDiffAt ρ p :=
      (hρ.contMDiffOn.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
    have hmul : mvfderiv I (Θ * ρ) p = Θ p • mvfderiv I ρ p := by
      rw [mvfderiv_mul hdΘ hdρ, hρ0, zero_smul, add_zero]
    change mvfderiv I (Θ * ρ) p ≠ 0
    rw [hmul]
    exact smul_ne_zero (hΘ_pos p hpU).ne' (hρ.mvfderiv_ne_zero p ⟨hpU, hpB⟩)

/-- If `ρ` is a local boundary defining function on an open set `U`, then `p ↦ ρ p * (2 + ρ p)` is
also a local boundary defining function on `U`. -/
theorem IsLocalBoundaryDefiningFunction.mul_two_add {I : ModelWithCorners ℝ E H}
    {U B : Set M} {ρ : M → ℝ} (hU : IsOpen U)
    (hρ : IsLocalBoundaryDefiningFunction I U B ρ) :
    IsLocalBoundaryDefiningFunction I U B (fun p ↦ ρ p * (2 + ρ p)) := by
  have htwo : ContMDiffOn I 𝓘(ℝ) ∞ (fun p : M ↦ (2 : ℝ) + ρ p) U :=
    ContMDiffOn.add (contMDiffOn_const (c := (2 : ℝ))) hρ.contMDiffOn
  have h := hρ.mul_pos_smooth hU htwo fun p hp ↦ by linarith [hρ.nonneg_on p hp]
  simpa only [mul_comm (2 + ρ _)] using h

/-- Squaring destroys nondegeneracy at the boundary: `p ↦ ρ p ^ 2` is **never** a local boundary
defining function on an open set `U`. -/
theorem not_isLocalBoundaryDefiningFunction_sq {I : ModelWithCorners ℝ E H}
    {U B : Set M} {ρ : M → ℝ} (hU : IsOpen U) (hρ_diff : ContMDiffOn I 𝓘(ℝ) ∞ ρ U)
    (hρ_zero : ∀ p ∈ U ∩ B, ρ p = 0) :
    ¬ IsLocalBoundaryDefiningFunction I U B (fun p ↦ ρ p ^ 2) := by
  intro hsq
  obtain ⟨p, hp⟩ := hsq.inter_nonempty
  have hdρ : MDiffAt ρ p :=
    (hρ_diff.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)
  have hfun : (fun q ↦ ρ q ^ 2) = ρ * ρ := funext fun q ↦ sq (ρ q)
  have hzero : mvfderiv I (fun q ↦ ρ q ^ 2) p = 0 := by
    rw [hfun, mvfderiv_mul hdρ hdρ, hρ_zero p hp, zero_smul, add_zero]
  exact hsq.mvfderiv_ne_zero p hp hzero

end SmoothManifold

end BoundaryDefiningFunctions

/-! ### 3. Smooth Boundary Division on `ℝ` and Polyhomogeneous Index Sets -/

/-- A function `f : ℝ → ℝ` admits a **smooth boundary quotient** on `U ⊆ ℝ` if `f t = t * g t` on
`U` for some `g` that is `C^∞` on `U`. -/
def HasSmoothBoundaryQuotient (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ t ∈ U, f t = t * g t

theorem hasSmoothBoundaryQuotient_def (U : Set ℝ) (f : ℝ → ℝ) :
    HasSmoothBoundaryQuotient U f ↔
      ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ t ∈ U, f t = t * g t := by rfl

@[simp, grind =]
theorem hasSmoothBoundaryQuotient_iff (U : Set ℝ) (f : ℝ → ℝ) :
    HasSmoothBoundaryQuotient U f ↔
      ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ t ∈ U, f t = t * g t := by rfl

/-- Any function admitting a smooth boundary quotient across `0 ∈ U` vanishes at `0`. -/
theorem HasSmoothBoundaryQuotient.apply_zero {U : Set ℝ} {f : ℝ → ℝ}
    (hf : HasSmoothBoundaryQuotient U f) (h0 : (0 : ℝ) ∈ U) : f 0 = 0 := by
  rcases hf with ⟨g, _, hfg⟩
  simpa using hfg 0 h0

/-- On an open neighborhood `U` of `0`, if `f t = t * g t` with `g` smooth on `U` and
`0 < deriv f 0`, then `0 < g 0` (the boundary quotient is strictly positive at `0`). -/
theorem HasSmoothBoundaryQuotient.quotient_zero_pos_of_deriv_pos {U : Set ℝ} {f g : ℝ → ℝ}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hfg : ∀ t ∈ U, f t = t * g t) (hpos : 0 < deriv f 0) : 0 < g 0 := by
  have hg_diff : DifferentiableAt ℝ g 0 :=
    (hg.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)
  have hcongr : f =ᶠ[𝓝 0] fun t ↦ t * g t :=
    Filter.eventually_of_mem (hU.mem_nhds h0) hfg
  have hd : HasDerivAt f (1 * g 0 + 0 * deriv g 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul hg_diff.hasDerivAt).congr_of_eventuallyEq hcongr
  have hval : deriv f 0 = g 0 := by simpa using hd.deriv
  linarith

/-- A **Melrose polyhomogeneous index set** `E ⊆ ℝ × ℕ`: locally finite below every real threshold,
downward closed in logarithmic powers, and closed under `+ 1` shifts in the real exponent. -/
structure IsPolyhomogeneousIndexSet (E : Set (ℝ × ℕ)) : Prop where
  /-- Below any real bound `s`, only finitely many `(r, k) ∈ E` satisfy `r ≤ s`. -/
  finite_le : ∀ s : ℝ, {p ∈ E | p.1 ≤ s}.Finite
  /-- Logarithmic downward closure: `(r, k) ∈ E` and `l ≤ k` imply `(r, l) ∈ E`. -/
  downward_log : ∀ {r : ℝ} {k l : ℕ}, (r, k) ∈ E → l ≤ k → (r, l) ∈ E
  /-- Integral shift closure: `(r, k) ∈ E` implies `(r + 1, k) ∈ E`. -/
  shift_add_one : ∀ {r : ℝ} {k : ℕ}, (r, k) ∈ E → (r + 1, k) ∈ E

theorem isPolyhomogeneousIndexSet_iff {E : Set (ℝ × ℕ)} :
    IsPolyhomogeneousIndexSet E ↔
      (∀ s : ℝ, {p ∈ E | p.1 ≤ s}.Finite) ∧
        (∀ {r : ℝ} {k l : ℕ}, (r, k) ∈ E → l ≤ k → (r, l) ∈ E) ∧
        (∀ {r : ℝ} {k : ℕ}, (r, k) ∈ E → (r + 1, k) ∈ E) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The **minimal polyhomogeneous index set** generated by a single pair `(r, k) ∈ ℝ × ℕ`:
`{(r + m, l) | m ∈ ℕ, l ≤ k}`. -/
def minimalPolyhomogeneousIndexSet (r : ℝ) (k : ℕ) : Set (ℝ × ℕ) :=
  {p | (∃ m : ℕ, p.1 = r + (m : ℝ)) ∧ p.2 ≤ k}

theorem minimalPolyhomogeneousIndexSet_def (r : ℝ) (k : ℕ) :
    minimalPolyhomogeneousIndexSet r k = {p | (∃ m : ℕ, p.1 = r + (m : ℝ)) ∧ p.2 ≤ k} := by rfl

@[simp, grind =]
theorem mem_minimalPolyhomogeneousIndexSet_iff {r : ℝ} {k : ℕ} {p : ℝ × ℕ} :
    p ∈ minimalPolyhomogeneousIndexSet r k ↔ (∃ m : ℕ, p.1 = r + (m : ℝ)) ∧ p.2 ≤ k := by rfl

/-- `(r, k)` belongs to `minimalPolyhomogeneousIndexSet r k`. -/
theorem mem_minimalPolyhomogeneousIndexSet_self (r : ℝ) (k : ℕ) :
    (r, k) ∈ minimalPolyhomogeneousIndexSet r k :=
  ⟨⟨0, by simp⟩, le_rfl⟩

/-- `minimalPolyhomogeneousIndexSet r k` is a valid `IsPolyhomogeneousIndexSet`. -/
theorem isPolyhomogeneousIndexSet_minimal (r : ℝ) (k : ℕ) :
    IsPolyhomogeneousIndexSet (minimalPolyhomogeneousIndexSet r k) where
  finite_le s := by
    let M : ℕ := Nat.ceil (s - r) + 1
    let F : Finset (ℝ × ℕ) :=
      (Finset.range M ×ˢ Finset.range (k + 1)).image fun ml : ℕ × ℕ ↦ (r + (ml.1 : ℝ), ml.2)
    refine F.finite_toSet.subset ?_
    rintro ⟨a, l⟩ ⟨⟨⟨m, rfl⟩, hl⟩, has⟩
    simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Prod.exists, Prod.mk.injEq]
    refine ⟨m, l, ⟨?_, Nat.lt_succ_of_le hl⟩, rfl, rfl⟩
    have hm_le : (m : ℝ) ≤ s - r := by linarith
    have hm_ceil : m ≤ Nat.ceil (s - r) := Nat.cast_le.mp (hm_le.trans (Nat.le_ceil (s - r)))
    exact Nat.lt_succ_of_le hm_ceil
  downward_log := by
    rintro a m l ⟨hm, hmk⟩ hlm
    exact ⟨hm, hlm.trans hmk⟩
  shift_add_one := by
    rintro a l ⟨⟨m, rfl⟩, hlk⟩
    refine ⟨⟨m + 1, ?_⟩, hlk⟩
    push_cast; ring

/-- `minimalPolyhomogeneousIndexSet r k` is the smallest index set containing `(r, k)`. -/
theorem minimalPolyhomogeneousIndexSet_subset {E : Set (ℝ × ℕ)}
    (hE : IsPolyhomogeneousIndexSet E) {r : ℝ} {k : ℕ} (hrk : (r, k) ∈ E) :
    minimalPolyhomogeneousIndexSet r k ⊆ E := by
  rintro ⟨s, l⟩ ⟨⟨m, rfl⟩, hlk⟩
  have hshift : ∀ n : ℕ, (r + (n : ℝ), k) ∈ E := by
    intro n
    induction n with
    | zero => simpa using hrk
    | succ n ih =>
        have h1 := hE.shift_add_one ih
        convert h1 using 1
        ext <;> simp [Nat.cast_add]; ring
  exact hE.downward_log (hshift m) hlk

/-- Negative witness: `Set.univ : Set (ℝ × ℕ)` is not a polyhomogeneous index set. -/
theorem not_isPolyhomogeneousIndexSet_univ :
    ¬ IsPolyhomogeneousIndexSet (Set.univ : Set (ℝ × ℕ)) := by
  intro h
  have hfin := h.finite_le 0
  have hinf : ({p ∈ (Set.univ : Set (ℝ × ℕ)) | p.1 ≤ 0}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (-(n : ℝ), 0))
      (fun a b hab ↦ by
        have h1 : -(a : ℝ) = -(b : ℝ) := congrArg Prod.fst hab
        exact_mod_cast neg_inj.mp h1) ?_
    intro n
    simp [Nat.cast_nonneg]
  exact hinf hfin

end ManifoldCorner
