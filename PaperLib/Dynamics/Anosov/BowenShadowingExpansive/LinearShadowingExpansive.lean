module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

import PaperLib.Dynamics.Hyperbolic.Splitting
import PaperLib.Dynamics.Hyperbolic.HartmanGrobman
import PaperLib.Dynamics.Topological.Expansivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Hyperbolic Linear Splitting Operators, Bowen Shadowing, Expansiveness, and Toral Automorphisms

This module develops a self-contained Banach-space theory of hyperbolic linear splitting operators
(`PaperLib.Dynamics.Anosov.LinearShadowingExpansive.HyperbolicSplittingOp`), bi-infinite
pseudo-orbit shadowing and periodic closing, uniform two-sided expansiveness with finite-window
separation bounds, global Hartman-Grobman linearization and Moser structural stability, and
explicit hyperbolic toral automorphisms in $\mathrm{SL}(2, \mathbb{Z})$ including Arnold's cat map.

## Main declarations

- `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.HyperbolicSplittingOp`: hyperbolic continuous
  linear automorphism with invariant complementary stable/unstable splitting and strict one-step
  contraction/expansion rate `rate ∈ (0, 1)`, together with `stableSubspace`, `unstableSubspace`,
  `projBound`, `shadowingConst`, time-reversal `symm`, direct product `prod`, and linear-isometry
  conjugation `conj`.
- `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.IsDeltaPseudoOrbit`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.IsTrueOrbit`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.bowenShadowing_uniqueOrbit_of_pseudoOrbit`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.bowenShadowing_linear_uniqueOrbit`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.bowenShadowing_eps_delta`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.bowenShadowing_periodic_of_periodic`: Bowen's
  bi-infinite shadowing theorem for Lipschitz perturbations and linear automorphisms, epsilon-delta
  formulation, and periodic closing.
- Uniform two-sided expansiveness:
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.IsTwoSidedExpansiveConst`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hyperbolicOp_expansive_constant`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hyperbolicOp_finiteWindow_norm_sub_le`, and
`PaperLib.Dynamics.Anosov.LinearShadowingExpansive.perturbedHyperbolicOp_isTwoSidedExpansiveConst`
  establish uniform two-sided expansiveness with arbitrary positive constant, finite-window
  exponential separation, and expansiveness under small Lipschitz perturbations.
- Global Hartman-Grobman linearization and Moser structural stability:
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hartmanGrobman_lipschitzPerturbation_conj` and
`PaperLib.Dynamics.Anosov.LinearShadowingExpansive.moser_structuralStability_lipschitzPerturbations`
  establish topological conjugacy with sharp bounded displacement `A.shadowingConst * ‖g‖`,
  uniqueness, and structural stability between two Lipschitz perturbations.
- `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hyperbolicToralMatrix`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hyperbolicToralSplittingOp`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hyperbolicToralHomeomorph`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.arnoldCatSplittingOp`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.hyperbolicDiagOp`,
  `PaperLib.Dynamics.Anosov.LinearShadowingExpansive.not_exists_hyperbolicSplittingOp_refl`:
  explicit $\mathrm{SL}(2, \mathbb{Z})$ hyperbolic toral automorphisms, descent to
  `Fin 2 → AddCircle 1`, Arnold's cat map, diagonal hyperbolic operators, and sharpness
  obstructions.

## References

- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, Lecture Notes in
  Mathematics **470**, Springer-Verlag, Berlin, 1975, `doi:10.1007/bfb0081279`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511809187`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Dynamics.Anosov.LinearShadowingExpansive

open Function Set Filter
open scoped Topology BoundedContinuousFunction NNReal Matrix

section SplittingOp

/-- A hyperbolic linear splitting operator on a real normed space `E`, bundling a continuous
linear automorphism `toEquiv`, an idempotent commuting projection `stableProj`, and a contraction
rate `rate ∈ (0, 1)` forward on the stable subspace and backward on the unstable subspace. -/
@[ext]
structure HyperbolicSplittingOp (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying continuous linear automorphism of `E`. -/
  toEquiv : E ≃L[ℝ] E
  /-- The bounded projection onto the stable subspace along the unstable subspace. -/
  stableProj : E →L[ℝ] E
  /-- The contraction rate forward on `E^s` and backward on `E^u`. -/
  rate : ℝ
  /-- Strict positivity `0 < rate`. -/
  rate_pos : 0 < rate
  /-- Strict sub-unit bound `rate < 1`. -/
  rate_lt_one : rate < 1
  /-- Idempotence `stableProj * stableProj = stableProj`. -/
  isIdempotent : IsIdempotentElem stableProj
  /-- Commutation `toEquiv * stableProj = stableProj * toEquiv`. -/
  commute : Commute (toEquiv : E →L[ℝ] E) stableProj
  /-- One-step forward contraction on the range of `stableProj`. -/
  norm_stable_le : ∀ v : E, ‖toEquiv (stableProj v)‖ ≤ rate * ‖stableProj v‖
  /-- One-step backward contraction on the kernel of `stableProj`. -/
  norm_unstable_le : ∀ v : E, ‖toEquiv.symm (v - stableProj v)‖ ≤ rate * ‖v - stableProj v‖

namespace HyperbolicSplittingOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma rate_nonneg (A : HyperbolicSplittingOp E) : 0 ≤ A.rate := A.rate_pos.le

@[simp]
lemma stableProj_comp_stableProj (A : HyperbolicSplittingOp E) (v : E) :
    A.stableProj (A.stableProj v) = A.stableProj v := DFunLike.congr_fun A.isIdempotent.eq v

@[simp]
lemma stableProj_sub_stableProj (A : HyperbolicSplittingOp E) (v : E) :
    A.stableProj (v - A.stableProj v) = 0 := by
  rw [map_sub, A.stableProj_comp_stableProj, sub_self]

lemma toEquiv_stableProj (A : HyperbolicSplittingOp E) (v : E) :
    A.toEquiv (A.stableProj v) = A.stableProj (A.toEquiv v) := DFunLike.congr_fun A.commute.eq v

lemma commute_symm (A : HyperbolicSplittingOp E) :
    Commute (A.toEquiv.symm : E →L[ℝ] E) A.stableProj :=
  ContinuousLinearMap.ext fun v ↦ A.toEquiv.injective <| by
    change A.toEquiv (A.toEquiv.symm (A.stableProj v)) =
      A.toEquiv (A.stableProj (A.toEquiv.symm v))
    rw [A.toEquiv.apply_symm_apply, A.toEquiv_stableProj, A.toEquiv.apply_symm_apply]

lemma symm_stableProj (A : HyperbolicSplittingOp E) (v : E) :
    A.toEquiv.symm (A.stableProj v) = A.stableProj (A.toEquiv.symm v) :=
  DFunLike.congr_fun A.commute_symm.eq v

private lemma pow_toCLM (T : E ≃L[ℝ] E) (n : ℕ) :
    ((T ^ n : E ≃L[ℝ] E) : E →L[ℝ] E) = (T : E →L[ℝ] E) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']; ext v
    change T ((T ^ n) v) = ((T : E →L[ℝ] E) * ((T : E →L[ℝ] E) ^ n)) v
    rw [mul_apply_eq_comp, ← ih]; rfl

lemma pow_stableProj (A : HyperbolicSplittingOp E) (n : ℕ) (v : E) :
    (A.toEquiv ^ n) (A.stableProj v) = A.stableProj ((A.toEquiv ^ n) v) := by
  have h := DFunLike.congr_fun (A.commute.pow_left n).eq v
  simpa only [mul_apply_eq_comp, ← pow_toCLM, ContinuousLinearEquiv.coe_coe] using h

lemma symm_pow_stableProj (A : HyperbolicSplittingOp E) (n : ℕ) (v : E) :
    (A.toEquiv.symm ^ n) (A.stableProj v) = A.stableProj ((A.toEquiv.symm ^ n) v) := by
  have h := DFunLike.congr_fun (A.commute_symm.pow_left n).eq v
  simpa only [mul_apply_eq_comp, ← pow_toCLM, ContinuousLinearEquiv.coe_coe] using h

/-- The stable subspace `E^s = range(stableProj)` of `A`. -/
@[expose] def stableSubspace (A : HyperbolicSplittingOp E) : Submodule ℝ E :=
  LinearMap.range (A.stableProj : E →ₗ[ℝ] E)

lemma stableSubspace_def (A : HyperbolicSplittingOp E) :
    A.stableSubspace = LinearMap.range (A.stableProj : E →ₗ[ℝ] E) := rfl

@[simp, grind =] lemma mem_stableSubspace_iff (A : HyperbolicSplittingOp E) {v : E} :
    v ∈ A.stableSubspace ↔ A.stableProj v = v := by
  rw [stableSubspace_def]
  exact ⟨by rintro ⟨w, rfl⟩; exact A.stableProj_comp_stableProj w, fun hv ↦ ⟨v, hv⟩⟩

/-- The unstable subspace `E^u = ker(stableProj)` of `A`. -/
@[expose] def unstableSubspace (A : HyperbolicSplittingOp E) : Submodule ℝ E :=
  LinearMap.ker (A.stableProj : E →ₗ[ℝ] E)

lemma unstableSubspace_def (A : HyperbolicSplittingOp E) :
    A.unstableSubspace = LinearMap.ker (A.stableProj : E →ₗ[ℝ] E) := rfl

@[simp, grind =] lemma mem_unstableSubspace_iff (A : HyperbolicSplittingOp E) {v : E} :
    v ∈ A.unstableSubspace ↔ A.stableProj v = 0 := Iff.rfl

/-- Complementary splitting `E = E^s ⊕ E^u` into stable and unstable subspaces. -/
theorem isCompl_stable_unstable (A : HyperbolicSplittingOp E) :
    IsCompl A.stableSubspace A.unstableSubspace := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]; ext v
    simp only [Submodule.mem_inf, mem_stableSubspace_iff, mem_unstableSubspace_iff,
      Submodule.mem_bot]
    exact ⟨fun ⟨hs, hu⟩ ↦ hs.symm.trans hu, fun h ↦ by subst h; simp⟩
  · rw [codisjoint_iff, eq_top_iff]; intro v _; rw [← add_sub_cancel (A.stableProj v) v]
    exact Submodule.add_mem_sup ((mem_stableSubspace_iff A).mpr (A.stableProj_comp_stableProj v))
      ((mem_unstableSubspace_iff A).mpr (A.stableProj_sub_stableProj v))

/-- Forward invariance of `A.stableSubspace` under `A.toEquiv`. -/
theorem mapsTo_stable (A : HyperbolicSplittingOp E) :
    Set.MapsTo A.toEquiv A.stableSubspace A.stableSubspace := fun v hv ↦ by
  rw [SetLike.mem_coe, mem_stableSubspace_iff] at hv ⊢; rw [← A.toEquiv_stableProj, hv]

/-- Backward invariance of `A.stableSubspace` under `A.toEquiv.symm`. -/
theorem mapsTo_symm_stable (A : HyperbolicSplittingOp E) :
    Set.MapsTo A.toEquiv.symm A.stableSubspace A.stableSubspace := fun v hv ↦ by
  rw [SetLike.mem_coe, mem_stableSubspace_iff] at hv ⊢; rw [← A.symm_stableProj, hv]

/-- Forward invariance of `A.unstableSubspace` under `A.toEquiv`. -/
theorem mapsTo_unstable (A : HyperbolicSplittingOp E) :
    Set.MapsTo A.toEquiv A.unstableSubspace A.unstableSubspace := fun v hv ↦ by
  rw [SetLike.mem_coe, mem_unstableSubspace_iff] at hv ⊢
  rw [← A.toEquiv_stableProj, hv, map_zero]

/-- Backward invariance of `A.unstableSubspace` under `A.toEquiv.symm`. -/
theorem mapsTo_symm_unstable (A : HyperbolicSplittingOp E) :
    Set.MapsTo A.toEquiv.symm A.unstableSubspace A.unstableSubspace := fun v hv ↦ by
  rw [SetLike.mem_coe, mem_unstableSubspace_iff] at hv ⊢
  rw [← A.symm_stableProj, hv, map_zero]

/-- Iterated forward exponential contraction on `A.stableProj v`. -/
theorem norm_pow_stable_le (A : HyperbolicSplittingOp E) (n : ℕ) (v : E) :
    ‖(A.toEquiv ^ n) (A.stableProj v)‖ ≤ A.rate ^ n * ‖A.stableProj v‖ := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    have hcomm : A.stableProj ((A.toEquiv ^ n) (A.stableProj v)) =
        (A.toEquiv ^ n) (A.stableProj v) := by
      rw [← A.pow_stableProj, A.stableProj_comp_stableProj]
    calc ‖(A.toEquiv ^ (n + 1)) (A.stableProj v)‖
        = ‖A.toEquiv ((A.toEquiv ^ n) (A.stableProj v))‖ := by rw [pow_succ']; rfl
      _ = ‖A.toEquiv (A.stableProj ((A.toEquiv ^ n) (A.stableProj v)))‖ := by rw [hcomm]
      _ ≤ A.rate * ‖A.stableProj ((A.toEquiv ^ n) (A.stableProj v))‖ := A.norm_stable_le _
      _ = A.rate * ‖(A.toEquiv ^ n) (A.stableProj v)‖ := by rw [hcomm]
      _ ≤ A.rate * (A.rate ^ n * ‖A.stableProj v‖) := mul_le_mul_of_nonneg_left ih A.rate_nonneg
      _ = A.rate ^ (n + 1) * ‖A.stableProj v‖ := by ring

/-- Iterated forward exponential contraction for vectors in `A.stableSubspace`. -/
theorem norm_pow_le_of_mem_stableSubspace (A : HyperbolicSplittingOp E) (n : ℕ) {v : E}
    (hv : v ∈ A.stableSubspace) : ‖(A.toEquiv ^ n) v‖ ≤ A.rate ^ n * ‖v‖ := by
  rw [mem_stableSubspace_iff] at hv; simpa only [hv] using A.norm_pow_stable_le n v

/-- Iterated backward exponential contraction on `v - A.stableProj v`. -/
theorem norm_symm_pow_unstable_le (A : HyperbolicSplittingOp E) (n : ℕ) (v : E) :
    ‖(A.toEquiv.symm ^ n) (v - A.stableProj v)‖ ≤ A.rate ^ n * ‖v - A.stableProj v‖ := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    set u : E := (A.toEquiv.symm ^ n) (v - A.stableProj v)
    have hu_proj : A.stableProj u = 0 := by
      dsimp [u]; rw [← A.symm_pow_stableProj, A.stableProj_sub_stableProj, map_zero]
    have hu_sub : u - A.stableProj u = u := by rw [hu_proj, sub_zero]
    calc ‖(A.toEquiv.symm ^ (n + 1)) (v - A.stableProj v)‖
        = ‖A.toEquiv.symm u‖ := by rw [pow_succ']; rfl
      _ = ‖A.toEquiv.symm (u - A.stableProj u)‖ := by rw [hu_sub]
      _ ≤ A.rate * ‖u - A.stableProj u‖ := A.norm_unstable_le u
      _ = A.rate * ‖u‖ := by rw [hu_sub]
      _ ≤ A.rate * (A.rate ^ n * ‖v - A.stableProj v‖) :=
          mul_le_mul_of_nonneg_left ih A.rate_nonneg
      _ = A.rate ^ (n + 1) * ‖v - A.stableProj v‖ := by ring

/-- Iterated backward exponential contraction for vectors in `A.unstableSubspace`. -/
theorem norm_symm_pow_le_of_mem_unstableSubspace (A : HyperbolicSplittingOp E) (n : ℕ) {v : E}
    (hv : v ∈ A.unstableSubspace) : ‖(A.toEquiv.symm ^ n) v‖ ≤ A.rate ^ n * ‖v‖ := by
  rw [mem_unstableSubspace_iff] at hv
  simpa only [hv, sub_zero] using A.norm_symm_pow_unstable_le n v

/-- Uniform projection bound `max 1 (max ‖A.stableProj‖ ‖1 - A.stableProj‖) ≥ 1`. -/
@[expose] noncomputable def projBound (A : HyperbolicSplittingOp E) : ℝ :=
  max 1 (max ‖A.stableProj‖ ‖1 - A.stableProj‖)

lemma projBound_def (A : HyperbolicSplittingOp E) :
    A.projBound = max 1 (max ‖A.stableProj‖ ‖1 - A.stableProj‖) := rfl

lemma one_le_projBound (A : HyperbolicSplittingOp E) : 1 ≤ A.projBound := le_max_left _ _

lemma projBound_pos (A : HyperbolicSplittingOp E) : 0 < A.projBound :=
  zero_lt_one.trans_le A.one_le_projBound

lemma norm_stableProj_le_projBound (A : HyperbolicSplittingOp E) :
    ‖A.stableProj‖ ≤ A.projBound := (le_max_left _ _).trans (le_max_right _ _)

lemma norm_one_sub_stableProj_le_projBound (A : HyperbolicSplittingOp E) :
    ‖1 - A.stableProj‖ ≤ A.projBound := (le_max_right _ _).trans (le_max_right _ _)

lemma norm_stableProj_apply_le (A : HyperbolicSplittingOp E) (v : E) :
    ‖A.stableProj v‖ ≤ A.projBound * ‖v‖ :=
  (A.stableProj.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right A.norm_stableProj_le_projBound (norm_nonneg v))

lemma norm_sub_stableProj_apply_le (A : HyperbolicSplittingOp E) (v : E) :
    ‖v - A.stableProj v‖ ≤ A.projBound * ‖v‖ := by
  rw [show v - A.stableProj v = (1 - A.stableProj) v by rw [sub_apply, one_apply_eq_self]]
  exact ((1 - A.stableProj).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right A.norm_one_sub_stableProj_le_projBound (norm_nonneg v))

/-- Linear shadowing constant `A.projBound * (1 + A.rate) / (1 - A.rate)`. -/
@[expose] noncomputable def shadowingConst (A : HyperbolicSplittingOp E) : ℝ :=
  A.projBound * (1 + A.rate) / (1 - A.rate)

lemma shadowingConst_def (A : HyperbolicSplittingOp E) :
    A.shadowingConst = A.projBound * (1 + A.rate) / (1 - A.rate) := rfl

lemma shadowingConst_pos (A : HyperbolicSplittingOp E) : 0 < A.shadowingConst := by
  rw [shadowingConst_def]
  exact div_pos (mul_pos A.projBound_pos (by linarith [A.rate_pos])) (sub_pos.mpr A.rate_lt_one)

lemma one_le_shadowingConst (A : HyperbolicSplittingOp E) : 1 ≤ A.shadowingConst := by
  rw [shadowingConst_def, le_div_iff₀ (sub_pos.mpr A.rate_lt_one), one_mul]
  nlinarith [A.one_le_projBound, A.rate_pos]

private lemma toDichotomy (A : HyperbolicSplittingOp E) :
    Dynamics.HasDiscreteDichotomyWith A.toEquiv A.stableProj A.projBound A.rate := by
  rw [Dynamics.hasDiscreteDichotomyWith_iff]
  refine ⟨A.isIdempotent, A.commute, A.one_le_projBound, A.rate_pos, A.rate_lt_one,
    fun n v ↦ ?_, fun n v ↦ ?_⟩
  · calc ‖(A.toEquiv ^ n) (A.stableProj v)‖ ≤ A.rate ^ n * ‖A.stableProj v‖ :=
          A.norm_pow_stable_le n v
      _ ≤ A.rate ^ n * (A.projBound * ‖v‖) :=
          mul_le_mul_of_nonneg_left (A.norm_stableProj_apply_le v) (pow_nonneg A.rate_nonneg n)
      _ = A.projBound * A.rate ^ n * ‖v‖ := by ring
  · calc ‖(A.toEquiv.symm ^ n) (v - A.stableProj v)‖ ≤ A.rate ^ n * ‖v - A.stableProj v‖ :=
          A.norm_symm_pow_unstable_le n v
      _ ≤ A.rate ^ n * (A.projBound * ‖v‖) :=
          mul_le_mul_of_nonneg_left (A.norm_sub_stableProj_apply_le v) (pow_nonneg A.rate_nonneg n)
      _ = A.projBound * A.rate ^ n * ‖v‖ := by ring

/-- Time-reversal duality swapping stable and unstable subspaces and inverting `toEquiv`. -/
@[expose] def symm (A : HyperbolicSplittingOp E) : HyperbolicSplittingOp E where
  toEquiv := A.toEquiv.symm
  stableProj := 1 - A.stableProj
  rate := A.rate
  rate_pos := A.rate_pos
  rate_lt_one := A.rate_lt_one
  isIdempotent := A.isIdempotent.one_sub
  commute := (Commute.one_right _).sub_right A.commute_symm
  norm_stable_le := fun v ↦ by
    rw [show (1 - A.stableProj) v = v - A.stableProj v by rw [sub_apply, one_apply_eq_self]]
    exact A.norm_unstable_le v
  norm_unstable_le := fun v ↦ by
    rw [show v - (1 - A.stableProj) v = A.stableProj v by
      rw [sub_apply, one_apply_eq_self, sub_sub_cancel]]
    exact A.norm_stable_le v

@[simp] lemma symm_toEquiv (A : HyperbolicSplittingOp E) : A.symm.toEquiv = A.toEquiv.symm := rfl

@[simp] lemma symm_stableProj_eq (A : HyperbolicSplittingOp E) :
    A.symm.stableProj = 1 - A.stableProj := rfl

@[simp] lemma symm_rate (A : HyperbolicSplittingOp E) : A.symm.rate = A.rate := rfl

@[simp] lemma symm_symm (A : HyperbolicSplittingOp E) : A.symm.symm = A := by ext <;> simp [symm]

@[simp] lemma symm_stableSubspace (A : HyperbolicSplittingOp E) :
    A.symm.stableSubspace = A.unstableSubspace := by
  ext v; simp [mem_stableSubspace_iff, mem_unstableSubspace_iff, sub_eq_self]

@[simp] lemma symm_unstableSubspace (A : HyperbolicSplittingOp E) :
    A.symm.unstableSubspace = A.stableSubspace := by
  ext v
  simp only [mem_unstableSubspace_iff, symm_stableProj_eq, sub_apply, one_apply_eq_self,
    sub_eq_zero, mem_stableSubspace_iff]
  exact eq_comm

@[simp] lemma symm_projBound (A : HyperbolicSplittingOp E) : A.symm.projBound = A.projBound := by
  rw [projBound_def, projBound_def, symm_stableProj_eq, sub_sub_cancel, max_comm ‖1 - A.stableProj‖]

@[simp] lemma symm_shadowingConst (A : HyperbolicSplittingOp E) :
    A.symm.shadowingConst = A.shadowingConst := by
  rw [shadowingConst_def, shadowingConst_def, symm_projBound, symm_rate]

/-- Direct product of two hyperbolic linear splitting operators on `E × F`. -/
@[expose] def prod (A : HyperbolicSplittingOp E) (B : HyperbolicSplittingOp F) :
    HyperbolicSplittingOp (E × F) where
  toEquiv := A.toEquiv.prodCongr B.toEquiv
  stableProj := A.stableProj.prodMap B.stableProj
  rate := max A.rate B.rate
  rate_pos := lt_of_lt_of_le A.rate_pos (le_max_left _ _)
  rate_lt_one := max_lt A.rate_lt_one B.rate_lt_one
  isIdempotent := ContinuousLinearMap.ext fun p ↦
    Prod.ext (A.stableProj_comp_stableProj p.1) (B.stableProj_comp_stableProj p.2)
  commute := ContinuousLinearMap.ext fun p ↦
    Prod.ext (A.toEquiv_stableProj p.1) (B.toEquiv_stableProj p.2)
  norm_stable_le := fun p ↦ by
    change ‖(A.toEquiv (A.stableProj p.1), B.toEquiv (B.stableProj p.2))‖ ≤
      max A.rate B.rate * ‖(A.stableProj p.1, B.stableProj p.2)‖
    rw [Prod.norm_def, Prod.norm_def]
    have h := le_trans A.rate_nonneg (le_max_left A.rate B.rate)
    exact max_le
      ((A.norm_stable_le p.1).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (norm_nonneg _) h))
      ((B.norm_stable_le p.2).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (norm_nonneg _) h))
  norm_unstable_le := fun p ↦ by
    change ‖(A.toEquiv.symm (p.1 - A.stableProj p.1), B.toEquiv.symm (p.2 - B.stableProj p.2))‖ ≤
      max A.rate B.rate * ‖(p.1 - A.stableProj p.1, p.2 - B.stableProj p.2)‖
    rw [Prod.norm_def, Prod.norm_def]
    have h := le_trans A.rate_nonneg (le_max_left A.rate B.rate)
    exact max_le
      ((A.norm_unstable_le p.1).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (norm_nonneg _) h))
      ((B.norm_unstable_le p.2).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (norm_nonneg _) h))

@[simp] lemma prod_toEquiv (A : HyperbolicSplittingOp E) (B : HyperbolicSplittingOp F) :
    (A.prod B).toEquiv = A.toEquiv.prodCongr B.toEquiv := rfl

@[simp] lemma prod_stableProj (A : HyperbolicSplittingOp E) (B : HyperbolicSplittingOp F) :
    (A.prod B).stableProj = A.stableProj.prodMap B.stableProj := rfl

@[simp] lemma prod_rate (A : HyperbolicSplittingOp E) (B : HyperbolicSplittingOp F) :
    (A.prod B).rate = max A.rate B.rate := rfl

/-- Conjugation of `A : HyperbolicSplittingOp E` by `e : E ≃ₗᵢ[ℝ] F`. -/
@[expose] def conj (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) : HyperbolicSplittingOp F where
  toEquiv := e.toContinuousLinearEquiv.symm.trans (A.toEquiv.trans e.toContinuousLinearEquiv)
  stableProj := (e : E →L[ℝ] F).comp (A.stableProj.comp (e.symm : F →L[ℝ] E))
  rate := A.rate
  rate_pos := A.rate_pos
  rate_lt_one := A.rate_lt_one
  isIdempotent := ContinuousLinearMap.ext fun w ↦ by
    change e (A.stableProj (e.symm (e (A.stableProj (e.symm w))))) = e (A.stableProj (e.symm w))
    rw [e.symm_apply_apply, A.stableProj_comp_stableProj]
  commute := ContinuousLinearMap.ext fun w ↦ by
    change e (A.toEquiv (e.symm (e (A.stableProj (e.symm w))))) =
      e (A.stableProj (e.symm (e (A.toEquiv (e.symm w)))))
    rw [e.symm_apply_apply, e.symm_apply_apply, A.toEquiv_stableProj]
  norm_stable_le := fun w ↦ by
    change ‖e (A.toEquiv (e.symm (e (A.stableProj (e.symm w)))))‖ ≤
      A.rate * ‖e (A.stableProj (e.symm w))‖
    rw [e.symm_apply_apply, e.norm_map, e.norm_map]; exact A.norm_stable_le (e.symm w)
  norm_unstable_le := fun w ↦ by
    have hsub : w - ((e : E →L[ℝ] F).comp (A.stableProj.comp (e.symm : F →L[ℝ] E))) w =
        e (e.symm w - A.stableProj (e.symm w)) := by
      change w - e (A.stableProj (e.symm w)) = e (e.symm w - A.stableProj (e.symm w))
      rw [map_sub, e.apply_symm_apply]
    have hinv : (e.toContinuousLinearEquiv.symm.trans
        (A.toEquiv.trans e.toContinuousLinearEquiv)).symm
        (e (e.symm w - A.stableProj (e.symm w))) =
        e (A.toEquiv.symm (e.symm w - A.stableProj (e.symm w))) := by
      change e (A.toEquiv.symm (e.symm (e (e.symm w - A.stableProj (e.symm w))))) = _
      rw [e.symm_apply_apply]
    rw [hsub, hinv, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact A.norm_unstable_le (e.symm w)

@[simp] lemma conj_toEquiv (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) (w : F) :
    (A.conj e).toEquiv w = e (A.toEquiv (e.symm w)) := rfl

@[simp] lemma conj_toEquiv_symm (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) (w : F) :
    (A.conj e).toEquiv.symm w = e (A.toEquiv.symm (e.symm w)) := rfl

@[simp] lemma conj_stableProj (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) (w : F) :
    (A.conj e).stableProj w = e (A.stableProj (e.symm w)) := rfl

@[simp] lemma conj_rate (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) :
    (A.conj e).rate = A.rate := rfl

@[simp] lemma conj_projBound (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) :
    (A.conj e).projBound = A.projBound := by
  have hP : ‖(A.conj e).stableProj‖ = ‖A.stableProj‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    · rw [conj_stableProj, LinearIsometryEquiv.norm_map, ← e.symm.norm_map w]
      exact A.stableProj.le_opNorm (e.symm w)
    · have hv := (A.conj e).stableProj.le_opNorm (e v)
      rwa [conj_stableProj, e.symm_apply_apply, e.norm_map, e.norm_map] at hv
  have hQ : ‖1 - (A.conj e).stableProj‖ = ‖1 - A.stableProj‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    · rw [sub_apply, one_apply_eq_self, conj_stableProj,
        ← e.apply_symm_apply w, ← map_sub, e.norm_map, e.apply_symm_apply, ← e.symm.norm_map w]
      simpa only [sub_apply, one_apply_eq_self] using (1 - A.stableProj).le_opNorm (e.symm w)
    · have hv := (1 - (A.conj e).stableProj).le_opNorm (e v)
      rw [sub_apply, one_apply_eq_self, conj_stableProj,
        e.symm_apply_apply, ← map_sub, e.norm_map, e.norm_map] at hv
      simpa only [sub_apply, one_apply_eq_self] using hv
  rw [projBound_def, projBound_def, hP, hQ]

@[simp] lemma conj_shadowingConst (A : HyperbolicSplittingOp E) (e : E ≃ₗᵢ[ℝ] F) :
    (A.conj e).shadowingConst = A.shadowingConst := by
  rw [shadowingConst_def, shadowingConst_def, conj_projBound, conj_rate]

end HyperbolicSplittingOp

end SplittingOp

section BowenShadowing

/-- A bi-infinite sequence `ξ : ℤ → X` is a `δ`-pseudo-orbit for `f : X → X` if
`dist (f (ξ n)) (ξ (n + 1)) ≤ δ` for every `n : ℤ`. -/
@[expose]
def IsDeltaPseudoOrbit {X : Type*} [PseudoMetricSpace X] (f : X → X) (δ : ℝ) (ξ : ℤ → X) :
    Prop :=
  ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) ≤ δ

lemma isDeltaPseudoOrbit_def {X : Type*} [PseudoMetricSpace X] (f : X → X) (δ : ℝ) (ξ : ℤ → X) :
    IsDeltaPseudoOrbit f δ ξ = (∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) ≤ δ) := rfl

@[grind =]
lemma isDeltaPseudoOrbit_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} {δ : ℝ} {ξ : ℤ → X} :
    IsDeltaPseudoOrbit f δ ξ ↔ ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) ≤ δ := Iff.rfl

/-- Monotonicity of `IsDeltaPseudoOrbit` in `δ`. -/
lemma IsDeltaPseudoOrbit.mono {X : Type*} [PseudoMetricSpace X] {f : X → X} {δ₁ δ₂ : ℝ}
    {ξ : ℤ → X} (h : IsDeltaPseudoOrbit f δ₁ ξ) (hle : δ₁ ≤ δ₂) :
    IsDeltaPseudoOrbit f δ₂ ξ := fun n ↦ (h n).trans hle

/-- A `0`-pseudo-orbit in a metric space is an exact bi-infinite orbit. -/
lemma isDeltaPseudoOrbit_zero_iff {X : Type*} [MetricSpace X] {f : X → X} {ξ : ℤ → X} :
    IsDeltaPseudoOrbit f 0 ξ ↔ ∀ n : ℤ, f (ξ n) = ξ (n + 1) := by
  simp [isDeltaPseudoOrbit_iff, dist_le_zero]

/-- A sequence `x : ℤ → X` is a true orbit for `f` if `f (x n) = x (n + 1)` for all `n : ℤ`. -/
@[expose]
def IsTrueOrbit {X : Type*} (f : X → X) (x : ℤ → X) : Prop := ∀ n : ℤ, f (x n) = x (n + 1)

lemma isTrueOrbit_def {X : Type*} (f : X → X) (x : ℤ → X) :
    IsTrueOrbit f x = (∀ n : ℤ, f (x n) = x (n + 1)) := rfl

@[grind =]
lemma isTrueOrbit_iff {X : Type*} {f : X → X} {x : ℤ → X} :
    IsTrueOrbit f x ↔ ∀ n : ℤ, f (x n) = x (n + 1) := Iff.rfl

lemma isDeltaPseudoOrbit_zero_iff_isTrueOrbit {X : Type*} [MetricSpace X]
    {f : X → X} {ξ : ℤ → X} : IsDeltaPseudoOrbit f 0 ξ ↔ IsTrueOrbit f ξ :=
  isDeltaPseudoOrbit_zero_iff

lemma IsTrueOrbit.isDeltaPseudoOrbit {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {δ : ℝ} {x : ℤ → X} (hx : IsTrueOrbit f x) (hδ : 0 ≤ δ) :
    IsDeltaPseudoOrbit f δ x := fun n ↦ by rw [hx n, dist_self]; exact hδ

lemma isTrueOrbit_homeomorph_zpow {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x₀ : X) :
    IsTrueOrbit (⇑f) (fun n : ℤ ↦ (f ^ n) x₀) := fun n ↦ by
  change f ((f ^ n) x₀) = (f ^ (n + 1)) x₀
  rw [add_comm n 1, zpow_add, zpow_one, Homeomorph.mul_apply]

lemma IsTrueOrbit.homeomorph_zpow_apply {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    {x : ℤ → X} (hx : IsTrueOrbit (⇑f) x) (n : ℤ) : x n = (f ^ n) (x 0) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← hx (k : ℤ), ih, add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply]
  | pred k ih =>
    have hstep := hx (-((k + 1 : ℕ) : ℤ))
    rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hstep
    apply f.injective
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, hstep, ih,
      ← Homeomorph.mul_apply, ← zpow_one_add,
      show (1 : ℤ) + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring]

private lemma shadowingFactor_eq_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : HyperbolicSplittingOp E) (L : ℝ≥0) :
    A.projBound * (1 + A.rate) /
        ((1 - A.rate) * (1 - A.projBound * (1 + A.rate) / (1 - A.rate) * (L : ℝ))) =
      A.shadowingConst / (1 - A.shadowingConst * (L : ℝ)) := by
  rw [HyperbolicSplittingOp.shadowingConst_def, div_div]

/-- Bowen bi-infinite shadowing theorem for Lipschitz perturbations of a hyperbolic linear
splitting operator: every `δ`-pseudo-orbit `ξ` is uniquely shadowed by a true orbit `x` at
bounded distance, with bound `‖x n - ξ n‖ ≤ A.shadowingConst / (1 - A.shadowingConst * L) * δ`. -/
theorem bowenShadowing_uniqueOrbit_of_pseudoOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.shadowingConst * (L : ℝ) < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {ξ : ℤ → E}
    (hξ : IsDeltaPseudoOrbit (fun v ↦ A.toEquiv v + g v) δ ξ) :
    ∃ x : ℤ → E, IsTrueOrbit (fun v ↦ A.toEquiv v + g v) x ∧
      Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) ∧
      (∀ n : ℤ, ‖x n - ξ n‖ ≤ A.shadowingConst / (1 - A.shadowingConst * (L : ℝ)) * δ) ∧
      (∀ y : ℤ → E, IsTrueOrbit (fun v ↦ A.toEquiv v + g v) y →
        Bornology.IsBounded (Set.range fun n : ℤ ↦ y n - ξ n) → y = x) := by
  have hκ' : A.projBound * (1 + A.rate) / (1 - A.rate) * (L : ℝ) < 1 := by
    simpa [HyperbolicSplittingOp.shadowingConst_def] using hκ
  have hξ' : ∀ n : ℤ, ‖Dynamics.perturbedHyperbolicMap A.toEquiv g (ξ (n - 1)) - ξ n‖ ≤ δ :=
    fun n ↦ by simpa [sub_add_cancel, dist_eq_norm] using hξ (n - 1)
  have huniq := Dynamics.existsUnique_lipschitzShadowingOrbit A.toDichotomy hg hκ' hξ'
  have hbd := Dynamics.norm_lipschitzShadowingOrbit_sub_le A.toDichotomy hg hκ' hδ hξ'
  let x := Dynamics.lipschitzShadowingOrbit A.toDichotomy hg hκ' hξ'
  have hx_orbit : IsTrueOrbit (fun v ↦ A.toEquiv v + g v) x := fun n ↦ by
    simpa [Dynamics.perturbedHyperbolicMap_apply] using
      (Dynamics.lipschitzShadowingOrbit_add_one A.toDichotomy hg hκ' hξ' n).symm
  have hx_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) :=
    Dynamics.isBounded_lipschitzShadowingOrbit_sub A.toDichotomy hg hκ' hξ'
  refine ⟨x, hx_orbit, hx_bd, fun n ↦ ?_, fun y hy_orbit hy_bd ↦ ?_⟩
  · rw [← shadowingFactor_eq_div A L]; exact hbd n
  · exact huniq.unique ⟨hy_bd, fun n ↦ by simpa [sub_add_cancel] using (hy_orbit (n - 1)).symm⟩
      ⟨hx_bd, Dynamics.lipschitzShadowingOrbit_step A.toDichotomy hg hκ' hξ'⟩

/-- Unique existence formulation of Bowen bi-infinite shadowing for `A.toEquiv + g`. -/
theorem existsUnique_bowenShadowingOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.shadowingConst * (L : ℝ) < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {ξ : ℤ → E}
    (hξ : IsDeltaPseudoOrbit (fun v ↦ A.toEquiv v + g v) δ ξ) :
    ∃! x : ℤ → E, IsTrueOrbit (fun v ↦ A.toEquiv v + g v) x ∧
      Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) := by
  obtain ⟨x, hx_o, hx_b, _, hx_u⟩ := bowenShadowing_uniqueOrbit_of_pseudoOrbit A hg hκ hδ hξ
  exact ⟨x, ⟨hx_o, hx_b⟩, fun y ⟨hy_o, hy_b⟩ ↦ hx_u y hy_o hy_b⟩

/-- Linear Bowen shadowing theorem (`g = 0`): every `δ`-pseudo-orbit for `A.toEquiv` is uniquely
shadowed by a true orbit `x` within `A.shadowingConst * δ`. -/
theorem bowenShadowing_linear_uniqueOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {δ : ℝ} (hδ : 0 ≤ δ) {ξ : ℤ → E}
    (hξ : IsDeltaPseudoOrbit A.toEquiv δ ξ) :
    ∃ x : ℤ → E, IsTrueOrbit A.toEquiv x ∧
      Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) ∧
      (∀ n : ℤ, ‖x n - ξ n‖ ≤ A.shadowingConst * δ) ∧
      (∀ y : ℤ → E, IsTrueOrbit A.toEquiv y →
        Bornology.IsBounded (Set.range fun n : ℤ ↦ y n - ξ n) → y = x) := by
  have hg : LipschitzWith (0 : ℝ≥0) (fun _ : E ↦ (0 : E)) := LipschitzWith.const' 0
  have hκ : A.shadowingConst * ((0 : ℝ≥0) : ℝ) < 1 := by simp
  obtain ⟨x, hx_o, hx_b, hx_n, hx_u⟩ :=
    bowenShadowing_uniqueOrbit_of_pseudoOrbit A hg hκ hδ (by simpa only [add_zero] using hξ)
  refine ⟨x, by simpa only [isTrueOrbit_iff, add_zero] using hx_o, hx_b,
    fun n ↦ by simpa using hx_n n,
    fun y hy_o hy_b ↦ hx_u y (by simpa only [isTrueOrbit_iff, add_zero] using hy_o) hy_b⟩

/-- Epsilon-delta Bowen shadowing theorem: for every `ε > 0`, there exists `δ > 0` such that
every `δ`-pseudo-orbit of `A.toEquiv + g` is uniquely `ε`-shadowed by a true orbit. -/
theorem bowenShadowing_eps_delta
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.shadowingConst * (L : ℝ) < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → E, IsDeltaPseudoOrbit (fun v ↦ A.toEquiv v + g v) δ ξ →
      ∃ x : ℤ → E, IsTrueOrbit (fun v ↦ A.toEquiv v + g v) x ∧
        Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) ∧
        (∀ n : ℤ, ‖x n - ξ n‖ ≤ ε) ∧
        (∀ y : ℤ → E, IsTrueOrbit (fun v ↦ A.toEquiv v + g v) y →
          Bornology.IsBounded (Set.range fun n : ℤ ↦ y n - ξ n) → y = x) := by
  intro ε hε
  have hsc_pos : 0 < A.shadowingConst := A.shadowingConst_pos
  have hden_pos : 0 < 1 - A.shadowingConst * (L : ℝ) := sub_pos.mpr hκ
  let δ : ℝ := ε * (1 - A.shadowingConst * (L : ℝ)) / A.shadowingConst
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hden_pos) hsc_pos
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨x, hx_o, hx_b, hx_n, hx_u⟩ :=
    bowenShadowing_uniqueOrbit_of_pseudoOrbit A hg hκ hδ_pos.le hξ
  have hbound_eq : A.shadowingConst / (1 - A.shadowingConst * (L : ℝ)) * δ = ε := by
    dsimp [δ]; field_simp [hsc_pos.ne', hden_pos.ne']
  exact ⟨x, hx_o, hx_b, fun n ↦ (hx_n n).trans_eq hbound_eq, hx_u⟩

/-- Periodic closing for Bowen shadowing: if `ξ` is `p`-periodic, then its unique shadowing true
orbit `x` is also `p`-periodic. -/
theorem bowenShadowing_periodic_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.shadowingConst * (L : ℝ) < 1)
    {ξ x : ℤ → E} (hx_o : IsTrueOrbit (fun v ↦ A.toEquiv v + g v) x)
    (hx_b : Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n))
    {p : ℤ} (hper : ∀ n : ℤ, ξ (n + p) = ξ n) : ∀ n : ℤ, x (n + p) = x n := by
  have hx_self_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - x n) :=
    (Bornology.isBounded_singleton (x := (0 : E))).subset (by rintro _ ⟨n, rfl⟩; simp)
  let x' : ℤ → E := fun n ↦ x (n + p)
  have hx'_o : IsTrueOrbit (fun v ↦ A.toEquiv v + g v) x' := fun n ↦ by
    dsimp [x']; rw [show n + 1 + p = (n + p) + 1 by ring]; exact hx_o (n + p)
  have hx'_b : Bornology.IsBounded (Set.range fun n : ℤ ↦ x' n - x n) := by
    obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.mp hx_b
    refine Metric.isBounded_range_iff.mpr ⟨2 * B, fun m n ↦ ?_⟩
    have hdiff : ∀ k : ℤ, ‖x' k - x k‖ ≤ B := fun k ↦ by
      have hk := hB (k + p) k; rw [dist_eq_norm] at hk
      have heq : x' k - x k = (x (k + p) - ξ (k + p)) - (x k - ξ k) := by
        dsimp [x']; rw [hper k]; abel
      rwa [heq]
    exact (dist_le_norm_add_norm _ _).trans
      ((add_le_add (hdiff m) (hdiff n)).trans_eq (two_mul B).symm)
  obtain ⟨z, _, _, _, hz_u⟩ :=
    bowenShadowing_uniqueOrbit_of_pseudoOrbit A hg hκ le_rfl (hx_o.isDeltaPseudoOrbit le_rfl)
  exact congrFun ((hz_u x' hx'_o hx'_b).trans (hz_u x hx_o hx_self_bd).symm)

end BowenShadowing

section UniformExpansiveness

/-- Metric two-sided expansivity of `f : X ≃ₜ X` with expansivity constant `c > 0`. -/
@[expose]
def IsTwoSidedExpansiveConst {X : Type*} [PseudoMetricSpace X] (c : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < c ∧ ∀ x y : X, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y

lemma isTwoSidedExpansiveConst_def {X : Type*} [PseudoMetricSpace X] (c : ℝ) (f : X ≃ₜ X) :
    IsTwoSidedExpansiveConst c f =
      (0 < c ∧ ∀ x y : X, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y) := rfl

@[grind =]
lemma isTwoSidedExpansiveConst_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveConst c f ↔
      0 < c ∧ ∀ x y : X, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y := Iff.rfl

private lemma isTwoSidedExpansiveConst_symm_of {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} {f : X ≃ₜ X} (h : IsTwoSidedExpansiveConst c f) :
    IsTwoSidedExpansiveConst c f.symm := by
  refine ⟨h.1, fun x y hxy ↦ h.2 x y fun n ↦ ?_⟩
  have hneg := hxy (-n); have hs : f.symm = f⁻¹ := rfl
  rwa [hs, inv_zpow, ← zpow_neg, neg_neg] at hneg

/-- Inversion invariance of `IsTwoSidedExpansiveConst`. -/
lemma isTwoSidedExpansiveConst_symm_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveConst c f.symm ↔ IsTwoSidedExpansiveConst c f :=
  ⟨isTwoSidedExpansiveConst_symm_of, isTwoSidedExpansiveConst_symm_of⟩

private lemma isTwoSidedExpansiveConst_iff_isTwoSidedExpansiveWith {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveConst c f ↔ Dynamics.IsTwoSidedExpansiveWith c f := by
  rw [isTwoSidedExpansiveConst_iff, Dynamics.isTwoSidedExpansiveWith_iff]

lemma IsTwoSidedExpansiveConst.mono {X : Type*} [PseudoMetricSpace X] {c₁ c₂ : ℝ} {f : X ≃ₜ X}
    (h : IsTwoSidedExpansiveConst c₂ f) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    IsTwoSidedExpansiveConst c₁ f := ⟨hc₁, fun x y hxy ↦ h.2 x y fun n ↦ (hxy n).trans hle⟩

private lemma cle_zpow_neg_natCast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (k : ℕ) : T ^ (-(k : ℤ)) = T.symm ^ k := by
  have hs : T.symm = T⁻¹ := rfl; rw [hs, zpow_neg, zpow_natCast, inv_pow]

private lemma cle_zpow_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (n : ℤ) (x y : E) : (T ^ n) (x - y) = (T ^ n) x - (T ^ n) y := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact (T ^ m).map_sub x y
  | negSucc m =>
    change (T ^ (-((m + 1 : ℕ) : ℤ))) (x - y) =
      (T ^ (-((m + 1 : ℕ) : ℤ))) x - (T ^ (-((m + 1 : ℕ) : ℤ))) y
    rw [cle_zpow_neg_natCast T (m + 1)]; exact (T.symm ^ (m + 1)).map_sub x y

private lemma cle_symm_pow_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (n : ℕ) (v : E) :
    (T.symm ^ n) ((T ^ n) v) = v ∧ (T ^ n) ((T.symm ^ n) v) = v := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor
    · rw [pow_succ, pow_succ']; change (T.symm ^ n) (T.symm (T ((T ^ n) v))) = v
      rw [T.symm_apply_apply, ih.1]
    · rw [pow_succ, pow_succ']; change (T ^ n) (T (T.symm ((T.symm ^ n) v))) = v
      rw [T.apply_symm_apply, ih.2]

/-- Quantitative finite-window exponential separation bound for `A : HyperbolicSplittingOp E`:
if `dist ((A.toEquiv ^ n) x) ((A.toEquiv ^ n) y) ≤ M` for all `|n| ≤ N`, then
`‖x - y‖ ≤ 2 * A.projBound * A.rate ^ N * M`. -/
theorem hyperbolicOp_finiteWindow_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : HyperbolicSplittingOp E) (N : ℕ) {M : ℝ} {x y : E}
    (hwin : ∀ n : ℤ, |n| ≤ (N : ℤ) → dist ((A.toEquiv ^ n) x) ((A.toEquiv ^ n) y) ≤ M) :
    ‖x - y‖ ≤ 2 * A.projBound * A.rate ^ N * M := by
  set v : E := x - y
  have hnorm_zpow : ∀ n : ℤ, |n| ≤ (N : ℤ) → ‖(A.toEquiv ^ n) v‖ ≤ M := fun n hn ↦ by
    rw [cle_zpow_sub, ← dist_eq_norm]; exact hwin n hn
  set wNeg : E := (A.toEquiv.symm ^ N) v
  have hwNeg_norm : ‖wNeg‖ ≤ M := by
    rw [show wNeg = (A.toEquiv ^ (-(N : ℤ))) v by dsimp [wNeg]; rw [cle_zpow_neg_natCast]]
    exact hnorm_zpow (-(N : ℤ)) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg N)])
  have hs_le : ‖A.stableProj v‖ ≤ A.projBound * A.rate ^ N * M := by
    rw [show A.stableProj v = (A.toEquiv ^ N) (A.stableProj wNeg) by
      dsimp [wNeg]
      rw [← A.symm_pow_stableProj, (cle_symm_pow_cancel A.toEquiv N (A.stableProj v)).2]]
    calc ‖(A.toEquiv ^ N) (A.stableProj wNeg)‖ ≤ A.rate ^ N * ‖A.stableProj wNeg‖ :=
          A.norm_pow_stable_le N wNeg
      _ ≤ A.rate ^ N * (A.projBound * ‖wNeg‖) :=
          mul_le_mul_of_nonneg_left (A.norm_stableProj_apply_le wNeg) (pow_nonneg A.rate_nonneg N)
      _ ≤ A.rate ^ N * (A.projBound * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwNeg_norm A.projBound_pos.le)
            (pow_nonneg A.rate_nonneg N)
      _ = A.projBound * A.rate ^ N * M := by ring
  set wPos : E := (A.toEquiv ^ N) v
  have hwPos_norm : ‖wPos‖ ≤ M := by
    rw [show wPos = (A.toEquiv ^ (N : ℤ)) v by rw [zpow_natCast]]
    exact hnorm_zpow (N : ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg N)])
  have hu_le : ‖v - A.stableProj v‖ ≤ A.projBound * A.rate ^ N * M := by
    rw [show v - A.stableProj v = (A.toEquiv.symm ^ N) (wPos - A.stableProj wPos) by
      dsimp [wPos]
      rw [← A.pow_stableProj, ← map_sub,
        (cle_symm_pow_cancel A.toEquiv N (v - A.stableProj v)).1]]
    calc ‖(A.toEquiv.symm ^ N) (wPos - A.stableProj wPos)‖
        ≤ A.rate ^ N * ‖wPos - A.stableProj wPos‖ := A.norm_symm_pow_unstable_le N wPos
      _ ≤ A.rate ^ N * (A.projBound * ‖wPos‖) :=
          mul_le_mul_of_nonneg_left (A.norm_sub_stableProj_apply_le wPos)
            (pow_nonneg A.rate_nonneg N)
      _ ≤ A.rate ^ N * (A.projBound * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwPos_norm A.projBound_pos.le)
            (pow_nonneg A.rate_nonneg N)
      _ = A.projBound * A.rate ^ N * M := by ring
  calc ‖x - y‖ = ‖A.stableProj v + (v - A.stableProj v)‖ := by dsimp [v]; rw [add_sub_cancel]
    _ ≤ ‖A.stableProj v‖ + ‖v - A.stableProj v‖ := norm_add_le _ _
    _ ≤ A.projBound * A.rate ^ N * M + A.projBound * A.rate ^ N * M := add_le_add hs_le hu_le
    _ = 2 * A.projBound * A.rate ^ N * M := by ring

/-- Every `A : HyperbolicSplittingOp E` is uniformly two-sided expansive with any positive
constant `c > 0`. -/
theorem hyperbolicOp_expansive_constant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : HyperbolicSplittingOp E) {c : ℝ} (hc : 0 < c) :
    IsTwoSidedExpansiveConst c A.toEquiv.toHomeomorph :=
  isTwoSidedExpansiveConst_iff_isTwoSidedExpansiveWith.mpr
    (A.toDichotomy.isTwoSidedExpansiveWith hc)

/-- Any homeomorphism `f : E ≃ₜ E` equal to `A.toEquiv + g` with `A.shadowingConst * L < 1` is
two-sided expansive with every positive constant `c > 0`. -/
theorem homeomorph_add_lipschitz_isTwoSidedExpansiveConst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.shadowingConst * (L : ℝ) < 1)
    {f : E ≃ₜ E} (hf : ∀ v : E, f v = A.toEquiv v + g v) {c : ℝ} (hc : 0 < c) :
    IsTwoSidedExpansiveConst c f := by
  rw [isTwoSidedExpansiveConst_iff]
  refine ⟨hc, fun x y hdist ↦ ?_⟩
  let ξ : ℤ → E := fun n ↦ (f ^ n) x
  let z : ℤ → E := fun n ↦ (f ^ n) y
  have horb : ∀ u : E, IsTrueOrbit (fun v ↦ A.toEquiv v + g v) (fun n ↦ (f ^ n) u) :=
    fun u n ↦ by simpa [← hf] using (isTrueOrbit_homeomorph_zpow f u n)
  have hξ_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ ξ n - ξ n) :=
    (Bornology.isBounded_singleton (x := (0 : E))).subset (by rintro _ ⟨n, rfl⟩; simp)
  have hz_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ z n - ξ n) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨c, ?_⟩; rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (dist_comm _ _).trans_le (hdist n)
  obtain ⟨w, _, _, _, hw_u⟩ :=
    bowenShadowing_uniqueOrbit_of_pseudoOrbit A hg hκ le_rfl ((horb x).isDeltaPseudoOrbit le_rfl)
  simpa [z, ξ] using (congrFun ((hw_u z (horb y) hz_bd).trans (hw_u ξ (horb x) hξ_bd).symm) 0).symm

/-- Existence of a two-sided expansive homeomorphism equal to `A.toEquiv + g` with any positive
constant `c > 0` for small Lipschitz perturbations `g`. -/
theorem perturbedHyperbolicOp_isTwoSidedExpansiveConst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hLT : (L : ℝ) * ‖(A.toEquiv.symm : E →L[ℝ] E)‖ < 1)
    (hκ : A.shadowingConst * (L : ℝ) < 1) :
    ∃ f : E ≃ₜ E, (∀ v : E, f v = A.toEquiv v + g v) ∧
      ∀ c > 0, IsTwoSidedExpansiveConst c f :=
  ⟨Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg hLT,
    Dynamics.perturbedHyperbolicHomeomorph_apply A.toEquiv hg hLT, fun _ hc ↦
      homeomorph_add_lipschitz_isTwoSidedExpansiveConst A hg hκ
        (Dynamics.perturbedHyperbolicHomeomorph_apply A.toEquiv hg hLT) hc⟩

end UniformExpansiveness

section HartmanGrobmanAndMoser

private lemma lipschitzWith_zero_bcf_local (E : Type*) [NormedAddCommGroup E] (L : ℝ≥0) :
    LipschitzWith L ⇑(0 : E →ᵇ E) :=
  (LipschitzWith.const' (0 : E) : LipschitzWith (0 : ℝ≥0) ⇑(0 : E →ᵇ E)).weaken bot_le

private lemma semiconj_zpow_diff_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (f : E ≃ₜ E) {h₁ h₂ : E → E}
    (hh₁ : ∀ x : E, h₁ (f x) = T (h₁ x)) (hh₂ : ∀ x : E, h₂ (f x) = T (h₂ x))
    (n : ℤ) (x : E) :
    (T ^ n) (h₁ x - h₂ x) = h₁ ((f ^ n) x) - h₂ ((f ^ n) x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, zpow_add, zpow_one]
    change T ((T ^ (k : ℤ)) (h₁ x - h₂ x)) = h₁ (f ((f ^ (k : ℤ)) x)) - h₂ (f ((f ^ (k : ℤ)) x))
    rw [ih, hh₁, hh₂, ← map_sub]
  | pred k ih =>
    have hs : ∀ (h : E → E), (∀ x, h (f x) = T (h x)) → ∀ y, T.symm (h y) = h (f.symm y) :=
      fun h hh y ↦ T.injective (by rw [T.apply_symm_apply, ← hh (f.symm y), f.apply_symm_apply])
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one]
    change T.symm ((T ^ (-(k : ℤ))) (h₁ x - h₂ x)) =
      h₁ (f.symm ((f ^ (-(k : ℤ))) x)) - h₂ (f.symm ((f ^ (-(k : ℤ))) x))
    rw [ih, map_sub, hs h₁ hh₁, hs h₂ hh₂]

private lemma eq_of_bounded_disp_semiconj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : HyperbolicSplittingOp E) (f : E ≃ₜ E) {h₁ h₂ : E → E}
    (hb₁ : Bornology.IsBounded (Set.range fun x : E ↦ h₁ x - x))
    (hb₂ : Bornology.IsBounded (Set.range fun x : E ↦ h₂ x - x))
    (hh₁ : ∀ x : E, h₁ (f x) = A.toEquiv (h₁ x))
    (hh₂ : ∀ x : E, h₂ (f x) = A.toEquiv (h₂ x)) (x : E) : h₁ x = h₂ x := by
  obtain ⟨B₁, hB₁⟩ := Metric.isBounded_range_iff.mp hb₁
  obtain ⟨B₂, hB₂⟩ := Metric.isBounded_range_iff.mp hb₂
  have hpoint : ∀ m : ℤ, ‖(A.toEquiv ^ m) (h₁ x - h₂ x)‖ ≤ ‖h₁ x - x‖ + ‖h₂ x - x‖ + (B₁ + B₂) :=
    fun m ↦ by
      rw [semiconj_zpow_diff_bounded A.toEquiv f hh₁ hh₂ m x]
      set y := (f ^ m) x
      have h1 := hB₁ y x; have h2 := hB₂ y x; rw [dist_eq_norm] at h1 h2
      have hle1 : ‖h₁ y - y‖ ≤ ‖h₁ x - x‖ + B₁ := by
        linarith [norm_le_insert' (h₁ y - y) (h₁ x - x)]
      have hle2 : ‖h₂ y - y‖ ≤ ‖h₂ x - x‖ + B₂ := by
        linarith [norm_le_insert' (h₂ y - y) (h₂ x - x)]
      calc ‖h₁ y - h₂ y‖ = ‖(h₁ y - y) - (h₂ y - y)‖ := by abel_nf
        _ ≤ ‖h₁ y - y‖ + ‖h₂ y - y‖ := norm_sub_le _ _
        _ ≤ (‖h₁ x - x‖ + B₁) + (‖h₂ x - x‖ + B₂) := add_le_add hle1 hle2
        _ = ‖h₁ x - x‖ + ‖h₂ x - x‖ + (B₁ + B₂) := by ring
  set R : ℝ := ‖h₁ x - x‖ + ‖h₂ x - x‖ + (B₁ + B₂)
  have hdiff_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ (A.toEquiv ^ n) (h₁ x - h₂ x)) :=
    Metric.isBounded_range_iff.mpr ⟨2 * R, fun m n ↦
      (dist_le_norm_add_norm _ _).trans
        ((add_le_add (hpoint m) (hpoint n)).trans_eq (two_mul R).symm)⟩
  exact sub_eq_zero.mp (A.toDichotomy.eq_zero_of_isBounded_twoSidedOrbit hdiff_bd)

/-- Global Hartman-Grobman theorem for small bounded Lipschitz perturbations `A.toEquiv + g`
with the sharp displacement bound `‖h x - x‖ ≤ A.shadowingConst / (1 - A.shadowingConst * L) * ‖g‖`
and uniqueness among bounded-displacement conjugacies. -/
theorem hartmanGrobman_lipschitzPerturbation_conj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g : E →ᵇ E} {L : ℝ≥0}
    (hg : LipschitzWith L ⇑g) (hLT : (L : ℝ) * ‖(A.toEquiv.symm : E →L[ℝ] E)‖ < 1)
    (hκ : A.shadowingConst * (L : ℝ) < 1) :
    ∃ h : E ≃ₜ E, (∀ x : E, h (A.toEquiv x + g x) = A.toEquiv (h x)) ∧
      (∀ x : E, ‖h x - x‖ ≤ A.shadowingConst / (1 - A.shadowingConst * (L : ℝ)) * ‖g‖) ∧
      (∀ h' : E → E, Bornology.IsBounded (Set.range fun x : E ↦ h' x - x) →
        (∀ x : E, h' (A.toEquiv x + g x) = A.toEquiv (h' x)) → h' = h) := by
  have hκ' : A.projBound * (1 + A.rate) / (1 - A.rate) * (L : ℝ) < 1 := by
    simpa [HyperbolicSplittingOp.shadowingConst_def] using hκ
  have h0 : LipschitzWith L ⇑(0 : E →ᵇ E) := lipschitzWith_zero_bcf_local E L
  let H := Dynamics.moserConjHomeomorph A.toDichotomy h0 hg hLT hκ'
  have hsem := Dynamics.semiconj_moserConjHomeomorph A.toDichotomy h0 hg hLT hκ'
  have hbd_fwd := Dynamics.norm_moserConjDisp_le A.toDichotomy h0 hg hLT hκ'
  rw [shadowingFactor_eq_div A L, zero_sub, norm_neg] at hbd_fwd
  let f := Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg hLT
  have hconj : ∀ x : E, H (A.toEquiv x + g x) = A.toEquiv (H x) := fun x ↦ by
    have hx := hsem.eq x
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply, FunLike.coe_zero, Pi.zero_apply,
      add_zero] at hx
    exact hx
  have hbd_x : ∀ x : E, ‖H x - x‖ ≤ A.shadowingConst / (1 - A.shadowingConst * (L : ℝ)) * ‖g‖ :=
    fun x ↦ by
      rw [show H x - x = Dynamics.moserConjDisp A.toDichotomy h0 hg hLT hκ' x by
        rw [Dynamics.moserConjHomeomorph_apply]; abel]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans hbd_fwd
  have hH_bd : Bornology.IsBounded (Set.range fun x : E ↦ H x - x) := by
    rw [show (fun x : E ↦ H x - x) = ⇑(Dynamics.moserConjDisp A.toDichotomy h0 hg hLT hκ') from
      funext fun x ↦ by rw [Dynamics.moserConjHomeomorph_apply]; abel]
    exact (Dynamics.moserConjDisp A.toDichotomy h0 hg hLT hκ').isBounded_range
  refine ⟨H, hconj, hbd_x, fun h' hb' hh' ↦ funext fun x ↦
    eq_of_bounded_disp_semiconj A f hb' hH_bd
      (fun y ↦ by simpa [f, Dynamics.perturbedHyperbolicHomeomorph_apply] using hh' y)
      (fun y ↦ by simpa [f, Dynamics.perturbedHyperbolicHomeomorph_apply] using hconj y) x⟩

/-- Constant-perturbation (`L = 0`) specialization of global Hartman-Grobman linearization with
displacement bound `A.shadowingConst * ‖g‖`. -/
theorem hartmanGrobman_constPerturbation_conj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) (g : E →ᵇ E) (hg : LipschitzWith (0 : ℝ≥0) ⇑g) :
    ∃ h : E ≃ₜ E, (∀ x : E, h (A.toEquiv x + g x) = A.toEquiv (h x)) ∧
      (∀ x : E, ‖h x - x‖ ≤ A.shadowingConst * ‖g‖) ∧
      (∀ h' : E → E, Bornology.IsBounded (Set.range fun x : E ↦ h' x - x) →
        (∀ x : E, h' (A.toEquiv x + g x) = A.toEquiv (h' x)) → h' = h) := by
  obtain ⟨h, hconj, hbd, huniq⟩ :=
    hartmanGrobman_lipschitzPerturbation_conj A hg (by simp) (by simp)
  exact ⟨h, hconj, fun x ↦ by simpa using hbd x, huniq⟩

/-- Moser's `C⁰` structural stability theorem conjugating two small bounded Lipschitz
perturbations `A.toEquiv + g₁` and `A.toEquiv + g₂` with bounded displacement
`‖h x - x‖ ≤ A.shadowingConst / (1 - A.shadowingConst * L) * ‖g₁ - g₂‖`. -/
theorem moser_structuralStability_lipschitzPerturbations
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicSplittingOp E) {g₁ g₂ : E →ᵇ E} {L : ℝ≥0}
    (hg₁ : LipschitzWith L ⇑g₁) (hg₂ : LipschitzWith L ⇑g₂)
    (hLT : (L : ℝ) * ‖(A.toEquiv.symm : E →L[ℝ] E)‖ < 1)
    (hκ : A.shadowingConst * (L : ℝ) < 1) :
    ∃ h : E ≃ₜ E, (∀ x : E, h (A.toEquiv x + g₁ x) = A.toEquiv (h x) + g₂ (h x)) ∧
      (∀ y : E, h.symm (A.toEquiv y + g₂ y) = A.toEquiv (h.symm y) + g₁ (h.symm y)) ∧
      (∀ x : E, ‖h x - x‖ ≤ A.shadowingConst / (1 - A.shadowingConst * (L : ℝ)) * ‖g₁ - g₂‖) ∧
      (∀ w : E →ᵇ E,
        (∀ x : E, (A.toEquiv x + g₁ x) + w (A.toEquiv x + g₁ x) =
          A.toEquiv (x + w x) + g₂ (x + w x)) →
        ∀ x : E, x + w x = h x) := by
  have hκ' : A.projBound * (1 + A.rate) / (1 - A.rate) * (L : ℝ) < 1 := by
    simpa [HyperbolicSplittingOp.shadowingConst_def] using hκ
  let H := Dynamics.moserConjHomeomorph A.toDichotomy hg₂ hg₁ hLT hκ'
  have hsem := Dynamics.semiconj_moserConjHomeomorph A.toDichotomy hg₂ hg₁ hLT hκ'
  have huniq :=
    Dynamics.existsUnique_semiconj_perturbedHyperbolicHomeomorph A.toDichotomy hg₂ hg₁ hLT hκ'
  have hbd_fwd := Dynamics.norm_moserConjDisp_le A.toDichotomy hg₂ hg₁ hLT hκ'
  rw [shadowingFactor_eq_div A L, norm_sub_rev] at hbd_fwd
  refine ⟨H, fun x ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun w hw x ↦ ?_⟩
  · have hx := hsem.eq x
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply] at hx
    exact hx
  · have hy := congrArg H.symm (hsem.eq (H.symm y))
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply] at hy
    change H.symm (H (A.toEquiv (H.symm y) + g₁ (H.symm y))) =
      H.symm (A.toEquiv (H (H.symm y)) + g₂ (H (H.symm y))) at hy
    rw [H.symm_apply_apply, H.apply_symm_apply] at hy; exact hy.symm
  · rw [show H x - x = Dynamics.moserConjDisp A.toDichotomy hg₂ hg₁ hLT hκ' x by
      rw [Dynamics.moserConjHomeomorph_apply]; abel]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans hbd_fwd
  · have hsem_w : Function.Semiconj (fun z ↦ z + w z)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₁ hLT)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₂ hLT) :=
      fun z ↦ by simpa only [Dynamics.perturbedHyperbolicHomeomorph_apply] using hw z
    have hsem_H : Function.Semiconj
        (fun z ↦ z + Dynamics.moserConjDisp A.toDichotomy hg₂ hg₁ hLT hκ' z)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₁ hLT)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₂ hLT) := by
      rw [show (fun z ↦ z + Dynamics.moserConjDisp A.toDichotomy hg₂ hg₁ hLT hκ' z) = ⇑H from
        funext fun z ↦ (Dynamics.moserConjHomeomorph_apply A.toDichotomy hg₂ hg₁ hLT hκ' z).symm]
      exact hsem
    rw [huniq.unique hsem_w hsem_H,
      ← Dynamics.moserConjHomeomorph_apply A.toDichotomy hg₂ hg₁ hLT hκ']

end HartmanGrobmanAndMoser

section ToralAutomorphismsAndWitnesses

/-- Integer `2 × 2` matrix `![![a, b], ![c, d]]` defining a toral endomorphism on `ℝ²` and `𝕋²`. -/
@[expose] def hyperbolicToralMatrix (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![a, b], ![c, d]]

lemma hyperbolicToralMatrix_def (a b c d : ℤ) :
    hyperbolicToralMatrix a b c d = Matrix.of ![![a, b], ![c, d]] := rfl

/-- Real-valued matrix corresponding to `hyperbolicToralMatrix a b c d`. -/
@[expose] def hyperbolicToralRealMatrix (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(a : ℝ), (b : ℝ)], ![(c : ℝ), (d : ℝ)]]

private def mat2Lin (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![m₀₀ * v 0 + m₀₁ * v 1, m₁₀ * v 0 + m₁₁ * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring

private lemma mat2Lin_apply (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (v : Fin 2 → ℝ) :
    mat2Lin m₀₀ m₀₁ m₁₀ m₁₁ v = ![m₀₀ * v 0 + m₀₁ * v 1, m₁₀ * v 0 + m₁₁ * v 1] := rfl

private lemma mat2Lin_comp_eq_id {m₀₀ m₀₁ m₁₀ m₁₁ n₀₀ n₀₁ n₁₀ n₁₁ : ℝ}
    (h00 : n₀₀ * m₀₀ + n₀₁ * m₁₀ = 1) (h01 : n₀₀ * m₀₁ + n₀₁ * m₁₁ = 0)
    (h10 : n₁₀ * m₀₀ + n₁₁ * m₁₀ = 0) (h11 : n₁₀ * m₀₁ + n₁₁ * m₁₁ = 1) (v : Fin 2 → ℝ) :
    mat2Lin n₀₀ n₀₁ n₁₀ n₁₁ (mat2Lin m₀₀ m₀₁ m₁₀ m₁₁ v) = v := by
  ext i; fin_cases i <;> simp only [mat2Lin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · linear_combination (v 0) * h00 + (v 1) * h01
  · linear_combination (v 0) * h10 + (v 1) * h11

/-- Continuous linear automorphism of `Fin 2 → ℝ` induced by `hyperbolicToralMatrix a b c d`
with `a * d - b * c = 1`. -/
noncomputable def hyperbolicToralCLE {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toLinearEquiv :=
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    { toFun := mat2Lin a b c d
      invFun := mat2Lin d (-b) (-c) a
      map_add' := (mat2Lin a b c d).map_add
      map_smul' := (mat2Lin a b c d).map_smul
      left_inv := mat2Lin_comp_eq_id (by linear_combination hdetR) (by ring) (by ring)
        (by linear_combination hdetR)
      right_inv := mat2Lin_comp_eq_id (by linear_combination hdetR) (by ring) (by ring)
        (by linear_combination hdetR) }
  continuous_toFun := (mat2Lin a b c d).toContinuousLinearMap.continuous
  continuous_invFun := (mat2Lin d (-b) (-c) a).toContinuousLinearMap.continuous

private lemma hyperbolicToralCLE_apply_aux {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℝ) :
    hyperbolicToralCLE hdet v = ![(a : ℝ) * v 0 + (b : ℝ) * v 1, (c : ℝ) * v 0 + (d : ℝ) * v 1] :=
  rfl

@[simp] lemma hyperbolicToralCLE_apply {a b c d : ℤ} (hdet : a * d - b * c = 1) (v : Fin 2 → ℝ) :
    hyperbolicToralCLE hdet v = ![(a : ℝ) * v 0 + (b : ℝ) * v 1, (c : ℝ) * v 0 + (d : ℝ) * v 1] :=
  hyperbolicToralCLE_apply_aux hdet v

private lemma hyperbolicToralCLE_symm_apply_aux {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℝ) :
    (hyperbolicToralCLE hdet).symm v =
      ![(d : ℝ) * v 0 + -(b : ℝ) * v 1, -(c : ℝ) * v 0 + (a : ℝ) * v 1] := rfl

@[simp] lemma hyperbolicToralCLE_symm_apply {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℝ) :
    (hyperbolicToralCLE hdet).symm v =
      ![(d : ℝ) * v 0 + -(b : ℝ) * v 1, -(c : ℝ) * v 0 + (a : ℝ) * v 1] :=
  hyperbolicToralCLE_symm_apply_aux hdet v

lemma hyperbolicToralCLE_eq_mulVec {a b c d : ℤ} (hdet : a * d - b * c = 1) (v : Fin 2 → ℝ) :
    hyperbolicToralCLE hdet v = hyperbolicToralRealMatrix a b c d *ᵥ v := by
  ext i; fin_cases i <;> simp [hyperbolicToralRealMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Contracting eigenvalue `λ_s = ((a + d) - √((a + d)^2 - 4)) / 2` for trace `a + d > 2`. -/
@[expose] noncomputable def hyperbolicToralEigenvalue (a d : ℤ) : ℝ :=
  (((a + d : ℤ) : ℝ) - Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4)) / 2

lemma hyperbolicToralEigenvalue_def (a d : ℤ) :
    hyperbolicToralEigenvalue a d =
      (((a + d : ℤ) : ℝ) - Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4)) / 2 := rfl

private lemma disc_pos_of_two_lt_trace {a d : ℤ} (htr : 2 < a + d) :
    0 < (((a + d : ℤ) : ℝ) ^ 2 - 4) := by
  have ht : (2 : ℝ) < ((a + d : ℤ) : ℝ) := by exact_mod_cast htr
  nlinarith

lemma hyperbolicToralEigenvalue_pos {a d : ℤ} (htr : 2 < a + d) :
    0 < hyperbolicToralEigenvalue a d := by
  rw [hyperbolicToralEigenvalue_def]
  have ht : (2 : ℝ) < ((a + d : ℤ) : ℝ) := by exact_mod_cast htr
  have hsq : Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4) < ((a + d : ℤ) : ℝ) := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  linarith

lemma hyperbolicToralEigenvalue_lt_one {a d : ℤ} (htr : 2 < a + d) :
    hyperbolicToralEigenvalue a d < 1 := by
  rw [hyperbolicToralEigenvalue_def]
  have ht : (3 : ℝ) ≤ ((a + d : ℤ) : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ a + d)
  have hlt : ((a + d : ℤ) : ℝ) - 2 < Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ((a + d : ℤ) : ℝ) - 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

private lemma hyperbolicToral_spectral_setup {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) :
    Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4) ≠ 0 ∧
      ((d : ℝ) - hyperbolicToralEigenvalue a d) * ((a : ℝ) - hyperbolicToralEigenvalue a d) -
        (b : ℝ) * (c : ℝ) = 0 ∧
      (a : ℝ) + (d : ℝ) - 2 * hyperbolicToralEigenvalue a d =
        Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4) := by
  have hs_ne : Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4) ≠ 0 :=
    (Real.sqrt_pos.mpr (disc_pos_of_two_lt_trace htr)).ne'
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  set t : ℝ := ((a + d : ℤ) : ℝ)
  set s : ℝ := Real.sqrt (t ^ 2 - 4)
  set ls : ℝ := hyperbolicToralEigenvalue a d
  have hls : ls = (t - s) / 2 := rfl
  have hs2 : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (disc_pos_of_two_lt_trace htr).le
  have hquad : ls ^ 2 - t * ls + 1 = 0 := by
    rw [hls]
    linear_combination (1 / 4 : ℝ) * hs2
  have ht_eq : t = (a : ℝ) + (d : ℝ) := by dsimp [t]; push_cast; ring
  refine ⟨hs_ne, ?_, ?_⟩
  · linear_combination hquad + hdetR + ls * ht_eq
  · linarith [hls, ht_eq]

/-- The stable projection on `Fin 2 → ℝ` onto the `λ_s`-eigenspace of
`hyperbolicToralMatrix a b c d`, via `((a + d - λ_s) I - M) / √((a + d)^2 - 4)`. -/
noncomputable def hyperbolicToralStableProj (a b c d : ℤ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  let s : ℝ := Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4)
  let ls : ℝ := hyperbolicToralEigenvalue a d
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ![(((d : ℝ) - ls) * v 0 - (b : ℝ) * v 1) / s,
          (-(c : ℝ) * v 0 + ((a : ℝ) - ls) * v 1) / s]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma hyperbolicToralStableProj_apply (a b c d : ℤ) (v : Fin 2 → ℝ) :
    let s : ℝ := Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4)
    let ls : ℝ := hyperbolicToralEigenvalue a d
    hyperbolicToralStableProj a b c d v =
      ![(((d : ℝ) - ls) * v 0 - (b : ℝ) * v 1) / s,
        (-(c : ℝ) * v 0 + ((a : ℝ) - ls) * v 1) / s] := by
  simp [hyperbolicToralStableProj, LinearMap.coe_toContinuousLinearMap']

private lemma hyperbolicToralStableProj_idem {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) :
    IsIdempotentElem (hyperbolicToralStableProj a b c d) := by
  obtain ⟨hs_ne, hprod, htr_s⟩ := hyperbolicToral_spectral_setup hdet htr
  rw [IsIdempotentElem]; ext v i; rw [mul_apply_eq_comp]
  simp only [hyperbolicToralStableProj_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> field_simp [hs_ne]
  · linear_combination (-v 0) * hprod +
      (((d : ℝ) - hyperbolicToralEigenvalue a d) * v 0 - (b : ℝ) * v 1) * htr_s
  · linear_combination (-v 1) * hprod +
      (-(c : ℝ) * v 0 + ((a : ℝ) - hyperbolicToralEigenvalue a d) * v 1) * htr_s

private lemma hyperbolicToralStableProj_eigen {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) (v : Fin 2 → ℝ) :
    hyperbolicToralCLE hdet (hyperbolicToralStableProj a b c d v) =
      hyperbolicToralEigenvalue a d • hyperbolicToralStableProj a b c d v := by
  obtain ⟨hs_ne, hprod, _⟩ := hyperbolicToral_spectral_setup hdet htr
  ext i
  simp only [hyperbolicToralCLE_apply, hyperbolicToralStableProj_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> field_simp [hs_ne]
  · linear_combination (v 0) * hprod
  · linear_combination (v 1) * hprod

private lemma hyperbolicToralStableProj_commute {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) :
    Commute ((hyperbolicToralCLE hdet : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
      (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (hyperbolicToralStableProj a b c d) := by
  obtain ⟨hs_ne, hprod, _⟩ := hyperbolicToral_spectral_setup hdet htr
  rw [Commute, SemiconjBy]; ext v i; rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change (hyperbolicToralCLE hdet (hyperbolicToralStableProj a b c d v)) i =
    (hyperbolicToralStableProj a b c d (hyperbolicToralCLE hdet v)) i
  rw [hyperbolicToralStableProj_eigen hdet htr]
  simp only [Pi.smul_apply, smul_eq_mul, hyperbolicToralStableProj_apply, hyperbolicToralCLE_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> field_simp [hs_ne]
  · linear_combination -(v 0) * hprod
  · linear_combination -(v 1) * hprod

private lemma hyperbolicToralCLE_symm_sub_proj_eigen {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) (v : Fin 2 → ℝ) :
    (hyperbolicToralCLE hdet).symm (v - hyperbolicToralStableProj a b c d v) =
      hyperbolicToralEigenvalue a d • (v - hyperbolicToralStableProj a b c d v) := by
  obtain ⟨hs_ne, hprod, htr_s⟩ := hyperbolicToral_spectral_setup hdet htr
  set ls := hyperbolicToralEigenvalue a d; set s := Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4)
  have hv0 : v 0 - (((d : ℝ) - ls) * v 0 - (b : ℝ) * v 1) / s =
      (((a : ℝ) - ls) * v 0 + (b : ℝ) * v 1) / s := by
    field_simp [hs_ne]; linear_combination -(v 0) * htr_s
  have hv1 : v 1 - (-(c : ℝ) * v 0 + ((a : ℝ) - ls) * v 1) / s =
      ((c : ℝ) * v 0 + ((d : ℝ) - ls) * v 1) / s := by
    field_simp [hs_ne]; linear_combination -(v 1) * htr_s
  ext i
  simp only [hyperbolicToralCLE_symm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    hyperbolicToralStableProj_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> rw [hv0, hv1] <;> field_simp [hs_ne]
  · linear_combination (v 0) * hprod
  · linear_combination (v 1) * hprod

/-- Explicit `HyperbolicSplittingOp` structure on `Fin 2 → ℝ` for any hyperbolic `SL(2, ℤ)`
matrix `hyperbolicToralMatrix a b c d` with `a * d - b * c = 1` and `2 < a + d`. -/
noncomputable def hyperbolicToralSplittingOp {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) :
    HyperbolicSplittingOp (Fin 2 → ℝ) where
  toEquiv := hyperbolicToralCLE hdet
  stableProj := hyperbolicToralStableProj a b c d
  rate := hyperbolicToralEigenvalue a d
  rate_pos := hyperbolicToralEigenvalue_pos htr
  rate_lt_one := hyperbolicToralEigenvalue_lt_one htr
  isIdempotent := hyperbolicToralStableProj_idem hdet htr
  commute := hyperbolicToralStableProj_commute hdet htr
  norm_stable_le := fun v ↦ by
    rw [hyperbolicToralStableProj_eigen hdet htr, norm_smul,
      Real.norm_of_nonneg (hyperbolicToralEigenvalue_pos htr).le]
  norm_unstable_le := fun v ↦ by
    rw [hyperbolicToralCLE_symm_sub_proj_eigen hdet htr, norm_smul,
      Real.norm_of_nonneg (hyperbolicToralEigenvalue_pos htr).le]

@[simp] lemma hyperbolicToralSplittingOp_toEquiv {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) :
    (hyperbolicToralSplittingOp hdet htr).toEquiv = hyperbolicToralCLE hdet := by rfl

@[simp] lemma hyperbolicToralSplittingOp_rate {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (htr : 2 < a + d) :
    (hyperbolicToralSplittingOp hdet htr).rate = hyperbolicToralEigenvalue a d := by rfl

/-- Integer lattice intertwining for `hyperbolicToralCLE`: translating `v` by an integer vector
`Int.cast ∘ k` shifts the image by `Int.cast ∘ (hyperbolicToralMatrix a b c d *ᵥ k)`. -/
theorem hyperbolicToralCLE_add_intCast {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    hyperbolicToralCLE hdet (v + Int.cast ∘ k) =
      hyperbolicToralCLE hdet v + Int.cast ∘ (hyperbolicToralMatrix a b c d *ᵥ k) := by
  ext i; fin_cases i <;>
    simp [hyperbolicToralCLE_apply, hyperbolicToralMatrix, dotProduct, Fin.sum_univ_two] <;> ring

/-- Integer lattice intertwining for `(hyperbolicToralCLE hdet).symm`. -/
theorem hyperbolicToralCLE_symm_add_intCast {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    (hyperbolicToralCLE hdet).symm (v + Int.cast ∘ k) =
      (hyperbolicToralCLE hdet).symm v + Int.cast ∘ (hyperbolicToralMatrix d (-b) (-c) a *ᵥ k) := by
  ext i; fin_cases i <;>
    simp [hyperbolicToralCLE_symm_apply, hyperbolicToralMatrix, dotProduct,
      Fin.sum_univ_two] <;> ring

private def torusPairMap (a b c d : ℤ) (x : Fin 2 → AddCircle (1 : ℝ)) :
    Fin 2 → AddCircle (1 : ℝ) := fun i ↦ if i = 0 then a • x 0 + b • x 1 else c • x 0 + d • x 1

private lemma torusPairMap_comp_eq_id {m₀₀ m₀₁ m₁₀ m₁₁ n₀₀ n₀₁ n₁₀ n₁₁ : ℤ}
    (h00 : n₀₀ * m₀₀ + n₀₁ * m₁₀ = 1) (h01 : n₀₀ * m₀₁ + n₀₁ * m₁₁ = 0)
    (h10 : n₁₀ * m₀₀ + n₁₁ * m₁₀ = 0) (h11 : n₁₀ * m₀₁ + n₁₁ * m₁₁ = 1)
    (x : Fin 2 → AddCircle (1 : ℝ)) :
    torusPairMap n₀₀ n₀₁ n₁₀ n₁₁ (torusPairMap m₀₀ m₀₁ m₁₀ m₁₁ x) = x := by
  ext i
  fin_cases i <;> simp only [torusPairMap, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
  · calc n₀₀ • (m₀₀ • x 0 + m₀₁ • x 1) + n₀₁ • (m₁₀ • x 0 + m₁₁ • x 1)
        = (n₀₀ * m₀₀ + n₀₁ * m₁₀) • x 0 + (n₀₀ * m₀₁ + n₀₁ * m₁₁) • x 1 := by
          simp only [smul_add, smul_smul, add_smul]; abel
      _ = x 0 := by rw [h00, h01, one_smul, zero_smul, add_zero]
  · calc n₁₀ • (m₀₀ • x 0 + m₀₁ • x 1) + n₁₁ • (m₁₀ • x 0 + m₁₁ • x 1)
        = (n₁₀ * m₀₀ + n₁₁ * m₁₀) • x 0 + (n₁₀ * m₀₁ + n₁₁ * m₁₁) • x 1 := by
          simp only [smul_add, smul_smul, add_smul]; abel
      _ = x 1 := by rw [h10, h11, zero_smul, one_smul, zero_add]

private lemma continuous_torusPairMap (a b c d : ℤ) : Continuous (torusPairMap a b c d) :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact ((continuous_zsmul a).comp (continuous_apply 0)).add
        ((continuous_zsmul b).comp (continuous_apply 1))
    · exact ((continuous_zsmul c).comp (continuous_apply 0)).add
        ((continuous_zsmul d).comp (continuous_apply 1))

/-- Well-defined hyperbolic toral automorphism on the 2-torus `Fin 2 → AddCircle (1 : ℝ)` induced by
`hyperbolicToralMatrix a b c d` when `a * d - b * c = 1`. -/
noncomputable def hyperbolicToralAddEquiv {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    (Fin 2 → AddCircle (1 : ℝ)) ≃+ (Fin 2 → AddCircle (1 : ℝ)) where
  toFun := torusPairMap a b c d
  invFun := torusPairMap d (-b) (-c) a
  left_inv := torusPairMap_comp_eq_id (by linear_combination hdet) (by ring) (by ring)
    (by linear_combination hdet)
  right_inv := torusPairMap_comp_eq_id (by linear_combination hdet) (by ring) (by ring)
    (by linear_combination hdet)
  map_add' x y := by
    ext i; fin_cases i <;>
      simp only [torusPairMap, Pi.add_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
        smul_add] <;> abel

/-- The toral automorphism on `Fin 2 → AddCircle (1 : ℝ)` as a homeomorphism `≃ₜ` induced by
`hyperbolicToralMatrix a b c d` when `a * d - b * c = 1`. -/
noncomputable def hyperbolicToralHomeomorph {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    (Fin 2 → AddCircle (1 : ℝ)) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) where
  toEquiv := (hyperbolicToralAddEquiv hdet).toEquiv
  continuous_toFun := continuous_torusPairMap a b c d
  continuous_invFun := continuous_torusPairMap d (-b) (-c) a

/-- Semiconjugacy from the linear lift `hyperbolicToralCLE` on `Fin 2 → ℝ` to the torus
automorphism `hyperbolicToralHomeomorph` on `Fin 2 → AddCircle (1 : ℝ)`. -/
theorem hyperbolicToralHomeomorph_semiconj {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℝ) :
    (fun i ↦ (hyperbolicToralCLE hdet v i : AddCircle (1 : ℝ))) =
      hyperbolicToralHomeomorph hdet (fun i ↦ (v i : AddCircle (1 : ℝ))) := by
  ext i
  change (hyperbolicToralCLE hdet v i : AddCircle (1 : ℝ)) =
    (torusPairMap a b c d (fun j ↦ (v j : AddCircle (1 : ℝ)))) i
  fin_cases i <;>
    simp only [hyperbolicToralCLE_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, torusPairMap, ↓reduceIte, one_ne_zero,
      AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- Arnold's cat map `[[2, 1], [1, 1]]` instantiated as a `HyperbolicSplittingOp (Fin 2 → ℝ)`
with exact contraction rate `(3 - √5) / 2`. -/
noncomputable def arnoldCatSplittingOp : HyperbolicSplittingOp (Fin 2 → ℝ) :=
  hyperbolicToralSplittingOp (a := 2) (b := 1) (c := 1) (d := 1) (by decide) (by decide)

@[simp] lemma arnoldCatSplittingOp_toEquiv :
    arnoldCatSplittingOp.toEquiv =
      hyperbolicToralCLE (a := 2) (b := 1) (c := 1) (d := 1) (by decide) := by rfl

@[simp] lemma arnoldCatSplittingOp_rate :
    arnoldCatSplittingOp.rate = (3 - Real.sqrt 5) / 2 := by
  change hyperbolicToralEigenvalue 2 1 = (3 - Real.sqrt 5) / 2
  rw [hyperbolicToralEigenvalue_def]; norm_num

/-- Diagonal hyperbolic linear splitting operator `(x, y) ↦ (α • x, α⁻¹ • y)` on `F × F` for
`0 < α < 1`. -/
noncomputable def hyperbolicDiagOp (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : HyperbolicSplittingOp (F × F) where
  toEquiv := (ContinuousLinearEquiv.smulLeft (Units.mk0 α hα0.ne')).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 α hα0.ne')⁻¹)
  stableProj := (ContinuousLinearMap.inl ℝ F F).comp (ContinuousLinearMap.fst ℝ F F)
  rate := α
  rate_pos := hα0
  rate_lt_one := hα1
  isIdempotent := ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl
  commute := ContinuousLinearMap.ext fun p ↦ by
    change (α • p.1, α⁻¹ • (0 : F)) = (α • p.1, 0); rw [smul_zero]
  norm_stable_le := fun p ↦ by
    change ‖((Units.mk0 α hα0.ne') • p.1, (Units.mk0 α hα0.ne')⁻¹ • (0 : F))‖ ≤
      α * ‖(p.1, (0 : F))‖
    rw [smul_zero, Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      max_eq_left (norm_nonneg _)]
    change ‖α • p.1‖ ≤ α * ‖p.1‖; rw [norm_smul, Real.norm_of_nonneg hα0.le]
  norm_unstable_le := fun p ↦ by
    have hsub : p - ((ContinuousLinearMap.inl ℝ F F).comp (ContinuousLinearMap.fst ℝ F F)) p =
        (0, p.2) := Prod.ext (sub_self p.1) (sub_zero p.2)
    rw [hsub]
    change ‖((Units.mk0 α hα0.ne')⁻¹ • (0 : F), (Units.mk0 α hα0.ne') • p.2)‖ ≤
      α * ‖((0 : F), p.2)‖
    rw [Prod.norm_def, Prod.norm_def, smul_zero, norm_zero, max_eq_right (norm_nonneg _),
      max_eq_right (norm_nonneg _)]
    change ‖α • p.2‖ ≤ α * ‖p.2‖; rw [norm_smul, Real.norm_of_nonneg hα0.le]

@[simp] lemma hyperbolicDiagOp_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p : F × F) :
    (hyperbolicDiagOp F hα0 hα1).toEquiv p = (α • p.1, α⁻¹ • p.2) := by rfl

@[simp] lemma hyperbolicDiagOp_rate (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : (hyperbolicDiagOp F hα0 hα1).rate = α := by rfl

/-- Positive non-vacuity witness: on any nontrivial real normed space `F`, `F × F` is nontrivial
and admits an explicit `HyperbolicSplittingOp` with `rate = 1 / 2`. -/
private theorem exists_hyperbolicSplittingOp_witness
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    Nontrivial (F × F) ∧ ∃ A : HyperbolicSplittingOp (F × F), A.rate = 1 / 2 :=
  ⟨inferInstance, hyperbolicDiagOp F (by norm_num) (by norm_num), rfl⟩

/-- Negative sharpness witness: on any nontrivial real normed space `E`, the identity automorphism
`ContinuousLinearEquiv.refl ℝ E` cannot underlie any `HyperbolicSplittingOp E`. -/
theorem not_exists_hyperbolicSplittingOp_refl
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ ∃ A : HyperbolicSplittingOp E, A.toEquiv = ContinuousLinearEquiv.refl ℝ E := by
  rintro ⟨A, hA⟩; have hdich := A.toDichotomy; rw [hA] at hdich
  exact Dynamics.not_hasDiscreteDichotomyWith_refl E A.stableProj A.projBound A.rate hdich

/-- Concrete non-true pseudo-orbit witness: `ξ _ = ![1, 0]` is a `1`-pseudo-orbit for Arnold's
cat map that is not a true orbit. -/
private theorem exists_deltaPseudoOrbit_not_trueOrbit_witness :
    ∃ ξ : ℤ → (Fin 2 → ℝ), IsDeltaPseudoOrbit arnoldCatSplittingOp.toEquiv 1 ξ ∧
      ¬ IsTrueOrbit arnoldCatSplittingOp.toEquiv ξ := by
  refine ⟨fun _ ↦ ![(1 : ℝ), 0], fun _ ↦ ?_, fun htrue ↦ ?_⟩
  · rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i <;>
      simp [arnoldCatSplittingOp_toEquiv, hyperbolicToralCLE_apply]; norm_num
  · have h0 := congrFun (htrue 0) 0
    simp [arnoldCatSplittingOp_toEquiv, hyperbolicToralCLE_apply] at h0

/-- Negative expansivity witness: on any nontrivial real normed space `E`, `Homeomorph.refl E`
is not two-sided expansive for any `c : ℝ`. -/
theorem not_isTwoSidedExpansiveConst_refl
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (c : ℝ) :
    ¬ IsTwoSidedExpansiveConst c (Homeomorph.refl E) := by
  rintro ⟨hc, hexp⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine smul_ne_zero (div_pos hc hnorm).ne' hv (hexp ((c / ‖v‖) • v) 0 fun n ↦ ?_)
  have hpow : (Homeomorph.refl E) ^ n = Homeomorph.refl E := one_zpow n
  rw [hpow, Homeomorph.refl_apply, id_eq, id_eq, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (div_pos hc hnorm).le, div_mul_cancel₀ c hnorm.ne']

end ToralAutomorphismsAndWitnesses

end PaperLib.Dynamics.Anosov.LinearShadowingExpansive
