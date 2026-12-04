module

public import PaperLib.Analysis.Holder.CompactInterval
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Domain Smooth and Compact-Subset Hölder Banach Spaces

Canonical Banach spaces on domains, compact subsets, and closed time intervals used in higher-order
parabolic and geometric PDE analysis:

* Symmetric real matrix subspaces (`ParabolicHolder.symMatrixSubmodule`) and closed metric ball
  helpers (`ParabolicHolder.closedBallAt`, `ParabolicHolder.closedBallZero`).
* Compact-subset quotient Hölder Banach spaces `C^{k,γ}(K; F)`
  (`ParabolicHolder.CompactCkHolderSpace`), inheriting completeness, restriction maps, point
  evaluation, and Arzelà–Ascoli compact embeddings from `PaperLib.PDE.DomainCkHolderSpace`.
* Domain smooth Banach spaces `C^l(closure U; F)` (`ParabolicHolder.DomainCkSpace`), together with
  time-dependent metric spaces `C^{1,γ/4}([0, T]; C^l(closure U; F))`
  (`ParabolicHolder.TimeMetricSpace`) and initial-vanishing time Hölder spaces
  `C_0^{1,γ/4}([0, T]; F)` (`ParabolicHolder.ZeroInitTimeHolderSpace`).
* Constant-function non-vacuity witnesses (`ParabolicHolder.domainCkSpace_const_witness`,
  `ParabolicHolder.compactCkHolderSpace_const_witness`).

All results are proved under standard Lean axioms.

## Main declarations

* `ParabolicHolder.symMatrixSubmodule`, `ParabolicHolder.isClosed_symMatrixSubmodule`,
  `ParabolicHolder.instCompleteSpaceSymMatrix`, `ParabolicHolder.identitySymMatrix`: closed
  submodule of symmetric real matrices and identity witness.
* `ParabolicHolder.closedBallAt`, `ParabolicHolder.closedBallZero`: metric closed-ball helpers.
* `ParabolicHolder.vanishingOnSubmodule`, `ParabolicHolder.CompactCkHolderSpace`: compact-subset
  quotient Banach space `C^{k,γ}(K; F)` with `mkCLM`, `eval`, `evalCLM`, `restrictCLM`,
  `inclusionExponentCLM`, `isCompactOperator_inclusionExponentCLM`, and `constOfConvex`.
* `ParabolicHolder.DomainCkSpace`: Banach space `C^l(closure U; F)` with `instNormedAddCommGroup`,
  `instNormedSpace`, `instCompleteSpace`, `instFunLike`, `norm_eq`, `contDiffOn`,
  `iteratedFDerivL`, `evalCLM`, `const`, and `ofContDiffOn`.
* `ParabolicHolder.TimeMetricSpace`, `ParabolicHolder.zeroInitTimeSubmodule`,
  `ParabolicHolder.ZeroInitTimeHolderSpace`: temporal Hölder spaces `C^{1,γ/4}([0, T]; ·)`.
* `ParabolicHolder.domainCkSpace_const_witness`,
  `ParabolicHolder.compactCkHolderSpace_const_witness`: constant-function witnesses.
-/

public section

noncomputable section

open scoped NNReal Topology Matrix.Norms.Elementwise BoundedContinuousFunction

namespace ParabolicHolder

/-! ## Section 1: Symmetric Matrix Banach Space and Closed Balls -/

/-- The closed `ℝ`-submodule of symmetric `d × d` real matrices. -/
def symMatrixSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

theorem symMatrixSubmodule_def (d : ℕ) :
    (symMatrixSubmodule d : Set (Matrix (Fin d) (Fin d) ℝ)) = {A | A.IsSymm} := by rfl

@[simp]
theorem mem_symMatrixSubmodule_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ symMatrixSubmodule d ↔ A.IsSymm := Iff.rfl

/-- The submodule of symmetric `d × d` real matrices is closed. -/
theorem isClosed_symMatrixSubmodule (d : ℕ) :
    IsClosed (symMatrixSubmodule d : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  have heq : (symMatrixSubmodule d : Set (Matrix (Fin d) (Fin d) ℝ)) =
      ⋂ (i : Fin d) (j : Fin d), {A : Matrix (Fin d) (Fin d) ℝ | A j i = A i j} := by
    ext A
    simp only [SetLike.mem_coe, mem_symMatrixSubmodule_iff, Matrix.IsSymm, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))

/-- The submodule of symmetric `d × d` real matrices is a Banach space. -/
instance instCompleteSpaceSymMatrix (d : ℕ) : CompleteSpace (symMatrixSubmodule d) :=
  (isClosed_symMatrixSubmodule d).completeSpace_coe

/-- The `d × d` identity matrix viewed in `symMatrixSubmodule d`. -/
def identitySymMatrix (d : ℕ) : symMatrixSubmodule d :=
  ⟨1, mem_symMatrixSubmodule_iff.mpr Matrix.isSymm_one⟩

theorem identitySymMatrix_def (d : ℕ) :
    identitySymMatrix d = ⟨1, mem_symMatrixSubmodule_iff.mpr Matrix.isSymm_one⟩ := by rfl

@[simp]
theorem coe_identitySymMatrix (d : ℕ) :
    ((identitySymMatrix d : symMatrixSubmodule d) : Matrix (Fin d) (Fin d) ℝ) = 1 := by rfl

/-- Closed metric ball of radius `r` centered at `x`. -/
abbrev closedBallAt {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) : Set X :=
  Metric.closedBall x r

/-- Closed metric ball of radius `r` centered at `0`. -/
abbrev closedBallZero {X : Type*} [SeminormedAddCommGroup X] (r : ℝ) : Set X :=
  Metric.closedBall 0 r

/-! ## Section 2: Compact-Subset Hölder Banach Space `CompactCkHolderSpace` -/

section CompactCkHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed `ℝ`-submodule of functions in `DomainCkHolderSpace k γ U F` vanishing on
`K ∩ closure U`. -/
def vanishingOnSubmodule (k : ℕ) (γ : ℝ≥0) (U : TopologicalSpace.Opens E) (K : Set E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (PaperLib.PDE.DomainCkHolderSpace k γ U F) where
  carrier := {f | ∀ x ∈ K, ∀ hx : x ∈ closure (U : Set E), f ⟨x, hx⟩ = 0}
  zero_mem' x _ hx := by simp
  add_mem' hf hg x hxK hxU := by simp [hf x hxK hxU, hg x hxK hxU]
  smul_mem' c _ hf x hxK hxU := by simp [hf x hxK hxU]

theorem vanishingOnSubmodule_def (k : ℕ) (γ : ℝ≥0) (U : TopologicalSpace.Opens E) (K : Set E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (vanishingOnSubmodule k γ U K F : Set (PaperLib.PDE.DomainCkHolderSpace k γ U F)) =
      {f | ∀ x ∈ K, ∀ hx : x ∈ closure (U : Set E), f ⟨x, hx⟩ = 0} := by rfl

@[simp]
theorem mem_vanishingOnSubmodule_iff {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PaperLib.PDE.DomainCkHolderSpace k γ U F} :
    f ∈ vanishingOnSubmodule k γ U K F ↔
      ∀ x ∈ K, ∀ hx : x ∈ closure (U : Set E), f ⟨x, hx⟩ = 0 := Iff.rfl

private def domainCkHolderEvalCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : closure (U : Set E)) : PaperLib.PDE.DomainCkHolderSpace k γ U F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
    1 (fun f ↦ by simpa using PaperLib.PDE.DomainCkHolderSpace.norm_apply_le f x)

/-- `vanishingOnSubmodule` is closed in `DomainCkHolderSpace k γ U F`. -/
theorem isClosed_vanishingOnSubmodule (k : ℕ) (γ : ℝ≥0) (U : TopologicalSpace.Opens E)
    (K : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (vanishingOnSubmodule k γ U K F : Set (PaperLib.PDE.DomainCkHolderSpace k γ U F)) := by
  have heq : (vanishingOnSubmodule k γ U K F : Set (PaperLib.PDE.DomainCkHolderSpace k γ U F)) =
      ⋂ (x : closure (U : Set E)) (_ : (x : E) ∈ K),
        {f | domainCkHolderEvalCLM (k := k) (γ := γ) (U := U) (F := F) x f = 0} := by
    ext f
    simp only [SetLike.mem_coe, mem_vanishingOnSubmodule_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      domainCkHolderEvalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun h x hxK ↦ h x.1 hxK x.2, fun h x hxK hxU ↦ h ⟨x, hxU⟩ hxK⟩
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (domainCkHolderEvalCLM x).continuous continuous_const

instance instIsClosedVanishingOnSubmodule (k : ℕ) (γ : ℝ≥0) (U : TopologicalSpace.Opens E)
    (K : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (vanishingOnSubmodule k γ U K F : Set (PaperLib.PDE.DomainCkHolderSpace k γ U F)) :=
  isClosed_vanishingOnSubmodule k γ U K F

/-- The Banach space `C^{k,γ}(K; F)` realized as the quotient of `DomainCkHolderSpace k γ U F`
by functions vanishing on `K ∩ closure U`. -/
abbrev CompactCkHolderSpace (k : ℕ) (γ : ℝ≥0) (U : TopologicalSpace.Opens E) (K : Set E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  PaperLib.PDE.DomainCkHolderSpace k γ U F ⧸ vanishingOnSubmodule k γ U K F

namespace CompactCkHolderSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quotient projection `DomainCkHolderSpace k γ U F →L[ℝ] CompactCkHolderSpace k γ U K F`. -/
def mkCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E} :
    PaperLib.PDE.DomainCkHolderSpace k γ U F →L[ℝ] CompactCkHolderSpace k γ U K F :=
  (vanishingOnSubmodule k γ U K F).mkQL

theorem mkCLM_def {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E} :
    mkCLM (k := k) (γ := γ) (U := U) (K := K) (F := F) =
      (vanishingOnSubmodule k γ U K F).mkQL := by rfl

theorem mkCLM_surjective {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E} :
    Function.Surjective (mkCLM (k := k) (γ := γ) (U := U) (K := K) (F := F)) :=
  Submodule.Quotient.mk_surjective _

theorem norm_mkCLM_le {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E} :
    ‖mkCLM (k := k) (γ := γ) (U := U) (K := K) (F := F)‖ ≤ 1 :=
  Submodule.norm_mkQL_le _

theorem norm_mkCLM_apply_le {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (f : PaperLib.PDE.DomainCkHolderSpace k γ U F) : ‖mkCLM (K := K) f‖ ≤ ‖f‖ :=
  Submodule.Quotient.norm_mk_le _ f

/-- Point evaluation continuous linear map at `x ∈ K ∩ closure U`. -/
def evalCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    CompactCkHolderSpace k γ U K F →L[ℝ] F :=
  (vanishingOnSubmodule k γ U K F).liftQL
    (domainCkHolderEvalCLM ⟨x, hxU⟩)
    (fun f hf ↦ by
      rw [LinearMap.mem_ker]
      exact hf x hxK hxU)

theorem evalCLM_def {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    evalCLM (k := k) (γ := γ) (U := U) (K := K) (F := F) x hxK hxU =
      (vanishingOnSubmodule k γ U K F).liftQL
        (LinearMap.mkContinuous
          { toFun := fun f ↦ f ⟨x, hxU⟩
            map_add' := fun f g ↦ by simp
            map_smul' := fun c f ↦ by simp }
          1 (fun f ↦ by simpa using PaperLib.PDE.DomainCkHolderSpace.norm_apply_le f ⟨x, hxU⟩))
        (fun f hf ↦ by rw [LinearMap.mem_ker]; exact hf x hxK hxU) := by rfl

/-- Point evaluation at `x ∈ K ∩ closure U`. -/
def eval {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) : F :=
  evalCLM x hxK hxU u

theorem eval_def {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) :
    eval x hxK hxU u = evalCLM x hxK hxU u := by rfl

@[simp]
theorem evalCLM_apply {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) :
    evalCLM x hxK hxU u = eval x hxK hxU u := by rfl

@[simp]
theorem eval_mk {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (f : PaperLib.PDE.DomainCkHolderSpace k γ U F) :
    eval x hxK hxU (mkCLM (K := K) f) = f ⟨x, hxU⟩ := by
  simp [eval, evalCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply, domainCkHolderEvalCLM]

@[simp]
theorem eval_zero {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    eval x hxK hxU (0 : CompactCkHolderSpace k γ U K F) = 0 := map_zero _

@[simp]
theorem eval_add {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u v : CompactCkHolderSpace k γ U K F) :
    eval x hxK hxU (u + v) = eval x hxK hxU u + eval x hxK hxU v := map_add _ u v

@[simp]
theorem eval_sub {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u v : CompactCkHolderSpace k γ U K F) :
    eval x hxK hxU (u - v) = eval x hxK hxU u - eval x hxK hxU v := map_sub _ u v

@[simp]
theorem eval_neg {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) :
    eval x hxK hxU (-u) = -eval x hxK hxU u := map_neg _ u

@[simp]
theorem eval_smul {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (c : ℝ) (u : CompactCkHolderSpace k γ U K F) :
    eval x hxK hxU (c • u) = c • eval x hxK hxU u := map_smul _ c u

theorem norm_evalCLM_le {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    ‖evalCLM (k := k) (γ := γ) (U := U) (K := K) (F := F) x hxK hxU‖ ≤ 1 := by
  refine (Submodule.norm_liftQL_le _ _ _).trans ?_
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_eval_le {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) :
    ‖eval x hxK hxU u‖ ≤ ‖u‖ := by
  calc ‖eval x hxK hxU u‖ ≤ ‖evalCLM x hxK hxU‖ * ‖u‖ := (evalCLM x hxK hxU).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_evalCLM_le x hxK hxU) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem ext_iff {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    {u v : CompactCkHolderSpace k γ U K F} :
    u = v ↔ ∀ x (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)),
      eval x hxK hxU u = eval x hxK hxU v := by
  refine ⟨fun h _ _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨f, rfl⟩ := mkCLM_surjective u
  obtain ⟨g, rfl⟩ := mkCLM_surjective v
  rw [← sub_eq_zero, ← map_sub]
  change (vanishingOnSubmodule k γ U K F).mkQ (f - g) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  intro x hxK hxU
  have hx := h x hxK hxU
  simp only [eval_mk] at hx
  have hsub : (f - g) ⟨x, hxU⟩ = f ⟨x, hxU⟩ - g ⟨x, hxU⟩ := by
    have h1 := PaperLib.PDE.DomainCkHolderSpace.coe_add (f - g) g
    have h2 : f - g + g = f := sub_add_cancel f g
    rw [h2] at h1
    have h3 := congr_fun h1 ⟨x, hxU⟩
    simp only [Pi.add_apply] at h3
    exact eq_sub_of_add_eq h3.symm
  rw [hsub, sub_eq_zero]
  exact hx

private theorem ker_restrictCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) :
    vanishingOnSubmodule k γ U K F ≤
      LinearMap.ker (mkCLM (k := k) (γ := γ) (U := U) (K := K') (F := F)).toLinearMap := by
  intro f hf
  rw [LinearMap.mem_ker]
  change (vanishingOnSubmodule k γ U K' F).mkQ f = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact fun x hxK' hxU ↦ hf x (hsub hxK') hxU

/-- Continuous linear restriction map `CompactCkHolderSpace k γ U K F →L[ℝ]
CompactCkHolderSpace k γ U K' F` for `K' ⊆ K`. -/
def restrictCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) :
    CompactCkHolderSpace k γ U K F →L[ℝ] CompactCkHolderSpace k γ U K' F :=
  (vanishingOnSubmodule k γ U K F).liftQL (mkCLM (K := K')) (ker_restrictCLM hsub)

theorem restrictCLM_def {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) :
    restrictCLM (k := k) (γ := γ) (U := U) (F := F) hsub =
      (vanishingOnSubmodule k γ U K F).liftQL (mkCLM (K := K'))
        (fun f hf ↦ by
          rw [LinearMap.mem_ker]
          change (vanishingOnSubmodule k γ U K' F).mkQ f = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact fun x hxK' hxU ↦ hf x (hsub hxK') hxU) := by rfl

@[simp]
theorem restrictCLM_mkCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) (f : PaperLib.PDE.DomainCkHolderSpace k γ U F) :
    restrictCLM hsub (mkCLM (K := K) f) = mkCLM (K := K') f := by
  simp [restrictCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply]

@[simp]
theorem eval_restrictCLM {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) (x : E) (hxK' : x ∈ K') (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) :
    eval x hxK' hxU (restrictCLM hsub u) = eval x (hsub hxK') hxU u := by
  obtain ⟨f, rfl⟩ := mkCLM_surjective u
  simp

theorem norm_restrictCLM_le {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) :
    ‖restrictCLM (k := k) (γ := γ) (U := U) (F := F) hsub‖ ≤ 1 :=
  (Submodule.norm_liftQL_le _ _ _).trans norm_mkCLM_le

private theorem ker_inclusionExponentCLM {k : ℕ} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) {β γ : ℝ≥0} (hβγ : β ≤ γ) :
    vanishingOnSubmodule k γ U K F ≤
      LinearMap.ker ((mkCLM (k := k) (γ := β) (U := U) (K := K) (F := F)).comp
        (PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL hU_bdd hβγ)).toLinearMap := by
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  change (vanishingOnSubmodule k β U K F).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  intro x hxK hxU
  rw [PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL_apply]
  exact hf x hxK hxU

/-- Continuous linear embedding `CompactCkHolderSpace k γ U K F →L[ℝ]
CompactCkHolderSpace k β U K F` for `β ≤ γ` on a bounded open set `U`. -/
def inclusionExponentCLM {k : ℕ} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) {β γ : ℝ≥0} (hβγ : β ≤ γ) :
    CompactCkHolderSpace k γ U K F →L[ℝ] CompactCkHolderSpace k β U K F :=
  (vanishingOnSubmodule k γ U K F).liftQL
    ((mkCLM (K := K)).comp (PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL hU_bdd hβγ))
    (ker_inclusionExponentCLM hU_bdd hβγ)

theorem inclusionExponentCLM_def {k : ℕ} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) {β γ : ℝ≥0} (hβγ : β ≤ γ) :
    inclusionExponentCLM (k := k) (U := U) (K := K) (F := F) hU_bdd hβγ =
      (vanishingOnSubmodule k γ U K F).liftQL
        ((mkCLM (K := K)).comp (PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL hU_bdd hβγ))
        (fun f hf ↦ by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
          change (vanishingOnSubmodule k β U K F).mkQ _ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          intro x hxK hxU
          rw [PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL_apply]
          exact hf x hxK hxU) := by rfl

@[simp]
theorem inclusionExponentCLM_mkCLM {k : ℕ} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) {β γ : ℝ≥0} (hβγ : β ≤ γ)
    (f : PaperLib.PDE.DomainCkHolderSpace k γ U F) :
    inclusionExponentCLM (K := K) hU_bdd hβγ (mkCLM (K := K) f) =
      mkCLM (K := K) (PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL hU_bdd hβγ f) := by
  simp [inclusionExponentCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply]

@[simp]
theorem eval_inclusionExponentCLM {k : ℕ} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) {β γ : ℝ≥0} (hβγ : β ≤ γ)
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactCkHolderSpace k γ U K F) :
    eval x hxK hxU (inclusionExponentCLM hU_bdd hβγ u) = eval x hxK hxU u := by
  obtain ⟨f, rfl⟩ := mkCLM_surjective u
  simp [PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL_apply]

/-- The Hölder exponent decrease embedding `CompactCkHolderSpace k γ U K F →
CompactCkHolderSpace k β U K F` is a compact operator when `β < γ` on a bounded convex open set
`U` in finite dimensions. -/
theorem isCompactOperator_inclusionExponentCLM [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {k : ℕ} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))
    {β γ : ℝ≥0} (hβγ : β < γ) :
    IsCompactOperator
      (inclusionExponentCLM (k := k) (U := U) (K := K) (F := F) hU_bdd hβγ.le) := by
  let compCLM : PaperLib.PDE.DomainCkHolderSpace k γ U F →L[ℝ] CompactCkHolderSpace k β U K F :=
    (mkCLM (k := k) (γ := β) (U := U) (K := K) (F := F)).comp
      (PaperLib.PDE.DomainCkHolderSpace.inclusionExponentL hU_bdd hβγ.le)
  have hcomp : IsCompactOperator compCLM :=
    (PaperLib.PDE.DomainCkHolderSpace.isCompactOperator_inclusionExponentL
      (k := k) (U := U) (F := F) hU_bdd hU_conv hβγ).clm_comp (mkCLM (K := K))
  change IsCompactOperator
    (inclusionExponentCLM (k := k) (U := U) (K := K) (F := F) hU_bdd hβγ.le).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ (r := 1) zero_lt_one]
  have hsub_ball : Metric.closedBall (0 : CompactCkHolderSpace k γ U K F) 1 ⊆
      mkCLM (K := K) '' Metric.ball (0 : PaperLib.PDE.DomainCkHolderSpace k γ U F) 2 := by
    refine (Metric.closedBall_subset_ball one_lt_two).trans ?_
    exact Submodule.ball_subset_image_mkQL_ball (vanishingOnSubmodule k γ U K F) 2
  have himg : (inclusionExponentCLM hU_bdd hβγ.le).toLinearMap '' Metric.closedBall 0 1 ⊆
      compCLM.toLinearMap '' Metric.closedBall 0 2 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨f, hf, rfl⟩ := hsub_ball hu
    exact ⟨f, Metric.ball_subset_closedBall hf, by simp [compCLM]⟩
  have hcompact2 : IsCompact (closure (compCLM.toLinearMap '' Metric.closedBall 0 2)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall compCLM.toLinearMap
      (r := 2) zero_lt_two).mp hcomp
  exact hcompact2.of_isClosed_subset isClosed_closure (closure_mono himg)

/-- Constant function element of `CompactCkHolderSpace k γ U K F` on a convex open domain `U`. -/
def constOfConvex [CompleteSpace F] {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E} {K : Set E}
    (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ) (c : F) : CompactCkHolderSpace k γ U K F :=
  mkCLM (PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn (k := k) (α := γ) (U := U) hU
    (fun _ ↦ c) contDiffOn_const
    (fun i _ ↦ ⟨‖c‖, fun x _ ↦ by
      cases i with
      | zero => simp [iteratedFDeriv_zero_eq_comp]
      | succ n => simp [iteratedFDeriv_succ_const]⟩)
    hγ
    (show HolderOnWith 0 γ (_root_.iteratedFDeriv ℝ k fun _ : E ↦ c) (U : Set E) from
      fun x _ y _ ↦ by
        cases k with
        | zero => simp [iteratedFDeriv_zero_eq_comp]
        | succ n => simp [iteratedFDeriv_succ_const]))

theorem constOfConvex_def [CompleteSpace F] {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E}
    {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ) (c : F) :
    constOfConvex (k := k) (γ := γ) (U := U) (K := K) hU hγ c =
      mkCLM (PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn (k := k) (α := γ) (U := U) hU
        (fun _ ↦ c) contDiffOn_const
        (fun i _ ↦ ⟨‖c‖, fun x _ ↦ by
          cases i with
          | zero => simp [iteratedFDeriv_zero_eq_comp]
          | succ n => simp [iteratedFDeriv_succ_const]⟩)
        hγ
        (show HolderOnWith 0 γ (_root_.iteratedFDeriv ℝ k fun _ : E ↦ c) (U : Set E) from
          fun x _ y _ ↦ by
            cases k with
            | zero => simp [iteratedFDeriv_zero_eq_comp]
            | succ n => simp [iteratedFDeriv_succ_const])) := by rfl

@[simp]
theorem eval_constOfConvex [CompleteSpace F] {k : ℕ} {γ : ℝ≥0} {U : TopologicalSpace.Opens E}
    {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ) (c : F)
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    eval x hxK hxU (constOfConvex (k := k) (γ := γ) (U := U) (K := K) hU hγ c) = c := by
  simp only [constOfConvex, eval_mk]
  exact PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_closure
    hU (fun _ ↦ c) continuousOn_const _ _ hγ _ ⟨x, hxU⟩

end CompactCkHolderSpace

end CompactCkHolder

/-! ## Section 3: Domain Smooth Banach Space `DomainCkSpace` and Temporal Hölder Spaces -/

section DomainCk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local `NormedAddCommGroup` instance on bounded continuous derivative fields over `closure U`. -/
local instance instNormedAddCommGroupDomainCkBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens E) (m : ℕ) :
    NormedAddCommGroup (closure (U : Set E) →ᵇ (E [×m]→L[ℝ] F)) :=
  inferInstance

/-- Local `NormedSpace ℝ` instance on bounded continuous derivative fields over `closure U`. -/
local instance instNormedSpaceDomainCkBCF
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens E) (m : ℕ) :
    NormedSpace ℝ (closure (U : Set E) →ᵇ (E [×m]→L[ℝ] F)) :=
  inferInstance

/-- Shared helper: a uniform limit on an open set `U` of `C^1` jets preserves `HasFDerivAt`. -/
private theorem hasFDerivAt_of_tendsto_bcf {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {U : TopologicalSpace.Opens E}
    (L : H ≃ₗᵢ[ℝ] (E →L[ℝ] G))
    {fSeq : ℕ → closure (U : Set E) →ᵇ G} {f : closure (U : Set E) →ᵇ G}
    {dSeq : ℕ → closure (U : Set E) →ᵇ H} {d : closure (U : Set E) →ᵇ H}
    (hf : Filter.Tendsto fSeq Filter.atTop (nhds f))
    (hd : Filter.Tendsto dSeq Filter.atTop (nhds d))
    (hderiv : ∀ n, ∀ x (hx : x ∈ (U : Set E)),
      HasFDerivAt (PaperLib.PDE.ckExtendZero U (fSeq n))
        (L (dSeq n ⟨x, subset_closure hx⟩)) x)
    {x : E} (hx : x ∈ (U : Set E)) :
    HasFDerivAt (PaperLib.PDE.ckExtendZero U f) (L (d ⟨x, subset_closure hx⟩)) x := by
  have hUnif : TendstoUniformlyOn
      (fun n y ↦ L (PaperLib.PDE.ckExtendZero U (dSeq n) y))
      (fun y ↦ L (PaperLib.PDE.ckExtendZero U d y)) Filter.atTop (U : Set E) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, L.norm_map,
      PaperLib.PDE.ckExtendZero_of_mem U d (subset_closure hy),
      PaperLib.PDE.ckExtendZero_of_mem U (dSeq n) (subset_closure hy), ← dist_eq_norm, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (hN n hn)
  have hPt : ∀ y ∈ (U : Set E), Filter.Tendsto (fun n ↦ PaperLib.PDE.ckExtendZero U (fSeq n) y)
      Filter.atTop (nhds (PaperLib.PDE.ckExtendZero U f y)) := by
    intro y hy
    simp_rw [PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hy)]
    exact (BoundedContinuousFunction.evalCLM ℝ ⟨y, subset_closure hy⟩).continuous.tendsto f
      |>.comp hf
  have hStep : ∀ n, ∀ y ∈ (U : Set E),
      HasFDerivAt (PaperLib.PDE.ckExtendZero U (fSeq n))
        (L (PaperLib.PDE.ckExtendZero U (dSeq n) y)) y := by
    intro n y hy
    rw [PaperLib.PDE.ckExtendZero_of_mem U (dSeq n) (subset_closure hy)]
    exact hderiv n y hy
  have hres := hasFDerivAt_of_tendstoUniformlyOn U.isOpen hUnif hStep hPt hx
  rwa [PaperLib.PDE.ckExtendZero_of_mem U d (subset_closure hx)] at hres

/-- The Banach space `C^l(closure U; F)` of `l`-times continuously differentiable functions on `U`
whose derivatives through order `l` extend to bounded continuous functions on `closure U`, equipped
with the `L¹` jet norm `∑ i : Fin (l + 1), ‖D^i f‖_∞`. -/
@[expose] def DomainCkSpace (l : ℕ) (U : TopologicalSpace.Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  let sub : Submodule ℝ
      (PiLp 1 fun i : Fin (l + 1) ↦ closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F)) :=
    { carrier := {g | ∀ (i : Fin l) (x : E) (hx : x ∈ (U : Set E)),
        HasFDerivAt (PaperLib.PDE.ckExtendZero U (g.ofLp i.castSucc))
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F
            (g.ofLp i.succ ⟨x, subset_closure hx⟩)) x}
      zero_mem' := fun i x hx ↦ by
        simp only [WithLp.ofLp_zero, Pi.zero_apply, PaperLib.PDE.ckExtendZero_zero,
          FunLike.coe_zero, map_zero]
        exact hasFDerivAt_const 0 x
      add_mem' := fun {f g} hf hg i x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        simp only [WithLp.ofLp_add, Pi.add_apply, PaperLib.PDE.ckExtendZero_add,
          FunLike.coe_add, map_add]
        exact (hf i x hx).add (hg i x hx)
      smul_mem' := fun c {f} hf i x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hf ⊢
        simp only [WithLp.ofLp_smul, Pi.smul_apply, PaperLib.PDE.ckExtendZero_smul,
          FunLike.coe_smul, map_smul]
        exact (hf i x hx).const_smul c }
  sub

theorem domainCkSpace_def (l : ℕ) (U : TopologicalSpace.Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    DomainCkSpace l U F =
      {g : PiLp 1 fun i : Fin (l + 1) ↦ closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F) //
        ∀ (i : Fin l) (x : E) (hx : x ∈ (U : Set E)),
          HasFDerivAt (PaperLib.PDE.ckExtendZero U (g.ofLp i.castSucc))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F
              (g.ofLp i.succ ⟨x, subset_closure hx⟩)) x} := rfl

namespace DomainCkSpace

private abbrev Ambient (l : ℕ) (U : TopologicalSpace.Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  PiLp 1 fun i : Fin (l + 1) ↦ closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F)

private theorem isClosed_jetSet (l : ℕ) (U : TopologicalSpace.Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed {g : Ambient l U F | ∀ (i : Fin l) (x : E) (hx : x ∈ (U : Set E)),
      HasFDerivAt (PaperLib.PDE.ckExtendZero U (g.ofLp i.castSucc))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F
          (g.ofLp i.succ ⟨x, subset_closure hx⟩)) x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim i x hx
  have hf : Filter.Tendsto (fun n ↦ (u n).ofLp i.castSucc) Filter.atTop
      (nhds (g.ofLp i.castSucc)) :=
    ((continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 1 _)).tendsto g |>.comp hlim
  have hd : Filter.Tendsto (fun n ↦ (u n).ofLp i.succ) Filter.atTop (nhds (g.ofLp i.succ)) :=
    ((continuous_apply i.succ).comp (PiLp.continuous_ofLp 1 _)).tendsto g |>.comp hlim
  exact hasFDerivAt_of_tendsto_bcf
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F)
    hf hd (fun n y hy ↦ hu n i y hy) hx

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instNormedAddCommGroup {l : ℕ} {U : TopologicalSpace.Opens E} :
    NormedAddCommGroup (DomainCkSpace l U F) := by
  unfold DomainCkSpace
  infer_instance

instance instNormedSpace {l : ℕ} {U : TopologicalSpace.Opens E} :
    NormedSpace ℝ (DomainCkSpace l U F) := by
  unfold DomainCkSpace
  infer_instance

instance instCompleteSpace [CompleteSpace F] {l : ℕ} {U : TopologicalSpace.Opens E} :
    CompleteSpace (DomainCkSpace l U F) := by
  unfold DomainCkSpace
  exact (isClosed_jetSet l U F).completeSpace_coe

/-- The `i`-th continuous derivative jet component on `closure U`. -/
def iteratedFDeriv {l : ℕ} {U : TopologicalSpace.Opens E}
    (f : DomainCkSpace l U F) (i : Fin (l + 1)) :
    closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F) :=
  f.1.ofLp i

theorem iteratedFDeriv_def {l : ℕ} {U : TopologicalSpace.Opens E}
    (f : DomainCkSpace l U F) (i : Fin (l + 1)) :
    f.iteratedFDeriv i = f.1.ofLp i := by rfl

theorem hasFDerivAt_iteratedFDeriv {l : ℕ} {U : TopologicalSpace.Opens E}
    (f : DomainCkSpace l U F) (i : Fin l) {x : E} (hx : x ∈ (U : Set E)) :
    HasFDerivAt (PaperLib.PDE.ckExtendZero U (f.iteratedFDeriv i.castSucc))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F
        (f.iteratedFDeriv i.succ ⟨x, subset_closure hx⟩)) x :=
  f.2 i x hx

/-- Underlying continuous function `closure U → F`. -/
def toFun {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F)
    (x : closure (U : Set E)) : F :=
  continuousMultilinearCurryFin0 ℝ E F (f.iteratedFDeriv 0 x)

theorem toFun_def {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F)
    (x : closure (U : Set E)) :
    f.toFun x = continuousMultilinearCurryFin0 ℝ E F (f.iteratedFDeriv 0 x) := by rfl

/-- Extension of `f.toFun` by `0` outside `closure U`. -/
def toAmbientFun {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F) (x : E) : F :=
  continuousMultilinearCurryFin0 ℝ E F (PaperLib.PDE.ckExtendZero U (f.iteratedFDeriv 0) x)

theorem toAmbientFun_def {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F)
    (x : E) :
    f.toAmbientFun x =
      continuousMultilinearCurryFin0 ℝ E F
        (PaperLib.PDE.ckExtendZero U (f.iteratedFDeriv 0) x) := by
  rfl

theorem toAmbientFun_of_mem {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F)
    {x : E} (hx : x ∈ closure (U : Set E)) : f.toAmbientFun x = f.toFun ⟨x, hx⟩ := by
  exact congrArg (continuousMultilinearCurryFin0 ℝ E F)
    (PaperLib.PDE.ckExtendZero_of_mem U (f.iteratedFDeriv 0) hx)

/-- On `U`, the `i`-th iterated Fréchet derivative of `f.toAmbientFun` equals
`f.iteratedFDeriv i`. -/
theorem iteratedFDeriv_toAmbientFun_eq {l : ℕ} {U : TopologicalSpace.Opens E}
    (f : DomainCkSpace l U F) (i : Fin (l + 1)) {x : E} (hx : x ∈ (U : Set E)) :
    _root_.iteratedFDeriv ℝ i.1 f.toAmbientFun x = f.iteratedFDeriv i ⟨x, subset_closure hx⟩ := by
  revert x
  induction i using Fin.induction with
  | zero =>
    intro x hx
    let g0 : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F) := f.iteratedFDeriv 0
    change _root_.iteratedFDeriv ℝ 0 f.toAmbientFun x = g0 ⟨x, subset_closure hx⟩
    rw [iteratedFDeriv_zero_eq_comp]
    ext v
    have hv : v = ![] := Subsingleton.elim v ![]
    subst hv
    rw [Function.comp_apply, continuousMultilinearCurryFin0_symm_apply,
      f.toAmbientFun_of_mem (subset_closure hx), ContinuousMultilinearMap.uncurry0_apply, toFun]
    change continuousMultilinearCurryFin0 ℝ E F (g0 ⟨x, subset_closure hx⟩) =
      g0 ⟨x, subset_closure hx⟩ ![]
    rw [continuousMultilinearCurryFin0_apply]
    congr 1
    exact Subsingleton.elim _ _
  | succ j ih =>
    intro x hx
    have heq : _root_.iteratedFDeriv ℝ j.1 f.toAmbientFun =ᶠ[nhds x]
        PaperLib.PDE.ckExtendZero U (f.iteratedFDeriv j.castSucc) := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      have ih' : _root_.iteratedFDeriv ℝ j.1 f.toAmbientFun y =
          f.iteratedFDeriv j.castSucc ⟨y, subset_closure hy⟩ := ih hy
      rw [ih', PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hy)]
    have hderiv := (f.2 j x hx).congr_of_eventuallyEq heq
    change _root_.iteratedFDeriv ℝ (j.1 + 1) f.toAmbientFun x =
      f.iteratedFDeriv j.succ ⟨x, subset_closure hx⟩
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hderiv.fderiv,
      LinearIsometryEquiv.symm_apply_apply]
    rfl

theorem ext_on_open {l : ℕ} {U : TopologicalSpace.Opens E} {f g : DomainCkSpace l U F}
    (h : ∀ x (hx : x ∈ (U : Set E)),
      f.toFun ⟨x, subset_closure hx⟩ = g.toFun ⟨x, subset_closure hx⟩) :
    f = g := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  ext1 y
  have hdense := PaperLib.PDE.dense_open_in_closure (U : Set E)
  have hclosed : IsClosed
      {z : closure (U : Set E) | f.iteratedFDeriv i z = g.iteratedFDeriv i z} :=
    isClosed_eq (f.iteratedFDeriv i).continuous (g.iteratedFDeriv i).continuous
  have hsub : {z : closure (U : Set E) | (z : E) ∈ (U : Set E)} ⊆
      {z : closure (U : Set E) | f.iteratedFDeriv i z = g.iteratedFDeriv i z} := by
    intro z hz
    have hEqAmb : f.toAmbientFun =ᶠ[nhds (z : E)] g.toAmbientFun := by
      filter_upwards [U.isOpen.mem_nhds hz] with w hw
      rw [f.toAmbientFun_of_mem (subset_closure hw), g.toAmbientFun_of_mem (subset_closure hw),
        h w hw]
    change f.iteratedFDeriv i z = g.iteratedFDeriv i z
    have h1 := f.iteratedFDeriv_toAmbientFun_eq i hz
    have h2 := g.iteratedFDeriv_toAmbientFun_eq i hz
    have h3 : _root_.iteratedFDeriv ℝ i.1 f.toAmbientFun z =
        _root_.iteratedFDeriv ℝ i.1 g.toAmbientFun z :=
      (hEqAmb.iteratedFDeriv ℝ i.1).self_of_nhds
    exact h1.symm.trans (h3.trans h2)
  have hcl := closure_mono hsub
  rw [hdense.closure_eq, hclosed.closure_eq] at hcl
  exact hcl (Set.mem_univ y)

theorem toFun_injective {l : ℕ} {U : TopologicalSpace.Opens E} :
    Function.Injective (toFun (l := l) (U := U) (F := F)) := by
  intro f g h
  exact ext_on_open fun x hx ↦ congr_fun h ⟨x, subset_closure hx⟩

instance instFunLike {l : ℕ} {U : TopologicalSpace.Opens E} :
    FunLike (DomainCkSpace l U F) (closure (U : Set E)) F where
  coe := toFun
  coe_injective := toFun_injective

theorem toFun_eq_coe {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F) :
    f.toFun = ⇑f := rfl

@[ext]
theorem ext {l : ℕ} {U : TopologicalSpace.Opens E} {f g : DomainCkSpace l U F}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Every element of `DomainCkSpace l U F` is `C^l` on the open set `U`. -/
theorem contDiffOn {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F) :
    ContDiffOn ℝ l f.toAmbientFun (U : Set E) := by
  change ContDiffOn ℝ ((l : ℕ∞) : WithTop ℕ∞) f.toAmbientFun (U : Set E)
  rw [contDiffOn_iff_continuousOn_differentiableOn U.isOpen.uniqueDiffOn]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hml : m ≤ l := Nat.cast_le.mp hm
    let idx : Fin (l + 1) := ⟨m, Nat.lt_succ_of_le hml⟩
    have hcont_cl : ContinuousOn (PaperLib.PDE.ckExtendZero U (f.iteratedFDeriv idx))
        (closure (U : Set E)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (f.iteratedFDeriv idx).continuous.congr fun ⟨y, hy⟩ ↦
        (PaperLib.PDE.ckExtendZero_of_mem U _ hy).symm
    refine (hcont_cl.mono subset_closure).congr fun x hx ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen m U.isOpen hx, f.iteratedFDeriv_toAmbientFun_eq idx hx,
      PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hx)]
  · have hml : m < l := Nat.cast_lt.mp hm
    let idx : Fin l := ⟨m, hml⟩
    intro x hx
    have heq : _root_.iteratedFDeriv ℝ m f.toAmbientFun =ᶠ[nhds x]
        PaperLib.PDE.ckExtendZero U (f.iteratedFDeriv idx.castSucc) := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      have h1 : _root_.iteratedFDeriv ℝ m f.toAmbientFun y =
          f.iteratedFDeriv idx.castSucc ⟨y, subset_closure hy⟩ :=
        f.iteratedFDeriv_toAmbientFun_eq idx.castSucc hy
      rw [h1, PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hy)]
    have hdiff : DifferentiableAt ℝ (_root_.iteratedFDeriv ℝ m f.toAmbientFun) x :=
      ((f.2 idx x hx).congr_of_eventuallyEq heq).differentiableAt
    have hwithin : DifferentiableWithinAt ℝ (fun y ↦ iteratedFDerivWithin ℝ m f.toAmbientFun U y)
        U x :=
      hdiff.differentiableWithinAt.congr
        (fun y hy ↦ iteratedFDerivWithin_of_isOpen m U.isOpen hy)
        (iteratedFDerivWithin_of_isOpen m U.isOpen hx)
    exact hwithin

theorem continuousOn_closure {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F) :
    ContinuousOn f.toAmbientFun (closure (U : Set E)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous (fun x : closure (U : Set E) ↦ f.toFun x) :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (f.iteratedFDeriv 0).continuous
  exact hcont.congr fun ⟨x, hx⟩ ↦ (f.toAmbientFun_of_mem hx).symm

theorem norm_eq {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F) :
    ‖f‖ = ∑ i : Fin (l + 1), ‖f.iteratedFDeriv i‖ := by
  change ‖f.1‖ = _
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem norm_iteratedFDeriv_le {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F)
    (i : Fin (l + 1)) : ‖f.iteratedFDeriv i‖ ≤ ‖f‖ := by
  rw [norm_eq]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (f.iteratedFDeriv j)) (Finset.mem_univ i)

theorem norm_apply_le {l : ℕ} {U : TopologicalSpace.Opens E} (f : DomainCkSpace l U F)
    (x : closure (U : Set E)) : ‖f x‖ ≤ ‖f‖ := by
  let g0 : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F) := f.iteratedFDeriv 0
  change ‖continuousMultilinearCurryFin0 ℝ E F (g0 x)‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact (BoundedContinuousFunction.norm_coe_le_norm g0 x).trans (f.norm_iteratedFDeriv_le 0)

@[simp]
theorem iteratedFDeriv_zero {l : ℕ} {U : TopologicalSpace.Opens E} (i : Fin (l + 1)) :
    (0 : DomainCkSpace l U F).iteratedFDeriv i = 0 := by rfl

@[simp]
theorem iteratedFDeriv_add {l : ℕ} {U : TopologicalSpace.Opens E} (f g : DomainCkSpace l U F)
    (i : Fin (l + 1)) :
    (f + g).iteratedFDeriv i = f.iteratedFDeriv i + g.iteratedFDeriv i := by rfl

@[simp]
theorem iteratedFDeriv_smul {l : ℕ} {U : TopologicalSpace.Opens E} (c : ℝ)
    (f : DomainCkSpace l U F) (i : Fin (l + 1)) :
    (c • f).iteratedFDeriv i = c • f.iteratedFDeriv i := by rfl

@[simp]
theorem coe_zero {l : ℕ} {U : TopologicalSpace.Opens E} :
    ⇑(0 : DomainCkSpace l U F) = 0 := by
  ext x
  change continuousMultilinearCurryFin0 ℝ E F
    ((0 : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F)) x) = 0
  simp

@[simp]
theorem coe_add {l : ℕ} {U : TopologicalSpace.Opens E} (f g : DomainCkSpace l U F) :
    ⇑(f + g) = f + g := by
  ext x
  let g0 : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F) := f.iteratedFDeriv 0
  let h0 : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F) := g.iteratedFDeriv 0
  change continuousMultilinearCurryFin0 ℝ E F ((g0 + h0) x) =
    continuousMultilinearCurryFin0 ℝ E F (g0 x) + continuousMultilinearCurryFin0 ℝ E F (h0 x)
  rw [FunLike.coe_add, Pi.add_apply, map_add]

@[simp]
theorem coe_smul {l : ℕ} {U : TopologicalSpace.Opens E} (c : ℝ) (f : DomainCkSpace l U F) :
    ⇑(c • f) = c • ⇑f := by
  ext x
  let g0 : closure (U : Set E) →ᵇ (E [×0]→L[ℝ] F) := f.iteratedFDeriv 0
  change continuousMultilinearCurryFin0 ℝ E F ((c • g0) x) =
    c • continuousMultilinearCurryFin0 ℝ E F (g0 x)
  rw [FunLike.coe_smul, Pi.smul_apply, map_smul]

/-- Continuous linear map extracting the `i`-th derivative jet component. -/
def iteratedFDerivL {l : ℕ} {U : TopologicalSpace.Opens E} (i : Fin (l + 1)) :
    DomainCkSpace l U F →L[ℝ] (closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.iteratedFDeriv i
      map_add' := fun f g ↦ iteratedFDeriv_add f g i
      map_smul' := fun c f ↦ iteratedFDeriv_smul c f i }
    1 (fun f ↦ by simpa using f.norm_iteratedFDeriv_le i)

theorem iteratedFDerivL_def {l : ℕ} {U : TopologicalSpace.Opens E} (i : Fin (l + 1)) :
    iteratedFDerivL (l := l) (U := U) (F := F) i =
      LinearMap.mkContinuous
        { toFun := fun f ↦ f.iteratedFDeriv i
          map_add' := fun f g ↦ iteratedFDeriv_add f g i
          map_smul' := fun c f ↦ iteratedFDeriv_smul c f i }
        1 (fun f ↦ by simpa using f.norm_iteratedFDeriv_le i) := by rfl

@[simp]
theorem iteratedFDerivL_apply {l : ℕ} {U : TopologicalSpace.Opens E} (i : Fin (l + 1))
    (f : DomainCkSpace l U F) : iteratedFDerivL i f = f.iteratedFDeriv i := by rfl

/-- Point evaluation continuous linear map on `DomainCkSpace l U F`. -/
def evalCLM {l : ℕ} {U : TopologicalSpace.Opens E} (x : closure (U : Set E)) :
    DomainCkSpace l U F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
    1 (fun f ↦ by simpa using f.norm_apply_le x)

theorem evalCLM_def {l : ℕ} {U : TopologicalSpace.Opens E} (x : closure (U : Set E)) :
    evalCLM (l := l) (U := U) (F := F) x =
      LinearMap.mkContinuous
        { toFun := fun f ↦ f x
          map_add' := fun f g ↦ by simp
          map_smul' := fun c f ↦ by simp }
        1 (fun f ↦ by simpa using f.norm_apply_le x) := by rfl

@[simp]
theorem evalCLM_apply {l : ℕ} {U : TopologicalSpace.Opens E} (x : closure (U : Set E))
    (f : DomainCkSpace l U F) : evalCLM x f = f x := by rfl

/-- Constant function element of `DomainCkSpace l U F`. -/
def const {l : ℕ} {U : TopologicalSpace.Opens E} (c : F) : DomainCkSpace l U F :=
  ⟨WithLp.toLp 1 fun i : Fin (l + 1) ↦
    match i with
    | ⟨0, _⟩ => BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)
    | ⟨_ + 1, _⟩ => 0, by
    intro i x hx
    rcases i with ⟨n, hn⟩
    cases n with
    | zero =>
      have hconst : PaperLib.PDE.ckExtendZero U
          (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c))
          =ᶠ[nhds x] fun _ ↦ (continuousMultilinearCurryFin0 ℝ E F).symm c := by
        filter_upwards [U.isOpen.mem_nhds hx] with y hy
        simp [PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hy)]
      change HasFDerivAt (PaperLib.PDE.ckExtendZero U
          (BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)))
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 ↦ E) F
            ((0 : closure (U : Set E) →ᵇ (E [×1]→L[ℝ] F)) ⟨x, subset_closure hx⟩)) x
      simpa using (hasFDerivAt_const _ x).congr_of_eventuallyEq hconst
    | succ m =>
      change HasFDerivAt
          (PaperLib.PDE.ckExtendZero U (0 : closure (U : Set E) →ᵇ (E [×m + 1]→L[ℝ] F)))
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 2) ↦ E) F
            ((0 : closure (U : Set E) →ᵇ (E [×m + 2]→L[ℝ] F)) ⟨x, subset_closure hx⟩)) x
      simpa [PaperLib.PDE.ckExtendZero_zero] using hasFDerivAt_const (0 : E [×m + 1]→L[ℝ] F) x⟩

theorem const_def {l : ℕ} {U : TopologicalSpace.Opens E} (c : F) :
    (const (l := l) (U := U) c : DomainCkSpace l U F).1 =
      WithLp.toLp 1 fun i : Fin (l + 1) ↦
        match i with
        | ⟨0, _⟩ =>
            BoundedContinuousFunction.const _ ((continuousMultilinearCurryFin0 ℝ E F).symm c)
        | ⟨_ + 1, _⟩ => 0 := by rfl

@[simp]
theorem const_apply {l : ℕ} {U : TopologicalSpace.Opens E} (c : F) (x : closure (U : Set E)) :
    const (l := l) (U := U) c x = c := by
  have h0 : const (l := l) (U := U) c x =
      continuousMultilinearCurryFin0 ℝ E F ((continuousMultilinearCurryFin0 ℝ E F).symm c) := rfl
  rw [h0]
  exact LinearIsometryEquiv.apply_symm_apply _ c

theorem norm_const_le {l : ℕ} {U : TopologicalSpace.Opens E} (c : F) :
    ‖const (l := l) (U := U) c‖ ≤ ‖c‖ := by
  rw [norm_eq, Finset.sum_eq_single (0 : Fin (l + 1))]
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg c)).mpr fun _ ↦ ?_
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm c‖ ≤ ‖c‖
    simp
  · intro i _ hi
    cases i with
    | mk n hn =>
      cases n with
      | zero => exact absurd rfl hi
      | succ m =>
        have hzero : (const (l := l) (U := U) c).iteratedFDeriv ⟨m + 1, hn⟩ = 0 := rfl
        rw [hzero, norm_zero]
  · intro h; exact absurd (Finset.mem_univ 0) h

theorem norm_const {l : ℕ} {U : TopologicalSpace.Opens E} [Nonempty (closure (U : Set E))]
    (c : F) : ‖const (l := l) (U := U) c‖ = ‖c‖ := by
  refine le_antisymm (norm_const_le c) ?_
  obtain ⟨x⟩ := ‹Nonempty (closure (U : Set E))›
  simpa using (const (l := l) (U := U) c).norm_apply_le x

/-- Construct an element of `DomainCkSpace l U F` from a `C^l` function on `U` whose derivatives
through order `l` extend to bounded continuous functions on `closure U`. -/
def ofContDiffOn {l : ℕ} {U : TopologicalSpace.Opens E} (g : E → F)
    (hg_ext : ∀ i : Fin (l + 1), closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F))
    (hg_eq : ∀ (i : Fin (l + 1)) (x : E) (hx : x ∈ (U : Set E)),
      _root_.iteratedFDeriv ℝ i.1 g x = hg_ext i ⟨x, subset_closure hx⟩)
    (hg_cd : ContDiffOn ℝ l g (U : Set E)) : DomainCkSpace l U F :=
  ⟨WithLp.toLp 1 hg_ext, by
    intro i x hx
    have hdiff : DifferentiableAt ℝ (_root_.iteratedFDeriv ℝ i.1 g) x := by
      have hg_cd' : ContDiffOn ℝ ((l : ℕ∞) : WithTop ℕ∞) g (U : Set E) := hg_cd
      have hcd := (contDiffOn_iff_continuousOn_differentiableOn U.isOpen.uniqueDiffOn).mp hg_cd'
      have hwa := hcd.2 i.1 (Nat.cast_lt.mpr i.2) x hx
      have hwa' := hwa.congr (fun y hy ↦ (iteratedFDerivWithin_of_isOpen i.1 U.isOpen hy).symm)
        (iteratedFDerivWithin_of_isOpen i.1 U.isOpen hx).symm
      exact hwa'.differentiableAt (U.isOpen.mem_nhds hx)
    have hfd : HasFDerivAt (_root_.iteratedFDeriv ℝ i.1 g)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F
          (hg_ext i.succ ⟨x, subset_closure hx⟩)) x := by
      have h := hdiff.hasFDerivAt
      have heq : fderiv ℝ (_root_.iteratedFDeriv ℝ i.1 g) x =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i.1 + 1) ↦ E) F
            (hg_ext i.succ ⟨x, subset_closure hx⟩) := by
        have hsucc := hg_eq i.succ x hx
        change _root_.iteratedFDeriv ℝ (i.1 + 1) g x = hg_ext i.succ ⟨x, subset_closure hx⟩ at hsucc
        rw [← hsucc, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rwa [heq] at h
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    have h1 : _root_.iteratedFDeriv ℝ i.1 g y = hg_ext i.castSucc ⟨y, subset_closure hy⟩ :=
      hg_eq i.castSucc y hy
    rw [PaperLib.PDE.ckExtendZero_of_mem U _ (subset_closure hy), ← h1]⟩

theorem ofContDiffOn_def {l : ℕ} {U : TopologicalSpace.Opens E} (g : E → F)
    (hg_ext : ∀ i : Fin (l + 1), closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F))
    (hg_eq : ∀ (i : Fin (l + 1)) (x : E) (hx : x ∈ (U : Set E)),
      _root_.iteratedFDeriv ℝ i.1 g x = hg_ext i ⟨x, subset_closure hx⟩)
    (hg_cd : ContDiffOn ℝ l g (U : Set E)) :
    (ofContDiffOn g hg_ext hg_eq hg_cd).1 = WithLp.toLp 1 hg_ext := by rfl

@[simp]
theorem iteratedFDeriv_ofContDiffOn {l : ℕ} {U : TopologicalSpace.Opens E} (g : E → F)
    (hg_ext : ∀ i : Fin (l + 1), closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F))
    (hg_eq : ∀ (i : Fin (l + 1)) (x : E) (hx : x ∈ (U : Set E)),
      _root_.iteratedFDeriv ℝ i.1 g x = hg_ext i ⟨x, subset_closure hx⟩)
    (hg_cd : ContDiffOn ℝ l g (U : Set E)) (i : Fin (l + 1)) :
    (ofContDiffOn g hg_ext hg_eq hg_cd).iteratedFDeriv i = hg_ext i := by rfl

theorem ofContDiffOn_apply_of_mem {l : ℕ} {U : TopologicalSpace.Opens E} (g : E → F)
    (hg_ext : ∀ i : Fin (l + 1), closure (U : Set E) →ᵇ (E [×i.1]→L[ℝ] F))
    (hg_eq : ∀ (i : Fin (l + 1)) (x : E) (hx : x ∈ (U : Set E)),
      _root_.iteratedFDeriv ℝ i.1 g x = hg_ext i ⟨x, subset_closure hx⟩)
    (hg_cd : ContDiffOn ℝ l g (U : Set E)) {x : E} (hx : x ∈ (U : Set E)) :
    ofContDiffOn g hg_ext hg_eq hg_cd ⟨x, subset_closure hx⟩ = g x := by
  have h0 : ofContDiffOn g hg_ext hg_eq hg_cd ⟨x, subset_closure hx⟩ =
      continuousMultilinearCurryFin0 ℝ E F (hg_ext 0 ⟨x, subset_closure hx⟩) := rfl
  have h0eq : _root_.iteratedFDeriv ℝ 0 g x = hg_ext 0 ⟨x, subset_closure hx⟩ := hg_eq 0 x hx
  rw [h0, ← h0eq, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

end DomainCkSpace

/-- The Banach space `C^{1,γ/4}([0, T]; C^l(closure U; F))`. -/
abbrev TimeMetricSpace (l : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T (DomainCkSpace l U F)

/-- The closed `ℝ`-submodule of `Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F` consisting of
functions vanishing at `t = 0`. -/
def zeroInitTimeSubmodule (γ : ℝ≥0) (T : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F) where
  carrier := {β | ∀ hT : 0 ≤ T, β ⟨0, Set.left_mem_Icc.mpr hT⟩ = 0}
  zero_mem' hT := by simp
  add_mem' hf hg hT := by simp [hf hT, hg hT]
  smul_mem' c _ hf hT := by simp [hf hT]

theorem zeroInitTimeSubmodule_def (γ : ℝ≥0) (T : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (zeroInitTimeSubmodule γ T F : Set (Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F)) =
      {β | ∀ hT : 0 ≤ T, β ⟨0, Set.left_mem_Icc.mpr hT⟩ = 0} := by rfl

@[simp]
theorem mem_zeroInitTimeSubmodule_iff {γ : ℝ≥0} {T : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F} :
    β ∈ zeroInitTimeSubmodule γ T F ↔ ∀ hT : 0 ≤ T, β ⟨0, Set.left_mem_Icc.mpr hT⟩ = 0 := Iff.rfl

/-- `zeroInitTimeSubmodule` is closed in `IntervalCkHolderSpace 1 (γ / 4) 0 T F`. -/
theorem isClosed_zeroInitTimeSubmodule (γ : ℝ≥0) (T : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (zeroInitTimeSubmodule γ T F :
      Set (Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F)) := by
  have heq : (zeroInitTimeSubmodule γ T F :
      Set (Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F)) =
      ⋂ hT : 0 ≤ T,
        {β | Analysis.IntervalCkHolderSpace.evalCLM ⟨0, Set.left_mem_Icc.mpr hT⟩ β = 0} := by
    ext β; simp
  rw [heq]
  exact isClosed_iInter fun hT ↦
    isClosed_eq (Analysis.IntervalCkHolderSpace.evalCLM _).continuous continuous_const

instance instIsClosedZeroInitTimeSubmodule (γ : ℝ≥0) (T : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (zeroInitTimeSubmodule γ T F :
      Set (Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F)) :=
  isClosed_zeroInitTimeSubmodule γ T F

/-- The Banach space `C_0^{1,γ/4}([0, T]; F)` of `C^{1,γ/4}` curves vanishing at `t = 0`. -/
abbrev ZeroInitTimeHolderSpace (γ : ℝ≥0) (T : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  zeroInitTimeSubmodule γ T F

namespace ZeroInitTimeHolderSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical inclusion `ZeroInitTimeHolderSpace γ T F →L[ℝ]
IntervalCkHolderSpace 1 (γ / 4) 0 T F`. -/
def toIntervalCkHolderL {γ : ℝ≥0} {T : ℝ} :
    ZeroInitTimeHolderSpace γ T F →L[ℝ] Analysis.IntervalCkHolderSpace 1 (γ / 4) 0 T F :=
  (zeroInitTimeSubmodule γ T F).subtypeL

theorem toIntervalCkHolderL_def {γ : ℝ≥0} {T : ℝ} :
    toIntervalCkHolderL (γ := γ) (T := T) (F := F) = (zeroInitTimeSubmodule γ T F).subtypeL := by
  rfl

@[simp]
theorem eval_zero_eq_zero {γ : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (β : ZeroInitTimeHolderSpace γ T F) :
    (toIntervalCkHolderL β) ⟨0, Set.left_mem_Icc.mpr hT⟩ = 0 :=
  β.2 hT

end ZeroInitTimeHolderSpace

end DomainCk

/-! ## Section 4: Non-Vacuity Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Non-vacuity witness for `DomainCkSpace l U F`: any constant `c : F` defines an element with
exact evaluation `c` and norm `‖c‖` on any nonempty closure. -/
theorem domainCkSpace_const_witness {l : ℕ} {U : TopologicalSpace.Opens E}
    [Nonempty (closure (U : Set E))] (c : F) :
    ∃ f : DomainCkSpace l U F, (∀ x, f x = c) ∧ ‖f‖ = ‖c‖ :=
  ⟨DomainCkSpace.const c, fun x ↦ DomainCkSpace.const_apply c x, DomainCkSpace.norm_const c⟩

/-- Non-vacuity witness for `CompactCkHolderSpace k γ U K F` on a convex open domain `U`. -/
theorem compactCkHolderSpace_const_witness [CompleteSpace F] {k : ℕ} {γ : ℝ≥0}
    {U : TopologicalSpace.Opens E} {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ) (c : F) :
    ∃ u : CompactCkHolderSpace k γ U K F,
      ∀ x (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)),
        CompactCkHolderSpace.eval x hxK hxU u = c :=
  ⟨CompactCkHolderSpace.constOfConvex hU hγ c,
    fun x hxK hxU ↦ CompactCkHolderSpace.eval_constOfConvex hU hγ c x hxK hxU⟩

end Witnesses

end ParabolicHolder
