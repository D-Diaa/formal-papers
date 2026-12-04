module

public import PaperLib.Analysis.Holder.FourthOrderParabolic

import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Compact-Subset Quotient Fourth-Order Parabolic Hölder Banach Spaces

Canonical quotient fourth-order parabolic Hölder Banach spaces
`C^{m, [m/4]^-, γ}([0, T] × K; F)` on space-time cylinders `[0, T] × K` for subsets `K ⊆ E`
(intersected with `closure U`), constructed as normed quotients of
`ParabolicHolder.ParabolicOrder4Space m γ T U F` by the closed submodule of functions vanishing on
`[0, T] × (K ∩ closure U)`:

* Closed vanishing submodule `ParabolicHolder.parabolicVanishingOnSubmodule` and quotient Banach
  space `ParabolicHolder.CompactParabolicOrder4Space`.
* Quotient projection `mkCLM`, point evaluation `evalCLM`/`eval`, extensionality `ext_iff`,
  subset restriction `restrictCLM`, and constant elements `const`.
* Spatial `C^{m,γ}` time-slice operator `timeSliceCLM` into `CompactCkHolderSpace m γ U K F`,
  temporal differentiation `timeDerivCLM` for `4 ≤ m` and `0 < T`, and interior time-derivative
  compatibility `hasDerivAt_of_eq_eval`.
* Constant-function non-vacuity witness `ParabolicHolder.compactParabolicOrder4Space_const_witness`.

All results are proved under standard Lean axioms.

## Main declarations

* `ParabolicHolder.parabolicVanishingOnSubmodule`,
  `ParabolicHolder.isClosed_parabolicVanishingOnSubmodule`,
  `ParabolicHolder.instIsClosedParabolicVanishingOnSubmodule`,
  `ParabolicHolder.CompactParabolicOrder4Space`: closed vanishing submodule and quotient
  fourth-order parabolic Hölder Banach space.
* `ParabolicHolder.CompactParabolicOrder4Space.mkCLM`,
  `ParabolicHolder.CompactParabolicOrder4Space.evalCLM`,
  `ParabolicHolder.CompactParabolicOrder4Space.eval`,
  `ParabolicHolder.CompactParabolicOrder4Space.ext_iff`,
  `ParabolicHolder.CompactParabolicOrder4Space.restrictCLM`,
  `ParabolicHolder.CompactParabolicOrder4Space.const`: quotient projection, point evaluation,
  extensionality, restriction, and constants.
* `ParabolicHolder.CompactParabolicOrder4Space.timeSliceCLM`,
  `ParabolicHolder.CompactParabolicOrder4Space.timeDerivCLM`,
  `ParabolicHolder.CompactParabolicOrder4Space.hasDerivAt_of_eq_eval`: spatial time-slice and
  temporal differentiation operators on compact-subset parabolic quotients.
* `ParabolicHolder.compactParabolicOrder4Space_const_witness`: non-vacuity witness.
-/

public section

noncomputable section

open scoped NNReal Topology BoundedContinuousFunction

namespace ParabolicHolder

/-! ## Section 1: Vanishing Submodule and Quotient Space -/

section CompactParabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed `ℝ`-submodule of functions in `ParabolicOrder4Space m γ T U F` vanishing on
`[0, T] × (K ∩ closure U)`. -/
def parabolicVanishingOnSubmodule (m : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E)
    (K : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (ParabolicOrder4Space m γ T U F) where
  carrier := {u | ∀ (t : Set.Icc (0 : ℝ) T) (x : E) (_hxK : x ∈ K)
      (hxU : x ∈ closure (U : Set E)), u.eval t ⟨x, hxU⟩ = 0}
  zero_mem' _ _ _ _ := by simp
  add_mem' hu hv t x hxK hxU := by simp [hu t x hxK hxU, hv t x hxK hxU]
  smul_mem' _ _ hu t x hxK hxU := by simp [hu t x hxK hxU]

theorem parabolicVanishingOnSubmodule_def (m : ℕ) (γ : ℝ≥0) (T : ℝ)
    (U : TopologicalSpace.Opens E) (K : Set E) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    (parabolicVanishingOnSubmodule m γ T U K F : Set (ParabolicOrder4Space m γ T U F)) =
      {u | ∀ (t : Set.Icc (0 : ℝ) T) (x : E) (_hxK : x ∈ K)
        (hxU : x ∈ closure (U : Set E)), u.eval t ⟨x, hxU⟩ = 0} := by rfl

@[simp]
theorem mem_parabolicVanishingOnSubmodule_iff {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : ParabolicOrder4Space m γ T U F} :
    u ∈ parabolicVanishingOnSubmodule m γ T U K F ↔
      ∀ (t : Set.Icc (0 : ℝ) T) (x : E) (_hxK : x ∈ K)
        (hxU : x ∈ closure (U : Set E)), u.eval t ⟨x, hxU⟩ = 0 := Iff.rfl

/-- `parabolicVanishingOnSubmodule` is closed in `ParabolicOrder4Space m γ T U F`. -/
theorem isClosed_parabolicVanishingOnSubmodule (m : ℕ) (γ : ℝ≥0) (T : ℝ)
    (U : TopologicalSpace.Opens E) (K : Set E) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    IsClosed (parabolicVanishingOnSubmodule m γ T U K F :
      Set (ParabolicOrder4Space m γ T U F)) := by
  have heq : (parabolicVanishingOnSubmodule m γ T U K F :
      Set (ParabolicOrder4Space m γ T U F)) =
      ⋂ (t : Set.Icc (0 : ℝ) T) (x : closure (U : Set E)) (_ : (x : E) ∈ K),
        {u | ParabolicOrder4Space.evalCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) t x u =
          0} := by
    ext u
    simp only [SetLike.mem_coe, mem_parabolicVanishingOnSubmodule_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, ParabolicOrder4Space.evalCLM_apply]
    exact ⟨fun h t x hxK ↦ h t x.1 hxK x.2, fun h t x hxK hxU ↦ h t ⟨x, hxU⟩ hxK⟩
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (ParabolicOrder4Space.evalCLM t x).continuous continuous_const

instance instIsClosedParabolicVanishingOnSubmodule (m : ℕ) (γ : ℝ≥0) (T : ℝ)
    (U : TopologicalSpace.Opens E) (K : Set E) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    IsClosed (parabolicVanishingOnSubmodule m γ T U K F :
      Set (ParabolicOrder4Space m γ T U F)) :=
  isClosed_parabolicVanishingOnSubmodule m γ T U K F

/-- The Banach space `C^{m, [m/4]^-, γ}([0, T] × K; F)` realized as the quotient of
`ParabolicOrder4Space m γ T U F` by functions vanishing on `[0, T] × (K ∩ closure U)`. -/
abbrev CompactParabolicOrder4Space (m : ℕ) (γ : ℝ≥0) (T : ℝ) (U : TopologicalSpace.Opens E)
    (K : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ :=
  ParabolicOrder4Space m γ T U F ⧸ parabolicVanishingOnSubmodule m γ T U K F

/-! ## Section 2: Quotient Projection, Point Evaluation, and Extensionality -/

namespace CompactParabolicOrder4Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quotient projection `ParabolicOrder4Space m γ T U F →L[ℝ]
CompactParabolicOrder4Space m γ T U K F`. -/
def mkCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} :
    ParabolicOrder4Space m γ T U F →L[ℝ] CompactParabolicOrder4Space m γ T U K F :=
  (parabolicVanishingOnSubmodule m γ T U K F).mkQL

theorem mkCLM_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} :
    mkCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F) =
      (parabolicVanishingOnSubmodule m γ T U K F).mkQL := by rfl

theorem mkCLM_surjective {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} :
    Function.Surjective (mkCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F)) :=
  Submodule.Quotient.mk_surjective _

theorem norm_mkCLM_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} :
    ‖mkCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F)‖ ≤ 1 :=
  Submodule.norm_mkQL_le _

theorem norm_mkCLM_apply_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (u : ParabolicOrder4Space m γ T U F) : ‖mkCLM (K := K) u‖ ≤ ‖u‖ :=
  Submodule.Quotient.norm_mk_le _ u

/-- Point evaluation continuous linear map at `(t, x) ∈ [0, T] × (K ∩ closure U)`. -/
def evalCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    CompactParabolicOrder4Space m γ T U K F →L[ℝ] F :=
  (parabolicVanishingOnSubmodule m γ T U K F).liftQL
    (ParabolicOrder4Space.evalCLM t ⟨x, hxU⟩)
    (fun u hu ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ParabolicOrder4Space.evalCLM_apply]
      exact hu t x hxK hxU)

theorem evalCLM_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    evalCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F) t x hxK hxU =
      (parabolicVanishingOnSubmodule m γ T U K F).liftQL
        (ParabolicOrder4Space.evalCLM t ⟨x, hxU⟩)
        (fun u hu ↦ by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ParabolicOrder4Space.evalCLM_apply]
          exact hu t x hxK hxU) := by rfl

/-- Point evaluation at `(t, x) ∈ [0, T] × (K ∩ closure U)`. -/
def eval {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactParabolicOrder4Space m γ T U K F) : F :=
  evalCLM t x hxK hxU u

theorem eval_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactParabolicOrder4Space m γ T U K F) :
    eval t x hxK hxU u = evalCLM t x hxK hxU u := by rfl

@[simp]
theorem evalCLM_apply {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactParabolicOrder4Space m γ T U K F) :
    evalCLM t x hxK hxU u = eval t x hxK hxU u := by rfl

@[simp]
theorem eval_mk {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : ParabolicOrder4Space m γ T U F) :
    eval t x hxK hxU (mkCLM (K := K) u) = u.eval t ⟨x, hxU⟩ := by
  simp [eval, evalCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply]

@[simp]
theorem eval_zero {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    eval t x hxK hxU (0 : CompactParabolicOrder4Space m γ T U K F) = 0 := map_zero _

@[simp]
theorem eval_add {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u v : CompactParabolicOrder4Space m γ T U K F) :
    eval t x hxK hxU (u + v) = eval t x hxK hxU u + eval t x hxK hxU v := map_add _ u v

@[simp]
theorem eval_sub {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u v : CompactParabolicOrder4Space m γ T U K F) :
    eval t x hxK hxU (u - v) = eval t x hxK hxU u - eval t x hxK hxU v := map_sub _ u v

@[simp]
theorem eval_neg {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactParabolicOrder4Space m γ T U K F) :
    eval t x hxK hxU (-u) = -eval t x hxK hxU u := map_neg _ u

@[simp]
theorem eval_smul {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (c : ℝ) (u : CompactParabolicOrder4Space m γ T U K F) :
    eval t x hxK hxU (c • u) = c • eval t x hxK hxU u := map_smul _ c u

theorem norm_evalCLM_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    ‖evalCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F) t x hxK hxU‖ ≤ 1 :=
  (Submodule.norm_liftQL_le _ _ _).trans (ParabolicOrder4Space.norm_evalCLM_le t ⟨x, hxU⟩)

theorem norm_eval_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactParabolicOrder4Space m γ T U K F) :
    ‖eval t x hxK hxU u‖ ≤ ‖u‖ := by
  calc ‖eval t x hxK hxU u‖
      ≤ ‖evalCLM t x hxK hxU‖ * ‖u‖ := (evalCLM t x hxK hxU).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (norm_evalCLM_le t x hxK hxU) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem ext_iff {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    {u v : CompactParabolicOrder4Space m γ T U K F} :
    u = v ↔ ∀ (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)),
      eval t x hxK hxU u = eval t x hxK hxU v := by
  refine ⟨fun h _ _ _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨f, rfl⟩ := mkCLM_surjective u
  obtain ⟨g, rfl⟩ := mkCLM_surjective v
  rw [← sub_eq_zero, ← map_sub]
  change (parabolicVanishingOnSubmodule m γ T U K F).mkQ (f - g) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  intro t x hxK hxU
  have htx := h t x hxK hxU
  simp only [eval_mk] at htx
  rw [ParabolicOrder4Space.eval_sub, sub_eq_zero]
  exact htx

/-! ## Section 3: Restriction, Constants, Time-Slice, and Time-Differentiation -/

private theorem ker_restrictCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    {K K' : Set E} (hsub : K' ⊆ K) :
    parabolicVanishingOnSubmodule m γ T U K F ≤
      LinearMap.ker (mkCLM (m := m) (γ := γ) (T := T) (U := U) (K := K') (F := F)).toLinearMap := by
  intro u hu
  rw [LinearMap.mem_ker]
  change (parabolicVanishingOnSubmodule m γ T U K' F).mkQ u = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact fun t x hxK' hxU ↦ hu t x (hsub hxK') hxU

/-- Continuous linear restriction map `CompactParabolicOrder4Space m γ T U K F →L[ℝ]
CompactParabolicOrder4Space m γ T U K' F` for `K' ⊆ K`. -/
def restrictCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) :
    CompactParabolicOrder4Space m γ T U K F →L[ℝ] CompactParabolicOrder4Space m γ T U K' F :=
  (parabolicVanishingOnSubmodule m γ T U K F).liftQL (mkCLM (K := K')) (ker_restrictCLM hsub)

theorem restrictCLM_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) :
    restrictCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) hsub =
      (parabolicVanishingOnSubmodule m γ T U K F).liftQL (mkCLM (K := K'))
        (fun u hu ↦ by
          rw [LinearMap.mem_ker]
          change (parabolicVanishingOnSubmodule m γ T U K' F).mkQ u = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact fun t x hxK' hxU ↦ hu t x (hsub hxK') hxU) := by rfl

@[simp]
theorem restrictCLM_mkCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) (u : ParabolicOrder4Space m γ T U F) :
    restrictCLM hsub (mkCLM (K := K) u) = mkCLM (K := K') u := by
  simp [restrictCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply]

@[simp]
theorem eval_restrictCLM {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K K' : Set E}
    (hsub : K' ⊆ K) (t : Set.Icc (0 : ℝ) T) (x : E) (hxK' : x ∈ K')
    (hxU : x ∈ closure (U : Set E)) (u : CompactParabolicOrder4Space m γ T U K F) :
    eval t x hxK' hxU (restrictCLM hsub u) = eval t x (hsub hxK') hxU u := by
  obtain ⟨f, rfl⟩ := mkCLM_surjective u
  simp

theorem norm_restrictCLM_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    {K K' : Set E} (hsub : K' ⊆ K) :
    ‖restrictCLM (m := m) (γ := γ) (T := T) (U := U) (F := F) hsub‖ ≤ 1 :=
  (Submodule.norm_liftQL_le _ _ _).trans norm_mkCLM_le

/-- Constant function element of `CompactParabolicOrder4Space m γ T U K F`. -/
def const {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} (c : F) :
    CompactParabolicOrder4Space m γ T U K F :=
  mkCLM (ParabolicOrder4Space.const c)

theorem const_def {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} (c : F) :
    const (m := m) (γ := γ) (T := T) (U := U) (K := K) c =
      mkCLM (ParabolicOrder4Space.const c) := by rfl

@[simp]
theorem eval_const {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E} (c : F)
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) :
    eval t x hxK hxU (const (m := m) (γ := γ) (T := T) (U := U) (K := K) c) = c := by
  simp [const]

theorem norm_const_le {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E} {K : Set E}
    (c : F) :
    ‖const (m := m) (γ := γ) (T := T) (U := U) (K := K) c‖ ≤ 3 * ‖c‖ :=
  (norm_mkCLM_apply_le _).trans (ParabolicOrder4Space.norm_const_le c)

private theorem ker_timeSliceCLM [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) :
    parabolicVanishingOnSubmodule m γ T U K F ≤
      LinearMap.ker ((CompactCkHolderSpace.mkCLM (k := m) (γ := γ) (U := U) (K := K) (F := F)).comp
        (ParabolicOrder4Space.timeSliceCLM hU hγ t)).toLinearMap := by
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    CompactCkHolderSpace.mkCLM_def]
  change (vanishingOnSubmodule m γ U K F).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_vanishingOnSubmodule_iff]
  intro x hxK hxU
  rw [ParabolicOrder4Space.timeSliceCLM_apply]
  exact hu t x hxK hxU

/-- Spatial `C^{m,γ}` time-slice continuous linear operator on compact-subset parabolic quotients
at `t ∈ [0, T]`. -/
def timeSliceCLM [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ} {U : TopologicalSpace.Opens E}
    {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ) (t : Set.Icc (0 : ℝ) T) :
    CompactParabolicOrder4Space m γ T U K F →L[ℝ] CompactCkHolderSpace m γ U K F :=
  (parabolicVanishingOnSubmodule m γ T U K F).liftQL
    ((CompactCkHolderSpace.mkCLM (K := K)).comp (ParabolicOrder4Space.timeSliceCLM hU hγ t))
    (ker_timeSliceCLM hU hγ t)

theorem timeSliceCLM_def [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) :
    timeSliceCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F) hU hγ t =
      (parabolicVanishingOnSubmodule m γ T U K F).liftQL
        ((CompactCkHolderSpace.mkCLM (K := K)).comp (ParabolicOrder4Space.timeSliceCLM hU hγ t))
        (fun u hu ↦ by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
            CompactCkHolderSpace.mkCLM_def]
          change (vanishingOnSubmodule m γ U K F).mkQ _ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_vanishingOnSubmodule_iff]
          intro x hxK hxU
          rw [ParabolicOrder4Space.timeSliceCLM_apply]
          exact hu t x hxK hxU) := by rfl

@[simp]
theorem timeSliceCLM_mkCLM [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) (u : ParabolicOrder4Space m γ T U F) :
    timeSliceCLM (K := K) hU hγ t (mkCLM (K := K) u) =
      CompactCkHolderSpace.mkCLM (K := K) (ParabolicOrder4Space.timeSliceCLM hU hγ t u) := by
  simp [timeSliceCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply]

@[simp]
theorem eval_timeSliceCLM [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E))
    (u : CompactParabolicOrder4Space m γ T U K F) :
    CompactCkHolderSpace.eval x hxK hxU (timeSliceCLM hU hγ t u) = eval t x hxK hxU u := by
  obtain ⟨f, rfl⟩ := mkCLM_surjective u
  simp

theorem norm_timeSliceCLM_le [CompleteSpace F] {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} (hU : Convex ℝ (U : Set E)) (hγ : 0 < γ)
    (t : Set.Icc (0 : ℝ) T) :
    ‖timeSliceCLM (m := m) (γ := γ) (T := T) (U := U) (K := K) (F := F) hU hγ t‖ ≤ 1 := by
  refine (Submodule.norm_liftQL_le _ _ _).trans ?_
  calc ‖(CompactCkHolderSpace.mkCLM (k := m) (γ := γ) (U := U) (K := K) (F := F)).comp
          (ParabolicOrder4Space.timeSliceCLM hU hγ t)‖
      ≤ ‖CompactCkHolderSpace.mkCLM (k := m) (γ := γ) (U := U) (K := K) (F := F)‖ *
          ‖ParabolicOrder4Space.timeSliceCLM (m := m) (γ := γ) (T := T) (U := U) (F := F)
            hU hγ t‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul CompactCkHolderSpace.norm_mkCLM_le
          (ParabolicOrder4Space.norm_timeSliceCLM_le hU hγ t) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- When `4 ≤ m` and `0 < T`, time differentiation preserves vanishing on `[0, T] × (K ∩ closure U)`
and therefore factors through the quotient space. -/
theorem vanishing_le_ker_timeDerivCLM {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    {U : TopologicalSpace.Opens E} {K : Set E} :
    parabolicVanishingOnSubmodule m γ T U K F ≤
      LinearMap.ker ((mkCLM (m := m - 4) (γ := γ) (T := T) (U := U) (K := K) (F := F)).comp
        (ParabolicOrder4Space.timeDerivCLM hm)).toLinearMap := by
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  change (parabolicVanishingOnSubmodule (m - 4) γ T U K F).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  intro t x hxK hxU
  let x' : closure (U : Set E) := ⟨x, hxU⟩
  have hIoo : ∀ s (hs : s ∈ Set.Ioo (0 : ℝ) T),
      (ParabolicOrder4Space.timeDerivCLM hm u).eval ⟨s, Set.Ioo_subset_Icc_self hs⟩ x' = 0 := by
    intro s hs
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (0 : F))
        ((ParabolicOrder4Space.timeDerivCLM hm u).eval ⟨s, Set.Ioo_subset_Icc_self hs⟩ x') s :=
      ParabolicOrder4Space.hasDerivAt_of_eq_eval hm u x'
        (fun r hr ↦ (hu ⟨r, hr⟩ x hxK hxU).symm) hs
    exact hd1.unique (hasDerivAt_const s (0 : F))
  let φ : Set.Icc (0 : ℝ) T → F := fun s ↦ (ParabolicOrder4Space.timeDerivCLM hm u).eval s x'
  have hcont : Continuous φ := by
    have hcomp : φ = fun s ↦ continuousMultilinearCurryFin0 ℝ E F
        (((ParabolicOrder4Space.timeDerivCLM hm u).field
          ⟨(0, 0), mem_parabolicOrder4Pairs_iff.mpr (by omega)⟩) (s, x')) := by
      ext s
      exact ParabolicOrder4Space.eval_def _ s x'
    rw [hcomp]
    exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp
      (((ParabolicOrder4Space.timeDerivCLM hm u).field _).continuous.comp
        (continuous_id.prodMk continuous_const))
  have ht_cl : (t : ℝ) ∈ closure (Set.Ioo (0 : ℝ) T) := by
    rw [closure_Ioo hT.ne]
    exact t.2
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp ht_cl
  have hsub_lim : Filter.Tendsto
      (fun n ↦ (⟨seq n, Set.Ioo_subset_Icc_self (hseq_mem n)⟩ : Set.Icc (0 : ℝ) T))
      Filter.atTop (nhds t) :=
    tendsto_subtype_rng.mpr hseq_lim
  have hφ_lim : Filter.Tendsto
      (fun n ↦ φ ⟨seq n, Set.Ioo_subset_Icc_self (hseq_mem n)⟩) Filter.atTop (nhds (φ t)) :=
    (hcont.tendsto t).comp hsub_lim
  have hφ_zero : (fun n ↦ φ ⟨seq n, Set.Ioo_subset_Icc_self (hseq_mem n)⟩) = fun _ ↦ 0 :=
    funext fun n ↦ hIoo (seq n) (hseq_mem n)
  rw [hφ_zero] at hφ_lim
  exact tendsto_nhds_unique hφ_lim tendsto_const_nhds

/-- Time-differentiation continuous linear operator on compact-subset parabolic quotients
for `4 ≤ m` and `0 < T`. -/
def timeDerivCLM {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    {U : TopologicalSpace.Opens E} {K : Set E} :
    CompactParabolicOrder4Space m γ T U K F →L[ℝ]
      CompactParabolicOrder4Space (m - 4) γ T U K F :=
  (parabolicVanishingOnSubmodule m γ T U K F).liftQL
    ((mkCLM (m := m - 4) (γ := γ) (T := T) (U := U) (K := K) (F := F)).comp
      (ParabolicOrder4Space.timeDerivCLM hm))
    (vanishing_le_ker_timeDerivCLM hm hT)

theorem timeDerivCLM_def {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    {U : TopologicalSpace.Opens E} {K : Set E} :
    timeDerivCLM (m := m) hm (γ := γ) (T := T) hT (U := U) (K := K) (F := F) =
      (parabolicVanishingOnSubmodule m γ T U K F).liftQL
        ((mkCLM (m := m - 4) (γ := γ) (T := T) (U := U) (K := K) (F := F)).comp
          (ParabolicOrder4Space.timeDerivCLM hm))
        (vanishing_le_ker_timeDerivCLM hm hT) := by rfl

@[simp]
theorem timeDerivCLM_mkCLM {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    {U : TopologicalSpace.Opens E} {K : Set E} (u : ParabolicOrder4Space m γ T U F) :
    timeDerivCLM (K := K) hm hT (mkCLM (K := K) u) =
      mkCLM (K := K) (ParabolicOrder4Space.timeDerivCLM hm u) := by
  simp [timeDerivCLM, mkCLM, Submodule.liftQL_apply, Submodule.mkQL_apply]

theorem norm_timeDerivCLM_le {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    {U : TopologicalSpace.Opens E} {K : Set E} :
    ‖timeDerivCLM (m := m) hm (γ := γ) (T := T) hT (U := U) (K := K) (F := F)‖ ≤ 1 := by
  refine (Submodule.norm_liftQL_le _ _ _).trans ?_
  calc ‖(mkCLM (m := m - 4) (γ := γ) (T := T) (U := U) (K := K) (F := F)).comp
          (ParabolicOrder4Space.timeDerivCLM hm)‖
      ≤ ‖mkCLM (m := m - 4) (γ := γ) (T := T) (U := U) (K := K) (F := F)‖ *
          ‖ParabolicOrder4Space.timeDerivCLM (m := m) hm (γ := γ) (T := T) (U := U) (F := F)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul norm_mkCLM_le (ParabolicOrder4Space.norm_timeDerivCLM_le hm)
          (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- For `4 ≤ m` and `0 < T`, any extension `g : ℝ → F` agreeing with `s ↦ eval s x hxK hxU u` on
`[0, T]` has derivative `eval t x hxK hxU (timeDerivCLM hm hT u)` at every `t ∈ (0, T)`. -/
theorem hasDerivAt_of_eq_eval {m : ℕ} (hm : 4 ≤ m) {γ : ℝ≥0} {T : ℝ} (hT : 0 < T)
    {U : TopologicalSpace.Opens E} {K : Set E} (u : CompactParabolicOrder4Space m γ T U K F)
    (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)) {g : ℝ → F}
    (hg : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T), g s = eval ⟨s, hs⟩ x hxK hxU u)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt g
      (eval ⟨t, Set.Ioo_subset_Icc_self ht⟩ x hxK hxU (timeDerivCLM hm hT u)) t := by
  obtain ⟨v, rfl⟩ := mkCLM_surjective u
  rw [timeDerivCLM_mkCLM, eval_mk]
  exact ParabolicOrder4Space.hasDerivAt_of_eq_eval hm v ⟨x, hxU⟩
    (fun s hs ↦ by simpa only [eval_mk] using hg s hs) ht

end CompactParabolicOrder4Space

end CompactParabolic

/-! ## Section 4: Non-Vacuity Witness -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Non-vacuity witness for `CompactParabolicOrder4Space m γ T U K F`: every constant `c : F`
defines a quotient element with constant evaluation `c` and norm at most `3 * ‖c‖`. -/
theorem compactParabolicOrder4Space_const_witness {m : ℕ} {γ : ℝ≥0} {T : ℝ}
    {U : TopologicalSpace.Opens E} {K : Set E} (c : F) :
    ∃ u : CompactParabolicOrder4Space m γ T U K F,
      (∀ (t : Set.Icc (0 : ℝ) T) (x : E) (hxK : x ∈ K) (hxU : x ∈ closure (U : Set E)),
        CompactParabolicOrder4Space.eval t x hxK hxU u = c) ∧
      ‖u‖ ≤ 3 * ‖c‖ :=
  ⟨CompactParabolicOrder4Space.const c,
    fun t x hxK hxU ↦ CompactParabolicOrder4Space.eval_const c t x hxK hxU,
    CompactParabolicOrder4Space.norm_const_le c⟩

end Witnesses

end ParabolicHolder
