module

public import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Analysis.NormedSpace.Opial
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Browder's Demiclosedness Principle, Opial Convergence, and Smooth Weak Iteration

This module develops sequential weak demiclosedness, Browder's demiclosedness principle on
uniformly convex spaces via Kakutani weak-null midpoint contraction, Opial's weak convergence
theorems, and the Reich--Tan--Xu weak iteration theorem under a Fréchet differentiable norm.

## Main declarations

- `NormedSpace.IsDemiclosedAtOn`, `NormedSpace.IsDemiclosedOn`,
  `NormedSpace.IsWeakSeqClusterPt`, `NormedSpace.exists_isWeakSeqClusterPt_of_isBounded`,
  `NormedSpace.tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq`
- `NormedSpace.isDemiclosedOn_id_sub_of_isNonexpansiveOn`,
  `NormedSpace.isDemiclosedOn_univ_id_sub_of_lipschitzWith`,
  `NormedSpace.exists_mem_fixedPointsOn_isWeakSeqClusterPt_of_isBounded`
- `NormedSpace.limsup_norm_sub_lt_of_tendsto_toWeakSpace`,
  `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial`,
  `NormedSpace.existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasOpial`
- `NormedSpace.exists_tendsto_fderiv_norm_sub_of_lipschitzWith`,
  `NormedSpace.existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm`
-/

@[expose] public section

open Bornology Filter Function Metric Set
open scoped Topology

namespace NormedSpace

section DemiclosedAndWeakCluster

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential weak demiclosedness of $R : E \to E$ on $C \subseteq E$ at $y \in E$: every
sequence $u_n \in C$ converging weakly to $x \in C$ with $R(u_n) \to y$ satisfies $R(x) = y$. -/
def IsDemiclosedAtOn (C : Set E) (R : E → E) (y : E) : Prop :=
  ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) → x ∈ C →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    Tendsto (fun n ↦ R (u n)) atTop (𝓝 y) → R x = y

/-- Definitional equality for `IsDemiclosedAtOn`. -/
theorem isDemiclosedAtOn_def (C : Set E) (R : E → E) (y : E) :
    IsDemiclosedAtOn C R y = (∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) → x ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ R (u n)) atTop (𝓝 y) → R x = y) := rfl

@[simp, grind =] theorem isDemiclosedAtOn_iff {C : Set E} {R : E → E} {y : E} :
    IsDemiclosedAtOn C R y ↔ ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) → x ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ R (u n)) atTop (𝓝 y) → R x = y := Iff.rfl

/-- Sequential weak demiclosedness of $R : E \to E$ on $C \subseteq E$ at every $y \in E$. -/
def IsDemiclosedOn (C : Set E) (R : E → E) : Prop := ∀ y : E, IsDemiclosedAtOn C R y

/-- Definitional equality for `IsDemiclosedOn`. -/
theorem isDemiclosedOn_def (C : Set E) (R : E → E) :
    IsDemiclosedOn C R = ∀ y : E, IsDemiclosedAtOn C R y := rfl

@[simp, grind =] theorem isDemiclosedOn_iff {C : Set E} {R : E → E} :
    IsDemiclosedOn C R ↔ ∀ y : E, IsDemiclosedAtOn C R y := Iff.rfl

/-- Shift invariance of `IsDemiclosedAtOn`: $R$ is demiclosed on $C$ at $y$ iff $z \mapsto R(z) - y$
is demiclosed on $C$ at $0$. -/
theorem isDemiclosedAtOn_iff_sub_const {C : Set E} {R : E → E} {y : E} :
    IsDemiclosedAtOn C R y ↔ IsDemiclosedAtOn C (fun z ↦ R z - y) 0 :=
  ⟨fun h _ _ huC hxC hu_weak hsub ↦
      sub_eq_zero.mpr (h huC hxC hu_weak (by simpa using hsub.add_const y)),
    fun h _ _ huC hxC hu_weak hR ↦
      sub_eq_zero.mp (h huC hxC hu_weak (by simpa using hR.sub_const y))⟩

/-- Reduction of demiclosedness of $I - T$ at $y$ to demiclosedness of $I - (T + y)$ at $0$. -/
theorem isDemiclosedAtOn_id_sub_iff {C : Set E} {T : E → E} {y : E} :
    IsDemiclosedAtOn C (fun z ↦ z - T z) y ↔ IsDemiclosedAtOn C (fun z ↦ z - (T z + y)) 0 := by
  rw [isDemiclosedAtOn_iff_sub_const]; simp only [sub_sub]

/-- Subset monotonicity of `IsDemiclosedAtOn`. -/
theorem IsDemiclosedAtOn.mono {C' C : Set E} (hsub : C' ⊆ C) {R : E → E} {y : E}
    (h : IsDemiclosedAtOn C R y) : IsDemiclosedAtOn C' R y :=
  fun _ _ hu hx hu_weak hR ↦ h (fun n ↦ hsub (hu n)) (hsub hx) hu_weak hR

/-- Subset monotonicity of `IsDemiclosedOn`. -/
theorem IsDemiclosedOn.mono {C' C : Set E} (hsub : C' ⊆ C) {R : E → E}
    (h : IsDemiclosedOn C R) : IsDemiclosedOn C' R := fun y ↦ (h y).mono hsub

/-- If $I - T$ is demiclosed on $C$ at $0$, any $u_n \in C$ with $u_n \rightharpoonup x \in C$ and
$\|u_n - T(u_n)\| \to 0$ satisfies $x \in C \cap \mathrm{Fix}(T)$. -/
theorem IsDemiclosedAtOn.mem_fixedPointsOn_of_tendsto_weak {C : Set E} {T : E → E}
    (h : IsDemiclosedAtOn C (fun z ↦ z - T z) 0) {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C)
    (hxC : x ∈ C) (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hres : Tendsto (fun n ↦ ‖u n - T (u n)‖) atTop (𝓝 0)) : x ∈ fixedPointsOn C T :=
  mem_fixedPointsOn_iff.mpr ⟨hxC, (sub_eq_zero.mp
    (h huC hxC hu_weak (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa)))).symm⟩

/-- Specialization of `IsDemiclosedOn` for $I - T$ to subset fixed-point membership. -/
theorem IsDemiclosedOn.mem_fixedPointsOn_of_tendsto_weak {C : Set E} {T : E → E}
    (h : IsDemiclosedOn C (fun z ↦ z - T z)) {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C) (hxC : x ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hres : Tendsto (fun n ↦ ‖u n - T (u n)‖) atTop (𝓝 0)) : x ∈ fixedPointsOn C T :=
  (h 0).mem_fixedPointsOn_of_tendsto_weak huC hxC hu_weak hres

/-- A point $x \in E$ is a sequential weak cluster point of $(u_n)_{n \in \mathbb{N}}$ if some
strictly increasing subsequence $(u_{\varphi(k)})$ converges weakly to $x$. -/
def IsWeakSeqClusterPt (u : ℕ → E) (x : E) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x))

/-- Definitional equality for `IsWeakSeqClusterPt`. -/
theorem isWeakSeqClusterPt_def (u : ℕ → E) (x : E) :
    IsWeakSeqClusterPt u x = (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x))) := rfl

@[simp, grind =] theorem isWeakSeqClusterPt_iff {u : ℕ → E} {x : E} :
    IsWeakSeqClusterPt u x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x)) := Iff.rfl

/-- Every weak limit of a sequence is a sequential weak cluster point of that sequence. -/
theorem isWeakSeqClusterPt_of_tendsto_toWeakSpace {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    IsWeakSeqClusterPt u x := ⟨id, strictMono_id, hu⟩

/-- Sequential weak cluster points of a subsequence of $u$ are cluster points of $u$. -/
theorem IsWeakSeqClusterPt.of_subseq {u : ℕ → E} {ν : ℕ → ℕ} (hν : StrictMono ν) {x : E}
    (hx : IsWeakSeqClusterPt (fun k ↦ u (ν k)) x) : IsWeakSeqClusterPt u x := by
  rcases hx with ⟨φ, hφ, hlim⟩; exact ⟨ν ∘ φ, hν.comp hφ, hlim⟩

/-- Mazur weak-closedness: every sequential weak cluster point of $u_n \in C$ lies in a norm-closed
convex set $C \subseteq E$. -/
theorem IsWeakSeqClusterPt.mem_of_isClosed_of_convex {C : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {u : ℕ → E} (huC : ∀ n, u n ∈ C) {x : E}
    (hx : IsWeakSeqClusterPt u x) : x ∈ C := by
  rcases hx with ⟨φ, -, hlim⟩; exact hCconv.mem_of_tendsto_weak hCcl (fun k ↦ huC (φ k)) hlim

/-- Every norm-bounded sequence in a reflexive real normed space admits a weak cluster point. -/
theorem exists_isWeakSeqClusterPt_of_surjective_inclusionInDoubleDual
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {u : ℕ → E}
    (hbdd : IsBounded (range u)) : ∃ x : E, IsWeakSeqClusterPt u x := by
  obtain ⟨x, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd) fun n ↦ mem_range_self n
  exact ⟨x, φ, hφ, hlim⟩

/-- In a reflexive real normed space, a norm-bounded sequence $(u_n)$ whose sequential weak cluster
points all equal $x$ converges weakly to $x$. -/
theorem tendsto_toWeakSpace_of_surjective_inclusionInDoubleDual
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {u : ℕ → E}
    (hbdd : IsBounded (range u)) {x : E} (huniq : ∀ y : E, IsWeakSeqClusterPt u y → y = x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  have hcomp := TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨y, τ, hτ, hlim_y⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
    (u := fun k ↦ u (ν (σ k))) fun _ ↦ mem_range_self _
  exact ⟨fun k ↦ σ (τ k), huniq y ⟨fun k ↦ ν (σ (τ k)), hνσ.comp hτ, hlim_y⟩ ▸ hlim_y⟩

/-- Every norm-bounded sequence in a uniformly convex Banach space admits a weak cluster point. -/
theorem exists_isWeakSeqClusterPt_of_isBounded [UniformConvexSpace E] [CompleteSpace E]
    {u : ℕ → E} (hbdd : IsBounded (range u)) : ∃ x : E, IsWeakSeqClusterPt u x :=
  exists_isWeakSeqClusterPt_of_surjective_inclusionInDoubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd

/-- In a uniformly convex real Banach space, a norm-bounded sequence $(u_n)$ whose sequential weak
cluster points all equal $x$ converges weakly to $x$. -/
theorem tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq
    [UniformConvexSpace E] [CompleteSpace E] {u : ℕ → E} (hbdd : IsBounded (range u)) {x : E}
    (huniq : ∀ y : E, IsWeakSeqClusterPt u y → y = x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  tendsto_toWeakSpace_of_surjective_inclusionInDoubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd huniq

end DemiclosedAndWeakCluster

section DemiclosedAndClusterWitnesses

private lemma tendsto_real_of_tendsto_toWeakSpace {u : ℕ → ℝ} {x : ℝ}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ ℝ (u n)) atTop (𝓝 (toWeakSpace ℝ ℝ x))) :
    Tendsto u atTop (𝓝 x) := by
  simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (ContinuousLinearMap.id ℝ ℝ)

private lemma tendsto_toWeakSpace_real_iff {u : ℕ → ℝ} {x : ℝ} :
    Tendsto (fun n ↦ toWeakSpace ℝ ℝ (u n)) atTop (𝓝 (toWeakSpace ℝ ℝ x)) ↔
      Tendsto u atTop (𝓝 x) :=
  ⟨tendsto_real_of_tendsto_toWeakSpace,
    fun hu ↦ ((toWeakSpaceCLM ℝ ℝ).continuous.tendsto x).comp hu⟩

/-- Positive anchor for `IsDemiclosedOn`: $x \mapsto 2 x$ is demiclosed on
$[-1, 1] \subseteq \mathbb{R}$. -/
theorem isDemiclosedOn_two_mul_Icc :
    IsDemiclosedOn (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ 2 * x) := fun _ _ _ _ _ hu hR ↦
  tendsto_nhds_unique ((continuous_const.mul continuous_id).continuousAt.tendsto.comp
    (tendsto_real_of_tendsto_toWeakSpace hu)) hR

/-- Negative anchor for `IsDemiclosedAtOn`: $R_0(0) = 1$, $R_0(x) = 0$ ($x \ne 0$) is not
demiclosed on $[-1, 1] \subseteq \mathbb{R}$ at $0$. -/
theorem not_isDemiclosedAtOn_zeroIndicator_Icc :
    ¬ IsDemiclosedAtOn (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 := by
  intro h; set u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have huC : ∀ n, u n ∈ Icc (-1 : ℝ) 1 := fun n ↦
    ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hne : ∀ n, u n ≠ 0 := fun n ↦ one_div_ne_zero (by positivity)
  have h01 := h huC ⟨by norm_num, by norm_num⟩
    (tendsto_toWeakSpace_real_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat) (by simp [hne])
  norm_num at h01

/-- Separating anchors for `IsWeakSeqClusterPt` on $((-1)^n)_{n \in \mathbb{N}}$ in $\mathbb{R}$:
$1$ and $-1$ are sequential weak cluster points whereas $0$ is not. -/
theorem isWeakSeqClusterPt_neg_one_pow :
    IsWeakSeqClusterPt (fun n : ℕ ↦ (-1 : ℝ) ^ n) 1 ∧
      IsWeakSeqClusterPt (fun n : ℕ ↦ (-1 : ℝ) ^ n) (-1) ∧
      ¬ IsWeakSeqClusterPt (fun n : ℕ ↦ (-1 : ℝ) ^ n) 0 := by
  refine ⟨⟨fun k ↦ 2 * k, fun _ _ (hab : _ < _) ↦ by dsimp; omega,
      tendsto_toWeakSpace_real_iff.mpr (by simp [pow_mul])⟩,
    ⟨fun k ↦ 2 * k + 1, fun _ _ (hab : _ < _) ↦ by dsimp; omega,
      tendsto_toWeakSpace_real_iff.mpr (by simp [pow_add, pow_mul])⟩, ?_⟩
  rintro ⟨φ, -, hlim⟩; have hreal := (tendsto_real_of_tendsto_toWeakSpace hlim).norm
  simp only [norm_pow, norm_neg, norm_one, one_pow, norm_zero] at hreal
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hreal)

end DemiclosedAndClusterWitnesses

section BrowderDemiclosed

private lemma fin_left_lt {k : ℕ} (i : Fin (2 ^ k)) : i.1 < 2 ^ (k + 1) := by
  have := i.2; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

private lemma fin_right_lt {k : ℕ} (i : Fin (2 ^ k)) : 2 ^ k + i.1 < 2 ^ (k + 1) := by
  have := i.2; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

private lemma fin_sub_lt {k : ℕ} (i : Fin (2 ^ (k + 1))) (h : ¬ i.1 < 2 ^ k) :
    i.1 - 2 ^ k < 2 ^ k := by
  have := i.2; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

private noncomputable def dyadicMidpointAvg {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ k : ℕ, (Fin (2 ^ k) → E) → E
  | 0, f => f 0
  | k + 1, f => (2 : ℝ)⁻¹ • (dyadicMidpointAvg k (fun i ↦ f ⟨i.1, fin_left_lt i⟩) +
      dyadicMidpointAvg k (fun i ↦ f ⟨2 ^ k + i.1, fin_right_lt i⟩))

private lemma norm_inv_smul_le_one {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) {v : F} (hv : ‖v‖ ≤ r) : ‖r⁻¹ • v‖ ≤ 1 := by
  rwa [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]

private lemma norm_add_three_le {F : Type*} [SeminormedAddCommGroup F] (a b c : F) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

private lemma exists_eta_midpoint_residual_lt {K : Set E} (hKconv : Convex ℝ K) {D : ℝ}
    (hD : 0 < D) (hKdiam : ∀ ⦃a⦄, a ∈ K → ∀ ⦃b⦄, b ∈ K → ‖a - b‖ ≤ D) {T : E → E}
    (hT : IsNonexpansiveOn K T) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ ⦃a⦄, a ∈ K → ∀ ⦃b⦄, b ∈ K →
      ‖a - T a‖ < η → ‖b - T b‖ < η →
      (2 : ℝ)⁻¹ • (a + b) ∈ K ∧ ‖(2 : ℝ)⁻¹ • (a + b) - T ((2 : ℝ)⁻¹ • (a + b))‖ < ε := by
  obtain ⟨δ, hδ, huc⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub E (show 0 < 2 * ε / D by positivity)
  set η : ℝ := min (ε / 4) (ε * δ / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_eps : η ≤ ε / 4 := min_le_left _ _; have hη_δ : η ≤ ε * δ / 8 := min_le_right _ _
  refine ⟨η, hη, fun a ha b hb haT hbT ↦ ?_⟩; set m : E := (2 : ℝ)⁻¹ • (a + b)
  have hmK : m ∈ K := by
    rw [show m = (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • b from smul_add _ _ _]
    exact hKconv ha hb (by positivity) (by positivity) (by norm_num)
  refine ⟨hmK, ?_⟩
  have hma_eq : m - a = (2 : ℝ)⁻¹ • (b - a) := by
    dsimp [m]; calc (2 : ℝ)⁻¹ • (a + b) - a = (2 : ℝ)⁻¹ • b - (1 - (2 : ℝ)⁻¹) • a := by module
      _ = (2 : ℝ)⁻¹ • (b - a) := by rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, smul_sub]
  have hma : ‖m - a‖ = ‖a - b‖ / 2 := by
    rw [hma_eq, norm_smul_of_nonneg (by positivity), norm_sub_rev b a]; ring
  have hbm : ‖b - m‖ = ‖a - b‖ / 2 := by
    rw [show b - m = m - a by dsimp [m]; rw [smul_add]; norm_num; module, hma]
  rcases lt_or_ge ‖a - b‖ (ε / 2) with hab_lt | hab_ge
  · have hTaTm := (isNonexpansiveOn_iff.mp hT ha hmK).trans ((norm_sub_rev a m).trans hma).le
    have htri : ‖m - T m‖ ≤ ‖m - a‖ + ‖a - T a‖ + ‖T a - T m‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_three_le (m - a) (a - T a) (T a - T m)
    linarith
  · by_contra! hge; set r : ℝ := ‖a - b‖ / 2
    have hr_ge : ε / 4 ≤ r := by dsimp [r]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
    have hr_le : r ≤ D / 2 := by dsimp [r]; linarith [hKdiam ha hb]
    set p : E := r⁻¹ • (T m - T a); set q : E := r⁻¹ • (T b - T m)
    have hp := norm_inv_smul_le_one hr_pos ((isNonexpansiveOn_iff.mp hT hmK ha).trans hma.le)
    have hq := norm_inv_smul_le_one hr_pos ((isNonexpansiveOn_iff.mp hT hb hmK).trans hbm.le)
    have hmid_def : ‖T m - (2 : ℝ)⁻¹ • (T a + T b)‖ ≥ ε / 2 := by
      have hid : m - T m = (2 : ℝ)⁻¹ • (a - T a) + (2 : ℝ)⁻¹ • (b - T b) -
          (T m - (2 : ℝ)⁻¹ • (T a + T b)) := by dsimp [m]; module
      have htri : ‖m - T m‖ ≤ ‖(2 : ℝ)⁻¹ • (a - T a)‖ + ‖(2 : ℝ)⁻¹ • (b - T b)‖ +
          ‖T m - (2 : ℝ)⁻¹ • (T a + T b)‖ := by
        rw [hid]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity)] at htri
      linarith
    have hpq_sep : 2 * ε / D ≤ ‖p - q‖ := by
      have hpq_eq : (2 * r⁻¹) • (T m - (2 : ℝ)⁻¹ • (T a + T b)) = p - q := by
        rw [smul_sub, mul_comm 2 r⁻¹, mul_smul r⁻¹ 2 (T m), mul_smul r⁻¹ 2,
          smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0), two_smul, smul_add]; dsimp [p, q]; module
      rw [← hpq_eq, norm_smul_of_nonneg (by positivity)]
      calc 2 * ε / D = ε / (D / 2) := by ring
        _ ≤ ε / r := div_le_div_of_nonneg_left hε.le hr_pos hr_le
        _ = 2 * r⁻¹ * (ε / 2) := by ring
        _ ≤ 2 * r⁻¹ * ‖T m - (2 : ℝ)⁻¹ • (T a + T b)‖ := by gcongr
    have hpq_sum : ‖p + q‖ ≤ 2 - δ := huc hp hq hpq_sep
    have hTbTa : ‖T b - T a‖ ≤ ‖a - b‖ - r * δ := by
      have hsum_eq : T b - T a = r • (p + q) := by
        dsimp [p, q]; rw [← smul_add, smul_inv_smul₀ hr_pos.ne']; abel
      rw [hsum_eq, norm_smul_of_nonneg hr_pos.le]
      calc r * ‖p + q‖ ≤ r * (2 - δ) := by gcongr
        _ = ‖a - b‖ - r * δ := by dsimp [r]; ring
    have hab_tri : ‖a - b‖ ≤ ‖a - T a‖ + ‖T b - T a‖ + ‖b - T b‖ := by
      calc ‖a - b‖ = ‖(a - T a) - (T b - T a) - (b - T b)‖ := by abel_nf
        _ ≤ ‖a - T a‖ + ‖T b - T a‖ + ‖b - T b‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    nlinarith

private lemma exists_eta_dyadicMidpointAvg_residual_lt {K : Set E} (hKconv : Convex ℝ K) {D : ℝ}
    (hD : 0 < D) (hKdiam : ∀ ⦃a⦄, a ∈ K → ∀ ⦃b⦄, b ∈ K → ‖a - b‖ ≤ D) {T : E → E}
    (hT : IsNonexpansiveOn K T) : ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      ∃ η > 0, ∀ f : Fin (2 ^ k) → E, (∀ i, f i ∈ K) → (∀ i, ‖f i - T (f i)‖ < η) →
        dyadicMidpointAvg k f ∈ K ∧ ‖dyadicMidpointAvg k f - T (dyadicMidpointAvg k f)‖ < ε
  | 0, ε, hε => ⟨ε, hε, fun f hfK hfT ↦ ⟨hfK 0, hfT 0⟩⟩
  | k + 1, ε, hε => by
    obtain ⟨η_mid, hη_mid, hmid⟩ := exists_eta_midpoint_residual_lt hKconv hD hKdiam hT hε
    obtain ⟨η_k, hη_k, hrec⟩ :=
      exists_eta_dyadicMidpointAvg_residual_lt hKconv hD hKdiam hT k hη_mid
    refine ⟨η_k, hη_k, fun f hfK hfT ↦ ?_⟩
    have hL := hrec (fun i ↦ f ⟨i.1, fin_left_lt i⟩) (fun _ ↦ hfK _) (fun _ ↦ hfT _)
    have hR := hrec (fun i ↦ f ⟨2 ^ k + i.1, fin_right_lt i⟩) (fun _ ↦ hfK _) (fun _ ↦ hfT _)
    exact hmid hL.1 hR.1 hL.2 hR.2

private lemma tendsto_weak_null_midpoint_subseq {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {v : ℕ → F}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ F (v n)) atTop (𝓝 (toWeakSpace ℝ F 0)))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Tendsto (fun j ↦ toWeakSpace ℝ F ((2 : ℝ)⁻¹ • (v (σ (2 * j)) + v (σ (2 * j + 1)))))
      atTop (𝓝 (toWeakSpace ℝ F 0)) := by
  have h0 : StrictMono (fun j ↦ σ (2 * j)) := hσ.comp (fun _ _ hab ↦ by omega)
  have h1 : StrictMono (fun j ↦ σ (2 * j + 1)) := hσ.comp (fun _ _ hab ↦ by omega)
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hv ⊢; intro f
  have hsc := (((hv f).comp h0.tendsto_atTop).add ((hv f).comp h1.tendsto_atTop)).const_mul 2⁻¹
  simpa only [Function.comp_def, map_smul, map_add, map_zero, smul_eq_mul, add_zero,
    mul_zero] using hsc

private lemma exists_kakutani_midpoint_subseq :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ⦃v : ℕ → E⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E 0)) →
      ∀ ⦃R : ℝ⦄, 0 < R → (∀ n, ‖v n‖ ≤ R) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun j ↦ toWeakSpace ℝ E ((2 : ℝ)⁻¹ • (v (σ (2 * j)) + v (σ (2 * j + 1)))))
          atTop (𝓝 (toWeakSpace ℝ E 0)) ∧
        ∀ j, ‖(2 : ℝ)⁻¹ • (v (σ (2 * j)) + v (σ (2 * j + 1)))‖ ≤ θ * R := by
  obtain ⟨δ₀, hδ₀, huc⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub E (by norm_num : (0 : ℝ) < 1 / 2)
  set θ : ℝ := max (7 / 8) (1 - δ₀ / 2)
  refine ⟨θ, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), fun v hv R hR hvR ↦ ?_⟩
  classical
  set A : Set ℕ := {n : ℕ | ‖v n‖ ≤ (3 / 4) * R}
  rcases A.finite_or_infinite with hAfin | hAinf
  · obtain ⟨B, hB⟩ := hAfin.bddAbove; set N₀ : ℕ := B + 1
    have hlarge : ∀ n ≥ N₀, (3 / 4) * R < ‖v n‖ := fun n hn ↦ by
      by_contra! hle; have := hB hle; omega
    have hpair : ∀ m : ℕ, ∃ b : ℕ, m < b ∧
        (N₀ ≤ m → ‖(2 : ℝ)⁻¹ • (v m + v b)‖ ≤ θ * R) := fun m ↦ by
      by_cases hm : N₀ ≤ m
      · obtain ⟨f, hf_norm, hfv⟩ := exists_dual_vector'' ℝ (v m)
        have hfv_eq : f (v m) = ‖v m‖ := by simpa using hfv
        have hf_lim : Tendsto (fun n ↦ f (v n)) atTop (𝓝 0) := by
          simpa only [map_zero] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv f
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
          tendsto_iff_norm_sub_tendsto_zero.mp hf_lim |>.eventually
            (gt_mem_nhds (by positivity : 0 < R / 4)) |>.mono fun _ hn ↦ by simpa using hn
        set b : ℕ := max (m + 1) N₁
        have hfb : f (v b) < R / 4 := (le_abs_self _).trans_lt
          (Real.norm_eq_abs _ ▸ hN₁ b (le_max_right _ _))
        have hsep_R : R / 2 ≤ ‖v m - v b‖ := by
          have h1 : R / 2 < f (v m - v b) := by rw [map_sub, hfv_eq]; linarith [hlarge m hm]
          have h2 : f (v m - v b) ≤ ‖v m - v b‖ := (le_abs_self _).trans ((f.le_opNorm _).trans
            ((mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)).trans_eq (one_mul _)))
          linarith
        set p : E := R⁻¹ • v m; set q : E := R⁻¹ • v b
        have hpq : 1 / 2 ≤ ‖p - q‖ := by
          rw [show p - q = R⁻¹ • (v m - v b) from (smul_sub _ _ _).symm,
            norm_smul_of_nonneg (inv_nonneg.mpr hR.le)]
          calc (1 / 2 : ℝ) = R⁻¹ * (R / 2) := by field_simp [hR.ne']
            _ ≤ R⁻¹ * ‖v m - v b‖ := by gcongr
        have hsum := huc (norm_inv_smul_le_one hR (hvR m)) (norm_inv_smul_le_one hR (hvR b)) hpq
        refine ⟨b, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _), fun _ ↦ ?_⟩
        have hmid_eq : (2 : ℝ)⁻¹ • (v m + v b) = (R / 2) • (p + q) := by
          dsimp [p, q]
          rw [← smul_add, smul_smul, show R / 2 * R⁻¹ = (2 : ℝ)⁻¹ by field_simp [hR.ne']]
        rw [hmid_eq, norm_smul_of_nonneg (by positivity)]
        nlinarith [show (1 - δ₀ / 2) ≤ θ from le_max_right _ _]
      · exact ⟨m + 1, Nat.lt_succ_self m, fun h ↦ (hm h).elim⟩
    choose step hstep_lt hstep_bound using hpair
    set σ : ℕ → ℕ := fun k ↦ step^[k] N₀
    have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
      change step^[k] N₀ < step^[k + 1] N₀; rw [Function.iterate_succ_apply']; exact hstep_lt _
    refine ⟨σ, hσ, tendsto_weak_null_midpoint_subseq hv hσ, fun j ↦ ?_⟩
    rw [show σ (2 * j + 1) = step (σ (2 * j)) from Function.iterate_succ_apply' step (2 * j) N₀]
    exact hstep_bound (σ (2 * j)) (hσ.monotone (Nat.zero_le _))
  · choose next hnextA hnext_lt using fun m : ℕ ↦ hAinf.exists_gt m
    obtain ⟨n₀, hn₀A⟩ := hAinf.nonempty
    let σ : ℕ → ℕ := Nat.rec n₀ (fun _ prev ↦ next prev)
    have hσA : ∀ k, σ k ∈ A := fun k ↦ by induction k with
      | zero => exact hn₀A | succ k _ => exact hnextA (σ k)
    have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ hnext_lt (σ k)
    refine ⟨σ, hσ, tendsto_weak_null_midpoint_subseq hv hσ, fun j ↦ ?_⟩
    have h0 : ‖v (σ (2 * j))‖ ≤ (3 / 4) * R := hσA (2 * j)
    have h1 : ‖v (σ (2 * j + 1))‖ ≤ (3 / 4) * R := hσA (2 * j + 1)
    rw [norm_smul_of_nonneg (by positivity)]
    nlinarith [norm_add_le (v (σ (2 * j))) (v (σ (2 * j + 1))),
      show (7 / 8 : ℝ) ≤ θ from le_max_left _ _]

/-- **Browder's Demiclosedness Principle**: in a uniformly convex real normed space $E$, for every
convex subset $C \subseteq E$ and every map $T : E \to E$ nonexpansive on $C$, the displacement
operator $I - T : z \mapsto z - T(z)$ is sequentially weakly demiclosed on $C$. -/
theorem isDemiclosedOn_id_sub_of_isNonexpansiveOn {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : IsNonexpansiveOn C T) : IsDemiclosedOn C (fun z ↦ z - T z) := by
  suffices hzero : ∀ {S : E → E}, IsNonexpansiveOn C S → IsDemiclosedAtOn C (fun z ↦ z - S z) 0 by
    intro y; rw [isDemiclosedAtOn_id_sub_iff]
    exact hzero (isNonexpansiveOn_iff.mpr fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [add_sub_add_right_eq_sub] using isNonexpansiveOn_iff.mp hT hz₁ hz₂)
  intro S hS u x huC hxC hu_weak hres
  obtain ⟨θ, hθ_pos, hθ_lt, hkak⟩ := exists_kakutani_midpoint_subseq (E := E)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set R : ℝ := max M 0 + ‖x‖ + 1
  have hR_pos : 0 < R := by linarith [le_max_right M 0, norm_nonneg x]
  have hu_ball : ∀ n, u n ∈ closedBall x R := fun n ↦ mem_closedBall_iff_norm.mpr <| by
    linarith [(hM (u n) (mem_range_self n)).trans (le_max_left M 0), norm_sub_le (u n) x]
  set U : Set E := insert x (range u); set K : Set E := convexHull ℝ U
  have hKconv : Convex ℝ K := convex_convexHull ℝ U
  have hK_sub_C : K ⊆ C := convexHull_min (insert_subset hxC (range_subset_iff.mpr huC)) hC
  have hK_sub_ball : K ⊆ closedBall x R := convexHull_min
    (insert_subset (mem_closedBall_self hR_pos.le) (range_subset_iff.mpr hu_ball))
    (convex_closedBall x R)
  have huK : ∀ n, u n ∈ K := fun n ↦ subset_convexHull ℝ U (mem_insert_of_mem x (mem_range_self n))
  have hKdiam : ∀ ⦃a⦄, a ∈ K → ∀ ⦃b⦄, b ∈ K → ‖a - b‖ ≤ 2 * R := fun a ha b hb ↦ by
    have htri : ‖a - b‖ ≤ ‖a - x‖ + ‖b - x‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a - x) (b - x)
    linarith [mem_closedBall_iff_norm.mp (hK_sub_ball ha),
      mem_closedBall_iff_norm.mp (hK_sub_ball hb)]
  have hSK : IsNonexpansiveOn K S := isNonexpansiveOn_iff.mpr fun _ ha _ hb ↦
    isNonexpansiveOn_iff.mp hS (hK_sub_C ha) (hK_sub_C hb)
  have hv0_weak : Tendsto (fun j ↦ toWeakSpace ℝ E (u j - x)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak ⊢
    exact fun f ↦ by simpa only [map_sub, map_zero, sub_self] using (hu_weak f).sub_const (f x)
  have hiter : ∀ k : ℕ, ∃ (v : ℕ → E) (idx : ℕ → Fin (2 ^ k) → ℕ),
      Tendsto (fun j ↦ toWeakSpace ℝ E (v j)) atTop (𝓝 (toWeakSpace ℝ E 0)) ∧
      (∀ j, ‖v j‖ ≤ θ ^ k * R) ∧ (∀ j, v j = dyadicMidpointAvg k (fun i ↦ u (idx j i)) - x) ∧
      (∀ j i, j ≤ idx j i) := fun k ↦ by
    induction k with
    | zero => exact ⟨fun j ↦ u j - x, fun j _ ↦ j, hv0_weak,
        fun j ↦ by simpa only [pow_zero, one_mul] using mem_closedBall_iff_norm.mp (hu_ball j),
        fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨v, idx, hv_weak, hv_norm, hv_eq, hidx_ge⟩
      obtain ⟨σ, hσ, hv'_weak, hv'_norm⟩ :=
        hkak hv_weak (mul_pos (pow_pos hθ_pos k) hR_pos) hv_norm
      let idx' : ℕ → Fin (2 ^ (k + 1)) → ℕ := fun j i ↦
        if h : i.1 < 2 ^ k then idx (σ (2 * j)) ⟨i.1, h⟩
        else idx (σ (2 * j + 1)) ⟨i.1 - 2 ^ k, fin_sub_lt i h⟩
      refine ⟨fun j ↦ (2 : ℝ)⁻¹ • (v (σ (2 * j)) + v (σ (2 * j + 1))), idx', hv'_weak,
        fun j ↦ by simpa only [pow_succ', mul_assoc] using hv'_norm j, fun j ↦ ?_, fun j i ↦ ?_⟩
      · dsimp only [dyadicMidpointAvg]
        have hL : (fun i : Fin (2 ^ k) ↦ u (idx' j ⟨i.1, fin_left_lt i⟩)) =
            fun i ↦ u (idx (σ (2 * j)) i) := by ext i; simp [idx', i.2]
        have hR : (fun i : Fin (2 ^ k) ↦ u (idx' j ⟨2 ^ k + i.1, fin_right_lt i⟩)) =
            fun i ↦ u (idx (σ (2 * j + 1)) i) := by
          ext i; have hi : ¬ 2 ^ k + i.1 < 2 ^ k := by omega
          simp [idx', hi]
        rw [hL, hR, hv_eq (σ (2 * j)), hv_eq (σ (2 * j + 1))]
        set a := dyadicMidpointAvg k (fun i ↦ u (idx (σ (2 * j)) i))
        set b := dyadicMidpointAvg k (fun i ↦ u (idx (σ (2 * j + 1)) i))
        calc (2 : ℝ)⁻¹ • (a - x + (b - x))
            = (2 : ℝ)⁻¹ • (a + b) - ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) • x := by module
          _ = (2 : ℝ)⁻¹ • (a + b) - x := by norm_num
      · dsimp [idx']; split_ifs with hi
        · exact (Nat.le_mul_of_pos_left j two_pos).trans
            ((hσ.id_le (2 * j)).trans (hidx_ge (σ (2 * j)) _))
        · exact (by omega : j ≤ 2 * j + 1).trans
            ((hσ.id_le (2 * j + 1)).trans (hidx_ge (σ (2 * j + 1)) _))
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  have hpow : Tendsto (fun k : ℕ ↦ θ ^ k * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const R
  obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  obtain ⟨v, idx, -, hv_norm, hv_eq, hidx_ge⟩ := hiter k
  obtain ⟨η_k, hη_k, hdyad⟩ := exists_eta_dyadicMidpointAvg_residual_lt hKconv
    (by positivity : 0 < 2 * R) hKdiam hSK k (by positivity : 0 < ε / 3)
  have hres_n : Tendsto (fun n ↦ ‖u n - S (u n)‖) atTop (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp hres
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hres_n.eventually (gt_mem_nhds hη_k))
  set w : E := dyadicMidpointAvg k (fun i ↦ u (idx J i))
  obtain ⟨hwK, hwS⟩ := hdyad (fun i ↦ u (idx J i)) (fun _ ↦ huK _) (fun i ↦ hJ _ (hidx_ge J i))
  have hwx : ‖w - x‖ < ε / 3 := by rw [← hv_eq J]; exact (hv_norm J).trans_lt hk
  have hSwSx : ‖S w - S x‖ ≤ ‖w - x‖ := isNonexpansiveOn_iff.mp hS (hK_sub_C hwK) hxC
  have htri : ‖x - S x‖ ≤ ‖x - w‖ + ‖w - S w‖ + ‖S w - S x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_three_le (x - w) (w - S w) (S w - S x)
  rw [norm_sub_rev x w] at htri; linarith

/-- Closed-convex Browder demiclosedness: if $C \subseteq E$ is norm-closed and convex and $T$ is
nonexpansive on $C$, then $u_n \in C$, $u_n \rightharpoonup x$, and $u_n - T(u_n) \to y$ imply
$x \in C$ and $x - T(x) = y$. -/
theorem mem_and_sub_eq_of_tendsto_toWeakSpace_of_isNonexpansiveOn {C : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {T : E → E} (hT : IsNonexpansiveOn C T) {u : ℕ → E} (huC : ∀ n, u n ∈ C)
    {x y : E} (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hres : Tendsto (fun n ↦ u n - T (u n)) atTop (𝓝 y)) : x ∈ C ∧ x - T x = y :=
  have hxC : x ∈ C := hCconv.mem_of_tendsto_weak hCcl huC hu_weak
  ⟨hxC, isDemiclosedOn_id_sub_of_isNonexpansiveOn hCconv hT y huC hxC hu_weak hres⟩

/-- Bounded-closed-convex approximate-fixed-point theorem in a uniformly convex Banach space: every
sequence $u_n \in C$ with $u_n - T(u_n) \to 0$ admits a weak cluster point in
$C \cap \mathrm{Fix}(T)$. -/
theorem exists_mem_fixedPointsOn_isWeakSeqClusterPt_of_isBounded
    [CompleteSpace E] {C : Set E} (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {T : E → E} (hT : IsNonexpansiveOn C T) {u : ℕ → E} (huC : ∀ n, u n ∈ C)
    (hres : Tendsto (fun n ↦ u n - T (u n)) atTop (𝓝 0)) :
    ∃ x ∈ fixedPointsOn C T, IsWeakSeqClusterPt u x := by
  obtain ⟨x, φ, hφ, hlim⟩ :=
    exists_isWeakSeqClusterPt_of_isBounded (hCbdd.subset (range_subset_iff.mpr huC))
  obtain ⟨hxC, hx0⟩ := mem_and_sub_eq_of_tendsto_toWeakSpace_of_isNonexpansiveOn hCcl hCconv hT
    (fun k ↦ huC (φ k)) hlim (hres.comp hφ.tendsto_atTop)
  exact ⟨x, mem_fixedPointsOn_iff.mpr ⟨hxC, (sub_eq_zero.mp hx0).symm⟩, φ, hφ, hlim⟩

/-- Global Browder demiclosedness: if $T : E \to E$ is $1$-Lipschitz on a uniformly convex real
normed space $E$, then $I - T$ is sequentially weakly demiclosed on $E$. -/
theorem isDemiclosedOn_univ_id_sub_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T) :
    IsDemiclosedOn (univ : Set E) (fun z ↦ z - T z) :=
  isDemiclosedOn_id_sub_of_isNonexpansiveOn convex_univ <| isNonexpansiveOn_iff.mpr fun x _ y _ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x y

/-- In a uniformly convex real normed space $E$, if $T : E \to E$ is $1$-Lipschitz and
$\|T^{n + 1}(x_0) - T^n(x_0)\| \to 0$, every sequential weak cluster point of $(T^n(x_0))$ lies in
$\mathrm{Fix}(T)$. -/
theorem isWeakSeqClusterPt_mem_fixedPoints_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T)
    {x₀ : E} (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    ∀ x_star : E, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star →
      x_star ∈ Function.fixedPoints T := by
  rintro x_star ⟨φ, hφ, hlim⟩
  have hdisp : Tendsto (fun k ↦ ‖T^[φ k] x₀ - T (T^[φ k] x₀)‖) atTop (𝓝 0) :=
    (hreg.comp hφ.tendsto_atTop).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [Function.iterate_succ_apply', norm_sub_rev]
  have hmem := (isDemiclosedOn_univ_id_sub_of_lipschitzWith hT 0).mem_fixedPointsOn_of_tendsto_weak
    (fun _ ↦ mem_univ _) (mem_univ x_star) hlim hdisp
  rwa [fixedPointsOn_univ] at hmem

end BrowderDemiclosed

section OpialConvergence

private lemma isFejerMonotone_iterate_of_lipschitzWith {F : Type*} [PseudoMetricSpace F]
    {T : F → F} (hT : LipschitzWith 1 T) (x₀ : F) :
    Metric.IsFejerMonotone (Function.fixedPoints T) (fun n ↦ T^[n] x₀) :=
  Metric.isFejerMonotone_iff.mpr fun z hz n ↦ by
    rw [Function.iterate_succ_apply']; nth_rw 1 [← hz.eq]
    simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul (T^[n] x₀) z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.HasOpial ℝ E]

/-- Strict `limsup` Opial inequality: in a real normed space with Opial's property, if $u_n$
converges weakly to $x$ and $y \ne x$, then
$\limsup_{n \to \infty} \|u_n - x\| < \limsup_{n \to \infty} \|u_n - y\|$. -/
theorem limsup_norm_sub_lt_of_tendsto_toWeakSpace {u : ℕ → E} {x y : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) (hy : y ≠ x) :
    limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  set B : ℝ := max M 0 + ‖x‖ + ‖y‖
  have hbx : ∀ n, ‖u n - x‖ ≤ B := fun n ↦ by
    linarith [(hM (u n) (mem_range_self n)).trans (le_max_left M 0), norm_sub_le (u n) x,
      norm_nonneg y]
  have hby : ∀ n, ‖u n - y‖ ≤ B := fun n ↦ by
    linarith [(hM (u n) (mem_range_self n)).trans (le_max_left M 0), norm_sub_le (u n) y,
      norm_nonneg x]
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_limsup (f := (atTop : Filter ℕ))
    (u := fun n ↦ ‖u n - x‖) (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩).isCobounded_le
    (isBoundedUnder_of ⟨B, hbx⟩)
  have hlt := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub (hu.comp hφ_top) hy
  have hφ_lim' : Tendsto (fun k ↦ ‖u (φ k) - x‖) atTop (𝓝 (limsup (fun n ↦ ‖u n - x‖) atTop)) :=
    hφ_lim
  have hrhs₁ : liminf (fun k ↦ ‖u (φ k) - y‖) atTop ≤ limsup (fun k ↦ ‖u (φ k) - y‖) atTop :=
    liminf_le_limsup (isBoundedUnder_of ⟨B, fun k ↦ hby (φ k)⟩)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  have hrhs₂ : limsup (fun k ↦ ‖u (φ k) - y‖) atTop ≤ limsup (fun n ↦ ‖u n - y‖) atTop :=
    le_of_forall_pos_le_add fun ε _ ↦ limsup_le_of_le
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩).isCobounded_le
      ((hφ_top.eventually (eventually_lt_of_limsup_lt (by linarith)
        (isBoundedUnder_of ⟨B, hby⟩))).mono fun _ hk ↦ hk.le)
  linarith [hφ_lim'.liminf_eq]

/-- Opial demiclosedness: in any real normed space satisfying Opial's property, if $T$ is
nonexpansive on $C \subseteq E$, then $I - T$ is sequentially weakly demiclosed on $C$. -/
theorem isDemiclosedOn_id_sub_of_hasOpial {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) : IsDemiclosedOn C (fun z ↦ z - T z) := by
  intro y u x huC hxC hu_weak hres; by_contra hne
  have hz_ne : T x + y ≠ x := fun heq ↦ hne (by dsimp only; nth_rw 1 [← heq]; abel)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  have hres0 := tendsto_iff_norm_sub_tendsto_zero.mp hres
  have htri : ∀ n, ‖u n - (T x + y)‖ ≤ ‖(u n - T (u n)) - y‖ + ‖u n - x‖ := fun n ↦ by
    calc ‖u n - (T x + y)‖ = ‖((u n - T (u n)) - y) + (T (u n) - T x)‖ := by abel_nf
      _ ≤ ‖(u n - T (u n)) - y‖ + ‖u n - x‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (isNonexpansiveOn_iff.mp hT (huC n) hxC))
  have hbx : ∀ n, ‖u n - x‖ ≤ max M 0 + ‖x‖ := fun n ↦ (norm_sub_le (u n) x).trans
    (add_le_add ((hM (u n) (mem_range_self n)).trans (le_max_left M 0)) le_rfl)
  have hle : liminf (fun n ↦ ‖u n - (T x + y)‖) atTop ≤ liminf (fun n ↦ ‖u n - x‖) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, ‖u n - (T x + y)‖ ≤ ‖u n - x‖ + ε := by
      filter_upwards [hres0.eventually (gt_mem_nhds hε)] with n hn; linarith [htri n]
    have h1 := liminf_le_liminf hev (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
      (isCoboundedUnder_ge_of_le atTop fun n ↦ add_le_add (hbx n) le_rfl)
    rwa [liminf_add_const atTop (fun n ↦ ‖u n - x‖) ε (isCoboundedUnder_ge_of_le atTop hbx)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)] at h1
  exact (NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hu_weak hz_ne).not_ge hle

/-- Weak cluster-point uniqueness in $S$ for Fejér monotone sequences under Opial's property. -/
theorem eq_of_isWeakSeqClusterPt_of_isFejerMonotone_of_hasOpial {S : Set E} {u : ℕ → E}
    (hu : Metric.IsFejerMonotone S u) {x y : E} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx : IsWeakSeqClusterPt u x) (hy : IsWeakSeqClusterPt u y) : x = y := by
  by_contra hxy
  obtain ⟨dx, -, hdx⟩ := hu.exists_tendsto_dist hxS
  obtain ⟨dy, -, hdy⟩ := hu.exists_tendsto_dist hyS
  have hdx_n : Tendsto (fun n ↦ ‖u n - x‖) atTop (𝓝 dx) := by simpa [dist_eq_norm] using hdx
  have hdy_n : Tendsto (fun n ↦ ‖u n - y‖) atTop (𝓝 dy) := by simpa [dist_eq_norm] using hdy
  rcases hx with ⟨φ, hφ, hφ_weak⟩; rcases hy with ⟨ψ, hψ, hψ_weak⟩
  have hdx_φ : Tendsto (fun k ↦ ‖u (φ k) - x‖) atTop (𝓝 dx) := hdx_n.comp hφ.tendsto_atTop
  have hdy_φ : Tendsto (fun k ↦ ‖u (φ k) - y‖) atTop (𝓝 dy) := hdy_n.comp hφ.tendsto_atTop
  have hdx_ψ : Tendsto (fun k ↦ ‖u (ψ k) - x‖) atTop (𝓝 dx) := hdx_n.comp hψ.tendsto_atTop
  have hdy_ψ : Tendsto (fun k ↦ ‖u (ψ k) - y‖) atTop (𝓝 dy) := hdy_n.comp hψ.tendsto_atTop
  have hlt₁ := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hφ_weak (Ne.symm hxy)
  have hlt₂ := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub hψ_weak hxy
  rw [hdx_φ.liminf_eq, hdy_φ.liminf_eq] at hlt₁; rw [hdy_ψ.liminf_eq, hdx_ψ.liminf_eq] at hlt₂
  exact lt_asymm hlt₁ hlt₂

/-- Fejér-monotone weak convergence in uniformly convex Banach spaces with Opial's property: if
$S \ne \emptyset$, $(u_n)$ is Fejér monotone with respect to $S$, and every sequential weak cluster
point of $(u_n)$ lies in $S$, then $(u_n)$ converges weakly to a unique point of $S$. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial
    [UniformConvexSpace E] [CompleteSpace E] {S : Set E} {u : ℕ → E} (hS : S.Nonempty)
    (hu : Metric.IsFejerMonotone S u) (hcluster : ∀ x : E, IsWeakSeqClusterPt u x → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  have hbdd : IsBounded (range u) := hu.isBounded_range hS
  obtain ⟨x, hx_cl⟩ := exists_isWeakSeqClusterPt_of_isBounded hbdd
  have hxS : x ∈ S := hcluster x hx_cl
  have hlim := tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq hbdd fun y hy_cl ↦
    eq_of_isWeakSeqClusterPt_of_isFejerMonotone_of_hasOpial hu (hcluster y hy_cl) hxS hy_cl hx_cl
  exact ⟨x, ⟨hxS, hlim⟩, fun y ⟨_, hy_lim⟩ ↦
    (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hlim)⟩

/-- **Opial's Fixed-Point Theorem**: in a uniformly convex real Banach space $E$ with Opial's
property, if $T : E \to E$ is $1$-Lipschitz with $\mathrm{Fix}(T) \ne \emptyset$ and
$\|T^{n + 1}(x_0) - T^n(x_0)\| \to 0$, $(T^n(x_0))$ converges weakly to a unique fixed point. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasOpial
    [UniformConvexSpace E] [CompleteSpace E] {T : E → E} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  have hfejer := isFejerMonotone_iterate_of_lipschitzWith hT x₀
  existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial hFix hfejer
    (isWeakSeqClusterPt_mem_fixedPoints_of_lipschitzWith hT hreg)

end OpialConvergence

section SmoothWeakIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

/-- In a uniformly convex real Banach space $E$, if $T : E \to E$ is $1$-Lipschitz with
$\mathrm{Fix}(T) \ne \emptyset$ and $\|T^{n + 1}(x_0) - T^n(x_0)\| \to 0$, then $(T^n(x_0))$
admits a sequential weak cluster point and every sequential weak cluster point lies in
$\mathrm{Fix}(T)$. -/
theorem exists_isWeakSeqClusterPt_and_forall_mem_fixedPoints [CompleteSpace E] {T : E → E}
    (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    (∃ x_star : E, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star) ∧
      ∀ x_star : E, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star →
        x_star ∈ Function.fixedPoints T :=
  ⟨exists_isWeakSeqClusterPt_of_isBounded
      ((isFejerMonotone_iterate_of_lipschitzWith hT x₀).isBounded_range hFix),
    isWeakSeqClusterPt_mem_fixedPoints_of_lipschitzWith hT hreg⟩

private lemma tendsto_uniform_combo_iterate_sub_of_lipschitzWith {T : E → E}
    (hT : LipschitzWith 1 T) {u : E} (hu : u ∈ Function.fixedPoints T) (x₀ : E) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ,
      ‖((1 - s) • u + s • T^[n + k] x₀) - T^[k] ((1 - s) • u + s • T^[n] x₀)‖ ≤ ε := by
  set x : ℕ → E := fun n ↦ T^[n] x₀; set p : ℕ → E := fun n ↦ (1 - s) • u + s • x n
  have hfejer := isFejerMonotone_iterate_of_lipschitzWith hT x₀
  set Rseq : ℕ → ℝ := fun n ↦ ‖x n - u‖
  have hR_anti : Antitone Rseq := fun _ _ hmn ↦ by
    simpa only [Rseq, x, dist_eq_norm] using hfejer.dist_le_of_le hu hmn
  have hR_bdd : BddBelow (range Rseq) := ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  set d : ℝ := ⨅ n, Rseq n
  have hd_tend : Tendsto Rseq atTop (𝓝 d) := tendsto_atTop_ciInf hR_anti hR_bdd
  have hd_nonneg : 0 ≤ d := le_ciInf fun _ ↦ norm_nonneg _
  have hd_le : ∀ n, d ≤ Rseq n := fun n ↦ ciInf_le hR_bdd n
  have hTk_lip : ∀ k, LipschitzWith 1 (T^[k]) := fun k ↦ by simpa only [one_pow] using hT.iterate k
  have hs_pos : 0 < s := hs.1; have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have hstep_AB : ∀ n k : ℕ,
      ‖s⁻¹ • (T^[k] (p n) - u)‖ ≤ Rseq n ∧ ‖(1 - s)⁻¹ • (x (n + k) - T^[k] (p n))‖ ≤ Rseq n ∧
      (1 - s) • ((1 - s)⁻¹ • (x (n + k) - T^[k] (p n))) + s • (s⁻¹ • (T^[k] (p n) - u)) =
        x (n + k) - u ∧
      (s * (1 - s)) • (s⁻¹ • (T^[k] (p n) - u) - (1 - s)⁻¹ • (x (n + k) - T^[k] (p n))) =
        T^[k] (p n) - p (n + k) := fun n k ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_smul_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_le_iff₀ hs_pos]
      have h1 : ‖T^[k] (p n) - u‖ ≤ ‖p n - u‖ := by
        nth_rw 1 [← hu.iterate k]
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using (hTk_lip k).dist_le_mul (p n) u
      rwa [show p n - u = s • (x n - u) by dsimp [p]; module, norm_smul_of_nonneg hs_pos.le] at h1
    · rw [norm_smul_of_nonneg (inv_nonneg.mpr h1s_pos.le), inv_mul_le_iff₀ h1s_pos]
      have h1 : ‖x (n + k) - T^[k] (p n)‖ ≤ ‖x n - p n‖ := by
        rw [show x (n + k) = T^[k] (x n) by
          dsimp [x]; rw [Nat.add_comm, Function.iterate_add_apply]]
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using (hTk_lip k).dist_le_mul (x n) (p n)
      rwa [show x n - p n = (1 - s) • (x n - u) by dsimp [p]; module,
        norm_smul_of_nonneg h1s_pos.le] at h1
    · rw [smul_inv_smul₀ h1s_pos.ne', smul_inv_smul₀ hs_pos.ne']; abel
    · rw [smul_sub, mul_comm s (1 - s), mul_smul (1 - s) s, smul_inv_smul₀ hs_pos.ne',
        mul_comm (1 - s) s, mul_smul s (1 - s), smul_inv_smul₀ h1s_pos.ne']; dsimp [p]; module
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hlim0 : Tendsto (fun n ↦ 2 * s * (1 - s) * Rseq n) atTop (𝓝 0) := by
      simpa [← hd0] using hd_tend.const_mul (2 * s * (1 - s))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn k ↦ ?_⟩; obtain ⟨hA, hB, -, hdiff⟩ := hstep_AB n k
    refine (?_ : ‖p (n + k) - T^[k] (p n)‖ ≤ 2 * s * (1 - s) * Rseq n).trans (hN n hn).le
    rw [norm_sub_rev, ← hdiff, norm_smul_of_nonneg (mul_nonneg hs_pos.le h1s_pos.le)]
    nlinarith [norm_sub_le (s⁻¹ • (T^[k] (p n) - u)) ((1 - s)⁻¹ • (x (n + k) - T^[k] (p n))),
      mul_nonneg hs_pos.le h1s_pos.le]
  · have hR0_pos : 0 < Rseq 0 := hd_pos.trans_le (hd_le 0)
    obtain ⟨δ, hδ_pos, huc⟩ := exists_forall_closed_ball_combo_le_one_sub (E := E) hs
      (show 0 < ε / (Rseq 0 * s * (1 - s)) by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hd_tend.eventually (gt_mem_nhds (by linarith [mul_pos hd_pos hδ_pos] : d < d + d * δ)))
    refine ⟨N, fun n hn k ↦ ?_⟩; by_contra! hgt
    obtain ⟨hA, hB, hcomb, hdiff⟩ := hstep_AB n k
    have hRn_pos : 0 < Rseq n := hd_pos.trans_le (hd_le n)
    set a : E := (Rseq n)⁻¹ • (s⁻¹ • (T^[k] (p n) - u))
    set b : E := (Rseq n)⁻¹ • ((1 - s)⁻¹ • (x (n + k) - T^[k] (p n)))
    have hba_sep : ε / (Rseq 0 * s * (1 - s)) ≤ ‖b - a‖ := by
      have hba_eq : (Rseq n * s * (1 - s)) • (a - b) = T^[k] (p n) - p (n + k) := by
        dsimp [a, b]; rw [← smul_sub, smul_smul,
          show Rseq n * s * (1 - s) * (Rseq n)⁻¹ = s * (1 - s) by field_simp [hRn_pos.ne']]
        exact hdiff
      have hprod_pos : 0 < Rseq n * s * (1 - s) := by positivity
      have h1 : ‖p (n + k) - T^[k] (p n)‖ = (Rseq n * s * (1 - s)) * ‖b - a‖ := by
        rw [norm_sub_rev (p (n + k)), ← hba_eq, norm_smul_of_nonneg hprod_pos.le, norm_sub_rev]
      calc ε / (Rseq 0 * s * (1 - s))
          ≤ ε / (Rseq n * s * (1 - s)) := div_le_div_of_nonneg_left hε.le hprod_pos
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hR_anti (Nat.zero_le n)) hs_pos.le) h1s_pos.le)
        _ ≤ ‖p (n + k) - T^[k] (p n)‖ / (Rseq n * s * (1 - s)) :=
            div_le_div_of_nonneg_right hgt.le hprod_pos.le
        _ = ‖b - a‖ := by rw [h1, mul_div_cancel_left₀ _ hprod_pos.ne']
    have hba_uc := huc (norm_inv_smul_le_one hRn_pos hB) (norm_inv_smul_le_one hRn_pos hA) hba_sep
    have hnk_le : d ≤ Rseq n * (1 - δ) := by
      calc d ≤ Rseq (n + k) := hd_le (n + k)
        _ = ‖Rseq n • ((1 - s) • b + s • a)‖ := by
            dsimp [a, b, Rseq]; rw [smul_add, smul_comm (‖x n - u‖) (1 - s),
              smul_comm (‖x n - u‖) s, smul_inv_smul₀ hRn_pos.ne', smul_inv_smul₀ hRn_pos.ne',
              hcomb]
        _ ≤ Rseq n * (1 - δ) := by
            rw [norm_smul_of_nonneg hRn_pos.le]; exact mul_le_mul_of_nonneg_left hba_uc hRn_pos.le
    have hRn_lt : Rseq n < d + d * δ := hN n hn
    rcases le_or_gt (1 - δ) 0 with h1δ | h1δ
    · nlinarith
    · nlinarith [mul_lt_mul_of_pos_right hRn_lt h1δ, show 0 < d * δ ^ 2 by positivity]

private lemma exists_tendsto_norm_combo_sub_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T)
    {u v : E} (hu : u ∈ Function.fixedPoints T) (hv : v ∈ Function.fixedPoints T) (x₀ : E)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ l : ℝ, Tendsto (fun n ↦ ‖((1 - s) • u + s • T^[n] x₀) - v‖) atTop (𝓝 l) := by
  set p : ℕ → E := fun n ↦ (1 - s) • u + s • T^[n] x₀; set q : ℕ → ℝ := fun n ↦ ‖p n - v‖
  have hfejer := isFejerMonotone_iterate_of_lipschitzWith hT x₀
  set M : ℝ := (1 - s) * ‖u - v‖ + s * ‖x₀ - v‖
  have hq_le : ∀ n, q n ≤ M := fun n ↦ by
    have hxv : ‖T^[n] x₀ - v‖ ≤ ‖x₀ - v‖ := by
      simpa only [dist_eq_norm, Function.iterate_zero_apply] using
        hfejer.dist_le_of_le hv (Nat.zero_le n)
    have hsub : p n - v = (1 - s) • (u - v) + s • (T^[n] x₀ - v) := by dsimp [p]; module
    have htri := norm_add_le ((1 - s) • (u - v)) (s • (T^[n] x₀ - v))
    rw [← hsub, norm_smul_of_nonneg (sub_nonneg.mpr hs.2.le), norm_smul_of_nonneg hs.1.le] at htri
    dsimp [q, M]; nlinarith [hs.1]
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop q := isBoundedUnder_of ⟨M, hq_le⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop q := isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop q := isCoboundedUnder_ge_of_le atTop hq_le
  refine ⟨limsup q atTop, tendsto_of_le_liminf_of_limsup_le
    (le_of_forall_pos_le_add fun ε hε ↦ ?_) le_rfl hbdd_le hbdd_ge⟩
  obtain ⟨N, hN⟩ := tendsto_uniform_combo_iterate_sub_of_lipschitzWith hT hu x₀ hs (half_pos hε)
  obtain ⟨n₀, hn₀_lt, hn₀N⟩ := ((frequently_lt_of_liminf_lt hcobdd_ge
    (by linarith : liminf q atTop < liminf q atTop + ε / 2)).and_eventually
    (eventually_ge_atTop N)).exists
  refine limsup_le_of_le hbdd_ge.isCobounded_le (eventually_atTop.mpr ⟨n₀, fun m hm ↦ ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hTk_lip : LipschitzWith 1 (T^[k]) := by simpa only [one_pow] using hT.iterate k
  have hTk_v : ‖T^[k] (p n₀) - v‖ ≤ q n₀ := by
    nth_rw 1 [← hv.iterate k]
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hTk_lip.dist_le_mul (p n₀) v
  have htri : q (n₀ + k) ≤ ‖p (n₀ + k) - T^[k] (p n₀)‖ + ‖T^[k] (p n₀) - v‖ := by
    simpa only [q, sub_add_sub_cancel] using
      norm_add_le (p (n₀ + k) - T^[k] (p n₀)) (T^[k] (p n₀) - v)
  linarith [hN n₀ hn₀N k]

/-- **Tan--Xu Directional Derivative Limit Lemma**: in a uniformly convex real normed space $E$, if
$T : E \to E$ is $1$-Lipschitz, $u, v \in \mathrm{Fix}(T)$, and $w \mapsto \|w\|$ is Fréchet
differentiable at $u - v$, then $D(\|\cdot\|)(u - v)(T^n(x_0) - v)$ converges in $\mathbb{R}$ as
$n \to \infty$. -/
theorem exists_tendsto_fderiv_norm_sub_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T)
    {u v : E} (hu : u ∈ Function.fixedPoints T) (hv : v ∈ Function.fixedPoints T)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ ‖w‖) (u - v)) (x₀ : E) :
    ∃ L : ℝ, Tendsto (fun n ↦ fderiv ℝ (fun w : E ↦ ‖w‖) (u - v) (T^[n] x₀ - v)) atTop (𝓝 L) := by
  set x : ℕ → E := fun n ↦ T^[n] x₀; set g : StrongDual ℝ E := fderiv ℝ (fun w : E ↦ ‖w‖) (u - v)
  have hg : HasFDerivAt (fun w : E ↦ ‖w‖) g (u - v) := hdiff.hasFDerivAt
  have hfejer := isFejerMonotone_iterate_of_lipschitzWith hT x₀
  set M : ℝ := max ‖x₀ - v‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hxv_le : ∀ n, ‖x n - v‖ ≤ M := fun n ↦ (by
    simpa only [x, dist_eq_norm, Function.iterate_zero_apply] using
      hfejer.dist_le_of_le hv (Nat.zero_le n) : ‖x n - v‖ ≤ ‖x₀ - v‖).trans (le_max_left _ _)
  have hQt_conv : ∀ t : ℝ, 0 < t →
      ∃ Lt : ℝ, Tendsto (fun n ↦ (‖(u - v) + t • (x n - v)‖ - ‖u - v‖) / t) atTop (𝓝 Lt) := by
    intro t ht; set s : ℝ := t / (1 + t)
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    obtain ⟨l, hl⟩ := exists_tendsto_norm_combo_sub_of_lipschitzWith hT hu hv x₀ hs
    refine ⟨((1 + t) * l - ‖u - v‖) / t,
      (((hl.const_mul (1 + t)).sub_const ‖u - v‖).div_const t).congr fun n ↦ ?_⟩
    have hid : (u - v) + t • (x n - v) = (1 + t) • (((1 - s) • u + s • x n) - v) := by
      have hpv : ((1 - s) • u + s • x n) - v = (1 - s) • (u - v) + s • (x n - v) := by module
      have h1s : 1 - s = 1 / (1 + t) := by dsimp [s]; field_simp; ring
      rw [hpv, smul_add, smul_smul, smul_smul,
        show (1 + t) * (1 - s) = 1 by rw [h1s]; field_simp,
        show (1 + t) * s = t by dsimp [s]; field_simp, one_smul]
    rw [hid, norm_smul_of_nonneg (by positivity : 0 ≤ 1 + t)]
  suffices hcauchy : CauchySeq (fun n ↦ g (x n - v)) from cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hg.isLittleO.def (show 0 < ε / (4 * M) by positivity))
  set t : ℝ := δ / (2 * M); have ht_pos : 0 < t := by positivity
  have hQt_err : ∀ n, |((‖(u - v) + t • (x n - v)‖ - ‖u - v‖) / t) - g (x n - v)| < ε / 3 := by
    intro n
    have hnorm_lt : dist ((u - v) + t • (x n - v)) (u - v) < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht_pos.le]
      calc t * ‖x n - v‖ ≤ t * M := mul_le_mul_of_nonneg_left (hxv_le n) ht_pos.le
        _ = δ / 2 := by dsimp [t]; field_simp [hM_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hrem := hδ hnorm_lt
    simp only [add_sub_cancel_left, Real.norm_eq_abs, map_smul, smul_eq_mul,
      norm_smul_of_nonneg ht_pos.le] at hrem
    rw [show ((‖(u - v) + t • (x n - v)‖ - ‖u - v‖) / t) - g (x n - v) =
        (‖(u - v) + t • (x n - v)‖ - ‖u - v‖ - t * g (x n - v)) / t by field_simp [ht_pos.ne'],
      abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
    calc |‖(u - v) + t • (x n - v)‖ - ‖u - v‖ - t * g (x n - v)|
        ≤ ε / (4 * M) * (t * M) := hrem.trans (by gcongr; exact hxv_le n)
      _ = ε / 4 * t := by field_simp [hM_pos.ne']
      _ < ε / 3 * t := by nlinarith
  obtain ⟨Lt, hLt⟩ := hQt_conv t ht_pos
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLt.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩; have hmn_Qt := hN m hm n hn; rw [Real.dist_eq] at hmn_Qt ⊢
  linarith [hQt_err m, hQt_err n,
    abs_sub_le (g (x m - v)) ((‖(u - v) + t • (x m - v)‖ - ‖u - v‖) / t) (g (x n - v)),
    abs_sub_le ((‖(u - v) + t • (x m - v)‖ - ‖u - v‖) / t)
      ((‖(u - v) + t • (x n - v)‖ - ‖u - v‖) / t) (g (x n - v)),
    abs_sub_comm ((‖(u - v) + t • (x m - v)‖ - ‖u - v‖) / t) (g (x m - v))]

/-- **Smooth Weak Iteration Theorem** (Reich--Tan--Xu): in a uniformly convex real Banach space $E$
whose norm $w \mapsto \|w\|$ is Fréchet differentiable at every $z \ne 0$, if $T : E \to E$ is
$1$-Lipschitz with $\mathrm{Fix}(T) \ne \emptyset$ and $\|T^{n + 1}(x_0) - T^n(x_0)\| \to 0$, then
$(T^n(x_0))$ converges weakly to a unique fixed point $x^* \in \mathrm{Fix}(T)$. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm
    [CompleteSpace E] (hdiff : ∀ z : E, z ≠ 0 → DifferentiableAt ℝ (fun w : E ↦ ‖w‖) z)
    {T : E → E} (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
  set x : ℕ → E := fun n ↦ T^[n] x₀
  have hbdd := (isFejerMonotone_iterate_of_lipschitzWith hT x₀).isBounded_range hFix
  obtain ⟨⟨x_star, hx_cl⟩, hcl_fix⟩ :=
    exists_isWeakSeqClusterPt_and_forall_mem_fixedPoints hT hFix hreg
  have hx_fix : x_star ∈ Function.fixedPoints T := hcl_fix x_star hx_cl
  have huniq_cl : ∀ y : E, IsWeakSeqClusterPt x y → y = x_star := fun y hy_cl ↦ by
    by_contra hyx; have hdiff_yx := hdiff (y - x_star) (sub_ne_zero.mpr hyx)
    obtain ⟨L, hL⟩ :=
      exists_tendsto_fderiv_norm_sub_of_lipschitzWith hT (hcl_fix y hy_cl) hx_fix hdiff_yx x₀
    set g : StrongDual ℝ E := fderiv ℝ (fun w : E ↦ ‖w‖) (y - x_star)
    rcases hy_cl with ⟨φ, hφ, hφ_weak⟩; rcases hx_cl with ⟨ψ, hψ, hψ_weak⟩
    have hgy : Tendsto (fun k ↦ g (x (φ k) - x_star)) atTop (𝓝 (g (y - x_star))) := by
      simpa only [map_sub] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_weak g).sub_const (g x_star)
    have hgx : Tendsto (fun k ↦ g (x (ψ k) - x_star)) atTop (𝓝 0) := by
      simpa only [map_sub, sub_self] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hψ_weak g).sub_const (g x_star)
    have hLy := (tendsto_nhds_unique (hL.comp hφ.tendsto_atTop) hgy).trans hdiff_yx.fderiv_norm_self
    exact sub_ne_zero.mpr hyx (norm_eq_zero.mp
      (hLy.symm.trans (tendsto_nhds_unique (hL.comp hψ.tendsto_atTop) hgx)))
  have hlim := tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq hbdd huniq_cl
  exact ⟨x_star, ⟨hx_fix, hlim⟩, fun y ⟨_, hy_lim⟩ ↦
    (toWeakSpace ℝ E).injective (tendsto_nhds_unique hy_lim hlim)⟩

end SmoothWeakIteration

section SmoothWitnesses

/-- The norm $w \mapsto \|w\|$ on $\mathbb{R}$ is Fréchet differentiable at every $z \ne 0$. -/
theorem differentiableAt_norm_real (z : ℝ) (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℝ ↦ ‖w‖) z := by
  simpa only [Real.norm_eq_abs] using differentiableAt_abs hz

/-- Non-vacuity witness on $\mathbb{R}$: $T = \frac{1}{2} \mathrm{id}$ is $1$-Lipschitz,
non-identity ($T(1) \ne 1$), and asymptotically regular with iterates converging weakly to
$0 \in \mathrm{Fix}(T)$. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_half_smul_id (x₀ : ℝ) :
    ((1 / 2 : ℝ) • (id : ℝ → ℝ)) 1 ≠ 1 ∧
      ∃! x_star : ℝ, x_star ∈ Function.fixedPoints ((1 / 2 : ℝ) • (id : ℝ → ℝ)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (((1 / 2 : ℝ) • (id : ℝ → ℝ))^[n] x₀))
          atTop (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
  set T : ℝ → ℝ := (1 / 2 : ℝ) • (id : ℝ → ℝ)
  have hT_lip : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [T, Pi.smul_apply, id_eq, smul_eq_mul, NNReal.coe_one, one_mul, Real.dist_eq,
      ← mul_sub, abs_mul]; norm_num; linarith [abs_nonneg (x - y)]
  have hiter : ∀ n : ℕ, T^[n] x₀ = (1 / 2 : ℝ) ^ n * x₀ := fun n ↦ by
    induction n with
    | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [T, pow_succ']; ring
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0) :=
    (by simpa using (((hpow.comp (tendsto_add_atTop_nat 1)).sub hpow).mul_const x₀).norm :
      Tendsto (fun n ↦ ‖((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ n) * x₀‖) atTop (𝓝 0)).congr
      fun n ↦ by rw [hiter (n + 1), hiter n, sub_mul]
  exact ⟨by norm_num [T], existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm
    differentiableAt_norm_real hT_lip ⟨0, by simp [T, Function.IsFixedPt]⟩ hreg⟩

private lemma neg_id_iterate_one (n : ℕ) : (-(id : ℝ → ℝ))^[n] (1 : ℝ) = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [pow_succ']

/-- Sharpness of asymptotic regularity on $\mathbb{R}$: $-\mathrm{id}$ is $1$-Lipschitz with
$\mathrm{Fix}(-\mathrm{id}) = \{0\} \ne \emptyset$, yet $((-\mathrm{id})^n(1))$ has sequential weak
cluster point $1 \notin \mathrm{Fix}(-\mathrm{id})$ and admits no weak limit. -/
theorem sharpness_neg_id_one :
    LipschitzWith 1 (-(id : ℝ → ℝ)) ∧ (Function.fixedPoints (-(id : ℝ → ℝ))).Nonempty ∧
      IsWeakSeqClusterPt (fun n ↦ (-(id : ℝ → ℝ))^[n] (1 : ℝ)) 1 ∧
      (1 : ℝ) ∉ Function.fixedPoints (-(id : ℝ → ℝ)) ∧
      ¬ ∃ x_star : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ ((-(id : ℝ → ℝ))^[n] (1 : ℝ)))
          atTop (𝓝 (toWeakSpace ℝ ℝ x_star)) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq],
    ⟨0, by simp [Function.IsFixedPt]⟩,
    by simpa only [neg_id_iterate_one] using isWeakSeqClusterPt_neg_one_pow.1,
    by norm_num [Function.IsFixedPt], ?_⟩
  rintro ⟨x_star, hlim⟩; simp only [neg_id_iterate_one] at hlim
  have hreal := tendsto_real_of_tendsto_toWeakSpace hlim
  have hφ0 : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ (hab : _ < _) ↦ by dsimp; omega
  have hφ1 : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun _ _ (hab : _ < _) ↦ by dsimp; omega
  have h0' : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) atTop (𝓝 1) := by simp [pow_mul]
  have h1' : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 (-1)) := by
    simp [pow_add, pow_mul]
  linarith [tendsto_nhds_unique (hreal.comp hφ0.tendsto_atTop) h0',
    tendsto_nhds_unique (hreal.comp hφ1.tendsto_atTop) h1']

end SmoothWitnesses

end NormedSpace
