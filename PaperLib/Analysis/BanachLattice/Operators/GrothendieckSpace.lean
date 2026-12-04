module

public import PaperLib.Analysis.C0DirectSum.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import PaperLib.Analysis.BanachLattice.Operators.BurkinshawDodds
import PaperLib.Analysis.BanachLattice.Operators.Lwc
import PaperLib.Analysis.BanachLattice.Operators.PhillipsLemma
import PaperLib.Analysis.Normed.BanachLattice.LpOrder
import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Grothendieck Banach Spaces and the Grothendieck Property of $\ell^\infty$

This module introduces the Grothendieck property for normed spaces
(`PaperLib.NormedSpace.IsGrothendieckSpace`), establishes its permanence properties (surjective
bounded linear images, linear homeomorphisms, complemented subspaces, finite-codimensional closed
subspaces, binary products, and finite-dimensional spaces), proves that nontrivial $c_0$-direct
sums $c_0(\mathbb{N}, E)$ and $C_0(\mathbb{N}, E)$ fail to be Grothendieck, and proves
Grothendieck's theorem that $\ell^\infty(\mathbb{N}, \mathbb{R})$ is a Grothendieck space
(`PaperLib.lp.isGrothendieckSpace_nat_infty`) via Phillips' lemma, Burkinshaw–Dodds duality, and
Meyer–Nieberg's weak compactness theorem.

## Main declarations

- `PaperLib.NormedSpace.IsGrothendieckSpace`, `PaperLib.NormedSpace.isGrothendieckSpace_def`,
  `PaperLib.NormedSpace.isGrothendieckSpace_iff`: a normed space `E` over `𝕜` is a
  *Grothendieck space* if every continuous linear operator `E →L[𝕜] C₀(ℕ, 𝕜)` is weakly compact.
- `PaperLib.NormedSpace.IsGrothendieckSpace.isWeaklyCompact`,
  `PaperLib.NormedSpace.IsGrothendieckSpace.of_surjective`,
  `PaperLib.NormedSpace.IsGrothendieckSpace.congr`,
  `PaperLib.NormedSpace.IsGrothendieckSpace.of_closedComplemented`,
  `PaperLib.NormedSpace.IsGrothendieckSpace.of_finiteDimensional_quot`,
  `PaperLib.NormedSpace.IsGrothendieckSpace.prod`,
  `PaperLib.NormedSpace.IsGrothendieckSpace.of_finiteDimensional`: permanence and stability results.
- `PaperLib.NormedSpace.not_isGrothendieckSpace_zeroAtInfty_nat`,
  `PaperLib.NormedSpace.not_isGrothendieckSpace_c0DirectSum_nat`: non-Grothendieck counterexamples
  for $C_0(\mathbb{N}, \mathbb{R})$ and $c_0(\mathbb{N}, E)$ with `[Nontrivial E]`.
- `PaperLib.lp.isGrothendieckSpace_nat_infty`: Grothendieck's theorem for
  `lp (fun _ : ℕ ↦ ℝ) ∞`.
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal ZeroAtInfty

namespace PaperLib

namespace NormedSpace

section Definition

variable (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A normed `𝕜`-vector space `E` is a *Grothendieck space* if every continuous `𝕜`-linear
operator `T : E →L[𝕜] C₀(ℕ, 𝕜)` is weakly compact. -/
class IsGrothendieckSpace : Prop where
  /-- Every bounded linear operator from `E` into `C₀(ℕ, 𝕜)` is weakly compact. -/
  isWeaklyCompact_of_continuousLinearMap_c0 :
    ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), T.IsWeaklyCompact

end Definition

section BasicAPI

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Definitional unfolding of `PaperLib.NormedSpace.IsGrothendieckSpace`. -/
theorem isGrothendieckSpace_def :
    IsGrothendieckSpace 𝕜 E =
      (∀ T : E →L[𝕜] C₀(ℕ, 𝕜), T.IsWeaklyCompact) := by
  refine propext ⟨fun h ↦ h.isWeaklyCompact_of_continuousLinearMap_c0, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `PaperLib.NormedSpace.IsGrothendieckSpace`. -/
@[grind =]
theorem isGrothendieckSpace_iff :
    IsGrothendieckSpace 𝕜 E ↔ ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), T.IsWeaklyCompact :=
  ⟨fun h ↦ h.isWeaklyCompact_of_continuousLinearMap_c0, fun h ↦ ⟨h⟩⟩

/-- Every continuous linear operator from a Grothendieck space into `C₀(ℕ, 𝕜)` is weakly
compact. -/
theorem IsGrothendieckSpace.isWeaklyCompact [IsGrothendieckSpace 𝕜 E]
    (T : E →L[𝕜] C₀(ℕ, 𝕜)) : T.IsWeaklyCompact :=
  IsGrothendieckSpace.isWeaklyCompact_of_continuousLinearMap_c0 T

end BasicAPI

section Stability

section Surjective

variable {𝕜 : Type*} {E : Type*} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma isWeaklyCompact_of_ball_subset_image
    {S : E →L[𝕜] F} {T : F →L[𝕜] C₀(ℕ, 𝕜)} (hTS : (T.comp S).IsWeaklyCompact)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : F) r ⊆ S '' Metric.closedBall 0 1) :
    T.IsWeaklyCompact := by
  have hcb_scale : ∀ y ∈ Metric.closedBall (0 : F) 1,
      ∃ x ∈ Metric.closedBall (0 : E) 1, ((2 / r : ℝ) : 𝕜) • T (S x) = T y := by
    intro y hy
    have hy' : ((r / 2 : ℝ) : 𝕜) • y ∈ Metric.ball (0 : F) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (half_pos hr)]
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      linarith [mul_le_of_le_one_right (half_pos hr).le hy]
    obtain ⟨x, hx, hSx⟩ := hball hy'
    refine ⟨x, hx, ?_⟩
    rw [hSx, ← map_smul, smul_smul]
    have hr0 : r ≠ 0 := hr.ne'
    have h1 : ((2 / r : ℝ) : 𝕜) * ((r / 2 : ℝ) : 𝕜) = 1 := by
      norm_cast; field_simp
    rw [h1, one_smul]
  rw [ContinuousLinearMap.isWeaklyCompact_iff_exists_isCompact] at hTS ⊢
  obtain ⟨K, hK_cpt, hK_sub⟩ := hTS
  let φ : WeakSpace 𝕜 C₀(ℕ, 𝕜) →L[𝕜] WeakSpace 𝕜 C₀(ℕ, 𝕜) :=
    ((2 / r : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (WeakSpace 𝕜 C₀(ℕ, 𝕜))
  refine ⟨φ '' K, hK_cpt.image φ.continuous, ?_⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨x, hx, hy_eq⟩ := hcb_scale y hy
  refine ⟨toWeakSpace 𝕜 C₀(ℕ, 𝕜) ((T.comp S) x),
    hK_sub ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
  dsimp only [φ]
  rw [smul_apply, ContinuousLinearMap.id_apply, ← map_smul,
    ContinuousLinearMap.comp_apply, hy_eq]

/-- The Grothendieck property passes along surjective continuous linear maps between Banach
spaces. -/
theorem IsGrothendieckSpace.of_surjective [CompleteSpace E] [CompleteSpace F]
    [IsGrothendieckSpace 𝕜 E] (S : E →L[𝕜] F) (hS : Function.Surjective S) :
    IsGrothendieckSpace 𝕜 F := by
  refine ⟨fun T ↦ ?_⟩
  have hopen : IsOpenMap S := ContinuousLinearMap.isOpenMap S hS
  have himg_open : IsOpen (S '' Metric.ball (0 : E) 1) := hopen _ Metric.isOpen_ball
  have h0_mem : (0 : F) ∈ S '' Metric.ball (0 : E) 1 := ⟨0, Metric.mem_ball_self zero_lt_one,
    map_zero S⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 himg_open 0 h0_mem
  exact isWeaklyCompact_of_ball_subset_image (IsGrothendieckSpace.isWeaklyCompact (T.comp S)) hr
    (hball.trans (Set.image_mono Metric.ball_subset_closedBall))

end Surjective

variable {𝕜 : Type*} {E : Type*} {F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Grothendieck property is invariant under continuous linear equivalences. -/
theorem IsGrothendieckSpace.congr [IsGrothendieckSpace 𝕜 E] (e : E ≃L[𝕜] F) :
    IsGrothendieckSpace 𝕜 F := by
  refine ⟨fun T ↦ ?_⟩
  have hcomp : ((T.comp (e : E →L[𝕜] F)).comp (e.symm : F →L[𝕜] E)).IsWeaklyCompact :=
    (IsGrothendieckSpace.isWeaklyCompact (T.comp (e : E →L[𝕜] F))).comp_clm _
  have heq : (T.comp (e : E →L[𝕜] F)).comp (e.symm : F →L[𝕜] E) = T := by
    ext y; simp
  rwa [heq] at hcomp

/-- A closed complemented submodule of a Grothendieck space is a Grothendieck space. -/
theorem IsGrothendieckSpace.of_closedComplemented [IsGrothendieckSpace 𝕜 E]
    {S : Submodule 𝕜 E} (hS : S.ClosedComplemented) :
    IsGrothendieckSpace 𝕜 S := by
  obtain ⟨P, hP⟩ := hS
  refine ⟨fun T ↦ ?_⟩
  have hwk : ((T.comp P).comp S.subtypeL).IsWeaklyCompact :=
    (IsGrothendieckSpace.isWeaklyCompact (T.comp P)).comp_clm S.subtypeL
  have heq : (T.comp P).comp S.subtypeL = T := by
    ext x
    simp [hP x]
  rwa [heq] at hwk

/-- A closed submodule of finite codimension in a Grothendieck space is a Grothendieck space. -/
theorem IsGrothendieckSpace.of_finiteDimensional_quot [IsGrothendieckSpace 𝕜 E]
    {S : Submodule 𝕜 E} (hS : IsClosed (S : Set E))
    [FiniteDimensional 𝕜 (E ⧸ S)] :
    IsGrothendieckSpace 𝕜 S := by
  have : CompleteSpace (E ⧸ S) := FiniteDimensional.completeSpace 𝕜 (E ⧸ S)
  exact IsGrothendieckSpace.of_closedComplemented
    (Submodule.ClosedComplemented.of_finiteDimensional_quotient hS)

/-- Every finite-dimensional T2 normed space over `𝕜` is a Grothendieck space. -/
theorem IsGrothendieckSpace.of_finiteDimensional [T2Space E]
    [FiniteDimensional 𝕜 E] :
    IsGrothendieckSpace 𝕜 E := by
  refine ⟨fun T ↦ ?_⟩
  let _ : NormedAddCommGroup E := @NormedAddCommGroup.ofSeparation E _ fun x hx ↦
    (Metric.inseparable_iff.2 (by rw [dist_zero_right, hx])).eq
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  exact (isCompactOperator_of_locallyCompactSpace_rng T).isWeaklyCompact

/-- The product of two Grothendieck spaces is a Grothendieck space. -/
theorem IsGrothendieckSpace.prod [IsGrothendieckSpace 𝕜 E] [IsGrothendieckSpace 𝕜 F] :
    IsGrothendieckSpace 𝕜 (E × F) := by
  refine ⟨fun T ↦ ?_⟩
  have h₁ : (T.comp (ContinuousLinearMap.inl 𝕜 E F)).IsWeaklyCompact :=
    IsGrothendieckSpace.isWeaklyCompact _
  have h₂ : (T.comp (ContinuousLinearMap.inr 𝕜 E F)).IsWeaklyCompact :=
    IsGrothendieckSpace.isWeaklyCompact _
  have hsum : ((T.comp (ContinuousLinearMap.inl 𝕜 E F)).comp (ContinuousLinearMap.fst 𝕜 E F) +
      (T.comp (ContinuousLinearMap.inr 𝕜 E F)).comp
        (ContinuousLinearMap.snd 𝕜 E F)).IsWeaklyCompact :=
    (h₁.comp_clm _).add (h₂.comp_clm _)
  have heq : (T.comp (ContinuousLinearMap.inl 𝕜 E F)).comp (ContinuousLinearMap.fst 𝕜 E F) +
      (T.comp (ContinuousLinearMap.inr 𝕜 E F)).comp (ContinuousLinearMap.snd 𝕜 E F) = T := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change T (p.1, 0) + T (0, p.2) = T p
    rw [← map_add]
    simp
  rwa [heq] at hsum

end Stability

section Counterexamples

/-- For any `RCLike` field `𝕜`, the space `C₀(ℕ, 𝕜)` is not a Grothendieck space. -/
theorem not_isGrothendieckSpace_zeroAtInfty_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsGrothendieckSpace 𝕜 C₀(ℕ, 𝕜) := by
  intro hG
  have hid : (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜)).IsWeaklyCompact :=
    IsGrothendieckSpace.isWeaklyCompact (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜))
  let s : ℕ → C₀(ℕ, 𝕜) := fun n ↦ ∑ k ∈ Finset.range n, ZeroAtInftyContinuousMap.single k (1 : 𝕜)
  have hs_mem (n : ℕ) : s n ∈ Metric.closedBall (0 : C₀(ℕ, 𝕜)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun j ↦ ?_
    dsimp [s]
    rw [ZeroAtInftyContinuousMap.sum_single_apply]
    split_ifs <;> simp
  have hcpt : IsCompact (closure (toWeakSpace 𝕜 C₀(ℕ, 𝕜) '' Metric.closedBall 0 1)) := by
    simpa [ContinuousLinearMap.isWeaklyCompact_def] using hid
  obtain ⟨y, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt hs_mem
  have hy_one (i : ℕ) : y i = 1 := by
    have hcoord := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hlim)
      (ZeroAtInftyContinuousMap.evalCLM 𝕜 i)
    rw [ZeroAtInftyContinuousMap.evalCLM_apply] at hcoord
    have hev : ∀ᶠ k in atTop,
        (ZeroAtInftyContinuousMap.evalCLM 𝕜 i) (s (σ k)) = 1 := by
      filter_upwards [eventually_ge_atTop (i + 1)] with k hk
      have hiσ : i < σ k := lt_of_lt_of_le hk (hσ.id_le k)
      simp [s, ZeroAtInftyContinuousMap.evalCLM_apply, hiσ]
    exact tendsto_nhds_unique hcoord (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hlim0 : Tendsto (fun i : ℕ ↦ ‖y i‖) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp y.tendsto_cofinite
  have hlim1 : Tendsto (fun i : ℕ ↦ ‖y i‖) atTop (𝓝 1) := by
    simp_rw [hy_one, norm_one]
    exact tendsto_const_nhds
  rw [← Nat.cofinite_eq_atTop] at hlim1
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- For any nontrivial normed space `E` over an `RCLike` field `𝕜`, the $c_0$-direct sum
`C0DirectSum 𝕜 (fun _ : ℕ ↦ E)` is not a Grothendieck space. -/
theorem not_isGrothendieckSpace_c0DirectSum_nat {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ IsGrothendieckSpace 𝕜 (C0DirectSum 𝕜 (fun _ : ℕ ↦ E)) := by
  intro hG
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  obtain ⟨φ, -, hφe₀⟩ := exists_dual_vector' 𝕜 e₀
  have he₀_norm : ((‖e₀‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr he₀
  let T : C0DirectSum 𝕜 (fun _ : ℕ ↦ E) →L[𝕜] C₀(ℕ, 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦
          { toFun := fun n ↦ φ (x n)
            continuous_toFun := continuous_of_discreteTopology
            zero_at_infty' := by
              rw [Filter.cocompact_eq_cofinite, _root_.tendsto_zero_iff_norm_tendsto_zero]
              have h0 : Tendsto (fun n ↦ ‖x n‖) cofinite (𝓝 0) := x.tendsto_norm_cofinite
              refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ φ.le_opNorm (x n)) ?_
              simpa using h0.const_mul ‖φ‖ }
        map_add' := fun x y ↦ by ext n; simp [map_add]
        map_smul' := fun c x ↦ by ext n; simp [map_smul] }
      ‖φ‖
      fun x ↦ (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg φ) (norm_nonneg x))).2
        fun n ↦ (φ.le_opNorm (x n)).trans
          (mul_le_mul_of_nonneg_left (C0DirectSum.norm_apply_le_norm x n) (norm_nonneg φ))
  let J : C₀(ℕ, 𝕜) →L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ E) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦
          ⟨fun n ↦ y n • e₀, by
            have hy0 : Tendsto (fun n ↦ ‖y n‖) cofinite (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mp y.tendsto_cofinite
            have hnorm (n : ℕ) : ‖y n • e₀‖ = ‖y n‖ * ‖e₀‖ := norm_smul _ _
            simpa only [hnorm, zero_mul] using hy0.mul_const ‖e₀‖⟩
        map_add' := fun y₁ y₂ ↦ by ext n; simp [add_smul]
        map_smul' := fun c y ↦ by ext n; simp [smul_smul] }
      ‖e₀‖
      fun y ↦ by
        rw [C0DirectSum.norm_le_iff (mul_nonneg (norm_nonneg e₀) (norm_nonneg y))]
        intro n
        change ‖y n • e₀‖ ≤ ‖e₀‖ * ‖y‖
        rw [norm_smul, mul_comm ‖e₀‖]
        exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm y n)
          (norm_nonneg e₀)
  have hTJ : (((((‖e₀‖ : ℝ) : 𝕜))⁻¹ • T).comp J) = ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) := by
    ext y n
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      LinearMap.mkContinuous_apply, T, J, LinearMap.coe_mk, AddHom.coe_mk,
      ZeroAtInftyContinuousMap.coe_mk, map_smul, hφe₀, smul_eq_mul]
    rw [mul_left_comm, inv_mul_cancel₀ he₀_norm, mul_one]
  have hid : (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜)).IsWeaklyCompact := by
    rw [← hTJ]
    exact ((IsGrothendieckSpace.isWeaklyCompact T).smul _).comp_clm J
  exact not_isGrothendieckSpace_zeroAtInfty_nat 𝕜 ⟨fun S ↦ by
    simpa only [ContinuousLinearMap.comp_id] using hid.clm_comp S⟩

end Counterexamples

end NormedSpace

namespace lp
open _root_.lp

section GrothendieckLpInfty

private lemma exists_strictMono_of_finite_fibers {f : ℕ → ℕ}
    (hf : ∀ k : ℕ, {m : ℕ | f m = k}.Finite) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (f ∘ τ) := by
  have hstep : ∀ n : ℕ, ∃ m > n, ∀ i ≤ n, f i < f m := by
    intro n
    let bound : ℕ := (Finset.range (n + 1)).sup f
    let bad : Set ℕ := ⋃ k ∈ Finset.range (bound + 1), {m : ℕ | f m = k}
    have hbad : bad.Finite := (Finset.range (bound + 1)).finite_toSet.biUnion fun k _ ↦ hf k
    obtain ⟨m, hm_not, hm_gt⟩ := (Set.infinite_univ.sdiff hbad).exists_gt n
    refine ⟨m, hm_gt, fun i hi ↦ ?_⟩
    have hle : f i ≤ bound := Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    by_contra! hfm
    exact hm_not.2
      (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hfm.trans hle))) rfl)
  let τ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  refine ⟨τ, strictMono_nat_of_lt_succ fun n ↦ (hstep (τ n)).choose_spec.1,
    strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  exact (hstep (τ n)).choose_spec.2 (τ n) le_rfl

private noncomputable def blockEmbed (a : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞)
    (ha_bdd : ∀ n, ‖a n‖ ≤ 1) :
    lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        ⟨fun i ↦ by
          classical
          exact if h : ∃ n, (a n) i ≠ 0 then c h.choose * (a h.choose) i else 0,
          memℓp_infty ⟨‖c‖, Set.forall_mem_range.2 fun i ↦ by
            classical
            dsimp only
            split_ifs with h
            · rw [Real.norm_eq_abs, abs_mul]
              have h1 : |c h.choose| ≤ ‖c‖ :=
                Real.norm_eq_abs _ ▸ norm_apply_le_norm ENNReal.top_ne_zero c h.choose
              have h2 : |(a h.choose) i| ≤ 1 :=
                ((Real.norm_eq_abs _).symm.trans_le
                  (norm_apply_le_norm ENNReal.top_ne_zero (a h.choose) i)).trans
                    (ha_bdd h.choose)
              exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
                (mul_le_of_le_one_right (norm_nonneg c) h2)
            · simp⟩⟩
      map_add' := fun c d ↦ by
        ext i
        classical
        simp only [coeFn_add, Pi.add_apply]
        split_ifs with h
        · exact add_mul _ _ _
        · ring
      map_smul' := fun r c ↦ by
        ext i
        classical
        simp only [RingHom.id_apply, coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs with h
        · ring
        · ring }
    1
    fun c ↦ by
      rw [one_mul]
      refine norm_le_of_forall_le (norm_nonneg c) fun i ↦ ?_
      classical
      change ‖if h : ∃ n, (a n) i ≠ 0 then c h.choose * (a h.choose) i else 0‖ ≤ ‖c‖
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |c h.choose| ≤ ‖c‖ :=
          Real.norm_eq_abs _ ▸ norm_apply_le_norm ENNReal.top_ne_zero c h.choose
        have h2 : |(a h.choose) i| ≤ 1 :=
          ((Real.norm_eq_abs _).symm.trans_le
            (norm_apply_le_norm ENNReal.top_ne_zero (a h.choose) i)).trans
              (ha_bdd h.choose)
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (mul_le_of_le_one_right
          (norm_nonneg c) h2)
      · simp

private lemma blockEmbed_single_one (a : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞)
    (ha_bdd : ∀ n, ‖a n‖ ≤ 1)
    (ha_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) (m : ℕ) :
    blockEmbed a ha_bdd (_root_.lp.single ∞ m 1) = a m := by
  ext i
  classical
  change (if h : ∃ n, (a n) i ≠ 0 then
      (_root_.lp.single (E := fun _ : ℕ ↦ ℝ) ∞ m 1) h.choose * (a h.choose) i else 0) = (a m) i
  split_ifs with h
  · have hn : (a h.choose) i ≠ 0 := h.choose_spec
    by_cases hnm : h.choose = m
    · rw [hnm]
      simp [_root_.lp.single_apply]
    · have hd := ha_disj h.choose m hnm
      have hmin : min |(a h.choose) i| |(a m) i| = 0 := by
        have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ f i) hd
        simpa [inf_apply, abs_apply] using h0
      have hmi : (a m) i = 0 := by
        rcases min_eq_iff.1 hmin with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd (abs_eq_zero.1 h1) hn
        · exact abs_eq_zero.1 h2
      simp [_root_.lp.single_apply, Pi.single_eq_of_ne hnm, hmi]
  · push Not at h
    exact (h m).symm

private lemma tendsto_norm_map_disjoint_of_clm_c0
    (T : lp (fun _ : ℕ ↦ ℝ) ∞ →L[ℝ] C₀(ℕ, ℝ))
    (a : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞) (ha_bdd : ∀ n, ‖a n‖ ≤ 1)
    (ha_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) :
    Tendsto (fun n ↦ ‖T (a n)‖) atTop (𝓝 0) := by
  by_contra hnt
  rw [Metric.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hnot⟩ := hnt
  have hnot' (N : ℕ) : ∃ n ≥ N, ε ≤ ‖T (a n)‖ := by
    obtain ⟨n, hn, hdn⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdn
    exact ⟨n, hn, hdn⟩
  let σ : ℕ → ℕ := Nat.rec (hnot' 0).choose fun _ prev ↦ (hnot' (prev + 1)).choose
  have hσ_succ (m : ℕ) : σ m < σ (m + 1) :=
    Nat.lt_of_succ_le (hnot' (σ m + 1)).choose_spec.1
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ hσ_succ
  have hσ_ge (m : ℕ) : ε ≤ ‖T (a (σ m))‖ := by
    cases m with
    | zero => exact (hnot' 0).choose_spec.2
    | succ m => exact (hnot' (σ m + 1)).choose_spec.2
  have hk_ex (m : ℕ) : ∃ k : ℕ, ε / 2 < |T (a (σ m)) k| := by
    by_contra! hk
    have hnorm : ‖T (a (σ m))‖ ≤ ε / 2 :=
      (ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).2 fun k ↦
        Real.norm_eq_abs _ ▸ hk k
    linarith [hσ_ge m]
  let k : ℕ → ℕ := fun m ↦ (hk_ex m).choose
  have hk_spec (m : ℕ) : ε / 2 < |T (a (σ m)) (k m)| := (hk_ex m).choose_spec
  let R := blockEmbed (fun m ↦ a (σ m)) (fun m ↦ ha_bdd (σ m))
  have hk_fin (j : ℕ) : {m : ℕ | k m = j}.Finite := by
    by_contra hinf
    let ψ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
      (ZeroAtInftyContinuousMap.evalCLM ℝ j).comp (T.comp R)
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Nat.floor (‖ψ‖ / (ε / 2)) + 1)
    let w : lp (fun _ : ℕ ↦ ℝ) ∞ :=
      ∑ m ∈ s, (if 0 ≤ ψ (_root_.lp.single ∞ m 1) then (1 : ℝ) else -1) •
        _root_.lp.single ∞ m 1
    have hw_le : ‖w‖ ≤ 1 := by
      refine norm_le_of_forall_le zero_le_one fun i ↦ ?_
      simp only [w, coeFn_sum, Finset.sum_apply, coeFn_smul, Pi.smul_apply,
        _root_.lp.single_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single i (fun m _ hmi ↦ by simp [hmi.symm]) (fun h ↦ (h hi).elim)]
        simp only [↓reduceIte, mul_one, Real.norm_eq_abs]
        split_ifs <;> norm_num
      · rw [Finset.sum_eq_zero fun m hm ↦ by
            have hmi : i ≠ m := fun h ↦ hi (h ▸ hm)
            simp [hmi], _root_.norm_zero]
        exact zero_le_one
    have hψ_w : ψ w = ∑ m ∈ s, |ψ (_root_.lp.single ∞ m 1)| := by
      simp only [w, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    have hψ_sum : ∑ m ∈ s, |ψ (_root_.lp.single ∞ m 1)| ≤ ‖ψ‖ := by
      calc ∑ m ∈ s, |ψ (_root_.lp.single ∞ m 1)| = ψ w := hψ_w.symm
        _ ≤ ‖ψ w‖ := Real.le_norm_self _
        _ ≤ ‖ψ‖ * ‖w‖ := ψ.le_opNorm w
        _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hw_le (norm_nonneg ψ)
        _ = ‖ψ‖ := mul_one _
    have hbig : (s.card : ℝ) * (ε / 2) < ∑ m ∈ s, |ψ (_root_.lp.single ∞ m 1)| := by
      calc (s.card : ℝ) * (ε / 2) = ∑ _m ∈ s, (ε / 2) := by simp
        _ < ∑ m ∈ s, |ψ (_root_.lp.single ∞ m 1)| := by
            refine Finset.sum_lt_sum_of_nonempty (by
              rw [← Finset.card_pos, hs_card]; exact Nat.succ_pos _) fun m hm ↦ ?_
            have hkm : k m = j := hs_sub hm
            have hval : ψ (_root_.lp.single ∞ m 1) = T (a (σ m)) j := by
              simp [ψ, R, blockEmbed_single_one _ _ (fun m₁ m₂ hne ↦
                ha_disj _ _ (hσ.injective.ne hne))]
            rw [hval, ← hkm]
            exact hk_spec m
    have hgt : ‖ψ‖ / (ε / 2) < (s.card : ℝ) := by
      rw [hs_card]; exact_mod_cast Nat.lt_floor_add_one (‖ψ‖ / (ε / 2))
    have hgt' : ‖ψ‖ < (s.card : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hgt
    linarith
  obtain ⟨τ, hτ, hkτ⟩ := exists_strictMono_of_finite_fibers hk_fin
  let φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := fun m ↦
    (ZeroAtInftyContinuousMap.evalCLM ℝ (k (τ m))).comp (T.comp R)
  have hφ : ∀ y : lp (fun _ : ℕ ↦ ℝ) ∞, Tendsto (fun m ↦ φ m y) atTop (𝓝 0) := fun y ↦ by
    have hc0 : Tendsto (fun j ↦ T (R y) j) cofinite (𝓝 0) := (T (R y)).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at hc0
    have heq : (fun m ↦ φ m y) = (fun j ↦ T (R y) j) ∘ k ∘ τ := by
      ext m
      simp [φ, ZeroAtInftyContinuousMap.evalCLM_apply]
    rw [heq]
    exact hc0.comp hkτ.tendsto_atTop
  obtain ⟨hsum, hlim⟩ := phillips_lemma φ hφ
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hM'
  have hterm : |φ M (_root_.lp.single ∞ (τ M) 1)| ≤
      ∑' j : ℕ, |φ M (_root_.lp.single ∞ j 1)| :=
    (hsum M).le_tsum (τ M) fun _ _ ↦ abs_nonneg _
  have hval : φ M (_root_.lp.single ∞ (τ M) 1) = T (a (σ (τ M))) (k (τ M)) := by
    simp [φ, R, blockEmbed_single_one _ _ (fun m₁ m₂ hne ↦
      ha_disj _ _ (hσ.injective.ne hne))]
  have hbig := hk_spec (τ M)
  rw [← hval] at hbig
  linarith

private lemma weakSpace_map_toWeakSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) (x : E) :
    WeakSpace.map f (toWeakSpace 𝕜 E x) = toWeakSpace 𝕜 F (f x) :=
  rfl

private lemma isWeaklyCompact_of_precomp_ball_subset
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (K : Set (WeakSpace ℝ (StrongDual ℝ E))) (hK : IsCompact K)
    (hsub : toWeakSpace ℝ (StrongDual ℝ E) ''
      {φ : StrongDual ℝ E | ∃ ψ : StrongDual ℝ F,
        ‖ψ‖ ≤ 1 ∧ ContinuousLinearMap.precomp ℝ T ψ = φ} ⊆ K) :
    T.IsWeaklyCompact := by
  refine ContinuousLinearMap.isWeaklyCompact_precomp_iff.1
    (ContinuousLinearMap.isWeaklyCompact_iff_exists_isCompact.2 ⟨K, hK, ?_⟩)
  rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
  exact hsub ⟨_, ⟨ψ, mem_closedBall_zero_iff.1 hψ, rfl⟩, rfl⟩

/-- **Grothendieck's theorem**: the Banach lattice $\ell^\infty(\mathbb{N}, \mathbb{R})$ has the
Grothendieck property. -/
theorem isGrothendieckSpace_nat_infty :
    NormedSpace.IsGrothendieckSpace ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := by
  refine ⟨fun T ↦ ?_⟩
  let A : Set (lp (fun _ : ℕ ↦ ℝ) ∞) := Metric.closedBall 0 1
  let B : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :=
    {φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) |
      ∃ ψ : StrongDual ℝ C₀(ℕ, ℝ), ‖ψ‖ ≤ 1 ∧ ContinuousLinearMap.precomp ℝ T ψ = φ}
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hAbdd : Bornology.IsBounded A := Metric.isBounded_closedBall
  have hBne : B.Nonempty := ⟨0, 0, by simp, map_zero _⟩
  have hBbdd : Bornology.IsBounded B := by
    refine isBounded_iff_forall_norm_le.2 ⟨‖T‖, ?_⟩
    rintro _ ⟨ψ, hψ_le, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    calc ‖(ContinuousLinearMap.precomp ℝ T ψ) x‖ = ‖ψ (T x)‖ := rfl
      _ ≤ ‖ψ‖ * ‖T x‖ := ψ.le_opNorm _
      _ ≤ 1 * (‖T‖ * ‖x‖) := mul_le_mul hψ_le (T.le_opNorm x) (norm_nonneg _) zero_le_one
      _ = ‖T‖ * ‖x‖ := one_mul _
  have hdisj_A :
      ∀ a : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞,
        (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b ∈ B, |b (a n)| < ε := by
    intro a ha hdisj ε hε
    have ha_bdd (n : ℕ) : ‖a n‖ ≤ 1 := by
      obtain ⟨x, hx, hle⟩ := ha n
      exact (HasSolidNorm.solid hle).trans (mem_closedBall_zero_iff.1 hx)
    have hlim := tendsto_norm_map_disjoint_of_clm_c0 T a ha_bdd hdisj
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine ⟨N, fun n hn b hb ↦ ?_⟩
    obtain ⟨ψ, hψ_le, rfl⟩ := hb
    have hT_lt : ‖T (a n)‖ < ε := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN n hn
    calc |(ContinuousLinearMap.precomp ℝ T ψ) (a n)| = |ψ (T (a n))| := by
          rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
      _ ≤ ‖ψ‖ * ‖T (a n)‖ := (Real.norm_eq_abs _).symm.trans_le (ψ.le_opNorm (T (a n)))
      _ ≤ 1 * ‖T (a n)‖ := mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)
      _ < ε := by rw [one_mul]; exact hT_lt
  have hBD := (NormedSpace.burkinshaw_dodds_strongDual hAne hAbdd hBne hBbdd).1 hdisj_A
  have hLwc : NormedSpace.IsLwcSet (_root_.OrderedDual.toOrderedDual '' B) := by
    rw [NormedSpace.isLwcSet_iff]
    intro b hb hdisj
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hBD b hb hdisj (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hnorm : ‖b n‖ ≤ ε / 2 := by
      rw [← _root_.OrderedDual.norm_ofOrderedDual (b n)]
      refine ContinuousLinearMap.opNorm_le_bound (_root_.OrderedDual.ofOrderedDual (b n))
        (half_pos hε).le fun x ↦ ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hu : (‖x‖⁻¹ • x) ∈ A := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
        have hlt := hN n hn (‖x‖⁻¹ • x) hu
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hlt
        have hmul := (inv_mul_lt_iff₀ hx_pos).1 hlt
        rw [mul_comm] at hmul
        exact (Real.norm_eq_abs _).trans_le hmul.le
    exact hnorm.trans_lt (half_lt_self hε)
  have hB_ord_bdd : Bornology.IsBounded (_root_.OrderedDual.toOrderedDual '' B) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hBbdd
    refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [_root_.OrderedDual.norm_toOrderedDual]
    exact hM ψ hψ
  have hcpt_ord := hLwc.isCompact_closure_toWeakSpace_of_isBounded hB_ord_bdd
  let e : _root_.OrderedDual (lp (fun _ : ℕ ↦ ℝ) ∞) →L[ℝ]
      StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
    (_root_.OrderedDual.ofOrderedDual
      (X := lp (fun _ : ℕ ↦ ℝ) ∞)).toLinearIsometry.toContinuousLinearMap
  let φ : WeakSpace ℝ (_root_.OrderedDual (lp (fun _ : ℕ ↦ ℝ) ∞)) →L[ℝ]
      WeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :=
    WeakSpace.map e
  have hcpt_img :
      IsCompact (φ '' closure (toWeakSpace ℝ (_root_.OrderedDual (lp (fun _ : ℕ ↦ ℝ) ∞)) ''
        (_root_.OrderedDual.toOrderedDual '' B))) :=
    hcpt_ord.image φ.continuous
  have hsub : toWeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) '' B ⊆
      φ '' closure (toWeakSpace ℝ (_root_.OrderedDual (lp (fun _ : ℕ ↦ ℝ) ∞)) ''
        (_root_.OrderedDual.toOrderedDual '' B)) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨toWeakSpace ℝ _ (_root_.OrderedDual.toOrderedDual ψ),
      subset_closure (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hψ)), ?_⟩
    dsimp only [φ]
    rw [weakSpace_map_toWeakSpace]
    have he_apply : e (_root_.OrderedDual.toOrderedDual ψ) = ψ :=
      _root_.OrderedDual.ofOrderedDual_toOrderedDual ψ
    exact congrArg (toWeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) he_apply
  exact isWeaklyCompact_of_precomp_ball_subset T _ hcpt_img hsub

end GrothendieckLpInfty

end lp

end PaperLib

end
