/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.HyperbolicTypeKernel
public import PaperLib.Geometry.Metric.StrongHyperbolicity
public import TauCeti.Topology.MetricSpace.Isometry.Group

import Mathlib.Analysis.Subadditive

/-!
# Functions of Hyperbolic Type, Length Functions, and the Hyperbolic Action Variety

This module develops functions of hyperbolic type $\mathcal{F}(\Gamma)$ on a topological group
$\Gamma$, their Fekete stable length functions $\ell_F : \Gamma \to \mathbb{R}_{\ge 0}$, the
equivalence relations of comparability ($\asymp$) and homothety ($\sim$), the comparability space
$\mathcal{C}(\Gamma) = \mathcal{F}(\Gamma)/{\asymp}$, the hyperbolic action variety
$\mathbf{P}\mathcal{C}(\Gamma) = \mathcal{F}(\Gamma)/{\sim}$ with its canonical strata, the
projectivized length map
$\mathbf{P}\mathcal{C}(\Gamma) \to \mathbf{P}\mathrm{Fun}_{\ge 0}(\Gamma)$, and concrete
witnesses on `Multiplicative ℤ` and `ℝ ≃ᵢ ℝ`. All results are proved under standard Lean axioms.

## Main definitions

- `Group.IsHyperbolicTypeFunction`, `Group.HyperbolicTypeFunction`: functions of hyperbolic type
  on a topological group $\Gamma$ and their pointwise-convergence space $\mathcal{F}(\Gamma)$.
- `Group.HyperbolicTypeFunction.ofHyperboloidRep`, `Group.HyperbolicTypeFunction.ofRealLineRep`:
  orbital hyperbolic-type functions $\gamma \mapsto \cosh d(\rho(\gamma)o, o)$ attached to
  isometric representations on `HyperboloidSpace E` and on `ℝ`.
- `Group.HyperbolicTypeFunction.length`, `Group.HyperbolicTypeFunction.IsNeutral`,
  `Group.HyperbolicTypeFunction.IsElementaryLength`: stable length function, neutrality, and
  elementary-length functions.
- `Group.HyperbolicTypeFunction.IsComparable`, `Group.HyperbolicTypeFunction.IsHomothetic`,
  `Group.HyperbolicComparabilitySpace`, `Group.HyperbolicActionVariety`, `Group.ProjNonnegFun`,
  `Group.HyperbolicActionVariety.projLength`: comparability and homothety setoids, quotient
  spaces, strata, and the projectivized length map.
- `Group.HyperbolicTypeFunction.realCoshFun`, `Group.HyperbolicTypeFunction.realIsomCoshFun`:
  concrete hyperbolic-type functions on `Multiplicative ℤ` and `ℝ ≃ᵢ ℝ`.

## Main results

- `Group.isClosed_setOf_isHyperbolicTypeFunction`: on a discrete group, $\mathcal{F}(\Gamma)$ is
  closed in `Γ → ℝ`.
- `Group.HyperbolicTypeFunction.tendsto_arcosh_pow_div_length`,
  `Group.HyperbolicTypeFunction.tendsto_log_pow_div_length`: Fekete and logarithmic convergence
  to $\ell_F(\gamma)$, together with conjugacy invariance and power homogeneity.
- `Group.HyperbolicTypeFunction.IsComparable.length_eq`,
  `Group.HyperbolicTypeFunction.IsHomothetic.exists_length_smul`: length invariance under
  comparability and positive-scaling covariance under homothety.
- `Group.HyperbolicComparabilitySpace.isQuotientMap_toVariety`,
  `Group.HyperbolicActionVariety.nonElementaryLengthSet_subset_nonNeutralSet`,
  `Group.HyperbolicActionVariety.nonNeutralSet_subset_nonTrivialSet`: canonical quotient
  projection and nested strata inclusions.
- `Group.HyperbolicTypeFunction.isHomothetic_realCoshFun_one_two`,
  `Group.HyperbolicTypeFunction.not_isComparable_realCoshFun_one_two`,
  `Group.HyperbolicTypeFunction.realIsomCoshFun_not_abs_addHom`: separation witnesses between
  homothety and comparability and for orientation-reversing lineal actions.

## References

- N. Monod, *Notes on functions of hyperbolic type*, Bulletin of the Belgian Mathematical Society
  - Simon Stevin **27** (2020), no. 2, 167–202, doi:10.36045/bbms/1594346414.
- M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
  ganzzahligen Koeffizienten*, Mathematische Zeitschrift **17** (1923), no. 1, 228–249,
  doi:10.1007/BF01504345.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin, 1999,
  doi:10.1007/978-3-662-12494-9, ISBN 978-3-642-08399-0.
- A. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Studies
  in Mathematics **1**, Atlantis Press / World Scientific, 2008,
  doi:10.2991/978-94-91216-35-0, ISBN 978-94-91216-35-0.

## Tags

hyperbolic type function, Fekete length function, hyperbolic action variety, comparability space,
isometric action, hyperboloid space
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter Function Topology

namespace Group

/-! ### 1. Functions of hyperbolic type on topological groups -/

private lemma dist_isometry_inv_mul_orbit {Γ : Type*} [Group Γ] {X : Type*} [PseudoMetricSpace X]
    (φ : Γ →* (X ≃ᵢ X)) (o : X) (α β : Γ) :
    dist (φ (α⁻¹ * β) o) o = dist (φ α o) (φ β o) := by
  rw [map_mul, map_inv, IsometryEquiv.mul_apply, ← (φ α).dist_eq (((φ α)⁻¹) (φ β o)) o,
    show (φ α) (((φ α)⁻¹) (φ β o)) = φ β o from (φ α).apply_symm_apply (φ β o), dist_comm]

section IsHyperbolicTypeFunction

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {F : Γ → ℝ}

/-- A function $F : \Gamma \to \mathbb{R}$ on a topological group is of **hyperbolic type** if its
left-invariant kernel $(\alpha, \beta) \mapsto F(\alpha^{-1}\beta)$ is of hyperbolic type. -/
@[expose] def IsHyperbolicTypeFunction (F : Γ → ℝ) : Prop :=
  PositiveDefinite.IsHyperbolicTypeKernel (fun α β : Γ ↦ F (α⁻¹ * β))

theorem isHyperbolicTypeFunction_def (F : Γ → ℝ) : IsHyperbolicTypeFunction F =
    PositiveDefinite.IsHyperbolicTypeKernel (fun α β : Γ ↦ F (α⁻¹ * β)) := rfl

@[simp, grind =] theorem isHyperbolicTypeFunction_iff (F : Γ → ℝ) : IsHyperbolicTypeFunction F ↔
    PositiveDefinite.IsHyperbolicTypeKernel (fun α β : Γ ↦ F (α⁻¹ * β)) := Iff.rfl

theorem IsHyperbolicTypeFunction.isHyperbolicTypeKernel (hF : IsHyperbolicTypeFunction F) :
    PositiveDefinite.IsHyperbolicTypeKernel (fun α β : Γ ↦ F (α⁻¹ * β)) := hF

theorem IsHyperbolicTypeFunction.continuous (hF : IsHyperbolicTypeFunction F) : Continuous F := by
  simpa using hF.isHyperbolicTypeKernel.isRealKernel.continuous_right 1

theorem IsHyperbolicTypeFunction.one_le (hF : IsHyperbolicTypeFunction F) (γ : Γ) : 1 ≤ F γ := by
  simpa using hF.isHyperbolicTypeKernel.one_le 1 γ

theorem IsHyperbolicTypeFunction.eval_one (hF : IsHyperbolicTypeFunction F) : F 1 = 1 := by
  simpa using hF.isHyperbolicTypeKernel.diag_eq_one 1

theorem IsHyperbolicTypeFunction.eval_inv (hF : IsHyperbolicTypeFunction F) (γ : Γ) :
    F γ⁻¹ = F γ := by simpa using (hF.isHyperbolicTypeKernel.symm 1 γ).symm

theorem IsHyperbolicTypeFunction.arcosh_mul_le (hF : IsHyperbolicTypeFunction F) (α β : Γ) :
    Real.arcosh (F (α * β)) ≤ Real.arcosh (F α) + Real.arcosh (F β) := by
  simpa using hF.isHyperbolicTypeKernel.arcosh_triangle α⁻¹ 1 β

theorem IsHyperbolicTypeFunction.const_one : IsHyperbolicTypeFunction (fun _ : Γ ↦ (1 : ℝ)) :=
  PositiveDefinite.IsHyperbolicTypeKernel.const_one

theorem IsHyperbolicTypeFunction.of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → Γ → ℝ} {L : Γ → ℝ} (hF : ∀ᶠ i in l, IsHyperbolicTypeFunction (F i))
    (hlim : ∀ γ : Γ, Tendsto (fun i ↦ F i γ) l (𝓝 (L γ)))
    (hcont : Continuous (Function.uncurry (fun α β : Γ ↦ L (α⁻¹ * β)))) :
    IsHyperbolicTypeFunction L :=
  PositiveDefinite.IsHyperbolicTypeKernel.of_tendsto hF (fun α β ↦ hlim (α⁻¹ * β)) hcont

/-- On a discrete group, the set of hyperbolic-type functions is closed in `Γ → ℝ`. -/
theorem isClosed_setOf_isHyperbolicTypeFunction [DiscreteTopology Γ] :
    IsClosed {F : Γ → ℝ | IsHyperbolicTypeFunction F} := by
  have hset : {F : Γ → ℝ | IsHyperbolicTypeFunction F} =
      (fun (F : Γ → ℝ) (α β : Γ) ↦ F (α⁻¹ * β)) ⁻¹'
        {K : Γ → Γ → ℝ | PositiveDefinite.IsHyperbolicTypeKernel K} := by ext F; simp
  rw [hset]
  exact PositiveDefinite.isClosed_setOf_isHyperbolicTypeKernel.preimage
    (continuous_pi fun α ↦ continuous_pi fun β ↦ continuous_apply (α⁻¹ * β))

/-- Given $\rho : \Gamma \to \mathrm{Isom}(\mathbb{H}^E)$ with continuous orbit map
$\gamma \mapsto \rho(\gamma)o$, $\gamma \mapsto \cosh d(\rho(\gamma)o, o)$ is of hyperbolic
type. -/
theorem IsHyperbolicTypeFunction.of_hyperboloid_rep_of_continuous_orbit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (o : HyperboloidSpace E) (ho : Continuous (fun γ ↦ ρ γ o)) :
    IsHyperbolicTypeFunction (fun γ ↦ Real.cosh (dist (ρ γ o) o)) := by
  have hk := (PositiveDefinite.isHyperbolicTypeKernel_cosh_dist_hyperboloid (E := E)).comp ho
  have heq : (fun α β : Γ ↦ Real.cosh (dist (ρ α o) (ρ β o))) =
      (fun α β : Γ ↦ Real.cosh (dist (ρ (α⁻¹ * β) o) o)) := by
    ext α β; rw [dist_isometry_inv_mul_orbit]
  rw [isHyperbolicTypeFunction_iff, ← heq]
  exact hk

/-- Given a continuous homomorphism $\rho : \Gamma \to \mathrm{Isom}(\mathbb{H}^E)$ and
$o \in \mathbb{H}^E$, $\gamma \mapsto \cosh d(\rho(\gamma)o, o)$ is of hyperbolic type. -/
theorem IsHyperbolicTypeFunction.of_hyperboloid_rep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (hρ : Continuous ρ) (o : HyperboloidSpace E) :
    IsHyperbolicTypeFunction (fun γ ↦ Real.cosh (dist (ρ γ o) o)) :=
  IsHyperbolicTypeFunction.of_hyperboloid_rep_of_continuous_orbit ρ o
    (IsometryEquiv.continuous_iff.mp hρ o)

end IsHyperbolicTypeFunction

/-! ### 2. The space $\mathcal{F}(\Gamma)$ of hyperbolic-type functions -/

/-- The space $\mathcal{F}(\Gamma)$ of functions of hyperbolic type on $\Gamma$, endowed with the
topology of pointwise convergence. -/
@[expose] def HyperbolicTypeFunction (Γ : Type*) [Group Γ] [TopologicalSpace Γ] : Type _ :=
  {F : Γ → ℝ // IsHyperbolicTypeFunction F}

theorem hyperbolicTypeFunction_def (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    HyperbolicTypeFunction Γ = {F : Γ → ℝ // IsHyperbolicTypeFunction F} := rfl

namespace HyperbolicTypeFunction

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- Coercion from `HyperbolicTypeFunction Γ` to `Γ → ℝ`. -/
instance instCoeFun : CoeFun (HyperbolicTypeFunction Γ) (fun _ ↦ Γ → ℝ) := ⟨Subtype.val⟩

/-- Construct an element of `HyperbolicTypeFunction Γ` from a function of hyperbolic type. -/
@[expose] def mk (F : Γ → ℝ) (hF : IsHyperbolicTypeFunction F) : HyperbolicTypeFunction Γ :=
  ⟨F, hF⟩

theorem mk_def (F : Γ → ℝ) (hF : IsHyperbolicTypeFunction F) :
    mk F hF = (⟨F, hF⟩ : HyperbolicTypeFunction Γ) := rfl

@[simp, grind =] theorem coe_mk (F : Γ → ℝ) (hF : IsHyperbolicTypeFunction F) :
    ((mk F hF : HyperbolicTypeFunction Γ) : Γ → ℝ) = F := rfl

@[simp, grind =] theorem mk_apply (F : Γ → ℝ) (hF : IsHyperbolicTypeFunction F) (γ : Γ) :
    mk F hF γ = F γ := rfl

@[ext] theorem ext {F₁ F₂ : HyperbolicTypeFunction Γ} (h : ∀ γ, F₁ γ = F₂ γ) : F₁ = F₂ :=
  Subtype.ext (funext h)

theorem isHyperbolicTypeFunction (F : HyperbolicTypeFunction Γ) :
    IsHyperbolicTypeFunction (F : Γ → ℝ) := F.2

theorem one_le (F : HyperbolicTypeFunction Γ) (γ : Γ) : 1 ≤ F γ :=
  F.isHyperbolicTypeFunction.one_le γ

@[simp, grind =] theorem eval_one (F : HyperbolicTypeFunction Γ) : F 1 = 1 :=
  F.isHyperbolicTypeFunction.eval_one

@[simp, grind =] theorem eval_inv (F : HyperbolicTypeFunction Γ) (γ : Γ) : F γ⁻¹ = F γ :=
  F.isHyperbolicTypeFunction.eval_inv γ

theorem arcosh_mul_le (F : HyperbolicTypeFunction Γ) (α β : Γ) :
    Real.arcosh (F (α * β)) ≤ Real.arcosh (F α) + Real.arcosh (F β) :=
  F.isHyperbolicTypeFunction.arcosh_mul_le α β

theorem continuous (F : HyperbolicTypeFunction Γ) : Continuous (F : Γ → ℝ) :=
  F.isHyperbolicTypeFunction.continuous

/-- The pointwise-convergence topology on `HyperbolicTypeFunction Γ`. -/
instance instTopologicalSpace : TopologicalSpace (HyperbolicTypeFunction Γ) :=
  TopologicalSpace.induced (fun F : HyperbolicTypeFunction Γ ↦ (F : Γ → ℝ)) inferInstance

theorem isInducing_coe : IsInducing (fun F : HyperbolicTypeFunction Γ ↦ (F : Γ → ℝ)) := ⟨rfl⟩

theorem isEmbedding_coe : IsEmbedding (fun F : HyperbolicTypeFunction Γ ↦ (F : Γ → ℝ)) :=
  ⟨isInducing_coe, Subtype.coe_injective⟩

/-- `HyperbolicTypeFunction Γ` is Hausdorff in the pointwise-convergence topology. -/
instance instT2Space : T2Space (HyperbolicTypeFunction Γ) := isEmbedding_coe.t2Space

/-- Convergence in `HyperbolicTypeFunction Γ` is pointwise convergence. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → HyperbolicTypeFunction Γ}
    {L : HyperbolicTypeFunction Γ} :
    Tendsto F l (𝓝 L) ↔ ∀ γ : Γ, Tendsto (fun i ↦ F i γ) l (𝓝 (L γ)) := by
  rw [isInducing_coe.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → HyperbolicTypeFunction Γ} :
    Continuous f ↔ ∀ γ : Γ, Continuous (fun y ↦ f y γ) := by
  simp only [isInducing_coe.continuous_iff, continuous_pi_iff, comp_apply]

theorem continuous_apply (γ : Γ) : Continuous (fun F : HyperbolicTypeFunction Γ ↦ F γ) :=
  continuous_iff.mp continuous_id γ

/-- The constant function $1$ as an element of `HyperbolicTypeFunction Γ`. -/
@[expose] def constOne : HyperbolicTypeFunction Γ :=
  mk (fun _ ↦ 1) IsHyperbolicTypeFunction.const_one

theorem constOne_def : (constOne : HyperbolicTypeFunction Γ) =
    mk (fun _ ↦ 1) IsHyperbolicTypeFunction.const_one := rfl

@[simp, grind =] theorem constOne_apply (γ : Γ) :
    (constOne : HyperbolicTypeFunction Γ) γ = 1 := rfl

/-- `HyperbolicTypeFunction Γ` is inhabited by `constOne`. -/
instance instInhabited : Inhabited (HyperbolicTypeFunction Γ) := ⟨constOne⟩

/-- Orbital hyperbolic-type function $\gamma \mapsto \cosh d(\rho(\gamma)o, o)$ on
`HyperboloidSpace E`. -/
@[expose] noncomputable def ofHyperboloidRep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (hρ : Continuous ρ) (o : HyperboloidSpace E) : HyperbolicTypeFunction Γ :=
  mk (fun γ ↦ Real.cosh (dist (ρ γ o) o)) (IsHyperbolicTypeFunction.of_hyperboloid_rep ρ hρ o)

theorem ofHyperboloidRep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (hρ : Continuous ρ) (o : HyperboloidSpace E) :
    ofHyperboloidRep ρ hρ o = mk (fun γ ↦ Real.cosh (dist (ρ γ o) o))
      (IsHyperbolicTypeFunction.of_hyperboloid_rep ρ hρ o) := rfl

@[simp, grind =] theorem ofHyperboloidRep_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (hρ : Continuous ρ) (o : HyperboloidSpace E) (γ : Γ) :
    ofHyperboloidRep ρ hρ o γ = Real.cosh (dist (ρ γ o) o) := rfl

end HyperbolicTypeFunction

/-! ### 3. Length function $\ell_F$, neutrality, and elementary length -/

section ArcoshLogBounds

theorem log_le_arcosh {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ Real.arcosh u := by
  rw [show Real.arcosh u = Real.log (u + √(u ^ 2 - 1)) by rw [← Real.exp_arcosh hu, Real.log_exp]]
  exact Real.log_le_log (by linarith) (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem arcosh_le_log_add_log_two {u : ℝ} (hu : 1 ≤ u) :
    Real.arcosh u ≤ Real.log u + Real.log 2 := by
  have hsqrt : √(u ^ 2 - 1) ≤ u := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [show Real.arcosh u = Real.log (u + √(u ^ 2 - 1)) by rw [← Real.exp_arcosh hu, Real.log_exp],
    ← Real.log_mul (by linarith) two_ne_zero]
  exact Real.log_le_log (by positivity) (by linarith)

/-- Combined comparison $\log u \le \mathrm{arcosh}(u) \le \log u + \log 2$ for $u \ge 1$. -/
theorem log_le_arcosh_and_arcosh_le_log_add_log_two {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ Real.arcosh u ∧ Real.arcosh u ≤ Real.log u + Real.log 2 :=
  ⟨log_le_arcosh hu, arcosh_le_log_add_log_two hu⟩

end ArcoshLogBounds

namespace HyperbolicTypeFunction

section Length

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

private lemma subadditive_arcosh_pow (F : HyperbolicTypeFunction Γ) (γ : Γ) :
    Subadditive (fun n : ℕ ↦ Real.arcosh (F (γ ^ n))) := fun m n ↦ by
  dsimp only; rw [pow_add]; exact F.arcosh_mul_le (γ ^ m) (γ ^ n)

/-- The stable **length function** $\ell_F(\gamma) = \inf_{n \ge 1} \mathrm{arcosh}(F(\gamma^n))
/ n$. -/
@[expose] noncomputable def length (F : HyperbolicTypeFunction Γ) (γ : Γ) : ℝ :=
  sInf (Set.range fun n : ℕ+ ↦ Real.arcosh (F (γ ^ (n : ℕ))) / (n : ℝ))

theorem length_def (F : HyperbolicTypeFunction Γ) (γ : Γ) : F.length γ =
    sInf (Set.range fun n : ℕ+ ↦ Real.arcosh (F (γ ^ (n : ℕ))) / (n : ℝ)) := rfl

theorem length_nonneg (F : HyperbolicTypeFunction Γ) (γ : Γ) : 0 ≤ F.length γ :=
  Real.sInf_nonneg <| by
    rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.arcosh_nonneg (F.one_le _)) (Nat.cast_nonneg _)

theorem length_le_div (F : HyperbolicTypeFunction Γ) (γ : Γ) {n : ℕ} (hn : 0 < n) :
    F.length γ ≤ Real.arcosh (F (γ ^ n)) / (n : ℝ) := by
  refine csInf_le ⟨0, ?_⟩ ⟨⟨n, hn⟩, rfl⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (Real.arcosh_nonneg (F.one_le _)) (Nat.cast_nonneg _)

/-- Fekete's convergence theorem: $\mathrm{arcosh}(F(\gamma^n)) / n \to \ell_F(\gamma)$. -/
theorem tendsto_arcosh_pow_div_length (F : HyperbolicTypeFunction Γ) (γ : Γ) :
    Tendsto (fun n : ℕ ↦ Real.arcosh (F (γ ^ n)) / (n : ℝ)) atTop (𝓝 (F.length γ)) := by
  have hsub := subadditive_arcosh_pow F γ
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ Real.arcosh (F (γ ^ n)) / (n : ℝ)) := ⟨0,
    by rintro _ ⟨n, rfl⟩; exact div_nonneg (Real.arcosh_nonneg (F.one_le _)) (Nat.cast_nonneg _)⟩
  have htend := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = F.length γ := by
    refine le_antisymm
      (le_csInf ⟨Real.arcosh (F (γ ^ (1 : ℕ))) / ((1 : ℕ+) : ℝ), 1, rfl⟩ ?_) ?_
    · rintro _ ⟨n, rfl⟩; exact hsub.lim_le_div hbdd n.ne_zero
    · refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop 1] with n hn; exact length_le_div F γ hn
  rwa [hlim_eq] at htend

/-- Logarithmic convergence theorem: $\log(F(\gamma^n)) / n \to \ell_F(\gamma)$. -/
theorem tendsto_log_pow_div_length (F : HyperbolicTypeFunction Γ) (γ : Γ) :
    Tendsto (fun n : ℕ ↦ Real.log (F (γ ^ n)) / (n : ℝ)) atTop (𝓝 (F.length γ)) := by
  have h1 := tendsto_arcosh_pow_div_length F γ
  have h0 : Tendsto (fun n : ℕ ↦ Real.arcosh (F (γ ^ n)) / (n : ℝ) - Real.log 2 / (n : ℝ))
      atTop (𝓝 (F.length γ - 0)) :=
    h1.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h0; refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hup := arcosh_le_log_add_log_two (F.one_le (γ ^ n))
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_le_div_of_nonneg_right (log_le_arcosh (F.one_le (γ ^ n))) (Nat.cast_nonneg n)

@[simp, grind =] theorem length_one (F : HyperbolicTypeFunction Γ) : F.length 1 = 0 :=
  le_antisymm (by simpa using F.length_le_div 1 one_pos) (F.length_nonneg 1)

@[simp, grind =] theorem length_inv (F : HyperbolicTypeFunction Γ) (γ : Γ) :
    F.length γ⁻¹ = F.length γ := by simp only [length_def, inv_pow, eval_inv]

@[simp, grind =] theorem length_conj (F : HyperbolicTypeFunction Γ) (α γ : Γ) :
    F.length (α * γ * α⁻¹) = F.length γ := by
  have hle (a x : Γ) : F.length (a * x * a⁻¹) ≤ F.length x := by
    have h2 : Tendsto (fun n : ℕ ↦ Real.arcosh (F (x ^ n)) / (n : ℝ) +
          2 * Real.arcosh (F a) / (n : ℝ)) atTop (𝓝 (F.length x + 0)) :=
      (F.tendsto_arcosh_pow_div_length x).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto (F.tendsto_arcosh_pow_div_length (a * x * a⁻¹)) h2 ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have htri : Real.arcosh (F ((a * x * a⁻¹) ^ n)) ≤
        Real.arcosh (F (x ^ n)) + 2 * Real.arcosh (F a) := by
      rw [conj_pow]; have ha1 := F.arcosh_mul_le (a * x ^ n) a⁻¹
      have ha2 := F.arcosh_mul_le a (x ^ n); rw [F.eval_inv] at ha1; linarith
    rw [← add_div]; exact div_le_div_of_nonneg_right htri (Nat.cast_nonneg n)
  refine le_antisymm (hle α γ) ?_
  have hconj : α⁻¹ * (α * γ * α⁻¹) * (α⁻¹)⁻¹ = γ := by group
  simpa only [hconj] using hle α⁻¹ (α * γ * α⁻¹)

/-- Homogeneity of $\ell_F$ under natural powers: $\ell_F(\gamma^n) = n \cdot \ell_F(\gamma)$. -/
theorem length_pow (F : HyperbolicTypeFunction Γ) (γ : Γ) (n : ℕ) :
    F.length (γ ^ n) = (n : ℝ) * F.length γ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmul : Tendsto (fun k : ℕ ↦ n * k) atTop atTop := Filter.tendsto_atTop_atTop.mpr
      fun b ↦ ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn))⟩
    have heq : (fun k : ℕ ↦ Real.arcosh (F ((γ ^ n) ^ k)) / (k : ℝ)) =ᶠ[atTop]
        (fun k : ℕ ↦ (n : ℝ) * (Real.arcosh (F (γ ^ (n * k))) / ((n * k : ℕ) : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
      rw [← pow_mul, Nat.cast_mul]; field_simp [hn', hk']
    exact tendsto_nhds_unique (F.tendsto_arcosh_pow_div_length (γ ^ n))
      (((F.tendsto_arcosh_pow_div_length γ).comp hmul).const_mul (n : ℝ) |>.congr' heq.symm)

/-- Homogeneity of $\ell_F$ under integer powers:
$\ell_F(\gamma^k) = |k| \cdot \ell_F(\gamma)$. -/
theorem length_zpow (F : HyperbolicTypeFunction Γ) (γ : Γ) (k : ℤ) :
    F.length (γ ^ k) = |(k : ℝ)| * F.length γ := by
  cases k with
  | ofNat n => simp [length_pow]
  | negSucc n =>
    rw [zpow_negSucc, length_inv, length_pow, Int.cast_negSucc, abs_neg,
      abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]

@[simp, grind =] theorem length_constOne (γ : Γ) :
    (constOne : HyperbolicTypeFunction Γ).length γ = 0 :=
  le_antisymm (by simpa using constOne.length_le_div γ one_pos) (constOne.length_nonneg γ)

private lemma length_cosh_dist_orbit {X : Type*} [PseudoMetricSpace X] (φ : Γ →* (X ≃ᵢ X))
    (o : X) (F : HyperbolicTypeFunction Γ) (hF : ∀ γ, F γ = Real.cosh (dist (φ γ o) o))
    (γ : Γ) : F.length γ = Metric.stableTranslationLength (φ γ) := by
  rw [Metric.stableTranslationLength_eq_at o (φ γ), length_def,
    Metric.stableTranslationLengthAt_def]
  have heq (n : ℕ+) : Real.arcosh (F (γ ^ (n : ℕ))) = dist o (((φ γ) ^ (n : ℕ)) o) := by
    rw [hF, map_pow, Real.arcosh_cosh dist_nonneg, dist_comm]
  simp only [heq]

@[simp, grind =] theorem length_ofHyperboloidRep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (hρ : Continuous ρ) (o : HyperboloidSpace E) (γ : Γ) :
    (ofHyperboloidRep ρ hρ o).length γ = Metric.stableTranslationLength (ρ γ) :=
  length_cosh_dist_orbit ρ o (ofHyperboloidRep ρ hρ o) (ofHyperboloidRep_apply ρ hρ o) γ

/-- Conjugation of isometries of $\mathbb{R}$ by positive scaling $x \mapsto t x$ ($t > 0$):
$\mathrm{scaleConj}_t(g)(x) = t \cdot g(x / t)$. -/
@[expose] noncomputable def scaleConj (t : ℝ) (ht : 0 < t) : (ℝ ≃ᵢ ℝ) →* (ℝ ≃ᵢ ℝ) where
  toFun g :=
    { toFun := fun x ↦ t * g (x / t)
      invFun := fun x ↦ t * g.symm (x / t)
      left_inv := fun x ↦ by
        simp only [mul_div_cancel_left₀ _ ht.ne', g.symm_apply_apply, mul_div_cancel₀ _ ht.ne']
      right_inv := fun x ↦ by
        simp only [mul_div_cancel_left₀ _ ht.ne', g.apply_symm_apply, mul_div_cancel₀ _ ht.ne']
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ht, ← Real.dist_eq, g.dist_eq,
          Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne',
          ← Real.dist_eq] }
  map_one' := by
    ext x; exact mul_div_cancel₀ x ht.ne'
  map_mul' g₁ g₂ := by
    ext x
    change t * (g₁ (g₂ (x / t))) = t * g₁ ((t * g₂ (x / t)) / t)
    rw [mul_div_cancel_left₀ _ ht.ne']

@[simp, grind =] theorem scaleConj_apply (t : ℝ) (ht : 0 < t) (g : ℝ ≃ᵢ ℝ) (x : ℝ) :
    scaleConj t ht g x = t * g (x / t) := rfl

/-- Conjugating an isometry of $\mathbb{R}$ by scaling $x \mapsto t x$ ($t > 0$) scales its stable
translation length by $t$. -/
theorem stableTranslationLength_scaleConj (t : ℝ) (ht : 0 < t) (g : ℝ ≃ᵢ ℝ) :
    Metric.stableTranslationLength (scaleConj t ht g) = t * Metric.stableTranslationLength g := by
  have hlim1 : Tendsto (fun n : ℕ ↦ dist (0 : ℝ) ((g ^ n) 0) / (n : ℝ)) atTop
      (𝓝 (Metric.stableTranslationLength g)) := by
    rw [Metric.stableTranslationLength_eq_at (0 : ℝ) g]
    exact Metric.tendsto_dist_pow_div_stableTranslationLengthAt (0 : ℝ) g
  have hlim2 : Tendsto (fun n : ℕ ↦ dist (0 : ℝ) (((scaleConj t ht g) ^ n) 0) / (n : ℝ)) atTop
      (𝓝 (Metric.stableTranslationLength (scaleConj t ht g))) := by
    rw [Metric.stableTranslationLength_eq_at (0 : ℝ) (scaleConj t ht g)]
    exact Metric.tendsto_dist_pow_div_stableTranslationLengthAt (0 : ℝ) (scaleConj t ht g)
  have heq : (fun n : ℕ ↦ dist (0 : ℝ) (((scaleConj t ht g) ^ n) 0) / (n : ℝ)) =
      fun n : ℕ ↦ t * (dist (0 : ℝ) ((g ^ n) 0) / (n : ℝ)) := by
    funext n
    rw [← map_pow (scaleConj t ht) g n, scaleConj_apply, zero_div, Real.dist_eq, Real.dist_eq,
      zero_sub, zero_sub, abs_neg, abs_neg, abs_mul, abs_of_pos ht, mul_div_assoc]
  rw [heq] at hlim2
  exact tendsto_nhds_unique hlim2 (hlim1.const_mul t)

/-- The stable translation length of translation $x \mapsto x + c$ on $\mathbb{R}$ is $|c|$. -/
theorem stableTranslationLength_addRight (c : ℝ) :
    Metric.stableTranslationLength (IsometryEquiv.addRight c) = |c| := by
  have hpow (n : ℕ) (x : ℝ) : ((IsometryEquiv.addRight c) ^ n) x = x + (n : ℝ) * c := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, IsometryEquiv.mul_apply, ih, IsometryEquiv.addRight_apply, Nat.cast_add,
        Nat.cast_one]
      ring
  rw [Metric.stableTranslationLength_eq_at (0 : ℝ), Metric.stableTranslationLengthAt_def]
  have hconst (k : ℕ+) :
      dist (0 : ℝ) (((IsometryEquiv.addRight c) ^ (k : ℕ)) 0) / (k : ℝ) = |c| := by
    rw [hpow, zero_add, Real.dist_eq, zero_sub, abs_neg, abs_mul,
      abs_of_pos (Nat.cast_pos.mpr k.pos),
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.ne_zero)]
  simp only [hconst, Set.range_const, csInf_singleton]

/-- A function $F \in \mathcal{F}(\Gamma)$ is **neutral** if $\ell_F(\gamma) = 0$ for all
$\gamma \in \Gamma$. -/
@[expose] def IsNeutral (F : HyperbolicTypeFunction Γ) : Prop := ∀ γ : Γ, F.length γ = 0

theorem isNeutral_def (F : HyperbolicTypeFunction Γ) :
    F.IsNeutral = (∀ γ : Γ, F.length γ = 0) := rfl

@[simp, grind =] theorem isNeutral_iff (F : HyperbolicTypeFunction Γ) :
    F.IsNeutral ↔ ∀ γ : Γ, F.length γ = 0 := Iff.rfl

theorem constOne_isNeutral : (constOne : HyperbolicTypeFunction Γ).IsNeutral := length_constOne

/-- A function $F \in \mathcal{F}(\Gamma)$ has **elementary length** if its length function is the
stable translation length of an isometric action of $\Gamma$ on $\mathbb{R} \cong \mathbf{H}^1$.
This captures elliptic, parabolic, focal, and both orientation-preserving and orientation-reversing
lineal (dihedral) actions. -/
@[expose] def IsElementaryLength (F : HyperbolicTypeFunction Γ) : Prop :=
  ∃ φ : Γ →* (ℝ ≃ᵢ ℝ), ∀ γ : Γ, F.length γ = Metric.stableTranslationLength (φ γ)

theorem isElementaryLength_def (F : HyperbolicTypeFunction Γ) : F.IsElementaryLength =
    (∃ φ : Γ →* (ℝ ≃ᵢ ℝ), ∀ γ : Γ, F.length γ = Metric.stableTranslationLength (φ γ)) := rfl

@[simp, grind =] theorem isElementaryLength_iff (F : HyperbolicTypeFunction Γ) :
    F.IsElementaryLength ↔
      ∃ φ : Γ →* (ℝ ≃ᵢ ℝ), ∀ γ : Γ, F.length γ = Metric.stableTranslationLength (φ γ) := Iff.rfl

theorem IsNeutral.isElementaryLength {F : HyperbolicTypeFunction Γ} (hF : F.IsNeutral) :
    F.IsElementaryLength :=
  ⟨1, fun γ ↦ by rw [hF γ, MonoidHom.one_apply, Metric.stableTranslationLength_one]⟩

/-- Any function whose length equals $|\Xi|$ for an additive homomorphism
$\Xi : \Gamma \to (\mathbb{R}, +)$ has elementary length, witnessed by the translation action
$\gamma \mapsto (x \mapsto x + \Xi(\gamma))$. -/
theorem IsElementaryLength.of_addHom {F : HyperbolicTypeFunction Γ}
    (h : ∃ Ξ : Γ → ℝ, (∀ α β, Ξ (α * β) = Ξ α + Ξ β) ∧ ∀ γ, F.length γ = |Ξ γ|) :
    F.IsElementaryLength := by
  rcases h with ⟨Ξ, hadd, hΞ⟩
  have h1 : Ξ 1 = 0 := by have := hadd 1 1; rw [mul_one] at this; linarith
  refine ⟨⟨⟨fun γ ↦ IsometryEquiv.addRight (Ξ γ), ?_⟩, ?_⟩, fun γ ↦ ?_⟩
  · ext x; simp [h1]
  · intro α β; ext x; simp [IsometryEquiv.mul_apply, hadd]; ring
  · change F.length γ = Metric.stableTranslationLength (IsometryEquiv.addRight (Ξ γ))
    rw [hΞ γ, stableTranslationLength_addRight]

end Length

/-! ### 4. Comparability ($\asymp$) and homothety ($\sim$) -/

section ComparabilityAndHomothety

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- Two functions $F_1, F_2 \in \mathcal{F}(\Gamma)$ are **comparable** ($F_1 \asymp F_2$) if
$\sup_{\gamma \in \Gamma} |\log F_1(\gamma) - \log F_2(\gamma)| < \infty$. -/
@[expose] def IsComparable (F₁ F₂ : HyperbolicTypeFunction Γ) : Prop :=
  ∃ C : ℝ, ∀ γ : Γ, |Real.log (F₁ γ) - Real.log (F₂ γ)| ≤ C

theorem isComparable_def (F₁ F₂ : HyperbolicTypeFunction Γ) : F₁.IsComparable F₂ =
    (∃ C : ℝ, ∀ γ : Γ, |Real.log (F₁ γ) - Real.log (F₂ γ)| ≤ C) := rfl

@[simp, grind =] theorem isComparable_iff (F₁ F₂ : HyperbolicTypeFunction Γ) :
    F₁.IsComparable F₂ ↔ ∃ C : ℝ, ∀ γ : Γ, |Real.log (F₁ γ) - Real.log (F₂ γ)| ≤ C := Iff.rfl

namespace IsComparable

/-- Comparability is equivalent to uniform boundedness of
$|\mathrm{arcosh}(F_1(\gamma)) - \mathrm{arcosh}(F_2(\gamma))|$. -/
theorem iff_arcosh_bounded (F₁ F₂ : HyperbolicTypeFunction Γ) :
    F₁.IsComparable F₂ ↔ ∃ C : ℝ, ∀ γ : Γ, |Real.arcosh (F₁ γ) - Real.arcosh (F₂ γ)| ≤ C := by
  have hdiff (γ : Γ) :
      |(Real.arcosh (F₁ γ) - Real.log (F₁ γ)) - (Real.arcosh (F₂ γ) - Real.log (F₂ γ))| ≤
        Real.log 2 := by
    have h1 := log_le_arcosh_and_arcosh_le_log_add_log_two (F₁.one_le γ)
    have h2 := log_le_arcosh_and_arcosh_le_log_add_log_two (F₂.one_le γ)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨C, hC⟩; refine ⟨C + Real.log 2, fun γ ↦ ?_⟩
    rw [show Real.arcosh (F₁ γ) - Real.arcosh (F₂ γ) = (Real.log (F₁ γ) - Real.log (F₂ γ)) +
      ((Real.arcosh (F₁ γ) - Real.log (F₁ γ)) - (Real.arcosh (F₂ γ) - Real.log (F₂ γ))) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hC γ) (hdiff γ))
  · rintro ⟨C, hC⟩; refine ⟨C + Real.log 2, fun γ ↦ ?_⟩
    rw [show Real.log (F₁ γ) - Real.log (F₂ γ) = (Real.arcosh (F₁ γ) - Real.arcosh (F₂ γ)) -
      ((Real.arcosh (F₁ γ) - Real.log (F₁ γ)) - (Real.arcosh (F₂ γ) - Real.log (F₂ γ))) by ring]
    exact (abs_sub _ _).trans (add_le_add (hC γ) (hdiff γ))

theorem refl (F : HyperbolicTypeFunction Γ) : F.IsComparable F := ⟨0, fun γ ↦ by simp⟩

theorem symm {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsComparable F₂) : F₂.IsComparable F₁ :=
  let ⟨C, hC⟩ := h; ⟨C, fun γ ↦ by rw [abs_sub_comm]; exact hC γ⟩

theorem trans {F₁ F₂ F₃ : HyperbolicTypeFunction Γ}
    (h₁₂ : F₁.IsComparable F₂) (h₂₃ : F₂.IsComparable F₃) : F₁.IsComparable F₃ := by
  rcases h₁₂ with ⟨C₁, hC₁⟩; rcases h₂₃ with ⟨C₂, hC₂⟩
  exact ⟨C₁ + C₂, fun γ ↦ (abs_sub_le _ (Real.log (F₂ γ)) _).trans (add_le_add (hC₁ γ) (hC₂ γ))⟩

/-- Comparable hyperbolic-type functions have identical length functions. -/
theorem length_eq {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsComparable F₂) :
    F₁.length = F₂.length := by
  rcases h with ⟨C, hC⟩; ext γ
  have hle (A B : HyperbolicTypeFunction Γ)
      (hAB : ∀ g : Γ, |Real.log (A g) - Real.log (B g)| ≤ C) : A.length γ ≤ B.length γ := by
    have hB : Tendsto (fun n : ℕ ↦ Real.log (B (γ ^ n)) / (n : ℝ) + C / (n : ℝ)) atTop
        (𝓝 (B.length γ + 0)) :=
      (B.tendsto_log_pow_div_length γ).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hB; refine le_of_tendsto_of_tendsto (A.tendsto_log_pow_div_length γ) hB ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hbd := (abs_le.mp (hAB (γ ^ n))).2
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  exact le_antisymm (hle F₁ F₂ hC) (hle F₂ F₁ fun g ↦ by rw [abs_sub_comm]; exact hC g)

theorem isNeutral_iff {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsComparable F₂) :
    F₁.IsNeutral ↔ F₂.IsNeutral := by
  simp only [HyperbolicTypeFunction.isNeutral_iff, h.length_eq]

theorem isElementaryLength_iff {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsComparable F₂) :
    F₁.IsElementaryLength ↔ F₂.IsElementaryLength := by
  simp only [HyperbolicTypeFunction.isElementaryLength_iff, h.length_eq]

/-- Changing the basepoint in a hyperboloid isometric representation yields comparable
hyperbolic-type functions. -/
theorem of_hyperboloidRep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Γ →* (HyperboloidSpace E ≃ᵢ HyperboloidSpace E))
    (hρ : Continuous ρ) (o₁ o₂ : HyperboloidSpace E) :
    (ofHyperboloidRep ρ hρ o₁).IsComparable (ofHyperboloidRep ρ hρ o₂) := by
  refine (iff_arcosh_bounded _ _).mpr ⟨2 * dist o₁ o₂, fun γ ↦ ?_⟩
  simp only [ofHyperboloidRep_apply, Real.arcosh_cosh dist_nonneg]
  have h1 : |dist (ρ γ o₁) o₁ - dist (ρ γ o₁) o₂| ≤ dist o₁ o₂ := by
    rw [dist_comm (ρ γ o₁) o₁, dist_comm (ρ γ o₁) o₂]; exact abs_dist_sub_le o₁ o₂ (ρ γ o₁)
  have h2 : |dist (ρ γ o₁) o₂ - dist (ρ γ o₂) o₂| ≤ dist o₁ o₂ :=
    (abs_dist_sub_le (ρ γ o₁) (ρ γ o₂) o₂).trans_eq ((ρ γ).dist_eq o₁ o₂)
  exact (abs_sub_le _ (dist (ρ γ o₁) o₂) _).trans (by linarith)

end IsComparable

/-- Two functions $F_1, F_2 \in \mathcal{F}(\Gamma)$ are **homothetic** ($F_1 \sim F_2$) if there
exist $t > 0$ and $C \in \mathbb{R}$ such that
$|t \log F_1(\gamma) - \log F_2(\gamma)| \le C$ for all $\gamma \in \Gamma$. -/
@[expose] def IsHomothetic (F₁ F₂ : HyperbolicTypeFunction Γ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, ∀ γ : Γ, |t * Real.log (F₁ γ) - Real.log (F₂ γ)| ≤ C

theorem isHomothetic_def (F₁ F₂ : HyperbolicTypeFunction Γ) : F₁.IsHomothetic F₂ =
    (∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, ∀ γ : Γ, |t * Real.log (F₁ γ) - Real.log (F₂ γ)| ≤ C) := rfl

@[simp, grind =] theorem isHomothetic_iff (F₁ F₂ : HyperbolicTypeFunction Γ) :
    F₁.IsHomothetic F₂ ↔
      ∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, ∀ γ : Γ, |t * Real.log (F₁ γ) - Real.log (F₂ γ)| ≤ C := Iff.rfl

namespace IsHomothetic

/-- Homothety is equivalent to the symmetric condition with exponents $0 < t_1, t_2 \le 1$. -/
theorem iff_unit_exponents (F₁ F₂ : HyperbolicTypeFunction Γ) :
    F₁.IsHomothetic F₂ ↔
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ 0 < t₂ ∧ t₂ ≤ 1 ∧
        ∃ C : ℝ, ∀ γ : Γ, |t₁ * Real.log (F₁ γ) - t₂ * Real.log (F₂ γ)| ≤ C := by
  constructor
  · rintro ⟨t, ht, C, hC⟩; let m := max (1 : ℝ) t
    have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_max_left 1 t)
    refine ⟨t / m, 1 / m, div_pos ht hm_pos, (div_le_one hm_pos).mpr (le_max_right 1 t),
      div_pos one_pos hm_pos, (div_le_one hm_pos).mpr (le_max_left 1 t), C / m, fun γ ↦ ?_⟩
    rw [show t / m * Real.log (F₁ γ) - 1 / m * Real.log (F₂ γ) =
      m⁻¹ * (t * Real.log (F₁ γ) - Real.log (F₂ γ)) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hm_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC γ) (inv_pos.mpr hm_pos).le
  · rintro ⟨t₁, t₂, ht₁, -, ht₂, -, C, hC⟩; refine ⟨t₁ / t₂, div_pos ht₁ ht₂, C / t₂, fun γ ↦ ?_⟩
    rw [show t₁ / t₂ * Real.log (F₁ γ) - Real.log (F₂ γ) =
      t₂⁻¹ * (t₁ * Real.log (F₁ γ) - t₂ * Real.log (F₂ γ)) by field_simp [ht₂.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr ht₂), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC γ) (inv_pos.mpr ht₂).le

theorem refl (F : HyperbolicTypeFunction Γ) : F.IsHomothetic F := ⟨1, one_pos, 0, fun γ ↦ by simp⟩

theorem symm {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsHomothetic F₂) :
    F₂.IsHomothetic F₁ := by
  rcases h with ⟨t, ht, C, hC⟩; refine ⟨t⁻¹, inv_pos.mpr ht, C / t, fun γ ↦ ?_⟩
  rw [show t⁻¹ * Real.log (F₂ γ) - Real.log (F₁ γ) =
    -(t⁻¹ * (t * Real.log (F₁ γ) - Real.log (F₂ γ))) by field_simp [ht.ne']; ring,
    abs_neg, abs_mul, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC γ) (inv_pos.mpr ht).le

theorem trans {F₁ F₂ F₃ : HyperbolicTypeFunction Γ}
    (h₁₂ : F₁.IsHomothetic F₂) (h₂₃ : F₂.IsHomothetic F₃) : F₁.IsHomothetic F₃ := by
  rcases h₁₂ with ⟨t₁, ht₁, C₁, hC₁⟩; rcases h₂₃ with ⟨t₂, ht₂, C₂, hC₂⟩
  refine ⟨t₂ * t₁, mul_pos ht₂ ht₁, t₂ * C₁ + C₂, fun γ ↦ ?_⟩
  have hid : t₂ * t₁ * Real.log (F₁ γ) - Real.log (F₃ γ) =
      t₂ * (t₁ * Real.log (F₁ γ) - Real.log (F₂ γ)) +
        (t₂ * Real.log (F₂ γ) - Real.log (F₃ γ)) := by ring
  rw [hid]; refine (abs_add_le _ _).trans (add_le_add ?_ (hC₂ γ))
  rw [abs_mul, abs_of_pos ht₂]; exact mul_le_mul_of_nonneg_left (hC₁ γ) ht₂.le

theorem of_isComparable {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsComparable F₂) :
    F₁.IsHomothetic F₂ :=
  let ⟨C, hC⟩ := h; ⟨1, one_pos, C, fun γ ↦ by simpa using hC γ⟩

/-- If $F_1 \sim F_2$, there exists $t > 0$ such that $\ell_{F_2} = t \ell_{F_1}$. -/
theorem exists_length_smul {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsHomothetic F₂) :
    ∃ t : ℝ, 0 < t ∧ ∀ γ : Γ, F₂.length γ = t * F₁.length γ := by
  rcases h with ⟨t, ht, C, hC⟩; refine ⟨t, ht, fun γ ↦ ?_⟩
  have hsub :=
    ((F₁.tendsto_log_pow_div_length γ).const_mul t).sub (F₂.tendsto_log_pow_div_length γ)
  have hbd : Tendsto (fun n : ℕ ↦ |C| / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle : |t * F₁.length γ - F₂.length γ| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hsub.abs hbd ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show t * (Real.log (F₁ (γ ^ n)) / (n : ℝ)) - Real.log (F₂ (γ ^ n)) / (n : ℝ) =
      (n : ℝ)⁻¹ * (t * Real.log (F₁ (γ ^ n)) - Real.log (F₂ (γ ^ n))) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hnpos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hC (γ ^ n)).trans (le_abs_self C)) (inv_pos.mpr hnpos).le
  linarith [abs_nonpos_iff.mp hle]

theorem isNeutral_iff {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsHomothetic F₂) :
    F₁.IsNeutral ↔ F₂.IsNeutral := by
  rcases h.exists_length_smul with ⟨t, ht, hlen⟩
  simp only [HyperbolicTypeFunction.isNeutral_iff]
  exact ⟨fun h1 γ ↦ by rw [hlen γ, h1 γ, mul_zero],
    fun h2 γ ↦ (mul_eq_zero.mp (by rw [← hlen γ]; exact h2 γ)).resolve_left ht.ne'⟩

theorem isElementaryLength_iff {F₁ F₂ : HyperbolicTypeFunction Γ} (h : F₁.IsHomothetic F₂) :
    F₁.IsElementaryLength ↔ F₂.IsElementaryLength := by
  have himp {A B : HyperbolicTypeFunction Γ} (hAB : A.IsHomothetic B) :
      A.IsElementaryLength → B.IsElementaryLength := by
    rintro ⟨φ, hφ⟩; rcases hAB.exists_length_smul with ⟨t, ht, hlen⟩
    refine ⟨(scaleConj t ht).comp φ, fun γ ↦ ?_⟩
    rw [hlen γ, hφ γ, MonoidHom.comp_apply, stableTranslationLength_scaleConj]
  exact ⟨himp h, himp h.symm⟩

end IsHomothetic

end ComparabilityAndHomothety

section Setoids

/-- The comparability setoid on `HyperbolicTypeFunction Γ`. -/
@[expose] def comparableSetoid (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    Setoid (HyperbolicTypeFunction Γ) where
  r := IsComparable
  iseqv := ⟨IsComparable.refl, IsComparable.symm, IsComparable.trans⟩

theorem comparableSetoid_def (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    (comparableSetoid Γ).r = IsComparable := rfl

@[simp, grind =] theorem comparableSetoid_r {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {F₁ F₂ : HyperbolicTypeFunction Γ} :
    (comparableSetoid Γ).r F₁ F₂ ↔ F₁.IsComparable F₂ := Iff.rfl

/-- The homothety setoid on `HyperbolicTypeFunction Γ`. -/
@[expose] def homotheticSetoid (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    Setoid (HyperbolicTypeFunction Γ) where
  r := IsHomothetic
  iseqv := ⟨IsHomothetic.refl, IsHomothetic.symm, IsHomothetic.trans⟩

theorem homotheticSetoid_def (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    (homotheticSetoid Γ).r = IsHomothetic := rfl

@[simp, grind =] theorem homotheticSetoid_r {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {F₁ F₂ : HyperbolicTypeFunction Γ} :
    (homotheticSetoid Γ).r F₁ F₂ ↔ F₁.IsHomothetic F₂ := Iff.rfl

theorem comparableSetoid_le_homotheticSetoid (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    comparableSetoid Γ ≤ homotheticSetoid Γ := fun _ _ h ↦ IsHomothetic.of_isComparable h

end Setoids

end HyperbolicTypeFunction

/-! ### 5. Comparability space, hyperbolic action variety, and projectivized functions -/

/-- The **hyperbolic comparability space** $\mathcal{C}(\Gamma) = \mathcal{F}(\Gamma)/{\asymp}$
equipped with the quotient topology. -/
@[expose] def HyperbolicComparabilitySpace (Γ : Type*) [Group Γ] [TopologicalSpace Γ] : Type _ :=
  Quotient (HyperbolicTypeFunction.comparableSetoid Γ)

theorem hyperbolicComparabilitySpace_def (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    HyperbolicComparabilitySpace Γ = Quotient (HyperbolicTypeFunction.comparableSetoid Γ) := rfl

namespace HyperbolicComparabilitySpace

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The quotient topology on `HyperbolicComparabilitySpace Γ`. -/
instance instTopologicalSpace : TopologicalSpace (HyperbolicComparabilitySpace Γ) :=
  inferInstanceAs (TopologicalSpace (Quotient (HyperbolicTypeFunction.comparableSetoid Γ)))

/-- Canonical quotient projection $\mathcal{F}(\Gamma) \to \mathcal{C}(\Gamma)$. -/
@[expose] def mk (F : HyperbolicTypeFunction Γ) : HyperbolicComparabilitySpace Γ :=
  Quotient.mk (HyperbolicTypeFunction.comparableSetoid Γ) F

theorem mk_def : (mk : HyperbolicTypeFunction Γ → HyperbolicComparabilitySpace Γ) =
    Quotient.mk (HyperbolicTypeFunction.comparableSetoid Γ) := rfl

theorem mk_surjective : Function.Surjective (mk (Γ := Γ)) := Quotient.mk_surjective

theorem exists_rep (x : HyperbolicComparabilitySpace Γ) : ∃ F, mk F = x := Quotient.exists_rep x

theorem mk_eq_mk_iff {F₁ F₂ : HyperbolicTypeFunction Γ} :
    mk F₁ = mk F₂ ↔ F₁.IsComparable F₂ := Quotient.eq

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (Γ := Γ)) := isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk (Γ := Γ)) := continuous_quotient_mk'

/-- Lift a comparability-invariant map out of `HyperbolicComparabilitySpace Γ`. -/
@[expose] def lift {α : Type*} (f : HyperbolicTypeFunction Γ → α)
    (hf : ∀ F₁ F₂, F₁.IsComparable F₂ → f F₁ = f F₂) : HyperbolicComparabilitySpace Γ → α :=
  Quotient.lift f fun _ _ h ↦ hf _ _ (HyperbolicTypeFunction.comparableSetoid_r.mp h)

theorem lift_def {α : Type*} (f : HyperbolicTypeFunction Γ → α)
    (hf : ∀ F₁ F₂, F₁.IsComparable F₂ → f F₁ = f F₂) : lift f hf = Quotient.lift f
      fun _ _ h ↦ hf _ _ (HyperbolicTypeFunction.comparableSetoid_r.mp h) := rfl

@[simp, grind =] theorem lift_mk {α : Type*} (f : HyperbolicTypeFunction Γ → α)
    (hf : ∀ F₁ F₂, F₁.IsComparable F₂ → f F₁ = f F₂) (F : HyperbolicTypeFunction Γ) :
    lift f hf (mk F) = f F := rfl

theorem continuous_lift {α : Type*} [TopologicalSpace α] {f : HyperbolicTypeFunction Γ → α}
    {hf : ∀ F₁ F₂, F₁.IsComparable F₂ → f F₁ = f F₂} (hc : Continuous f) :
    Continuous (lift f hf) := by
  rw [lift_def]
  exact hc.quotient_lift fun _ _ h ↦ hf _ _ (HyperbolicTypeFunction.comparableSetoid_r.mp h)

@[elab_as_elim] theorem ind {motive : HyperbolicComparabilitySpace Γ → Prop}
    (h : ∀ F, motive (mk F)) (x : HyperbolicComparabilitySpace Γ) : motive x := Quotient.ind h x

/-- `HyperbolicComparabilitySpace Γ` is inhabited by the class of `constOne`. -/
instance instInhabited : Inhabited (HyperbolicComparabilitySpace Γ) :=
  ⟨mk HyperbolicTypeFunction.constOne⟩

end HyperbolicComparabilitySpace

/-- The **hyperbolic action variety** $\mathbf{P}\mathcal{C}(\Gamma) =
\mathcal{F}(\Gamma)/{\sim}$ equipped with the quotient topology. -/
@[expose] def HyperbolicActionVariety (Γ : Type*) [Group Γ] [TopologicalSpace Γ] : Type _ :=
  Quotient (HyperbolicTypeFunction.homotheticSetoid Γ)

theorem hyperbolicActionVariety_def (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    HyperbolicActionVariety Γ = Quotient (HyperbolicTypeFunction.homotheticSetoid Γ) := rfl

namespace HyperbolicActionVariety

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The quotient topology on `HyperbolicActionVariety Γ`. -/
instance instTopologicalSpace : TopologicalSpace (HyperbolicActionVariety Γ) :=
  inferInstanceAs (TopologicalSpace (Quotient (HyperbolicTypeFunction.homotheticSetoid Γ)))

/-- Canonical quotient projection $\mathcal{F}(\Gamma) \to \mathbf{P}\mathcal{C}(\Gamma)$. -/
@[expose] def mk (F : HyperbolicTypeFunction Γ) : HyperbolicActionVariety Γ :=
  Quotient.mk (HyperbolicTypeFunction.homotheticSetoid Γ) F

theorem mk_def : (mk : HyperbolicTypeFunction Γ → HyperbolicActionVariety Γ) =
    Quotient.mk (HyperbolicTypeFunction.homotheticSetoid Γ) := rfl

theorem mk_surjective : Function.Surjective (mk (Γ := Γ)) := Quotient.mk_surjective

theorem exists_rep (x : HyperbolicActionVariety Γ) : ∃ F, mk F = x := Quotient.exists_rep x

theorem mk_eq_mk_iff {F₁ F₂ : HyperbolicTypeFunction Γ} :
    mk F₁ = mk F₂ ↔ F₁.IsHomothetic F₂ := Quotient.eq

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (Γ := Γ)) := isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk (Γ := Γ)) := continuous_quotient_mk'

/-- Lift a homothety-invariant map out of `HyperbolicActionVariety Γ`. -/
@[expose] def lift {α : Type*} (f : HyperbolicTypeFunction Γ → α)
    (hf : ∀ F₁ F₂, F₁.IsHomothetic F₂ → f F₁ = f F₂) : HyperbolicActionVariety Γ → α :=
  Quotient.lift f fun _ _ h ↦ hf _ _ (HyperbolicTypeFunction.homotheticSetoid_r.mp h)

theorem lift_def {α : Type*} (f : HyperbolicTypeFunction Γ → α)
    (hf : ∀ F₁ F₂, F₁.IsHomothetic F₂ → f F₁ = f F₂) : lift f hf = Quotient.lift f
      fun _ _ h ↦ hf _ _ (HyperbolicTypeFunction.homotheticSetoid_r.mp h) := rfl

@[simp, grind =] theorem lift_mk {α : Type*} (f : HyperbolicTypeFunction Γ → α)
    (hf : ∀ F₁ F₂, F₁.IsHomothetic F₂ → f F₁ = f F₂) (F : HyperbolicTypeFunction Γ) :
    lift f hf (mk F) = f F := rfl

theorem continuous_lift {α : Type*} [TopologicalSpace α] {f : HyperbolicTypeFunction Γ → α}
    {hf : ∀ F₁ F₂, F₁.IsHomothetic F₂ → f F₁ = f F₂} (hc : Continuous f) :
    Continuous (lift f hf) := by
  rw [lift_def]
  exact hc.quotient_lift fun _ _ h ↦ hf _ _ (HyperbolicTypeFunction.homotheticSetoid_r.mp h)

@[elab_as_elim] theorem ind {motive : HyperbolicActionVariety Γ → Prop}
    (h : ∀ F, motive (mk F)) (x : HyperbolicActionVariety Γ) : motive x := Quotient.ind h x

/-- `HyperbolicActionVariety Γ` is inhabited by the class of `constOne`. -/
instance instInhabited : Inhabited (HyperbolicActionVariety Γ) :=
  ⟨mk HyperbolicTypeFunction.constOne⟩

end HyperbolicActionVariety

namespace HyperbolicComparabilitySpace

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The canonical projection $\mathcal{C}(\Gamma) \to \mathbf{P}\mathcal{C}(\Gamma)$. -/
@[expose] def toVariety : HyperbolicComparabilitySpace Γ → HyperbolicActionVariety Γ :=
  lift HyperbolicActionVariety.mk fun _ _ h ↦ HyperbolicActionVariety.mk_eq_mk_iff.mpr
    (HyperbolicTypeFunction.IsHomothetic.of_isComparable h)

theorem toVariety_def : (toVariety : HyperbolicComparabilitySpace Γ → HyperbolicActionVariety Γ) =
    lift HyperbolicActionVariety.mk fun _ _ h ↦ HyperbolicActionVariety.mk_eq_mk_iff.mpr
      (HyperbolicTypeFunction.IsHomothetic.of_isComparable h) := rfl

@[simp, grind =] theorem toVariety_mk (F : HyperbolicTypeFunction Γ) :
    toVariety (mk F) = HyperbolicActionVariety.mk F := rfl

theorem continuous_toVariety : Continuous (toVariety (Γ := Γ)) :=
  continuous_lift HyperbolicActionVariety.continuous_mk

theorem isQuotientMap_toVariety : Topology.IsQuotientMap (toVariety (Γ := Γ)) :=
  Topology.IsQuotientMap.of_comp continuous_mk continuous_toVariety
    HyperbolicActionVariety.isQuotientMap_mk

theorem toVariety_surjective : Function.Surjective (toVariety (Γ := Γ)) :=
  isQuotientMap_toVariety.surjective

end HyperbolicComparabilitySpace

namespace HyperbolicActionVariety

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The **non-trivial stratum** $\mathbf{P}\mathcal{C}^*(\Gamma) \subseteq
\mathbf{P}\mathcal{C}(\Gamma)$ of classes distinct from $[1]$. -/
@[expose] def nonTrivialSet : Set (HyperbolicActionVariety Γ) :=
  {x | x ≠ mk HyperbolicTypeFunction.constOne}

theorem nonTrivialSet_def : (nonTrivialSet : Set (HyperbolicActionVariety Γ)) =
    {x | x ≠ mk HyperbolicTypeFunction.constOne} := rfl

@[simp, grind =] theorem mem_nonTrivialSet_iff {x : HyperbolicActionVariety Γ} :
    x ∈ nonTrivialSet ↔ x ≠ mk HyperbolicTypeFunction.constOne := Iff.rfl

theorem mk_mem_nonTrivialSet_iff (F : HyperbolicTypeFunction Γ) :
    mk F ∈ nonTrivialSet ↔ ¬ F.IsHomothetic HyperbolicTypeFunction.constOne := by
  simp [mk_eq_mk_iff]

/-- The **non-neutral stratum** $\mathbf{P}\mathcal{C}_{nn}(\Gamma) \subseteq
\mathbf{P}\mathcal{C}(\Gamma)$ of classes with non-vanishing length function. -/
@[expose] def nonNeutralSet : Set (HyperbolicActionVariety Γ) :=
  {x | lift (fun F ↦ ¬ F.IsNeutral) (fun _ _ h ↦ propext (not_congr h.isNeutral_iff)) x}

theorem nonNeutralSet_def : (nonNeutralSet : Set (HyperbolicActionVariety Γ)) =
    {x | lift (fun F ↦ ¬ F.IsNeutral) (fun _ _ h ↦ propext (not_congr h.isNeutral_iff)) x} := rfl

@[simp, grind =] theorem mk_mem_nonNeutralSet_iff (F : HyperbolicTypeFunction Γ) :
    mk F ∈ nonNeutralSet ↔ ¬ F.IsNeutral := by simp [nonNeutralSet_def]

/-- The **non-elementary-length stratum** $\mathbf{P}\mathcal{C}_{ne}(\Gamma) \subseteq
\mathbf{P}\mathcal{C}(\Gamma)$ of classes whose length function is not elementary. -/
@[expose] def nonElementaryLengthSet : Set (HyperbolicActionVariety Γ) :=
  {x | lift (fun F ↦ ¬ F.IsElementaryLength)
    (fun _ _ h ↦ propext (not_congr h.isElementaryLength_iff)) x}

theorem nonElementaryLengthSet_def : (nonElementaryLengthSet : Set (HyperbolicActionVariety Γ)) =
    {x | lift (fun F ↦ ¬ F.IsElementaryLength)
      (fun _ _ h ↦ propext (not_congr h.isElementaryLength_iff)) x} := rfl

@[simp, grind =] theorem mk_mem_nonElementaryLengthSet_iff (F : HyperbolicTypeFunction Γ) :
    mk F ∈ nonElementaryLengthSet ↔ ¬ F.IsElementaryLength := by simp [nonElementaryLengthSet_def]

theorem nonElementaryLengthSet_subset_nonNeutralSet :
    nonElementaryLengthSet (Γ := Γ) ⊆ nonNeutralSet := by
  intro x hx; induction x using ind with | h F =>
    rw [mk_mem_nonElementaryLengthSet_iff] at hx; rw [mk_mem_nonNeutralSet_iff]
    exact fun hN ↦ hx hN.isElementaryLength

theorem nonNeutralSet_subset_nonTrivialSet : nonNeutralSet (Γ := Γ) ⊆ nonTrivialSet := by
  intro x hx; induction x using ind with | h F =>
    rw [mk_mem_nonNeutralSet_iff] at hx; rw [mk_mem_nonTrivialSet_iff]
    exact fun hhom ↦ hx (hhom.isNeutral_iff.mpr HyperbolicTypeFunction.constOne_isNeutral)

end HyperbolicActionVariety

/-- Positive scalar proportionality setoid on nonnegative functions
$\Gamma \to \mathbb{R}_{\ge 0}$. -/
@[expose] def nonnegFunSetoid (Γ : Type*) : Setoid {f : Γ → ℝ // ∀ γ, 0 ≤ f γ} where
  r f₁ f₂ := ∃ t : ℝ, 0 < t ∧ ∀ γ : Γ, f₂.1 γ = t * f₁.1 γ
  iseqv := by
    refine ⟨fun f ↦ ⟨1, one_pos, fun γ ↦ by simp⟩, ?_, ?_⟩
    · rintro f₁ f₂ ⟨t, ht, h⟩
      exact ⟨t⁻¹, inv_pos.mpr ht, fun γ ↦ by rw [h γ, inv_mul_cancel_left₀ ht.ne']⟩
    · rintro f₁ f₂ f₃ ⟨t₁, ht₁, h₁⟩ ⟨t₂, ht₂, h₂⟩
      exact ⟨t₂ * t₁, mul_pos ht₂ ht₁, fun γ ↦ by rw [h₂ γ, h₁ γ, mul_assoc]⟩

theorem nonnegFunSetoid_def (Γ : Type*) : (nonnegFunSetoid Γ).r =
    fun f₁ f₂ ↦ ∃ t : ℝ, 0 < t ∧ ∀ γ : Γ, f₂.1 γ = t * f₁.1 γ := rfl

@[simp, grind =] theorem nonnegFunSetoid_r {Γ : Type*} {f₁ f₂ : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ}} :
    (nonnegFunSetoid Γ).r f₁ f₂ ↔ ∃ t : ℝ, 0 < t ∧ ∀ γ : Γ, f₂.1 γ = t * f₁.1 γ := Iff.rfl

/-- The space $\mathbf{P}\mathrm{Fun}_{\ge 0}(\Gamma)$ of projectivized nonnegative functions on
$\Gamma$, endowed with the quotient topology from `{f : Γ → ℝ // ∀ γ, 0 ≤ f γ}`. -/
@[expose] def ProjNonnegFun (Γ : Type*) : Type _ := Quotient (nonnegFunSetoid Γ)

theorem projNonnegFun_def (Γ : Type*) : ProjNonnegFun Γ = Quotient (nonnegFunSetoid Γ) := rfl

namespace ProjNonnegFun

variable {Γ : Type*}

/-- The quotient topology on `ProjNonnegFun Γ`. -/
instance instTopologicalSpace : TopologicalSpace (ProjNonnegFun Γ) :=
  inferInstanceAs (TopologicalSpace (Quotient (nonnegFunSetoid Γ)))

/-- Canonical quotient map `{f : Γ → ℝ // ∀ γ, 0 ≤ f γ} → ProjNonnegFun Γ`. -/
@[expose] def mk (f : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ}) : ProjNonnegFun Γ :=
  Quotient.mk (nonnegFunSetoid Γ) f

theorem mk_def : (mk : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ} → ProjNonnegFun Γ) =
    Quotient.mk (nonnegFunSetoid Γ) := rfl

theorem mk_surjective : Function.Surjective (mk (Γ := Γ)) := Quotient.mk_surjective

theorem exists_rep (x : ProjNonnegFun Γ) : ∃ f, mk f = x := Quotient.exists_rep x

theorem mk_eq_mk_iff {f₁ f₂ : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ}} :
    mk f₁ = mk f₂ ↔ ∃ t : ℝ, 0 < t ∧ ∀ γ : Γ, f₂.1 γ = t * f₁.1 γ := Quotient.eq

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (Γ := Γ)) := isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk (Γ := Γ)) := continuous_quotient_mk'

/-- Lift a positive-scale-invariant map out of `ProjNonnegFun Γ`. -/
@[expose] def lift {α : Type*} (φ : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ} → α)
    (hφ : ∀ f₁ f₂, (∃ t : ℝ, 0 < t ∧ ∀ γ, f₂.1 γ = t * f₁.1 γ) → φ f₁ = φ f₂) :
    ProjNonnegFun Γ → α := Quotient.lift φ fun _ _ h ↦ hφ _ _ (nonnegFunSetoid_r.mp h)

theorem lift_def {α : Type*} (φ : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ} → α)
    (hφ : ∀ f₁ f₂, (∃ t : ℝ, 0 < t ∧ ∀ γ, f₂.1 γ = t * f₁.1 γ) → φ f₁ = φ f₂) :
    lift φ hφ = Quotient.lift φ fun _ _ h ↦ hφ _ _ (nonnegFunSetoid_r.mp h) := rfl

@[simp, grind =] theorem lift_mk {α : Type*} (φ : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ} → α)
    (hφ : ∀ f₁ f₂, (∃ t : ℝ, 0 < t ∧ ∀ γ, f₂.1 γ = t * f₁.1 γ) → φ f₁ = φ f₂)
    (f : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ}) : lift φ hφ (mk f) = φ f := rfl

theorem continuous_lift {α : Type*} [TopologicalSpace α] {φ : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ} → α}
    {hφ : ∀ f₁ f₂, (∃ t : ℝ, 0 < t ∧ ∀ γ, f₂.1 γ = t * f₁.1 γ) → φ f₁ = φ f₂}
    (hc : Continuous φ) : Continuous (lift φ hφ) := by
  rw [lift_def]; exact hc.quotient_lift fun _ _ h ↦ hφ _ _ (nonnegFunSetoid_r.mp h)

@[elab_as_elim] theorem ind {motive : ProjNonnegFun Γ → Prop} (h : ∀ f, motive (mk f))
    (x : ProjNonnegFun Γ) : motive x := Quotient.ind h x

/-- The projectivized zero function in `ProjNonnegFun Γ`. -/
@[expose] def zero : ProjNonnegFun Γ := mk ⟨fun _ ↦ 0, fun _ ↦ le_rfl⟩

theorem zero_def : (zero : ProjNonnegFun Γ) = mk ⟨fun _ ↦ 0, fun _ ↦ le_rfl⟩ := rfl

@[simp, grind =] theorem mk_eq_zero_iff {f : {f : Γ → ℝ // ∀ γ, 0 ≤ f γ}} :
    mk f = zero ↔ ∀ γ, f.1 γ = 0 := by
  rw [zero_def, mk_eq_mk_iff]
  constructor
  · rintro ⟨t, ht, h⟩ γ; exact (mul_eq_zero.mp (h γ).symm).resolve_left ht.ne'
  · intro h; exact ⟨1, one_pos, fun γ ↦ by simp [h γ]⟩

/-- `ProjNonnegFun Γ` is inhabited by `zero`. -/
instance instInhabited : Inhabited (ProjNonnegFun Γ) := ⟨zero⟩

end ProjNonnegFun

namespace HyperbolicActionVariety

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The projectivized length map $\mathbf{P}\mathcal{C}(\Gamma) \to
\mathbf{P}\mathrm{Fun}_{\ge 0}(\Gamma)$ sending $[F] \mapsto [\ell_F]$. -/
@[expose] noncomputable def projLength : HyperbolicActionVariety Γ → ProjNonnegFun Γ :=
  lift (fun F ↦ ProjNonnegFun.mk ⟨F.length, F.length_nonneg⟩) fun _ _ h ↦
    ProjNonnegFun.mk_eq_mk_iff.mpr h.exists_length_smul

theorem projLength_def : (projLength : HyperbolicActionVariety Γ → ProjNonnegFun Γ) =
    lift (fun F ↦ ProjNonnegFun.mk ⟨F.length, F.length_nonneg⟩) fun _ _ h ↦
      ProjNonnegFun.mk_eq_mk_iff.mpr h.exists_length_smul := rfl

@[simp, grind =] theorem projLength_mk (F : HyperbolicTypeFunction Γ) :
    projLength (mk F) = ProjNonnegFun.mk ⟨F.length, F.length_nonneg⟩ := rfl

theorem projLength_mk_constOne :
    projLength (mk (HyperbolicTypeFunction.constOne (Γ := Γ))) = ProjNonnegFun.zero := by
  simp

theorem projLength_mk_eq_zero_iff (F : HyperbolicTypeFunction Γ) :
    projLength (mk F) = ProjNonnegFun.zero ↔ F.IsNeutral := by simp

end HyperbolicActionVariety

/-! ### 6. Concrete positive and negative witnesses on `Multiplicative ℤ` -/

namespace HyperbolicTypeFunction

theorem isHyperbolicTypeFunction_realCosh (s : ℝ) :
    IsHyperbolicTypeFunction (fun n : Multiplicative ℤ ↦
      Real.cosh |s * (Multiplicative.toAdd n : ℤ)|) := by
  have hk := PositiveDefinite.isHyperbolicTypeKernel_cosh_dist_real.comp
    (continuous_of_discreteTopology (f := fun n : Multiplicative ℤ ↦
      s * (Multiplicative.toAdd n : ℤ)))
  have heq : (fun α β : Multiplicative ℤ ↦
        Real.cosh |s * (Multiplicative.toAdd α : ℤ) - s * (Multiplicative.toAdd β : ℤ)|) =
      (fun α β : Multiplicative ℤ ↦ Real.cosh |s * (Multiplicative.toAdd (α⁻¹ * β) : ℤ)|) := by
    ext α β; rw [toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg]
    congr 1; rw [abs_sub_comm]; congr 1; ring
  rw [isHyperbolicTypeFunction_iff, ← heq]; exact hk

/-- Concrete hyperbolic-type functions $n \mapsto \cosh |s n|$ on `Multiplicative ℤ`. -/
@[expose] noncomputable def realCoshFun (s : ℝ) : HyperbolicTypeFunction (Multiplicative ℤ) :=
  mk (fun n ↦ Real.cosh |s * (Multiplicative.toAdd n : ℤ)|) (isHyperbolicTypeFunction_realCosh s)

theorem realCoshFun_def (s : ℝ) : realCoshFun s =
    mk (fun n ↦ Real.cosh |s * (Multiplicative.toAdd n : ℤ)|)
      (isHyperbolicTypeFunction_realCosh s) := rfl

@[simp, grind =] theorem realCoshFun_apply (s : ℝ) (n : Multiplicative ℤ) :
    realCoshFun s n = Real.cosh |s * (Multiplicative.toAdd n : ℤ)| := rfl

theorem realCoshFun_length (s : ℝ) (n : Multiplicative ℤ) :
    (realCoshFun s).length n = |s * (Multiplicative.toAdd n : ℤ)| := by
  rw [length_def]
  have hconst (k : ℕ+) : Real.arcosh (realCoshFun s (n ^ (k : ℕ))) / (k : ℝ) =
      |s * (Multiplicative.toAdd n : ℤ)| := by
    rw [realCoshFun_apply, Real.arcosh_cosh (abs_nonneg _), toAdd_pow, nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, show s * ((k : ℝ) * (Multiplicative.toAdd n : ℤ)) =
        (k : ℝ) * (s * (Multiplicative.toAdd n : ℤ)) by ring,
      abs_mul, abs_of_pos (Nat.cast_pos.mpr k.pos),
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.ne_zero)]
  simp only [hconst, Set.range_const, csInf_singleton]

theorem realCoshFun_one_length_one :
    (realCoshFun 1).length (Multiplicative.ofAdd 1) = 1 := by simp [realCoshFun_length]

theorem not_isNeutral_realCoshFun_one : ¬ (realCoshFun 1).IsNeutral := by
  intro h; have h0 := h (Multiplicative.ofAdd 1)
  rw [realCoshFun_one_length_one] at h0; norm_num at h0

theorem not_isComparable_realCoshFun_one_constOne : ¬ (realCoshFun 1).IsComparable constOne :=
  fun h ↦ not_isNeutral_realCoshFun_one (h.isNeutral_iff.mpr constOne_isNeutral)

theorem not_isHomothetic_realCoshFun_one_constOne : ¬ (realCoshFun 1).IsHomothetic constOne :=
  fun h ↦ not_isNeutral_realCoshFun_one (h.isNeutral_iff.mpr constOne_isNeutral)

/-- `realCoshFun 1` and `realCoshFun 2` are homothetic (with scale $t = 2$). -/
theorem isHomothetic_realCoshFun_one_two : (realCoshFun 1).IsHomothetic (realCoshFun 2) := by
  refine ⟨2, zero_lt_two, Real.log 2, fun n ↦ ?_⟩
  simp only [realCoshFun_apply, one_mul]; let x : ℝ := (Multiplicative.toAdd n : ℤ)
  have h2x : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos zero_lt_two]
  have hcosh2 : Real.cosh |2 * x| = 2 * Real.cosh |x| ^ 2 - 1 := by
    rw [h2x, two_mul, Real.cosh_add, ← sq, ← sq]; linarith [Real.cosh_sq_sub_sinh_sq |x|]
  have hc1 : 1 ≤ Real.cosh |x| := Real.one_le_cosh |x|
  have hlo : 2 * Real.log (Real.cosh |x|) ≤ Real.log (Real.cosh |2 * x|) := by
    rw [show 2 * Real.log (Real.cosh |x|) = Real.log (Real.cosh |x| ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by rw [hcosh2]; nlinarith)
  have hhi : Real.log (Real.cosh |2 * x|) ≤ Real.log 2 + 2 * Real.log (Real.cosh |x|) := by
    rw [show Real.log 2 + 2 * Real.log (Real.cosh |x|) = Real.log (2 * Real.cosh |x| ^ 2) by
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; norm_num]
    exact Real.log_le_log (Real.cosh_pos _) (by rw [hcosh2]; linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `realCoshFun 1` and `realCoshFun 2` are not comparable. -/
theorem not_isComparable_realCoshFun_one_two :
    ¬ (realCoshFun 1).IsComparable (realCoshFun 2) := by
  intro h; have heq := congrArg (fun f ↦ f (Multiplicative.ofAdd 1)) h.length_eq
  simp only [realCoshFun_length] at heq; norm_num at heq

theorem realCoshFun_isElementaryLength (s : ℝ) : (realCoshFun s).IsElementaryLength :=
  IsElementaryLength.of_addHom ⟨fun n ↦ s * (Multiplicative.toAdd n : ℤ),
    fun α β ↦ by simp [mul_add], fun n ↦ realCoshFun_length s n⟩

/-! ### 7. Real-line isometric actions and orientation-reversing dihedral witnesses -/

/-- Given an isometric action $\varphi : \Gamma \to \mathrm{Isom}(\mathbb{R})$ with continuous
orbit map $\gamma \mapsto \varphi(\gamma)(o)$, $\gamma \mapsto \cosh d(\varphi(\gamma)(o), o)$ is
of hyperbolic type. -/
theorem isHyperbolicTypeFunction_realLine_orbit {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (φ : Γ →* (ℝ ≃ᵢ ℝ)) (o : ℝ) (ho : Continuous (fun γ ↦ φ γ o)) :
    IsHyperbolicTypeFunction (fun γ ↦ Real.cosh (dist (φ γ o) o)) := by
  have hk := PositiveDefinite.isHyperbolicTypeKernel_cosh_dist_real.comp ho
  have heq : (fun α β : Γ ↦ Real.cosh |φ α o - φ β o|) =
      (fun α β : Γ ↦ Real.cosh (dist (φ (α⁻¹ * β) o) o)) := by
    ext α β; rw [← Real.dist_eq, dist_isometry_inv_mul_orbit]
  rw [isHyperbolicTypeFunction_iff, ← heq]
  exact hk

/-- Orbital hyperbolic-type function $\gamma \mapsto \cosh d(\varphi(\gamma)(o), o)$ attached to
an isometric action $\varphi : \Gamma \to \mathrm{Isom}(\mathbb{R})$ with continuous orbit map at
$o \in \mathbb{R}$. -/
@[expose] noncomputable def ofRealLineRep {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (φ : Γ →* (ℝ ≃ᵢ ℝ)) (o : ℝ) (ho : Continuous (fun γ ↦ φ γ o)) :
    HyperbolicTypeFunction Γ :=
  mk (fun γ ↦ Real.cosh (dist (φ γ o) o)) (isHyperbolicTypeFunction_realLine_orbit φ o ho)

theorem ofRealLineRep_def {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (φ : Γ →* (ℝ ≃ᵢ ℝ)) (o : ℝ) (ho : Continuous (fun γ ↦ φ γ o)) :
    ofRealLineRep φ o ho =
      mk (fun γ ↦ Real.cosh (dist (φ γ o) o)) (isHyperbolicTypeFunction_realLine_orbit φ o ho) :=
  rfl

@[simp, grind =] theorem ofRealLineRep_apply {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (φ : Γ →* (ℝ ≃ᵢ ℝ)) (o : ℝ) (ho : Continuous (fun γ ↦ φ γ o)) (γ : Γ) :
    ofRealLineRep φ o ho γ = Real.cosh (dist (φ γ o) o) := rfl

@[simp, grind =] theorem length_ofRealLineRep {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (φ : Γ →* (ℝ ≃ᵢ ℝ)) (o : ℝ) (ho : Continuous (fun γ ↦ φ γ o)) (γ : Γ) :
    (ofRealLineRep φ o ho).length γ = Metric.stableTranslationLength (φ γ) :=
  length_cosh_dist_orbit φ o (ofRealLineRep φ o ho) (ofRealLineRep_apply φ o ho) γ

/-- Every orbital hyperbolic-type function of an isometric action on $\mathbb{R}$ (including
actions containing orientation-reversing reflections) has elementary length. -/
theorem ofRealLineRep_isElementaryLength {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (φ : Γ →* (ℝ ≃ᵢ ℝ)) (o : ℝ) (ho : Continuous (fun γ ↦ φ γ o)) :
    (ofRealLineRep φ o ho).IsElementaryLength :=
  ⟨φ, length_ofRealLineRep φ o ho⟩

/-- The tautological orbital hyperbolic-type function $g \mapsto \cosh d(g(0), 0)$ on
$\mathrm{Isom}(\mathbb{R})$, whose action contains orientation-reversing reflections and the
infinite dihedral subgroup $D_\infty = \langle x \mapsto x + 1,\; x \mapsto -x \rangle$. -/
@[expose] noncomputable def realIsomCoshFun : HyperbolicTypeFunction (ℝ ≃ᵢ ℝ) :=
  ofRealLineRep (MonoidHom.id (ℝ ≃ᵢ ℝ)) 0 (IsometryEquiv.continuous_iff.mp continuous_id 0)

theorem realIsomCoshFun_def : realIsomCoshFun =
    ofRealLineRep (MonoidHom.id (ℝ ≃ᵢ ℝ)) 0 (IsometryEquiv.continuous_iff.mp continuous_id 0) :=
  rfl

@[simp, grind =] theorem realIsomCoshFun_apply (g : ℝ ≃ᵢ ℝ) :
    realIsomCoshFun g = Real.cosh (dist (g 0) 0) := rfl

@[simp, grind =] theorem realIsomCoshFun_length (g : ℝ ≃ᵢ ℝ) :
    realIsomCoshFun.length g = Metric.stableTranslationLength g :=
  length_ofRealLineRep (MonoidHom.id (ℝ ≃ᵢ ℝ)) 0
    (IsometryEquiv.continuous_iff.mp continuous_id 0) g

theorem realIsomCoshFun_isElementaryLength : realIsomCoshFun.IsElementaryLength :=
  ofRealLineRep_isElementaryLength (MonoidHom.id (ℝ ≃ᵢ ℝ)) 0
    (IsometryEquiv.continuous_iff.mp continuous_id 0)

theorem realIsomCoshFun_length_addRight_one :
    realIsomCoshFun.length (IsometryEquiv.addRight (1 : ℝ)) = 1 := by
  rw [realIsomCoshFun_length, stableTranslationLength_addRight]; norm_num

theorem realIsomCoshFun_length_neg :
    realIsomCoshFun.length (IsometryEquiv.neg ℝ) = 0 := by
  rw [realIsomCoshFun_length]
  have hsq : (IsometryEquiv.neg ℝ) ^ (2 : ℕ) = 1 := by
    ext x; simp [sq, IsometryEquiv.mul_apply]
  have h2 := Metric.stableTranslationLength_pow (IsometryEquiv.neg ℝ) 2
  rw [hsq, Metric.stableTranslationLength_one] at h2
  norm_num at h2
  linarith

theorem not_isNeutral_realIsomCoshFun : ¬ realIsomCoshFun.IsNeutral := by
  intro h; have h0 := h (IsometryEquiv.addRight (1 : ℝ))
  rw [realIsomCoshFun_length_addRight_one] at h0; norm_num at h0

/-- Orientation-reversing lineal separation witness: `realIsomCoshFun` has elementary length, yet
its length function is not of the form $|\Xi|$ for any additive homomorphism
$\Xi : \mathrm{Isom}(\mathbb{R}) \to (\mathbb{R}, +)$ because reflections invert translations
($s a s = a^{-1}$). -/
theorem realIsomCoshFun_not_abs_addHom :
    ¬ ∃ Ξ : (ℝ ≃ᵢ ℝ) → ℝ,
        (∀ α β, Ξ (α * β) = Ξ α + Ξ β) ∧ ∀ g, realIsomCoshFun.length g = |Ξ g| := by
  rintro ⟨Ξ, hadd, hΞ⟩
  let a : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
  let s : ℝ ≃ᵢ ℝ := IsometryEquiv.neg ℝ
  have h1 : Ξ 1 = 0 := by have := hadd 1 1; rw [mul_one] at this; linarith
  have hs2 : s * s = 1 := by ext x; simp [s, IsometryEquiv.mul_apply]
  have hdih : s * a * s * a = 1 := by
    ext x; simp [a, s, IsometryEquiv.mul_apply]
  have hΞs : Ξ s = 0 := by
    have := congrArg Ξ hs2; rw [hadd, h1] at this; linarith
  have hΞa : Ξ a = 0 := by
    have := congrArg Ξ hdih; rw [hadd, hadd, hadd, h1, hΞs] at this; linarith
  have hlen := hΞ a
  rw [realIsomCoshFun_length_addRight_one, hΞa, abs_zero] at hlen
  norm_num at hlen

end HyperbolicTypeFunction

end Group
