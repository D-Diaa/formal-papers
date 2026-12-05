module

public import PaperLib.Dynamics.InfiniteDimensional.CompleteTrajectory
public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Semigroup.ExponentialAttraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Dynamics.Semigroup.SqueezingDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inertial Manifolds, Spectral Gap, and the Hadamard Graph Transform

Finite-dimensional Lipschitz invariant graphs $\mathcal{M}_\Phi = \{(p, \Phi(p)) \mid p \in E\}
\subseteq E \times F$ attracting bounded sets exponentially fast (*inertial manifolds*) reduce $S$
to $S_\Phi$ on $E$, confine bounded complete trajectories and global attractors, and bound
$\overline{\dim}_{\mathrm{B}}(K) \le \dim_{\mathbb{R}} E$. Under a spectral gap, Hadamard's graph
transform contracts $\mathcal{G}_\ell \subseteq C_b(E, F)$ to a unique fixed point $\Phi^*$.

## Main declarations

- `Dynamics.Semigroup.inertialGraph`, `Dynamics.Semigroup.reducedInertialFamily`,
  `Dynamics.Semigroup.IsInertialManifold`, `Dynamics.Semigroup.boundedLipschitzGraphSet`.
- `Dynamics.Semigroup.hadamardGraphTransform`, `Dynamics.Semigroup.hadamardFixedPoint`,
  `Dynamics.Semigroup.existsUnique_asymptotic_phase_hadamardFixedPoint`.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

open Set Filter Topology Bornology Metric
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### Inertial graphs, reduced inertial families, and graph topology -/

section InertialGraphAndReducedSet
variable {E F : Type*}
/-- Inertial graph $\mathcal{M}_\Phi = \{(p, q) \in E \times F \mid q = \Phi(p)\}$ of $\Phi$. -/
def inertialGraph (Φ : E → F) : Set (E × F) := {z : E × F | z.2 = Φ z.1}

lemma inertialGraph_def (Φ : E → F) : inertialGraph Φ = {z : E × F | z.2 = Φ z.1} := rfl

@[simp, grind =] lemma mem_inertialGraph_iff {Φ : E → F} {z : E × F} :
    z ∈ inertialGraph Φ ↔ z.2 = Φ z.1 := Iff.rfl

lemma mk_mem_inertialGraph_self (Φ : E → F) (p : E) : (p, Φ p) ∈ inertialGraph Φ := rfl

/-- Parameterized range characterization $\mathcal{M}_\Phi = \{(p, \Phi(p)) \mid p \in E\}$. -/
theorem inertialGraph_eq_range (Φ : E → F) : inertialGraph Φ = range fun p ↦ (p, Φ p) :=
  Set.ext fun ⟨_, _⟩ ↦ by simp [eq_comm]

@[simp] lemma inertialGraph_inj {Φ₁ Φ₂ : E → F} : inertialGraph Φ₁ = inertialGraph Φ₂ ↔ Φ₁ = Φ₂ :=
  ⟨fun h ↦ funext fun p ↦ mem_inertialGraph_iff.mp (h ▸ rfl : (p, Φ₁ p) ∈ inertialGraph Φ₂),
    fun h ↦ h ▸ rfl⟩

@[simp] lemma inertialGraph_zero [Zero F] : inertialGraph (0 : E → F) = univ ×ˢ ({0} : Set F) :=
  Set.ext fun ⟨_, _⟩ ↦ by simp

/-- The reduced inertial family $S_\Phi(t)(p) = \pi_E(S_t(p, \Phi(p)))$ on $E$. -/
def reducedInertialFamily (S : ℝ → E × F → E × F) (Φ : E → F) (t : ℝ) (p : E) : E :=
  (S t (p, Φ p)).1

lemma reducedInertialFamily_def (S : ℝ → E × F → E × F) (Φ : E → F) :
    reducedInertialFamily S Φ = fun t p ↦ (S t (p, Φ p)).1 := rfl

@[simp, grind =] lemma reducedInertialFamily_apply (S : ℝ → E × F → E × F) (Φ : E → F) (t : ℝ)
    (p : E) : reducedInertialFamily S Φ t p = (S t (p, Φ p)).1 := rfl

/-- Under forward invariance, $S_t(p, \Phi(p)) = (S_\Phi(t)(p), \Phi(S_\Phi(t)(p)))$ ($t \ge 0$). -/
theorem map_graph_mk_eq_of_isForwardInvariant {S : ℝ → E × F → E × F} {Φ : E → F}
    (h_inv : IsForwardInvariant S (inertialGraph Φ)) {t : ℝ} (ht : 0 ≤ t) (p : E) :
    S t (p, Φ p) = (reducedInertialFamily S Φ t p, Φ (reducedInertialFamily S Φ t p)) :=
  Prod.ext rfl (h_inv ht rfl)

private lemma image_graph_mk_reducedInertialFamily {S : ℝ → E × F → E × F} {Φ : E → F}
    (h_inv : IsForwardInvariant S (inertialGraph Φ)) {t : ℝ} (ht : 0 ≤ t) (B : Set E) :
    S t '' ((fun p ↦ (p, Φ p)) '' B) =
      (fun p ↦ (p, Φ p)) '' (reducedInertialFamily S Φ t '' B) := by
  ext z; simp only [mem_image]; constructor <;> rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · exact ⟨_, ⟨p, hp, rfl⟩, (map_graph_mk_eq_of_isForwardInvariant h_inv ht p).symm⟩
  · exact ⟨_, ⟨p, hp, rfl⟩, map_graph_mk_eq_of_isForwardInvariant h_inv ht p⟩
end InertialGraphAndReducedSet

section GraphTopologyAndSemigroup
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
/-- Homeomorphism $\Gamma_\Phi : E \simeq_t \mathcal{M}_\Phi$ for continuous $\Phi : E \to F$. -/
def inertialGraphHomeomorph {Φ : E → F} (hΦ : Continuous Φ) : E ≃ₜ inertialGraph Φ :=
  { toFun := fun p ↦ ⟨(p, Φ p), rfl⟩, invFun := fun z ↦ z.1.1, left_inv := fun _ ↦ rfl
    right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.2.symm)
    continuous_toFun := (continuous_id.prodMk hΦ).subtype_mk fun _ ↦ rfl
    continuous_invFun := continuous_fst.comp continuous_subtype_val }

lemma inertialGraphHomeomorph_def {Φ : E → F} (hΦ : Continuous Φ) : inertialGraphHomeomorph hΦ =
    { toFun := fun p ↦ ⟨(p, Φ p), rfl⟩, invFun := fun z ↦ z.1.1, left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.2.symm)
      continuous_toFun := (continuous_id.prodMk hΦ).subtype_mk fun _ ↦ rfl
      continuous_invFun := continuous_fst.comp continuous_subtype_val } := rfl

@[simp, grind =] lemma coe_inertialGraphHomeomorph_apply {Φ : E → F} (hΦ : Continuous Φ) (p : E) :
    (inertialGraphHomeomorph hΦ p : E × F) = (p, Φ p) := rfl

@[simp, grind =] lemma inertialGraphHomeomorph_symm_apply {Φ : E → F} (hΦ : Continuous Φ)
    (z : inertialGraph Φ) : (inertialGraphHomeomorph hΦ).symm z = z.1.1 := rfl

/-- When $\Phi : E \to F$ is continuous and $F$ is Hausdorff, $\mathcal{M}_\Phi$ is closed. -/
theorem isClosed_inertialGraph [T2Space F] {Φ : E → F} (hΦ : Continuous Φ) :
    IsClosed (inertialGraph Φ) := isClosed_eq continuous_snd (hΦ.comp continuous_fst)

/-- Forward invariance of $\mathcal{M}_\Phi$ for continuous $\Phi$ gives `IsContinuousSemigroup`. -/
theorem isContinuousSemigroup_reducedInertialFamily {S : ℝ → E × F → E × F} {Φ : E → F}
    (hS : IsContinuousSemigroup S) (hΦ : Continuous Φ)
    (h_inv : IsForwardInvariant S (inertialGraph Φ)) :
    IsContinuousSemigroup (reducedInertialFamily S Φ) :=
  ⟨fun p ↦ by simp [hS.map_zero], fun t s ht hs p ↦ by
      rw [reducedInertialFamily_apply, hS.map_add ht hs,
        map_graph_mk_eq_of_isForwardInvariant h_inv hs p]; rfl,
    fun _ ht ↦ continuous_fst.comp ((hS.continuous_map ht).comp (continuous_id.prodMk hΦ))⟩
end GraphTopologyAndSemigroup

section GraphDistortionAndLipschitzSpace
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
private lemma dist_graph_mk_le {Φ : E → F} {L : ℝ}
    (hΦ : ∀ p₁ p₂ : E, dist (Φ p₁) (Φ p₂) ≤ L * dist p₁ p₂) (p₁ p₂ : E) :
    dist (p₁, Φ p₁) (p₂, Φ p₂) ≤ max 1 L * dist p₁ p₂ := by
  rw [Prod.dist_eq]; exact max_le ((one_mul (dist p₁ p₂)).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_left 1 L) dist_nonneg))
    ((hΦ p₁ p₂).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) dist_nonneg))

/-- If $\Phi$ is $L$-Lipschitz, then $p \mapsto (p, \Phi(p))$ is $\max(1, L)$-Lipschitz. -/
theorem lipschitzWith_graph_mk {Φ : E → F} {L : ℝ≥0} (hΦ : LipschitzWith L Φ) :
    LipschitzWith (max 1 L) (fun p ↦ (p, Φ p)) := lipschitzWith_iff_dist_le_mul.mpr fun p₁ p₂ ↦ by
  simpa only [NNReal.coe_max, NNReal.coe_one] using dist_graph_mk_le hΦ.dist_le_mul p₁ p₂

/-- Two-sided bi-Lipschitz distortion bounds on $\mathcal{M}_\Phi$. -/
theorem dist_le_and_dist_graph_mk_le {Φ : E → F} {L : ℝ≥0} (hΦ : LipschitzWith L Φ) (p₁ p₂ : E) :
    dist p₁ p₂ ≤ dist (p₁, Φ p₁) (p₂, Φ p₂) ∧
      dist (p₁, Φ p₁) (p₂, Φ p₂) ≤ max 1 (L : ℝ) * dist p₁ p₂ :=
  ⟨by rw [Prod.dist_eq]; exact le_max_left _ _, dist_graph_mk_le hΦ.dist_le_mul p₁ p₂⟩

private lemma hausdorffESemidist_fst_image_le (U V : Set (E × F)) :
    hausdorffESemidist (Prod.fst '' U) (Prod.fst '' V) ≤ hausdorffESemidist U V := by
  refine hausdorffESemidist_le_iff.mpr ?_; rintro _ ⟨x, hx, rfl⟩
  exact (le_iInf₂ fun y hy ↦ (infEDist_le_edist_of_mem (s := Prod.fst '' V) ⟨y, hy, rfl⟩).trans
    (by rw [Prod.edist_eq]; exact le_max_left _ _)).trans (infEDist_le_hausdorffESemidist hx)

/-- The bounded $\ell$-Lipschitz graph space $\mathcal{G}_\ell \subseteq C_b(E, F)$. -/
def boundedLipschitzGraphSet (ℓ : ℝ≥0) : Set (E →ᵇ F) := {Φ : E →ᵇ F | LipschitzWith ℓ Φ}

lemma boundedLipschitzGraphSet_def (ℓ : ℝ≥0) :
    boundedLipschitzGraphSet (E := E) (F := F) ℓ = {Φ : E →ᵇ F | LipschitzWith ℓ Φ} := rfl

@[simp, grind =] lemma mem_boundedLipschitzGraphSet_iff {ℓ : ℝ≥0} {Φ : E →ᵇ F} :
    Φ ∈ boundedLipschitzGraphSet ℓ ↔ LipschitzWith ℓ Φ := Iff.rfl

/-- Constant maps witness nonemptiness of `Dynamics.Semigroup.boundedLipschitzGraphSet`. -/
instance instNonemptyBoundedLipschitzGraphSet [Nonempty F] (ℓ : ℝ≥0) :
    Nonempty (boundedLipschitzGraphSet (E := E) (F := F) ℓ) :=
  let ⟨q⟩ := ‹Nonempty F›; ⟨⟨BoundedContinuousFunction.const E q,
    lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by
      simp only [BoundedContinuousFunction.const_apply, dist_self]; positivity⟩⟩

/-- The bounded $\ell$-Lipschitz graph space $\mathcal{G}_\ell$ is closed in $C_b(E, F)$. -/
theorem isClosed_boundedLipschitzGraphSet (ℓ : ℝ≥0) :
    IsClosed (boundedLipschitzGraphSet (E := E) (F := F) ℓ) := by
  have h_eq : boundedLipschitzGraphSet (E := E) (F := F) ℓ =
      ⋂ (p₁ : E) (p₂ : E), {Φ : E →ᵇ F | dist (Φ p₁) (Φ p₂) ≤ (ℓ : ℝ) * dist p₁ p₂} := by
    ext Φ; simp only [mem_boundedLipschitzGraphSet_iff, lipschitzWith_iff_dist_le_mul,
      mem_iInter, mem_ofPred_eq]
  refine h_eq ▸ isClosed_iInter fun p₁ ↦ isClosed_iInter fun p₂ ↦ isClosed_le ?_ continuous_const
  exact (BoundedContinuousFunction.lipschitz_eval_const p₁).continuous.dist
    (BoundedContinuousFunction.lipschitz_eval_const p₂).continuous

/-- When $F$ is complete, $\mathcal{G}_\ell \subseteq C_b(E, F)$ is complete. -/
theorem isComplete_boundedLipschitzGraphSet [CompleteSpace F] (ℓ : ℝ≥0) :
    IsComplete (boundedLipschitzGraphSet (E := E) (F := F) ℓ) :=
  (isClosed_boundedLipschitzGraphSet ℓ).isComplete

/-- Completeness instance on the subtype `Dynamics.Semigroup.boundedLipschitzGraphSet`. -/
instance instCompleteSpaceBoundedLipschitzGraphSet [CompleteSpace F] (ℓ : ℝ≥0) :
    CompleteSpace (boundedLipschitzGraphSet (E := E) (F := F) ℓ) :=
  (isClosed_boundedLipschitzGraphSet ℓ).completeSpace_coe
end GraphDistortionAndLipschitzSpace

/-! ### Inertial manifolds, trajectory and attractor confinement, and box dimension -/

section GraphBoxDimension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [PseudoMetricSpace F]
/-- Bounded $K \subseteq \mathcal{M}_\Phi$ over finite-dimensional $E$ satisfy
$\overline{\dim}_{\mathrm{B}}(K) \le \dim_{\mathbb{R}} E$. -/
theorem hasFiniteUpperBoxDim_and_le_finrank_of_subset_inertialGraph {Φ : E → F} {L : ℝ≥0}
    (hΦ : LipschitzWith L Φ) {K : Set (E × F)} (hK_sub : K ⊆ inertialGraph Φ)
    (hK_bdd : IsBounded K) : HasFiniteUpperBoxDim K ∧ realUpperBoxDim K ≤ Module.finrank ℝ E := by
  rcases (LipschitzWith.prod_fst.isBounded_image hK_bdd).subset_closedBall 0 with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1; let d : ℕ := Module.finrank ℝ E
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have htb := (isCompact_closedBall (0 : E) R).totallyBounded
  have hcov : ∀ r, 0 < r → r < 2 * R → ∃ m : ℕ, HasDiamCover r (Prod.fst '' K) m ∧
      (m : ℝ) ≤ (6 * R) ^ d * r ^ (-(d : ℝ)) := fun r hr0 hr2R ↦ by
    refine ⟨diamCoveringNumber r (closedBall (0 : E) R),
      (hasDiamCover_diamCoveringNumber_of_totallyBounded htb hr0).mono_set
        (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))), ?_⟩
    have hm : (diamCoveringNumber r (closedBall (0 : E) R) : ℝ) ≤ (1 + 2 * R / (r / 2)) ^ d := by
      refine (Nat.cast_le.mpr ?_).trans
        (packingNumber_closedBall_le_pow_finrank (0 : E) hR_pos.le (half_pos hr0))
      conv_lhs => rw [show r = 2 * (r / 2) by ring]
      exact diamCoveringNumber_two_mul_le_packingNumber htb (half_pos hr0)
    have hbase : 1 + 2 * R / (r / 2) ≤ 6 * R / r := by
      have h_div : 2 * R / (r / 2) = 4 * R / r := by field_simp [hr0.ne']; ring
      linarith [(one_le_div hr0).mpr hr2R.le,
        show 6 * R / r = 3 * (2 * R / r) by ring, show 4 * R / r = 2 * (2 * R / r) by ring]
    exact hm.trans ((pow_le_pow_left₀ (by positivity) hbase d).trans_eq (by
      rw [div_eq_mul_inv, mul_pow, inv_pow, ← Real.rpow_natCast r d,
        ← Real.rpow_neg hr0.le (d : ℝ)]))
  have hKE_dim := hasFiniteUpperBoxDim_of_hasDiamCover_rpow (pow_pos (by positivity) d)
    (Nat.cast_nonneg d) (by positivity) hcov
  have hlip1 : ∀ p₁ ∈ Prod.fst '' K, ∀ p₂ ∈ Prod.fst '' K,
      dist (p₁, Φ p₁) (p₂, Φ p₂) ≤ max 1 (L : ℝ) * dist p₁ p₂ ^ (1 : ℝ) := fun p₁ _ p₂ _ ↦ by
    simpa [Real.rpow_one] using dist_graph_mk_le hΦ.dist_le_mul p₁ p₂
  have himg_dim := hKE_dim.image_of_dist_le_mul_rpow (by positivity) zero_lt_one hlip1
  have hK_img : K ⊆ (fun p ↦ (p, Φ p)) '' (Prod.fst '' K) :=
    fun z hz ↦ ⟨z.1, ⟨z, hz, rfl⟩, Prod.ext rfl (hK_sub hz).symm⟩
  have himg_le : realUpperBoxDim ((fun p ↦ (p, Φ p)) '' (Prod.fst '' K)) ≤
      realUpperBoxDim (Prod.fst '' K) := by
    simpa using realUpperBoxDim_image_le_of_dist_le_mul_rpow (by positivity) zero_lt_one
      hlip1 hKE_dim
  exact ⟨himg_dim.mono hK_img, (realUpperBoxDim_mono_of_hasFiniteUpperBoxDim hK_img himg_dim).trans
    (himg_le.trans (realUpperBoxDim_le_of_hasDiamCover_rpow (pow_pos (by positivity) d)
      (Nat.cast_nonneg d) (by positivity) hcov))⟩
end GraphBoxDimension

section InertialManifoldDefs
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
/-- A map $\Phi : E \to F$ defines an *inertial manifold* for $S$ when $E$ is finite-dimensional,
$\Phi$ is Lipschitz, and $\mathcal{M}_\Phi$ is forward-invariant and exponentially attracting. -/
def IsInertialManifold (S : ℝ → E × F → E × F) (Φ : E → F) : Prop :=
  FiniteDimensional ℝ E ∧ (∃ L : ℝ≥0, LipschitzWith L Φ) ∧
    IsForwardInvariant S (inertialGraph Φ) ∧ IsExponentiallyAttractingSet S (inertialGraph Φ)

lemma isInertialManifold_def : IsInertialManifold (E := E) (F := F) = fun S Φ ↦
    FiniteDimensional ℝ E ∧ (∃ L : ℝ≥0, LipschitzWith L Φ) ∧
      IsForwardInvariant S (inertialGraph Φ) ∧ IsExponentiallyAttractingSet S (inertialGraph Φ) :=
  rfl

@[simp, grind =] lemma isInertialManifold_iff {S : ℝ → E × F → E × F} {Φ : E → F} :
    IsInertialManifold S Φ ↔ FiniteDimensional ℝ E ∧ (∃ L : ℝ≥0, LipschitzWith L Φ) ∧
      IsForwardInvariant S (inertialGraph Φ) ∧
      IsExponentiallyAttractingSet S (inertialGraph Φ) := Iff.rfl

/-- Explicit real-constant characterization of `Dynamics.Semigroup.IsInertialManifold`. -/
theorem isInertialManifold_iff_real {S : ℝ → E × F → E × F} {Φ : E → F} :
    IsInertialManifold S Φ ↔ FiniteDimensional ℝ E ∧
      (∃ L ≥ (0 : ℝ), ∀ p₁ p₂ : E, dist (Φ p₁) (Φ p₂) ≤ L * dist p₁ p₂) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → S t '' inertialGraph Φ ⊆ inertialGraph Φ) ∧
      (∃ ω > 0, ∀ D : Set (E × F), IsBounded D → ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
        hausdorffESemidist (S t '' D) (inertialGraph Φ) ≤
          ENNReal.ofReal (C * Real.exp (-ω * t))) := by
  rw [isInertialManifold_iff, isForwardInvariant_iff_image_subset, isExponentiallyAttractingSet_iff]
  refine and_congr_right fun _ ↦ and_congr ⟨fun ⟨L, hL⟩ ↦ ⟨(L : ℝ), L.coe_nonneg, hL.dist_le_mul⟩,
      fun ⟨L, hL, hd⟩ ↦ ⟨⟨L, hL⟩, lipschitzWith_iff_dist_le_mul.mpr hd⟩⟩
    (and_congr_right fun _ ↦ by simp only [exponentiallyAttractsAtRate_iff])
namespace IsInertialManifold
variable {S : ℝ → E × F → E × F} {Φ : E → F}
lemma finiteDimensional (h : IsInertialManifold S Φ) : FiniteDimensional ℝ E := h.1

lemma exists_lipschitzWith (h : IsInertialManifold S Φ) : ∃ L : ℝ≥0, LipschitzWith L Φ := h.2.1

lemma continuous (h : IsInertialManifold S Φ) : Continuous Φ := h.2.1.choose_spec.continuous

lemma isForwardInvariant (h : IsInertialManifold S Φ) :
    IsForwardInvariant S (inertialGraph Φ) := h.2.2.1

lemma isExponentiallyAttractingSet (h : IsInertialManifold S Φ) :
    IsExponentiallyAttractingSet S (inertialGraph Φ) := h.2.2.2

/-- Bounded subsets of an inertial manifold have finite upper box-counting dimension. -/
theorem hasFiniteUpperBoxDim_of_subset (hΦ : IsInertialManifold S Φ) {K : Set (E × F)}
    (hK_sub : K ⊆ inertialGraph Φ) (hK_bdd : IsBounded K) : HasFiniteUpperBoxDim K :=
  let := hΦ.finiteDimensional
  (hasFiniteUpperBoxDim_and_le_finrank_of_subset_inertialGraph
    hΦ.exists_lipschitzWith.choose_spec hK_sub hK_bdd).1

/-- Bounded $K \subseteq \mathcal{M}_\Phi$ satisfy $\overline{\dim}_{\mathrm{B}}(K) \le
\dim_{\mathbb{R}} E$. -/
theorem realUpperBoxDim_le_finrank_of_subset (hΦ : IsInertialManifold S Φ) {K : Set (E × F)}
    (hK_sub : K ⊆ inertialGraph Φ) (hK_bdd : IsBounded K) :
    realUpperBoxDim K ≤ Module.finrank ℝ E := let := hΦ.finiteDimensional
  (hasFiniteUpperBoxDim_and_le_finrank_of_subset_inertialGraph
    hΦ.exists_lipschitzWith.choose_spec hK_sub hK_bdd).2
end IsInertialManifold
end InertialManifoldDefs

section InertialManifoldConfinement
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F]
  {S : ℝ → E × F → E × F} {Φ : E → F}
namespace IsInertialManifold
/-- The graph $\mathcal{M}_\Phi$ of an inertial manifold is closed in $E \times F$. -/
lemma isClosed_inertialGraph (h : IsInertialManifold S Φ) : IsClosed (inertialGraph Φ) :=
  Dynamics.Semigroup.isClosed_inertialGraph h.continuous

/-- Bounded complete trajectories of $S$ have range contained in $\mathcal{M}_\Phi$. -/
theorem range_subset_of_isCompleteTrajectory (hΦ : IsInertialManifold S Φ) {γ : ℝ → E × F}
    (hγ : IsCompleteTrajectory S γ) (hbdd : IsBounded (range γ)) :
    range γ ⊆ inertialGraph Φ := hγ.range_subset_of_uniformlyAttracts hΦ.isClosed_inertialGraph
  (hΦ.isExponentiallyAttractingSet.uniformlyAttracts hbdd)

/-- Bounded complete trajectories of $S$ project to bounded complete trajectories of $S_\Phi$. -/
theorem reduced_isCompleteTrajectory_and_isBounded (hΦ : IsInertialManifold S Φ) {γ : ℝ → E × F}
    (hγ : IsCompleteTrajectory S γ) (hbdd : IsBounded (range γ)) :
    IsCompleteTrajectory (reducedInertialFamily S Φ) (Prod.fst ∘ γ) ∧
      IsBounded (range (Prod.fst ∘ γ)) :=
  ⟨fun s _ ht ↦ by
      have hγs : γ s = ((γ s).1, Φ (γ s).1) :=
        Prod.ext rfl (hΦ.range_subset_of_isCompleteTrajectory hγ hbdd ⟨s, rfl⟩)
      dsimp only [Function.comp_def]; rw [hγ s ht, reducedInertialFamily_apply, ← hγs],
    Set.range_comp Prod.fst γ ▸ LipschitzWith.prod_fst.isBounded_image hbdd⟩

/-- Every global attractor $A$ of $S$ is confined to $\mathcal{M}_\Phi$. -/
theorem subset_inertialGraph_of_isGlobalAttractor (hΦ : IsInertialManifold S Φ) {A : Set (E × F)}
    (hA : IsGlobalAttractor S A) : A ⊆ inertialGraph Φ :=
  subset_of_isStrictlyInvariant_of_uniformlyAttracts hA.isStrictlyInvariant
    hΦ.isClosed_inertialGraph (hΦ.isExponentiallyAttractingSet.uniformlyAttracts hA.isBounded)

/-- Every compact global attractor $A$ of $S$ equals $\{(p, \Phi(p)) \mid p \in \pi_E(A)\}$. -/
theorem eq_image_graph_of_isCompactGlobalAttractor (hΦ : IsInertialManifold S Φ) {A : Set (E × F)}
    (hA : IsCompactGlobalAttractor S A) : A = (fun p ↦ (p, Φ p)) '' (Prod.fst '' A) := by
  have hsub := hΦ.subset_inertialGraph_of_isGlobalAttractor hA.isGlobalAttractor
  ext ⟨p, q⟩; simp only [mem_image, Prod.mk.injEq]
  exact ⟨fun hz ↦ ⟨p, ⟨(p, q), hz, rfl⟩, rfl, (hsub hz).symm⟩, by
    rintro ⟨_, ⟨⟨p', q'⟩, hz, rfl⟩, rfl, rfl⟩
    exact (Prod.ext rfl (hsub hz) : (p', q') = (p', Φ p')) ▸ hz⟩

/-- Compact global attractors $A$ of $S$ project to compact global attractors of $S_\Phi$. -/
theorem isCompactGlobalAttractor_fst_image (hΦ : IsInertialManifold S Φ) {A : Set (E × F)}
    (hA : IsCompactGlobalAttractor S A) :
    IsCompactGlobalAttractor (reducedInertialFamily S Φ) (Prod.fst '' A) := by
  have hA_eq := hΦ.eq_image_graph_of_isCompactGlobalAttractor hA
  rcases hΦ.exists_lipschitzWith with ⟨L, hL⟩
  refine ⟨hA.isCompact.image continuous_fst, isStrictlyInvariant_iff.mpr fun t ht ↦ ?_,
    fun B hB ↦ ?_⟩
  · have himg : Prod.fst '' (S t '' A) = reducedInertialFamily S Φ t '' (Prod.fst '' A) := by
      conv_lhs => rw [hA_eq]
      rw [image_graph_mk_reducedInertialFamily hΦ.isForwardInvariant ht]; ext p; simp
    rw [← himg, isStrictlyInvariant_iff.mp hA.isStrictlyInvariant ht]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (uniformlyAttracts_iff.mp
        (hA.uniformlyAttracts ((lipschitzWith_graph_mk hL).isBounded_image hB)))
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have himg : reducedInertialFamily S Φ t '' B =
        Prod.fst '' (S t '' ((fun p ↦ (p, Φ p)) '' B)) := by
      rw [image_graph_mk_reducedInertialFamily hΦ.isForwardInvariant ht]; ext p; simp
    exact himg ▸ hausdorffESemidist_fst_image_le _ A
end IsInertialManifold
end InertialManifoldConfinement

/-! ### Hadamard graph transform, normal contraction, and asymptotic completeness -/

section SplitMapDefs
private lemma inv_mul_lt_one_of_lt {a b : ℝ} (ha : 0 < a) (h : b < a) : a⁻¹ * b < 1 :=
  lt_of_mul_lt_mul_right
    ((show a⁻¹ * b * a = b by field_simp [ha.ne']).trans_lt (by linarith : b < 1 * a)) ha.le
variable {E F : Type*}
/-- Split map $G(p, q) = (A_1 p + N_1(p, q), A_2 q + N_2(p, q))$ on $E \times F$. -/
def splitNonlinearMap [Add E] [Add F] (A₁ : E → E) (A₂ : F → F) (N₁ : E × F → E) (N₂ : E × F → F)
    (z : E × F) : E × F := (A₁ z.1 + N₁ z, A₂ z.2 + N₂ z)

lemma splitNonlinearMap_def [Add E] [Add F] (A₁ : E → E) (A₂ : F → F) (N₁ : E × F → E)
    (N₂ : E × F → F) : splitNonlinearMap A₁ A₂ N₁ N₂ = fun z ↦ (A₁ z.1 + N₁ z, A₂ z.2 + N₂ z) := rfl

@[simp, grind =] lemma splitNonlinearMap_apply [Add E] [Add F] (A₁ : E → E) (A₂ : F → F)
    (N₁ : E × F → E) (N₂ : E × F → F) (z : E × F) :
    splitNonlinearMap A₁ A₂ N₁ N₂ z = (A₁ z.1 + N₁ z, A₂ z.2 + N₂ z) := rfl

/-- Low-mode graph map $f_\Phi(p) = A_1 p + N_1(p, \Phi(p))$ on $E$. -/
def lowModeGraphMap [Add E] (A₁ : E → E) (N₁ : E × F → E) (Φ : E → F) (p : E) : E :=
  A₁ p + N₁ (p, Φ p)

lemma lowModeGraphMap_def [Add E] (A₁ : E → E) (N₁ : E × F → E) (Φ : E → F) :
    lowModeGraphMap A₁ N₁ Φ = fun p ↦ A₁ p + N₁ (p, Φ p) := rfl

@[simp, grind =] lemma lowModeGraphMap_apply [Add E] (A₁ : E → E) (N₁ : E × F → E) (Φ : E → F)
    (p : E) : lowModeGraphMap A₁ N₁ Φ p = A₁ p + N₁ (p, Φ p) := rfl

private lemma iterate_splitNonlinearMap_inertialGraph_eq [Add E] [Add F] {A₁ : E → E} {A₂ : F → F}
    {N₁ : E × F → E} {N₂ : E × F → F} {Φ : E → F}
    (hinv : splitNonlinearMap A₁ A₂ N₁ N₂ '' inertialGraph Φ ⊆ inertialGraph Φ) (p : E) (n : ℕ) :
    (splitNonlinearMap A₁ A₂ N₁ N₂)^[n] (p, Φ p) =
      ((lowModeGraphMap A₁ N₁ Φ)^[n] p, Φ ((lowModeGraphMap A₁ N₁ Φ)^[n] p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact Prod.ext rfl (hinv ⟨_, rfl, rfl⟩)

/-- Backward low-mode inverse $\psi_\Phi = f_\Phi^{-1} : E \to E$ via `Function.invFun`. -/
noncomputable def lowModeGraphInv [Nonempty E] [Add E] (A₁ : E → E) (N₁ : E × F → E) (Φ : E → F) :
    E → E := Function.invFun (lowModeGraphMap A₁ N₁ Φ)

lemma lowModeGraphInv_def [Nonempty E] [Add E] (A₁ : E → E) (N₁ : E × F → E) (Φ : E → F) :
    lowModeGraphInv A₁ N₁ Φ = Function.invFun (lowModeGraphMap A₁ N₁ Φ) := rfl

/-- Asymptotic phase $p^* = \lim_{k \to \infty} \psi_\Phi^k(\pi_E(G^k(z_0)))$ in $E$. -/
noncomputable def hadamardAsymptoticPhase [TopologicalSpace E] [Nonempty E] [Add E] [Add F]
    (A₁ : E → E) (A₂ : F → F) (N₁ : E × F → E) (N₂ : E × F → F) (Φ : E → F) (z₀ : E × F) : E :=
  limUnder atTop fun k : ℕ ↦
    (lowModeGraphInv A₁ N₁ Φ)^[k] ((splitNonlinearMap A₁ A₂ N₁ N₂)^[k] z₀).1

lemma hadamardAsymptoticPhase_def [TopologicalSpace E] [Nonempty E] [Add E] [Add F] (A₁ : E → E)
    (A₂ : F → F) (N₁ : E × F → E) (N₂ : E × F → F) (Φ : E → F) :
    hadamardAsymptoticPhase A₁ A₂ N₁ N₂ Φ = fun z₀ ↦ limUnder atTop fun k : ℕ ↦
      (lowModeGraphInv A₁ N₁ Φ)^[k] ((splitNonlinearMap A₁ A₂ N₁ N₂)^[k] z₀).1 := rfl
end SplitMapDefs

section NormedLowModeHelpers
private lemma dist_mk_fst_apply {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    (Φ : E → F) (z : E × F) : dist z (z.1, Φ z.1) = ‖z.2 - Φ z.1‖ := by
  rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]

private lemma norm_highMode_sub_le {Z F : Type*} [PseudoMetricSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A₂ : F →L[ℝ] F} {N₂ : Z → F} {β : ℝ} {L₂ : ℝ≥0}
    (hA₂ : ‖A₂‖ ≤ β) (hN₂ : LipschitzWith L₂ N₂) (q₁ q₂ : F) (z₁ z₂ : Z) :
    ‖(A₂ q₁ + N₂ z₁) - (A₂ q₂ + N₂ z₂)‖ ≤ β * ‖q₁ - q₂‖ + (L₂ : ℝ) * dist z₁ z₂ := by
  have hsplit : (A₂ q₁ + N₂ z₁) - (A₂ q₂ + N₂ z₂) = A₂ (q₁ - q₂) + (N₂ z₁ - N₂ z₂) := by
    rw [map_sub]; abel
  have h1 := (A₂.le_opNorm (q₁ - q₂)).trans (mul_le_mul_of_nonneg_right hA₂ (norm_nonneg _))
  have h2 : ‖N₂ z₁ - N₂ z₂‖ ≤ (L₂ : ℝ) * dist z₁ z₂ := dist_eq_norm (N₂ z₁) _ ▸ hN₂.dist_le_mul _ _
  exact hsplit ▸ (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma graph_pair_diff_bounds {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {ℓ : ℝ≥0} {Φ₁ Φ₂ : E →ᵇ F} (hΦ₁ : LipschitzWith ℓ Φ₁) (p₁ p₂ : E) :
    ‖Φ₁ p₁ - Φ₂ p₂‖ ≤ ‖Φ₁ - Φ₂‖ + (ℓ : ℝ) * ‖p₁ - p₂‖ ∧
      dist (p₁, Φ₁ p₁) (p₂, Φ₂ p₂) ≤ ‖Φ₁ - Φ₂‖ + max 1 (ℓ : ℝ) * ‖p₁ - p₂‖ := by
  have hΦ : ‖Φ₁ p₁ - Φ₂ p₂‖ ≤ ‖Φ₁ - Φ₂‖ + (ℓ : ℝ) * ‖p₁ - p₂‖ := by
    have hd : Φ₁ p₁ - Φ₂ p₂ = (Φ₁ p₁ - Φ₁ p₂) + (Φ₁ p₂ - Φ₂ p₂) := by abel
    have hnorm := norm_add_le (Φ₁ p₁ - Φ₁ p₂) (Φ₁ p₂ - Φ₂ p₂); rw [← hd] at hnorm
    have h1 : ‖Φ₁ p₁ - Φ₁ p₂‖ ≤ (ℓ : ℝ) * ‖p₁ - p₂‖ := by
      simpa only [dist_eq_norm] using hΦ₁.dist_le_mul p₁ p₂
    have h2 : ‖Φ₁ p₂ - Φ₂ p₂‖ ≤ ‖Φ₁ - Φ₂‖ := (Φ₁ - Φ₂).norm_coe_le_norm p₂; linarith
  refine ⟨hΦ, ?_⟩; rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (ℓ : ℝ)) (norm_nonneg (p₁ - p₂))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (ℓ : ℝ)) (norm_nonneg (p₁ - p₂))
  exact max_le (by linarith [norm_nonneg (Φ₁ - Φ₂)]) (by linarith)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma mul_norm_le_apply_aut {A₁ : E ≃L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA₁ : ‖(A₁.symm : E →L[ℝ] E)‖ ≤ α⁻¹) (v : E) : α * ‖v‖ ≤ ‖A₁ v‖ :=
  (mul_le_mul_of_nonneg_left ((show ‖v‖ = ‖A₁.symm (A₁ v)‖ by simp).trans_le
    (((A₁.symm : E →L[ℝ] E).le_opNorm (A₁ v)).trans
      (mul_le_mul_of_nonneg_right hA₁ (norm_nonneg _)))) hα.le).trans_eq
    (mul_inv_cancel_left₀ hα.ne' _)

private lemma mul_norm_sub_le_norm_lowModeGraphMap_sub [PseudoMetricSpace F] {A₁ : E ≃L[ℝ] E}
    {N₁ : E × F → E} {α : ℝ} {L₁ ℓ : ℝ≥0} (hα : 0 < α) (hA₁ : ‖(A₁.symm : E →L[ℝ] E)‖ ≤ α⁻¹)
    (hN₁ : LipschitzWith L₁ N₁) {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) (p₁ p₂ : E) :
    (α - (L₁ : ℝ) * max 1 (ℓ : ℝ)) * ‖p₁ - p₂‖ ≤
      ‖lowModeGraphMap A₁ N₁ Φ p₁ - lowModeGraphMap A₁ N₁ Φ p₂‖ := by
  have hA_eq : A₁ (p₁ - p₂) = (lowModeGraphMap A₁ N₁ Φ p₁ - lowModeGraphMap A₁ N₁ Φ p₂) -
      (N₁ (p₁, Φ p₁) - N₁ (p₂, Φ p₂)) := by simp only [lowModeGraphMap_apply, map_sub]; abel
  have hN_le : ‖N₁ (p₁, Φ p₁) - N₁ (p₂, Φ p₂)‖ ≤ (L₁ : ℝ) * max 1 (ℓ : ℝ) * ‖p₁ - p₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, mul_assoc]; exact (hN₁.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_graph_mk_le hΦ.dist_le_mul p₁ p₂) L₁.coe_nonneg)
  linarith [(mul_norm_le_apply_aut hα hA₁ (p₁ - p₂)).trans
    (hA_eq ▸ (norm_sub_le _ _).trans (add_le_add_right hN_le _))]

private lemma continuous_lowModeGraphMap [PseudoMetricSpace F] {A₁ : E ≃L[ℝ] E} {N₁ : E × F → E}
    {L₁ ℓ : ℝ≥0} (hN₁ : LipschitzWith L₁ N₁) {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) :
    Continuous (lowModeGraphMap A₁ N₁ Φ) :=
  A₁.continuous.add (hN₁.continuous.comp (continuous_id.prodMk hΦ.continuous))
end NormedLowModeHelpers

section NormalContraction
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniform normal geometric contraction** along any forward-invariant $\ell$-Lipschitz graph
$\mathcal{M}_\Phi$: $\|q_n - \Phi(p_n)\| \le (\beta + L_2 + \ell L_1)^n \|q_0 - \Phi(p_0)\|$. -/
theorem norm_snd_iterate_splitNonlinearMap_sub_le {A₁ : E → E} {A₂ : F →L[ℝ] F}
    {N₁ : E × F → E} {N₂ : E × F → F} {β : ℝ} {L₁ L₂ ℓ : ℝ≥0} (hA₂ : ‖A₂‖ ≤ β)
    (hN₁ : LipschitzWith L₁ N₁) (hN₂ : LipschitzWith L₂ N₂) {Φ : E → F} (hΦ : LipschitzWith ℓ Φ)
    (hinv : splitNonlinearMap A₁ A₂ N₁ N₂ '' inertialGraph Φ ⊆ inertialGraph Φ) (z₀ : E × F)
    (n : ℕ) : ‖((splitNonlinearMap A₁ A₂ N₁ N₂)^[n] z₀).2 -
        Φ ((splitNonlinearMap A₁ A₂ N₁ N₂)^[n] z₀).1‖ ≤
      (β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ)) ^ n * ‖z₀.2 - Φ z₀.1‖ := by
  have hβ0 : 0 ≤ β := (norm_nonneg A₂).trans hA₂; let G := splitNonlinearMap A₁ A₂ N₁ N₂
  have hstep (z : E × F) :
      ‖(G z).2 - Φ (G z).1‖ ≤ (β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ)) * ‖z.2 - Φ z.1‖ := by
    have hmem : (G (z.1, Φ z.1)).2 = Φ (G (z.1, Φ z.1)).1 := hinv ⟨(z.1, Φ z.1), rfl, rfl⟩
    have hq : ‖(G z).2 - (G (z.1, Φ z.1)).2‖ ≤ (β + (L₂ : ℝ)) * ‖z.2 - Φ z.1‖ := by
      simpa only [G, splitNonlinearMap_apply, dist_mk_fst_apply, add_mul] using
        norm_highMode_sub_le hA₂ hN₂ z.2 (Φ z.1) z (z.1, Φ z.1)
    have hp_diff : dist (G z).1 (G (z.1, Φ z.1)).1 = dist (N₁ z) (N₁ (z.1, Φ z.1)) := by
      simp only [G, splitNonlinearMap_apply, dist_eq_norm]; congr 1; abel
    have hp : ‖Φ (G z).1 - Φ (G (z.1, Φ z.1)).1‖ ≤ (ℓ : ℝ) * (L₁ : ℝ) * ‖z.2 - Φ z.1‖ := by
      rw [← dist_eq_norm, mul_assoc]; exact (hΦ.dist_le_mul _ _).trans (hp_diff ▸
        mul_le_mul_of_nonneg_left (dist_mk_fst_apply Φ z ▸ hN₁.dist_le_mul _ _) ℓ.2)
    have hdecomp : (G z).2 - Φ (G z).1 =
        ((G z).2 - (G (z.1, Φ z.1)).2) - (Φ (G z).1 - Φ (G (z.1, Φ z.1)).1) := by rw [hmem]; abel
    exact hdecomp ▸ (norm_sub_le _ _).trans (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']; exact (hstep (G^[n] z₀)).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (mul_assoc _ _ _).symm)
end NormalContraction

section LowModeInversion
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [PseudoMetricSpace F] {A₁ : E ≃L[ℝ] E} {N₁ : E × F → E} {α : ℝ} {L₁ ℓ : ℝ≥0}
  (hα : 0 < α) (hA₁ : ‖(A₁.symm : E →L[ℝ] E)‖ ≤ α⁻¹)
  (hN₁ : LipschitzWith L₁ N₁) (hgap₁ : (L₁ : ℝ) * max 1 (ℓ : ℝ) < α)
include hα hA₁ hN₁ hgap₁
/-- Bijectivity of $f_\Phi : E \to E$ under $L_1 \max(1, \ell) < \alpha$. -/
theorem bijective_lowModeGraphMap {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) :
    Function.Bijective (lowModeGraphMap A₁ N₁ Φ) := by
  refine ⟨fun p₁ p₂ heq ↦ ?_, fun y ↦ ?_⟩
  · have hle := mul_norm_sub_le_norm_lowModeGraphMap_sub hα hA₁ hN₁ hΦ p₁ p₂
    rw [heq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (sub_pos.mpr hgap₁)))
  · let K : ℝ≥0 := ⟨α⁻¹ * ((L₁ : ℝ) * max 1 (ℓ : ℝ)), by positivity⟩
    let H : E → E := fun p ↦ A₁.symm (y - N₁ (p, Φ p))
    have hH : ContractingWith K H := ⟨Subtype.mk_lt_mk.mpr (inv_mul_lt_one_of_lt hα hgap₁),
      lipschitzWith_iff_dist_le_mul.mpr fun p₁ p₂ ↦ by
        dsimp only [H, K]; rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_left]
        refine ((A₁.symm : E →L[ℝ] E).le_opNorm _).trans ((mul_le_mul hA₁ ?_ (norm_nonneg _)
          (inv_nonneg.mpr hα.le)).trans_eq (mul_assoc _ _ _).symm)
        rw [← dist_eq_norm, dist_comm, ← dist_eq_norm, mul_assoc]; exact (hN₁.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (dist_graph_mk_le hΦ.dist_le_mul p₁ p₂) L₁.coe_nonneg)⟩
    let p : E := hH.fixedPoint H
    have hfp : A₁.symm (y - N₁ (p, Φ p)) = p := hH.fixedPoint_isFixedPt
    have hy : y - N₁ (p, Φ p) = A₁ p := by simpa using congr_arg A₁ hfp
    exact ⟨p, by rw [lowModeGraphMap_apply, ← hy, sub_add_cancel]⟩

/-- Right-inverse identity $f_\Phi(\psi_\Phi(y)) = y$ under $L_1 \max(1, \ell) < \alpha$. -/
theorem lowModeGraphMap_lowModeGraphInv {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) :
    Function.RightInverse (lowModeGraphInv A₁ N₁ Φ) (lowModeGraphMap A₁ N₁ Φ) :=
  Function.rightInverse_invFun (bijective_lowModeGraphMap hα hA₁ hN₁ hgap₁ hΦ).2

/-- Left-inverse identity $\psi_\Phi(f_\Phi(p)) = p$ under $L_1 \max(1, \ell) < \alpha$. -/
theorem lowModeGraphInv_lowModeGraphMap {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) :
    Function.LeftInverse (lowModeGraphInv A₁ N₁ Φ) (lowModeGraphMap A₁ N₁ Φ) :=
  Function.leftInverse_invFun (bijective_lowModeGraphMap hα hA₁ hN₁ hgap₁ hΦ).1

/-- Norm Lipschitz bound for $\psi_\Phi$ with constant $(\alpha - L_1 \max(1, \ell))^{-1}$. -/
theorem norm_lowModeGraphInv_sub_le_of_mem {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) (y₁ y₂ : E) :
    ‖lowModeGraphInv A₁ N₁ Φ y₁ - lowModeGraphInv A₁ N₁ Φ y₂‖ ≤
      (α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹ * ‖y₁ - y₂‖ := by
  have hpos : 0 < α - (L₁ : ℝ) * max 1 (ℓ : ℝ) := sub_pos.mpr hgap₁
  have hle := mul_norm_sub_le_norm_lowModeGraphMap_sub hα hA₁ hN₁ hΦ
    (lowModeGraphInv A₁ N₁ Φ y₁) (lowModeGraphInv A₁ N₁ Φ y₂)
  rw [lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hΦ y₁,
    lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hΦ y₂] at hle
  exact (inv_mul_cancel_left₀ hpos.ne' _).symm.trans_le
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le))

/-- `LipschitzWith` packaging of $\psi_\Phi$ with constant $(\alpha - L_1 \max(1, \ell))^{-1}$. -/
theorem lipschitzWith_lowModeGraphInv {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) :
    LipschitzWith ⟨(α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹,
      inv_nonneg.mpr (sub_pos.mpr hgap₁).le⟩ (lowModeGraphInv A₁ N₁ Φ) :=
  lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦
    dist_eq_norm (lowModeGraphInv A₁ N₁ Φ y₁) _ ▸ dist_eq_norm y₁ y₂ ▸
      norm_lowModeGraphInv_sub_le_of_mem hα hA₁ hN₁ hgap₁ hΦ y₁ y₂

private lemma dist_iterate_lowModeGraphInv_le {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) (m : ℕ)
    (a b : E) : dist ((lowModeGraphInv A₁ N₁ Φ)^[m] a) ((lowModeGraphInv A₁ N₁ Φ)^[m] b) ≤
      ((α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹) ^ m * dist a b :=
  (NNReal.coe_pow ⟨(α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹, inv_nonneg.mpr (sub_pos.mpr hgap₁).le⟩ m) ▸
    ((lipschitzWith_lowModeGraphInv hα hA₁ hN₁ hgap₁ hΦ).iterate m).dist_le_mul a b
end LowModeInversion

section LowModeGraphLipschitzInPhi
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] {A₁ : E ≃L[ℝ] E} {N₁ : E × F → E} {α : ℝ} {L₁ ℓ : ℝ≥0}
/-- Lipschitz dependence of $\psi_\Phi(y)$ on $\Phi \in \mathcal{G}_\ell$ in supremum norm. -/
theorem norm_lowModeGraphInv_sub_lowModeGraphInv_le (hα : 0 < α)
    (hA₁ : ‖(A₁.symm : E →L[ℝ] E)‖ ≤ α⁻¹) (hN₁ : LipschitzWith L₁ N₁)
    (hgap₁ : (L₁ : ℝ) * max 1 (ℓ : ℝ) < α) {Φ₁ Φ₂ : E →ᵇ F}
    (hΦ₁ : Φ₁ ∈ boundedLipschitzGraphSet ℓ) (hΦ₂ : Φ₂ ∈ boundedLipschitzGraphSet ℓ) (y : E) :
    ‖lowModeGraphInv A₁ N₁ Φ₁ y - lowModeGraphInv A₁ N₁ Φ₂ y‖ ≤
      (L₁ : ℝ) / (α - (L₁ : ℝ) * max 1 (ℓ : ℝ)) * ‖Φ₁ - Φ₂‖ := by
  let p₁ : E := lowModeGraphInv A₁ N₁ Φ₁ y; let p₂ : E := lowModeGraphInv A₁ N₁ Φ₂ y
  have hf₁ : A₁ p₁ + N₁ (p₁, Φ₁ p₁) = y := lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hΦ₁ y
  have hf₂ : A₁ p₂ + N₁ (p₂, Φ₂ p₂) = y := lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hΦ₂ y
  have hA_eq : A₁ (p₁ - p₂) = N₁ (p₂, Φ₂ p₂) - N₁ (p₁, Φ₁ p₁) := by
    calc A₁ (p₁ - p₂) = (A₁ p₁ + N₁ (p₁, Φ₁ p₁)) - (A₁ p₂ + N₁ (p₂, Φ₂ p₂)) +
          (N₁ (p₂, Φ₂ p₂) - N₁ (p₁, Φ₁ p₁)) := by rw [map_sub]; abel
      _ = N₁ (p₂, Φ₂ p₂) - N₁ (p₁, Φ₁ p₁) := by rw [hf₁, hf₂, sub_self, zero_add]
  have hdist : dist (p₂, Φ₂ p₂) (p₁, Φ₁ p₁) ≤ ‖Φ₁ - Φ₂‖ + max 1 (ℓ : ℝ) * ‖p₁ - p₂‖ :=
    dist_comm (p₂, Φ₂ p₂) (p₁, Φ₁ p₁) ▸ (graph_pair_diff_bounds hΦ₁ p₁ p₂).2
  have hα_le : α * ‖p₁ - p₂‖ ≤ (L₁ : ℝ) * (‖Φ₁ - Φ₂‖ + max 1 (ℓ : ℝ) * ‖p₁ - p₂‖) :=
    (mul_norm_le_apply_aut hα hA₁ (p₁ - p₂)).trans <|
      (show ‖A₁ (p₁ - p₂)‖ = dist (N₁ (p₂, Φ₂ p₂)) (N₁ (p₁, Φ₁ p₁)) by
        rw [hA_eq, dist_eq_norm]).trans_le
        ((hN₁.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist L₁.coe_nonneg))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hgap₁), mul_comm]; linarith
end LowModeGraphLipschitzInPhi

section HadamardContractionAndTracking
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A₁ : E ≃L[ℝ] E} {A₂ : F →L[ℝ] F} {N₁ : E × F → E} {N₂ : E × F → F} {α β M₂ : ℝ} {L₁ L₂ ℓ : ℝ≥0}
lemma norm_hadamardTransformAux_le (hA₂ : ‖A₂‖ ≤ β) (hN₂_bdd : ∀ z : E × F, ‖N₂ z‖ ≤ M₂)
    (Φ : E →ᵇ F) (y : E) : ‖A₂ (Φ (lowModeGraphInv A₁ N₁ Φ y)) +
      N₂ (lowModeGraphInv A₁ N₁ Φ y, Φ (lowModeGraphInv A₁ N₁ Φ y))‖ ≤ β * ‖Φ‖ + M₂ :=
  (norm_add_le _ _).trans (add_le_add ((A₂.le_opNorm _).trans
    (mul_le_mul hA₂ (Φ.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg A₂).trans hA₂)))
    (hN₂_bdd _))
variable [CompleteSpace E] (hα : 0 < α) (hA₁ : ‖(A₁.symm : E →L[ℝ] E)‖ ≤ α⁻¹) (hA₂ : ‖A₂‖ ≤ β)
  (hN₁ : LipschitzWith L₁ N₁) (hN₂ : LipschitzWith L₂ N₂) (hN₂_bdd : ∀ z : E × F, ‖N₂ z‖ ≤ M₂)
  (hgap₁ : (L₁ : ℝ) * max 1 (ℓ : ℝ) < α)
  (hgap₂ : β * (ℓ : ℝ) + (L₂ : ℝ) * max 1 (ℓ : ℝ) ≤ (ℓ : ℝ) * (α - (L₁ : ℝ) * max 1 (ℓ : ℝ)))
include hα hA₁ hA₂ hN₁ hN₂ hgap₁ hgap₂ in
lemma lipschitzWith_hadamardTransformAux {Φ : E → F} (hΦ : LipschitzWith ℓ Φ) :
    LipschitzWith ℓ (fun y ↦ A₂ (Φ (lowModeGraphInv A₁ N₁ Φ y)) +
      N₂ (lowModeGraphInv A₁ N₁ Φ y, Φ (lowModeGraphInv A₁ N₁ Φ y))) := by
  have hβ0 : 0 ≤ β := (norm_nonneg A₂).trans hA₂
  have hpos : 0 < α - (L₁ : ℝ) * max 1 (ℓ : ℝ) := sub_pos.mpr hgap₁
  refine lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
  let p₁ : E := lowModeGraphInv A₁ N₁ Φ y₁; let p₂ : E := lowModeGraphInv A₁ N₁ Φ y₂
  have hp_sub : ‖(A₂ (Φ p₁) + N₂ (p₁, Φ p₁)) - (A₂ (Φ p₂) + N₂ (p₂, Φ p₂))‖ ≤
      (β * (ℓ : ℝ) + (L₂ : ℝ) * max 1 (ℓ : ℝ)) * ‖p₁ - p₂‖ := by
    refine (norm_highMode_sub_le hA₂ hN₂ (Φ p₁) (Φ p₂) (p₁, Φ p₁) (p₂, Φ p₂)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using hΦ.dist_le_mul p₁ p₂) hβ0
    have h2 : (L₂ : ℝ) * dist (p₁, Φ p₁) (p₂, Φ p₂) ≤ (L₂ : ℝ) * (max 1 (ℓ : ℝ) * ‖p₁ - p₂‖) :=
      mul_le_mul_of_nonneg_left (dist_eq_norm p₁ p₂ ▸ dist_graph_mk_le hΦ.dist_le_mul p₁ p₂) L₂.2
    linarith
  have hdiv_le : (β * (ℓ : ℝ) + (L₂ : ℝ) * max 1 (ℓ : ℝ)) *
      (α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹ ≤ (ℓ : ℝ) := by rwa [← div_eq_mul_inv, div_le_iff₀ hpos]
  exact hp_sub.trans (((mul_le_mul_of_nonneg_left
    (norm_lowModeGraphInv_sub_le_of_mem hα hA₁ hN₁ hgap₁ hΦ y₁ y₂) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)))

/-- Bundled Hadamard graph transform $\mathcal{T} : \mathcal{G}_\ell \to \mathcal{G}_\ell$. -/
noncomputable def hadamardGraphTransform (Φ : boundedLipschitzGraphSet (E := E) (F := F) ℓ) :
    boundedLipschitzGraphSet (E := E) (F := F) ℓ :=
  let hlip := lipschitzWith_hadamardTransformAux hα hA₁ hA₂ hN₁ hN₂ hgap₁ hgap₂ Φ.2
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hlip.continuous (β * ‖Φ.1‖ + M₂)
    (norm_hadamardTransformAux_le hA₂ hN₂_bdd Φ.1), hlip⟩

lemma hadamardGraphTransform_def (Φ : boundedLipschitzGraphSet (E := E) (F := F) ℓ) :
    (hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ Φ : E →ᵇ F) =
      BoundedContinuousFunction.ofNormedAddCommGroup _
        (lipschitzWith_hadamardTransformAux hα hA₁ hA₂ hN₁ hN₂ hgap₁ hgap₂ Φ.2).continuous
        (β * ‖Φ.1‖ + M₂) (norm_hadamardTransformAux_le hA₂ hN₂_bdd Φ.1) := rfl

@[simp, grind =] lemma hadamardGraphTransform_apply
    (Φ : boundedLipschitzGraphSet (E := E) (F := F) ℓ) (y : E) :
    (hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ Φ : E →ᵇ F) y =
      A₂ (Φ.1 (lowModeGraphInv A₁ N₁ Φ.1 y)) +
        N₂ (lowModeGraphInv A₁ N₁ Φ.1 y, Φ.1 (lowModeGraphInv A₁ N₁ Φ.1 y)) := rfl

/-- **Contraction of the Hadamard graph transform**: under $\kappa = \beta + L_2 + \ell L_1 < 1$,
$\mathcal{T} : \mathcal{G}_\ell \to \mathcal{G}_\ell$ is a $\kappa$-contraction. -/
theorem contractingWith_hadamardGraphTransform (hκ : β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ) < 1) :
    ContractingWith (⟨β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ), by
        have := (norm_nonneg A₂).trans hA₂; positivity⟩ : ℝ≥0)
      (hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂) := by
  have hβ0 : 0 ≤ β := (norm_nonneg A₂).trans hA₂
  have hpos : 0 < α - (L₁ : ℝ) * max 1 (ℓ : ℝ) := sub_pos.mpr hgap₁
  let T := hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂
  refine ⟨Subtype.mk_lt_mk.mpr hκ, lipschitzWith_iff_dist_le_mul.mpr fun Φ₁ Φ₂ ↦ ?_⟩
  change dist (T Φ₁ : E →ᵇ F) (T Φ₂ : E →ᵇ F) ≤ (β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ)) * dist Φ₁.1 Φ₂.1
  rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
  intro y; rw [sub_apply, hadamardGraphTransform_apply, hadamardGraphTransform_apply]
  let p₁ : E := lowModeGraphInv A₁ N₁ Φ₁.1 y; let p₂ : E := lowModeGraphInv A₁ N₁ Φ₂.1 y
  rcases graph_pair_diff_bounds Φ₁.2 p₁ p₂ with ⟨hΦ_diff, hprod_dist⟩
  have hhigh := norm_highMode_sub_le hA₂ hN₂ (Φ₁.1 p₁) (Φ₂.1 p₂) (p₁, Φ₁.1 p₁) (p₂, Φ₂.1 p₂)
  have hterm_le : (β * (ℓ : ℝ) + (L₂ : ℝ) * max 1 (ℓ : ℝ)) * ‖p₁ - p₂‖ ≤
      (ℓ : ℝ) * (L₁ : ℝ) * ‖Φ₁.1 - Φ₂.1‖ :=
    (mul_le_mul hgap₂ (norm_lowModeGraphInv_sub_lowModeGraphInv_le hα hA₁ hN₁ hgap₁ Φ₁.2 Φ₂.2 y)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hpos.ne'])
  linarith [mul_le_mul_of_nonneg_left hΦ_diff hβ0,
    mul_le_mul_of_nonneg_left hprod_dist L₂.coe_nonneg]

variable [CompleteSpace F] (hκ : β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ) < 1)
/-- The unique fixed point $\Phi^* \in \mathcal{G}_\ell \subseteq C_b(E, F)$ of $\mathcal{T}$. -/
noncomputable def hadamardFixedPoint : E →ᵇ F :=
  ((contractingWith_hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ).fixedPoint
    (hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂)).1

lemma hadamardFixedPoint_def : hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ =
    ((contractingWith_hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ).fixedPoint
      (hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂)).1 := rfl

lemma hadamardFixedPoint_mem :
    hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ ∈ boundedLipschitzGraphSet ℓ :=
  ((contractingWith_hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ).fixedPoint
    (hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂)).2

lemma lipschitzWith_hadamardFixedPoint :
    LipschitzWith ℓ (hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) :=
  hadamardFixedPoint_mem hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ

/-- **Graph-invariance characterization**: $\Phi \in \mathcal{G}_\ell$ satisfies
$G(\mathcal{M}_\Phi) \subseteq \mathcal{M}_\Phi$ if and only if $\Phi = \Phi^*$. -/
theorem image_inertialGraph_subset_iff_eq_hadamardFixedPoint {Φ : E →ᵇ F}
    (hΦ : Φ ∈ boundedLipschitzGraphSet ℓ) : splitNonlinearMap A₁ A₂ N₁ N₂ '' inertialGraph Φ ⊆
      inertialGraph Φ ↔ Φ = hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ := by
  have hcontr := contractingWith_hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  have hinv_iff : splitNonlinearMap A₁ A₂ N₁ N₂ '' inertialGraph Φ ⊆ inertialGraph Φ ↔
      hadamardGraphTransform hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ ⟨Φ, hΦ⟩ = ⟨Φ, hΦ⟩ :=
    ⟨fun hsub ↦ Subtype.ext <| BoundedContinuousFunction.ext fun y ↦ by
      rw [hadamardGraphTransform_apply]; let p : E := lowModeGraphInv A₁ N₁ Φ y
      have hmem : A₂ (Φ p) + N₂ (p, Φ p) = Φ (lowModeGraphMap A₁ N₁ Φ p) :=
        hsub ⟨(p, Φ p), rfl, rfl⟩
      rwa [lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hΦ y] at hmem, fun hfp ↦ by
      rintro _ ⟨⟨p, q⟩, hq, rfl⟩; change q = Φ p at hq; subst hq
      have hy := DFunLike.congr_fun (congr_arg Subtype.val hfp) (lowModeGraphMap A₁ N₁ Φ p)
      rwa [hadamardGraphTransform_apply, lowModeGraphInv_lowModeGraphMap hα hA₁ hN₁ hgap₁ hΦ p]
        at hy⟩
  rw [hinv_iff]; exact ⟨fun hfp ↦ congr_arg Subtype.val (hcontr.fixedPoint_unique hfp),
    fun heq ↦ by subst heq; exact hcontr.fixedPoint_isFixedPt⟩

private lemma image_inertialGraph_hadamardFixedPoint_subset : splitNonlinearMap A₁ A₂ N₁ N₂ ''
    inertialGraph (hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) ⊆
    inertialGraph (hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) :=
  (image_inertialGraph_subset_iff_eq_hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
    (hadamardFixedPoint_mem hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ)).mpr rfl

/-- **Strict invariance** $G(\mathcal{M}_{\Phi^*}) = \mathcal{M}_{\Phi^*}$ of the Hadamard graph. -/
theorem image_inertialGraph_hadamardFixedPoint : splitNonlinearMap A₁ A₂ N₁ N₂ ''
      inertialGraph (hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) =
      inertialGraph (hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) := by
  let ΦStar := hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  have hsub := image_inertialGraph_hadamardFixedPoint_subset
    hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  have hlip := lipschitzWith_hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  refine Subset.antisymm hsub fun ⟨y, q⟩ hq ↦ ?_; change q = ΦStar y at hq; subst hq
  let p : E := lowModeGraphInv A₁ N₁ ΦStar y
  have hfst : (splitNonlinearMap A₁ A₂ N₁ N₂ (p, ΦStar p)).1 = y :=
    lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hlip y
  exact ⟨(p, ΦStar p), rfl, Prod.ext hfst
    (by rw [mem_inertialGraph_iff.mp (hsub ⟨(p, ΦStar p), rfl, rfl⟩), hfst])⟩

/-- **Uniform normal geometric contraction** toward $\mathcal{M}_{\Phi^*}$ along $G^n(z_0)$. -/
theorem norm_snd_iterate_sub_hadamardFixedPoint_le (z₀ : E × F) (n : ℕ) :
    let G := splitNonlinearMap A₁ A₂ N₁ N₂
    let ΦStar := hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
    ‖(G^[n] z₀).2 - ΦStar (G^[n] z₀).1‖ ≤
      (β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ)) ^ n * ‖z₀.2 - ΦStar z₀.1‖ :=
  norm_snd_iterate_splitNonlinearMap_sub_le hA₂ hN₁ hN₂
    (lipschitzWith_hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ)
    (image_inertialGraph_hadamardFixedPoint_subset hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) z₀ n

/-- **Asymptotic phase tracking specification** for `Dynamics.Semigroup.hadamardAsymptoticPhase`:
under $\kappa < \alpha - L_1 m_\ell$ with $\theta = (\alpha - L_1 m_\ell)^{-1}$, $p^*$ satisfies
$\lim_{n \to \infty} \theta^n \|p_n^* - p_n\| = 0$, graph membership, and explicit low-mode and
high-mode geometric tracking bounds for all $n \in \mathbb{N}$. -/
theorem hadamardAsymptoticPhase_spec
    (hgap₃ : β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ) < α - (L₁ : ℝ) * max 1 (ℓ : ℝ)) (z₀ : E × F) :
    let G := splitNonlinearMap A₁ A₂ N₁ N₂
    let ΦStar := hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
    let pStar := hadamardAsymptoticPhase A₁ A₂ N₁ N₂ ΦStar z₀
    let θ := (α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹; let κ := β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ)
    Tendsto (fun n : ℕ ↦ θ ^ n * ‖(G^[n] (pStar, ΦStar pStar)).1 - (G^[n] z₀).1‖) atTop (𝓝 0) ∧
    ∀ n : ℕ, G^[n] (pStar, ΦStar pStar) ∈ inertialGraph ΦStar ∧
      ‖(G^[n] (pStar, ΦStar pStar)).1 - (G^[n] z₀).1‖ ≤
        θ * (L₁ : ℝ) / (1 - θ * κ) * κ ^ n * ‖z₀.2 - ΦStar z₀.1‖ ∧
      ‖(G^[n] (pStar, ΦStar pStar)).2 - (G^[n] z₀).2‖ ≤
        (1 + (ℓ : ℝ) * θ * (L₁ : ℝ) / (1 - θ * κ)) * κ ^ n * ‖z₀.2 - ΦStar z₀.1‖ := by
  intro G ΦStar pStar θ κ; have hβ0 : 0 ≤ β := (norm_nonneg A₂).trans hA₂
  have hpos : 0 < α - (L₁ : ℝ) * max 1 (ℓ : ℝ) := sub_pos.mpr hgap₁
  have hθ_pos : 0 < θ := inv_pos.mpr hpos
  have hθκ_lt : θ * κ < 1 := inv_mul_lt_one_of_lt hpos hgap₃
  have hlip : LipschitzWith ℓ ΦStar :=
    lipschitzWith_hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  have hinv : G '' inertialGraph ΦStar ⊆ inertialGraph ΦStar :=
    image_inertialGraph_hadamardFixedPoint_subset hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  let f := lowModeGraphMap A₁ N₁ ΦStar; let ψ := lowModeGraphInv A₁ N₁ ΦStar
  let v : ℕ → ℕ → E := fun m j ↦ ψ^[j] (G^[m + j] z₀).1
  have hfG (z : E × F) : dist (f z.1) (G z).1 ≤ (L₁ : ℝ) * ‖z.2 - ΦStar z.1‖ := by
    have hd : dist (f z.1) (G z).1 = dist (N₁ (z.1, ΦStar z.1)) (N₁ z) := by
      simp only [G, f, splitNonlinearMap_apply, lowModeGraphMap_apply, dist_eq_norm]; congr 1; abel
    rw [hd, dist_comm]; exact dist_mk_fst_apply ΦStar z ▸ hN₁.dist_le_mul _ _
  have hv_step (m j : ℕ) : dist (v m j) (v m (j + 1)) ≤
      (θ * (L₁ : ℝ) * κ ^ m * ‖z₀.2 - ΦStar z₀.1‖) * (θ * κ) ^ j := by
    have hψf : ψ^[j + 1] (f (G^[m + j] z₀).1) = v m j := by
      dsimp only [v, ψ, f]; rw [Function.iterate_succ_apply,
        lowModeGraphInv_lowModeGraphMap hα hA₁ hN₁ hgap₁ hlip]
    have hp_step : dist (f (G^[m + j] z₀).1) (G^[m + (j + 1)] z₀).1 ≤
        (L₁ : ℝ) * (κ ^ (m + j) * ‖z₀.2 - ΦStar z₀.1‖) := by
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (hfG _).trans (mul_le_mul_of_nonneg_left (norm_snd_iterate_sub_hadamardFixedPoint_le
        hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ z₀ (m + j)) L₁.coe_nonneg)
    rw [← hψf]; exact (dist_iterate_lowModeGraphInv_le hα hA₁ hN₁ hgap₁ hlip (j + 1) _ _).trans
      ((mul_le_mul_of_nonneg_left hp_step (pow_nonneg hθ_pos.le _)).trans_eq
        (by dsimp only [θ]; rw [pow_succ, pow_add, mul_pow]; ring))
  have hu_lim : Tendsto (v 0) atTop (𝓝 pStar) := by
    simpa only [pStar, hadamardAsymptoticPhase_def, v, G, Nat.zero_add] using
      (cauchySeq_of_le_geometric (θ * κ) _ hθκ_lt (hv_step 0)).tendsto_limUnder
  have hp_bound (n : ℕ) : ‖(G^[n] (pStar, ΦStar pStar)).1 - (G^[n] z₀).1‖ ≤
      θ * (L₁ : ℝ) / (1 - θ * κ) * κ ^ n * ‖z₀.2 - ΦStar z₀.1‖ := by
    have hvn_lim : Tendsto (v n) atTop (𝓝 (f^[n] pStar)) :=
      ((((continuous_lowModeGraphMap hN₁ hlip).iterate n).tendsto pStar).comp
        (hu_lim.comp (tendsto_add_atTop_nat n))).congr fun j ↦ by
        dsimp only [Function.comp_def, v, f, ψ]
        rw [Nat.zero_add, Nat.add_comm j n, Function.iterate_add_apply _ n j,
          (Function.LeftInverse.iterate (lowModeGraphMap_lowModeGraphInv hα hA₁ hN₁ hgap₁ hlip) n)]
    have hd := dist_le_of_le_geometric_of_tendsto₀ (θ * κ) _ hθκ_lt (hv_step n) hvn_lim
    rw [iterate_splitNonlinearMap_inertialGraph_eq hinv pStar n]; dsimp only [v] at hd
    rw [Nat.add_zero, Function.iterate_zero_apply, dist_comm, dist_eq_norm] at hd
    exact hd.trans_eq (by ring)
  refine ⟨?_, fun n ↦ ⟨by rw [iterate_splitNonlinearMap_inertialGraph_eq hinv pStar n]; rfl,
    hp_bound n, ?_⟩⟩
  · have hlim : Tendsto (fun n : ℕ ↦
        (θ * (L₁ : ℝ) / (1 - θ * κ) * ‖z₀.2 - ΦStar z₀.1‖) * (θ * κ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg hθ_pos.le (by positivity)) hθκ_lt).const_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ mul_nonneg (pow_nonneg hθ_pos.le n) (norm_nonneg _)) fun n ↦
        (mul_le_mul_of_nonneg_left (hp_bound n) (pow_nonneg hθ_pos.le n)).trans_eq
          (by rw [mul_pow]; ring)
  · have hmem : (G^[n] (pStar, ΦStar pStar)).2 = ΦStar (G^[n] (pStar, ΦStar pStar)).1 := by
      rw [iterate_splitNonlinearMap_inertialGraph_eq hinv pStar n]
    have hΦ_lip : ‖ΦStar (G^[n] (pStar, ΦStar pStar)).1 - ΦStar (G^[n] z₀).1‖ ≤
        (ℓ : ℝ) * ‖(G^[n] (pStar, ΦStar pStar)).1 - (G^[n] z₀).1‖ := by
      simpa only [dist_eq_norm] using hlip.dist_le_mul _ _
    have hdecomp : (G^[n] (pStar, ΦStar pStar)).2 - (G^[n] z₀).2 =
        (ΦStar (G^[n] (pStar, ΦStar pStar)).1 - ΦStar (G^[n] z₀).1) -
          ((G^[n] z₀).2 - ΦStar (G^[n] z₀).1) := by rw [hmem]; abel
    exact hdecomp ▸ (norm_sub_le _ _).trans ((add_le_add
      (hΦ_lip.trans (mul_le_mul_of_nonneg_left (hp_bound n) ℓ.coe_nonneg))
      (norm_snd_iterate_sub_hadamardFixedPoint_le
        hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ z₀ n)).trans_eq (by ring))

/-- Uniqueness of $p^* \in E$ with $\lim_{n \to \infty} \theta^n \|p_n' - p_n\| = 0$. -/
theorem eq_hadamardAsymptoticPhase_of_tendsto
    (hgap₃ : β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ) < α - (L₁ : ℝ) * max 1 (ℓ : ℝ)) {z₀ : E × F}
    {p' : E} (hp' : Tendsto (fun n : ℕ ↦ ((α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹) ^ n *
      ‖((splitNonlinearMap A₁ A₂ N₁ N₂)^[n]
          (p', hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ p')).1 -
        ((splitNonlinearMap A₁ A₂ N₁ N₂)^[n] z₀).1‖) atTop (𝓝 0)) :
    p' = hadamardAsymptoticPhase A₁ A₂ N₁ N₂
      (hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ) z₀ := by
  let G := splitNonlinearMap A₁ A₂ N₁ N₂; let ΦStar :=
    hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  let pStar := hadamardAsymptoticPhase A₁ A₂ N₁ N₂ ΦStar z₀
  have hlip : LipschitzWith ℓ ΦStar :=
    lipschitzWith_hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  have hinv : G '' inertialGraph ΦStar ⊆ inertialGraph ΦStar :=
    image_inertialGraph_hadamardFixedPoint_subset hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
  have hleft := lowModeGraphInv_lowModeGraphMap hα hA₁ hN₁ hgap₁ hlip
  have hpStar := (hadamardAsymptoticPhase_spec
    hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ hgap₃ z₀).1
  have h_zero : Tendsto (fun _ : ℕ ↦ dist p' pStar) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hp'.add hpStar) (fun _ ↦ dist_nonneg) fun n ↦ ?_
    have htri : dist ((lowModeGraphMap A₁ N₁ ΦStar)^[n] p')
        ((lowModeGraphMap A₁ N₁ ΦStar)^[n] pStar) ≤ ‖(G^[n] (p', ΦStar p')).1 - (G^[n] z₀).1‖ +
          ‖(G^[n] (pStar, ΦStar pStar)).1 - (G^[n] z₀).1‖ := by
      rw [iterate_splitNonlinearMap_inertialGraph_eq hinv p' n,
        iterate_splitNonlinearMap_inertialGraph_eq hinv pStar n, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle_right _ _ _
    have hlhs : dist p' pStar =
        dist ((lowModeGraphInv A₁ N₁ ΦStar)^[n] ((lowModeGraphMap A₁ N₁ ΦStar)^[n] p'))
          ((lowModeGraphInv A₁ N₁ ΦStar)^[n] ((lowModeGraphMap A₁ N₁ ΦStar)^[n] pStar)) := by
      rw [(hleft.iterate n) p', (hleft.iterate n) pStar]
    exact hlhs ▸ (dist_iterate_lowModeGraphInv_le hα hA₁ hN₁ hgap₁ hlip n _ _).trans
      ((mul_le_mul_of_nonneg_left htri (pow_nonneg (inv_nonneg.mpr (sub_pos.mpr hgap₁).le) n)
        ).trans_eq (mul_add _ _ _))
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h_zero)

/-- **Asymptotic completeness (unique exponential phase tracking)**: under $\kappa < \alpha - L_1
m_\ell$ with $\theta = (\alpha - L_1 m_\ell)^{-1}$, every $z_0 \in E \times F$ admits a unique
$p^* \in E$ satisfying $\lim_{n \to \infty} \theta^n \|\pi_E(G^n(p^*, \Phi^*(p^*))) -
\pi_E(G^n(z_0))\| = 0$, with explicit tracking bounds given by `hadamardAsymptoticPhase_spec`. -/
theorem existsUnique_asymptotic_phase_hadamardFixedPoint
    (hgap₃ : β + (L₂ : ℝ) + (ℓ : ℝ) * (L₁ : ℝ) < α - (L₁ : ℝ) * max 1 (ℓ : ℝ)) (z₀ : E × F) :
    let G := splitNonlinearMap A₁ A₂ N₁ N₂
    let ΦStar := hadamardFixedPoint hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ
    let θ := (α - (L₁ : ℝ) * max 1 (ℓ : ℝ))⁻¹
    ∃! pStar : E, Tendsto (fun n : ℕ ↦ θ ^ n *
      ‖(G^[n] (pStar, ΦStar pStar)).1 - (G^[n] z₀).1‖) atTop (𝓝 0) :=
  ⟨_, (hadamardAsymptoticPhase_spec hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ hgap₃ z₀).1,
    fun _ hp' ↦ eq_hadamardAsymptoticPhase_of_tendsto
      hα hA₁ hA₂ hN₁ hN₂ hN₂_bdd hgap₁ hgap₂ hκ hgap₃ hp'⟩
end HadamardContractionAndTracking

/-! ### Continuous-time split inertial manifolds and nontrivial separation witnesses -/

/-- Positive witness for `Dynamics.Semigroup.boundedLipschitzGraphSet`: $0 \in \mathcal{G}_\ell$. -/
theorem zero_mem_boundedLipschitzGraphSet {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] (ℓ : ℝ≥0) :
    (0 : E →ᵇ F) ∈ boundedLipschitzGraphSet (E := E) (F := F) ℓ :=
  lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simp only [zero_apply, dist_self]; positivity

/-- Non-tautology witness on nontrivial $E, F$: $\exists \Phi,\; \Phi \notin \mathcal{G}_\ell$. -/
theorem exists_not_mem_boundedLipschitzGraphSet {E F : Type*} [MetricSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] (ℓ : ℝ≥0) :
    ∃ Φ : E →ᵇ F, Φ ∉ boundedLipschitzGraphSet ℓ := by
  rcases exists_pair_ne E with ⟨p₁, p₂, hp₁₂⟩; rcases exists_ne (0 : F) with ⟨w, hw⟩
  have hd_pos : 0 < dist p₂ p₁ := dist_pos.mpr hp₁₂.symm; let v : F := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let c : ℝ := (ℓ : ℝ) + 1; have hc : 0 < c := by dsimp [c]; positivity
  let Φ : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ (c * min (dist p p₁) (dist p₂ p₁)) • v)
    ((continuous_const.mul ((continuous_id.dist continuous_const).min continuous_const)).smul
      continuous_const) (c * dist p₂ p₁) (fun p ↦ by
      rw [norm_smul, hv, mul_one, norm_mul, Real.norm_of_nonneg hc.le,
        Real.norm_of_nonneg (le_min dist_nonneg hd_pos.le)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
  refine ⟨Φ, fun hmem ↦ ?_⟩; have hle := hmem.dist_le_mul p₂ p₁
  rw [show Φ p₁ = 0 by simp [Φ], show Φ p₂ = (c * dist p₂ p₁) • v by simp [Φ], dist_zero_right,
    norm_smul, hv, mul_one, Real.norm_of_nonneg (mul_nonneg hc.le hd_pos.le)] at hle
  dsimp [c] at hle; nlinarith

/-- Product semigroup $S(t)(p, q) = (S_E(t)(p), e^{-\gamma t} q)$ on $E \times F$. -/
noncomputable def splitExpContractionSemigroup {E F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S_E : ℝ → E → E) (γ : ℝ) (t : ℝ) (z : E × F) : E × F :=
  (S_E t z.1, expContractionFlow γ t z.2)

lemma splitExpContractionSemigroup_def {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S_E : ℝ → E → E) (γ : ℝ) : splitExpContractionSemigroup (F := F) S_E γ =
      fun t z ↦ (S_E t z.1, expContractionFlow γ t z.2) := rfl

@[simp, grind =] lemma splitExpContractionSemigroup_apply {E F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S_E : ℝ → E → E) (γ t : ℝ) (z : E × F) :
    splitExpContractionSemigroup S_E γ t z = (S_E t z.1, Real.exp (-γ * t) • z.2) := rfl

/-- `splitExpContractionSemigroup S_E γ` preserves `IsContinuousSemigroup`. -/
theorem isContinuousSemigroup_splitExpContractionSemigroup {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S_E : ℝ → E → E} (hSE : IsContinuousSemigroup S_E)
    (γ : ℝ) : IsContinuousSemigroup (splitExpContractionSemigroup (F := F) S_E γ) :=
  let hF := isContinuousSemigroup_expContractionFlow (E := F) γ
  ⟨fun ⟨p, q⟩ ↦ Prod.ext (hSE.map_zero p) (hF.map_zero q),
    fun _ _ ht hs ⟨p, q⟩ ↦ Prod.ext (hSE.map_add ht hs p) (hF.map_add ht hs q),
    fun _ ht ↦ ((hSE.continuous_map ht).comp continuous_fst).prodMk
      ((hF.continuous_map ht).comp continuous_snd)⟩

/-- Under `splitExpContractionSemigroup S_E γ`, $\mathcal{M}_0$ attracts bounded sets at rate
$\gamma$. -/
theorem exponentiallyAttractsAtRate_zero_splitExpContractionSemigroup {E F : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (S_E : ℝ → E → E) (γ : ℝ)
    {D : Set (E × F)} (hD : IsBounded D) : ExponentiallyAttractsAtRate
      (splitExpContractionSemigroup S_E γ) (inertialGraph (0 : E → F)) D γ := by
  rcases isBounded_iff_forall_norm_le.mp (LipschitzWith.prod_snd.isBounded_image hD) with ⟨R₀, hR₀⟩
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun t _ ↦ hausdorffESemidist_le_iff.mpr ?_⟩
  rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
  have hd : dist (splitExpContractionSemigroup S_E γ t (p, q)) (S_E t p, (0 : F)) ≤
      max R₀ 0 * Real.exp (-γ * t) := by
    rw [splitExpContractionSemigroup_apply, Prod.dist_eq, dist_self, dist_zero_right,
      max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hR₀ q ⟨(p, q), hpq, rfl⟩).trans (le_max_left R₀ 0))
      (Real.exp_pos _).le
  exact (infEDist_le_edist_of_mem (y := (S_E t p, (0 : F))) (by simp)).trans
    ((edist_dist _ _).trans_le (ENNReal.ofReal_le_ofReal hd))

/-- For finite-dimensional $E$ and $\gamma > 0$, $0 : E \to F$ is an inertial manifold. -/
theorem isInertialManifold_zero_splitExpContractionSemigroup {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S_E : ℝ → E → E) {γ : ℝ} (hγ : 0 < γ) :
    IsInertialManifold (splitExpContractionSemigroup S_E γ) (0 : E → F) := by
  refine ⟨inferInstance, ⟨0, LipschitzWith.const 0⟩, ?_,
    ⟨γ, hγ, fun _ hD ↦ exponentiallyAttractsAtRate_zero_splitExpContractionSemigroup S_E γ hD⟩⟩
  intro t _ ⟨p, q⟩ hq; rw [mem_inertialGraph_iff, Pi.zero_apply] at hq; subst hq; simp

/-- Positive witness on $\mathbb{R}^2$: $0$ is inertial for $S(t)(p, q) = (e^{-t}p, e^{-2t}q)$. -/
theorem isInertialManifold_zero_real_split : IsInertialManifold
    (fun t (z : ℝ × ℝ) ↦ (Real.exp (-t) * z.1, Real.exp (-2 * t) * z.2)) (0 : ℝ → ℝ) := by
  have h_eq : (fun t (z : ℝ × ℝ) ↦ (Real.exp (-t) * z.1, Real.exp (-2 * t) * z.2)) =
      splitExpContractionSemigroup (expContractionFlow 1) 2 := by ext t ⟨p, q⟩ <;> simp
  exact h_eq ▸ isInertialManifold_zero_splitExpContractionSemigroup (expContractionFlow 1) two_pos

private lemma hausdorffESemidist_singleton_inertialGraph_zero {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] [Zero F] (p : E) (q : F) :
    hausdorffESemidist ({(p, q)} : Set (E × F)) (inertialGraph (0 : E → F)) = edist q 0 := by
  rw [hausdorffESemidist_singleton_left]
  refine le_antisymm ((infEDist_le_edist_of_mem (y := (p, 0)) (by simp)).trans_eq ?_)
    (le_iInf₂ fun ⟨p', q'⟩ hq' ↦ ?_)
  · rw [Prod.edist_eq, edist_self, max_eq_right zero_le]
  · rw [mem_inertialGraph_iff, Pi.zero_apply] at hq'; subst hq'
    rw [Prod.edist_eq]; exact le_max_right _ _

/-- Explicit distance $d_H^{\mathrm{ext}}(\{(0, 1)\}, \mathbb{R} \times \{0\}) = 1$. -/
theorem hausdorffESemidist_singleton_zero_one_inertialGraph_zero :
    hausdorffESemidist ({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) (inertialGraph (0 : ℝ → ℝ)) = 1 := by
  rw [hausdorffESemidist_singleton_inertialGraph_zero, edist_dist]; norm_num

/-- Non-tautology witness on `[Nontrivial F]`: $0$ is not inertial for $S_{\mathrm{id}}$. -/
theorem not_isInertialManifold_zero_id {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [Nontrivial F] :
    ¬ IsInertialManifold (fun (_ : ℝ) (z : E × F) ↦ z) (0 : E → F) := by
  intro h; rcases exists_ne (0 : F) with ⟨q₀, hq₀⟩
  rcases h.isExponentiallyAttractingSet with ⟨ω, hω, hattr⟩
  rcases hattr {(0, q₀)} isBounded_singleton with ⟨C, hC, hle⟩
  have hconst : ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖q₀‖ ≤ C * Real.exp (-ω * t) := fun t ht ↦ by
    have ht_le := hle ht; rw [image_singleton, hausdorffESemidist_singleton_inertialGraph_zero,
      edist_dist, dist_zero_right] at ht_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.exp_pos _).le)).mp ht_le
  exact (norm_pos_iff.mpr hq₀).not_ge <| ge_of_tendsto
    (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hω C) ((eventually_ge_atTop (0 : ℝ)).mono hconst)

/-- Negative witness on $\mathbb{R}^2$: $0$ is not inertial for $S_{\mathrm{id}}$. -/
theorem not_isInertialManifold_zero_real_id :
    ¬ IsInertialManifold (fun (_ : ℝ) (z : ℝ × ℝ) ↦ z) (0 : ℝ → ℝ) := not_isInertialManifold_zero_id

/-- Active witness on Banach spaces $E, F$: $G(p, q) = (p, \frac{1}{4} q)$ satisfies all Hadamard
spectral-gap conditions ($\alpha = 1$, $\beta = 1/4$, $\ell = 1$, $\kappa = 1/4 < 1$) with fixed
point $\Phi^* = 0$ and asymptotic phase $p^*(0, 0) = 0$. -/
theorem hadamardFixedPoint_linear_split_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∃ (hA₁ : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖ ≤ (1 : ℝ)⁻¹)
      (hA₂ : ‖(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ F‖ ≤ (1 / 4 : ℝ)),
      hadamardFixedPoint (L₁ := 0) (L₂ := 0) (ℓ := 1) (M₂ := 0) one_pos hA₁ hA₂
        (LipschitzWith.const (0 : E)) (LipschitzWith.const (0 : F)) (fun _ ↦ norm_zero.le)
        (by norm_num) (by norm_num) (by norm_num) = 0 ∧
      hadamardAsymptoticPhase (ContinuousLinearEquiv.refl ℝ E)
        ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ F) (fun _ ↦ 0) (fun _ ↦ 0)
        ((0 : E →ᵇ F) : E → F) (0 : E × F) = 0 := by
  have hA₁ : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖ ≤ (1 : ℝ)⁻¹ := by
    simpa using ContinuousLinearMap.norm_id_le
  have hA₂ : ‖(1 / 4 : ℝ) • ContinuousLinearMap.id ℝ F‖ ≤ (1 / 4 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hfp := ((image_inertialGraph_subset_iff_eq_hadamardFixedPoint (L₁ := 0) (L₂ := 0) (ℓ := 1)
    (M₂ := 0) one_pos hA₁ hA₂ (LipschitzWith.const (0 : E)) (LipschitzWith.const (0 : F))
    (fun _ ↦ norm_zero.le) (by norm_num) (by norm_num) (by norm_num)
    (zero_mem_boundedLipschitzGraphSet 1)).mp
    (by rintro _ ⟨⟨p, q⟩, hq, rfl⟩
        rw [mem_inertialGraph_iff, zero_apply] at hq; subst hq; simp)).symm
  refine ⟨hA₁, hA₂, hfp, ?_⟩; have hz : ((0 : E), ((0 : E →ᵇ F) : E → F) 0) = (0 : E × F) := rfl
  have heq := eq_hadamardAsymptoticPhase_of_tendsto (L₁ := 0) (L₂ := 0) (ℓ := 1) (M₂ := 0)
    one_pos hA₁ hA₂ (LipschitzWith.const (0 : E)) (LipschitzWith.const (0 : F))
    (fun _ ↦ norm_zero.le) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (z₀ := (0 : E × F)) (p' := (0 : E))
    (by rw [hfp, hz]; simp only [sub_self, norm_zero, mul_zero]; exact tendsto_const_nhds)
  rwa [hfp, eq_comm] at heq

end Dynamics.Semigroup
