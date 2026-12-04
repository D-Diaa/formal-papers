module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# One-Parameter Semigroups of Isometries and Continuous-Time Wold Splitting

This module develops the general theory of strongly continuous one-parameter semigroups of
isometries $V = (V_t)_{t \ge 0}$ on a complex Hilbert space $H$, proves the equivalence of the
three characterizations of pure isometric semigroups, extends unitary
$\mathbb{R}_{\ge 0}$-semigroups to strongly continuous unitary representations of $\mathbb{R}$,
and establishes the continuous-time
orthogonal Wold splitting of $H$ into its pure and unitary reducing subspaces, following
J. L. B. Cooper (*One-parameter semigroups of isometric operators in Hilbert space*, Ann. of Math.
(2) **48** (1947), 827–842) and B. Sz.-Nagy, C. Foias, H. Bercovici, and L. Kérchy (*Harmonic
Analysis of Operators on Hilbert Space*, 2nd ed., Springer, 2010, Chapter I, §3).

## Main declarations

- Isometric semigroups, adjoint identities, and range projections
  (`CStarAlgebra.IsometricSemigroup`):
  `CStarAlgebra.IsometricSemigroup`, `CStarAlgebra.IsometricSemigroup.map_zero`,
  `CStarAlgebra.IsometricSemigroup.inner_map_map`,
  `CStarAlgebra.IsometricSemigroup.adjoint_mul_self`,
  `CStarAlgebra.IsometricSemigroup.rangeProj`,
  `CStarAlgebra.IsometricSemigroup.isStarProjection_rangeProj`,
  `CStarAlgebra.IsometricSemigroup.norm_rangeProj_apply`,
  `CStarAlgebra.IsometricSemigroup.mem_range_iff_rangeProj_eq_self`,
  `CStarAlgebra.IsometricSemigroup.rangeProj_mul_of_le`.
- Purity criteria and unitary extensions to $\mathbb{R}$:
  `CStarAlgebra.IsometricSemigroup.IsPure`,
  `CStarAlgebra.IsometricSemigroup.IsUnitarySemigroup`,
  `CStarAlgebra.IsometricSemigroup.unitarySubspace`,
  `CStarAlgebra.IsometricSemigroup.pureSubspace`,
  `CStarAlgebra.IsometricSemigroup.isPure_iff_tendsto_rangeProj`,
  `CStarAlgebra.IsometricSemigroup.isPure_iff_unitarySubspace_eq_bot`,
  `CStarAlgebra.IsometricSemigroup.unitaryGroupExtend`,
  `CStarAlgebra.IsometricSemigroup.unitaryGroupExtend_mem_unitary`,
  `CStarAlgebra.IsometricSemigroup.unitaryGroupExtend_add`,
  `CStarAlgebra.IsometricSemigroup.continuous_unitaryGroupExtend_apply`.
- Continuous-time Wold splitting into pure and unitary semigroups:
  `CStarAlgebra.IsometricSemigroup.isClosed_unitarySubspace`,
  `CStarAlgebra.IsometricSemigroup.unitarySubspace_mapsTo`,
  `CStarAlgebra.IsometricSemigroup.unitarySubspace_adjoint_mapsTo`,
  `CStarAlgebra.IsometricSemigroup.pureSubspace_mapsTo`,
  `CStarAlgebra.IsometricSemigroup.pureSubspace_adjoint_mapsTo`,
  `CStarAlgebra.IsometricSemigroup.unitaryRestriction`,
  `CStarAlgebra.IsometricSemigroup.isUnitarySemigroup_unitaryRestriction`,
  `CStarAlgebra.IsometricSemigroup.pureRestriction`,
  `CStarAlgebra.IsometricSemigroup.isPure_pureRestriction`,
  `CStarAlgebra.IsometricSemigroup.woldSplitEquiv`,
  `CStarAlgebra.IsometricSemigroup.woldSplitEquiv_intertwines`,
  `CStarAlgebra.IsometricSemigroup.phaseSemigroup`,
  `CStarAlgebra.IsometricSemigroup.isUnitarySemigroup_phaseSemigroup`,
  `CStarAlgebra.IsometricSemigroup.not_isPure_phaseSemigroup`.

All declarations in this module are proved under standard Lean axioms.
-/

public section
noncomputable section

universe u

open Filter Topology
open scoped NNReal InnerProduct InnerProductSpace

namespace CStarAlgebra

/-- A strongly continuous one-parameter semigroup of isometries $V : \mathbb{R}_{\ge 0} \to
\mathcal{B}(H)$ on a complex Hilbert space $H$. Note that $V_0 = 1$ is derived automatically from
$V_{0 + 0} = V_0 V_0$ and injectivity of the isometry $V_0$. -/
structure IsometricSemigroup (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Underlying family of bounded linear operators $t \mapsto V_t$. -/
  toFun : ℝ≥0 → (H →L[ℂ] H)
  /-- Every $V_t$ is an isometry on $H$. -/
  isometry' : ∀ t : ℝ≥0, Isometry (toFun t)
  /-- Semigroup law $V_{s + t} = V_s V_t$ for all $s, t \ge 0$. -/
  map_add' : ∀ s t : ℝ≥0, toFun (s + t) = toFun s * toFun t
  /-- Strong operator continuity of each orbit $t \mapsto V_t \xi$. -/
  continuous_orbit' : ∀ ξ : H, Continuous fun t : ℝ≥0 ↦ toFun t ξ

namespace IsometricSemigroup

section Basic

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Function-like coercion evaluating $V$ at $t \in \mathbb{R}_{\ge 0}$. -/
instance instFunLike : FunLike (IsometricSemigroup H) ℝ≥0 (H →L[ℂ] H) where
  coe V := V.toFun
  coe_injective V₁ V₂ h := by cases V₁; cases V₂; cases h; rfl

@[ext]
theorem ext {V₁ V₂ : IsometricSemigroup H} (h : ∀ t : ℝ≥0, V₁ t = V₂ t) : V₁ = V₂ :=
  DFunLike.ext V₁ V₂ h

/-- Every operator $V_t$ in an isometric semigroup is an isometry. -/
theorem isometry (V : IsometricSemigroup H) (t : ℝ≥0) : Isometry (V t) := V.isometry' t

/-- Semigroup multiplication identity $V_{s + t} = V_s V_t$. -/
theorem map_add (V : IsometricSemigroup H) (s t : ℝ≥0) : V (s + t) = V s * V t :=
  V.map_add' s t

@[simp]
theorem map_add_apply (V : IsometricSemigroup H) (s t : ℝ≥0) (ξ : H) :
    V (s + t) ξ = V s (V t ξ) := by
  rw [V.map_add s t]
  rfl

/-- Strong continuity of every orbit $t \mapsto V_t \xi$. -/
theorem continuous_orbit (V : IsometricSemigroup H) (ξ : H) :
    Continuous fun t : ℝ≥0 ↦ V t ξ := V.continuous_orbit' ξ

/-- Automatic identity $V_0 = 1$ deduced from $V_0^2 = V_0$ and injectivity of $V_0$. -/
@[simp]
theorem map_zero (V : IsometricSemigroup H) : V 0 = 1 := by
  ext ξ
  apply (V.isometry 0).injective
  have h := V.map_add_apply 0 0 ξ
  simpa using h.symm

theorem map_zero_apply (V : IsometricSemigroup H) (ξ : H) : V 0 ξ = ξ := by
  rw [V.map_zero]
  rfl

/-- Norm preservation $\|V_t \xi\| = \|\xi\|$. -/
@[simp]
theorem norm_apply (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) : ‖V t ξ‖ = ‖ξ‖ :=
  (V.isometry t).norm_map_of_map_zero (ContinuousLinearMap.map_zero (V t)) ξ

/-- Bundled linear isometry $H \to_{\ell i} H$ corresponding to $V_t$. -/
def toLinearIsometry (V : IsometricSemigroup H) (t : ℝ≥0) : H →ₗᵢ[ℂ] H where
  toLinearMap := (V t).toLinearMap
  norm_map' ξ := V.norm_apply t ξ

@[simp]
lemma toLinearIsometry_apply (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) :
    V.toLinearIsometry t ξ = V t ξ := by rfl

/-- Inner-product preservation $\langle V_t x, V_t y \rangle = \langle x, y \rangle$. -/
@[simp]
theorem inner_map_map (V : IsometricSemigroup H) (t : ℝ≥0) (x y : H) :
    ⟪V t x, V t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (V.toLinearIsometry t).inner_map_map x y

/-- Isometric left-inverse relation $V_t^* V_t = 1$. -/
@[simp]
theorem adjoint_mul_self (V : IsometricSemigroup H) (t : ℝ≥0) : (V t)† * V t = 1 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, ((V t)†) (V t y)⟫_ℂ = ⟪x, y⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, V.inner_map_map]

@[simp]
theorem adjoint_apply_apply (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) :
    ((V t)†) (V t ξ) = ξ :=
  ContinuousLinearMap.ext_iff.mp (V.adjoint_mul_self t) ξ

/-- Contravariant semigroup law $(V_{s + t})^* = V_t^* V_s^*$. -/
theorem adjoint_map_add (V : IsometricSemigroup H) (s t : ℝ≥0) :
    (V (s + t))† = (V t)† * (V s)† := by
  rw [V.map_add s t, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]

/-- Adjoint contraction bound $\|V_t^*\| \le 1$. -/
theorem norm_adjoint_le_one (V : IsometricSemigroup H) (t : ℝ≥0) : ‖(V t)†‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by simp

/-- Adjoint vector norm bound $\|V_t^* \xi\| \le \|\xi\|$. -/
theorem norm_adjoint_apply_le (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) :
    ‖((V t)†) ξ‖ ≤ ‖ξ‖ := by
  calc
    ‖((V t)†) ξ‖ ≤ ‖(V t)†‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ ξ
    _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (V.norm_adjoint_le_one t) (norm_nonneg ξ)
    _ = ‖ξ‖ := one_mul ‖ξ‖

/-- Orthogonal projection $E_t = V_t V_t^*$ onto $\mathrm{range}(V_t)$. -/
def rangeProj (V : IsometricSemigroup H) (t : ℝ≥0) : H →L[ℂ] H := V t * (V t)†

@[simp]
lemma rangeProj_apply (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) :
    V.rangeProj t ξ = V t (((V t)†) ξ) := by rfl

/-- Every $E_t = V_t V_t^*$ is a self-adjoint projection (`IsStarProjection`). -/
theorem isStarProjection_rangeProj (V : IsometricSemigroup H) (t : ℝ≥0) :
    IsStarProjection (V.rangeProj t) := by
  refine ⟨?_, ?_⟩
  · change (V t * (V t)†) * (V t * (V t)†) = V t * (V t)†
    calc
      (V t * (V t)†) * (V t * (V t)†) = V t * ((V t)† * V t) * (V t)† := by
        simp only [mul_assoc]
      _ = V t * (V t)† := by rw [V.adjoint_mul_self t, mul_one]
  · rw [IsSelfAdjoint, rangeProj, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- Norm identity $\|E_t \xi\| = \|V_t^* \xi\|$. -/
theorem norm_rangeProj_apply (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) :
    ‖V.rangeProj t ξ‖ = ‖((V t)†) ξ‖ := by
  rw [rangeProj_apply, V.norm_apply]

/-- A vector $\xi \in H$ lies in $\mathrm{range}(V_t)$ iff $E_t \xi = \xi$. -/
theorem mem_range_iff_rangeProj_eq_self (V : IsometricSemigroup H) (t : ℝ≥0) (ξ : H) :
    ξ ∈ LinearMap.range (V t).toLinearMap ↔ V.rangeProj t ξ = ξ := by
  constructor
  · rintro ⟨η, rfl⟩
    change V t (((V t)†) (V t η)) = V t η
    rw [V.adjoint_apply_apply]
  · intro h
    exact ⟨((V t)†) ξ, h⟩

/-- Monotonicity of range projections: for $s \le t$, $E_s E_t = E_t$ and $E_t E_s = E_t$. -/
theorem rangeProj_mul_of_le (V : IsometricSemigroup H) {s t : ℝ≥0} (hst : s ≤ t) :
    V.rangeProj s * V.rangeProj t = V.rangeProj t ∧
      V.rangeProj t * V.rangeProj s = V.rangeProj t := by
  have hadd : s + (t - s) = t := add_tsub_cancel_of_le hst
  have h1 : V.rangeProj s * V.rangeProj t = V.rangeProj t := by
    rw [rangeProj, rangeProj, ← hadd, V.adjoint_map_add, V.map_add]
    calc
      (V s * (V s)†) * ((V s * V (t - s)) * ((V (t - s))† * (V s)†))
        = V s * ((V s)† * V s) * V (t - s) * ((V (t - s))† * (V s)†) := by
            simp only [mul_assoc]
      _ = (V s * V (t - s)) * ((V (t - s))† * (V s)†) := by
            rw [V.adjoint_mul_self s, mul_one, mul_assoc]
  refine ⟨h1, ?_⟩
  have hstar := congrArg star h1
  simpa [(V.isStarProjection_rangeProj s).2.star_eq,
    (V.isStarProjection_rangeProj t).2.star_eq] using hstar

end Basic

/-! ### Unitary Extension to $\mathbb{R}$ and Purity Characterizations -/

section PurityAndUnitary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An isometric semigroup $V$ is *pure* if $V_t^* \xi \to 0$ strongly as $t \to \infty$ for every
$\xi \in H$. -/
def IsPure (V : IsometricSemigroup H) : Prop :=
  ∀ ξ : H, Tendsto (fun t : ℝ≥0 ↦ ((V t)†) ξ) atTop (𝓝 0)

theorem isPure_iff (V : IsometricSemigroup H) :
    V.IsPure ↔ ∀ ξ : H, Tendsto (fun t : ℝ≥0 ↦ ((V t)†) ξ) atTop (𝓝 0) := by rfl

/-- An isometric semigroup $V$ is a *unitary semigroup* if every $V_t$ is surjective (hence
unitary). -/
def IsUnitarySemigroup (V : IsometricSemigroup H) : Prop :=
  ∀ t : ℝ≥0, Function.Surjective (V t)

theorem isUnitarySemigroup_iff (V : IsometricSemigroup H) :
    V.IsUnitarySemigroup ↔ ∀ t : ℝ≥0, Function.Surjective (V t) := by rfl

/-- Every operator in a unitary semigroup belongs to `unitary (H →L[ℂ] H)`. -/
theorem mem_unitary_of_isUnitarySemigroup {V : IsometricSemigroup H} (hU : V.IsUnitarySemigroup)
    (t : ℝ≥0) : V t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ⟨V.adjoint_mul_self t, ?_⟩
  ext ξ
  obtain ⟨η, rfl⟩ := hU t ξ
  simp

/-- Extension of a unitary $\mathbb{R}_{\ge 0}$-semigroup $V$ to $t \in \mathbb{R}$ via
$U_t = V_t$ for $t \ge 0$ and $U_t = V_{-t}^*$ for $t < 0$. -/
def unitaryGroupExtend (V : IsometricSemigroup H) (_hU : V.IsUnitarySemigroup) (t : ℝ) :
    H →L[ℂ] H :=
  if 0 ≤ t then V t.toNNReal else (V (-t).toNNReal)†

@[simp]
theorem unitaryGroupExtend_zero (V : IsometricSemigroup H) (hU : V.IsUnitarySemigroup) :
    V.unitaryGroupExtend hU 0 = 1 := by
  simp [unitaryGroupExtend]

theorem unitaryGroupExtend_of_nonneg (V : IsometricSemigroup H) (hU : V.IsUnitarySemigroup)
    {t : ℝ} (ht : 0 ≤ t) : V.unitaryGroupExtend hU t = V t.toNNReal := by
  simp [unitaryGroupExtend, ht]

theorem unitaryGroupExtend_of_neg (V : IsometricSemigroup H) (hU : V.IsUnitarySemigroup)
    {t : ℝ} (ht : t < 0) : V.unitaryGroupExtend hU t = (V (-t).toNNReal)† := by
  simp [unitaryGroupExtend, not_le.mpr ht]

/-- Every extended operator $U_t$ ($t \in \mathbb{R}$) is unitary. -/
theorem unitaryGroupExtend_mem_unitary (V : IsometricSemigroup H) (hU : V.IsUnitarySemigroup)
    (t : ℝ) : V.unitaryGroupExtend hU t ∈ unitary (H →L[ℂ] H) := by
  by_cases ht : 0 ≤ t
  · rw [V.unitaryGroupExtend_of_nonneg hU ht]
    exact mem_unitary_of_isUnitarySemigroup hU t.toNNReal
  · rw [V.unitaryGroupExtend_of_neg hU (lt_of_not_ge ht), ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (mem_unitary_of_isUnitarySemigroup hU (-t).toNNReal)

private lemma mul_adjoint_of_surjective {V : IsometricSemigroup H} (hU : V.IsUnitarySemigroup)
    (t : ℝ≥0) : V t * (V t)† = 1 :=
  (Unitary.mem_iff.mp (mem_unitary_of_isUnitarySemigroup hU t)).2

/-- Group homomorphism law $U_{s + t} = U_s U_t$ for all $s, t \in \mathbb{R}$. -/
theorem unitaryGroupExtend_add (V : IsometricSemigroup H) (hU : V.IsUnitarySemigroup)
    (s t : ℝ) :
    V.unitaryGroupExtend hU (s + t) =
      V.unitaryGroupExtend hU s * V.unitaryGroupExtend hU t := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · rw [V.unitaryGroupExtend_of_nonneg hU (add_nonneg hs ht),
      V.unitaryGroupExtend_of_nonneg hU hs, V.unitaryGroupExtend_of_nonneg hU ht,
      Real.toNNReal_add hs ht, V.map_add]
  · have htn : t < 0 := lt_of_not_ge ht
    rw [V.unitaryGroupExtend_of_nonneg hU hs, V.unitaryGroupExtend_of_neg hU htn]
    by_cases hst : 0 ≤ s + t
    · rw [V.unitaryGroupExtend_of_nonneg hU hst]
      have hdecomp : s.toNNReal = (s + t).toNNReal + (-t).toNNReal := by
        rw [← Real.toNNReal_add hst (neg_nonneg.mpr htn.le), add_neg_cancel_right]
      rw [hdecomp, V.map_add, mul_assoc, mul_adjoint_of_surjective hU, mul_one]
    · rw [V.unitaryGroupExtend_of_neg hU (lt_of_not_ge hst)]
      have hdecomp : (-t).toNNReal = (-(s + t)).toNNReal + s.toNNReal := by
        rw [← Real.toNNReal_add (neg_nonneg.mpr (le_of_not_ge hst)) hs]
        ring_nf
      rw [hdecomp, V.adjoint_map_add, ← mul_assoc, mul_adjoint_of_surjective hU, one_mul]
  · have hsn : s < 0 := lt_of_not_ge hs
    rw [V.unitaryGroupExtend_of_neg hU hsn, V.unitaryGroupExtend_of_nonneg hU ht]
    by_cases hst : 0 ≤ s + t
    · rw [V.unitaryGroupExtend_of_nonneg hU hst]
      have hdecomp : t.toNNReal = (-s).toNNReal + (s + t).toNNReal := by
        rw [← Real.toNNReal_add (neg_nonneg.mpr hsn.le) hst]
        ring_nf
      rw [hdecomp, V.map_add, ← mul_assoc, V.adjoint_mul_self, one_mul]
    · rw [V.unitaryGroupExtend_of_neg hU (lt_of_not_ge hst)]
      have hdecomp : (-s).toNNReal = t.toNNReal + (-(s + t)).toNNReal := by
        rw [← Real.toNNReal_add ht (neg_nonneg.mpr (le_of_not_ge hst))]
        ring_nf
      rw [hdecomp, V.adjoint_map_add, mul_assoc, V.adjoint_mul_self, mul_one]
  · have hsn : s < 0 := lt_of_not_ge hs
    have htn : t < 0 := lt_of_not_ge ht
    have hstn : s + t < 0 := add_neg hsn htn
    rw [V.unitaryGroupExtend_of_neg hU hstn, V.unitaryGroupExtend_of_neg hU hsn,
      V.unitaryGroupExtend_of_neg hU htn]
    have hdecomp : (-(s + t)).toNNReal = (-t).toNNReal + (-s).toNNReal := by
      rw [← Real.toNNReal_add (neg_nonneg.mpr htn.le) (neg_nonneg.mpr hsn.le)]
      ring_nf
    rw [hdecomp, V.adjoint_map_add]

/-- Strong continuity of the extended unitary group $t \mapsto U_t \xi$ on $\mathbb{R}$. -/
theorem continuous_unitaryGroupExtend_apply (V : IsometricSemigroup H)
    (hU : V.IsUnitarySemigroup) (ξ : H) :
    Continuous fun t : ℝ ↦ V.unitaryGroupExtend hU t ξ := by
  have hcont_adj : Continuous fun s : ℝ≥0 ↦ ((V s)†) ξ := by
    rw [Metric.continuous_iff]
    intro s ε hε
    have h_orb := Metric.continuous_iff.mp (V.continuous_orbit (((V s)†) ξ)) 0 ε hε
    rcases h_orb with ⟨δ, hδ, hball⟩
    have h_orb2 := Metric.continuous_iff.mp (V.continuous_orbit ξ) 0 ε hε
    rcases h_orb2 with ⟨δ', hδ', hball2⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun r hr ↦ ?_⟩
    by_cases hsr : s ≤ r
    · have hsrR : (s : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.mpr hsr
      have hdist : dist (r - s) 0 < δ := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.coe_sub hsr,
          abs_of_nonneg (sub_nonneg.mpr hsrR)]
        have hr1 : dist r s < δ := lt_of_lt_of_le hr (min_le_left _ _)
        rwa [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsrR)] at hr1
      have h1 := hball (r - s) hdist
      rw [V.map_zero_apply, dist_eq_norm] at h1
      rw [dist_eq_norm]
      have hr_id : V r (((V r)†) ξ) = ξ :=
        ContinuousLinearMap.ext_iff.mp (mul_adjoint_of_surjective hU r) ξ
      have hs_id : V s (((V s)†) ξ) = ξ :=
        ContinuousLinearMap.ext_iff.mp (mul_adjoint_of_surjective hU s) ξ
      have hr_eq : r = s + (r - s) := (add_tsub_cancel_of_le hsr).symm
      have hvec : V r (((V r)†) ξ - ((V s)†) ξ) =
          V s (((V s)†) ξ - V (r - s) (((V s)†) ξ)) := by
        calc
          V r (((V r)†) ξ - ((V s)†) ξ) = V r (((V r)†) ξ) - V r (((V s)†) ξ) := map_sub _ _ _
          _ = ξ - V s (V (r - s) (((V s)†) ξ)) := by
            rw [hr_id]
            conv_lhs => rhs; rw [hr_eq, V.map_add_apply]
          _ = V s (((V s)†) ξ) - V s (V (r - s) (((V s)†) ξ)) := by rw [hs_id]
          _ = V s (((V s)†) ξ - V (r - s) (((V s)†) ξ)) := (map_sub _ _ _).symm
      rw [← V.norm_apply r (((V r)†) ξ - ((V s)†) ξ), hvec, V.norm_apply, norm_sub_rev]
      exact h1
    · have hrs : r ≤ s := le_of_not_ge hsr
      have hrsR : (r : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hrs
      have hdist2 : dist (s - r) 0 < δ' := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.coe_sub hrs,
          abs_of_nonneg (sub_nonneg.mpr hrsR)]
        have hr2 : dist s r < δ' := by
          rw [dist_comm]
          exact lt_of_lt_of_le hr (min_le_right _ _)
        rwa [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrsR)] at hr2
      have h2 := hball2 (s - r) hdist2
      rw [V.map_zero_apply, dist_eq_norm] at h2
      rw [dist_eq_norm]
      have hr_id : V r (((V r)†) ξ) = ξ :=
        ContinuousLinearMap.ext_iff.mp (mul_adjoint_of_surjective hU r) ξ
      have hs_id : V s (((V s)†) ξ) = ξ :=
        ContinuousLinearMap.ext_iff.mp (mul_adjoint_of_surjective hU s) ξ
      have hs_eq : s = (s - r) + r := (tsub_add_cancel_of_le hrs).symm
      have hvec2 : V s (((V r)†) ξ - ((V s)†) ξ) = V (s - r) ξ - ξ := by
        calc
          V s (((V r)†) ξ - ((V s)†) ξ) = V s (((V r)†) ξ) - V s (((V s)†) ξ) := map_sub _ _ _
          _ = V (s - r) (V r (((V r)†) ξ)) - ξ := by
            rw [hs_id]
            conv_lhs => lhs; rw [hs_eq, V.map_add_apply]
          _ = V (s - r) ξ - ξ := by rw [hr_id]
      rw [← V.norm_apply s (((V r)†) ξ - ((V s)†) ξ), hvec2]
      exact h2
  let f : ℝ → H := fun t ↦ V t.toNNReal ξ
  let g : ℝ → H := fun t ↦ ((V (-t).toNNReal)†) ξ
  have htoNN : Continuous Real.toNNReal :=
    continuous_induced_rng.mpr (continuous_id.max continuous_const)
  have hf : Continuous f := (V.continuous_orbit ξ).comp htoNN
  have hg : Continuous g := hcont_adj.comp (htoNN.comp continuous_neg)
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · have hmem : ∀ᶠ t : ℝ in 𝓝 t₀, t < 0 := Iio_mem_nhds ht₀
    have hgt := Metric.tendsto_nhds.mp (hg.tendsto t₀) ε hε
    refine (hmem.and hgt).mono fun t ⟨ht, hd⟩ ↦ ?_
    rwa [V.unitaryGroupExtend_of_neg hU ht, V.unitaryGroupExtend_of_neg hU ht₀]
  · have hft := Metric.tendsto_nhds.mp (hf.tendsto 0) ε hε
    have hgt := Metric.tendsto_nhds.mp (hg.tendsto 0) ε hε
    refine (hft.and hgt).mono fun t ⟨hdf, hdg⟩ ↦ ?_
    rw [V.unitaryGroupExtend_zero]
    change dist (V.unitaryGroupExtend hU t ξ) ξ < ε
    by_cases ht : 0 ≤ t
    · rw [V.unitaryGroupExtend_of_nonneg hU ht]
      simpa [f] using hdf
    · rw [V.unitaryGroupExtend_of_neg hU (lt_of_not_ge ht)]
      have hadj1 : ((1 : H →L[ℂ] H)†) = 1 := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
      simpa [g, hadj1] using hdg
  · have hmem : ∀ᶠ t : ℝ in 𝓝 t₀, 0 < t := Ioi_mem_nhds ht₀
    have hft := Metric.tendsto_nhds.mp (hf.tendsto t₀) ε hε
    refine (hmem.and hft).mono fun t ⟨ht, hd⟩ ↦ ?_
    rwa [V.unitaryGroupExtend_of_nonneg hU (le_of_lt ht),
      V.unitaryGroupExtend_of_nonneg hU (le_of_lt ht₀)]

/-- Canonical unitary subspace $H_\infty = \bigcap_{t \ge 0} \mathrm{range}(V_t)$ of an isometric
semigroup. -/
def unitarySubspace (V : IsometricSemigroup H) : Submodule ℂ H :=
  ⨅ t : ℝ≥0, LinearMap.range (V t).toLinearMap

/-- Canonical pure shift subspace $H_\infty^\perp$ of an isometric semigroup. -/
def pureSubspace (V : IsometricSemigroup H) : Submodule ℂ H := (V.unitarySubspace)ᗮ

theorem mem_unitarySubspace_iff (V : IsometricSemigroup H) {ξ : H} :
    ξ ∈ V.unitarySubspace ↔ ∀ t : ℝ≥0, ξ ∈ LinearMap.range (V t).toLinearMap :=
  Submodule.mem_iInf _

theorem mem_unitarySubspace_iff_rangeProj (V : IsometricSemigroup H) {ξ : H} :
    ξ ∈ V.unitarySubspace ↔ ∀ t : ℝ≥0, V.rangeProj t ξ = ξ := by
  simp_rw [V.mem_unitarySubspace_iff, V.mem_range_iff_rangeProj_eq_self]

/-- Equivalence of purity with strong convergence $E_t \xi \to 0$ as $t \to \infty$. -/
theorem isPure_iff_tendsto_rangeProj (V : IsometricSemigroup H) :
    V.IsPure ↔ ∀ ξ : H, Tendsto (fun t : ℝ≥0 ↦ V.rangeProj t ξ) atTop (𝓝 0) := by
  rw [isPure_iff]
  refine forall_congr' fun ξ ↦
    tendsto_zero_iff_norm_tendsto_zero.trans
      ((tendsto_congr fun t ↦ (V.norm_rangeProj_apply t ξ).symm).trans
        tendsto_zero_iff_norm_tendsto_zero.symm)

/-- The unitary subspace $H_\infty = \bigcap_{t \ge 0} \mathrm{range}(V_t)$ is norm-closed. -/
theorem isClosed_unitarySubspace (V : IsometricSemigroup H) :
    IsClosed (V.unitarySubspace : Set H) := by
  have heq : (V.unitarySubspace : Set H) = ⋂ t : ℝ≥0, {ξ : H | V.rangeProj t ξ = ξ} := by
    ext ξ
    rw [SetLike.mem_coe, V.mem_unitarySubspace_iff_rangeProj, Set.mem_iInter]
    rfl
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_eq (V.rangeProj t).continuous continuous_id

instance instCompleteSpaceUnitarySubspace (V : IsometricSemigroup H) :
    CompleteSpace V.unitarySubspace :=
  V.isClosed_unitarySubspace.completeSpace_coe

instance instHasOrthogonalProjectionUnitarySubspace (V : IsometricSemigroup H) :
    V.unitarySubspace.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace V.unitarySubspace

/-- The pure subspace $H_\infty^\perp$ is norm-closed. -/
theorem isClosed_pureSubspace (V : IsometricSemigroup H) :
    IsClosed (V.pureSubspace : Set H) :=
  Submodule.isClosed_orthogonal V.unitarySubspace

instance instCompleteSpacePureSubspace (V : IsometricSemigroup H) :
    CompleteSpace V.pureSubspace :=
  V.isClosed_pureSubspace.completeSpace_coe

private lemma ker_adjoint_orthogonal_eq_range (V : IsometricSemigroup H) (t : ℝ≥0) :
    (LinearMap.ker ((V t)†).toLinearMap)ᗮ = LinearMap.range (V t).toLinearMap := by
  ext ξ
  rw [Submodule.mem_orthogonal, V.mem_range_iff_rangeProj_eq_self]
  constructor
  · intro h
    have hker : ξ - V.rangeProj t ξ ∈ LinearMap.ker ((V t)†).toLinearMap := by
      rw [LinearMap.mem_ker]
      change ((V t)†) (ξ - V t (((V t)†) ξ)) = 0
      rw [((V t)†).map_sub, V.adjoint_apply_apply, sub_self]
    have hinner := h (ξ - V.rangeProj t ξ) hker
    have hproj : ⟪V.rangeProj t ξ, ξ - V.rangeProj t ξ⟫_ℂ = 0 := by
      change ⟪V t (((V t)†) ξ), ξ - V t (((V t)†) ξ)⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, ((V t)†).map_sub, V.adjoint_apply_apply,
        sub_self, inner_zero_right]
    have hself : ⟪ξ - V.rangeProj t ξ, ξ - V.rangeProj t ξ⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_eq_zero_symm.mp hinner, hproj, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm
  · rintro h η hη
    rw [← h, V.rangeProj_apply, ← ContinuousLinearMap.adjoint_inner_left]
    rw [LinearMap.mem_ker] at hη
    change ⟪((V t)†).toLinearMap η, ((V t)†) ξ⟫_ℂ = 0
    rw [hη, inner_zero_left]

private lemma ker_adjoint_mono (V : IsometricSemigroup H) {s t : ℝ≥0} (hst : s ≤ t) :
    LinearMap.ker ((V s)†).toLinearMap ≤ LinearMap.ker ((V t)†).toLinearMap := by
  intro ξ hξ
  rw [LinearMap.mem_ker] at hξ ⊢
  have ht : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
  change ((V t)†) ξ = 0
  rw [ht, V.adjoint_map_add]
  change ((V (t - s))†) (((V s)†).toLinearMap ξ) = 0
  rw [hξ, ((V (t - s))†).map_zero]

private lemma mem_iSup_ker_adjoint_iff (V : IsometricSemigroup H) {η : H} :
    η ∈ (⨆ s : ℝ≥0, LinearMap.ker ((V s)†).toLinearMap) ↔
      ∃ s : ℝ≥0, ((V s)†) η = 0 := by
  let U : Submodule ℂ H :=
    { carrier := {x : H | ∃ s : ℝ≥0, ((V s)†) x = 0}
      zero_mem' := ⟨0, ((V 0)†).map_zero⟩
      add_mem' := fun {x y} ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦
        ⟨max s₁ s₂, by
          have hx : ((V (max s₁ s₂))†) x = 0 :=
            V.ker_adjoint_mono (le_max_left s₁ s₂) hs₁
          have hy : ((V (max s₁ s₂))†) y = 0 :=
            V.ker_adjoint_mono (le_max_right s₁ s₂) hs₂
          rw [((V (max s₁ s₂))†).map_add, hx, hy, add_zero]⟩
      smul_mem' := fun c {x} ⟨s, hs⟩ ↦ ⟨s, by rw [((V s)†).map_smul, hs, smul_zero]⟩ }
  have hle : (⨆ s : ℝ≥0, LinearMap.ker ((V s)†).toLinearMap) = U := by
    apply le_antisymm
    · exact iSup_le fun s x hx ↦ ⟨s, hx⟩
    · rintro x ⟨s, hs⟩
      exact Submodule.mem_iSup_of_mem s hs
  rw [hle]
  rfl

/-- **Characterization of pure isometric semigroups**: $V$ is pure iff
$\bigcap_{t \ge 0} \mathrm{range}(V_t) = \{0\}$. -/
theorem isPure_iff_unitarySubspace_eq_bot (V : IsometricSemigroup H) :
    V.IsPure ↔ V.unitarySubspace = ⊥ := by
  constructor
  · intro hpure
    rw [eq_bot_iff]
    intro ξ hξ
    rw [Submodule.mem_bot]
    have hconst : ∀ t : ℝ≥0, V.rangeProj t ξ = ξ := V.mem_unitarySubspace_iff_rangeProj.mp hξ
    have htend := (V.isPure_iff_tendsto_rangeProj.mp hpure) ξ
    simp_rw [hconst] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend
  · intro hbot ξ
    let K := ⨆ s : ℝ≥0, LinearMap.ker ((V s)†).toLinearMap
    have hKperp : Kᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxU : x ∈ V.unitarySubspace := by
        rw [V.mem_unitarySubspace_iff]
        intro s
        rw [← V.ker_adjoint_orthogonal_eq_range s, Submodule.mem_orthogonal]
        intro u hu
        exact (Submodule.mem_orthogonal K x).mp hx u (Submodule.mem_iSup_of_mem s hu)
      rwa [hbot] at hxU
    have hdense : K.topologicalClosure = ⊤ := K.topologicalClosure_eq_top_iff.mpr hKperp
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : ξ ∈ closure (K : Set H) := by
      rw [← Submodule.topologicalClosure_coe, hdense]
      trivial
    obtain ⟨η, hηK, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
    obtain ⟨S, hS⟩ := V.mem_iSup_ker_adjoint_iff.mp hηK
    refine ⟨S, fun t ht ↦ ?_⟩
    have hηt : ((V t)†) η = 0 := V.ker_adjoint_mono ht hS
    rw [dist_zero_right]
    calc
      ‖((V t)†) ξ‖ = ‖((V t)†) (ξ - η)‖ := by rw [((V t)†).map_sub, hηt, sub_zero]
      _ ≤ ‖ξ - η‖ := V.norm_adjoint_apply_le t (ξ - η)
      _ = dist ξ η := (dist_eq_norm ξ η).symm
      _ < ε := hdist

end PurityAndUnitary

/-! ### Continuous-Time Wold Splitting into Pure and Unitary Semigroups -/

section WoldSplitting

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Forward invariance $V_t(H_\infty) \subseteq H_\infty$. -/
theorem unitarySubspace_mapsTo (V : IsometricSemigroup H) (t : ℝ≥0) :
    ∀ ξ ∈ V.unitarySubspace, V t ξ ∈ V.unitarySubspace := by
  intro ξ hξ
  rw [V.mem_unitarySubspace_iff] at hξ ⊢
  intro s
  by_cases hst : s ≤ t
  · refine ⟨V (t - s) ξ, ?_⟩
    have ht : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
    conv_rhs => rw [ht, V.map_add_apply]
    rfl
  · have hts : t ≤ s := le_of_not_ge hst
    obtain ⟨η, hη⟩ := hξ (s - t)
    refine ⟨η, ?_⟩
    have hs : s = t + (s - t) := (add_tsub_cancel_of_le hts).symm
    change V s η = V t ξ
    rw [hs, V.map_add_apply]
    exact congrArg (V t) hη

/-- Adjoint invariance $V_t^*(H_\infty) \subseteq H_\infty$. -/
theorem unitarySubspace_adjoint_mapsTo (V : IsometricSemigroup H) (t : ℝ≥0) :
    ∀ ξ ∈ V.unitarySubspace, ((V t)†) ξ ∈ V.unitarySubspace := by
  intro ξ hξ
  rw [V.mem_unitarySubspace_iff] at hξ ⊢
  intro s
  obtain ⟨η, hη⟩ := hξ (t + s)
  refine ⟨η, ?_⟩
  have h1 : V t (V s η) = ξ := by
    rw [← V.map_add_apply]
    exact hη
  have h2 := congrArg ((V t)†) h1
  rwa [V.adjoint_apply_apply] at h2

/-- Forward invariance $V_t(H_\infty^\perp) \subseteq H_\infty^\perp$. -/
theorem pureSubspace_mapsTo (V : IsometricSemigroup H) (t : ℝ≥0) :
    ∀ ξ ∈ V.pureSubspace, V t ξ ∈ V.pureSubspace := by
  intro ξ hξ
  rw [pureSubspace, Submodule.mem_orthogonal] at hξ ⊢
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hξ (((V t)†) y) (V.unitarySubspace_adjoint_mapsTo t y hy)

/-- Adjoint invariance $V_t^*(H_\infty^\perp) \subseteq H_\infty^\perp$. -/
theorem pureSubspace_adjoint_mapsTo (V : IsometricSemigroup H) (t : ℝ≥0) :
    ∀ ξ ∈ V.pureSubspace, ((V t)†) ξ ∈ V.pureSubspace := by
  intro ξ hξ
  rw [pureSubspace, Submodule.mem_orthogonal] at hξ ⊢
  intro y hy
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hξ (V t y) (V.unitarySubspace_mapsTo t y hy)

/-- Restriction of $V$ to its unitary subspace $H_\infty$ as an isometric semigroup. -/
def unitaryRestriction (V : IsometricSemigroup H) : IsometricSemigroup V.unitarySubspace where
  toFun t := (V t).restrict (V.unitarySubspace_mapsTo t)
  isometry' t := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro x
    exact V.norm_apply t x.1
  map_add' s t := by
    ext x
    exact V.map_add_apply s t x.1
  continuous_orbit' x := continuous_induced_rng.mpr (V.continuous_orbit x.1)

@[simp]
lemma coe_unitaryRestriction_apply (V : IsometricSemigroup H) (t : ℝ≥0)
    (x : V.unitarySubspace) : (V.unitaryRestriction t x : H) = V t x.1 := by rfl

/-- The restriction of $V$ to $H_\infty$ is a unitary semigroup. -/
theorem isUnitarySemigroup_unitaryRestriction (V : IsometricSemigroup H) :
    V.unitaryRestriction.IsUnitarySemigroup := by
  intro t ⟨x, hx⟩
  refine ⟨⟨((V t)†) x, V.unitarySubspace_adjoint_mapsTo t x hx⟩, Subtype.ext ?_⟩
  exact V.mem_unitarySubspace_iff_rangeProj.mp hx t

/-- Restriction of $V$ to its orthogonal complement $H_\infty^\perp$ as an isometric semigroup. -/
def pureRestriction (V : IsometricSemigroup H) : IsometricSemigroup V.pureSubspace where
  toFun t := (V t).restrict (V.pureSubspace_mapsTo t)
  isometry' t := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro x
    exact V.norm_apply t x.1
  map_add' s t := by
    ext x
    exact V.map_add_apply s t x.1
  continuous_orbit' x := continuous_induced_rng.mpr (V.continuous_orbit x.1)

@[simp]
lemma coe_pureRestriction_apply (V : IsometricSemigroup H) (t : ℝ≥0)
    (x : V.pureSubspace) : (V.pureRestriction t x : H) = V t x.1 := by rfl

/-- The restriction of $V$ to $H_\infty^\perp$ is a pure isometric semigroup. -/
theorem isPure_pureRestriction (V : IsometricSemigroup H) : V.pureRestriction.IsPure := by
  rw [isPure_iff_unitarySubspace_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hxU : x.1 ∈ V.unitarySubspace := by
    rw [V.mem_unitarySubspace_iff]
    intro t
    obtain ⟨y, hy⟩ := V.pureRestriction.mem_unitarySubspace_iff.mp hx t
    exact ⟨y.1, congrArg Subtype.val hy⟩
  have h0 : ⟪x.1, x.1⟫_ℂ = 0 := x.2 x.1 hxU
  exact Subtype.ext (inner_self_eq_zero.mp h0)

/-- Orthogonal Hilbert-space decomposition $H_\infty^\perp \oplus_2 H_\infty \simeq_{\ell i} H$. -/
def woldSplitEquiv (V : IsometricSemigroup H) :
    WithLp 2 (V.pureSubspace × V.unitarySubspace) ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun p ↦ (p.ofLp.1 : H) + (p.ofLp.2 : H)
      map_add' := fun p q ↦ by
        change (p.ofLp.1 : H) + (q.ofLp.1 : H) + ((p.ofLp.2 : H) + (q.ofLp.2 : H)) =
          ((p.ofLp.1 : H) + (p.ofLp.2 : H)) + ((q.ofLp.1 : H) + (q.ofLp.2 : H))
        abel
      map_smul' := fun c p ↦ by
        change c • (p.ofLp.1 : H) + c • (p.ofLp.2 : H) =
          c • ((p.ofLp.1 : H) + (p.ofLp.2 : H))
        rw [smul_add]
      norm_map' := fun p ↦ by
        change ‖(p.ofLp.1 : H) + (p.ofLp.2 : H)‖ = ‖p‖
        have horth : ⟪(p.ofLp.1 : H), (p.ofLp.2 : H)⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp
            ((Submodule.mem_orthogonal V.unitarySubspace (p.ofLp.1 : H)).mp
              p.ofLp.1.2 (p.ofLp.2 : H) p.ofLp.2.2)
        have hsq : ‖(p.ofLp.1 : H) + (p.ofLp.2 : H)‖ ^ 2 =
            ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
          simp only [sq]
          exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        have hlp : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 p
        nlinarith [norm_nonneg ((p.ofLp.1 : H) + (p.ofLp.2 : H)), norm_nonneg p] }
    (fun ξ ↦ by
      let u : V.unitarySubspace := V.unitarySubspace.orthogonalProjectionOnto ξ
      let w : V.pureSubspace :=
        ⟨ξ - (u : H), Submodule.sub_starProjection_mem_orthogonal ξ⟩
      refine ⟨WithLp.toLp 2 (w, u), ?_⟩
      change (ξ - (u : H)) + (u : H) = ξ
      exact sub_add_cancel ξ (u : H))

@[simp]
lemma woldSplitEquiv_apply (V : IsometricSemigroup H)
    (p : WithLp 2 (V.pureSubspace × V.unitarySubspace)) :
    V.woldSplitEquiv p = (p.ofLp.1 : H) + (p.ofLp.2 : H) := by rfl

/-- Continuous-time Wold intertwining: under `woldSplitEquiv`, $V_t$ acts block-diagonally as
`pureRestriction t ⊕ unitaryRestriction t`. -/
theorem woldSplitEquiv_intertwines (V : IsometricSemigroup H) (t : ℝ≥0)
    (p : WithLp 2 (V.pureSubspace × V.unitarySubspace)) :
    V t (V.woldSplitEquiv p) =
      V.woldSplitEquiv
        (WithLp.toLp 2 (V.pureRestriction t p.ofLp.1, V.unitaryRestriction t p.ofLp.2)) := by
  simp

end WoldSplitting

/-- Concrete rotation semigroup $t \mapsto e^{i \omega t} \mathrm{id}_{\mathbb{C}}$ on
$\mathbb{C}$. -/
def phaseSemigroup (ω : ℝ) : IsometricSemigroup ℂ where
  toFun t := Complex.exp (((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ
  isometry' t := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro z
    change ‖Complex.exp (((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I) * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro z
    change Complex.exp (((ω * ((s + t : ℝ≥0) : ℝ) : ℝ) : ℂ) * Complex.I) * z =
      Complex.exp (((ω * (s : ℝ) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I) * z)
    have hexp : Complex.exp (((ω * ((s + t : ℝ≥0) : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((ω * (s : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [NNReal.coe_add, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [hexp, mul_assoc]
  continuous_orbit' z := by
    change Continuous fun t : ℝ≥0 ↦ Complex.exp (((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I) * z
    refine Continuous.mul ?_ continuous_const
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul NNReal.continuous_coe)).mul
        continuous_const)

@[simp]
lemma phaseSemigroup_apply (ω : ℝ) (t : ℝ≥0) (z : ℂ) :
    phaseSemigroup ω t z = Complex.exp (((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I) * z := by rfl

/-- The phase semigroup on $\mathbb{C}$ is unitary for every $\omega \in \mathbb{R}$. -/
theorem isUnitarySemigroup_phaseSemigroup (ω : ℝ) :
    (phaseSemigroup ω).IsUnitarySemigroup := by
  intro t w
  refine ⟨Complex.exp (-(((ω * (t : ℝ) : ℝ) : ℂ) * Complex.I)) * w, ?_⟩
  simp [← mul_assoc, ← Complex.exp_add]

/-- The phase semigroup on $\mathbb{C}$ is not pure (`unitarySubspace = ⊤ ≠ ⊥`). -/
theorem not_isPure_phaseSemigroup (ω : ℝ) : ¬ (phaseSemigroup ω).IsPure := by
  rw [isPure_iff_unitarySubspace_eq_bot]
  intro hbot
  have h1 : (1 : ℂ) ∈ (phaseSemigroup ω).unitarySubspace := by
    rw [mem_unitarySubspace_iff]
    intro t
    exact isUnitarySemigroup_phaseSemigroup ω t 1
  rw [hbot, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end IsometricSemigroup

end CStarAlgebra
