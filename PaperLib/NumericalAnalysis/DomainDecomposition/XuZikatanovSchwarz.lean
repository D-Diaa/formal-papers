module

public import PaperLib.Analysis.InnerProductSpace.StrengthenedCauchySchwarz
public import PaperLib.Statistics.Semiparametric.AlternatingProjection
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Additive and Multiplicative Schwarz Subspace Correction (Xu–Zikatanov Theory)

Hilbert-space theory of additive and multiplicative Schwarz subspace correction methods on a
universe-polymorphic real Hilbert space `V` with a finite family of closed subspaces
`D.subspace : ι → Submodule ℝ V` satisfying `⨆ i : ι, D.subspace i = ⊤`, under standard Lean
axioms: Rayleigh bounds and symmetric condition number (`minRayleigh`, `maxRayleigh`,
`symmConditionNumber`, `symmMatrixRayleighBound`), `SubspaceDecomposition` projections and
predicates (`HasStableSplitting`, `HasStrengthenedCauchySchwarz`, `HasOrthogonalColoring`),
P.-L. Lions's variational identity and equivalence (`lions_variational_identity`,
`lions_stableSplitting_iff_minRayleigh`, `lions_optimalSplittingConstSq_eq_inv_minRayleigh`),
upper eigenvalue and condition number bounds (`additiveSchwarz_conditionNumber_le`),
multiplicative Schwarz contraction and von Neumann alternating projections rates, and concrete
witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped InnerProductSpace Topology Submodule

universe u v

namespace PaperLib.NumericalAnalysis.DomainDecomposition

/-! ### 1. Rayleigh Extremal Spectral Bounds and Symmetric Condition Number -/

section RayleighBounds

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def rayleighSet (T : V →L[ℝ] V) : Set ℝ :=
  {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ⟪T u, u⟫_ℝ}

private lemma rayleighSet_bddBelow (T : V →L[ℝ] V) : BddBelow (rayleighSet T) := by
  refine ⟨-‖T‖, ?_⟩; rintro r ⟨u, hu, rfl⟩
  have hle : |⟪T u, u⟫_ℝ| ≤ ‖T‖ := (abs_real_inner_le_norm (T u) u).trans
    ((mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg u)).trans_eq (by simp [hu]))
  linarith [neg_abs_le ⟪T u, u⟫_ℝ]

private lemma rayleighSet_bddAbove (T : V →L[ℝ] V) : BddAbove (rayleighSet T) := by
  refine ⟨‖T‖, ?_⟩; rintro r ⟨u, hu, rfl⟩
  exact (real_inner_le_norm (T u) u).trans
    ((mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg u)).trans_eq (by simp [hu]))

private lemma rayleighSet_nonempty [Nontrivial V] (T : V →L[ℝ] V) : (rayleighSet T).Nonempty :=
  let ⟨x, hx⟩ := exists_ne (0 : V)
  ⟨_, ‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne'], rfl⟩

private lemma rayleighSet_empty_of_subsingleton [Subsingleton V] (T : V →L[ℝ] V) :
    rayleighSet T = ∅ := by
  ext r; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨u, hu, -⟩; rw [Subsingleton.elim u 0, norm_zero] at hu; exact zero_ne_one hu

private lemma rayleighSet_inv_norm_sq_mem (T : V →L[ℝ] V) {u : V} (hu : u ≠ 0) :
    (‖u‖ ^ 2)⁻¹ * ⟪T u, u⟫_ℝ ∈ rayleighSet T :=
  ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne'], by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring⟩

/-- Minimum Rayleigh quotient of `T : V →L[ℝ] V` over `{u : V | ‖u‖ = 1}`. -/
noncomputable def minRayleigh (T : V →L[ℝ] V) : ℝ :=
  sInf {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ⟪T u, u⟫_ℝ}

/-- Definitional unfolding of `minRayleigh`. -/
theorem minRayleigh_def (T : V →L[ℝ] V) :
    minRayleigh T = sInf {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ⟪T u, u⟫_ℝ} := by rfl

/-- Lower quadratic-form bound `minRayleigh T * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ`. -/
theorem minRayleigh_mul_norm_sq_le (T : V →L[ℝ] V) (u : V) :
    minRayleigh T * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ := by
  by_cases hu : u = 0; · simp [hu]
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hle := csInf_le (rayleighSet_bddBelow T) (rayleighSet_inv_norm_sq_mem T hu)
  calc minRayleigh T * ‖u‖ ^ 2
      ≤ ((‖u‖ ^ 2)⁻¹ * ⟪T u, u⟫_ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hle hsq_pos.le
    _ = ⟪T u, u⟫_ℝ := by field_simp [hsq_pos.ne']

/-- Variational characterization of `minRayleigh T` on a nontrivial inner product space. -/
theorem le_minRayleigh_iff [Nontrivial V] (T : V →L[ℝ] V) {c : ℝ} :
    c ≤ minRayleigh T ↔ ∀ u : V, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ :=
  ⟨fun h u ↦ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖u‖)).trans (minRayleigh_mul_norm_sq_le T u),
   fun h ↦ by
     rw [minRayleigh_def]; refine le_csInf (rayleighSet_nonempty T) ?_
     rintro r ⟨u, hu, rfl⟩; simpa [hu] using h u⟩

/-- Nonnegativity of `minRayleigh T` for a positive operator `T`. -/
theorem minRayleigh_nonneg_of_isPositive {T : V →L[ℝ] V} (hT : T.IsPositive) :
    0 ≤ minRayleigh T := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · change 0 ≤ sInf (rayleighSet T); rw [rayleighSet_empty_of_subsingleton T, Real.sInf_empty]
  · exact (le_minRayleigh_iff T).2 fun u ↦ by simpa only [zero_mul] using hT.inner_nonneg_left u

/-- Monotonicity of `minRayleigh` under quadratic-form ordering. -/
theorem minRayleigh_mono {S T : V →L[ℝ] V} (hST : ∀ u : V, ⟪S u, u⟫_ℝ ≤ ⟪T u, u⟫_ℝ) :
    minRayleigh S ≤ minRayleigh T := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · change sInf (rayleighSet S) ≤ sInf (rayleighSet T)
    rw [rayleighSet_empty_of_subsingleton S, rayleighSet_empty_of_subsingleton T]
  · exact (le_minRayleigh_iff T).2 fun u ↦ (minRayleigh_mul_norm_sq_le S u).trans (hST u)

/-- Maximum Rayleigh quotient of `T : V →L[ℝ] V` over `{u : V | ‖u‖ = 1}`. -/
noncomputable def maxRayleigh (T : V →L[ℝ] V) : ℝ :=
  sSup {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ⟪T u, u⟫_ℝ}

/-- Definitional unfolding of `maxRayleigh`. -/
theorem maxRayleigh_def (T : V →L[ℝ] V) :
    maxRayleigh T = sSup {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ⟪T u, u⟫_ℝ} := by rfl

/-- Upper quadratic-form bound `⟪T u, u⟫_ℝ ≤ maxRayleigh T * ‖u‖ ^ 2`. -/
theorem inner_le_maxRayleigh_mul_norm_sq (T : V →L[ℝ] V) (u : V) :
    ⟪T u, u⟫_ℝ ≤ maxRayleigh T * ‖u‖ ^ 2 := by
  by_cases hu : u = 0; · simp [hu]
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hle := le_csSup (rayleighSet_bddAbove T) (rayleighSet_inv_norm_sq_mem T hu)
  calc ⟪T u, u⟫_ℝ = ((‖u‖ ^ 2)⁻¹ * ⟪T u, u⟫_ℝ) * ‖u‖ ^ 2 := by field_simp [hsq_pos.ne']
    _ ≤ maxRayleigh T * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hle hsq_pos.le

/-- Variational upper-bound characterization of `maxRayleigh T` on a nontrivial space. -/
theorem maxRayleigh_le_iff [Nontrivial V] (T : V →L[ℝ] V) {c : ℝ} :
    maxRayleigh T ≤ c ↔ ∀ u : V, ⟪T u, u⟫_ℝ ≤ c * ‖u‖ ^ 2 :=
  ⟨fun h u ↦ (inner_le_maxRayleigh_mul_norm_sq T u).trans (mul_le_mul_of_nonneg_right h
    (sq_nonneg ‖u‖)), fun h ↦ by
     rw [maxRayleigh_def]; refine csSup_le (rayleighSet_nonempty T) ?_
     rintro r ⟨u, hu, rfl⟩; simpa [hu] using h u⟩

/-- Ordering `minRayleigh T ≤ maxRayleigh T`. -/
theorem minRayleigh_le_maxRayleigh (T : V →L[ℝ] V) : minRayleigh T ≤ maxRayleigh T := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · change sInf (rayleighSet T) ≤ sSup (rayleighSet T)
    rw [rayleighSet_empty_of_subsingleton T, Real.sInf_empty, Real.sSup_empty]
  · obtain ⟨_, u, hu, _⟩ := rayleighSet_nonempty T
    have h1 := minRayleigh_mul_norm_sq_le T u; have h2 := inner_le_maxRayleigh_mul_norm_sq T u
    rw [hu, one_pow, mul_one] at h1 h2; exact h1.trans h2

/-- Polarization identity: for a positive operator `T`, `maxRayleigh T = ‖T‖`. -/
theorem maxRayleigh_eq_opNorm_of_isPositive {T : V →L[ℝ] V} (hT : T.IsPositive) :
    maxRayleigh T = ‖T‖ := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · have hT0 : T = 0 := by ext u; exact Subsingleton.elim (T u) 0
    rw [hT0, norm_zero]; change sSup (rayleighSet (0 : V →L[ℝ] V)) = 0
    rw [rayleighSet_empty_of_subsingleton _, Real.sSup_empty]
  · have hM_nonneg : 0 ≤ maxRayleigh T :=
      (minRayleigh_nonneg_of_isPositive hT).trans (minRayleigh_le_maxRayleigh T)
    refine le_antisymm ((maxRayleigh_le_iff T).2 fun u ↦ ?_)
      (T.opNorm_le_bound hM_nonneg fun x ↦ ?_)
    · calc ⟪T u, u⟫_ℝ ≤ ‖T u‖ * ‖u‖ := real_inner_le_norm (T u) u
        _ ≤ (‖T‖ * ‖u‖) * ‖u‖ := by gcongr; exact T.le_opNorm u
        _ = ‖T‖ * ‖u‖ ^ 2 := by ring
    · by_cases hx : T x = 0; · simp only [hx, norm_zero]; positivity
      by_cases hx0 : x = 0; · simp only [hx0, map_zero, norm_zero, mul_zero, le_refl]
      have hx_pos := norm_pos_iff.mpr hx0; have hTx_pos := norm_pos_iff.mpr hx
      let u : V := ‖x‖⁻¹ • x; let v : V := ‖T x‖⁻¹ • T x
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hTx_pos.ne']
      have hpol : 4 * ⟪T u, v⟫_ℝ = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := by
        have hsymm : ⟪T v, u⟫_ℝ = ⟪T u, v⟫_ℝ := by
          rw [hT.inner_left_eq_inner_right v u, real_inner_comm]
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, hsymm]; ring
      have hnorm_add : ‖u + v‖ ^ 2 ≤ 4 := by
        have hpar := parallelogram_law_with_norm ℝ u v
        have hle : ‖u + v‖ ^ 2 ≤ ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        rw [hpar, hu_norm, hv_norm] at hle; linarith
      have hle_pol : 4 * ⟪T u, v⟫_ℝ ≤ 4 * maxRayleigh T := by
        have h1 := inner_le_maxRayleigh_mul_norm_sq T (u + v)
        have h2 := hT.inner_nonneg_left (u - v); nlinarith
      have hval : ⟪T u, v⟫_ℝ = ‖T x‖ / ‖x‖ := by
        simp only [u, v, map_smul, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]; field_simp [hx_pos.ne', hTx_pos.ne']
      exact (div_le_iff₀ hx_pos).mp (by linarith : ‖T x‖ / ‖x‖ ≤ maxRayleigh T)

/-- Symmetric condition number `maxRayleigh T / minRayleigh T`. -/
noncomputable def symmConditionNumber (T : V →L[ℝ] V) : ℝ := maxRayleigh T / minRayleigh T

/-- Definitional unfolding of `symmConditionNumber`. -/
theorem symmConditionNumber_def (T : V →L[ℝ] V) :
    symmConditionNumber T = maxRayleigh T / minRayleigh T := by rfl

/-- Lower bound `1 ≤ symmConditionNumber T` when `0 < minRayleigh T`. -/
theorem one_le_symmConditionNumber {T : V →L[ℝ] V} (hmin : 0 < minRayleigh T) :
    1 ≤ symmConditionNumber T := by
  rw [symmConditionNumber_def, one_le_div hmin]; exact minRayleigh_le_maxRayleigh T

/-- Two-sided condition number bound from coercive lower and upper Rayleigh bounds. -/
theorem symmConditionNumber_le_of_bounds [Nontrivial V] {T : V →L[ℝ] V} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hlo : ∀ u : V, c_min * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ)
    (hhi : ∀ u : V, ⟪T u, u⟫_ℝ ≤ c_max * ‖u‖ ^ 2) :
    symmConditionNumber T ≤ c_max / c_min := by
  have hc_max : 0 ≤ c_max := by
    obtain ⟨_, u, hu, _⟩ := rayleighSet_nonempty T
    have ha := hlo u; have hb := hhi u; rw [hu, one_pow, mul_one] at ha hb
    exact hc_min.le.trans (ha.trans hb)
  rw [symmConditionNumber_def]
  exact div_le_div₀ hc_max ((maxRayleigh_le_iff T).2 hhi) hc_min ((le_minRayleigh_iff T).2 hlo)

private lemma inner_sq_le_mul_of_isPositive {A : V →L[ℝ] V} (hA : A.IsPositive) (x y : V) :
    ⟪A x, y⟫_ℝ ^ 2 ≤ ⟪A x, x⟫_ℝ * ⟪A y, y⟫_ℝ := by
  have hquad : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := fun t ↦ by
    have h0 := hA.inner_nonneg_left (x + t • y)
    have hsymm : ⟪A y, x⟫_ℝ = ⟪A x, y⟫_ℝ := by
      rw [hA.inner_left_eq_inner_right y x, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsymm] at h0; linarith
  by_cases hy : ⟪A y, y⟫_ℝ = 0
  · have hxy0 : ⟪A x, y⟫_ℝ = 0 := by
      by_contra hne
      have hspec := hquad (-(⟪A x, x⟫_ℝ +
        1) / (2 * ⟪A x, y⟫_ℝ)); rw [hy, mul_zero, add_zero] at hspec
      have : 2 * (-(⟪A x, x⟫_ℝ + 1) / (2 * ⟪A x, y⟫_ℝ)) * ⟪A x, y⟫_ℝ = -(⟪A x, x⟫_ℝ + 1) := by
        field_simp [hne]
      linarith
    simp [hxy0, hy]
  · have hy_pos := lt_of_le_of_ne (hA.inner_nonneg_left y) (Ne.symm hy)
    have hmul := mul_nonneg (hquad (-⟪A x, y⟫_ℝ / ⟪A y, y⟫_ℝ)) hy_pos.le
    have hid : (⟪A x, x⟫_ℝ + 2 * (-⟪A x, y⟫_ℝ / ⟪A y, y⟫_ℝ) * ⟪A x, y⟫_ℝ +
        (-⟪A x, y⟫_ℝ / ⟪A y, y⟫_ℝ) ^ 2 * ⟪A y, y⟫_ℝ) * ⟪A y, y⟫_ℝ =
        ⟪A x, x⟫_ℝ * ⟪A y, y⟫_ℝ - ⟪A x, y⟫_ℝ ^ 2 := by field_simp [hy_pos.ne']; ring
    linarith

private lemma norm_sq_le_opNorm_mul_inner_of_isPositive {A : V →L[ℝ] V} (hA : A.IsPositive)
    (x : V) : ‖A x‖ ^ 2 ≤ ‖A‖ * ⟪A x, x⟫_ℝ := by
  by_cases hx : A x = 0
  · calc ‖A x‖ ^ 2 = 0 := by rw [hx, norm_zero, zero_pow two_ne_zero]
      _ ≤ ‖A‖ * ⟪A x, x⟫_ℝ := mul_nonneg (norm_nonneg A) (hA.inner_nonneg_left x)
  have hcs := inner_sq_le_mul_of_isPositive hA x (A x); rw [real_inner_self_eq_norm_sq] at hcs
  have hupper : ⟪A (A x), A x⟫_ℝ ≤ ‖A‖ * ‖A x‖ ^ 2 := (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
  have hmul : ‖A x‖ ^ 2 * ‖A x‖ ^ 2 ≤ (‖A‖ * ⟪A x, x⟫_ℝ) * ‖A x‖ ^ 2 :=
    calc ‖A x‖ ^ 2 * ‖A x‖ ^ 2 = (‖A x‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ ⟪A x, x⟫_ℝ * ⟪A (A x), A x⟫_ℝ := hcs
      _ ≤ ⟪A x, x⟫_ℝ * (‖A‖ * ‖A x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hupper (hA.inner_nonneg_left x)
      _ = (‖A‖ * ⟪A x, x⟫_ℝ) * ‖A x‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Exact inverse operator-norm identity `‖e.symm‖ = (minRayleigh T)⁻¹`. -/
theorem opNorm_symm_eq_inv_minRayleigh [Nontrivial V] [CompleteSpace V] {T : V →L[ℝ] V}
    (e : V ≃L[ℝ] V) (he : e.toContinuousLinearMap = T) (hT : IsSelfAdjoint T)
    {α : ℝ} (hα : 0 < α) (hcoerc : ∀ u : V, α * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ) :
    ‖e.symm.toContinuousLinearMap‖ = (minRayleigh T)⁻¹ := by
  have hmin_pos : 0 < minRayleigh T := hα.trans_le ((le_minRayleigh_iff T).2 hcoerc)
  have hTpos : T.IsPositive := (ContinuousLinearMap.isPositive_iff' T).mpr ⟨hT, fun u ↦
    (mul_nonneg hα.le (sq_nonneg ‖u‖)).trans (hcoerc u)⟩
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hmin_pos.le) fun y ↦ ?_
    let x : V := e.symm y; have hTx : T x = y := by rw [← he]; exact e.apply_symm_apply y
    by_cases hx0 : x = 0; · change ‖x‖ ≤ (minRayleigh T)⁻¹ * ‖y‖; rw [hx0, norm_zero]; positivity
    have hlow : minRayleigh T * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ :=
      (minRayleigh_mul_norm_sq_le T x).trans (hTx ▸ real_inner_le_norm y x)
    have h1 := le_of_mul_le_mul_right (by nlinarith : (minRayleigh T * ‖x‖) * ‖x‖ ≤ ‖y‖ * ‖x‖)
      (norm_pos_iff.mpr hx0)
    change ‖x‖ ≤ (minRayleigh T)⁻¹ * ‖y‖
    rw [← div_eq_inv_mul]; exact (le_div_iff₀' hmin_pos).mpr h1
  · by_contra! hlt
    let μ := minRayleigh T; let A : V →L[ℝ] V := T - μ • ContinuousLinearMap.id ℝ V
    have hAsymm : A.IsSymmetric := fun u v ↦ by
      change ⟪T u - μ • u, v⟫_ℝ = ⟪u, T v - μ • v⟫_ℝ
      rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hTpos.inner_left_eq_inner_right u v]
    have hApos : A.IsPositive := (ContinuousLinearMap.isPositive_iff' A).mpr ⟨hAsymm.isSelfAdjoint,
      fun u ↦ by simp only [A, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        real_inner_smul_left,
          real_inner_self_eq_norm_sq]; linarith [minRayleigh_mul_norm_sq_le T u]⟩
    have hinv_pos : 0 < ‖e.symm.toContinuousLinearMap‖ := by
      by_contra! h0; obtain ⟨_, u, hu, _⟩ := rayleighSet_nonempty T
      have h2 : e.symm.toContinuousLinearMap (T u) = 0 := by rw [norm_le_zero_iff.mp h0, zero_apply]
      have hu_eq : u = e.symm.toContinuousLinearMap (T u) := by
        rw [← he]; exact (e.symm_apply_apply u).symm
      rw [← hu_eq] at h2; rw [h2, norm_zero] at hu; exact zero_ne_one hu
    have hgap : 0 < 1 - ‖e.symm.toContinuousLinearMap‖ * μ := by
      have hmul := mul_lt_mul_of_pos_right hlt hmin_pos; rw [inv_mul_cancel₀ hmin_pos.ne'] at hmul
      linarith
    let ε : ℝ := if ‖A‖ = 0 then 1
      else ((1 - ‖e.symm.toContinuousLinearMap‖ * μ) / (2 * ‖e.symm.toContinuousLinearMap‖)) ^ 2 /
        ‖A‖
    have hε_pos : 0 < ε := by by_cases hA0 : ‖A‖ = 0 <;> [simp [ε, hA0]; positivity]
    obtain ⟨_, ⟨u, hu, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (rayleighSet_nonempty T)
      (show minRayleigh T < μ + ε by linarith)
    have hAu_inner : ⟪A u, u⟫_ℝ < ε := by
      simp only [A, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]; linarith
    have hAu_le := Real.le_sqrt_of_sq_le ((norm_sq_le_opNorm_mul_inner_of_isPositive hApos u).trans
      (mul_le_mul_of_nonneg_left hAu_inner.le (norm_nonneg A)))
    have hTu_le : ‖T u‖ ≤ μ + Real.sqrt (‖A‖ * ε) :=
      calc ‖T u‖ = ‖μ • u + A u‖ := by simp [A]
        _ ≤ ‖μ • u‖ + ‖A u‖ := norm_add_le _ _
        _ = μ + ‖A u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmin_pos, hu, mul_one]
        _ ≤ μ + Real.sqrt (‖A‖ * ε) := by linarith
    have h1_le : 1 ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T u‖ :=
      calc 1 = ‖u‖ := hu.symm
        _ = ‖e.symm.toContinuousLinearMap (T u)‖ := by
          congr 1; rw [← he]; exact (e.symm_apply_apply u).symm
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T u‖ := e.symm.toContinuousLinearMap.le_opNorm _
    have hprod_lt : ‖e.symm.toContinuousLinearMap‖ * (μ + Real.sqrt (‖A‖ * ε)) < 1 := by
      by_cases hA0 : ‖A‖ = 0
      · simp only [hA0, zero_mul, Real.sqrt_zero, add_zero]; linarith
      · have hsqrt : Real.sqrt (‖A‖ * ε) =
            (1 - ‖e.symm.toContinuousLinearMap‖ * μ) / (2 * ‖e.symm.toContinuousLinearMap‖) := by
          simp only [ε, hA0, ↓reduceIte]; rw [mul_div_cancel₀ _ hA0, Real.sqrt_sq (by positivity)]
        have hcalc : ‖e.symm.toContinuousLinearMap‖ *
            ((1 - ‖e.symm.toContinuousLinearMap‖ * μ) / (2 * ‖e.symm.toContinuousLinearMap‖)) =
            (1 - ‖e.symm.toContinuousLinearMap‖ * μ) / 2 := by field_simp [hinv_pos.ne']
        rw [hsqrt, mul_add, hcalc]; linarith
    linarith [mul_le_mul_of_nonneg_left hTu_le (norm_nonneg e.symm.toContinuousLinearMap)]

/-- Operator-norm characterization `symmConditionNumber T = ‖T‖ * ‖e.symm‖`. -/
theorem symmConditionNumber_eq_opNorm_mul_inv [CompleteSpace V] {T : V →L[ℝ] V}
    (e : V ≃L[ℝ] V) (he : e.toContinuousLinearMap = T) (hT : IsSelfAdjoint T)
    {α : ℝ} (hα : 0 < α) (hcoerc : ∀ u : V, α * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ) :
    symmConditionNumber T = ‖T‖ * ‖e.symm.toContinuousLinearMap‖ := by
  have hTpos : T.IsPositive := (ContinuousLinearMap.isPositive_iff' T).mpr ⟨hT, fun u ↦
    (mul_nonneg hα.le (sq_nonneg ‖u‖)).trans (hcoerc u)⟩
  rcases subsingleton_or_nontrivial V with hsub | _
  · have hT0 : T = 0 := by ext u; exact Subsingleton.elim (T u) 0
    rw [symmConditionNumber_def]; change sSup (rayleighSet T) / sInf (rayleighSet T) = _
    rw [rayleighSet_empty_of_subsingleton T, Real.sSup_empty, Real.sInf_empty, zero_div, hT0,
      norm_zero, zero_mul]
  · rw [symmConditionNumber_def, maxRayleigh_eq_opNorm_of_isPositive hTpos,
      opNorm_symm_eq_inv_minRayleigh e he hT hα hcoerc, div_eq_mul_inv]

end RayleighBounds

section MatrixRayleigh

variable {ι : Type v} [Fintype ι]

private def matrixRayleighSet (E : Matrix ι ι ℝ) : Set ℝ :=
  {r : ℝ | ∃ x : ι → ℝ, ∑ i, x i ^ 2 = 1 ∧ r = ∑ i, ∑ j, E i j * x i * x j}

private lemma matrixRayleighSet_bddAbove (E : Matrix ι ι ℝ) : BddAbove (matrixRayleighSet E) := by
  refine ⟨∑ i, ∑ j, |E i j|, ?_⟩; rintro r ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hb : ∀ k, |x k| ≤ 1 := fun k ↦ abs_le.mpr (abs_le_of_sq_le_sq'
    ((Finset.single_le_sum (fun m _ ↦ sq_nonneg (x m)) (Finset.mem_univ k)).trans_eq
      (by rw [hx, one_pow])) zero_le_one)
  calc E i j * x i * x j ≤ |E i j * x i * x j| := le_abs_self _
    _ = |E i j| * |x i| * |x j| := by simp only [abs_mul]
    _ ≤ |E i j| * 1 * 1 := by gcongr <;> [exact hb i; exact hb j]
    _ = |E i j| := by ring

private lemma matrixRayleighSet_empty_of_isEmpty (h : ¬ Nonempty ι) (E : Matrix ι ι ℝ) :
    matrixRayleighSet E = ∅ := by
  ext r; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, -⟩; have hsum : ∑ i, x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ (h ⟨i⟩).elim
  linarith

/-- Maximum Rayleigh quotient of a real matrix `E : Matrix ι ι ℝ` over unit vectors in `ℝ^ι`. -/
noncomputable def symmMatrixRayleighBound (E : Matrix ι ι ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ι → ℝ, ∑ i, x i ^ 2 = 1 ∧ r = ∑ i, ∑ j, E i j * x i * x j}

/-- Definitional unfolding of `symmMatrixRayleighBound`. -/
theorem symmMatrixRayleighBound_def (E : Matrix ι ι ℝ) :
    symmMatrixRayleighBound E =
      sSup {r : ℝ | ∃ x : ι → ℝ, ∑ i, x i ^ 2 = 1 ∧ r = ∑ i, ∑ j, E i j * x i * x j} := by rfl

/-- Quadratic-form upper bound controlled by `symmMatrixRayleighBound E`. -/
theorem quadForm_le_symmMatrixRayleighBound (E : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, E i j * x i * x j ≤ symmMatrixRayleighBound E * ∑ i, x i ^ 2 := by
  by_cases h0 : ∑ i, x i ^ 2 = 0
  · have hx0 : ∀ i : ι, x i = 0 := fun i ↦ sq_eq_zero_iff.mp (le_antisymm
      (h0 ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)) (sq_nonneg _))
    simp [hx0]
  have hsum_pos := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (Ne.symm h0)
  let s : ℝ := Real.sqrt (∑ i, x i ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  have hs_sq : s ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hsum_pos.le
  let y : ι → ℝ := fun i ↦ x i / s
  have hy : ∑ i, y i ^ 2 = 1 := by simp only [y, div_pow, ← Finset.sum_div, hs_sq, div_self h0]
  have hle := le_csSup (matrixRayleighSet_bddAbove E) ⟨y, hy, rfl⟩
  have hscale : ∑ i, ∑ j, E i j * x i * x j = s ^ 2 * ∑ i, ∑ j, E i j * y i * y j := by
    simp only [y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp [hs_pos.ne']
  rw [hscale, hs_sq, mul_comm]; exact mul_le_mul_of_nonneg_right hle hsum_pos.le

/-- Nonnegativity of `symmMatrixRayleighBound E` for entrywise nonnegative `E`. -/
theorem symmMatrixRayleighBound_nonneg {E : Matrix ι ι ℝ} (hE : ∀ i j, 0 ≤ E i j) :
    0 ≤ symmMatrixRayleighBound E := by
  by_cases hne : Nonempty ι
  · classical
    obtain ⟨i₀⟩ := hne
    let x : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
    exact (hE i₀ i₀).trans (le_csSup (matrixRayleighSet_bddAbove E) ⟨x, by simp [x], by simp [x]⟩)
  · rw [symmMatrixRayleighBound_def]; change 0 ≤ sSup (matrixRayleighSet E)
    rw [matrixRayleighSet_empty_of_isEmpty hne E, Real.sSup_empty]

/-- Variational characterization of `symmMatrixRayleighBound E` for nonempty `ι`. -/
theorem symmMatrixRayleighBound_le_iff [Nonempty ι] (E : Matrix ι ι ℝ) {c : ℝ} :
    symmMatrixRayleighBound E ≤ c ↔
      ∀ x : ι → ℝ, ∑ i, ∑ j, E i j * x i * x j ≤ c * ∑ i, x i ^ 2 := by
  refine ⟨fun h x ↦ (quadForm_le_symmMatrixRayleighBound E x).trans
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))), fun h ↦ ?_⟩
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [symmMatrixRayleighBound_def]
  refine csSup_le ⟨_, fun i ↦ if i = i₀ then 1 else 0, by simp, rfl⟩ ?_
  rintro r ⟨x, hx, rfl⟩; simpa [hx] using h x

private lemma sum_matrix_mul_abs_le_rowSum {E : Matrix ι ι ℝ}
    (hsymm : ∀ i j, E i j = E j i) (hnn : ∀ i j, 0 ≤ E i j) {ρ : ℝ}
    (hrow : ∀ i, ∑ j, E i j ≤ ρ) (a b : ι → ℝ) :
    ∑ i, ∑ j, E i j * |a i| * |b j| ≤
      ρ * Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ j, b j ^ 2) := by
  set A := Real.sqrt (∑ i, a i ^ 2); set B := Real.sqrt (∑ j, b j ^ 2)
  have hA_sq : A ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∑ j, b j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hzero : ∀ (c : ι → ℝ) (C : ℝ), C ^ 2 = ∑ i, c i ^ 2 → C = 0 → ∀ i, c i = 0 :=
    fun c C hsq hC0 i ↦ sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ i)).trans_eq
        (by rw [← hsq, hC0, zero_pow two_ne_zero])) (sq_nonneg _)
  by_cases hA0 : A = 0; · simp [hzero a A hA_sq hA0, hA0]
  by_cases hB0 : B = 0; · simp [hzero b B hB_sq hB0, hB0]
  have hA_pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
  have hB_pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
  have ham : ∀ i j, E i j * |a i| * |b j| ≤
      (A * B) * ((1 / 2 : ℝ) * (E i j * (a i / A) ^ 2 + E i j * (b j / B) ^ 2)) := fun i j ↦ by
    have h1 : (|a i| / A) * (|b j| / B) ≤ (1 / 2 : ℝ) * ((a i / A) ^ 2 + (b j / B) ^ 2) := by
      have := sq_nonneg (|a i| / A - |b j| / B)
      simp only [sub_sq, div_pow, sq_abs] at this; rw [div_pow, div_pow]; linarith
    calc E i j * |a i| * |b j| = (A * B) * (E i j * ((|a i| / A) * (|b j| / B))) := by
          field_simp [hA_pos.ne', hB_pos.ne']
      _ ≤ (A * B) * (E i j * ((1 / 2 : ℝ) * ((a i / A) ^ 2 + (b j / B) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hnn i j))
            (mul_nonneg hA_pos.le hB_pos.le)
      _ = (A * B) * ((1 / 2 : ℝ) * (E i j * (a i / A) ^ 2 + E i j * (b j / B) ^ 2)) := by ring
  have hdiag : ∀ (M : Matrix ι ι ℝ), (∀ i, ∑ j, M i j ≤ ρ) → ∀ (c : ι → ℝ) (C : ℝ),
      0 < C → C ^ 2 = ∑ i, c i ^ 2 → ∑ i, ∑ j, M i j * (c i / C) ^ 2 ≤ ρ :=
    fun M hM c C hC hCsq ↦
      calc ∑ i, ∑ j, M i j * (c i / C) ^ 2 = ∑ i, (∑ j, M i j) * (c i / C) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ i, ρ * (c i / C) ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
        _ = ρ * ((∑ i, c i ^ 2) / C ^ 2) := by
          rw [← Finset.mul_sum]; simp_rw [div_pow, ← Finset.sum_div]
        _ = ρ := by rw [← hCsq, div_self (pow_ne_zero 2 hC.ne'), mul_one]
  calc ∑ i, ∑ j, E i j * |a i| * |b j|
      ≤ ∑ i, ∑ j, (A * B) * ((1 / 2 : ℝ) * (E i j * (a i / A) ^ 2 + E i j * (b j / B) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ham i j
    _ = (A * B) * ((1 / 2 : ℝ) *
          (∑ i, ∑ j, E i j * (a i / A) ^ 2 + ∑ j, ∑ i, E j i * (b j / B) ^ 2)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j ↦ E i j * (b j / B) ^ 2)]
        congr 3; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsymm]
    _ ≤ (A * B) * ((1 / 2 : ℝ) * (ρ + ρ)) := by
        gcongr
        · exact hdiag E hrow a A hA_pos hA_sq
        · exact hdiag E hrow b B hB_pos hB_sq
    _ = ρ * A * B := by ring

/-- Symmetric row-sum (AM–GM) upper bound on `symmMatrixRayleighBound E`. -/
theorem symmMatrixRayleighBound_le_of_rowSum_le {E : Matrix ι ι ℝ}
    (hsymm : ∀ i j, E i j = E j i) (hnn : ∀ i j, 0 ≤ E i j) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j, E i j ≤ ρ) : symmMatrixRayleighBound E ≤ ρ := by
  by_cases hne : Nonempty ι
  · rw [symmMatrixRayleighBound_le_iff E]; intro x
    calc ∑ i, ∑ j, E i j * x i * x j
        ≤ ∑ i, ∑ j, E i j * |x i| * |x j| := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
          fun j _ ↦ (le_abs_self _).trans_eq (by simp [abs_mul, abs_of_nonneg (hnn i j)])
      _ ≤ ρ * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, x j ^ 2) :=
          sum_matrix_mul_abs_le_rowSum hsymm hnn hrow x x
      _ = ρ * ∑ i, x i ^ 2 := by
          rw [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  · rw [symmMatrixRayleighBound_def]; change sSup (matrixRayleighSet E) ≤ ρ
    rw [matrixRayleighSet_empty_of_isEmpty hne E, Real.sSup_empty]; exact hρ

end MatrixRayleigh

/-! ### 2. Subspace Decomposition Carrier, Projections, and Predicates -/

section SubspaceDecompositionDef

/-- A decomposition of a real inner product space `V` into closed subspaces spanning `V`. -/
@[ext]
structure SubspaceDecomposition (ι : Type v) (V : Type u)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The indexed family of subspaces. -/
  subspace : ι → Submodule ℝ V
  /-- Closedness of each subspace in `V`. -/
  isClosed : ∀ i : ι, IsClosed (subspace i : Set V)
  /-- Algebraic spanning condition `⨆ i, subspace i = ⊤` (`V = ∑ i, V_i` when `ι` is finite). -/
  iSup_eq_top : ⨆ i : ι, subspace i = ⊤

namespace SubspaceDecomposition

variable {ι : Type v} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Projections

variable [CompleteSpace V]

/-- Canonical orthogonal projection `V →L[ℝ] V` onto `D.subspace i`. -/
noncomputable def proj (D : SubspaceDecomposition ι V) (i : ι) : V →L[ℝ] V :=
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  (D.subspace i).starProjection

/-- Definitional unfolding of `SubspaceDecomposition.proj`. -/
theorem proj_def (D : SubspaceDecomposition ι V) (i : ι) :
    D.proj i = have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
      (D.subspace i).starProjection := by rfl

/-- Agreement of `D.proj i` with `(D.subspace i).starProjection`. -/
theorem proj_eq_starProjection (D : SubspaceDecomposition ι V) (i : ι)
    [(D.subspace i).HasOrthogonalProjection] :
    D.proj i = (D.subspace i).starProjection := by rw [proj_def]

/-- Range membership `D.proj i u ∈ D.subspace i`. -/
@[simp]
theorem proj_mem (D : SubspaceDecomposition ι V) (i : ι) (u : V) : D.proj i u ∈ D.subspace i := by
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  exact (D.subspace i).starProjection_apply_mem u

/-- Fixed-point property on `D.subspace i`. -/
theorem proj_apply_of_mem (D : SubspaceDecomposition ι V) {i : ι} {u : V}
    (hu : u ∈ D.subspace i) : D.proj i u = u := by
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  exact (D.subspace i).starProjection_eq_self_iff.mpr hu

/-- Idempotence `D.proj i ∘L D.proj i = D.proj i`. -/
@[simp]
theorem proj_comp_self (D : SubspaceDecomposition ι V) (i : ι) :
    D.proj i ∘L D.proj i = D.proj i := by ext u; exact D.proj_apply_of_mem (D.proj_mem i u)

/-- Symmetry `⟪D.proj i u, v⟫_ℝ = ⟪u, D.proj i v⟫_ℝ`. -/
theorem inner_proj_left (D : SubspaceDecomposition ι V) (i : ι) (u v : V) :
    ⟪D.proj i u, v⟫_ℝ = ⟪u, D.proj i v⟫_ℝ := by
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  exact (D.subspace i).inner_starProjection_left_eq_right u v

/-- Self-adjointness of `D.proj i`. -/
theorem proj_isSelfAdjoint (D : SubspaceDecomposition ι V) (i : ι) : IsSelfAdjoint (D.proj i) := by
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  exact (D.subspace i).starProjection_isSymmetric.isSelfAdjoint

/-- Variational inner-product characterization `⟪D.proj i u, v⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem inner_proj_eq_of_mem (D : SubspaceDecomposition ι V) {i : ι} (u : V) {v : V}
    (hv : v ∈ D.subspace i) : ⟪D.proj i u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [D.inner_proj_left, D.proj_apply_of_mem hv]

/-- Energy identity `⟪D.proj i u, u⟫_ℝ = ‖D.proj i u‖ ^ 2`. -/
theorem proj_inner_self (D : SubspaceDecomposition ι V) (i : ι) (u : V) :
    ⟪D.proj i u, u⟫_ℝ = ‖D.proj i u‖ ^ 2 := by
  rw [real_inner_comm, ← D.inner_proj_eq_of_mem u (D.proj_mem i u), real_inner_self_eq_norm_sq]

/-- Operator-norm bound `‖D.proj i‖ ≤ 1`. -/
theorem proj_norm_le (D : SubspaceDecomposition ι V) (i : ι) : ‖D.proj i‖ ≤ 1 := by
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  exact (D.subspace i).starProjection_norm_le

/-- Pointwise non-expansiveness `‖D.proj i u‖ ≤ ‖u‖`. -/
theorem norm_proj_apply_le (D : SubspaceDecomposition ι V) (i : ι) (u : V) :
    ‖D.proj i u‖ ≤ ‖u‖ := by
  have : CompleteSpace (D.subspace i) := (D.isClosed i).completeSpace_coe
  exact (D.subspace i).norm_starProjection_apply_le u

/-- Positivity of `D.proj i`. -/
theorem proj_isPositive (D : SubspaceDecomposition ι V) (i : ι) : (D.proj i).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' (D.proj i)).mpr
    ⟨D.proj_isSelfAdjoint i, fun u ↦ by rw [D.proj_inner_self]; exact sq_nonneg _⟩

/-- The additive Schwarz operator `P_ad = ∑ i, D.proj i`. -/
noncomputable def additiveSchwarzOp [Fintype ι] (D : SubspaceDecomposition ι V) : V →L[ℝ] V :=
  ∑ i : ι, D.proj i

/-- Definitional unfolding of `SubspaceDecomposition.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_def [Fintype ι] (D : SubspaceDecomposition ι V) :
    D.additiveSchwarzOp = ∑ i : ι, D.proj i := by rfl

/-- Pointwise evaluation `D.additiveSchwarzOp u = ∑ i, D.proj i u`. -/
@[simp]
theorem additiveSchwarzOp_apply [Fintype ι] (D : SubspaceDecomposition ι V) (u : V) :
    D.additiveSchwarzOp u = ∑ i : ι, D.proj i u := by simp [additiveSchwarzOp_def]

/-- Self-adjointness of `D.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_isSelfAdjoint [Fintype ι] (D : SubspaceDecomposition ι V) :
    IsSelfAdjoint D.additiveSchwarzOp := by
  have hsymm : D.additiveSchwarzOp.IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, D.additiveSchwarzOp_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ D.inner_proj_left i u v
  exact hsymm.isSelfAdjoint

/-- Energy identity `⟪D.additiveSchwarzOp u, u⟫_ℝ = ∑ i, ‖D.proj i u‖ ^ 2`. -/
theorem additiveSchwarzOp_inner_self [Fintype ι] (D : SubspaceDecomposition ι V) (u : V) :
    ⟪D.additiveSchwarzOp u, u⟫_ℝ = ∑ i : ι, ‖D.proj i u‖ ^ 2 := by
  rw [additiveSchwarzOp_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ D.proj_inner_self i u

/-- Positivity of `D.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_isPositive [Fintype ι] (D : SubspaceDecomposition ι V) :
    D.additiveSchwarzOp.IsPositive :=
  (additiveSchwarzOp_def D).symm ▸
    ContinuousLinearMap.isPositive_sum Finset.univ fun i _ ↦ D.proj_isPositive i

/-- Kernel triviality `D.additiveSchwarzOp u = 0 ↔ u = 0`. -/
theorem additiveSchwarzOp_eq_zero_iff [Fintype ι] (D : SubspaceDecomposition ι V) (u : V) :
    D.additiveSchwarzOp u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hsum : ∑ i : ι, ‖D.proj i u‖ ^ 2 = 0 := by
    rw [← D.additiveSchwarzOp_inner_self u, h, inner_zero_left]
  have hproj0 : ∀ i : ι, D.proj i u = 0 := fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (hsum ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖D.proj j u‖) (Finset.mem_univ i))
    (sq_nonneg _)))
  have horth : u ∈ ⨅ i : ι, (D.subspace i)ᗮ := by
    rw [Submodule.mem_iInf]; intro i v hv
    rw [real_inner_comm, ← D.inner_proj_eq_of_mem u hv, hproj0 i, inner_zero_left]
  rwa [Submodule.iInf_orthogonal, D.iSup_eq_top, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at horth

/-- Injectivity of `D.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_injective [Fintype ι] (D : SubspaceDecomposition ι V) :
    Function.Injective D.additiveSchwarzOp :=
  (injective_iff_map_eq_zero D.additiveSchwarzOp).2 fun u ↦ (D.additiveSchwarzOp_eq_zero_iff u).mp

end Projections

section Predicates

/-- Stable splitting with constant `C₀ > 0`. -/
def HasStableSplitting [Fintype ι] (D : SubspaceDecomposition ι V) (C₀ : ℝ) : Prop :=
  0 < C₀ ∧ ∀ u : V, ∃ w : ι → V,
    (∀ i, w i ∈ D.subspace i) ∧ u = ∑ i, w i ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2

/-- Definitional unfolding of `SubspaceDecomposition.HasStableSplitting`. -/
theorem hasStableSplitting_def [Fintype ι] (D : SubspaceDecomposition ι V) (C₀ : ℝ) :
    D.HasStableSplitting C₀ = (0 < C₀ ∧ ∀ u : V, ∃ w : ι → V,
      (∀ i, w i ∈ D.subspace i) ∧ u = ∑ i, w i ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) := by rfl

/-- Equivalence characterization of `SubspaceDecomposition.HasStableSplitting`. -/
theorem hasStableSplitting_iff [Fintype ι] (D : SubspaceDecomposition ι V) (C₀ : ℝ) :
    D.HasStableSplitting C₀ ↔ 0 < C₀ ∧ ∀ u : V, ∃ w : ι → V,
      (∀ i, w i ∈ D.subspace i) ∧ u = ∑ i, w i ∧ ∑ i, ‖w i‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2 := Iff.rfl

/-- Monotonicity of `HasStableSplitting` in `C₀`. -/
theorem HasStableSplitting.mono [Fintype ι] {D : SubspaceDecomposition ι V} {C₀ C₁ : ℝ}
    (hS : D.HasStableSplitting C₀) (hC : C₀ ≤ C₁) : D.HasStableSplitting C₁ :=
  ⟨hS.1.trans_le hC, fun u ↦ let ⟨w, hm, hs, hb⟩ := hS.2 u; ⟨w, hm, hs,
    hb.trans (mul_le_mul_of_nonneg_right (by nlinarith [hS.1]) (sq_nonneg ‖u‖))⟩⟩

/-- Strengthened Cauchy–Schwarz condition with symmetric nonnegative interaction matrix `E`. -/
def HasStrengthenedCauchySchwarz (D : SubspaceDecomposition ι V) (E : Matrix ι ι ℝ) : Prop :=
  (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧
    ∀ i j, ∀ u ∈ D.subspace i, ∀ v ∈ D.subspace j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖

/-- Definitional unfolding of `SubspaceDecomposition.HasStrengthenedCauchySchwarz`. -/
theorem hasStrengthenedCauchySchwarz_def (D : SubspaceDecomposition ι V) (E : Matrix ι ι ℝ) :
    D.HasStrengthenedCauchySchwarz E = ((∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧
      ∀ i j, ∀ u ∈ D.subspace i, ∀ v ∈ D.subspace j,
        |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖) := by rfl

/-- Characterization of `HasStrengthenedCauchySchwarz E` via
`Submodule.strengthenedCauchySchwarzConst`. -/
theorem hasStrengthenedCauchySchwarz_iff (D : SubspaceDecomposition ι V) (E : Matrix ι ι ℝ) :
    D.HasStrengthenedCauchySchwarz E ↔ (∀ i j, E i j = E j i) ∧ (∀ i j, 0 ≤ E i j) ∧
      ∀ i j, (D.subspace i).strengthenedCauchySchwarzConst (D.subspace j) ≤ E i j :=
  ⟨fun ⟨hs, hn, hb⟩ ↦ ⟨hs, hn, fun i j ↦
      ((D.subspace i).strengthenedCauchySchwarzConst_le_iff (D.subspace j) (hn i j)).2 (hb i j)⟩,
   fun ⟨hs, hn, hb⟩ ↦ ⟨hs, hn, fun i j ↦
      ((D.subspace i).strengthenedCauchySchwarzConst_le_iff (D.subspace j) (hn i j)).1 (hb i j)⟩⟩

/-- Canonical strengthened Cauchy–Schwarz matrix `E i j = γ(D.subspace i, D.subspace j)`. -/
theorem hasStrengthenedCauchySchwarz_canonical (D : SubspaceDecomposition ι V) :
    D.HasStrengthenedCauchySchwarz
      (Matrix.of fun i j ↦ (D.subspace i).strengthenedCauchySchwarzConst (D.subspace j)) :=
  (hasStrengthenedCauchySchwarz_iff D _).2
    ⟨fun _ _ ↦ Submodule.strengthenedCauchySchwarzConst_comm _ _,
     fun _ _ ↦ Submodule.strengthenedCauchySchwarzConst_nonneg _ _, fun _ _ ↦ le_rfl⟩

/-- Orthogonal `n_c`-coloring of `D`. -/
def HasOrthogonalColoring (D : SubspaceDecomposition ι V) (n_c : ℕ) : Prop :=
  ∃ color : ι → Fin n_c, ∀ i j, color i = color j → i ≠ j → D.subspace i ⟂ D.subspace j

/-- Definitional unfolding of `SubspaceDecomposition.HasOrthogonalColoring`. -/
theorem hasOrthogonalColoring_def (D : SubspaceDecomposition ι V) (n_c : ℕ) :
    D.HasOrthogonalColoring n_c = (∃ color : ι → Fin n_c,
      ∀ i j, color i = color j → i ≠ j → D.subspace i ⟂ D.subspace j) := by rfl

/-- Inner-product characterization of `HasOrthogonalColoring`. -/
theorem hasOrthogonalColoring_iff (D : SubspaceDecomposition ι V) (n_c : ℕ) :
    D.HasOrthogonalColoring n_c ↔ ∃ color : ι → Fin n_c, ∀ i j, color i = color j → i ≠ j →
      ∀ u ∈ D.subspace i, ∀ v ∈ D.subspace j, ⟪u, v⟫_ℝ = 0 := by
  simp_rw [hasOrthogonalColoring_def, Submodule.isOrtho_iff_inner_eq]

/-- Monotonicity of `HasOrthogonalColoring` in `n_c`. -/
theorem HasOrthogonalColoring.mono {D : SubspaceDecomposition ι V} {n₁ n₂ : ℕ}
    (hC : D.HasOrthogonalColoring n₁) (hn : n₁ ≤ n₂) : D.HasOrthogonalColoring n₂ :=
  let ⟨color, hcolor⟩ := hC
  ⟨fun i ↦ Fin.castLE hn (color i), fun i j heq hij ↦ hcolor i j (Fin.castLE_injective hn heq) hij⟩

/-- Optimal squared stable-splitting constant of a subspace decomposition `D`. -/
noncomputable def optimalSplittingConstSq [Fintype ι] (D : SubspaceDecomposition ι V) : ℝ :=
  sSup {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = sInf {s : ℝ | ∃ w : ι → V,
    (∀ i, w i ∈ D.subspace i) ∧ u = ∑ i, w i ∧ s = ∑ i, ‖w i‖ ^ 2}}

/-- Definitional unfolding of `SubspaceDecomposition.optimalSplittingConstSq`. -/
theorem optimalSplittingConstSq_def [Fintype ι] (D : SubspaceDecomposition ι V) :
    D.optimalSplittingConstSq = sSup {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = sInf {s : ℝ | ∃ w : ι → V,
      (∀ i, w i ∈ D.subspace i) ∧ u = ∑ i, w i ∧ s = ∑ i, ‖w i‖ ^ 2}} := by rfl

end Predicates

end SubspaceDecomposition

end SubspaceDecompositionDef

/-! ### 3. P.-L. Lions's Lemma (Exact Variational Identity and Equivalence) -/

section LionsLemma

variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

private lemma norm_pow_four_le_sum_sq_mul_inner_additiveSchwarzOp
    (D : SubspaceDecomposition ι V) {u : V} {w : ι → V} (hw_mem : ∀ i, w i ∈ D.subspace i)
    (hw_sum : u = ∑ i, w i) : ‖u‖ ^ 4 ≤ (∑ i, ‖w i‖ ^ 2) * ⟪D.additiveSchwarzOp u, u⟫_ℝ := by
  have h1 : ‖u‖ ^ 2 = ∑ i, ⟪w i, D.proj i u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => lhs; rw [hw_sum]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, ← D.inner_proj_eq_of_mem u (hw_mem i), real_inner_comm]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ real_inner_le_norm (w i) (D.proj i u)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖w i‖) (fun i ↦ ‖D.proj i u‖)
  have hsq := ((sq_le_sq₀ (sq_nonneg ‖u‖) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (h1 ▸ h2)).trans hcs
  rw [D.additiveSchwarzOp_inner_self u]; linarith

private lemma coercive_of_hasStableSplitting (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) :
    ∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪D.additiveSchwarzOp u, u⟫_ℝ := by
  intro u; by_cases hu : u = 0; · simp [hu]
  obtain ⟨hC₀_pos, hsplit⟩ := hS; obtain ⟨w, hw_mem, hw_sum, hw_bd⟩ := hsplit u
  have h4 := (norm_pow_four_le_sum_sq_mul_inner_additiveSchwarzOp D hw_mem hw_sum).trans
    (mul_le_mul_of_nonneg_right hw_bd (D.additiveSchwarzOp_isPositive.inner_nonneg_left u))
  have hdiv := le_of_mul_le_mul_right (by linarith : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤
    (C₀ ^ 2 * ⟪D.additiveSchwarzOp u, u⟫_ℝ) * ‖u‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hu))
  calc C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ C₀⁻¹ ^ 2 * (C₀ ^ 2 * ⟪D.additiveSchwarzOp u, u⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    _ = ⟪D.additiveSchwarzOp u, u⟫_ℝ := by field_simp [hC₀_pos.ne']

private noncomputable def continuousLinearEquivOfCoerciveInner
    (T : V →L[ℝ] V) {α : ℝ} (hα : 0 < α) (hcoerc : ∀ u : V, α * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ) :
    V ≃L[ℝ] V :=
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp T
  have hB : IsCoercive B := ⟨α, hα, fun u ↦ by
    change α * ‖u‖ * ‖u‖ ≤ ⟪T u, u⟫_ℝ; rw [mul_assoc, ← sq]; exact hcoerc u⟩
  let e : V ≃L[ℝ] V := hB.continuousLinearEquivOfBilin
  have he : ∀ u : V, e u = T u := fun u ↦ ext_inner_right ℝ fun v ↦ by
    change ⟪hB.continuousLinearEquivOfBilin u, v⟫_ℝ = ⟪T u, v⟫_ℝ
    rw [hB.continuousLinearEquivOfBilin_apply]; rfl
  { toLinearEquiv :=
      { toFun := T, map_add' := T.map_add, map_smul' := T.map_smul, invFun := e.symm,
        left_inv := fun u ↦ by rw [← he u, e.symm_apply_apply],
        right_inv := fun u ↦ by rw [← he (e.symm u), e.apply_symm_apply] }
    continuous_toFun := T.continuous, continuous_invFun := e.symm.continuous }

namespace SubspaceDecomposition

/-- Continuous linear equivalence `V ≃L[ℝ] V` induced by `D.additiveSchwarzOp`. -/
noncomputable def additiveSchwarzEquiv (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) : V ≃L[ℝ] V :=
  continuousLinearEquivOfCoerciveInner D.additiveSchwarzOp (by positivity [hS.1])
    (coercive_of_hasStableSplitting D hS)

/-- Coercion of `D.additiveSchwarzEquiv hS` is `D.additiveSchwarzOp`. -/
@[simp]
theorem coe_additiveSchwarzEquiv (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) :
    (D.additiveSchwarzEquiv hS : V →L[ℝ] V) = D.additiveSchwarzOp := by rfl

/-- Pointwise evaluation of `D.additiveSchwarzEquiv hS`. -/
@[simp]
theorem additiveSchwarzEquiv_apply (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) :
    D.additiveSchwarzEquiv hS u = D.additiveSchwarzOp u := by rfl

/-- Inverse `P_ad⁻¹ : V →L[ℝ] V` of the additive Schwarz operator under a stable splitting. -/
noncomputable def additiveSchwarzInv (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) : V →L[ℝ] V :=
  (D.additiveSchwarzEquiv hS).symm.toContinuousLinearMap

/-- Definitional unfolding of `SubspaceDecomposition.additiveSchwarzInv`. -/
theorem additiveSchwarzInv_def (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) :
    D.additiveSchwarzInv hS = (D.additiveSchwarzEquiv hS).symm.toContinuousLinearMap := by rfl

/-- Right inverse identity `D.additiveSchwarzOp (D.additiveSchwarzInv hS u) = u`. -/
theorem additiveSchwarzOp_additiveSchwarzInv (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) :
    D.additiveSchwarzOp (D.additiveSchwarzInv hS u) = u :=
  (D.additiveSchwarzEquiv hS).apply_symm_apply u

/-- Left inverse identity `D.additiveSchwarzInv hS (D.additiveSchwarzOp u) = u`. -/
theorem additiveSchwarzInv_additiveSchwarzOp (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) :
    D.additiveSchwarzInv hS (D.additiveSchwarzOp u) = u :=
  (D.additiveSchwarzEquiv hS).symm_apply_apply u

/-- Composition right-inverse identity `D.additiveSchwarzOp ∘L D.additiveSchwarzInv hS = id`. -/
@[simp]
theorem additiveSchwarzOp_comp_additiveSchwarzInv (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) :
    D.additiveSchwarzOp ∘L D.additiveSchwarzInv hS = ContinuousLinearMap.id ℝ V := by
  ext u; exact D.additiveSchwarzOp_additiveSchwarzInv hS u

/-- Composition left-inverse identity `D.additiveSchwarzInv hS ∘L D.additiveSchwarzOp = id`. -/
@[simp]
theorem additiveSchwarzInv_comp_additiveSchwarzOp (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) :
    D.additiveSchwarzInv hS ∘L D.additiveSchwarzOp = ContinuousLinearMap.id ℝ V := by
  ext u; exact D.additiveSchwarzInv_additiveSchwarzOp hS u

/-- Self-adjointness of `D.additiveSchwarzInv hS`. -/
theorem additiveSchwarzInv_isSelfAdjoint (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) : IsSelfAdjoint (D.additiveSchwarzInv hS) := by
  have hsymm : (D.additiveSchwarzInv hS).IsSymmetric := fun x y ↦ by
    calc ⟪D.additiveSchwarzInv hS x, y⟫_ℝ
        = ⟪D.additiveSchwarzInv hS x, D.additiveSchwarzOp (D.additiveSchwarzInv hS y)⟫_ℝ := by
            rw [D.additiveSchwarzOp_additiveSchwarzInv]
      _ = ⟪D.additiveSchwarzOp (D.additiveSchwarzInv hS x), D.additiveSchwarzInv hS y⟫_ℝ :=
            (D.additiveSchwarzOp_isPositive.inner_left_eq_inner_right _ _).symm
      _ = ⟪x, D.additiveSchwarzInv hS y⟫_ℝ := by rw [D.additiveSchwarzOp_additiveSchwarzInv]
  exact hsymm.isSelfAdjoint

/-- Positivity of `D.additiveSchwarzInv hS`. -/
theorem additiveSchwarzInv_isPositive (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) : (D.additiveSchwarzInv hS).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' (D.additiveSchwarzInv hS)).mpr
    ⟨D.additiveSchwarzInv_isSelfAdjoint hS, fun x ↦ ?_⟩
  calc 0 ≤ ⟪D.additiveSchwarzOp (D.additiveSchwarzInv hS x), D.additiveSchwarzInv hS x⟫_ℝ :=
      D.additiveSchwarzOp_isPositive.inner_nonneg_left _
    _ = ⟪D.additiveSchwarzInv hS x, x⟫_ℝ := by
      rw [D.additiveSchwarzOp_additiveSchwarzInv, real_inner_comm]

end SubspaceDecomposition

/-- The canonical decomposition `w i = D.proj i (D.additiveSchwarzInv hS u)` attains the Lions
energy `⟪D.additiveSchwarzInv hS u, u⟫_ℝ`. -/
theorem lions_variational_minimizer (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) :
    (∀ i, D.proj i (D.additiveSchwarzInv hS u) ∈ D.subspace i) ∧
      u = ∑ i, D.proj i (D.additiveSchwarzInv hS u) ∧
      ∑ i, ‖D.proj i (D.additiveSchwarzInv hS u)‖ ^ 2 = ⟪D.additiveSchwarzInv hS u, u⟫_ℝ := by
  let v := D.additiveSchwarzInv hS u
  refine ⟨fun i ↦ D.proj_mem i v, ?_, ?_⟩
  · rw [← D.additiveSchwarzOp_apply v, D.additiveSchwarzOp_additiveSchwarzInv]
  · rw [← D.additiveSchwarzOp_inner_self v, D.additiveSchwarzOp_additiveSchwarzInv, real_inner_comm]

/-- **P.-L. Lions's Variational Identity**: the minimum of `∑ i, ‖w i‖ ^ 2` over decompositions
`u = ∑ i, w i` (`w i ∈ D.subspace i`) is `⟪D.additiveSchwarzInv hS u, u⟫_ℝ`. -/
theorem lions_variational_identity (D : SubspaceDecomposition ι V) {C₀ : ℝ}
    (hS : D.HasStableSplitting C₀) (u : V) :
    IsLeast
      {r : ℝ | ∃ w : ι → V, (∀ i, w i ∈ D.subspace i) ∧ u = ∑ i, w i ∧ r = ∑ i, ‖w i‖ ^ 2}
      ⟪D.additiveSchwarzInv hS u, u⟫_ℝ := by
  let v := D.additiveSchwarzInv hS u
  obtain ⟨hw0_mem, hw0_sum, hw0_norm⟩ := lions_variational_minimizer D hS u
  refine ⟨⟨fun i ↦ D.proj i v, hw0_mem, hw0_sum, hw0_norm.symm⟩, ?_⟩
  rintro r ⟨w, hw_mem, hw_sum, rfl⟩
  have hcross : ∑ i, ⟪w i, D.proj i v⟫_ℝ = ⟪v, u⟫_ℝ := by
    have h1 : ∀ i, ⟪w i, D.proj i v⟫_ℝ = ⟪w i, v⟫_ℝ := fun i ↦ by
      rw [real_inner_comm, D.inner_proj_eq_of_mem v (hw_mem i), real_inner_comm]
    simp_rw [h1, ← sum_inner, ← hw_sum, real_inner_comm]
  have hid : ∑ i, ‖w i - D.proj i v‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 - ⟪v, u⟫_ℝ := by
    simp_rw [fun i ↦ norm_sub_sq_real (w i) (D.proj i v), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hcross, hw0_norm]; ring
  have hnonneg : 0 ≤ ∑ i : ι, ‖w i - D.proj i v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change ⟪v, u⟫_ℝ ≤ ∑ i, ‖w i‖ ^ 2; linarith

/-- **P.-L. Lions's Lemma**: `D.HasStableSplitting C₀` implies
`C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp`. -/
theorem lions_stableSplitting_minEigenvalue_ge [Nontrivial V] (D : SubspaceDecomposition ι V)
    {C₀ : ℝ} (hS : D.HasStableSplitting C₀) : C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp :=
  (le_minRayleigh_iff D.additiveSchwarzOp).2 (coercive_of_hasStableSplitting D hS)

/-- Cleared-inverse form `(minRayleigh D.additiveSchwarzOp)⁻¹ ≤ C₀ ^ 2`. -/
theorem inv_minRayleigh_le_of_hasStableSplitting [Nontrivial V] (D : SubspaceDecomposition ι V)
    {C₀ : ℝ} (hS : D.HasStableSplitting C₀) : (minRayleigh D.additiveSchwarzOp)⁻¹ ≤ C₀ ^ 2 := by
  have hC₀_pos : 0 < C₀ := hS.1
  simpa [inv_pow] using inv_anti₀ (by positivity) (lions_stableSplitting_minEigenvalue_ge D hS)

/-- **P.-L. Lions's Equivalence**: for `0 < C₀`,
`D.HasStableSplitting C₀ ↔ C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp`. -/
theorem lions_stableSplitting_iff_minRayleigh [Nontrivial V] (D : SubspaceDecomposition ι V)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    D.HasStableSplitting C₀ ↔ C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp := by
  refine ⟨lions_stableSplitting_minEigenvalue_ge D, fun hmin ↦ ?_⟩
  have hcoerc : ∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪D.additiveSchwarzOp u, u⟫_ℝ := fun u ↦
    (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u‖)).trans
      (minRayleigh_mul_norm_sq_le D.additiveSchwarzOp u)
  let e := continuousLinearEquivOfCoerciveInner D.additiveSchwarzOp (by positivity) hcoerc
  refine ⟨hC₀, fun u ↦ ?_⟩
  let v : V := e.symm u; have hv : D.additiveSchwarzOp v = u := e.apply_symm_apply u
  refine ⟨fun i ↦ D.proj i v, fun i ↦ D.proj_mem i v, D.additiveSchwarzOp_apply v ▸ hv.symm, ?_⟩
  let s : ℝ := ∑ i, ‖D.proj i v‖ ^ 2
  have hs_eq : s = ⟪u, v⟫_ℝ := by
    change ∑ i, ‖D.proj i v‖ ^ 2 = ⟪u, v⟫_ℝ; rw [← D.additiveSchwarzOp_inner_self v, hv]
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_sq : ‖v‖ ^ 2 ≤ C₀ ^ 2 * s := by
    have hmul := mul_le_mul_of_nonneg_left
      ((hcoerc v).trans_eq (D.additiveSchwarzOp_inner_self v)) (sq_nonneg C₀)
    have hleft : C₀ ^ 2 * (C₀⁻¹ ^ 2 * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp [hC₀.ne']
    linarith
  have hs_sq : s ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2 * s :=
    calc s ^ 2 = ⟪u, v⟫_ℝ ^ 2 := by rw [hs_eq]
      _ ≤ (‖u‖ * ‖v‖) ^ 2 := (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2 (abs_real_inner_le_norm u v)
          |>.trans_eq' (sq_abs _)
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ ‖u‖ ^ 2 * (C₀ ^ 2 * s) := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg ‖u‖)
      _ = C₀ ^ 2 * ‖u‖ ^ 2 * s := by ring
  by_cases hs0 : s = 0
  · change s ≤ C₀ ^ 2 * ‖u‖ ^ 2; rw [hs0]; positivity
  · exact le_of_mul_le_mul_right (by linarith : s * s ≤ (C₀ ^ 2 * ‖u‖ ^ 2) * s)
      (lt_of_le_of_ne hs_nonneg (Ne.symm hs0))

/-- Exact equality `D.optimalSplittingConstSq = (minRayleigh D.additiveSchwarzOp)⁻¹`. -/
theorem lions_optimalSplittingConstSq_eq_inv_minRayleigh [Nontrivial V]
    (D : SubspaceDecomposition ι V) (hex : ∃ C₀, D.HasStableSplitting C₀) :
    D.optimalSplittingConstSq = (minRayleigh D.additiveSchwarzOp)⁻¹ := by
  obtain ⟨C₀, hS⟩ := hex
  have hinner_eq : D.optimalSplittingConstSq = maxRayleigh (D.additiveSchwarzInv hS) := by
    rw [SubspaceDecomposition.optimalSplittingConstSq_def, maxRayleigh_def]
    congr 1; ext r; refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    rw [(lions_variational_identity D hS u).csInf_eq]
  rw [hinner_eq, maxRayleigh_eq_opNorm_of_isPositive (D.additiveSchwarzInv_isPositive hS),
    D.additiveSchwarzInv_def]
  exact opNorm_symm_eq_inv_minRayleigh (D.additiveSchwarzEquiv hS) rfl
    D.additiveSchwarzOp_isSelfAdjoint (by positivity [hS.1]) (coercive_of_hasStableSplitting D hS)

end LionsLemma

/-! ### 4. Upper Eigenvalue Bounds and Additive Schwarz Condition Number Bound -/

section AdditiveSchwarzUpperBounds

variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- Upper Rayleigh bound `maxRayleigh D.additiveSchwarzOp ≤ symmMatrixRayleighBound E`. -/
theorem additiveSchwarz_maxRayleigh_le_of_scs [Nontrivial V] (D : SubspaceDecomposition ι V)
    {E : Matrix ι ι ℝ} (hE : D.HasStrengthenedCauchySchwarz E) :
    maxRayleigh D.additiveSchwarzOp ≤ symmMatrixRayleighBound E := by
  rw [maxRayleigh_le_iff]; intro u; rcases hE with ⟨_, hE_nonneg, hE_bd⟩
  let s : ℝ := ⟪D.additiveSchwarzOp u, u⟫_ℝ
  have hs_eq : s = ∑ i : ι, ‖D.proj i u‖ ^ 2 := D.additiveSchwarzOp_inner_self u
  have hs_nonneg : 0 ≤ s := D.additiveSchwarzOp_isPositive.inner_nonneg_left u
  have hbound_norm_sq : ‖∑ i : ι, D.proj i u‖ ^ 2 ≤ symmMatrixRayleighBound E * s :=
    calc ‖∑ i : ι, D.proj i u‖ ^ 2 = ∑ i : ι, ∑ j : ι, ⟪D.proj i u, D.proj j u⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq]; simp_rw [sum_inner, inner_sum]
      _ ≤ ∑ i : ι, ∑ j : ι, E i j * ‖D.proj i u‖ * ‖D.proj j u‖ := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦
            (le_abs_self _).trans (hE_bd i j _ (D.proj_mem i u) _ (D.proj_mem j u))
      _ ≤ symmMatrixRayleighBound E * ∑ i : ι, ‖D.proj i u‖ ^ 2 :=
          quadForm_le_symmMatrixRayleighBound E (fun i ↦ ‖D.proj i u‖)
      _ = symmMatrixRayleighBound E * s := by rw [← hs_eq]
  have hs_sq : s ^ 2 ≤ (symmMatrixRayleighBound E * ‖u‖ ^ 2) * s :=
    calc s ^ 2 = ⟪∑ i : ι, D.proj i u, u⟫_ℝ ^ 2 := by rw [← D.additiveSchwarzOp_apply u]
      _ ≤ ‖∑ i : ι, D.proj i u‖ ^ 2 * ‖u‖ ^ 2 := (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (abs_real_inner_le_norm _ _)
          |>.trans_eq' (sq_abs _) |>.trans_eq (mul_pow _ _ 2)
      _ ≤ (symmMatrixRayleighBound E * s) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hbound_norm_sq (sq_nonneg ‖u‖)
      _ = (symmMatrixRayleighBound E * ‖u‖ ^ 2) * s := by ring
  by_cases hs0 : s = 0
  · change s ≤ symmMatrixRayleighBound E * ‖u‖ ^ 2; rw [hs0]
    exact mul_nonneg (symmMatrixRayleighBound_nonneg hE_nonneg) (sq_nonneg ‖u‖)
  · exact le_of_mul_le_mul_right (by linarith : s * s ≤ (symmMatrixRayleighBound E * ‖u‖ ^ 2) * s)
      (lt_of_le_of_ne hs_nonneg (Ne.symm hs0))

/-- Operator-norm bound `‖D.additiveSchwarzOp‖ ≤ symmMatrixRayleighBound E`. -/
theorem additiveSchwarz_opNorm_le_of_scs (D : SubspaceDecomposition ι V) {E : Matrix ι ι ℝ}
    (hE : D.HasStrengthenedCauchySchwarz E) :
    ‖D.additiveSchwarzOp‖ ≤ symmMatrixRayleighBound E := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · have h0 : D.additiveSchwarzOp = 0 := by ext u; exact Subsingleton.elim _ 0
    rw [h0, norm_zero]; exact symmMatrixRayleighBound_nonneg hE.2.1
  · rw [← maxRayleigh_eq_opNorm_of_isPositive D.additiveSchwarzOp_isPositive]
    exact additiveSchwarz_maxRayleigh_le_of_scs D hE

/-- Upper Rayleigh bound `maxRayleigh D.additiveSchwarzOp ≤ n_c` under orthogonal coloring. -/
theorem additiveSchwarz_maxRayleigh_le_of_coloring [Nontrivial V] (D : SubspaceDecomposition ι V)
    {n_c : ℕ} (hC : D.HasOrthogonalColoring n_c) :
    maxRayleigh D.additiveSchwarzOp ≤ (n_c : ℝ) := by
  rw [maxRayleigh_le_iff]; intro u; obtain ⟨color, hcolor⟩ := hC
  have hfiber : ∀ c : Fin n_c,
      ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c), ‖D.proj i u‖ ^ 2 ≤ ‖u‖ ^ 2 := fun c ↦ by
    let S := Finset.univ.filter (fun i ↦ color i = c); let p := ∑ i ∈ S, D.proj i u
    have horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪D.proj i u, D.proj j u⟫_ℝ = 0 := fun i hi j hj hij ↦
      (Submodule.isOrtho_iff_inner_eq.mp (hcolor i j
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij))
        _ (D.proj_mem i u) _ (D.proj_mem j u)
    have hp_sq : ‖p‖ ^ 2 = ∑ i ∈ S, ‖D.proj i u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; simp only [p, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j hj hij ↦ horth j hj i hi hij) (fun hi' ↦ absurd hi hi'),
        real_inner_self_eq_norm_sq]
    have hp_inner : ‖p‖ ^ 2 = ⟪p, u⟫_ℝ := by
      rw [hp_sq]; simp only [p, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (D.proj_inner_self i u).symm
    have hp_le : ‖p‖ ≤ ‖u‖ := by
      by_cases hp0 : p = 0; · rw [hp0, norm_zero]; exact norm_nonneg u
      exact le_of_mul_le_mul_right (by calc ‖p‖ * ‖p‖ = ⟪p, u⟫_ℝ := by rw [← hp_inner, sq]
        _ ≤ ‖p‖ * ‖u‖ := real_inner_le_norm p u
        _ = ‖u‖ * ‖p‖ := mul_comm _ _) (norm_pos_iff.mpr hp0)
    exact hp_sq ▸ (sq_le_sq₀ (norm_nonneg p) (norm_nonneg u)).2 hp_le
  calc ⟪D.additiveSchwarzOp u, u⟫_ℝ = ∑ i : ι, ‖D.proj i u‖ ^ 2 := D.additiveSchwarzOp_inner_self u
    _ = ∑ c : Fin n_c, ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c), ‖D.proj i u‖ ^ 2 :=
        (Finset.sum_fiberwise Finset.univ color (fun i ↦ ‖D.proj i u‖ ^ 2)).symm
    _ ≤ ∑ _c : Fin n_c, ‖u‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ hfiber c
    _ = (n_c : ℝ) * ‖u‖ ^ 2 := by simp

/-- **Additive Schwarz Condition Number Bound**:
`symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * symmMatrixRayleighBound E`. -/
theorem additiveSchwarz_conditionNumber_le [Nontrivial V] (D : SubspaceDecomposition ι V)
    {C₀ : ℝ} {E : Matrix ι ι ℝ} (hS : D.HasStableSplitting C₀)
    (hE : D.HasStrengthenedCauchySchwarz E) :
    symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * symmMatrixRayleighBound E := by
  have hC₀_pos : 0 < C₀ := hS.1; rw [symmConditionNumber_def]
  calc maxRayleigh D.additiveSchwarzOp / minRayleigh D.additiveSchwarzOp
      ≤ symmMatrixRayleighBound E / (C₀⁻¹ ^ 2) := div_le_div₀
        (symmMatrixRayleighBound_nonneg hE.2.1) (additiveSchwarz_maxRayleigh_le_of_scs D hE)
        (by positivity) (lions_stableSplitting_minEigenvalue_ge D hS)
    _ = C₀ ^ 2 * symmMatrixRayleighBound E := by field_simp [hC₀_pos.ne']

/-- Operator-norm form `‖D.additiveSchwarzOp‖ * ‖D.additiveSchwarzInv hS‖ ≤ C₀ ^ 2 * ‖E‖₂`. -/
theorem additiveSchwarz_opNorm_mul_inv_le [Nontrivial V] (D : SubspaceDecomposition ι V)
    {C₀ : ℝ} {E : Matrix ι ι ℝ} (hS : D.HasStableSplitting C₀)
    (hE : D.HasStrengthenedCauchySchwarz E) :
    ‖D.additiveSchwarzOp‖ * ‖D.additiveSchwarzInv hS‖ ≤ C₀ ^ 2 * symmMatrixRayleighBound E := by
  have hcond := symmConditionNumber_eq_opNorm_mul_inv (D.additiveSchwarzEquiv hS) rfl
    D.additiveSchwarzOp_isSelfAdjoint (by positivity [hS.1]) (coercive_of_hasStableSplitting D hS)
  simp only [SubspaceDecomposition.coe_additiveSchwarzEquiv] at hcond
  rw [D.additiveSchwarzInv_def, ← hcond]; exact additiveSchwarz_conditionNumber_le D hS hE

/-- Coloring form `symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * n_c`. -/
theorem additiveSchwarz_conditionNumber_le_of_coloring [Nontrivial V]
    (D : SubspaceDecomposition ι V) {C₀ : ℝ} {n_c : ℕ} (hS : D.HasStableSplitting C₀)
    (hC : D.HasOrthogonalColoring n_c) :
    symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * (n_c : ℝ) := by
  have hC₀_pos : 0 < C₀ := hS.1; rw [symmConditionNumber_def]
  calc maxRayleigh D.additiveSchwarzOp / minRayleigh D.additiveSchwarzOp
      ≤ (n_c : ℝ) / (C₀⁻¹ ^ 2) := div_le_div₀ (Nat.cast_nonneg n_c)
        (additiveSchwarz_maxRayleigh_le_of_coloring D hC) (by positivity)
        (lions_stableSplitting_minEigenvalue_ge D hS)
    _ = C₀ ^ 2 * (n_c : ℝ) := by field_simp [hC₀_pos.ne']

end AdditiveSchwarzUpperBounds

/-! ### 5. Multiplicative Schwarz Contraction and von Neumann Alternating Projections Rate -/

section MultiplicativeSchwarz

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

namespace SubspaceDecomposition

/-- Sequential multiplicative Schwarz error-propagation steps `E_0 = id`,
`E_{k+1} = (id - D.proj k) ∘L E_k`. -/
noncomputable def multiplicativeSchwarzStep {J : ℕ} (D : SubspaceDecomposition (Fin J) V) :
    ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | k + 1 =>
    if hk : k < J then
      (ContinuousLinearMap.id ℝ V - D.proj ⟨k, hk⟩) ∘L D.multiplicativeSchwarzStep k
    else D.multiplicativeSchwarzStep k

/-- Base case `D.multiplicativeSchwarzStep 0 = ContinuousLinearMap.id ℝ V`. -/
@[simp]
theorem multiplicativeSchwarzStep_zero {J : ℕ} (D : SubspaceDecomposition (Fin J) V) :
    D.multiplicativeSchwarzStep 0 = ContinuousLinearMap.id ℝ V := by rfl

/-- Recursive step for `k < J`. -/
theorem multiplicativeSchwarzStep_succ_of_lt {J : ℕ} (D : SubspaceDecomposition (Fin J) V)
    {k : ℕ} (hk : k < J) : D.multiplicativeSchwarzStep (k + 1) =
      (ContinuousLinearMap.id ℝ V - D.proj ⟨k, hk⟩) ∘L D.multiplicativeSchwarzStep k := by
  simp [multiplicativeSchwarzStep, hk]

/-- Stabilization of `D.multiplicativeSchwarzStep k` for `J ≤ k`. -/
theorem multiplicativeSchwarzStep_succ_of_le {J : ℕ} (D : SubspaceDecomposition (Fin J) V)
    {k : ℕ} (hk : J ≤ k) : D.multiplicativeSchwarzStep (k + 1) = D.multiplicativeSchwarzStep k := by
  simp [multiplicativeSchwarzStep, Nat.not_lt.mpr hk]

/-- Full-sweep multiplicative Schwarz error propagation operator `E_J`. -/
noncomputable def multiplicativeSchwarzOp {J : ℕ} (D : SubspaceDecomposition (Fin J) V) :
    V →L[ℝ] V := D.multiplicativeSchwarzStep J

/-- Definitional unfolding of `SubspaceDecomposition.multiplicativeSchwarzOp`. -/
theorem multiplicativeSchwarzOp_def {J : ℕ} (D : SubspaceDecomposition (Fin J) V) :
    D.multiplicativeSchwarzOp = D.multiplicativeSchwarzStep J := by rfl

/-- Non-expansiveness of each multiplicative Schwarz step `D.multiplicativeSchwarzStep k`. -/
theorem norm_multiplicativeSchwarzStep_apply_le {J : ℕ} (D : SubspaceDecomposition (Fin J) V)
    (k : ℕ) (u : V) : ‖D.multiplicativeSchwarzStep k u‖ ≤ ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < J
    · rw [D.multiplicativeSchwarzStep_succ_of_lt hk, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.id_apply, D.proj_def]
      have : CompleteSpace (D.subspace ⟨k, hk⟩) := (D.isClosed ⟨k, hk⟩).completeSpace_coe
      rw [← (D.subspace ⟨k, hk⟩).starProjection_orthogonal_val (D.multiplicativeSchwarzStep k u)]
      exact ((D.subspace ⟨k, hk⟩)ᗮ.norm_starProjection_apply_le _).trans ih
    · rw [D.multiplicativeSchwarzStep_succ_of_le (Nat.not_lt.mp hk)]; exact ih

end SubspaceDecomposition

private lemma filter_lt_succ_eq_insert {J m : ℕ} (hm : m < J) :
    Finset.univ.filter (fun k : Fin J ↦ k.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun k : Fin J ↦ k.1 < m) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma multiplicativeSchwarzStep_pythagorean_aux {J : ℕ}
    (D : SubspaceDecomposition (Fin J) V) (u : V) (m : ℕ) (hm : m ≤ J) :
    ‖u‖ ^ 2 - ‖D.multiplicativeSchwarzStep m u‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin J ↦ k.1 < m),
        ‖D.proj k (D.multiplicativeSchwarzStep k.1 u)‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < J := Nat.lt_of_succ_le hm
    have hpyth : ‖D.multiplicativeSchwarzStep m u‖ ^ 2 =
        ‖D.proj ⟨m, hm_lt⟩ (D.multiplicativeSchwarzStep m u)‖ ^ 2 +
          ‖D.multiplicativeSchwarzStep (m + 1) u‖ ^ 2 := by
      have : CompleteSpace (D.subspace ⟨m, hm_lt⟩) := (D.isClosed ⟨m, hm_lt⟩).completeSpace_coe
      have h0 := (D.subspace ⟨m, hm_lt⟩).norm_sq_eq_add_norm_sq_starProjection
        (D.multiplicativeSchwarzStep m u)
      rw [(D.subspace ⟨m, hm_lt⟩).starProjection_orthogonal_val] at h0
      rw [D.multiplicativeSchwarzStep_succ_of_lt hm_lt, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.id_apply, D.proj_def]; exact h0
    rw [filter_lt_succ_eq_insert hm_lt, Finset.sum_insert (by simp), ← ih hm_lt.le]; linarith

/-- Exact Pythagorean energy identity for multiplicative Schwarz. -/
theorem multiplicativeSchwarz_pythagorean {J : ℕ} (D : SubspaceDecomposition (Fin J) V) (u : V) :
    ‖u‖ ^ 2 - ‖D.multiplicativeSchwarzOp u‖ ^ 2 =
      ∑ k : Fin J, ‖D.proj k (D.multiplicativeSchwarzStep k u)‖ ^ 2 := by
  have h := multiplicativeSchwarzStep_pythagorean_aux D u J le_rfl
  rw [Finset.filter_true_of_mem fun k _ ↦ k.2] at h
  simpa [SubspaceDecomposition.multiplicativeSchwarzOp_def] using h

private lemma multiplicativeSchwarzStep_telescope {J : ℕ}
    (D : SubspaceDecomposition (Fin J) V) (u : V) (k : ℕ) (hk : k ≤ J) :
    u - D.multiplicativeSchwarzStep k u =
      ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k),
        D.proj m (D.multiplicativeSchwarzStep m.1 u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < J := Nat.lt_of_succ_le hk
    rw [filter_lt_succ_eq_insert hk_lt, Finset.sum_insert (by simp), ← ih hk_lt.le,
      D.multiplicativeSchwarzStep_succ_of_lt hk_lt, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply]; abel

/-- **Multiplicative Schwarz Energy Contraction Bound**:
`‖D.multiplicativeSchwarzOp u‖ ^ 2 ≤ (1 - 1 / (C₀ ^ 2 * (1 + ρ) ^ 2)) * ‖u‖ ^ 2`. -/
theorem multiplicativeSchwarz_energy_contraction {J : ℕ} (D : SubspaceDecomposition (Fin J) V)
    {C₀ ρ : ℝ} {E : Matrix (Fin J) (Fin J) ℝ} (hS : D.HasStableSplitting C₀)
    (hE : D.HasStrengthenedCauchySchwarz E) (hρ : 0 ≤ ρ) (hrow : ∀ i, ∑ j, E i j ≤ ρ)
    (u : V) :
    ‖D.multiplicativeSchwarzOp u‖ ^ 2 ≤ (1 - 1 / (C₀ ^ 2 * (1 + ρ) ^ 2)) * ‖u‖ ^ 2 := by
  by_cases hu : u = 0; · simp [hu]
  obtain ⟨hC₀_pos, hsplit⟩ := hS; rcases hE with ⟨hE_symm, hE_nn, hE_bd⟩
  obtain ⟨w, hw_mem, hw_sum, hw_bd⟩ := hsplit u
  let e : Fin J → V := fun k ↦ D.multiplicativeSchwarzStep k u
  let p : Fin J → V := fun k ↦ D.proj k (e k)
  have hu_sq_eq : ‖u‖ ^ 2 = ∑ k : Fin J, ⟪p k, w k⟫_ℝ +
      ∑ k : Fin J, ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k.1), ⟪p m, w k⟫_ℝ := by
    have hid : ‖u‖ ^ 2 = ∑ k : Fin J, ⟪u, w k⟫_ℝ :=
      calc ‖u‖ ^ 2 = ⟪u, ∑ k : Fin J, w k⟫_ℝ := by rw [← hw_sum, real_inner_self_eq_norm_sq]
        _ = ∑ k : Fin J, ⟪u, w k⟫_ℝ := inner_sum _ _ _
    have hterm : ∀ k : Fin J, ⟪u, w k⟫_ℝ = ⟪p k, w k⟫_ℝ +
        ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k.1), ⟪p m, w k⟫_ℝ := fun k ↦ by
      have hu_decomp := eq_add_of_sub_eq' (multiplicativeSchwarzStep_telescope D u k.1 k.2.le)
      have hek_inner := (D.inner_proj_eq_of_mem (e k) (hw_mem k)).symm
      conv_lhs => rw [hu_decomp, inner_add_left, hek_inner, sum_inner]
    rw [hid]; simp_rw [hterm, Finset.sum_add_distrib]
  have hpart1 : ∑ k : Fin J, ⟪p k, w k⟫_ℝ ≤
      Real.sqrt (∑ k : Fin J, ‖p k‖ ^ 2) * Real.sqrt (∑ k : Fin J, ‖w k‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖p k‖)]
    exact (Finset.sum_le_sum fun k _ ↦ real_inner_le_norm (p k) (w k)).trans
      (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ (fun k ↦ ‖p k‖) (fun k ↦ ‖w k‖)))
  have hpart2 : ∑ k : Fin J, ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k.1),
      ⟪p m, w k⟫_ℝ ≤
      ρ * Real.sqrt (∑ m : Fin J, ‖p m‖ ^ 2) * Real.sqrt (∑ k : Fin J, ‖w k‖ ^ 2) :=
    calc ∑ k : Fin J, ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k.1), ⟪p m, w k⟫_ℝ
        ≤ ∑ k : Fin J, ∑ m ∈ Finset.univ.filter (fun m : Fin J ↦ m.1 < k.1),
            E m k * ‖p m‖ * ‖w k‖ := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦
          (le_abs_self _).trans (hE_bd m k (p m) (D.proj_mem m (e m)) (w k) (hw_mem k))
      _ ≤ ∑ k : Fin J, ∑ m : Fin J, E m k * ‖p m‖ * ‖w k‖ := Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦
            mul_nonneg (mul_nonneg (hE_nn m k) (norm_nonneg _)) (norm_nonneg _)
      _ = ∑ m : Fin J, ∑ k : Fin J, E m k * |‖p m‖| * |‖w k‖| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦
            Finset.sum_congr rfl fun k _ ↦ by simp [abs_of_nonneg (norm_nonneg _)]
      _ ≤ ρ * Real.sqrt (∑ m : Fin J, ‖p m‖ ^ 2) * Real.sqrt (∑ k : Fin J, ‖w k‖ ^ 2) :=
          sum_matrix_mul_abs_le_rowSum hE_symm hE_nn hrow (fun m ↦ ‖p m‖) (fun k ↦ ‖w k‖)
  have hw_sqrt : Real.sqrt (∑ k : Fin J, ‖w k‖ ^ 2) ≤ C₀ * ‖u‖ :=
    (Real.sqrt_le_sqrt (by rw [mul_pow]; exact hw_bd)).trans_eq
      (Real.sqrt_sq (mul_nonneg hC₀_pos.le (norm_nonneg u)))
  have hu_le : ‖u‖ ≤ C₀ * (1 + ρ) * Real.sqrt (∑ k : Fin J, ‖p k‖ ^ 2) := by
    have h2 := (by linarith : ‖u‖ ^ 2 ≤ (1 + ρ) * Real.sqrt (∑ k : Fin J, ‖p k‖ ^ 2) *
      Real.sqrt (∑ k : Fin J, ‖w k‖ ^ 2)).trans (mul_le_mul_of_nonneg_left hw_sqrt
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))
    exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr hu)
  have hu_sq_le : ‖u‖ ^ 2 ≤ (C₀ ^ 2 * (1 + ρ) ^ 2) * ∑ k : Fin J, ‖p k‖ ^ 2 := by
    have h1 := (sq_le_sq₀ (norm_nonneg u)
      (mul_nonneg (mul_nonneg hC₀_pos.le (by linarith)) (Real.sqrt_nonneg _))).2 hu_le
    rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1; linarith
  have hp_ge : 1 / (C₀ ^ 2 * (1 + ρ) ^ 2) * ‖u‖ ^ 2 ≤ ∑ k : Fin J, ‖p k‖ ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀' (by positivity)]; exact hu_sq_le
  have hp_eq : ∑ k : Fin J, ‖p k‖ ^ 2 = ‖u‖ ^ 2 - ‖D.multiplicativeSchwarzOp u‖ ^ 2 :=
    (multiplicativeSchwarz_pythagorean D u).symm
  change ‖D.multiplicativeSchwarzOp u‖ ^ 2 ≤ (1 - 1 / (C₀ ^ 2 * (1 + ρ) ^ 2)) * ‖u‖ ^ 2; linarith

/-- Strict contraction factor `< 1` for multiplicative Schwarz. -/
theorem multiplicativeSchwarz_contraction_factor_lt_one {C₀ ρ : ℝ}
    (hC₀ : 0 < C₀) (hρ : 0 ≤ ρ) : 1 - 1 / (C₀ ^ 2 * (1 + ρ) ^ 2) < 1 :=
  sub_lt_self 1 (by positivity)

/-- Bridge between 2-subspace multiplicative Schwarz and von Neumann alternating projections. -/
theorem multiplicativeSchwarzOp_finTwo_eq_alternatingResidual (D : SubspaceDecomposition (Fin 2) V)
    [(D.subspace 0).HasOrthogonalProjection] [(D.subspace 1).HasOrthogonalProjection] :
    D.multiplicativeSchwarzOp = (D.subspace 0).alternatingResidual (D.subspace 1) 1 := by
  have h0 : D.proj ⟨0, by omega⟩ = (D.subspace 0).starProjection := D.proj_eq_starProjection 0
  have h1 : D.proj ⟨1, by omega⟩ = (D.subspace 1).starProjection := D.proj_eq_starProjection 1
  rw [SubspaceDecomposition.multiplicativeSchwarzOp_def,
    D.multiplicativeSchwarzStep_succ_of_lt (by omega : 1 < 2),
    D.multiplicativeSchwarzStep_succ_of_lt (by omega : 0 < 2),
    SubspaceDecomposition.multiplicativeSchwarzStep_zero, ContinuousLinearMap.comp_id,
    Submodule.alternatingResidual_one, Submodule.residualProjection_def,
    Submodule.residualProjection_def, h0, h1]

/-- **Von Neumann Alternating Projection Rate (Covering Form)**: for `V₁ ⊔ V₂ = ⊤`,
`‖V₁.alternatingResidual V₂ m u‖ ≤ (V₁.friedrichsDualCosine V₂) ^ (2 * m - 1) * ‖u‖`. -/
theorem alternatingProjections_vonNeumann_rate (V₁ V₂ : Submodule ℝ V)
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hsup : V₁ ⊔ V₂ = ⊤) (u : V) {m : ℕ} (hm : 1 ≤ m) :
    ‖V₁.alternatingResidual V₂ m u‖ ≤ (V₁.friedrichsDualCosine V₂) ^ (2 * m - 1) * ‖u‖ := by
  have hbot : V₁ᗮ ⊓ V₂ᗮ = ⊥ := by
    rw [Submodule.inf_orthogonal, hsup, Submodule.top_orthogonal_eq_bot]
  have hproj : (V₁ᗮ ⊓ V₂ᗮ).starProjection u = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, hbot, Submodule.bot_orthogonal_eq_top]; trivial
  have hle := V₁.norm_alternatingResidual_sub_le V₂ u hm; rwa [hproj, sub_zero, sub_zero] at hle

/-- General projection-onto-intersection convergence rate for `alternatingResidual`. -/
theorem alternatingProjections_vonNeumann_intersection_rate (V₁ V₂ : Submodule ℝ V)
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (u : V) {m : ℕ} (hm : 1 ≤ m) :
    ‖V₁.alternatingResidual V₂ m u - (V₁ᗮ ⊓ V₂ᗮ).starProjection u‖ ≤
      (V₁.friedrichsDualCosine V₂) ^ (2 * m - 1) * ‖u - (V₁ᗮ ⊓ V₂ᗮ).starProjection u‖ :=
  V₁.norm_alternatingResidual_sub_le V₂ u hm

/-- Geometric convergence to `0` of `V₁.alternatingResidual V₂ m u`. -/
theorem alternatingProjections_tendsto_zero (V₁ V₂ : Submodule ℝ V)
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection] (hsup : V₁ ⊔ V₂ = ⊤)
    (hc : V₁.friedrichsDualCosine V₂ < 1) (u : V) :
    Filter.Tendsto (fun m ↦ V₁.alternatingResidual V₂ m u) Filter.atTop (𝓝 0) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (V₁.friedrichsDualCosine V₂) ^ (2 * m - 1) * ‖u‖)
      Filter.atTop (𝓝 0) := by
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (V₁.friedrichsDualCosine_nonneg V₂) hc
    simpa [zero_mul] using (hbase.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b + 1, fun m hm ↦ by omega⟩)).mul_const ‖u‖
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow)
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact alternatingProjections_vonNeumann_rate V₁ V₂ hsup u hm

end MultiplicativeSchwarz

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma inner_finTwo_single_zero_one' (x y : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 2) x, EuclideanSpace.single (1 : Fin 2) y⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma norm_sq_finTwo (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma decomp_finTwo_axis_diag (u : EuclideanSpace ℝ (Fin 2)) :
    u = (u 0 - u 1) • EuclideanSpace.single 0 (1 : ℝ) +
      u 1 • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) := by
  ext i; fin_cases i <;> simp

private lemma decomp_finTwo_axes (u : EuclideanSpace ℝ (Fin 2)) :
    u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private noncomputable def finTwoDecomp (V₀ V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsup : V₀ ⊔ V₁ = ⊤) : SubspaceDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2)) where
  subspace i := if i = 0 then V₀ else V₁
  isClosed _ := Submodule.isClosed_of_finiteDimensional _
  iSup_eq_top := top_le_iff.mp <| hsup ▸ sup_le
    (le_iSup (fun i : Fin 2 ↦ if i = 0 then V₀ else V₁) 0)
    (le_iSup (fun i : Fin 2 ↦ if i = 0 then V₀ else V₁) 1)

/-- Concrete non-orthogonal 2-subspace decomposition witness on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_subspaceDecomposition_conditionNumber_witness :
    ∃ (D : SubspaceDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2))) (C₀ : ℝ)
      (E : Matrix (Fin 2) (Fin 2) ℝ),
      D.subspace 0 = Submodule.euclideanAxisZero ∧ D.subspace 1 = Submodule.euclideanDiagonal ∧
      D.HasStableSplitting C₀ ∧ D.HasStrengthenedCauchySchwarz E ∧
      E 0 1 = (Real.sqrt 2)⁻¹ ∧ C₀⁻¹ ^ 2 ≤ minRayleigh D.additiveSchwarzOp ∧
      symmConditionNumber D.additiveSchwarzOp ≤ C₀ ^ 2 * symmMatrixRayleighBound E ∧
      0 < (D.subspace 0).friedrichsDualCosine (D.subspace 1) ∧
      (D.subspace 0).friedrichsDualCosine (D.subspace 1) < 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), ∀ m : ℕ, 1 ≤ m →
        ‖(D.subspace 0).alternatingResidual (D.subspace 1) m u‖ ≤
          ((D.subspace 0).friedrichsDualCosine (D.subspace 1)) ^ (2 * m - 1) * ‖u‖ := by
  have hsup01 : Submodule.euclideanAxisZero ⊔ Submodule.euclideanDiagonal = ⊤ := by
    rw [eq_top_iff]; intro u _; rw [decomp_finTwo_axis_diag u]
    exact Submodule.add_mem_sup
      (by rw [Submodule.euclideanAxisZero_def, Submodule.mem_span_singleton]; exact ⟨_, rfl⟩)
      (by rw [Submodule.euclideanDiagonal_def, Submodule.mem_span_singleton]; exact ⟨_, rfl⟩)
  let D := finTwoDecomp Submodule.euclideanAxisZero Submodule.euclideanDiagonal hsup01
  have hS0 : D.subspace 0 = Submodule.euclideanAxisZero := rfl
  have hS1 : D.subspace 1 = Submodule.euclideanDiagonal := rfl
  have hsplit : D.HasStableSplitting 2 := ⟨by norm_num, fun u ↦ by
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then (u 0 - u 1) • EuclideanSpace.single 0 (1 : ℝ)
      else u 1 • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
    refine ⟨w, fun i ↦ ?_, by rw [Fin.sum_univ_two]; exact decomp_finTwo_axis_diag u, ?_⟩
    · fin_cases i <;> [change _ ∈ D.subspace 0; change _ ∈ D.subspace 1]
      · rw [hS0, Submodule.euclideanAxisZero_def]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      · rw [hS1, Submodule.euclideanDiagonal_def]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · have hw0 : ‖w 0‖ ^ 2 = (u 0 - u 1) ^ 2 := by rw [norm_sq_finTwo]; simp [w]
      have hw1 : ‖w 1‖ ^ 2 = 2 * u 1 ^ 2 := by rw [norm_sq_finTwo]; simp [w]; ring
      rw [Fin.sum_univ_two, hw0, hw1, norm_sq_finTwo]
      nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0)]⟩
  let E : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (D.subspace i).strengthenedCauchySchwarzConst (D.subspace j)
  have hE := D.hasStrengthenedCauchySchwarz_canonical
  have hE01 : E 0 1 = (Real.sqrt 2)⁻¹ := by
    simp only [E, Matrix.of_apply, hS0, hS1, Submodule.euclideanAxisZero_def,
      Submodule.euclideanDiagonal_def]
    have hscs := Submodule.strengthenedCauchySchwarzConst_finTwo_axis_diag_eq
    dsimp only at hscs; rw [hscs.2.1, one_div]
  have : CompleteSpace ↥(D.subspace 0) := (D.isClosed 0).completeSpace_coe
  have : CompleteSpace ↥(D.subspace 1) := (D.isClosed 1).completeSpace_coe
  refine ⟨D, 2, E, hS0, hS1, hsplit, hE, hE01, lions_stableSplitting_minEigenvalue_ge D hsplit,
    additiveSchwarz_conditionNumber_le D hsplit hE, ?_, ?_, fun u m hm ↦
      alternatingProjections_vonNeumann_rate _ _ (by simpa [hS0, hS1] using hsup01) u hm⟩
  · simpa [hS0, hS1] using Submodule.friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal_pos
  · simpa [hS0, hS1] using Submodule.friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal_lt_one

/-- Concrete orthogonal 2-subspace decomposition witness on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_orthogonal_subspaceDecomposition_coloring_witness :
    ∃ D : SubspaceDecomposition (Fin 2) (EuclideanSpace ℝ (Fin 2)),
      D.subspace 0 = Submodule.euclideanAxisZero ∧ D.subspace 1 = Submodule.euclideanAxisOne ∧
      D.HasOrthogonalColoring 1 ∧ symmConditionNumber D.additiveSchwarzOp = 1 ∧
      D.multiplicativeSchwarzOp = 0 := by
  have hsup01 : Submodule.euclideanAxisZero ⊔ Submodule.euclideanAxisOne = ⊤ := by
    rw [eq_top_iff]; intro u _; rw [decomp_finTwo_axes u]
    exact Submodule.add_mem_sup
      (by rw [Submodule.euclideanAxisZero_def, Submodule.mem_span_singleton]; exact ⟨_, rfl⟩)
      (by rw [Submodule.euclideanAxisOne_def, Submodule.mem_span_singleton]; exact ⟨_, rfl⟩)
  let D := finTwoDecomp Submodule.euclideanAxisZero Submodule.euclideanAxisOne hsup01
  have hS0 : D.subspace 0 = Submodule.euclideanAxisZero := rfl
  have hS1 : D.subspace 1 = Submodule.euclideanAxisOne := rfl
  have horth01 : Submodule.euclideanAxisZero ⟂ Submodule.euclideanAxisOne := by
    rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
    rw [Submodule.euclideanAxisZero_def, Submodule.mem_span_singleton] at hu
    rw [Submodule.euclideanAxisOne_def, Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
    rw [real_inner_smul_left, real_inner_smul_right, inner_finTwo_single_zero_one', mul_zero,
      mul_zero]
  have hcol : D.HasOrthogonalColoring 1 := ⟨fun _ ↦ 0, fun i j _ hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simpa [hS0, hS1] using horth01 |
        simpa [hS0, hS1] using horth01.symm⟩
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have had_eq_id : D.additiveSchwarzOp = I := by
    ext u; rw [D.additiveSchwarzOp_apply, Fin.sum_univ_two]
    have h0 : D.proj 0 u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [D.proj_def]; have : CompleteSpace (D.subspace 0) := (D.isClosed 0).completeSpace_coe
      refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
      · rw [hS0, Submodule.euclideanAxisZero_def, Submodule.mem_span_singleton]; exact ⟨_, rfl⟩
      · rw [hS0, Submodule.euclideanAxisZero_def,
        Submodule.mem_orthogonal_singleton_iff_inner_right,
          show u - u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
            u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by ext i; fin_cases i <;> simp,
          real_inner_smul_right, inner_finTwo_single_zero_one', mul_zero]
    have h1 : D.proj 1 u = u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      rw [D.proj_def]; have : CompleteSpace (D.subspace 1) := (D.isClosed 1).completeSpace_coe
      refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
      · rw [hS1, Submodule.euclideanAxisOne_def, Submodule.mem_span_singleton]; exact ⟨_, rfl⟩
      · rw [hS1, Submodule.euclideanAxisOne_def, Submodule.mem_orthogonal_singleton_iff_inner_right,
          show u - u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
            u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by ext i; fin_cases i <;> simp,
          real_inner_smul_right, real_inner_comm, inner_finTwo_single_zero_one', mul_zero]
    rw [h0, h1, ← decomp_finTwo_axes u]; rfl
  have hcond : symmConditionNumber D.additiveSchwarzOp = 1 := by
    rw [had_eq_id, symmConditionNumber_def]; obtain ⟨_, u, hu, _⟩ := rayleighSet_nonempty I
    have hmin : minRayleigh I = 1 := le_antisymm
      (by simpa [I, hu] using minRayleigh_mul_norm_sq_le I u)
      ((le_minRayleigh_iff I).2 fun _ ↦ by simp [I])
    have hmax : maxRayleigh I = 1 := le_antisymm
      ((maxRayleigh_le_iff I).2 fun _ ↦ by simp [I])
      (by simpa [I, hu] using inner_le_maxRayleigh_mul_norm_sq I u)
    rw [hmin, hmax, div_one]
  have hmult : D.multiplicativeSchwarzOp = 0 := by
    have : CompleteSpace (D.subspace 0) := (D.isClosed 0).completeSpace_coe
    have : CompleteSpace (D.subspace 1) := (D.isClosed 1).completeSpace_coe
    rw [multiplicativeSchwarzOp_finTwo_eq_alternatingResidual D]
    exact ContinuousLinearMap.ext fun f ↦ by
      simpa [hS0, hS1] using Submodule.alternatingResidual_one_euclideanAxisZero_euclideanAxisOne f
  exact ⟨D, hS0, hS1, hcol, hcond, hmult⟩

end Witnesses

end PaperLib.NumericalAnalysis.DomainDecomposition
