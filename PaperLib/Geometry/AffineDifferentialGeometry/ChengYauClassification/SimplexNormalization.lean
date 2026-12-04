module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ExactBarriers
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Affine Simplex Normalization and Quantitative Boundary Barriers

Provides the geometric normalization and quantitative barrier estimates needed for Blaschke-metric
completeness of classical Cheng–Yau potentials on bounded open convex domains `Ω ⊆ ℝⁿ` (`1 ≤ n`):

1. `TauCeti.interior_closure_eq_of_isOpen_convex`: for open convex `Ω ⊆ ℝⁿ`,
   `interior (closure Ω) = Ω`.
2. `TauCeti.exists_affine_normalization_of_bounded_open_convex`: elementary max-volume simplex
   normalization mapping any bounded nonempty open convex domain `Ω ⊆ ℝⁿ` by an invertible affine
   map onto a domain `Ω̂` satisfying `ball 0 1 ⊆ Ω̂ ⊆ ball 0 (simplexOuterRadius n)`.
3. `TauCeti.chengYauPDE_comp_affineEquiv`: transformation of gradients, Hessians, and the
   Cheng–Yau Monge–Ampère operator `(-u)^(n+2) det(D² u)` under invertible affine maps and
   positive scalar rescaling.
4. `TauCeti.neg_le_rpow_dist_of_bounded_chengYauPotential`,
   `TauCeti.ball_subset_of_chengYauPotential_lt`, and `TauCeti.norm_gradient_le_of_convex_ball`:
   quantitative supporting-simplex boundary decay, explicit sublevel distance margin, and interior
   gradient bound by convexity.
-/

@[expose] public section

open Filter Metric Module Set Topology InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Outer ball radius `2 (n + 1)³` for the max-volume simplex normalization of a bounded open
convex domain in `ℝⁿ`. -/
def simplexOuterRadius (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) ^ 3

@[simp]
theorem simplexOuterRadius_def (n : ℕ) :
    simplexOuterRadius n = 2 * ((n : ℝ) + 1) ^ 3 := rfl

lemma simplexOuterRadius_pos (n : ℕ) : 0 < simplexOuterRadius n := by
  unfold simplexOuterRadius; positivity

lemma one_le_simplexOuterRadius (n : ℕ) : 1 ≤ simplexOuterRadius n := by
  unfold simplexOuterRadius
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ h1
  linarith

/-- Explicit positive distance margin from `frontier Ω` for the sublevel set `{u < -c₀}` of a
Cheng–Yau potential on a bounded open convex domain `Ω ⊆ ball 0 K`. -/
noncomputable def sublevelMargin (n : ℕ) (K c₀ : ℝ) : ℝ :=
  (c₀ / (Real.sqrt ((n : ℝ) + 1) *
    ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)))) ^ (n + 1)

@[simp]
theorem sublevelMargin_def (n : ℕ) (K c₀ : ℝ) :
    sublevelMargin n K c₀ =
      (c₀ / (Real.sqrt ((n : ℝ) + 1) *
        ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)))) ^ (n + 1) := rfl

lemma sublevelMargin_pos {K c₀ : ℝ} (hK : 0 < K) (hc₀ : 0 < c₀) :
    0 < sublevelMargin n K c₀ := by
  unfold sublevelMargin
  have hden1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hbase : 0 < (2 * (n : ℝ) + 2) * (2 * K + 1) := by positivity
  have hden2 : 0 < ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
    Real.rpow_pos_of_pos hbase _
  exact pow_pos (div_pos hc₀ (mul_pos hden1 hden2)) _

/-! ### Convexity and `interior (closure Ω) = Ω` -/

/-- An open convex set `Ω ⊆ ℝⁿ` equals the interior of its closure. -/
theorem interior_closure_eq_of_isOpen_convex {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) :
    interior (closure Ω) = Ω := by
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hΩ_open)
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    by_cases hxeq : x = x₀
    · rwa [hxeq]
    · have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
      let t : ℝ := r / (2 * ‖x - x₀‖)
      have ht_pos : 0 < t := by positivity
      let y : E := x + t • (x - x₀)
      have hy_cl : y ∈ closure Ω := interior_subset (hr (by
        rw [mem_ball, dist_eq_norm, show y - x = t • (x - x₀) by simp [y],
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖x - x₀‖ = r / 2 := by simp only [t]; field_simp [hnorm_pos.ne']
          _ < r := by linarith))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
      let α : ℝ := t / (1 + t)
      have hα_pos : 0 < α := by positivity
      have h1α : 0 < 1 - α := by
        have h : 1 - α = 1 / (1 + t) := by
          simp only [α]; field_simp [(by positivity : 1 + t ≠ 0)]; ring
        rw [h]; positivity
      obtain ⟨w, hwΩ, hwy⟩ := Metric.mem_closure_iff.mp hy_cl (ρ * α / (1 - α)) (by positivity)
      let z : E := x₀ + ((1 - α) / α) • (y - w)
      have hz_mem : z ∈ Ω := hρ (by
        rw [mem_ball, dist_eq_norm, show z - x₀ = ((1 - α) / α) • (y - w) by simp [z],
          norm_smul, Real.norm_of_nonneg (div_nonneg h1α.le hα_pos.le)]
        rw [dist_eq_norm] at hwy
        calc ((1 - α) / α) * ‖y - w‖ < ((1 - α) / α) * (ρ * α / (1 - α)) :=
              mul_lt_mul_of_pos_left hwy (div_pos h1α hα_pos)
          _ = ρ := by field_simp [hα_pos.ne', h1α.ne'])
      have hx_comb : x = α • z + (1 - α) • w := by
        have h1t : 1 + t ≠ 0 := by positivity
        have hx_y : x = α • x₀ + (1 - α) • y := by
          have h1 : 1 - α = 1 / (1 + t) := by simp only [α]; field_simp [h1t]; ring
          rw [h1]
          dsimp only [y, α]
          rw [smul_add, smul_smul, smul_sub]
          have hc1 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp [h1t]; ring
          have hc2 : 1 / (1 + t) * t = t / (1 + t) := by ring
          rw [hc2]
          calc x = (1 : ℝ) • x := (one_smul ℝ x).symm
            _ = (1 / (1 + t) + t / (1 + t)) • x := by rw [add_comm, hc1]
            _ = (1 / (1 + t)) • x + (t / (1 + t)) • x := add_smul _ _ _
            _ = (t / (1 + t)) • x₀ + ((1 / (1 + t)) • x +
                  ((t / (1 + t)) • x - (t / (1 + t)) • x₀)) := by abel
        rw [hx_y]
        dsimp only [z]
        conv_rhs =>
          rw [smul_add, smul_smul, mul_div_cancel₀ (1 - α) hα_pos.ne', smul_sub, add_assoc,
            sub_add_cancel]
      rw [hx_comb]
      exact hΩ_conv hz_mem hwΩ hα_pos.le h1α.le (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hne] at hx ⊢
    simp at hx

/-! ### Max-volume simplex affine normalization -/

lemma det_updateCol_one (j : Fin n) (x : Fin n → ℝ) :
    (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) j x).det = x j := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
    rw [Finset.prod_eq_single j]
    · simp [Matrix.updateCol_self]
    · intro i _ hij
      simp [Matrix.updateCol_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro σ _ hσ
    have hne : ∃ i : Fin n, i ≠ j ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hσ
      refine Equiv.ext fun i ↦ ?_
      change σ i = i
      by_cases hij : i = j
      · rw [hij]
        by_contra hji
        have hfix := hall (σ j) hji
        exact hji (σ.injective hfix)
      · exact hall i hij
    obtain ⟨i, hij, hσi⟩ := hne
    have h0 : Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) j x (σ i) i = 0 := by
      rw [Matrix.updateCol_ne hij, Matrix.one_apply_ne hσi]
    rw [Finset.prod_eq_zero (f := fun k ↦
        Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) j x (σ k) k) (Finset.mem_univ i) h0,
      smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`1 ≤ n`) can be mapped by an invertible
affine map `y ↦ L y + b` onto a normalized domain containing `ball 0 1` and contained in
`ball 0 (simplexOuterRadius n)`. -/
theorem exists_affine_normalization_of_bounded_open_convex (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ (L : E ≃L[ℝ] E) (b : E),
      ball (0 : E) 1 ⊆ (fun y ↦ L y + b) '' Ω ∧
      (fun y ↦ L y + b) '' Ω ⊆ ball (0 : E) (simplexOuterRadius n) := by
  let S : Set (Fin (n + 1) → E) := Set.pi Set.univ fun _ ↦ closure Ω
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ hΩ_bdd.isCompact_closure
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hS_ne : S.Nonempty := ⟨fun _ ↦ x₀, fun _ _ ↦ subset_closure hx₀⟩
  let mat : (Fin (n + 1) → E) → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ Matrix.of fun i j : Fin n ↦ (p j.succ - p 0) i
  let vol : (Fin (n + 1) → E) → ℝ := fun p ↦ |(mat p).det|
  have hmat_cont : Continuous mat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc1 : Continuous fun p : Fin (n + 1) → E ↦ p j.succ := continuous_apply j.succ
    have hc0 : Continuous fun p : Fin (n + 1) → E ↦ p 0 := continuous_apply 0
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp (hc1.sub hc0)
  have hvol_cont : Continuous vol := hmat_cont.matrix_det.abs
  obtain ⟨p, hpS, hp_max⟩ := hS_comp.exists_isMaxOn hS_ne hvol_cont.continuousOn
  have hp_pos : 0 < vol p := by
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    let q : Fin (n + 1) → E :=
      Fin.cases x₀ (fun j ↦ x₀ + (r / 2) • EuclideanSpace.single j (1 : ℝ))
    have hqS : q ∈ S := fun k _ ↦ by
      refine Fin.cases (subset_closure hx₀) (fun j ↦ subset_closure (hr ?_)) k
      simp only [q, Fin.cases_succ, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), PiLp.norm_single, norm_one, mul_one]
      linarith
    have hmat_q : mat q = (r / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mat, q]
      · simp [mat, q, hij]
    have hvol_q : vol q = (r / 2) ^ n := by
      simp only [vol, hmat_q, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        abs_of_pos (pow_pos (by positivity : 0 < r / 2) n)]
    have hle : vol q ≤ vol p := hp_max hqS
    linarith [pow_pos (by positivity : 0 < r / 2) n]
  let M : Matrix (Fin n) (Fin n) ℝ := mat p
  have hM_det_ne : M.det ≠ 0 := abs_pos.mp hp_pos
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  let A : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap (ofCoordMatrix M⁻¹).toLinearMap (ofCoordMatrix M).toLinearMap
          (LinearMap.ext fun v ↦ by
            change ofCoordMatrix M⁻¹ (ofCoordMatrix M v) = v
            have h := congrArg (fun T : E →L[ℝ] E ↦ T v)
              (show (ofCoordMatrix M⁻¹).comp (ofCoordMatrix M) = ContinuousLinearMap.id ℝ E by
                rw [← ofCoordMatrix_coordMatrix ((ofCoordMatrix M⁻¹).comp (ofCoordMatrix M)),
                  coordMatrix_comp, coordMatrix_ofCoordMatrix, coordMatrix_ofCoordMatrix,
                  Matrix.nonsing_inv_mul M hM_unit, ← coordMatrix_id, ofCoordMatrix_coordMatrix])
            simpa using h)
          (LinearMap.ext fun v ↦ by
            change ofCoordMatrix M (ofCoordMatrix M⁻¹ v) = v
            have h := congrArg (fun T : E →L[ℝ] E ↦ T v)
              (show (ofCoordMatrix M).comp (ofCoordMatrix M⁻¹) = ContinuousLinearMap.id ℝ E by
                rw [← ofCoordMatrix_coordMatrix ((ofCoordMatrix M).comp (ofCoordMatrix M⁻¹)),
                  coordMatrix_comp, coordMatrix_ofCoordMatrix, coordMatrix_ofCoordMatrix,
                  Matrix.mul_nonsing_inv M hM_unit, ← coordMatrix_id, ofCoordMatrix_coordMatrix])
            simpa using h)
      continuous_toFun := (ofCoordMatrix M⁻¹).continuous
      continuous_invFun := (ofCoordMatrix M).continuous }
  have hA_apply : ∀ v : E, A v = ofCoordMatrix M⁻¹ v := fun _ ↦ rfl
  have hAs_apply : ∀ v : E, A.symm v = ofCoordMatrix M v := fun _ ↦ rfl
  have hA_edge : ∀ j : Fin n, A (p j.succ - p 0) = EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
    apply A.symm.injective
    rw [A.symm_apply_apply, hAs_apply]
    ext i
    rw [ofCoordMatrix_apply]
    symm
    change ∑ k : Fin n, M i k * (EuclideanSpace.single j (1 : ℝ)).ofLp k = _
    rw [Finset.sum_eq_single j]
    · simp [M, mat]
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  let Φ : E ≃ₜ E :=
    (Homeomorph.subRight (p 0)).trans A.toHomeomorph
  have hΦ_apply : ∀ y : E, Φ y = A (y - p 0) := fun _ ↦ rfl
  let Ω₁ : Set E := Φ '' Ω
  have hΩ₁_open : IsOpen Ω₁ := Φ.isOpenMap Ω hΩ_open
  have hΩ₁_conv : Convex ℝ Ω₁ := by
    have haff : ∀ y₁ y₂ : E, ∀ a b : ℝ, a + b = 1 →
        Φ (a • y₁ + b • y₂) = a • Φ y₁ + b • Φ y₂ := fun y₁ y₂ a b hab ↦ by
      simp only [hΦ_apply, ← map_smul, ← map_add]
      congr 1
      calc a • y₁ + b • y₂ - p 0 = a • y₁ + b • y₂ - (a + b) • p 0 := by rw [hab, one_smul]
        _ = a • (y₁ - p 0) + b • (y₂ - p 0) := by rw [add_smul, smul_sub, smul_sub]; abel
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    exact ⟨a • y₁ + b • y₂, hΩ_conv hy₁ hy₂ ha hb hab, haff y₁ y₂ a b hab⟩
  have hcl_eq : closure Ω₁ = Φ '' closure Ω := Φ.image_closure Ω |>.symm
  have hcoord_le : ∀ x ∈ closure Ω₁, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦ by
    rw [hcl_eq] at hx
    obtain ⟨y, hy_cl, rfl⟩ := hx
    let q : Fin (n + 1) → E := Function.update p j.succ y
    have hqS : q ∈ S := fun k _ ↦ by
      by_cases hk : k = j.succ
      · subst hk; simpa [q] using hy_cl
      · simpa [q, hk] using hpS k (mem_univ _)
    have hmul : M⁻¹ * mat q = Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) j (Φ y).ofLp := by
      ext i k
      have hcol : ∀ u : E, (M⁻¹ *ᵥ u.ofLp) i = A u i := fun u ↦ by
        rw [hA_apply, ofCoordMatrix_apply]; rfl
      have hLHS : (M⁻¹ * mat q) i k = A (q k.succ - q 0) i := by
        rw [Matrix.mul_apply, ← hcol]; rfl
      rw [hLHS]
      have hq0 : q 0 = p 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm y p
      by_cases hkj : k = j
      · subst hkj
        rw [Matrix.updateCol_self, hq0]
        dsimp only [q]
        rw [Function.update_self]; rfl
      · rw [Matrix.updateCol_ne hkj, hq0]
        dsimp only [q]
        rw [Function.update_of_ne (fun h ↦ hkj (Fin.succ_inj.mp h)), hA_edge k,
          PiLp.single_apply, Matrix.one_apply]
    have hdet : |(Φ y) j| = |M.det|⁻¹ * vol q := by
      have h1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, det_updateCol_one] at h1
      have h2 := congrArg abs h1
      simpa only [abs_mul, abs_inv, Ring.inverse_eq_inv', vol] using h2.symm
    rw [hdet]
    have hle : vol q ≤ vol p := hp_max hqS
    calc |M.det|⁻¹ * vol q ≤ |M.det|⁻¹ * vol p :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg _))
      _ = 1 := inv_mul_cancel₀ (abs_pos.mpr hM_det_ne).ne'
  have hsimplex_sub : openStandardSimplex n ⊆ Ω₁ := by
    have hcl_sub : openStandardSimplex n ⊆ closure Ω₁ := fun x hx ↦ by
      have h0_mem : (0 : E) ∈ closure Ω₁ := by
        rw [hcl_eq]; exact ⟨p 0, hpS 0 (mem_univ _), by simp [hΦ_apply]⟩
      have he_mem : ∀ j : Fin n, EuclideanSpace.single j (1 : ℝ) ∈ closure Ω₁ := fun j ↦ by
        rw [hcl_eq]; exact ⟨p j.succ, hpS j.succ (mem_univ _), by rw [hΦ_apply, hA_edge j]⟩
      let w : Fin (n + 1) → ℝ := Fin.cases (1 - ∑ j : Fin n, x j) (fun j ↦ x j)
      let v : Fin (n + 1) → E := Fin.cases (0 : E) (fun j ↦ EuclideanSpace.single j (1 : ℝ))
      have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w k := fun k _ ↦
        Fin.cases (sub_nonneg.mpr hx.2.le) (fun j ↦ (hx.1 j).le) k
      have hw_sum : ∑ k : Fin (n + 1), w k = 1 := by
        rw [Fin.sum_univ_succ]; simp [w]
      have hv_mem : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), v k ∈ closure Ω₁ := fun k _ ↦
        Fin.cases h0_mem he_mem k
      have hx_eq : x = ∑ k : Fin (n + 1), w k • v k := by
        rw [Fin.sum_univ_succ]
        simp only [w, v, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add]
        ext i
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hx_eq]
      exact (hΩ₁_conv.closure).sum_mem hw_nonneg hw_sum hv_mem
    rw [← interior_closure_eq_of_isOpen_convex hΩ₁_open hΩ₁_conv]
    exact interior_maximal hcl_sub (isOpen_openStandardSimplex n)
  let c₀ : ℝ := 1 / ((n : ℝ) + 1)
  let b_Δ : E := (WithLp.equiv 2 (Fin n → ℝ)).symm fun _ ↦ c₀
  let s : ℝ := ((n : ℝ) + 1) ^ 2
  have hs_pos : 0 < s := by positivity
  have hball_sub : ball b_Δ s⁻¹ ⊆ Ω₁ := fun x hx ↦ hsimplex_sub (by
    rw [mem_ball, dist_eq_norm] at hx
    have hcoord : ∀ j : Fin n, |x j - c₀| < s⁻¹ := fun j ↦ by
      calc |x j - c₀| = ‖(x - b_Δ) j‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖x - b_Δ‖ := PiLp.norm_apply_le (x - b_Δ) j
        _ < s⁻¹ := hx
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h1 := (abs_lt.mp (hcoord j)).1
      have h2 : s⁻¹ < c₀ := by
        simp only [s, c₀]
        rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      linarith
    · have hsum_le : ∑ j : Fin n, (x j - c₀) < (n : ℝ) * s⁻¹ := by
        have hlt : ∑ j : Fin n, (x j - c₀) < ∑ _j : Fin n, s⁻¹ :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            fun j _ ↦ (abs_lt.mp (hcoord j)).2
        simpa using hlt
      have hsum_c₀ : ∑ _j : Fin n, c₀ = (n : ℝ) * c₀ := by simp
      have hsplit : ∑ j : Fin n, x j = ∑ j : Fin n, (x j - c₀) + (n : ℝ) * c₀ := by
        rw [← hsum_c₀, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit]
      have hbound : (n : ℝ) * s⁻¹ + (n : ℝ) * c₀ < 1 := by
        simp only [s, c₀]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        rw [show (n : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹ + (n : ℝ) * (1 / ((n : ℝ) + 1)) =
            ((n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) + 1) ^ 2 by
              field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring]
        rw [div_lt_one hpos]
        nlinarith
      linarith)
  let L : E ≃L[ℝ] E := A.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs_pos.ne'))
  let b : E := -(s • (A (p 0) + b_Δ))
  have hLb : ∀ y : E, L y + b = s • (Φ y - b_Δ) := fun y ↦ by
    change s • A y + -(s • (A (p 0) + b_Δ)) = s • (A (y - p 0) - b_Δ)
    rw [map_sub, smul_sub, smul_add, smul_sub]
    abel
  refine ⟨L, b, fun z hz ↦ ?_, ?_⟩
  · let x : E := b_Δ + s⁻¹ • z
    have hx_mem : x ∈ Ω₁ := hball_sub (by
      rw [mem_ball, dist_eq_norm, show x - b_Δ = s⁻¹ • z by simp [x],
        norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs_pos).le]
      rw [mem_ball, dist_zero_right] at hz
      calc s⁻¹ * ‖z‖ < s⁻¹ * 1 := mul_lt_mul_of_pos_left hz (inv_pos.mpr hs_pos)
        _ = s⁻¹ := mul_one _)
    obtain ⟨y, hyΩ, hyx⟩ := hx_mem
    refine ⟨y, hyΩ, ?_⟩
    dsimp only
    rw [hLb, hyx]
    simp [x, smul_smul, mul_inv_cancel₀ hs_pos.ne']
  · rintro _ ⟨y, hyΩ, rfl⟩
    dsimp only
    rw [hLb, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hnorm_sq : ‖Φ y - b_Δ‖ ^ 2 < (2 * ((n : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin n, ‖(Φ y - b_Δ) j‖ ^ 2 ≤ 4 := fun j ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        have h1 : |(Φ y) j| ≤ 1 := hcoord_le (Φ y) (subset_closure ⟨y, hyΩ, rfl⟩) j
        have hc0 : 0 ≤ c₀ := by positivity
        have hc1 : c₀ ≤ 1 := by
          simp only [c₀]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hdiff : |(Φ y) j - c₀| ≤ 2 := by
          have := abs_le.mp h1
          rw [abs_le]; constructor <;> linarith
        change ((Φ y) j - c₀) ^ 2 ≤ 4
        nlinarith [sq_abs ((Φ y) j - c₀), abs_nonneg ((Φ y) j - c₀)]
      calc ∑ j : Fin n, ‖(Φ y - b_Δ) j‖ ^ 2 ≤ ∑ _j : Fin n, (4 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 4 * (n : ℝ) := by simp [mul_comm]
        _ < (2 * ((n : ℝ) + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hnorm_lt : ‖Φ y - b_Δ‖ < 2 * ((n : ℝ) + 1) := by
      nlinarith [norm_nonneg (Φ y - b_Δ), (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
    calc s * ‖Φ y - b_Δ‖ < s * (2 * ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left hnorm_lt hs_pos
      _ = simplexOuterRadius n := by simp only [s, simplexOuterRadius]; ring

/-! ### Adjoint determinant and affine transformation of the Cheng–Yau PDE -/

lemma coordMatrix_adjoint (A : E →L[ℝ] E) :
    coordMatrix (ContinuousLinearMap.adjoint A) = (coordMatrix A)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, coordMatrix_apply, coordMatrix_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

lemma det_adjoint (A : E →L[ℝ] E) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  rw [det_toLinearMap_eq_coordMatrix_det, det_toLinearMap_eq_coordMatrix_det,
    coordMatrix_adjoint, Matrix.det_transpose]

/-- Under an invertible affine reparametrization and positive scalar rescaling
`v(y) = c * u(L⁻¹ (y - b))`, the gradient, Hessian, and Cheng–Yau Monge–Ampère operator transform
algebraically with determinant factor `c^(2n+2) / (det L)²`. -/
theorem chengYauPDE_comp_affineEquiv
    {Ω : Set E} (hΩ_open : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (L : E ≃L[ℝ] E) (b : E) {c : ℝ} (_hc : 0 < c) :
    let v : E → ℝ := fun y ↦ c * u (L.symm (y - b))
    ∀ y : E, L.symm (y - b) ∈ Ω →
      ∇ v y = c • ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap
        (∇ u (L.symm (y - b))) ∧
      fderiv ℝ (∇ v) y = c •
        ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).comp
          ((fderiv ℝ (∇ u) (L.symm (y - b))).comp L.symm.toContinuousLinearMap)) ∧
      (∀ w : E, ⟪fderiv ℝ (∇ v) y (L w), L w⟫_ℝ =
        c * ⟪fderiv ℝ (∇ u) (L.symm (y - b)) w, w⟫_ℝ) ∧
      (-v y) ^ (n + 2) * (fderiv ℝ (∇ v) y).det =
        c ^ (2 * n + 2) * (L.toContinuousLinearMap.det ^ 2)⁻¹ *
          ((-u (L.symm (y - b))) ^ (n + 2) * (fderiv ℝ (∇ u) (L.symm (y - b))).det) := by
  intro v y hy
  let φ : E → E := fun z ↦ L.symm (z - b)
  have hφ_deriv : ∀ z : E, HasFDerivAt φ L.symm.toContinuousLinearMap z := fun z ↦ by
    have hsub : HasFDerivAt (fun w : E ↦ w - b) (ContinuousLinearMap.id ℝ E) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).fun_sub (hasFDerivAt_const (𝕜 := ℝ) b z)).congr_fderiv
        (by simp)
    exact (L.symm.toContinuousLinearMap.hasFDerivAt.comp z hsub).congr_fderiv (by ext w; simp)
  have hφ_cont : Continuous φ := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hopen_pre : IsOpen (φ ⁻¹' Ω) := hΩ_open.preimage hφ_cont
  have hgrad_all : ∀ z ∈ φ ⁻¹' Ω,
      ∇ v z = c • ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap (∇ u (φ z)) := by
    intro z hz
    have hu_at := hu.contDiffAt (hΩ_open.mem_nhds hz)
    have hdu : HasFDerivAt u (InnerProductSpace.toDual ℝ E (∇ u (φ z))) (φ z) :=
      (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
    have hcomp := (hdu.comp z (hφ_deriv z)).const_mul c
    have hgv : HasGradientAt v
        (c • ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap (∇ u (φ z))) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      change _ = ⟪c • ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap (∇ u (φ z)), w⟫_ℝ
      simp only [inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
        smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    exact hgv.gradient
  have hgrad_y := hgrad_all y hy
  have hfderiv_y : fderiv ℝ (∇ v) y = c •
      ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).comp
        ((fderiv ℝ (∇ u) (φ y)).comp L.symm.toContinuousLinearMap)) := by
    have hev : ∇ v =ᶠ[𝓝 y] fun z ↦
        c • ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap (∇ u (φ z)) := by
      filter_upwards [hopen_pre.mem_nhds hy] with z hz
      exact hgrad_all z hz
    have hdu_diff : DifferentiableAt ℝ (∇ u) (φ y) := by
      have hu_at := hu.contDiffAt (hΩ_open.mem_nhds hy)
      have hcd1 : ContDiffAt ℝ 1 (∇ u) (φ y) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (φ y)
          (hu_at.fderiv_right (m := (1 : ℕ)) (by decide))
      exact hcd1.differentiableAt (by simp)
    have h1 := hdu_diff.hasFDerivAt.comp y (hφ_deriv y)
    have h2 : HasFDerivAt
        (fun z ↦ c • ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap (∇ u (φ z)))
        (c • ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).comp
          ((fderiv ℝ (∇ u) (φ y)).comp L.symm.toContinuousLinearMap))) y :=
      ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).hasFDerivAt.comp y
        h1).const_smul c
    rw [hev.fderiv_eq, h2.fderiv]
  refine ⟨hgrad_y, hfderiv_y, fun w ↦ ?_, ?_⟩
  · rw [hfderiv_y]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left]
    change c * ⟪fderiv ℝ (∇ u) (φ y) (L.symm (L w)), L.symm (L w)⟫_ℝ = _
    rw [L.symm_apply_apply]
  · have hdet_prod : L.toContinuousLinearMap.det * L.symm.toContinuousLinearMap.det = 1 := by
      change L.toContinuousLinearMap.toLinearMap.det *
        L.symm.toContinuousLinearMap.toLinearMap.det = 1
      rw [← LinearMap.det_comp]
      have hcomp : L.toContinuousLinearMap.toLinearMap.comp
          L.symm.toContinuousLinearMap.toLinearMap = LinearMap.id :=
        LinearMap.ext fun w ↦ L.apply_symm_apply w
      rw [hcomp, LinearMap.det_id]
    have hdetL_ne : L.toContinuousLinearMap.det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet_prod; exact zero_ne_one hdet_prod
    have hdetLs : L.symm.toContinuousLinearMap.det = (L.toContinuousLinearMap.det)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hdet_prod
    have hdet_hess : (fderiv ℝ (∇ v) y).det =
        c ^ n * (L.toContinuousLinearMap.det ^ 2)⁻¹ * (fderiv ℝ (∇ u) (φ y)).det := by
      rw [hfderiv_y]
      change (c • ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).comp
        ((fderiv ℝ (∇ u) (φ y)).comp L.symm.toContinuousLinearMap))).toLinearMap.det = _
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
      change c ^ n * ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).toLinearMap.comp
        ((fderiv ℝ (∇ u) (φ y)).toLinearMap.comp L.symm.toContinuousLinearMap.toLinearMap)).det = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
      change c ^ n * ((ContinuousLinearMap.adjoint L.symm.toContinuousLinearMap).det *
        ((fderiv ℝ (∇ u) (φ y)).det * L.symm.toContinuousLinearMap.det)) = _
      rw [det_adjoint, hdetLs]
      ring
    have hneg_v : -v y = c * (-u (φ y)) := by simp [v, φ]
    rw [hneg_v, mul_pow, hdet_hess]
    have hpow : c ^ (n + 2) * c ^ n = c ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    calc c ^ (n + 2) * (-u (φ y)) ^ (n + 2) *
          (c ^ n * (L.toContinuousLinearMap.det ^ 2)⁻¹ * (fderiv ℝ (∇ u) (φ y)).det)
        = (c ^ (n + 2) * c ^ n) * (L.toContinuousLinearMap.det ^ 2)⁻¹ *
            ((-u (φ y)) ^ (n + 2) * (fderiv ℝ (∇ u) (φ y)).det) := by ring
      _ = c ^ (2 * n + 2) * (L.toContinuousLinearMap.det ^ 2)⁻¹ *
            ((-u (φ y)) ^ (n + 2) * (fderiv ℝ (∇ u) (φ y)).det) := by rw [hpow]

/-! ### Quantitative supporting-simplex boundary decay and convexity gradient bound -/

/-- **Quantitative supporting-simplex boundary decay**: for any subsolution
`(-u)^(n+2) det(D²u) ≤ 1` on an open convex domain `Ω ⊆ ball 0 K` (`1 ≤ n`, `0 < K`), `-u x`
vanishes at rate `‖x - z‖^(1/(n+1))` with an explicit constant depending only on `n` and `K`. -/
theorem neg_le_rpow_dist_of_bounded_chengYau_le_one (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {K : ℝ} (hK : 0 < K)
    (hΩ_sub : Ω ⊆ ball (0 : E) K) {u : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_neg : ∀ y ∈ Ω, u y < 0) (hu_fr : ∀ y ∈ frontier Ω, u y = 0)
    (hu_pde : ∀ y ∈ Ω, (-u y) ^ (n + 2) * (fderiv ℝ (∇ u) y).det ≤ 1)
    {x z : E} (hx : x ∈ Ω) (hz : z ∈ frontier Ω) :
    -u x ≤ Real.sqrt ((n : ℝ) + 1) *
      ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) := by
  have hz_not_mem : z ∉ Ω := by rw [frontier, hΩ_open.interior_eq] at hz; exact hz.2
  have hz_cl : z ∈ closedBall (0 : E) K :=
    closure_minimal (hΩ_sub.trans ball_subset_closedBall) isClosed_closedBall hz.1
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset hΩ_sub
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hΩ_conv hΩ_open hz_not_mem
  let u₀ : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hu₀_inner : ∀ y ∈ Ω, 0 < ⟪u₀, y - z⟫_ℝ := fun y hy ↦ by
    have hlt := hℓ y hy
    have hlin : ⟪u₀, y - z⟫_ℝ = ℓ y - ℓ z := by
      change ⟪(InnerProductSpace.toDual ℝ E).symm ℓ, y - z⟫_ℝ = _
      rw [InnerProductSpace.toDual_symm_apply, map_sub]
    linarith
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by have := hu₀_inner x hx; simp [h0] at this
  let dir : E := ‖u₀‖⁻¹ • u₀
  have hdir_norm : ‖dir‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hdir_pos : ∀ y ∈ Ω, 0 < ⟪dir, y - z⟫_ℝ := fun y hy ↦ by
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀_ne)) (hu₀_inner y hy)
  have hdir_nonneg : ∀ y ∈ closure Ω, 0 ≤ ⟪dir, y - z⟫_ℝ := fun y hy ↦ by
    have hc : Continuous fun w : E ↦ ⟪dir, w - z⟫_ℝ := by fun_prop
    exact closure_minimal (fun w hw ↦ (hdir_pos w hw).le) (isClosed_le continuous_const hc) hy
  let M : ℝ := 2 * K + 1
  have hM_pos : 0 < M := by positivity
  have hM_lt : ∀ y ∈ Ω, ‖y - z‖ < M := fun y hy ↦ by
    have hyK : ‖y‖ < K := by simpa [mem_ball, dist_zero_right] using hΩ_sub hy
    have hzK : ‖z‖ ≤ K := by simpa [mem_closedBall, dist_zero_right] using hz_cl
    calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
      _ < K + K := by linarith
      _ < M := by simp only [M]; linarith
  have hM_le_cl : ∀ y ∈ closure Ω, ‖y - z‖ ≤ M := fun y hy ↦ by
    have hsub : Ω ⊆ closedBall z M := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact (hM_lt w hw).le
    simpa [mem_closedBall, dist_eq_norm] using closure_minimal hsub isClosed_closedBall hy
  let i₀ : Fin n := ⟨0, hn⟩
  have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ dir) := by
    refine ⟨fun _ ↦ hdir_norm, fun ⟨i, hi⟩ ⟨j, hj⟩ hne ↦ ?_⟩
    simp only [mem_singleton_iff] at hi hj
    exact (hne (Subtype.ext (hi.trans hj.symm))).elim
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b i₀ = dir := hb i₀ rfl
  let Q : E ≃ₗᵢ[ℝ] E := b.repr
  have hQ0 : ∀ y : E, Q y i₀ = ⟪dir, y⟫_ℝ := fun y ↦ by
    change b.repr y i₀ = ⟪dir, y⟫_ℝ
    rw [OrthonormalBasis.repr_apply_apply, hb0]
  have hcoord_le : ∀ (y : E) (i : Fin n), |Q y i| ≤ ‖y‖ := fun y i ↦ by
    calc |Q y i| = ‖Q y i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Q y‖ := PiLp.norm_apply_le (Q y) i
      _ = ‖y‖ := Q.norm_map y
  let s : ℝ := ((2 * (n : ℝ) + 2) * M)⁻¹
  have hs_pos : 0 < s := by positivity
  have hsM : s * M = 1 / (2 * (n : ℝ) + 2) := by simp only [s]; field_simp [hM_pos.ne']
  let a : E := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    if i = i₀ then 0 else 1 / (2 * (n : ℝ) + 2)
  let Φ : E → E := fun y ↦ s • Q (y - z) + a
  let c : ℝ := s ^ (-(n : ℝ) / ((n : ℝ) + 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hs_pos _
  let v : E → ℝ := fun y ↦ c * simplexBarrier (Φ y)
  have hsum_a : ∑ i : Fin n, a i = ((n : ℝ) - 1) / (2 * (n : ℝ) + 2) := by
    have ha_eq : ∀ i : Fin n, a i = if i = i₀ then 0 else 1 / (2 * (n : ℝ) + 2) := fun _ ↦ rfl
    simp only [ha_eq, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul]
    have hcard_ne : (Finset.univ.filter fun i : Fin n ↦ ¬i = i₀).card = n - 1 := by
      have h1 : (Finset.univ.filter fun i : Fin n ↦ ¬i = i₀) = Finset.univ.erase i₀ := by
        ext i; simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [hcard_ne, Nat.cast_sub hn, Nat.cast_one]; ring
  have hΦ_sum_lt : ∀ y : E, ‖y - z‖ ≤ M → ∑ i : Fin n, Φ y i < 1 := fun y hyM ↦ by
    have hsum_Φ : ∑ i : Fin n, Φ y i = ∑ i : Fin n, a i + s * ∑ i : Fin n, Q (y - z) i := by
      simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    rw [hsum_Φ, hsum_a]
    have hsum_Q : ∑ i : Fin n, Q (y - z) i ≤ (n : ℝ) * M := by
      calc ∑ i : Fin n, Q (y - z) i
          ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans ((hcoord_le (y - z) i).trans hyM)
        _ = (n : ℝ) * M := by simp
    have h1 : s * ∑ i : Fin n, Q (y - z) i ≤ (n : ℝ) / (2 * (n : ℝ) + 2) := by
      calc s * ∑ i : Fin n, Q (y - z) i ≤ s * ((n : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum_Q hs_pos.le
        _ = (n : ℝ) * (s * M) := by ring
        _ = (n : ℝ) / (2 * (n : ℝ) + 2) := by rw [hsM]; ring
    have h2 : ((n : ℝ) - 1) / (2 * (n : ℝ) + 2) + (n : ℝ) / (2 * (n : ℝ) + 2) < 1 := by
      rw [← add_div, div_lt_one (by positivity)]; linarith
    linarith
  have hΦ_maps : ∀ y ∈ Ω, Φ y ∈ openStandardSimplex n := fun y hy ↦ by
    refine ⟨fun i ↦ ?_, hΦ_sum_lt y (hM_lt y hy).le⟩
    by_cases hi : i = i₀
    · subst hi
      change 0 < s * Q (y - z) i₀ + a i₀
      rw [hQ0 (y - z), show a i₀ = 0 by simp [a], add_zero]
      exact mul_pos hs_pos (hdir_pos y hy)
    · change 0 < s * Q (y - z) i + a i
      rw [show a i = 1 / (2 * (n : ℝ) + 2) by simp [a, hi]]
      have hbound : -M < Q (y - z) i := by
        have := abs_le.mp (hcoord_le (y - z) i); linarith [hM_lt y hy]
      nlinarith [hsM]
  have hΦ_cl : ∀ y ∈ closure Ω, (∀ i : Fin n, 0 ≤ Φ y i) ∧ ∑ i : Fin n, Φ y i ≤ 1 := fun y hy ↦ by
    refine ⟨fun i ↦ ?_, (hΦ_sum_lt y (hM_le_cl y hy)).le⟩
    by_cases hi : i = i₀
    · subst hi
      change 0 ≤ s * Q (y - z) i₀ + a i₀
      rw [hQ0 (y - z), show a i₀ = 0 by simp [a], add_zero]
      exact mul_nonneg hs_pos.le (hdir_nonneg y hy)
    · change 0 ≤ s * Q (y - z) i + a i
      rw [show a i = 1 / (2 * (n : ℝ) + 2) by simp [a, hi]]
      have hbound : -M ≤ Q (y - z) i := by
        have := abs_le.mp (hcoord_le (y - z) i); linarith [hM_le_cl y hy]
      nlinarith [hsM]
  let S_aff : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_pos.mpr hs_pos).ne')
  let L_aff : E ≃L[ℝ] E := S_aff.trans Q.symm.toContinuousLinearEquiv
  let b_aff : E := z - L_aff a
  have hsmul_apply : ∀ w : E, S_aff w = s⁻¹ • w := fun _ ↦ rfl
  have hΦ_eq : ∀ y : E, Φ y = L_aff.symm (y - b_aff) := fun y ↦ by
    have h1 : L_aff (Φ y) = y - b_aff := by
      simp only [L_aff, b_aff, Φ, ContinuousLinearEquiv.trans_apply, hsmul_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_add, map_smul, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul, Q.symm_apply_apply]
      abel
    rw [← h1, L_aff.symm_apply_apply]
  have hv_eq : v = fun y ↦ c * simplexBarrier (L_aff.symm (y - b_aff)) := by
    ext y; simp [v, hΦ_eq]
  have hdet_Laff : |L_aff.toContinuousLinearMap.det| = s⁻¹ ^ n := by
    have hcomp : L_aff.toContinuousLinearMap =
        Q.symm.toContinuousLinearMap.comp (s⁻¹ • ContinuousLinearMap.id ℝ E) := by
      ext w; simp [L_aff, hsmul_apply]
    have hdetQ : |Q.symm.toContinuousLinearMap.det| = 1 := by
      have hqt : ContinuousLinearMap.adjoint Q.symm.toContinuousLinearMap =
          Q.toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        apply ext_inner_right ℝ; intro w'
        rw [ContinuousLinearMap.adjoint_inner_left]
        simpa [Q.apply_symm_apply] using Q.symm.inner_map_map (Q w) w'
      have hsq : Q.symm.toContinuousLinearMap.det ^ 2 = 1 := by
        have h1 : Q.symm.toContinuousLinearMap.det *
            (ContinuousLinearMap.adjoint Q.symm.toContinuousLinearMap).det = 1 := by
          rw [hqt]
          change Q.symm.toContinuousLinearMap.toLinearMap.det *
            Q.toContinuousLinearMap.toLinearMap.det = 1
          rw [← LinearMap.det_comp]
          have hid : Q.symm.toContinuousLinearMap.toLinearMap.comp
              Q.toContinuousLinearMap.toLinearMap = LinearMap.id :=
            LinearMap.ext fun w ↦ Q.symm_apply_apply w
          rw [hid, LinearMap.det_id]
        rw [det_adjoint] at h1
        nlinarith
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg Q.symm.toContinuousLinearMap.det]
    rw [hcomp]
    change |(Q.symm.toContinuousLinearMap.toLinearMap.comp
      (s⁻¹ • LinearMap.id)).det| = _
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin, abs_mul,
      show |Q.symm.toContinuousLinearMap.toLinearMap.det| = 1 from hdetQ, one_mul,
      abs_of_pos (pow_pos (inv_pos.mpr hs_pos) n)]
  have htrans := chengYauPDE_comp_affineEquiv (isOpen_openStandardSimplex n)
    ((contDiffOn_simplexBarrier n).of_le (by simp)) L_aff b_aff hc_pos
  have hv_le_u : ∀ y ∈ closure Ω, v y ≤ u y := by
    refine le_of_chengYau_ge_of_le_frontier hΩ_open hΩ_bdd
      (by
        have hcont : Continuous v :=
          continuous_const.mul ((continuous_simplexBarrier n).comp
            (by unfold Φ; fun_prop))
        exact hcont.continuousOn)
      hu_cont
      (by
        intro y hy
        rw [hv_eq]
        have hcd := (contDiffOn_simplexBarrier n).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
        have haff_cd : ContDiff ℝ 2 fun w : E ↦ L_aff.symm (w - b_aff) :=
          L_aff.symm.contDiff.comp (contDiff_id.sub contDiff_const)
        exact (contDiffAt_const.mul ((hcd.contDiffAt
          ((isOpen_openStandardSimplex n).mem_nhds (by rw [← hΦ_eq]; exact hΦ_maps y hy))).comp y
          haff_cd.contDiffAt)).contDiffWithinAt)
      hu_cd
      (fun y hy ↦ by
        change c * simplexBarrier (Φ y) < 0
        exact mul_neg_of_pos_of_neg hc_pos (simplexBarrier_neg (hΦ_maps y hy)))
      hu_neg
      (fun y hy w hw ↦ by
        have hmem : L_aff.symm (y - b_aff) ∈ openStandardSimplex n := by
          rw [← hΦ_eq]; exact hΦ_maps y hy
        have hpos := (htrans y hmem).2.2.1 (L_aff.symm w)
        rw [L_aff.apply_symm_apply, ← hv_eq] at hpos
        rw [hpos]
        exact mul_pos hc_pos (inner_fderiv_gradient_simplexBarrier_pos hmem
          (fun h0 ↦ hw (by simpa using congrArg L_aff h0))))
      (fun y hy ↦ by
        rw [hu_fr y hy]
        have hcl := hΦ_cl y hy.1
        exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (simplexBarrier_nonpos hcl.1 hcl.2))
      (fun y hy ↦ by
        have hmem : L_aff.symm (y - b_aff) ∈ openStandardSimplex n := by
          rw [← hΦ_eq]; exact hΦ_maps y hy
        have hpde := (htrans y hmem).2.2.2
        rw [← hv_eq, chengYauPDE_simplexBarrier hmem, mul_one] at hpde
        refine (hu_pde y hy).trans_eq ?_
        rw [hpde]
        have hsq_det : L_aff.toContinuousLinearMap.det ^ 2 = s⁻¹ ^ (2 * n) := by
          rw [← sq_abs, hdet_Laff, ← pow_mul, mul_comm n 2]
        rw [hsq_det, inv_pow, inv_inv]
        have hc_pow : c ^ (2 * n + 2) = s ^ (-(2 * (n : ℝ))) := by
          simp only [c]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
          congr 1
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp [hne]
        rw [hc_pow, ← Real.rpow_natCast s (2 * n), ← Real.rpow_add hs_pos]
        push_cast
        simp)
  have hux_le : -u x ≤ -v x := neg_le_neg (hv_le_u x (subset_closure hx))
  have hΦx : Φ x ∈ openStandardSimplex n := hΦ_maps x hx
  have hprod_le : simplexProd (Φ x) ≤ s * ‖x - z‖ := by
    change (1 - ∑ i : Fin n, Φ x i) * ∏ i : Fin n, Φ x i ≤ s * ‖x - z‖
    have hsum_le1 : 1 - ∑ i : Fin n, Φ x i ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ i : Fin n, Φ x i :=
        Finset.sum_nonneg fun i _ ↦ (hΦx.1 i).le
      linarith
    have hcoord_le1 : ∀ i : Fin n, Φ x i ≤ 1 := fun i ↦ by
      have h1 : Φ x i ≤ ∑ j : Fin n, Φ x j :=
        Finset.single_le_sum (fun j _ ↦ (hΦx.1 j).le) (Finset.mem_univ i)
      linarith [hΦx.2]
    have hprod_erase : ∏ i ∈ Finset.univ.erase i₀, Φ x i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hΦx.1 i).le) (fun i _ ↦ hcoord_le1 i)
    have hprod_eq : ∏ i : Fin n, Φ x i = Φ x i₀ * ∏ i ∈ Finset.univ.erase i₀, Φ x i :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ Φ x i) (Finset.mem_univ i₀)).symm
    have hΦi0 : Φ x i₀ ≤ s * ‖x - z‖ := by
      change s * Q (x - z) i₀ + a i₀ ≤ s * ‖x - z‖
      rw [hQ0 (x - z), show a i₀ = 0 by simp [a], add_zero]
      have hcs : ⟪dir, x - z⟫_ℝ ≤ ‖x - z‖ := by
        calc ⟪dir, x - z⟫_ℝ ≤ |⟪dir, x - z⟫_ℝ| := le_abs_self _
          _ ≤ ‖dir‖ * ‖x - z‖ := abs_real_inner_le_norm dir (x - z)
          _ = ‖x - z‖ := by rw [hdir_norm, one_mul]
      exact mul_le_mul_of_nonneg_left hcs hs_pos.le
    calc (1 - ∑ i : Fin n, Φ x i) * ∏ i : Fin n, Φ x i
        ≤ 1 * ∏ i : Fin n, Φ x i :=
          mul_le_mul_of_nonneg_right hsum_le1 (Finset.prod_nonneg fun i _ ↦ (hΦx.1 i).le)
      _ = Φ x i₀ * ∏ i ∈ Finset.univ.erase i₀, Φ x i := by rw [one_mul, hprod_eq]
      _ ≤ Φ x i₀ * 1 := mul_le_mul_of_nonneg_left hprod_erase (hΦx.1 i₀).le
      _ ≤ s * ‖x - z‖ := by rw [mul_one]; exact hΦi0
  have hneg_vx : -v x ≤ Real.sqrt ((n : ℝ) + 1) *
      ((2 * (n : ℝ) + 2) * M) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) := by
    have h1 : -v x = c * Real.sqrt ((n : ℝ) + 1) *
        (simplexProd (Φ x)) ^ (1 / ((n : ℝ) + 1)) := by
      simp only [v, simplexBarrier_apply]; ring
    rw [h1]
    have hrpow : (simplexProd (Φ x)) ^ (1 / ((n : ℝ) + 1)) ≤
        (s * ‖x - z‖) ^ (1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow (simplexProd_pos hΦx).le hprod_le (by positivity)
    calc c * Real.sqrt ((n : ℝ) + 1) * (simplexProd (Φ x)) ^ (1 / ((n : ℝ) + 1))
        ≤ c * Real.sqrt ((n : ℝ) + 1) * (s * ‖x - z‖) ^ (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = Real.sqrt ((n : ℝ) + 1) *
          (c * s ^ (1 / ((n : ℝ) + 1))) * ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) := by
          rw [Real.mul_rpow hs_pos.le (norm_nonneg _)]; ring
      _ = Real.sqrt ((n : ℝ) + 1) *
          ((2 * (n : ℝ) + 2) * M) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
          ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) := by
          congr 2
          simp only [c]
          rw [← Real.rpow_add hs_pos]
          have hexp : -(n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) =
              -(((n : ℝ) - 1) / ((n : ℝ) + 1)) := by ring
          rw [hexp, Real.rpow_neg hs_pos.le, ← Real.inv_rpow hs_pos.le]
          simp only [s, inv_inv]
  exact hux_le.trans hneg_vx

/-- Quantitative supporting-simplex boundary decay for a classical Cheng–Yau potential on an open
convex domain `Ω ⊆ ball 0 K`. -/
theorem neg_le_rpow_dist_of_bounded_chengYauPotential (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {K : ℝ} (hK : 0 < K)
    (hΩ_sub : Ω ⊆ ball (0 : E) K) {u : E → ℝ} (hu : IsChengYauPotential Ω u)
    {x z : E} (hx : x ∈ Ω) (hz : z ∈ frontier Ω) :
    -u x ≤ Real.sqrt ((n : ℝ) + 1) *
      ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) :=
  neg_le_rpow_dist_of_bounded_chengYau_le_one hn hΩ_open hΩ_conv hK hΩ_sub hu.continuousOn
    (hu.contDiffOn.of_le (by simp)) hu.neg_on hu.zero_on_frontier (fun y hy ↦ (hu.pde y hy).le)
    hx hz

/-- Every point of the sublevel set `{x ∈ Ω | u x < -c₀}` of a subsolution
`(-u)^(n+2) det(D²u) ≤ 1` on an open convex domain `Ω ⊆ ball 0 K` has an explicit Euclidean ball
`ball x (sublevelMargin n K c₀) ⊆ Ω`. -/
theorem ball_subset_of_chengYau_le_one_lt (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {K : ℝ} (hK : 0 < K)
    (hΩ_sub : Ω ⊆ ball (0 : E) K) {u : E → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_neg : ∀ y ∈ Ω, u y < 0) (hu_fr : ∀ y ∈ frontier Ω, u y = 0)
    (hu_pde : ∀ y ∈ Ω, (-u y) ^ (n + 2) * (fderiv ℝ (∇ u) y).det ≤ 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {x : E} (hx : x ∈ Ω) (hux : u x < -c₀) :
    ball x (sublevelMargin n K c₀) ⊆ Ω := by
  intro y hy
  by_contra hy_not
  let t₀ : ℝ := sSup {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∀ s ∈ Ico (0 : ℝ) t, x + s • (y - x) ∈ Ω}
  let A : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∀ s ∈ Ico (0 : ℝ) t, x + s • (y - x) ∈ Ω}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, fun s hs ↦ by linarith [hs.1, hs.2]⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  have ht0_ge : 0 ≤ t₀ := le_csSup hA_bdd h0A
  have ht0_le : t₀ ≤ 1 := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  let z : E := x + t₀ • (y - x)
  have hseg_lt : ∀ s : ℝ, 0 ≤ s → s < t₀ → x + s • (y - x) ∈ Ω := fun s hs0 hst ↦ by
    obtain ⟨t, htA, hst'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hst
    exact htA.2 s ⟨hs0, hst'⟩
  have hz_cl : z ∈ closure Ω := by
    rcases ht0_ge.eq_or_lt with h0 | ht0_pos
    · rw [show z = x by simp [z, ← h0]]; exact subset_closure hx
    · have hlim : Tendsto (fun s : ℝ ↦ x + s • (y - x)) (𝓝[<] t₀) (𝓝 z) := by
        have hc : Continuous fun s : ℝ ↦ x + s • (y - x) := by fun_prop
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[<] t₀, x + s • (y - x) ∈ Ω := by
        filter_upwards [Ico_mem_nhdsLT ht0_pos] with s hs
        exact hseg_lt s hs.1 hs.2
      exact mem_closure_of_tendsto hlim hev
  have hz_not : z ∉ Ω := by
    intro hzΩ
    rcases ht0_le.eq_or_lt with h1 | ht0_lt1
    · exact hy_not (by simpa [z, h1] using hzΩ)
    · have hc : Continuous fun s : ℝ ↦ x + s • (y - x) := by fun_prop
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hc) t₀ hzΩ
      let t₁ : ℝ := min 1 (t₀ + δ / 2)
      have ht₁_gt : t₀ < t₁ := lt_min ht0_lt1 (by linarith)
      have ht₁A : t₁ ∈ A := by
        refine ⟨⟨by linarith, min_le_left _ _⟩, fun s ⟨hs0, hst₁⟩ ↦ ?_⟩
        by_cases hst0 : s < t₀
        · exact hseg_lt s hs0 hst0
        · apply hδ
          rw [mem_ball, Real.dist_eq, abs_lt]
          have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
          constructor <;> linarith
      exact not_lt.mpr (le_csSup hA_bdd ht₁A) ht₁_gt
  have hz_fr : z ∈ frontier Ω := ⟨hz_cl, by rwa [hΩ_open.interior_eq]⟩
  have hdec := neg_le_rpow_dist_of_bounded_chengYau_le_one hn hΩ_open hΩ_conv hK hΩ_sub
    hu_cont hu_cd hu_neg hu_fr hu_pde hx hz_fr
  have hC_pos : 0 < Real.sqrt ((n : ℝ) + 1) *
      ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hdist_le : ‖x - z‖ < sublevelMargin n K c₀ := by
    rw [mem_ball, dist_eq_norm] at hy
    calc ‖x - z‖ = ‖t₀ • (y - x)‖ := by rw [show x - z = -(t₀ • (y - x)) by simp [z], norm_neg]
      _ = t₀ * ‖y - x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0_ge]
      _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht0_le (norm_nonneg _)
      _ = ‖y - x‖ := one_mul _
      _ < sublevelMargin n K c₀ := hy
  have hrpow_lt : ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) <
      (sublevelMargin n K c₀) ^ (1 / ((n : ℝ) + 1)) :=
    Real.rpow_lt_rpow (norm_nonneg _) hdist_le (by positivity)
  have hmargin_rpow : (sublevelMargin n K c₀) ^ (1 / ((n : ℝ) + 1)) =
      c₀ / (Real.sqrt ((n : ℝ) + 1) *
        ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) := by
    simp only [sublevelMargin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hc₀ hC_pos).le]
    have hexp : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
      push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    rw [hexp, Real.rpow_one]
  rw [hmargin_rpow] at hrpow_lt
  have hcontra : -u x < c₀ := by
    calc -u x ≤ (Real.sqrt ((n : ℝ) + 1) *
          ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) *
          ‖x - z‖ ^ (1 / ((n : ℝ) + 1)) := hdec
      _ < (Real.sqrt ((n : ℝ) + 1) *
          ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) *
          (c₀ / (Real.sqrt ((n : ℝ) + 1) *
            ((2 * (n : ℝ) + 2) * (2 * K + 1)) ^ (((n : ℝ) - 1) / ((n : ℝ) + 1)))) :=
          mul_lt_mul_of_pos_left hrpow_lt hC_pos
      _ = c₀ := mul_div_cancel₀ c₀ hC_pos.ne'
  linarith

/-- Every point of the sublevel set `{x ∈ Ω | u x < -c₀}` of a Cheng–Yau potential on an open
convex domain `Ω ⊆ ball 0 K` has an explicit Euclidean ball `ball x (sublevelMargin n K c₀) ⊆ Ω`. -/
theorem ball_subset_of_chengYauPotential_lt (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {K : ℝ} (hK : 0 < K)
    (hΩ_sub : Ω ⊆ ball (0 : E) K) {u : E → ℝ} (hu : IsChengYauPotential Ω u)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {x : E} (hx : x ∈ Ω) (hux : u x < -c₀) :
    ball x (sublevelMargin n K c₀) ⊆ Ω :=
  ball_subset_of_chengYau_le_one_lt hn hΩ_open hΩ_conv hK hΩ_sub hu.continuousOn
    (hu.contDiffOn.of_le (by simp)) hu.neg_on hu.zero_on_frontier (fun y hy ↦ (hu.pde y hy).le)
    hc₀ hx hux

/-- Convexity lower-tangent inequality for a `C²` function with positive-semidefinite Hessian on
an open convex set `Ω`. -/
lemma le_add_inner_gradient_of_convex_hessian {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hH : ∀ y ∈ Ω, ∀ v : E, 0 ≤ ⟪fderiv ℝ (∇ u) y v, v⟫_ℝ)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    u x + ⟪∇ u x, y - x⟫_ℝ ≤ u y := by
  let g : ℝ → ℝ := fun t ↦ u (x + t • (y - x))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ⟨ht0, ht1⟩ ↦ by
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]; exact hΩ_conv hx hy (sub_nonneg.mpr ht1) ht0 (by ring)
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦
    ((hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const (y - x))).congr_deriv
      (by simp)
  have hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g ⟪∇ u (x + t • (y - x)), y - x⟫_ℝ t := fun t ht ↦ by
    have hu_at := hu.contDiffAt (hΩ_open.mem_nhds (hseg t ht))
    have h1 := (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
      (hline_deriv t)
    rw [InnerProductSpace.toDual_apply_apply] at h1
    exact h1
  have hg'' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ⟪∇ u (x + s • (y - x)), y - x⟫_ℝ)
        ⟪fderiv ℝ (∇ u) (x + t • (y - x)) (y - x), y - x⟫_ℝ t := fun t ht ↦ by
    have hu_at := hu.contDiffAt (hΩ_open.mem_nhds (hseg t ht))
    have hcd1 : ContDiffAt ℝ 1 (∇ u) (x + t • (y - x)) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (x + t • (y - x))
        (hu_at.fderiv_right (m := (1 : ℕ)) (by decide))
    have h1 := (hcd1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
    exact (h1.inner ℝ (hasDerivAt_const t (y - x))).congr_deriv (by simp)
  have hmono : MonotoneOn (fun s : ℝ ↦ ⟪∇ u (x + s • (y - x)), y - x⟫_ℝ) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hg'' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg'' t (interior_subset ht)).deriv]
        exact hH _ (hseg t (interior_subset ht)) (y - x))
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - t * ⟪∇ u x, y - x⟫_ℝ
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt h (⟪∇ u (x + t • (y - x)), y - x⟫_ℝ - ⟪∇ u x, y - x⟫_ℝ) t := fun t ht ↦
    (((hg' t ht).fun_sub (hasDerivAt_const t (g 0))).fun_sub
      ((hasDerivAt_id t).mul_const ⟪∇ u x, y - x⟫_ℝ)).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hh_deriv t (interior_subset ht)).deriv]
        have h0le := hmono ⟨le_rfl, zero_le_one⟩ (interior_subset ht) (interior_subset ht).1
        simpa using sub_nonneg.mpr h0le)
  have h01 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [h, g, zero_smul, add_zero, zero_mul, sub_self, one_smul, add_sub_cancel,
    one_mul] at h01
  linarith

/-- Interior gradient bound by convexity: if `u` is `C²` with positive-semidefinite Hessian on an
open convex set `Ω`, satisfies `-M ≤ u x < 0` on `Ω`, and `ball x r ⊆ Ω` (`r > 0`), then
`‖∇ u x‖ ≤ M / r`. -/
theorem norm_gradient_le_of_convex_ball {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hH : ∀ y ∈ Ω, ∀ v : E, 0 ≤ ⟪fderiv ℝ (∇ u) y v, v⟫_ℝ)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hneg : ∀ y ∈ Ω, u y < 0) (hlow : ∀ y ∈ Ω, -M ≤ u y)
    {x : E} (hball : ball x r ⊆ Ω) :
    ‖∇ u x‖ ≤ M / r := by
  by_cases h0 : ∇ u x = 0
  · rw [h0, norm_zero]; exact div_nonneg hM hr.le
  · have hpos : 0 < ‖∇ u x‖ := norm_pos_iff.mpr h0
    have hle : ∀ t ∈ Ioo (0 : ℝ) r, t * ‖∇ u x‖ ≤ M := fun t ⟨ht0, htr⟩ ↦ by
      let y : E := x + (t / ‖∇ u x‖) • ∇ u x
      have hy : y ∈ Ω := hball (by
        rw [mem_ball, dist_eq_norm, show y - x = (t / ‖∇ u x‖) • ∇ u x by simp [y],
          norm_smul, Real.norm_of_nonneg (div_nonneg ht0.le hpos.le),
          div_mul_cancel₀ t hpos.ne']
        exact htr)
      have htan := le_add_inner_gradient_of_convex_hessian hΩ_open hΩ_conv hu hH
        (hball (mem_ball_self hr)) hy
      have hinner : ⟪∇ u x, y - x⟫_ℝ = t * ‖∇ u x‖ := by
        rw [show y - x = (t / ‖∇ u x‖) • ∇ u x by simp [y], inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      rw [hinner] at htan
      linarith [hlow x (hball (mem_ball_self hr)), hneg y hy]
    have hr_le : r * ‖∇ u x‖ ≤ M := by
      have hlim : Tendsto (fun t : ℝ ↦ t * ‖∇ u x‖) (𝓝[<] r) (𝓝 (r * ‖∇ u x‖)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] r, t * ‖∇ u x‖ ≤ M := by
        filter_upwards [Ioo_mem_nhdsLT hr] with t ht
        exact hle t ht
      exact le_of_tendsto hlim hev
    exact (le_div_iff₀ hr).mpr (by linarith)

end TauCeti
