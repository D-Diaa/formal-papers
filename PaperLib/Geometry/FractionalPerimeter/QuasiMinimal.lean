module

public import PaperLib.Geometry.FractionalPerimeter.HalfSpace
public import PaperLib.Geometry.FractionalPerimeter.Stability
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Scale-Dependent Fractional Almost Minimality, Quasi-Minimality, and Bi-Lipschitz Distortion

This module develops the variational theory of scale-dependent `(Λ, γ)`-almost minimal sets,
Almgren `(K, β)`-quasi-minimal and `Q`-quasi-minimal sets, bi-Lipschitz distortion estimates for
the nonlocal interaction and localized fractional `s`-perimeter, and the nonlocal `L^p` Massari
functional on finite-dimensional real inner product spaces.

## Main declarations

* `MeasureTheory.fractionalPerimeter_eq_add_of_symmDiff_subset` and
  `MeasureTheory.fractionalPerimeter_le_add_iff_on_subset`: exact additive subdomain localization
  of `MeasureTheory.fractionalPerimeter` for competitors supported in `B ⊆ Ω`.
* `MeasureTheory.IsFractionalScaleAlmostMinimalOn`,
  `MeasureTheory.IsFractionalLocallyScaleAlmostMinimal`,
  `MeasureTheory.IsFractionalScaleSupersol`, and `MeasureTheory.IsFractionalScaleSubsol`:
  scale-dependent `(Λ, γ)`-almost minimality, local scale-almost minimality, supersolutions, and
  subsolutions, `MeasureTheory.isFractionalScaleAlmostMinimalOn_two_mul_of_supersol_and_subsol`,
  equivariance, monotonicity, bridges, and sequential stability on balls
  (`MeasureTheory.isFractionalScaleAlmostMinimalOn_ball_of_tendsto`,
  `MeasureTheory.tendsto_fractionalPerimeter_subball_of_isFractionalScaleAlmostMinimalOn`).
* `MeasureTheory.IsFractionalQuasiMinimalOn` and `MeasureTheory.IsFractionalQQuasiMinimalOn`:
  Almgren `(K, β)`-quasi-minimality and scale-invariant `Q`-quasi-minimality, local `r ^ (n - s)`
  perimeter bounds, radial exhaustion finiteness, and reduction to `(Λ, β)`-scale-almost minimality
  (`MeasureTheory.exists_isFractionalScaleAlmostMinimalOn_of_quasiMinimalOn`).
* `MeasureTheory.nonlocalInteraction_le_of_lipschitz_measure_le` and
  `MeasureTheory.fractionalPerimeter_le_of_lipschitz_measure_le`: `(1 + K * ε)` distortion under
  `(1 + ε)`-bi-Lipschitz measurable bijections, specialized to volume-preserving and Fréchet
  differentiable maps (`MeasureTheory.fractionalPerimeter_le_of_lipschitz_measurePreserving`,
  `MeasureTheory.fractionalPerimeter_le_of_lipschitz_hasFDerivAt`).
* `MeasureTheory.lpMassariFunctional` and
  `MeasureTheory.isFractionalScaleAlmostMinimalOn_of_minimizer_lpMassariFunctional`: minimizers of
  the nonlocal `L^p` Massari functional (`n / s < p`) are `(Λ, s - n / p)`-scale-almost minimal.
-/

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal NNReal Pointwise symmDiff InnerProductSpace

/-! ### Private set, geometry, and equivariance helpers -/

private theorem sdiff_eq_iff_symmDiff_subset {α : Type*} {E₀ F B : Set α} :
    F \ B = E₀ \ B ↔ E₀ ∆ F ⊆ B := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · by_contra hxB
    have hmem := Set.ext_iff.mp h x
    simp only [Set.mem_sdiff] at hmem
    exact hx.elim (fun ⟨h1, h2⟩ ↦ h2 (hmem.mpr ⟨h1, hxB⟩).1)
      fun ⟨h1, h2⟩ ↦ h2 (hmem.mp ⟨h1, hxB⟩).1
  · ext x; simp only [Set.mem_sdiff]
    exact ⟨fun ⟨hxF, hxB⟩ ↦ ⟨by_contra fun hxE ↦ hxB (h (Or.inr ⟨hxF, hxE⟩)), hxB⟩,
      fun ⟨hxE, hxB⟩ ↦ ⟨by_contra fun hxF ↦ hxB (h (Or.inl ⟨hxE, hxF⟩)), hxB⟩⟩

private theorem radius_lt_of_closedBall_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {x₀ c : E} {r R : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ r ⊆ ball c R) : r < R := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (r / ‖v‖) • v
  have hu : ‖u‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvpos.ne']
  have hpR : dist (x₀ + u) c < R :=
    mem_ball.mp (hsub (by rw [mem_closedBall, dist_self_add_left, hu]))
  have hmR : dist (x₀ - u) c < R :=
    mem_ball.mp (hsub (by rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hu]))
  have h2r : 2 * r ≤ dist (x₀ + u) c + dist (x₀ - u) c := calc
    2 * r = ‖(2 : ℝ) • u‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two, hu]
    _ = dist (x₀ + u) (x₀ - u) := by rw [dist_eq_norm]; congr 1; module
    _ ≤ dist (x₀ + u) c + dist (x₀ - u) c := dist_triangle_right _ _ _
  linarith

private theorem image_smul_preimage_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (S : Set E) : (ρ • ·) '' ((ρ • ·) ⁻¹' S) = S := by
  ext y; simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
    fun hy ↦ ⟨ρ⁻¹ • y, by simpa [smul_smul, hρ.ne'] using hy, by simp [smul_smul, hρ.ne']⟩⟩

private theorem image_smul_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (x₀ : E) (r : ℝ) :
    (ρ • ·) '' ball (ρ⁻¹ • x₀) (ρ⁻¹ * r) = ball x₀ r := by
  ext y; simp only [mem_image, mem_ball, dist_eq_norm]
  refine ⟨?_, fun hy ↦ ⟨ρ⁻¹ • y, ?_, smul_inv_smul₀ hρ.ne' y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have heq : ρ • x - x₀ = ρ • (x - ρ⁻¹ • x₀) := by rw [smul_sub, smul_inv_smul₀ hρ.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_lt_mul_of_pos_left hx hρ).trans_eq (mul_inv_cancel_left₀ hρ.ne' r)
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    exact mul_lt_mul_of_pos_left hy (inv_pos.mpr hρ)

private theorem closedBall_add_subset_of_subset_preimage {E : Type*} [NormedAddCommGroup E]
    {v x₀ : E} {r : ℝ} {Ω : Set E} (hsub : closedBall x₀ r ⊆ (· + v) ⁻¹' Ω) :
    closedBall (x₀ + v) r ⊆ Ω := fun y hy ↦ by
  simpa [add_assoc] using hsub (show y + -v ∈ closedBall x₀ r by
    simpa [mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_assoc] using hy)

private theorem closedBall_map_subset_of_subset_preimage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E ≃ₗᵢ[ℝ] E) {x₀ : E} {r : ℝ} {Ω : Set E}
    (hsub : closedBall x₀ r ⊆ T ⁻¹' Ω) : closedBall (T x₀) r ⊆ Ω := fun y hy ↦ by
  simpa using hsub (show T.symm y ∈ closedBall x₀ r by
    rwa [mem_closedBall, ← T.isometry.dist_eq, T.apply_symm_apply])

private theorem closedBall_inv_smul_subset_of_subset_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ} (hρ : 0 < ρ) {x₀ : E} {r : ℝ} {Ω : Set E}
    (hsub : closedBall x₀ r ⊆ (ρ • ·) '' Ω) :
    closedBall (ρ⁻¹ • x₀) (ρ⁻¹ * r) ⊆ Ω := fun x hx ↦ by
  have hρx : ρ • x ∈ closedBall x₀ r := by
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have heq : ρ • x - x₀ = ρ • (x - ρ⁻¹ • x₀) := by rw [smul_sub, smul_inv_smul₀ hρ.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_le_mul_of_nonneg_left hx hρ.le).trans_eq (mul_inv_cancel_left₀ hρ.ne' r)
  rcases hsub hρx with ⟨z, hz, hzx⟩
  exact smul_right_injective E hρ.ne' hzx ▸ hz

private theorem one_add_pow_le_linear {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ m : ℕ, (1 + ε) ^ m ≤ 1 + ((2 : ℝ) ^ m - 1) * ε
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_pow_le_linear hε0 hε1 m
      have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
        linarith [one_le_pow₀ (a := (2 : ℝ)) (n := m) (by norm_num)]
      have hsq : ε * ε ≤ ε := mul_le_of_le_one_left hε0 hε1
      calc
        (1 + ε) ^ (m + 1) ≤ (1 + ((2 : ℝ) ^ m - 1) * ε) * (1 + ε) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
        _ = 1 + (2 : ℝ) ^ m * ε + ((2 : ℝ) ^ m - 1) * (ε * ε) := by ring
        _ ≤ 1 + (2 : ℝ) ^ m * ε + ((2 : ℝ) ^ m - 1) * ε := by gcongr
        _ = 1 + ((2 : ℝ) ^ (m + 1) - 1) * ε := by rw [pow_succ]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem nonlocalInteraction_preimage_linearIsometryEquiv_aux (s : ℝ) (T : E ≃ₗᵢ[ℝ] E)
    (A B : Set E) : nonlocalInteraction s (T ⁻¹' A) (T ⁻¹' B) = nonlocalInteraction s A B := by
  have hpres := T.measurePreserving
  have hemb := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [nonlocalInteraction_def, nonlocalInteraction_def,
    ← hpres.setLIntegral_comp_preimage_emb hemb _ B]
  refine lintegral_congr fun y ↦ ?_
  rw [← hpres.setLIntegral_comp_preimage_emb hemb _ A]
  exact lintegral_congr fun x ↦ by rw [← T.norm_map (x - y), map_sub]

private theorem fractionalPerimeter_preimage_linearIsometryEquiv_aux (s : ℝ) (T : E ≃ₗᵢ[ℝ] E)
    (E₀ Ω : Set E) :
    fractionalPerimeter s (T ⁻¹' E₀) (T ⁻¹' Ω) = fractionalPerimeter s E₀ Ω := by
  simp only [fractionalPerimeter_def, ← preimage_inter, ← preimage_compl, ← preimage_sdiff,
    nonlocalInteraction_preimage_linearIsometryEquiv_aux]

private theorem nullMeasurableSet_preimage_smul {ρ : ℝ} (hρ : 0 < ρ) {S : Set E}
    (hS : NullMeasurableSet S volume) : NullMeasurableSet ((ρ • ·) ⁻¹' S) volume := by
  refine hS.preimage ⟨(Homeomorph.smulOfNeZero ρ hρ.ne').measurable.aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul _ hρ.ne']
  exact Measure.AbsolutelyContinuous.smul_left .rfl _

private theorem nullMeasurableSet_image_smul {ρ : ℝ} (hρ : 0 < ρ) {S : Set E}
    (hS : NullMeasurableSet S volume) : NullMeasurableSet ((ρ • ·) '' S) volume := by
  have hpre : (ρ • ·) '' S = (ρ⁻¹ • ·) ⁻¹' S := by
    ext y; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa [smul_smul, hρ.ne'] using hx,
      fun hy ↦ ⟨ρ⁻¹ • y, hy, by simp [smul_smul, hρ.ne']⟩⟩
  rw [hpre]; exact nullMeasurableSet_preimage_smul (inv_pos.mpr hρ) hS

end MeasureTheory

@[expose] public section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal NNReal Pointwise symmDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Subdomain and ball localization of `fractionalPerimeter` -/

/-- Exact additive decomposition of `fractionalPerimeter s E₀ Ω` over a null-measurable subdomain
`B ⊆ Ω`. -/
theorem fractionalPerimeter_eq_add_of_subset (s : ℝ) {E₀ Ω B : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume)
    (hB : NullMeasurableSet B volume) (hBΩ : B ⊆ Ω) :
    fractionalPerimeter s E₀ Ω = fractionalPerimeter s E₀ B +
      (nonlocalInteraction s (E₀ ∩ (Ω \ B)) (E₀ᶜ \ B) +
        nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ (Ω \ B))) := by
  have hsplit_inter (S : Set E) : S ∩ Ω = (S ∩ B) ∪ (S ∩ (Ω \ B)) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxS, hxΩ⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨hxS, hxB⟩ ↦ ⟨hxS, hBΩ hxB⟩) fun ⟨hxS, hxΩ, _⟩ ↦ ⟨hxS, hxΩ⟩⟩
    by_cases hxB : x ∈ B <;> [exact Or.inl ⟨hxS, hxB⟩; exact Or.inr ⟨hxS, hxΩ, hxB⟩]
  have hd_inter (S : Set E) : Disjoint (S ∩ B) (S ∩ (Ω \ B)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2.2 h1.2
  have hEc : E₀ᶜ = (E₀ᶜ ∩ B) ∪ (E₀ᶜ \ B) := (Set.inter_union_sdiff E₀ᶜ B).symm
  have hd_Ec : Disjoint (E₀ᶜ ∩ B) (E₀ᶜ \ B) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hEB : E₀ \ B = (E₀ ∩ (Ω \ B)) ∪ (E₀ \ Ω) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxE, hxB⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨hxE, _, hxB⟩ ↦ ⟨hxE, hxB⟩)
        fun ⟨hxE, hxΩ⟩ ↦ ⟨hxE, fun hxB ↦ hxΩ (hBΩ hxB)⟩⟩
    by_cases hxΩ : x ∈ Ω <;> [exact Or.inl ⟨hxE, hxΩ, hxB⟩; exact Or.inr ⟨hxE, hxΩ⟩]
  have hd_EB : Disjoint (E₀ ∩ (Ω \ B)) (E₀ \ Ω) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2.1
  rw [fractionalPerimeter_def, fractionalPerimeter_def, hsplit_inter E₀,
    nonlocalInteraction_disjoint_union_left s (hE₀.inter (hΩ.diff hB)) (hd_inter E₀).aedisjoint]
  conv_lhs => lhs; rhs; rhs; rw [hEc]
  rw [nonlocalInteraction_disjoint_union_right s (E₀ ∩ (Ω \ B)) (hE₀.compl.diff hB)
      hd_Ec.aedisjoint, hsplit_inter E₀ᶜ,
    nonlocalInteraction_disjoint_union_right s (E₀ \ Ω) (hE₀.compl.inter (hΩ.diff hB))
      (hd_inter E₀ᶜ).aedisjoint, hEB,
    nonlocalInteraction_disjoint_union_left s (hE₀.diff hΩ) hd_EB.aedisjoint]
  abel

/-- Subdomain localization of `fractionalPerimeter`: if `B ⊆ Ω` and `E₀ ∆ F ⊆ B`, then
`Per_s(E₀, Ω)` and `Per_s(F, Ω)` differ from `Per_s(E₀, B)` and `Per_s(F, B)` by the same
nonnegative exterior constant `C` (`thm:fp-scale-subsupersol`(1)). -/
theorem fractionalPerimeter_eq_add_of_symmDiff_subset (s : ℝ) {E₀ F Ω B : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hF : NullMeasurableSet F volume)
    (hΩ : NullMeasurableSet Ω volume) (hB : NullMeasurableSet B volume)
    (hBΩ : B ⊆ Ω) (hsym : E₀ ∆ F ⊆ B) :
    ∃ C : ℝ≥0∞, (fractionalPerimeter s E₀ Ω < ⊤ → C < ⊤) ∧
      fractionalPerimeter s E₀ Ω = fractionalPerimeter s E₀ B + C ∧
      fractionalPerimeter s F Ω = fractionalPerimeter s F B + C := by
  let C : ℝ≥0∞ := nonlocalInteraction s (E₀ ∩ (Ω \ B)) (E₀ᶜ \ B) +
    nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ (Ω \ B))
  have hE_eq : fractionalPerimeter s E₀ Ω = fractionalPerimeter s E₀ B + C :=
    fractionalPerimeter_eq_add_of_subset s hE₀ hΩ hB hBΩ
  have hagreeB : F \ B = E₀ \ B := sdiff_eq_iff_symmDiff_subset.mpr hsym
  have hagreeBc : Fᶜ \ B = E₀ᶜ \ B :=
    sdiff_eq_iff_symmDiff_subset.mpr (by simpa [compl_symmDiff_compl, symmDiff_comm] using hsym)
  have hinter_eq {S₁ S₂ : Set E} (hS : S₁ \ B = S₂ \ B) : S₁ ∩ (Ω \ B) = S₂ ∩ (Ω \ B) := by
    ext x; have hx := Set.ext_iff.mp hS x
    simp only [mem_inter_iff, Set.mem_sdiff] at hx ⊢
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(hx.mp ⟨h1, h3⟩).1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨(hx.mpr ⟨h1, h3⟩).1, h2, h3⟩⟩
  have hF_eq : fractionalPerimeter s F Ω = fractionalPerimeter s F B + C := by
    rw [fractionalPerimeter_eq_add_of_subset s hF hΩ hB hBΩ, hinter_eq hagreeB, hagreeBc,
      sdiff_eq_iff_symmDiff_subset.mpr (hsym.trans hBΩ), hinter_eq hagreeBc]
  exact ⟨C, fun hPer ↦ (le_add_self.trans_eq hE_eq.symm).trans_lt hPer, hE_eq, hF_eq⟩

/-- Cancellation of exterior interactions on `Ω \ B` when `B ⊆ Ω`, `E₀ ∆ F ⊆ B`, and
`Per_s(E₀, Ω) < ⊤` (`thm:fp-scale-subsupersol`(1)). -/
theorem fractionalPerimeter_le_add_iff_on_subset (s : ℝ) {E₀ F Ω B : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hF : NullMeasurableSet F volume)
    (hΩ : NullMeasurableSet Ω volume) (hB : NullMeasurableSet B volume)
    (hBΩ : B ⊆ Ω) (hsym : E₀ ∆ F ⊆ B) (hPer : fractionalPerimeter s E₀ Ω < ⊤) (δ : ℝ≥0∞) :
    fractionalPerimeter s E₀ Ω ≤ fractionalPerimeter s F Ω + δ ↔
      fractionalPerimeter s E₀ B ≤ fractionalPerimeter s F B + δ := by
  obtain ⟨C, hC_fin, hE_eq, hF_eq⟩ :=
    fractionalPerimeter_eq_add_of_symmDiff_subset s hE₀ hF hΩ hB hBΩ hsym
  rw [hE_eq, hF_eq, add_right_comm (fractionalPerimeter s F B) C δ,
    ENNReal.add_le_add_iff_right (hC_fin hPer).ne]

/-! ### Scale-dependent `(Λ, γ)`-almost minimality, subsolutions, and supersolutions -/

/-- Scale-dependent `(Λ, γ)`-almost minimality for `Per_s(·, Ω)` (`def:fp-scale-almost-minimal`). -/
def IsFractionalScaleAlmostMinimalOn (s Λ γ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
    ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
      ∀ F : Set E, NullMeasurableSet F volume → E₀ ∆ F ⊆ ball x₀ r →
        fractionalPerimeter s E₀ Ω ≤ fractionalPerimeter s F Ω +
          ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ))

theorem isFractionalScaleAlmostMinimalOn_def (s Λ γ : ℝ) (Ω E₀ : Set E) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀ ↔
      0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
        ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
          ∀ F : Set E, NullMeasurableSet F volume → E₀ ∆ F ⊆ ball x₀ r →
            fractionalPerimeter s E₀ Ω ≤ fractionalPerimeter s F Ω +
              ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := Iff.rfl

/-- Equivalent ball-localized characterization of `IsFractionalScaleAlmostMinimalOn` on any
null-measurable domain `Ω`. -/
theorem isFractionalScaleAlmostMinimalOn_iff_ball (s Λ γ : ℝ) {Ω E₀ : Set E}
    (hΩ : NullMeasurableSet Ω volume) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀ ↔
      0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
        ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
          ∀ F : Set E, NullMeasurableSet F volume → E₀ ∆ F ⊆ ball x₀ r →
            fractionalPerimeter s E₀ (ball x₀ r) ≤ fractionalPerimeter s F (ball x₀ r) +
              ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := by
  rw [isFractionalScaleAlmostMinimalOn_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hE₀ ↦ and_congr_right fun hPer ↦
    forall_congr' fun x₀ ↦ forall_congr' fun r ↦ imp_congr_right fun _ ↦
      imp_congr_right fun hsub ↦ forall_congr' fun F ↦ imp_congr_right fun hF ↦
        imp_congr_right fun hsym ↦ ?_
  exact fractionalPerimeter_le_add_iff_on_subset s hE₀ hF hΩ
    measurableSet_ball.nullMeasurableSet (ball_subset_closedBall.trans hsub) hsym hPer _

/-- Local `(Λ, γ)`-scale-almost minimality on `Ω` (`def:fp-scale-almost-minimal`). -/
def IsFractionalLocallyScaleAlmostMinimal (s Λ γ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧
    ∀ K : Set E, IsOpen K → Bornology.IsBounded K → closure K ⊆ Ω →
      IsFractionalScaleAlmostMinimalOn s Λ γ K E₀

theorem isFractionalLocallyScaleAlmostMinimal_def (s Λ γ : ℝ) (Ω E₀ : Set E) :
    IsFractionalLocallyScaleAlmostMinimal s Λ γ Ω E₀ ↔
      0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧
        ∀ K : Set E, IsOpen K → Bornology.IsBounded K → closure K ⊆ Ω →
          IsFractionalScaleAlmostMinimalOn s Λ γ K E₀ := Iff.rfl

/-- Scale-dependent `(Λ, γ)`-supersolution property on `Ω` (`def:fp-scale-almost-minimal`). -/
def IsFractionalScaleSupersol (s Λ γ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
    ∀ A : Set E, NullMeasurableSet A volume → A ⊆ E₀ᶜ ∩ ball x₀ r →
      nonlocalInteraction s A E₀ ≤ nonlocalInteraction s A (E₀ᶜ \ A) +
        ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ))

theorem isFractionalScaleSupersol_def (s Λ γ : ℝ) (Ω E₀ : Set E) :
    IsFractionalScaleSupersol s Λ γ Ω E₀ ↔
      0 ≤ Λ ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
        ∀ A : Set E, NullMeasurableSet A volume → A ⊆ E₀ᶜ ∩ ball x₀ r →
          nonlocalInteraction s A E₀ ≤ nonlocalInteraction s A (E₀ᶜ \ A) +
            ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := Iff.rfl

/-- Scale-dependent `(Λ, γ)`-subsolution property on `Ω` (`def:fp-scale-almost-minimal`). -/
def IsFractionalScaleSubsol (s Λ γ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
    ∀ A : Set E, NullMeasurableSet A volume → A ⊆ E₀ ∩ ball x₀ r →
      nonlocalInteraction s A E₀ᶜ ≤ nonlocalInteraction s A (E₀ \ A) +
        ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ))

theorem isFractionalScaleSubsol_def (s Λ γ : ℝ) (Ω E₀ : Set E) :
    IsFractionalScaleSubsol s Λ γ Ω E₀ ↔
      0 ≤ Λ ∧ ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
        ∀ A : Set E, NullMeasurableSet A volume → A ⊆ E₀ ∩ ball x₀ r →
          nonlocalInteraction s A E₀ᶜ ≤ nonlocalInteraction s A (E₀ \ A) +
            ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := Iff.rfl

/-- `(Λ, γ)`-scale-almost minimality implies the `(Λ, γ)`-scale-supersolution property
(`thm:fp-scale-subsupersol`(2)). -/
theorem IsFractionalScaleAlmostMinimalOn.isFractionalScaleSupersol {s Λ γ : ℝ} {Ω E₀ : Set E}
    (hΩ : NullMeasurableSet Ω volume) (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleSupersol s Λ γ Ω E₀ := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  refine ⟨hΛ, fun x₀ r hr hsub A hA hAsub ↦ ?_⟩
  let F : Set E := E₀ ∪ A
  have hEmF : E₀ \ F = ∅ := by ext x; simp [F]; tauto
  have hFmE : F \ E₀ = A := by
    ext x; simp only [F, Set.mem_sdiff, mem_union]
    exact ⟨fun ⟨hu, hxE⟩ ↦ hu.elim (fun h1 ↦ False.elim (hxE h1)) id,
      fun hxA ↦ ⟨Or.inr hxA, (hAsub hxA).1⟩⟩
  have hsym : E₀ ∆ F = A := by change (E₀ \ F) ∪ (F \ E₀) = A; rw [hEmF, hFmE, empty_union]
  have hsym_ball : E₀ ∆ F ⊆ ball x₀ r := hsym ▸ hAsub.trans inter_subset_right
  have hid := fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ (hE₀.union hA) hΩ
    (sdiff_eq_iff_symmDiff_subset.mpr (hsym_ball.trans (ball_subset_closedBall.trans hsub)))
  rw [hEmF, hFmE, nonlocalInteraction_empty_left, nonlocalInteraction_empty_left, add_zero,
    add_zero, nonlocalInteraction_empty_left, mul_zero, add_zero] at hid
  have hadd := add_le_add_left (hmin x₀ r hr hsub F (hE₀.union hA) hsym_ball)
    (nonlocalInteraction s A E₀)
  rw [add_right_comm, hid, add_assoc] at hadd
  exact ENNReal.le_of_add_le_add_left hPer.ne hadd

/-- `(Λ, γ)`-scale-almost minimality implies the `(Λ, γ)`-scale-subsolution property
(`thm:fp-scale-subsupersol`(2)). -/
theorem IsFractionalScaleAlmostMinimalOn.isFractionalScaleSubsol {s Λ γ : ℝ} {Ω E₀ : Set E}
    (hΩ : NullMeasurableSet Ω volume) (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleSubsol s Λ γ Ω E₀ := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  refine ⟨hΛ, fun x₀ r hr hsub A hA hAsub ↦ ?_⟩
  let F : Set E := E₀ \ A
  have hEmF : E₀ \ F = A := by
    ext x; simp only [F, Set.mem_sdiff]
    exact ⟨fun ⟨hxE, hn⟩ ↦ by_contra fun hxA ↦ hn ⟨hxE, hxA⟩,
      fun hxA ↦ ⟨(hAsub hxA).1, fun h1 ↦ h1.2 hxA⟩⟩
  have hFmE : F \ E₀ = ∅ := by ext x; simp [F]
  have hsym : E₀ ∆ F = A := by change (E₀ \ F) ∪ (F \ E₀) = A; rw [hEmF, hFmE, union_empty]
  have hsym_ball : E₀ ∆ F ⊆ ball x₀ r := hsym ▸ hAsub.trans inter_subset_right
  have hid := fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ (hE₀.diff hA) hΩ
    (sdiff_eq_iff_symmDiff_subset.mpr (hsym_ball.trans (ball_subset_closedBall.trans hsub)))
  rw [hEmF, hFmE, nonlocalInteraction_empty_left, add_zero, nonlocalInteraction_empty_left,
    add_zero, nonlocalInteraction_empty_right, mul_zero, add_zero] at hid
  have hadd := add_le_add_left (hmin x₀ r hr hsub F (hE₀.diff hA) hsym_ball)
    (nonlocalInteraction s A E₀ᶜ)
  rw [add_right_comm, hid, add_assoc] at hadd
  exact ENNReal.le_of_add_le_add_left hPer.ne hadd

/-- Simultaneous `(Λ, γ)`-scale-supersolution and `(Λ, γ)`-scale-subsolution properties on a
null-measurable domain `Ω` imply `(2 * Λ, γ)`-scale-almost minimality
(`thm:fp-scale-subsupersol`(2)). -/
theorem isFractionalScaleAlmostMinimalOn_two_mul_of_supersol_and_subsol {s Λ γ : ℝ}
    {Ω E₀ : Set E} (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume)
    (hPer : fractionalPerimeter s E₀ Ω < ⊤) (hsup : IsFractionalScaleSupersol s Λ γ Ω E₀)
    (hsub : IsFractionalScaleSubsol s Λ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s (2 * Λ) γ Ω E₀ := by
  rcases hsup with ⟨hΛ, hsup⟩
  rcases hsub with ⟨_, hsub⟩
  refine ⟨by positivity, hE₀, hPer, fun x₀ r hr hball_sub F hF hsym ↦ ?_⟩
  set A_neg : Set E := E₀ \ F
  set A_pos : Set E := F \ E₀
  have hAn_ball : A_neg ⊆ E₀ ∩ ball x₀ r := fun _ hx ↦ ⟨hx.1, hsym (Or.inl hx)⟩
  have hAp_ball : A_pos ⊆ E₀ᶜ ∩ ball x₀ r := fun _ hx ↦ ⟨hx.2, hsym (Or.inr hx)⟩
  have hB_Ω : ball x₀ r ⊆ Ω := ball_subset_closedBall.trans hball_sub
  have hid := fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ hF hΩ
    (sdiff_eq_iff_symmDiff_subset.mpr (hsym.trans hB_Ω))
  have h1 := hsub x₀ r hr hball_sub A_neg (hE₀.diff hF) hAn_ball
  have h2 := hsup x₀ r hr hball_sub A_pos (hF.diff hE₀) hAp_ball
  have hAn_Ec : nonlocalInteraction s A_neg E₀ᶜ < ⊤ :=
    (nonlocalInteraction_mono (hAn_ball.trans (inter_subset_inter_right _ hB_Ω))
      Subset.rfl).trans_lt (le_self_add.trans_lt hPer)
  have hAp_E : nonlocalInteraction s A_pos E₀ < ⊤ := by
    have hsplit : E₀ = (E₀ ∩ Ω) ∪ (E₀ \ Ω) := (Set.inter_union_sdiff E₀ Ω).symm
    have hle1 : nonlocalInteraction s E₀ A_pos ≤
        nonlocalInteraction s (E₀ ∩ Ω) A_pos + nonlocalInteraction s (E₀ \ Ω) A_pos := by
      conv_lhs => rw [hsplit]
      exact nonlocalInteraction_union_left s _ _ _
    have hle2 : nonlocalInteraction s (E₀ ∩ Ω) A_pos + nonlocalInteraction s (E₀ \ Ω) A_pos ≤
        fractionalPerimeter s E₀ Ω := by
      rw [fractionalPerimeter_def]
      exact add_le_add (nonlocalInteraction_mono Subset.rfl fun _ hx ↦ (hAp_ball hx).1)
        (nonlocalInteraction_mono Subset.rfl fun _ hx ↦ ⟨(hAp_ball hx).1, hB_Ω (hAp_ball hx).2⟩)
    exact ((nonlocalInteraction_comm s A_pos E₀).trans_le (hle1.trans hle2)).trans_lt hPer
  let err : ℝ := Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)
  have herr_nn : 0 ≤ err := mul_nonneg hΛ (Real.rpow_nonneg hr.le _)
  have htwo_err : ENNReal.ofReal err + ENNReal.ofReal err =
      ENNReal.ofReal (2 * Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := by
    rw [← ENNReal.ofReal_add herr_nn herr_nn]; congr 1; dsimp [err]; ring
  have hstep : (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
      fractionalPerimeter s E₀ Ω ≤
      (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
        (fractionalPerimeter s F Ω +
          ENNReal.ofReal (2 * Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ))) := calc
    (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) + fractionalPerimeter s E₀ Ω
      ≤ fractionalPerimeter s E₀ Ω + ((nonlocalInteraction s A_neg (E₀ \ A_neg) +
          ENNReal.ofReal err) + (nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) +
            ENNReal.ofReal err)) := by rw [add_comm]; exact add_le_add le_rfl (add_le_add h1 h2)
    _ ≤ (fractionalPerimeter s E₀ Ω + nonlocalInteraction s A_neg (E₀ \ A_neg) +
            nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) + 2 * nonlocalInteraction s A_neg A_pos) +
          ENNReal.ofReal (2 * Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := by
        rw [← htwo_err]
        have h3 : fractionalPerimeter s E₀ Ω + ((nonlocalInteraction s A_neg (E₀ \ A_neg) +
              ENNReal.ofReal err) + (nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) +
                ENNReal.ofReal err)) =
            (fractionalPerimeter s E₀ Ω + nonlocalInteraction s A_neg (E₀ \ A_neg) +
                nonlocalInteraction s A_pos (E₀ᶜ \ A_pos)) +
              (ENNReal.ofReal err + ENNReal.ofReal err) := by abel
        rw [h3]; exact add_le_add le_self_add le_rfl
    _ = (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
          (fractionalPerimeter s F Ω +
            ENNReal.ofReal (2 * Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ))) := by
        rw [← hid]; abel
  exact ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.2 ⟨hAn_Ec.ne, hAp_E.ne⟩) hstep

/-- Complementation preserves `(Λ, γ)`-scale-almost minimality on any null-measurable domain `Ω`. -/
theorem IsFractionalScaleAlmostMinimalOn.compl {s Λ γ : ℝ} {Ω E₀ : Set E}
    (hΩ : NullMeasurableSet Ω volume) (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀ᶜ := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  refine ⟨hΛ, hE₀.compl, by rwa [fractionalPerimeter_compl s hE₀ hΩ],
    fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  rw [fractionalPerimeter_compl s hE₀ hΩ, ← compl_compl F, fractionalPerimeter_compl s hF.compl hΩ]
  refine hmin x₀ r hr hsub Fᶜ hF.compl ?_
  rwa [← compl_symmDiff_compl, compl_compl]

/-- Translation invariance of `(Λ, γ)`-scale-almost minimality. -/
theorem IsFractionalScaleAlmostMinimalOn.preimage_addRight {s Λ γ : ℝ} (v : E) {Ω E₀ : Set E}
    (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ ((· + v) ⁻¹' Ω) ((· + v) ⁻¹' E₀) := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  have hpres := measurePreserving_add_right (volume : Measure E) v
  have hpres_neg := measurePreserving_add_right (volume : Measure E) (-v)
  refine ⟨hΛ, hE₀.preimage hpres.quasiMeasurePreserving,
    by rwa [fractionalPerimeter_preimage_addRight], fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  let F' : Set E := (· + -v) ⁻¹' F
  have hpreF : (· + v) ⁻¹' F' = F := by ext x; simp [F']
  have hsym' : E₀ ∆ F' ⊆ ball (x₀ + v) r := fun y hy ↦ by
    have hy' : y + -v ∈ ((· + v) ⁻¹' E₀) ∆ F := by simpa [F', mem_symmDiff, add_assoc] using hy
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hsym hy'
  rw [fractionalPerimeter_preimage_addRight, ← hpreF, fractionalPerimeter_preimage_addRight]
  exact hmin (x₀ + v) r hr (closedBall_add_subset_of_subset_preimage hsub) F'
    (hF.preimage hpres_neg.quasiMeasurePreserving) hsym'

/-- Orthogonal / linear-isometry invariance of `(Λ, γ)`-scale-almost minimality. -/
theorem IsFractionalScaleAlmostMinimalOn.preimage_linearIsometryEquiv {s Λ γ : ℝ}
    (T : E ≃ₗᵢ[ℝ] E) {Ω E₀ : Set E} (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ (T ⁻¹' Ω) (T ⁻¹' E₀) := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  refine ⟨hΛ, hE₀.preimage T.measurePreserving.quasiMeasurePreserving,
    by rwa [fractionalPerimeter_preimage_linearIsometryEquiv_aux], fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  let F' : Set E := T.symm ⁻¹' F
  have hpreF : T ⁻¹' F' = F := by ext x; simp [F']
  have hsym' : E₀ ∆ F' ⊆ ball (T x₀) r := fun y hy ↦ by
    have hb := hsym (show T.symm y ∈ (T ⁻¹' E₀) ∆ F by simpa [F', mem_symmDiff] using hy)
    rwa [mem_ball, ← T.symm.isometry.dist_eq, T.symm_apply_apply]
  rw [fractionalPerimeter_preimage_linearIsometryEquiv_aux, ← hpreF,
    fractionalPerimeter_preimage_linearIsometryEquiv_aux]
  exact hmin (T x₀) r hr (closedBall_map_subset_of_subset_preimage T hsub) F'
    (hF.preimage T.symm.measurePreserving.quasiMeasurePreserving) hsym'

/-- Positive scaling law for `(Λ, γ)`-scale-almost minimality: for `0 < ρ`, `(ρ • ·) '' E₀` is
`(ρ ^ (-γ) * Λ, γ)`-scale-almost minimal on `(ρ • ·) '' Ω` (`thm:fp-scale-subsupersol`(3)). -/
theorem IsFractionalScaleAlmostMinimalOn.smul {s Λ γ ρ : ℝ} (hρ : 0 < ρ) {Ω E₀ : Set E}
    (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s (ρ ^ (-γ) * Λ) γ ((ρ • ·) '' Ω) ((ρ • ·) '' E₀) := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  have hinj : Function.Injective (ρ • · : E → E) := smul_right_injective E hρ.ne'
  refine ⟨mul_nonneg (Real.rpow_nonneg hρ.le _) hΛ, nullMeasurableSet_image_smul hρ hE₀, ?_,
    fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  · rw [fractionalPerimeter_smul hρ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPer
  · let F' : Set E := (ρ • ·) ⁻¹' F
    have hFim : (ρ • ·) '' F' = F := image_smul_preimage_smul hρ F
    have hsym' : E₀ ∆ F' ⊆ ball (ρ⁻¹ • x₀) (ρ⁻¹ * r) := fun x hx ↦ by
      have hb : ρ • x ∈ ball x₀ r := hsym (by
        rw [← hFim, ← Set.image_symmDiff hinj]; exact ⟨x, hx, rfl⟩)
      rw [← image_smul_ball hρ x₀ r] at hb; rcases hb with ⟨z, hz, hzx⟩; exact hinj hzx ▸ hz
    have h1 := mul_le_mul_of_nonneg_left
      (hmin (ρ⁻¹ • x₀) (ρ⁻¹ * r) (mul_pos (inv_pos.mpr hρ) hr)
        (closedBall_inv_smul_subset_of_subset_image hρ hsub) F'
        (nullMeasurableSet_preimage_smul hρ hF) hsym')
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (ρ ^ ((Module.finrank ℝ E : ℝ) - s)))
    rw [← fractionalPerimeter_smul hρ, mul_add, ← fractionalPerimeter_smul hρ, hFim] at h1
    refine h1.trans_eq ?_
    congr 1; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]; congr 1
    let α : ℝ := (Module.finrank ℝ E : ℝ) - s + γ
    rw [Real.mul_rpow (inv_nonneg.mpr hρ.le) hr.le, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]
    have hpow : ρ ^ ((Module.finrank ℝ E : ℝ) - s) * ρ ^ (-α) = ρ ^ (-γ) := by
      rw [← Real.rpow_add hρ]; congr 1; dsimp [α]; ring
    calc
      ρ ^ ((Module.finrank ℝ E : ℝ) - s) * (Λ * (ρ ^ (-α) * r ^ α))
        = (ρ ^ ((Module.finrank ℝ E : ℝ) - s) * ρ ^ (-α)) * Λ * r ^ α := by ring
      _ = ρ ^ (-γ) * Λ * r ^ α := by rw [hpow]

/-- Restriction of `(Λ, γ)`-scale-almost minimality to a null-measurable subdomain `Ω₁ ⊆ Ω₂`. -/
theorem IsFractionalScaleAlmostMinimalOn.mono_domain {s Λ γ : ℝ} {Ω₁ Ω₂ E₀ : Set E}
    (hΩ₁ : NullMeasurableSet Ω₁ volume) (hΩ₂ : NullMeasurableSet Ω₂ volume) (hΩ : Ω₁ ⊆ Ω₂)
    (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω₂ E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω₁ E₀ := by
  rw [isFractionalScaleAlmostMinimalOn_iff_ball s Λ γ hΩ₂] at h
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  rw [isFractionalScaleAlmostMinimalOn_iff_ball s Λ γ hΩ₁]
  exact ⟨hΛ, hE₀, (fractionalPerimeter_mono_domain s E₀ hE₀ hΩ₁ hΩ).trans_lt hPer,
    fun x₀ r hr hsub F hF hsym ↦ hmin x₀ r hr (hsub.trans hΩ) F hF hsym⟩

theorem IsFractionalLocallyScaleAlmostMinimal.mono_domain {s Λ γ : ℝ} {Ω₁ Ω₂ E₀ : Set E}
    (hΩ : Ω₁ ⊆ Ω₂) (h : IsFractionalLocallyScaleAlmostMinimal s Λ γ Ω₂ E₀) :
    IsFractionalLocallyScaleAlmostMinimal s Λ γ Ω₁ E₀ :=
  ⟨h.1, h.2.1, fun K hKo hKb hKc ↦ h.2.2 K hKo hKb (hKc.trans hΩ)⟩

/-- Almost-everywhere set congruence preserves `(Λ, γ)`-scale-almost minimality. -/
theorem IsFractionalScaleAlmostMinimalOn.congr_ae {s Λ γ : ℝ} {Ω E₀ E₁ : Set E}
    (hE₁ : NullMeasurableSet E₁ volume) (hE : E₀ =ᵐ[volume] E₁)
    (h : IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω E₁ := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  have hPer₁ : fractionalPerimeter s E₁ Ω < ⊤ := by
    rwa [← fractionalPerimeter_congr_ae s hE EventuallyEqSet.rfl]
  refine ⟨hΛ, hE₁, hPer₁, fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  let B : Set E := ball x₀ r
  let F' : Set E := (F ∩ B) ∪ (E₀ \ B)
  have hF' : NullMeasurableSet F' volume := (hF.inter measurableSet_ball.nullMeasurableSet).union
    (hE₀.diff measurableSet_ball.nullMeasurableSet)
  have hsym' : E₀ ∆ F' ⊆ B := fun x hx ↦ by
    by_contra hxB
    simp only [F', mem_symmDiff, mem_union, mem_inter_iff, Set.mem_sdiff] at hx; tauto
  have hF'_ae : F' =ᵐ[volume] F := by
    have hagree : F \ B = E₁ \ B := sdiff_eq_iff_symmDiff_subset.mpr hsym
    filter_upwards [hE] with x hx
    change x ∈ (F ∩ B) ∪ (E₀ \ B) ↔ x ∈ F
    have hx' : x ∈ E₀ ↔ x ∈ E₁ := hx
    have hFB : x ∈ F \ B ↔ x ∈ E₁ \ B := Set.ext_iff.mp hagree x
    by_cases hxB : x ∈ B
    · simp [hxB]
    · simp only [mem_union, mem_inter_iff, Set.mem_sdiff, hxB, and_false, not_false_eq_true,
        and_true, false_or]
      exact hx'.trans ⟨fun h1 ↦ (hFB.mpr ⟨h1, hxB⟩).1, fun h1 ↦ (hFB.mp ⟨h1, hxB⟩).1⟩
  rw [← fractionalPerimeter_congr_ae s hE EventuallyEqSet.rfl,
    ← fractionalPerimeter_congr_ae s hF'_ae EventuallyEqSet.rfl]
  exact hmin x₀ r hr hsub F' hF' hsym'

/-- Monotonicity of `(Λ, γ)`-scale-almost minimality in `Λ`. -/
theorem IsFractionalScaleAlmostMinimalOn.mono_lambda {s Λ₁ Λ₂ γ : ℝ} {Ω E₀ : Set E}
    (hΛ : Λ₁ ≤ Λ₂) (h : IsFractionalScaleAlmostMinimalOn s Λ₁ γ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ₂ γ Ω E₀ := by
  rcases h with ⟨hΛ₁, hE₀, hPer, hmin⟩
  refine ⟨hΛ₁.trans hΛ, hE₀, hPer, fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  refine (hmin x₀ r hr hsub F hF hsym).trans ?_; gcongr

/-- Antitonicity of `(Λ, γ)`-scale-almost minimality in `γ` on `ball c R` (`R ≤ 1`,
`thm:fp-scale-subsupersol`(3)). -/
theorem IsFractionalScaleAlmostMinimalOn.mono_gamma_on_ball [Nontrivial E] {s Λ γ₁ γ₂ : ℝ}
    {c : E} {R : ℝ} (hR : R ≤ 1) (hγ : γ₂ ≤ γ₁) {E₀ : Set E}
    (h : IsFractionalScaleAlmostMinimalOn s Λ γ₁ (ball c R) E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ₂ (ball c R) E₀ := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  refine ⟨hΛ, hE₀, hPer, fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  refine (hmin x₀ r hr hsub F hF hsym).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr
    ((radius_lt_of_closedBall_subset_ball hr hsub).le.trans hR) (by linarith)) hΛ

/-- Every fractional `s`-minimizer on `Ω` is `(0, γ)`-scale-almost minimal on `Ω`. -/
theorem IsFractionalMinimizerOn.isFractionalScaleAlmostMinimalOn {s : ℝ} {Ω E₀ : Set E}
    (h : IsFractionalMinimizerOn s Ω E₀) (γ : ℝ) : IsFractionalScaleAlmostMinimalOn s 0 γ Ω E₀ := by
  rw [isFractionalMinimizerOn_iff] at h
  rcases h with ⟨hE₀, hPer, hmin⟩
  refine ⟨le_rfl, hE₀, hPer, fun x₀ r _ hsub F hF hsym ↦ ?_⟩
  rw [zero_mul, ENNReal.ofReal_zero, add_zero]
  exact hmin F hF
    (sdiff_eq_iff_symmDiff_subset.mpr (hsym.trans (ball_subset_closedBall.trans hsub)))

/-- Every volume `Λ`-almost minimizer on `Ω` is `(Λ * volume.real (ball 0 1), s)`-scale-almost
minimal on `Ω` (`thm:fp-scale-subsupersol`(3)). -/
theorem IsFractionalAlmostMinimalOn.isFractionalScaleAlmostMinimalOn {s Λ : ℝ} {Ω E₀ : Set E}
    (h : IsFractionalAlmostMinimalOn s Λ Ω E₀) :
    IsFractionalScaleAlmostMinimalOn s (Λ * volume.real (ball (0 : E) 1)) s Ω E₀ := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  refine ⟨mul_nonneg hΛ measureReal_nonneg, hE₀, hPer, fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  refine (hmin F hF (sdiff_eq_iff_symmDiff_subset.mpr
    (hsym.trans (ball_subset_closedBall.trans hsub)))).trans (add_le_add le_rfl ?_)
  have hball : volume (ball x₀ r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) *
      ENNReal.ofReal (volume.real (ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  calc
    ENNReal.ofReal Λ * volume (E₀ ∆ F) ≤ ENNReal.ofReal Λ * volume (ball x₀ r) := by gcongr
    _ = ENNReal.ofReal
          (Λ * volume.real (ball (0 : E) 1) * r ^ ((Module.finrank ℝ E : ℝ) - s + s)) := by
        rw [hball, ← mul_assoc, ← ENNReal.ofReal_mul hΛ,
          ← ENNReal.ofReal_mul (mul_nonneg hΛ (pow_nonneg hr.le _)), sub_add_cancel,
          Real.rpow_natCast]
        congr 1; ring

/-- For `0 < s < 1`, any half-space `{x : E | ⟪x, ν⟫_ℝ < 0}` with `‖ν‖ = 1` is `(0, γ)`-scale-almost
minimal on every bounded null-measurable domain `K`. -/
theorem isFractionalScaleAlmostMinimalOn_halfSpace {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : E} (hν : ‖ν‖ = 1) {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_null : NullMeasurableSet K volume) (γ : ℝ) :
    IsFractionalScaleAlmostMinimalOn s 0 γ K {x : E | ⟪x, ν⟫_ℝ < 0} :=
  (isFractionalMinimizerOn_halfSpace hs0 hs1 hν hK_bdd hK_null).isFractionalScaleAlmostMinimalOn γ

@[simp]
theorem isFractionalScaleAlmostMinimalOn_empty_iff {s Λ γ : ℝ} {Ω : Set E} :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω ∅ ↔ 0 ≤ Λ :=
  ⟨fun h ↦ h.1, fun hΛ ↦ ⟨hΛ, MeasurableSet.empty.nullMeasurableSet, by simp,
    fun _ _ _ _ _ _ _ ↦ by simp⟩⟩

theorem isFractionalScaleAlmostMinimalOn_empty {s Λ γ : ℝ} (hΛ : 0 ≤ Λ) (Ω : Set E) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω ∅ := isFractionalScaleAlmostMinimalOn_empty_iff.mpr hΛ

@[simp]
theorem isFractionalScaleAlmostMinimalOn_univ_iff {s Λ γ : ℝ} {Ω : Set E} :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω Set.univ ↔ 0 ≤ Λ :=
  ⟨fun h ↦ h.1, fun hΛ ↦ ⟨hΛ, MeasurableSet.univ.nullMeasurableSet, by simp,
    fun _ _ _ _ _ _ _ ↦ by simp⟩⟩

theorem isFractionalScaleAlmostMinimalOn_univ {s Λ γ : ℝ} (hΛ : 0 ≤ Λ) (Ω : Set E) :
    IsFractionalScaleAlmostMinimalOn s Λ γ Ω Set.univ :=
  isFractionalScaleAlmostMinimalOn_univ_iff.mpr hΛ

/-- Upper `limsup` bound on subball perimeters along a locally convergent family of
`(Λ_i, γ_i)`-scale-almost minimal sets on `ball c R` (`0 < s < 1`). -/
theorem limsup_fractionalPerimeter_subball_le_of_isFractionalScaleAlmostMinimalOn {ι : Type*}
    {l : Filter ι} [l.NeBot] {s Λ γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Λ_seq γ_seq : ι → ℝ}
    {c x₀ : E} {R r : ℝ} {E₀ F : Set E} {E_seq : ι → Set E}
    (hr : 0 < r) (hsub : closedBall x₀ r ⊆ ball c R)
    (hF : NullMeasurableSet F volume) (hsym : E₀ ∆ F ⊆ ball x₀ r)
    (hmin : ∀ᶠ i in l, IsFractionalScaleAlmostMinimalOn s (Λ_seq i) (γ_seq i) (ball c R) (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ)) (hγ : Tendsto γ_seq l (𝓝 γ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    l.limsup (fun i ↦ fractionalPerimeter s (E_seq i) (ball x₀ r)) ≤
      fractionalPerimeter s F (ball x₀ r) +
        ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) := by
  let B : Set E := ball x₀ r
  have hB_null : NullMeasurableSet B volume := measurableSet_ball.nullMeasurableSet
  have hagree : F \ B = E₀ \ B := sdiff_eq_iff_symmDiff_subset.mpr hsym
  have htail : Tendsto (fun i ↦ nonlocalInteraction s B ((E_seq i ∆ E₀) \ B)) l (𝓝 0) :=
    tendsto_nonlocalInteraction_ball_symmDiff_sdiff hs0 hs1 x₀ hr.le hconv
  have herr : Tendsto
      (fun i ↦ ENNReal.ofReal (Λ_seq i * r ^ ((Module.finrank ℝ E : ℝ) - s + γ_seq i))) l
      (𝓝 (ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)))) :=
    ENNReal.tendsto_ofReal (hΛ.mul (tendsto_const_nhds.rpow (tendsto_const_nhds.add hγ)
      (Or.inl hr.ne')))
  have hrhs : Tendsto
      (fun i ↦ fractionalPerimeter s F B + nonlocalInteraction s B ((E_seq i ∆ E₀) \ B) +
        ENNReal.ofReal (Λ_seq i * r ^ ((Module.finrank ℝ E : ℝ) - s + γ_seq i))) l
      (𝓝 (fractionalPerimeter s F B +
        ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := fractionalPerimeter s F B)).add htail).add herr
  have hev : ∀ᶠ i in l, fractionalPerimeter s (E_seq i) B ≤
      fractionalPerimeter s F B + nonlocalInteraction s B ((E_seq i ∆ E₀) \ B) +
        ENNReal.ofReal (Λ_seq i * r ^ ((Module.finrank ℝ E : ℝ) - s + γ_seq i)) := by
    filter_upwards [hmin] with i hi
    rcases (isFractionalScaleAlmostMinimalOn_iff_ball s (Λ_seq i) (γ_seq i)
      measurableSet_ball.nullMeasurableSet).mp hi with ⟨_, hEi, _, hmin_i⟩
    let Fi : Set E := (F ∩ B) ∪ (E_seq i \ B)
    have hsym_i : E_seq i ∆ Fi ⊆ B := fun x hx ↦ by
      by_contra hxB
      simp only [Fi, mem_symmDiff, mem_union, mem_inter_iff, Set.mem_sdiff] at hx; tauto
    refine (hmin_i x₀ r hr hsub Fi ((hF.inter hB_null).union (hEi.diff hB_null)) hsym_i).trans ?_
    gcongr; exact fractionalPerimeter_splice_le s hEi hF hB_null hagree
  exact (limsup_le_limsup hev).trans_eq hrhs.limsup_eq

/-- Sequential stability of `(Λ, γ)`-scale-almost minimizers on any ball `ball c R` (`0 < s < 1`)
along a countably generated `NeBot` filter (`thm:fp-scale-subsupersol`(4)). -/
theorem isFractionalScaleAlmostMinimalOn_ball_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {s Λ γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Λ_seq γ_seq : ι → ℝ}
    (c : E) (R : ℝ) {E₀ : Set E} {E_seq : ι → Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hPer : fractionalPerimeter s E₀ (ball c R) < ⊤)
    (hmin : ∀ᶠ i in l, IsFractionalScaleAlmostMinimalOn s (Λ_seq i) (γ_seq i) (ball c R) (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 Λ)) (hγ : Tendsto γ_seq l (𝓝 γ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    IsFractionalScaleAlmostMinimalOn s Λ γ (ball c R) E₀ := by
  rw [isFractionalScaleAlmostMinimalOn_iff_ball s Λ γ measurableSet_ball.nullMeasurableSet]
  have hΛ0 : 0 ≤ Λ := ge_of_tendsto hΛ (hmin.mono fun _ h ↦ h.1)
  have hE_meas : ∀ᶠ i in l, NullMeasurableSet (E_seq i) volume := hmin.mono fun _ h ↦ h.2.1
  refine ⟨hΛ0, hE₀, hPer, fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  calc
    fractionalPerimeter s E₀ (ball x₀ r)
      ≤ l.liminf (fun i ↦ fractionalPerimeter s (E_seq i) (ball x₀ r)) :=
        fractionalPerimeter_le_liminf s hE_meas hE₀ measurableSet_ball.nullMeasurableSet hconv
    _ ≤ l.limsup (fun i ↦ fractionalPerimeter s (E_seq i) (ball x₀ r)) := liminf_le_limsup
    _ ≤ fractionalPerimeter s F (ball x₀ r) +
          ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + γ)) :=
        limsup_fractionalPerimeter_subball_le_of_isFractionalScaleAlmostMinimalOn
          hs0 hs1 hr hsub hF hsym hmin hΛ hγ hconv

/-- Subball perimeter convergence along a locally convergent family of `(Λ_i, γ_i)`-scale-almost
minimal sets on `ball c R` when `Λ_i → 0` (`thm:fp-scale-subsupersol`(4)). -/
theorem tendsto_fractionalPerimeter_subball_of_isFractionalScaleAlmostMinimalOn {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Λ_seq γ_seq : ι → ℝ} {c x₀ : E} {R r : ℝ} {E₀ : Set E} {E_seq : ι → Set E}
    (hr : 0 < r) (hsub : closedBall x₀ r ⊆ ball c R) (hE₀ : NullMeasurableSet E₀ volume)
    (hmin : ∀ᶠ i in l, IsFractionalScaleAlmostMinimalOn s (Λ_seq i) (γ_seq i) (ball c R) (E_seq i))
    (hΛ : Tendsto Λ_seq l (𝓝 0)) (hγ : Tendsto γ_seq l (𝓝 γ))
    (hconv : TendstoSetLocallyInMeasure (volume : Measure E) E_seq l E₀) :
    Tendsto (fun i ↦ fractionalPerimeter s (E_seq i) (ball x₀ r)) l
      (𝓝 (fractionalPerimeter s E₀ (ball x₀ r))) := by
  have hE_meas : ∀ᶠ i in l, NullMeasurableSet (E_seq i) volume := hmin.mono fun _ h ↦ h.2.1
  refine tendsto_of_le_liminf_of_limsup_le
    (fractionalPerimeter_le_liminf s hE_meas hE₀ measurableSet_ball.nullMeasurableSet hconv) ?_
  simpa only [zero_mul, ENNReal.ofReal_zero, add_zero] using
    limsup_fractionalPerimeter_subball_le_of_isFractionalScaleAlmostMinimalOn
      hs0 hs1 hr hsub hE₀ (by simp) hmin hΛ hγ hconv

/-! ### Almgren `(K, β)`-quasi-minimality and `Q`-quasi-minimality -/

/-- Almgren `(K, β)`-quasi-minimality for `Per_s` on `Ω` (`def:fp-quasi-minimal`). -/
def IsFractionalQuasiMinimalOn (s K β : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ K ∧ NullMeasurableSet E₀ volume ∧
    ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
      ∀ F : Set E, NullMeasurableSet F volume → F \ ball x₀ r = E₀ \ ball x₀ r →
        fractionalPerimeter s E₀ (ball x₀ r) ≤
          ENNReal.ofReal (1 + K * r ^ β) * fractionalPerimeter s F (ball x₀ r)

theorem isFractionalQuasiMinimalOn_def (s K β : ℝ) (Ω E₀ : Set E) :
    IsFractionalQuasiMinimalOn s K β Ω E₀ ↔
      0 ≤ K ∧ NullMeasurableSet E₀ volume ∧
        ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
          ∀ F : Set E, NullMeasurableSet F volume → F \ ball x₀ r = E₀ \ ball x₀ r →
            fractionalPerimeter s E₀ (ball x₀ r) ≤
              ENNReal.ofReal (1 + K * r ^ β) * fractionalPerimeter s F (ball x₀ r) := Iff.rfl

/-- Scale-invariant `Q`-quasi-minimality (`1 ≤ Q`) for `Per_s` on `Ω` (`def:fp-quasi-minimal`). -/
def IsFractionalQQuasiMinimalOn (s Q : ℝ) (Ω E₀ : Set E) : Prop :=
  1 ≤ Q ∧ NullMeasurableSet E₀ volume ∧
    ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
      ∀ F : Set E, NullMeasurableSet F volume → F \ ball x₀ r = E₀ \ ball x₀ r →
        fractionalPerimeter s E₀ (ball x₀ r) ≤
          ENNReal.ofReal Q * fractionalPerimeter s F (ball x₀ r)

theorem isFractionalQQuasiMinimalOn_def (s Q : ℝ) (Ω E₀ : Set E) :
    IsFractionalQQuasiMinimalOn s Q Ω E₀ ↔
      1 ≤ Q ∧ NullMeasurableSet E₀ volume ∧
        ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
          ∀ F : Set E, NullMeasurableSet F volume → F \ ball x₀ r = E₀ \ ball x₀ r →
            fractionalPerimeter s E₀ (ball x₀ r) ≤
              ENNReal.ofReal Q * fractionalPerimeter s F (ball x₀ r) := Iff.rfl

/-- Equivalence between `Q`-quasi-minimality and `(Q - 1, 0)`-quasi-minimality. -/
theorem isFractionalQQuasiMinimalOn_iff_quasiMinimalOn_zero (s Q : ℝ) (Ω E₀ : Set E) :
    IsFractionalQQuasiMinimalOn s Q Ω E₀ ↔ IsFractionalQuasiMinimalOn s (Q - 1) 0 Ω E₀ := by
  rw [isFractionalQQuasiMinimalOn_def, isFractionalQuasiMinimalOn_def]
  have hQ : 1 ≤ Q ↔ 0 ≤ Q - 1 := sub_nonneg.symm
  simp only [hQ, Real.rpow_zero, mul_one, add_sub_cancel]

/-- Equivalence between `(K, 0)`-quasi-minimality and `(1 + K)`-quasi-minimality. -/
theorem isFractionalQuasiMinimalOn_zero_iff_qQuasiMinimalOn (s K : ℝ) (Ω E₀ : Set E) :
    IsFractionalQuasiMinimalOn s K 0 Ω E₀ ↔ IsFractionalQQuasiMinimalOn s (1 + K) Ω E₀ := by
  rw [isFractionalQQuasiMinimalOn_iff_quasiMinimalOn_zero, add_sub_cancel_left]

@[simp]
theorem isFractionalQuasiMinimalOn_empty_iff {s K β : ℝ} {Ω : Set E} :
    IsFractionalQuasiMinimalOn s K β Ω ∅ ↔ 0 ≤ K :=
  ⟨fun h ↦ h.1, fun hK ↦ ⟨hK, MeasurableSet.empty.nullMeasurableSet, fun _ _ _ _ _ _ _ ↦ by simp⟩⟩

@[simp]
theorem isFractionalQQuasiMinimalOn_empty_iff {s Q : ℝ} {Ω : Set E} :
    IsFractionalQQuasiMinimalOn s Q Ω ∅ ↔ 1 ≤ Q :=
  ⟨fun h ↦ h.1, fun hQ ↦ ⟨hQ, MeasurableSet.empty.nullMeasurableSet, fun _ _ _ _ _ _ _ ↦ by simp⟩⟩

/-- Complementation invariance of `(K, β)`-quasi-minimality. -/
theorem IsFractionalQuasiMinimalOn.compl {s K β : ℝ} {Ω E₀ : Set E}
    (h : IsFractionalQuasiMinimalOn s K β Ω E₀) : IsFractionalQuasiMinimalOn s K β Ω E₀ᶜ := by
  rcases h with ⟨hK, hE₀, hmin⟩
  refine ⟨hK, hE₀.compl, fun x₀ r hr hsub F hF hagree ↦ ?_⟩
  rw [fractionalPerimeter_compl s hE₀ measurableSet_ball.nullMeasurableSet, ← compl_compl F,
    fractionalPerimeter_compl s hF.compl measurableSet_ball.nullMeasurableSet]
  refine hmin x₀ r hr hsub Fᶜ hF.compl ?_
  rw [sdiff_eq_iff_symmDiff_subset] at hagree ⊢; rwa [← compl_symmDiff_compl, compl_compl]

/-- Translation invariance of `(K, β)`-quasi-minimality. -/
theorem IsFractionalQuasiMinimalOn.preimage_addRight {s K β : ℝ} (v : E) {Ω E₀ : Set E}
    (h : IsFractionalQuasiMinimalOn s K β Ω E₀) :
    IsFractionalQuasiMinimalOn s K β ((· + v) ⁻¹' Ω) ((· + v) ⁻¹' E₀) := by
  rcases h with ⟨hK, hE₀, hmin⟩
  have hpres := measurePreserving_add_right (volume : Measure E) v
  have hpres_neg := measurePreserving_add_right (volume : Measure E) (-v)
  refine ⟨hK, hE₀.preimage hpres.quasiMeasurePreserving, fun x₀ r hr hsub F hF hagree ↦ ?_⟩
  let F' : Set E := (· + -v) ⁻¹' F
  have hpreF : (· + v) ⁻¹' F' = F := by ext x; simp [F']
  have hpreB : (· + v) ⁻¹' ball (x₀ + v) r = ball x₀ r := by ext x; simp [mem_ball, dist_eq_norm]
  have hagree' : F' \ ball (x₀ + v) r = E₀ \ ball (x₀ + v) r := by
    rw [sdiff_eq_iff_symmDiff_subset] at hagree ⊢
    intro y hy
    have hb := hagree (show y + -v ∈ ((· + v) ⁻¹' E₀) ∆ F by
      simpa [F', mem_symmDiff, add_assoc] using hy)
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hb
  rw [← hpreB, fractionalPerimeter_preimage_addRight, ← hpreF,
    fractionalPerimeter_preimage_addRight]
  exact hmin (x₀ + v) r hr (closedBall_add_subset_of_subset_preimage hsub) F'
    (hF.preimage hpres_neg.quasiMeasurePreserving) hagree'

/-- Linear-isometry invariance of `(K, β)`-quasi-minimality. -/
theorem IsFractionalQuasiMinimalOn.preimage_linearIsometryEquiv {s K β : ℝ} (T : E ≃ₗᵢ[ℝ] E)
    {Ω E₀ : Set E} (h : IsFractionalQuasiMinimalOn s K β Ω E₀) :
    IsFractionalQuasiMinimalOn s K β (T ⁻¹' Ω) (T ⁻¹' E₀) := by
  rcases h with ⟨hK, hE₀, hmin⟩
  refine ⟨hK, hE₀.preimage T.measurePreserving.quasiMeasurePreserving,
    fun x₀ r hr hsub F hF hagree ↦ ?_⟩
  let F' : Set E := T.symm ⁻¹' F
  have hpreF : T ⁻¹' F' = F := by ext x; simp [F']
  have hpreB : T ⁻¹' ball (T x₀) r = ball x₀ r := by ext x; simp [mem_ball]
  have hagree' : F' \ ball (T x₀) r = E₀ \ ball (T x₀) r := by
    rw [sdiff_eq_iff_symmDiff_subset] at hagree ⊢
    intro y hy
    have hb := hagree (show T.symm y ∈ (T ⁻¹' E₀) ∆ F by simpa [F', mem_symmDiff] using hy)
    rwa [mem_ball, ← T.symm.isometry.dist_eq, T.symm_apply_apply]
  rw [← hpreB, fractionalPerimeter_preimage_linearIsometryEquiv_aux, ← hpreF,
    fractionalPerimeter_preimage_linearIsometryEquiv_aux]
  exact hmin (T x₀) r hr (closedBall_map_subset_of_subset_preimage T hsub) F'
    (hF.preimage T.symm.measurePreserving.quasiMeasurePreserving) hagree'

/-- Positive scaling law for `(K, β)`-quasi-minimality: dilation by `ρ > 0` sends `(K, β)` to
`(ρ ^ (-β) * K, β)` (`prop:fp-quasi-implies-almost`(1)). -/
theorem IsFractionalQuasiMinimalOn.smul {s K β ρ : ℝ} (hρ : 0 < ρ) {Ω E₀ : Set E}
    (h : IsFractionalQuasiMinimalOn s K β Ω E₀) :
    IsFractionalQuasiMinimalOn s (ρ ^ (-β) * K) β ((ρ • ·) '' Ω) ((ρ • ·) '' E₀) := by
  rcases h with ⟨hK, hE₀, hmin⟩
  have hinj : Function.Injective (ρ • · : E → E) := smul_right_injective E hρ.ne'
  refine ⟨mul_nonneg (Real.rpow_nonneg hρ.le _) hK, nullMeasurableSet_image_smul hρ hE₀,
    fun x₀ r hr hsub F hF hagree ↦ ?_⟩
  let F' : Set E := (ρ • ·) ⁻¹' F
  have hFim : (ρ • ·) '' F' = F := image_smul_preimage_smul hρ F
  have hBim : (ρ • ·) '' ball (ρ⁻¹ • x₀) (ρ⁻¹ * r) = ball x₀ r := image_smul_ball hρ x₀ r
  have hagree' : F' \ ball (ρ⁻¹ • x₀) (ρ⁻¹ * r) = E₀ \ ball (ρ⁻¹ • x₀) (ρ⁻¹ * r) := by
    rw [sdiff_eq_iff_symmDiff_subset] at hagree ⊢
    intro x hx
    have hb : ρ • x ∈ ball x₀ r := hagree (by
      rw [← hFim, ← Set.image_symmDiff hinj]; exact ⟨x, hx, rfl⟩)
    rw [← hBim] at hb; rcases hb with ⟨z, hz, hzx⟩; exact hinj hzx ▸ hz
  have h1 := mul_le_mul_of_nonneg_left
    (hmin (ρ⁻¹ • x₀) (ρ⁻¹ * r) (mul_pos (inv_pos.mpr hρ) hr)
      (closedBall_inv_smul_subset_of_subset_image hρ hsub) F'
      (nullMeasurableSet_preimage_smul hρ hF) hagree')
    (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (ρ ^ ((Module.finrank ℝ E : ℝ) - s)))
  rw [← fractionalPerimeter_smul hρ, hBim, ← mul_assoc, mul_comm (ENNReal.ofReal (ρ ^ _)),
    mul_assoc, ← fractionalPerimeter_smul hρ, hFim, hBim] at h1
  refine h1.trans_eq ?_
  congr 2
  rw [Real.mul_rpow (inv_nonneg.mpr hρ.le) hr.le, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]; ring

theorem IsFractionalQuasiMinimalOn.mono_domain {s K β : ℝ} {Ω₁ Ω₂ E₀ : Set E}
    (hΩ : Ω₁ ⊆ Ω₂) (h : IsFractionalQuasiMinimalOn s K β Ω₂ E₀) :
    IsFractionalQuasiMinimalOn s K β Ω₁ E₀ :=
  ⟨h.1, h.2.1, fun x₀ r hr hsub F hF hagree ↦ h.2.2 x₀ r hr (hsub.trans hΩ) F hF hagree⟩

theorem IsFractionalQQuasiMinimalOn.compl {s Q : ℝ} {Ω E₀ : Set E}
    (h : IsFractionalQQuasiMinimalOn s Q Ω E₀) : IsFractionalQQuasiMinimalOn s Q Ω E₀ᶜ := by
  rw [isFractionalQQuasiMinimalOn_iff_quasiMinimalOn_zero] at h ⊢; exact h.compl

theorem IsFractionalQQuasiMinimalOn.preimage_addRight {s Q : ℝ} (v : E) {Ω E₀ : Set E}
    (h : IsFractionalQQuasiMinimalOn s Q Ω E₀) :
    IsFractionalQQuasiMinimalOn s Q ((· + v) ⁻¹' Ω) ((· + v) ⁻¹' E₀) := by
  rw [isFractionalQQuasiMinimalOn_iff_quasiMinimalOn_zero] at h ⊢; exact h.preimage_addRight v

theorem IsFractionalQQuasiMinimalOn.preimage_linearIsometryEquiv {s Q : ℝ} (T : E ≃ₗᵢ[ℝ] E)
    {Ω E₀ : Set E} (h : IsFractionalQQuasiMinimalOn s Q Ω E₀) :
    IsFractionalQQuasiMinimalOn s Q (T ⁻¹' Ω) (T ⁻¹' E₀) := by
  rw [isFractionalQQuasiMinimalOn_iff_quasiMinimalOn_zero] at h ⊢
  exact h.preimage_linearIsometryEquiv T

/-- Scale invariance of `Q`-quasi-minimality (`prop:fp-quasi-implies-almost`(1)). -/
theorem IsFractionalQQuasiMinimalOn.smul {s Q ρ : ℝ} (hρ : 0 < ρ) {Ω E₀ : Set E}
    (h : IsFractionalQQuasiMinimalOn s Q Ω E₀) :
    IsFractionalQQuasiMinimalOn s Q ((ρ • ·) '' Ω) ((ρ • ·) '' E₀) := by
  rw [isFractionalQQuasiMinimalOn_iff_quasiMinimalOn_zero] at h ⊢; simpa using h.smul hρ

theorem IsFractionalQQuasiMinimalOn.mono_domain {s Q : ℝ} {Ω₁ Ω₂ E₀ : Set E}
    (hΩ : Ω₁ ⊆ Ω₂) (h : IsFractionalQQuasiMinimalOn s Q Ω₂ E₀) :
    IsFractionalQQuasiMinimalOn s Q Ω₁ E₀ :=
  ⟨h.1, h.2.1, fun x₀ r hr hsub F hF hagree ↦ h.2.2 x₀ r hr (hsub.trans hΩ) F hF hagree⟩

/-- Local `r ^ (n - s)` perimeter bound on interior balls for `(K, β)`-quasi-minimal sets
(`prop:fp-quasi-implies-almost`(2)). -/
theorem IsFractionalQuasiMinimalOn.fractionalPerimeter_ball_le {s K β : ℝ} {Ω E₀ : Set E}
    (h : IsFractionalQuasiMinimalOn s K β Ω E₀) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ r ⊆ Ω) :
    fractionalPerimeter s E₀ (ball x₀ r) ≤
      ENNReal.ofReal ((1 + K * r ^ β) * r ^ ((Module.finrank ℝ E : ℝ) - s)) *
        nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ := by
  rcases h with ⟨hK, hE₀, hmin⟩
  let F₀ : Set E := E₀ \ ball x₀ r
  have hagree : F₀ \ ball x₀ r = E₀ \ ball x₀ r := by ext x; simp [F₀]
  have hPerF₀ : fractionalPerimeter s F₀ (ball x₀ r) ≤
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) *
        nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ := by
    have hdisj : F₀ ∩ ball x₀ r = ∅ := by ext x; simp [F₀]
    have hF₀c : F₀ᶜ ∩ ball x₀ r = ball x₀ r := by ext x; simp [F₀]; tauto
    have hpre : (· + x₀) ⁻¹' ball x₀ r = ball (0 : E) r := by ext y; simp [mem_ball, dist_eq_norm]
    have hsmul : (r • ·) '' ball (0 : E) 1 = ball (0 : E) r := by
      simpa [hr.ne'] using image_smul_ball (E := E) hr 0 r
    have hbij : Function.Bijective (r • · : E → E) :=
      ⟨smul_right_injective E hr.ne', fun y ↦ ⟨r⁻¹ • y, smul_inv_smul₀ hr.ne' y⟩⟩
    have hsmul_c : (r • ·) '' (ball (0 : E) 1)ᶜ = (ball (0 : E) r)ᶜ := by
      rw [Set.image_compl_eq hbij, hsmul]
    calc
      fractionalPerimeter s F₀ (ball x₀ r)
        = nonlocalInteraction s (E₀ \ ball x₀ r) (ball x₀ r) := by
          rw [fractionalPerimeter_def, hdisj, nonlocalInteraction_empty_left, zero_add, hF₀c,
            hagree]
      _ ≤ nonlocalInteraction s (ball x₀ r)ᶜ (ball x₀ r) :=
          nonlocalInteraction_mono (fun _ hx ↦ hx.2) Subset.rfl
      _ = nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ := by
          rw [nonlocalInteraction_comm,
            ← nonlocalInteraction_preimage_addRight s x₀ (ball x₀ r) (ball x₀ r)ᶜ,
            preimage_compl, hpre]
      _ = ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) *
            nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ := by
          rw [← hsmul_c]; conv_lhs => lhs; rw [← hsmul]
          exact nonlocalInteraction_smul hr _ _
  have h1K : 0 ≤ 1 + K * r ^ β := add_nonneg zero_le_one (mul_nonneg hK (Real.rpow_nonneg hr.le _))
  calc
    fractionalPerimeter s E₀ (ball x₀ r)
      ≤ ENNReal.ofReal (1 + K * r ^ β) * fractionalPerimeter s F₀ (ball x₀ r) :=
        hmin x₀ r hr hsub F₀ (hE₀.diff measurableSet_ball.nullMeasurableSet) hagree
    _ ≤ ENNReal.ofReal (1 + K * r ^ β) * (ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) *
          nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ) := by gcongr
    _ = ENNReal.ofReal ((1 + K * r ^ β) * r ^ ((Module.finrank ℝ E : ℝ) - s)) *
          nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ := by
        rw [← mul_assoc, ENNReal.ofReal_mul h1K]

/-- Monotone radial exhaustion finiteness: on a nontrivial space `E` (`0 < s < 1`, `0 ≤ β`,
`0 ≤ R`), every `(K, β)`-quasi-minimal set on `ball c R` has `Per_s(E₀, ball c R) < ⊤`
(`prop:fp-quasi-implies-almost`(2)). -/
theorem IsFractionalQuasiMinimalOn.fractionalPerimeter_lt_top_on_ball [Nontrivial E]
    {s K β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hβ : 0 ≤ β) {c : E} {R : ℝ} (hR : 0 ≤ R)
    {E₀ : Set E} (h : IsFractionalQuasiMinimalOn s K β (ball c R) E₀) :
    fractionalPerimeter s E₀ (ball c R) < ⊤ := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  have hns : 0 < (Module.finrank ℝ E : ℝ) - s := by
    linarith [Nat.one_le_cast (α := ℝ).mpr (Module.finrank_pos (R := ℝ) (M := E))]
  let ρ : ℕ → ℝ := fun m ↦ (1 - ((m : ℝ) + 2)⁻¹) * R
  have hρ_pos (m : ℕ) : 0 < ρ m :=
    mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))) hRpos
  have hρ_lt (m : ℕ) : ρ m < R := by
    have hpos_inv : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
    exact (mul_lt_mul_of_pos_right (by linarith) hRpos).trans_eq (one_mul R)
  have hρ_mono : Monotone ρ := fun m k hmk ↦ mul_le_mul_of_nonneg_right
    (sub_le_sub_left (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 2)) 1)
    hRpos.le
  have hUnion : (⋃ m : ℕ, ball c (ρ m)) = ball c R := by
    ext x; simp only [mem_iUnion, mem_ball]
    refine ⟨fun ⟨m, hm⟩ ↦ hm.trans (hρ_lt m), fun hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx) hRpos)
    have hm' : ((m : ℝ) + 2)⁻¹ < (R - dist x c) / R := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hm
    have hmul := (lt_div_iff₀ hRpos).mp hm'
    exact ⟨m, by dsimp [ρ]; linarith⟩
  let M : ℝ≥0∞ := ENNReal.ofReal ((1 + K * R ^ β) * R ^ ((Module.finrank ℝ E : ℝ) - s)) *
    nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ
  have hM_lt : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (nonlocalInteraction_ball_compl_ball_lt_top hs0 hs1 zero_le_one)
  have hstep (m : ℕ) : fractionalPerimeter s E₀ (ball c (ρ m)) ≤ M := by
    refine (h.fractionalPerimeter_ball_le (hρ_pos m) (closedBall_subset_ball (hρ_lt m))).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hρ_pos m).le (hρ_lt m).le hβ) h.1))
      (Real.rpow_le_rpow (hρ_pos m).le (hρ_lt m).le hns.le)
      (Real.rpow_nonneg (hρ_pos m).le _)
      (add_nonneg zero_le_one (mul_nonneg h.1 (Real.rpow_nonneg hRpos.le _)))
  have hUnion_eq (S B : Set E) :
      nonlocalInteraction s (S ∩ ball c R) B =
        ⨆ m : ℕ, nonlocalInteraction s (S ∩ ball c (ρ m)) B := by
    let κ : E → E → ℝ≥0∞ := fun x y ↦
      (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
    have hκ_meas : Measurable (Function.uncurry κ) :=
      ((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).inv.pow_const _
    have hind_int (U : Set E) (hU : MeasurableSet U) (y : E) :
        (∫⁻ x in S ∩ U, κ x y) = ∫⁻ x in S, U.indicator (fun x ↦ κ x y) x := by
      rw [inter_comm, ← Measure.restrict_restrict hU, lintegral_indicator hU]
    have hpt (y : E) : (∫⁻ x in S ∩ ball c R, κ x y) =
        ⨆ m : ℕ, ∫⁻ x in S ∩ ball c (ρ m), κ x y := by
      rw [hind_int _ measurableSet_ball]; simp_rw [hind_int _ measurableSet_ball]
      have hball_iSup : (ball c R).indicator (fun x ↦ κ x y) =
          fun x ↦ ⨆ m : ℕ, (ball c (ρ m)).indicator (fun x ↦ κ x y) x := by
        ext x; rw [← hUnion]
        by_cases hx : x ∈ ⋃ m : ℕ, ball c (ρ m)
        · rw [indicator_of_mem hx]; rcases mem_iUnion.mp hx with ⟨m₀, hm₀⟩
          exact le_antisymm (le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀]))
            (iSup_le fun m ↦ indicator_le_self _ _ x)
        · rw [indicator_of_notMem hx]
          have h0 (m : ℕ) : (ball c (ρ m)).indicator (fun z ↦ κ z y) x = 0 :=
            indicator_of_notMem (fun hxm ↦ hx (mem_iUnion.mpr ⟨m, hxm⟩)) _
          simp [h0]
      rw [hball_iSup, lintegral_iSup]
      · exact fun _ ↦
          (hκ_meas.comp (measurable_id.prodMk measurable_const)).indicator measurableSet_ball
      · exact fun _ _ hmk x ↦
          indicator_le_indicator_of_subset (ball_subset_ball (hρ_mono hmk)) (fun _ ↦ zero_le) x
    rw [nonlocalInteraction_def]
    change (∫⁻ y in B, ∫⁻ x in S ∩ ball c R, κ x y) = _
    simp_rw [hpt]; rw [lintegral_iSup]
    · rfl
    · intro m; simp_rw [hind_int _ measurableSet_ball]
      exact (hκ_meas.indicator (measurableSet_ball.preimage measurable_fst)).lintegral_prod_left'
    · exact fun _ _ hmk _ ↦
        lintegral_mono_set (inter_subset_inter_right S (ball_subset_ball (hρ_mono hmk)))
  have h1 : nonlocalInteraction s (E₀ ∩ ball c R) E₀ᶜ ≤ M := by
    rw [hUnion_eq E₀ E₀ᶜ]; exact iSup_le fun m ↦ le_self_add.trans (hstep m)
  have h2 : nonlocalInteraction s (E₀ \ ball c R) (E₀ᶜ ∩ ball c R) ≤ M := by
    rw [nonlocalInteraction_comm, hUnion_eq E₀ᶜ (E₀ \ ball c R)]
    refine iSup_le fun m ↦ ?_
    rw [nonlocalInteraction_comm]
    have hsub_m : E₀ \ ball c R ⊆ E₀ \ ball c (ρ m) :=
      fun _ hx ↦ ⟨hx.1, fun hm ↦ hx.2 (ball_subset_ball (hρ_lt m).le hm)⟩
    exact (nonlocalInteraction_mono hsub_m Subset.rfl).trans (le_add_self.trans (hstep m))
  rw [fractionalPerimeter_def]
  exact (add_le_add h1 h2).trans_lt (ENNReal.add_lt_top.2 ⟨hM_lt, hM_lt⟩)

/-- Every `(K, β)`-quasi-minimal set on `ball c 1` (`0 < s < 1`, `0 < β`, `0 ≤ K`, `[Nontrivial E]`)
is `(Λ, β)`-scale-almost minimal on `ball c 1` for a constant `Λ > 0` depending only on
`Module.finrank ℝ E`, `s`, and `K` (`prop:fp-quasi-implies-almost`(3)). -/
theorem exists_isFractionalScaleAlmostMinimalOn_of_quasiMinimalOn [Nontrivial E]
    {s K β : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hβ : 0 < β) (hK : 0 ≤ K) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (c : E) (E₀ : Set E),
      IsFractionalQuasiMinimalOn s K β (ball c 1) E₀ →
        IsFractionalScaleAlmostMinimalOn s Λ β (ball c 1) E₀ := by
  let C₀_enn : ℝ≥0∞ := nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 1)ᶜ
  have hC₀_lt : C₀_enn < ⊤ := nonlocalInteraction_ball_compl_ball_lt_top hs0 hs1 zero_le_one
  let C₀ : ℝ := C₀_enn.toReal
  have hC₀_eq : C₀_enn = ENNReal.ofReal C₀ := (ENNReal.ofReal_toReal hC₀_lt.ne).symm
  let Λ : ℝ := K * (1 + K) * C₀ + 1
  have hΛ_pos : 0 < Λ := by have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg; positivity
  refine ⟨Λ, hΛ_pos, fun c E₀ h ↦ ?_⟩
  rw [isFractionalScaleAlmostMinimalOn_iff_ball s Λ β measurableSet_ball.nullMeasurableSet]
  refine ⟨hΛ_pos.le, h.2.1, h.fractionalPerimeter_lt_top_on_ball hs0 hs1 hβ.le zero_le_one,
    fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  have hagree : F \ ball x₀ r = E₀ \ ball x₀ r := sdiff_eq_iff_symmDiff_subset.mpr hsym
  by_cases hle : fractionalPerimeter s E₀ (ball x₀ r) ≤ fractionalPerimeter s F (ball x₀ r)
  · exact hle.trans le_self_add
  · have hlt : fractionalPerimeter s F (ball x₀ r) < fractionalPerimeter s E₀ (ball x₀ r) :=
      not_le.mp hle
    have hrβ : r ^ β ≤ 1 :=
      Real.rpow_le_one hr.le (radius_lt_of_closedBall_subset_ball hr hsub).le hβ.le
    have hPer_loc : fractionalPerimeter s E₀ (ball x₀ r) ≤
        ENNReal.ofReal ((1 + K) * C₀ * r ^ ((Module.finrank ℝ E : ℝ) - s)) := calc
      fractionalPerimeter s E₀ (ball x₀ r)
        ≤ ENNReal.ofReal ((1 + K * r ^ β) * r ^ ((Module.finrank ℝ E : ℝ) - s)) * C₀_enn :=
          h.fractionalPerimeter_ball_le hr hsub
      _ ≤ ENNReal.ofReal ((1 + K) * r ^ ((Module.finrank ℝ E : ℝ) - s)) * ENNReal.ofReal C₀ := by
          rw [hC₀_eq]; gcongr; exact mul_le_of_le_one_right hK hrβ
      _ = ENNReal.ofReal ((1 + K) * C₀ * r ^ ((Module.finrank ℝ E : ℝ) - s)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hKr_nn : 0 ≤ K * r ^ β := mul_nonneg hK (Real.rpow_nonneg hr.le _)
    calc
      fractionalPerimeter s E₀ (ball x₀ r)
        ≤ ENNReal.ofReal (1 + K * r ^ β) * fractionalPerimeter s F (ball x₀ r) :=
          h.2.2 x₀ r hr hsub F hF hagree
      _ = fractionalPerimeter s F (ball x₀ r) +
            ENNReal.ofReal (K * r ^ β) * fractionalPerimeter s F (ball x₀ r) := by
          rw [ENNReal.ofReal_add zero_le_one hKr_nn, ENNReal.ofReal_one, right_distrib, one_mul]
      _ ≤ fractionalPerimeter s F (ball x₀ r) + ENNReal.ofReal (K * r ^ β) *
            ENNReal.ofReal ((1 + K) * C₀ * r ^ ((Module.finrank ℝ E : ℝ) - s)) := by
          gcongr; exact hlt.le.trans hPer_loc
      _ ≤ fractionalPerimeter s F (ball x₀ r) +
            ENNReal.ofReal (Λ * r ^ ((Module.finrank ℝ E : ℝ) - s + β)) := by
          rw [← ENNReal.ofReal_mul hKr_nn]
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          rw [Real.rpow_add hr]
          have hmul : K * r ^ β * ((1 + K) * C₀ * r ^ ((Module.finrank ℝ E : ℝ) - s)) =
              K * (1 + K) * C₀ * (r ^ ((Module.finrank ℝ E : ℝ) - s) * r ^ β) := by ring
          rw [hmul]; exact mul_le_mul_of_nonneg_right (by dsimp [Λ]; linarith) (by positivity)

/-! ### Bi-Lipschitz distortion of nonlocal interaction and fractional perimeter -/

private theorem setLIntegral_le_of_measure_le_image {ε : ℝ} (Φ : E ≃ᵐ E)
    (hvol : ∀ A : Set E, MeasurableSet A → volume A ≤ ENNReal.ofReal (1 + ε) * volume (Φ '' A))
    (S : Set E) (g : E → ℝ≥0∞) :
    ∫⁻ x in S, g x ≤ ENNReal.ofReal (1 + ε) * ∫⁻ w in Φ '' S, g (Φ.symm w) := by
  have hemb : MeasurableEmbedding Φ.symm := Φ.symm.measurableEmbedding
  have him_eq (T : Set E) : Φ.symm ⁻¹' T = Φ '' T := by
    ext y; exact ⟨fun h ↦ ⟨Φ.symm y, h, Φ.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩
  have hle_meas : (volume : Measure E) ≤ ENNReal.ofReal (1 + ε) • Measure.map Φ.symm volume := by
    rw [Measure.le_iff]; intro A hA
    rw [smul_apply, smul_eq_mul, Measure.map_apply Φ.symm.measurable hA, him_eq]; exact hvol A hA
  calc
    ∫⁻ x in S, g x
      ≤ ∫⁻ x, g x ∂((ENNReal.ofReal (1 + ε) • Measure.map Φ.symm volume).restrict S) :=
        lintegral_mono' (Measure.restrict_mono Subset.rfl hle_meas) le_rfl
    _ = ENNReal.ofReal (1 + ε) * ∫⁻ w in Φ '' S, g (Φ.symm w) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          hemb.restrict_map volume S, him_eq, hemb.lintegral_map]

/-- Exact `(1 + ε) ^ (dim E + s + 2)` distortion bound for `nonlocalInteraction`. -/
theorem nonlocalInteraction_le_rpow_of_lipschitz_measure_le {s ε : ℝ} (hs : 0 < s) (hε0 : 0 ≤ ε)
    (Φ : E ≃ᵐ E) (hLip : LipschitzWith (Real.toNNReal (1 + ε)) Φ)
    (hvol : ∀ A : Set E, MeasurableSet A → volume A ≤ ENNReal.ofReal (1 + ε) * volume (Φ '' A))
    (A B : Set E) :
    nonlocalInteraction s A B ≤
      ENNReal.ofReal ((1 + ε) ^ ((Module.finrank ℝ E : ℝ) + s + 2)) *
        nonlocalInteraction s (Φ '' A) (Φ '' B) := by
  let p : ℝ := (Module.finrank ℝ E : ℝ) + s
  have hp : 0 < p := by dsimp [p]; positivity
  have h1ε : 0 < 1 + ε := by linarith
  have hker (w z : E) : (ENNReal.ofReal ‖Φ.symm w - Φ.symm z‖)⁻¹ ^ p ≤
      ENNReal.ofReal ((1 + ε) ^ p) * (ENNReal.ofReal ‖w - z‖)⁻¹ ^ p := by
    have hnorm : ‖w - z‖ ≤ (1 + ε) * ‖Φ.symm w - Φ.symm z‖ := by
      have hd := hLip.dist_le_mul (Φ.symm w) (Φ.symm z)
      rwa [Φ.apply_symm_apply, Φ.apply_symm_apply, dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal (1 + ε) h1ε.le] at hd
    by_cases hwz : w = z
    · subst hwz
      simp only [sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
        ENNReal.top_rpow_of_pos hp]
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h1ε p)).ne']
    · have hxy : Φ.symm w ≠ Φ.symm z := fun h ↦ hwz (by simpa using congrArg Φ h)
      have hpos_wz : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
      have hpos_xy : 0 < ‖Φ.symm w - Φ.symm z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [← ENNReal.ofReal_inv_of_pos hpos_xy, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos_xy),
        ← ENNReal.ofReal_inv_of_pos hpos_wz, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos_wz),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h1ε.le p),
        ← Real.mul_rpow h1ε.le (inv_nonneg.mpr hpos_wz.le)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (inv_nonneg.mpr hpos_xy.le) ?_ hp.le)
      rwa [inv_le_iff_one_le_mul₀ hpos_xy, ← div_eq_mul_inv, div_mul_eq_mul_div,
        one_le_div hpos_wz]
  rw [nonlocalInteraction_def]
  change (∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ p) ≤ _
  calc
    (∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ p)
      ≤ ∫⁻ y in B, ENNReal.ofReal (1 + ε) *
          ∫⁻ w in Φ '' A, (ENNReal.ofReal ‖Φ.symm w - y‖)⁻¹ ^ p :=
        lintegral_mono fun y ↦ setLIntegral_le_of_measure_le_image Φ hvol A _
    _ ≤ ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 + ε) *
          ∫⁻ z in Φ '' B, ∫⁻ w in Φ '' A,
            ENNReal.ofReal ((1 + ε) ^ p) * (ENNReal.ofReal ‖w - z‖)⁻¹ ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left ((setLIntegral_le_of_measure_le_image Φ hvol B _).trans
          (mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦ lintegral_mono fun w ↦ hker w z)
            zero_le)) zero_le
    _ = ENNReal.ofReal ((1 + ε) ^ ((Module.finrank ℝ E : ℝ) + s + 2)) *
          nonlocalInteraction s (Φ '' A) (Φ '' B) := by
        simp_rw [lintegral_const_mul' (ENNReal.ofReal ((1 + ε) ^ p)) _ ENNReal.ofReal_ne_top]
        rw [← nonlocalInteraction_def, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul h1ε.le, ← ENNReal.ofReal_mul (mul_nonneg h1ε.le h1ε.le)]
        congr 2
        calc
          (1 + ε) * (1 + ε) * (1 + ε) ^ p = (1 + ε) ^ (2 : ℝ) * (1 + ε) ^ p := by norm_num [sq]
          _ = (1 + ε) ^ ((Module.finrank ℝ E : ℝ) + s + 2) := by
              rw [← Real.rpow_add h1ε]; dsimp [p]; ring_nf

/-- Linear `(1 + K * ε)` distortion bound for `nonlocalInteraction` (`0 < ε < 1`, `0 < s`), with
`K > 0` depending only on `Module.finrank ℝ E` and `s` (`lem:fp-bilipschitz-perimeter`). -/
theorem nonlocalInteraction_le_of_lipschitz_measure_le {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (Φ : E ≃ᵐ E),
      LipschitzWith (Real.toNNReal (1 + ε)) Φ →
      (∀ A : Set E, MeasurableSet A → volume A ≤ ENNReal.ofReal (1 + ε) * volume (Φ '' A)) →
      ∀ A B : Set E, nonlocalInteraction s A B ≤
        ENNReal.ofReal (1 + K * ε) * nonlocalInteraction s (Φ '' A) (Φ '' B) := by
  let m : ℕ := Nat.ceil ((Module.finrank ℝ E : ℝ) + s + 2)
  refine ⟨(2 : ℝ) ^ m, by positivity, fun {ε} hε0 hε1 Φ hLip hvol A B ↦ ?_⟩
  refine (nonlocalInteraction_le_rpow_of_lipschitz_measure_le hs hε0.le Φ hLip hvol A B).trans ?_
  gcongr
  calc
    (1 + ε) ^ ((Module.finrank ℝ E : ℝ) + s + 2)
      ≤ (1 + ε) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
    _ = (1 + ε) ^ m := Real.rpow_natCast (1 + ε) m
    _ ≤ 1 + ((2 : ℝ) ^ m - 1) * ε := one_add_pow_le_linear hε0.le hε1.le m
    _ ≤ 1 + (2 : ℝ) ^ m * ε := by linarith

/-- Linear `(1 + K * ε)` distortion bound for `fractionalPerimeter` (`0 < ε < 1`, `0 < s`), with
`K > 0` depending only on `Module.finrank ℝ E` and `s` (`lem:fp-bilipschitz-perimeter`). -/
theorem fractionalPerimeter_le_of_lipschitz_measure_le {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (Φ : E ≃ᵐ E),
      LipschitzWith (Real.toNNReal (1 + ε)) Φ →
      (∀ A : Set E, MeasurableSet A → volume A ≤ ENNReal.ofReal (1 + ε) * volume (Φ '' A)) →
      ∀ F Ω : Set E, fractionalPerimeter s F Ω ≤
        ENNReal.ofReal (1 + K * ε) * fractionalPerimeter s (Φ '' F) (Φ '' Ω) := by
  obtain ⟨K, hK, hL⟩ := nonlocalInteraction_le_of_lipschitz_measure_le (E := E) hs
  refine ⟨K, hK, fun {ε} hε0 hε1 Φ hLip hvol F Ω ↦ ?_⟩
  have hbij : Function.Bijective Φ := Φ.bijective
  have him_c (S : Set E) : Φ '' Sᶜ = (Φ '' S)ᶜ := Set.image_compl_eq hbij
  have h1 := hL hε0 hε1 Φ hLip hvol (F ∩ Ω) Fᶜ
  have h2 := hL hε0 hε1 Φ hLip hvol (F \ Ω) (Fᶜ ∩ Ω)
  rw [image_inter hbij.injective, him_c] at h1
  rw [Set.image_sdiff hbij.injective, image_inter hbij.injective, him_c] at h2
  rw [fractionalPerimeter_def, fractionalPerimeter_def, mul_add]; exact add_le_add h1 h2

/-- Specialization of `fractionalPerimeter_le_of_lipschitz_measure_le` to volume-preserving
`(1 + ε)`-Lipschitz measurable equivalences (such as piecewise-Lipschitz shears). -/
theorem fractionalPerimeter_le_of_lipschitz_measurePreserving {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (Φ : E ≃ᵐ E),
      LipschitzWith (Real.toNNReal (1 + ε)) Φ → MeasurePreserving Φ volume volume →
      ∀ F Ω : Set E, fractionalPerimeter s F Ω ≤
        ENNReal.ofReal (1 + K * ε) * fractionalPerimeter s (Φ '' F) (Φ '' Ω) := by
  obtain ⟨K, hK, hPer⟩ := fractionalPerimeter_le_of_lipschitz_measure_le (E := E) hs
  refine ⟨K, hK, fun {ε} hε0 hε1 Φ hLip hpres F Ω ↦ hPer hε0 hε1 Φ hLip (fun A hA ↦ ?_) F Ω⟩
  have him_vol : volume (Φ '' A) = volume A := calc
    volume (Φ '' A) = (Measure.map Φ volume) (Φ '' A) := by rw [hpres.map_eq]
    _ = volume (Φ ⁻¹' (Φ '' A)) :=
        Measure.map_apply Φ.measurable (Φ.measurableEmbedding.measurableSet_image.mpr hA)
    _ = volume A := by rw [Set.preimage_image_eq A Φ.injective]
  rw [him_vol]; conv_lhs => rw [← one_mul (volume A)]
  exact mul_le_mul_of_nonneg_right (ENNReal.one_le_ofReal.mpr (by linarith)) zero_le

/-- Specialization of `fractionalPerimeter_le_of_lipschitz_measure_le` to everywhere Fréchet
differentiable measurable equivalences with `|(fderiv ℝ Φ x).det| ≥ (1 + ε)⁻¹`, via
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` (`lem:fp-bilipschitz-perimeter`). -/
theorem fractionalPerimeter_le_of_lipschitz_hasFDerivAt {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ (Φ : E ≃ᵐ E),
      LipschitzWith (Real.toNNReal (1 + ε)) Φ →
      (∀ x : E, HasFDerivAt Φ (fderiv ℝ Φ x) x) →
      (∀ x : E, (1 + ε)⁻¹ ≤ |(fderiv ℝ Φ x).det|) →
      ∀ F Ω : Set E, fractionalPerimeter s F Ω ≤
        ENNReal.ofReal (1 + K * ε) * fractionalPerimeter s (Φ '' F) (Φ '' Ω) := by
  obtain ⟨K, hK, hPer⟩ := fractionalPerimeter_le_of_lipschitz_measure_le (E := E) hs
  refine ⟨K, hK, fun {ε} hε0 hε1 Φ hLip hdiff hdet F Ω ↦
    hPer hε0 hε1 Φ hLip (fun A hA ↦ ?_) F Ω⟩
  have h1ε : 0 < 1 + ε := by linarith
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure E) hA (fun x _ ↦ (hdiff x).hasFDerivWithinAt) Φ.injective.injOn
    (fun _ : E ↦ (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one] at hjac
  have hlow : ENNReal.ofReal (1 + ε)⁻¹ * volume A ≤ volume (Φ '' A) := by
    rw [hjac, ← setLIntegral_const A (ENNReal.ofReal (1 + ε)⁻¹)]
    exact setLIntegral_mono' hA fun x _ ↦ ENNReal.ofReal_le_ofReal (hdet x)
  calc
    volume A = ENNReal.ofReal (1 + ε) * (ENNReal.ofReal (1 + ε)⁻¹ * volume A) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul h1ε.le, mul_inv_cancel₀ h1ε.ne',
        ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 + ε) * volume (Φ '' A) := by gcongr

/-! ### Nonlocal `L^p` Massari functional -/

/-- The nonlocal Massari functional `J_{s, H}(E₀, Ω) = Per_s(E₀, Ω).toReal + ∫ x in E₀ ∩ Ω, H x`
(`prop:fp-lp-massari`). -/
def lpMassariFunctional (s : ℝ) (Ω : Set E) (H : E → ℝ) (E₀ : Set E) : ℝ :=
  (fractionalPerimeter s E₀ Ω).toReal + ∫ x in E₀ ∩ Ω, H x

theorem lpMassariFunctional_def (s : ℝ) (Ω : Set E) (H : E → ℝ) (E₀ : Set E) :
    lpMassariFunctional s Ω H E₀ = (fractionalPerimeter s E₀ Ω).toReal + ∫ x in E₀ ∩ Ω, H x := rfl

@[simp]
theorem lpMassariFunctional_empty (s : ℝ) (Ω : Set E) (H : E → ℝ) :
    lpMassariFunctional s Ω H ∅ = 0 := by simp [lpMassariFunctional_def]

/-- Every finite-perimeter minimizer `E₀` of `lpMassariFunctional s (ball c 1) H` with
`H ∈ L^p(ball c 1)` and `(dim E) / s < p` (`0 < s < 1`, `[Nontrivial E]`) is
`(Λ, s - (dim E) / p)`-scale-almost minimal on `ball c 1` (`prop:fp-lp-massari`). -/
theorem isFractionalScaleAlmostMinimalOn_of_minimizer_lpMassariFunctional [Nontrivial E]
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : (Module.finrank ℝ E : ℝ) / s < p)
    {c : E} {H : E → ℝ} (hH : MemLp H (ENNReal.ofReal p) (volume.restrict (ball c 1)))
    {E₀ : Set E} (hE₀ : NullMeasurableSet E₀ volume)
    (hPer : fractionalPerimeter s E₀ (ball c 1) < ⊤)
    (hmin : ∀ F : Set E, NullMeasurableSet F volume → F \ ball c 1 = E₀ \ ball c 1 →
      fractionalPerimeter s F (ball c 1) < ⊤ →
        lpMassariFunctional s (ball c 1) H E₀ ≤ lpMassariFunctional s (ball c 1) H F) :
    IsFractionalScaleAlmostMinimalOn s
      ((volume.real (ball (0 : E) 1)) ^ (1 - 1 / p) *
        (eLpNorm H (ENNReal.ofReal p) (volume.restrict (ball c 1))).toReal)
      (s - (Module.finrank ℝ E : ℝ) / p) (ball c 1) E₀ := by
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp1 : 1 < p := ((one_lt_div hs0).mpr (hs1.trans_le hn1)).trans hp
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp1.le hp_pos.le)
  let μ₁ : Measure E := volume.restrict (ball c 1)
  have _inst : Fact (volume (ball c 1) < ⊤) := ⟨measure_ball_lt_top⟩
  let Λ : ℝ := (volume.real (ball (0 : E) 1)) ^ (1 - 1 / p) *
    (eLpNorm H (ENNReal.ofReal p) μ₁).toReal
  have hΛ_nn : 0 ≤ Λ := mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) ENNReal.toReal_nonneg
  have hint_B1 : IntegrableOn H (ball c 1) volume :=
    hH.integrable (ENNReal.one_le_ofReal.mpr hp1.le)
  refine ⟨hΛ_nn, hE₀, hPer, fun x₀ r hr hsub F hF hsym ↦ ?_⟩
  by_cases hPerF_top : fractionalPerimeter s F (ball c 1) = ⊤
  · rw [hPerF_top, _root_.top_add]; exact le_top
  have hPerF : fractionalPerimeter s F (ball c 1) < ⊤ := lt_top_iff_ne_top.mpr hPerF_top
  have hBr_B1 : ball x₀ r ⊆ ball c 1 := ball_subset_closedBall.trans hsub
  have hineq := hmin F hF (sdiff_eq_iff_symmDiff_subset.mpr (hsym.trans hBr_B1)) hPerF
  rw [lpMassariFunctional_def, lpMassariFunctional_def] at hineq
  set C_int : Set E := E₀ ∩ F ∩ ball c 1
  set A_neg : Set E := E₀ \ F
  set A_pos : Set E := F \ E₀
  have hAn_B1 : A_neg ⊆ ball c 1 := fun _ hx ↦ hBr_B1 (hsym (Or.inl hx))
  have hAp_B1 : A_pos ⊆ ball c 1 := fun _ hx ↦ hBr_B1 (hsym (Or.inr hx))
  have hEB1 : E₀ ∩ ball c 1 = C_int ∪ A_neg := by
    ext x; simp only [C_int, A_neg, mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxE, hxB⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨⟨hxE, _⟩, hxB⟩ ↦ ⟨hxE, hxB⟩) fun hx ↦ ⟨hx.1, hAn_B1 hx⟩⟩
    by_cases hxF : x ∈ F <;> [exact Or.inl ⟨⟨hxE, hxF⟩, hxB⟩; exact Or.inr ⟨hxE, hxF⟩]
  have hd_EB1 : Disjoint C_int A_neg := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1.2
  have hFB1 : F ∩ ball c 1 = C_int ∪ A_pos := by
    ext x; simp only [C_int, A_pos, mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxF, hxB⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨⟨_, hxF⟩, hxB⟩ ↦ ⟨hxF, hxB⟩) fun hx ↦ ⟨hx.1, hAp_B1 hx⟩⟩
    by_cases hxE : x ∈ E₀ <;> [exact Or.inl ⟨⟨hxE, hxF⟩, hxB⟩; exact Or.inr ⟨hxF, hxE⟩]
  have hd_FB1 : Disjoint C_int A_pos := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1.1
  have hint_E : ∫ x in E₀ ∩ ball c 1, H x = (∫ x in C_int, H x) + ∫ x in A_neg, H x := by
    rw [hEB1, setIntegral_union₀ hd_EB1.aedisjoint (hE₀.diff hF)
      (hint_B1.mono_set inter_subset_right) (hint_B1.mono_set hAn_B1)]
  have hint_F : ∫ x in F ∩ ball c 1, H x = (∫ x in C_int, H x) + ∫ x in A_pos, H x := by
    rw [hFB1, setIntegral_union₀ hd_FB1.aedisjoint (hF.diff hE₀)
      (hint_B1.mono_set inter_subset_right) (hint_B1.mono_set hAp_B1)]
  have hdiff_le : (∫ x in F ∩ ball c 1, H x) - (∫ x in E₀ ∩ ball c 1, H x) ≤
      ∫ x in ball x₀ r, ‖H x‖ := by
    have hdsym : Disjoint A_pos A_neg := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1
    have hu_sym : A_pos ∪ A_neg = E₀ ∆ F := union_comm A_pos A_neg
    calc
      (∫ x in F ∩ ball c 1, H x) - (∫ x in E₀ ∩ ball c 1, H x)
        = (∫ x in A_pos, H x) - (∫ x in A_neg, H x) := by rw [hint_E, hint_F]; ring
      _ ≤ ‖∫ x in A_pos, H x‖ + ‖∫ x in A_neg, H x‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          linarith [le_abs_self (∫ x in A_pos, H x), neg_le_abs (∫ x in A_neg, H x)]
      _ ≤ (∫ x in A_pos, ‖H x‖) + (∫ x in A_neg, ‖H x‖) :=
          add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
      _ = ∫ x in E₀ ∆ F, ‖H x‖ := by
          rw [← hu_sym, ← setIntegral_union₀ hdsym.aedisjoint (hE₀.diff hF)
            ((hint_B1.mono_set hAp_B1).norm) ((hint_B1.mono_set hAn_B1).norm)]
      _ ≤ ∫ x in ball x₀ r, ‖H x‖ :=
          setIntegral_mono_set ((hint_B1.mono_set hBr_B1).norm)
            (ae_of_all _ fun _ ↦ norm_nonneg _) (EventuallySubset.of_subset hsym)
  have hholder : ∫ x in ball x₀ r, ‖H x‖ ≤ Λ * r ^ (n - s + (s - n / p)) := by
    let μ_r : Measure E := volume.restrict (ball x₀ r)
    have hμ_le : μ_r ≤ μ₁ := Measure.restrict_mono hBr_B1 le_rfl
    have hH_asm : AEStronglyMeasurable H μ_r := hH.aestronglyMeasurable.mono_measure hμ_le
    have h_l1 : ENNReal.ofReal (∫ x in ball x₀ r, ‖H x‖) = eLpNorm H 1 μ_r := by
      rw [ofReal_integral_eq_lintegral_ofReal ((hint_B1.mono_set hBr_B1).norm)
          (ae_of_all _ fun _ ↦ norm_nonneg _), eLpNorm_one_eq_lintegral_eNorm hH_asm]
      exact lintegral_congr fun x ↦ ofReal_norm (H x)
    have h_cmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 1) (q := ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr hp1.le) hH_asm
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp_pos.le] at h_cmp
    have hμ_univ : μ_r Set.univ = ENNReal.ofReal (r ^ n * volume.real (ball (0 : E) 1)) := by
      rw [Measure.restrict_apply_univ, Measure.addHaar_ball_of_pos volume x₀ hr]
      conv_lhs => rhs; rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def]
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), Real.rpow_natCast]
    have hrpow_univ : (μ_r Set.univ) ^ (1 / 1 - 1 / p) =
        ENNReal.ofReal ((volume.real (ball (0 : E) 1)) ^ (1 - 1 / p) *
          r ^ (n - s + (s - n / p))) := by
      rw [div_one, hμ_univ, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hr.le _) measureReal_nonneg) h1p_nn]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) measureReal_nonneg, ← Real.rpow_mul hr.le,
        mul_comm]
      congr 1; ring_nf
    have h_enn : ENNReal.ofReal (∫ x in ball x₀ r, ‖H x‖) ≤
        ENNReal.ofReal (Λ * r ^ (n - s + (s - n / p))) := calc
      ENNReal.ofReal (∫ x in ball x₀ r, ‖H x‖)
        ≤ eLpNorm H (ENNReal.ofReal p) μ_r * (μ_r Set.univ) ^ (1 / 1 - 1 / p) := h_l1 ▸ h_cmp
      _ ≤ eLpNorm H (ENNReal.ofReal p) μ₁ * (μ_r Set.univ) ^ (1 / 1 - 1 / p) :=
          mul_le_mul_of_nonneg_right (eLpNorm_mono_measure H hμ_le) zero_le
      _ = ENNReal.ofReal (Λ * r ^ (n - s + (s - n / p))) := by
          dsimp [μ₁]
          rw [hrpow_univ, ← ENNReal.ofReal_toReal hH.eLpNorm_lt_top.ne,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          congr 1; dsimp [Λ, μ₁]; ring
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hΛ_nn (Real.rpow_nonneg hr.le _))).mp h_enn
  calc
    fractionalPerimeter s E₀ (ball c 1)
      = ENNReal.ofReal (fractionalPerimeter s E₀ (ball c 1)).toReal :=
          (ENNReal.ofReal_toReal hPer.ne).symm
    _ ≤ ENNReal.ofReal
          ((fractionalPerimeter s F (ball c 1)).toReal + Λ * r ^ (n - s + (s - n / p))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
    _ = fractionalPerimeter s F (ball c 1) +
          ENNReal.ofReal (Λ * r ^ (n - s + (s - n / p))) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
            (mul_nonneg hΛ_nn (Real.rpow_nonneg hr.le _)), ENNReal.ofReal_toReal hPerF.ne]

end MeasureTheory

end
