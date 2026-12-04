module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.MeasureTheory.Function.Coarea.Real
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Critical-Set Null Fibers, Unconditional Lipschitz Coarea, and Rectifiable Slicing

For `K`-Lipschitz `f : E → F` (`finrank ℝ F ≤ finrank ℝ E`) between finite-dimensional real inner
product spaces, almost every fiber of `MeasureTheory.nonSurjDerivSet f` is
`μHE[finrank ℝ E - finrank ℝ F]`-null via Federer's perturbation `G_ε(x, w) = f(x) + ε • w` on
`WithLp 2 (E × F)` and Eilenberg's coarea inequality. Combining critical-fiber vanishing with
Rademacher's theorem yields unconditional `ℝ≥0∞` and Banach-valued Bochner coarea formulas,
Federer's rectifiable slicing theorem, and radial spherical coarea and slicing.

## Main declarations

- `MeasureTheory.nonSurjDerivSet`, `MeasureTheory.measurableSet_nonSurjDerivSet`,
  `LipschitzWith.ae_euclideanHausdorffMeasure_nonSurjDerivSet_inter_preimage_eq_zero`,
  `LipschitzOnWith.ae_euclideanHausdorffMeasure_nonSurjDerivSet_inter_preimage_eq_zero`.
- `LipschitzWith.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber`,
  `LipschitzWith.lintegral_normDet_adjoint_fderiv_eq_lintegral_euclideanHausdorffMeasure_fiber`,
  `LipschitzWith.integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber`.
- `TauCeti.CountablyRectifiable.ae_fiber_countablyRectifiable`,
  `TauCeti.CountablyRectifiable.ae_fiber_euclideanHausdorffMeasure_lt_top`.
- `MeasureTheory.setLIntegral_eq_setLIntegral_Ioi_sphere`,
  `TauCeti.CountablyRectifiable.ae_Ioi_edist_eq_countablyRectifiable`,
  `TauCeti.CountablyRectifiable.ae_Ioi_inter_sphere_countablyRectifiable`.
-/

@[expose] public section

open MeasureTheory Measure Set Filter Metric Module
open scoped NNReal ENNReal Topology Pointwise

/-! ### Part 1: Critical-set / non-surjective derivative locus and null fibers -/

namespace MeasureTheory

section Defs
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The locus where `f : E → F` is Fréchet differentiable over `ℝ` and `fderiv ℝ f x` is not
surjective. -/
def nonSurjDerivSet (f : E → F) : Set E :=
  {x | DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x)}

/-- Unfolding definition of `MeasureTheory.nonSurjDerivSet`. -/
theorem nonSurjDerivSet_def (f : E → F) : nonSurjDerivSet f =
    {x | DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x)} := rfl

/-- Membership characterization of `MeasureTheory.nonSurjDerivSet`. -/
@[simp, grind =] theorem mem_nonSurjDerivSet {f : E → F} {x : E} : x ∈ nonSurjDerivSet f ↔
    DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x) := Iff.rfl

/-- On a subsingleton target `F`, every linear map is surjective, so `nonSurjDerivSet f = ∅`. -/
@[simp] theorem nonSurjDerivSet_eq_empty_of_subsingleton [Subsingleton F] (f : E → F) :
    nonSurjDerivSet f = ∅ := by
  ext x; simp only [mem_nonSurjDerivSet, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun _ y ↦ ⟨0, Subsingleton.elim _ _⟩
end Defs

section Measurability
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma measurable_normDet_adjoint_fderiv (f : E → F) :
    Measurable fun x : E ↦ (fderiv ℝ f x).adjoint.normDet :=
  (_root_.ContinuousLinearMap.continuous_normDet.comp
    ContinuousLinearMap.adjoint.continuous).measurable.comp (measurable_fderiv ℝ f)

private lemma measurableSet_surjDerivSet (f : E → F) :
    MeasurableSet {x : E | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)} := by
  have heq : {x : E | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)} =
      {x : E | DifferentiableAt ℝ f x} ∩
        (fun x : E ↦ (fderiv ℝ f x).adjoint.normDet) ⁻¹' Ioi (0 : ℝ) := by
    ext x; rw [mem_ofPred_eq, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi,
      ← ContinuousLinearMap.coe_coe, ← LinearMap.normDet_adjoint_pos_iff,
      ContinuousLinearMap.adjoint_toLinearMap]
  rw [heq]; exact (measurableSet_of_differentiableAt ℝ f).inter
    (measurableSet_Ioi.preimage (measurable_normDet_adjoint_fderiv f))

/-- On finite-dimensional real inner product spaces, `nonSurjDerivSet f` is Borel measurable. -/
theorem measurableSet_nonSurjDerivSet (f : E → F) : MeasurableSet (nonSurjDerivSet f) := by
  have heq : nonSurjDerivSet f = {x : E | DifferentiableAt ℝ f x} \
      {x : E | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)} := by
    ext x; simp [mem_nonSurjDerivSet]; tauto
  rw [heq]; exact (measurableSet_of_differentiableAt ℝ f).diff (measurableSet_surjDerivSet f)
end Measurability

section Witnesses
/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the constant zero map into
`ℝ` contains `0` in `nonSurjDerivSet`. -/
theorem exists_mem_nonSurjDerivSet_euclideanSpace_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith 0 f ∧ x ∈ nonSurjDerivSet f := by
  refine ⟨fun _ ↦ 0, 0, LipschitzWith.const 0, differentiableAt_const 0, fun hsurj ↦ ?_⟩
  obtain ⟨v, hv⟩ := hsurj 1; rw [fderiv_const_apply (0 : ℝ)] at hv; exact zero_ne_one hv

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the first-coordinate
orthogonal projection onto `ℝ` is `1`-Lipschitz with surjective derivative at `0`. -/
theorem exists_notMem_nonSurjDerivSet_euclideanSpace_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith 1 f ∧ DifferentiableAt ℝ f x ∧ x ∉ nonSurjDerivSet f := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hp_lip : LipschitzWith 1 p := LipschitzWith.of_edist_le fun x y ↦ by
    simpa [p, Function.comp_def] using
      ((LipschitzWith.eval (0 : Fin 2)).comp (PiLp.lipschitzWith_ofLp 2 fun _ ↦ ℝ)) x y
  refine ⟨p, 0, hp_lip, p.differentiableAt, fun hmem ↦ hmem.2 fun r ↦ ?_⟩
  exact ⟨EuclideanSpace.single 0 r, by rw [p.fderiv]; simp [p]⟩
end Witnesses

end MeasureTheory

section CriticalNullFibersHelpers
private lemma isometry_prodRight_toLp {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (w : V) : Isometry (fun x : U ↦ WithLp.toLp 2 (x, w)) :=
  Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, w) - WithLp.toLp 2 (x₂, w))
    rw [show (WithLp.toLp 2 (x₁, w) - WithLp.toLp 2 (x₂, w)).fst = x₁ - x₂ from rfl,
      show (WithLp.toLp 2 (x₁, w) - WithLp.toLp 2 (x₂, w)).snd = 0 from sub_self w] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using hsq)

private lemma restrict_inter_preimage_eq_of_sdiff_null {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} {f : E → F} {s t : Set E} (ht_sub : t ⊆ s)
    {y : F} (hy : μHE[d] ((s \ t) ∩ f ⁻¹' {y}) = 0) :
    μHE[d].restrict (s ∩ f ⁻¹' {y}) = μHE[d].restrict (t ∩ f ⁻¹' {y}) :=
  Measure.restrict_congr_set <| ae_eq_set.2
    ⟨measure_mono_null (t := (s \ t) ∩ f ⁻¹' {y})
      (fun _ hx ↦ ⟨⟨hx.1.1, fun hxt ↦ hx.2 ⟨hxt, hx.1.2⟩⟩, hx.1.2⟩) hy,
     measure_mono_null (t := ∅) (fun _ hx ↦ hx.2 ⟨ht_sub hx.1.1, hx.1.2⟩) measure_empty⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma normDet_adjoint_eq_zero_of_not_surjective {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {L : U →L[ℝ] V}
    (hL : ¬ Function.Surjective L) : L.adjoint.normDet = 0 := by
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  exact le_antisymm (not_lt.1 (mt LinearMap.normDet_adjoint_pos_iff.1 hL))
    (LinearMap.normDet_nonneg _)

private lemma normDet_adjoint_lift_le {L : E →L[ℝ] F} {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    ((L.comp (WithLp.fstL 2 ℝ E F) + ε • WithLp.sndL 2 ℝ E F).adjoint).normDet ≤
      (‖L‖ + 1) ^ finrank ℝ F := by
  let A : WithLp 2 (E × F) →L[ℝ] F := L.comp (WithLp.fstL 2 ℝ E F) + ε • WithLp.sndL 2 ℝ E F
  have hpow : A.adjoint.normDet ≤ ‖A.adjoint‖ ^ finrank ℝ F := by
    rw [LinearMap.normDet_eq_prod_singularValues]
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ ‖A.adjoint‖)
      (fun i _ ↦ A.adjoint.toLinearMap.singularValues_nonneg i)
      fun i _ ↦ LinearMap.singularValues_le_of_norm_apply_le (A := A.adjoint.toLinearMap)
        (norm_nonneg A.adjoint) A.adjoint.le_opNorm i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_range]
  refine hpow.trans (pow_le_pow_left₀ (norm_nonneg A.adjoint) ?_ (finrank ℝ F))
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun p ↦ ?_
  have hε_abs : |ε| ≤ 1 := by rw [abs_of_nonneg hε.1]; exact hε.2
  calc ‖(L.comp (WithLp.fstL 2 ℝ E F) + ε • WithLp.sndL 2 ℝ E F) p‖
      ≤ ‖L p.fst‖ + ‖ε • p.snd‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖p.fst‖ + |ε| * ‖p.snd‖ := by
        gcongr; exacts [L.le_opNorm p.fst, by rw [norm_smul, Real.norm_eq_abs]]
    _ ≤ ‖L‖ * ‖p‖ + 1 * ‖p‖ := by gcongr; exacts [p.norm_fst_le, p.norm_snd_le]
    _ = (‖L‖ + 1) * ‖p‖ := by ring

private lemma volume_diff_fderiv_ne_eq_zero [MeasurableSpace E] [BorelSpace E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set E} {f g : E → V}
    (hfg : EqOn f g s) : volume {x ∈ s | DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
      fderiv ℝ f x ≠ fderiv ℝ g x} = 0 := by
  have hd1 := ae_iff.1 (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure E) s)
  set D := {a : E | ¬ Tendsto (fun r ↦ volume (s ∩ closedBall a r) / volume (closedBall a r))
      (𝓝[>] 0) (𝓝 1)}
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 ((le_restrict_apply s D).trans_eq hd1))
  rintro x ⟨hxs, hdf, hdg, hne⟩; refine ⟨fun hx ↦ hne ?_, hxs⟩
  rw [← sub_eq_zero]; set L := fderiv ℝ f x - fderiv ℝ g x
  have hsub_d := (HasFDerivAt.sub hdf.hasFDerivAt hdg.hasFDerivAt).hasFDerivWithinAt (s := s)
  ext z; rw [zero_apply, ← norm_le_zero_iff]
  suffices H : ∀ ε > 0, ‖L z‖ ≤ ε * (‖z‖ + ε) + ‖L‖ * ε by
    have hlim : Tendsto (fun ε : ℝ ↦ ε * (‖z‖ + ε) + ‖L‖ * ε) (𝓝[>] 0)
        (𝓝 (0 * (‖z‖ + 0) + ‖L‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)
  intro ε hε; obtain ⟨ρ, hρ_pos, hρ⟩ := mem_nhdsWithin_iff.1 (hsub_d.isLittleO.def hε)
  have B₁ := eventually_nonempty_inter_smul_of_density_one volume s x hx _
    measurableSet_closedBall (measure_closedBall_pos volume z hε).ne'
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := nhdsWithin_le_nhds
    <| eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x hρ_pos)
  obtain ⟨r, ⟨y, hys, hy⟩, hrρ, hr_pos⟩ := (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  obtain ⟨a, haz, rfl⟩ : ∃ a ∈ closedBall z ε, y = x + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, haz, ha⟩; exact ⟨a, haz, by simp only [ha, add_neg_cancel_left]⟩
  have h1 := hρ ⟨hrρ hy, hys⟩
  simp only [mem_ofPred_eq, show (f - g) (x + r • a) - (f - g) x = 0 by
      simp [Pi.sub_apply, hfg hys, hfg hxs], zero_sub, norm_neg, add_sub_cancel_left, map_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_pos.le] at h1
  have ha_norm : ‖a‖ ≤ ‖z‖ + ε := (show a = z + (a - z) by abel) ▸
    (norm_add_le _ _).trans (add_le_add_right (mem_closedBall_iff_norm.1 haz) _)
  have hLa : r * ‖L a‖ ≤ r * (ε * (‖z‖ + ε)) :=
    h1.trans ((by ring : ε * (r * ‖a‖) = r * ε * ‖a‖).le.trans
      ((mul_le_mul_of_nonneg_left ha_norm (by positivity)).trans_eq (mul_assoc _ _ _)))
  calc ‖L z‖ = ‖L a + L (z - a)‖ := by rw [← map_add, add_sub_cancel]
    _ ≤ ‖L a‖ + ‖L (z - a)‖ := norm_add_le _ _
    _ ≤ ε * (‖z‖ + ε) + ‖L‖ * ‖z - a‖ :=
        add_le_add ((mul_le_mul_iff_right₀ hr_pos).1 hLa) (L.le_opNorm _)
    _ ≤ ε * (‖z‖ + ε) + ‖L‖ * ε := by gcongr; exact mem_closedBall_iff_norm'.1 haz

private lemma ae_null_fibers_of_volume_zero [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {K : ℝ≥0} {f : E → F} {A : Set E}
    (hf : LipschitzOnWith K f A) (hdim : finrank ℝ F ≤ finrank ℝ E) (hA : volume A = 0) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ f ⁻¹' {y}) = 0 := by
  have hnull : μHE[finrank ℝ F + (finrank ℝ E - finrank ℝ F)] A = 0 := by
    rw [Nat.add_sub_of_le hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]; exact hA
  exact _root_.LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero volume hf hnull

private lemma critical_sigmaCompact_integral_eq_zero [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E) {N : ℕ} {C₀ : Set E}
    (hC₀_sub : C₀ ⊆ nonSurjDerivSet f ∩ closedBall (0 : E) N)
    (hC₀_sigma : IsSigmaCompact C₀) :
    ∫⁻ z : F, μH[(finrank ℝ E - finrank ℝ F : ℕ)] (C₀ ∩ f ⁻¹' {z}) = 0 := by
  set d := finrank ℝ E - finrank ℝ F; set n := finrank ℝ E
  have hφ_meas := hC₀_sigma.measurable_hausdorffMeasure_inter_preimage
    hf.continuous.continuousOn (d : ℝ)
  have hC₀_meas : MeasurableSet C₀ := by
    rcases hC₀_sigma with ⟨Kc, hKc, rfl⟩
    exact MeasurableSet.iUnion fun i ↦ (hKc i).isClosed.measurableSet
  let U : Set F := ball 0 1; let S : Set (WithLp 2 (E × F)) := WithLp.ofLp ⁻¹' (C₀ ×ˢ U)
  have hS_meas : MeasurableSet S :=
    (hC₀_meas.prod measurableSet_ball).preimage (WithLp.prod_continuous_ofLp 2 E F).measurable
  have hS_vol : volume S < ∞ := by
    rw [(WithLp.volume_preserving_ofLp E F).measure_preimage
      (hC₀_meas.prod measurableSet_ball).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top ((measure_mono (hC₀_sub.trans inter_subset_right)).trans_lt
      (isCompact_closedBall (0 : E) N).measure_lt_top) measure_ball_lt_top
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1); have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_mem (k : ℕ) : ε k ∈ Icc (0 : ℝ) 1 :=
    ⟨(hε_pos k).le, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  let G (k : ℕ) (p : WithLp 2 (E × F)) : F := f (WithLp.ofLp p).1 + ε k • (WithLp.ofLp p).2
  have hG_fd (k : ℕ) (p : WithLp 2 (E × F)) (hp : p ∈ S) :
      HasFDerivAt (G k) ((fderiv ℝ f (WithLp.ofLp p).1).comp (WithLp.fstL 2 ℝ E F) +
        ε k • WithLp.sndL 2 ℝ E F) p :=
    (((hC₀_sub hp.1).1.1).hasFDerivAt.comp p (WithLp.fstL 2 ℝ E F).hasFDerivAt).add
      ((WithLp.sndL 2 ℝ E F).hasFDerivAt.const_smul (ε k))
  have hG_surj (k : ℕ) (p : WithLp 2 (E × F)) (hp : p ∈ S) :
      Function.Surjective (fderiv ℝ (G k) p) := (hG_fd k p hp).fderiv ▸ fun y ↦
    ⟨WithLp.toLp 2 (0, (ε k)⁻¹ • y), by simp [smul_smul, mul_inv_cancel₀ (hε_pos k).ne']⟩
  have hrank : finrank ℝ (WithLp 2 (E × F)) - finrank ℝ F = n := by
    rw [(WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq, finrank_prod]; omega
  set c_n := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n
  have hc_n0 : c_n ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero n
  have hc_ntop : c_n ≠ ∞ := EuclideanSpace.volume_ball_div_two_pow_ne_top n
  have hpi2_lip : LipschitzWith 1 (WithLp.sndL 2 ℝ E F) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by simpa using WithLp.dist_snd_le p q
  have hbound_k (k : ℕ) : volume U * ∫⁻ z : F, μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {z}) ≤
      volume U * c_n⁻¹ * ∫⁻ p in S, ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet := by
    have heil (y : F) : ∫⁻ w in U, μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {y - ε k • w}) ≤
        volume U * μH[(n : ℝ)] (S ∩ G k ⁻¹' {y}) := by
      have h1 := _root_.LipschitzOnWith.lintegral_hausdorffMeasure_inter_preimage_le
        (t := (d : ℝ)) volume (hpi2_lip.lipschitzOnWith (s := S ∩ G k ⁻¹' {y}))
      rw [ENNReal.coe_one, one_pow, mul_one,
        show (finrank ℝ F : ℝ) + d = n from mod_cast Nat.add_sub_of_le hdim] at h1
      refine le_trans (setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_)
        ((setLIntegral_le_lintegral U _).trans h1)
      have heq : (S ∩ G k ⁻¹' {y}) ∩ WithLp.sndL 2 ℝ E F ⁻¹' {w} =
          (fun x : E ↦ WithLp.toLp 2 (x, w)) '' (C₀ ∩ f ⁻¹' {y - ε k • w}) := by
        ext p; constructor
        · rintro ⟨⟨⟨hpC, _⟩, hpy⟩, hpw⟩; have hpw' : (WithLp.ofLp p).2 = w := hpw
          refine ⟨(WithLp.ofLp p).1, ⟨hpC, ?_⟩,
            WithLp.ofLp_injective 2 (Prod.ext rfl hpw'.symm)⟩
          simp only [G, mem_preimage, mem_singleton_iff] at hpy ⊢
          exact eq_sub_of_add_eq (hpw' ▸ hpy)
        · rintro ⟨x, ⟨hxC, hxf⟩, rfl⟩; simp only [mem_preimage, mem_singleton_iff] at hxf
          exact ⟨⟨⟨hxC, hw⟩, by simp [G, hxf]⟩, rfl⟩
      rw [heq, (isometry_prodRight_toLp w).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
    have hjoint : Measurable (Function.uncurry fun w y : F ↦
        μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {y - ε k • w})) :=
      hφ_meas.comp (measurable_snd.sub (measurable_fst.const_smul (ε k)))
    calc volume U * ∫⁻ z : F, μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {z})
        = ∫⁻ w in U, ∫⁻ y : F, μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {y - ε k • w}) := by
          simp_rw [lintegral_sub_right_eq_self (fun z ↦ μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {z})),
            setLIntegral_const, mul_comm]
      _ = ∫⁻ y : F, ∫⁻ w in U, μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {y - ε k • w}) :=
          lintegral_lintegral_swap hjoint.aemeasurable
      _ ≤ ∫⁻ y : F, volume U * μH[(n : ℝ)] (S ∩ G k ⁻¹' {y}) := lintegral_mono heil
      _ = volume U * c_n⁻¹ * ∫⁻ y : F, μHE[n] (S ∩ G k ⁻¹' {y}) := by
          have hrel (y : F) : μH[(n : ℝ)] (S ∩ G k ⁻¹' {y}) =
              c_n⁻¹ * μHE[n] (S ∩ G k ⁻¹' {y}) := by
            rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, _root_.smul_apply,
              smul_eq_mul, ENNReal.inv_mul_cancel_left hc_n0 hc_ntop]
          simp_rw [hrel, ← mul_assoc]; exact lintegral_const_mul' (volume U * c_n⁻¹) _
            (ENNReal.mul_ne_top measure_ball_lt_top.ne (ENNReal.inv_ne_top.2 hc_n0))
      _ = volume U * c_n⁻¹ *
            ∫⁻ p in S, ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet := by
          congr 1; have h :=
            lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
              hS_meas.nullMeasurableSet (fun p hp ↦ (hG_fd k p hp).differentiableAt) (hG_surj k)
          rwa [hrank] at h
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      ∫⁻ p in S, ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet) atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict S)
      (F := fun k p ↦ ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet) (f := 0)
      (bound := fun _ ↦ ENNReal.ofReal (((K : ℝ) + 1) ^ finrank ℝ F))
      (fun k ↦ (ENNReal.measurable_ofReal.comp
        (MeasureTheory.measurable_normDet_adjoint_fderiv (G k))).aemeasurable)
      (fun k ↦ (ae_restrict_mem hS_meas).mono fun p hp ↦ ?_)
      (by rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_vol.ne)
      ((ae_restrict_mem hS_meas).mono fun p hp ↦ ?_)
    · simpa using hdom
    · change ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet ≤ _; rw [(hG_fd k p hp).fderiv]
      exact ENNReal.ofReal_le_ofReal ((normDet_adjoint_lift_le (hε_mem k)).trans
        (pow_le_pow_left₀ (by positivity)
          (by linarith [norm_fderiv_le_of_lipschitz ℝ (x₀ := (WithLp.ofLp p).1) hf]) _))
    · change Tendsto (fun k ↦ ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet) atTop (𝓝 0)
      have hc : Continuous fun t : ℝ ↦
          ENNReal.ofReal (((fderiv ℝ f (WithLp.ofLp p).1).comp (WithLp.fstL 2 ℝ E F) +
            t • WithLp.sndL 2 ℝ E F).adjoint).normDet :=
        ENNReal.continuous_ofReal.comp <|
          (_root_.ContinuousLinearMap.continuous_normDet.comp
            ContinuousLinearMap.adjoint.continuous).comp
            (continuous_const.add (continuous_id.smul continuous_const))
      have h0 :
          (((fderiv ℝ f (WithLp.ofLp p).1).comp (WithLp.fstL 2 ℝ E F)).adjoint).normDet = 0 :=
        normDet_adjoint_eq_zero_of_not_surjective fun hs ↦
          (hC₀_sub hp.1).1.2 fun y ↦ let ⟨q, hq⟩ := hs y; ⟨WithLp.fstL 2 ℝ E F q, hq⟩
      have ht := (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simp only [Function.comp_def, zero_smul, add_zero, h0, ENNReal.ofReal_zero] at ht
      exact ht.congr fun k ↦ by rw [(hG_fd k p hp).fderiv]
  have hlim_full : Tendsto (fun k : ℕ ↦
      volume U * c_n⁻¹ * ∫⁻ p in S, ENNReal.ofReal (fderiv ℝ (G k) p).adjoint.normDet)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim_rhs
      (Or.inr (ENNReal.mul_ne_top measure_ball_lt_top.ne (ENNReal.inv_ne_top.2 hc_n0)))
  have hprod0 : volume U * ∫⁻ z : F, μH[(d : ℝ)] (C₀ ∩ f ⁻¹' {z}) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto hlim_full (Eventually.of_forall hbound_k))
  exact (mul_eq_zero.1 hprod0).resolve_left (measure_ball_pos volume (0 : F) one_pos).ne'
end CriticalNullFibersHelpers

namespace LipschitzWith
section CriticalAndLIntegral
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Null fibers of the non-surjective derivative locus.** For `K`-Lipschitz `f : E → F`
with `finrank ℝ F ≤ finrank ℝ E`, Lebesgue-almost every fiber of `nonSurjDerivSet f` is
`μHE[finrank ℝ E - finrank ℝ F]`-null. -/
theorem ae_euclideanHausdorffMeasure_nonSurjDerivSet_inter_preimage_eq_zero
    {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (nonSurjDerivSet f ∩ f ⁻¹' {y}) = 0 := by
  suffices hball : ∀ N : ℕ, ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ((nonSurjDerivSet f ∩ closedBall 0 N) ∩ f ⁻¹' {y}) = 0 by
    filter_upwards [ae_all_iff.2 hball] with y hy
    refine measure_mono_null
      (t := ⋃ N : ℕ, (nonSurjDerivSet f ∩ closedBall 0 N) ∩ f ⁻¹' {y})
      (fun x hx ↦ ?_) (measure_iUnion_null hy)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖; refine mem_iUnion.2 ⟨N, ⟨hx.1, ?_⟩, hx.2⟩
    simpa [mem_closedBall, dist_zero_right] using hN
  intro N; set C := nonSurjDerivSet f ∩ closedBall (0 : E) N
  have hC_meas : MeasurableSet C := (measurableSet_nonSurjDerivSet f).inter measurableSet_closedBall
  obtain ⟨C₀, hC₀_sub, hC₀_sigma, hC₀_ae⟩ :=
    (hC_meas.nullMeasurableSet (μ := volume)).exists_isSigmaCompact_subset_ae_eq
  have hdiff_fib := ae_null_fibers_of_volume_zero (f := f) (A := C \ C₀)
    hf.lipschitzOnWith hdim (ae_eq_set.1 hC₀_ae).2
  have hφ_meas := hC₀_sigma.measurable_hausdorffMeasure_inter_preimage
    hf.continuous.continuousOn (finrank ℝ E - finrank ℝ F : ℕ)
  filter_upwards [hdiff_fib, (lintegral_eq_zero_iff hφ_meas).1
    (critical_sigmaCompact_integral_eq_zero hf hdim hC₀_sub hC₀_sigma)] with y hy_diff hy0
  refine measure_mono_null (t := (C₀ ∩ f ⁻¹' {y}) ∪ ((C \ C₀) ∩ f ⁻¹' {y})) (fun x hx ↦ ?_)
    (measure_union_null (Measure.euclideanHausdorffMeasure_eq_zero_iff.2 hy0) hy_diff)
  by_cases hx0 : x ∈ C₀
  · exact Or.inl ⟨hx0, hx.2⟩
  · exact Or.inr ⟨⟨hx.1, hx0⟩, hx.2⟩

private lemma ae_null_nonRegFibers {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f)
    (hdim : finrank ℝ F ≤ finrank ℝ E) (s : Set E) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F]
      ((s \ {x | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)}) ∩
        f ⁻¹' {y}) = 0 := by
  have hnd := ae_null_fibers_of_volume_zero (A := {x : E | ¬ DifferentiableAt ℝ f x})
    hf.lipschitzOnWith hdim (ae_iff.mp (hf.ae_differentiableAt (μ := volume)))
  filter_upwards [hf.ae_euclideanHausdorffMeasure_nonSurjDerivSet_inter_preimage_eq_zero hdim,
    hnd] with y hcrit hnd_y
  refine measure_mono_null
    (t := (nonSurjDerivSet f ∩ f ⁻¹' {y}) ∪
      ({x : E | ¬ DifferentiableAt ℝ f x} ∩ f ⁻¹' {y}))
    (fun x ⟨⟨_, hxR⟩, hxf⟩ ↦ ?_) (measure_union_null hcrit hnd_y)
  by_cases hd : DifferentiableAt ℝ f x
  · exact Or.inl ⟨⟨hd, fun hsj ↦ hxR ⟨hd, hsj⟩⟩, hxf⟩
  · exact Or.inr ⟨hd, hxf⟩

/-- **Unconditional weighted coarea formula for Lipschitz maps.** For `K`-Lipschitz `f : E → F`
(`finrank ℝ F ≤ finrank ℝ E`), Lebesgue null-measurable `s ⊆ E`, and Borel measurable
`g : E → ℝ≥0∞`, integrating `(fderiv ℝ f x).adjoint.normDet` times `g x` over `s` equals
the iterated fiber integral over `F` against `μHE[finrank ℝ E - finrank ℝ F]`. -/
theorem lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E)
    {s : Set E} (hs : NullMeasurableSet s volume) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * g x =
      ∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  set d := finrank ℝ E - finrank ℝ F
  set R : Set E := {x | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)}
  have hR_meas : MeasurableSet R := MeasureTheory.measurableSet_surjDerivSet f
  have hlhs : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * g x =
      ∫⁻ x in s ∩ R, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet * g x := by
    rw [inter_comm s R, ← Measure.restrict_restrict hR_meas, ← lintegral_indicator hR_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume))] with x hdx
    by_cases hxR : x ∈ R
    · rw [indicator_of_mem hxR]
    · simp [indicator_of_notMem hxR,
        normDet_adjoint_eq_zero_of_not_surjective fun hsj ↦ hxR ⟨hdx, hsj⟩]
  have hrhs : (∫⁻ y : F, ∫⁻ x in s ∩ f ⁻¹' {y}, g x ∂μHE[d]) =
      ∫⁻ y : F, ∫⁻ x in (s ∩ R) ∩ f ⁻¹' {y}, g x ∂μHE[d] :=
    lintegral_congr_ae ((hf.ae_null_nonRegFibers hdim s).mono fun y hy ↦ by
      dsimp only; rw [restrict_inter_preimage_eq_of_sdiff_null inter_subset_left
        (by simpa [inter_sdiff_self] using hy)])
  rw [hlhs, hrhs]
  exact MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (hs.inter hR_meas.nullMeasurableSet) (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2) hg

/-- **Unweighted Lipschitz coarea formula.** Integrating `(fderiv ℝ f x).adjoint.normDet` over
any Lebesgue null-measurable set `s ⊆ E` equals the integral over `F` of
`μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y})`. -/
theorem lintegral_normDet_adjoint_fderiv_eq_lintegral_euclideanHausdorffMeasure_fiber
    {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E)
    {s : Set E} (hs : NullMeasurableSet s volume) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet =
      ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ f ⁻¹' {y}) := by
  simpa using hf.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hdim hs (g := 1) measurable_one
end CriticalAndLIntegral
end LipschitzWith

namespace LipschitzOnWith
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Subset-localized critical-fiber vanishing: if `f : E → F` is `K`-Lipschitz on `s ⊆ E` and
`finrank ℝ F ≤ finrank ℝ E`, then `s ∩ nonSurjDerivSet f ∩ f ⁻¹' {y}` is
`μHE[finrank ℝ E - finrank ℝ F]`-null for Lebesgue-almost every `y : F`. -/
theorem ae_euclideanHausdorffMeasure_nonSurjDerivSet_inter_preimage_eq_zero
    {K : ℝ≥0} {f : E → F} {s : Set E} (hf : LipschitzOnWith K f s)
    (hdim : finrank ℝ F ≤ finrank ℝ E) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ nonSurjDerivSet f ∩ f ⁻¹' {y}) = 0 := by
  obtain ⟨g, hg_lip, hfg⟩ := hf.extend_finite_dimension
  have hg_crit := hg_lip.ae_euclideanHausdorffMeasure_nonSurjDerivSet_inter_preimage_eq_zero hdim
  have hg_nd := ae_null_fibers_of_volume_zero (A := {x : E | ¬ DifferentiableAt ℝ g x})
    hg_lip.lipschitzOnWith hdim (ae_iff.mp (hg_lip.ae_differentiableAt (μ := volume)))
  set B := {x ∈ s | DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧ fderiv ℝ f x ≠ fderiv ℝ g x}
  have hB_fib := ae_null_fibers_of_volume_zero (A := B) (hf.mono fun _ hx ↦ hx.1) hdim
    (volume_diff_fderiv_ne_eq_zero hfg)
  filter_upwards [hg_crit, hg_nd, hB_fib] with y hy_crit hy_nd hy_B
  refine measure_mono_null (t := (nonSurjDerivSet g ∩ g ⁻¹' {y}) ∪
      ({x : E | ¬ DifferentiableAt ℝ g x} ∩ g ⁻¹' {y}) ∪ (B ∩ f ⁻¹' {y}))
    (fun x ⟨⟨hxs, hdf, hns⟩, hxf⟩ ↦ ?_)
    (measure_union_null (measure_union_null hy_crit hy_nd) hy_B)
  have hxg : x ∈ g ⁻¹' {y} := by simpa [hfg hxs] using hxf
  by_cases hdg : DifferentiableAt ℝ g x
  · by_cases heq : fderiv ℝ f x = fderiv ℝ g x
    · exact Or.inl (Or.inl ⟨⟨hdg, heq ▸ hns⟩, hxg⟩)
    · exact Or.inr ⟨⟨hxs, hdf, hdg, heq⟩, hxf⟩
  · exact Or.inl (Or.inr ⟨hdg, hxg⟩)
end LipschitzOnWith

/-! ### Part 2: Banach-valued Bochner coarea formula for Lipschitz maps -/

namespace LipschitzWith
section BochnerCoarea
variable {E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {K : ℝ≥0} {f : E → F} {s : Set E} {h : E → V}

private lemma bochner_coarea_nnreal (hf : LipschitzWith K f)
    (hdim : finrank ℝ F ≤ finrank ℝ E) {t : Set E} (ht : MeasurableSet t) {u : E → ℝ≥0}
    (hu : Measurable u)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet * (u x : ℝ)) t volume) :
    (∀ᵐ y : F, IntegrableOn (fun x ↦ (u x : ℝ)) (t ∩ f ⁻¹' {y})
        μHE[finrank ℝ E - finrank ℝ F]) ∧
      Integrable (fun y : F ↦
        ∫ x in t ∩ f ⁻¹' {y}, (u x : ℝ) ∂μHE[finrank ℝ E - finrank ℝ F]) volume ∧
      ∫ x in t, (fderiv ℝ f x).adjoint.normDet * (u x : ℝ) =
        ∫ y : F,
          ∫ x in t ∩ f ⁻¹' {y}, (u x : ℝ) ∂μHE[finrank ℝ E - finrank ℝ F] := by
  set d := finrank ℝ E - finrank ℝ F
  set R : Set E := {x | DifferentiableAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)}
  have hR_meas : MeasurableSet R := MeasureTheory.measurableSet_surjDerivSet f
  have htR := ht.nullMeasurableSet.inter (hR_meas.nullMeasurableSet (μ := volume))
  have hd_tR : ∀ x ∈ t ∩ R, DifferentiableAt ℝ f x := fun _ hx ↦ hx.2.1
  have hs_tR : ∀ x ∈ t ∩ R, Function.Surjective (fderiv ℝ f x) := fun _ hx ↦ hx.2.2
  have hint_tR := hint.mono_set (inter_subset_left (t := R))
  have hfib_tR := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
    htR hd_tR hs_tR hu hint_tR
  have houter_tR := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    htR hd_tR hs_tR hu hint_tR
  have h_eq_tR := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
    htR hd_tR hs_tR hu hint_tR
  have hrest_ae : ∀ᵐ y : F,
      μHE[d].restrict (t ∩ f ⁻¹' {y}) = μHE[d].restrict ((t ∩ R) ∩ f ⁻¹' {y}) :=
    (hf.ae_null_nonRegFibers hdim t).mono fun y hy ↦
      restrict_inter_preimage_eq_of_sdiff_null inter_subset_left
        (by simpa [inter_sdiff_self] using hy)
  have hfib_congr : (fun y : F ↦ ∫ x in t ∩ f ⁻¹' {y}, (u x : ℝ) ∂μHE[d]) =ᵐ[volume]
      fun y : F ↦ ∫ x in (t ∩ R) ∩ f ⁻¹' {y}, (u x : ℝ) ∂μHE[d] :=
    hrest_ae.mono fun y hy ↦ by dsimp only; rw [hy]
  have hlhs_eq : ∫ x in t, (fderiv ℝ f x).adjoint.normDet * (u x : ℝ) =
      ∫ x in t ∩ R, (fderiv ℝ f x).adjoint.normDet * (u x : ℝ) := by
    rw [inter_comm t R, ← Measure.restrict_restrict hR_meas, ← integral_indicator hR_meas]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume))] with x hdx
    by_cases hxR : x ∈ R
    · rw [indicator_of_mem hxR]
    · simp [indicator_of_notMem hxR,
        normDet_adjoint_eq_zero_of_not_surjective fun hsj ↦ hxR ⟨hdx, hsj⟩]
  exact ⟨by filter_upwards [hfib_tR, hrest_ae] with y hy hr; rwa [IntegrableOn, hr],
    houter_tR.congr hfib_congr.symm,
    hlhs_eq.trans (h_eq_tR.trans (integral_congr_ae hfib_congr.symm))⟩

private lemma bochner_coarea_measurable (hf : LipschitzWith K f)
    (hdim : finrank ℝ F ≤ finrank ℝ E) {t : Set E} (ht : MeasurableSet t) {g₀ : E → V}
    (hg₀_sm : StronglyMeasurable g₀)
    (hint₀ : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet • g₀ x) t volume) :
    (∀ᵐ y : F, IntegrableOn g₀ (t ∩ f ⁻¹' {y}) μHE[finrank ℝ E - finrank ℝ F]) ∧
      Integrable (fun y : F ↦
        ∫ x in t ∩ f ⁻¹' {y}, g₀ x ∂μHE[finrank ℝ E - finrank ℝ F]) volume ∧
      ∫ x in t, (fderiv ℝ f x).adjoint.normDet • g₀ x =
        ∫ y : F, ∫ x in t ∩ f ⁻¹' {y}, g₀ x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  borelize V; set d := finrank ℝ E - finrank ℝ F; have hg₀_meas := hg₀_sm.measurable
  have hnorm_int : IntegrableOn
      (fun x ↦ (fderiv ℝ f x).adjoint.normDet * (‖g₀ x‖₊ : ℝ)) t volume := by
    refine IntegrableOn.congr_fun hint₀.norm (fun x _ ↦ ?_) ht
    rw [norm_smul, Real.norm_of_nonneg (LinearMap.normDet_nonneg _), coe_nnNorm]
  obtain ⟨hfib_norm, houter_norm, _⟩ :=
    bochner_coarea_nnreal hf hdim ht hg₀_meas.nnNorm hnorm_int
  have hg₀_fib_int : ∀ᵐ y : F, IntegrableOn g₀ (t ∩ f ⁻¹' {y}) μHE[d] :=
    hfib_norm.mono fun _ hy ↦ (integrable_norm_iff hg₀_sm.aestronglyMeasurable).1
      (by simpa only [IntegrableOn, coe_nnNorm] using hy)
  have h0_mem : (0 : V) ∈ range g₀ ∪ {0} := Or.inr rfl
  have _ : TopologicalSpace.SeparableSpace (range g₀ ∪ {0} : Set V) :=
    hg₀_sm.separableSpace_range_union_singleton
  let φ (n : ℕ) : SimpleFunc E V := SimpleFunc.approxOn g₀ hg₀_meas (range g₀ ∪ {0}) 0 h0_mem n
  let I_lim : F → V := fun y ↦ ∫ x in t ∩ f ⁻¹' {y}, g₀ x ∂μHE[d]
  have hφ_norm (n : ℕ) (x : E) : ‖φ n x‖ ≤ 2 * ‖g₀ x‖ := by
    linarith [SimpleFunc.norm_approxOn_zero_le hg₀_meas h0_mem x n]
  have hI_asm : AEStronglyMeasurable I_lim volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n y ↦ ∫ x in t ∩ f ⁻¹' {y}, φ n x ∂μHE[d]) (fun n ↦ ?_)
      (hg₀_fib_int.mono fun _ hy ↦ tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * ‖g₀ x‖) (fun n ↦ (φ n).aestronglyMeasurable) (hy.norm.const_mul 2)
        (fun n ↦ Eventually.of_forall (hφ_norm n)) (Eventually.of_forall fun x ↦
          SimpleFunc.tendsto_approxOn hg₀_meas h0_mem (subset_closure (Or.inl ⟨x, rfl⟩))))
    classical
    refine ((φ n).range.aestronglyMeasurable_fun_sum fun v _ ↦
      (_root_.LocallyLipschitzOn.aemeasurable_euclideanHausdorffMeasure_inter_preimage
        volume (hf.locallyLipschitz.locallyLipschitzOn (s := t ∩ (φ n ⁻¹' {v})))
        (ht.nullMeasurableSet.inter ((φ n).measurableSet_fiber v).nullMeasurableSet)
        le_add_tsub).ennreal_toReal.aestronglyMeasurable.smul_const v).congr
      (hg₀_fib_int.mono fun y hy ↦ ?_)
    have hφ_y : IntegrableOn (φ n) (t ∩ f ⁻¹' {y}) μHE[d] :=
      (hy.norm.const_mul 2).mono' (φ n).aestronglyMeasurable (Eventually.of_forall (hφ_norm n))
    dsimp only; rw [SimpleFunc.integral_eq_sum (φ n) hφ_y]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hset : (φ n ⁻¹' {v}) ∩ (t ∩ f ⁻¹' {y}) =
        (t ∩ (φ n ⁻¹' {v})) ∩ f ⁻¹' {y} := by ac_rfl
    rw [Measure.real_def, Measure.restrict_apply ((φ n).measurableSet_fiber v), hset]
  have houter_norm' :
      Integrable (fun y ↦ ∫ x in t ∩ f ⁻¹' {y}, ‖g₀ x‖ ∂μHE[d]) volume := by
    simpa only [coe_nnNorm] using houter_norm
  have hI_int : Integrable I_lim volume :=
    houter_norm'.mono' hI_asm (Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  refine ⟨hg₀_fib_int, hI_int, ?_⟩
  set δ_int : V := (∫ x in t, (fderiv ℝ f x).adjoint.normDet • g₀ x) - ∫ y : F, I_lim y
  suffices h0 : ‖δ_int‖ = 0 from sub_eq_zero.1 (norm_eq_zero.1 h0)
  obtain ⟨ℓ, _, hℓ_eq⟩ := exists_dual_vector'' ℝ δ_int; have hℓ_eq' : ℓ δ_int = ‖δ_int‖ := hℓ_eq
  rw [← hℓ_eq', map_sub, ← ℓ.integral_comp_comm hint₀, ← ℓ.integral_comp_comm hI_int]
  set r : E → ℝ := fun x ↦ ℓ (g₀ x)
  have hr_meas : Measurable r := ℓ.continuous.measurable.comp hg₀_meas
  have hJ_meas := MeasureTheory.measurable_normDet_adjoint_fderiv f
  have hr_int : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet * r x) t volume := by
    simpa only [IntegrableOn, Function.comp_def, map_smul, smul_eq_mul] using
      ℓ.integrable_comp hint₀
  let r_pos (x : E) : ℝ≥0 := Real.toNNReal (r x); let r_neg (x : E) : ℝ≥0 := Real.toNNReal (-r x)
  have hr_pos_meas : Measurable r_pos := measurable_real_toNNReal.comp hr_meas
  have hr_neg_meas : Measurable r_neg := measurable_real_toNNReal.comp hr_meas.neg
  have hr_part_int (u : E → ℝ≥0) (hu : Measurable u) (hle : ∀ x, (u x : ℝ) ≤ |r x|) :
      IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet * (u x : ℝ)) t volume :=
    hr_int.norm.mono' (hJ_meas.mul hu.coe_nnreal_real).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (NNReal.coe_nonneg _)]; gcongr; exact hle x)
  have hr_pos_int := hr_part_int r_pos hr_pos_meas fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hr_neg_int := hr_part_int r_neg hr_neg_meas fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  obtain ⟨hpos_fib, hpos_out, hpos_eq⟩ := bochner_coarea_nnreal hf hdim ht hr_pos_meas hr_pos_int
  obtain ⟨hneg_fib, hneg_out, hneg_eq⟩ := bochner_coarea_nnreal hf hdim ht hr_neg_meas hr_neg_int
  have hr_decomp (x : E) : ℓ (g₀ x) = (r_pos x : ℝ) - (r_neg x : ℝ) := by
    change r x = max (r x) 0 - max (-r x) 0; rcases le_total 0 (r x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), sub_neg_eq_add, zero_add]
  have hlhs_r : ∫ x in t, ℓ ((fderiv ℝ f x).adjoint.normDet • g₀ x) =
      (∫ x in t, (fderiv ℝ f x).adjoint.normDet * (r_pos x : ℝ)) -
        ∫ x in t, (fderiv ℝ f x).adjoint.normDet * (r_neg x : ℝ) := by
    simp_rw [map_smul, smul_eq_mul, hr_decomp, mul_sub]; exact integral_sub hr_pos_int hr_neg_int
  have hrhs_r : ∫ y : F, ℓ (I_lim y) =
      (∫ y : F, ∫ x in t ∩ f ⁻¹' {y}, (r_pos x : ℝ) ∂μHE[d]) -
        ∫ y : F, ∫ x in t ∩ f ⁻¹' {y}, (r_neg x : ℝ) ∂μHE[d] := by
    rw [← integral_sub hpos_out hneg_out]; refine integral_congr_ae ?_
    filter_upwards [hg₀_fib_int, hpos_fib, hneg_fib] with y hy hy_pos hy_neg
    dsimp only [I_lim]; rw [← ℓ.integral_comp_comm hy]; simp_rw [hr_decomp]
    exact integral_sub hy_pos hy_neg
  rw [hlhs_r, hrhs_r, hpos_eq, hneg_eq, sub_self]

private lemma bochner_coarea_full (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hs : NullMeasurableSet s volume) (hh : AEStronglyMeasurable h (volume.restrict s))
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet • h x) s volume) :
    (∀ᵐ y : F, IntegrableOn h (s ∩ f ⁻¹' {y}) μHE[finrank ℝ E - finrank ℝ F]) ∧
      Integrable (fun y : F ↦
        ∫ x in s ∩ f ⁻¹' {y}, h x ∂μHE[finrank ℝ E - finrank ℝ F]) volume ∧
      ∫ x in s, (fderiv ℝ f x).adjoint.normDet • h x =
        ∫ y : F, ∫ x in s ∩ f ⁻¹' {y}, h x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  set d := finrank ℝ E - finrank ℝ F; set g₀ : E → V := hh.mk h
  obtain ⟨t₀, ht₀_sub, ht₀_meas, ht₀_ae⟩ := hs.exists_measurable_subset_ae_eq
  have hdiff_zero : volume {x ∈ t₀ | h x ≠ g₀ x} = 0 := by
    have h1 : (volume.restrict t₀) {x : E | h x ≠ g₀ x} = 0 :=
      ae_iff.1 (ae_mono (Measure.restrict_mono ht₀_sub le_rfl) hh.ae_eq_mk)
    have heq : {x ∈ t₀ | h x ≠ g₀ x} = {x : E | h x ≠ g₀ x} ∩ t₀ := by
      ext; exact and_comm
    rwa [heq, ← Measure.restrict_apply' ht₀_meas]
  set t : Set E := t₀ \ toMeasurable volume {x ∈ t₀ | h x ≠ g₀ x}
  have ht_sub : t ⊆ s := sdiff_subset.trans ht₀_sub
  have ht_meas : MeasurableSet t := ht₀_meas.diff (measurableSet_toMeasurable _ _)
  have ht_eqOn : EqOn h g₀ t := fun x ⟨hxt₀, hxN₀⟩ ↦
    by_contra fun hne ↦ hxN₀ (subset_toMeasurable _ _ ⟨hxt₀, hne⟩)
  have hs_diff_vol : volume (s \ t) = 0 := by
    refine measure_mono_null (fun x ⟨hxs, hxt⟩ ↦ ?_)
      (measure_union_null (ae_eq_set.1 ht₀_ae).2 ((measure_toMeasurable _).trans hdiff_zero))
    by_cases hxt₀ : x ∈ t₀
    · exact Or.inr (by_contra fun hxN₀ ↦ hxt ⟨hxt₀, hxN₀⟩)
    · exact Or.inl ⟨hxs, hxt₀⟩
  have hts_ae : t =ᵐ[volume] s := ae_eq_set.2
    ⟨measure_mono_null (fun x ⟨hxt, hxs⟩ ↦ hxs (ht_sub hxt)) measure_empty, hs_diff_vol⟩
  have hint₀ := (hint.mono_set ht_sub).congr_fun
    (fun x hx ↦ congrArg ((fderiv ℝ f x).adjoint.normDet • ·) (ht_eqOn hx)) ht_meas
  obtain ⟨hg₀_fib_int, hI_int, h_eq_t⟩ :=
    bochner_coarea_measurable hf hdim ht_meas hh.stronglyMeasurable_mk hint₀
  have hfib_restrict_eq : ∀ᵐ y : F,
      μHE[d].restrict (s ∩ f ⁻¹' {y}) = μHE[d].restrict (t ∩ f ⁻¹' {y}) :=
    (ae_null_fibers_of_volume_zero (f := f) (A := s \ t) hf.lipschitzOnWith hdim hs_diff_vol).mono
      fun _ ↦ restrict_inter_preimage_eq_of_sdiff_null ht_sub
  have hfib_meas_t (y : F) : MeasurableSet (t ∩ f ⁻¹' {y}) :=
    ht_meas.inter ((measurableSet_singleton y).preimage hf.continuous.measurable)
  have hfib_int_s : ∀ᵐ y : F, IntegrableOn h (s ∩ f ⁻¹' {y}) μHE[d] := by
    filter_upwards [hg₀_fib_int, hfib_restrict_eq] with y hy hrest
    rw [IntegrableOn, hrest, ← IntegrableOn]
    exact hy.congr_fun (fun _ hx ↦ (ht_eqOn hx.1).symm) (hfib_meas_t y)
  have hfib_val_ae : (fun y : F ↦ ∫ x in s ∩ f ⁻¹' {y}, h x ∂μHE[d]) =ᵐ[volume]
      fun y : F ↦ ∫ x in t ∩ f ⁻¹' {y}, g₀ x ∂μHE[d] :=
    hfib_restrict_eq.mono fun y hrest ↦ by
      dsimp only; rw [hrest]; exact setIntegral_congr_fun (hfib_meas_t y) fun _ hx ↦ ht_eqOn hx.1
  refine ⟨hfib_int_s, hI_int.congr hfib_val_ae.symm, ?_⟩
  calc ∫ x in s, (fderiv ℝ f x).adjoint.normDet • h x
      = ∫ x in t, (fderiv ℝ f x).adjoint.normDet • h x := (setIntegral_congr_set hts_ae).symm
    _ = ∫ x in t, (fderiv ℝ f x).adjoint.normDet • g₀ x :=
        setIntegral_congr_fun ht_meas fun x hx ↦
          congrArg ((fderiv ℝ f x).adjoint.normDet • ·) (ht_eqOn hx)
    _ = ∫ y : F, ∫ x in t ∩ f ⁻¹' {y}, g₀ x ∂μHE[d] := h_eq_t
    _ = ∫ y : F, ∫ x in s ∩ f ⁻¹' {y}, h x ∂μHE[d] := integral_congr_ae hfib_val_ae.symm

/-- **Fiberwise Bochner integrability in the Lipschitz coarea formula.** If `f : E → F` is
`K`-Lipschitz (`finrank ℝ F ≤ finrank ℝ E`), `s ⊆ E` is Lebesgue null-measurable, and
`x ↦ (fderiv ℝ f x).adjoint.normDet • h x` is Bochner integrable on `s`, then `h` is Bochner
integrable on `s ∩ f ⁻¹' {y}` against `μHE[finrank ℝ E - finrank ℝ F]` for a.e. `y : F`. -/
theorem ae_integrableOn_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hs : NullMeasurableSet s volume) (hh : AEStronglyMeasurable h (volume.restrict s))
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet • h x) s volume) :
    ∀ᵐ y : F, IntegrableOn h (s ∩ f ⁻¹' {y}) μHE[finrank ℝ E - finrank ℝ F] :=
  (bochner_coarea_full hf hdim hs hh hint).1

/-- **Outer Bochner integrability of fiber integrals in the Lipschitz coarea formula.** Under
the same hypotheses, the fiber integral over `s ∩ f ⁻¹' {y}` against
`μHE[finrank ℝ E - finrank ℝ F]` is Bochner integrable on `F`. -/
theorem integrable_setIntegral_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hs : NullMeasurableSet s volume) (hh : AEStronglyMeasurable h (volume.restrict s))
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet • h x) s volume) :
    Integrable (fun y : F ↦
      ∫ x in s ∩ f ⁻¹' {y}, h x ∂μHE[finrank ℝ E - finrank ℝ F]) volume :=
  (bochner_coarea_full hf hdim hs hh hint).2.1

/-- **Unconditional Banach-valued Bochner coarea formula for Lipschitz maps.** For `K`-Lipschitz
`f : E → F` (`finrank ℝ F ≤ finrank ℝ E`), Lebesgue null-measurable `s ⊆ E`, and strongly
Lebesgue measurable `h : E → V` on `s` into a real Banach space `V` such that
`x ↦ (fderiv ℝ f x).adjoint.normDet • h x` is Bochner integrable on `s`, the Bochner integral
over `s` equals the iterated Bochner fiber integral over `F`. -/
theorem integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
    (hf : LipschitzWith K f) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hs : NullMeasurableSet s volume) (hh : AEStronglyMeasurable h (volume.restrict s))
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).adjoint.normDet • h x) s volume) :
    ∫ x in s, (fderiv ℝ f x).adjoint.normDet • h x =
      ∫ y : F, ∫ x in s ∩ f ⁻¹' {y}, h x ∂μHE[finrank ℝ E - finrank ℝ F] :=
  (bochner_coarea_full hf hdim hs hh hint).2.2
end BochnerCoarea
end LipschitzWith

/-! ### Part 3: Federer's rectifiable slicing theorem -/

section RectifiableSlicingHelpers
private lemma countablyRectifiable_fiber_of_approximatesLinearOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ψ : E → F} {L : E →L[ℝ] F} {M : F →L[ℝ] E} {P : Set E} {δ : ℝ≥0}
    (happrox : ApproximatesLinearOn Ψ L P δ) (hM : Function.RightInverse M L)
    (hδ : δ * ‖M‖₊ < 1) (y : F) :
    TauCeti.CountablyRectifiable (finrank ℝ E - finrank ℝ F) (P ∩ Ψ ⁻¹' {y}) := by
  rcases (P ∩ Ψ ⁻¹' {y}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]; exact TauCeti.CountablyRectifiable.empty
  set h : E → E := fun x ↦ x + M (Ψ x - L x); have hL (x : E) : L (h x) = Ψ x := by
    change L (x + M (Ψ x - L x)) = Ψ x; rw [map_add, hM (Ψ x - L x), add_sub_cancel]
  have h_approx_id : ApproximatesLinearOn h
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) P (δ * ‖M‖₊) := by
    refine LipschitzOnWith.approximatesLinearOn ?_
    rw [show h - ⇑(ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) = M ∘ (Ψ - ⇑L)
      by ext x; simp [h], mul_comm]
    exact M.lipschitzWith.comp_lipschitzOnWith happrox.lipschitzOnWith
  have hanti : AntilipschitzWith (1 - δ * ‖M‖₊)⁻¹ (P.domRestrict h) := by
    cases subsingleton_or_nontrivial E
    · exact AntilipschitzWith.of_subsingleton
    · simpa using h_approx_id.antilipschitzWith (Or.inr (by simpa using hδ))
  have hinj : InjOn h P := injOn_iff_injective.2 hanti.injective; set g := Function.invFunOn h P
  have hg_left (x : E) (hx : x ∈ P) : g (h x) = x := hinj.leftInvOn_invFunOn hx
  have hlip_g : LipschitzOnWith (1 - δ * ‖M‖₊)⁻¹ g (h '' P) :=
    lipschitzOnWith_iff_restrict.2 (hanti.to_rightInvOn'
      (surjOn_image h P).mapsTo_invFunOn (surjOn_image h P).rightInvOn_invFunOn)
  have hdim_ker :
      finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)) = finrank ℝ E - finrank ℝ F := by
    have := (L : E →ₗ[ℝ] F).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun z ↦ ⟨M z, hM z⟩, finrank_top] at this; omega
  let e_ker : EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F)) ≃ₗᵢ[ℝ]
      LinearMap.ker (L : E →ₗ[ℝ] F) :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr hdim_ker)).repr.symm
  let ι : EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ F)) → E :=
    fun u ↦ h x₀ + (e_ker u : E)
  have hι_lip : LipschitzWith 1 ι :=
    ((isometry_add_left (h x₀)).comp (isometry_subtype_coe.comp e_ker.isometry)).lipschitzWith
  have hcomp_lip := hlip_g.comp hι_lip.lipschitzOnWith (mapsTo_preimage ι (h '' P))
  refine (TauCeti.CountablyRectifiable.of_lipschitzOnWith hcomp_lip).mono
    fun x ⟨hxP, hxΨ⟩ ↦ ?_
  have hxL : h x - h x₀ ∈ LinearMap.ker (L : E →ₗ[ℝ] F) := by
    rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hL x, hL x₀,
      mem_preimage.1 hxΨ, mem_preimage.1 hx₀.2, sub_self]
  let u := e_ker.symm ⟨h x - h x₀, hxL⟩; have hιu : ι u = h x := by simp [ι, u]
  exact ⟨u, show ι u ∈ h '' P from hιu ▸ ⟨x, hxP, rfl⟩,
    by simp [Function.comp_apply, hιu, hg_left x hxP]⟩

private lemma ae_preimage_singleton_countablyRectifiable_of_lipschitzWith
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {K : ℝ≥0} {Ψ : E → F}
    (hΨ : LipschitzWith K Ψ) (hdim : finrank ℝ F ≤ finrank ℝ E) :
    ∀ᵐ y : F, TauCeti.CountablyRectifiable (finrank ℝ E - finrank ℝ F) (Ψ ⁻¹' {y}) := by
  set d := finrank ℝ E - finrank ℝ F
  set R : Set E := {x | DifferentiableAt ℝ Ψ x ∧ Function.Surjective (fderiv ℝ Ψ x)}
  have hex_inv (A : E →L[ℝ] F) : ∃ (M : F →L[ℝ] E) (δ : ℝ≥0), 0 < δ ∧
      (Function.Surjective A → Function.RightInverse M A ∧ δ * ‖M‖₊ < 1) := by
    by_cases hA : Function.Surjective A
    · have hR_inv : A.HasRightInverse := .of_surjective_of_finiteDimensional hA
      refine ⟨hR_inv.rightInverse, (2 * (‖hR_inv.rightInverse‖₊ + 1))⁻¹, by positivity,
        fun _ ↦ ⟨hR_inv.rightInverse_rightInverse, ?_⟩⟩
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_inv]; push_cast
      rw [inv_mul_lt_iff₀ (by positivity), mul_one]; linarith [norm_nonneg hR_inv.rightInverse]
    · exact ⟨0, 1, one_pos, fun h' ↦ (hA h').elim⟩
  choose M δ hδ_pos hMδ using hex_inv
  obtain ⟨t, A, _, _, ht_cover, ht_approx, ht_A⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt Ψ R (fderiv ℝ Ψ)
      (fun x hx ↦ hx.1.hasFDerivAt.hasFDerivWithinAt) δ fun B ↦ (hδ_pos B).ne'
  have hR_rect (y : F) : TauCeti.CountablyRectifiable d (R ∩ Ψ ⁻¹' {y}) := by
    have hpiece (n : ℕ) : TauCeti.CountablyRectifiable d ((R ∩ t n) ∩ Ψ ⁻¹' {y}) := by
      rcases R.eq_empty_or_nonempty with hemp | hR_ne
      · simp [hemp]
      obtain ⟨z, hzR, hAz⟩ := ht_A hR_ne n
      obtain ⟨hM_n, hδ_n⟩ := hMδ (A n) (hAz ▸ hzR.2)
      exact countablyRectifiable_fiber_of_approximatesLinearOn (ht_approx n) hM_n hδ_n y
    refine (TauCeti.CountablyRectifiable.iUnion hpiece).mono fun x ⟨hxR, hxΨ⟩ ↦ ?_
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (ht_cover hxR); exact mem_iUnion.2 ⟨n, ⟨hxR, hxn⟩, hxΨ⟩
  filter_upwards [hΨ.ae_null_nonRegFibers hdim univ] with y hy
  refine ((hR_rect y).union (TauCeti.CountablyRectifiable.of_null hy)).mono fun x hx ↦ ?_
  by_cases hxR : x ∈ R
  · exact Or.inl ⟨hxR, hx⟩
  · exact Or.inr ⟨⟨mem_univ x, hxR⟩, hx⟩
end RectifiableSlicingHelpers

namespace TauCeti.CountablyRectifiable
section Slicing
variable {X F : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Federer's rectifiable slicing theorem.** For countably `k`-rectifiable `M ⊆ X` in an
extended metric Borel space `X` and `K`-Lipschitz `f : X → F` on `M` with `finrank ℝ F ≤ k`,
`M ∩ f ⁻¹' {y}` is countably `(k - finrank ℝ F)`-rectifiable for Lebesgue-a.e. `y : F`. -/
theorem ae_fiber_countablyRectifiable {k : ℕ} {M : Set X} {K : ℝ≥0} {f : X → F}
    (hM : CountablyRectifiable k M) (hf : LipschitzOnWith K f M) (hdim : finrank ℝ F ≤ k) :
    ∀ᵐ y : F, CountablyRectifiable (k - finrank ℝ F) (M ∩ f ⁻¹' {y}) := by
  classical
  set d := k - finrank ℝ F; obtain ⟨A, φ, hφ_lip, hcover⟩ := countablyRectifiable_iff.mp hM
  choose L hL using hφ_lip
  let B (i : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
    {u | ∃ hu : u ∈ A i, φ i ⟨u, hu⟩ ∈ M}
  let ψ (i : ℕ) (u : B i) : X := φ i ⟨u.1, u.2.choose⟩
  have hψ_mem (i : ℕ) (u : B i) : ψ i u ∈ M := u.2.choose_spec
  have hψ_lip (i : ℕ) : LipschitzWith (L i) (ψ i) := by
    simpa only [mul_one, Function.comp_def] using
      (hL i).comp ((LipschitzWith.subtype_val (B i)).subtype_mk (fun u ↦ u.2.choose))
  have hN_null : μHE[finrank ℝ F + d] (M \ ⋃ i, range (ψ i)) = 0 := by
    rw [Nat.add_sub_of_le hdim]; refine measure_mono_null (t := M \ ⋃ i, range (φ i))
      (fun x hx ↦ ⟨hx.1, fun hxφ ↦ ?_⟩) hcover
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxφ; exact hx.2 (mem_iUnion.2 ⟨i, ⟨u.1, ⟨u.2, hx.1⟩⟩, rfl⟩)
  have hN_fib := _root_.LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
    volume (hf.mono sdiff_subset) hN_null
  have hpatch (i : ℕ) : ∀ᵐ y : F, CountablyRectifiable d (range (ψ i) ∩ f ⁻¹' {y}) := by
    let g_raw := Function.extend (Subtype.val : B i → EuclideanSpace ℝ (Fin k))
      (fun u ↦ f (ψ i u)) 0
    have hg_raw_eq (u : B i) : g_raw u.1 = f (ψ i u) := Subtype.val_injective.extend_apply _ _ u
    have hg_raw_lip : LipschitzOnWith (K * L i) g_raw (B i) := fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [hg_raw_eq ⟨u₁, hu₁⟩, hg_raw_eq ⟨u₂, hu₂⟩]
      exact (hf (hψ_mem i ⟨u₁, hu₁⟩) (hψ_mem i ⟨u₂, hu₂⟩)).trans <| by
        rw [ENNReal.coe_mul, mul_assoc]; gcongr; exact hψ_lip i ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    obtain ⟨Ψ, hΨ_lip, hΨ_eq⟩ := hg_raw_lip.extend_finite_dimension
    have hΨ_fib := ae_preimage_singleton_countablyRectifiable_of_lipschitzWith hΨ_lip
      (by simpa only [finrank_euclideanSpace_fin] using hdim)
    rw [finrank_euclideanSpace_fin] at hΨ_fib; filter_upwards [hΨ_fib] with y hy
    have hsub_rect : CountablyRectifiable d
        ((Subtype.val : B i → EuclideanSpace ℝ (Fin k)) ⁻¹' (B i ∩ Ψ ⁻¹' {y})) := by
      rw [← isometry_image_iff isometry_subtype_coe]
      exact (hy.mono inter_subset_right).mono (image_preimage_subset _ _)
    refine (hsub_rect.image (hψ_lip i).lipschitzOnWith).mono fun x hx ↦ ?_
    rcases hx with ⟨⟨u, rfl⟩, hxf⟩
    exact ⟨u, ⟨u.2, show Ψ u.1 = y by rw [← hΨ_eq u.2, hg_raw_eq u]; exact hxf⟩, rfl⟩
  filter_upwards [hN_fib, ae_all_iff.2 hpatch] with y hyN hyP
  refine ((of_null hyN).union (iUnion hyP)).mono fun x ⟨hxM, hxf⟩ ↦ ?_
  by_cases hxU : x ∈ ⋃ i, range (ψ i)
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU; exact Or.inr (mem_iUnion.2 ⟨i, hxi, hxf⟩)
  · exact Or.inl ⟨⟨hxM, hxU⟩, hxf⟩

/-- **Finite-measure fiber slicing for Lipschitz maps.** If `μHE[k] M < ∞` and
`f : X → F` is `K`-Lipschitz on `M` with `finrank ℝ F ≤ k`, then
`μHE[k - finrank ℝ F] (M ∩ f ⁻¹' {y}) < ∞` for Lebesgue-almost every `y : F`. -/
theorem ae_fiber_euclideanHausdorffMeasure_lt_top {k : ℕ} {M : Set X} {K : ℝ≥0} {f : X → F}
    (hf : LipschitzOnWith K f M) (hdim : finrank ℝ F ≤ k) (hfin : μHE[k] M < ∞) :
    ∀ᵐ y : F, μHE[k - finrank ℝ F] (M ∩ f ⁻¹' {y}) < ∞ :=
  _root_.LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_lt_top volume hf
    (by rw [Nat.add_sub_of_le hdim]; exact hfin.ne)
end Slicing
end TauCeti.CountablyRectifiable

/-! ### Part 4: Metric distance coarea and spherical slicing -/

namespace MeasureTheory

private lemma normDet_adjoint_fderiv_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ x : E) (hx : x ≠ x₀) :
    (fderiv ℝ (fun z : E ↦ dist z x₀) x).adjoint.normDet = 1 := by
  have hfn : (fun z : E ↦ dist z x₀) = fun z : E ↦ ‖z - x₀‖ :=
    funext fun z ↦ dist_eq_norm z x₀
  rw [hfn]; have hsub : x - x₀ ≠ 0 := sub_ne_zero.2 hx; have _ : Nontrivial E := ⟨⟨_, 0, hsub⟩⟩
  have hd_norm := (differentiableAt_id (𝕜 := ℝ)).norm ℝ hsub
  have hd_comp : HasFDerivAt (fun z : E ↦ ‖z - x₀‖)
      ((fderiv ℝ (‖·‖ : E → ℝ) (x - x₀)).comp (ContinuousLinearMap.id ℝ E)) x :=
    hd_norm.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  rw [hd_comp.fderiv, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.normDet_adjoint_eq_norm, norm_fderiv_norm hd_norm]

/-- **Radial metric distance coarea formula.** On a finite-dimensional real inner product space
`E` (`1 ≤ finrank ℝ E`), for `x₀ : E`, Lebesgue null-measurable `s ⊆ E`, and Borel measurable
`g : E → ℝ≥0∞`, integrating `g` over `s` equals integrating over `r ∈ Ioi (0 : ℝ)` the
`(finrank ℝ E - 1)`-dimensional spherical integrals of `g` on `s ∩ sphere x₀ r`. -/
theorem setLIntegral_eq_setLIntegral_Ioi_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ finrank ℝ E) (x₀ : E)
    {s : Set E} (hs : NullMeasurableSet s volume) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, g x =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ x in s ∩ sphere x₀ r, g x ∂μHE[finrank ℝ E - 1] := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  have hlip : LipschitzWith 1 (fun x : E ↦ dist x x₀) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_dist_sub_le x y x₀
  have hco := hlip.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    (by simpa only [finrank_self] using hdim) hs hg
  rw [finrank_self] at hco; have hlhs : ∫⁻ x in s,
      ENNReal.ofReal (fderiv ℝ (fun z : E ↦ dist z x₀) x).adjoint.normDet * g x =
      ∫⁻ x in s, g x := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton x₀)] with x hx
    rw [normDet_adjoint_fderiv_dist x₀ x hx, ENNReal.ofReal_one, one_mul]
  have hrhs : (∫⁻ r : ℝ,
        ∫⁻ x in s ∩ (fun z : E ↦ dist z x₀) ⁻¹' {r}, g x ∂μHE[finrank ℝ E - 1]) =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ x in s ∩ sphere x₀ r, g x ∂μHE[finrank ℝ E - 1] := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with r hr
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · have hemp : (fun z : E ↦ dist z x₀) ⁻¹' {r} = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦
          (hlt.trans_le dist_nonneg).ne' (mem_singleton_iff.1 hz)
      rw [indicator_of_notMem (not_lt.2 hlt.le), hemp, inter_empty, setLIntegral_empty]
    · exact (hr rfl).elim
    · rw [indicator_of_mem hgt]; rfl
  rw [← hlhs, hco, hrhs]

end MeasureTheory

namespace TauCeti.CountablyRectifiable

private lemma lipschitzWith_min_edist {X : Type*} [EMetricSpace X] (x₀ : X) (R : ℝ≥0) :
    LipschitzWith 1 (fun x : X ↦ (min (edist x x₀) (R : ℝ≥0∞)).toReal) := fun x y ↦ by
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rcases eq_or_ne (edist x y) ∞ with hxy | hxy
  · simp [hxy]
  have hne (z : X) : min (edist z x₀) (R : ℝ≥0∞) ≠ ∞ :=
    ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
  have hle_dir (u v : X) (huv : edist u v ≠ ∞) :
      (min (edist u x₀) (R : ℝ≥0∞)).toReal -
          (min (edist v x₀) (R : ℝ≥0∞)).toReal ≤ (edist u v).toReal := by
    rw [sub_le_iff_le_add, ← ENNReal.toReal_add huv (hne v)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨huv, hne v⟩) ?_
    rcases le_total (edist v x₀) (R : ℝ≥0∞) with hle | hle
    · rw [min_eq_left hle]; exact (min_le_left _ _).trans (edist_triangle u v x₀)
    · rw [min_eq_right hle]; exact (min_le_right _ _).trans le_add_self
  rw [← ENNReal.ofReal_toReal hxy]; exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2
    ⟨hle_dir x y hxy, edist_comm x y ▸ hle_dir y x (edist_comm x y ▸ hxy)⟩)

/-- **Spherical slicing of countably rectifiable sets in extended metric Borel spaces.** For
countably `k`-rectifiable `M ⊆ X` (`1 ≤ k`) in extended metric Borel space `X` and `x₀ : X`,
the level set `{x ∈ M | edist x x₀ = ENNReal.ofReal r}` is countably `(k - 1)`-rectifiable in
`X` for Lebesgue-almost every `r ∈ Ioi (0 : ℝ)`. -/
theorem ae_Ioi_edist_eq_countablyRectifiable {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} (hk : 1 ≤ k) {M : Set X} (hM : CountablyRectifiable k M) (x₀ : X) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
      CountablyRectifiable (k - 1) {x ∈ M | edist x x₀ = ENNReal.ofReal r} := by
  have hdim : finrank ℝ ℝ ≤ k := by simpa only [finrank_self] using hk
  have htrunc (N : ℕ) : ∀ᵐ r : ℝ, CountablyRectifiable (k - 1)
      (M ∩ (fun x : X ↦
        (min (edist x x₀) (((N + 1 : ℝ≥0) : ℝ≥0∞))).toReal) ⁻¹' {r}) := by
    simpa only [finrank_self] using hM.ae_fiber_countablyRectifiable
      (lipschitzWith_min_edist x₀ (N + 1)).lipschitzOnWith hdim
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 htrunc] with r hr hr_pos
  obtain ⟨N, hN⟩ := exists_nat_gt r; have hr_lt : r < ((N + 1 : ℝ≥0) : ℝ) := by push_cast; linarith
  refine (hr N).mono fun x ⟨hxM, hx_edist⟩ ↦ ⟨hxM, ?_⟩
  simp only [mem_preimage, mem_singleton_iff, hx_edist]
  rw [min_eq_left (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hr_lt.le),
    ENNReal.toReal_ofReal (mem_Ioi.1 hr_pos).le]

/-- **Spherical slicing of countably rectifiable sets in metric Borel spaces.** For countably
`k`-rectifiable `M ⊆ X` (`1 ≤ k`) in a metric Borel space `X` and `x₀ : X`, the slice
`M ∩ sphere x₀ r` is countably `(k - 1)`-rectifiable in `X` for Lebesgue-almost every
`r ∈ Ioi (0 : ℝ)`. -/
theorem ae_Ioi_inter_sphere_countablyRectifiable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {k : ℕ} (hk : 1 ≤ k) {M : Set X} (hM : CountablyRectifiable k M) (x₀ : X) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0),
      CountablyRectifiable (k - 1) (M ∩ sphere x₀ r) := by
  filter_upwards [hM.ae_Ioi_edist_eq_countablyRectifiable hk x₀,
    ae_restrict_mem measurableSet_Ioi] with r hr _
  exact hr.mono fun x ⟨hxM, hxs⟩ ↦ ⟨hxM, by rw [edist_dist, mem_sphere.1 hxs]⟩

end TauCeti.CountablyRectifiable
