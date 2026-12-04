module

public import PaperLib.Analysis.PDE.PassiveScalarTransport.ParabolicClassical
public import PaperLib.Analysis.PDE.PassiveScalarTransport.TorusFourier

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PassiveScalarTransport.Mollifier

/-!
# Classical Energy Identities and Global Weak Energy Existence on the Torus

Classical `L²` energy balance, viscous-vs-inviscid stability, zero-velocity heat identification,
weak segment identities, and global weak energy advection-diffusion existence on `[0, T] × 𝕋^d`
for bounded divergence-free velocities `C¹` off an interior singular time under standard Lean
axioms.

## Main results

- `PaperLib.PassiveScalarTransport.IsClassicalPeriodicADSolution`, `.mono`,
  `PeriodicParabolicSol.isClassicalPeriodicADSolution`
- `PaperLib.PassiveScalarTransport.classical_energy_identity`,
  `classical_viscous_vs_inviscid_l2_bound`, `classical_eq_periodicHeatFlow_of_zero_vel`
- `PaperLib.PassiveScalarTransport.classical_weak_segment_identity`,
  `heatFlow_weak_segment_identity`
- `PaperLib.PassiveScalarTransport.exists_global_weakEnergy_solution_of_smoothOffTime`,
  `exists_global_weakEnergy_solution`,
  `exists_classical_prefix_weakEnergy_solution_of_smoothOffTime`

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., GSM **19**, AMS, 2010, Ch. 7,
  DOI `10.1090/gsm/019`.
- T. D. Drivas, T. M. Elgindi, G. Iyer, and I.-J. Jeong, *Anomalous Dissipation in Passive Scalar
  Transport*, Arch. Ration. Mech. Anal. **243** (2022), 1151–1180, DOI `10.1007/s00205-021-01736-2`.
-/

open MeasureTheory Filter Topology Set Function
open scoped NNReal ENNReal
public section
namespace PaperLib.PassiveScalarTransport
open UnitAddTorus
variable {d : ℕ}
/-! ### Shared analysis, torus-integral, and parametric-derivative helpers -/
private lemma abs_le_one_add_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
  rw [← sq_abs]; nlinarith [sq_nonneg (|y| - 1)]
private lemma integrable_torus {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f volume := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma integrable_mul_of_bdd {f g : UnitAddTorus (Fin d) → ℝ} {M : ℝ}
    (hf : Integrable f volume) (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x ↦ f x * g x) volume :=
  (hf.abs.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
private lemma continuous_slice {a b t : ℝ} {F : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hF : ContinuousOn (uncurry F) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) : Continuous (F t) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
private lemma exists_bound_slab {a b : ℝ} {F : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hF : ContinuousOn (uncurry F) (Icc a b ×ˢ univ)) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ x : UnitAddTorus (Fin d), |F t x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hF
  refine ⟨max M 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  have h1 := hM (t, x) ⟨ht, mem_univ x⟩; rw [uncurry_apply_pair, Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left M 0)
private lemma exists_finset_bound_slab {a b : ℝ} {F : Fin d → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hF : ∀ i, ContinuousOn (uncurry (F i)) (Icc a b ×ˢ univ)) :
    ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ x i, |F i t x| ≤ M := by
  have hEx := fun i ↦ exists_bound_slab (hF i)
  refine ⟨∑ i : Fin d, (hEx i).choose, Finset.sum_nonneg fun i _ ↦ (hEx i).choose_spec.1,
    fun t ht x i ↦ ((hEx i).choose_spec.2 t ht x).trans
      (Finset.single_le_sum (fun j _ ↦ (hEx j).choose_spec.1) (Finset.mem_univ i))⟩
private lemma continuousOn_integral_torus {a b : ℝ} {F : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ univ)) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d), F (t, x)) (Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hF
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_dominated (bound := fun _ : UnitAddTorus (Fin d) ↦ M)
    (fun t ↦ (hF.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨t.2, mem_univ x⟩).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall fun x ↦ hM (t.1, x) ⟨t.2, mem_univ x⟩) (integrable_const M)
    (Eventually.of_forall fun x ↦ hF.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun t ↦ ⟨t.2, mem_univ x⟩)
private lemma continuous_laplacian_of_c2 {f : UnitAddTorus (Fin d) → ℝ}
    (h : ∀ i, Continuous (coordPartialDeriv i (coordPartialDeriv i f))) :
    Continuous (laplacian f) := by
  rw [show laplacian f = fun x ↦ ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) x from
    funext (laplacian_def f)]; exact continuous_finsetSum _ fun i _ ↦ h i
private lemma continuous_dotGrad_of_c1 {w : UnitAddTorus (Fin d) → Fin d → ℝ}
    {f : UnitAddTorus (Fin d) → ℝ} (hw : ∀ i, Continuous fun x ↦ w x i)
    (hf : ∀ i, Continuous (coordPartialDeriv i f)) : Continuous (dotGrad w f) := by
  rw [show dotGrad w f = fun x ↦ ∑ i : Fin d, w x i * coordPartialDeriv i f x from
    funext (dotGrad_def w f)]; exact continuous_finsetSum _ fun i _ ↦ (hw i).mul (hf i)
private lemma abs_dotGrad_le {w : UnitAddTorus (Fin d) → Fin d → ℝ}
    {f : UnitAddTorus (Fin d) → ℝ} {U M : ℝ} (hU : 0 ≤ U) (x : UnitAddTorus (Fin d))
    (hw : ∀ i, |w x i| ≤ U) (hf : ∀ i, |coordPartialDeriv i f x| ≤ M) :
    |dotGrad w f x| ≤ (d : ℝ) * (U * M) := by
  rw [dotGrad_def]
  calc |∑ i : Fin d, w x i * coordPartialDeriv i f x|
      ≤ ∑ i : Fin d, |w x i * coordPartialDeriv i f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, U * M := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hw i) (hf i) (abs_nonneg _) hU
    _ = (d : ℝ) * (U * M) := by simp
private lemma classical_rhs_bound {a b κ : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {f g : ℝ → UnitAddTorus (Fin d) → ℝ} (hu : ∃ U ≥ 0, ∀ t ∈ Ioo a b, ∀ x i, |u t x i| ≤ U)
    (hg : ∀ i, ContinuousOn (uncurry fun t x ↦ coordPartialDeriv i (g t) x) (Icc a b ×ˢ univ))
    (hf2 : ∀ i, ContinuousOn (uncurry fun t x ↦
      coordPartialDeriv i (coordPartialDeriv i (f t)) x) (Icc a b ×ˢ univ)) :
    ∃ C ≥ 0, ∀ s ∈ Ioo a b, ∀ x, |κ * laplacian (f s) x - dotGrad (u s) (g s) x| ≤ C := by
  obtain ⟨U, hU0, hU⟩ := hu; obtain ⟨M1, _, hM1⟩ := exists_finset_bound_slab hg
  obtain ⟨M2, _, hM2⟩ := exists_finset_bound_slab hf2
  refine ⟨|κ| * ((d : ℝ) * M2) + (d : ℝ) * (U * M1), by positivity, fun s hs x ↦ ?_⟩
  have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
  have hlap : |laplacian (f s) x| ≤ (d : ℝ) * M2 := by
    rw [laplacian_def]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hM2 s hs' x i).trans (by simp)
  calc |κ * laplacian (f s) x - dotGrad (u s) (g s) x|
      ≤ |κ| * |laplacian (f s) x| + |dotGrad (u s) (g s) x| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ |κ| * ((d : ℝ) * M2) + (d : ℝ) * (U * M1) := add_le_add
        (mul_le_mul_of_nonneg_left hlap (abs_nonneg _))
        (abs_dotGrad_le hU0 x (hU s hs x) (hM1 s hs' x))
private lemma continuousOn_dirichletEnergy_slab {a b : ℝ} {f : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hd : ∀ i, ContinuousOn (uncurry fun t x ↦ coordPartialDeriv i (f t) x) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun t ↦ dirichletEnergy (f t)) (Icc a b) := by
  simpa [dirichletEnergy_def] using continuousOn_integral_torus (a := a) (b := b)
    (F := fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (f p.1) p.2) <| by
      rw [show (fun p : ℝ × UnitAddTorus (Fin d) ↦ gradNormSq (f p.1) p.2) =
          fun p ↦ ∑ i : Fin d, (coordPartialDeriv i (f p.1) p.2) ^ 2 from
        funext fun ⟨t, x⟩ ↦ gradNormSq_def (f t) x]
      exact continuousOn_finsetSum _ fun i _ ↦ (hd i).pow 2
private lemma hasDerivAt_integral_mul_slab {a b t : ℝ} (ht : t ∈ Ioo a b)
    {A B A' B' : ℝ → UnitAddTorus (Fin d) → ℝ} (hA : ContinuousOn (uncurry A) (Icc a b ×ˢ univ))
    (hB : ContinuousOn (uncurry B) (Icc a b ×ˢ univ)) (hA'_c : Continuous (A' t))
    (hB'_c : Continuous (B' t)) (hA'_bd : ∃ CA ≥ 0, ∀ s ∈ Ioo a b, ∀ x, |A' s x| ≤ CA)
    (hB'_bd : ∃ CB ≥ 0, ∀ s ∈ Ioo a b, ∀ x, |B' s x| ≤ CB)
    (hAd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (A · x) (A' s x) s)
    (hBd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (B · x) (B' s x) s) :
    HasDerivAt (fun s ↦ ∫ x : UnitAddTorus (Fin d), A s x * B s x)
      (∫ x : UnitAddTorus (Fin d), (A' t x * B t x + A t x * B' t x)) t := by
  obtain ⟨MA, _, hMA⟩ := exists_bound_slab hA; obtain ⟨MB, _, hMB⟩ := exists_bound_slab hB
  obtain ⟨CA, hCA, hCA_bd⟩ := hA'_bd; obtain ⟨CB, hCB, hCB_bd⟩ := hB'_bd
  have hmem : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hAt := continuous_slice hA ⟨ht.1.le, ht.2.le⟩
  have hBt := continuous_slice hB ⟨ht.1.le, ht.2.le⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x ↦ A s x * B s x)
    (F' := fun s x ↦ A' s x * B s x + A s x * B' s x) (bound := fun _ ↦ CA * MB + MA * CB)
    hmem (by filter_upwards [hmem] with s hs; exact ((continuous_slice hA
      ⟨hs.1.le, hs.2.le⟩).mul (continuous_slice hB ⟨hs.1.le, hs.2.le⟩)).aestronglyMeasurable)
    (integrable_torus (hAt.mul hBt))
    ((hA'_c.mul hBt).add (hAt.mul hB'_c)).aestronglyMeasurable (Eventually.of_forall fun x s hs ↦ by
      rw [Real.norm_eq_abs]; have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
      exact (by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _ :
          |A' s x * B s x + A s x * B' s x| ≤ |A' s x| * |B s x| + |A s x| * |B' s x|).trans <|
        add_le_add (mul_le_mul (hCA_bd s hs x) (hMB s hs' x) (abs_nonneg _) hCA)
          (mul_le_mul (hMA s hs' x) (hCB_bd s hs x) (abs_nonneg _)
            (by have := hMA t ⟨ht.1.le, ht.2.le⟩ 0; positivity)))
    (integrable_const _) (Eventually.of_forall fun x s hs ↦ (hAd s hs x).mul (hBd s hs x))).2
private lemma eq_of_l2NormSq_sub_eq_zero {f g : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h0 : l2NormSq (fun x ↦ f x - g x) = 0) : f = g := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x - g x))
    (integrable_torus ((hf.sub hg).pow 2))).mp (by rwa [l2NormSq_def] at h0)
  exact funext fun x ↦ sub_eq_zero.mp (congrFun ((Continuous.ae_eq_iff_eq volume (hf.sub hg)
    continuous_const).mp (hae.mono fun x hx ↦ sq_eq_zero_iff.mp hx)) x)
private lemma isDivergenceFree_zero :
    IsDivergenceFree (fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ)) := by
  rw [isDivergenceFree_iff]; refine ⟨fun _ _ ↦ differentiableAt_const (0 : ℝ), fun x ↦ ?_⟩
  rw [div_def]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coordPartialDeriv_def]; exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
private lemma continuous_coordPartialDeriv_zero (i : Fin d) :
    Continuous (coordPartialDeriv i (fun _ : UnitAddTorus (Fin d) ↦ (0 : ℝ))) := by
  rw [show coordPartialDeriv i (fun _ : UnitAddTorus (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 from
    funext fun _ ↦ by rw [coordPartialDeriv_def]; exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv]
  exact continuous_const
private lemma abs_weak_integrand_le (v a b c κ : ℝ) :
    |v * a + v * b + κ * v * c| ≤ |v| * (|a| + |b| + |κ| * |c|) := by
  have h1 := abs_add_le (v * a + v * b) (κ * v * c); have h2 := abs_add_le (v * a) (v * b)
  have h3 : |v * a| + |v * b| + |κ * v * c| = |v| * (|a| + |b| + |κ| * |c|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
  linarith
private lemma abs_integral_mul_le {f g : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hf : Integrable f volume) (hC : ∀ x, |g x| ≤ C) : |∫ x, f x * g x| ≤ C * ∫ x, |f x| := by
  calc |∫ x, f x * g x| ≤ ∫ x, |f x * g x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * |f x| := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hf.abs.const_mul C) (Eventually.of_forall fun x ↦ by
          dsimp only; rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
    _ = C * ∫ x, |f x| := integral_const_mul _ _
private lemma norm_integral_le_of_sq_bound {F f : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (hf : Continuous f) (hpt : ∀ x, ‖F x‖ ≤ C * (1 + (f x) ^ 2)) :
    ‖∫ x, F x‖ ≤ C * (1 + l2NormSq f) := by
  calc ‖∫ x, F x‖ ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * (1 + (f x) ^ 2) := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        norm_nonneg _) (integrable_torus ((continuous_const (y := C)).mul
        (continuous_const.add (hf.pow 2)))) (Eventually.of_forall hpt)
    _ = C * (1 + l2NormSq f) := by rw [integral_const_mul, integral_add
        (f := fun _ : UnitAddTorus (Fin d) ↦ (1 : ℝ)) (g := fun x ↦ (f x) ^ 2)
        (integrable_const (1 : ℝ)) (integrable_torus (hf.pow 2)), integral_const,
        Measure.real_def, volume_univ_eq_one, ENNReal.toReal_one, one_smul, l2NormSq_def]
private lemma abs_integral_sub_mul_le {f g ψ : UnitAddTorus (Fin d) → ℝ} {M : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hcψ : Continuous ψ)
    (hM : 0 ≤ M) (hψ : ∀ x, |ψ x| ≤ M) :
    |(∫ x, f x * ψ x) - ∫ x, g x * ψ x| ≤ M * Real.sqrt (l2NormSq (fun x ↦ f x - g x)) := by
  have hsub := hf.sub hg; have hint_a := (hsub.integrable one_le_two).abs
  have hint_s := (memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).mp hsub
  let m := ∫ x : UnitAddTorus (Fin d), |f x - g x|
  have hnn : 0 ≤ ∫ x, (|f x - g x| - m) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (|f x - g x| - m) ^ 2) = fun x ↦ ((f x - g x) ^ 2 - 2 * m * |f x - g x|) +
        m ^ 2 from funext fun x ↦ by rw [sub_sq, sq_abs]; ring,
    integral_add (f := fun x ↦ (f x - g x) ^ 2 - 2 * m * |f x - g x|) (g := fun _ ↦ m ^ 2)
      (hint_s.sub (hint_a.const_mul (2 * m))) (integrable_const _),
    integral_sub (f := fun x ↦ (f x - g x) ^ 2) (g := fun x ↦ 2 * m * |f x - g x|)
      hint_s (hint_a.const_mul (2 * m)), integral_const_mul, integral_const,
    Measure.real_def, volume_univ_eq_one, ENNReal.toReal_one, one_smul] at hnn
  rw [← integral_sub (integrable_mul_of_bdd (hf.integrable one_le_two) hcψ hψ)
      (integrable_mul_of_bdd (hg.integrable one_le_two) hcψ hψ),
    show (fun x ↦ f x * ψ x - g x * ψ x) = fun x ↦ (f x - g x) * ψ x from funext fun x ↦ by ring]
  have hm : m ^ 2 ≤ l2NormSq (fun x ↦ f x - g x) := by
    rw [l2NormSq_def]; change 0 ≤ (∫ x, (f x - g x) ^ 2) - 2 * m * m + m ^ 2 at hnn; nlinarith
  exact (abs_integral_mul_le (f := fun x ↦ f x - g x) (hsub.integrable one_le_two) hψ).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hm) hM)

/-! ### Classical periodic advection-diffusion solutions -/

/-- Classical `C^{2,1}` periodic solution of `∂ₜθ + u · ∇θ = κ Δθ` on `[a, b] × 𝕋^d`
with initial value `g` at time `a`. -/
@[expose] def IsClassicalPeriodicADSolution (a b κ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (g : UnitAddTorus (Fin d) → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  (∀ x : UnitAddTorus (Fin d), θ a x = g x) ∧ ContinuousOn (uncurry θ) (Icc a b ×ˢ univ) ∧
    (∀ i : Fin d, ContinuousOn (uncurry fun t x ↦ coordPartialDeriv i (θ t) x) (Icc a b ×ˢ univ)) ∧
    (∀ i : Fin d, ContinuousOn (uncurry fun t x ↦
      coordPartialDeriv i (coordPartialDeriv i (θ t)) x) (Icc a b ×ˢ univ)) ∧
    (∀ t ∈ Icc a b, ∀ i : Fin d, DifferentiableCoord i (θ t)) ∧
    (∀ t ∈ Icc a b, ∀ i : Fin d, DifferentiableCoord i (coordPartialDeriv i (θ t))) ∧
    (∀ t ∈ Ioo a b, ∀ x : UnitAddTorus (Fin d),
      HasDerivAt (fun s ↦ θ s x) (κ * laplacian (θ t) x - dotGrad (u t) (θ t) x) t)

/-- Restriction of a classical periodic advection-diffusion solution to `[a, c] ⊆ [a, b]`. -/
lemma IsClassicalPeriodicADSolution.mono {a b c κ : ℝ} {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (h : IsClassicalPeriodicADSolution a b κ u g θ) (hcb : c ≤ b) :
    IsClassicalPeriodicADSolution a c κ u g θ := by
  have hIcc : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
  exact ⟨h.1, h.2.1.mono (prod_mono hIcc subset_rfl),
    fun i ↦ (h.2.2.1 i).mono (prod_mono hIcc subset_rfl),
    fun i ↦ (h.2.2.2.1 i).mono (prod_mono hIcc subset_rfl), fun t ht ↦ h.2.2.2.2.1 t (hIcc ht),
    fun t ht ↦ h.2.2.2.2.2.1 t (hIcc ht), fun t ht ↦ h.2.2.2.2.2.2 t (Ioo_subset_Ioo_right hcb ht)⟩

/-- Every `PeriodicParabolicSol` is a classical periodic advection-diffusion solution. -/
lemma PeriodicParabolicSol.isClassicalPeriodicADSolution {a b κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) :
    IsClassicalPeriodicADSolution a b κ u g₀ S.toTorus :=
  ⟨S.toTorus_init, S.continuous_toTorus.continuousOn,
    fun i ↦ (S.continuous_coordPartialDeriv i).continuousOn,
    fun i ↦ (S.continuous_coordPartialDeriv_deriv i).continuousOn,
    fun t _ i ↦ S.differentiableCoord t i, fun t _ i ↦ S.differentiableCoord_deriv t i,
    fun _ ht x ↦ S.hasDerivAt_time ht x⟩

private lemma periodicHeatFlow_isClassical {a b κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (g : UnitAddTorus (Fin d) → ℝ) : IsClassicalPeriodicADSolution a b κ (fun _ _ ↦ 0)
      (periodicHeatFlow κ g a) (periodicHeatFlow κ g) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le ha ht.1
  refine ⟨fun _ ↦ rfl, (continuousOn_periodicHeatFlow hκ g).mono (prod_mono hsub subset_rfl),
    fun i ↦ (continuousOn_coordPartialDeriv_periodicHeatFlow hκ g i).mono
      (prod_mono hsub subset_rfl), fun i ↦ ?_,
    fun t ht i ↦ (isSmoothTorus_periodicHeatFlow hκ (hsub ht) g).differentiableCoord i,
    fun t ht i ↦ ((isSmoothTorus_periodicHeatFlow hκ (hsub ht) g).coordPartialDeriv
      i).differentiableCoord i, fun t ht x ↦ by
      simpa [dotGrad_def] using periodicHeatFlow_hasDerivAt_time hκ (hsub ⟨ht.1.le, ht.2.le⟩) g x⟩
  have ha2 : 0 < a / 2 := by positivity
  refine ((continuousOn_coordPartialDeriv_periodicHeatFlow hκ (coordPartialDeriv i
    (periodicHeatFlow κ g (a / 2))) i).comp (f := fun p : ℝ × UnitAddTorus (Fin d) ↦
    (p.1 - a / 2, p.2)) ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
    (fun p (hp : p ∈ Icc a b ×ˢ univ) ↦ ⟨mem_Ioi.mpr (by linarith [hp.1.1]), mem_univ _⟩)).congr
    fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
  have hta : 0 < t - a / 2 := by linarith [ht.1]
  have hsm_t := isSmoothTorus_periodicHeatFlow hκ (hsub ht) g
  let f1 := coordPartialDeriv i (periodicHeatFlow κ g t)
  let f2 := periodicHeatFlow κ (coordPartialDeriv i (periodicHeatFlow κ g (a / 2))) (t - a / 2)
  have hf1 : Continuous f1 := (hsm_t.coordPartialDeriv i).continuous
  have hf2 : Continuous f2 := (isSmoothTorus_periodicHeatFlow hκ hta _).continuous
  have hcomm : f1 = f2 := by
    refine eq_of_l2NormSq_sub_eq_zero hf1 hf2 ?_
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hf1.sub hf2).continuousOn
    have hlp : MemLp (fun y ↦ f1 y - f2 y) 2 volume := MemLp.of_bound
      (hf1.sub hf2).aestronglyMeasurable C (Eventually.of_forall fun y ↦ hC y (mem_univ y))
    rw [l2NormSq_eq_tsum_realFourierCoeff hlp]
    simp [show ∀ k, realFourierCoeff (fun y ↦ f1 y - f2 y) k = 0 from fun k ↦ by
      have hsemi : periodicHeatFlow κ g t =
          periodicHeatFlow κ (periodicHeatFlow κ g (a / 2)) (t - a / 2) :=
        funext fun y ↦ by rw [periodicHeatFlow_add hκ ha2]; congr 1; ring
      rw [realFourierCoeff_sub (integrable_torus hf1) (integrable_torus hf2) k,
        show realFourierCoeff f1 k = realFourierCoeff f2 k from by
          dsimp only [f1, f2]; rw [realFourierCoeff_coordPartialDeriv hsm_t i k, hsemi,
            realFourierCoeff_periodicHeatFlow hκ hta _ k, realFourierCoeff_periodicHeatFlow hκ hta
            _ k, realFourierCoeff_coordPartialDeriv (isSmoothTorus_periodicHeatFlow hκ ha2 g) i k]
          ring, sub_self]]
  change coordPartialDeriv i (coordPartialDeriv i (periodicHeatFlow κ g t)) x = _
  rw [show coordPartialDeriv i (periodicHeatFlow κ g t) = f1 from rfl, hcomm]; rfl

/-! ### Exact classical `L²` energy identity and viscous-vs-inviscid stability -/

private lemma hasDerivAt_l2NormSq_diff {a b κ t : ℝ} (ht : t ∈ Ioo a b)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu_div : IsDivergenceFree (u t)) (hu_cont : ∀ i : Fin d, Continuous fun x ↦ u t x i)
    (hu_dcont : ∀ i : Fin d, Continuous (coordPartialDeriv i fun x ↦ u t x i))
    (hu_bd : ∃ U ≥ 0, ∀ s ∈ Ioo a b, ∀ x i, |u s x i| ≤ U) {θ w : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ_dcont : ∀ i, ContinuousOn (uncurry fun s x ↦ coordPartialDeriv i (θ s) x) (Icc a b ×ˢ univ))
    (hθ_d2cont : ∀ i, ContinuousOn (uncurry fun s x ↦
      coordPartialDeriv i (coordPartialDeriv i (θ s)) x) (Icc a b ×ˢ univ))
    (hθ_diff2 : ∀ i, DifferentiableCoord i (coordPartialDeriv i (θ t)))
    (hw_cont : ContinuousOn (uncurry w) (Icc a b ×ˢ univ))
    (hw_dcont : ∀ i, ContinuousOn (uncurry fun s x ↦ coordPartialDeriv i (w s) x) (Icc a b ×ˢ univ))
    (hw_diff : ∀ i, DifferentiableCoord i (w t)) (hw_pde : ∀ s ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r ↦ w r x) (κ * laplacian (θ s) x - dotGrad (u s) (w s) x) s) :
    HasDerivAt (fun s ↦ l2NormSq (w s))
      (-2 * κ * ∑ i : Fin d, ∫ x, coordPartialDeriv i (θ t) x * coordPartialDeriv i (w t) x) t := by
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hwt := continuous_slice hw_cont ht'; have hcdθt := fun i ↦ continuous_slice (hθ_dcont i) ht'
  have hcd2θt := fun i ↦ continuous_slice (hθ_d2cont i) ht'
  have hcdwt := fun i ↦ continuous_slice (hw_dcont i) ht'
  have hlapt := continuous_laplacian_of_c2 hcd2θt
  have hdott := continuous_dotGrad_of_c1 hu_cont hcdwt
  have hRHS := classical_rhs_bound (κ := κ) hu_bd hw_dcont hθ_d2cont
  have hmain := hasDerivAt_integral_mul_slab ht hw_cont hw_cont
    ((continuous_const.mul hlapt).sub hdott) ((continuous_const.mul hlapt).sub hdott)
    hRHS hRHS hw_pde hw_pde
  rw [show (fun s ↦ ∫ x, w s x * w s x) = fun s ↦ l2NormSq (w s) from
    funext fun s ↦ by simp [l2NormSq_def, sq]] at hmain
  have hsk := integral_dotGrad_mul_of_isDivergenceFree hu_div hu_cont hu_dcont hwt hwt hw_diff
    hw_diff hcdwt hcdwt
  have h0 : (∫ x, dotGrad (u t) (w t) x * w t x) = 0 := by
    have hc : (∫ x, w t x * dotGrad (u t) (w t) x) = ∫ x, dotGrad (u t) (w t) x * w t x := by
      congr 1 with x; ring
    linarith
  have heval : (∫ x, ((κ * laplacian (θ t) x - dotGrad (u t) (w t) x) * w t x +
        w t x * (κ * laplacian (θ t) x - dotGrad (u t) (w t) x))) =
      -2 * κ * ∑ i : Fin d, ∫ x, coordPartialDeriv i (θ t) x * coordPartialDeriv i (w t) x := by
    rw [show (fun x ↦ (κ * laplacian (θ t) x - dotGrad (u t) (w t) x) * w t x +
          w t x * (κ * laplacian (θ t) x - dotGrad (u t) (w t) x)) =
        fun x ↦ (2 * κ) * (laplacian (θ t) x * w t x) - 2 * (dotGrad (u t) (w t) x * w t x) from
          funext fun x ↦ by ring,
      integral_sub (f := fun x ↦ (2 * κ) * (laplacian (θ t) x * w t x))
        (g := fun x ↦ 2 * (dotGrad (u t) (w t) x * w t x))
        (integrable_torus (continuous_const.mul (hlapt.mul hwt)))
        (integrable_torus (continuous_const.mul (hdott.mul hwt))),
      integral_const_mul, integral_const_mul, h0,
      integral_laplacian_mul hwt hθ_diff2 hw_diff hcdθt hcd2θt hcdwt]; ring
  exact heval ▸ hmain

/-- Exact `L²` energy balance for a classical periodic advection-diffusion solution driven by a
divergence-free bounded velocity on `[a, b]`. -/
theorem classical_energy_identity {a b κ : ℝ} (hab : a ≤ b)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu_div : ∀ t ∈ Ioo a b, IsDivergenceFree (u t))
    (hu_cont : ∀ t ∈ Ioo a b, ∀ i : Fin d, Continuous fun x ↦ u t x i)
    (hu_dcont : ∀ t ∈ Ioo a b, ∀ i : Fin d, Continuous (coordPartialDeriv i fun x ↦ u t x i))
    (hu_bd : ∃ U ≥ 0, ∀ t ∈ Ioo a b, ∀ x i, |u t x i| ≤ U)
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : IsClassicalPeriodicADSolution a b κ u g θ) :
    l2NormSq (θ b) + 2 * κ * (∫ s in a..b, dirichletEnergy (θ s)) = l2NormSq (θ a) := by
  obtain ⟨_, hcont, hdcont, hd2cont, hdiff, hdiff2, hpde⟩ := hθ
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ l2NormSq (θ s)) (-2 * κ * dirichletEnergy (θ t)) t := fun t ht ↦ by
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    rw [dirichletEnergy_def, show (fun x ↦ gradNormSq (θ t) x) = fun x ↦
        ∑ i : Fin d, coordPartialDeriv i (θ t) x * coordPartialDeriv i (θ t) x from
        funext fun x ↦ by simp [gradNormSq_def, sq],
      integral_finsetSum (f := fun i x ↦ coordPartialDeriv i (θ t) x *
        coordPartialDeriv i (θ t) x) Finset.univ fun i _ ↦ integrable_torus
        ((continuous_slice (hdcont i) ht').mul (continuous_slice (hdcont i) ht'))]
    exact hasDerivAt_l2NormSq_diff ht (hu_div t ht) (hu_cont t ht) (hu_dcont t ht) hu_bd
      hdcont hd2cont (hdiff2 t ht') hcont hdcont (hdiff t ht') hpde
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (by simpa [l2NormSq_def] using continuousOn_integral_torus (hcont.pow 2)) hderiv
    (((continuousOn_dirichletEnergy_slab hdcont).const_mul (-2 * κ)).intervalIntegrable_of_Icc
      (μ := volume) hab)
  rw [intervalIntegral.integral_const_mul] at hftc; linarith

/-- `L²` comparison bound between a classical viscous solution `θ` (`κ ≥ 0`) and a classical
`C¹` inviscid transport solution `θ0` driven by the same divergence-free velocity `u`. -/
theorem classical_viscous_vs_inviscid_l2_bound {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu_div : ∀ t ∈ Ioo a b, IsDivergenceFree (u t))
    (hu_cont : ∀ t ∈ Ioo a b, ∀ i : Fin d, Continuous fun x ↦ u t x i)
    (hu_dcont : ∀ t ∈ Ioo a b, ∀ i : Fin d, Continuous (coordPartialDeriv i fun x ↦ u t x i))
    (hu_bd : ∃ U ≥ 0, ∀ t ∈ Ioo a b, ∀ x i, |u t x i| ≤ U)
    {g : UnitAddTorus (Fin d) → ℝ} {θ θ0 : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : IsClassicalPeriodicADSolution a b κ u g θ)
    (hθ0_cont : ContinuousOn (uncurry θ0) (Icc a b ×ˢ univ))
    (hθ0_dcont : ∀ i : Fin d, ContinuousOn
      (uncurry fun t x ↦ coordPartialDeriv i (θ0 t) x) (Icc a b ×ˢ univ))
    (hθ0_diff : ∀ t ∈ Icc a b, ∀ i : Fin d, DifferentiableCoord i (θ0 t))
    (hθ0_pde : ∀ t ∈ Ioo a b, ∀ x : UnitAddTorus (Fin d),
      HasDerivAt (fun s ↦ θ0 s x) (-dotGrad (u t) (θ0 t) x) t) :
    l2NormSq (fun x ↦ θ b x - θ0 b x) ≤
      l2NormSq (fun x ↦ θ a x - θ0 a x) + κ * (∫ s in a..b, dirichletEnergy (θ0 s)) := by
  obtain ⟨_, hcont, hdcont, hd2cont, hdiff, hdiff2, hpde⟩ := hθ
  let w : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ θ t x - θ0 t x
  have hw_cont : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) := hcont.sub hθ0_cont
  have hw_diff : ∀ t ∈ Icc a b, ∀ i, DifferentiableCoord i (w t) :=
    fun t ht i x ↦ (hdiff t ht i x).sub (hθ0_diff t ht i x)
  have hw_dval : ∀ t ∈ Icc a b, ∀ i x, coordPartialDeriv i (w t) x =
      coordPartialDeriv i (θ t) x - coordPartialDeriv i (θ0 t) x :=
    fun t ht i x ↦ coordPartialDeriv_sub (hdiff t ht i) (hθ0_diff t ht i) x
  have hw_dcont : ∀ i, ContinuousOn (uncurry fun t x ↦ coordPartialDeriv i (w t) x)
      (Icc a b ×ˢ univ) := fun i ↦
    ((hdcont i).sub (hθ0_dcont i)).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hw_dval t ht i x
  have hw_pde : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r ↦ w r x)
      (κ * laplacian (θ s) x - dotGrad (u s) (w s) x) s := fun s hs x ↦ by
    have hdot_sub : dotGrad (u s) (w s) x = dotGrad (u s) (θ s) x - dotGrad (u s) (θ0 s) x := by
      simp only [dotGrad_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_dval s ⟨hs.1.le, hs.2.le⟩ i x]; ring
    have h1 := (hpde s hs x).sub (hθ0_pde s hs x); convert h1 using 1; rw [hdot_sub]; ring
  let R : ℝ → ℝ := fun t ↦
    -2 * κ * ∑ i : Fin d, ∫ x, coordPartialDeriv i (θ t) x * coordPartialDeriv i (w t) x
  have hR_cont : ContinuousOn R (Icc a b) := continuousOn_const.mul
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_integral_torus ((hdcont i).mul (hw_dcont i)))
  have hR_le : ∀ t ∈ Icc a b, R t ≤ κ * dirichletEnergy (θ0 t) := fun t ht ↦ by
    rw [dirichletEnergy_def, show (fun x ↦ gradNormSq (θ0 t) x) = fun x ↦
        ∑ i : Fin d, (coordPartialDeriv i (θ0 t) x) ^ 2 from funext fun x ↦ gradNormSq_def _ x,
      integral_finsetSum (f := fun i x ↦ (coordPartialDeriv i (θ0 t) x) ^ 2) Finset.univ
        fun i _ ↦ integrable_torus ((continuous_slice (hθ0_dcont i) ht).pow 2), Finset.mul_sum]
    simp only [R, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint : -2 * (∫ x, coordPartialDeriv i (θ t) x * coordPartialDeriv i (w t) x) ≤
        ∫ x, (coordPartialDeriv i (θ0 t) x) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_torus (continuous_const.mul
        ((continuous_slice (hdcont i) ht).mul (continuous_slice (hw_dcont i) ht))))
        (integrable_torus ((continuous_slice (hθ0_dcont i) ht).pow 2)) fun x ↦ by
          rw [hw_dval t ht i x]; nlinarith [sq_nonneg (coordPartialDeriv i (θ t) x -
            coordPartialDeriv i (θ0 t) x), sq_nonneg (coordPartialDeriv i (θ t) x)]
    linarith [mul_le_mul_of_nonneg_left hint hκ]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (by simpa [l2NormSq_def] using continuousOn_integral_torus (hw_cont.pow 2))
    (fun t ht ↦ hasDerivAt_l2NormSq_diff ht (hu_div t ht) (hu_cont t ht) (hu_dcont t ht) hu_bd
      hdcont hd2cont (hdiff2 t ⟨ht.1.le, ht.2.le⟩) hw_cont hw_dcont
      (hw_diff t ⟨ht.1.le, ht.2.le⟩) hw_pde) (hR_cont.intervalIntegrable_of_Icc hab)
  have hmono := intervalIntegral.integral_mono_on hab (hR_cont.intervalIntegrable_of_Icc hab)
    (((continuousOn_dirichletEnergy_slab hθ0_dcont).const_mul κ).intervalIntegrable_of_Icc
      (μ := volume) hab) hR_le
  rw [hftc, intervalIntegral.integral_const_mul] at hmono; linarith

/-! ### Identification with `periodicHeatFlow` under zero velocity -/

/-- Any classical periodic advection-diffusion solution with vanishing velocity on `(a, b)`
coincides with `periodicHeatFlow κ g (t - a)` for all `t ∈ (a, b]`. -/
theorem classical_eq_periodicHeatFlow_of_zero_vel {a b κ : ℝ} (hκ : 0 < κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hsol : IsClassicalPeriodicADSolution a b κ u g θ)
    (hu0 : ∀ t ∈ Ioo a b, ∀ x : UnitAddTorus (Fin d), u t x = 0) :
    ∀ t ∈ Ioc a b, θ t = periodicHeatFlow κ g (t - a) := by
  intro t ht; obtain ⟨hinit, hcont, hdcont, hd2cont, hdiff, hdiff2, hpde⟩ := hsol
  have hg_c : Continuous g := by
    rw [show g = θ a from funext fun x ↦ (hinit x).symm]
    exact continuous_slice hcont ⟨le_rfl, ht.1.le.trans ht.2⟩
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_c.continuousOn
  have hg_lp : MemLp g 2 volume := MemLp.of_bound hg_c.aestronglyMeasurable Mg
    (Eventually.of_forall fun x ↦ hMg x (mem_univ x))
  let w : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦ θ s x - periodicHeatFlow κ g (s - a) x
  have hle_eps : ∀ ε ∈ Ioo 0 (t - a), l2NormSq (w t) ≤ l2NormSq (w (a + ε)) := fun ε hε ↦ by
    have hcl_h := periodicHeatFlow_isClassical (a := ε) (b := t - a) hε.1 hκ g
    have hIcc : Icc (a + ε) t ⊆ Icc a b := fun s hs ↦ ⟨by linarith [hε.1, hs.1], hs.2.trans ht.2⟩
    have h_sa : ∀ s ∈ Icc (a + ε) t, s - a ∈ Icc ε (t - a) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hw_d1 : ∀ s ∈ Icc (a + ε) t, ∀ i x, coordPartialDeriv i (w s) x =
        coordPartialDeriv i (θ s) x - coordPartialDeriv i (periodicHeatFlow κ g (s - a)) x :=
      fun s hs i x ↦ coordPartialDeriv_sub (hdiff s (hIcc hs) i)
        (hcl_h.2.2.2.2.1 (s - a) (h_sa s hs) i) x
    have hw_d2 : ∀ s ∈ Icc (a + ε) t, ∀ i x, coordPartialDeriv i (coordPartialDeriv i (w s)) x =
        coordPartialDeriv i (coordPartialDeriv i (θ s)) x -
          coordPartialDeriv i (coordPartialDeriv i (periodicHeatFlow κ g (s - a))) x :=
      fun s hs i x ↦ by
        rw [show coordPartialDeriv i (w s) = _ from funext (hw_d1 s hs i)]
        exact coordPartialDeriv_sub (hdiff2 s (hIcc hs) i)
          (hcl_h.2.2.2.2.2.1 (s - a) (h_sa s hs) i) x
    have hsh : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ (p.1 - a, p.2))
        (Icc (a + ε) t ×ˢ univ) :=
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
    have hmap : MapsTo (fun p : ℝ × UnitAddTorus (Fin d) ↦ (p.1 - a, p.2))
        (Icc (a + ε) t ×ˢ univ) (Icc ε (t - a) ×ˢ univ) :=
      fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    have hcl_w : IsClassicalPeriodicADSolution (a + ε) t κ (fun _ _ ↦ 0) (w (a + ε)) w := by
      refine ⟨fun _ ↦ rfl, (hcont.mono (prod_mono hIcc subset_rfl)).sub (hcl_h.2.1.comp hsh hmap),
        fun i ↦ (((hdcont i).mono (prod_mono hIcc subset_rfl)).sub ((hcl_h.2.2.1 i).comp hsh
          hmap)).congr fun ⟨s, x⟩ ⟨hs, _⟩ ↦ hw_d1 s hs i x,
        fun i ↦ (((hd2cont i).mono (prod_mono hIcc subset_rfl)).sub ((hcl_h.2.2.2.1 i).comp hsh
          hmap)).congr fun ⟨s, x⟩ ⟨hs, _⟩ ↦ hw_d2 s hs i x,
        fun s hs i x ↦ (hdiff s (hIcc hs) i x).sub (hcl_h.2.2.2.2.1 (s - a) (h_sa s hs) i x),
        fun s hs i x ↦ by
          rw [show coordPartialDeriv i (w s) = _ from funext (hw_d1 s hs i)]
          exact (hdiff2 s (hIcc hs) i x).sub (hcl_h.2.2.2.2.2.1 (s - a) (h_sa s hs) i x),
        fun s hs x ↦ ?_⟩
      have h1 := hpde s ⟨by linarith [hε.1, hs.1], hs.2.trans_le ht.2⟩ x
      rw [show dotGrad (u s) (θ s) x = 0 from by
        simp [dotGrad_def, hu0 s ⟨by linarith [hε.1, hs.1], hs.2.trans_le ht.2⟩ x], sub_zero] at h1
      have h2 : HasDerivAt (fun r ↦ periodicHeatFlow κ g (r - a) x)
          (κ * laplacian (periodicHeatFlow κ g (s - a)) x) s := by
        simpa [Function.comp_def] using (periodicHeatFlow_hasDerivAt_time hκ
          (by linarith [hε.1, hs.1] : 0 < s - a) g x).comp s ((hasDerivAt_id s).sub_const a)
      have hlap_w : laplacian (w s) x =
          laplacian (θ s) x - laplacian (periodicHeatFlow κ g (s - a)) x := by
        simp only [laplacian_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hw_d2 s ⟨hs.1.le, hs.2.le⟩ i x
      rw [hlap_w, show dotGrad (fun _ : UnitAddTorus (Fin d) ↦ (0 : Fin d → ℝ)) (w s) x = 0
        from by simp [dotGrad_def], sub_zero, mul_sub]; exact h1.sub h2
    have hen := classical_energy_identity (by linarith [hε.2]) (fun _ _ ↦ isDivergenceFree_zero)
      (fun _ _ _ ↦ continuous_const) (fun _ _ i ↦ continuous_coordPartialDeriv_zero i)
      ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩ hcl_w
    have hnn : 0 ≤ 2 * κ * (∫ r in (a + ε)..t, dirichletEnergy (w r)) := mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [hε.2]) fun _ _ ↦ dirichletEnergy_nonneg _)
    linarith
  have hlim_θ : Tendsto (fun ε : ℝ ↦ l2NormSq (fun x ↦ θ (a + ε) x - g x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc := continuousOn_integral_torus (a := a) (b := b) (F := fun p : ℝ × UnitAddTorus
      (Fin d) ↦ (θ p.1 p.2 - g p.2) ^ 2) ((hcont.sub (hg_c.comp continuous_snd).continuousOn).pow 2)
    have hadd : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝 0) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    have h1 := (hc a ⟨le_rfl, ht.1.le.trans ht.2⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨hadd.mono_left nhdsWithin_le_nhds, by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with ε hε using
          ⟨by linarith [hε.1], by linarith [hε.2, ht.2]⟩⟩
    rw [show (∫ x : UnitAddTorus (Fin d), (θ a x - g x) ^ 2) = 0 by simp [hinit]] at h1
    simpa only [Function.comp_def, l2NormSq_def] using h1
  have hlim_w : Tendsto (fun ε : ℝ ↦ l2NormSq (w (a + ε))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hsum : Tendsto (fun ε : ℝ ↦ 2 * l2NormSq (fun x ↦ θ (a + ε) x - g x) + 2 * l2NormSq
        (fun x ↦ periodicHeatFlow κ g ε x - g x)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [mul_zero, add_zero] using (hlim_θ.const_mul 2).add
        ((tendsto_l2NormSq_periodicHeatFlow_sub_zero hκ hg_lp).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ l2NormSq_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with ε hε
    have h1 := continuous_slice (t := a + ε) hcont ⟨by linarith [hε.1], by linarith [hε.2, ht.2]⟩
    have h2 := (isSmoothTorus_periodicHeatFlow hκ hε.1 g).continuous
    have hc1 := (continuous_const (y := (2 : ℝ))).mul ((h1.sub hg_c).pow 2)
    have hc2 := (continuous_const (y := (2 : ℝ))).mul ((h2.sub hg_c).pow 2)
    simp only [l2NormSq_def, w, add_sub_cancel_left]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (f := fun x ↦ 2 * (θ (a + ε) x -
      g x) ^ 2) (g := fun x ↦ 2 * (periodicHeatFlow κ g ε x - g x) ^ 2)
      (integrable_torus hc1) (integrable_torus hc2)]
    exact integral_mono (integrable_torus ((h1.sub h2).pow 2)) (integrable_torus (hc1.add hc2))
      fun x ↦ by dsimp only; nlinarith [sq_nonneg ((θ (a + ε) x - g x) +
        (periodicHeatFlow κ g ε x - g x))]
  have hwt0 : l2NormSq (w t) = 0 := le_antisymm (ge_of_tendsto hlim_w (by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with ε hε using hle_eps ε hε))
    (l2NormSq_nonneg _)
  exact eq_of_l2NormSq_sub_eq_zero (continuous_slice hcont ⟨ht.1.le, ht.2⟩)
    (isSmoothTorus_periodicHeatFlow hκ (sub_pos.mpr ht.1) g).continuous hwt0

/-! ### Weak formulation helpers for classical and heat-flow segments -/

/-- Weak spacetime integration-by-parts identity with boundary terms for a classical periodic
advection-diffusion solution on `[a, b] × 𝕋^d`. -/
theorem classical_weak_segment_identity {a b κ T : ℝ} (hab : a ≤ b)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu_div : ∀ t ∈ Ioo a b, IsDivergenceFree (u t))
    (hu_cont : ∀ t ∈ Ioo a b, ∀ i : Fin d, Continuous fun x ↦ u t x i)
    (hu_dcont : ∀ t ∈ Ioo a b, ∀ i : Fin d, Continuous (coordPartialDeriv i fun x ↦ u t x i))
    (hu_bd : ∃ U ≥ 0, ∀ t ∈ Ioo a b, ∀ x i, |u t x i| ≤ U)
    {g : UnitAddTorus (Fin d) → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : IsClassicalPeriodicADSolution a b κ u g θ)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ)
    (hI_cont : ContinuousOn (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d), (θ t x * timeDeriv ψ t x +
      θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)) (Icc a b)) :
    (∫ t in a..b, ∫ x : UnitAddTorus (Fin d), (θ t x * timeDeriv ψ t x +
      θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)) =
      (∫ x : UnitAddTorus (Fin d), θ b x * ψ b x) -
        (∫ x : UnitAddTorus (Fin d), θ a x * ψ a x) := by
  obtain ⟨_, hcont, hdcont, hd2cont, hdiff, hdiff2, hpde⟩ := hθ
  have hψ_c := continuous_uncurry_of_continuous_lift hψ.1.continuous
  have htψ_c := continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ.1).continuous
  obtain ⟨Mtψ, hMtψ, hMtψ_bd⟩ := exists_bound_slab (a := a) (b := b) htψ_c.continuousOn
  have hRHS_bd := classical_rhs_bound (κ := κ) hu_bd hdcont hd2cont
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_integral_torus (hcont.mul hψ_c.continuousOn)) (fun t ht ↦ ?_)
    (hI_cont.intervalIntegrable_of_Icc hab)
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hθt := continuous_slice hcont ht'; have hψt := hψ.isSmoothTorus_slice t
  have htψt : Continuous (timeDeriv ψ t) := htψ_c.comp (continuous_const.prodMk continuous_id)
  have hcdθt := fun i ↦ continuous_slice (hdcont i) ht'
  have hcd2θt := fun i ↦ continuous_slice (hd2cont i) ht'
  have hlapt := continuous_laplacian_of_c2 hcd2θt
  have hdott := continuous_dotGrad_of_c1 (hu_cont t ht) hcdθt
  have hmain := hasDerivAt_integral_mul_slab ht hcont hψ_c.continuousOn
    ((continuous_const.mul hlapt).sub hdott) htψt hRHS_bd ⟨Mtψ, hMtψ, fun s hs x ↦
      hMtψ_bd s ⟨hs.1.le, hs.2.le⟩ x⟩ hpde (fun s _ x ↦
      (differentiableAt_time_of_contDiff_lift hψ.1 s x).hasDerivAt)
  have hi1 : Integrable (fun x ↦ κ * (laplacian (θ t) x * ψ t x)) volume := integrable_torus
    (continuous_const.mul (hlapt.mul hψt.continuous))
  have hi2 : Integrable (fun x ↦ dotGrad (u t) (θ t) x * ψ t x) volume := integrable_torus
    (hdott.mul hψt.continuous)
  have hi3 : Integrable (fun x ↦ θ t x * timeDeriv ψ t x) volume := integrable_torus
    (hθt.mul htψt)
  have hi4 : Integrable (fun x ↦ κ * (θ t x * laplacian (ψ t) x)) volume := integrable_torus
    (continuous_const.mul (hθt.mul (continuous_laplacian_of_c2
      fun i ↦ ((hψt.coordPartialDeriv i).coordPartialDeriv i).continuous)))
  have hi5 : Integrable (fun x ↦ θ t x * dotGrad (u t) (ψ t) x) volume := integrable_torus
    (hθt.mul (continuous_dotGrad_of_c1 (hu_cont t ht) fun i ↦ (hψt.coordPartialDeriv i).continuous))
  have heval : (∫ x, ((κ * laplacian (θ t) x - dotGrad (u t) (θ t) x) * ψ t x +
        θ t x * timeDeriv ψ t x)) = ∫ x, (θ t x * timeDeriv ψ t x +
        θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x) := by
    rw [show (fun x ↦ (κ * laplacian (θ t) x - dotGrad (u t) (θ t) x) * ψ t x +
          θ t x * timeDeriv ψ t x) = fun x ↦ (κ * (laplacian (θ t) x * ψ t x) -
          dotGrad (u t) (θ t) x * ψ t x) + θ t x * timeDeriv ψ t x from funext fun x ↦ by ring,
      show (fun x ↦ θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x +
          κ * θ t x * laplacian (ψ t) x) = fun x ↦ (κ * (θ t x * laplacian (ψ t) x) +
          θ t x * dotGrad (u t) (ψ t) x) + θ t x * timeDeriv ψ t x from funext fun x ↦ by ring,
      integral_add (f := fun x ↦ κ * (laplacian (θ t) x * ψ t x) - dotGrad (u t) (θ t) x * ψ t x)
        (g := fun x ↦ θ t x * timeDeriv ψ t x) (hi1.sub hi2) hi3,
      integral_sub (f := fun x ↦ κ * (laplacian (θ t) x * ψ t x))
        (g := fun x ↦ dotGrad (u t) (θ t) x * ψ t x) hi1 hi2,
      integral_add (f := fun x ↦ κ * (θ t x * laplacian (ψ t) x) + θ t x * dotGrad (u t) (ψ t) x)
        (g := fun x ↦ θ t x * timeDeriv ψ t x) (hi4.add hi5) hi3,
      integral_add (f := fun x ↦ κ * (θ t x * laplacian (ψ t) x))
        (g := fun x ↦ θ t x * dotGrad (u t) (ψ t) x) hi4 hi5,
      integral_const_mul, integral_const_mul, integral_mul_laplacian hθt hψt.continuous
        (hdiff2 t ht') (fun i ↦ (hψt.coordPartialDeriv i).differentiableCoord i) (hdiff t ht')
        (fun i ↦ hψt.differentiableCoord i) hcdθt (fun i ↦ (hψt.coordPartialDeriv i).continuous)
        hcd2θt (fun i ↦ ((hψt.coordPartialDeriv i).coordPartialDeriv i).continuous),
      integral_dotGrad_mul_of_isDivergenceFree (hu_div t ht) (hu_cont t ht) (hu_dcont t ht) hθt
        hψt.continuous (hdiff t ht') (fun i ↦ hψt.differentiableCoord i) hcdθt
        (fun i ↦ (hψt.coordPartialDeriv i).continuous)]; ring
  rwa [heval] at hmain

private lemma continuous_laplacian_macroTest {T : ℝ} {ψ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hψ : IsMacroTestFunction T ψ) : Continuous (uncurry fun t x ↦ laplacian (ψ t) x) := by
  rw [show (uncurry fun t x ↦ laplacian (ψ t) x) = fun p : ℝ × UnitAddTorus (Fin d) ↦
      ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i (ψ p.1)) p.2 from
    funext fun ⟨t, x⟩ ↦ laplacian_def (ψ t) x]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_uncurry_of_continuous_lift
    (ψ := fun t x ↦ coordPartialDeriv i (coordPartialDeriv i (ψ t)) x)
    (contDiff_lift_coordPartialDeriv (ψ := fun t x ↦ coordPartialDeriv i (ψ t) x)
      (contDiff_lift_coordPartialDeriv hψ.1 i) i).continuous

/-- Weak spacetime integration-by-parts identity with boundary terms for `periodicHeatFlow`
on `[0, T₀] × 𝕋^d` with `L²` initial data `θ₀`. -/
theorem heatFlow_weak_segment_identity {κ T₀ T : ℝ} (hκ : 0 < κ) (hT₀ : 0 < T₀)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ 2 volume)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ x : UnitAddTorus (Fin d),
      (periodicHeatFlow κ θ₀ t x * timeDeriv ψ t x +
        κ * periodicHeatFlow κ θ₀ t x * laplacian (ψ t) x)) volume 0 T₀ ∧
    (∫ t in (0 : ℝ)..T₀, ∫ x : UnitAddTorus (Fin d),
      (periodicHeatFlow κ θ₀ t x * timeDeriv ψ t x +
        κ * periodicHeatFlow κ θ₀ t x * laplacian (ψ t) x)) =
      (∫ x : UnitAddTorus (Fin d), periodicHeatFlow κ θ₀ T₀ x * ψ T₀ x) -
        (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x) := by
  have hψ_c := continuous_uncurry_of_continuous_lift hψ.1.continuous
  have htψ_c := continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ.1).continuous
  have hlapψ_c := continuous_laplacian_macroTest hψ
  obtain ⟨Mψ, hMψ, hMψ_bd⟩ := exists_bound_slab (a := 0) (b := T₀) hψ_c.continuousOn
  obtain ⟨Mtψ, _, hMtψ_bd⟩ := exists_bound_slab (a := 0) (b := T₀) htψ_c.continuousOn
  obtain ⟨Mlap, _, hMlap_bd⟩ := exists_bound_slab (a := 0) (b := T₀) hlapψ_c.continuousOn
  let I : ℝ → ℝ := fun t ↦ ∫ x, (periodicHeatFlow κ θ₀ t x * timeDeriv ψ t x +
      κ * periodicHeatFlow κ θ₀ t x * laplacian (ψ t) x)
  have hI_cont : ∀ ε > 0, ε ≤ T₀ → ContinuousOn I (Icc ε T₀) := fun ε hε _ ↦ by
    have hhf := (continuousOn_periodicHeatFlow hκ θ₀).mono
      (prod_mono (fun t (ht : t ∈ Icc ε T₀) ↦ lt_of_lt_of_le hε ht.1) subset_rfl)
    exact continuousOn_integral_torus ((hhf.mul htψ_c.continuousOn).add
      ((continuousOn_const.mul hhf).mul hlapψ_c.continuousOn))
  have hI_cont_Ioc : ContinuousOn I (Ioc 0 T₀) := fun t ht ↦
    ((hI_cont (t / 2) (by linarith [ht.1]) (by linarith [ht.1, ht.2])) t
      ⟨by linarith [ht.1], ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioi (t / 2),
        isOpen_Ioi, mem_Ioi.mpr (by linarith [ht.1]), fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.2⟩⟩)
  have hI_ii : IntervalIntegrable I volume 0 T₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀.le).mpr <| Integrable.mono'
      (integrableOn_const (C := (Mtψ + |κ| * Mlap) * (1 + l2NormSq θ₀)) measure_Ioc_lt_top.ne)
      (hI_cont_Ioc.aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          refine (norm_integral_le_of_sq_bound (isSmoothTorus_periodicHeatFlow hκ ht.1
            θ₀).continuous fun x ↦ ?_).trans (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (l2NormSq_periodicHeatFlow_le hκ ht.1 hθ₀)) (by positivity))
          rw [Real.norm_eq_abs]; have habs := abs_weak_integrand_le (periodicHeatFlow κ θ₀ t x)
            (timeDeriv ψ t x) 0 (laplacian (ψ t) x) κ
          simp only [mul_zero, add_zero, abs_zero] at habs; exact habs.trans (by
            simpa only [mul_comm (Mtψ + |κ| * Mlap)] using mul_le_mul (abs_le_one_add_sq _)
              (add_le_add (hMtψ_bd t ⟨ht.1.le, ht.2⟩ x) (mul_le_mul_of_nonneg_left
                (hMlap_bd t ⟨ht.1.le, ht.2⟩ x) (abs_nonneg _))) (by positivity) (by positivity)))
  refine ⟨hI_ii, ?_⟩
  have hlhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..T₀, I t) (nhdsWithin 0 (Ioi 0))
      (nhds (∫ t in (0 : ℝ)..T₀, I t)) := by
    have hc : ContinuousOn (fun ε : ℝ ↦ -∫ t in T₀..ε, I t) (Icc 0 T₀) :=
      (intervalIntegral.continuousOn_primitive_interval' hI_ii right_mem_uIcc).neg.mono
        (by rw [uIcc_of_le hT₀.le])
    have htnd := (hc 0 ⟨le_rfl, hT₀.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT hT₀] with ε hε using ⟨hε.1.le, hε.2.le⟩))
    simpa only [← intervalIntegral.integral_symm] using htnd
  have hrhs : Tendsto (fun ε : ℝ ↦ ∫ x, periodicHeatFlow κ θ₀ ε x * ψ ε x)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ x, θ₀ x * ψ 0 x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; have hθ₀_int := hθ₀.integrable one_le_two
    have hlim0 : Tendsto (fun ε : ℝ ↦ Mψ * Real.sqrt (l2NormSq fun x ↦ periodicHeatFlow κ θ₀ ε x
        - θ₀ x) + (Mtψ * ∫ x, |θ₀ x|) * ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 := ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_l2NormSq_periodicHeatFlow_sub_zero hκ hθ₀)).const_mul Mψ
      have h2 := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (Mtψ * ∫ x, |θ₀ x|)
      simpa only [Function.comp_def, id_eq, Real.sqrt_zero, mul_zero, add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
    filter_upwards [Ioo_mem_nhdsGT hT₀] with ε hεT
    have hψε_c := (hψ.isSmoothTorus_slice ε).continuous
    have h2 : |(∫ x, θ₀ x * ψ ε x) - ∫ x, θ₀ x * ψ 0 x| ≤ (Mtψ * ∫ x, |θ₀ x|) * ε := by
      rw [← integral_sub (integrable_mul_of_bdd hθ₀_int hψε_c (hMψ_bd ε ⟨hεT.1.le, hεT.2.le⟩))
          (integrable_mul_of_bdd hθ₀_int (hψ.isSmoothTorus_slice 0).continuous
            (hMψ_bd 0 ⟨le_rfl, hT₀.le⟩)),
        show (fun x ↦ θ₀ x * ψ ε x - θ₀ x * ψ 0 x) = fun x ↦ θ₀ x * (ψ ε x - ψ 0 x) from
          funext fun x ↦ by ring]
      refine (abs_integral_mul_le hθ₀_int (C := Mtψ * ε) fun x ↦ ?_).trans_eq (by ring)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ ψ s x) (s := Icc 0 ε)
        (fun s _ ↦ differentiableAt_time_of_contDiff_lift hψ.1 s x)
        (fun s hs ↦ by
          change ‖timeDeriv ψ s x‖ ≤ Mtψ
          simpa [Real.norm_eq_abs] using hMtψ_bd s ⟨hs.1, hs.2.trans hεT.2.le⟩ x)
        (convex_Icc 0 ε) ⟨le_rfl, hεT.1.le⟩ ⟨hεT.1.le, le_rfl⟩
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hεT.1] using hmvt
    rw [Real.norm_eq_abs]; exact (abs_sub_le _ _ _).trans (add_le_add
      (abs_integral_sub_mul_le ((isSmoothTorus_periodicHeatFlow hκ hεT.1 θ₀).memLp 2) hθ₀ hψε_c
        hMψ (hMψ_bd ε ⟨hεT.1.le, hεT.2.le⟩)) h2)
  refine tendsto_nhds_unique hlhs ((tendsto_const_nhds.sub hrhs).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hT₀] with ε hε
  have hcl_id := classical_weak_segment_identity hε.2.le (u := fun _ _ ↦ 0)
    (fun _ _ ↦ isDivergenceFree_zero) (fun _ _ _ ↦ continuous_const)
    (fun _ _ i ↦ continuous_coordPartialDeriv_zero i) ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
    (periodicHeatFlow_isClassical hε.1 hκ θ₀) hψ
    (by
      have hic := hI_cont ε hε.1 hε.2.le
      simpa only [I, dotGrad_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero] using hic)
  simpa only [I, dotGrad_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    using hcl_id.symm

/-! ### Smooth temporal cutoff and piecewise-C¹ velocity truncation -/

private lemma continuous_coordPartialDeriv_of_contDiff_lift
    {f : ℝ → UnitAddTorus (Fin d) → ℝ} (i : Fin d) (t : ℝ)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ f p.1 (mk p.2))) :
    Continuous (coordPartialDeriv i (f t)) := by
  refine isOpenQuotientMap_mk.continuous_comp_iff.mp ?_
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f t (mk (eucToPiCLM z))
  have hg : ContDiff ℝ 1 g := hcd.comp (contDiff_const.prodMk eucToPiCLM.contDiff)
  rw [show ((coordPartialDeriv i (f t)) ∘ mk) =
      fun y ↦ fderiv ℝ g (piToEucCLM y) (EuclideanSpace.single i 1) from by
    ext y
    have hcomp := (hg.differentiable (by simp)
      (piToEucCLM y + (0 : ℝ) • EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (piToEucCLM y)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))))
    have heq : (g ∘ fun s : ℝ ↦ piToEucCLM y + s • EuclideanSpace.single i (1 : ℝ)) =
        fun s : ℝ ↦ f t (coordTranslate (mk y) i s) := by
      ext s; simp only [Function.comp_def, g, coordTranslate_mk]; congr 2; ext j
      simp only [eucToPiCLM_apply, PiLp.add_apply, PiLp.smul_apply, piToEucCLM_apply,
        EuclideanSpace.single, Pi.add_apply, smul_eq_mul]
      by_cases h : j = i <;> simp [h]
    change coordPartialDeriv i (f t) (mk y) = _; rw [coordPartialDeriv_def, ← heq]
    have hderiv := hcomp.deriv; simp only [zero_smul, add_zero, zero_add, one_smul] at hderiv
    exact hderiv]
  exact ((hg.continuous_fderiv (by simp)).comp piToEucCLM.continuous).clm_apply continuous_const
private lemma isDivergenceFree_smul (c : ℝ) {w : UnitAddTorus (Fin d) → Fin d → ℝ}
    (hw : IsDivergenceFree w) : IsDivergenceFree (fun x ↦ c • w x) := by
  rw [isDivergenceFree_iff] at hw ⊢
  refine ⟨fun i x ↦ by simpa [Pi.smul_apply, smul_eq_mul] using (hw.1 i x).const_mul c, fun x ↦ ?_⟩
  rw [div_def, show (∑ i : Fin d, coordPartialDeriv i (fun y ↦ (c • w y) i) x) = c * div w x from by
    rw [div_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coordPartialDeriv_def, coordPartialDeriv_def]
      exact ((hw.1 i x).hasDerivAt.const_mul c).deriv, hw.2 x, mul_zero]
private noncomputable def smoothPlateau (a p q b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (p - a)) * Real.smoothTransition ((b - t) / (b - q))
private lemma smoothPlateau_eq_one {a p q b t : ℝ} (hap : a < p) (hqb : q < b)
    (ht : t ∈ Icc p q) : smoothPlateau a p q b t = 1 := by
  simp [smoothPlateau, Real.smoothTransition.one_of_one_le (x := (t - a) / (p - a))
      ((one_le_div (sub_pos.mpr hap)).mpr (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le (x := (b - t) / (b - q))
      ((one_le_div (sub_pos.mpr hqb)).mpr (by linarith [ht.2]))]
private noncomputable def cutVel (a p q b : ℝ) (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  if t ∈ Ioo a b then smoothPlateau a p q b t • u t x else 0
private lemma contDiff_cutVel {A a p q b B : ℝ} (hA : A < a) (hap : a < p) (_ : p ≤ q)
    (hqb : q < b) (hbB : b < B) {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 1 (fun pt : ℝ × (Fin d → ℝ) ↦ u pt.1 (mk pt.2) i) (Ioo A B ×ˢ univ))
    (i : Fin d) : ContDiff ℝ 1 (fun pt : ℝ × (Fin d → ℝ) ↦ cutVel a p q b u pt.1 (mk pt.2) i) := by
  rw [contDiff_iff_contDiffAt]; intro ⟨t, y⟩
  have hnb : ∀ S : Set ℝ, IsOpen S → t ∈ S → (S ×ˢ (univ : Set (Fin d → ℝ))) ∈ 𝓝 (t, y) :=
    fun S hS ht ↦ (hS.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩
  by_cases h1 : t < a
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hnb (Iio a) isOpen_Iio h1] with ⟨r, z⟩ ⟨hr, _⟩
    simp [cutVel, show r ∉ Ioo a b from fun h ↦ absurd h.1 (not_lt.mpr (hr : r < a).le)]
  · push Not at h1; by_cases h2 : t < B
    · have hm := hnb (Ioo A B) isOpen_Ioo ⟨hA.trans_le h1, h2⟩
      have hcd : ContDiff ℝ 1 (smoothPlateau a p q b) :=
        (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const
          (p - a))).mul (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const (b - q)))
      refine (((hcd.comp contDiff_fst).contDiffAt).mul ((hu i).contDiffAt hm)).congr_of_eventuallyEq
        ?_
      filter_upwards [hm] with ⟨r, z⟩ _; by_cases hr : r ∈ Ioo a b
      · simp [cutVel, hr]
      · rcases le_or_gt r a with hta | hta
        · simp [cutVel, hr, smoothPlateau,
            Real.smoothTransition.zero_of_nonpos (x := (r - a) / (p - a))
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hap).le)]
        · have : b ≤ r := by by_contra hlt; push Not at hlt; exact hr ⟨hta, hlt⟩
          simp [cutVel, hr, smoothPlateau,
            Real.smoothTransition.zero_of_nonpos (x := (b - r) / (b - q))
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hqb).le)]
    · push Not at h2; refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnb (Ioi b) isOpen_Ioi (hbB.trans_le h2)] with ⟨r, z⟩ ⟨hr, _⟩
      simp [cutVel, show r ∉ Ioo a b from fun h ↦ absurd h.2 (not_lt.mpr (hr : b < r).le)]
private noncomputable def cutVelTwo (a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ : ℝ)
    (u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  cutVel a₁ p₁ q₁ b₁ u t x + cutVel a₂ p₂ q₂ b₂ u t x
private lemma cutVelTwo_spec {A₁ a₁ p₁ q₁ b₁ B₁ A₂ a₂ p₂ q₂ b₂ B₂ U : ℝ}
    (hA1 : A₁ < a₁) (ha1p1 : a₁ < p₁) (hp1q1 : p₁ ≤ q₁) (hq1b1 : q₁ < b₁) (hb1B1 : b₁ < B₁)
    (hb1a2 : b₁ ≤ a₂) (hA2 : A₂ < a₂) (ha2p2 : a₂ < p₂) (hp2q2 : p₂ ≤ q₂) (hq2b2 : q₂ < b₂)
    (hb2B2 : b₂ < B₂) (hU : 0 ≤ U) {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hdiv : ∀ t ∈ Ioo A₁ B₁ ∪ Ioo A₂ B₂, IsDivergenceFree (u t))
    (hu1 : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i) (Ioo A₁ B₁ ×ˢ univ))
    (hu2 : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i) (Ioo A₂ B₂ ×ˢ univ))
    (hbd : ∀ t ∈ Ioo A₁ B₁ ∪ Ioo A₂ B₂, ∀ x, ‖u t x‖ ≤ U) :
    (∀ i, ContDiff ℝ 1
      (fun p : ℝ × (Fin d → ℝ) ↦ cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u p.1 (mk p.2) i)) ∧
    (∀ t, IsDivergenceFree (cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t)) ∧
    (∀ t x i, |cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t x i| ≤ U) ∧
    (∀ t ∈ Icc p₁ q₁, ∀ x, cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t x = u t x) ∧
    (∀ t ∈ Icc p₂ q₂, ∀ x, cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t x = u t x) := by
  have hnn : ∀ a p q b r, 0 ≤ smoothPlateau a p q b r := fun _ _ _ _ _ ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hl1 : ∀ a p q b r, smoothPlateau a p q b r ≤ 1 := fun _ _ _ _ _ ↦ by
    simpa [smoothPlateau] using mul_le_mul (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one
  refine ⟨fun i ↦ (contDiff_cutVel hA1 ha1p1 hp1q1 hq1b1 hb1B1 hu1 i).add
      (contDiff_cutVel hA2 ha2p2 hp2q2 hq2b2 hb2B2 hu2 i), fun t ↦ ?_,
    fun t x i ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hv : IsDivergenceFree (cutVel a₁ p₁ q₁ b₁ u t) := by
      unfold cutVel; split_ifs with h
      exacts [isDivergenceFree_smul _ (hdiv t (Or.inl ⟨hA1.trans h.1, h.2.trans hb1B1⟩)),
        isDivergenceFree_zero]
    have hw : IsDivergenceFree (cutVel a₂ p₂ q₂ b₂ u t) := by
      unfold cutVel; split_ifs with h
      exacts [isDivergenceFree_smul _ (hdiv t (Or.inr ⟨hA2.trans h.1, h.2.trans hb2B2⟩)),
        isDivergenceFree_zero]
    rw [isDivergenceFree_iff] at hv hw ⊢
    refine ⟨fun i x ↦ (hv.1 i x).add (hw.1 i x), fun x ↦ ?_⟩
    rw [div_def, show (∑ i, coordPartialDeriv i (fun y ↦ (cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t y)
        i) x) = div (cutVel a₁ p₁ q₁ b₁ u t) x + div (cutVel a₂ p₂ q₂ b₂ u t) x from by
      simp only [cutVelTwo, Pi.add_apply, div_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordPartialDeriv_def, coordPartialDeriv_def, coordPartialDeriv_def]
      exact ((hv.1 i x).hasDerivAt.add (hw.1 i x).hasDerivAt).deriv, hv.2 x, hw.2 x, add_zero]
  · have hle : |cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t x i| ≤
        ‖cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (cutVelTwo a₁ p₁ q₁ b₁ a₂ p₂ q₂ b₂ u t x) i
    refine hle.trans ?_; unfold cutVelTwo cutVel; split_ifs with h1 h2 h2'
    · linarith [h1.2, h2.1, hb1a2]
    · rw [add_zero, norm_smul, Real.norm_of_nonneg (hnn _ _ _ _ _)]
      simpa using mul_le_mul (hl1 _ _ _ _ _)
        (hbd t (Or.inl ⟨hA1.trans h1.1, h1.2.trans hb1B1⟩) x) (norm_nonneg _) zero_le_one
    · rw [zero_add, norm_smul, Real.norm_of_nonneg (hnn _ _ _ _ _)]
      simpa using mul_le_mul (hl1 _ _ _ _ _)
        (hbd t (Or.inr ⟨hA2.trans h2'.1, h2'.2.trans hb2B2⟩) x) (norm_nonneg _) zero_le_one
    · simpa using hU
  · have h1 : t ∈ Ioo a₁ b₁ := ⟨ha1p1.trans_le ht.1, ht.2.trans_lt hq1b1⟩
    have h2 : t ∉ Ioo a₂ b₂ := fun h ↦ by linarith [h1.2, h.1, hb1a2]
    simp [cutVelTwo, cutVel, h1, h2, smoothPlateau_eq_one ha1p1 hq1b1 ht]
  · have h1 : t ∉ Ioo a₁ b₁ := fun h ↦ by linarith [h.2, hb1a2, ha2p2, ht.1]
    simp [cutVelTwo, cutVel, h1, show t ∈ Ioo a₂ b₂ from ⟨ha2p2.trans_le ht.1,
      ht.2.trans_lt hq2b2⟩, smoothPlateau_eq_one ha2p2 hq2b2 ht]

/-! ### Positive-time C¹ exhaustion and weak energy convergence -/

private noncomputable def exhaustL (α β : ℝ) (n : ℕ) : ℝ := α + ((β - α) / 2) * ((n : ℝ) + 2)⁻¹
private noncomputable def exhaustR (α β : ℝ) (n : ℕ) : ℝ := β - ((β - α) / 2) * ((n : ℝ) + 2)⁻¹
private lemma inv_add_two_anti : StrictAnti (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) := fun m n hmn ↦
  (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith [Nat.cast_lt (α := ℝ).mpr hmn])
private lemma inv_add_two_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
private lemma exhaustL_gt {α β : ℝ} (hαβ : α < β) (n : ℕ) : α < exhaustL α β n :=
  lt_add_of_pos_right α (mul_pos (half_pos (sub_pos.mpr hαβ)) (inv_pos.mpr (by positivity)))
private lemma exhaustR_lt {α β : ℝ} (hαβ : α < β) (n : ℕ) : exhaustR α β n < β :=
  sub_lt_self β (mul_pos (half_pos (sub_pos.mpr hαβ)) (inv_pos.mpr (by positivity)))
private lemma exhaustL_anti {α β : ℝ} (hαβ : α < β) : StrictAnti (exhaustL α β) := fun m n hmn ↦ by
  have := mul_lt_mul_of_pos_left (inv_add_two_anti hmn) (half_pos (sub_pos.mpr hαβ))
  dsimp only [exhaustL]; linarith
private lemma exhaustR_mono {α β : ℝ} (hαβ : α < β) : StrictMono (exhaustR α β) := fun m n hmn ↦ by
  have := mul_lt_mul_of_pos_left (inv_add_two_anti hmn) (half_pos (sub_pos.mpr hαβ))
  dsimp only [exhaustR]; linarith
private lemma exhaustL_le_exhaustR {α β : ℝ} (hαβ : α < β) (n : ℕ) :
    exhaustL α β n ≤ exhaustR α β n :=
  ((exhaustL_anti hαβ).antitone (Nat.zero_le n)).trans ((by
    dsimp only [exhaustL, exhaustR]; norm_num; linarith :
      exhaustL α β 0 ≤ exhaustR α β 0).trans ((exhaustR_mono hαβ).monotone (Nat.zero_le n)))
private lemma exhaustR_tendsto {α β : ℝ} : Tendsto (exhaustR α β) atTop (nhds β) := by
  have h := (tendsto_const_nhds (x := β)).sub (inv_add_two_lim.const_mul ((β - α) / 2))
  rwa [mul_zero, sub_zero] at h
private lemma mem_Icc_exhaust_of_mem_Ioo {α β t : ℝ} (hαβ : α < β) (ht : t ∈ Ioo α β) :
    ∃ m : ℕ, t ∈ Icc (exhaustL α β m) (exhaustR α β m) := by
  have hL : Tendsto (exhaustL α β) atTop (nhds α) := by
    have h := (tendsto_const_nhds (x := α)).add (inv_add_two_lim.const_mul ((β - α) / 2))
    rwa [mul_zero, add_zero] at h
  obtain ⟨m₁, hm₁⟩ := (hL.eventually (Iio_mem_nhds ht.1)).exists
  obtain ⟨m₂, hm₂⟩ := (exhaustR_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
  exact ⟨max m₁ m₂, ((exhaustL_anti hαβ).antitone (le_max_left _ _)).trans hm₁.le,
    hm₂.le.trans ((exhaustR_mono hαβ).monotone (le_max_right _ _))⟩
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime in
private noncomputable def restrictRightSol {a b c κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (hac : a < c) (hcb : c ≤ b) :
    PeriodicParabolicSol d a c κ hac u g₀ where
  lift := restrictL le_rfl (by linarith) (sub_pos.mpr hac) S.lift
  periodic z p := by
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [restrictL_apply, restrictL_apply, slabSpaceMap_slabMk,
      inclusion_slabMk, inclusion_slabMk, ← slabSpaceMap_slabMk]; exact S.periodic z _
  init x := by rw [restrictL_apply, inclusion_slabMk]; exact S.init x
  pde p := by
    have hpde := S.pde (inclusion (slab_subset_slab le_rfl (by linarith)) p)
    simp only [timeDerivL_restrictL, spatialSecondFDerivL_restrictL, spatialFDerivL_restrictL]
    rwa [show (slabTime (inclusion (slab_subset_slab le_rfl (by linarith)) p) : ℝ) =
        slabTime p by simp [coe_slabTime]] at hpde
open TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime in
private lemma restrictRightSol_toTorus {a b c κ : ℝ} {hab : a < b}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g₀ : UnitAddTorus (Fin d) → ℝ}
    (S : PeriodicParabolicSol d a b κ hab u g₀) (hac : a < c) (hcb : c ≤ b)
    {t : ℝ} (ht : t ∈ Icc a c) (x : UnitAddTorus (Fin d)) :
    (restrictRightSol S hac hcb).toTorus t x = S.toTorus t x := by
  obtain ⟨y, rfl⟩ := surjective_mk x
  rw [PeriodicParabolicSol.toTorus_mk, PeriodicParabolicSol.toTorus_mk]
  change restrictL le_rfl (by linarith) (sub_pos.mpr hac) S.lift _ = _
  rw [restrictL_apply, Set.projIcc_of_mem (sub_pos.mpr hac).le ⟨by linarith [ht.1],
      by linarith [ht.2]⟩, Set.projIcc_of_mem (sub_pos.mpr hab).le
      ⟨by linarith [ht.1], by linarith [ht.2, hcb]⟩, inclusion_slabMk]
private lemma isClassicalPeriodicADSolution_shift {a b κ : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {g : UnitAddTorus (Fin d) → ℝ}
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ} (hθ : IsClassicalPeriodicADSolution a b κ u g θ) :
    IsClassicalPeriodicADSolution 0 (b - a) κ (fun s ↦ u (a + s)) g (fun s ↦ θ (a + s)) := by
  obtain ⟨hinit, hcont, hdcont, hd2cont, hdiff, hdiff2, hpde⟩ := hθ
  have hsh : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ (a + p.1, p.2))
      (Icc 0 (b - a) ×ˢ univ) :=
    ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
  have hmap : MapsTo (fun p : ℝ × UnitAddTorus (Fin d) ↦ (a + p.1, p.2))
      (Icc 0 (b - a) ×ˢ univ) (Icc a b ×ˢ univ) :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  refine ⟨fun x ↦ by simpa using hinit x, hcont.comp hsh hmap, fun i ↦ (hdcont i).comp hsh hmap,
    fun i ↦ (hd2cont i).comp hsh hmap, fun s hs i ↦ hdiff (a + s)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ i, fun s hs i ↦ hdiff2 (a + s)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ i, fun s hs x ↦ by
      simpa [Function.comp_def] using (hpde (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        x).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))⟩
private lemma exists_c1_exhaustion_Ioo {α β a₀ b₀ κ M : ℝ}
    (ha₀ : a₀ ≤ α) (hαβ : α < β) (hb₀ : β ≤ b₀) (hκ : 0 < κ)
    {uN : ℕ → ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (huN_cd : ∀ n i, ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ uN n p.1 (mk p.2) i))
    (hu_agree : ∀ m k, m ≤ k →
      ∀ t ∈ Icc (exhaustL α β m) (exhaustR α β m), ∀ x, uN k t x = uN m t x)
    {gN : ℕ → UnitAddTorus (Fin d) → ℝ}
    (S : ∀ n, PeriodicParabolicSol d a₀ b₀ κ (ha₀.trans_lt (hαβ.trans_le hb₀)) (uN n) (gN n))
    (hS_bd : ∀ n t x, |(S n).toTorus t x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (θLim : ℝ → UnitAddTorus (Fin d) → ℝ), StrictMono φ ∧
      (∀ t ∈ Ioo α β, Continuous (θLim t) ∧
        ∀ i : Fin d, DifferentiableCoord i (θLim t) ∧ Continuous (coordPartialDeriv i (θLim t))) ∧
      (∀ t ∈ Ioo α β, ∀ x : UnitAddTorus (Fin d),
        Tendsto (fun k ↦ (S (φ k)).toTorus t x) atTop (nhds (θLim t x)) ∧
        ∀ i : Fin d, Tendsto (fun k ↦ coordPartialDeriv i ((S (φ k)).toTorus t) x) atTop
          (nhds (coordPartialDeriv i (θLim t) x))) := by
  let p := exhaustL α β; let q := exhaustR α β
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    ∃ (fLim : ℝ → UnitAddTorus (Fin d) → ℝ) (gLim : Fin d → ℝ → UnitAddTorus (Fin d) → ℝ),
      ContinuousOn (uncurry fLim) (Icc (p m) (q m) ×ˢ univ) ∧
      (∀ i, ContinuousOn (uncurry (gLim i)) (Icc (p m) (q m) ×ˢ univ)) ∧
      (∀ t ∈ Icc (p m) (q m), ∀ i, DifferentiableCoord i (fLim t) ∧
        coordPartialDeriv i (fLim t) = gLim i t) ∧ (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
        ∀ t ∈ Icc (p m) (q m), ∀ x, |(S (ψ k)).toTorus t x - fLim t x| < ε ∧
        ∀ i, |coordPartialDeriv i ((S (ψ k)).toTorus t) x - gLim i t x| < ε)
  have hstep : ∀ m ψ, StrictMono ψ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P m (ψ ∘ σ) := fun m ψ hψ ↦ by
    have hat₁ := (ha₀.trans_lt (exhaustL_gt hαβ (m + 1))).le
    have hqm := (exhaustR_lt hαβ (m + 1)).le.trans hb₀
    have hpm := exhaustL_anti hαβ (Nat.lt_succ_self m); have hqm_lt :=
      exhaustR_mono hαβ (Nat.lt_succ_self m)
    have ht₁b : p (m + 1) < q (m + 1) := hpm.trans_le ((exhaustL_le_exhaustR hαβ m).trans hqm_lt.le)
    have ha₀q := hat₁.trans_lt ht₁b
    obtain ⟨B, hB0, hB⟩ := exists_positiveTime_holder_bound (a := a₀) (t₁ := p (m + 1))
      (b := q (m + 1)) (δ := p m - p (m + 1)) (M := M) hat₁ ht₁b (sub_pos.mpr hpm)
      (by linarith [exhaustL_le_exhaustR hαβ m]) hκ (huN_cd (m + 1))
    let S' : ∀ k : ℕ, PeriodicParabolicSol d a₀ (q (m + 1)) κ (hat₁.trans_lt ht₁b) (uN (ψ
      (k + m + 1))) (gN (ψ (k + m + 1))) := fun k ↦ restrictRightSol (S (ψ (k + m + 1)))
      (hat₁.trans_lt ht₁b) hqm
    let hres := fun k ↦ hB (S' k) (fun t ht x ↦ hu_agree (m + 1) (ψ (k + m + 1))
        ((by omega : m + 1 ≤ k + m + 1).trans (hψ.id_le _)) t ht x)
      (fun t ht x ↦ by rw [restrictRightSol_toTorus _ ha₀q hqm ht x]; exact hS_bd _ t x)
    let heq : ∀ k, ∀ t ∈ Icc (p m) (q m), (S' k).toTorus t = (S (ψ (k + m + 1))).toTorus t :=
      fun k t ht ↦ funext fun x ↦ restrictRightSol_toTorus _ ha₀q hqm
        ⟨(ha₀.trans_lt (exhaustL_gt hαβ m)).le.trans ht.1, ht.2.trans hqm_lt.le⟩ x
    have hhold : ∀ k, ∀ t s : ℝ, t ∈ Icc (p m) (q m) → s ∈ Icc (p m) (q m) →
        ∀ x y : EuclideanSpace ℝ (Fin d), |(S (ψ (k + m + 1))).toTorus t (mk (eucToPiCLM x)) -
            (S (ψ (k + m + 1))).toTorus s (mk (eucToPiCLM y))| ≤ B * (dist x y + Real.sqrt
            (dist t s)) ^ (halfNN : ℝ) ∧
              ∀ i : Fin d, |coordPartialDeriv i ((S (ψ (k + m + 1))).toTorus
            t) (mk (eucToPiCLM x)) - coordPartialDeriv i ((S (ψ (k + m + 1))).toTorus s)
            (mk (eucToPiCLM y))| ≤ B * (dist x y + Real.sqrt (dist t s)) ^ (halfNN : ℝ) :=
      fun k t s ht hs x y ↦ by
        rw [← heq k t ht, ← heq k s hs]; exact (hres k).2 t s ⟨by linarith [ht.1],
          ht.2.trans hqm_lt.le⟩ ⟨by linarith [hs.1], hs.2.trans hqm_lt.le⟩ x y
    obtain ⟨σ₀, fLim, gLim, hσ₀, hf_c, hg_c, hfd, hunif⟩ := exists_uniform_c1_subseq_on_torus_slab
      (a := p m) (b := q m) hB0 (fun k ↦ (S (ψ (k + m + 1))).toTorus) (fun k ↦ (S (ψ
      (k + m + 1))).continuous_toTorus.continuousOn) (fun k t _ i ↦ (S (ψ
      (k + m + 1))).differentiableCoord t i) (fun k i ↦ ((S (ψ
      (k + m + 1))).continuous_coordPartialDeriv i).continuousOn) (fun k t ht x ↦ by
        rw [← heq k t ht]; exact (hres k).1 t ⟨by linarith [ht.1], ht.2.trans hqm_lt.le⟩ x) hhold
    exact ⟨fun k ↦ σ₀ k + m + 1, (hσ₀.add_const m).add_const 1, fLim, gLim, hf_c, hg_c, hfd, hunif⟩
  have hsub : ∀ (m : ℕ) (ψ₁ ψ₂ : ℕ → ℕ), P m ψ₁ → (∃ h : ℕ → ℕ, (∀ k, k ≤ h k) ∧
      ∀ k, ψ₂ k = ψ₁ (h k)) → P m ψ₂ := fun m ψ₁ ψ₂ ⟨f, g, hf, hg, hd, hu⟩ ⟨h, hh, heq⟩ ↦
    ⟨f, g, hf, hg, hd, fun ε hε ↦ by obtain ⟨N, hN⟩ := hu ε hε; exact ⟨N, fun k hk t ht x ↦ by
      rw [heq k]; exact hN (h k) (hk.trans (hh k)) t ht x⟩⟩
  obtain ⟨φ, hφ_mono, hφ_P⟩ := exists_diagonal_subseq hstep hsub
  let fLim := fun m ↦ (hφ_P m).choose; let gLim := fun m ↦ (hφ_P m).choose_spec.choose
  have hφ_unif : ∀ m, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc (p m) (q m), ∀ x,
      |(S (φ k)).toTorus t x - fLim m t x| < ε ∧
      ∀ i, |coordPartialDeriv i ((S (φ k)).toTorus t) x - gLim m i t x| < ε := fun m ε hε ↦ by
    obtain ⟨N, hN⟩ := (hφ_P m).choose_spec.choose_spec.2.2.2 ε hε
    refine ⟨N + m + 1, fun k hk t ht x ↦ ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + m + 1 := ⟨k - m - 1, by omega⟩; exact hN k' (by omega) t ht x
  let θLim : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦
    if ht : t ∈ Ioo α β then fLim (mem_Icc_exhaust_of_mem_Ioo hαβ ht).choose t x else 0
  have hθ_eq : ∀ m, ∀ t ∈ Icc (p m) (q m), ∀ x, θLim t x = fLim m t x := fun m t ht x ↦ by
    have ht_oo : t ∈ Ioo α β := ⟨(exhaustL_gt hαβ m).trans_le ht.1, ht.2.trans_lt
      (exhaustR_lt hαβ m)⟩; simp only [θLim, ht_oo, ↓reduceDIte]
    have hlim : ∀ j, t ∈ Icc (p j) (q j) → Tendsto (fun k ↦ (S (φ k)).toTorus t x) atTop
        (nhds (fLim j t x)) := fun j hj ↦ Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := hφ_unif j ε hε; ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact (hN k hk t hj x).1⟩
    exact tendsto_nhds_unique
      (hlim _ (mem_Icc_exhaust_of_mem_Ioo hαβ ht_oo).choose_spec) (hlim m ht)
  refine ⟨φ, θLim, hφ_mono, fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
  · obtain ⟨m, hm⟩ := mem_Icc_exhaust_of_mem_Ioo hαβ ht
    rw [show θLim t = fLim m t from funext fun x ↦ hθ_eq m t hm x]
    exact ⟨continuous_slice (hφ_P m).choose_spec.choose_spec.1 hm, fun i ↦
      ⟨((hφ_P m).choose_spec.choose_spec.2.2.1 t hm i).1, by
        rw [((hφ_P m).choose_spec.choose_spec.2.2.1 t hm i).2]
        exact continuous_slice ((hφ_P m).choose_spec.choose_spec.2.1 i) hm⟩⟩
  · obtain ⟨m, hm⟩ := mem_Icc_exhaust_of_mem_Ioo hαβ ht
    have hθ_t : θLim t = fLim m t := funext fun y ↦ hθ_eq m t hm y
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := hφ_unif m ε hε
        ⟨N, fun k hk ↦ by rw [congrFun hθ_t x, Real.dist_eq]; exact (hN k hk t hm x).1⟩,
      fun i ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := hφ_unif m ε hε
        ⟨N, fun k hk ↦ by
          rw [hθ_t, ((hφ_P m).choose_spec.choose_spec.2.2.1 t hm i).2, Real.dist_eq]
          exact (hN k hk t hm x).2 i⟩⟩
private lemma ae_prod_Ioc {T : ℝ} {F : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ univ)) :
    AEStronglyMeasurable (uncurry F) ((volume.restrict (Ioc 0 T)).prod volume) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (UnitAddTorus (Fin d)))),
    Measure.prod_restrict]
  exact (hF.mono (prod_mono Ioc_subset_Icc_self subset_rfl)).aestronglyMeasurable
    (measurableSet_Ioc.prod MeasurableSet.univ)
private lemma weakEnergy_of_c1_approx {T κ U M E₀ : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (hU : 0 ≤ U) (hM : 0 ≤ M) (hE₀ : 0 ≤ E₀)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} {θ₀ : UnitAddTorus (Fin d) → ℝ}
    (hθ₀ : MemLp θ₀ 2 volume) {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    {uApprox : ℕ → ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    {gApprox : ℕ → UnitAddTorus (Fin d) → ℝ} {θApprox : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθApprox_cl : ∀ k, IsClassicalPeriodicADSolution 0 T κ (uApprox k) (gApprox k) (θApprox k))
    (hθApprox_bd : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, |θApprox k t x| ≤ M)
    (hgApprox_l2 : ∀ k, l2NormSq (gApprox k) ≤ E₀)
    (hgApprox_lim : Tendsto (fun k ↦ l2NormSq (fun x ↦ gApprox k x - θ₀ x)) atTop (nhds 0))
    (huApprox_div : ∀ k, ∀ t ∈ Ioo 0 T, IsDivergenceFree (uApprox k t))
    (huApprox_cont : ∀ k, ∀ i,
      ContinuousOn (uncurry fun t x ↦ uApprox k t x i) (Icc 0 T ×ˢ univ))
    (huApprox_dcont : ∀ k, ∀ t ∈ Ioo 0 T, ∀ i,
      Continuous (coordPartialDeriv i fun x ↦ uApprox k t x i))
    (huApprox_bd : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x i, |uApprox k t x i| ≤ U)
    (h_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (Continuous (θ t) ∧ ∀ i, DifferentiableCoord i (θ t) ∧
        Continuous (coordPartialDeriv i (θ t))) ∧ (∀ i, Continuous fun x ↦ u t x i) ∧
      (∀ x, Tendsto (fun k ↦ θApprox k t x) atTop (nhds (θ t x))) ∧
      (∀ x i, Tendsto (fun k ↦ coordPartialDeriv i (θApprox k t) x) atTop
        (nhds (coordPartialDeriv i (θ t) x))) ∧
      (∀ x i, Tendsto (fun k ↦ uApprox k t x i) atTop (nhds (u t x i)))) :
    IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ := by
  let μT : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Ioc 0 T)).prod volume
  have hprod_ae := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 T))
    (ν := (volume : Measure (UnitAddTorus (Fin d))))).ae h_ae
  have hIoo_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton T))] with t ht hne
    exact ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hθApprox_en : ∀ k, ∀ t ∈ Icc 0 T, l2NormSq (θApprox k t) +
      2 * κ * (∫ s in (0 : ℝ)..t, dirichletEnergy (θApprox k s)) = l2NormSq (gApprox k) :=
    fun k t ht ↦ by
      have hid := classical_energy_identity ht.1 (fun r hr ↦ huApprox_div k r ⟨hr.1, hr.2.trans_le
        ht.2⟩) (fun r hr i ↦ continuous_slice (huApprox_cont k i) ⟨hr.1.le, hr.2.le.trans ht.2⟩)
        (fun r hr i ↦ huApprox_dcont k r ⟨hr.1, hr.2.trans_le ht.2⟩ i)
        ⟨U, hU, fun r hr x i ↦ huApprox_bd k r ⟨hr.1, hr.2.trans_le ht.2⟩ x i⟩
        ((hθApprox_cl k).mono ht.2)
      rwa [show θApprox k 0 = gApprox k from funext (hθApprox_cl k).1] at hid
  have hθApprox_l2 : ∀ k, ∀ t ∈ Icc 0 T, l2NormSq (θApprox k t) ≤ E₀ := fun k t ht ↦ by
    have := hθApprox_en k t ht; have h2 : 0 ≤ 2 * κ * (∫ s in (0 : ℝ)..t, dirichletEnergy
      (θApprox k s)) := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1
        fun _ _ ↦ dirichletEnergy_nonneg _); linarith [hgApprox_l2 k]
  refine ⟨?_, aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ae_prod_Ioc (hθApprox_cl k).2.1)
      (hprod_ae.mono fun ⟨t, x⟩ ht ↦ ht.2.2.1 x), ⟨E₀, hE₀, ?_⟩, fun i ↦ ?_, ?_⟩
  · intro ψ hψ
    have hψ_c := continuous_uncurry_of_continuous_lift hψ.1.continuous
    have htψ_c := continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ.1).continuous
    have hdψ_c : ∀ i, Continuous (uncurry fun t x ↦ coordPartialDeriv i (ψ t) x) := fun i ↦
      continuous_uncurry_of_continuous_lift (contDiff_lift_coordPartialDeriv hψ.1 i).continuous
    have hlapψ_c := continuous_laplacian_macroTest hψ
    obtain ⟨Mψ, hMψ, hMψ_bd⟩ := exists_bound_slab (a := 0) (b := T) hψ_c.continuousOn
    obtain ⟨Mtψ, _, hMtψ_bd⟩ := exists_bound_slab (a := 0) (b := T) htψ_c.continuousOn
    obtain ⟨Mlap, _, hMlap_bd⟩ := exists_bound_slab (a := 0) (b := T) hlapψ_c.continuousOn
    obtain ⟨Mdψ, _, hMdψ_bd⟩ := exists_finset_bound_slab (a := 0) (b := T) fun i ↦
      (hdψ_c i).continuousOn
    let Ctot := Mtψ + (d : ℝ) * (U * Mdψ) + |κ| * Mlap
    let I_k : ℕ → ℝ → ℝ := fun k t ↦ ∫ x, (θApprox k t x * timeDeriv ψ t x +
      θApprox k t x * dotGrad (uApprox k t) (ψ t) x + κ * θApprox k t x * laplacian (ψ t) x)
    let I_lim : ℝ → ℝ := fun t ↦ ∫ x, (θ t x * timeDeriv ψ t x +
      θ t x * dotGrad (u t) (ψ t) x + κ * θ t x * laplacian (ψ t) x)
    have hIk_cont : ∀ k, ContinuousOn (I_k k) (Icc 0 T) := fun k ↦ by
      have hdot_c : ContinuousOn (uncurry fun t x ↦ dotGrad (uApprox k t) (ψ t) x)
          (Icc 0 T ×ˢ univ) := by
        rw [show (uncurry fun t x ↦ dotGrad (uApprox k t) (ψ t) x) = fun p : ℝ × UnitAddTorus
            (Fin d) ↦ ∑ i : Fin d, uApprox k p.1 p.2 i * coordPartialDeriv i (ψ p.1) p.2 from
          funext fun ⟨t, x⟩ ↦ dotGrad_def _ _ x]
        exact continuousOn_finsetSum _ fun i _ ↦ (huApprox_cont k i).mul (hdψ_c i).continuousOn
      exact continuousOn_integral_torus ((((hθApprox_cl k).2.1.mul htψ_c.continuousOn).add
        ((hθApprox_cl k).2.1.mul hdot_c)).add (((continuousOn_const (c := κ)).mul
          (hθApprox_cl k).2.1).mul hlapψ_c.continuousOn))
    have hIk_eq : ∀ k, (∫ t in (0 : ℝ)..T, I_k k t) + (∫ x, gApprox k x * ψ 0 x) = 0 := fun k ↦ by
      rw [classical_weak_segment_identity hT.le (huApprox_div k) (fun t ht i ↦ continuous_slice
          (huApprox_cont k i) ⟨ht.1.le, ht.2.le⟩) (huApprox_dcont k) ⟨U, hU, huApprox_bd k⟩
          (hθApprox_cl k) hψ (hIk_cont k),
        show (∫ x, θApprox k T x * ψ T x) = 0 by simp [hψ.apply_terminal_eq_zero],
        show (∫ x, θApprox k 0 x * ψ 0 x) = ∫ x, gApprox k x * ψ 0 x from by
          congr 1 with x; rw [(hθApprox_cl k).1]]; ring
    have hg_lim : Tendsto (fun k ↦ ∫ x, gApprox k x * ψ 0 x) atTop (nhds (∫ x, θ₀ x * ψ 0 x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using
        ((Real.continuous_sqrt.tendsto 0).comp hgApprox_lim).const_mul Mψ)
      have hc : Continuous (gApprox k) := by
        rw [show gApprox k = θApprox k 0 from funext fun x ↦ ((hθApprox_cl k).1 x).symm]
        exact continuous_slice (hθApprox_cl k).2.1 ⟨le_rfl, hT.le⟩
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      rw [Real.norm_eq_abs]; exact abs_integral_sub_mul_le (MemLp.of_bound hc.aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ hB x (mem_univ x))) hθ₀ (hψ.isSmoothTorus_slice 0).continuous
        hMψ (hMψ_bd 0 ⟨le_rfl, hT.le⟩)
    have hCtot : ∀ k t, t ∈ Ioo 0 T → ∀ x, |timeDeriv ψ t x| +
        |dotGrad (uApprox k t) (ψ t) x| + |κ| * |laplacian (ψ t) x| ≤ Ctot := fun k t ht x ↦ by
      have := hMtψ_bd t ⟨ht.1.le, ht.2.le⟩ x
      have := mul_le_mul_of_nonneg_left (hMlap_bd t ⟨ht.1.le, ht.2.le⟩ x) (abs_nonneg κ)
      have := abs_dotGrad_le hU x (huApprox_bd k t ht x) (hMdψ_bd t ⟨ht.1.le, ht.2.le⟩ x)
      simp only [Ctot]; linarith
    have hIk_bd : ∀ k, ∀ t ∈ Ioo 0 T, ‖I_k k t‖ ≤ Ctot * (1 + E₀) := fun k t ht ↦ by
      refine (norm_integral_le_of_sq_bound (continuous_slice (hθApprox_cl k).2.1
        ⟨ht.1.le, ht.2.le⟩) fun x ↦ ?_).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hθApprox_l2 k t ⟨ht.1.le, ht.2.le⟩)) (by positivity))
      rw [Real.norm_eq_abs, mul_comm Ctot]; exact (abs_weak_integrand_le _ _ _ _ κ).trans
        (mul_le_mul (abs_le_one_add_sq (θApprox k t x)) (hCtot k t ht x) (by positivity)
          (by positivity))
    have hIk_lim : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun k ↦ I_k k t) atTop
        (nhds (I_lim t)) := by
      filter_upwards [hIoo_ae, h_ae] with t ht ht_ae
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * Ctot) (fun k ↦ ?_)
        (integrable_const (M * Ctot)) (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact (abs_weak_integrand_le _ _ _ _ κ).trans (mul_le_mul
            (hθApprox_bd k t ⟨ht.1.le, ht.2.le⟩ x) (hCtot k t ht x) (by positivity) hM))
        (Eventually.of_forall fun x ↦ by
          have hldot : Tendsto (fun k ↦ dotGrad (uApprox k t) (ψ t) x) atTop
              (nhds (dotGrad (u t) (ψ t) x)) := by
            simp_rw [dotGrad_def]
            exact tendsto_finsetSum Finset.univ fun i _ ↦ (ht_ae.2.2.2.2 x i).mul_const _
          exact (((ht_ae.2.2.1 x).mul_const _).add ((ht_ae.2.2.1 x).mul hldot)).add
            (((ht_ae.2.2.1 x).const_mul κ).mul_const _))
      · have hθk_c := continuous_slice (hθApprox_cl k).2.1 ⟨ht.1.le, ht.2.le⟩
        exact (((hθk_c.mul (htψ_c.comp (continuous_const.prodMk continuous_id))).add
          (hθk_c.mul (continuous_dotGrad_of_c1 (fun i ↦ continuous_slice (huApprox_cont k i)
            ⟨ht.1.le, ht.2.le⟩) fun i ↦ ((hψ.isSmoothTorus_slice t).coordPartialDeriv
              i).continuous))).add ((continuous_const.mul hθk_c).mul
          (hlapψ_c.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    have hIk_meas : ∀ k, AEStronglyMeasurable (I_k k) (volume.restrict (Ioc 0 T)) := fun k ↦
      ((hIk_cont k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (Integrable.mono'
        (integrableOn_const (C := Ctot * (1 + E₀)) measure_Ioc_lt_top.ne)
        (aestronglyMeasurable_of_tendsto_ae atTop hIk_meas hIk_lim) (by
          filter_upwards [hIoo_ae, hIk_lim] with t ht hl
          exact le_of_tendsto hl.norm (Eventually.of_forall fun k ↦ hIk_bd k t ht))),
      integrable_mul_of_bdd (hθ₀.integrable one_le_two) (hψ.isSmoothTorus_slice 0).continuous
        (hMψ_bd 0 ⟨le_rfl, hT.le⟩), ?_⟩
    · rw [uIoc_of_le hT.le]; filter_upwards [h_ae] with t ht
      exact integrable_torus (((ht.1.1.mul (htψ_c.comp ((continuous_const (y := t)).prodMk
        continuous_id))).add (ht.1.1.mul (continuous_dotGrad_of_c1 ht.2.1 fun i ↦
        ((hψ.isSmoothTorus_slice t).coordPartialDeriv i).continuous))).add
        ((continuous_const.mul ht.1.1).mul (hlapψ_c.comp ((continuous_const (y := t)).prodMk
          continuous_id))))
    · have htd := tendsto_integral_of_dominated_convergence (fun _ ↦ Ctot * (1 + E₀)) hIk_meas
        (integrableOn_const measure_Ioc_lt_top.ne) (fun k ↦ by
          filter_upwards [hIoo_ae] with t ht using hIk_bd k t ht) hIk_lim
      rw [intervalIntegral.integral_of_le hT.le]; have h1 := htd.add hg_lim
      simp_rw [show ∀ k, (∫ t in Ioc 0 T, I_k k t) + (∫ x, gApprox k x * ψ 0 x) = 0 from
        fun k ↦ by rw [← intervalIntegral.integral_of_le hT.le]; exact hIk_eq k] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae] with t ht ht_ae
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn ht_ae.1.1.continuousOn
    have hlim : Tendsto (fun k ↦ l2NormSq (θApprox k t)) atTop (nhds (l2NormSq (θ t))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
        (fun k ↦ ((continuous_slice (hθApprox_cl k).2.1 ⟨ht.1.le, ht.2⟩).pow
          2).aestronglyMeasurable) (integrable_const (M ^ 2)) (fun k ↦ Eventually.of_forall fun x ↦
          by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
             exact pow_le_pow_left₀ (abs_nonneg _) (hθApprox_bd k t ⟨ht.1.le, ht.2⟩ x) 2)
        (Eventually.of_forall fun x ↦ (ht_ae.2.2.1 x).pow 2)
    exact ⟨MemLp.of_bound ht_ae.1.1.aestronglyMeasurable B (Eventually.of_forall fun x ↦ hB x
      (mem_univ x)), le_of_tendsto hlim (Eventually.of_forall fun k ↦
        hθApprox_l2 k t ⟨ht.1.le, ht.2⟩)⟩
  · have hd_meas : AEStronglyMeasurable (uncurry fun t x ↦ coordPartialDeriv i (θ t) x) μT :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ ae_prod_Ioc ((hθApprox_cl k).2.2.1 i))
        (hprod_ae.mono fun ⟨t, x⟩ ht ↦ ht.2.2.2.1 x i)
    rw [memLp_two_iff_integrable_sq hd_meas]; refine ⟨hd_meas.pow 2, ?_⟩; rw [HasFiniteIntegral]
    let gSeq : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ≥0∞ :=
      fun k p ↦ ENNReal.ofReal ((coordPartialDeriv i (θApprox k p.1) p.2) ^ 2)
    have hbound_k : ∀ k, ∫⁻ p, gSeq k p ∂μT ≤ ENNReal.ofReal (E₀ / (2 * κ)) := fun k ↦ by
      have hint : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦
          (coordPartialDeriv i (θApprox k p.1) p.2) ^ 2) μT := by
        dsimp only [μT]; rw [← Measure.restrict_univ (μ := (volume : Measure (UnitAddTorus
          (Fin d)))), Measure.prod_restrict]
        exact ((((hθApprox_cl k).2.2.1 i).pow 2).integrableOn_compact (μ := volume.prod volume)
          (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
        integral_prod _ hint]; dsimp only
      have hEn := hθApprox_en k T ⟨hT.le, le_rfl⟩; rw [intervalIntegral.integral_of_le hT.le] at hEn
      have hle : (∫ t in Ioc 0 T, ∫ x, (coordPartialDeriv i (θApprox k t) x) ^ 2) ≤
          ∫ t in Ioc 0 T, dirichletEnergy (θApprox k t) := integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (((continuousOn_dirichletEnergy_slab (a := 0) (b := T) fun j ↦
          (hθApprox_cl k).2.2.1 j).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have hcj := fun j ↦ continuous_slice ((hθApprox_cl k).2.2.1 j) ⟨ht.1.le, ht.2⟩
            rw [dirichletEnergy_def]; simp_rw [gradNormSq_def]
            exact integral_mono (integrable_torus ((hcj i).pow 2))
              (integrable_torus (continuous_finsetSum Finset.univ fun j _ ↦ (hcj j).pow 2))
              fun x ↦ Finset.single_le_sum (f := fun j ↦ (coordPartialDeriv j (θApprox k t)
                x) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      exact ENNReal.ofReal_le_ofReal (hle.trans ((le_div_iff₀ (by positivity)).mpr (by
        linarith [l2NormSq_nonneg (θApprox k T), hgApprox_l2 k])))
    calc ∫⁻ p, ‖(coordPartialDeriv i (θ p.1) p.2) ^ 2‖ₑ ∂μT
        = ∫⁻ p, liminf (fun k ↦ gSeq k p) atTop ∂μT := lintegral_congr_ae (by
          filter_upwards [hprod_ae] with ⟨t, x⟩ ht; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            ((ht.2.2.2.1 x i).pow 2)).liminf_eq.symm)
      _ ≤ liminf (fun k ↦ ∫⁻ p, gSeq k p ∂μT) atTop := lintegral_liminf_le' fun k ↦
          ENNReal.measurable_ofReal.comp_aemeasurable (((ae_prod_Ioc ((hθApprox_cl k).2.2.1 i)).pow
            2).aemeasurable)
      _ ≤ ENNReal.ofReal (E₀ / (2 * κ)) := liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩
          fun _ hb ↦ let ⟨k, hk⟩ := hb.exists; hk.trans (hbound_k k)
      _ < ⊤ := ENNReal.ofReal_lt_top
  · filter_upwards [h_ae] with t ht i φ_t hφ_t
    linarith [integral_coordPartialDeriv_mul ht.1.1 hφ_t.continuous (ht.1.2 i).1
      (hφ_t.differentiableCoord i) (ht.1.2 i).2 (hφ_t.coordPartialDeriv i).continuous]

/-! ### Global weak energy existence theorems -/

private lemma continuous_slice_of_contDiffOn {α β t : ℝ} (ht : t ∈ Ioo α β)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : ∀ i : Fin d, ContDiffOn ℝ 1
      (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i) (Ioo α β ×ˢ univ)) (i : Fin d) :
    Continuous fun x ↦ u t x i :=
  isOpenQuotientMap_mk.continuous_comp_iff.mp ((hu i).continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩)
private lemma weakEnergy_of_smoothOffTime_right {a τ T κ U M E₀ : ℝ}
    (haτ : a < τ) (hτT : τ < T) (hκ : 0 < κ) (hU : 0 ≤ U) (hM : 0 ≤ M) (hE₀ : 0 ≤ E₀)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu_cd2 : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i) (Ioo τ T ×ˢ univ))
    {g₀ : UnitAddTorus (Fin d) → ℝ} (hg₀ : MemLp g₀ 2 volume)
    {uN : ℕ → ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (huN_cd : ∀ n i, ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ uN n p.1 (mk p.2) i))
    (huN_div : ∀ n t, IsDivergenceFree (uN n t)) (huN_bd : ∀ n t x i, |uN n t x i| ≤ U)
    (huN_eq_2 : ∀ n t, t ∈ Icc (exhaustL τ T n) (exhaustR τ T n) → ∀ x, uN n t x = u t x)
    {gN : ℕ → UnitAddTorus (Fin d) → ℝ} (hgN_l2 : ∀ n, l2NormSq (gN n) ≤ E₀)
    (hgN_lim : Tendsto (fun n ↦ l2NormSq (fun x ↦ gN n x - g₀ x)) atTop (nhds 0))
    (S : ∀ n, PeriodicParabolicSol d a T κ (haτ.trans hτT) (uN n) (gN n))
    (hS_bd : ∀ n t x, |(S n).toTorus t x| ≤ M) {φ₁ : ℕ → ℕ} (hφ1_mono : StrictMono φ₁)
    {θ₁ : ℝ → UnitAddTorus (Fin d) → ℝ} (hleft : ∀ t ∈ Ioo a τ, (Continuous (θ₁ t) ∧
        ∀ i, DifferentiableCoord i (θ₁ t) ∧ Continuous (coordPartialDeriv i (θ₁ t))) ∧
      (∀ i, Continuous fun x ↦ u t x i) ∧ (∀ x, Tendsto (fun k ↦ (S (φ₁ k)).toTorus t x) atTop
        (nhds (θ₁ t x))) ∧ (∀ x i, Tendsto (fun k ↦ coordPartialDeriv i ((S (φ₁ k)).toTorus t) x)
        atTop (nhds (coordPartialDeriv i (θ₁ t) x))) ∧
      (∀ x i, Tendsto (fun k ↦ uN (φ₁ k) t x i) atTop (nhds (u t x i)))) :
    ∃ θ₂ : ℝ → UnitAddTorus (Fin d) → ℝ,
      IsWeakEnergyAdvectionDiffusionSolution (T - a) κ (fun s ↦ u (a + s)) g₀
        (fun s x ↦ if a + s < τ then θ₁ (a + s) x else θ₂ (a + s) x) := by
  obtain ⟨φ₂, θ₂, hφ2_mono, hθ2_c1, hθ2_lim⟩ := exists_c1_exhaustion_Ioo (a₀ := a) (b₀ := T)
    haτ.le hτT le_rfl hκ (fun k ↦ huN_cd (φ₁ k)) (fun m k hmk t ht x ↦ by
      have hm := hφ1_mono.id_le m; have hk := hm.trans (hφ1_mono.monotone hmk)
      rw [huN_eq_2 (φ₁ k) t ⟨((exhaustL_anti hτT).antitone hk).trans ht.1, ht.2.trans
        ((exhaustR_mono hτT).monotone hk)⟩ x, huN_eq_2 (φ₁ m) t ⟨((exhaustL_anti hτT).antitone
          hm).trans ht.1, ht.2.trans ((exhaustR_mono hτT).monotone hm)⟩ x])
    (fun k ↦ S (φ₁ k)) (fun k ↦ hS_bd (φ₁ k))
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  refine ⟨θ₂, weakEnergy_of_c1_approx (sub_pos.mpr (haτ.trans hτT)) hκ hU hM hE₀ hg₀
    (fun k ↦ isClassicalPeriodicADSolution_shift (S (φ k)).isClassicalPeriodicADSolution)
    (fun k s _ x ↦ hS_bd (φ k) (a + s) x) (fun k ↦ hgN_l2 (φ k))
    (hgN_lim.comp (hφ1_mono.comp hφ2_mono).tendsto_atTop) (fun k s _ ↦ huN_div (φ k) (a + s))
    (fun k i ↦ ((continuous_uncurry_of_continuous_lift (ψ := fun r x ↦ uN (φ k) r x i)
      (huN_cd (φ k) i).continuous).comp ((continuous_const.add continuous_fst).prodMk
        continuous_snd)).continuousOn) (fun k s _ i ↦ continuous_coordPartialDeriv_of_contDiff_lift
      (f := fun r x ↦ uN (φ k) r x i) i (a + s) (huN_cd (φ k) i))
    (fun k s _ x i ↦ huN_bd (φ k) (a + s) x i) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (τ - a))),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (T - a)))] with s hs hτ_ne hT_ne
  rcases lt_or_gt_of_ne hτ_ne with hs1 | hs2
  · have ht_oo : a + s ∈ Ioo a τ := ⟨by linarith [hs.1], by linarith⟩
    have hθ_eq : (fun x ↦ if a + s < τ then θ₁ (a + s) x else θ₂ (a + s) x) = θ₁ (a + s) :=
      funext fun x ↦ by simp [ht_oo.2]
    have hL := hleft (a + s) ht_oo
    exact ⟨by rw [hθ_eq]; exact hL.1, hL.2.1,
      fun x ↦ by rw [congrFun hθ_eq x]; exact (hL.2.2.1 x).comp hφ2_mono.tendsto_atTop,
      fun x i ↦ by rw [hθ_eq]; exact (hL.2.2.2.1 x i).comp hφ2_mono.tendsto_atTop,
      fun x i ↦ (hL.2.2.2.2 x i).comp hφ2_mono.tendsto_atTop⟩
  · have ht_oo : a + s ∈ Ioo τ T := ⟨by linarith, by linarith [lt_of_le_of_ne hs.2 hT_ne]⟩
    have hθ_eq : (fun x ↦ if a + s < τ then θ₁ (a + s) x else θ₂ (a + s) x) = θ₂ (a + s) :=
      funext fun x ↦ by simp [not_lt.mpr ht_oo.1.le]
    obtain ⟨m, hm⟩ := mem_Icc_exhaust_of_mem_Ioo hτT ht_oo
    refine ⟨by rw [hθ_eq]; exact hθ2_c1 (a + s) ht_oo, continuous_slice_of_contDiffOn ht_oo hu_cd2,
      fun x ↦ by rw [congrFun hθ_eq x]; exact (hθ2_lim (a + s) ht_oo x).1,
      fun x i ↦ by rw [hθ_eq]; exact (hθ2_lim (a + s) ht_oo x).2 i,
      fun x i ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop m] with k hk
        have hk' := hk.trans ((hφ1_mono.comp hφ2_mono).id_le k)
        exact congrFun (huN_eq_2 (φ k) (a + s) ⟨((exhaustL_anti hτT).antitone hk').trans hm.1,
          hm.2.trans ((exhaustR_mono hτT).monotone hk')⟩ x).symm i)⟩

/-- Global weak energy advection-diffusion solution existence on `[0, T] × 𝕋^d` for bounded
divergence-free velocities that are `C¹` on `((0, τ) ∪ (τ, T)) × 𝕋^d` (`0 < τ < T`) and
`L^∞(𝕋^d)` initial data `θ₀`. -/
theorem exists_global_weakEnergy_solution_of_smoothOffTime
    {T κ τ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hτ0 : 0 < τ) (hτT : τ < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hdiv : ∀ t ∈ Ioo 0 τ ∪ Ioo τ T, IsDivergenceFree (u t)) (hu_cd1 : ∀ i : Fin d,
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i) (Ioo 0 τ ×ˢ univ))
    (hu_cd2 : ∀ i : Fin d, ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
      (Ioo τ T ×ˢ univ)) (hbound : ∃ U ≥ 0, ∀ t ∈ Ioo 0 τ ∪ Ioo τ T, ∀ x, ‖u t x‖ ≤ U)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ ⊤ volume) :
    ∃ θ : ℝ → UnitAddTorus (Fin d) → ℝ, IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ := by
  obtain ⟨U, hU0, hU⟩ := hbound
  let p₁ := exhaustL 0 τ; let q₁ := exhaustR 0 τ; let p₂ := exhaustL τ T; let q₂ := exhaustR τ T
  let uN := fun n ↦ cutVelTwo (p₁ (n + 1)) (p₁ n) (q₁ n) (q₁ (n + 1)) (p₂ (n + 1)) (p₂ n)
    (q₂ n) (q₂ (n + 1)) u
  have hsp : ∀ n, _ := fun n ↦ cutVelTwo_spec (exhaustL_gt hτ0 _) (exhaustL_anti hτ0
    (Nat.lt_succ_self n)) (exhaustL_le_exhaustR hτ0 n) (exhaustR_mono hτ0 (Nat.lt_succ_self n))
    (exhaustR_lt hτ0 _) ((exhaustR_lt hτ0 _).le.trans (exhaustL_gt hτT _).le) (exhaustL_gt hτT _)
    (exhaustL_anti hτT (Nat.lt_succ_self n)) (exhaustL_le_exhaustR hτT n)
    (exhaustR_mono hτT (Nat.lt_succ_self n)) (exhaustR_lt hτT _) hU0 hdiv hu_cd1 hu_cd2 hU
  have hθ₀_lp2 : MemLp θ₀ 2 volume := hθ₀.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  let S : ∀ n : ℕ, PeriodicParabolicSol d 0 T κ hT (uN n) (periodicMollify (((n : ℝ) + 1)⁻¹)
    θ₀) := fun n ↦ solvePeriodicParabolic hT hκ (hsp n).1
      (isSmoothTorus_periodicMollify _ (hθ₀.integrable le_top))
  have hlt : eLpNormEssSup θ₀ volume < ⊤ := by
    rw [← eLpNorm_exponent_top hθ₀.aestronglyMeasurable]; exact hθ₀.eLpNorm_lt_top
  have hS_bd : ∀ n t x, |(S n).toTorus t x| ≤ (eLpNormEssSup θ₀ volume).toReal := fun n t x ↦
    (S n).abs_toTorus_le hκ (hsp n).1 (abs_periodicMollify_le_of_ae_bound _ hθ₀.aestronglyMeasurable
      (ae_le_eLpNormEssSup.mono fun y hy ↦ by
        rw [← Real.norm_eq_abs]; exact ENNReal.toReal_mono hlt.ne hy)) t x
  obtain ⟨φ₁, θ₁, hφ1_mono, hθ1_c1, hθ1_lim⟩ := exists_c1_exhaustion_Ioo (a₀ := 0) (b₀ := T) le_rfl
    hτ0 hτT.le hκ (fun n ↦ (hsp n).1) (fun m k hmk t ht x ↦ by rw [(hsp k).2.2.2.1 t
      ⟨((exhaustL_anti hτ0).antitone hmk).trans ht.1, ht.2.trans ((exhaustR_mono hτ0).monotone hmk)⟩
      x, (hsp m).2.2.2.1 t ht x]) S hS_bd
  obtain ⟨θ₂, hθ⟩ := weakEnergy_of_smoothOffTime_right hτ0 hτT hκ hU0 ENNReal.toReal_nonneg
    (l2NormSq_nonneg θ₀) hu_cd2 hθ₀_lp2 (fun n ↦ (hsp n).1) (fun n ↦ (hsp n).2.1)
    (fun n ↦ (hsp n).2.2.1) (fun n ↦ (hsp n).2.2.2.2) (fun n ↦ l2NormSq_periodicMollify_le _
      hθ₀_lp2) ((tendsto_l2NormSq_periodicMollify_sub_zero hθ₀_lp2).comp <|
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))), Eventually.of_forall fun n ↦ by
        change 0 < ((n : ℝ) + 1)⁻¹; positivity⟩) S hS_bd hφ1_mono (θ₁ := θ₁) fun t ht ↦ by
      obtain ⟨m, hm⟩ := mem_Icc_exhaust_of_mem_Ioo hτ0 ht
      exact ⟨hθ1_c1 t ht, continuous_slice_of_contDiffOn ht hu_cd1, fun x ↦ (hθ1_lim t ht x).1,
        fun x i ↦ (hθ1_lim t ht x).2 i, fun x i ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with k hk
          exact congrFun ((hsp (φ₁ k)).2.2.2.1 t ⟨((exhaustL_anti hτ0).antitone (hk.trans
            (hφ1_mono.id_le k))).trans hm.1, hm.2.trans ((exhaustR_mono hτ0).monotone (hk.trans
            (hφ1_mono.id_le k)))⟩ x).symm i)⟩
  exact ⟨fun t x ↦ if t < τ then θ₁ t x else θ₂ t x, by simpa only [zero_add, sub_zero] using hθ⟩

/-- Global weak energy advection-diffusion solution existence on `[0, T] × 𝕋^d` for bounded
divergence-free `C¹` velocities on `(0, T) × 𝕋^d` and `L^∞(𝕋^d)` initial data `θ₀`. -/
theorem exists_global_weakEnergy_solution {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hdiv : ∀ t ∈ Ioo 0 T, IsDivergenceFree (u t))
    (hu_cd : ∀ i : Fin d, ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
      (Ioo 0 T ×ˢ univ)) (hbound : ∃ U ≥ 0, ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ U)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : MemLp θ₀ ⊤ volume) :
    ∃ θ : ℝ → UnitAddTorus (Fin d) → ℝ, IsWeakEnergyAdvectionDiffusionSolution T κ u θ₀ θ :=
  exists_global_weakEnergy_solution_of_smoothOffTime hT hκ (by positivity) (half_lt_self hT)
    (fun t ht ↦ hdiv t (ht.elim (fun h ↦ ⟨h.1, h.2.trans (half_lt_self hT)⟩)
      (fun h ↦ ⟨(by positivity : 0 < T / 2).trans h.1, h.2⟩)))
    (fun i ↦ (hu_cd i).mono (prod_mono (Ioo_subset_Ioo_right (half_lt_self hT).le) subset_rfl))
    (fun i ↦ (hu_cd i).mono (prod_mono (Ioo_subset_Ioo_left (by positivity)) subset_rfl))
    (let ⟨U, hU0, hU⟩ := hbound; ⟨U, hU0, fun t ht ↦ hU t (ht.elim (fun h ↦ ⟨h.1, h.2.trans
      (half_lt_self hT)⟩) (fun h ↦ ⟨(by positivity : 0 < T / 2).trans h.1, h.2⟩))⟩) hθ₀

/-- Global weak energy solution existence on `[a, T] × 𝕋^d` (shifted to `[0, T - a]`) with
smooth initial data `g₀` at time `a` that remains a classical `C^{2,1}` periodic solution on
every `[a, b]` for `b ∈ [a, τ)`. -/
theorem exists_classical_prefix_weakEnergy_solution_of_smoothOffTime
    {a' a τ T κ : ℝ} (ha' : a' < a) (haτ : a < τ) (hτT : τ < T) (hκ : 0 < κ)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hdiv : ∀ t ∈ Ioo a' τ ∪ Ioo τ T, IsDivergenceFree (u t)) (hu_cd1 : ∀ i : Fin d,
      ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i) (Ioo a' τ ×ˢ univ))
    (hu_cd2 : ∀ i : Fin d, ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 (mk p.2) i)
      (Ioo τ T ×ˢ univ)) (hbound : ∃ U ≥ 0, ∀ t ∈ Ioo a' τ ∪ Ioo τ T, ∀ x, ‖u t x‖ ≤ U)
    {g₀ : UnitAddTorus (Fin d) → ℝ} (hg₀ : IsSmoothTorus (⊤ : ℕ∞) g₀) :
    ∃ θ : ℝ → UnitAddTorus (Fin d) → ℝ,
      IsWeakEnergyAdvectionDiffusionSolution (T - a) κ (fun s ↦ u (a + s)) g₀
        (fun s ↦ θ (a + s)) ∧ (∀ b ∈ Ico a τ, IsClassicalPeriodicADSolution a b κ u g₀ θ) := by
  obtain ⟨U, hU0, hU⟩ := hbound; have h2a : 2 * a - τ < τ := by linarith
  let a₁ := (a' + a) / 2; let q₁ := exhaustR (2 * a - τ) τ
  let b₁ : ℕ → ℝ := fun n ↦ (q₁ n + τ) / 2; let p₂ := exhaustL τ T; let q₂ := exhaustR τ T
  have haq1 : ∀ n, a ≤ q₁ n := fun n ↦ (by dsimp only [q₁, exhaustR]; norm_num; linarith :
    a ≤ q₁ 0).trans ((exhaustR_mono h2a).monotone (Nat.zero_le n))
  have hq1_lt : ∀ n, q₁ n < τ := fun n ↦ exhaustR_lt h2a n
  let uN := fun n ↦ cutVelTwo a₁ a (q₁ n) (b₁ n) (p₂ (n + 1)) (p₂ n) (q₂ n) (q₂ (n + 1)) u
  have hsp : ∀ n, _ := fun n ↦ cutVelTwo_spec (show a' < a₁ from by dsimp only [a₁]; linarith)
    (show a₁ < a from by dsimp only [a₁]; linarith) (haq1 n)
    (show q₁ n < b₁ n from by dsimp only [b₁]; linarith [hq1_lt n])
    (show b₁ n < τ from by dsimp only [b₁]; linarith [hq1_lt n])
    ((show b₁ n ≤ τ from by dsimp only [b₁]; linarith [hq1_lt n]).trans (exhaustL_gt hτT _).le)
    (exhaustL_gt hτT _) (exhaustL_anti hτT (Nat.lt_succ_self n)) (exhaustL_le_exhaustR hτT n)
    (exhaustR_mono hτT (Nat.lt_succ_self n)) (exhaustR_lt hτT _) hU0 hdiv hu_cd1 hu_cd2 hU
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hg₀.continuous.continuousOn
  let M := max M₀ 0; have hg₀_bd : ∀ x, |g₀ x| ≤ M := fun x ↦
    (by simpa [Real.norm_eq_abs] using hM₀ x (mem_univ x) : |g₀ x| ≤ M₀).trans (le_max_left _ _)
  let S : ∀ n : ℕ, PeriodicParabolicSol d a T κ (haτ.trans hτT) (uN n) g₀ := fun n ↦
    solvePeriodicParabolic (haτ.trans hτT) hκ (hsp n).1 hg₀
  have hS_bd : ∀ n t x, |(S n).toTorus t x| ≤ M := fun n t x ↦
    (S n).abs_toTorus_le hκ (hsp n).1 hg₀_bd t x
  have hS_pre : ∀ m n, m ≤ n → ∀ t ∈ Icc a (q₁ m), ∀ x, (S n).toTorus t x = (S m).toTorus t x :=
    fun m n hmn t ht x ↦ by
      rcases eq_or_lt_of_le (haq1 m) with heq | hlt
      · obtain rfl : t = a := le_antisymm (by linarith [ht.2]) ht.1
        rw [(S n).toTorus_init x, (S m).toTorus_init x]
      · exact solvePeriodicParabolic_eq_on_prefix hlt ((hq1_lt m).le.trans hτT.le) hκ
          (hsp n).1 (hsp m).1 (fun r hr z ↦ by rw [(hsp n).2.2.2.1 r ⟨hr.1, hr.2.trans
            ((exhaustR_mono h2a).monotone hmn)⟩ z, (hsp m).2.2.2.1 r hr z]) hg₀ t ht x
  have hex_pre : ∀ t, t < τ → ∃ m : ℕ, t ≤ q₁ m := fun t ht ↦
    let ⟨m, hm⟩ := (exhaustR_tendsto.eventually (Ioi_mem_nhds ht)).exists; ⟨m, hm.le⟩
  let θ₁ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ if ht : t < τ then
    (S (hex_pre t ht).choose).toTorus t x else 0
  have hθ1_eq : ∀ m, ∀ t ∈ Icc a (q₁ m), ∀ x, θ₁ t x = (S m).toTorus t x := fun m t ht x ↦ by
    have ht_lt : t < τ := lt_of_le_of_lt ht.2 (hq1_lt m); simp only [θ₁, ht_lt, ↓reduceDIte]
    rcases le_total m (hex_pre t ht_lt).choose with hle | hle
    · exact hS_pre m _ hle t ht x
    · exact (hS_pre _ m hle t ⟨ht.1, (hex_pre t ht_lt).choose_spec⟩ x).symm
  obtain ⟨θ₂, hweak⟩ := weakEnergy_of_smoothOffTime_right haτ hτT hκ hU0 (le_max_right _ _)
    (l2NormSq_nonneg g₀) hu_cd2 (MemLp.of_bound hg₀.continuous.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg₀_bd x))
    (fun n ↦ (hsp n).1) (fun n ↦ (hsp n).2.1) (fun n ↦ (hsp n).2.2.1) (fun n ↦ (hsp n).2.2.2.2)
    (fun _ ↦ le_rfl) (by simp [l2NormSq_def]) S hS_bd strictMono_id (θ₁ := θ₁) fun t ht ↦ by
      obtain ⟨m, hm⟩ := hex_pre t ht.2; have ht_mem : t ∈ Icc a (q₁ m) := ⟨ht.1.le, hm⟩
      have hθ_eq : θ₁ t = (S m).toTorus t := funext fun x ↦ hθ1_eq m t ht_mem x
      refine ⟨by
          rw [hθ_eq]; exact ⟨(S m).continuous_toTorus.comp (continuous_const.prodMk continuous_id),
            fun i ↦ ⟨(S m).differentiableCoord t i, ((S m).continuous_coordPartialDeriv i).comp
              (continuous_const.prodMk continuous_id)⟩⟩,
        continuous_slice_of_contDiffOn ⟨ha'.trans ht.1, ht.2⟩ hu_cd1,
        fun x ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with k hk; rw [hθ_eq, hS_pre m k hk t ht_mem x]),
        fun x i ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with k hk
          rw [hθ_eq, show coordPartialDeriv i ((S k).toTorus t) x =
              coordPartialDeriv i ((S m).toTorus t) x from by
            simp only [coordPartialDeriv_def]; congr 2; ext s; exact hS_pre m k hk t ht_mem _]),
        fun x i ↦ tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with k hk
          exact congrFun ((hsp k).2.2.2.1 t ⟨ht_mem.1, ht_mem.2.trans
            ((exhaustR_mono h2a).monotone hk)⟩ x).symm i)⟩
  let θ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ if t < τ then θ₁ t x else θ₂ t x
  refine ⟨θ, hweak, fun b hb ↦ ?_⟩; obtain ⟨m, hm⟩ := hex_pre b hb.2
  have hcl := (S m).isClassicalPeriodicADSolution.mono (c := b) (hm.trans ((hq1_lt m).le.trans
    hτT.le))
  have hIcc_sub : Icc a b ⊆ Icc a (q₁ m) := Icc_subset_Icc_right hm
  have hθ_eq : ∀ t ∈ Icc a b, θ t = (S m).toTorus t := fun t ht ↦ funext fun x ↦ by
    simp [θ, lt_of_le_of_lt (ht.2.trans hm) (hq1_lt m), hθ1_eq m t (hIcc_sub ht) x]
  refine ⟨fun x ↦ by rw [congrFun (hθ_eq a ⟨le_rfl, hb.1⟩) x, (S m).toTorus_init x],
    hcl.2.1.congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ congrFun (hθ_eq t ht) x,
    fun i ↦ (hcl.2.2.1 i).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      change coordPartialDeriv i (θ t) x = _; rw [hθ_eq t ht]; rfl,
    fun i ↦ (hcl.2.2.2.1 i).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
      change coordPartialDeriv i (coordPartialDeriv i (θ t)) x = _; rw [hθ_eq t ht]; rfl,
    fun t ht i ↦ by rw [hθ_eq t ht]; exact hcl.2.2.2.2.1 t ht i,
    fun t ht i ↦ by rw [hθ_eq t ht]; exact hcl.2.2.2.2.2.1 t ht i, fun t ht x ↦ by
      rw [hθ_eq t ⟨ht.1.le, ht.2.le⟩]
      have hderiv := (hcl.2.2.2.2.2.2 t ht x).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using
          congrFun (hθ_eq r ⟨hr.1.le, hr.2.le⟩) x)
      have hu_eq : uN m t x = u t x := (hsp m).2.2.2.1 t (hIcc_sub ⟨ht.1.le, ht.2.le⟩) x
      rwa [show dotGrad (uN m t) ((S m).toTorus t) x = dotGrad (u t) ((S m).toTorus t) x from by
        simp only [dotGrad_def, hu_eq]] at hderiv⟩
end PaperLib.PassiveScalarTransport
