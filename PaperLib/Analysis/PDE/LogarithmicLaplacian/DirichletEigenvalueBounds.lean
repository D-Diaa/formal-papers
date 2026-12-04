module

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletSpectrum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Domain Monotonicity, Universal Lower Bound, and Second Eigenvalue of $L_\Delta$

Building on `PaperLib.Analysis.PDE.LogarithmicLaplacian.DirichletSpectrum`, this module
establishes domain monotonicity and universal lower bounds for $\lambda_1^L(\Omega)$, together with
attainment and the spectral gap $\lambda_1^L(\Omega) < \lambda_2^L(\Omega)$ for the second
Dirichlet eigenvalue (Chen–Weth *Comm. Partial Differential Equations* 44 (2019), Theorem 1.4;
Chen–Véron *Adv. Calc. Var.* 16 (2023), Theorem 1.2):

1. Sharp strict domain monotonicity (`firstLogEigenvalue_lt_iff_volume_diff_pos`:
   $\lambda_1^L(B) < \lambda_1^L(A) \iff |B \setminus A| > 0$) and the universal lower bound
   $\lambda_1^L(\Omega) + c_d |\Omega| > 0$ (`firstLogEigenvalue_add_const_volume_pos`) in all
   dimensions $d \ge 1$.
2. Attainment and spectral gap $\lambda_1^L(\Omega) < \lambda_2^L(\Omega)$ of the second Dirichlet
   eigenvalue `secondLogEigenvalue`.

## Main declarations

* `PaperLib.PDE.LogDirichletSpace.firstLogEigenvalue_lt_iff_volume_diff_pos`,
  `PaperLib.PDE.LogDirichletSpace.firstLogEigenvalue_lt_of_ssubset_of_regular`,
  `PaperLib.PDE.LogDirichletSpace.firstLogEigenvalue_add_const_volume_pos`.
* `PaperLib.PDE.LogDirichletSpace.orthUnitL2Sphere`,
  `PaperLib.PDE.LogDirichletSpace.secondLogEigenvalue`,
  `PaperLib.PDE.LogDirichletSpace.exists_secondLogEigenfun`,
  `PaperLib.PDE.LogDirichletSpace.firstLogEigenvalue_lt_secondLogEigenvalue`,
  `PaperLib.PDE.LogDirichletSpace.secondLogEigenvalue_le_of_eigenfunction`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise Real

namespace LogDirichletSpace

/-! ### 1. Domain Monotonicity and Universal Lower Bound $\lambda_1^L(\Omega) + c_d |\Omega| > 0$ -/

section DomainMonotonicityAndLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem firstLogEigenvalue_le_of_subset {A B : Set E} {hA : Bornology.IsBounded A}
    {hB : Bornology.IsBounded B} (hA_open : IsOpen A) (hA_ne : A.Nonempty) (hsub : A ⊆ B) :
    firstLogEigenvalue E B hB ≤ firstLogEigenvalue E A hA := by
  let φ_A := firstLogEigenfun E A hA hA_open hA_ne
  have hmem : monoDomain (hB := hB) hsub φ_A ∈ unitL2Sphere E B hB := by
    rw [mem_unitL2Sphere_iff, toLp_monoDomain]
    exact mem_unitL2Sphere_iff.mp (firstLogEigenfun_mem_unitL2Sphere hA hA_open hA_ne)
  calc firstLogEigenvalue E B hB
      ≤ logDirichletForm (monoDomain (hB := hB) hsub φ_A) (monoDomain (hB := hB) hsub φ_A) :=
        firstLogEigenvalue_le_of_mem_unitL2Sphere hmem
    _ = firstLogEigenvalue E A hA := by
        rw [logDirichletForm_monoDomain, logDirichletForm_firstLogEigenfun]

theorem firstLogEigenvalue_eq_of_null_diff {A B : Set E} {hA : Bornology.IsBounded A}
    {hB : Bornology.IsBounded B} (hsub : A ⊆ B) (hnull : volume (B \ A) = 0) :
    firstLogEigenvalue E A hA = firstLogEigenvalue E B hB := by
  change sInf ((fun u : LogDirichletSpace E A hA ↦ logDirichletForm u u) '' unitL2Sphere E A hA) =
    sInf ((fun u : LogDirichletSpace E B hB ↦ logDirichletForm u u) '' unitL2Sphere E B hB)
  congr 1
  ext val
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨monoDomain (hB := hB) hsub u, ?_, logDirichletForm_monoDomain (hB := hB) hsub u u⟩
    rw [mem_unitL2Sphere_iff, toLp_monoDomain, mem_unitL2Sphere_iff.mp hu]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨ofNullDiff (hA := hA) hnull w, ?_, ?_⟩
    · rw [mem_unitL2Sphere_iff, ← toLp_monoDomain (hB := hB) hsub,
        monoDomain_ofNullDiff hsub hnull, mem_unitL2Sphere_iff.mp hw]
    · have h := logDirichletForm_monoDomain (hB := hB) hsub
        (ofNullDiff (hA := hA) hnull w) (ofNullDiff (hA := hA) hnull w)
      rw [monoDomain_ofNullDiff hsub hnull] at h
      exact h.symm

/-- **Sharp strict domain monotonicity of $\lambda_1^L$**: for nonempty bounded open subsets
$A \subseteq B$ of $E$, $\lambda_1^L(B) < \lambda_1^L(A)$ if and only if $|B \setminus A| > 0$. -/
theorem firstLogEigenvalue_lt_iff_volume_diff_pos {A B : Set E} {hA : Bornology.IsBounded A}
    {hB : Bornology.IsBounded B} (hA_open : IsOpen A) (hA_ne : A.Nonempty)
    (hB_open : IsOpen B) (hsub : A ⊆ B) :
    firstLogEigenvalue E B hB < firstLogEigenvalue E A hA ↔ 0 < volume (B \ A) := by
  have hB_ne : B.Nonempty := hA_ne.mono hsub
  constructor
  · intro hlt
    by_contra hle
    have hnull : volume (B \ A) = 0 := le_antisymm (not_lt.mp hle) zero_le
    exact hlt.ne (firstLogEigenvalue_eq_of_null_diff hsub hnull).symm
  · intro hpos_diff
    refine lt_of_le_of_ne (firstLogEigenvalue_le_of_subset hA_open hA_ne hsub) fun heq ↦ ?_
    let φ_A := firstLogEigenfun E A hA hA_open hA_ne
    let w : LogDirichletSpace E B hB := monoDomain (hB := hB) hsub φ_A
    have hw_sph : w ∈ unitL2Sphere E B hB := by
      rw [mem_unitL2Sphere_iff, toLp_monoDomain]
      exact mem_unitL2Sphere_iff.mp (firstLogEigenfun_mem_unitL2Sphere hA hA_open hA_ne)
    have hw_min : logDirichletForm w w = firstLogEigenvalue E B hB := by
      rw [logDirichletForm_monoDomain, logDirichletForm_firstLogEigenfun, heq]
    have hw_nn : ∀ᵐ x ∂(volume : Measure E), 0 ≤ w x := by
      filter_upwards [firstLogEigenfun_nonneg_ae hA hA_open hA_ne] with x hx
      exact hx
    have hw_ne : w ≠ 0 := by
      intro h0; have := mem_unitL2Sphere_iff.mp hw_sph; rw [h0] at this; norm_num at this
    have hw_pos : ∀ᵐ x ∂(volume : Measure E), x ∈ B → 0 < w x := by
      refine ae_pos_of_nonneg_supersolution hB_open hw_ne hw_nn
        ⟨|firstLogEigenvalue E B hB|, abs_nonneg _, fun ψ hψ ↦ ?_⟩
      rw [eulerLagrange_of_minimizer hB_open hB_ne hw_sph hw_min ψ]
      have hnn_in : 0 ≤ ⟪w.toLp, ψ.toLp⟫_ℝ := by
        rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
        filter_upwards [hw_nn, hψ] with x h1 h2
        simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg h2 h1
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) hnn_in
    have hw_outA : ∀ᵐ x ∂(volume : Measure E), x ∉ A → w x = 0 := φ_A.ae_zero_outside
    have hsub_null : B \ A ⊆
        {x : E | ¬(x ∈ B → 0 < w x)} ∪ {x : E | ¬(x ∉ A → w x = 0)} :=
      fun x ⟨hxB, hxA⟩ ↦ by
        by_cases h1 : 0 < w x
        · exact Or.inr fun h0 ↦ (h0 hxA ▸ h1).false
        · exact Or.inl fun hp ↦ h1 (hp hxB)
    have h1 : volume {x : E | ¬(x ∈ B → 0 < w x)} = 0 := ae_iff.mp hw_pos
    have h2 : volume {x : E | ¬(x ∉ A → w x = 0)} = 0 := ae_iff.mp hw_outA
    have h0 : volume (B \ A) ≤ 0 :=
      (measure_mono hsub_null).trans ((measure_union_le _ _).trans (by rw [h1, h2, add_zero]))
    exact hpos_diff.not_ge h0

/-- For regular open sets (`interior (closure A) = A`, e.g. any `IsC11Domain`), proper inclusion
$A \subsetneq B$ implies $|B \setminus A| > 0$ and $\lambda_1^L(B) < \lambda_1^L(A)$. -/
theorem firstLogEigenvalue_lt_of_ssubset_of_regular {A B : Set E} {hA : Bornology.IsBounded A}
    {hB : Bornology.IsBounded B} (hA_open : IsOpen A) (hA_ne : A.Nonempty)
    (hA_reg : interior (closure A) = A) (hB_open : IsOpen B) (hssub : A ⊂ B) :
    firstLogEigenvalue E B hB < firstLogEigenvalue E A hA := by
  rw [firstLogEigenvalue_lt_iff_volume_diff_pos hA_open hA_ne hB_open hssub.subset]
  have hopen_diff : IsOpen (B \ closure A) := hB_open.sdiff isClosed_closure
  have hne_diff : (B \ closure A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hB_sub : B ⊆ interior (closure A) := hB_open.subset_interior_iff.mpr hemp
    rw [hA_reg] at hB_sub
    exact hssub.not_subset hB_sub
  exact (hopen_diff.measure_pos volume hne_diff).trans_le
    (measure_mono fun x ⟨hxB, hxcl⟩ ↦ ⟨hxB, fun hxA ↦ hxcl (subset_closure hxA)⟩)

private lemma integral_inv_abs_annulus_real {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in ball (0 : ℝ) b \ ball (0 : ℝ) a, |t|⁻¹ = 2 * Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let S_pos : Set ℝ := Ico a b
  let S_neg : Set ℝ := Ioc (-b) (-a)
  have hsplit : ball (0 : ℝ) b \ ball (0 : ℝ) a = S_pos ∪ S_neg := by
    ext t
    simp only [Set.mem_sdiff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt, mem_union,
      S_pos, S_neg, mem_Ico, mem_Ioc]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩,
        fun h ↦ h.elim (fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩) (fun ⟨_, h2⟩ ↦ by linarith)⟩
    · rw [abs_of_neg ht]
      exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩,
        fun h ↦ h.elim (fun ⟨h2, _⟩ ↦ by linarith) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)⟩
  have hdisj : Disjoint S_pos S_neg :=
    disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.1, ht2.2]
  have hint_pos : IntegrableOn (fun t : ℝ ↦ |t|⁻¹) S_pos volume := by
    refine IntegrableOn.of_bound (by simp [S_pos])
      (continuous_abs.measurable.inv.aestronglyMeasurable) a⁻¹ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [abs_of_pos ht_pos, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    exact inv_anti₀ ha ht.1
  have hint_neg : IntegrableOn (fun t : ℝ ↦ |t|⁻¹) S_neg volume := by
    refine IntegrableOn.of_bound (by simp [S_neg])
      (continuous_abs.measurable.inv.aestronglyMeasurable) a⁻¹ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr ha)
    rw [abs_of_neg ht_neg, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_anti₀ ha (by linarith [ht.2])
  have hpos_eq : ∫ t in S_pos, |t|⁻¹ = Real.log (b / a) := by
    have hcongr : ∫ t in S_pos, |t|⁻¹ = ∫ t in Ico a b, t⁻¹ :=
      setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
        rw [abs_of_pos (lt_of_lt_of_le ha ht.1)]
    rw [hcongr, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha hb]
  have hneg_eq : ∫ t in S_neg, |t|⁻¹ = Real.log (b / a) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc (-b) (-a) = Ico a b := by
      ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    have hemb := (Homeomorph.neg ℝ).measurableEmbedding
    have h1 := hmp.setIntegral_preimage_emb hemb (fun t : ℝ ↦ |t|⁻¹) (Ioc (-b) (-a))
    rw [hpre] at h1
    rw [← h1]
    have hc : ∫ t in Ico a b, |-t|⁻¹ = ∫ t in Ico a b, t⁻¹ :=
      setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
        rw [abs_neg, abs_of_pos (lt_of_lt_of_le ha ht.1)]
    rw [hc, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha hb]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_pos hint_neg, hpos_eq, hneg_eq]
  ring

/-- **Universal lower bound $\lambda_1^L(\Omega) + c_d |\Omega| > 0$**: for every nonempty bounded
open subset $\Omega \subseteq E$
of dimension $d = \dim_{\mathbb{R}} E \ge 1$,
$$0 < \lambda_1^L(\Omega) + c_d |\Omega|.$$ -/
theorem firstLogEigenvalue_add_const_volume_pos {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    0 < firstLogEigenvalue E Ω hΩ + logLaplacianConst (Module.finrank ℝ E) * volume.real Ω := by
  let d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt Module.finrank_pos
  let u := firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne
  have hu_sph : ‖u.toLp‖ = 1 :=
    mem_unitL2Sphere_iff.mp (firstLogEigenfun_mem_unitL2Sphere hΩ hΩ_open hΩ_ne)
  have hu_val : logDirichletForm u u = firstLogEigenvalue E Ω hΩ :=
    logDirichletForm_firstLogEigenfun hΩ hΩ_open hΩ_ne
  rcases lt_or_eq_of_le hd_pos with hd_gt1 | hd_eq1
  · -- Case `d ≥ 2`: `ρ_d > 0`, `nearBilinearForm u u ≥ 0`, and `|farBilinearForm u u| ≤ c_d |Ω|`.
    have hd2 : 2 ≤ d := hd_gt1
    have hshift_pos : 0 < logLaplacianShift d := logLaplacianShift_pos hd2
    have hnear_nn : 0 ≤ nearBilinearForm u u := by
      rw [← inner_eq, real_inner_self_eq_norm_sq]; exact sq_nonneg _
    have hfar_le := abs_farBilinearForm_le_volume hΩ_open.measurableSet u u
    rw [hu_sph, mul_one, mul_one] at hfar_le
    have hfar_up : farBilinearForm u u ≤ logLaplacianConst d * volume.real Ω :=
      (le_abs_self _).trans hfar_le
    have hL2_one : ⟪u.toLp, u.toLp⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_sph, one_pow]
    rw [← hu_val, logDirichletForm_def, hL2_one, mul_one]
    linarith
  · -- Case `d = 1`: rearrangement comparison with the symmetric interval `ball x (|Ω| / 2)`.
    have hd1 : Module.finrank ℝ E = 1 := hd_eq1.symm
    let bE : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    let bR : OrthonormalBasis (Fin (Module.finrank ℝ ℝ)) ℝ ℝ := stdOrthonormalBasis ℝ ℝ
    let e : E ≃ₗᵢ[ℝ] ℝ := bE.equiv bR (finCongr (hd1.trans (Module.finrank_self ℝ).symm))
    have hvol_ball : ∀ (x : E) {r : ℝ}, 0 ≤ r → volume (ball x r) = ENNReal.ofReal (2 * r) := by
      intro x r hr
      let T : ℝ → E := fun t ↦ x + e.symm t
      have hmp : MeasurePreserving T volume volume :=
        (measurePreserving_add_left volume x).comp e.symm.measurePreserving
      have hpre : T ⁻¹' ball x r = Ioo (-r) r := by
        ext t
        simp only [T, mem_preimage, mem_ball, dist_self_add_left, LinearIsometryEquiv.norm_map,
          Real.norm_eq_abs, abs_lt, mem_Ioo]
      rw [← hmp.measure_preimage isOpen_ball.measurableSet.nullMeasurableSet, hpre,
        Real.volume_Ioo]
      congr 1; ring
    have hann_int : ∀ (x : E) {a b : ℝ}, 0 < a → a ≤ b →
        ∫ y in ball x b \ ball x a, (‖x - y‖)⁻¹ = 2 * Real.log (b / a) := by
      intro x a b ha hab
      let T : ℝ → E := fun t ↦ x + e.symm t
      have hmp : MeasurePreserving T volume volume :=
        (measurePreserving_add_left volume x).comp e.symm.measurePreserving
      have hemb : MeasurableEmbedding T :=
        (e.symm.toHomeomorph.trans (Homeomorph.addLeft x)).measurableEmbedding
      have hpre : T ⁻¹' (ball x b \ ball x a) = ball (0 : ℝ) b \ ball (0 : ℝ) a := by
        ext t
        simp only [T, mem_preimage, Set.mem_sdiff, mem_ball, dist_self_add_left,
          LinearIsometryEquiv.norm_map, dist_zero_right]
      have h1 := hmp.setIntegral_preimage_emb hemb (fun y : E ↦ (‖x - y‖)⁻¹)
        (ball x b \ ball x a)
      rw [hpre] at h1
      rw [← h1, ← integral_inv_abs_annulus_real ha hab]
      refine setIntegral_congr_fun (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        fun t _ ↦ ?_
      simp [T, Real.norm_eq_abs]
    let L : ℝ := volume.real Ω
    have hL_pos : 0 < L :=
      ENNReal.toReal_pos (hΩ_open.measure_pos volume hΩ_ne).ne' hΩ.measure_lt_top.ne
    let r : ℝ := L / 2
    have hr_pos : 0 < r := by dsimp [r]; positivity
    -- Pointwise potential lower bound on `x ∈ Ω`:
    -- `∫_{B_1(x) \ Ω} ‖x - y‖⁻¹ - ∫_{Ω \ B_1(x)} ‖x - y‖⁻¹ ≥ -2 log r`.
    have hpot_ge : ∀ x ∈ Ω,
        -2 * Real.log r ≤
          (∫ y in ball x 1 \ Ω, (‖x - y‖)⁻¹) - ∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹ := by
      intro x hxΩ
      obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
      let δ : ℝ := min (δ₀ / 2) (min (1 / 2) (r / 2))
      have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
      have hδ_le1 : δ ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num)
      have hδ_ler : δ ≤ r := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
      have hδ_subΩ : ball x δ ⊆ Ω :=
        (ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans hδ₀_sub
      have hint_outside : ∀ {S : Set E}, MeasurableSet S → volume S < ⊤ →
          Disjoint S (ball x δ) → IntegrableOn (fun y : E ↦ (‖x - y‖)⁻¹) S volume := by
        intro S hmS hS_fin hdisj
        refine IntegrableOn.of_bound hS_fin
          ((continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable) δ⁻¹ ?_
        filter_upwards [ae_restrict_mem hmS] with y hy
        have hynot : y ∉ ball x δ := disjoint_left.mp hdisj hy
        rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hynot
        have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hδ_pos hynot
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        exact inv_anti₀ hδ_pos hynot
      -- Common intersection `M_1 = (Ω ∩ ball x 1) \ ball x δ`.
      let M₁ : Set E := (Ω ∩ ball x 1) \ ball x δ
      have hmM₁ : MeasurableSet M₁ :=
        (hΩ_open.measurableSet.inter isOpen_ball.measurableSet).diff isOpen_ball.measurableSet
      have hu1 : (ball x 1 \ Ω) ∪ M₁ = ball x 1 \ ball x δ := by
        ext y; simp only [M₁, Set.mem_sdiff, mem_union, mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun hd ↦ h2 (hδ_subΩ hd)⟩)
            (fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ (em (y ∈ Ω)).elim (fun hy ↦ Or.inr ⟨⟨hy, h1⟩, h2⟩)
            (fun hy ↦ Or.inl ⟨h1, hy⟩)⟩
      have hu2 : (Ω \ ball x 1) ∪ M₁ = Ω \ ball x δ := by
        ext y; simp only [M₁, Set.mem_sdiff, mem_union, mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun hd ↦ h2 (ball_subset_ball hδ_le1 hd)⟩)
            (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ (em (y ∈ ball x 1)).elim (fun hy ↦ Or.inr ⟨⟨h1, hy⟩, h2⟩)
            (fun hy ↦ Or.inl ⟨h1, hy⟩)⟩
      have hd1_disj : Disjoint (ball x 1 \ Ω) M₁ :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1.1
      have hd2_disj : Disjoint (Ω \ ball x 1) M₁ :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1.2
      have hdiff_δ : (∫ y in ball x 1 \ Ω, (‖x - y‖)⁻¹) - (∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹) =
          (∫ y in ball x 1 \ ball x δ, (‖x - y‖)⁻¹) - ∫ y in Ω \ ball x δ, (‖x - y‖)⁻¹ := by
        have hA := setIntegral_union hd1_disj hmM₁
          (hint_outside (isOpen_ball.measurableSet.diff hΩ_open.measurableSet)
            ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)
            (disjoint_left.mpr fun _ h hd ↦ h.2 (hδ_subΩ hd)))
          (hint_outside hmM₁
            ((measure_mono (sdiff_subset.trans inter_subset_right)).trans_lt measure_ball_lt_top)
            disjoint_sdiff_left)
        have hB := setIntegral_union hd2_disj hmM₁
          (hint_outside (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)
            ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top)
            (disjoint_left.mpr fun _ h hd ↦ h.2 (ball_subset_ball hδ_le1 hd)))
          (hint_outside hmM₁
            ((measure_mono (sdiff_subset.trans inter_subset_right)).trans_lt measure_ball_lt_top)
            disjoint_sdiff_left)
        rw [hu1] at hA; rw [hu2] at hB; linarith
      -- Compare `∫_{Ω \ ball x δ}` with `∫_{ball x r \ ball x δ}`!
      let M_r : Set E := (Ω ∩ ball x r) \ ball x δ
      have hmMr : MeasurableSet M_r :=
        (hΩ_open.measurableSet.inter isOpen_ball.measurableSet).diff isOpen_ball.measurableSet
      have hur1 : (Ω \ ball x r) ∪ M_r = Ω \ ball x δ := by
        ext y; simp only [M_r, Set.mem_sdiff, mem_union, mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun hd ↦ h2 (ball_subset_ball hδ_ler hd)⟩)
            (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ (em (y ∈ ball x r)).elim (fun hy ↦ Or.inr ⟨⟨h1, hy⟩, h2⟩)
            (fun hy ↦ Or.inl ⟨h1, hy⟩)⟩
      have hur2 : (ball x r \ Ω) ∪ M_r = ball x r \ ball x δ := by
        ext y; simp only [M_r, Set.mem_sdiff, mem_union, mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun hd ↦ h2 (hδ_subΩ hd)⟩)
            (fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩),
          fun ⟨h1, h2⟩ ↦ (em (y ∈ Ω)).elim (fun hy ↦ Or.inr ⟨⟨hy, h1⟩, h2⟩)
            (fun hy ↦ Or.inl ⟨h1, hy⟩)⟩
      have hdr1 : Disjoint (Ω \ ball x r) M_r :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1.2
      have hdr2 : Disjoint (ball x r \ Ω) M_r :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1.1
      have hvol_eq : volume.real (Ω \ ball x r) = volume.real (ball x r \ Ω) := by
        have hvB : volume.real (ball x r) = L := by
          rw [measureReal_def, hvol_ball x hr_pos.le,
            ENNReal.toReal_ofReal (by positivity)]
          dsimp [r]; ring
        have h1 : volume.real (Ω \ ball x r) + volume.real (Ω ∩ ball x r) = L := by
          have hu : (Ω \ ball x r) ∪ (Ω ∩ ball x r) = Ω := sdiff_union_inter Ω (ball x r)
          have hd_1 : Disjoint (Ω \ ball x r) (Ω ∩ ball x r) :=
            disjoint_sdiff_self_left.mono_right inter_subset_right
          have h := measureReal_union (μ := (volume : Measure E)) hd_1
            (hΩ_open.measurableSet.inter isOpen_ball.measurableSet)
            ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top).ne
            ((measure_mono inter_subset_left).trans_lt hΩ.measure_lt_top).ne
          rw [hu] at h; exact h.symm
        have h2 : volume.real (ball x r \ Ω) + volume.real (Ω ∩ ball x r) = L := by
          have hu : (ball x r \ Ω) ∪ (Ω ∩ ball x r) = ball x r := by
            rw [inter_comm]; exact sdiff_union_inter (ball x r) Ω
          have hd_2 : Disjoint (ball x r \ Ω) (Ω ∩ ball x r) :=
            disjoint_sdiff_self_left.mono_right inter_subset_left
          have h := measureReal_union (μ := (volume : Measure E)) hd_2
            (hΩ_open.measurableSet.inter isOpen_ball.measurableSet)
            ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
            ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
          rw [hu, hvB] at h; exact h.symm
        linarith
      have hint_Ω_le : ∫ y in Ω \ ball x δ, (‖x - y‖)⁻¹ ≤
          ∫ y in ball x r \ ball x δ, (‖x - y‖)⁻¹ := by
        have hI1 := setIntegral_union hdr1 hmMr
          (hint_outside (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)
            ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top)
            (disjoint_left.mpr fun _ h hd ↦ h.2 (ball_subset_ball hδ_ler hd)))
          (hint_outside hmMr
            ((measure_mono (sdiff_subset.trans inter_subset_right)).trans_lt measure_ball_lt_top)
            disjoint_sdiff_left)
        have hI2 := setIntegral_union hdr2 hmMr
          (hint_outside (isOpen_ball.measurableSet.diff hΩ_open.measurableSet)
            ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)
            (disjoint_left.mpr fun _ h hd ↦ h.2 (hδ_subΩ hd)))
          (hint_outside hmMr
            ((measure_mono (sdiff_subset.trans inter_subset_right)).trans_lt measure_ball_lt_top)
            disjoint_sdiff_left)
        rw [hur1] at hI1; rw [hur2] at hI2
        have hup : ∫ y in Ω \ ball x r, (‖x - y‖)⁻¹ ≤ volume.real (Ω \ ball x r) * r⁻¹ := by
          rw [← smul_eq_mul, ← setIntegral_const]
          refine setIntegral_mono_on
            (hint_outside (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)
              ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top)
              (disjoint_left.mpr fun _ h hd ↦ h.2 (ball_subset_ball hδ_ler hd)))
            (integrableOn_const ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top).ne)
            (hΩ_open.measurableSet.diff isOpen_ball.measurableSet) fun y hy ↦ ?_
          have hge_r : r ≤ ‖x - y‖ := by
            have hn := hy.2; rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hn; exact hn
          exact inv_anti₀ hr_pos hge_r
        have hlow : volume.real (ball x r \ Ω) * r⁻¹ ≤ ∫ y in ball x r \ Ω, (‖x - y‖)⁻¹ := by
          rw [← smul_eq_mul, ← setIntegral_const]
          refine setIntegral_mono_on
            (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne)
            (hint_outside (isOpen_ball.measurableSet.diff hΩ_open.measurableSet)
              ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top)
              (disjoint_left.mpr fun _ h hd ↦ h.2 (hδ_subΩ hd)))
            (isOpen_ball.measurableSet.diff hΩ_open.measurableSet) fun y hy ↦ ?_
          have hlt_r : ‖x - y‖ < r := by
            have hm := hy.1; rwa [mem_ball, dist_comm, dist_eq_norm] at hm
          have hge_δ : δ ≤ ‖x - y‖ := by
            have hn : y ∉ ball x δ := fun hd ↦ hy.2 (hδ_subΩ hd)
            rwa [mem_ball, dist_comm, dist_eq_norm, not_lt] at hn
          exact inv_anti₀ (lt_of_lt_of_le hδ_pos hge_δ) hlt_r.le
        rw [hvol_eq] at hup
        linarith
      rw [hdiff_δ]
      have ha1 := hann_int x hδ_pos hδ_le1
      have har := hann_int x hδ_pos hδ_ler
      have hlog_sub : 2 * Real.log (1 / δ) - 2 * Real.log (r / δ) = -2 * Real.log r := by
        rw [Real.log_div one_ne_zero hδ_pos.ne', Real.log_one,
          Real.log_div hr_pos.ne' hδ_pos.ne']
        ring
      linarith
    -- Combine `hpot_ge` with `nearBilinearForm u u` and `farBilinearForm u u`!
    have hnear_ge : ∫ x in Ω, (u x) ^ 2 * (∫ y in ball x 1 \ Ω, (‖x - y‖)⁻¹) ≤
        nearBilinearForm u u := by
      rw [nearBilinearForm_def, hd1, logLaplacianConst_one]
      let R₁ : Set (E × E) := Ω ×ˢ Ωᶜ
      let R₂ : Set (E × E) := Ωᶜ ×ˢ Ω
      have hmR₁ : MeasurableSet R₁ := hΩ_open.measurableSet.prod hΩ_open.measurableSet.compl
      have hmR₂ : MeasurableSet R₂ := hΩ_open.measurableSet.compl.prod hΩ_open.measurableSet
      have hdisjR : Disjoint R₁ R₂ := disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
      have hint_nn : Integrable
          (fun p : E × E ↦ (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2))
          volume := integrable_nearField_diff_mul u u
      have hle_union : (1 / 2 : ℝ) *
          ((∫ p in R₁, (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2)) +
            ∫ p in R₂, (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2)) ≤
          (1 / 2 : ℝ) * ∫ p : E × E,
            (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← setIntegral_union hdisjR hmR₂ hint_nn.integrableOn hint_nn.integrableOn]
        exact setIntegral_le_integral hint_nn (.of_forall fun p ↦
          mul_nonneg (by rw [← sq]; exact sq_nonneg _) (logNearKernel_nonneg _))
      have hR₁_eq_R₂ :
          ∫ p in R₂, (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2) =
          ∫ p in R₁, (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2) := by
        have hint_p : Integrable
            (fun p : E × E ↦ (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2))
            ((volume : Measure E).prod (volume : Measure E)) := by
          simpa [Measure.volume_eq_prod E E] using hint_nn
        have hp2 : Integrable
            (fun p : E × E ↦ (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2))
            ((volume.restrict Ωᶜ).prod (volume.restrict Ω)) := by
          rw [Measure.prod_restrict]; exact hint_p.integrableOn
        have hp1 : Integrable
            (fun p : E × E ↦ (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2))
            ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
          rw [Measure.prod_restrict]; exact hint_p.integrableOn
        rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict,
          ← Measure.prod_restrict, integral_prod_symm _ hp2,
          integral_prod _ hp1]
        refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
        dsimp; rw [← logNearKernel_neg (y - x), neg_sub]; ring
      have hR₁_eval :
          ∫ p in R₁, (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2) =
            ∫ x in Ω, (u x) ^ 2 * (∫ y in ball x 1 \ Ω, (‖x - y‖)⁻¹) := by
        have hcongr : (∫ p in R₁,
            (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2)) =
            ∫ p in R₁, (u p.1) ^ 2 * logNearKernel E (p.1 - p.2) := by
          refine setIntegral_congr_ae hmR₁ ?_
          have hout2 : ∀ᵐ p : E × E ∂volume, p.2 ∉ Ω → u p.2 = 0 := by
            rw [Measure.volume_eq_prod E E]
            exact QuasiMeasurePreserving.ae
              (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
                (ν := (volume : Measure E))) u.ae_zero_outside
          filter_upwards [hout2] with p hp ⟨_, hp2⟩
          rw [hp hp2, sub_zero, sq]
        rw [hcongr]
        have hint_sqk : IntegrableOn
            (fun p : E × E ↦ (u p.1) ^ 2 * logNearKernel E (p.1 - p.2))
            (Ω ×ˢ Ωᶜ) ((volume : Measure E).prod (volume : Measure E)) := by
          have hi : IntegrableOn
              (fun p : E × E ↦ (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2))
              R₁ volume := hint_nn.integrableOn
          have hi2 : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * logNearKernel E (p.1 - p.2))
              R₁ volume := by
            refine hi.congr_fun_ae ?_
            have hout2 : ∀ᵐ p : E × E ∂volume, p.2 ∉ Ω → u p.2 = 0 := by
              rw [Measure.volume_eq_prod E E]
              exact QuasiMeasurePreserving.ae
                (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
                  (ν := (volume : Measure E))) u.ae_zero_outside
            filter_upwards [ae_restrict_mem hmR₁, ae_restrict_of_ae hout2] with p ⟨_, hp2⟩ hp
            rw [hp hp2, sub_zero, sq]
          simpa [R₁, Measure.volume_eq_prod E E] using hi2
        dsimp [IntegrableOn] at hint_sqk
        rw [← Measure.prod_restrict] at hint_sqk
        rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict,
          integral_prod _ hint_sqk]
        refine setIntegral_congr_fun hΩ_open.measurableSet fun x hxΩ ↦ ?_
        dsimp only
        rw [integral_const_mul]
        congr 1
        rw [← integral_indicator hΩ_open.measurableSet.compl,
          ← integral_indicator (isOpen_ball.measurableSet.diff hΩ_open.measurableSet)]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hyΩ : y ∈ Ω
        · have h1 : y ∉ Ωᶜ := not_not.mpr hyΩ
          have h2 : y ∉ ball x 1 \ Ω := fun h ↦ h.2 hyΩ
          simp [h1, h2]
        · have h1 : y ∈ Ωᶜ := hyΩ
          by_cases hyB : y ∈ ball x 1
          · have h2 : y ∈ ball x 1 \ Ω := ⟨hyB, hyΩ⟩
            rw [mem_ball, dist_comm, dist_eq_norm] at hyB
            have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyΩ (h ▸ hxΩ))
            simp [h1, h2, logNearKernel_def, hxy, hyB, hd1]
          · have h2 : y ∉ ball x 1 \ Ω := fun h ↦ hyB h.1
            rw [mem_ball, dist_comm, dist_eq_norm] at hyB
            simp [h1, h2, logNearKernel_def, hyB]
      rw [hR₁_eq_R₂, hR₁_eval] at hle_union
      linarith
    have hfar_le : farBilinearForm u u ≤
        ∫ x in Ω, (u x) ^ 2 * (∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹) := by
      rw [farBilinearForm_def, hd1, logLaplacianConst_one, one_mul]
      have hint_u2 : IntegrableOn (fun x : E ↦ (u x) ^ 2) Ω volume :=
        ((Lp.memLp u.toLp).integrable_sq).integrableOn
      have hint_j : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2))
          (Ω ×ˢ Ω) volume := by
        have hprod : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * (1 : ℝ)) (Ω ×ˢ Ω) volume := by
          dsimp [IntegrableOn]; rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict]
          exact hint_u2.mul_prod (integrableOn_const hΩ.measure_lt_top.ne)
        have hm_j : AEStronglyMeasurable
            (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2))
            (volume.restrict (Ω ×ˢ Ω)) := by
          have hm_all : AEStronglyMeasurable
              (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2)) volume := by
            rw [Measure.volume_eq_prod E E]
            exact (((aemeasurable_coe u).comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
                (ν := (volume : Measure E)))).pow_const 2 |>.mul
                (measurable_logFarKernel.aemeasurable.comp_measurable measurable_sub)
                ).aestronglyMeasurable
          exact hm_all.restrict
        refine hprod.mono' hm_j (.of_forall fun p ↦ ?_)
        dsimp
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (logFarKernel_nonneg _))]
        exact mul_le_mul_of_nonneg_left (logFarKernel_le_one _) (sq_nonneg _)
      have hint_j2 : IntegrableOn (fun p : E × E ↦ (u p.2) ^ 2 * logFarKernel E (p.1 - p.2))
          (Ω ×ˢ Ω) volume := by
        have hp : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2))
            (Ω ×ˢ Ω) ((volume : Measure E).prod (volume : Measure E)) := by
          simpa [Measure.volume_eq_prod E E] using hint_j
        dsimp [IntegrableOn]; rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict]
        dsimp [IntegrableOn] at hp; rw [← Measure.prod_restrict] at hp
        exact hp.swap.congr (.of_forall fun p ↦ by
          dsimp; rw [← logFarKernel_neg (p.1 - p.2), neg_sub])
      have hsymm_j : ∫ p in Ω ×ˢ Ω, (u p.2) ^ 2 * logFarKernel E (p.1 - p.2) =
          ∫ p in Ω ×ˢ Ω, (u p.1) ^ 2 * logFarKernel E (p.1 - p.2) := by
        have hp1 : Integrable (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2))
            ((volume.restrict Ω).prod (volume.restrict Ω)) := by
          rw [Measure.prod_restrict]
          simpa [IntegrableOn, Measure.volume_eq_prod E E] using hint_j
        have hp2 : Integrable (fun p : E × E ↦ (u p.2) ^ 2 * logFarKernel E (p.1 - p.2))
            ((volume.restrict Ω).prod (volume.restrict Ω)) := by
          rw [Measure.prod_restrict]
          simpa [IntegrableOn, Measure.volume_eq_prod E E] using hint_j2
        rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict,
          integral_prod_symm _ hp2, integral_prod _ hp1]
        refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
        dsimp; rw [← logFarKernel_neg (y - x), neg_sub]
      have hsupp : ∫ p : E × E, u p.1 * u p.2 * logFarKernel E (p.1 - p.2) =
          ∫ p in Ω ×ˢ Ω, u p.1 * u p.2 * logFarKernel E (p.1 - p.2) := by
        rw [← integral_indicator (hΩ_open.measurableSet.prod hΩ_open.measurableSet)]
        refine integral_congr_ae ?_
        rw [Measure.volume_eq_prod E E]
        filter_upwards [QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
            (ν := (volume : Measure E))) u.ae_zero_outside,
          QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
            (ν := (volume : Measure E))) u.ae_zero_outside] with p hp1 hp2
        by_cases hm : p ∈ Ω ×ˢ Ω
        · simp [hm]
        · rw [indicator_of_notMem hm]
          by_cases h1 : p.1 ∈ Ω
          · have h2 : p.2 ∉ Ω := fun h2 ↦ hm ⟨h1, h2⟩
            simp [hp2 h2]
          · simp [hp1 h1]
      rw [hsupp]
      have hcs_am : ∫ p in Ω ×ˢ Ω, u p.1 * u p.2 * logFarKernel E (p.1 - p.2) ≤
          ∫ p in Ω ×ˢ Ω, (1 / 2 : ℝ) *
            ((u p.1) ^ 2 * logFarKernel E (p.1 - p.2) +
              (u p.2) ^ 2 * logFarKernel E (p.1 - p.2)) := by
        refine setIntegral_mono_on (integrable_farField_mul u u).integrableOn
          ((hint_j.add hint_j2).const_mul (1 / 2))
          (hΩ_open.measurableSet.prod hΩ_open.measurableSet) fun p _ ↦ ?_
        have hj := logFarKernel_nonneg (p.1 - p.2)
        have ham : u p.1 * u p.2 ≤ (1 / 2 : ℝ) * ((u p.1) ^ 2 + (u p.2) ^ 2) := by
          nlinarith [sq_nonneg (u p.1 - u p.2)]
        calc u p.1 * u p.2 * logFarKernel E (p.1 - p.2)
            ≤ ((1 / 2 : ℝ) * ((u p.1) ^ 2 + (u p.2) ^ 2)) * logFarKernel E (p.1 - p.2) :=
              mul_le_mul_of_nonneg_right ham hj
          _ = (1 / 2 : ℝ) * ((u p.1) ^ 2 * logFarKernel E (p.1 - p.2) +
                (u p.2) ^ 2 * logFarKernel E (p.1 - p.2)) := by ring
      have heval_j : ∫ p in Ω ×ˢ Ω, (u p.1) ^ 2 * logFarKernel E (p.1 - p.2) =
          ∫ x in Ω, (u x) ^ 2 * (∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹) := by
        have hp : Integrable (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2))
            ((volume.restrict Ω).prod (volume.restrict Ω)) := by
          rw [Measure.prod_restrict]
          simpa [IntegrableOn, Measure.volume_eq_prod E E] using hint_j
        rw [Measure.volume_eq_prod E E, ← Measure.prod_restrict,
          integral_prod _ hp]
        refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
        dsimp only
        rw [integral_const_mul]
        congr 1
        rw [← integral_indicator hΩ_open.measurableSet,
          ← integral_indicator (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hyΩ : y ∈ Ω
        · by_cases hyB : y ∈ ball x 1
          · have h2 : y ∉ Ω \ ball x 1 := fun h ↦ h.2 hyB
            rw [mem_ball, dist_comm, dist_eq_norm] at hyB
            simp [hyΩ, h2, logFarKernel_def, hyB]
          · have h2 : y ∈ Ω \ ball x 1 := ⟨hyΩ, hyB⟩
            rw [mem_ball, dist_comm, dist_eq_norm] at hyB
            simp [hyΩ, h2, logFarKernel_def, hyB, hd1]
        · have h2 : y ∉ Ω \ ball x 1 := fun h ↦ hyΩ h.1
          simp [hyΩ, h2]
      calc ∫ p in Ω ×ˢ Ω, u p.1 * u p.2 * logFarKernel E (p.1 - p.2)
          ≤ (1 / 2 : ℝ) * ((∫ p in Ω ×ˢ Ω, (u p.1) ^ 2 * logFarKernel E (p.1 - p.2)) +
              ∫ p in Ω ×ˢ Ω, (u p.2) ^ 2 * logFarKernel E (p.1 - p.2)) := by
            rwa [integral_const_mul, integral_add hint_j hint_j2] at hcs_am
        _ = ∫ x in Ω, (u x) ^ 2 * (∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹) := by
            rw [hsymm_j, heval_j]; ring
    -- Integrate `hpot_ge` against `(u x)^2` over `x ∈ Ω`!
    have hint_pot1 : IntegrableOn
        (fun x : E ↦ (u x) ^ 2 * (∫ y in ball x 1 \ Ω, (‖x - y‖)⁻¹)) Ω volume := by
      have hi : IntegrableOn
          (fun p : E × E ↦ (u p.1 - u p.2) * (u p.1 - u p.2) * logNearKernel E (p.1 - p.2))
          (Ω ×ˢ Ωᶜ) ((volume : Measure E).prod (volume : Measure E)) := by
        simpa [Measure.volume_eq_prod E E] using
          (integrable_nearField_diff_mul u u).integrableOn (s := Ω ×ˢ Ωᶜ)
      have hi2 : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * logNearKernel E (p.1 - p.2))
          (Ω ×ˢ Ωᶜ) ((volume : Measure E).prod (volume : Measure E)) := by
        refine hi.congr_fun_ae ?_
        have hout2 : ∀ᵐ p : E × E ∂((volume : Measure E).prod (volume : Measure E)),
            p.2 ∉ Ω → u p.2 = 0 :=
          QuasiMeasurePreserving.ae
            (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
              (ν := (volume : Measure E))) u.ae_zero_outside
        filter_upwards [ae_restrict_mem (hΩ_open.measurableSet.prod hΩ_open.measurableSet.compl),
          ae_restrict_of_ae hout2] with p ⟨_, hp2⟩ hp
        rw [hp hp2, sub_zero, sq]
      dsimp [IntegrableOn] at hi2; rw [← Measure.prod_restrict] at hi2
      refine hi2.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
      rw [integral_const_mul]; congr 1
      rw [← integral_indicator hΩ_open.measurableSet.compl,
        ← integral_indicator (isOpen_ball.measurableSet.diff hΩ_open.measurableSet)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hyΩ : y ∈ Ω
      · have h1 : y ∉ Ωᶜ := not_not.mpr hyΩ
        have h2 : y ∉ ball x 1 \ Ω := fun h ↦ h.2 hyΩ
        simp [h1, h2]
      · have h1 : y ∈ Ωᶜ := hyΩ
        by_cases hyB : y ∈ ball x 1
        · have h2 : y ∈ ball x 1 \ Ω := ⟨hyB, hyΩ⟩
          rw [mem_ball, dist_comm, dist_eq_norm] at hyB
          have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyΩ (h ▸ hxΩ))
          simp [h1, h2, logNearKernel_def, hxy, hyB, hd1]
        · have h2 : y ∉ ball x 1 \ Ω := fun h ↦ hyB h.1
          rw [mem_ball, dist_comm, dist_eq_norm] at hyB
          simp [h1, h2, logNearKernel_def, hyB]
    have hint_pot2 : IntegrableOn
        (fun x : E ↦ (u x) ^ 2 * (∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹)) Ω volume := by
      have hint_u2 : IntegrableOn (fun x : E ↦ (u x) ^ 2) Ω volume :=
        ((Lp.memLp u.toLp).integrable_sq).integrableOn
      refine (hint_u2.mul_const L).mono' ?_ (.of_forall fun x ↦ ?_)
      · have hp : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * logFarKernel E (p.1 - p.2))
            (Ω ×ˢ Ω) ((volume : Measure E).prod (volume : Measure E)) := by
          have hprod : IntegrableOn (fun p : E × E ↦ (u p.1) ^ 2 * (1 : ℝ))
              (Ω ×ˢ Ω) ((volume : Measure E).prod (volume : Measure E)) := by
            dsimp [IntegrableOn]; rw [← Measure.prod_restrict]
            exact hint_u2.mul_prod (integrableOn_const hΩ.measure_lt_top.ne)
          refine hprod.mono' ?_ (.of_forall fun p ↦ ?_)
          · rw [← Measure.prod_restrict]
            exact (((aemeasurable_coe u).restrict.comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω)
                (ν := volume.restrict Ω))).pow_const 2 |>.mul
              (measurable_logFarKernel.aemeasurable.comp_measurable measurable_sub)
              ).aestronglyMeasurable
          · dsimp
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (logFarKernel_nonneg _))]
            exact mul_le_mul_of_nonneg_left (logFarKernel_le_one _) (sq_nonneg _)
        dsimp [IntegrableOn] at hp; rw [← Measure.prod_restrict] at hp
        refine hp.integral_prod_left.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x _
        rw [integral_const_mul]; congr 1
        rw [← integral_indicator hΩ_open.measurableSet,
          ← integral_indicator (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hyΩ : y ∈ Ω
        · by_cases hyB : y ∈ ball x 1
          · have h2 : y ∉ Ω \ ball x 1 := fun h ↦ h.2 hyB
            rw [mem_ball, dist_comm, dist_eq_norm] at hyB
            simp [hyΩ, h2, logFarKernel_def, hyB]
          · have h2 : y ∈ Ω \ ball x 1 := ⟨hyΩ, hyB⟩
            rw [mem_ball, dist_comm, dist_eq_norm] at hyB
            simp [hyΩ, h2, logFarKernel_def, hyB, hd1]
        · have h2 : y ∉ Ω \ ball x 1 := fun h ↦ hyΩ h.1
          simp [hyΩ, h2]
      · dsimp
        have hint_le : ∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹ ≤ L := by
          have hb_on : IntegrableOn (fun y : E ↦ (‖x - y‖)⁻¹) (Ω \ ball x 1) volume := by
            refine IntegrableOn.of_bound
              ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top)
              ((continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable) 1 ?_
            filter_upwards [ae_restrict_mem (hΩ_open.measurableSet.diff isOpen_ball.measurableSet)]
              with y hy
            have hn := hy.2; rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hn
            rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
            exact inv_le_one_of_one_le₀ hn
          calc ∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹
              ≤ ∫ _ in Ω \ ball x 1, (1 : ℝ) := by
                refine setIntegral_mono_on hb_on
                  (integrableOn_const ((measure_mono sdiff_subset).trans_lt hΩ.measure_lt_top).ne)
                  (hΩ_open.measurableSet.diff isOpen_ball.measurableSet) fun y hy ↦ ?_
                have hn := hy.2; rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hn
                exact inv_le_one_of_one_le₀ hn
            _ = volume.real (Ω \ ball x 1) := by rw [setIntegral_const, smul_eq_mul, mul_one]
            _ ≤ L := measureReal_mono sdiff_subset hΩ.measure_lt_top.ne
        have hnn_int : 0 ≤ ∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹ :=
          integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn_int)]
        exact mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
    have hu_int_Ω : ∫ x in Ω, (u x) ^ 2 = 1 := by
      have h1 : ∫ x : E, (u x) ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu_sph
        have hc : (∫ x : E, ⟪(u.toLp : E → ℝ) x, (u.toLp : E → ℝ) x⟫_ℝ) = ∫ x : E, (u x) ^ 2 :=
          integral_congr_ae (.of_forall fun _ ↦ by simp [coe_apply, sq])
        rwa [one_pow, ← real_inner_self_eq_norm_sq, L2.inner_def, hc] at h
      rw [← h1, ← integral_indicator hΩ_open.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [u.ae_zero_outside] with x hx
      by_cases hm : x ∈ Ω <;> simp [hm, hx]
    have hdiff_ge : -2 * Real.log r ≤ nearBilinearForm u u - farBilinearForm u u := by
      have h1 : ∫ x in Ω, (u x) ^ 2 * (-2 * Real.log r) ≤
          ∫ x in Ω, ((u x) ^ 2 * (∫ y in ball x 1 \ Ω, (‖x - y‖)⁻¹) -
            (u x) ^ 2 * (∫ y in Ω \ ball x 1, (‖x - y‖)⁻¹)) := by
        refine setIntegral_mono_on
          (((Lp.memLp u.toLp).integrable_sq).integrableOn.mul_const _)
          (hint_pot1.sub hint_pot2) hΩ_open.measurableSet fun x hx ↦ ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (hpot_ge x hx) (sq_nonneg _)
      rw [integral_mul_const, hu_int_Ω, one_mul, integral_sub hint_pot1 hint_pot2] at h1
      linarith
    have hL2_one : ⟪u.toLp, u.toLp⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_sph, one_pow]
    have hlog_r_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    have hgam_lt := Real.eulerMascheroniConstant_lt_two_thirds
    rw [← hu_val, logDirichletForm_def, hd1, logLaplacianConst_one, logLaplacianShift_one,
      hL2_one, one_mul, mul_one]
    change 0 < nearBilinearForm u u - farBilinearForm u u +
      (-2 * Real.eulerMascheroniConstant) + L
    have hLr : L = 2 * r := by dsimp [r]; ring
    linarith

end DomainMonotonicityAndLowerBound

/-! ### 2. Second Dirichlet Eigenvalue $\lambda_2^L(\Omega)$ -/

/-- Orthogonal unit $L^2$-sphere
$\mathcal{P}_\perp(\Omega) = \{u \in \mathcal{P}(\Omega) : \langle u, \varphi_1 \rangle_{L^2} =
0\}$. -/
@[expose] def orthUnitL2Sphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    Set (LogDirichletSpace E Ω hΩ) :=
  {u ∈ unitL2Sphere E Ω hΩ |
    ⟪u.toLp, (firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne).toLp⟫_ℝ = 0}

section SecondEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

theorem orthUnitL2Sphere_nonempty (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) : (orthUnitL2Sphere E Ω hΩ hΩ_open hΩ_ne).Nonempty := by
  obtain ⟨u₁, u₂, -, -, -, -, hlin⟩ := exists_disjoint_ballTent_pair hΩ hΩ_open hΩ_ne
  let φ₁ := firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne
  let a₁ : ℝ := ⟪u₁.toLp, φ₁.toLp⟫_ℝ
  let a₂ : ℝ := ⟪u₂.toLp, φ₁.toLp⟫_ℝ
  by_cases ha₁ : a₁ = 0
  · have hu₁_ne : u₁ ≠ 0 := hlin.ne_zero 0
    have hn : 0 < ‖u₁.toLp‖ := norm_pos_iff.mpr fun h ↦ hu₁_ne (toLp_injective h)
    refine ⟨‖u₁.toLp‖⁻¹ • u₁, ⟨?_, ?_⟩⟩
    · rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · rw [toLp_smul, real_inner_smul_left]
      dsimp [a₁, φ₁] at ha₁
      rw [ha₁, mul_zero]
  · let w : LogDirichletSpace E Ω hΩ := a₂ • u₁ - a₁ • u₂
    have hw_ne : w ≠ 0 := by
      intro h0
      have hcomb : a₂ • ![u₁, u₂] 0 + (-a₁) • ![u₁, u₂] 1 = 0 := by
        simpa [w, sub_eq_add_neg] using h0
      rw [Fintype.linearIndependent_iff] at hlin
      have h1 := hlin ![a₂, -a₁] (by simpa [Fin.sum_univ_two] using hcomb) 1
      exact ha₁ (neg_eq_zero.mp h1)
    have hn : 0 < ‖w.toLp‖ := norm_pos_iff.mpr fun h ↦ hw_ne (toLp_injective h)
    refine ⟨‖w.toLp‖⁻¹ • w, ⟨?_, ?_⟩⟩
    · rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · rw [toLp_smul, real_inner_smul_left]
      have horth : ⟪w.toLp, φ₁.toLp⟫_ℝ = 0 := by
        change ⟪a₂ • u₁.toLp - a₁ • u₂.toLp, φ₁.toLp⟫_ℝ = 0
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        dsimp [a₁, a₂]; ring
      rw [horth, mul_zero]

end SecondEigenvalue

/-- Second Dirichlet eigenvalue $\lambda_2^L(\Omega)$ of the logarithmic Laplacian $L_\Delta$:
$$\lambda_2^L(\Omega) = \inf \bigl\{ \mathcal{E}_L(u, u) : u \in \mathcal{P}(\Omega),\ \langle u,
\varphi_1 \rangle_{L^2(E)} = 0 \bigr\}.$$ -/
@[expose] def secondLogEigenvalue (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) : ℝ :=
  sInf ((fun u : LogDirichletSpace E Ω hΩ ↦ logDirichletForm u u) ''
    orthUnitL2Sphere E Ω hΩ hΩ_open hΩ_ne)

section SecondEigenvalue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Set E} {hΩ : Bornology.IsBounded Ω}

/-- **Attainment and weak eigenfunction property of $\lambda_2^L(\Omega)$**: there exists
$\varphi_2 \in \mathcal{P}_\perp(\Omega)$ attaining $\lambda_2^L(\Omega)$ and solving
$\mathcal{E}_L(\varphi_2, \psi) = \lambda_2^L(\Omega) \langle \varphi_2, \psi \rangle_{L^2(E)}$ for
all $\psi \in \mathbb{H}(\Omega)$. -/
theorem exists_secondLogEigenfun (hΩ : Bornology.IsBounded Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ∃ φ₂ : LogDirichletSpace E Ω hΩ,
      φ₂ ∈ orthUnitL2Sphere E Ω hΩ hΩ_open hΩ_ne ∧
      logDirichletForm φ₂ φ₂ = secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne ∧
      ∀ ψ : LogDirichletSpace E Ω hΩ,
        logDirichletForm φ₂ ψ =
          secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne * ⟪φ₂.toLp, ψ.toLp⟫_ℝ := by
  let S := orthUnitL2Sphere E Ω hΩ hΩ_open hΩ_ne
  let lam₂ := secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne
  let φ₁ := firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne
  have hbdd_S : BddBelow ((fun u : LogDirichletSpace E Ω hΩ ↦ logDirichletForm u u) '' S) :=
    (bddBelow_logDirichletForm_unitL2Sphere hΩ).mono (image_mono fun _ h ↦ h.1)
  have hne_img : ((fun u : LogDirichletSpace E Ω hΩ ↦ logDirichletForm u u) '' S).Nonempty :=
    (orthUnitL2Sphere_nonempty hΩ hΩ_open hΩ_ne).image _
  have hex_seq : ∀ n : ℕ, ∃ u ∈ S, logDirichletForm u u < lam₂ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ :=
      exists_lt_of_csInf_lt hne_img
        (lt_add_of_pos_right lam₂ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨u, hu, hu_lt⟩
  choose u hu_S hu_lt using hex_seq
  obtain ⟨C, _, hC⟩ := exists_norm_sq_le_logDirichletForm_add hΩ
  have hbdd_u : Bornology.IsBounded (range u) := by
    let B : ℝ := Real.sqrt (max (lam₂ + 1 + C) 1)
    refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := hC (u n)
    rw [mem_unitL2Sphere_iff.mp (hu_S n).1, one_pow, mul_one] at h1
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    have hsq_le : ‖u n‖ ^ 2 ≤ B ^ 2 := by
      dsimp [B]; rw [Real.sq_sqrt (by positivity)]
      exact (by linarith [hu_lt n] : ‖u n‖ ^ 2 ≤ lam₂ + 1 + C).trans (le_max_left _ _)
    exact le_of_sq_le_sq hsq_le (by positivity)
  obtain ⟨φ₂, σ, hσ, hwk, hL2⟩ := exists_subseq_weak_and_L2_tendsto hbdd_u
  have hφ₂_S : φ₂ ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [mem_unitL2Sphere_iff]
      have hc : Tendsto (fun k ↦ ‖(u (σ k)).toLp‖) atTop (𝓝 ‖φ₂.toLp‖) := hL2.norm
      have hconst : (fun k ↦ ‖(u (σ k)).toLp‖) = fun _ ↦ (1 : ℝ) := by
        ext k; exact mem_unitL2Sphere_iff.mp (hu_S (σ k)).1
      rw [hconst] at hc
      exact tendsto_nhds_unique hc tendsto_const_nhds
    · have hc : Tendsto (fun k ↦ ⟪(u (σ k)).toLp, φ₁.toLp⟫_ℝ) atTop (𝓝 ⟪φ₂.toLp, φ₁.toLp⟫_ℝ) :=
        ((continuous_id.inner continuous_const).tendsto _).comp hL2
      have hconst : (fun k ↦ ⟪(u (σ k)).toLp, φ₁.toLp⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
        ext k; exact (hu_S (σ k)).2
      rw [hconst] at hc
      exact tendsto_nhds_unique hc tendsto_const_nhds
  have hlim_val : Tendsto (fun k ↦ logDirichletForm (u (σ k)) (u (σ k))) atTop (𝓝 lam₂) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ csInf_le hbdd_S ⟨u (σ k), hu_S (σ k), rfl⟩)
      (fun k ↦ (hu_lt (σ k)).le)
    have h1 : Tendsto (fun n : ℕ ↦ lam₂ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (lam₂ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp : (fun k ↦ lam₂ + 1 / ((σ k : ℝ) + 1)) =
        (fun n : ℕ ↦ lam₂ + 1 / ((n : ℝ) + 1)) ∘ σ := rfl
    rw [hcomp, add_zero] at *
    exact h1.comp hσ.tendsto_atTop
  have hφ₂_min : logDirichletForm φ₂ φ₂ = lam₂ :=
    le_antisymm (logDirichletForm_le_of_weak_and_L2_tendsto hwk hL2 hlim_val)
      (csInf_le hbdd_S ⟨φ₂, hφ₂_S, rfl⟩)
  -- Euler–Lagrange equation on `{φ₁}⊥` extended to all `ψ` via `ψ = (ψ - c φ₁) + c φ₁`!
  have hray_orth : ∀ w : LogDirichletSpace E Ω hΩ, ⟪w.toLp, φ₁.toLp⟫_ℝ = 0 →
      lam₂ * ‖w.toLp‖ ^ 2 ≤ logDirichletForm w w := by
    intro w hw_orth
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hn : 0 < ‖w.toLp‖ := norm_pos_iff.mpr fun h ↦ hw0 (toLp_injective h)
      have hmS : ‖w.toLp‖⁻¹ • w ∈ S := by
        refine ⟨?_, ?_⟩
        · rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
        · rw [toLp_smul, real_inner_smul_left, hw_orth, mul_zero]
      have hle := csInf_le hbdd_S ⟨‖w.toLp‖⁻¹ • w, hmS, rfl⟩
      dsimp at hle
      rw [logDirichletForm_smul_left, logDirichletForm_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w.toLp‖)
      exact hmul.trans_eq (by field_simp [hn.ne'])
  have hel_orth : ∀ z : LogDirichletSpace E Ω hΩ, ⟪z.toLp, φ₁.toLp⟫_ℝ = 0 →
      logDirichletForm φ₂ z = lam₂ * ⟪φ₂.toLp, z.toLp⟫_ℝ := by
    intro z hz_orth
    let A : ℝ := logDirichletForm φ₂ z - lam₂ * ⟪φ₂.toLp, z.toLp⟫_ℝ
    let B : ℝ := logDirichletForm z z - lam₂ * ‖z.toLp‖ ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B := fun t ↦ by
      have horth_t : ⟪(φ₂ + t • z).toLp, φ₁.toLp⟫_ℝ = 0 := by
        rw [toLp_add, toLp_smul, inner_add_left, real_inner_smul_left, hφ₂_S.2, hz_orth]; ring
      have hray := hray_orth (φ₂ + t • z) horth_t
      have hn_sq : ‖(φ₂ + t • z).toLp‖ ^ 2 =
          1 + 2 * t * ⟪φ₂.toLp, z.toLp⟫_ℝ + t ^ 2 * ‖z.toLp‖ ^ 2 := by
        have h1 : ‖φ₂.toLp‖ = 1 := mem_unitL2Sphere_iff.mp hφ₂_S.1
        rw [toLp_add, toLp_smul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm z.toLp φ₂.toLp,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1]
        ring
      have hf_sq : logDirichletForm (φ₂ + t • z) (φ₂ + t • z) =
          lam₂ + 2 * t * logDirichletForm φ₂ z + t ^ 2 * logDirichletForm z z := by
        rw [logDirichletForm_add_left, logDirichletForm_add_right, logDirichletForm_add_right,
          logDirichletForm_smul_left, logDirichletForm_smul_right, logDirichletForm_smul_left,
          logDirichletForm_smul_right, logDirichletForm_symm z φ₂, hφ₂_min]
        ring
      rw [hn_sq, hf_sq] at hray
      dsimp [A, B]; linarith
    by_contra h_ne
    have hA_ne : A ≠ 0 := sub_ne_zero.mpr h_ne
    let t₀ : ℝ := -(A / (|B| + 1))
    have hden_pos : 0 < |B| + 1 := by positivity
    have h0 := hquad t₀
    have hlt : 2 * t₀ * A + t₀ ^ 2 * B < 0 := by
      have hA_sq : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
      calc 2 * t₀ * A + t₀ ^ 2 * B
          ≤ 2 * t₀ * A + t₀ ^ 2 * |B| := by nlinarith [sq_nonneg t₀, le_abs_self B]
        _ = -(A ^ 2 * (|B| + 2) / (|B| + 1) ^ 2) := by
            dsimp [t₀]; field_simp [hden_pos.ne']; ring
        _ < 0 := neg_lt_zero.mpr (by positivity)
    linarith
  refine ⟨φ₂, hφ₂_S, hφ₂_min, fun ψ ↦ ?_⟩
  let c : ℝ := ⟪ψ.toLp, φ₁.toLp⟫_ℝ
  let z : LogDirichletSpace E Ω hΩ := ψ - c • φ₁
  have hz_orth : ⟪z.toLp, φ₁.toLp⟫_ℝ = 0 := by
    have h1 : ‖φ₁.toLp‖ = 1 := mem_unitL2Sphere_iff.mp
      (firstLogEigenfun_mem_unitL2Sphere hΩ hΩ_open hΩ_ne)
    rw [show z.toLp = ψ.toLp - c • φ₁.toLp from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h1, one_pow, mul_one]
    dsimp [c]; ring
  have hψ_eq : ψ = z + c • φ₁ := by dsimp [z]; abel
  have hφ₂_φ₁ : logDirichletForm φ₂ φ₁ = 0 := by
    rw [logDirichletForm_symm, logDirichletForm_firstLogEigenfun_left hΩ hΩ_open hΩ_ne φ₂,
      real_inner_comm, hφ₂_S.2, mul_zero]
  rw [hψ_eq, logDirichletForm_add_right, logDirichletForm_smul_right, hel_orth z hz_orth,
    hφ₂_φ₁, mul_zero, add_zero, toLp_add, toLp_smul, inner_add_right, real_inner_smul_right,
    hφ₂_S.2, mul_zero, add_zero]

/-- **Spectral gap $\lambda_1^L(\Omega) < \lambda_2^L(\Omega)$**: the second Dirichlet eigenvalue is
strictly larger than the principal eigenvalue. -/
theorem firstLogEigenvalue_lt_secondLogEigenvalue (hΩ : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    firstLogEigenvalue E Ω hΩ < secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne := by
  obtain ⟨φ₂, hφ₂_S, hφ₂_min, hφ₂_sol⟩ := exists_secondLogEigenfun hΩ hΩ_open hΩ_ne
  have hle : firstLogEigenvalue E Ω hΩ ≤ secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne :=
    hφ₂_min ▸ firstLogEigenvalue_le_of_mem_unitL2Sphere hφ₂_S.1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsol1 : ∀ ψ : LogDirichletSpace E Ω hΩ,
      logDirichletForm φ₂ ψ = firstLogEigenvalue E Ω hΩ * ⟪φ₂.toLp, ψ.toLp⟫_ℝ :=
    fun ψ ↦ heq ▸ hφ₂_sol ψ
  have hsmul := eq_smul_firstLogEigenfun_of_eigenfunction hΩ hΩ_open hΩ_ne hsol1
  rw [hφ₂_S.2, zero_smul] at hsmul
  have h1 := mem_unitL2Sphere_iff.mp hφ₂_S.1
  rw [hsmul] at h1
  norm_num at h1

/-- **Minimality of $\lambda_2^L(\Omega)$ among higher eigenvalues**: for every $\lambda >
\lambda_1^L(\Omega)$ admitting a nonzero weak eigenfunction $u \in \mathbb{H}(\Omega)$,
$\lambda_2^L(\Omega) \le \lambda$. -/
theorem secondLogEigenvalue_le_of_eigenfunction (hΩ : Bornology.IsBounded Ω)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) {lam : ℝ}
    (hlam_gt : firstLogEigenvalue E Ω hΩ < lam) {u : LogDirichletSpace E Ω hΩ} (hu_ne : u ≠ 0)
    (hu_sol : ∀ ψ : LogDirichletSpace E Ω hΩ, logDirichletForm u ψ = lam * ⟪u.toLp, ψ.toLp⟫_ℝ) :
    secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne ≤ lam := by
  let φ₁ := firstLogEigenfun E Ω hΩ hΩ_open hΩ_ne
  have horth : ⟪u.toLp, φ₁.toLp⟫_ℝ = 0 := by
    have h1 := hu_sol φ₁
    have h2 := logDirichletForm_firstLogEigenfun_left hΩ hΩ_open hΩ_ne u
    rw [logDirichletForm_symm, real_inner_comm] at h2
    have hdiff : (lam - firstLogEigenvalue E Ω hΩ) * ⟪u.toLp, φ₁.toLp⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_gt.ne')
  have hn : 0 < ‖u.toLp‖ := norm_pos_iff.mpr fun h ↦ hu_ne (toLp_injective h)
  let w := ‖u.toLp‖⁻¹ • u
  have hw_S : w ∈ orthUnitL2Sphere E Ω hΩ hΩ_open hΩ_ne := by
    refine ⟨?_, ?_⟩
    · rw [mem_unitL2Sphere_iff, toLp_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · rw [toLp_smul, real_inner_smul_left, horth, mul_zero]
  have hbdd_S : BddBelow ((fun v : LogDirichletSpace E Ω hΩ ↦ logDirichletForm v v) ''
      orthUnitL2Sphere E Ω hΩ hΩ_open hΩ_ne) :=
    (bddBelow_logDirichletForm_unitL2Sphere hΩ).mono (image_mono fun _ h ↦ h.1)
  calc secondLogEigenvalue E Ω hΩ hΩ_open hΩ_ne
      ≤ logDirichletForm w w := csInf_le hbdd_S ⟨w, hw_S, rfl⟩
    _ = lam := by
        dsimp [w]
        rw [logDirichletForm_smul_left, logDirichletForm_smul_right, hu_sol u,
          real_inner_self_eq_norm_sq]
        field_simp [hn.ne']

end SecondEigenvalue

end LogDirichletSpace

end PaperLib.PDE
