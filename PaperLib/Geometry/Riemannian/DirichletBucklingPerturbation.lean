module


public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coercivity, Comparison, Rescaling, Isometry, Metric Continuity, and 1D Witnesses

Continuation of `PaperLib.Geometry.Riemannian.DirichletBuckling`:

1. **standard Lean axioms `H²` coercivity, universal comparison, and constant-curvature Hessian
   shift**:
   `h2_coercivity_of_poincare`, `dirichletEigenvalue_le_bucklingEigenvalue`,
   `hessianBucklingEigenvalue_eq_sub_of_ricci_eq`, and
   `hessianBucklingEigenvalue_eq_sub_of_hasConstantSectionalCurvature`.
2. **Metric transport, constant rescaling, and Riemannian isometry invariance**:
   `TopologicalSpace.Opens.toWithMetric`, `smoothCompactSupportWithMetricEquiv`,
   `dirichletEigenvalue_rescale_const`, `bucklingEigenvalue_rescale_const`,
   `smoothCompactSupportIsometryEquiv`, `dirichletEigenvalue_eq_of_isometry`, and
   `bucklingEigenvalue_eq_of_isometry`.
3. **Metric-perturbation continuity along arbitrary filters**:
   `tendsto_dirichletEigenvalue_of_metric_form_bounds`,
   `tendsto_bucklingEigenvalue_of_metric_form_bounds`,
   `tendsto_dirichletEigenvalue_of_pointwise_metric_bounds`, and
   `tendsto_bucklingEigenvalue_of_pointwise_metric_bounds`.
4. **One-dimensional witnesses on `Ioo a b ⊆ ℝ`**:
   `exists_finrank_eq_smoothCompactSupport_real`, `poincare_Ioo_real`,
   `witness_dirichlet_le_buckling_Ioo`, and `witness_buckling_rescale_const_Ioo`.
-/

public section

open Bundle CovariantDerivative MeasureTheory Set TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

private lemma map_top_linearEquiv {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) :
    (⊤ : Submodule ℝ X).map e.toLinearMap = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]; exact e.surjective

/-! ### Section 0: standard Lean axioms `H²` Coercivity, Universal Comparison, and Hessian
Shift -/

section CoercivityComparisonAndShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **standard Lean axioms `H²` coercivity on `SmoothCompactSupport I Ω`**. -/
theorem h2_coercivity_of_poincare {Ω : Opens M} {C_P K : ℝ} (hCP : 0 < C_P) (hK : 0 ≤ K)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C_P * dirichletBilinForm I Ω u u)
    (hRic : ∀ x ∈ (Ω : Set M), ∀ v : TangentSpace I x,
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (u : SmoothCompactSupport I Ω) :
    dirichletBilinForm I Ω u u ≤ C_P * bucklingBilinForm I Ω u u ∧
      massBilinForm I Ω u u ≤ C_P ^ 2 * bucklingBilinForm I Ω u u ∧
      hessianBilinForm I Ω u u ≤ (1 + K * C_P) * bucklingBilinForm I Ω u u := by
  have hcs := dirichletBilinForm_sq_le_mass_mul_buckling u
  have hd_nonneg := dirichletBilinForm_self_nonneg Ω u
  have hb_nonneg := bucklingBilinForm_self_nonneg Ω u
  have hdir : dirichletBilinForm I Ω u u ≤ C_P * bucklingBilinForm I Ω u u := by
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hdpos
    · rw [← hd0]; positivity
    · nlinarith [hcs.trans (mul_le_mul_of_nonneg_right (hP u) hb_nonneg)]
  have hmass : massBilinForm I Ω u u ≤ C_P ^ 2 * bucklingBilinForm I Ω u u :=
    (hP u).trans ((mul_le_mul_of_nonneg_left hdir hCP.le).trans_eq (by ring))
  have hric_ge : -K * dirichletBilinForm I Ω u u ≤ ricciGradBilinForm I Ω u u := by
    rw [dirichletBilinForm_apply, ricciGradBilinForm_apply, ← integral_const_mul]
    refine integral_mono ((integrable_inner_mgradient_smoothCompact I u u).const_mul (-K))
      (integrable_ricci_mgradient I u u) fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set M)
    · rw [real_inner_self_eq_norm_sq]; exact hRic x hx _
    · simp [mgradient_eq_zero_of_notMem_tsupport I fun h ↦ hx (u.tsupport_subset h)]
  exact ⟨hdir, hmass, by rw [hessianBilinForm_apply]; nlinarith [mul_le_mul_of_nonneg_left hdir hK]⟩

/-- **Universal comparison**: `λ_{k+1}(Ω) ≤ Λ_{k+1}(Ω)` on every domain admitting a Poincaré
inequality and `(k + 1)`-dimensional test space. -/
theorem dirichletEigenvalue_le_bucklingEigenvalue {Ω : Opens M} {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u)
    (hne : ((dirichletBilinForm I Ω).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty) :
    dirichletEigenvalue I Ω k ≤ bucklingEigenvalue I Ω k := by
  obtain ⟨_, W₀, ⟨_, hFin₀, hDim₀⟩, rfl⟩ := hne
  have hne_b : ((bucklingBilinForm I Ω).courantFischerSet (dirichletBilinForm I Ω) ⊤ k).Nonempty :=
    ⟨_, W₀, ⟨le_top, hFin₀, hDim₀⟩, rfl⟩
  rw [dirichletEigenvalue_eq_smooth ⟨_, W₀, ⟨le_top, hFin₀, hDim₀⟩, rfl⟩,
    bucklingEigenvalue_eq_smooth hC hP hne_b]
  refine le_csInf hne_b ?_
  rintro _ ⟨W, ⟨_, hFin, hDim⟩, rfl⟩
  have hposW : 0 < Module.finrank ℝ W := by omega
  have hM_pos : (massBilinForm I Ω).IsPosDefOn W := (massBilinForm_isPosDefOn Ω).mono le_top
  have hD_pos : (dirichletBilinForm I Ω).IsPosDefOn W :=
    (dirichletBilinForm_isPosDefOn_of_poincare hC hP).mono le_top
  refine csInf_le
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (dirichletBilinForm_isNonnegOn Ω) (massBilinForm_isPosDefOn Ω) k)
    ⟨W, ⟨le_top, hFin, hDim⟩, rfl⟩ |>.trans ?_
  refine LinearMap.BilinForm.subspaceRayleighSup_le_of_forall_le hposW fun u huW hune ↦ ?_
  have hm_pos : 0 < massBilinForm I Ω u u := hM_pos u huW hune
  have hd_pos : 0 < dirichletBilinForm I Ω u u := hD_pos u huW hune
  have hle_sup := LinearMap.BilinForm.le_subspaceRayleighSup_of_mem
    (a := bucklingBilinForm I Ω) hD_pos huW hune
  rw [LinearMap.BilinForm.rayleighQuotient_def, div_le_iff₀ hd_pos] at hle_sup
  rw [LinearMap.BilinForm.rayleighQuotient_def, div_le_iff₀ hm_pos]
  nlinarith [dirichletBilinForm_sq_le_mass_mul_buckling u,
    mul_le_mul_of_nonneg_left hle_sup hm_pos.le]

/-- **Exact Ricci-constant Hessian-buckling shift**: if `Ric_x(v, v) = c ‖v‖²` on `Ω`, then
`hessianBucklingEigenvalue I Ω hRic k = bucklingEigenvalue I Ω k - c`. -/
theorem hessianBucklingEigenvalue_eq_sub_of_ricci_eq {Ω : Opens M} {c : ℝ}
    (hc : ∀ x ∈ (Ω : Set M), ∀ v : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x v v = c * ‖v‖ ^ 2)
    {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u)
    (hne : ((bucklingBilinForm I Ω).courantFischerSet (dirichletBilinForm I Ω) ⊤ k).Nonempty) :
    have hRic : SobolevH20.HasBoundedRicciOn I Ω :=
      SobolevH20.hasBoundedRicciOn_iff.mpr ⟨|c|, abs_nonneg c, fun x hx v ↦ by
        rw [hc x hx v, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]⟩
    hessianBucklingEigenvalue I Ω hRic k = bucklingEigenvalue I Ω k - c := by
  intro hRic
  have hshift : hessianBilinForm I Ω = bucklingBilinForm I Ω + (-c) • dirichletBilinForm I Ω := by
    have hric_eq : ∀ u : SmoothCompactSupport I Ω,
        ricciGradBilinForm I Ω u u = c * dirichletBilinForm I Ω u u := fun u ↦ by
      rw [ricciGradBilinForm_apply, dirichletBilinForm_apply, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ (Ω : Set M)
      · rw [real_inner_self_eq_norm_sq]; exact hc x hx _
      · simp [mgradient_eq_zero_of_notMem_tsupport I fun h ↦ hx (u.tsupport_subset h)]
    ext u v
    have hpol1 : hessianBilinForm I Ω u v =
        (1 / 2 : ℝ) * (hessianBilinForm I Ω (u + v) (u + v) -
          hessianBilinForm I Ω u u - hessianBilinForm I Ω v v) := by
      simp only [map_add, LinearMap.add_apply, hessianBilinForm_comm Ω v u]; ring
    have hpol2 : (bucklingBilinForm I Ω + (-c) • dirichletBilinForm I Ω) u v =
        (1 / 2 : ℝ) * ((bucklingBilinForm I Ω + (-c) • dirichletBilinForm I Ω) (u + v) (u + v) -
          (bucklingBilinForm I Ω + (-c) • dirichletBilinForm I Ω) u u -
          (bucklingBilinForm I Ω + (-c) • dirichletBilinForm I Ω) v v) := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add,
        bucklingBilinForm_comm Ω v u, dirichletBilinForm_comm Ω v u]; ring
    rw [hpol1, hpol2]
    simp only [hessianBilinForm_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hric_eq (u + v), hric_eq u, hric_eq v]; ring
  obtain ⟨_, W₀, ⟨_, hFin₀, hDim₀⟩, rfl⟩ := hne
  have hne_h : ((hessianBilinForm I Ω).courantFischerSet (dirichletBilinForm I Ω) ⊤ k).Nonempty :=
    ⟨_, W₀, ⟨le_top, hFin₀, hDim₀⟩, rfl⟩
  have hbdd_b := LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
    (bucklingBilinForm_isNonnegOn Ω) (dirichletBilinForm_isPosDefOn_of_poincare hC hP) k
  rw [hessianBucklingEigenvalue_eq_smooth hRic hC hP hne_h,
    bucklingEigenvalue_eq_smooth hC hP ⟨_, W₀, ⟨le_top, hFin₀, hDim₀⟩, rfl⟩, hshift,
    LinearMap.BilinForm.courantFischer_add_smul (-c)
      (dirichletBilinForm_isPosDefOn_of_poincare hC hP) ⟨_, W₀, ⟨le_top, hFin₀, hDim₀⟩, rfl⟩
      hbdd_b, sub_eq_add_neg]

/-- **Constant-sectional-curvature Hessian-buckling shift**: on a manifold of constant sectional
curvature `κ` and dimension `n = Module.finrank ℝ E`,
`hessianBucklingEigenvalue I Ω hRic k = bucklingEigenvalue I Ω k - (n - 1) * κ`. -/
theorem hessianBucklingEigenvalue_eq_sub_of_hasConstantSectionalCurvature {κ : ℝ}
    (hκ : (let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I (M := M)) κ))
    {Ω : Opens M} {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C * dirichletBilinForm I Ω u u)
    (hne : ((bucklingBilinForm I Ω).courantFischerSet (dirichletBilinForm I Ω) ⊤ k).Nonempty) :
    let c : ℝ := ((Module.finrank ℝ E : ℝ) - 1) * κ
    have hRic : SobolevH20.HasBoundedRicciOn I Ω := by
      let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      refine SobolevH20.hasBoundedRicciOn_iff.mpr ⟨|c|, abs_nonneg c, fun x _ v ↦ ?_⟩
      have hsec := ((leviCivitaConnection I M).hasConstantSectionalCurvature_iff
        (isMetricCompatible_leviCivitaConnection I (M := M)) κ).mp hκ x
      have hric := LinearMap.congr_fun₂
        (hsec.ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I (M := M))) v v
      simp only [LinearMap.smul_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
        TauCeti.finrank_tangentSpace (I := I) x, smul_eq_mul] at hric
      rw [hric, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    hessianBucklingEigenvalue I Ω hRic k = bucklingEigenvalue I Ω k - c := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro c hRic
  refine hessianBucklingEigenvalue_eq_sub_of_ricci_eq (fun x _ v ↦ ?_) hC hP hne
  have hsec := ((leviCivitaConnection I M).hasConstantSectionalCurvature_iff
    (isMetricCompatible_leviCivitaConnection I (M := M)) κ).mp hκ x
  have hric := LinearMap.congr_fun₂
    (hsec.ricciTensor_eq (torsion_leviCivitaConnection_eq_zero I (M := M))) v v
  simpa only [LinearMap.smul_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    TauCeti.finrank_tangentSpace (I := I) x, smul_eq_mul] using hric

end CoercivityComparisonAndShift

/-! ### Section 1: `WithMetric` Transport, Constant Metric Rescaling, and Isometry Invariance -/

section WithMetricTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Lift an open subset `Ω : Opens M` to `WithMetric g`. -/
def _root_.TopologicalSpace.Opens.toWithMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (Ω : Opens M) :
    Opens (WithMetric g) :=
  ⟨WithMetric.ofWithMetric ⁻¹' (Ω : Set M), Ω.isOpen.preimage WithMetric.continuous_ofWithMetric⟩

@[simp]
lemma _root_.TopologicalSpace.Opens.mem_toWithMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (Ω : Opens M)
    (x : WithMetric g) : x ∈ Opens.toWithMetric g Ω ↔ x.ofWithMetric ∈ Ω := (Iff.rfl)

@[simp]
lemma _root_.TopologicalSpace.Opens.coe_toWithMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (Ω : Opens M) :
    (Opens.toWithMetric g Ω : Set (WithMetric g)) = WithMetric.ofWithMetric ⁻¹' (Ω : Set M) := (rfl)

instance instWithMetricT2Space [T2Space M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    T2Space (WithMetric g) :=
  T2Space.of_injective_continuous WithMetric.ofWithMetric_injective
    WithMetric.continuous_ofWithMetric

instance instWithMetricSigmaCompactSpace [SigmaCompactSpace M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    SigmaCompactSpace (WithMetric g) :=
  isSigmaCompact_univ_iff.mp <| by
    rw [← (WithMetric.homeomorph g).symm.surjective.range_eq]
    exact isSigmaCompact_range (WithMetric.homeomorph g).symm.continuous

omit [IsManifold I 1 M] in
/-- Linear equivalence transporting `SmoothCompactSupport` between `WithMetric g` and
`WithMetric g'`. -/
def smoothCompactSupportWithMetricEquiv {n : ℕ∞ω}
    (g g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (Ω : Opens M) :
    SmoothCompactSupport I (Opens.toWithMetric g Ω) ≃ₗ[ℝ]
      SmoothCompactSupport I (Opens.toWithMetric g' Ω) where
  toFun u :=
    let Φ := (WithMetric.homeomorph g').trans (WithMetric.homeomorph g).symm
    have hΦ : (Φ : WithMetric g' → WithMetric g) =
        WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric := by
      ext x; simp [Φ]
    let f : C^∞⟮I, WithMetric g'; ℝ⟯ :=
      ⟨(u : WithMetric g → ℝ) ∘ WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric,
        u.contMDiff.comp (WithMetric.contMDiff_toWithMetric.comp WithMetric.contMDiff_ofWithMetric)⟩
    have hfΦ : (f : WithMetric g' → ℝ) = (u : WithMetric g → ℝ) ∘ Φ := by
      change (u : WithMetric g → ℝ) ∘ _ = _; rw [← hΦ]
    ⟨f, mem_smoothCompactSupport_iff.mpr ⟨hfΦ ▸ u.hasCompactSupport.comp_homeomorph Φ, fun x hx ↦ by
      rw [hfΦ, tsupport_comp_eq_preimage (u : WithMetric g → ℝ) Φ] at hx
      have hx' := u.tsupport_subset hx
      simpa [Φ, Opens.coe_toWithMetric] using hx'⟩⟩
  invFun v :=
    let Ψ := (WithMetric.homeomorph g).trans (WithMetric.homeomorph g').symm
    have hΨ : (Ψ : WithMetric g → WithMetric g') =
        WithMetric.toWithMetric g' ∘ WithMetric.ofWithMetric := by
      ext x; simp [Ψ]
    let f : C^∞⟮I, WithMetric g; ℝ⟯ :=
      ⟨(v : WithMetric g' → ℝ) ∘ WithMetric.toWithMetric g' ∘ WithMetric.ofWithMetric,
        v.contMDiff.comp (WithMetric.contMDiff_toWithMetric.comp WithMetric.contMDiff_ofWithMetric)⟩
    have hfΨ : (f : WithMetric g → ℝ) = (v : WithMetric g' → ℝ) ∘ Ψ := by
      change (v : WithMetric g' → ℝ) ∘ _ = _; rw [← hΨ]
    ⟨f, mem_smoothCompactSupport_iff.mpr ⟨hfΨ ▸ v.hasCompactSupport.comp_homeomorph Ψ, fun x hx ↦ by
      rw [hfΨ, tsupport_comp_eq_preimage (v : WithMetric g' → ℝ) Ψ] at hx
      have hx' := v.tsupport_subset hx
      simpa [Ψ, Opens.coe_toWithMetric] using hx'⟩⟩
  left_inv u := SmoothCompactSupport.ext fun x ↦ by
    change u (WithMetric.toWithMetric g x.ofWithMetric) = u x
    rw [WithMetric.toWithMetric_ofWithMetric]
  right_inv v := SmoothCompactSupport.ext fun x ↦ by
    change v (WithMetric.toWithMetric g' x.ofWithMetric) = v x
    rw [WithMetric.toWithMetric_ofWithMetric]
  map_add' _ _ := SmoothCompactSupport.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothCompactSupport.ext fun _ ↦ rfl

@[simp]
lemma smoothCompactSupportWithMetricEquiv_apply {n : ℕ∞ω}
    (g g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (Ω : Opens M)
    (u : SmoothCompactSupport I (Opens.toWithMetric g Ω)) (x : WithMetric g') :
    smoothCompactSupportWithMetricEquiv g g' Ω u x =
      u (WithMetric.toWithMetric g x.ofWithMetric) := (rfl)

end WithMetricTransport

section RescalingLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]

omit [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma laplaceBeltrami_withMetric_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    (let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      laplaceBeltrami I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x)) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle g;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      laplaceBeltrami I u x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hiso : IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) :=
    ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
      fun y a b ↦ (WithMetric.inner_def y a b).symm⟩
  exact hiso.laplaceBeltrami_comp (x := WithMetric.toWithMetric g x) (hu x)

omit [T2Space M] [I.Boundaryless] in
private lemma mass_and_dirichlet_comp_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (Ω : Opens M) :
    let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let e := smoothCompactSupportWithMetricEquiv g g_c Ω
    let α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
    (massBilinForm I (Opens.toWithMetric g_c Ω)).comp e.toLinearMap e.toLinearMap =
        α • massBilinForm I (Opens.toWithMetric g Ω) ∧
      (dirichletBilinForm I (Opens.toWithMetric g_c Ω)).comp e.toLinearMap e.toLinearMap =
        (α * c⁻¹) • dirichletBilinForm I (Opens.toWithMetric g Ω) := by
  intro g_c e α
  constructor
  · ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, massBilinForm_apply,
      LinearMap.smul_apply, smul_eq_mul, e, smoothCompactSupportWithMetricEquiv_apply]
    have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) (fun y : M ↦ u (WithMetric.toWithMetric g y) *
        v (WithMetric.toWithMetric g y))
    simp only [smul_eq_mul, WithMetric.toWithMetric_ofWithMetric, integral_const_mul] at hvol
    exact hvol
  · ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      dirichletBilinForm_apply, LinearMap.smul_apply, smul_eq_mul]
    let u₀ : M → ℝ := fun y ↦ u (WithMetric.toWithMetric g y)
    let v₀ : M → ℝ := fun y ↦ v (WithMetric.toWithMetric g y)
    have hpt : ∀ x : WithMetric g_c,
        ⟪mgradient I (e u : WithMetric g_c → ℝ) x, mgradient I (e v : WithMetric g_c → ℝ) x⟫_ℝ =
        c⁻¹ * ⟪mgradient I (u : WithMetric g → ℝ) (WithMetric.toWithMetric g x.ofWithMetric),
          mgradient I (v : WithMetric g → ℝ) (WithMetric.toWithMetric g x.ofWithMetric)⟫_ℝ :=
      fun x ↦ by
        have h := WithMetric.inner_mgradient_rescale (g := g) (hf := contMDiff_const)
          (hf_pos := fun _ ↦ hc) u₀ v₀ x.ofWithMetric
        have heu : (e u : WithMetric g_c → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
          funext fun z ↦ smoothCompactSupportWithMetricEquiv_apply g g_c Ω u z
        have hev : (e v : WithMetric g_c → ℝ) = v₀ ∘ WithMetric.ofWithMetric :=
          funext fun z ↦ smoothCompactSupportWithMetricEquiv_apply g g_c Ω v z
        have hu : (u : WithMetric g → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
          funext fun z ↦ by simp [u₀, WithMetric.toWithMetric_ofWithMetric]
        have hv : (v : WithMetric g → ℝ) = v₀ ∘ WithMetric.ofWithMetric :=
          funext fun z ↦ by simp [v₀, WithMetric.toWithMetric_ofWithMetric]
        rw [heu, hev, hu, hv]; simpa only [WithMetric.toWithMetric_ofWithMetric] using h
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) (fun y : M ↦ ⟪mgradient I (u : WithMetric g → ℝ)
        (WithMetric.toWithMetric g y),
        mgradient I (v : WithMetric g → ℝ) (WithMetric.toWithMetric g y)⟫_ℝ)
    simp only [smul_eq_mul, integral_const_mul] at hvol
    rw [hvol]; ring

/-- **Constant metric rescaling law for Dirichlet eigenvalues**. -/
theorem dirichletEigenvalue_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (Ω : Opens M) {k : ℕ}
    (hne : ((dirichletBilinForm I (Opens.toWithMetric g Ω)).courantFischerSet
      (massBilinForm I (Opens.toWithMetric g Ω)) ⊤ k).Nonempty) :
    let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    dirichletEigenvalue I (Opens.toWithMetric g_c Ω) k =
      c⁻¹ * dirichletEigenvalue I (Opens.toWithMetric g Ω) k := by
  intro g_c
  let e := smoothCompactSupportWithMetricEquiv g g_c Ω
  set α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hα : 0 < α := Real.rpow_pos_of_pos hc _
  obtain ⟨hmass, hdir⟩ := mass_and_dirichlet_comp_rescale_const g hc Ω
  have hne_c := courantFischerSet_nonempty_of_smooth
    (a := dirichletBilinForm I (Opens.toWithMetric g_c Ω))
    (b := massBilinForm I (Opens.toWithMetric g_c Ω)) e.injective
    (by rw [hdir, hmass]; obtain ⟨_, W, hW, rfl⟩ := hne; exact ⟨_, W, hW, rfl⟩)
  rw [dirichletEigenvalue_eq_smooth hne_c, dirichletEigenvalue_eq_smooth hne,
    ← map_top_linearEquiv e, ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ e,
    hdir, hmass,
    LinearMap.BilinForm.courantFischer_smul_both (mul_pos hα (inv_pos.mpr hc)) hα
      (dirichletBilinForm_isNonnegOn _) (massBilinForm_isPosDefOn _) hne,
    mul_div_cancel_left₀ _ hα.ne']

/-- **Constant metric rescaling law for clamped buckling eigenvalues**. -/
theorem bucklingEigenvalue_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (Ω : Opens M) {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP : ∀ u : SmoothCompactSupport I (Opens.toWithMetric g Ω),
      massBilinForm I (Opens.toWithMetric g Ω) u u ≤
        C * dirichletBilinForm I (Opens.toWithMetric g Ω) u u)
    (hne : ((bucklingBilinForm I (Opens.toWithMetric g Ω)).courantFischerSet
      (dirichletBilinForm I (Opens.toWithMetric g Ω)) ⊤ k).Nonempty) :
    let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    bucklingEigenvalue I (Opens.toWithMetric g_c Ω) k =
      c⁻¹ * bucklingEigenvalue I (Opens.toWithMetric g Ω) k := by
  intro g_c
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g_c ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let e := smoothCompactSupportWithMetricEquiv g g_c Ω
  set α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hα : 0 < α := Real.rpow_pos_of_pos hc _
  obtain ⟨hmass, hdir⟩ := mass_and_dirichlet_comp_rescale_const g hc Ω
  have hbuck : (bucklingBilinForm I (Opens.toWithMetric g_c Ω)).comp e.toLinearMap e.toLinearMap =
      (α * c⁻¹ ^ 2) • bucklingBilinForm I (Opens.toWithMetric g Ω) := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      bucklingBilinForm_apply, LinearMap.smul_apply, smul_eq_mul]
    have hlap : ∀ (w : SmoothCompactSupport I (Opens.toWithMetric g Ω)) (y : M),
        laplaceBeltrami I (e w : WithMetric g_c → ℝ) (WithMetric.toWithMetric g_c y) =
          c⁻¹ * laplaceBeltrami I (w : WithMetric g → ℝ) (WithMetric.toWithMetric g y) := by
      intro w y
      let w₀ : M → ℝ := fun z ↦ w (WithMetric.toWithMetric g z)
      have hw₀ : ContMDiff I 𝓘(ℝ) 2 w₀ :=
        (w.contMDiff.of_le (by simp)).comp WithMetric.contMDiff_toWithMetric
      have h1 := laplaceBeltrami_withMetric_eq g_c hw₀ y
      have h2 := laplaceBeltrami_withMetric_eq g hw₀ y
      have h3 := g.laplaceBeltrami_rescale_const (by simp) hc hw₀ y
      have hew : (e w : WithMetric g_c → ℝ) = w₀ ∘ WithMetric.ofWithMetric :=
        funext fun z ↦ smoothCompactSupportWithMetricEquiv_apply g g_c Ω w z
      have hw : (w : WithMetric g → ℝ) = w₀ ∘ WithMetric.ofWithMetric :=
        funext fun z ↦ by simp [w₀, WithMetric.toWithMetric_ofWithMetric]
      rw [hew, hw]; exact h1.trans (h3.trans (congrArg (c⁻¹ * ·) h2.symm))
    have hpt : ∀ x : WithMetric g_c,
        laplaceBeltrami I (e u : WithMetric g_c → ℝ) x *
          laplaceBeltrami I (e v : WithMetric g_c → ℝ) x =
        c⁻¹ ^ 2 *
          (laplaceBeltrami I (u : WithMetric g → ℝ) (WithMetric.toWithMetric g x.ofWithMetric) *
            laplaceBeltrami I (v : WithMetric g → ℝ) (WithMetric.toWithMetric g x.ofWithMetric)) :=
      fun x ↦ by
        have hu' := hlap u x.ofWithMetric; have hv' := hlap v x.ofWithMetric
        rw [WithMetric.toWithMetric_ofWithMetric] at hu' hv'; rw [hu', hv']; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) (fun y : M ↦
        laplaceBeltrami I (u : WithMetric g → ℝ) (WithMetric.toWithMetric g y) *
          laplaceBeltrami I (v : WithMetric g → ℝ) (WithMetric.toWithMetric g y))
    simp only [smul_eq_mul, integral_const_mul] at hvol
    rw [hvol]; ring
  have hPc : ∀ w : SmoothCompactSupport I (Opens.toWithMetric g_c Ω),
      massBilinForm I (Opens.toWithMetric g_c Ω) w w ≤
        (C * c) * dirichletBilinForm I (Opens.toWithMetric g_c Ω) w w := fun w ↦ by
    obtain ⟨u, rfl⟩ := e.surjective w
    have hm' := congrArg (fun B ↦ B u u) hmass
    have hd' := congrArg (fun B ↦ B u u) hdir
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      smul_eq_mul] at hm' hd'
    rw [hm', hd']
    have hmul := mul_le_mul_of_nonneg_left (hP u) hα.le
    have heq : C * c * (α * c⁻¹ * dirichletBilinForm I (Opens.toWithMetric g Ω) u u) =
        α * (C * dirichletBilinForm I (Opens.toWithMetric g Ω) u u) := by field_simp [hc.ne']
    linarith
  have hne_c := courantFischerSet_nonempty_of_smooth
    (a := bucklingBilinForm I (Opens.toWithMetric g_c Ω))
    (b := dirichletBilinForm I (Opens.toWithMetric g_c Ω)) e.injective
    (by rw [hbuck, hdir]; obtain ⟨_, W, hW, rfl⟩ := hne; exact ⟨_, W, hW, rfl⟩)
  rw [bucklingEigenvalue_eq_smooth (mul_pos hC hc) hPc hne_c,
    bucklingEigenvalue_eq_smooth hC hP hne,
    ← map_top_linearEquiv e, ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ e,
    hbuck, hdir,
    LinearMap.BilinForm.courantFischer_smul_both (by positivity) (mul_pos hα (inv_pos.mpr hc))
      (bucklingBilinForm_isNonnegOn _) (dirichletBilinForm_isPosDefOn_of_poincare hC hP) hne]
  congr 1; field_simp [hα.ne', hc.ne']

end RescalingLaws

section IsometryInvariance

section IsometryEquivDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Pullback equivalence `SmoothCompactSupport J Ω₂ ≃ₗ[ℝ] SmoothCompactSupport I Ω₁` induced by a
Riemannian isometry `Φ : RiemannianIsometry I J M N` mapping `Ω₁` onto `Ω₂`. -/
def smoothCompactSupportIsometryEquiv (Φ : RiemannianIsometry I J M N)
    {Ω₁ : Opens M} {Ω₂ : Opens N} (hΩ : Φ '' (Ω₁ : Set M) = (Ω₂ : Set N)) :
    SmoothCompactSupport J Ω₂ ≃ₗ[ℝ] SmoothCompactSupport I Ω₁ where
  toFun u :=
    let f : C^∞⟮I, M; ℝ⟯ := ⟨(u : N → ℝ) ∘ Φ, u.contMDiff.comp Φ.contMDiff⟩
    have hf_eq : (f : M → ℝ) = (u : N → ℝ) ∘ Φ.toDiffeomorph.toHomeomorph := rfl
    ⟨f, mem_smoothCompactSupport_iff.mpr
      ⟨hf_eq ▸ u.hasCompactSupport.comp_homeomorph Φ.toDiffeomorph.toHomeomorph, fun x hx ↦ by
        rw [hf_eq, tsupport_comp_eq_preimage (u : N → ℝ) Φ.toDiffeomorph.toHomeomorph] at hx
        have hmem : Φ x ∈ (Ω₂ : Set N) := u.tsupport_subset hx
        rw [← hΩ] at hmem; obtain ⟨y, hy, hyx⟩ := hmem; exact Φ.injective hyx ▸ hy⟩⟩
  invFun v :=
    let f : C^∞⟮J, N; ℝ⟯ := ⟨(v : M → ℝ) ∘ Φ.symm, v.contMDiff.comp Φ.symm.contMDiff⟩
    have hf_eq : (f : N → ℝ) = (v : M → ℝ) ∘ Φ.toDiffeomorph.toHomeomorph.symm :=
      funext fun y ↦ congrArg (v : M → ℝ) (congrFun Φ.coe_symm y)
    ⟨f, mem_smoothCompactSupport_iff.mpr
      ⟨hf_eq ▸ v.hasCompactSupport.comp_homeomorph Φ.toDiffeomorph.toHomeomorph.symm, fun y hy ↦ by
        rw [hf_eq, tsupport_comp_eq_preimage (v : M → ℝ) Φ.toDiffeomorph.toHomeomorph.symm] at hy
        have hmem : Φ.symm y ∈ (Ω₁ : Set M) := v.tsupport_subset (by simpa [Φ.coe_symm] using hy)
        rw [← hΩ]; exact ⟨Φ.symm y, hmem, by simp⟩⟩⟩
  left_inv u := SmoothCompactSupport.ext fun y ↦ by change u (Φ (Φ.symm y)) = u y; simp
  right_inv v := SmoothCompactSupport.ext fun x ↦ by change v (Φ.symm (Φ x)) = v x; simp
  map_add' _ _ := SmoothCompactSupport.ext fun _ ↦ rfl
  map_smul' _ _ := SmoothCompactSupport.ext fun _ ↦ rfl

@[simp]
lemma smoothCompactSupportIsometryEquiv_coe (Φ : RiemannianIsometry I J M N)
    {Ω₁ : Opens M} {Ω₂ : Opens N} (hΩ : Φ '' (Ω₁ : Set M) = (Ω₂ : Set N))
    (u : SmoothCompactSupport J Ω₂) :
    ((smoothCompactSupportIsometryEquiv Φ hΩ u : SmoothCompactSupport I Ω₁) : M → ℝ) =
      (u : N → ℝ) ∘ Φ := (rfl)

end IsometryEquivDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [IsManifold J ∞ N] [J.Boundaryless] [SigmaCompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]

omit [T2Space M] [I.Boundaryless] [T2Space N] [J.Boundaryless] in
private lemma forms_comp_isometry (Φ : RiemannianIsometry I J M N)
    {Ω₁ : Opens M} {Ω₂ : Opens N} (hΩ : Φ '' (Ω₁ : Set M) = (Ω₂ : Set N)) :
    let e := smoothCompactSupportIsometryEquiv Φ hΩ
    (massBilinForm I Ω₁).comp e.toLinearMap e.toLinearMap = massBilinForm J Ω₂ ∧
      (dirichletBilinForm I Ω₁).comp e.toLinearMap e.toLinearMap = dirichletBilinForm J Ω₂ ∧
      (bucklingBilinForm I Ω₁).comp e.toLinearMap e.toLinearMap = bucklingBilinForm J Ω₂ := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 E (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let e := smoothCompactSupportIsometryEquiv Φ hΩ
  have hmp := Φ.measurePreserving_riemannianVolume
  have hemb := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  refine ⟨?_, ?_, ?_⟩
  · ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, massBilinForm_apply]
    have hpt : ∀ x : M, e u x * e v x = u (Φ x) * v (Φ x) := fun x ↦ by
      have hu : e u x = u (Φ x) := congrFun (smoothCompactSupportIsometryEquiv_coe Φ hΩ u) x
      have hv : e v x = v (Φ x) := congrFun (smoothCompactSupportIsometryEquiv_coe Φ hΩ v) x
      rw [hu, hv]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact hmp.integral_comp hemb (fun y ↦ u y * v y)
  · ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      dirichletBilinForm_apply]
    have hpt : ∀ x : M,
        ⟪mgradient I (e u : M → ℝ) x, mgradient I (e v : M → ℝ) x⟫_ℝ =
        ⟪mgradient J (u : N → ℝ) (Φ x), mgradient J (v : N → ℝ) (Φ x)⟫_ℝ := fun x ↦ by
      rw [smoothCompactSupportIsometryEquiv_coe, smoothCompactSupportIsometryEquiv_coe,
        ← Φ.inner_mfderiv x,
        Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
          ((u.contMDiff.of_le (by simp) |>.mdifferentiable one_ne_zero) (Φ x)),
        Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
          ((v.contMDiff.of_le (by simp) |>.mdifferentiable one_ne_zero) (Φ x))]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact hmp.integral_comp hemb (fun y ↦ ⟪mgradient J (u : N → ℝ) y, mgradient J (v : N → ℝ) y⟫_ℝ)
  · ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      bucklingBilinForm_apply]
    have hpt : ∀ x : M,
        laplaceBeltrami I (e u : M → ℝ) x * laplaceBeltrami I (e v : M → ℝ) x =
        laplaceBeltrami J (u : N → ℝ) (Φ x) * laplaceBeltrami J (v : N → ℝ) (Φ x) := fun x ↦ by
      rw [smoothCompactSupportIsometryEquiv_coe, smoothCompactSupportIsometryEquiv_coe,
        Φ.laplaceBeltrami_comp ((u.contMDiff.of_le (by simp)) (Φ x)),
        Φ.laplaceBeltrami_comp ((v.contMDiff.of_le (by simp)) (Φ x))]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact hmp.integral_comp hemb
      (fun y ↦ laplaceBeltrami J (u : N → ℝ) y * laplaceBeltrami J (v : N → ℝ) y)

/-- **Isometry invariance of Dirichlet eigenvalues**. -/
theorem dirichletEigenvalue_eq_of_isometry (Φ : RiemannianIsometry I J M N)
    {Ω₁ : Opens M} {Ω₂ : Opens N} (hΩ : Φ '' (Ω₁ : Set M) = (Ω₂ : Set N)) {k : ℕ}
    (hne₂ : ((dirichletBilinForm J Ω₂).courantFischerSet (massBilinForm J Ω₂) ⊤ k).Nonempty) :
    dirichletEigenvalue I Ω₁ k = dirichletEigenvalue J Ω₂ k := by
  let e := smoothCompactSupportIsometryEquiv Φ hΩ
  obtain ⟨hmass, hdir, _⟩ := forms_comp_isometry Φ hΩ
  have hne₁ := courantFischerSet_nonempty_of_smooth
    (a := dirichletBilinForm I Ω₁) (b := massBilinForm I Ω₁) e.injective (by rwa [hdir, hmass])
  rw [dirichletEigenvalue_eq_smooth hne₁, dirichletEigenvalue_eq_smooth hne₂,
    ← map_top_linearEquiv e, ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ e,
    hdir, hmass]

/-- **Isometry invariance of clamped buckling eigenvalues**. -/
theorem bucklingEigenvalue_eq_of_isometry (Φ : RiemannianIsometry I J M N)
    {Ω₁ : Opens M} {Ω₂ : Opens N} (hΩ : Φ '' (Ω₁ : Set M) = (Ω₂ : Set N)) {k : ℕ}
    {C : ℝ} (hC : 0 < C)
    (hP₂ : ∀ u : SmoothCompactSupport J Ω₂,
      massBilinForm J Ω₂ u u ≤ C * dirichletBilinForm J Ω₂ u u)
    (hne₂ : ((bucklingBilinForm J Ω₂).courantFischerSet (dirichletBilinForm J Ω₂) ⊤ k).Nonempty) :
    bucklingEigenvalue I Ω₁ k = bucklingEigenvalue J Ω₂ k := by
  let e := smoothCompactSupportIsometryEquiv Φ hΩ
  obtain ⟨hmass, hdir, hbuck⟩ := forms_comp_isometry Φ hΩ
  have hP₁ : ∀ v : SmoothCompactSupport I Ω₁,
      massBilinForm I Ω₁ v v ≤ C * dirichletBilinForm I Ω₁ v v := fun v ↦ by
    obtain ⟨u, rfl⟩ := e.surjective v
    have hm : massBilinForm I Ω₁ (e u) (e u) = massBilinForm J Ω₂ u u :=
      congrArg (fun B ↦ B u u) hmass
    have hd : dirichletBilinForm I Ω₁ (e u) (e u) = dirichletBilinForm J Ω₂ u u :=
      congrArg (fun B ↦ B u u) hdir
    rw [hm, hd]; exact hP₂ u
  have hne₁ := courantFischerSet_nonempty_of_smooth
    (a := bucklingBilinForm I Ω₁) (b := dirichletBilinForm I Ω₁) e.injective (by rwa [hbuck, hdir])
  rw [bucklingEigenvalue_eq_smooth hC hP₁ hne₁, bucklingEigenvalue_eq_smooth hC hP₂ hne₂,
    ← map_top_linearEquiv e, ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ e,
    hbuck, hdir]

end IsometryInvariance

/-! ### Section 2: Metric-Perturbation Continuity -/

section MetricPerturbationContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M]

/-- **Abstract quadratic-form continuity of Dirichlet eigenvalues** along a family of metrics `g i`
over an arbitrary filter `l`. -/
theorem tendsto_dirichletEigenvalue_of_metric_form_bounds {ι : Type*} {l : Filter ι}
    (g : ι → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Ω : Opens M) {k : ℕ} {δ : ι → ℝ} (hδ : Filter.Tendsto δ l (nhds 0))
    (hne : ((dirichletBilinForm I (Opens.toWithMetric g₀ Ω)).courantFischerSet
      (massBilinForm I (Opens.toWithMetric g₀ Ω)) ⊤ k).Nonempty)
    (hbound : ∀ᶠ i in l, ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      let u_i := smoothCompactSupportWithMetricEquiv g₀ (g i) Ω u
      |dirichletBilinForm I (Opens.toWithMetric (g i) Ω) u_i u_i -
          dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
        δ i * dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u ∧
      |massBilinForm I (Opens.toWithMetric (g i) Ω) u_i u_i -
          massBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
        δ i * massBilinForm I (Opens.toWithMetric g₀ Ω) u u) :
    Filter.Tendsto (fun i ↦ dirichletEigenvalue I (Opens.toWithMetric (g i) Ω) k) l
      (nhds (dirichletEigenvalue I (Opens.toWithMetric g₀ Ω) k)) := by
  let e := fun i ↦ smoothCompactSupportWithMetricEquiv g₀ (g i) Ω
  have heq : ∀ i, dirichletEigenvalue I (Opens.toWithMetric (g i) Ω) k =
      ((dirichletBilinForm I (Opens.toWithMetric (g i) Ω)).comp (e i).toLinearMap (e i).toLinearMap
        ).courantFischer
        ((massBilinForm I (Opens.toWithMetric (g i) Ω)).comp (e i).toLinearMap (e i).toLinearMap)
        ⊤ k := fun i ↦ by
    obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne
    let eW : W ≃ₗ[ℝ] W.map (e i).toLinearMap := Submodule.equivMapOfInjective _ (e i).injective W
    rw [dirichletEigenvalue_eq_smooth ⟨_, W.map (e i).toLinearMap,
        ⟨le_top, Module.Finite.equiv eW, by rw [← eW.finrank_eq, hDim]⟩, rfl⟩,
      ← map_top_linearEquiv (e i),
      ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ (e i)]
  simp_rw [heq]; rw [dirichletEigenvalue_eq_smooth hne]
  exact LinearMap.BilinForm.tendsto_courantFischer_of_relative_form_bounds hδ
    (dirichletBilinForm_isNonnegOn _) (massBilinForm_isPosDefOn _) hne
    (hbound.mono fun i hi u _ ↦ hi u)

/-- **Abstract quadratic-form continuity of clamped buckling eigenvalues** along a family of
metrics `g i` over an arbitrary filter `l`. -/
theorem tendsto_bucklingEigenvalue_of_metric_form_bounds {ι : Type*} {l : Filter ι}
    (g : ι → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Ω : Opens M) {k : ℕ} {C : ℝ} (hC : 0 < C)
    (hP₀ : ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      massBilinForm I (Opens.toWithMetric g₀ Ω) u u ≤
        C * dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u)
    {δ : ι → ℝ} (hδ : Filter.Tendsto δ l (nhds 0))
    (hne : ((bucklingBilinForm I (Opens.toWithMetric g₀ Ω)).courantFischerSet
      (dirichletBilinForm I (Opens.toWithMetric g₀ Ω)) ⊤ k).Nonempty)
    (hbound : ∀ᶠ i in l, ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      let u_i := smoothCompactSupportWithMetricEquiv g₀ (g i) Ω u
      |bucklingBilinForm I (Opens.toWithMetric (g i) Ω) u_i u_i -
          bucklingBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
        δ i * bucklingBilinForm I (Opens.toWithMetric g₀ Ω) u u ∧
      |dirichletBilinForm I (Opens.toWithMetric (g i) Ω) u_i u_i -
          dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
        δ i * dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u ∧
      |massBilinForm I (Opens.toWithMetric (g i) Ω) u_i u_i -
          massBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
        δ i * massBilinForm I (Opens.toWithMetric g₀ Ω) u u) :
    Filter.Tendsto (fun i ↦ bucklingEigenvalue I (Opens.toWithMetric (g i) Ω) k) l
      (nhds (bucklingEigenvalue I (Opens.toWithMetric g₀ Ω) k)) := by
  let e := fun i ↦ smoothCompactSupportWithMetricEquiv g₀ (g i) Ω
  have hsmall : ∀ᶠ i in l, δ i < 1 / 2 :=
    hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_eq : ∀ᶠ i in l, bucklingEigenvalue I (Opens.toWithMetric (g i) Ω) k =
      ((bucklingBilinForm I (Opens.toWithMetric (g i) Ω)).comp (e i).toLinearMap (e i).toLinearMap
        ).courantFischer
        ((dirichletBilinForm I (Opens.toWithMetric (g i) Ω)).comp
          (e i).toLinearMap (e i).toLinearMap) ⊤ k := by
    filter_upwards [hsmall, hbound] with i hδi hi
    have hPi : ∀ w : SmoothCompactSupport I (Opens.toWithMetric (g i) Ω),
        massBilinForm I (Opens.toWithMetric (g i) Ω) w w ≤
          (3 * C) * dirichletBilinForm I (Opens.toWithMetric (g i) Ω) w w := fun w ↦ by
      obtain ⟨u, rfl⟩ := (e i).surjective w
      nlinarith [(abs_le.mp (hi u).2.2).2, (abs_le.mp (hi u).2.1).1,
        massBilinForm_self_nonneg (Opens.toWithMetric g₀ Ω) u,
        dirichletBilinForm_self_nonneg (Opens.toWithMetric g₀ Ω) u, hP₀ u]
    obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne
    let eW : W ≃ₗ[ℝ] W.map (e i).toLinearMap := Submodule.equivMapOfInjective _ (e i).injective W
    rw [bucklingEigenvalue_eq_smooth (by positivity : 0 < 3 * C) hPi
        ⟨_, W.map (e i).toLinearMap, ⟨le_top, Module.Finite.equiv eW,
          by rw [← eW.finrank_eq, hDim]⟩, rfl⟩,
      ← map_top_linearEquiv (e i),
      ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ (e i)]
  rw [bucklingEigenvalue_eq_smooth hC hP₀ hne]
  exact (LinearMap.BilinForm.tendsto_courantFischer_of_relative_form_bounds
    (a := fun i ↦ (bucklingBilinForm I (Opens.toWithMetric (g i) Ω)).comp
      (e i).toLinearMap (e i).toLinearMap)
    (b := fun i ↦ (dirichletBilinForm I (Opens.toWithMetric (g i) Ω)).comp
      (e i).toLinearMap (e i).toLinearMap)
    hδ (bucklingBilinForm_isNonnegOn _) (dirichletBilinForm_isPosDefOn_of_poincare hC hP₀) hne
    (hbound.mono fun i hi u _ ↦ ⟨(hi u).1, (hi u).2.1⟩)).congr' (hev_eq.mono fun _ h ↦ h.symm)

section PointwiseBounds

section RhoHelpers

variable {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

omit [T2Space M] [I.Boundaryless] in
private lemma integrable_rho_mul_of_bound {Ω : Opens M} {ρ : WithMetric g₀ → ℝ} {η : ℝ}
    (hη1 : η ≤ 1) (hρm : AEStronglyMeasurable ρ (riemannianVolume I (WithMetric g₀)))
    (hρb : ∀ x ∈ Opens.toWithMetric g₀ Ω, |ρ x - 1| ≤ η)
    {φ : WithMetric g₀ → ℝ} (hφc : Continuous φ) (hφk : HasCompactSupport φ)
    (hφz : ∀ x ∉ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)), φ x = 0) :
    Integrable (fun x ↦ ρ x * φ x) (riemannianVolume I (WithMetric g₀)) :=
  Integrable.mono' ((hφc.norm.integrable_of_hasCompactSupport
    (hφk.comp_left norm_zero)).const_mul 2) (hρm.mul hφc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : x ∈ Opens.toWithMetric g₀ Ω
      · have hρ2 : |ρ x| ≤ 2 := by
          have := (abs_sub_abs_le_abs_sub (ρ x) 1).trans (hρb x hx)
          rw [abs_one] at this; linarith
        exact mul_le_mul_of_nonneg_right hρ2 (abs_nonneg _)
      · simp [hφz x hx])

omit [T2Space M] [I.Boundaryless] in
private lemma integral_rho_diff_le {Ω : Opens M} {ρ : WithMetric g₀ → ℝ} {η : ℝ}
    (hη1 : η ≤ 1) (hρ_bound : ∀ x ∈ Opens.toWithMetric g₀ Ω, |ρ x - 1| ≤ η)
    {f i_f q : WithMetric g₀ → ℝ} (hf_int : Integrable f (riemannianVolume I (WithMetric g₀)))
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_zero : ∀ x ∉ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)), f x = 0)
    (hi_zero : ∀ x ∉ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)), i_f x = 0)
    (hq_int : Integrable q (riemannianVolume I (WithMetric g₀))) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hdiff : ∀ x ∈ Opens.toWithMetric g₀ Ω, |i_f x - f x| ≤ q x)
    (hρi_int : Integrable (fun x ↦ ρ x * i_f x) (riemannianVolume I (WithMetric g₀))) :
    |∫ x, ρ x * i_f x ∂riemannianVolume I (WithMetric g₀) -
        ∫ x, f x ∂riemannianVolume I (WithMetric g₀)| ≤
      2 * ∫ x, q x ∂riemannianVolume I (WithMetric g₀) +
        η * ∫ x, f x ∂riemannianVolume I (WithMetric g₀) := by
  rw [← integral_sub hρi_int hf_int]
  have hsum_eq : ∫ x, (2 * q x + η * f x) ∂riemannianVolume I (WithMetric g₀) =
      2 * ∫ x, q x ∂riemannianVolume I (WithMetric g₀) +
        η * ∫ x, f x ∂riemannianVolume I (WithMetric g₀) := by
    rw [integral_add (hq_int.const_mul 2) (hf_int.const_mul η),
      integral_const_mul, integral_const_mul]
  rw [← hsum_eq]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hρi_int.sub hf_int).abs ((hq_int.const_mul 2).add (hf_int.const_mul η))
      fun x ↦ ?_)
  change |ρ x * i_f x - f x| ≤ 2 * q x + η * f x
  by_cases hx : x ∈ Opens.toWithMetric g₀ Ω
  · have hρx := hρ_bound x hx
    have hρ2 : |ρ x| ≤ 2 := by
      have := (abs_sub_abs_le_abs_sub (ρ x) 1).trans hρx; rw [abs_one] at this; linarith
    have hsplit : ρ x * i_f x - f x = ρ x * (i_f x - f x) + (ρ x - 1) * f x := by ring
    calc |ρ x * i_f x - f x|
        ≤ |ρ x * (i_f x - f x)| + |(ρ x - 1) * f x| := by rw [hsplit]; exact abs_add_le _ _
      _ = |ρ x| * |i_f x - f x| + |ρ x - 1| * f x := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hf_nonneg x)]
      _ ≤ 2 * q x + η * f x := add_le_add
          (mul_le_mul hρ2 (hdiff x hx) (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_right hρx (hf_nonneg x))
  · rw [hf_zero x hx, hi_zero x hx, mul_zero, sub_zero, abs_zero, mul_zero]
    linarith [hq_nonneg x]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma notMem_tsupport_withMetricEquiv {Ω : Opens M}
    (u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω)) {x : WithMetric g₀}
    (hx : x ∉ tsupport (u : WithMetric g₀ → ℝ)) :
    WithMetric.toWithMetric g₁ x.ofWithMetric ∉
      tsupport (smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u : WithMetric g₁ → ℝ) := fun hmem ↦ by
  let Φ := (WithMetric.homeomorph g₁).trans (WithMetric.homeomorph g₀).symm
  have heq : (smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u : WithMetric g₁ → ℝ) =
      (u : WithMetric g₀ → ℝ) ∘ Φ := by
    ext z; simp [Φ]
  rw [heq, tsupport_comp_eq_preimage (u : WithMetric g₀ → ℝ) Φ] at hmem
  exact hx (by simpa [Φ, WithMetric.toWithMetric_ofWithMetric] using hmem)

omit [I.Boundaryless] in
private lemma mass_and_dirichlet_diff_of_pointwise {Ω : Opens M}
    {ρ : WithMetric g₀ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hρm : AEStronglyMeasurable ρ (riemannianVolume I (WithMetric g₀)))
    (hρi : ∀ (f : WithMetric g₁ → ℝ), Continuous f → HasCompactSupport f →
      ∫ x, f x ∂riemannianVolume I (WithMetric g₁) =
        ∫ x, ρ x * f (WithMetric.toWithMetric g₁ x.ofWithMetric)
          ∂riemannianVolume I (WithMetric g₀))
    (hρb : ∀ x ∈ Opens.toWithMetric g₀ Ω, |ρ x - 1| ≤ η)
    (u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω))
    (hgb : ∀ x ∈ Opens.toWithMetric g₀ Ω,
      let u_i := smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u
      |‖mgradient I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric)‖ ^ 2 -
          ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2| ≤
        η * ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2) :
    let u_i := smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u
    |dirichletBilinForm I (Opens.toWithMetric g₁ Ω) u_i u_i -
        dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
      3 * η * dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u ∧
    |massBilinForm I (Opens.toWithMetric g₁ Ω) u_i u_i -
        massBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
      η * massBilinForm I (Opens.toWithMetric g₀ Ω) u u := by
  let u_i := smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u
  constructor
  · have heq := hρi (fun y ↦ ⟪mgradient I (u_i : WithMetric g₁ → ℝ) y,
        mgradient I (u_i : WithMetric g₁ → ℝ) y⟫_ℝ)
      (continuous_inner_mgradient (u_i.contMDiff.of_le (by simp)) (u_i.contMDiff.of_le (by simp)))
      (u_i.hasCompactSupport.inner_mgradient (I := I) _)
    simp only [dirichletBilinForm_apply, real_inner_self_eq_norm_sq] at heq ⊢
    rw [heq]
    have hf_int : Integrable (fun x ↦ ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2)
        (riemannianVolume I (WithMetric g₀)) := by
      simpa only [real_inner_self_eq_norm_sq] using integrable_inner_mgradient_smoothCompact I u u
    have hi_cont : Continuous (fun x : WithMetric g₀ ↦
        ‖mgradient I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric)‖ ^ 2) :=
      ((continuous_norm_mgradient (u_i.contMDiff.of_le (by simp))).pow 2).comp
        (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric)
    have hi_supp : HasCompactSupport (fun x : WithMetric g₀ ↦
        ‖mgradient I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric)‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact fun x hx ↦ by
        by_contra hnot
        have hmg : mgradient I (u_i : WithMetric g₁ → ℝ)
            (WithMetric.toWithMetric g₁ x.ofWithMetric) = 0 :=
          mgradient_eq_zero_of_notMem_tsupport I
            (notMem_tsupport_withMetricEquiv (g₁ := g₁) u hnot)
        exact hx (by
          change ‖mgradient I (u_i : WithMetric g₁ → ℝ) _‖ ^ 2 = 0
          rw [hmg]; simp)
    have hi_zero : ∀ x ∉ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)),
        ‖mgradient I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric)‖ ^ 2 = 0 := fun x hx ↦ by
      have hx' : WithMetric.toWithMetric g₁ x.ofWithMetric ∉ Opens.toWithMetric g₁ Ω := hx
      have hmg : mgradient I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric) = 0 :=
        mgradient_eq_zero_of_notMem_tsupport I fun h ↦ hx' (u_i.tsupport_subset h)
      rw [hmg]; simp
    have hraw := integral_rho_diff_le hη1 hρb hf_int (fun _ ↦ sq_nonneg _)
      (fun x hx ↦ by
        simp [mgradient_eq_zero_of_notMem_tsupport I fun h ↦ hx (u.tsupport_subset h)])
      hi_zero (hf_int.const_mul η) (fun _ ↦ mul_nonneg hη0 (sq_nonneg _)) hgb
      (integrable_rho_mul_of_bound hη1 hρm hρb hi_cont hi_supp hi_zero)
    rw [integral_const_mul] at hraw; linarith
  · have heq := hρi (fun y ↦ u_i y * u_i y) (u_i.continuous.mul u_i.continuous)
      u_i.hasCompactSupport.mul_right
    have heq' : ∫ x, ρ x * (u_i (WithMetric.toWithMetric g₁ x.ofWithMetric) *
          u_i (WithMetric.toWithMetric g₁ x.ofWithMetric)) ∂riemannianVolume I (WithMetric g₀) =
        ∫ x, ρ x * (u x * u x) ∂riemannianVolume I (WithMetric g₀) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [u_i, smoothCompactSupportWithMetricEquiv_apply])
    rw [massBilinForm_apply, massBilinForm_apply, heq, heq']
    have hf_int := integrable_mul_smoothCompact I u u
    have hraw := integral_rho_diff_le (q := fun _ ↦ 0) hη1 hρb hf_int
      (fun x ↦ mul_self_nonneg (u x)) (fun x hx ↦ by simp [u.eq_zero_of_notMem hx])
      (fun x hx ↦ by simp [u.eq_zero_of_notMem hx]) (integrable_zero _ _ _) (fun _ ↦ le_rfl)
      (fun _ _ ↦ by simp) (integrable_rho_mul_of_bound hη1 hρm hρb (u.continuous.mul u.continuous)
        u.hasCompactSupport.mul_right (fun x hx ↦ by simp [u.eq_zero_of_notMem hx]))
    simp only [integral_zero, mul_zero, zero_add] at hraw; exact hraw

private lemma buckling_diff_of_pointwise {Ω : Opens M} {C_P K : ℝ} (hCP : 0 < C_P) (hK : 0 ≤ K)
    (hP₀ : ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      massBilinForm I (Opens.toWithMetric g₀ Ω) u u ≤
        C_P * dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u)
    (hRic₀ : ∀ x ∈ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)),
      ∀ v : TangentSpace I x,
        -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I (WithMetric g₀)).ricciTensor x v v)
    {ρ : WithMetric g₀ → ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hρm : AEStronglyMeasurable ρ (riemannianVolume I (WithMetric g₀)))
    (hρi : ∀ (f : WithMetric g₁ → ℝ), Continuous f → HasCompactSupport f →
      ∫ x, f x ∂riemannianVolume I (WithMetric g₁) =
        ∫ x, ρ x * f (WithMetric.toWithMetric g₁ x.ofWithMetric)
          ∂riemannianVolume I (WithMetric g₀))
    (hρb : ∀ x ∈ Opens.toWithMetric g₀ Ω, |ρ x - 1| ≤ η)
    (u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω))
    (hlb :
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g₀ ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g₁ ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ x ∈ Opens.toWithMetric g₀ Ω,
        let u_i := smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u
        let b := stdOrthonormalBasis ℝ (TangentSpace I x)
        (laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
            (WithMetric.toWithMetric g₁ x.ofWithMetric) -
          laplaceBeltrami I (u : WithMetric g₀ → ℝ) x) ^ 2 ≤
          η ^ 2 * ((∑ p, ∑ q, hessian I (u : WithMetric g₀ → ℝ) x (b p) (b q) ^ 2) +
            ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2)) :
    let u_i := smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u
    |bucklingBilinForm I (Opens.toWithMetric g₁ Ω) u_i u_i -
        bucklingBilinForm I (Opens.toWithMetric g₀ Ω) u u| ≤
      (3 + 4 * (1 + K * C_P + C_P)) * η *
        bucklingBilinForm I (Opens.toWithMetric g₀ Ω) u u := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g₀ ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g₁ ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let u_i := smoothCompactSupportWithMetricEquiv g₀ g₁ Ω u
  have hcoerc := h2_coercivity_of_poincare hCP hK hP₀ hRic₀ u
  have heq := hρi (fun y ↦ laplaceBeltrami I (u_i : WithMetric g₁ → ℝ) y *
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ) y)
    ((continuous_laplaceBeltrami (u_i.contMDiff.of_le (by simp))).mul
      (continuous_laplaceBeltrami (u_i.contMDiff.of_le (by simp))))
    (u_i.hasCompactSupport.laplaceBeltrami I).mul_right
  simp only [bucklingBilinForm_apply]; rw [heq]
  let b : ∀ x : WithMetric g₀,
      OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := fun x ↦
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) x))
  have hsum_reindex : ∀ x : WithMetric g₀,
      (∑ p, ∑ q, hessian I (u : WithMetric g₀ → ℝ) x (b x p) (b x q) ^ 2) =
      ∑ p, ∑ q, hessian I (u : WithMetric g₀ → ℝ) x
        (stdOrthonormalBasis ℝ (TangentSpace I x) p)
        (stdOrthonormalBasis ℝ (TangentSpace I x) q) ^ 2 := fun x ↦ by
    let σ := (finCongr (TauCeti.finrank_tangentSpace (I := I) x)).symm
    exact Fintype.sum_equiv σ _ _ fun p ↦ Fintype.sum_equiv σ _ _ fun q ↦ by simp [b, σ]
  have hhess_int : Integrable (fun x ↦ ∑ p, ∑ q,
      hessian I (u : WithMetric g₀ → ℝ) x (b x p) (b x q) ^ 2)
      (riemannianVolume I (WithMetric g₀)) :=
    ((integrable_sum_hessian_sq_add_ricci (I := I) u.contMDiff u.hasCompactSupport b).sub
      (integrable_ricci_mgradient I u u)).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hgrad_int : Integrable (fun x ↦ ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2)
      (riemannianVolume I (WithMetric g₀)) := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_inner_mgradient_smoothCompact I u u
  have hlap_int : Integrable (fun x ↦ laplaceBeltrami I (u : WithMetric g₀ → ℝ) x *
      laplaceBeltrami I (u : WithMetric g₀ → ℝ) x) (riemannianVolume I (WithMetric g₀)) :=
    integrable_laplaceBeltrami_mul I u u
  set q_fn : WithMetric g₀ → ℝ := fun x ↦
    η * (laplaceBeltrami I (u : WithMetric g₀ → ℝ) x *
      laplaceBeltrami I (u : WithMetric g₀ → ℝ) x +
      2 * ((∑ p, ∑ q, hessian I (u : WithMetric g₀ → ℝ) x (b x p) (b x q) ^ 2) +
        ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2))
  have hi_cont : Continuous (fun x : WithMetric g₀ ↦
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric) *
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric)) :=
    ((continuous_laplaceBeltrami (u_i.contMDiff.of_le (by simp))).mul
      (continuous_laplaceBeltrami (u_i.contMDiff.of_le (by simp)))).comp
      (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric)
  have hi_supp : HasCompactSupport (fun x : WithMetric g₀ ↦
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric) *
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric)) :=
    HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hnot
      have hnot' : WithMetric.toWithMetric g₁ x.ofWithMetric ∉
          tsupport (u_i : WithMetric g₁ → ℝ) :=
        notMem_tsupport_withMetricEquiv (g₁ := g₁) u hnot
      have h0 : laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric) = 0 :=
        laplaceBeltrami_eq_zero_of_notMem_tsupport I hnot'
      exact hx (by
        change laplaceBeltrami I (u_i : WithMetric g₁ → ℝ) _ * _ = 0
        rw [h0, zero_mul])
  have hi_zero : ∀ x ∉ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)),
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric) *
      laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric) = 0 := fun x hx ↦ by
    have hx' : WithMetric.toWithMetric g₁ x.ofWithMetric ∉ Opens.toWithMetric g₁ Ω := hx
    have h0 : laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric) = 0 :=
      laplaceBeltrami_eq_zero_of_notMem_tsupport I fun h ↦ hx' (u_i.tsupport_subset h)
    rw [h0, zero_mul]
  have hpt_diff : ∀ x ∈ Opens.toWithMetric g₀ Ω,
      |laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric) *
        laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
          (WithMetric.toWithMetric g₁ x.ofWithMetric) -
        laplaceBeltrami I (u : WithMetric g₀ → ℝ) x *
          laplaceBeltrami I (u : WithMetric g₀ → ℝ) x| ≤ q_fn x := fun x hx ↦ by
    set L₀ := laplaceBeltrami I (u : WithMetric g₀ → ℝ) x
    set E_x := laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
      (WithMetric.toWithMetric g₁ x.ofWithMetric) - L₀
    set S_x := (∑ p, ∑ q, hessian I (u : WithMetric g₀ → ℝ) x (b x p) (b x q) ^ 2) +
      ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2
    have hS_nonneg : 0 ≤ S_x := add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    have hE2 : E_x ^ 2 ≤ η ^ 2 * S_x := by simpa only [S_x, hsum_reindex x] using hlb x hx
    have hrew : laplaceBeltrami I (u_i : WithMetric g₁ → ℝ)
        (WithMetric.toWithMetric g₁ x.ofWithMetric) = L₀ + E_x := by dsimp [E_x]; ring
    rw [hrew, show (L₀ + E_x) * (L₀ + E_x) - L₀ * L₀ = 2 * L₀ * E_x + E_x ^ 2 by ring]
    have hsq_bound : (2 * L₀ * E_x) ^ 2 ≤ (η * (L₀ * L₀ + S_x)) ^ 2 := by
      calc (2 * L₀ * E_x) ^ 2 = 4 * (L₀ * L₀) * E_x ^ 2 := by ring
        _ ≤ 4 * (L₀ * L₀) * (η ^ 2 * S_x) :=
            mul_le_mul_of_nonneg_left hE2 (mul_nonneg (by norm_num) (mul_self_nonneg L₀))
        _ = η ^ 2 * (4 * (L₀ * L₀) * S_x) := by ring
        _ ≤ η ^ 2 * (L₀ * L₀ + S_x) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (L₀ * L₀ - S_x)]) (sq_nonneg _)
        _ = (η * (L₀ * L₀ + S_x)) ^ 2 := by ring
    have hyoung : |2 * L₀ * E_x| ≤ η * (L₀ * L₀ + S_x) :=
      abs_le.mpr (abs_le_of_sq_le_sq' hsq_bound
        (mul_nonneg hη0 (add_nonneg (mul_self_nonneg L₀) hS_nonneg)))
    have hE2_le : E_x ^ 2 ≤ η * S_x :=
      hE2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hS_nonneg)
    calc |2 * L₀ * E_x + E_x ^ 2|
        ≤ |2 * L₀ * E_x| + |E_x ^ 2| := abs_add_le _ _
      _ = |2 * L₀ * E_x| + E_x ^ 2 := by rw [abs_of_nonneg (sq_nonneg E_x)]
      _ ≤ η * (L₀ * L₀ + S_x) + η * S_x := add_le_add hyoung hE2_le
      _ = q_fn x := by dsimp only [q_fn, L₀, S_x]; ring
  have hq_int : Integrable q_fn (riemannianVolume I (WithMetric g₀)) :=
    (hlap_int.add ((hhess_int.add hgrad_int).const_mul 2)).const_mul η
  have hbound_raw := integral_rho_diff_le (q := q_fn) hη1 hρb hlap_int (fun _ ↦ mul_self_nonneg _)
    (fun x hx ↦ by
      rw [laplaceBeltrami_eq_zero_of_notMem_tsupport I fun h ↦ hx (u.tsupport_subset h), zero_mul])
    hi_zero hq_int
    (fun _ ↦ mul_nonneg hη0 (add_nonneg (mul_self_nonneg _)
      (mul_nonneg zero_le_two (add_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)))))
    hpt_diff (integrable_rho_mul_of_bound hη1 hρm hρb hi_cont hi_supp hi_zero)
  have hq_eval : ∫ x, q_fn x ∂riemannianVolume I (WithMetric g₀) =
      η * (bucklingBilinForm I (Opens.toWithMetric g₀ Ω) u u +
        2 * (hessianBilinForm I (Opens.toWithMetric g₀ Ω) u u +
          dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u)) := by
    dsimp only [q_fn]
    have hadd1 := integral_add hlap_int ((hhess_int.add hgrad_int).const_mul 2)
    have hhg := integral_add hhess_int hgrad_int
    simp only [Pi.add_apply] at hadd1 hhg
    rw [integral_const_mul, hadd1, integral_const_mul, hhg,
      ← reilly_identity_smooth u b, bucklingBilinForm_apply, dirichletBilinForm_apply]
    simp only [real_inner_self_eq_norm_sq]
  have hb_def : ∫ x, laplaceBeltrami I (u : WithMetric g₀ → ℝ) x *
      laplaceBeltrami I (u : WithMetric g₀ → ℝ) x ∂riemannianVolume I (WithMetric g₀) =
      bucklingBilinForm I (Opens.toWithMetric g₀ Ω) u u :=
    (bucklingBilinForm_apply (Opens.toWithMetric g₀ Ω) u u).symm
  rw [hq_eval, hb_def] at hbound_raw; rw [hb_def]
  have hb0 := bucklingBilinForm_self_nonneg (Opens.toWithMetric g₀ Ω) u
  nlinarith [hcoerc.1, hcoerc.2.2, mul_le_mul_of_nonneg_left hcoerc.1 hη0,
    mul_le_mul_of_nonneg_left hcoerc.2.2 hη0, mul_nonneg hK hCP.le]
end RhoHelpers

/-- **Pointwise-geometric metric perturbation continuity for Dirichlet eigenvalues**. -/
theorem tendsto_dirichletEigenvalue_of_pointwise_metric_bounds {ι : Type*} {l : Filter ι}
    (g : ι → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Ω : Opens M) {k : ℕ} {η : ι → ℝ} (hη : Filter.Tendsto η l (nhds 0))
    (hη_nonneg : ∀ᶠ i in l, 0 ≤ η i) (ρ : ι → WithMetric g₀ → ℝ)
    (hρ_meas : ∀ᶠ i in l, AEStronglyMeasurable (ρ i) (riemannianVolume I (WithMetric g₀)))
    (hρ_int : ∀ᶠ i in l, ∀ (f : WithMetric (g i) → ℝ), Continuous f → HasCompactSupport f →
      ∫ x, f x ∂riemannianVolume I (WithMetric (g i)) =
        ∫ x, ρ i x * f (WithMetric.toWithMetric (g i) x.ofWithMetric)
          ∂riemannianVolume I (WithMetric g₀))
    (hρ_bound : ∀ᶠ i in l, ∀ x ∈ Opens.toWithMetric g₀ Ω, |ρ i x - 1| ≤ η i)
    (hgrad_bound : ∀ᶠ i in l, ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      ∀ x ∈ Opens.toWithMetric g₀ Ω,
        let u_i := smoothCompactSupportWithMetricEquiv g₀ (g i) Ω u
        |‖mgradient I (u_i : WithMetric (g i) → ℝ)
            (WithMetric.toWithMetric (g i) x.ofWithMetric)‖ ^ 2 -
            ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2| ≤
          η i * ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2)
    (hne : ((dirichletBilinForm I (Opens.toWithMetric g₀ Ω)).courantFischerSet
      (massBilinForm I (Opens.toWithMetric g₀ Ω)) ⊤ k).Nonempty) :
    Filter.Tendsto (fun i ↦ dirichletEigenvalue I (Opens.toWithMetric (g i) Ω) k) l
      (nhds (dirichletEigenvalue I (Opens.toWithMetric g₀ Ω) k)) := by
  refine tendsto_dirichletEigenvalue_of_metric_form_bounds g g₀ Ω
    (δ := fun i ↦ 3 * η i) (by simpa using hη.const_mul 3) hne ?_
  filter_upwards [hη_nonneg, hη.eventually (ge_mem_nhds one_pos), hρ_meas, hρ_int, hρ_bound,
    hgrad_bound] with i hη0 hηle hρm hρi hρb hgb u
  obtain ⟨hd, hm⟩ := mass_and_dirichlet_diff_of_pointwise hη0 hηle hρm hρi hρb u (hgb u)
  exact ⟨hd, hm.trans (by nlinarith [massBilinForm_self_nonneg (Opens.toWithMetric g₀ Ω) u])⟩

/-- **Pointwise-geometric metric perturbation continuity for clamped buckling eigenvalues**. -/
theorem tendsto_bucklingEigenvalue_of_pointwise_metric_bounds {ι : Type*} {l : Filter ι}
    (g : ι → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Ω : Opens M) {k : ℕ} {C_P K : ℝ} (hCP : 0 < C_P) (hK : 0 ≤ K)
    (hP₀ : ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      massBilinForm I (Opens.toWithMetric g₀ Ω) u u ≤
        C_P * dirichletBilinForm I (Opens.toWithMetric g₀ Ω) u u)
    (hRic₀ : ∀ x ∈ (Opens.toWithMetric g₀ Ω : Set (WithMetric g₀)),
      ∀ v : TangentSpace I x,
        -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I (WithMetric g₀)).ricciTensor x v v)
    {η : ι → ℝ} (hη : Filter.Tendsto η l (nhds 0)) (hη_nonneg : ∀ᶠ i in l, 0 ≤ η i)
    (ρ : ι → WithMetric g₀ → ℝ)
    (hρ_meas : ∀ᶠ i in l, AEStronglyMeasurable (ρ i) (riemannianVolume I (WithMetric g₀)))
    (hρ_int : ∀ᶠ i in l, ∀ (f : WithMetric (g i) → ℝ), Continuous f → HasCompactSupport f →
      ∫ x, f x ∂riemannianVolume I (WithMetric (g i)) =
        ∫ x, ρ i x * f (WithMetric.toWithMetric (g i) x.ofWithMetric)
          ∂riemannianVolume I (WithMetric g₀))
    (hρ_bound : ∀ᶠ i in l, ∀ x ∈ Opens.toWithMetric g₀ Ω, |ρ i x - 1| ≤ η i)
    (hgrad_bound : ∀ᶠ i in l, ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω),
      ∀ x ∈ Opens.toWithMetric g₀ Ω,
        let u_i := smoothCompactSupportWithMetricEquiv g₀ (g i) Ω u
        |‖mgradient I (u_i : WithMetric (g i) → ℝ)
            (WithMetric.toWithMetric (g i) x.ofWithMetric)‖ ^ 2 -
            ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2| ≤
          η i * ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2)
    (hlap_bound : ∀ᶠ i in l,
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric g₀ ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : WithMetric (g i) ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ u : SmoothCompactSupport I (Opens.toWithMetric g₀ Ω), ∀ x ∈ Opens.toWithMetric g₀ Ω,
        let u_i := smoothCompactSupportWithMetricEquiv g₀ (g i) Ω u
        let b := stdOrthonormalBasis ℝ (TangentSpace I x)
        (laplaceBeltrami I (u_i : WithMetric (g i) → ℝ)
            (WithMetric.toWithMetric (g i) x.ofWithMetric) -
          laplaceBeltrami I (u : WithMetric g₀ → ℝ) x) ^ 2 ≤
          η i ^ 2 * ((∑ p, ∑ q, hessian I (u : WithMetric g₀ → ℝ) x (b p) (b q) ^ 2) +
            ‖mgradient I (u : WithMetric g₀ → ℝ) x‖ ^ 2))
    (hne : ((bucklingBilinForm I (Opens.toWithMetric g₀ Ω)).courantFischerSet
      (dirichletBilinForm I (Opens.toWithMetric g₀ Ω)) ⊤ k).Nonempty) :
    Filter.Tendsto (fun i ↦ bucklingEigenvalue I (Opens.toWithMetric (g i) Ω) k) l
      (nhds (bucklingEigenvalue I (Opens.toWithMetric g₀ Ω) k)) := by
  set M_c : ℝ := 3 + 4 * (1 + K * C_P + C_P)
  refine tendsto_bucklingEigenvalue_of_metric_form_bounds g g₀ Ω hCP hP₀
    (δ := fun i ↦ M_c * η i) (by simpa using hη.const_mul M_c) hne ?_
  filter_upwards [hη_nonneg, hη.eventually (ge_mem_nhds one_pos), hρ_meas, hρ_int, hρ_bound,
    hgrad_bound, hlap_bound] with i hη0 hηle hρm hρi hρb hgb hlb u
  obtain ⟨hd_diff, hm_diff⟩ := mass_and_dirichlet_diff_of_pointwise hη0 hηle hρm hρi hρb u (hgb u)
  have hb_diff := buckling_diff_of_pointwise hCP hK hP₀ hRic₀ hη0 hηle hρm hρi hρb u (hlb u)
  have hextra_pos : 0 ≤ 4 * (1 + K * C_P + C_P) := by positivity
  exact ⟨hb_diff, hd_diff.trans (by
      nlinarith [mul_nonneg (mul_nonneg hextra_pos hη0)
        (dirichletBilinForm_self_nonneg (Opens.toWithMetric g₀ Ω) u)]),
    hm_diff.trans (by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 + 4 * (1 + K * C_P + C_P)) hη0)
        (massBilinForm_self_nonneg (Opens.toWithMetric g₀ Ω) u)])⟩

end PointwiseBounds

end MetricPerturbationContinuity

/-! ### Section 3: One-Dimensional Non-Vacuity Witnesses on `Ioo a b ⊆ ℝ` -/

section OneDimWitnesses

/-- Any nonempty open subset `Ω ⊆ ℝ` admits a `(k + 1)`-dimensional subspace of
`SmoothCompactSupport 𝓘(ℝ) Ω`. -/
theorem exists_finrank_eq_smoothCompactSupport_real (Ω : Opens ℝ) (hne : (Ω : Set ℝ).Nonempty)
    (k : ℕ) :
    ∃ W : Submodule ℝ (SmoothCompactSupport 𝓘(ℝ) Ω),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  set δ : ℝ := r / (4 * ((k + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let c : Fin (k + 1) → ℝ := fun i ↦ x₀ - r / 2 + (4 * (i : ℝ) + 2) * δ
  let bump : Fin (k + 1) → ContDiffBump (0 : ℝ) := fun _ ↦ ⟨δ / 2, δ, by positivity, by linarith⟩
  have hsub : ∀ i, Function.support (fun x ↦ (bump i) (x - c i)) ⊆ Metric.closedBall (c i) δ :=
    fun i x hx ↦ by
      have hmem : x - c i ∈ Function.support (bump i) := hx
      rw [(bump i).support_eq] at hmem
      simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.ball_subset_closedBall hmem
  let f : Fin (k + 1) → SmoothCompactSupport 𝓘(ℝ) Ω := fun i ↦
    ⟨⟨fun x ↦ (bump i) (x - c i),
        contMDiff_iff_contDiff.mpr ((bump i).contDiff.comp (contDiff_id.sub contDiff_const))⟩,
      mem_smoothCompactSupport_iff.mpr
        ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c i) δ) (hsub i),
          (closure_minimal (hsub i) Metric.isClosed_closedBall).trans fun x hx ↦ hr_sub <| by
            rw [Metric.mem_closedBall, Real.dist_eq] at hx
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have hi_lt : ((i : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
            have h4 : 4 * ((k + 1 : ℕ) : ℝ) * δ = r := by
              dsimp only [δ]; field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
            have hxc := abs_le.mp hx
            constructor <;> dsimp only [c] at hxc <;> nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]⟩⟩
  have hf_diag : ∀ i j : Fin (k + 1), f i (c j) = if i = j then 1 else 0 := fun i j ↦ by
    change (bump i) (c j - c i) = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij
      simpa using (bump i).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    · simp only [hij, ↓reduceIte]
      refine (bump i).zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      have habs : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
        rcases lt_or_gt_of_ne (fun h : (i : ℕ) = (j : ℕ) ↦ hij (Fin.ext h)) with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
          rw [abs_of_neg (by linarith)]; linarith
      rw [show c j - c i = 4 * δ * ((j : ℝ) - (i : ℝ)) by dsimp only [c]; ring,
        abs_mul, abs_of_pos (by positivity : 0 < 4 * δ)]
      nlinarith
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    have hj := congrArg (fun u : SmoothCompactSupport 𝓘(ℝ) Ω ↦ u (c j)) ha
    have heval : (∑ i, a i • f i : SmoothCompactSupport 𝓘(ℝ) Ω) (c j) =
        ∑ i, a i * f i (c j) := by
      have haux : ∀ s : Finset (Fin (k + 1)),
          (∑ i ∈ s, a i • f i : SmoothCompactSupport 𝓘(ℝ) Ω) (c j) =
            ∑ i ∈ s, a i * f i (c j) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b t _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, SmoothCompactSupport.coe_add, Pi.add_apply,
            SmoothCompactSupport.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
      exact haux Finset.univ
    rw [heval] at hj
    simpa only [hf_diag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, SmoothCompactSupport.coe_zero, Pi.zero_apply] using hj
  exact ⟨Submodule.span ℝ (Set.range f), Module.Finite.span_of_finite ℝ (Set.finite_range f),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

/-- Standard smooth Euclidean Riemannian metric on `ℝ`, whose carrier
`WithMetric realEuclideanMetric` automatically carries smooth and continuous Riemannian bundle
instances. -/
def realEuclideanMetric : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
  (riemannianMetricVectorSpace ℝ).ofLE (by simp)

private lemma riemannianVolume_realEuclideanMetric_eq :
    Measure.map WithMetric.ofWithMetric (riemannianVolume 𝓘(ℝ) (WithMetric realEuclideanMetric)) =
      volume := by
  let _ : IsContinuousRiemannianBundle ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ) y) :=
    ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hmp := (WithMetric.homeomorph realEuclideanMetric).measurePreserving_riemannianVolume
    (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
    (fun y v w ↦ by
      rw [WithMetric.coe_homeomorph]
      have hdef := (WithMetric.inner_def (g := realEuclideanMetric) y v w).symm
      dsimp only [realEuclideanMetric] at hdef; rw [ContMDiffRiemannianMetric.ofLE_inner] at hdef
      exact hdef)
  rw [WithMetric.coe_homeomorph] at hmp
  have hvol_R : riemannianVolume 𝓘(ℝ) ℝ = volume := by
    symm; rw [eq_riemannianVolume_iff]; intro α; ext s hs
    have hsrc : (chartAt ℝ α).source = univ := by simp
    have hesrc : (extChartAt 𝓘(ℝ) α).source = univ := by simp
    have hcoe : ⇑(extChartAt 𝓘(ℝ) α) = id := by simp
    rw [Measure.restrict_apply hs, hsrc, inter_univ, chartRiemannianVolume_apply α hs,
      hesrc, inter_univ, hcoe, Set.image_id]
    have hgram : ∀ z : ℝ,
        Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ)) α z = Matrix.gram ℝ (Module.finBasis ℝ ℝ) :=
      fun z ↦ by
        ext i j; have hz : z ∈ (chartAt ℝ α).source := by simp
        rw [Riemannian.Tensor.chartGramMatrix_apply,
          Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hz,
          Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hz]
        have hsymm : ∀ v : ℝ,
            (trivializationAt ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type) α).symm z v =
              (NormedSpace.fromTangentSpace z).symm v := fun v ↦ by
          rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
            TangentBundle.symmL_trivializationAt_eq_core (by simp)]
          exact tangentCoordChange_self (x := z) (I := 𝓘(ℝ)) (by simp)
        simp [Trivialization.basisAt, Matrix.gram_apply, inner_tangentSpace_vectorSpace, hsymm]
    simp_rw [show ∀ y : ℝ, chartVolumeDensity (I := 𝓘(ℝ)) α ((extChartAt 𝓘(ℝ) α).symm y) =
        Real.sqrt (Matrix.gram ℝ (Module.finBasis ℝ ℝ)).det from fun y ↦ by
      rw [chartVolumeDensity_def, hgram]]
    rw [lintegral_const, (Module.finBasis ℝ ℝ).volume_eq_smul_addHaar, smul_apply,
      smul_eq_mul, Measure.restrict_apply_univ]
  exact hmp.map_eq.trans hvol_R

/-- **One-dimensional Poincaré inequality** on `Ioo a b ⊆ ℝ` (`a < b`) equipped with
`realEuclideanMetric`: for `u ∈ SmoothCompactSupport 𝓘(ℝ) (Opens.toWithMetric g ⟨Ioo a b, _⟩)`,
`massBilinForm 𝓘(ℝ) _ u u ≤ (b - a) ^ 2 * dirichletBilinForm 𝓘(ℝ) _ u u`. -/
theorem poincare_Ioo_real {a b : ℝ} (hab : a < b)
    (u : SmoothCompactSupport 𝓘(ℝ)
      (Opens.toWithMetric realEuclideanMetric ⟨Ioo a b, isOpen_Ioo⟩)) :
    let Ω_g := Opens.toWithMetric realEuclideanMetric ⟨Ioo a b, isOpen_Ioo⟩
    massBilinForm 𝓘(ℝ) Ω_g u u ≤ (b - a) ^ 2 * dirichletBilinForm 𝓘(ℝ) Ω_g u u := by
  intro Ω_g
  let g := realEuclideanMetric
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hemb : MeasurableEmbedding (WithMetric.ofWithMetric : WithMetric g → ℝ) := by
    simpa only [WithMetric.coe_homeomorph] using (WithMetric.homeomorph g).measurableEmbedding
  have hmp : MeasurePreserving (WithMetric.ofWithMetric : WithMetric g → ℝ)
      (riemannianVolume 𝓘(ℝ) (WithMetric g)) volume :=
    ⟨hemb.measurable, riemannianVolume_realEuclideanMetric_eq⟩
  let u₀ : ℝ → ℝ := fun t ↦ u (WithMetric.toWithMetric g t)
  have hu₀_smooth : ContDiff ℝ ∞ u₀ :=
    contMDiff_iff_contDiff.mp (u.contMDiff.comp WithMetric.contMDiff_toWithMetric)
  have hu₀_a : u₀ a = 0 := u.eq_zero_of_notMem (by simp)
  have hu₀_supp : HasCompactSupport u₀ := by
    have heq : u₀ = (u : WithMetric g → ℝ) ∘ (WithMetric.homeomorph g).symm := by
      ext t; simp [u₀]
    rw [heq]; exact u.hasCompactSupport.comp_homeomorph (WithMetric.homeomorph g).symm
  have hgrad_sq : ∀ x : WithMetric g,
      ⟪mgradient 𝓘(ℝ) (u : WithMetric g → ℝ) x, mgradient 𝓘(ℝ) (u : WithMetric g → ℝ) x⟫_ℝ =
        deriv u₀ x.ofWithMetric ^ 2 := fun x ↦ by
    have hiso : IsLocalRiemannianIsometry 𝓘(ℝ) 𝓘(ℝ)
        (WithMetric.ofWithMetric : WithMetric g → ℝ) := by
      refine ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_, fun y v w ↦ ?_⟩
      · rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      · have hdef := (WithMetric.inner_def (g := g) y v w).symm
        dsimp only [g, realEuclideanMetric] at hdef
        rw [ContMDiffRiemannianMetric.ofLE_inner] at hdef
        exact hdef
    have hu_eq : (u : WithMetric g → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
      funext fun z ↦ by simp [u₀, WithMetric.toWithMetric_ofWithMetric]
    rw [hu_eq, ← hiso.inner_mfderiv x,
      hiso.mfderiv_mgradient_comp
        (((contMDiff_iff_contDiff.mpr hu₀_smooth).of_le (by simp) |>.mdifferentiable one_ne_zero)
          x.ofWithMetric),
      real_inner_self_eq_norm_sq,
      norm_mgradient_eq_norm_gradient_of_eq (F := ℝ) rfl u₀ x.ofWithMetric]
    have hg : gradient u₀ x.ofWithMetric = deriv u₀ x.ofWithMetric := by
      apply ext_inner_right ℝ; intro v
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, fderiv_eq_deriv_mul]
      simp [mul_comm]
    rw [hg, Real.norm_eq_abs, sq_abs]
  have hmass_eq : massBilinForm 𝓘(ℝ) Ω_g u u = ∫ t, u₀ t * u₀ t ∂volume := by
    rw [massBilinForm_apply, ← hmp.integral_comp hemb (fun t ↦ u₀ t * u₀ t)]
  have hdir_eq : dirichletBilinForm 𝓘(ℝ) Ω_g u u = ∫ t, deriv u₀ t ^ 2 ∂volume := by
    rw [dirichletBilinForm_apply, ← hmp.integral_comp hemb (fun t ↦ deriv u₀ t ^ 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall hgrad_sq)
  rw [hmass_eq, hdir_eq]
  have hdu_cont : Continuous (deriv u₀) := hu₀_smooth.continuous_deriv (by simp)
  have hdu_int : Integrable (fun t ↦ deriv u₀ t ^ 2) volume := by
    simp_rw [sq]
    exact (hdu_cont.mul hdu_cont).integrable_of_hasCompactSupport hu₀_supp.deriv.mul_right
  set D_val := ∫ t, deriv u₀ t ^ 2 ∂volume
  have hD_nonneg : 0 ≤ D_val := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ t ∈ Ioo a b, u₀ t * u₀ t ≤ (b - a) * D_val := fun t ht ↦ by
    have hftc : ∫ s in a..t, deriv u₀ s = u₀ t - u₀ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hu₀_smooth.differentiable (by simp) s).hasDerivAt)
        (hdu_cont.intervalIntegrable a t)
    rw [hu₀_a, sub_zero, intervalIntegral.integral_of_le ht.1.le] at hftc
    have hfin : Fact (volume (Ioc a t) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
    have hcs := integral_sq_le_of_memLp (μ := volume.restrict (Ioc a t))
      (memLp_const (1 : ℝ))
      ((memLp_two_iff_integrable_sq hdu_cont.aestronglyMeasurable).mpr hdu_int.restrict)
    simp only [one_mul, ← sq] at hcs
    rw [hftc] at hcs
    have hconst : ∫ _ in Ioc a t, (1 : ℝ) ^ 2 = t - a := by
      simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1.le)]
    rw [hconst] at hcs
    have hle_D : ∫ s in Ioc a t, deriv u₀ s ^ 2 ≤ D_val :=
      setIntegral_le_integral hdu_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    calc u₀ t * u₀ t = u₀ t ^ 2 := (sq (u₀ t)).symm
      _ ≤ (t - a) * ∫ s in Ioc a t, deriv u₀ s ^ 2 := hcs
      _ ≤ (t - a) * D_val := mul_le_mul_of_nonneg_left hle_D (sub_nonneg.mpr ht.1.le)
      _ ≤ (b - a) * D_val := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hD_nonneg
  have hsupp_sub : ∀ t ∉ Ioo a b, u₀ t * u₀ t = 0 := fun t ht ↦ by
    have h0 : u₀ t = 0 := u.eq_zero_of_notMem (by simpa [Opens.mem_toWithMetric] using ht)
    simp [h0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_sub]
  calc ∫ t in Ioo a b, u₀ t * u₀ t
      ≤ ∫ _ in Ioo a b, (b - a) * D_val := by
        exact setIntegral_mono_on
          ((hu₀_smooth.continuous.mul hu₀_smooth.continuous).integrable_of_hasCompactSupport
            hu₀_supp.mul_right).integrableOn
          (integrableOn_const (hs := by simp [Real.volume_Ioo]))
          measurableSet_Ioo hpt
    _ = (b - a) * ((b - a) * D_val) := by
        simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal hlen.le]
    _ = (b - a) ^ 2 * D_val := by ring

private lemma exists_finrank_eq_withMetric_real (Ω : Opens ℝ) (hne : (Ω : Set ℝ).Nonempty)
    (k : ℕ) :
    ∃ W : Submodule ℝ (SmoothCompactSupport 𝓘(ℝ) (Opens.toWithMetric realEuclideanMetric Ω)),
      Module.Finite ℝ W ∧ Module.finrank ℝ W = k + 1 := by
  obtain ⟨W₀, hFin₀, hDim₀⟩ := exists_finrank_eq_smoothCompactSupport_real Ω hne k
  let g := realEuclideanMetric
  let ι : SmoothCompactSupport 𝓘(ℝ) Ω →ₗ[ℝ]
      SmoothCompactSupport 𝓘(ℝ) (Opens.toWithMetric g Ω) :=
    { toFun u :=
        let f : C^∞⟮𝓘(ℝ), WithMetric g; ℝ⟯ :=
          ⟨(u : ℝ → ℝ) ∘ WithMetric.ofWithMetric,
            u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
        have hf_eq : (f : WithMetric g → ℝ) = (u : ℝ → ℝ) ∘ WithMetric.homeomorph g := by
          ext x; simp [f]
        ⟨f, mem_smoothCompactSupport_iff.mpr
          ⟨hf_eq ▸ u.hasCompactSupport.comp_homeomorph (WithMetric.homeomorph g),
            fun x hx ↦ by
              rw [hf_eq, tsupport_comp_eq_preimage (u : ℝ → ℝ) (WithMetric.homeomorph g)] at hx
              simpa [Opens.coe_toWithMetric] using u.tsupport_subset hx⟩⟩
      map_add' _ _ := SmoothCompactSupport.ext fun _ ↦ rfl
      map_smul' _ _ := SmoothCompactSupport.ext fun _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun u v huv ↦ SmoothCompactSupport.ext fun t ↦
    congrArg (fun w : SmoothCompactSupport 𝓘(ℝ) (Opens.toWithMetric g Ω) ↦
      w (WithMetric.toWithMetric g t)) huv
  let eW : W₀ ≃ₗ[ℝ] W₀.map ι := Submodule.equivMapOfInjective ι hι_inj W₀
  exact ⟨W₀.map ι, Module.Finite.equiv eW, by rw [← eW.finrank_eq, hDim₀]⟩

/-- Concrete non-vacuity witness on `(0, 1) ⊆ ℝ`: every Dirichlet eigenvalue is bounded above by
the corresponding clamped buckling eigenvalue (`0 ≤ λ_{k+1}((0, 1)) ≤ Λ_{k+1}((0, 1))`). -/
theorem witness_dirichlet_le_buckling_Ioo (k : ℕ) :
    let Ω_g := Opens.toWithMetric realEuclideanMetric ⟨Ioo 0 1, isOpen_Ioo⟩
    0 ≤ dirichletEigenvalue 𝓘(ℝ) Ω_g k ∧
      dirichletEigenvalue 𝓘(ℝ) Ω_g k ≤ bucklingEigenvalue 𝓘(ℝ) Ω_g k := by
  intro Ω_g
  obtain ⟨W, hFin, hDim⟩ := exists_finrank_eq_withMetric_real ⟨Ioo 0 1, isOpen_Ioo⟩
    ⟨1 / 2, by norm_num, by norm_num⟩ k
  exact ⟨dirichletEigenvalue_nonneg k,
    dirichletEigenvalue_le_bucklingEigenvalue (C := (1 - 0) ^ 2) (by norm_num)
      (poincare_Ioo_real zero_lt_one) ⟨_, W, ⟨le_top, hFin, hDim⟩, rfl⟩⟩

/-- Concrete non-vacuity witness on `(0, 1) ⊆ ℝ` for constant metric rescaling:
rescaling `realEuclideanMetric` by `c > 0` scales both Dirichlet and buckling eigenvalues by
`c⁻¹`. -/
theorem witness_buckling_rescale_const_Ioo {c : ℝ} (hc : 0 < c) (k : ℕ) :
    let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    let g := realEuclideanMetric
    let g_c := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    dirichletEigenvalue 𝓘(ℝ) (Opens.toWithMetric g_c Ω) k =
        c⁻¹ * dirichletEigenvalue 𝓘(ℝ) (Opens.toWithMetric g Ω) k ∧
      bucklingEigenvalue 𝓘(ℝ) (Opens.toWithMetric g_c Ω) k =
        c⁻¹ * bucklingEigenvalue 𝓘(ℝ) (Opens.toWithMetric g Ω) k := by
  intro Ω g g_c
  obtain ⟨W, hFin, hDim⟩ := exists_finrank_eq_withMetric_real Ω
    ⟨1 / 2, by norm_num, by norm_num⟩ k
  have hne_d : ((dirichletBilinForm 𝓘(ℝ) (Opens.toWithMetric g Ω)).courantFischerSet
      (massBilinForm 𝓘(ℝ) (Opens.toWithMetric g Ω)) ⊤ k).Nonempty :=
    ⟨_, W, ⟨le_top, hFin, hDim⟩, rfl⟩
  have hne_b : ((bucklingBilinForm 𝓘(ℝ) (Opens.toWithMetric g Ω)).courantFischerSet
      (dirichletBilinForm 𝓘(ℝ) (Opens.toWithMetric g Ω)) ⊤ k).Nonempty :=
    ⟨_, W, ⟨le_top, hFin, hDim⟩, rfl⟩
  exact ⟨dirichletEigenvalue_rescale_const g hc Ω hne_d,
    bucklingEigenvalue_rescale_const g hc Ω (by norm_num) (poincare_Ioo_real zero_lt_one) hne_b⟩

end OneDimWitnesses

end TauCeti.Manifold

end
