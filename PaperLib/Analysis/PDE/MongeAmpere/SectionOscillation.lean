module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import PaperLib.Analysis.PDE.MongeAmpere.PiolaIntegral
import PaperLib.Analysis.PDE.MongeAmpere.SectionDensity
import PaperLib.Analysis.PDE.MongeAmpere.SectionGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Log-Caccioppoli Infimum Bound and Section Oscillation Decay

standard Lean axioms De Giorgi–Krylov–Safonov oscillation decay on normalized convex sections
`S_u(0, 1)`
for classical solutions `v ∈ C²(S₁)` of linearized Monge–Ampère equations `L_{u, b} v = f` with
bounded drift:

* **Cutoff energy and trace bounds** (`integral_section_cutoff_energy_le`,
  `integral_section_cutoff_trace_le`) via Piola and divergence integration by parts.
* **Log-Caccioppoli gradient estimate** (`log_caccioppoli_grad_l1_bound`): uniform `L¹(S_{1/2})`
  control on `∇ log (v + ε)` independent of `ε > 0` whenever `‖f‖_{Lⁿ(S₁)} ≤ ε`.
* **Half-measure to pointwise infimum** (`exists_inf_pos_of_half_measure_convexSection`):
  combining the Log-Caccioppoli gradient bound, the convex-domain Poincaré inequality, and the
  ABP critical density theorem (`exists_abp_critical_density_convexSection`).
* **One-step section oscillation decay** (`exists_section_oscillation_decay`).

## Main declarations

* `TauCeti.PDE.exists_inf_pos_of_half_measure_convexSection`
* `TauCeti.PDE.exists_section_oscillation_decay`
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian exists_abp_critical_density_convexSection
  mongeAmpereCofactor mongeAmpereCofactor_apply mongeAmpereCofactor_def
  mongeAmpereCofactor_posDef mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn mongeAmpere_log_trace_identity section_cutoff_props
  trace_mongeAmpereCofactor_mul_hessian two_dotProduct_mulVec_le_of_posSemidef)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Cutoff continuity, energy, and trace bounds -/

/-- Continuity of `mongeAmpereCofactor u` entries on an open subset of a `C²` domain. -/
private lemma continuousOn_mongeAmpereCofactor_entry {n : ℕ}
    {Ω G₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hG₀Ω : G₀ ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω) (i j : Fin n) :
    ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) G₀ := by
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) G₀ := fun x hx ↦
    (((hu_cd.contDiffAt (hΩ.mem_nhds (hG₀Ω hx))).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  have hrew : (fun x ↦ mongeAmpereCofactor u x i j) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n,
        (if σ k = j then (Pi.single i (1 : ℝ) k) else mongeAmpereHessian u x (σ k) k) := by
    funext x; rw [mongeAmpereCofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hk : σ k = j <;> simp [Matrix.updateRow_apply, hk]
  rw [hrew]
  refine continuousOn_finsetSum _ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finsetProd _ fun k _ ↦ ?_)
  by_cases hk : σ k = j
  · simp only [hk, ↓reduceIte]; exact continuousOn_const
  · simp only [hk, ↓reduceIte]
    simpa [mongeAmpereHessian_apply] using
      (h2.clm_apply (continuousOn_const (c := EuclideanSpace.single (σ k) 1))).clm_apply
        (continuousOn_const (c := EuclideanSpace.single k 1))

/-- Continuity of the cofactor bilinear form `g₁ ⬝ᵥ (cof(D²u) *ᵥ g₂)` on `G₀ ⊆ Ω`. -/
private lemma continuousOn_cofactor_bilin {n : ℕ}
    {Ω G₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hG₀Ω : G₀ ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁ : ContinuousOn g₁ G₀) (hg₂ : ContinuousOn g₂ G₀) :
    ContinuousOn
      (fun x ↦ WithLp.ofLp (g₁ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (g₂ x))) G₀ := by
  have hrew :
      (fun x ↦ WithLp.ofLp (g₁ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (g₂ x))) =
      fun x ↦ ∑ i : Fin n, (g₁ x) i * ∑ j : Fin n, mongeAmpereCofactor u x i j * (g₂ x) j := by
    funext x; simp [dotProduct, Matrix.mulVec]
  rw [hrew]
  refine continuousOn_finsetSum _ fun i _ ↦
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hg₁).mul
      (continuousOn_finsetSum _ fun j _ ↦
        (continuousOn_mongeAmpereCofactor_entry hΩ hG₀Ω hu_cd i j).mul
          ((EuclideanSpace.proj j).continuous.comp_continuousOn hg₂))

/-- Integrability on open `G₀` of a function continuous on `G₀` vanishing outside a compact
`K ⊆ G₀`. -/
private lemma integrableOn_of_continuousOn_zero_outside_compact_sub {n : ℕ}
    {G₀ K : Set (EuclideanSpace ℝ (Fin n))} (hG₀ : IsOpen G₀) (hK : IsCompact K) (hKG : K ⊆ G₀)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hFc : ContinuousOn F G₀)
    (hFz : ∀ x ∈ G₀, x ∉ K → F x = 0) : IntegrableOn F G₀ := by
  have hcomp : IntegrableOn F K := (hFc.mono hKG).integrableOn_compact hK
  have hind : IntegrableOn (K.indicator F) G₀ :=
    (hcomp.integrable_indicator hK.measurableSet).integrableOn
  refine hind.congr_fun (fun x hx ↦ ?_) hG₀.measurableSet
  by_cases hxK : x ∈ K
  · simp [Set.indicator_of_mem hxK]
  · simp [Set.indicator_of_notMem hxK, hFz x hx hxK]

/-- Gradient vanishes outside the topological support of a function. -/
private lemma gradient_eq_zero_of_notMem_tsupport_sub {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport φ) : ∇ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds hx) fun y hy ↦
      image_eq_zero_of_notMem_tsupport hy
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [inner_gradient_left (𝕜 := ℝ), hev.fderiv_eq, fderiv_const_apply]; simp

/-- Cutoff cofactor energy bound: `∫_{G₀} ∇η ⬝ᵥ (cof(D²u) *ᵥ ∇η) ≤ (4 / 3) n Lam |G₀|`. -/
private lemma integral_section_cutoff_energy_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam)
    (hΩ : IsOpen Ω) (h0Ω : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu0 : u 0 = 0) (hgrad0 : ∇ u 0 = 0)
    (hdet : ∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam)
    (hSb78 : Bornology.IsBounded (TauCeti.convexSection Ω u 0 0 (7 / 8)))
    (hScl78 : closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω) :
    let G₀ := TauCeti.convexSection Ω u 0 0 (7 / 8)
    let η : EuclideanSpace ℝ (Fin n) → ℝ := G₀.indicator fun x ↦ (max (3 / 4 - u x) 0) ^ 2
    IntegrableOn
      (fun x ↦ WithLp.ofLp (∇ η x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ η x))) G₀ ∧
    ∫ x in G₀, WithLp.ofLp (∇ η x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ η x)) ≤
      (4 / 3 : ℝ) * (n : ℝ) * Lam * volume.real G₀ := by
  intro G₀ η
  have hG₀o : IsOpen G₀ := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hG₀_Ω : G₀ ⊆ Ω := TauCeti.convexSection_subset
  have hvol_fin : volume G₀ ≠ ∞ := hSb78.measure_lt_top.ne
  have hu_nn : ∀ p ∈ Ω, 0 ≤ u p := fun p hp ↦ by
    simpa [hu0, hgrad0] using convexOn_tangent_plane_le hΩ hu_cd hu_conv h0Ω hp
  let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (3 / 4 - u x) 0
  let η₃ : EuclideanSpace ℝ (Fin n) → ℝ := G₀.indicator fun x ↦ τ x ^ 3
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 3 : ℝ) * η₃ x
  have hu0_eq : u 0 = 0 := hu0
  have hcutoff2 : ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ G₀ ∧
      ∀ x ∈ G₀, ∇ η x = -((2 : ℝ) * τ x ^ 1) • ∇ u x := by
    have h0 := section_cutoff_props hΩ (hu_cd.of_le (by norm_num)) 0 0
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) hSb78 hScl78 (k := 2) (by norm_num)
    simpa [G₀, η, τ, hu0_eq, show (⇑(0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) = fun _ ↦ 0 from rfl]
      using h0
  obtain ⟨hη_cd, hη_cs, hη_sub, hη_grad⟩ := hcutoff2
  have hcutoff3 : ContDiff ℝ 1 η₃ ∧ HasCompactSupport η₃ ∧ tsupport η₃ ⊆ G₀ ∧
      ∀ x ∈ G₀, ∇ η₃ x = -((3 : ℝ) * τ x ^ 2) • ∇ u x := by
    have h0 := section_cutoff_props hΩ (hu_cd.of_le (by norm_num)) 0 0
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) hSb78 hScl78 (k := 3) (by norm_num)
    simpa [G₀, η₃, τ, hu0_eq, show (⇑(0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) = fun _ ↦ 0 from rfl]
      using h0
  obtain ⟨hη₃_cd, hη₃_cs, hη₃_sub, hη₃_grad⟩ := hcutoff3
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_const.mul hη₃_cd
  have hψ_cs : HasCompactSupport ψ := hη₃_cs.mul_left
  have hψ_sub : tsupport ψ ⊆ G₀ :=
    (show tsupport ψ ⊆ tsupport η₃ from
      tsupport_mul_subset_right (f := fun _ ↦ (1 / 3 : ℝ)) (g := η₃)).trans hη₃_sub
  have hgrad_η_cont : Continuous (∇ η) :=
    (hη_cd.gradient_right (m := 0) (by norm_num)).continuous
  have hint_Qη : IntegrableOn
      (fun x ↦ WithLp.ofLp (∇ η x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ η x))) G₀ :=
    integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hη_cs.isCompact hη_sub
      (continuousOn_cofactor_bilin hΩ hG₀_Ω hu_cd hgrad_η_cont.continuousOn
        hgrad_η_cont.continuousOn)
      fun x _ hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport_sub hx]; simp
  refine ⟨hint_Qη, ?_⟩
  have hψ_grad : ∀ x ∈ G₀, ∇ ψ x = -(τ x ^ 2) • ∇ u x := fun x hx ↦ by
    have hd : HasFDerivAt ψ ((1 / 3 : ℝ) • fderiv ℝ η₃ x) x :=
      ((hη₃_cd.differentiable one_ne_zero x).hasFDerivAt).const_mul (1 / 3 : ℝ)
    refine ext_inner_right ℝ fun ξ ↦ ?_
    rw [inner_gradient_left (𝕜 := ℝ), hd.fderiv, smul_apply, smul_eq_mul,
      ← inner_gradient_left (𝕜 := ℝ), hη₃_grad x hx, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    norm_num [τ]; ring
  have hQη_eq : ∀ x ∈ G₀,
      WithLp.ofLp (∇ η x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ η x)) =
        -4 * (WithLp.ofLp (∇ ψ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ u x))) :=
    fun x hx ↦ by
      rw [hη_grad x hx, hψ_grad x hx]
      simp only [pow_one, WithLp.ofLp_smul, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, τ]
      ring
  have hibp := integral_mul_trace_mongeAmpereCofactor_eq_neg_integral_inner hΩ hG₀o hG₀_Ω
    hu_cd (hu_cd.mono hG₀_Ω) hψ_cd hψ_cs hψ_sub
  have hcongr : ∫ x in G₀,
        WithLp.ofLp (∇ η x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ η x)) =
      4 * ∫ x in G₀, ψ x * ((n : ℝ) * mongeAmpereDet u x) := by
    have h1 : ∫ x in G₀, ψ x * (mongeAmpereCofactor u x * mongeAmpereHessian u x).trace =
        ∫ x in G₀, ψ x * ((n : ℝ) * mongeAmpereDet u x) :=
      setIntegral_congr_fun hG₀o.measurableSet fun x _ ↦ by
        rw [trace_mongeAmpereCofactor_mul_hessian]
    rw [← h1, hibp, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun hG₀o.measurableSet fun x hx ↦ ?_
    rw [hQη_eq x hx]; ring
  rw [hcongr]
  have hdet_cont : ContinuousOn (fun x ↦ mongeAmpereDet u x) G₀ := by
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) G₀ := fun x hx ↦
      (((hu_cd.contDiffAt (hΩ.mem_nhds (hG₀_Ω hx))).fderiv_right (m := 1)
        (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
    have hrew : (fun x ↦ mongeAmpereDet u x) = fun x ↦ (mongeAmpereHessian u x).det :=
      funext fun x ↦ (det_mongeAmpereHessian u x).symm
    rw [hrew]; simp only [Matrix.det_apply]
    refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.smul
      (continuousOn_finsetProd _ fun k _ ↦ ?_)
    simpa [mongeAmpereHessian_apply] using
      (h2.clm_apply (continuousOn_const (c := EuclideanSpace.single (σ k) 1))).clm_apply
        (continuousOn_const (c := EuclideanSpace.single k 1))
  have hint_lhs : IntegrableOn (fun x ↦ ψ x * ((n : ℝ) * mongeAmpereDet u x)) G₀ :=
    integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hψ_cs.isCompact hψ_sub
      (hψ_cd.continuous.continuousOn.mul (continuousOn_const.mul hdet_cont))
      fun x _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hpt_le : ∀ x ∈ G₀, ψ x * ((n : ℝ) * mongeAmpereDet u x) ≤ (1 / 3 : ℝ) * ((n : ℝ) * Lam) :=
    fun x hx ↦ by
      have hτ_le1 : τ x ≤ 1 := max_le (by linarith [hu_nn x (hG₀_Ω hx)]) (by norm_num)
      have hψ_eq : ψ x = (1 / 3 : ℝ) * τ x ^ 3 := by simp [ψ, η₃, Set.indicator_of_mem hx]
      have hψ_nn : 0 ≤ ψ x := by rw [hψ_eq]; positivity
      have hψ_le : ψ x ≤ 1 / 3 := by
        rw [hψ_eq]
        have h3 : τ x ^ 3 ≤ 1 := pow_le_one₀ (le_max_right _ _) hτ_le1
        linarith
      have hdet_p := hdet x (hG₀_Ω hx)
      exact mul_le_mul hψ_le (mul_le_mul_of_nonneg_left hdet_p.2 (Nat.cast_nonneg n))
        (mul_nonneg (Nat.cast_nonneg n) (hlam.le.trans hdet_p.1)) (by positivity)
  have h1 := setIntegral_mono_on hint_lhs (integrableOn_const (hs := hvol_fin))
    hG₀o.measurableSet hpt_le
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith

/-- Cutoff Hessian trace bound: `∫_{G₀} φ * tr(D²u) ≤ 4 L₂² |G₀|`. -/
private lemma integral_section_cutoff_trace_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {L₂ : ℝ} (hΩ : IsOpen Ω) (h0Ω : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu0 : u 0 = 0) (hgrad0 : ∇ u 0 = 0)
    (hSb78 : Bornology.IsBounded (TauCeti.convexSection Ω u 0 0 (7 / 8)))
    (hScl78 : closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω)
    (hgrad_S₃₄ : ∀ p ∈ TauCeti.convexSection Ω u 0 0 (3 / 4), ‖∇ u p‖ ≤ L₂) :
    let G₀ := TauCeti.convexSection Ω u 0 0 (7 / 8)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := G₀.indicator fun x ↦ (max (3 / 4 - u x) 0) ^ 4
    IntegrableOn (fun x ↦ φ x * (mongeAmpereHessian u x).trace) G₀ ∧
    ∫ x in G₀, φ x * (mongeAmpereHessian u x).trace ≤ 4 * L₂ ^ 2 * volume.real G₀ := by
  intro G₀ φ
  set S₃₄ := TauCeti.convexSection Ω u 0 0 (3 / 4)
  have hG₀o : IsOpen G₀ := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hG₀_Ω : G₀ ⊆ Ω := TauCeti.convexSection_subset
  have hvol_fin : volume G₀ ≠ ∞ := hSb78.measure_lt_top.ne
  have hu_nn : ∀ p ∈ Ω, 0 ≤ u p := fun p hp ↦ by
    simpa [hu0, hgrad0] using convexOn_tangent_plane_le hΩ hu_cd hu_conv h0Ω hp
  let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (3 / 4 - u x) 0
  have hu0_eq : u 0 = 0 := hu0
  have hcutoff4 : ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ G₀ ∧
      ∀ x ∈ G₀, ∇ φ x = -((4 : ℝ) * τ x ^ 3) • ∇ u x := by
    have h0 := section_cutoff_props hΩ (hu_cd.of_le (by norm_num)) 0 0
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) hSb78 hScl78 (k := 4) (by norm_num)
    simpa [G₀, φ, τ, hu0_eq, show (⇑(0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) = fun _ ↦ 0 from rfl]
      using h0
  obtain ⟨hφ_cd, hφ_cs, hφ_sub, hφ_grad⟩ := hcutoff4
  have htr_cont : ContinuousOn (fun x ↦ (mongeAmpereHessian u x).trace) G₀ := by
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) G₀ := fun x hx ↦
      (((hu_cd.contDiffAt (hΩ.mem_nhds (hG₀_Ω hx))).fderiv_right (m := 1)
        (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    simpa [Matrix.diag, mongeAmpereHessian_apply] using
      (h2.clm_apply (continuousOn_const (c := EuclideanSpace.single i 1))).clm_apply
        (continuousOn_const (c := EuclideanSpace.single i 1))
  have hint_φ_tr : IntegrableOn (fun x ↦ φ x * (mongeAmpereHessian u x).trace) G₀ :=
    integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hφ_cs.isCompact hφ_sub
      (hφ_cd.continuous.continuousOn.mul htr_cont)
      fun x _ hx ↦ by
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, zero_mul]
  refine ⟨hint_φ_tr, ?_⟩
  have hibp := integral_mul_trace_mongeAmpereHessian_eq_neg_integral_inner hG₀o hG₀_Ω
    hu_cd hφ_cd hφ_cs hφ_sub
  rw [hibp, ← integral_neg]
  have hpt_eq : ∀ x ∈ G₀, -⟪∇ φ x, ∇ u x⟫_ℝ = 4 * τ x ^ 3 * ‖∇ u x‖ ^ 2 := fun x hx ↦ by
    rw [hφ_grad x hx, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hpt_le : ∀ x ∈ G₀, -⟪∇ φ x, ∇ u x⟫_ℝ ≤ 4 * L₂ ^ 2 := fun x hx ↦ by
    rw [hpt_eq x hx]
    by_cases hx34 : x ∈ S₃₄
    · have hτ_le1 : τ x ≤ 1 := max_le (by linarith [hu_nn x (hG₀_Ω hx)]) (by norm_num)
      have hτ3 : τ x ^ 3 ≤ 1 := pow_le_one₀ (le_max_right _ _) hτ_le1
      have hgn : ‖∇ u x‖ ^ 2 ≤ L₂ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgrad_S₃₄ x hx34) 2
      have hnn : 0 ≤ τ x ^ 3 := pow_nonneg (le_max_right _ _) 3
      nlinarith
    · have hτ0 : τ x = 0 := by
        simp only [τ]
        refine max_eq_right ?_
        by_contra hlt; push Not at hlt
        exact hx34 (TauCeti.mem_convexSection_iff.mpr ⟨hG₀_Ω hx, by simp [hu0]; linarith⟩)
      rw [hτ0]; norm_num; positivity
  have hgrad_u_cont : ContinuousOn (∇ u) G₀ := fun x hx ↦
    ((hu_cd.contDiffAt (hΩ.mem_nhds (hG₀_Ω hx))).gradient_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hint_neg : IntegrableOn (fun x ↦ -⟪∇ φ x, ∇ u x⟫_ℝ) G₀ :=
    integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hφ_cs.isCompact hφ_sub
      (((hφ_cd.gradient_right (m := 0) (by norm_num)).continuous.continuousOn.inner
        hgrad_u_cont).neg)
      fun x _ hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport_sub hx]; simp
  have h1 := setIntegral_mono_on hint_neg (integrableOn_const (hs := hvol_fin))
    hG₀o.measurableSet hpt_le
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith

/-! ### Section 2: Log-Caccioppoli energy and L¹ gradient estimate -/

/-- Log-Caccioppoli energy bound: `∫_{G₀} φ * (∇w ⬝ᵥ cof(D²u) *ᵥ ∇w) ≤ C_E` for
`w = log (v + ε)`. -/
private lemma log_caccioppoli_energy_le {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ₂ lam Lam M L₂ V_max ε : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hε : 0 < ε)
    (hΩ : IsOpen Ω) (h0Ω : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hu0 : u 0 = 0) (hgrad0 : ∇ u 0 = 0)
    (hdet : ∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam)
    (hball₂ : TauCeti.convexSection Ω u 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂)
    (hScl78 : closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω)
    (hvol_G₀_le : volume.real (TauCeti.convexSection Ω u 0 0 (7 / 8)) ≤ V_max)
    (hgrad_S₃₄ : ∀ p ∈ TauCeti.convexSection Ω u 0 0 (3 / 4), ‖∇ u p‖ ≤ L₂)
    (hb : ∀ p ∈ TauCeti.convexSection Ω u 0 0 1, ‖b p‖ ≤ M)
    (hf : MemLp f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1)))
    (hv_cd : ContDiffOn ℝ 2 v (TauCeti.convexSection Ω u 0 0 1))
    (hv_nn : ∀ p ∈ TauCeti.convexSection Ω u 0 0 1, 0 ≤ v p)
    (heq : ∀ p ∈ TauCeti.convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v p = f p)
    (hN : (eLpNorm f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1))).toReal ≤ ε) :
    let G₀ := TauCeti.convexSection Ω u 0 0 (7 / 8)
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := G₀.indicator fun x ↦ (max (3 / 4 - u x) 0) ^ 4
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (v x + ε)
    IntegrableOn
      (fun x ↦ φ x * (WithLp.ofLp (∇ w x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)))) G₀ ∧
    ∫ x in G₀, φ x * (WithLp.ofLp (∇ w x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x))) ≤
      (32 / 3 * (n : ℝ) * Lam + 8 * (M ^ 2 / lam) * L₂ ^ 2 + 2) * V_max + 2 := by
  intro G₀ φ w
  set S₁ := TauCeti.convexSection Ω u 0 0 1
  have hS₁o : IsOpen S₁ := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hG₀o : IsOpen G₀ := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hG₀_S₁ : G₀ ⊆ S₁ := fun p hp ↦ by
    rw [TauCeti.mem_convexSection_iff] at hp ⊢
    refine ⟨hp.1, ?_⟩
    simp only [sub_zero, LinearMap.zero_apply, add_zero] at hp ⊢
    exact hp.2.trans (by norm_num)
  have hG₀_Ω : G₀ ⊆ Ω := TauCeti.convexSection_subset
  have hG₀b : Bornology.IsBounded G₀ := isBounded_ball.subset (hG₀_S₁.trans hball₂)
  have hvol_G₀_fin : volume G₀ ≠ ∞ := hG₀b.measure_lt_top.ne
  have hu_nn : ∀ p ∈ Ω, 0 ≤ u p := fun p hp ↦ by
    simpa [hu0, hgrad0] using convexOn_tangent_plane_le hΩ hu_cd hu_conv h0Ω hp
  let τ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (3 / 4 - u x) 0
  let η : EuclideanSpace ℝ (Fin n) → ℝ := G₀.indicator fun x ↦ τ x ^ 2
  have hu0_eq : u 0 = 0 := hu0
  have hcutoff2 : ContDiff ℝ 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ G₀ ∧
      ∀ x ∈ G₀, ∇ η x = -((2 : ℝ) * τ x ^ 1) • ∇ u x := by
    have h0 := section_cutoff_props hΩ (hu_cd.of_le (by norm_num)) 0 0
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) hG₀b hScl78 (k := 2) (by norm_num)
    simpa [G₀, η, τ, hu0_eq, show (⇑(0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) = fun _ ↦ 0 from rfl]
      using h0
  obtain ⟨hη_cd, _, _, hη_grad⟩ := hcutoff2
  have hcutoff4 : ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ G₀ ∧
      ∀ x ∈ G₀, ∇ φ x = -((4 : ℝ) * τ x ^ 3) • ∇ u x := by
    have h0 := section_cutoff_props hΩ (hu_cd.of_le (by norm_num)) 0 0
      (by norm_num : (3 / 4 : ℝ) < 7 / 8) hG₀b hScl78 (k := 4) (by norm_num)
    simpa [G₀, φ, τ, hu0_eq, show (⇑(0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) = fun _ ↦ 0 from rfl]
      using h0
  obtain ⟨hφ_cd, hφ_cs, hφ_sub, hφ_grad⟩ := hcutoff4
  obtain ⟨hint_Qη, hQη_bound⟩ := integral_section_cutoff_energy_le hlam hΩ h0Ω hu_cd hu_conv
    hu0 hgrad0 hdet hG₀b hScl78
  obtain ⟨hint_φ_tr, htr_bound⟩ := integral_section_cutoff_trace_le hΩ h0Ω hu_cd hu_conv
    hu0 hgrad0 hG₀b hScl78 hgrad_S₃₄
  have hH_pd : ∀ x ∈ G₀, (mongeAmpereHessian u x).PosDef := fun x hx ↦
    (mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd
      (hG₀_Ω hx)).posDef_iff_det_ne_zero.mpr
      (by rw [det_mongeAmpereHessian]; exact (hlam.trans_le (hdet x (hG₀_Ω hx)).1).ne')
  have hU_pd : ∀ x ∈ G₀, (mongeAmpereCofactor u x).PosDef := fun x hx ↦
    mongeAmpereCofactor_posDef (hH_pd x hx)
  obtain ⟨hw_cd, hw_grad, hw_tr⟩ :=
    mongeAmpere_log_trace_identity hG₀o (hv_cd.mono hG₀_S₁) (fun x hx ↦ hv_nn x (hG₀_S₁ hx)) hε
  let Qw : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    WithLp.ofLp (∇ w x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x))
  let Qη : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    WithLp.ofLp (∇ η x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ η x))
  have hgrad_w_cont : ContinuousOn (∇ w) G₀ := fun x hx ↦
    ((hw_cd.contDiffAt (hG₀o.mem_nhds hx)).gradient_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hφ_nn : ∀ x ∈ G₀, 0 ≤ φ x := fun x hx ↦ by
    rw [show φ x = τ x ^ 4 from Set.indicator_of_mem hx _]; positivity
  have hφ_le1 : ∀ x ∈ G₀, φ x ≤ 1 := fun x hx ↦ by
    rw [show φ x = τ x ^ 4 from Set.indicator_of_mem hx _]
    exact pow_le_one₀ (le_max_right _ _)
      (max_le ((sub_le_self _ (hu_nn x (hG₀_Ω hx))).trans (by norm_num)) (by norm_num))
  have hφ_eq_ηsq : ∀ x ∈ G₀, φ x = η x ^ 2 := fun x hx ↦ by
    rw [show φ x = τ x ^ 4 from Set.indicator_of_mem hx _,
      show η x = τ x ^ 2 from Set.indicator_of_mem hx _]; ring
  have hint_φ_Qw : IntegrableOn (fun x ↦ φ x * Qw x) G₀ :=
    integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hφ_cs.isCompact hφ_sub
      (hφ_cd.continuous.continuousOn.mul
        (continuousOn_cofactor_bilin hΩ hG₀_Ω hu_cd hgrad_w_cont hgrad_w_cont))
      fun x _ hx ↦ by
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, zero_mul]
  refine ⟨hint_φ_Qw, ?_⟩
  have hint_cross : IntegrableOn (fun x ↦ WithLp.ofLp (∇ φ x) ⬝ᵥ
      (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x))) G₀ :=
    integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hφ_cs.isCompact hφ_sub
      (continuousOn_cofactor_bilin hΩ hG₀_Ω hu_cd
        (hφ_cd.gradient_right (m := 0) (by norm_num)).continuous.continuousOn hgrad_w_cont)
      fun x _ hx ↦ by rw [gradient_eq_zero_of_notMem_tsupport_sub hx]; simp
  have hint_φ_U_Dw : IntegrableOn (fun x ↦
      φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) G₀ := by
    have hw_h_cont : ∀ i j : Fin n, ContinuousOn (fun x ↦ mongeAmpereHessian w x i j) G₀ :=
      fun i j ↦ by
        have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) G₀ := fun x hx ↦
          (((hw_cd.contDiffAt (hG₀o.mem_nhds hx)).fderiv_right (m := 1)
            (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
        simpa [mongeAmpereHessian_apply] using
          (h2.clm_apply (continuousOn_const (c := EuclideanSpace.single i 1))).clm_apply
            (continuousOn_const (c := EuclideanSpace.single j 1))
    refine integrableOn_of_continuousOn_zero_outside_compact_sub hG₀o hφ_cs.isCompact hφ_sub
      (hφ_cd.continuous.continuousOn.mul ?_)
      fun x _ hx ↦ by
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, zero_mul]
    have hrew : (fun x ↦ (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u x i j * mongeAmpereHessian w x j i := by
      funext x; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hrew]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (continuousOn_mongeAmpereCofactor_entry hΩ hG₀_Ω hu_cd i j).mul (hw_h_cont j i)
  have hint_f_G₀ : IntegrableOn f G₀ := by
    have hS₁_fin : volume S₁ < ∞ := (isBounded_ball.subset hball₂).measure_lt_top
    have : IsFiniteMeasure (volume.restrict S₁) := ⟨by simpa using hS₁_fin⟩
    exact IntegrableOn.mono_set (hf.integrable (by exact_mod_cast hn)) hG₀_S₁
  have hint_rhs : IntegrableOn (fun x ↦ φ x * (f x / (v x + ε))) G₀ := by
    refine Integrable.mono' (hint_f_G₀.abs.const_mul ε⁻¹) ?_ ?_
    · have hinv_cont : ContinuousOn (fun x ↦ (v x + ε)⁻¹) G₀ :=
        ((hv_cd.continuousOn.mono hG₀_S₁).add continuousOn_const).inv₀ fun x hx ↦
          (add_pos_of_nonneg_of_pos (hv_nn x (hG₀_S₁ hx)) hε).ne'
      have hrew : (fun x ↦ φ x * (f x / (v x + ε))) = fun x ↦ φ x * (f x * (v x + ε)⁻¹) := by
        funext x; rw [div_eq_mul_inv]
      rw [hrew]
      exact (hφ_cd.continuous.continuousOn.aestronglyMeasurable hG₀o.measurableSet).mul
        (hint_f_G₀.aestronglyMeasurable.mul (hinv_cont.aestronglyMeasurable hG₀o.measurableSet))
    · refine (ae_restrict_mem hG₀o.measurableSet).mono fun x hx ↦ ?_
      have hpos : 0 < v x + ε := add_pos_of_nonneg_of_pos (hv_nn x (hG₀_S₁ hx)) hε
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (hφ_nn x hx), abs_of_pos hpos,
        div_eq_inv_mul]
      calc φ x * ((v x + ε)⁻¹ * |f x|)
          ≤ 1 * (ε⁻¹ * |f x|) := mul_le_mul (hφ_le1 x hx)
            (mul_le_mul_of_nonneg_right
              (inv_anti₀ hε (le_add_of_nonneg_left (hv_nn x (hG₀_S₁ hx)))) (abs_nonneg _))
            (by positivity) zero_le_one
        _ = ε⁻¹ * |f x| := one_mul _
  have hpt_ident : ∀ x ∈ G₀,
      φ x * Qw x =
        -(φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) +
          φ x * (f x / (v x + ε)) + (-(φ x * ⟪b x, ∇ w x⟫_ℝ)) := fun x hx ↦ by
    have hv_at : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (hS₁o.mem_nhds (hG₀_S₁ hx))
    have h1 := heq x (hG₀_S₁ hx)
    rw [linearizedMongeAmpereDriftOp_eq_trace_add_inner u b hv_at] at h1
    have h2 := hw_tr x hx
    have h3 : ⟪b x, ∇ w x⟫_ℝ = (v x + ε)⁻¹ * ⟪b x, ∇ v x⟫_ℝ := by
      rw [hw_grad x hx, inner_smul_right]
    have htr_v : (mongeAmpereCofactor u x * mongeAmpereHessian v x).trace =
        f x - ⟪b x, ∇ v x⟫_ℝ := by linarith only [h1]
    rw [htr_v, mul_sub, ← h3, ← div_eq_inv_mul] at h2
    dsimp only [Qw] at h2 ⊢
    rw [h2]; ring
  have hint_drift : IntegrableOn (fun x ↦ -(φ x * ⟪b x, ∇ w x⟫_ℝ)) G₀ := by
    have hrew : EqOn (fun x ↦ -(φ x * ⟪b x, ∇ w x⟫_ℝ))
        (fun x ↦ φ x * Qw x + φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace -
          φ x * (f x / (v x + ε))) G₀ := fun x hx ↦ by linear_combination -(hpt_ident x hx)
    exact ((hint_φ_Qw.add hint_φ_U_Dw).sub hint_rhs).congr_fun
      (fun x hx ↦ (hrew hx).symm) hG₀o.measurableSet
  -- Piece 1: Piola IBP + PSD Cauchy–Schwarz absorption.
  have hI1 : ∫ x in G₀, -(φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) ≤
      4 * (∫ x in G₀, Qη x) + (1 / 4 : ℝ) * (∫ x in G₀, φ x * Qw x) := by
    have hibp_w := integral_mul_trace_mongeAmpereCofactor_eq_neg_integral_inner hΩ hG₀o hG₀_Ω
      hu_cd hw_cd hφ_cd hφ_cs hφ_sub
    rw [integral_neg, hibp_w, neg_neg]
    have hpt : ∀ x ∈ G₀,
        WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) ≤
          4 * Qη x + (1 / 4 : ℝ) * (φ x * Qw x) := fun x hx ↦ by
      have hgrad_rel : ∇ φ x = (2 * η x) • ∇ η x := by
        rw [hφ_grad x hx, hη_grad x hx, show η x = τ x ^ 2 from Set.indicator_of_mem hx _]
        simp only [pow_one, smul_smul, τ]
        congr 1; ring
      have habs := two_dotProduct_mulVec_le_of_posSemidef (hU_pd x hx).posSemidef
        (t := 4) (by norm_num) (WithLp.ofLp (∇ η x)) (η x • WithLp.ofLp (∇ w x))
      rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at habs
      have hL : WithLp.ofLp (∇ φ x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x)) =
          2 * (WithLp.ofLp (∇ η x) ⬝ᵥ
            (mongeAmpereCofactor u x *ᵥ (η x • WithLp.ofLp (∇ w x)))) := by
        rw [hgrad_rel, WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]; ring
      have hR : (η x • WithLp.ofLp (∇ w x)) ⬝ᵥ
          (mongeAmpereCofactor u x *ᵥ (η x • WithLp.ofLp (∇ w x))) = φ x * Qw x := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hφ_eq_ηsq x hx]
        dsimp only [Qw]; ring
      rw [hL, ← hR]; exact habs
    have hmaj : IntegrableOn (fun x ↦ 4 * Qη x + (1 / 4 : ℝ) * (φ x * Qw x)) G₀ :=
      (hint_Qη.const_mul 4).add (hint_φ_Qw.const_mul (1 / 4 : ℝ))
    have h1 := setIntegral_mono_on hint_cross hmaj hG₀o.measurableSet hpt
    rwa [integral_add (hint_Qη.const_mul 4) (hint_φ_Qw.const_mul (1 / 4 : ℝ)),
      integral_const_mul, integral_const_mul] at h1
  -- Piece 2: RHS bound via `y ≤ 1 + y ^ n`.
  have hI2 : ∫ x in G₀, φ x * (f x / (v x + ε)) ≤ volume.real G₀ + 1 := by
    have hf_pow_int : IntegrableOn (fun x ↦ (|f x| / ε) ^ n) G₀ := by
      have h1 : ∫⁻ x in G₀, ‖(|f x| / ε) ^ n‖ₑ < ∞ := by
        calc ∫⁻ x in G₀, ‖(|f x| / ε) ^ n‖ₑ
            = ∫⁻ x in G₀, ENNReal.ofReal ((ε ^ n)⁻¹) * ‖f x‖ₑ ^ n := by
              refine setLIntegral_congr_fun hG₀o.measurableSet fun x _ ↦ ?_
              rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal_abs,
                ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
                div_pow, div_eq_inv_mul]
          _ = ENNReal.ofReal ((ε ^ n)⁻¹) * ∫⁻ x in G₀, ‖f x‖ₑ ^ n :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((ε ^ n)⁻¹) * ∫⁻ x in S₁, ‖f x‖ₑ ^ n := by gcongr
          _ = ENNReal.ofReal ((ε ^ n)⁻¹) * eLpNorm f n (volume.restrict S₁) ^ n := by
              rw [lintegral_enorm_pow_eq_eLpNorm_pow hn.ne' hf.aestronglyMeasurable]
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.pow_lt_top hf.eLpNorm_lt_top)
      have haesm : AEStronglyMeasurable (fun x ↦ (|f x| / ε) ^ n) (volume.restrict G₀) := by
        have hrew : (fun x ↦ (|f x| / ε) ^ n) = fun x ↦ (ε⁻¹ * ‖f x‖) ^ n := by
          funext x; rw [div_eq_inv_mul, Real.norm_eq_abs]
        rw [hrew]
        exact (hint_f_G₀.aestronglyMeasurable.norm.const_mul ε⁻¹).pow n
      exact ⟨haesm, h1⟩
    have hpt : ∀ x ∈ G₀, φ x * (f x / (v x + ε)) ≤ 1 + (|f x| / ε) ^ n := fun x hx ↦ by
      have hpos : 0 < v x + ε := add_pos_of_nonneg_of_pos (hv_nn x (hG₀_S₁ hx)) hε
      have hle1 : φ x * (f x / (v x + ε)) ≤ |f x| / ε := by
        calc φ x * (f x / (v x + ε))
            ≤ φ x * (|f x| / (v x + ε)) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_abs_self _) hpos.le) (hφ_nn x hx)
          _ ≤ 1 * (|f x| / ε) := mul_le_mul (hφ_le1 x hx)
              (div_le_div_of_nonneg_left (abs_nonneg _) hε
                (le_add_of_nonneg_left (hv_nn x (hG₀_S₁ hx)))) (by positivity) zero_le_one
          _ = |f x| / ε := one_mul _
      have hle2 : |f x| / ε ≤ 1 + (|f x| / ε) ^ n := by
        rcases le_total (|f x| / ε) 1 with h1 | h1
        · exact le_add_of_le_of_nonneg h1 (pow_nonneg (div_nonneg (abs_nonneg (f x)) hε.le) n)
        · exact le_add_of_nonneg_of_le zero_le_one (le_self_pow₀ h1 hn.ne')
      exact hle1.trans hle2
    have hmaj2 : IntegrableOn (fun x ↦ (1 : ℝ) + (|f x| / ε) ^ n) G₀ :=
      (integrableOn_const (hs := hvol_G₀_fin)).add hf_pow_int
    have h1 := setIntegral_mono_on hint_rhs hmaj2 hG₀o.measurableSet hpt
    rw [integral_add (integrableOn_const (hs := hvol_G₀_fin)) hf_pow_int,
      setIntegral_const, smul_eq_mul, mul_one] at h1
    have hpow_le : ∫ x in G₀, (|f x| / ε) ^ n ≤ 1 := by
      have hle_enn : ENNReal.ofReal (∫ x in G₀, (|f x| / ε) ^ n) ≤ ENNReal.ofReal 1 := by
        rw [ofReal_integral_eq_lintegral_ofReal hf_pow_int (ae_of_all _ fun _ ↦ by positivity)]
        calc ∫⁻ x in G₀, ENNReal.ofReal ((|f x| / ε) ^ n)
            = ENNReal.ofReal ((ε ^ n)⁻¹) * ∫⁻ x in G₀, ‖f x‖ₑ ^ n := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_congr_fun hG₀o.measurableSet fun x _ ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
                ← ENNReal.ofReal_mul (by positivity), div_pow, div_eq_inv_mul]
          _ ≤ ENNReal.ofReal ((ε ^ n)⁻¹) * ∫⁻ x in S₁, ‖f x‖ₑ ^ n := by gcongr
          _ = ENNReal.ofReal ((ε ^ n)⁻¹) * eLpNorm f n (volume.restrict S₁) ^ n := by
              rw [lintegral_enorm_pow_eq_eLpNorm_pow hn.ne' hf.aestronglyMeasurable]
          _ = ENNReal.ofReal ((ε ^ n)⁻¹ * (eLpNorm f n (volume.restrict S₁)).toReal ^ n) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
          _ ≤ ENNReal.ofReal 1 := by
              refine ENNReal.ofReal_le_ofReal ?_
              calc (ε ^ n)⁻¹ * (eLpNorm f n (volume.restrict S₁)).toReal ^ n
                  ≤ (ε ^ n)⁻¹ * ε ^ n := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ ENNReal.toReal_nonneg hN n) (by positivity)
                _ = 1 := inv_mul_cancel₀ (pow_pos hε n).ne'
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_enn
    exact h1.trans (add_le_add le_rfl hpow_le)
  -- Piece 3: Drift absorption via `det_mul_norm_sq_le_trace_mul_adjugate`.
  have hI3 : ∫ x in G₀, -(φ x * ⟪b x, ∇ w x⟫_ℝ) ≤
      (1 / 4 : ℝ) * (∫ x in G₀, φ x * Qw x) +
        (M ^ 2 / lam) * (∫ x in G₀, φ x * (mongeAmpereHessian u x).trace) := by
    have hpt : ∀ x ∈ G₀, -(φ x * ⟪b x, ∇ w x⟫_ℝ) ≤
        (1 / 4 : ℝ) * (φ x * Qw x) + (M ^ 2 / lam) * (φ x * (mongeAmpereHessian u x).trace) :=
      fun x hx ↦ by
        have hQw_nn : 0 ≤ Qw x := by
          simpa [Qw, star_trivial] using (hU_pd x hx).posSemidef.dotProduct_mulVec_nonneg
            (WithLp.ofLp (∇ w x))
        have htr_nn : 0 ≤ (mongeAmpereHessian u x).trace := (hH_pd x hx).posSemidef.trace_nonneg
        have hdet_ineq := det_mul_norm_sq_le_trace_mul_adjugate (hH_pd x hx) (∇ w x)
        rw [det_mongeAmpereHessian, ← mongeAmpereCofactor_def] at hdet_ineq
        have hlam_ineq : lam * ‖∇ w x‖ ^ 2 ≤ (mongeAmpereHessian u x).trace * Qw x :=
          (mul_le_mul_of_nonneg_right (hdet x (hG₀_Ω hx)).1 (sq_nonneg _)).trans hdet_ineq
        have hMA_le : M * ‖∇ w x‖ ≤
            (1 / 4 : ℝ) * Qw x + (M ^ 2 / lam) * (mongeAmpereHessian u x).trace := by
          set T := (mongeAmpereHessian u x).trace
          set Q := Qw x
          set A := M * ‖∇ w x‖
          set R := (1 / 4 : ℝ) * Q + (M ^ 2 / lam) * T
          have hA_nn : 0 ≤ A := mul_nonneg hM (norm_nonneg _)
          have hR_nn : 0 ≤ R := by positivity
          have h1 : A ^ 2 ≤ (M ^ 2 / lam) * (T * Q) := by
            have hAsq : A ^ 2 = M ^ 2 * ‖∇ w x‖ ^ 2 := by simp only [A]; ring
            rw [hAsq, div_mul_eq_mul_div, le_div_iff₀ hlam]
            have hmul := mul_le_mul_of_nonneg_left hlam_ineq (sq_nonneg M)
            linarith only [hmul]
          have hsq : A ^ 2 ≤ R ^ 2 := by
            have hdiff : R ^ 2 - (M ^ 2 / lam) * (T * Q) =
                ((1 / 4 : ℝ) * Q - (M ^ 2 / lam) * T) ^ 2 := by simp only [R]; ring
            exact h1.trans (sub_nonneg.mp (hdiff ▸ sq_nonneg _))
          exact le_of_sq_le_sq hsq hR_nn
        have hinner : -⟪b x, ∇ w x⟫_ℝ ≤ M * ‖∇ w x‖ :=
          (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hb x (hG₀_S₁ hx)) (norm_nonneg _)))
        calc -(φ x * ⟪b x, ∇ w x⟫_ℝ) = φ x * (-⟪b x, ∇ w x⟫_ℝ) := by ring
          _ ≤ φ x * ((1 / 4 : ℝ) * Qw x + (M ^ 2 / lam) * (mongeAmpereHessian u x).trace) :=
              mul_le_mul_of_nonneg_left (hinner.trans hMA_le) (hφ_nn x hx)
          _ = (1 / 4 : ℝ) * (φ x * Qw x) +
                (M ^ 2 / lam) * (φ x * (mongeAmpereHessian u x).trace) := by ring
    have hmaj3 : IntegrableOn (fun x ↦
        (1 / 4 : ℝ) * (φ x * Qw x) + (M ^ 2 / lam) * (φ x * (mongeAmpereHessian u x).trace)) G₀ :=
      (hint_φ_Qw.const_mul (1 / 4 : ℝ)).add (hint_φ_tr.const_mul (M ^ 2 / lam))
    have h1 := setIntegral_mono_on hint_drift hmaj3 hG₀o.measurableSet hpt
    rwa [integral_add (hint_φ_Qw.const_mul (1 / 4 : ℝ)) (hint_φ_tr.const_mul (M ^ 2 / lam)),
      integral_const_mul, integral_const_mul] at h1
  have hsum : ∫ x in G₀, φ x * Qw x =
      (∫ x in G₀, -(φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace)) +
        (∫ x in G₀, φ x * (f x / (v x + ε))) + ∫ x in G₀, -(φ x * ⟪b x, ∇ w x⟫_ℝ) := by
    have hint_neg_UDw : IntegrableOn (fun x ↦
        -(φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace)) G₀ :=
      hint_φ_U_Dw.neg
    have hint12 : IntegrableOn (fun x ↦
        -(φ x * (mongeAmpereCofactor u x * mongeAmpereHessian w x).trace) +
          φ x * (f x / (v x + ε))) G₀ := hint_neg_UDw.add hint_rhs
    rw [setIntegral_congr_fun hG₀o.measurableSet hpt_ident,
      integral_add hint12 hint_drift, integral_add hint_neg_UDw hint_rhs]
  have hLam : 0 ≤ Lam := hlam.le.trans (hdet 0 h0Ω).1 |>.trans (hdet 0 h0Ω).2
  have hQη_V : ∫ x in G₀, Qη x ≤ (4 / 3 : ℝ) * (n : ℝ) * Lam * V_max :=
    hQη_bound.trans (mul_le_mul_of_nonneg_left hvol_G₀_le (by positivity))
  have htr_V : ∫ x in G₀, φ x * (mongeAmpereHessian u x).trace ≤ 4 * L₂ ^ 2 * V_max :=
    htr_bound.trans (mul_le_mul_of_nonneg_left hvol_G₀_le (by positivity))
  have htr_M : (M ^ 2 / lam) * ∫ x in G₀, φ x * (mongeAmpereHessian u x).trace ≤
      (M ^ 2 / lam) * (4 * L₂ ^ 2 * V_max) :=
    mul_le_mul_of_nonneg_left htr_V (by positivity)
  have hK_alg :
      2 * (4 * ((4 / 3 : ℝ) * (n : ℝ) * Lam * V_max) + (V_max + 1) +
        (M ^ 2 / lam) * (4 * L₂ ^ 2 * V_max)) =
      (32 / 3 * (n : ℝ) * Lam + 8 * (M ^ 2 / lam) * L₂ ^ 2 + 2) * V_max + 2 := by ring
  have hhalf : (1 / 2 : ℝ) * (∫ x in G₀, φ x * Qw x) ≤
      4 * ((4 / 3 : ℝ) * (n : ℝ) * Lam * V_max) + (V_max + 1) +
        (M ^ 2 / lam) * (4 * L₂ ^ 2 * V_max) := by
    have hstep : ∫ x in G₀, φ x * Qw x ≤
        (4 * (∫ x in G₀, Qη x) + (1 / 4 : ℝ) * (∫ x in G₀, φ x * Qw x)) +
        (volume.real G₀ + 1) +
        ((1 / 4 : ℝ) * (∫ x in G₀, φ x * Qw x) +
          (M ^ 2 / lam) * (∫ x in G₀, φ x * (mongeAmpereHessian u x).trace)) :=
      hsum.le.trans (add_le_add (add_le_add hI1 hI2) hI3)
    have hstep2 : ∫ x in G₀, φ x * Qw x ≤
        (4 * ((4 / 3 : ℝ) * (n : ℝ) * Lam * V_max) + (1 / 4 : ℝ) * (∫ x in G₀, φ x * Qw x)) +
        (V_max + 1) +
        ((1 / 4 : ℝ) * (∫ x in G₀, φ x * Qw x) + (M ^ 2 / lam) * (4 * L₂ ^ 2 * V_max)) :=
      hstep.trans (add_le_add
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQη_V (by norm_num)) le_rfl)
          (add_le_add hvol_G₀_le le_rfl))
        (add_le_add le_rfl htr_M))
    have hsub := sub_le_sub_right hstep2 ((1 / 2 : ℝ) * (∫ x in G₀, φ x * Qw x))
    convert hsub using 1 <;> ring
  have hmul2 := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, hK_alg] at hmul2
  exact hmul2

/-- Uniform `L¹(S_{1/2})` gradient estimate for `log (v + ε)` independent of `ε > 0`. -/
private lemma log_caccioppoli_grad_l1_bound {n : ℕ} (hn : 0 < n)
    {ρ₁ ρ₂ lam Lam M : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ C_grad : ℝ, 0 < C_grad ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ε : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ TauCeti.convexSection Ω u 0 0 1 →
        TauCeti.convexSection Ω u 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ →
        closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, ‖b p‖ ≤ M) →
        MemLp f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1)) →
        ContDiffOn ℝ 2 v (TauCeti.convexSection Ω u 0 0 1) →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, 0 ≤ v p) →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v p = f p) →
        0 < ε →
        (eLpNorm f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1))).toReal ≤ ε →
        ∫⁻ z in TauCeti.convexSection Ω u 0 0 (1 / 2),
          ENNReal.ofReal ‖∇ (fun x ↦ Real.log (v x + ε)) z‖ ≤ ENNReal.ofReal C_grad := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  obtain ⟨_, L₂, _, _, hgrad34⟩ := exists_ball_subset_and_norm_gradient_le_convexSection hn
    hρ₁ hlam hlamLam (t₁ := 3 / 4) (t₂ := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set V_max : ℝ := ρ₂ ^ n * ω
  have hV_max : 0 < V_max := by positivity
  set C_tr : ℝ := 4 * L₂ ^ 2 * V_max
  set C_E : ℝ := (32 / 3 * (n : ℝ) * Lam + 8 * (M ^ 2 / lam) * L₂ ^ 2 + 2) * V_max + 2
  set C_grad : ℝ := 128 * (C_tr / lam + C_E)
  refine ⟨C_grad, by positivity, fun {Ω u v f b ε} hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet
      hball₁ hball₂ hScl78 hb hf hv_cd hv_nn heq hε hN ↦ ?_⟩
  set S₁ := TauCeti.convexSection Ω u 0 0 1
  set G₀ := TauCeti.convexSection Ω u 0 0 (7 / 8)
  set S₁₂ := TauCeti.convexSection Ω u 0 0 (1 / 2)
  have hG₀o : IsOpen G₀ := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hS₁₂o : IsOpen S₁₂ :=
    TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hG₀_S₁ : G₀ ⊆ S₁ := fun p hp ↦ by
    rw [TauCeti.mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have hS₁₂_G₀ : S₁₂ ⊆ G₀ := fun p hp ↦ by
    rw [TauCeti.mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have hG₀_Ω : G₀ ⊆ Ω := TauCeti.convexSection_subset
  have hG₀b : Bornology.IsBounded G₀ := isBounded_ball.subset (hG₀_S₁.trans hball₂)
  have hvol_G₀_le : volume.real G₀ ≤ V_max := by
    have h1 := measureReal_mono (hG₀_S₁.trans hball₂) (measure_ball_lt_top (μ := volume)).ne
    have h2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂) = V_max := by
      rw [Measure.real, Measure.addHaar_ball_of_pos volume 0 hρ₂, finrank_euclideanSpace,
        Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ₂.le n)]
      rfl
    rwa [h2] at h1
  have hgrad_S₃₄ : ∀ p ∈ TauCeti.convexSection Ω u 0 0 (3 / 4), ‖∇ u p‖ ≤ L₂ :=
    (hgrad34 hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hScl78).2
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := G₀.indicator fun x ↦ (max (3 / 4 - u x) 0) ^ 4
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log (v x + ε)
  let Qw : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    WithLp.ofLp (∇ w x) ⬝ᵥ (mongeAmpereCofactor u x *ᵥ WithLp.ofLp (∇ w x))
  obtain ⟨hint_φ_tr, htr_bound⟩ := integral_section_cutoff_trace_le hΩ h0Ω hu_cd hu_conv
    hu0 hgrad0 hG₀b hScl78 hgrad_S₃₄
  obtain ⟨hint_φ_Qw, hQ_energy⟩ := log_caccioppoli_energy_le hn hlam hM hε hΩ h0Ω hu_cd
    hu_conv hu0 hgrad0 hdet hball₂ hScl78 hvol_G₀_le hgrad_S₃₄ hb hf hv_cd hv_nn heq hN
  have htr_V : ∫ x in G₀, φ x * (mongeAmpereHessian u x).trace ≤ C_tr :=
    htr_bound.trans (mul_le_mul_of_nonneg_left hvol_G₀_le (by positivity))
  have hH_pd : ∀ x ∈ G₀, (mongeAmpereHessian u x).PosDef := fun x hx ↦
    (mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd
      (hG₀_Ω hx)).posDef_iff_det_ne_zero.mpr
      (by rw [det_mongeAmpereHessian]; exact (hlam.trans_le (hdet x (hG₀_Ω hx)).1).ne')
  have hU_pd : ∀ x ∈ G₀, (mongeAmpereCofactor u x).PosDef := fun x hx ↦
    mongeAmpereCofactor_posDef (hH_pd x hx)
  obtain ⟨hw_cd, _, _⟩ := mongeAmpere_log_trace_identity (u := u) hG₀o (hv_cd.mono hG₀_S₁)
    (fun x hx ↦ hv_nn x (hG₀_S₁ hx)) hε
  have hgrad_w_cont : ContinuousOn (∇ w) G₀ := fun x hx ↦
    ((hw_cd.contDiffAt (hG₀o.mem_nhds hx)).gradient_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hpt_grad : ∀ z ∈ S₁₂,
      ‖∇ w z‖ ≤ 128 * (lam⁻¹ * (φ z * (mongeAmpereHessian u z).trace) + φ z * Qw z) :=
    fun z hz ↦ by
      have hzG : z ∈ G₀ := hS₁₂_G₀ hz
      have huz := TauCeti.mem_convexSection_iff.mp hz
      simp only [hu0, LinearMap.zero_apply, sub_zero, zero_add] at huz
      have hφ_ge : (1 / 256 : ℝ) ≤ φ z := by
        rw [show φ z = (max (3 / 4 - u z) 0) ^ 4 from Set.indicator_of_mem hzG _]
        have h1 : (1 / 4 : ℝ) ≤ max (3 / 4 - u z) 0 :=
          le_trans (by linarith [huz.2]) (le_max_left _ _)
        calc (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ 4 := by norm_num
          _ ≤ max (3 / 4 - u z) 0 ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      have hQw_nn : 0 ≤ Qw z := by
        simpa [Qw, star_trivial] using (hU_pd z hzG).posSemidef.dotProduct_mulVec_nonneg
          (WithLp.ofLp (∇ w z))
      have htr_nn : 0 ≤ (mongeAmpereHessian u z).trace := (hH_pd z hzG).posSemidef.trace_nonneg
      have hdet_ineq := det_mul_norm_sq_le_trace_mul_adjugate (hH_pd z hzG) (∇ w z)
      rw [det_mongeAmpereHessian, ← mongeAmpereCofactor_def] at hdet_ineq
      have hlam_ineq : lam * ‖∇ w z‖ ^ 2 ≤ (mongeAmpereHessian u z).trace * Qw z :=
        (mul_le_mul_of_nonneg_right (hdet z (hG₀_Ω hzG)).1 (sq_nonneg _)).trans hdet_ineq
      have hamgm :
          ‖∇ w z‖ ≤ (1 / 2 : ℝ) * (lam⁻¹ * (mongeAmpereHessian u z).trace + Qw z) := by
        set T := lam⁻¹ * (mongeAmpereHessian u z).trace
        set Q := Qw z
        have h1 : ‖∇ w z‖ ^ 2 ≤ T * Q := by
          simp only [T]; rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' hlam]; exact hlam_ineq
        have hT_nn : 0 ≤ T := mul_nonneg (inv_nonneg.mpr hlam.le) htr_nn
        nlinarith [sq_nonneg (T - Q), norm_nonneg (∇ w z)]
      have hnn_sum : 0 ≤ lam⁻¹ * (mongeAmpereHessian u z).trace + Qw z := by positivity
      calc ‖∇ w z‖
          ≤ (1 / 2 : ℝ) * (lam⁻¹ * (mongeAmpereHessian u z).trace + Qw z) := hamgm
        _ = 128 * ((1 / 256 : ℝ) * (lam⁻¹ * (mongeAmpereHessian u z).trace + Qw z)) := by ring
        _ ≤ 128 * (φ z * (lam⁻¹ * (mongeAmpereHessian u z).trace + Qw z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ_ge hnn_sum) (by norm_num)
        _ = 128 * (lam⁻¹ * (φ z * (mongeAmpereHessian u z).trace) + φ z * Qw z) := by ring
  have hint_maj : IntegrableOn
      (fun z ↦ 128 * (lam⁻¹ * (φ z * (mongeAmpereHessian u z).trace) + φ z * Qw z)) G₀ :=
    ((hint_φ_tr.const_mul lam⁻¹).add hint_φ_Qw).const_mul 128
  have hint_grad : IntegrableOn (fun z ↦ ‖∇ w z‖) S₁₂ := by
    refine Integrable.mono' (hint_maj.mono_set hS₁₂_G₀)
      ((hgrad_w_cont.mono hS₁₂_G₀).norm.aestronglyMeasurable hS₁₂o.measurableSet) ?_
    refine (ae_restrict_mem hS₁₂o.measurableSet).mono fun z hz ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpt_grad z hz
  rw [← ofReal_integral_eq_lintegral_ofReal hint_grad (ae_of_all _ fun _ ↦ norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ z in S₁₂, ‖∇ w z‖
      ≤ ∫ z in S₁₂, 128 * (lam⁻¹ * (φ z * (mongeAmpereHessian u z).trace) + φ z * Qw z) :=
        setIntegral_mono_on hint_grad (hint_maj.mono_set hS₁₂_G₀) hS₁₂o.measurableSet hpt_grad
    _ ≤ ∫ z in G₀, 128 * (lam⁻¹ * (φ z * (mongeAmpereHessian u z).trace) + φ z * Qw z) := by
        refine setIntegral_mono_set hint_maj ?_ hS₁₂_G₀.eventuallySubset
        refine (ae_restrict_mem hG₀o.measurableSet).mono fun z hz ↦ ?_
        have hφ_nn : 0 ≤ φ z := by
          rw [show φ z = (max (3 / 4 - u z) 0) ^ 4 from Set.indicator_of_mem hz _]; positivity
        have hQw_nn : 0 ≤ Qw z := by
          simpa [Qw, star_trivial] using (hU_pd z hz).posSemidef.dotProduct_mulVec_nonneg
            (WithLp.ofLp (∇ w z))
        have htr_nn : 0 ≤ (mongeAmpereHessian u z).trace := (hH_pd z hz).posSemidef.trace_nonneg
        positivity
    _ = 128 * (lam⁻¹ * (∫ z in G₀, φ z * (mongeAmpereHessian u z).trace) +
          (∫ z in G₀, φ z * Qw z)) := by
        rw [integral_const_mul, integral_add (hint_φ_tr.const_mul lam⁻¹) hint_φ_Qw,
          integral_const_mul]
    _ ≤ 128 * (lam⁻¹ * C_tr + C_E) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left htr_V (inv_nonneg.mpr hlam.le)) hQ_energy)
          (by norm_num)
    _ = C_grad := by simp only [C_grad, div_eq_inv_mul]

/-! ### Section 3: Half-measure-to-infimum and one-step oscillation decay -/

/-- **Half-measure to pointwise infimum bound on normalized sections.** If a nonnegative
classical solution `v ∈ C²(S₁)` of `L_{u, b} v = f` on `ball 0 ρ₁ ⊆ S₁ ⊆ ball 0 ρ₂` satisfies
`v ≥ 1` on at least half the measure of `S_{1/2}` and `‖f‖_{Lⁿ(S₁)} ≤ δ_f`, then `c₀ < v x` for
all `x ∈ S_{1/4}`, where `c₀, δ_f > 0` are universal constants. -/
theorem exists_inf_pos_of_half_measure_convexSection {n : ℕ} (hn : 0 < n)
    {ρ₁ ρ₂ lam Lam M : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ (c₀ δ_f : ℝ), 0 < c₀ ∧ 0 < δ_f ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ TauCeti.convexSection Ω u 0 0 1 →
        TauCeti.convexSection Ω u 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ →
        closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, ‖b p‖ ≤ M) →
        MemLp f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1)) →
        ContDiffOn ℝ 2 v (TauCeti.convexSection Ω u 0 0 1) →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, 0 ≤ v p) →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v p = f p) →
        volume.real (TauCeti.convexSection Ω u 0 0 (1 / 2)) / 2 ≤
          volume.real {p ∈ TauCeti.convexSection Ω u 0 0 (1 / 2) | 1 ≤ v p} →
        (eLpNorm f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1))).toReal ≤ δ_f →
        ∀ x ∈ TauCeti.convexSection Ω u 0 0 (1 / 4), c₀ < v x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hρ₁₂
  obtain ⟨μ₀, δ₀, hμ₀, hδ₀, hABP⟩ :=
    exists_abp_critical_density_convexSection hn hρ₁ hρ₁₂ hlam hlamLam hM
  obtain ⟨C_grad, hC_grad, hGrad⟩ :=
    log_caccioppoli_grad_l1_bound hn hρ₁ hρ₁₂ hlam hlamLam hM
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set V_min : ℝ := (ρ₁ / 2) ^ n * ω
  have hV_min : 0 < V_min := by positivity
  set B : ℝ := (2 : ℝ) ^ (n + 2) * ρ₂ * C_grad / (V_min * μ₀)
  have hB : 0 < B := by positivity
  set ε_star : ℝ := min (1 / 4 : ℝ) (1 / (2 * Real.exp (B + 1)))
  have hε_star : 0 < ε_star := lt_min (by norm_num) (by positivity)
  set c₀ : ℝ := ε_star / 4
  set δ_f : ℝ := min ε_star (δ₀ * ε_star)
  refine ⟨c₀, δ_f, by positivity, lt_min hε_star (by positivity),
    fun {Ω u v f b} hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hball₂ hScl78 hb hf
      hv_cd hv_nn heq hhalf hN x hx ↦ ?_⟩
  set S₁ := TauCeti.convexSection Ω u 0 0 1
  set K := TauCeti.convexSection Ω u 0 0 (1 / 2)
  have hKo : IsOpen K := TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
  have hKc : Convex ℝ K := TauCeti.convex_convexSection hu_conv
  have hK_S₁ : K ⊆ S₁ := fun p hp ↦ by
    rw [TauCeti.mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have hScl34 : closure (TauCeti.convexSection Ω u 0 0 (3 / 4)) ⊆ Ω :=
    (closure_mono fun p hp ↦ by
      rw [TauCeti.mem_convexSection_iff] at hp ⊢
      exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩).trans hScl78
  have hK_fin : volume K ≠ ∞ :=
    (isBounded_ball.subset (hK_S₁.trans hball₂)).measure_lt_top.ne
  have hball_K : ball (0 : EuclideanSpace ℝ (Fin n)) (ρ₁ / 2) ⊆ K := fun z hz ↦ by
    have h2z : (2 : ℝ) • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have h2zS₁ := TauCeti.mem_convexSection_iff.mp (hball₁ h2z)
    simp only [hu0, LinearMap.zero_apply, sub_zero, zero_add] at h2zS₁
    have hmid : z = (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) +
        (1 / 2 : ℝ) • ((2 : ℝ) • z) := by module
    have hzΩ : z ∈ Ω :=
      hmid ▸ hu_conv.1 h0Ω h2zS₁.1 (by norm_num) (by norm_num) (by norm_num)
    have huz := hu_conv.2 h0Ω h2zS₁.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid, hu0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at huz
    exact TauCeti.mem_convexSection_iff.mpr ⟨hzΩ, by simp [hu0]; linarith⟩
  have hV_min_le : V_min ≤ volume.real K := by
    have h1 := measureReal_mono hball_K hK_fin
    have h2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (ρ₁ / 2)) = V_min := by
      rw [Measure.real, Measure.addHaar_ball_of_pos volume 0 (half_pos hρ₁),
        finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      rfl
    rwa [h2] at h1
  have hK_pos : 0 < volume.real K := hV_min.trans_le hV_min_le
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Real.log (v z + ε_star)
  have hw_cd1 : ContDiffOn ℝ 1 w K := fun z hz ↦
    ((((hv_cd.mono hK_S₁).contDiffAt (hKo.mem_nhds hz)).add contDiffAt_const).log
      (add_pos_of_nonneg_of_pos (hv_nn z (hK_S₁ hz)) hε_star).ne').of_le (by norm_num)
      |>.contDiffWithinAt
  have hdiam_K : ∀ p ∈ K, ∀ q ∈ K, ‖q - p‖ ≤ 2 * ρ₂ := fun p hp q hq ↦ by
    have hp' : ‖p‖ < ρ₂ := by simpa [mem_ball_zero_iff] using hball₂ (hK_S₁ hp)
    have hq' : ‖q‖ < ρ₂ := by simpa [mem_ball_zero_iff] using hball₂ (hK_S₁ hq)
    exact (norm_sub_le q p).trans (by linarith)
  have hpoinc := lintegral_abs_sub_le_of_convex hKo hKc (by positivity) hdiam_K hw_cd1
  have hgrad_bd := hGrad hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hball₂ hScl78 hb hf
    hv_cd hv_nn heq hε_star (hN.trans (min_le_left _ _))
  set A : Set (EuclideanSpace ℝ (Fin n)) := {p ∈ K | v p < ε_star}
  set E : Set (EuclideanSpace ℝ (Fin n)) := {p ∈ K | 1 ≤ v p}
  have hA_sub : A ⊆ K := sep_subset K _
  have hE_sub : E ⊆ K := sep_subset K _
  have hA_m : MeasurableSet A :=
    (((hv_cd.mono hK_S₁).continuousOn).isOpen_inter_preimage hKo isOpen_Iio).measurableSet
  have hE_m : MeasurableSet E := by
    have heq : E = K \ (K ∩ v ⁻¹' Iio 1) := by ext p; simp [E]
    rw [heq]
    exact hKo.measurableSet.diff
      (((hv_cd.mono hK_S₁).continuousOn).isOpen_inter_preimage hKo isOpen_Iio).measurableSet
  have hlog_ge : B + 1 ≤ Real.log ((1 + ε_star) / (2 * ε_star)) := by
    have hε_le : ε_star ≤ 1 / (2 * Real.exp (B + 1)) := min_le_right _ _
    have hexp_le : Real.exp (B + 1) ≤ (1 + ε_star) / (2 * ε_star) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * Real.exp (B + 1) * ε_star ≤ 1 := by
        calc 2 * Real.exp (B + 1) * ε_star
            ≤ 2 * Real.exp (B + 1) * (1 / (2 * Real.exp (B + 1))) :=
              mul_le_mul_of_nonneg_left hε_le (by positivity)
          _ = 1 := by field_simp [(Real.exp_pos _).ne']
      linarith
    calc B + 1 = Real.log (Real.exp (B + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log ((1 + ε_star) / (2 * ε_star)) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hmarkov_enn : ENNReal.ofReal (B + 1) * volume A * volume E ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * (2 * ρ₂) * C_grad) * volume K := by
    calc ENNReal.ofReal (B + 1) * volume A * volume E
        = ∫⁻ _x in A, ∫⁻ _y in E, ENNReal.ofReal (B + 1) := by
          rw [setLIntegral_const, setLIntegral_const, mul_right_comm]
      _ ≤ ∫⁻ x in A, ∫⁻ y in E, ENNReal.ofReal |w y - w x| := by
          refine setLIntegral_mono' hA_m fun p hp ↦ setLIntegral_mono' hE_m fun q hq ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.log ((1 + ε_star) / (2 * ε_star)) ≤ w q - w p := by
            rw [Real.log_div (by positivity) (by positivity)]
            have hq_ge : Real.log (1 + ε_star) ≤ w q :=
              Real.log_le_log (by positivity) (by linarith [hq.2])
            have hp_le : w p ≤ Real.log (2 * ε_star) :=
              Real.log_le_log (add_pos_of_nonneg_of_pos (hv_nn p (hK_S₁ hp.1)) hε_star)
                (by linarith [hp.2])
            linarith
          exact hlog_ge.trans (h1.trans (le_abs_self _))
      _ ≤ ∫⁻ x in K, ∫⁻ y in K, ENNReal.ofReal |w y - w x| :=
          (lintegral_mono_set hA_sub).trans (lintegral_mono fun _ ↦ lintegral_mono_set hE_sub)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * (2 * ρ₂)) * volume K * ENNReal.ofReal C_grad :=
          hpoinc.trans (mul_le_mul_of_nonneg_left hgrad_bd zero_le)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (2 * ρ₂) * C_grad) * volume K := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hA_fin : volume A ≠ ∞ := ((measure_mono hA_sub).trans_lt hK_fin.lt_top).ne
  have hE_fin : volume E ≠ ∞ := ((measure_mono hE_sub).trans_lt hK_fin.lt_top).ne
  have hmarkov_real : (B + 1) * volume.real A * volume.real E ≤
      (2 : ℝ) ^ n * (2 * ρ₂) * C_grad * volume.real K := by
    rw [← ENNReal.ofReal_toReal hA_fin, ← ENNReal.ofReal_toReal hE_fin,
      ← ENNReal.ofReal_toReal hK_fin, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hmarkov_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmarkov_enn
  have hA_le_μ₀ : volume.real A ≤ μ₀ * volume.real K := by
    have h1 : (B + 1) * volume.real A * (volume.real K / 2) ≤
        (2 : ℝ) ^ n * (2 * ρ₂) * C_grad * volume.real K :=
      (mul_le_mul_of_nonneg_left hhalf (by positivity)).trans hmarkov_real
    have h2 : (B + 1) * volume.real A ≤ (2 : ℝ) ^ (n + 2) * ρ₂ * C_grad := by
      have hpow : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ n * 4 := by rw [pow_add]; norm_num
      rw [hpow]
      exact (mul_le_mul_iff_left₀ hK_pos).mp
        (show (B + 1) * volume.real A * volume.real K ≤
          (2 : ℝ) ^ n * 4 * ρ₂ * C_grad * volume.real K by linarith)
    have hB_eq : B * (V_min * μ₀) = (2 : ℝ) ^ (n + 2) * ρ₂ * C_grad := by
      simp only [B]; field_simp [(by positivity : V_min * μ₀ ≠ 0)]
    have h3 : B * volume.real A ≤ B * (μ₀ * volume.real K) := by
      calc B * volume.real A ≤ (B + 1) * volume.real A := by
            nlinarith [measureReal_nonneg (μ := volume) (s := A)]
        _ ≤ (2 : ℝ) ^ (n + 2) * ρ₂ * C_grad := h2
        _ = B * (V_min * μ₀) := hB_eq.symm
        _ ≤ B * (volume.real K * μ₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV_min_le hμ₀.le) hB.le
        _ = B * (μ₀ * volume.real K) := by ring
    exact (mul_le_mul_iff_right₀ hB).mp h3
  exact hABP hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hball₂ hScl34 hb hf hv_cd hv_nn
    heq hε_star hA_le_μ₀ (hN.trans (min_le_right _ _)) x hx

/-- **One-step section oscillation decay.** On a normalized section `ball 0 ρ₁ ⊆ S₁ ⊆ ball 0 ρ₂`
(`u 0 = 0`, `∇ u 0 = 0`, `closure S_{7/8} ⊆ Ω`), every classical solution `v ∈ C²(S₁)` of
`L_{u, b} v = f` bounded by `[m_v, M_v]` on `S₁` admits bounds `[m', M']` on `S_{1/4}` with
`M' - m' ≤ θ_osc * (M_v - m_v) + C_osc * ‖f‖_{Lⁿ(S₁)}` for universal `θ_osc ∈ (0, 1)` and
`C_osc > 0`. -/
theorem exists_section_oscillation_decay {n : ℕ} (hn : 0 < n)
    {ρ₁ ρ₂ lam Lam M : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ (θ_osc C_osc : ℝ), 0 < θ_osc ∧ θ_osc < 1 ∧ 0 < C_osc ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {m_v M_v : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        u 0 = 0 → ∇ u 0 = 0 →
        (∀ p ∈ Ω, lam ≤ mongeAmpereDet u p ∧ mongeAmpereDet u p ≤ Lam) →
        ball (0 : EuclideanSpace ℝ (Fin n)) ρ₁ ⊆ TauCeti.convexSection Ω u 0 0 1 →
        TauCeti.convexSection Ω u 0 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ₂ →
        closure (TauCeti.convexSection Ω u 0 0 (7 / 8)) ⊆ Ω →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, ‖b p‖ ≤ M) →
        MemLp f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1)) →
        ContDiffOn ℝ 2 v (TauCeti.convexSection Ω u 0 0 1) →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, m_v ≤ v p ∧ v p ≤ M_v) →
        (∀ p ∈ TauCeti.convexSection Ω u 0 0 1, linearizedMongeAmpereDriftOp u b v p = f p) →
        ∃ m' M' : ℝ,
          (∀ p ∈ TauCeti.convexSection Ω u 0 0 (1 / 4), m' ≤ v p ∧ v p ≤ M') ∧
          M' - m' ≤ θ_osc * (M_v - m_v) +
            C_osc * (eLpNorm f n (volume.restrict (TauCeti.convexSection Ω u 0 0 1))).toReal := by
  obtain ⟨c₁, δ_f, hc₁, hδ_f, hInf⟩ :=
    exists_inf_pos_of_half_measure_convexSection hn hρ₁ hρ₁₂ hlam hlamLam hM
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_right _ _
  set θ_osc : ℝ := 1 - c₀ / 2
  have hθ_pos : 0 < θ_osc := by simp only [θ_osc]; linarith
  have hθ_lt1 : θ_osc < 1 := by simp only [θ_osc]; linarith
  set C_osc : ℝ := 2 / δ_f
  refine ⟨θ_osc, C_osc, hθ_pos, hθ_lt1, by positivity,
    fun {Ω u v f b m_v M_v} hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hball₂ hScl78
      hb hf hv_cd hbd heq ↦ ?_⟩
  set S₁ := TauCeti.convexSection Ω u 0 0 1
  set K := TauCeti.convexSection Ω u 0 0 (1 / 2)
  set S₁₄ := TauCeti.convexSection Ω u 0 0 (1 / 4)
  set N := (eLpNorm f n (volume.restrict S₁)).toReal
  have hS₁₄_S₁ : S₁₄ ⊆ S₁ := fun p hp ↦ by
    rw [TauCeti.mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have hK_S₁ : K ⊆ S₁ := fun p hp ↦ by
    rw [TauCeti.mem_convexSection_iff] at hp ⊢
    exact ⟨hp.1, by simp [hu0] at hp ⊢; linarith⟩
  have h0S₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ S₁ :=
    TauCeti.mem_convexSection_iff.mpr ⟨h0Ω, by simp [hu0]⟩
  have hosc_nn : 0 ≤ M_v - m_v := by linarith [(hbd 0 h0S₁).1, (hbd 0 h0S₁).2]
  rcases le_or_gt (M_v - m_v) (C_osc * N) with hsmall | hbig
  · refine ⟨m_v, M_v, fun p hp ↦ hbd p (hS₁₄_S₁ hp), ?_⟩
    have hθ_nn : 0 ≤ θ_osc * (M_v - m_v) := mul_nonneg hθ_pos.le hosc_nn
    linarith
  · set h : ℝ := (M_v - m_v) / 2
    have hCN_nn : 0 ≤ C_osc * N := mul_nonneg (by positivity) ENNReal.toReal_nonneg
    have hh_pos : 0 < h := by simp only [h]; linarith
    have hNh : h⁻¹ * N ≤ δ_f := by
      rw [inv_mul_le_iff₀ hh_pos]
      have h1 : 2 / δ_f * N < 2 * h := by simp only [h, C_osc] at hbig ⊢; linarith
      have h2 := mul_lt_mul_of_pos_left h1 hδ_f
      field_simp [hδ_f.ne'] at h2
      linarith
    set mid : ℝ := (m_v + M_v) / 2
    set E₁ : Set (EuclideanSpace ℝ (Fin n)) := {p ∈ K | mid ≤ v p}
    set E₂ : Set (EuclideanSpace ℝ (Fin n)) := {p ∈ K | v p ≤ mid}
    have hK_fin : volume K ≠ ∞ :=
      (isBounded_ball.subset (hK_S₁.trans hball₂)).measure_lt_top.ne
    have hE₁_fin : volume E₁ ≠ ∞ := ((measure_mono (sep_subset K _)).trans_lt hK_fin.lt_top).ne
    have hE₂_fin : volume E₂ ≠ ∞ := ((measure_mono (sep_subset K _)).trans_lt hK_fin.lt_top).ne
    have hunion : K ⊆ E₁ ∪ E₂ := fun p hp ↦ by
      rcases le_total mid (v p) with hge | hle
      · exact Or.inl ⟨hp, hge⟩
      · exact Or.inr ⟨hp, hle⟩
    have hsubadd : volume.real K ≤ volume.real E₁ + volume.real E₂ :=
      (measureReal_mono hunion (measure_union_lt_top hE₁_fin.lt_top hE₂_fin.lt_top).ne).trans
        (measureReal_union_le E₁ E₂)
    have hS₁o : IsOpen S₁ :=
      TauCeti.isOpen_convexSection hΩ hu_cd.continuousOn continuous_const
    rcases le_or_gt (volume.real K / 2) (volume.real E₁) with hE₁_half | hE₁_lt
    · set v1 : EuclideanSpace ℝ (Fin n) → ℝ := h⁻¹ • (v - fun _ ↦ m_v)
      set f1 : EuclideanSpace ℝ (Fin n) → ℝ := h⁻¹ • f
      have hv1_cd : ContDiffOn ℝ 2 v1 S₁ := (hv_cd.sub contDiffOn_const).const_smul h⁻¹
      have hv1_nn : ∀ p ∈ S₁, 0 ≤ v1 p := fun p hp ↦
        mul_nonneg (inv_nonneg.mpr hh_pos.le) (sub_nonneg.mpr (hbd p hp).1)
      have hv1_eq : ∀ p ∈ S₁, linearizedMongeAmpereDriftOp u b v1 p = f1 p := fun p hp ↦ by
        rw [show v1 = h⁻¹ • (v - fun _ ↦ m_v) from rfl, linearizedMongeAmpereDriftOp_smul,
          linearizedMongeAmpereDriftOp_sub u b (hv_cd.contDiffAt (hS₁o.mem_nhds hp))
            contDiffAt_const,
          (linearizedMongeAmpereDriftOp_const u b m_v univ 0).1 p, sub_zero, heq p hp]; rfl
      have hN1 : (eLpNorm f1 n (volume.restrict S₁)).toReal ≤ δ_f := by
        have hnrm := eLpNorm_const_smul h⁻¹ f n (volume.restrict S₁)
        rw [Real.eNorm_eq_ofReal (by positivity)] at hnrm
        rw [show f1 = h⁻¹ • f from rfl, hnrm, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        exact hNh
      have hE₁_sub : E₁ ⊆ {p ∈ K | 1 ≤ v1 p} := fun p hp ↦ by
        refine ⟨hp.1, ?_⟩
        change 1 ≤ h⁻¹ * (v p - m_v)
        rw [le_inv_mul_iff₀ hh_pos]
        have hp2 : (m_v + M_v) / 2 ≤ v p := hp.2
        simp only [h]; linarith
      have hhalf₁ : volume.real K / 2 ≤ volume.real {p ∈ K | 1 ≤ v1 p} :=
        hE₁_half.trans (measureReal_mono hE₁_sub
          ((measure_mono (sep_subset K _)).trans_lt hK_fin.lt_top).ne)
      have hpos_v1 := hInf hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hball₂ hScl78 hb
        (hf.const_smul h⁻¹) hv1_cd hv1_nn hv1_eq hhalf₁ hN1
      refine ⟨m_v + c₀ * h, M_v, fun p hp ↦ ⟨?_, (hbd p (hS₁₄_S₁ hp)).2⟩, ?_⟩
      · have hgt : c₀ < h⁻¹ * (v p - m_v) :=
          (min_le_left c₁ (1 / 2)).trans_lt (hpos_v1 p hp)
        rw [lt_inv_mul_iff₀ hh_pos] at hgt; linarith
      · simp only [θ_osc, h]; linarith
    · have hE₂_half : volume.real K / 2 ≤ volume.real E₂ := by linarith
      set v1 : EuclideanSpace ℝ (Fin n) → ℝ := h⁻¹ • ((fun _ ↦ M_v) - v)
      set f1 : EuclideanSpace ℝ (Fin n) → ℝ := (-h⁻¹) • f
      have hv1_cd : ContDiffOn ℝ 2 v1 S₁ := (contDiffOn_const.sub hv_cd).const_smul h⁻¹
      have hv1_nn : ∀ p ∈ S₁, 0 ≤ v1 p := fun p hp ↦
        mul_nonneg (inv_nonneg.mpr hh_pos.le) (sub_nonneg.mpr (hbd p hp).2)
      have hv1_eq : ∀ p ∈ S₁, linearizedMongeAmpereDriftOp u b v1 p = f1 p := fun p hp ↦ by
        rw [show v1 = h⁻¹ • ((fun _ ↦ M_v) - v) from rfl, linearizedMongeAmpereDriftOp_smul,
          linearizedMongeAmpereDriftOp_sub u b contDiffAt_const
            (hv_cd.contDiffAt (hS₁o.mem_nhds hp)),
          (linearizedMongeAmpereDriftOp_const u b M_v univ 0).1 p, zero_sub, heq p hp]
        simp only [f1, Pi.smul_apply, smul_eq_mul]; ring
      have hN1 : (eLpNorm f1 n (volume.restrict S₁)).toReal ≤ δ_f := by
        have hnrm := eLpNorm_const_smul (-h⁻¹) f n (volume.restrict S₁)
        rw [Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_pos (inv_pos.mpr hh_pos)] at hnrm
        rw [show f1 = (-h⁻¹) • f from rfl, hnrm, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        exact hNh
      have hE₂_sub : E₂ ⊆ {p ∈ K | 1 ≤ v1 p} := fun p hp ↦ by
        refine ⟨hp.1, ?_⟩
        change 1 ≤ h⁻¹ * (M_v - v p)
        rw [le_inv_mul_iff₀ hh_pos]
        have hp2 : v p ≤ (m_v + M_v) / 2 := hp.2
        simp only [h]; linarith
      have hhalf₂ : volume.real K / 2 ≤ volume.real {p ∈ K | 1 ≤ v1 p} :=
        hE₂_half.trans (measureReal_mono hE₂_sub
          ((measure_mono (sep_subset K _)).trans_lt hK_fin.lt_top).ne)
      have hpos_v1 := hInf hΩ hΩb h0Ω hu_cd hu_conv hu0 hgrad0 hdet hball₁ hball₂ hScl78 hb
        (hf.const_smul (-h⁻¹)) hv1_cd hv1_nn hv1_eq hhalf₂ hN1
      refine ⟨m_v, M_v - c₀ * h, fun p hp ↦ ⟨(hbd p (hS₁₄_S₁ hp)).1, ?_⟩, ?_⟩
      · have hgt : c₀ < h⁻¹ * (M_v - v p) :=
          (min_le_left c₁ (1 / 2)).trans_lt (hpos_v1 p hp)
        rw [lt_inv_mul_iff₀ hh_pos] at hgt; linarith
      · simp only [θ_osc, h]; linarith

end TauCeti.PDE

end
