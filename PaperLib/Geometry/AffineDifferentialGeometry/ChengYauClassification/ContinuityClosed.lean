module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.MongeAmpereMap
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorBootstrap
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SchauderBootstrap
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SmoothApriori
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SmoothC2Estimate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Closedness of the Cheng–Yau Continuity Set and Smoothness of Admissible Solutions

This file proves the three remaining analytic ingredients linking the uniform a priori estimate
(`SmoothApriori.lean`) to the Cheng–Yau continuity method on a smooth strictly convex bounded
domain `D : SmoothStrictlyConvexDomain n` (`1 ≤ n`) with a uniform chart radius `r₀`:

- `TauCeti.contDiffOn_weightedPotential_of_continuityPDE`: every admissible `WeightedC2Alpha`
  solution of `mongeAmpereMap D hr₀ ψ = -(1 - t) • logF₀Weighted D r₀` induces a `C^∞` potential
  `weightedPotential D ψ` on `D.domain`, via the interior Monge–Ampère bootstrap
  (`InteriorBootstrap.lean`).
- `TauCeti.isClosed_continuitySet`: the continuity set of parameters `t ∈ [0, 1]` admitting a
  smooth admissible solution is closed in `ℝ`, proved via the uniform `C^{2,1/2}` a priori bound,
  uniform Blaschke-metric bounds, a countable open Blaschke chart cover of `D.domain`, Arzelà–Ascoli
  diagonal extraction in `C²`, and the interior `C^∞` bootstrap.
- `TauCeti.isChengYauPotential_of_mongeAmpereMap_zero`: a smooth admissible solution at `t = 1`
  (where `mongeAmpereMap D hr₀ ψ = 0`) is a classical Cheng–Yau potential
  `IsChengYauPotential D.domain (weightedPotential D ψ)`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology InnerProductSpace
open scoped ContDiff Gradient Matrix NNReal Real RealInnerProductSpace

namespace TauCeti

section Helpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma chartMap_eq {D : SmoothStrictlyConvexDomain n} (x₀ y : E) :
    D.chartMap x₀ y = x₀ + D.chartInvSqrt x₀ y := rfl

private lemma isUnit_chartInvSqrt {D : SmoothStrictlyConvexDomain n} {x₀ : E}
    (hx₀ : x₀ ∈ D.domain) :
    IsUnit (D.chartInvSqrt x₀) :=
  isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))

private lemma norm_bilin_eq_multilinear (L : E →L[ℝ] E →L[ℝ] ℝ) (M : E [×2]→L[ℝ] ℝ)
    (h : ∀ m : Fin 2 → E, M m = L (m 0) (m 1)) : ‖L‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg M) (norm_nonneg u))
      fun v ↦ ?_
    have h1 := M.le_opNorm ![u, v]
    have h2 : M ![u, v] = L u v := h ![u, v]
    rw [h2, Fin.prod_univ_two] at h1
    simpa [mul_assoc] using h1
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun m ↦ ?_
    rw [h m, Fin.prod_univ_two]
    calc ‖L (m 0) (m 1)‖ ≤ ‖L (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖L‖ * (‖m 0‖ * ‖m 1‖) := by ring

private lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two (f : E → ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ :=
  norm_bilin_eq_multilinear _ _ fun m ↦ by simp [iteratedFDeriv_two_apply]

private lemma dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two (f : E → ℝ) (y₁ y₂ : E) :
    dist (fderiv ℝ (fderiv ℝ f) y₁) (fderiv ℝ (fderiv ℝ f) y₂) =
      dist (iteratedFDeriv ℝ 2 f y₁) (iteratedFDeriv ℝ 2 f y₂) := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_bilin_eq_multilinear _ _ fun m ↦ by simp [iteratedFDeriv_two_apply]

private lemma norm_fderiv_fderiv_sub_eq_iteratedFDeriv_two (f g : E → ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y‖ =
      ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 g y‖ :=
  norm_bilin_eq_multilinear _ _ fun m ↦ by simp [iteratedFDeriv_two_apply]

private lemma fderiv_comp_affine_at {f : E → ℝ} {a x : E} (L : E →L[ℝ] E)
    (hf : DifferentiableAt ℝ f (a + L x)) :
    fderiv ℝ (fun z ↦ f (a + L z)) x = (fderiv ℝ f (a + L x)).comp L := by
  have h1 : HasFDerivAt (fun z : E ↦ a + L z) L x := (L.hasFDerivAt (x := x)).const_add a
  exact (hf.hasFDerivAt.comp x h1).fderiv

private lemma fderiv_fderiv_comp_affine_at {f : E → ℝ} {a x : E} (L : E →L[ℝ] E)
    (hf : ContDiffAt ℝ 2 f (a + L x)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ f (a + L z))) x =
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ f) (a + L x)).comp L) := by
  have hcont : ContinuousAt (fun z : E ↦ a + L z) x :=
    continuousAt_const.add L.continuous.continuousAt
  have hev : fderiv ℝ (fun z ↦ f (a + L z)) =ᶠ[𝓝 x] fun z ↦ (fderiv ℝ f (a + L z)).comp L := by
    filter_upwards [hcont.preimage_mem_nhds (hf.eventually (by simp))] with z hz
    have hz' : ContDiffAt ℝ 2 f (a + L z) := hz
    exact fderiv_comp_affine_at L (hz'.differentiableAt (by norm_num))
  rw [hev.fderiv_eq]
  let compR : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E E ℝ).flip L
  have h1 : HasFDerivAt (fun z : E ↦ a + L z) L x := (L.hasFDerivAt (x := x)).const_add a
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) (a + L x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : HasFDerivAt (fun z ↦ fderiv ℝ f (a + L z)) (fderiv ℝ (fderiv ℝ f) (a + L x) ∘L L) x :=
    h2.hasFDerivAt.comp x h1
  exact (compR.hasFDerivAt.comp x h3).fderiv

private lemma iteratedFDeriv_two_comp_affine_at {f : E → ℝ} {a x : E} (L : E →L[ℝ] E)
    (hf : ContDiffAt ℝ 2 f (a + L x)) :
    iteratedFDeriv ℝ 2 (fun z ↦ f (a + L z)) x =
      (iteratedFDeriv ℝ 2 f (a + L x)).compContinuousLinearMap fun _ ↦ L := by
  ext m
  rw [iteratedFDeriv_two_apply, fderiv_fderiv_comp_affine_at L hf,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  rfl

private lemma fderiv_gradient_eq_toDual_comp {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (∇ f) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (∇ f) = fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z) := rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
    hd.hasFDerivAt).fderiv

private lemma posDef_hessian_of_admissible {D : SmoothStrictlyConvexDomain n}
    {r₀ : D.ChartRadius} {ψ : WeightedC2Alpha D r₀}
    (hψ : IsAdmissibleWeight D r₀ ψ) {x : E} (hx : x ∈ D.domain) :
    ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ (weightedPotential D ψ)) x v, v⟫_ℝ := by
  intro v hv
  have hpos_g := posDef_blaschkeMetricOf_weightedPotential D hψ hx v hv
  have hneg : 0 < -weightedPotential D ψ x := neg_weightedPotential_pos D ψ hx
  have hpos' : 0 < ⟪(-weightedPotential D ψ x)⁻¹ •
      fderiv ℝ (∇ (weightedPotential D ψ)) x v, v⟫_ℝ := hpos_g
  rw [real_inner_smul_left] at hpos'
  exact pos_of_mul_pos_right hpos' (inv_nonneg.mpr hneg.le)

/-- Arzelà–Ascoli sequential compactness on a closed ball for uniformly bounded, uniformly
`weightedAlpha`-Hölder sequences with values in a finite-dimensional normed space. -/
private lemma exists_subseq_tendstoUniformlyOn_of_holder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x₀ : E} {ρ M K : ℝ} (hK : 0 ≤ K) {F : ℕ → E → Y}
    (hM : ∀ p, ∀ x ∈ closedBall x₀ ρ, ‖F p x‖ ≤ M)
    (hHol : ∀ p, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      dist (F p x) (F p y) ≤ K * dist x y ^ (1 / 2 : ℝ)) :
    ∃ (φ : ℕ → ℕ) (G : E → Y), StrictMono φ ∧ ContinuousOn G (closedBall x₀ ρ) ∧
      TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop (closedBall x₀ ρ) := by
  let S : Set E := closedBall x₀ ρ
  have instComp : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ ρ)
  have hF_cont : ∀ p, ContinuousOn (F p) S := fun p ↦ by
    refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_
    let δ : ℝ := (ε / (K + 1)) ^ 2
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    have h1 := hHol p y hy x hx
    have h2 : dist y x ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hxy.le (by norm_num)
    have hδ_half : δ ^ (1 / 2 : ℝ) = ε / (K + 1) := by
      dsimp only [δ]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have h3 : K * (ε / (K + 1)) < ε := by
      have hpos : 0 < K + 1 := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    calc dist (F p y) (F p x) ≤ K * dist y x ^ (1 / 2 : ℝ) := h1
      _ ≤ K * (ε / (K + 1)) := by
          rw [← hδ_half]; exact mul_le_mul_of_nonneg_left h2 hK
      _ < ε := h3
  let f : ℕ → BoundedContinuousFunction S Y := fun p ↦
    BoundedContinuousFunction.mkOfBound
      ⟨S.domRestrict (F p), (hF_cont p).domRestrict⟩ (2 * M)
      fun z w ↦ (dist_le_norm_add_norm _ _).trans (by
        have hz := hM p z.1 z.2
        have hw := hM p w.1 w.2
        change ‖F p z.1‖ + ‖F p w.1‖ ≤ 2 * M
        linarith)
  have hf_apply : ∀ p (z : S), f p z = F p z.1 := fun _ _ ↦ rfl
  let A : Set (BoundedContinuousFunction S Y) := range f
  have hcomp_cl : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro g z ⟨p, rfl⟩
      rw [mem_closedBall_zero_iff, hf_apply]
      exact hM p z.1 z.2
    · intro z
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      let δ : ℝ := (ε / (K + 1)) ^ 2 / 2
      have hδ : 0 < δ := by positivity
      refine ⟨Metric.ball z δ, Metric.ball_mem_nhds z hδ, ?_⟩
      rintro w₁ hw₁ w₂ hw₂ ⟨_, p, rfl⟩
      rw [hf_apply, hf_apply]
      have hwdist : dist w₁.1 w₂.1 < 2 * δ := by
        calc dist w₁.1 w₂.1 ≤ dist w₁.1 z.1 + dist z.1 w₂.1 := dist_triangle _ _ _
          _ = dist w₁ z + dist w₂ z := by rw [dist_comm z.1 w₂.1]; rfl
          _ < δ + δ := add_lt_add (mem_ball.mp hw₁) (mem_ball.mp hw₂)
          _ = 2 * δ := by ring
      have h2δ : 2 * δ = (ε / (K + 1)) ^ 2 := by dsimp only [δ]; ring
      have h2δ_pow : (2 * δ) ^ (1 / 2 : ℝ) = ε / (K + 1) := by
        rw [h2δ, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      have hpow : dist w₁.1 w₂.1 ^ (1 / 2 : ℝ) ≤ ε / (K + 1) :=
        (Real.rpow_le_rpow dist_nonneg hwdist.le (by norm_num)).trans_eq h2δ_pow
      have h3 : K * (ε / (K + 1)) < ε := by
        have hpos : 0 < K + 1 := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      exact (hHol p w₁.1 w₁.2 w₂.1 w₂.2).trans_lt
        ((mul_le_mul_of_nonneg_left hpow hK).trans_lt h3)
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_cl.isSeqCompact (fun p ↦ subset_closure ⟨p, rfl⟩)
  let G : E → Y := fun x ↦ @dite _ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ g ⟨x, hx⟩)
    (fun _ ↦ 0)
  have hG_cont : ContinuousOn G S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hreq : S.domRestrict G = g := funext fun z ↦ by simp [G, z.2]
    rw [hreq]
    exact g.continuous
  have htu : TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun p hp x hx ↦ ?_⟩
    have hpt : dist (g ⟨x, hx⟩) (f (φ p) ⟨x, hx⟩) ≤ dist g (f (φ p)) := by
      rw [dist_comm, dist_comm g]
      exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : S)
    have hGx : G x = g ⟨x, hx⟩ := by simp [G, hx]
    rw [hGx, ← hf_apply (φ p) ⟨x, hx⟩]
    exact hpt.trans_lt (by simpa [dist_comm] using hN p hp)
  exact ⟨φ, G, hφ_mono, hG_cont, htu⟩

/-- Diagonal extraction for a countable family of uniformly convergent subsequence tasks on a fixed
set `S`. -/
private lemma exists_diagonal_subseq_tendstoUniformlyOn
    {Y : Type*} [PseudoMetricSpace Y] {S : Set E} (F : ℕ → ℕ → E → Y)
    (hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ (τ : ℕ → ℕ) (G : E → Y), StrictMono τ ∧
        TendstoUniformlyOn (fun p ↦ F m (σ (τ p))) G atTop S) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → E → Y), StrictMono φ ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun p ↦ F m (φ p)) (G m) atTop S := by
  let nextStep (m : ℕ) (σ : ℕ → ℕ) : ℕ → ℕ :=
    @dite _ (StrictMono σ) (Classical.propDecidable _)
      (fun hσ ↦ (hstep m σ hσ).choose) (fun _ ↦ id)
  have hnext_mono : ∀ m σ, StrictMono σ → StrictMono (nextStep m σ) := fun m σ hσ ↦ by
    simp only [nextStep, hσ, ↓reduceDIte]
    exact (hstep m σ hσ).choose_spec.choose_spec.1
  have hnext_tu : ∀ m σ (hσ : StrictMono σ),
      TendstoUniformlyOn (fun p ↦ F m (σ (nextStep m σ p)))
        (hstep m σ hσ).choose_spec.choose atTop S := fun m σ hσ ↦ by
    simp only [nextStep, hσ, ↓reduceDIte]
    exact (hstep m σ hσ).choose_spec.choose_spec.2
  let seq : ℕ → (ℕ → ℕ) :=
    Nat.rec (nextStep 0 id) (fun m prev ↦ prev ∘ nextStep (m + 1) prev)
  have hseq_mono : ∀ m, StrictMono (seq m) := fun m ↦ by
    induction m with
    | zero => exact hnext_mono 0 id strictMono_id
    | succ m ih => exact ih.comp (hnext_mono (m + 1) (seq m) ih)
  let G : ℕ → E → Y := fun m ↦
    match m with
    | 0 => (hstep 0 id strictMono_id).choose_spec.choose
    | m + 1 => (hstep (m + 1) (seq m) (hseq_mono m)).choose_spec.choose
  have hseq_tu : ∀ m, TendstoUniformlyOn (fun p ↦ F m (seq m p)) (G m) atTop S := fun m ↦ by
    cases m with
    | zero => exact hnext_tu 0 id strictMono_id
    | succ m => exact hnext_tu (m + 1) (seq m) (hseq_mono m)
  let tail (m : ℕ) : ℕ → (ℕ → ℕ) :=
    Nat.rec id (fun d prev ↦ prev ∘ nextStep (m + d + 1) (seq (m + d)))
  have htail_mono : ∀ m d, StrictMono (tail m d) := fun m d ↦ by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hnext_mono (m + d + 1) (seq (m + d)) (hseq_mono (m + d)))
  have htail_eq : ∀ m d, seq (m + d) = seq m ∘ tail m d := fun m d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      change seq (m + d) ∘ nextStep (m + d + 1) (seq (m + d)) =
        seq m ∘ (tail m d ∘ nextStep (m + d + 1) (seq (m + d)))
      rw [ih]; rfl
  let φ : ℕ → ℕ := fun k ↦ seq k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hstep_ge : k + 1 ≤ nextStep (k + 1) (seq k) (k + 1) :=
      (hnext_mono (k + 1) (seq k) (hseq_mono k)).id_le (k + 1)
    exact (hseq_mono k) (lt_of_lt_of_le (Nat.lt_succ_self k) hstep_ge)
  refine ⟨φ, G, hφ_mono, fun m ↦ ?_⟩
  have htu_m := hseq_tu m
  rw [Metric.tendstoUniformlyOn_iff] at htu_m ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htu_m ε hε)
  refine Filter.eventually_atTop.mpr ⟨max N m, fun p hp x hx ↦ ?_⟩
  have hpm : m ≤ p := (le_max_right N m).trans hp
  have hφ_eq : φ p = seq m (tail m (p - m) p) := by
    have heq := congrArg (fun f : ℕ → ℕ ↦ f p) (htail_eq m (p - m))
    rwa [Nat.add_sub_cancel' hpm] at heq
  rw [hφ_eq]
  have hidx_ge : N ≤ tail m (p - m) p :=
    ((le_max_left N m).trans hp).trans ((htail_mono m (p - m)).id_le p)
  exact hN (tail m (p - m) p) hidx_ge x hx

/-- Countable open Blaschke chart cover of `D.domain`. -/
private lemma exists_countable_chart_cover (D : SmoothStrictlyConvexDomain n)
    (r₀ : D.ChartRadius) :
    ∃ x_seq : ℕ → E, (∀ m, x_seq m ∈ D.domain) ∧
      ∀ x ∈ D.domain, ∃ m, x ∈ D.chartMap (x_seq m) '' ball (0 : E) r₀.val := by
  let U : E → Set E := fun x₀ ↦ D.chartMap x₀ '' ball (0 : E) r₀.val
  have hU_open : ∀ x₀ ∈ D.domain, IsOpen (U x₀) := fun x₀ hx₀ ↦ by
    have hSU := isUnit_chartInvSqrt hx₀
    let invChart : E → E := fun x ↦ Ring.inverse (D.chartInvSqrt x₀) (x - x₀)
    have hpre : U x₀ = invChart ⁻¹' ball (0 : E) r₀.val := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hL : invChart (D.chartMap x₀ y) = y := by
          simp only [invChart, chartMap_eq, add_sub_cancel_left]
          simpa [ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun (Ring.inverse_mul_cancel _ hSU) y
        simpa [hL] using hy
      · intro hx
        refine ⟨invChart x, hx, ?_⟩
        have hR : D.chartInvSqrt x₀ (invChart x) = x - x₀ := by
          simpa [invChart, ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (x - x₀)
        simp [chartMap_eq, hR]
    rw [hpre]
    exact isOpen_ball.preimage
      ((Ring.inverse (D.chartInvSqrt x₀)).continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨T, hT_sub, hT_cnt, hT_eq⟩ :=
    TopologicalSpace.isOpen_biUnion_countable D.domain U hU_open
  have hcov : D.domain ⊆ ⋃ x₀ ∈ D.domain, U x₀ := fun x hx ↦
    mem_biUnion hx ⟨0, mem_ball_self r₀.pos, by simp [chartMap_eq]⟩
  obtain ⟨x_init, hx_init⟩ := D.nonempty
  have hx_mem : x_init ∈ ⋃ x₀ ∈ T, U x₀ := by rw [hT_eq]; exact hcov hx_init
  simp only [mem_iUnion, exists_prop] at hx_mem
  obtain ⟨x_t, hx_t, -⟩ := hx_mem
  obtain ⟨x_seq, hx_seq_range⟩ := hT_cnt.exists_eq_range ⟨x_t, hx_t⟩
  refine ⟨x_seq, fun m ↦ hT_sub (by rw [hx_seq_range]; exact mem_range_self m), fun x hx ↦ ?_⟩
  have hx' : x ∈ ⋃ x₀ ∈ T, U x₀ := by rw [hT_eq]; exact hcov hx
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨x₀, hx₀T, hxU⟩ := hx'
  rw [hx_seq_range] at hx₀T
  obtain ⟨m, rfl⟩ := hx₀T
  exact ⟨m, hxU⟩

end Helpers

/-! ### 1. Interior `C^∞` Bootstrap for Admissible Continuity-Path Solutions -/

section SmoothnessBootstrap

/-- Local `C^{2,1/2}` regularity of `ψ : WeightedC2Alpha D r₀` in ambient Euclidean coordinates
on `D.domain`. -/
private lemma isLocHolderContDiff_two_weight {m : ℕ}
    (D : SmoothStrictlyConvexDomain (m + 1)) {r₀ : D.ChartRadius}
    (ψ : WeightedC2Alpha D r₀) :
    IsLocHolderContDiff weightedAlpha 2 ψ D.domain := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  refine ⟨ψ.contDiffOn, fun x₀ hx₀ ↦ ?_⟩
  have hSU := isUnit_chartInvSqrt hx₀
  let L : E →L[ℝ] E := Ring.inverse (D.chartInvSqrt x₀)
  let invChart : E → E := fun x ↦ (-L x₀) + L x
  have hinv_eq : ∀ x : E, invChart x = L (x - x₀) := fun x ↦ by
    simp only [invChart, map_sub]; abel
  let r : ℝ := r₀.val / (‖L‖ + 1)
  have hr : 0 < r := div_pos r₀.pos (by positivity)
  have hmaps : MapsTo invChart (closedBall x₀ r) (closedBall (0 : E) r₀.val) := fun x hx ↦ by
    rw [mem_closedBall, dist_zero_right, hinv_eq]
    have hx' : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    calc ‖L (x - x₀)‖ ≤ ‖L‖ * ‖x - x₀‖ := L.le_opNorm _
      _ ≤ ‖L‖ * r := mul_le_mul_of_nonneg_left hx' (norm_nonneg L)
      _ ≤ r₀.val := by
          dsimp only [r]
          rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ‖L‖ + 1)]
          nlinarith [r₀.pos]
  have hcomp_eq : ∀ x : E, (ψ ∘ D.chartMap x₀) (invChart x) = ψ x := fun x ↦ by
    have hR : D.chartInvSqrt x₀ (L (x - x₀)) = x - x₀ := by
      simpa [L, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (x - x₀)
    rw [Function.comp_apply, chartMap_eq, hinv_eq, hR, add_sub_cancel]
  have hrΩ : closedBall x₀ r ⊆ D.domain := fun x hx ↦ by
    have hy := hmaps hx
    have hmem : D.chartMap x₀ (invChart x) ∈ D.domain :=
      r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) hy)
    have hR : D.chartInvSqrt x₀ (L (x - x₀)) = x - x₀ := by
      simpa [L, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (x - x₀)
    have hback : D.chartMap x₀ (invChart x) = x := by
      rw [chartMap_eq, hinv_eq, hR, add_sub_cancel]
    rwa [hback] at hmem
  have hchart_hol := (ψ.chart_bounds_le_norm hx₀).2.2.2
  rw [holderOnWith_iff_dist_le] at hchart_hol
  let K_real : ℝ := ‖L‖ ^ 2 * ‖ψ‖ * ‖L‖ ^ (1 / 2 : ℝ)
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨r, hr, hrΩ, K_real.toNNReal, ?_⟩
  rw [holderOnWith_iff_dist_le]
  intro x₁ hx₁ x₂ hx₂
  rw [Real.coe_toNNReal _ hK_nn]
  have hf_eq : (fun z ↦ (ψ ∘ D.chartMap x₀) (invChart z)) = ψ := funext hcomp_eq
  have hcd₁ : ContDiffAt ℝ 2 (ψ ∘ D.chartMap x₀) ((-L x₀) + L x₁) :=
    ψ.contDiffAt_chart hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) (hmaps hx₁))
  have hcd₂ : ContDiffAt ℝ 2 (ψ ∘ D.chartMap x₀) ((-L x₀) + L x₂) :=
    ψ.contDiffAt_chart hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) (hmaps hx₂))
  have hid₁ := iteratedFDeriv_two_comp_affine_at (f := ψ ∘ D.chartMap x₀) (a := -L x₀) L hcd₁
  have hid₂ := iteratedFDeriv_two_comp_affine_at (f := ψ ∘ D.chartMap x₀) (a := -L x₀) L hcd₂
  rw [show (fun z ↦ (ψ ∘ D.chartMap x₀) (-L x₀ + L z)) = ψ from hf_eq] at hid₁ hid₂
  rw [dist_eq_norm, hid₁, hid₂]
  have hsub : (iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁)).compContinuousLinearMap
        (fun _ ↦ L) -
      (iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)).compContinuousLinearMap
        (fun _ ↦ L) =
      (iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁) -
        iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)).compContinuousLinearMap
        (fun _ ↦ L) := by
    ext v; simp
  rw [hsub]
  have hnorm_comp :
      ‖(iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁) -
        iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)).compContinuousLinearMap
        (fun _ ↦ L)‖ ≤
      ‖iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁) -
        iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)‖ * ‖L‖ ^ 2 := by
    simpa [Fin.prod_univ_two, sq] using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁) -
        iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)) (fun _ : Fin 2 ↦ L)
  have hdist_hol := hchart_hol (invChart x₁) (hmaps hx₁) (invChart x₂) (hmaps hx₂)
  rw [Real.coe_toNNReal _ (norm_nonneg ψ), dist_eq_norm] at hdist_hol
  have hdist_inv : dist (invChart x₁) (invChart x₂) ≤ ‖L‖ * dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm, hinv_eq, hinv_eq, ← map_sub]
    have hsubx : x₁ - x₀ - (x₂ - x₀) = x₁ - x₂ := by abel
    rw [hsubx]
    exact L.le_opNorm _
  have hrpow : dist (invChart x₁) (invChart x₂) ^ (weightedAlpha : ℝ) ≤
      ‖L‖ ^ (1 / 2 : ℝ) * dist x₁ x₂ ^ (weightedAlpha : ℝ) := by
    have hα : (weightedAlpha : ℝ) = 1 / 2 := rfl
    rw [hα, ← Real.mul_rpow (norm_nonneg L) dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg hdist_inv (by norm_num)
  calc ‖(iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁) -
          iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)).compContinuousLinearMap
          (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₁) -
          iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) (invChart x₂)‖ * ‖L‖ ^ 2 := hnorm_comp
    _ ≤ (‖ψ‖ * dist (invChart x₁) (invChart x₂) ^ (weightedAlpha : ℝ)) * ‖L‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdist_hol (sq_nonneg _)
    _ ≤ (‖ψ‖ * (‖L‖ ^ (1 / 2 : ℝ) * dist x₁ x₂ ^ (weightedAlpha : ℝ))) * ‖L‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (norm_nonneg ψ)) (sq_nonneg _)
    _ = K_real * dist x₁ x₂ ^ (weightedAlpha : ℝ) := by dsimp only [K_real]; ring

/-- Every admissible `WeightedC2Alpha` solution of the Cheng–Yau continuity equation is `C^∞` on
`D.domain`. -/
theorem contDiffOn_weightedPotential_of_continuityPDE {n : ℕ} (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {t : ℝ} {ψ : WeightedC2Alpha D r₀}
    (hψ : IsAdmissibleWeight D r₀ ψ)
    (hMA : mongeAmpereMap D hr₀ ψ = -(1 - t) • logF₀Weighted D r₀) :
    ContDiffOn ℝ ∞ (weightedPotential D ψ) D.domain := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hα1 : weightedAlpha ≤ 1 := weightedAlpha_lt_one.le
  have hψ_loc : IsLocHolderContDiff weightedAlpha 2 ψ D.domain :=
    isLocHolderContDiff_two_weight D ψ
  have hexp_c2 : ContDiffOn ℝ 2 (fun x ↦ Real.exp (ψ x)) D.domain :=
    Real.contDiff_exp.comp_contDiffOn ψ.contDiffOn
  have hexp_1 : IsLocHolderContDiff weightedAlpha 1 (fun x ↦ Real.exp (ψ x)) D.domain :=
    isLocHolderContDiff_of_contDiffOn_succ hα1 D.isOpen_domain hexp_c2
  have hexp_2 : IsLocHolderContDiff weightedAlpha 2 (fun x ↦ Real.exp (ψ x)) D.domain := by
    refine isLocHolderContDiff_succ_of_forall_single hα1 D.isOpen_domain
      (hexp_c2.of_le (by norm_num)) fun l ↦ ?_
    have hprod := isLocHolderContDiff_mul hα1 D.isOpen_domain hexp_1
      (isLocHolderContDiff_fderiv_apply D.isOpen_domain hψ_loc (EuclideanSpace.single l 1))
    refine isLocHolderContDiff_congr D.isOpen_domain (fun x hx ↦ ?_) hprod
    have hdx : DifferentiableAt ℝ ψ x :=
      (ψ.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx)).differentiableAt (by norm_num)
    have hd : HasFDerivAt (fun y ↦ Real.exp (ψ y)) (Real.exp (ψ x) • fderiv ℝ ψ x) x :=
      (Real.hasDerivAt_exp (ψ x)).comp_hasFDerivAt x hdx.hasFDerivAt
    rw [hd.fderiv, smul_apply, smul_eq_mul]
  have hu₀_2 : IsLocHolderContDiff weightedAlpha 2 D.u₀ D.domain :=
    isLocHolderContDiff_of_contDiffOn_infty hα1 2 D.isOpen_domain D.contDiffOn_u₀
  have hu_2 : IsLocHolderContDiff weightedAlpha 2 (weightedPotential D ψ) D.domain :=
    isLocHolderContDiff_mul hα1 D.isOpen_domain hu₀_2 hexp_2
  obtain ⟨U_F, F_ext, c_F, _, hU_open, hU_sub, hF_cd, hc_F, hF_eq, hF_bnd⟩ :=
    D.exists_F₀_smooth_and_bounds
  have hF_smooth : ContDiffOn ℝ ∞ (fun x ↦ (D.F₀ x) ^ (1 - t)) D.domain := by
    have hG_cd : ContDiffOn ℝ ∞ (fun x ↦ Real.exp ((1 - t) * Real.log (F_ext x))) D.domain := by
      intro x hx
      have hpos : 0 < F_ext x := lt_of_lt_of_le hc_F (hF_bnd x (subset_closure hx)).1
      have hFx : ContDiffAt ℝ ∞ F_ext x :=
        hF_cd.contDiffAt (hU_open.mem_nhds (hU_sub (subset_closure hx)))
      exact (Real.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (hFx.log hpos.ne'))).contDiffWithinAt
    refine hG_cd.congr fun x hx ↦ ?_
    have hpos : 0 < D.F₀ x := by
      rw [← hF_eq x hx]; exact lt_of_lt_of_le hc_F (hF_bnd x (subset_closure hx)).1
    rw [hF_eq x hx, Real.rpow_def_of_pos hpos, mul_comm]
  exact contDiffOn_of_chengYau_holder_hessian (by omega) weightedAlpha_pos weightedAlpha_lt_one
    D.isOpen_domain hu_2.1 hu_2.2
    (fun x hx ↦ neg_pos.mp (neg_weightedPotential_pos D ψ hx))
    (fun x hx ↦ posDef_hessian_of_admissible hψ hx)
    hF_smooth ((mongeAmpereMap_eq_iff D hr₀ hψ).mp hMA)

end SmoothnessBootstrap

/-! ### 2. Closedness of the Cheng–Yau Continuity Set -/

section ContinuityClosedness

/-- Closedness of the set of continuity parameters `t ∈ [0, 1]` admitting a smooth admissible
`WeightedC2Alpha` solution of the Cheng–Yau continuity equation. -/
theorem isClosed_continuitySet {n : ℕ} (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) :
    IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ ψ : WeightedC2Alpha D r₀, IsAdmissibleWeight D r₀ ψ ∧
        ContDiffOn ℝ ∞ (weightedPotential D ψ) D.domain ∧
        mongeAmpereMap D hr₀ ψ = -(1 - t) • logF₀Weighted D r₀} := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ ψ : WeightedC2Alpha D r₀, IsAdmissibleWeight D r₀ ψ ∧
      ContDiffOn ℝ ∞ (weightedPotential D ψ) D.domain ∧
      mongeAmpereMap D hr₀ ψ = -(1 - t) • logF₀Weighted D r₀}
  rw [← isSeqClosed_iff_isClosed]
  intro t_seq t ht_mem ht_tend
  have ht_Icc : ∀ k, t_seq k ∈ Icc (0 : ℝ) 1 := fun k ↦ (ht_mem k).1
  have ht : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto ht_tend (Eventually.of_forall ht_Icc)
  choose ψ_seq hψ_adm hψ_cd hψ_MA using fun k ↦ (ht_mem k).2
  have hψ_pde : ∀ k, ∀ x ∈ D.domain,
      (-weightedPotential D (ψ_seq k) x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D (ψ_seq k))) x).det = (D.F₀ x) ^ (1 - t_seq k) :=
    fun k ↦ (mongeAmpereMap_eq_iff D hr₀ (hψ_adm k)).mp (hψ_MA k)
  -- Step 1: Uniform `WeightedC2Alpha` and Blaschke-metric bounds along the sequence.
  obtain ⟨M, hM_pos, hM_apriori⟩ := uniform_weightedC2Alpha_apriori_bound hn D hr₀
  have hψ_norm_le : ∀ k, ‖ψ_seq k‖ ≤ M := fun k ↦
    hM_apriori (t_seq k) (ht_Icc k) (ψ_seq k) (hψ_cd k)
      (fun x hx ↦ posDef_hessian_of_admissible (hψ_adm k) hx) (hψ_pde k)
  obtain ⟨lam₂, Lam₂, hlam₂_pos, hlam₂_le, hC2_apriori⟩ :=
    uniform_blaschkeMetric_bounds_of_continuityPDE hn D hr₀
  have hψ_metric_bounds : ∀ k, ∀ x ∈ D.domain, ∀ w : E,
      lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪blaschkeMetricOf (weightedPotential D (ψ_seq k)) x w, w⟫_ℝ ∧
      ⟪blaschkeMetricOf (weightedPotential D (ψ_seq k)) x w, w⟫_ℝ ≤
        Lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ := fun k x hx w ↦ by
    have hcont := continuousOn_u₀_mul_exp_of_weightedC2Alpha (ψ_seq k)
    have hbd := hC2_apriori (t_seq k) (ht_Icc k) (weightedPotential D (ψ_seq k))
      hcont.1 (hψ_cd k) (fun z hz ↦ neg_pos.mp (neg_weightedPotential_pos D (ψ_seq k) hz))
      hcont.2 (fun z hz ↦ posDef_hessian_of_admissible (hψ_adm k) hz) (hψ_pde k) x hx w
    change lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪(-weightedPotential D (ψ_seq k) x)⁻¹ •
          fderiv ℝ (∇ (weightedPotential D (ψ_seq k))) x w, w⟫_ℝ ∧
      ⟪(-weightedPotential D (ψ_seq k) x)⁻¹ •
          fderiv ℝ (∇ (weightedPotential D (ψ_seq k))) x w, w⟫_ℝ ≤
        Lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ
    simpa only [real_inner_smul_left] using hbd
  -- Step 2: Countable open Blaschke chart cover and Arzelà–Ascoli diagonal extraction in `C²`.
  obtain ⟨x_seq, hx_dom, hx_cover⟩ := exists_countable_chart_cover D r₀
  let Jet := ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)
  let F : ℕ → ℕ → E → Jet := fun m k y ↦
    (ψ_seq k (D.chartMap (x_seq m) y),
     fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m)) y,
     fderiv ℝ (fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m))) y)
  let K_hol : ℝ := max M (M * (2 * r₀.val) ^ (1 / 2 : ℝ))
  have hK_hol_nn : 0 ≤ K_hol := le_max_of_le_left hM_pos.le
  have hF_bnd : ∀ m k, ∀ y ∈ closedBall (0 : E) r₀.val, ‖F m k y‖ ≤ M := fun m k y hy ↦ by
    have hcb := (ψ_seq k).chart_bounds_le_norm (hx_dom m)
    have h0 : ‖ψ_seq k (D.chartMap (x_seq m) y)‖ ≤ M :=
      (hcb.1 y hy).trans (hψ_norm_le k)
    have h1 : ‖fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m)) y‖ ≤ M :=
      (hcb.2.1 y hy).trans (hψ_norm_le k)
    have h2 : ‖fderiv ℝ (fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m))) y‖ ≤ M := by
      rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
      exact (hcb.2.2.1 y hy).trans (hψ_norm_le k)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le h0 (max_le h1 h2)
  have hF_hol : ∀ m k, ∀ y₁ ∈ closedBall (0 : E) r₀.val, ∀ y₂ ∈ closedBall (0 : E) r₀.val,
      dist (F m k y₁) (F m k y₂) ≤ K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := fun m k y₁ hy₁ y₂ hy₂ ↦ by
    have hcb := (ψ_seq k).chart_bounds_le_norm (hx_dom m)
    have h0 : dist (ψ_seq k (D.chartMap (x_seq m) y₁)) (ψ_seq k (D.chartMap (x_seq m) y₂)) ≤
        K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
      have hh := holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
        (fun y hy ↦ ((ψ_seq k).contDiffAt_chart (hx_dom m)
          (closedBall_subset_closedBall (by linarith [r₀.pos]) hy)).differentiableAt (by norm_num))
        hM_pos.le (fun y hy ↦ (hcb.2.1 y hy).trans (hψ_norm_le k))
      rw [holderOnWith_iff_dist_le] at hh
      have h1 := hh y₁ hy₁ y₂ hy₂
      have hnn : 0 ≤ M * (2 * r₀.val) ^ (1 / 2 : ℝ) := by have := r₀.pos; positivity
      rw [Real.coe_toNNReal _ hnn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg dist_nonneg _))
    have h1 : dist (fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m)) y₁)
        (fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m)) y₂) ≤
        K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
      have hh := holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
        (fun y hy ↦ (((ψ_seq k).contDiffAt_chart (hx_dom m)
          (closedBall_subset_closedBall (by linarith [r₀.pos]) hy)).fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero)
        hM_pos.le (fun y hy ↦ by
          rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
          exact (hcb.2.2.1 y hy).trans (hψ_norm_le k))
      rw [holderOnWith_iff_dist_le] at hh
      have h1' := hh y₁ hy₁ y₂ hy₂
      have hnn : 0 ≤ M * (2 * r₀.val) ^ (1 / 2 : ℝ) := by have := r₀.pos; positivity
      rw [Real.coe_toNNReal _ hnn] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg dist_nonneg _))
    have h2 : dist (fderiv ℝ (fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m))) y₁)
        (fderiv ℝ (fderiv ℝ ((ψ_seq k).toFun ∘ D.chartMap (x_seq m))) y₂) ≤
        K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
      rw [dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two]
      have hh := hcb.2.2.2
      rw [holderOnWith_iff_dist_le] at hh
      have h2' := hh y₁ hy₁ y₂ hy₂
      rw [Real.coe_toNNReal _ (norm_nonneg _)] at h2'
      exact h2'.trans (mul_le_mul_of_nonneg_right ((hψ_norm_le k).trans (le_max_left _ _))
        (Real.rpow_nonneg dist_nonneg _))
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le h0 (max_le h1 h2)
  obtain ⟨φ, G, hφ_mono, hG_tu⟩ := exists_diagonal_subseq_tendstoUniformlyOn F fun m σ _ ↦ by
    obtain ⟨τ, Gm, hτ_mono, -, hτ_tu⟩ := exists_subseq_tendstoUniformlyOn_of_holder
      (F := fun p ↦ F m (σ p)) hK_hol_nn
      (fun p y hy ↦ hF_bnd m (σ p) y hy)
      (fun p y₁ hy₁ y₂ hy₂ ↦ hF_hol m (σ p) y₁ hy₁ y₂ hy₂)
    exact ⟨τ, Gm, hτ_mono, hτ_tu⟩
  -- Step 3: Define the pointwise limit `ψ_lim` and prove `C²` regularity + pointwise `C²` limit.
  let ψ_lim : E → ℝ := fun x ↦
    @ite _ (x ∈ D.domain) (Classical.propDecidable _)
      (limUnder atTop fun k ↦ ψ_seq (φ k) x) 0
  have hψ_lim_zero : ∀ x ∉ D.domain, ψ_lim x = 0 := fun x hx ↦ by simp [ψ_lim, hx]
  have hG_comp : ∀ m,
      TendstoUniformlyOn (fun k ↦ (ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m))
        (fun y ↦ (G m y).1) atTop (closedBall (0 : E) r₀.val) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m)))
        (fun y ↦ (G m y).2.1) atTop (closedBall (0 : E) r₀.val) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m))))
        (fun y ↦ (G m y).2.2) atTop (closedBall (0 : E) r₀.val) := fun m ↦ by
    have htu := hG_tu m
    rw [Metric.tendstoUniformlyOn_iff] at htu
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    · filter_upwards [htu ε hε] with k hk y hy
      have h1 := hk y hy
      rw [Prod.dist_eq] at h1
      exact (le_max_left _ _).trans_lt h1
    · filter_upwards [htu ε hε] with k hk y hy
      have h1 := hk y hy
      rw [Prod.dist_eq, Prod.dist_eq] at h1
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1
    · filter_upwards [htu ε hε] with k hk y hy
      have h1 := hk y hy
      rw [Prod.dist_eq, Prod.dist_eq] at h1
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h1
  have hchart_c2 : ∀ m,
      (∀ y ∈ closedBall (0 : E) r₀.val, ψ_lim (D.chartMap (x_seq m) y) = (G m y).1) ∧
      ContDiffOn ℝ 2 (ψ_lim ∘ D.chartMap (x_seq m)) (ball (0 : E) r₀.val) ∧
      (∀ y ∈ ball (0 : E) r₀.val,
        fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m)) y = (G m y).2.1 ∧
        fderiv ℝ (fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m))) y = (G m y).2.2) := fun m ↦ by
    obtain ⟨h0, h1, h2⟩ := hG_comp m
    have hval : ∀ y ∈ closedBall (0 : E) r₀.val, ψ_lim (D.chartMap (x_seq m) y) = (G m y).1 := by
      intro y hy
      have hmem : D.chartMap (x_seq m) y ∈ D.domain :=
        r₀.mapsTo (x_seq m) (hx_dom m) (closedBall_subset_closedBall (by linarith [r₀.pos]) hy)
      have hpt : Tendsto (fun k ↦ ψ_seq (φ k) (D.chartMap (x_seq m) y)) atTop (𝓝 (G m y).1) :=
        h0.tendsto_at hy
      simp only [ψ_lim, hmem, ↓reduceIte]
      exact hpt.limUnder_eq
    have hd1 : ∀ y ∈ ball (0 : E) r₀.val,
        HasFDerivAt (ψ_lim ∘ D.chartMap (x_seq m)) (G m y).2.1 y := fun y hy ↦
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (h1.mono ball_subset_closedBall)
        (fun k z hz ↦ ((ψ_seq (φ k)).contDiffAt_chart (hx_dom m)
          (closedBall_subset_closedBall (by linarith [r₀.pos])
            (ball_subset_closedBall hz))).differentiableAt (by norm_num) |>.hasFDerivAt)
        (fun z hz ↦ by
          rw [Function.comp_apply, hval z (ball_subset_closedBall hz)]
          exact h0.tendsto_at (ball_subset_closedBall hz)) hy
    have hd2 : ∀ y ∈ ball (0 : E) r₀.val,
        HasFDerivAt (fun z ↦ (G m z).2.1) (G m y).2.2 y := fun y hy ↦
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (h2.mono ball_subset_closedBall)
        (fun k z hz ↦ (((ψ_seq (φ k)).contDiffAt_chart (hx_dom m)
          (closedBall_subset_closedBall (by linarith [r₀.pos])
            (ball_subset_closedBall hz))).fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt)
        (fun z hz ↦ h1.tendsto_at (ball_subset_closedBall hz)) hy
    have hG2_cont : ContinuousOn (fun z ↦ (G m z).2.2) (closedBall (0 : E) r₀.val) :=
      h2.continuousOn (Eventually.of_forall fun k z hz ↦
        ((((ψ_seq (φ k)).contDiffAt_chart (hx_dom m)
          (closedBall_subset_closedBall (by linarith [r₀.pos]) hz)).fderiv_right (m := 1)
          (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
      ).frequently
    have hfd1_eq : EqOn (fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m))) (fun z ↦ (G m z).2.1)
        (ball (0 : E) r₀.val) := fun y hy ↦ (hd1 y hy).fderiv
    have hfd2_eq : ∀ y ∈ ball (0 : E) r₀.val,
        fderiv ℝ (fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m))) y = (G m y).2.2 := fun y hy ↦ by
      have hev : fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m)) =ᶠ[𝓝 y] fun z ↦ (G m z).2.1 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hfd1_eq
      rw [hev.fderiv_eq]
      exact (hd2 y hy).fderiv
    have hcd : ContDiffOn ℝ 2 (ψ_lim ∘ D.chartMap (x_seq m)) (ball (0 : E) r₀.val) := by
      have h2_eq : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
      rw [h2_eq, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun y hy ↦ (hd1 y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      have h1_eq : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
      rw [contDiffOn_congr hfd1_eq, h1_eq, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun y hy ↦ (hd2 y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, contDiffOn_zero.mpr ?_⟩
      exact (hG2_cont.mono ball_subset_closedBall).congr fun y hy ↦ (hd2 y hy).fderiv
    exact ⟨hval, hcd, fun y hy ↦ ⟨hfd1_eq hy, hfd2_eq y hy⟩⟩
  have hψ_lim_c2 : ContDiffOn ℝ 2 ψ_lim D.domain := by
    intro x hx
    obtain ⟨m, y, hy, rfl⟩ := hx_cover x hx
    obtain ⟨-, hcd, -⟩ := hchart_c2 m
    have hSU := isUnit_chartInvSqrt (hx_dom m)
    let L : E →L[ℝ] E := Ring.inverse (D.chartInvSqrt (x_seq m))
    let invChart : E → E := fun z ↦ L (z - x_seq m)
    have hinv_back : invChart (D.chartMap (x_seq m) y) = y := by
      simp only [invChart, chartMap_eq, add_sub_cancel_left]
      simpa [L, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel _ hSU) y
    have hcomp_eq : (ψ_lim ∘ D.chartMap (x_seq m)) ∘ invChart = ψ_lim := funext fun z ↦ by
      have hR : D.chartInvSqrt (x_seq m) (invChart z) = z - x_seq m := by
        simpa [invChart, L, ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (z - x_seq m)
      simp [Function.comp_apply, chartMap_eq, hR]
    have hcd_at : ContDiffAt ℝ 2 (ψ_lim ∘ D.chartMap (x_seq m))
        (invChart (D.chartMap (x_seq m) y)) := by
      rw [hinv_back]
      exact hcd.contDiffAt (isOpen_ball.mem_nhds hy)
    have hinv_cd : ContDiffAt ℝ 2 invChart (D.chartMap (x_seq m) y) :=
      (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le le_top
    have hcomp_cd : ContDiffAt ℝ 2 ((ψ_lim ∘ D.chartMap (x_seq m)) ∘ invChart)
        (D.chartMap (x_seq m) y) := hcd_at.comp _ hinv_cd
    rw [hcomp_eq] at hcomp_cd
    exact hcomp_cd.contDiffWithinAt
  have hpt_c2 : ∀ x ∈ D.domain,
      Tendsto (fun k ↦ ψ_seq (φ k) x) atTop (𝓝 (ψ_lim x)) ∧
      Tendsto (fun k ↦ fderiv ℝ (ψ_seq (φ k)) x) atTop (𝓝 (fderiv ℝ ψ_lim x)) ∧
      Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (ψ_seq (φ k))) x) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ ψ_lim) x)) := by
    intro x hx
    obtain ⟨m, y, hy, rfl⟩ := hx_cover x hx
    obtain ⟨h0, h1, h2⟩ := hG_comp m
    obtain ⟨hval, hcd, hfd⟩ := hchart_c2 m
    have hy_cb : y ∈ closedBall (0 : E) r₀.val := ball_subset_closedBall hy
    have hSU := isUnit_chartInvSqrt (hx_dom m)
    let L : E →L[ℝ] E := Ring.inverse (D.chartInvSqrt (x_seq m))
    have hR_inv : D.chartInvSqrt (x_seq m) ∘L L = ContinuousLinearMap.id ℝ E :=
      Ring.mul_inverse_cancel _ hSU
    have hL_inv : L ∘L D.chartInvSqrt (x_seq m) = ContinuousLinearMap.id ℝ E :=
      Ring.inverse_mul_cancel _ hSU
    have hinv_pt : (-L (x_seq m)) + L (D.chartMap (x_seq m) y) = y := by
      rw [chartMap_eq, map_add, neg_add_cancel_left]
      have h1 := DFunLike.congr_fun hL_inv y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      exact h1
    have hcomp_any : ∀ g : E → ℝ,
        (fun z ↦ (g ∘ D.chartMap (x_seq m)) ((-L (x_seq m)) + L z)) = g := fun g ↦ funext fun z ↦ by
      have hR : D.chartInvSqrt (x_seq m) ((-L (x_seq m)) + L z) = z - x_seq m := by
        have hsub : (-L (x_seq m)) + L z = L (z - x_seq m) := by rw [map_sub]; abel
        rw [hsub]
        simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hR_inv (z - x_seq m)
      simp [Function.comp_apply, chartMap_eq, hR]
    have h0_pt : Tendsto (fun k ↦ ψ_seq (φ k) (D.chartMap (x_seq m) y)) atTop
        (𝓝 (ψ_lim (D.chartMap (x_seq m) y))) := by
      rw [hval y hy_cb]; exact h0.tendsto_at hy_cb
    have h1_chart : Tendsto (fun k ↦ fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m)) y)
        atTop (𝓝 (fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m)) y)) := by
      rw [(hfd y hy).1]; exact h1.tendsto_at hy_cb
    have h2_chart :
        Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m))) y)
        atTop (𝓝 (fderiv ℝ (fderiv ℝ (ψ_lim ∘ D.chartMap (x_seq m))) y)) := by
      rw [(hfd y hy).2]; exact h2.tendsto_at hy_cb
    let compR : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E E ℝ).flip L
    have h1_eq : ∀ g : E → ℝ, ContDiffAt ℝ 2 (g ∘ D.chartMap (x_seq m)) y →
        fderiv ℝ g (D.chartMap (x_seq m) y) = compR (fderiv ℝ (g ∘ D.chartMap (x_seq m)) y) := by
      intro g hg
      have hfg := fderiv_comp_affine_at (f := g ∘ D.chartMap (x_seq m)) (a := -L (x_seq m)) L
        (by rw [hinv_pt]; exact hg.differentiableAt (by norm_num))
      rw [hcomp_any g, hinv_pt] at hfg
      exact hfg
    let compR2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ) compR).comp
        ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip L)
    have h2_eq : ∀ g : E → ℝ, ContDiffAt ℝ 2 (g ∘ D.chartMap (x_seq m)) y →
        fderiv ℝ (fderiv ℝ g) (D.chartMap (x_seq m) y) =
          compR2 (fderiv ℝ (fderiv ℝ (g ∘ D.chartMap (x_seq m))) y) := by
      intro g hg
      have hfg := fderiv_fderiv_comp_affine_at (f := g ∘ D.chartMap (x_seq m))
        (a := -L (x_seq m)) L (by rw [hinv_pt]; exact hg)
      rw [hcomp_any g, hinv_pt] at hfg
      exact hfg
    have hlim_cd : ContDiffAt ℝ 2 (ψ_lim ∘ D.chartMap (x_seq m)) y :=
      hcd.contDiffAt (isOpen_ball.mem_nhds hy)
    have hseq_cd : ∀ k, ContDiffAt ℝ 2 ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m)) y := fun k ↦
      (ψ_seq (φ k)).contDiffAt_chart (hx_dom m)
        (closedBall_subset_closedBall (by linarith [r₀.pos]) hy_cb)
    refine ⟨h0_pt, ?_, ?_⟩
    · rw [h1_eq ψ_lim hlim_cd]
      have hfun : (fun k ↦ fderiv ℝ (ψ_seq (φ k)) (D.chartMap (x_seq m) y)) =
          fun k ↦ compR (fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m)) y) :=
        funext fun k ↦ h1_eq (ψ_seq (φ k)) (hseq_cd k)
      rw [hfun]
      exact (compR.continuous.tendsto _).comp h1_chart
    · rw [h2_eq ψ_lim hlim_cd]
      have hfun : (fun k ↦ fderiv ℝ (fderiv ℝ (ψ_seq (φ k))) (D.chartMap (x_seq m) y)) =
          fun k ↦ compR2 (fderiv ℝ (fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap (x_seq m))) y) :=
        funext fun k ↦ h2_eq (ψ_seq (φ k)) (hseq_cd k)
      rw [hfun]
      exact (compR2.continuous.tendsto _).comp h2_chart
  -- Step 4: Package `ψ_lim` into `WeightedC2Alpha D r₀`.
  have hψ_lim_bnd : ∃ B : ℝ, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val, |ψ_lim (D.chartMap x₀ y)| ≤ B) ∧
      (∀ y ∈ closedBall (0 : E) r₀.val, ‖fderiv ℝ (ψ_lim ∘ D.chartMap x₀) y‖ ≤ B) ∧
      (∀ y ∈ closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (ψ_lim ∘ D.chartMap x₀) y‖ ≤ B) ∧
      HolderOnWith B.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (ψ_lim ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) := by
    refine ⟨M, fun x₀ hx₀ ↦ ?_⟩
    have hpt_chart : ∀ y ∈ closedBall (0 : E) r₀.val,
        Tendsto (fun k ↦ ψ_seq (φ k) (D.chartMap x₀ y)) atTop (𝓝 (ψ_lim (D.chartMap x₀ y))) ∧
        Tendsto (fun k ↦ fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀) y) atTop
          (𝓝 (fderiv ℝ (ψ_lim ∘ D.chartMap x₀) y)) ∧
        Tendsto (fun k ↦ iteratedFDeriv ℝ 2 ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀) y) atTop
          (𝓝 (iteratedFDeriv ℝ 2 (ψ_lim ∘ D.chartMap x₀) y)) := by
      intro y hy
      have hTy : D.chartMap x₀ y ∈ D.domain :=
        r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) hy)
      obtain ⟨ht0, ht1, ht2⟩ := hpt_c2 (D.chartMap x₀ y) hTy
      let S₀ := D.chartInvSqrt x₀
      let compS : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E E ℝ).flip S₀
      let compS2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ) compS).comp
          ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip S₀)
      have h1_chart : Tendsto (fun k ↦ fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀) y) atTop
          (𝓝 (fderiv ℝ (ψ_lim ∘ D.chartMap x₀) y)) := by
        have hlim : fderiv ℝ (ψ_lim ∘ D.chartMap x₀) y = compS (fderiv ℝ ψ_lim (D.chartMap x₀ y)) :=
          fderiv_comp_affine_at S₀
            ((hψ_lim_c2.contDiffAt (D.isOpen_domain.mem_nhds hTy)).differentiableAt (by norm_num))
        have hfun : (fun k ↦ fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀) y) =
            fun k ↦ compS (fderiv ℝ (ψ_seq (φ k)) (D.chartMap x₀ y)) := funext fun k ↦
          fderiv_comp_affine_at S₀
            (((ψ_seq (φ k)).contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hTy)).differentiableAt
              (by norm_num))
        rw [hlim, hfun]
        exact (compS.continuous.tendsto _).comp ht1
      have h2_fderiv :
          Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀)) y) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (ψ_lim ∘ D.chartMap x₀)) y)) := by
        have hlim : fderiv ℝ (fderiv ℝ (ψ_lim ∘ D.chartMap x₀)) y =
            compS2 (fderiv ℝ (fderiv ℝ ψ_lim) (D.chartMap x₀ y)) :=
          fderiv_fderiv_comp_affine_at S₀ (hψ_lim_c2.contDiffAt (D.isOpen_domain.mem_nhds hTy))
        have hfun : (fun k ↦ fderiv ℝ (fderiv ℝ ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀)) y) =
            fun k ↦ compS2 (fderiv ℝ (fderiv ℝ (ψ_seq (φ k))) (D.chartMap x₀ y)) := funext fun k ↦
          fderiv_fderiv_comp_affine_at S₀
            ((ψ_seq (φ k)).contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hTy))
        rw [hlim, hfun]
        exact (compS2.continuous.tendsto _).comp ht2
      have h2_iter : Tendsto (fun k ↦ iteratedFDeriv ℝ 2 ((ψ_seq (φ k)).toFun ∘ D.chartMap x₀) y)
          atTop (𝓝 (iteratedFDeriv ℝ 2 (ψ_lim ∘ D.chartMap x₀) y)) := by
        rw [Metric.tendsto_atTop] at h2_fderiv ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := h2_fderiv ε hε
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_eq_norm, ← norm_fderiv_fderiv_sub_eq_iteratedFDeriv_two, ← dist_eq_norm]
        exact hN k hk
      exact ⟨ht0, h1_chart, h2_iter⟩
    refine ⟨fun y hy ↦ le_of_tendsto (hpt_chart y hy).1.abs (Eventually.of_forall fun k ↦
        (((ψ_seq (φ k)).chart_bounds_le_norm hx₀).1 y hy).trans (hψ_norm_le (φ k))),
      fun y hy ↦ le_of_tendsto (hpt_chart y hy).2.1.norm (Eventually.of_forall fun k ↦
        (((ψ_seq (φ k)).chart_bounds_le_norm hx₀).2.1 y hy).trans (hψ_norm_le (φ k))),
      fun y hy ↦ le_of_tendsto (hpt_chart y hy).2.2.norm (Eventually.of_forall fun k ↦
        (((ψ_seq (φ k)).chart_bounds_le_norm hx₀).2.2.1 y hy).trans (hψ_norm_le (φ k))),
      fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    refine le_of_tendsto ((hpt_chart y₁ hy₁).2.2.edist (hpt_chart y₂ hy₂).2.2)
      (Eventually.of_forall fun k ↦ ?_)
    have hh := ((ψ_seq (φ k)).chart_bounds_le_norm hx₀).2.2.2 y₁ hy₁ y₂ hy₂
    have hle : ‖ψ_seq (φ k)‖.toNNReal ≤ M.toNNReal := Real.toNNReal_le_toNNReal (hψ_norm_le (φ k))
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))
  let ψ : WeightedC2Alpha D r₀ := ⟨ψ_lim, hψ_lim_zero, hψ_lim_c2, hψ_lim_bnd⟩
  -- Step 5: Pass Blaschke-metric bounds and the Monge–Ampère PDE to the limit.
  have hinner_tend : ∀ x ∈ D.domain, ∀ w : E,
      Tendsto (fun k ↦ ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x w, w⟫_ℝ) atTop
        (𝓝 ⟪blaschkeMetricOf (weightedPotential D ψ) x w, w⟫_ℝ) := fun x hx w ↦ by
    obtain ⟨-, ht1, ht2⟩ := hpt_c2 x hx
    have hgrad_tend : Tendsto (fun k ↦ ∇ (ψ_seq (φ k)) x) atTop (𝓝 (∇ ψ x)) :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto _).comp ht1
    let toD := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
    let compD : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E toD
    have hhess_tend : Tendsto (fun k ↦ fderiv ℝ (∇ (ψ_seq (φ k))) x) atTop
        (𝓝 (fderiv ℝ (∇ ψ) x)) := by
      have hlim : fderiv ℝ (∇ ψ) x = compD (fderiv ℝ (fderiv ℝ ψ) x) :=
        fderiv_gradient_eq_toDual_comp (ψ.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))
      have hfun : (fun k ↦ fderiv ℝ (∇ (ψ_seq (φ k))) x) =
          fun k ↦ compD (fderiv ℝ (fderiv ℝ (ψ_seq (φ k))) x) := funext fun k ↦
        fderiv_gradient_eq_toDual_comp
          ((ψ_seq (φ k)).contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))
      rw [hlim, hfun]
      exact (compD.continuous.tendsto _).comp ht2
    have hfun : (fun k ↦ ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x w, w⟫_ℝ) =
        fun k ↦ ⟪D.blaschkeMetric x w, w⟫_ℝ -
          2 * ⟪∇ (fun y ↦ Real.log (-D.u₀ y)) x, w⟫_ℝ * ⟪∇ (ψ_seq (φ k)) x, w⟫_ℝ -
          ⟪∇ (ψ_seq (φ k)) x, w⟫_ℝ ^ 2 - ⟪fderiv ℝ (∇ (ψ_seq (φ k))) x w, w⟫_ℝ :=
      funext fun k ↦ inner_blaschkeMetricOf_weightedPotential D (ψ_seq (φ k)) hx w
    rw [hfun, inner_blaschkeMetricOf_weightedPotential D ψ hx w]
    have hg_in : Tendsto (fun k ↦ ⟪∇ (ψ_seq (φ k)) x, w⟫_ℝ) atTop (𝓝 ⟪∇ ψ x, w⟫_ℝ) :=
      hgrad_tend.inner tendsto_const_nhds
    have hH_in : Tendsto (fun k ↦ ⟪fderiv ℝ (∇ (ψ_seq (φ k))) x w, w⟫_ℝ) atTop
        (𝓝 ⟪fderiv ℝ (∇ ψ) x w, w⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ E w).continuous.tendsto _).comp hhess_tend).inner
        tendsto_const_nhds
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hg_in)).sub (hg_in.pow 2)).sub hH_in
  have hψ_adm_lim : IsAdmissibleWeight D r₀ ψ := ⟨lam₂, Lam₂, hlam₂_pos, hlam₂_le, fun x hx w ↦
    ⟨ge_of_tendsto (hinner_tend x hx w)
      (Eventually.of_forall fun k ↦ (hψ_metric_bounds (φ k) x hx w).1),
     le_of_tendsto (hinner_tend x hx w)
      (Eventually.of_forall fun k ↦ (hψ_metric_bounds (φ k) x hx w).2)⟩⟩
  have hψ_pde_lim : ∀ x ∈ D.domain,
      (-weightedPotential D ψ x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D ψ)) x).det = (D.F₀ x) ^ (1 - t) := by
    intro x hx
    obtain ⟨ht0, -, -⟩ := hpt_c2 x hx
    have hu_tend : Tendsto (fun k ↦ -weightedPotential D (ψ_seq (φ k)) x) atTop
        (𝓝 (-weightedPotential D ψ x)) := by
      have heq : (fun k ↦ -weightedPotential D (ψ_seq (φ k)) x) =
          fun k ↦ (-D.u₀ x) * Real.exp (ψ_seq (φ k) x) := funext fun k ↦ by
        rw [weightedPotential_apply]; ring
      rw [heq, show -weightedPotential D ψ x = (-D.u₀ x) * Real.exp (ψ x) by
        rw [weightedPotential_apply]; ring]
      exact tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp ht0)
    have hbilin : ∀ (w₁ w₂ : E),
        Tendsto (fun k ↦ ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x w₁, w₂⟫_ℝ)
          atTop (𝓝 ⟪blaschkeMetricOf (weightedPotential D ψ) x w₁, w₂⟫_ℝ) := fun w₁ w₂ ↦ by
      have hpol : ∀ (η : WeightedC2Alpha D r₀),
          ⟪blaschkeMetricOf (weightedPotential D η) x w₁, w₂⟫_ℝ =
          (1 / 2 : ℝ) * (⟪blaschkeMetricOf (weightedPotential D η) x (w₁ + w₂), w₁ + w₂⟫_ℝ -
            ⟪blaschkeMetricOf (weightedPotential D η) x w₁, w₁⟫_ℝ -
            ⟪blaschkeMetricOf (weightedPotential D η) x w₂, w₂⟫_ℝ) := fun η ↦ by
        have hS := isSymmetric_blaschkeMetricOf_weightedPotential D η hx w₁ w₂
        change ⟪blaschkeMetricOf (weightedPotential D η) x w₁, w₂⟫_ℝ =
          ⟪w₁, blaschkeMetricOf (weightedPotential D η) x w₂⟫_ℝ at hS
        rw [map_add, inner_add_left, inner_add_right, inner_add_right,
          real_inner_comm w₁ (blaschkeMetricOf (weightedPotential D η) x w₂), ← hS]
        ring
      have hfun : (fun k ↦ ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x w₁, w₂⟫_ℝ) =
          fun k ↦ (1 / 2 : ℝ) *
            (⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x (w₁ + w₂), w₁ + w₂⟫_ℝ -
             ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x w₁, w₁⟫_ℝ -
             ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x w₂, w₂⟫_ℝ) :=
        funext fun k ↦ hpol (ψ_seq (φ k))
      rw [hfun, hpol ψ]
      exact tendsto_const_nhds.mul
        (((hinner_tend x hx (w₁ + w₂)).sub (hinner_tend x hx w₁)).sub (hinner_tend x hx w₂))
    have hmat_tend : Tendsto
        (fun k ↦ coordMatrix (fderiv ℝ (∇ (weightedPotential D (ψ_seq (φ k)))) x)) atTop
        (𝓝 (coordMatrix (fderiv ℝ (∇ (weightedPotential D ψ)) x))) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      have hentry : ∀ (η : WeightedC2Alpha D r₀),
          coordMatrix (fderiv ℝ (∇ (weightedPotential D η)) x) i j =
          (-weightedPotential D η x) *
            ⟪blaschkeMetricOf (weightedPotential D η) x (EuclideanSpace.single j 1),
              EuclideanSpace.single i 1⟫_ℝ := fun η ↦ by
        have hpos : 0 < -weightedPotential D η x := neg_weightedPotential_pos D η hx
        rw [coordMatrix_apply]
        change ⟪fderiv ℝ (∇ (weightedPotential D η)) x (EuclideanSpace.single j 1),
            EuclideanSpace.single i 1⟫_ℝ =
          (-weightedPotential D η x) *
            ⟪(-weightedPotential D η x)⁻¹ •
              fderiv ℝ (∇ (weightedPotential D η)) x (EuclideanSpace.single j 1),
              EuclideanSpace.single i 1⟫_ℝ
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      have hfun : (fun k ↦ coordMatrix (fderiv ℝ (∇ (weightedPotential D (ψ_seq (φ k)))) x) i j) =
          fun k ↦ (-weightedPotential D (ψ_seq (φ k)) x) *
            ⟪blaschkeMetricOf (weightedPotential D (ψ_seq (φ k))) x (EuclideanSpace.single j 1),
              EuclideanSpace.single i 1⟫_ℝ := funext fun k ↦ hentry (ψ_seq (φ k))
      rw [hfun, hentry ψ]
      exact hu_tend.mul (hbilin _ _)
    have hdet_tend : Tendsto
        (fun k ↦ (fderiv ℝ (∇ (weightedPotential D (ψ_seq (φ k)))) x).det) atTop
        (𝓝 (fderiv ℝ (∇ (weightedPotential D ψ)) x).det) := by
      simp_rw [det_toLinearMap_eq_coordMatrix_det]
      exact (continuous_id.matrix_det.tendsto _).comp hmat_tend
    have hlhs : Tendsto (fun k ↦ (-weightedPotential D (ψ_seq (φ k)) x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D (ψ_seq (φ k)))) x).det) atTop
        (𝓝 ((-weightedPotential D ψ x) ^ (n + 2) *
          (fderiv ℝ (∇ (weightedPotential D ψ)) x).det)) :=
      (hu_tend.pow (n + 2)).mul hdet_tend
    have hF_pos : 0 < D.F₀ x := by
      obtain ⟨_, F_ext, c_F, _, _, _, _, hc_F, hF_eq, hF_bnd⟩ := D.exists_F₀_smooth_and_bounds
      rw [← hF_eq x hx]
      exact lt_of_lt_of_le hc_F (hF_bnd x (subset_closure hx)).1
    have hrhs : Tendsto (fun k ↦ (D.F₀ x) ^ (1 - t_seq (φ k))) atTop
        (𝓝 ((D.F₀ x) ^ (1 - t))) := by
      have hcont : Continuous fun s : ℝ ↦ (D.F₀ x) ^ (1 - s) :=
        (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ ↦ Or.inl hF_pos.ne'))
      exact (hcont.tendsto t).comp (ht_tend.comp hφ_mono.tendsto_atTop)
    have heq_seq : (fun k ↦ (-weightedPotential D (ψ_seq (φ k)) x) ^ (n + 2) *
        (fderiv ℝ (∇ (weightedPotential D (ψ_seq (φ k)))) x).det) =
        fun k ↦ (D.F₀ x) ^ (1 - t_seq (φ k)) := funext fun k ↦ hψ_pde (φ k) x hx
    rw [heq_seq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hψ_MA_lim : mongeAmpereMap D hr₀ ψ = -(1 - t) • logF₀Weighted D r₀ :=
    (mongeAmpereMap_eq_iff D hr₀ hψ_adm_lim).mpr hψ_pde_lim
  have hψ_cd_lim : ContDiffOn ℝ ∞ (weightedPotential D ψ) D.domain :=
    contDiffOn_weightedPotential_of_continuityPDE hn D hr₀ hψ_adm_lim hψ_MA_lim
  exact ⟨ht, ψ, hψ_adm_lim, hψ_cd_lim, hψ_MA_lim⟩

end ContinuityClosedness

/-! ### 3. Endpoint Solution as a Classical Cheng–Yau Potential -/

section EndpointPotential

/-- A smooth admissible `WeightedC2Alpha` solution of `mongeAmpereMap D hr₀ ψ = 0` induces a
classical Cheng–Yau Monge–Ampère potential on `D.domain`. -/
theorem isChengYauPotential_of_mongeAmpereMap_zero {n : ℕ}
    (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {ψ : WeightedC2Alpha D r₀}
    (hψ : IsAdmissibleWeight D r₀ ψ)
    (hcd : ContDiffOn ℝ ∞ (weightedPotential D ψ) D.domain)
    (hMA : mongeAmpereMap D hr₀ ψ = 0) :
    IsChengYauPotential D.domain (weightedPotential D ψ) := by
  have hcont := continuousOn_u₀_mul_exp_of_weightedC2Alpha ψ
  have hMA1 : mongeAmpereMap D hr₀ ψ = -(1 - (1 : ℝ)) • logF₀Weighted D r₀ := by
    simpa using hMA
  have hpde1 := (mongeAmpereMap_eq_iff D hr₀ hψ).mp hMA1
  exact
    { continuousOn := hcont.1
      contDiffOn := hcd
      neg_on := fun x hx ↦ neg_pos.mp (neg_weightedPotential_pos D ψ hx)
      zero_on_frontier := hcont.2
      posDef_hessian := fun x hx ↦ posDef_hessian_of_admissible hψ hx
      pde := fun x hx ↦ by simpa using hpde1 x hx }

end EndpointPotential

end TauCeti
