module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarGlobalElliptic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Dolbeault Hodge Theory on Compact Kähler Manifolds with Hermitian Line Bundles

Establishes Dolbeault Hodge theory for `Δ_{∂̄_L} = ∂̄_L ∂̄_L^* + ∂̄_L^* ∂̄_L` on a compact Hausdorff
positive-dimensional Kähler manifold `(M, σ)` with a Hermitian holomorphic line bundle `(L, h)`:
Rellich compactness of `energyInclusion`, global weak elliptic regularity for `Δ_{∂̄_L}` and
`Δ_{∂̄_L} + id`, finite-dimensionality of harmonic forms, smooth orthogonal Hodge decomposition,
existence and uniqueness of harmonic representatives in Dolbeault cohomology, the canonical Hodge
isomorphism `dolbeaultHarmonicEquivCohomology`, and `finiteDimensional_dolbeaultBundleCohomology`.
-/

@[expose] public section

noncomputable section
open Bundle CategoryTheory MeasureTheory Filter Set TopologicalSpace Topology Real TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate
  RealInnerProductSpace ENNReal SchwartzMap BesselPotentialSpace LineDeriv
namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexDH (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) := FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)
local instance (priority := high) instIsManifoldRealInfOfComplexDH {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N := IsManifold.restrictScalars ℝ ‹_›
local instance (priority := high) instIsManifoldRealTwoOfComplexDH {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 2 N := IsManifold.of_le (n := ∞) (by simp)
local instance (priority := high) instIsManifoldRealOneOfComplexDH {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] :
    IsManifold 𝓘(ℝ, Fin d → ℂ) 1 N := IsManifold.of_le (n := ∞) (by simp)

/-! ### 1. Coordinate, support, `L²`, and `H¹` analytic helpers -/
section CoordHelpers

private lemma inner_self_re_eq_norm_sq' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : V) : (inner ℂ v v).re = ‖v‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
private lemma tsupport_subset_of_zero_imp' {α β γ : Type*} [TopologicalSpace α] [Zero β] [Zero γ]
    {f : α → β} {g : α → γ} (h : ∀ x, f x = 0 → g x = 0) : tsupport g ⊆ tsupport f :=
  closure_minimal (fun x hx ↦ subset_tsupport f fun hf0 ↦ hx (h x hf0)) isClosed_closure
private lemma hasCompactSupport_of_tsupport_subset' {α β γ : Type*} [TopologicalSpace α] [Zero β]
    [Zero γ] {f : α → β} {g : α → γ} (hf : HasCompactSupport f) (h : tsupport g ⊆ tsupport f) :
    HasCompactSupport g := IsCompact.of_isClosed_subset hf isClosed_closure h
private lemma hasCompactSupport_of_zero_imp' {α β γ : Type*} [TopologicalSpace α] [Zero β] [Zero γ]
    {f : α → β} {g : α → γ} (hf : HasCompactSupport f) (h : ∀ x, f x = 0 → g x = 0) :
    HasCompactSupport g := hasCompactSupport_of_tsupport_subset' hf (tsupport_subset_of_zero_imp' h)
private lemma hasCompactSupport_of_zero_outside_compact {α F : Type*} [TopologicalSpace α]
    [T2Space α] [Zero F] {K : Set α} (hK : IsCompact K) {f : α → F} (h0 : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f := hK.of_isClosed_subset isClosed_closure
  (closure_minimal (fun x hx ↦ by by_contra hm; exact hx (h0 x hm)) hK.isClosed)
private lemma continuous_of_continuousOn_zero_outside {n : ℕ} {F : Type*} [TopologicalSpace F]
    [Zero F] {U K : Set (CoordinateSpace n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : CoordinateSpace n → F} (hf : ContinuousOn f U) (h0 : ∀ x ∉ K, f x = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hxU : x ∈ U
  · exact hf.continuousAt (hU.mem_nhds hxU)
  · exact (continuousAt_const (y := (0 : F))).congr <| Filter.Eventually.mono
      (hK.isClosed.isOpen_compl.mem_nhds fun hm ↦ hxU (hKU hm)) fun y hy ↦ (h0 y hy).symm
private def realSchwartz {n : ℕ} (f : CoordinateSpace n → ℝ) (hf_sm : ContDiff ℝ ∞ f)
    (hf_comp : HasCompactSupport f) : 𝓢(CoordinateSpace n, ℂ) :=
  schwartzOfSmoothCompact (fun x ↦ (f x : ℂ)) (contDiff_ofReal_comp hf_sm)
    (hasCompactSupport_of_zero_imp' hf_comp fun _ h0 ↦ by simp [h0])
private lemma realSchwartz_apply {n : ℕ} (f : CoordinateSpace n → ℝ) (hf_sm : ContDiff ℝ ∞ f)
    (hf_comp : HasCompactSupport f) (x : CoordinateSpace n) :
    realSchwartz f hf_sm hf_comp x = (f x : ℂ) := schwartzOfSmoothCompact_apply _ _ _ x
private lemma tsupport_realSchwartz {n : ℕ} (f : CoordinateSpace n → ℝ) (hf_sm : ContDiff ℝ ∞ f)
    (hf_comp : HasCompactSupport f) :
    tsupport (realSchwartz f hf_sm hf_comp : CoordinateSpace n → ℂ) ⊆ tsupport f :=
  tsupport_subset_of_zero_imp' fun x h0 ↦ by rw [realSchwartz_apply, h0, Complex.ofReal_zero]

private lemma contMDiff_finset_sum {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] {ι : Type*} (s : Finset ι)
    (f : ι → M → ℝ) (hf : ∀ i ∈ s, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ (f i)) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contMDiff_const (c := (0 : ℝ)))
  | @insert a s ha ih =>
    intro z; simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s) z).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) z)

private lemma schwartz_norm_toLp_sq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (f : 𝓢(CoordinateSpace n, V)) :
    ‖f.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 = ∫ x : CoordinateSpace n, ‖f x‖ ^ 2 := by
  have hint : Integrable fun x : CoordinateSpace n ↦ inner ℂ (f x) (f x) :=
    (f.memLp 2 volume).norm.integrable_sq.mono'
      (f.continuous.inner f.continuous).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)])
  have hL2 : inner ℂ (f.toLp 2 (volume : Measure (CoordinateSpace n))) (f.toLp 2 volume) =
      ∫ x : CoordinateSpace n, inner ℂ (f x) (f x) := by
    rw [L2.inner_def]
    exact integral_congr_ae ((f.coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← inner_self_re_eq_norm_sq', hL2, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_re_eq_norm_sq' (f x))

private lemma norm_toBessel_zero_sq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (f : 𝓢(CoordinateSpace n, V)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 f‖ ^ 2 = ∫ x : CoordinateSpace n, ‖f x‖ ^ 2 := by
  rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  exact schwartz_norm_toLp_sq f

private lemma sq_add_sum_le {m : ℕ} (a : ℝ) (b : Fin m → ℝ) :
    (a + ∑ r : Fin m, b r) ^ 2 ≤ (m + 1 : ℝ) * (a ^ 2 + ∑ r : Fin m, b r ^ 2) := by
  let g : Option (Fin m) → ℝ := fun o ↦ match o with | none => a | some r => b r
  have hnn : 0 ≤ ∑ x : Option (Fin m), ∑ y : Option (Fin m), (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ x : Option (Fin m), ∑ y : Option (Fin m), (g x - g y) ^ 2 =
      2 * ((m + 1 : ℝ) * (∑ x : Option (Fin m), g x ^ 2) - (∑ x : Option (Fin m), g x) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul, Nat.cast_add, Nat.cast_one]; ring
  rw [Fintype.sum_option g, Fintype.sum_option (fun o ↦ g o ^ 2)] at hexp; linarith

private lemma exists_norm_le_on_compact {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) {f : CoordinateSpace n → F}
    (hf : ContinuousOn f K) : ∃ M ≥ (0 : ℝ), ∀ x ∈ K, ‖f x‖ ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, -, hmax⟩ := hK.exists_isMaxOn hne hf.norm
    exact ⟨‖f x₀‖, norm_nonneg _, fun _ hx ↦ hmax hx⟩
  · exact ⟨0, le_rfl, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

private lemma integral_norm_sq_le_H1_of_pointwise {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W]
    {g : CoordinateSpace n → W} (hg_cont : Continuous g) (hg_comp : HasCompactSupport g)
    {M : ℝ} (φ : 𝓢(CoordinateSpace n, V))
    (hpt : ∀ x, ‖g x‖ ≤ M * (‖φ x‖ + ∑ r : Fin n, ‖(∂_{coordBasis r} φ) x‖)) :
    ∫ x : CoordinateSpace n, ‖g x‖ ^ 2 ≤
      (M ^ 2 * (n + 1 : ℝ) * (1 + (n : ℝ) * (2 * π) ^ 2)) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ ^ 2 := by
  have hf₀ := (φ.memLp 2 volume).norm.integrable_sq
  have hf := fun r : Fin n ↦ ((∂_{coordBasis r} φ).memLp 2 volume).norm.integrable_sq
  have hsum := integrable_finsetSum Finset.univ fun r _ ↦ hf r
  have hint_le : ∫ x, ‖g x‖ ^ 2 ≤ (M ^ 2 * (n + 1 : ℝ)) *
      ((∫ x, ‖φ x‖ ^ 2) + ∑ r : Fin n, ∫ x, ‖(∂_{coordBasis r} φ) x‖ ^ 2) := by
    rw [← integral_finsetSum Finset.univ fun r _ ↦ hf r, ← integral_add hf₀ hsum,
      ← integral_const_mul]
    refine integral_mono ((hg_cont.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp' hg_comp fun _ hx ↦ by simp [hx]))
      ((hf₀.fun_add hsum).const_mul _) fun x ↦ ?_
    have h1 : ‖g x‖ ^ 2 ≤ M ^ 2 * (‖φ x‖ + ∑ r : Fin n, ‖(∂_{coordBasis r} φ) x‖) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
    have h2 := sq_add_sum_le ‖φ x‖ fun r : Fin n ↦ ‖(∂_{coordBasis r} φ) x‖
    nlinarith [sq_nonneg M]
  have h0 : ∫ x, ‖φ x‖ ^ 2 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ ^ 2 := by
    rw [← schwartz_norm_toLp_sq φ]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_le_H1 φ) 2
  have hterm : ∀ r : Fin n, ∫ x, ‖(∂_{coordBasis r} φ) x‖ ^ 2 ≤
      (2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ ^ 2 := fun r ↦ by
    rw [← schwartz_norm_toLp_sq (∂_{coordBasis r} φ)]
    have hbd := norm_toLp_lineDerivOp_le_H1 (coordBasis r) φ
    rw [show ‖coordBasis r‖ = 1 by
      simpa only [norm_one] using PiLp.norm_single 2 (fun _ : Fin n ↦ ℝ) r (1 : ℝ), mul_one] at hbd
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hs : ∑ r : Fin n, ∫ x, ‖(∂_{coordBasis r} φ) x‖ ^ 2 ≤
      (n : ℝ) * ((2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ ^ 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
  have hcomb : (∫ x, ‖φ x‖ ^ 2) + ∑ r : Fin n, ∫ x, ‖(∂_{coordBasis r} φ) x‖ ^ 2 ≤
      (1 + (n : ℝ) * (2 * π) ^ 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ ^ 2 := by linarith
  exact hint_le.trans ((mul_le_mul_of_nonneg_left hcomb
    (show 0 ≤ M ^ 2 * (n + 1 : ℝ) by positivity)).trans (le_of_eq (by ring)))

private lemma secondOrderDiffOp_congr_nhds {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (A : CoordinateSpace n → Fin n → Fin n → ℝ)
    (B : CoordinateSpace n → Fin n → (V →L[ℂ] V)) (C : CoordinateSpace n → (V →L[ℂ] V))
    {u₁ u₂ : CoordinateSpace n → V} {x : CoordinateSpace n} (h : u₁ =ᶠ[𝓝 x] u₂) :
    secondOrderDiffOp A B C u₁ x = secondOrderDiffOp A B C u₂ x := by
  have h1 : ∀ k, lineDeriv ℝ u₁ x (coordBasis k) = lineDeriv ℝ u₂ x (coordBasis k) :=
    fun _ ↦ h.lineDeriv_eq
  have h2 : ∀ j k, lineDeriv ℝ (fun y ↦ lineDeriv ℝ u₁ y (coordBasis k)) x (coordBasis j) =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ u₂ y (coordBasis k)) x (coordBasis j) := fun _ _ ↦
    Filter.EventuallyEq.lineDeriv_eq
      (h.eventually_nhds.mono fun _ (hy : u₁ =ᶠ[𝓝 _] u₂) ↦ hy.lineDeriv_eq)
  change -(∑ j, ∑ k, A x j k • lineDeriv ℝ (fun y ↦ lineDeriv ℝ u₁ y (coordBasis k)) x
      (coordBasis j)) + (∑ j, B x j (lineDeriv ℝ u₁ x (coordBasis j))) + C x (u₁ x) = _
  rw [h.self_of_nhds]; simp_rw [h1, h2]; rfl

private lemma smulLeftCLM_toBessel_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (κ : 𝓢(CoordinateSpace n, ℂ))
    (f g : 𝓢(CoordinateSpace n, V)) (hfg : ∀ x, κ x • f x = g x) :
    BesselPotentialSpace.smulLeftCLM s κ (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 g := by
  refine BesselPotentialSpace.ext ?_; ext θ
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth, smul_eq_mul, mul_comm (κ x),
    mul_smul, hfg x]

private lemma lineDeriv_clm_apply_at {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {T : CoordinateSpace n → (V →L[ℂ] W)}
    {u : CoordinateSpace n → V} {x v : CoordinateSpace n} (hT : DifferentiableAt ℝ T x)
    (hu : DifferentiableAt ℝ u x) :
    lineDeriv ℝ (fun y ↦ T y (u y)) x v = (lineDeriv ℝ T x v) (u x) + T x (lineDeriv ℝ u x v) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ
  change lineDeriv ℝ (fun y ↦ ((⇑R ∘ T) y) (u y)) x v = _
  rw [(((R.hasFDerivAt.comp x hT.hasFDerivAt).clm_apply hu.hasFDerivAt).hasLineDerivAt v).lineDeriv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, R,
    ContinuousLinearMap.coe_restrict_scalarsL', ContinuousLinearMap.coe_restrictScalars',
    hT.lineDeriv_eq_fderiv, hu.lineDeriv_eq_fderiv, add_comm]; rfl

private lemma norm_sum_dirOp_lineDeriv_le {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : CoordinateSpace n → (V →L[ℂ] V)} (hT : ContDiff ℝ ∞ T) (D : Fin n → (V →L[ℂ] W))
    {x : CoordinateSpace n} {MT : ℝ} {MD MDT : Fin n → ℝ} (hMT : 0 ≤ MT) (hMD : ∀ r, 0 ≤ MD r)
    (hMDT : ∀ r, 0 ≤ MDT r) (hT_bd : ‖T x‖ ≤ MT) (hD_bd : ∀ r, ‖D r‖ ≤ MD r)
    (hDT_bd : ∀ r, ‖lineDeriv ℝ T x (coordBasis r)‖ ≤ MDT r) (φ : 𝓢(CoordinateSpace n, V)) :
    ‖∑ r : Fin n, D r (lineDeriv ℝ (fun y ↦ T y (φ y)) x (coordBasis r))‖ ≤
      (∑ r : Fin n, MD r * (MDT r + MT)) * (‖φ x‖ + ∑ s : Fin n, ‖(∂_{coordBasis s} φ) x‖) := by
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [lineDeriv_clm_apply_at (hT.differentiable (by simp) x) φ.differentiableAt,
    ← SchwartzMap.lineDerivOp_apply, mul_assoc]
  have hle_sum : ‖(∂_{coordBasis r} φ) x‖ ≤ ∑ s : Fin n, ‖(∂_{coordBasis s} φ) x‖ :=
    Finset.single_le_sum (f := fun s : Fin n ↦ ‖(∂_{coordBasis s} φ) x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
  have ha : ‖(lineDeriv ℝ T x (coordBasis r)) (φ x) + T x ((∂_{coordBasis r} φ) x)‖ ≤
      MDT r * ‖φ x‖ + MT * ‖(∂_{coordBasis r} φ) x‖ := (norm_add_le _ _).trans <| add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hDT_bd r) (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hT_bd (norm_nonneg _)))
  have hs_nn : 0 ≤ ∑ s : Fin n, ‖(∂_{coordBasis s} φ) x‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD_bd r)
    (by nlinarith [hMDT r, hMT, norm_nonneg (φ x), hs_nn]) (norm_nonneg _) (hMD r))

private lemma norm_quantizeSobolev_one_le_of_weighted_inner {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {U K : Set (CoordinateSpace n)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {a_loc : Symbol n V V 2} (ha_supp : a_loc.HasCompactSpatialSupport)
    {ρ : CoordinateSpace n → ℝ} (hρ_sm : ContDiffOn ℝ ∞ ρ U) (hρ_pos : ∀ x ∈ U, 0 < ρ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓢(CoordinateSpace n, V)) (M : ℝ), 0 ≤ M →
      (∀ x ∉ K, quantizeSchwartzValue a_loc.coefficient f x = 0) →
      (∀ φ : 𝓢(CoordinateSpace n, V), HasCompactSupport (φ : CoordinateSpace n → V) →
        tsupport (φ : CoordinateSpace n → V) ⊆ U →
        ‖∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (φ x) * (ρ x : ℂ)‖ ≤
          M * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖) →
      ‖a_loc.quantizeSobolev ha_supp 1 (SchwartzMap.toBesselPotentialSpaceCLM 1 2 f)‖ ≤ C * M := by
  obtain ⟨η, hη_sm, hη_comp, hηU, _, hη_one⟩ := exists_smooth_bump_zero_one_nhds hU hK hKU
  let κ := realSchwartz (fun x ↦ η x * (ρ x)⁻¹)
    (contDiff_mul_of_contDiffOn_of_tsupport_subset hU hη_sm hηU
      (hρ_sm.inv fun x hx ↦ (hρ_pos x hx).ne'))
    (hasCompactSupport_of_zero_imp' hη_comp fun _ h0 ↦ by simp [h0])
  refine ⟨‖BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace n) (F := V) 1 κ‖,
    norm_nonneg _, fun f M hM hfK hbd ↦
      norm_quantizeSobolev_one_le_of_forall_integral_inner_le ha_supp f (by positivity) fun φ ↦ ?_⟩
  let ψ := SchwartzMap.smulLeftCLM V (κ : CoordinateSpace n → ℂ) φ
  have hψ : ∀ x, ψ x = κ x • φ x := SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth φ
  have hψ_tsupp : tsupport (ψ : CoordinateSpace n → V) ⊆ tsupport η :=
    tsupport_subset_of_zero_imp' fun _ h0 ↦ by simp [hψ, κ, realSchwartz_apply, h0]
  rw [show ∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (φ x) =
      ∫ x, inner ℂ (quantizeSchwartzValue a_loc.coefficient f x) (ψ x) * (ρ x : ℂ) from
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; by_cases hxK : x ∈ K
      · have hρne : (ρ x : ℂ) ≠ 0 := by exact_mod_cast (hρ_pos x (hKU hxK)).ne'
        rw [hψ, inner_smul_right, realSchwartz_apply, hη_one.self_of_nhdsSet x hxK, one_mul,
          Complex.ofReal_inv]; ring_nf; rw [mul_inv_cancel₀ hρne, one_mul]
      · simp [hfK x hxK])]
  have hψ_norm : ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ‖ ≤
      ‖BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace n) (F := V) 1 κ‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
    rw [← smulLeftCLM_toBessel_eq 1 κ φ ψ fun x ↦ (hψ x).symm]
    exact ContinuousLinearMap.le_opNorm _ _
  exact (hbd ψ (hasCompactSupport_of_tsupport_subset' hη_comp hψ_tsupp) (hψ_tsupp.trans hηU)).trans
    ((mul_le_mul_of_nonneg_left hψ_norm hM).trans (le_of_eq (by ring)))

private lemma eq_zero_of_ae_eq_smul_zero_outside {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {g w : CoordinateSpace n → V} {θ : CoordinateSpace n → ℂ}
    {K : Set (CoordinateSpace n)} (hg : Continuous g) (hK : IsClosed K) (hθ : ∀ x ∉ K, θ x = 0)
    (hae : g =ᵐ[volume] fun x ↦ θ x • w x) {x₀ : CoordinateSpace n} (hx₀ : x₀ ∉ K) : g x₀ = 0 := by
  by_contra hne
  exact ((hK.isOpen_compl.inter (isClosed_eq hg continuous_const).isOpen_compl).measure_pos volume
    ⟨x₀, hx₀, hne⟩).ne' (measure_mono_null (show _ ⊆ {x | ¬g x = θ x • w x} from fun x hx hEq ↦
      hx.2 (show g x = 0 by rw [hEq, hθ x hx.1, zero_smul]))
    (by simpa [Filter.EventuallyEq, ae_iff] using hae))

private lemma integralTopForm_vol_sum {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {ι : Type*} (s : Finset ι)
    (f : ι → M → ℝ) (hf : ∀ i ∈ s, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ (f i)) :
    integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun z ↦ (∑ i ∈ s, f i z) • (kahlerVolumeForm hσ).1 z) =
      ∑ i ∈ s, integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun z ↦ f i z • (kahlerVolumeForm hσ).1 z) := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_smul]; exact integralTopForm_zero _
  | @insert a s ha ih =>
    have hfs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun z ↦ (∑ i ∈ insert a s, f i z) • (kahlerVolumeForm hσ).1 z) =
        (fun z ↦ f a z • (kahlerVolumeForm hσ).1 z) +
          (fun z ↦ (∑ i ∈ s, f i z) • (kahlerVolumeForm hσ).1 z) from
          funext fun z ↦ by rw [Finset.sum_insert ha, add_smul]; rfl,
      integralTopForm_add_of_compactSpace _ (((kahlerVolumeForm hσ).isSmoothForm.fun_smul
        (hf a (Finset.mem_insert_self a s))).of_le bot_le)
        (((kahlerVolumeForm hσ).isSmoothForm.fun_smul (contMDiff_finset_sum s f hfs)).of_le bot_le),
      ih hfs, Finset.sum_insert ha]
end CoordHelpers

/-! ### 2. Chart localization operators, `L²` bounds, compactness, and weak regularity -/

section GlobalElliptic

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] {L : HolomorphicLineBundle (Fin d → ℂ) M}
  {h : HermitianLineMetric L} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} {hσ : σ.IsKahler (Fin d → ℂ)}

private structure ChartBump (C : BundleChart h hσ) where
  fn : CoordinateSpace (2 * d) → ℝ
  sm : ContDiff ℝ ∞ fn
  comp : HasCompactSupport fn
  sub : tsupport fn ⊆ chartDom C.cod

private def ChartBump.liftSmul [T2Space M] {C : BundleChart h hσ} (b : ChartBump C) {p q : ℕ}
    (u : BundleDolbeaultForm L ⊤ p q) : BundleDolbeaultForm L ⊤ p q :=
  smulBundleForm (fun z ↦ (C.liftFun b.fn z : ℂ))
    (show ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (C.liftFun b.fn z : ℂ)) from
      Complex.ofRealCLM.contMDiff.comp (C.contMDiff_liftFun b.sm b.comp b.sub)) u

private def ChartBump.schwartz {C : BundleChart h hσ} (b : ChartBump C) :
    𝓢(CoordinateSpace (2 * d), ℂ) := realSchwartz b.fn b.sm b.comp

private lemma ChartBump.schwartz_apply {C : BundleChart h hσ} (b : ChartBump C) (x) :
    b.schwartz x = (b.fn x : ℂ) := realSchwartz_apply _ _ _ x

private lemma ChartBump.smul_cd {C : BundleChart h hσ} (b : ChartBump C) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : CoordinateSpace (2 * d) → F}
    (hg : ContDiffOn ℝ ∞ g (chartDom C.cod)) : ContDiff ℝ ∞ (fun x ↦ b.fn x • g x) :=
  contDiff_smul_of_contDiffOn_of_tsupport_subset (isOpen_chartDom C.cod) b.sm b.sub hg

private def ChartBump.extendInv [T2Space M] {C : BundleChart h hσ} (η : ChartBump C) (p q : ℕ)
    (φ : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q)) : BundleDolbeaultForm L ⊤ p q :=
  C.extendFromChart (fun x ↦ η.fn x • bundleMetricOpInv C.hσ_U C.wtU p q x (φ x))
    (show ContDiff ℝ ∞ fun x ↦ η.fn x • bundleMetricOpInv C.hσ_U C.wtU p q x (φ x) from
      ((ContinuousLinearMap.restrictScalarsL ℂ (TypeFormFiber d p q) (TypeFormFiber d p q) ℝ ℝ
        ).contDiff.comp (η.smul_cd (contDiffOn_bundleMetricOpInv C.hσ_U C.hw_sm C.hw_pos p q))
        ).clm_apply (φ.smooth ⊤))
    (hasCompactSupport_of_zero_imp' η.comp fun _ h0 ↦ by simp [h0])
    ((tsupport_subset_of_zero_imp' fun _ h0 ↦ by simp [h0]).trans η.sub)

private lemma ChartBump.exists_one_nhds {C : BundleChart h hσ} {K : Set (CoordinateSpace (2 * d))}
    (hK : IsCompact K) (hKU : K ⊆ chartDom C.cod) :
    ∃ ζ : ChartBump C, (∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1) ∧ ∀ᶠ y in 𝓝ˢ K, ζ.fn y = 1 := by
  obtain ⟨ζ, hsm, hcomp, hsub, hbd, hone⟩ := exists_smooth_bump_zero_one_nhds
    (isOpen_chartDom C.cod) hK hKU
  exact ⟨⟨ζ, hsm, hcomp, hsub⟩, hbd, hone⟩

private lemma bundlePointwiseInner_eq_zero_of_localForm_zero {p q : ℕ}
    {α β : BundleDolbeaultForm L ⊤ p q} {z : M}
    (h0 : ∀ (j : L.ι) (hj : z ∈ L.cover j), (α.localForm j).1.1 ⟨z, trivial, hj⟩ = 0) :
    bundlePointwiseInner h hσ α β z = 0 := by
  obtain ⟨j, hj⟩ := L.exists_mem_cover z
  let Z : SmoothForm 𝓘(ℝ, Fin d → ℂ) (⊤ ⊓ L.cover j : Opens M) ℂ (p + q) := 0
  rw [bundlePointwiseInner_eq_of_mem h hσ α β hj,
    kahlerPointwiseInner_congr_left _
      (show (α.localForm j).1.1 ⟨z, trivial, hj⟩ = Z.1 _ from h0 j hj),
    show kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover j) hσ) Z (β.localForm j).1 _ = 0 by
      simpa using kahlerPointwiseInner_smul_left (isKahler_restrict (⊤ ⊓ L.cover j) hσ) 0 Z
        (β.localForm j).1 ⟨z, trivial, hj⟩, mul_zero]

private lemma bundlePointwiseInner_liftSmul_self_re [T2Space M] {C : BundleChart h hσ}
    (b : ChartBump C) {p q : ℕ} (u : BundleDolbeaultForm L ⊤ p q) (z : M) :
    (bundlePointwiseInner h hσ (b.liftSmul u) (b.liftSmul u) z).re =
      (C.liftFun b.fn z) ^ 2 * (bundlePointwiseInner h hσ u u z).re := by
  rw [ChartBump.liftSmul, bundlePointwiseInner_smulBundleForm_left,
    bundlePointwiseInner_smulBundleForm_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private lemma integrable_metric_inner_chartCoord (C : BundleChart h hσ) {p q : ℕ}
    (u : BundleDolbeaultForm L ⊤ p q) {K : Set (CoordinateSpace (2 * d))} (hK : IsCompact K)
    (hKU : K ⊆ chartDom C.cod) (hzeroC : ∀ x ∉ K, C.chartCoord u x = 0) :
    Integrable fun x ↦ inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x))
      (C.chartCoord u x) * (kahlerVolDensity C.hσ_U x : ℂ) := by
  have hg := continuous_of_continuousOn_zero_outside (isOpen_chartDom C.cod) hK hKU
    (C.contDiffOn_chartCoord u).continuousOn hzeroC
  have h0 : ∀ x ∉ K, inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x))
      (C.chartCoord u x) * (kahlerVolDensity C.hσ_U x : ℂ) = 0 := fun x hx ↦ by
    rw [hzeroC x hx, map_zero, inner_zero_left, zero_mul]
  exact (continuous_of_continuousOn_zero_outside (isOpen_chartDom C.cod) hK hKU
    ((ContinuousOn.inner (𝕜 := ℂ) ((contDiffOn_bundleMetricOp C.hσ_U C.hw_sm p q
      ).continuousOn.clm_apply hg.continuousOn) hg.continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (contDiffOn_kahlerVolDensity C.hσ_U).continuousOn)) h0).integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero_outside_compact hK h0)

private lemma integrable_metric_re_chartCoord (C : BundleChart h hσ) {p q : ℕ}
    (u : BundleDolbeaultForm L ⊤ p q) {K : Set (CoordinateSpace (2 * d))} (hK : IsCompact K)
    (hKU : K ⊆ chartDom C.cod) (hzeroC : ∀ x ∉ K, C.chartCoord u x = 0) :
    Integrable fun x ↦ (inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x))
        (C.chartCoord u x)).re * kahlerVolDensity C.hσ_U x :=
  (Complex.reCLM.integrable_comp (integrable_metric_inner_chartCoord C u hK hKU hzeroC)).congr
    (.of_forall fun x ↦ by
      change (inner ℂ _ _ * (kahlerVolDensity C.hσ_U x : ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])

private lemma bundleL2Inner_self_re_eq_integral_chartCoord [T2Space M] (C : BundleChart h hσ)
    {p q : ℕ} (u : BundleDolbeaultForm L ⊤ p q) {K : Set (CoordinateSpace (2 * d))}
    (hK : IsCompact K) (hKU : K ⊆ chartDom C.cod)
    (hzeroM : ∀ z ∉ C.chartImage K, bundlePointwiseInner h hσ u u z = 0)
    (hzeroC : ∀ x ∉ K, C.chartCoord u x = 0) :
    (bundleL2Inner h hσ u u).re = ∫ x : CoordinateSpace (2 * d),
      (inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u x)) (C.chartCoord u x)).re *
        kahlerVolDensity C.hσ_U x := by
  rw [C.bundleL2Inner_eq_integral_of_zero_outside u u hK hKU hzeroM, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_metric_inner_chartCoord C u hK hKU hzeroC)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    change (inner ℂ _ _ * (kahlerVolDensity C.hσ_U x : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])

private lemma chartBump_liftSmul_coord_and_zero [T2Space M] {C : BundleChart h hσ} (b : ChartBump C)
    {p q : ℕ} (u : BundleDolbeaultForm L ⊤ p q) :
    (∀ x, C.chartCoord (b.liftSmul u) x = b.fn x • C.chartCoord u x) ∧
    (∀ z ∉ C.chartImage (tsupport b.fn),
      bundlePointwiseInner h hσ (b.liftSmul u) (b.liftSmul u) z = 0) := by
  have hφ_sm := b.smul_cd (C.contDiffOn_chartCoord u)
  have heq : b.liftSmul u = C.extendFromChart (fun x ↦ b.fn x • C.chartCoord u x) hφ_sm
      b.comp.smul_right ((tsupport_smul_subset_left b.fn _).trans b.sub) :=
    (C.extendFromChart_smul_chartCoord b.sm b.comp b.sub u).symm
  refine ⟨fun x ↦ by rw [heq, C.chartCoord_extendFromChart], fun z hz ↦
    bundlePointwiseInner_eq_zero_of_localForm_zero fun j hj ↦ by
      rw [heq]; exact C.extendFromChart_eq_zero_of_notMem _ hφ_sm b.comp.smul_right _ j hj fun hm ↦
        hz (Set.image_mono (Set.image_mono (tsupport_smul_subset_left b.fn _)) hm)⟩

variable [CompactSpace M] [T2Space M] [NeZero d]

private lemma norm_sq_le_mul_integral_chartCoord (C : BundleChart h hσ) {p q : ℕ}
    (u : KahlerBundleForm h hσ p q) {K : Set (CoordinateSpace (2 * d))} (hK : IsCompact K)
    (hKU : K ⊆ chartDom C.cod) {c₂ : ℝ} (hc₂ : ∀ x ∈ K, ∀ v : TypeFormFiber d p q,
      (inner ℂ (bundleMetricOp C.hσ_U C.wtU p q x v) v).re * kahlerVolDensity C.hσ_U x ≤
        c₂ * ‖v‖ ^ 2)
    (hzeroM : ∀ z ∉ C.chartImage K, bundlePointwiseInner h hσ u.toForm u.toForm z = 0)
    (hzeroC : ∀ x ∉ K, C.chartCoord u.toForm x = 0) :
    ‖u‖ ^ 2 ≤ c₂ * ∫ x : CoordinateSpace (2 * d), ‖C.chartCoord u.toForm x‖ ^ 2 := by
  have hint_g2 : Integrable (fun x : CoordinateSpace (2 * d) ↦ ‖C.chartCoord u.toForm x‖ ^ 2) :=
    ((continuous_of_continuousOn_zero_outside (isOpen_chartDom C.cod) hK hKU
      (C.contDiffOn_chartCoord u.toForm).continuousOn hzeroC).norm.pow 2
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_outside_compact hK fun x hx ↦ by simp [hzeroC x hx])
  rw [← inner_self_re_eq_norm_sq' u, KahlerBundleForm.inner_def,
    bundleL2Inner_self_re_eq_integral_chartCoord C u.toForm hK hKU hzeroM hzeroC,
    ← integral_const_mul]
  refine integral_mono (integrable_metric_re_chartCoord C u.toForm hK hKU hzeroC)
    (hint_g2.const_mul c₂) fun x ↦ ?_
  by_cases hx : x ∈ K
  · exact hc₂ x hx (C.chartCoord u.toForm x)
  · simp [hzeroC x hx]

private def chartLocCut (C : BundleChart h hσ) (p q : ℕ) (ζ : ChartBump C) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q) where
  toFun u := schwartzOfSmoothCompact (fun x ↦ ζ.fn x • C.chartCoord u.toForm x)
    (ζ.smul_cd (C.contDiffOn_chartCoord u.toForm)) ζ.comp.smul_right
  map_add' _ _ := by ext x; simp [schwartzOfSmoothCompact_apply, smul_add]
  map_smul' c _ := by ext x; simp [schwartzOfSmoothCompact_apply, smul_comm (ζ.fn x) c]

private lemma chartLocCut_L2_upper (C : BundleChart h hσ) (p q : ℕ) (ζ : ChartBump C)
    (hζ_bd : ∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1) :
    ∃ M ≥ (0 : ℝ), ∀ u : KahlerBundleForm h hσ p q,
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (chartLocCut C p q ζ u)‖ ≤ M * ‖u‖ := by
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := exists_bundleMetricOp_bounds_on_compact C.hσ_U C.hw_sm C.hw_pos
    p q ζ.comp ζ.sub
  refine ⟨Real.sqrt (c₁⁻¹), Real.sqrt_nonneg _, fun u ↦ ?_⟩
  obtain ⟨hcoord, hzeroM⟩ := chartBump_liftSmul_coord_and_zero ζ u.toForm
  have hzeroC : ∀ x ∉ tsupport ζ.fn, C.chartCoord (ζ.liftSmul u.toForm) x = 0 := fun x hx ↦ by
    rw [hcoord x]; simp [image_eq_zero_of_notMem_tsupport hx]
  have h1 : c₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (chartLocCut C p q ζ u)‖ ^ 2 ≤
      ‖u‖ ^ 2 := by
    rw [norm_toBessel_zero_sq, ← integral_const_mul]
    refine (integral_mono (((chartLocCut C p q ζ u).memLp 2 volume).norm.integrable_sq.const_mul c₁)
      (integrable_metric_re_chartCoord C (ζ.liftSmul u.toForm) ζ.comp ζ.sub hzeroC) fun x ↦ by
        rw [show chartLocCut C p q ζ u x = ζ.fn x • C.chartCoord u.toForm x from
          schwartzOfSmoothCompact_apply _ _ ζ.comp.smul_right x, hcoord x]
        by_cases hx : x ∈ tsupport ζ.fn
        · exact (hbd x hx _).1
        · simp [image_eq_zero_of_notMem_tsupport hx]).trans ?_
    rw [← bundleL2Inner_self_re_eq_integral_chartCoord C (ζ.liftSmul u.toForm) ζ.comp ζ.sub
        hzeroM hzeroC, ← inner_self_re_eq_norm_sq' u, KahlerBundleForm.inner_def, bundleL2Inner_re,
      bundleL2Inner_re]
    refine integralTopForm_vol_le_of_le hσ (contMDiff_re_bundlePointwiseInner h hσ _ _)
      (contMDiff_re_bundlePointwiseInner h hσ u.toForm u.toForm) fun z ↦ ?_
    rw [bundlePointwiseInner_liftSmul_self_re]
    have hg : 0 ≤ C.liftFun ζ.fn z ∧ C.liftFun ζ.fn z ≤ 1 := by
      by_cases hz : z ∈ C.dom
      · rw [C.liftFun_of_mem ζ.fn hz]; exact hζ_bd _
      · rw [C.liftFun_of_notMem ζ.fn hz]; exact ⟨le_rfl, zero_le_one⟩
    nlinarith [bundlePointwiseInner_self_re_nonneg h hσ u.toForm z,
      show C.liftFun ζ.fn z ^ 2 ≤ 1 by nlinarith [hg.1, hg.2]]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc₁.le)]
    exact (by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] :
      _ = c₁⁻¹ * (c₁ * _)).trans_le (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)))

private def chartLocMetricCut (C : BundleChart h hσ) (p q : ℕ) (ζ : ChartBump C) :
    KahlerBundleForm h hσ p q →ₗ[ℂ] 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q) where
  toFun u := schwartzOfSmoothCompact
    (fun x ↦ ζ.fn x • bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u.toForm x))
    (ζ.smul_cd (((ContinuousLinearMap.restrictScalarsL ℂ (TypeFormFiber d p q) (TypeFormFiber d p q)
      ℝ ℝ).contDiff.comp_contDiffOn (contDiffOn_bundleMetricOp C.hσ_U C.hw_sm p q)).clm_apply
      (C.contDiffOn_chartCoord u.toForm)))
    (hasCompactSupport_of_zero_imp' ζ.comp fun _ h0 ↦ by simp [h0])
  map_add' _ _ := by ext x; simp [schwartzOfSmoothCompact_apply, map_add, smul_add]
  map_smul' c _ := by ext x; simp [schwartzOfSmoothCompact_apply, map_smul, smul_comm (ζ.fn x) c]

private def chartLocMetricH0 (C : BundleChart h hσ) (p q : ℕ) (ζ : ChartBump C)
    (hζ_bd : ∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1) :
    H0 (KahlerBundleForm h hσ p q) →L[ℂ] H^{0}(CoordinateSpace (2 * d), TypeFormFiber d p q) := by
  let raw := chartLocMetricCut C p q ζ
  have hbd_ex : ∃ M ≥ (0 : ℝ), ∀ u : KahlerBundleForm h hσ p q,
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (raw u)‖ ≤ M * ‖u‖ := by
    obtain ⟨M₁, hM₁, hup⟩ := chartLocCut_L2_upper C p q ζ hζ_bd
    obtain ⟨MH, hMH, hHbd⟩ := exists_norm_le_on_compact ζ.comp
      ((contDiffOn_bundleMetricOp C.hσ_U C.hw_sm p q).continuousOn.mono ζ.sub)
    refine ⟨MH * M₁, mul_nonneg hMH hM₁, fun u ↦ ?_⟩
    have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (raw u)‖ ^ 2 ≤
        (MH * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (chartLocCut C p q ζ u)‖) ^ 2 := by
      rw [mul_pow, norm_toBessel_zero_sq, norm_toBessel_zero_sq, ← integral_const_mul]
      refine integral_mono ((raw u).memLp 2 volume).norm.integrable_sq
        (((chartLocCut C p q ζ u).memLp 2 volume).norm.integrable_sq.const_mul _) fun x ↦ ?_
      rw [show chartLocCut C p q ζ u x = ζ.fn x • C.chartCoord u.toForm x from
          schwartzOfSmoothCompact_apply _ _ ζ.comp.smul_right x,
        show raw u x = ζ.fn x • bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord u.toForm x) from
          schwartzOfSmoothCompact_apply _ _ (hasCompactSupport_of_zero_imp' ζ.comp fun _ h0 ↦ by
            simp [h0]) x]
      by_cases hx : x ∈ tsupport ζ.fn
      · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (by
          rw [norm_smul, norm_smul]
          exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hHbd x hx) (norm_nonneg _))) (norm_nonneg _)).trans
            (le_of_eq (by ring)) : ‖ζ.fn x • bundleMetricOp C.hσ_U C.wtU p q x _‖ ≤
              MH * ‖ζ.fn x • C.chartCoord u.toForm x‖) 2
      · simp [image_eq_zero_of_notMem_tsupport hx]
    exact (nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)).trans
      ((mul_le_mul_of_nonneg_left (hup u) hMH).trans (by rw [mul_assoc]))
  exact (LinearMap.mkContinuous ((SchwartzMap.toBesselPotentialSpaceCLM 0 2).toLinearMap.comp raw)
    hbd_ex.choose hbd_ex.choose_spec.2).fromCompletion

private lemma chartLocMetricH0_coe_toLp (C : BundleChart h hσ) (p q : ℕ) (ζ : ChartBump C)
    (hζ_bd : ∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1) (w : KahlerBundleForm h hσ p q) :
    (chartLocMetricH0 C p q ζ hζ_bd (w : H0 (KahlerBundleForm h hσ p q))).toLp =ᵐ[volume]
      fun x ↦ ζ.fn x • bundleMetricOp C.hσ_U C.wtU p q x (C.chartCoord w.toForm x) := by
  rw [show chartLocMetricH0 C p q ζ hζ_bd (w : H0 (KahlerBundleForm h hσ p q)) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 (chartLocMetricCut C p q ζ w) by
    dsimp only [chartLocMetricH0]; rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  exact ((chartLocMetricCut C p q ζ w).coeFn_toLp 2 volume).mono fun x hx ↦ hx.trans
    (schwartzOfSmoothCompact_apply _ _ (hasCompactSupport_of_zero_imp' ζ.comp fun _ h0 ↦ by
      simp [h0]) x)

private lemma continuous_weighted_integral_toLp (C : BundleChart h hσ) (p q : ℕ) (ζ : ChartBump C)
    (hζ_bd : ∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1) {ψ : CoordinateSpace (2 * d) → TypeFormFiber d p q}
    (hψ_cont : Continuous ψ) (hψ_comp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ chartDom C.cod) :
    Continuous fun w : H0 (KahlerBundleForm h hσ p q) ↦
      ∫ x, inner ℂ (ψ x) ((chartLocMetricH0 C p q ζ hζ_bd w).toLp x) *
        (kahlerVolDensity C.hσ_U x : ℂ) := by
  let ρψ : CoordinateSpace (2 * d) → TypeFormFiber d p q := fun x ↦ kahlerVolDensity C.hσ_U x • ψ x
  have hρψ_mem : MemLp ρψ 2 (volume : Measure (CoordinateSpace (2 * d))) :=
    (continuous_of_continuousOn_zero_outside (isOpen_chartDom C.cod) hψ_comp hψ_sub
      ((contDiffOn_kahlerVolDensity C.hσ_U).continuousOn.smul hψ_cont.continuousOn)
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]).memLp_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp' hψ_comp fun _ h0 ↦ by simp [h0])
  rw [show (fun w : H0 (KahlerBundleForm h hσ p q) ↦ ∫ x, inner ℂ (ψ x)
        ((chartLocMetricH0 C p q ζ hζ_bd w).toLp x) * (kahlerVolDensity C.hσ_U x : ℂ)) =
      fun w ↦ inner ℂ (hρψ_mem.toLp ρψ) (BesselPotentialSpace.toLpₗᵢ _ _ 0 2
        (chartLocMetricH0 C p q ζ hζ_bd w)) from funext fun w ↦ by
    rw [L2.inner_def]; refine integral_congr_ae (hρψ_mem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, BesselPotentialSpace.toLpₗᵢ_apply]; dsimp only [ρψ]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, mul_comm]; rfl]
  exact continuous_const.inner ((BesselPotentialSpace.toLpₗᵢ _ _ 0 2).continuous.comp
    (chartLocMetricH0 C p q ζ hζ_bd).continuous)

private lemma inner_smulBundleForm_eq_integral_chartLocMetricH0 (C : BundleChart h hσ) (p q : ℕ)
    (ζ θ : ChartBump C) (hζ_bd : ∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1)
    (hθ_int : tsupport θ.fn ⊆ interior {x | ζ.fn x = 1}) (φ : KahlerBundleForm h hσ p q)
    (w : H0 (KahlerBundleForm h hσ p q)) :
    inner ℂ ((KahlerBundleForm.ofForm (h := h) (hσ := hσ) (θ.liftSmul φ.toForm)) :
        H0 (KahlerBundleForm h hσ p q)) w =
      ∫ x, inner ℂ (θ.fn x • C.chartCoord φ.toForm x)
        ((chartLocMetricH0 C p q ζ hζ_bd w).toLp x) * (kahlerVolDensity C.hσ_U x : ℂ) := by
  induction w using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_weighted_integral_toLp C p q ζ hζ_bd
        (θ.smul_cd (C.contDiffOn_chartCoord φ.toForm)).continuous θ.comp.smul_right
        ((tsupport_smul_subset_left θ.fn _).trans θ.sub))
  | ih v =>
    rw [UniformSpace.Completion.inner_coe, KahlerBundleForm.inner_def,
      KahlerBundleForm.toForm_ofForm, ChartBump.liftSmul,
      ← C.extendFromChart_smul_chartCoord θ.sm θ.comp θ.sub φ.toForm,
      C.bundleL2Inner_extendFromChart_left]
    refine integral_congr_ae ((chartLocMetricH0_coe_toLp C p q ζ hζ_bd v).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only
    by_cases hxt : x ∈ tsupport θ.fn
    · rw [interior_subset (hθ_int hxt), one_smul, bundleMetricOp_selfAdjoint C.hσ_U C.wtU p q
        (θ.sub hxt)]
    · simp [image_eq_zero_of_notMem_tsupport hxt]

private lemma inner_dolbeaultLaplacian_shift_extendFromChart_eq (C : BundleChart h hσ) (p q : ℕ)
    (ζ : ChartBump C) (hζ_bd : ∀ x, 0 ≤ ζ.fn x ∧ ζ.fn x ≤ 1) (c₀ : ℂ)
    (φ : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q))
    (hφ_comp : HasCompactSupport (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q))
    (hφ_sub : tsupport (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q) ⊆
      interior {x | ζ.fn x = 1}) (w : H0 (KahlerBundleForm h hσ p q)) :
    let hφU : tsupport (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q) ⊆ chartDom C.cod :=
      hφ_sub.trans (interior_subset.trans fun _ hx ↦
        ζ.sub (subset_tsupport ζ.fn (by rw [Function.mem_support, hx]; exact one_ne_zero)))
    let Φ : KahlerBundleForm h hσ p q := KahlerBundleForm.ofForm
      (C.extendFromChart (φ : CoordinateSpace (2 * d) → _) (φ.smooth ⊤) hφ_comp hφU)
    inner ℂ (((dolbeaultLaplacian h hσ p q Φ + c₀ • Φ : KahlerBundleForm h hσ p q) :
        H0 (KahlerBundleForm h hσ p q))) w =
      ∫ x, inner ℂ (secondOrderDiffOp (laplacianPrincipal C.hσ_U)
          (laplacianFirstOp C.hσ_U C.wtU p q)
          (fun y ↦ laplacianZeroOp C.hσ_U C.wtU p q y +
            c₀ • ContinuousLinearMap.id ℂ (TypeFormFiber d p q))
          (φ : CoordinateSpace (2 * d) → TypeFormFiber d p q) x)
        ((chartLocMetricH0 C p q ζ hζ_bd w).toLp x) * (kahlerVolDensity C.hσ_U x : ℂ) := by
  intro hφU Φ
  let A := laplacianPrincipal C.hσ_U; let B := laplacianFirstOp C.hσ_U C.wtU p q
  let C_op := fun y ↦ laplacianZeroOp C.hσ_U C.wtU p q y +
    c₀ • ContinuousLinearMap.id ℂ (TypeFormFiber d p q)
  have hPφ_cont : Continuous (secondOrderDiffOp A B C_op (φ : CoordinateSpace (2 * d) → _)) :=
    continuous_of_continuousOn_zero_outside (isOpen_chartDom C.cod) hφ_comp hφU (by
      rw [show secondOrderDiffOp A B C_op (φ : CoordinateSpace (2 * d) → _) = fun y ↦
          -(∑ j : Fin (2 * d), ∑ k : Fin (2 * d), A y j k •
            (∂_{coordBasis j} (∂_{coordBasis k} φ) y)) +
            (∑ j : Fin (2 * d), B y j (∂_{coordBasis j} φ y)) + C_op y (φ y) from
          funext fun y ↦ secondOrderDiffOp_schwartz A B C_op φ y]
      exact ((continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun k _ ↦
          (contDiffOn_laplacianPrincipal C.hσ_U j k).continuousOn.smul
            (∂_{coordBasis j} (∂_{coordBasis k} φ)).continuous.continuousOn).neg.add
        (continuousOn_finsetSum _ fun j _ ↦
          (contDiffOn_laplacianFirstOp C.hσ_U C.hw_sm C.hw_pos p q j).continuousOn.clm_apply
            (∂_{coordBasis j} φ).continuous.continuousOn)).add
        (((contDiffOn_laplacianZeroOp C.hσ_U C.hw_sm C.hw_pos p q).continuousOn.add
          continuousOn_const).clm_apply φ.continuous.continuousOn))
      fun _ hy ↦ secondOrderDiffOp_eq_zero_of_notMem_tsupport A B C_op hy
  have hPφ_tsupp : tsupport (secondOrderDiffOp A B C_op (φ : CoordinateSpace (2 * d) → _)) ⊆
      tsupport (φ : CoordinateSpace (2 * d) → _) := closure_minimal (fun _ hx ↦ by
    by_contra hnot; exact hx (secondOrderDiffOp_eq_zero_of_notMem_tsupport A B C_op hnot))
    isClosed_closure
  induction w using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_weighted_integral_toLp C p q ζ hζ_bd hPφ_cont
        (hasCompactSupport_of_tsupport_subset' hφ_comp hPφ_tsupp) (hPφ_tsupp.trans hφU))
  | ih v =>
    rw [UniformSpace.Completion.inner_coe, KahlerBundleForm.inner_def]
    obtain ⟨hK_comp, _⟩ := C.isCompact_and_subset_chartImage hφ_comp hφU
    rw [C.bundleL2Inner_eq_integral_of_zero_outside _ v.toForm hφ_comp hφU fun z hz ↦
      bundlePointwiseInner_eq_zero_of_localForm_zero fun j hj ↦ by
        have h0_open : ∀ (i : L.ι) (y : M) (hi : y ∈ L.cover i),
            y ∈ (C.chartImage (tsupport (φ : CoordinateSpace (2 * d) → _)))ᶜ →
            (Φ.toForm.localForm i).1.1 ⟨y, trivial, hi⟩ = 0 := fun i _ hi hy ↦
          C.extendFromChart_eq_zero_of_notMem _ (φ.smooth ⊤) hφ_comp hφU i hi hy
        rw [KahlerBundleForm.toForm_add, KahlerBundleForm.toForm_smul, toForm_dolbeaultLaplacian]
        ext u; change ((dolbeaultLaplacianBundle h hσ p q Φ.toForm).localForm j).1.1 _ u +
          c₀ * (Φ.toForm.localForm j).1.1 ⟨z, trivial, hj⟩ u = 0
        rw [BundleChart.dolbeaultLaplacianBundle_eq_zero_of_eq_zero_nhds (h := h) (hσ := hσ)
          hK_comp.isClosed.isOpen_compl h0_open j hj hz, h0_open j z hj hz]; simp]
    refine integral_congr_ae ((chartLocMetricH0_coe_toLp C p q ζ hζ_bd v).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only
    have hΦ_coord : C.chartCoord Φ.toForm = (φ : CoordinateSpace (2 * d) → _) :=
      funext fun y ↦ C.chartCoord_extendFromChart _ (φ.smooth ⊤) hφ_comp hφU y
    by_cases hxt : x ∈ tsupport (φ : CoordinateSpace (2 * d) → _)
    · rw [interior_subset (hφ_sub hxt), one_smul, bundleMetricOp_selfAdjoint C.hσ_U C.wtU p q
        (hφU hxt), show C.chartCoord (dolbeaultLaplacian h hσ p q Φ + c₀ • Φ).toForm x =
            secondOrderDiffOp A B C_op (φ : CoordinateSpace (2 * d) → _) x by
          rw [KahlerBundleForm.toForm_add, KahlerBundleForm.toForm_smul, toForm_dolbeaultLaplacian,
            C.chartCoord_add, C.chartCoord_smul, C.chartCoord_dolbeaultLaplacianBundle _ (hφU hxt),
            hΦ_coord, secondOrderDiffOp_schwartz, secondOrderDiffOp_schwartz]
          simp only [A, B, C_op, add_apply, smul_apply, ContinuousLinearMap.id_apply]; abel]
    · rw [show C.chartCoord (dolbeaultLaplacian h hσ p q Φ + c₀ • Φ).toForm x = 0 by
          by_cases hxU : x ∈ chartDom C.cod
          · rw [KahlerBundleForm.toForm_add, KahlerBundleForm.toForm_smul,
              toForm_dolbeaultLaplacian, C.chartCoord_add, C.chartCoord_smul,
              C.chartCoord_dolbeaultLaplacianBundle _ hxU, hΦ_coord,
              secondOrderDiffOp_eq_zero_of_notMem_tsupport _ _ _ hxt,
              image_eq_zero_of_notMem_tsupport hxt, smul_zero, add_zero]
          · exact C.chartCoord_of_notMem _ hxU,
        secondOrderDiffOp_eq_zero_of_notMem_tsupport A B C_op hxt, map_zero, inner_zero_left,
        inner_zero_left]

private lemma norm_firstOrderOp_extendInv_le_H1 (C : BundleChart h hσ) {p q p' q' : ℕ}
    (η : ChartBump C) (P : KahlerBundleForm h hσ p q → KahlerBundleForm h hσ p' q')
    (D : CoordinateSpace (2 * d) → Fin (2 * d) → (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p' q'))
    (Z : CoordinateSpace (2 * d) → (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p' q'))
    (hD_cont : ∀ r, ContinuousOn (fun x ↦ D x r) (chartDom C.cod))
    (hZ_cont : ContinuousOn Z (chartDom C.cod))
    (hP_coord : ∀ (v : KahlerBundleForm h hσ p q) {x}, x ∈ chartDom C.cod →
      C.chartCoord (P v).toForm x =
        (∑ r : Fin (2 * d), D x r (lineDeriv ℝ (C.chartCoord v.toForm) x (coordBasis r))) +
        Z x (C.chartCoord v.toForm x))
    (hP_loc : ∀ (φ : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q)) {z},
      z ∉ C.chartImage (tsupport η.fn) →
      bundlePointwiseInner h hσ (P (KahlerBundleForm.ofForm (η.extendInv p q φ))).toForm
        (P (KahlerBundleForm.ofForm (η.extendInv p q φ))).toForm z = 0) :
    ∃ M ≥ (0 : ℝ), ∀ φ : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q),
      ‖P (KahlerBundleForm.ofForm (η.extendInv p q φ))‖ ≤
        M * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
  let T : CoordinateSpace (2 * d) → (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q) :=
    fun x ↦ η.fn x • bundleMetricOpInv C.hσ_U C.wtU p q x
  have hT_sm := η.smul_cd (contDiffOn_bundleMetricOpInv C.hσ_U C.hw_sm C.hw_pos p q)
  obtain ⟨MT, hMT, hT_bd⟩ := exists_norm_le_on_compact η.comp hT_sm.continuous.continuousOn
  choose MDT hMDT hDT_bd using fun r : Fin (2 * d) ↦ exists_norm_le_on_compact η.comp
    (show ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ T x (coordBasis r)) by
      rw [show (fun x ↦ lineDeriv ℝ T x (coordBasis r)) = fun x ↦ fderiv ℝ T x (coordBasis r) from
        funext fun x ↦ (hT_sm.differentiable (by simp) x).lineDeriv_eq_fderiv]
      exact (hT_sm.fderiv_right (by simp)).clm_apply contDiff_const).continuous.continuousOn
  choose MD hMD hD_bd using fun r : Fin (2 * d) ↦
    exists_norm_le_on_compact η.comp ((hD_cont r).mono η.sub)
  obtain ⟨MZ, hMZ, hZ_bd⟩ := exists_norm_le_on_compact η.comp (hZ_cont.mono η.sub)
  let Ma := (∑ r : Fin (2 * d), MD r * (MDT r + MT)) + MZ * MT
  obtain ⟨_, _, c₂, hc₂, hHbd⟩ := exists_bundleMetricOp_bounds_on_compact C.hσ_U C.hw_sm C.hw_pos
    p' q' η.comp η.sub
  refine ⟨Real.sqrt (c₂ * (Ma ^ 2 * ((2 * d : ℕ) + 1 : ℝ) *
      (1 + ((2 * d : ℕ) : ℝ) * (2 * π) ^ 2))), Real.sqrt_nonneg _, fun φ ↦ ?_⟩
  let v : KahlerBundleForm h hσ p q := KahlerBundleForm.ofForm (η.extendInv p q φ)
  have hv_coord : C.chartCoord v.toForm = fun y ↦ T y (φ y) := funext fun y ↦ by
    rw [KahlerBundleForm.toForm_ofForm, ChartBump.extendInv, C.chartCoord_extendFromChart]; rfl
  have hzeroC : ∀ x ∉ tsupport η.fn, C.chartCoord (P v).toForm x = 0 := fun x hx ↦ by
    by_cases hxU : x ∈ chartDom C.cod
    · rw [hP_coord v hxU, hv_coord]; dsimp only
      rw [show T x (φ x) = 0 by simp [T, image_eq_zero_of_notMem_tsupport hx], map_zero, add_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Filter.EventuallyEq.lineDeriv_eq (Filter.Eventually.mono
          (η.comp.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
            simp [T, image_eq_zero_of_notMem_tsupport hy] :
            (fun y ↦ T y (φ y)) =ᶠ[𝓝 x] fun _ ↦ (0 : TypeFormFiber d p q)),
        ((hasFDerivAt_const (0 : TypeFormFiber d p q) x).hasLineDerivAt _).lineDeriv,
        zero_apply, map_zero]
    · exact C.chartCoord_of_notMem _ hxU
  have hpt : ∀ x, ‖C.chartCoord (P v).toForm x‖ ≤
      Ma * (‖φ x‖ + ∑ s : Fin (2 * d), ‖(∂_{coordBasis s} φ) x‖) := fun x ↦ by
    by_cases hx : x ∈ tsupport η.fn
    · rw [hP_coord v (η.sub hx), hv_coord]
      have hterm1 := norm_sum_dirOp_lineDeriv_le hT_sm (D x) hMT hMD hMDT (hT_bd x hx)
        (fun r ↦ hD_bd r x hx) (fun r ↦ hDT_bd r x hx) φ
      have h1 : ‖Z x (T x (φ x))‖ ≤ MZ * MT * ‖φ x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul (hZ_bd x hx) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hT_bd x hx) (norm_nonneg _))) (norm_nonneg _) hMZ).trans
            (by rw [mul_assoc])
      have hs_nn : 0 ≤ ∑ s : Fin (2 * d), ‖(∂_{coordBasis s} φ) x‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      exact (norm_add_le _ _).trans (by dsimp only [Ma]; nlinarith [mul_nonneg hMZ hMT, hs_nn])
    · rw [hzeroC x hx, norm_zero]
      exact mul_nonneg (add_nonneg (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (hMD r) (add_nonneg (hMDT r) hMT)) (mul_nonneg hMZ hMT))
        (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)]
    exact (norm_sq_le_mul_integral_chartCoord C (P v) η.comp η.sub (fun x hx w ↦ (hHbd x hx w).2)
      (fun z hz ↦ hP_loc φ hz) hzeroC).trans
      ((mul_le_mul_of_nonneg_left (integral_norm_sq_le_H1_of_pointwise
        (continuous_of_continuousOn_zero_outside (isOpen_chartDom C.cod) η.comp η.sub
          (C.contDiffOn_chartCoord (P v).toForm).continuousOn hzeroC)
        (hasCompactSupport_of_zero_outside_compact η.comp hzeroC) φ hpt) hc₂.le).trans
        (le_of_eq (by ring))))

private lemma norm_inner_dolbeaultLaplacian_le (p q : ℕ) (u v : KahlerBundleForm h hσ p q)
    {C_db C_adj : ℝ} (hC_adj : 0 ≤ C_adj) {N : ℝ} (hN : 0 ≤ N)
    (hdb : ‖delBarKahler h hσ p q v‖ ≤ C_db * N)
    (hadj : ∀ (q' : ℕ) (hq : q = q' + 1), ‖delBarAdjKahler h hσ p q' (hq ▸ v)‖ ≤ C_adj * N) :
    ‖inner ℂ (dolbeaultLaplacian h hσ p q u) v‖ ≤
      ((C_db + C_adj) * ‖EnergySpace.toEnergy (hSymm := dolbeaultLaplacian_symm h hσ p q)
        (hNonneg := dolbeaultLaplacian_nonneg h hσ p q) u‖) * N := by
  let Eu := ‖EnergySpace.toEnergy (hSymm := dolbeaultLaplacian_symm h hσ p q)
    (hNonneg := dolbeaultLaplacian_nonneg h hσ p q) u‖
  have hE : Eu ^ 2 = (inner ℂ (dolbeaultLaplacian h hσ p q u) u).re + ‖u‖ ^ 2 :=
    EnergySpace.norm_sq_eq _
  have hEnn : 0 ≤ Eu := norm_nonneg _
  have hle_E : ∀ {a : ℝ}, 0 ≤ a → a ^ 2 ≤ Eu ^ 2 → a ≤ Eu :=
    fun _ hsq ↦ nonneg_le_nonneg_of_sq_le_sq hEnn (by simpa only [sq] using hsq)
  cases q with
  | zero =>
    have hpair : ∀ w, inner ℂ (dolbeaultLaplacian h hσ p 0 u) w =
        inner ℂ (delBarKahler h hσ p 0 u) (delBarKahler h hσ p 0 w) := fun w ↦ by
      rw [dolbeaultLaplacian_zero_apply, ← inner_conj_symm, ← delBarKahler_adjoint, inner_conj_symm]
    have hdb_u : ‖delBarKahler h hσ p 0 u‖ ≤ Eu := hle_E (norm_nonneg _) (by
      have hre := congrArg Complex.re (hpair u); rw [inner_self_re_eq_norm_sq'] at hre
      linarith [hE, sq_nonneg ‖u‖])
    rw [hpair v]
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) (delBarKahler h hσ p 0 u)
      (delBarKahler h hσ p 0 v)).trans (mul_le_mul hdb_u hdb (norm_nonneg _) hEnn)
    nlinarith [mul_nonneg hC_adj (mul_nonneg hEnn hN)]
  | succ q' =>
    have hpair : ∀ w, inner ℂ (dolbeaultLaplacian h hσ p (q' + 1) u) w =
        inner ℂ (delBarAdjKahler h hσ p q' u) (delBarAdjKahler h hσ p q' w) +
        inner ℂ (delBarKahler h hσ p (q' + 1) u) (delBarKahler h hσ p (q' + 1) w) := fun w ↦ by
      rw [dolbeaultLaplacian_succ_apply, inner_add_left, delBarKahler_adjoint]
      congr 1; rw [← inner_conj_symm, ← delBarKahler_adjoint, inner_conj_symm]
    have hre : (inner ℂ (dolbeaultLaplacian h hσ p (q' + 1) u) u).re =
        ‖delBarAdjKahler h hσ p q' u‖ ^ 2 + ‖delBarKahler h hσ p (q' + 1) u‖ ^ 2 := by
      rw [hpair u, Complex.add_re, inner_self_re_eq_norm_sq', inner_self_re_eq_norm_sq']
    have hdb_u : ‖delBarKahler h hσ p (q' + 1) u‖ ≤ Eu := hle_E (norm_nonneg _)
      (by linarith [hE, hre, sq_nonneg ‖u‖, sq_nonneg ‖delBarAdjKahler h hσ p q' u‖])
    have hadj_u : ‖delBarAdjKahler h hσ p q' u‖ ≤ Eu := hle_E (norm_nonneg _)
      (by linarith [hE, hre, sq_nonneg ‖u‖, sq_nonneg ‖delBarKahler h hσ p (q' + 1) u‖])
    rw [hpair v]
    have h1 := (norm_add_le _ _).trans <| add_le_add
      ((norm_inner_le_norm (𝕜 := ℂ) (delBarAdjKahler h hσ p q' u) _).trans
        (mul_le_mul hadj_u (hadj q' rfl) (norm_nonneg _) hEnn))
      ((norm_inner_le_norm (𝕜 := ℂ) (delBarKahler h hσ p (q' + 1) u) _).trans
        (mul_le_mul hdb_u hdb (norm_nonneg _) hEnn))
    linarith

private lemma chart_elliptic_H1_bound (C : BundleChart h hσ) (p q : ℕ)
    {a_loc : ClassicalSymbol (2 * d) (TypeFormFiber d p q) (TypeFormFiber d p q) 2}
    (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport) (η ζ : ChartBump C)
    (ha_quant : ∀ (f : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q)) x,
      quantizeSchwartzValue a_loc.toSymbol.coefficient f x =
        η.fn x • secondOrderDiffOp (laplacianPrincipal C.hσ_U) (laplacianFirstOp C.hσ_U C.wtU p q)
          (laplacianZeroOp C.hσ_U C.wtU p q) (f : CoordinateSpace (2 * d) → _) x)
    (hζ_one : ∀ᶠ y in 𝓝ˢ (tsupport η.fn), ζ.fn y = 1) :
    ∃ M ≥ (0 : ℝ), ∀ u : KahlerBundleForm h hσ p q,
      ‖a_loc.toSymbol.quantizeSobolev ha_supp 1
        (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (chartLocCut C p q ζ u))‖ ≤
        M * ‖EnergySpace.toEnergy (hSymm := dolbeaultLaplacian_symm h hσ p q)
          (hNonneg := dolbeaultLaplacian_nonneg h hσ p q) u‖ := by
  obtain ⟨Cρ, hCρ, hDual⟩ := norm_quantizeSobolev_one_le_of_weighted_inner (isOpen_chartDom C.cod)
    η.comp η.sub ha_supp (contDiffOn_kahlerVolDensity C.hσ_U)
    (fun _ hx ↦ kahlerVolDensity_pos C.hσ_U hx)
  obtain ⟨hK_comp, _⟩ := C.isCompact_and_subset_chartImage η.comp η.sub
  have hext0 : ∀ (q₁ : ℕ) (φ : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q₁)) (i : L.ι) {y : M}
      (hi : y ∈ L.cover i), y ∉ C.chartImage (tsupport η.fn) →
      ((η.extendInv p q₁ φ).localForm i).1.1 ⟨y, trivial, hi⟩ = 0 := fun _ _ i _ hi hy ↦
    C.extendFromChart_eq_zero_of_notMem _ _ _ _ i hi fun hm ↦
      hy (Set.image_mono (Set.image_mono (tsupport_subset_of_zero_imp' fun _ h0 ↦ by simp [h0])) hm)
  obtain ⟨C_db, hC_db, hdb_bd⟩ := norm_firstOrderOp_extendInv_le_H1 C η (delBarKahler h hσ p q)
    (fun _ ↦ delBarTypeDirOp d p q) 0 (fun _ ↦ continuousOn_const) continuousOn_const
    (fun v _ hxU ↦ by rw [toForm_delBarKahler, C.chartCoord_delBarBundle v.toForm hxU]; simp)
    (fun φ _ hz ↦ bundlePointwiseInner_eq_zero_of_localForm_zero fun j hj ↦
      BundleChart.delBarBundle_eq_zero_of_eq_zero_nhds hK_comp.isClosed.isOpen_compl
        (fun i _ hi hy ↦ hext0 q φ i hi hy) j hj hz)
  obtain ⟨C_adj, hC_adj, hadj_bd⟩ : ∃ C_adj ≥ (0 : ℝ), ∀ (q' : ℕ) (hq : q = q' + 1)
      (φ : 𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q)),
      ‖delBarAdjKahler h hσ p q' (hq ▸ KahlerBundleForm.ofForm (η.extendInv p q φ))‖ ≤
        C_adj * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ‖ := by
    cases q with
    | zero => exact ⟨0, le_rfl, fun _ hq _ ↦ by cases hq⟩
    | succ q₀ =>
      obtain ⟨M, hM, hbd⟩ := norm_firstOrderOp_extendInv_le_H1 C η (delBarAdjKahler h hσ p q₀)
        (localDelBarAdjDirOp C.hσ_U p q₀) (localDelBarAdjZeroOp C.hσ_U C.wtU p q₀)
        (fun r ↦ (contDiffOn_localDelBarAdjDirOp C.hσ_U p q₀ r).continuousOn)
        (contDiffOn_localDelBarAdjZeroOp C.hσ_U C.hw_sm C.hw_pos p q₀).continuousOn
        (fun v _ hxU ↦ by rw [toForm_delBarAdjKahler, C.chartCoord_delBarBundleAdj v.toForm hxU])
        (fun φ _ hz ↦ bundlePointwiseInner_eq_zero_of_localForm_zero fun j hj ↦
          BundleChart.delBarBundleAdj_eq_zero_of_eq_zero_nhds (h := h) (hσ := hσ)
            hK_comp.isClosed.isOpen_compl (fun i _ hi hy ↦ hext0 (q₀ + 1) φ i hi hy) j hj hz)
      exact ⟨M, hM, fun q' hq φ ↦ by cases hq; exact hbd φ⟩
  refine ⟨Cρ * (C_db + C_adj), mul_nonneg hCρ (add_nonneg hC_db hC_adj), fun u ↦ ?_⟩
  let f := chartLocCut C p q ζ u
  have hf_eq : ∀ x, quantizeSchwartzValue a_loc.toSymbol.coefficient f x =
      η.fn x • C.chartCoord (dolbeaultLaplacian h hσ p q u).toForm x := fun x ↦ by
    rw [ha_quant f x]; by_cases hx : x ∈ tsupport η.fn
    · rw [secondOrderDiffOp_congr_nhds _ _ _ (Filter.Eventually.mono (nhds_le_nhdsSet hx hζ_one)
          fun y hy ↦ by rw [show f y = ζ.fn y • C.chartCoord u.toForm y from
            schwartzOfSmoothCompact_apply _ _ ζ.comp.smul_right y, hy, one_smul] :
            (f : CoordinateSpace (2 * d) → _) =ᶠ[𝓝 x] C.chartCoord u.toForm),
        ← C.chartCoord_dolbeaultLaplacianBundle u.toForm (η.sub hx), toForm_dolbeaultLaplacian]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hmain := hDual f ((C_db + C_adj) *
      ‖EnergySpace.toEnergy (hSymm := dolbeaultLaplacian_symm h hσ p q)
        (hNonneg := dolbeaultLaplacian_nonneg h hσ p q) u‖)
    (mul_nonneg (add_nonneg hC_db hC_adj) (norm_nonneg _))
    (fun x hx ↦ by rw [ha_quant f x, image_eq_zero_of_notMem_tsupport hx, zero_smul])
    fun φ _ _ ↦ by
      let v : KahlerBundleForm h hσ p q := KahlerBundleForm.ofForm (η.extendInv p q φ)
      rw [show ∫ x, inner ℂ (quantizeSchwartzValue a_loc.toSymbol.coefficient f x) (φ x) *
            (kahlerVolDensity C.hσ_U x : ℂ) = inner ℂ (dolbeaultLaplacian h hσ p q u) v by
        rw [KahlerBundleForm.inner_def, KahlerBundleForm.toForm_ofForm, ChartBump.extendInv,
          C.bundleL2Inner_extendFromChart_right]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [hf_eq x]
        by_cases hx : x ∈ tsupport η.fn
        · rw [bundleMetricOp_selfAdjoint C.hσ_U C.wtU p q (η.sub hx)]
          simp only [map_smul, bundleMetricOp_bundleMetricOpInv C.hσ_U C.hw_pos p q (η.sub hx),
            RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right,
            RCLike.conj_ofReal]
        · simp [image_eq_zero_of_notMem_tsupport hx]]
      exact norm_inner_dolbeaultLaplacian_le p q u v hC_adj (norm_nonneg _)
        (hdb_bd φ) (fun q' hq ↦ hadj_bd q' hq φ)
  linarith [mul_assoc Cρ (C_db + C_adj)
    ‖EnergySpace.toEnergy (hSymm := dolbeaultLaplacian_symm h hσ p q)
      (hNonneg := dolbeaultLaplacian_nonneg h hσ p q) u‖]

omit [T2Space M] [NeZero d] in
private lemma exists_finite_bundleChart_cover (h : HermitianLineMetric L)
    (hσ : σ.IsKahler (Fin d → ℂ)) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → BundleChart h hσ) (χ : ∀ i, ChartBump (C i)),
      (∀ i x, 0 ≤ (χ i).fn x ∧ (χ i).fn x ≤ 1) ∧
      (∀ z : M, ∃ i : ι, (C i).liftFun (χ i).fn z = 1) := by
  have hpt : ∀ z : M, ∃ (C : BundleChart h hσ) (χ : ChartBump C),
      (∀ x, 0 ≤ χ.fn x ∧ χ.fn x ≤ 1) ∧ z ∈ interior {w : M | C.liftFun χ.fn w = 1} := fun z ↦ by
    obtain ⟨idx, hidx⟩ := L.exists_mem_cover z
    let C : BundleChart h hσ := ⟨z, idx, hidx⟩
    obtain ⟨χ, hχ_bd, hχ_one⟩ := ChartBump.exists_one_nhds (C := C) isCompact_singleton
      (Set.singleton_subset_iff.mpr C.coordBase_mem)
    refine ⟨C, χ, hχ_bd, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [C.dom.isOpen.mem_nhds C.base_mem_W_M,
      ((coordToComplex d).symm.continuous.continuousAt.comp
        (C.chart.continuousAt (mem_chart_source (Fin d → ℂ) z))).eventually
          (nhds_le_nhdsSet (Set.mem_singleton C.coordBase) hχ_one)] with w hwW hw1
    rw [C.liftFun_of_mem χ.fn hwW]; exact hw1
  choose Cz χz hχz_bd hχz_int using hpt
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : M ↦ interior {w : M | (Cz z).liftFun (χz z).fn w = 1}) (fun _ ↦ isOpen_interior)
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hχz_int z⟩
  refine ⟨{z // z ∈ s}, inferInstance, fun i ↦ Cz i.1, fun i ↦ χz i.1, fun i ↦ hχz_bd i.1,
    fun z ↦ ?_⟩
  obtain ⟨z₀, hz₀s, hz₀⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ z))
  exact ⟨⟨z₀, hz₀s⟩, interior_subset hz₀⟩

/-- **Rellich compactness of the Dolbeault energy inclusion**: on a compact Hausdorff
positive-dimensional Kähler manifold `(M, σ)` with a Hermitian holomorphic line bundle `(L, h)`,
the canonical inclusion `H¹(Δ_{∂̄_L}) → H⁰(M, Λ^{p, q} ⊗ L)` is a compact operator. -/
theorem isCompactOperator_energyInclusion_dolbeault (h : HermitianLineMetric L)
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) :
    IsCompactOperator (energyInclusion (dolbeaultLaplacian h hσ p q)
      (dolbeaultLaplacian_symm h hσ p q) (dolbeaultLaplacian_nonneg h hσ p q)) := by
  obtain ⟨ι, _, C, χb, _, hcov⟩ := exists_finite_bundleChart_cover h hσ
  let χ : ι → 𝓢(CoordinateSpace (2 * d), ℂ) := fun i ↦ (χb i).schwartz
  have hχ_comp : ∀ i, HasCompactSupport (χ i : CoordinateSpace (2 * d) → ℂ) := fun i ↦
    hasCompactSupport_of_tsupport_subset' (χb i).comp
      (tsupport_realSchwartz (χb i).fn (χb i).sm (χb i).comp)
  have hχ_sub : ∀ i, tsupport (χ i : CoordinateSpace (2 * d) → ℂ) ⊆ chartDom (C i).cod := fun i ↦
    (tsupport_realSchwartz (χb i).fn (χb i).sm (χb i).comp).trans (χb i).sub
  choose χ' _ _ hχ'1 using fun i : ι ↦
    exists_schwartz_bump_eq_one_nhds (isOpen_chartDom (C i).cod) (hχ_comp i) (hχ_sub i)
  have hχ' : ∀ i x, χ' i x * χ i x = χ i x := fun i x ↦ by
    by_cases hx : x ∈ tsupport (χ i : CoordinateSpace (2 * d) → ℂ)
    · rw [(hχ'1 i).self_of_nhdsSet x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  choose a a_loc ηf ha_ell ha_supp hη_sm hη_comp hη_sub _ hη_one _ h_eq ha_quant using fun i : ι ↦
    exists_global_elliptic_extension (V := TypeFormFiber d p q) (isOpen_chartDom (C i).cod)
      (contDiffOn_laplacianPrincipal (C i).hσ_U)
      (contDiffOn_laplacianFirstOp (C i).hσ_U (C i).hw_sm (C i).hw_pos p q)
      (contDiffOn_laplacianZeroOp (C i).hσ_U (C i).hw_sm (C i).hw_pos p q)
      (fun _ hx _ hξ ↦ laplacianPrincipal_pos (C i).hσ_U hx hξ) (hχ_comp i) (hχ_sub i)
  let η : ∀ i : ι, ChartBump (C i) := fun i ↦ ⟨ηf i, hη_sm i, hη_comp i, hη_sub i⟩
  choose ζ hζ_bd hζ_one using fun i : ι ↦ ChartBump.exists_one_nhds (η i).comp (η i).sub
  let locCut : ι → KahlerBundleForm h hσ p q →ₗ[ℂ]
      𝓢(CoordinateSpace (2 * d), TypeFormFiber d p q) := fun i ↦ chartLocCut (C i) p q (ζ i)
  have hL2Lower : ∃ c > (0 : ℝ), ∀ u : KahlerBundleForm h hσ p q, c * ‖u‖ ^ 2 ≤
      ∑ i : ι, ‖BesselPotentialSpace.smulLeftCLM 0 (χ i)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u))‖ ^ 2 := by
    choose _ _ c₂ hc₂ hbd using fun i : ι ↦ exists_bundleMetricOp_bounds_on_compact
      (C i).hσ_U (C i).hw_sm (C i).hw_pos p q (χb i).comp (χb i).sub
    let Cmax : ℝ := 1 + ∑ i : ι, c₂ i
    have hCmax_pos : 0 < Cmax := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hc₂ i).le]
    refine ⟨Cmax⁻¹, inv_pos.mpr hCmax_pos, fun u ↦ ?_⟩
    let liftSmul : ι → KahlerBundleForm h hσ p q :=
      fun i ↦ KahlerBundleForm.ofForm ((χb i).liftSmul u.toForm)
    have hterm_le : ∀ i : ι, ‖liftSmul i‖ ^ 2 ≤ c₂ i * ‖BesselPotentialSpace.smulLeftCLM 0 (χ i)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u))‖ ^ 2 := fun i ↦ by
      obtain ⟨hcoord_eq, hzeroM⟩ := chartBump_liftSmul_coord_and_zero (χb i) u.toForm
      let φS := schwartzOfSmoothCompact (fun x ↦ (χb i).fn x • (C i).chartCoord u.toForm x)
        ((χb i).smul_cd ((C i).contDiffOn_chartCoord u.toForm)) (χb i).comp.smul_right
      rw [smulLeftCLM_toBessel_eq 0 (χ i) (locCut i u) φS fun x ↦ by
          rw [show φS x = (χb i).fn x • (C i).chartCoord u.toForm x from
              schwartzOfSmoothCompact_apply _ _ (χb i).comp.smul_right x,
            show locCut i u x = (ζ i).fn x • (C i).chartCoord u.toForm x from
              schwartzOfSmoothCompact_apply _ _ (ζ i).comp.smul_right x,
            show χ i x = ((χb i).fn x : ℂ) from (χb i).schwartz_apply x]
          by_cases hx : x ∈ tsupport (χ i : CoordinateSpace (2 * d) → ℂ)
          · rw [(hζ_one i).self_of_nhdsSet x (subset_tsupport (η i).fn (by
              change ηf i x ≠ 0; rw [(hη_one i).self_of_nhdsSet x hx]; exact one_ne_zero)),
              one_smul, Complex.coe_smul]
          · have h0r : (χb i).fn x = 0 := Complex.ofReal_eq_zero.mp (by
              simpa [χ, ChartBump.schwartz_apply] using image_eq_zero_of_notMem_tsupport hx)
            simp [h0r],
        norm_toBessel_zero_sq, show ∫ x, ‖φS x‖ ^ 2 =
          ∫ x, ‖(C i).chartCoord (liftSmul i).toForm x‖ ^ 2 from integral_congr_ae (.of_forall
            fun x ↦ by dsimp only; rw [KahlerBundleForm.toForm_ofForm, hcoord_eq x,
              schwartzOfSmoothCompact_apply])]
      exact norm_sq_le_mul_integral_chartCoord (C i) (liftSmul i) (χb i).comp (χb i).sub
        (fun x hx v ↦ (hbd i x hx v).2) hzeroM fun x hx ↦ by
          rw [KahlerBundleForm.toForm_ofForm, hcoord_eq x]
          simp [image_eq_zero_of_notMem_tsupport hx]
    have hnorm_le_sum : ‖u‖ ^ 2 ≤ ∑ i : ι, ‖liftSmul i‖ ^ 2 := by
      simp_rw [fun i : ι ↦ (inner_self_re_eq_norm_sq' (liftSmul i)).symm,
        KahlerBundleForm.inner_def, bundleL2Inner_re]
      rw [← inner_self_re_eq_norm_sq' u, KahlerBundleForm.inner_def, bundleL2Inner_re,
        ← integralTopForm_vol_sum hσ Finset.univ _ fun i _ ↦
          contMDiff_re_bundlePointwiseInner h hσ _ _]
      refine integralTopForm_vol_le_of_le hσ (contMDiff_re_bundlePointwiseInner h hσ u.toForm _)
        (contMDiff_finset_sum Finset.univ _ fun i _ ↦
          contMDiff_re_bundlePointwiseInner h hσ _ _) fun z ↦ ?_
      obtain ⟨i₀, hi₀⟩ := hcov z
      simp_rw [liftSmul, KahlerBundleForm.toForm_ofForm, bundlePointwiseInner_liftSmul_self_re,
        ← Finset.sum_mul]
      have hge1 : 1 ≤ ∑ i : ι, ((C i).liftFun (χb i).fn z) ^ 2 := by
        rw [show (1 : ℝ) = ((C i₀).liftFun (χb i₀).fn z) ^ 2 by rw [hi₀]; norm_num]
        exact Finset.single_le_sum (f := fun i : ι ↦ ((C i).liftFun (χb i).fn z) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      nlinarith [bundlePointwiseInner_self_re_nonneg h hσ u.toForm z, hge1]
    have hsum_le : ‖u‖ ^ 2 ≤ Cmax * ∑ i : ι, ‖BesselPotentialSpace.smulLeftCLM 0 (χ i)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (locCut i u))‖ ^ 2 :=
      hnorm_le_sum.trans ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (by have := Finset.single_le_sum (f := c₂) (fun j _ ↦ (hc₂ j).le) (Finset.mem_univ i)
              linarith) (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hCmax_pos.le)).trans
      (by rw [← mul_assoc, inv_mul_cancel₀ hCmax_pos.ne', one_mul])
  exact isCompactOperator_energyInclusion_of_elliptic_charts
    (dolbeaultLaplacian h hσ p q) (dolbeaultLaplacian_symm h hσ p q)
    (dolbeaultLaplacian_nonneg h hσ p q) locCut χ χ' hχ_comp hχ' a a_loc ha_ell ha_supp h_eq
    hL2Lower (fun i ↦ chartLocCut_L2_upper (C i) p q (ζ i) (hζ_bd i))
    (fun i ↦ chart_elliptic_H1_bound (C i) p q (ha_supp i) (η i) (ζ i) (ha_quant i) (hζ_one i))

private lemma weak_dolbeault_elliptic_regularity_shift (h : HermitianLineMetric L)
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (c₀ : ℂ)
    (u₀ : H0 (KahlerBundleForm h hσ p q)) (f : KahlerBundleForm h hσ p q)
    (hWeak : ∀ φ : KahlerBundleForm h hσ p q,
      inner ℂ (((dolbeaultLaplacian h hσ p q φ + c₀ • φ : KahlerBundleForm h hσ p q) :
          H0 (KahlerBundleForm h hσ p q))) u₀ =
        inner ℂ (φ : H0 (KahlerBundleForm h hσ p q)) (f : H0 (KahlerBundleForm h hσ p q))) :
    ∃ u : KahlerBundleForm h hσ p q, (u : H0 (KahlerBundleForm h hσ p q)) = u₀ := by
  obtain ⟨ι, _, C, χb, hχb_bd, hcov⟩ := exists_finite_bundleChart_cover h hσ
  let S : M → ℝ := fun z ↦ ∑ i : ι, (C i).liftFun (χb i).fn z
  have hS_sm := contMDiff_finset_sum Finset.univ _ fun i _ ↦
    (C i).contMDiff_liftFun (χb i).sm (χb i).comp (χb i).sub
  have hS_pos : ∀ z : M, 0 < S z := fun z ↦ by
    obtain ⟨i₀, hi₀⟩ := hcov z
    have h1 := Finset.single_le_sum (f := fun i : ι ↦ (C i).liftFun (χb i).fn z) (fun i _ ↦ by
      by_cases hw : z ∈ (C i).dom
      · rw [(C i).liftFun_of_mem _ hw]; exact (hχb_bd i _).1
      · rw [(C i).liftFun_of_notMem _ hw]) (Finset.mem_univ i₀)
    linarith
  choose ζ hζ_bd hζ_one using fun i : ι ↦ ChartBump.exists_one_nhds (χb i).comp (χb i).sub
  let θr : ι → CoordinateSpace (2 * d) → ℝ :=
    fun i x ↦ (χb i).fn x * (S ((C i).chart.symm (coordToComplex d x)))⁻¹
  have hθr_sm : ∀ i : ι, ContDiff ℝ ∞ (θr i) := fun i ↦
    contDiff_mul_of_contDiffOn_of_tsupport_subset (isOpen_chartDom (C i).cod) (χb i).sm (χb i).sub
      (((contDiffOn_realScalarCoord (hS_sm.comp (C i).contMDiff_toM_real)).congr fun x hx ↦ by
        rw [realScalarCoord_of_mem _ hx]; rfl).inv fun _ _ ↦ (hS_pos _).ne')
  have hθr_tsupp : ∀ i : ι, tsupport (θr i) ⊆ tsupport (χb i).fn := fun i ↦
    tsupport_subset_of_zero_imp' fun _ h0 ↦ by simp [θr, h0]
  let θb : ∀ i : ι, ChartBump (C i) := fun i ↦ ⟨θr i, hθr_sm i,
    hasCompactSupport_of_tsupport_subset' (χb i).comp (hθr_tsupp i), (hθr_tsupp i).trans (χb i).sub⟩
  have hθb_int : ∀ i : ι, tsupport (θb i).fn ⊆ interior {x | (ζ i).fn x = 1} := fun i _ hx ↦
    mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet (hθr_tsupp i hx) (hζ_one i))
  have hlift_sum : ∀ z : M, ∑ i : ι, (C i).liftFun (θb i).fn z = 1 := fun z ↦ by
    have hterm : ∀ i : ι, (C i).liftFun (θb i).fn z = (C i).liftFun (χb i).fn z * (S z)⁻¹ :=
      fun i ↦ by
        by_cases hw : z ∈ (C i).dom
        · rw [(C i).liftFun_of_mem (θb i).fn hw, (C i).liftFun_of_mem (χb i).fn hw]
          simp only [θb, θr, (coordToComplex d).apply_symm_apply, (C i).chart.left_inv hw.1]
        · rw [(C i).liftFun_of_notMem (θb i).fn hw, (C i).liftFun_of_notMem (χb i).fn hw, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]; exact mul_inv_cancel₀ (hS_pos z).ne'
  have hu_ex : ∀ i : ι, ∃ u : BundleDolbeaultForm L ⊤ p q, ∀ φ : KahlerBundleForm h hσ p q,
      bundleL2Inner h hσ φ.toForm u = inner ℂ ((KahlerBundleForm.ofForm (h := h) (hσ := hσ)
        ((θb i).liftSmul φ.toForm)) : H0 (KahlerBundleForm h hσ p q)) u₀ := fun i ↦ by
    let Uζ : Set (CoordinateSpace (2 * d)) := interior {x | (ζ i).fn x = 1}
    have hUζ_sub : Uζ ⊆ chartDom (C i).cod := fun _ hx ↦ (ζ i).sub (subset_tsupport (ζ i).fn
      (by rw [Function.mem_support, interior_subset hx]; exact one_ne_zero))
    let v₀ := chartLocMetricH0 (C i) p q (ζ i) (hζ_bd i) u₀; let χ₀ := (θb i).schwartz
    have hχ₀_tsupp := tsupport_realSchwartz (θb i).fn (θb i).sm (θb i).comp
    obtain ⟨g₁, hg₁_sm, hg₁_ae⟩ := exists_contDiff_ae_eq_of_weighted_weak_secondOrder_elliptic
      isOpen_interior (fun j k ↦ (contDiffOn_laplacianPrincipal (C i).hσ_U j k).mono hUζ_sub)
      (fun j ↦ (contDiffOn_laplacianFirstOp (C i).hσ_U (C i).hw_sm (C i).hw_pos p q j).mono hUζ_sub)
      (((contDiffOn_laplacianZeroOp (C i).hσ_U (C i).hw_sm (C i).hw_pos p q).add
        contDiffOn_const).mono hUζ_sub)
      ((((ContinuousLinearMap.restrictScalarsL ℂ (TypeFormFiber d p q) (TypeFormFiber d p q) ℝ ℝ
        ).contDiff.comp_contDiffOn (contDiffOn_bundleMetricOp (C i).hσ_U (C i).hw_sm p q)
        ).clm_apply ((C i).contDiffOn_chartCoord f.toForm)).mono hUζ_sub)
      ((contDiffOn_kahlerVolDensity (C i).hσ_U).mono hUζ_sub)
      (fun _ hx ↦ kahlerVolDensity_pos (C i).hσ_U (hUζ_sub hx))
      (fun _ hx _ hξ ↦ laplacianPrincipal_pos (C i).hσ_U (hUζ_sub hx) hξ)
      (fun φ hφ_comp hφ_sub ↦ by
        rw [← inner_dolbeaultLaplacian_shift_extendFromChart_eq (C i) p q (ζ i) (hζ_bd i) c₀ φ
            hφ_comp hφ_sub u₀, hWeak _, UniformSpace.Completion.inner_coe,
          KahlerBundleForm.inner_def, KahlerBundleForm.toForm_ofForm,
          (C i).bundleL2Inner_extendFromChart_left]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        by_cases hx : x ∈ tsupport (φ : CoordinateSpace (2 * d) → _)
        · rw [bundleMetricOp_selfAdjoint (C i).hσ_U (C i).wtU p q (hUζ_sub (hφ_sub hx))]; rfl
        · simp [image_eq_zero_of_notMem_tsupport hx])
      (hasCompactSupport_of_tsupport_subset' (θb i).comp hχ₀_tsupp) (hχ₀_tsupp.trans (hθb_int i))
    have hg₁_zero : ∀ x ∉ tsupport (θb i).fn, g₁ x = 0 := fun x hx ↦
      eq_zero_of_ae_eq_smul_zero_outside hg₁_sm.continuous isClosed_closure (fun y hy ↦ by
        rw [show χ₀ y = ((θb i).fn y : ℂ) from (θb i).schwartz_apply y]
        simp [image_eq_zero_of_notMem_tsupport hy])
        (hg₁_ae.symm.trans (coeFn_toLp_smulLeftCLM_zero χ₀ v₀)) hx
    let g : CoordinateSpace (2 * d) → TypeFormFiber d p q :=
      fun x ↦ (ζ i).fn x • bundleMetricOpInv (C i).hσ_U (C i).wtU p q x (g₁ x)
    have hg_tsupp : tsupport g ⊆ tsupport (θb i).fn := closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (by simp [g, hg₁_zero x hnot])) isClosed_closure
    refine ⟨(C i).extendFromChart g (show ContDiff ℝ ∞ g from
        ((ContinuousLinearMap.restrictScalarsL ℂ (TypeFormFiber d p q) (TypeFormFiber d p q) ℝ ℝ
          ).contDiff.comp ((ζ i).smul_cd (contDiffOn_bundleMetricOpInv
            (C i).hσ_U (C i).hw_sm (C i).hw_pos p q))).clm_apply hg₁_sm)
      (hasCompactSupport_of_tsupport_subset' (θb i).comp hg_tsupp) (hg_tsupp.trans (θb i).sub),
      fun φ ↦ ?_⟩
    rw [(C i).bundleL2Inner_extendFromChart_right, inner_smulBundleForm_eq_integral_chartLocMetricH0
      (C i) p q (ζ i) (θb i) (hζ_bd i) (hθb_int i) φ u₀]
    refine integral_congr_ae ((hg₁_ae.symm.trans (coeFn_toLp_smulLeftCLM_zero χ₀ v₀)).mono
      fun x hx ↦ ?_); dsimp only
    by_cases hxt : x ∈ tsupport (θb i).fn
    · rw [bundleMetricOp_selfAdjoint (C i).hσ_U (C i).wtU p q ((θb i).sub hxt)]
      have hζ1 : (ζ i).fn x = 1 := interior_subset (hθb_int i hxt)
      simp only [g, hζ1, map_smul, bundleMetricOp_bundleMetricOpInv (C i).hσ_U (C i).hw_pos p q
        ((θb i).sub hxt), hx, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal]
      dsimp only [χ₀, v₀]; rw [(θb i).schwartz_apply x]; simp
    · simp [g, hg₁_zero x hxt, image_eq_zero_of_notMem_tsupport hxt]
  choose u_loc hu_loc using hu_ex
  refine ⟨KahlerBundleForm.ofForm (∑ i : ι, u_loc i), ext_inner_left ℂ fun w ↦ ?_⟩
  induction w using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  | ih φ =>
    rw [UniformSpace.Completion.inner_coe, KahlerBundleForm.inner_def,
      KahlerBundleForm.toForm_ofForm, show bundleL2Inner h hσ φ.toForm (∑ i : ι, u_loc i) =
        ∑ i : ι, bundleL2Inner h hσ φ.toForm (u_loc i) from map_sum (AddMonoidHom.mk'
          (bundleL2Inner h hσ φ.toForm) (fun _ _ ↦ bundleL2Inner_add_right h hσ φ.toForm _ _)) _ _]
    simp_rw [hu_loc]; rw [← sum_inner]; congr 1
    let emb : BundleDolbeaultForm L ⊤ p q →+ H0 (KahlerBundleForm h hσ p q) := AddMonoidHom.mk'
      (fun v ↦ (KahlerBundleForm.ofForm (h := h) (hσ := hσ) v : H0 _))
      fun _ _ ↦ UniformSpace.Completion.coe_add _ _
    change ∑ i : ι, emb ((θb i).liftSmul φ.toForm) = emb φ.toForm; rw [← map_sum emb]
    congr 1; ext j x v
    rw [show ((∑ i : ι, (θb i).liftSmul φ.toForm).localForm j).1.1 x v =
        ∑ i : ι, (((θb i).liftSmul φ.toForm).localForm j).1.1 x v from map_sum (AddMonoidHom.mk'
          (fun α : BundleDolbeaultForm L ⊤ p q ↦ (α.localForm j).1.1 x v) fun _ _ ↦ rfl) _ _]
    simp_rw [ChartBump.liftSmul, smulBundleForm_apply, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hlift_sum x.1, Complex.ofReal_one, one_mul]

/-- **Global weak elliptic regularity for `Δ_{∂̄_L}`**: every `L²` weak solution
`u₀ ∈ H⁰(M, Λ^{p, q} ⊗ L)` of `Δ_{∂̄_L} u₀ = f` with smooth `f` is represented by a smooth form. -/
theorem weak_dolbeault_elliptic_regularity (h : HermitianLineMetric L)
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (u₀ : H0 (KahlerBundleForm h hσ p q))
    (f : KahlerBundleForm h hσ p q) (hWeak : ∀ φ : KahlerBundleForm h hσ p q,
      inner ℂ ((dolbeaultLaplacian h hσ p q φ : KahlerBundleForm h hσ p q) : H0 _) u₀ =
        inner ℂ (φ : H0 (KahlerBundleForm h hσ p q)) (f : H0 (KahlerBundleForm h hσ p q))) :
    ∃ u : KahlerBundleForm h hσ p q, (u : H0 (KahlerBundleForm h hσ p q)) = u₀ :=
  weak_dolbeault_elliptic_regularity_shift h hσ p q 0 u₀ f fun φ ↦ by
    simpa only [zero_smul, add_zero] using hWeak φ

/-- **Global weak elliptic regularity for `Δ_{∂̄_L} + id`**: every `L²` weak solution
`u₀ ∈ H⁰(M, Λ^{p, q} ⊗ L)` of `(Δ_{∂̄_L} + id) u₀ = f` with smooth `f` is represented by a
smooth form. -/
theorem weak_dolbeault_elliptic_regularity_add_id (h : HermitianLineMetric L)
    (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (u₀ : H0 (KahlerBundleForm h hσ p q))
    (f : KahlerBundleForm h hσ p q) (hWeak : ∀ φ : KahlerBundleForm h hσ p q,
      inner ℂ (((dolbeaultLaplacian h hσ p q φ + φ : KahlerBundleForm h hσ p q) : H0 _)) u₀ =
        inner ℂ (φ : H0 (KahlerBundleForm h hσ p q)) (f : H0 (KahlerBundleForm h hσ p q))) :
    ∃ u : KahlerBundleForm h hσ p q, (u : H0 (KahlerBundleForm h hσ p q)) = u₀ :=
  weak_dolbeault_elliptic_regularity_shift h hσ p q 1 u₀ f fun φ ↦ by
    simpa only [one_smul] using hWeak φ

end GlobalElliptic

/-! ### 3. Abstract cochain-homology helpers and Dolbeault Hodge theorems -/

section CochainHelpers

private lemma iCycles_cyclesMk_K (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) (q : ℕ) (x : K.X q)
    (hx : K.d q (q + 1) x = 0) :
    K.iCycles q (K.cyclesMk x (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hx) = x :=
  HomologicalComplex.i_cyclesMk K x (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hx
private lemma cycles_eq_of_iCycles_eq (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) (q : ℕ)
    {z₁ z₂ : K.cycles q} (h : K.iCycles q z₁ = K.iCycles q z₂) : z₁ = z₂ :=
  (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance h
private lemma d_inv_eq_inv_of_comm {A B C D : ModuleCat.{0} ℂ} (e₁ : A ≅ B) (e₂ : C ≅ D)
    (d : A ⟶ C) (f : B ⟶ D) (h : d ≫ e₂.hom = e₁.hom ≫ f) (x : B) :
    e₂.inv (f x) = d (e₁.inv x) := by
  have h2 : e₂.hom (d (e₁.inv x)) = f (e₁.hom (e₁.inv x)) :=
    congrArg (fun g : A ⟶ D ↦ g (e₁.inv x)) h
  rw [(Iso.hom_inv_id_apply e₂ (d (e₁.inv x))).symm, h2, Iso.inv_hom_id_apply]
private lemma d_inv_zero_of_comm {A B C D : ModuleCat.{0} ℂ} (e₁ : A ≅ B) (e₂ : C ≅ D)
    (d : A ⟶ C) (f : B ⟶ D) (h : d ≫ e₂.hom = e₁.hom ≫ f) {x : B} (hx : f x = 0) :
    d (e₁.inv x) = 0 := by
  rw [← d_inv_eq_inv_of_comm e₁ e₂ d f h x, hx]; exact e₂.inv.hom.map_zero
private lemma homologyπ_cyclesMk_eq_of_iso_add {K : CochainComplex (ModuleCat.{0} ℂ) ℕ} {q' : ℕ}
    {B₁ B₂ B₃ : ModuleCat.{0} ℂ} (e₁ : K.X q' ≅ B₁) (e₂ : K.X (q' + 1) ≅ B₂)
    (e₃ : K.X ((q' + 1) + 1) ≅ B₃) (f₁ : B₁ ⟶ B₂) (f₂ : B₂ ⟶ B₃)
    (hd₁ : K.d q' (q' + 1) ≫ e₂.hom = e₁.hom ≫ f₁)
    (hd₂ : K.d (q' + 1) ((q' + 1) + 1) ≫ e₃.hom = e₂.hom ≫ f₂)
    (z : K.cycles (q' + 1)) (α β : B₂) (η : B₁)
    (hα_val : e₂.hom (K.iCycles (q' + 1) z) = α) (hβ : f₂ β = 0) (hα_eq : α = β + f₁ η) :
    K.homologyπ (q' + 1) (K.cyclesMk (e₂.inv β) ((q' + 1) + 1) ((ComplexShape.up ℕ).next_eq' rfl)
      (d_inv_zero_of_comm e₂ e₃ _ _ hd₂ hβ)) = K.homologyπ (q' + 1) z := by
  let zβ := K.cyclesMk (e₂.inv β) ((q' + 1) + 1) ((ComplexShape.up ℕ).next_eq' rfl)
    (d_inv_zero_of_comm e₂ e₃ _ _ hd₂ hβ)
  let bη := K.toCycles q' (q' + 1) (e₁.inv η)
  have hz : z = zβ + bη := cycles_eq_of_iCycles_eq K (q' + 1) (by
    rw [show K.iCycles (q' + 1) (zβ + bη) = K.iCycles (q' + 1) zβ + K.iCycles (q' + 1) bη from
        (K.iCycles (q' + 1)).hom.map_add zβ bη,
      show K.iCycles (q' + 1) bη = K.d q' (q' + 1) (e₁.inv η) from
        congrArg (fun g : K.X q' ⟶ K.X (q' + 1) ↦ g (e₁.inv η)) (K.toCycles_i q' (q' + 1)),
      show K.iCycles (q' + 1) z = e₂.inv (β + f₁ η) by
        rw [← hα_eq, ← hα_val]; exact (Iso.hom_inv_id_apply e₂ _).symm,
      show e₂.inv (β + f₁ η) = e₂.inv β + e₂.inv (f₁ η) from e₂.inv.hom.map_add β (f₁ η)]
    dsimp only [zβ]; rw [iCycles_cyclesMk_K]; congr 1; exact d_inv_eq_inv_of_comm e₁ e₂ _ _ hd₁ η)
  rw [hz, show K.homologyπ (q' + 1) (zβ + bη) = K.homologyπ (q' + 1) zβ + K.homologyπ (q' + 1) bη
      from (K.homologyπ (q' + 1)).hom.map_add zβ bη, show K.homologyπ (q' + 1) bη = 0 from
      congrArg (fun g : K.X q' ⟶ K.homology (q' + 1) ↦ g (e₁.inv η))
        (K.toCycles_comp_homologyπ q' (q' + 1)), add_zero]
private lemma exists_dTo_eq_of_homologyπ_cyclesMk_eq_zero (K : CochainComplex (ModuleCat.{0} ℂ) ℕ)
    (q : ℕ) (β : K.X q) (hβ : K.d q (q + 1) β = 0)
    (hz : K.homologyπ q (K.cyclesMk β (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hβ) = 0) :
    ∃ η' : (K.sc q).X₁, K.dTo q η' = β := by
  let S := K.sc q; let zβ : S.cycles := K.cyclesMk β (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hβ
  obtain ⟨η', hη'⟩ := (S.moduleCat_pOpcycles_eq_zero_iff (S.iCycles zβ)).mp (by
    rw [← show S.homologyι (S.homologyπ zβ) = S.pOpcycles (S.iCycles zβ) from
      congrArg (fun f : S.cycles ⟶ S.opcycles ↦ f zβ) S.homology_π_ι,
      show S.homologyπ zβ = 0 from hz, map_zero])
  exact ⟨η', hη'.trans (iCycles_cyclesMk_K K q β hβ)⟩

section KerEquiv

variable (K : CochainComplex (ModuleCat.{0} ℂ) ℕ) {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (q : ℕ) (e₁ : K.X q ≅ ModuleCat.of ℂ V)
  (e₂ : K.X (q + 1) ≅ ModuleCat.of ℂ W) (f : V →ₗ[ℂ] W)
  (hcomm : K.d q (q + 1) ≫ e₂.hom = e₁.hom ≫ ModuleCat.ofHom f) (Δ : V →ₗ[ℂ] V)
  (hdb : ∀ {β : V}, Δ β = 0 → f β = 0)
  (huniq : ∀ {β : V}, Δ β = 0 → f β = 0 → ∀ hw : K.d q (q + 1) (e₁.inv β) = 0,
    K.homologyπ q (K.cyclesMk (e₁.inv β) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hw) = 0 →
    β = 0)
  (hex : ∀ c : K.homology q, ∃ (β : V) (hw : K.d q (q + 1) (e₁.inv β) = 0),
    K.homologyπ q (K.cyclesMk (e₁.inv β) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hw) = c ∧
    Δ β = 0)

/-- Abstract Hodge isomorphism between the kernel of a linear endomorphism `Δ` on a degree-`q`
cochain module and the degree-`q` homology of an isomorphic cochain complex `K`, given that
harmonic elements are closed and every cohomology class has a unique harmonic representative. -/
def kerEquivHomologyOfIso : LinearMap.ker Δ ≃ₗ[ℂ] K.homology q :=
  have hi : ∀ (w : K.X q) (hw : K.d q (q + 1) w = 0),
      K.iCycles q (K.cyclesMk w (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hw) = w :=
    fun w hw ↦ HomologicalComplex.i_cyclesMk K w (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hw
  have hd : ∀ {x : V}, f x = 0 → K.d q (q + 1) (e₁.inv x) = 0 := fun {x} hx ↦ by
    have h2 : e₂.hom (K.d q (q + 1) (e₁.inv x)) = (ModuleCat.ofHom f) (e₁.hom (e₁.inv x)) :=
      congrArg (fun g : K.X q ⟶ ModuleCat.of ℂ W ↦ g (e₁.inv x)) hcomm
    rw [(Iso.hom_inv_id_apply e₂ (K.d q (q + 1) (e₁.inv x))).symm, h2, Iso.inv_hom_id_apply]
    change e₂.inv (f x) = 0; rw [hx]; exact e₂.inv.hom.map_zero
  let toFun : LinearMap.ker Δ →ₗ[ℂ] K.homology q :=
    { toFun := fun β ↦ K.homologyπ q (K.cyclesMk (e₁.inv β.1) (q + 1)
        ((ComplexShape.up ℕ).next_eq' rfl) (hd (hdb (LinearMap.mem_ker.mp β.2))))
      map_add' := fun β₁ β₂ ↦ by
        rw [← (K.homologyπ q).hom.map_add]; congr 1
        refine (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance ?_
        rw [hi, (K.iCycles q).hom.map_add, hi, hi, Submodule.coe_add]; exact e₁.inv.hom.map_add _ _
      map_smul' := fun c β ↦ by
        change _ = c • _; rw [← (K.homologyπ q).hom.map_smul]; congr 1
        refine (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance ?_
        rw [hi, (K.iCycles q).hom.map_smul, hi, Submodule.coe_smul]; exact e₁.inv.hom.map_smul _ _ }
  LinearEquiv.ofBijective toFun
    ⟨fun β₁ β₂ hEq ↦ sub_eq_zero.mp <| Subtype.ext <| huniq (LinearMap.mem_ker.mp (β₁ - β₂).2)
        (hdb (LinearMap.mem_ker.mp (β₁ - β₂).2)) (hd (hdb (LinearMap.mem_ker.mp (β₁ - β₂).2)))
        (show toFun (β₁ - β₂) = 0 by rw [LinearMap.map_sub, hEq, sub_self]),
     fun c ↦ let ⟨β, _, hc, hΔ⟩ := hex c; ⟨⟨β, LinearMap.mem_ker.mpr hΔ⟩, hc⟩⟩

/-- Pointwise evaluation of `kerEquivHomologyOfIso` sends a kernel element to its homology class
independently of the cycle proof. -/
@[simp] theorem kerEquivHomologyOfIso_apply
    (β : LinearMap.ker Δ) (hw : K.d q (q + 1) (e₁.inv β.1) = 0) :
    kerEquivHomologyOfIso K q e₁ e₂ f hcomm Δ hdb huniq hex β =
      K.homologyπ q (K.cyclesMk (e₁.inv β.1) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) hw) := rfl

end KerEquiv
end CochainHelpers

section DolbeaultHodge

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] [CompactSpace M] [T2Space M] [NeZero d]
  {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
  {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))

/-- **Finite-dimensionality of `∂̄_L`-harmonic `(p, q)`-forms** on `KahlerBundleForm`. -/
theorem dolbeaultLaplacian_harmonic_finiteDimensional (p q : ℕ) :
    FiniteDimensional ℂ (LinearMap.ker (dolbeaultLaplacian h hσ p q)) :=
  finiteDimensional_ker_laplacian _ _ _ (isCompactOperator_energyInclusion_dolbeault h hσ p q)

/-- **Finite-dimensionality of `∂̄_L`-harmonic `(p, q)`-forms** on `BundleDolbeaultForm`. -/
theorem finiteDimensional_ker_dolbeaultLaplacianBundle (p q : ℕ) :
    FiniteDimensional ℂ (LinearMap.ker (dolbeaultLaplacianBundle h hσ p q)) :=
  let _ := dolbeaultLaplacian_harmonic_finiteDimensional h hσ p q
  Module.Finite.of_surjective ({
    toFun := fun u ↦ ⟨u.1.toForm, by
      rw [LinearMap.mem_ker, ← toForm_dolbeaultLaplacian, LinearMap.mem_ker.mp u.2]; rfl⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    LinearMap.ker (dolbeaultLaplacian h hσ p q) →ₗ[ℂ]
      LinearMap.ker (dolbeaultLaplacianBundle h hσ p q)) fun α ↦
    ⟨⟨KahlerBundleForm.ofForm α.1, KahlerBundleForm.ext (by
      rw [toForm_dolbeaultLaplacian, KahlerBundleForm.toForm_ofForm,
        LinearMap.mem_ker.mp α.2]; rfl)⟩, Subtype.ext rfl⟩

/-- **Smooth orthogonal Hodge decomposition for `Δ_{∂̄_L}`** on `KahlerBundleForm`:
every smooth `L`-valued `(p, q)`-form decomposes orthogonally as `α = β + Δ_{∂̄_L} γ` with
`Δ_{∂̄_L} β = 0` and `⟪β, Δ_{∂̄_L} γ⟫ = 0`. -/
theorem dolbeaultLaplacian_hodgeDecomposition (p q : ℕ) (α : KahlerBundleForm h hσ p q) :
    ∃ β γ : KahlerBundleForm h hσ p q, dolbeaultLaplacian h hσ p q β = 0 ∧
      α = β + dolbeaultLaplacian h hσ p q γ ∧ inner ℂ β (dolbeaultLaplacian h hσ p q γ) = 0 :=
  exists_smooth_hodge_decomposition _ _ _ (isCompactOperator_energyInclusion_dolbeault h hσ p q)
    (weak_dolbeault_elliptic_regularity h hσ p q) α

/-- **Smooth orthogonal Hodge decomposition for `Δ_{∂̄_L}`** on `BundleDolbeaultForm`. -/
theorem dolbeaultLaplacianBundle_hodgeDecomposition (p q : ℕ) (α : BundleDolbeaultForm L ⊤ p q) :
    ∃ β γ : BundleDolbeaultForm L ⊤ p q, dolbeaultLaplacianBundle h hσ p q β = 0 ∧
      α = β + dolbeaultLaplacianBundle h hσ p q γ ∧
      bundleL2Inner h hσ β (dolbeaultLaplacianBundle h hσ p q γ) = 0 := by
  obtain ⟨β, γ, hβ, hα, horth⟩ :=
    dolbeaultLaplacian_hodgeDecomposition h hσ p q (KahlerBundleForm.ofForm α)
  exact ⟨β.toForm, γ.toForm, by rw [← toForm_dolbeaultLaplacian, hβ]; rfl,
    by simpa only [KahlerBundleForm.toForm_ofForm, KahlerBundleForm.toForm_add,
      toForm_dolbeaultLaplacian] using congrArg KahlerBundleForm.toForm hα,
    by simpa only [KahlerBundleForm.inner_def, toForm_dolbeaultLaplacian] using horth⟩

/-- **Harmonic representative for a `∂̄_L`-closed `(p, q + 1)`-form**: every `∂̄_L`-closed smooth
`L`-valued `(p, q + 1)`-form `α` is cohomologous to a `∂̄_L`-harmonic form `β` (`Δ_{∂̄_L} β = 0`,
equivalently `∂̄_L β = 0` and `∂̄_L^* β = 0`): `α = β + ∂̄_L η` for some `(p, q)`-form `η`. -/
theorem exists_harmonic_dolbeault_rep_succ (p q : ℕ) {α : BundleDolbeaultForm L ⊤ p (q + 1)}
    (hα : BundleDolbeaultForm.delBarBundle L ⊤ p (q + 1) α = 0) :
    ∃ (β : BundleDolbeaultForm L ⊤ p (q + 1)) (η : BundleDolbeaultForm L ⊤ p q),
      dolbeaultLaplacianBundle h hσ p (q + 1) β = 0 ∧
      BundleDolbeaultForm.delBarBundle L ⊤ p (q + 1) β = 0 ∧
      delBarBundleAdj h hσ p q β = 0 ∧ α = β + BundleDolbeaultForm.delBarBundle L ⊤ p q η := by
  have hComp : (delBarKahler h hσ p (q + 1)).comp (delBarKahler h hσ p q) = 0 :=
    LinearMap.ext fun u ↦ KahlerBundleForm.ext <|
      BundleDolbeaultForm.delBarBundle_delBarBundle L ⊤ p q u.toForm
  obtain ⟨β, η, hdb, hadj, heq⟩ := exists_harmonic_representative_of_adjoint_pair hComp
    (delBarKahler_adjoint h hσ p q) (delBarKahler_adjoint h hσ p (q + 1))
    (isCompactOperator_energyInclusion_dolbeault h hσ p (q + 1))
    (weak_dolbeault_elliptic_regularity h hσ p (q + 1)) (KahlerBundleForm.ext hα)
  exact ⟨β.toForm, η.toForm,
    by rw [← toForm_dolbeaultLaplacian, (dolbeaultLaplacian_eq_zero_iff h hσ p q β).mpr
      ⟨hadj, hdb⟩]; rfl,
    congrArg KahlerBundleForm.toForm hdb, congrArg KahlerBundleForm.toForm hadj,
    by simpa only [KahlerBundleForm.toForm_ofForm, KahlerBundleForm.toForm_add,
      toForm_delBarKahler] using congrArg KahlerBundleForm.toForm heq⟩

/-- **Uniqueness of harmonic representatives**: a `∂̄_L`-harmonic `(p, q + 1)`-form that is
`∂̄_L`-exact vanishes identically. -/
theorem harmonic_eq_zero_of_eq_delBarBundle (p q : ℕ) {β : BundleDolbeaultForm L ⊤ p (q + 1)}
    (hβ : dolbeaultLaplacianBundle h hσ p (q + 1) β = 0) {η : BundleDolbeaultForm L ⊤ p q}
    (hex : β = BundleDolbeaultForm.delBarBundle L ⊤ p q η) : β = 0 := by
  have hadj := ((dolbeaultLaplacian_eq_zero_iff h hσ p q (KahlerBundleForm.ofForm β)).mp <|
    KahlerBundleForm.ext (by
      rw [toForm_dolbeaultLaplacian, KahlerBundleForm.toForm_ofForm, hβ]; rfl)).1
  exact congrArg KahlerBundleForm.toForm <| (inner_self_eq_zero (𝕜 := ℂ)).mp <|
    (congrArg (inner ℂ · (KahlerBundleForm.ofForm (h := h) (hσ := hσ) β))
      (KahlerBundleForm.ext hex : KahlerBundleForm.ofForm (h := h) (hσ := hσ) β =
        delBarKahler h hσ p q (KahlerBundleForm.ofForm η))).trans
      (by rw [delBarKahler_adjoint, hadj, inner_zero_right])

/-- Every `Δ_{∂̄_L}`-harmonic smooth `L`-valued `(p, q)`-form is `∂̄_L`-closed. -/
theorem delBarBundle_eq_zero_of_harmonic (p q : ℕ) {β : BundleDolbeaultForm L ⊤ p q}
    (hβ : dolbeaultLaplacianBundle h hσ p q β = 0) :
    BundleDolbeaultForm.delBarBundle L ⊤ p q β = 0 := by
  have hΔ : dolbeaultLaplacian h hσ p q (KahlerBundleForm.ofForm β) = 0 := KahlerBundleForm.ext
    (by rw [toForm_dolbeaultLaplacian, KahlerBundleForm.toForm_ofForm, hβ]; rfl)
  refine congrArg (KahlerBundleForm.toForm (h := h) (hσ := hσ)) ?_
  cases q with
  | zero => exact (dolbeaultLaplacian_zero_eq_zero_iff h hσ p _).mp hΔ
  | succ q' => exact ((dolbeaultLaplacian_eq_zero_iff h hσ p q' _).mp hΔ).2

private lemma exists_harmonic_dolbeault_rep_of_cycle (p q : ℕ)
    (z : (dolbeaultBundleComplex L p).cycles q) (α : BundleDolbeaultForm L ⊤ p q)
    (hα_val : (dolbeaultBundleComplexXIso L p q).hom ((dolbeaultBundleComplex L p).iCycles q z) = α)
    (hα : BundleDolbeaultForm.delBarBundle L ⊤ p q α = 0) :
    ∃ (β : BundleDolbeaultForm L ⊤ p q) (hβ : BundleDolbeaultForm.delBarBundle L ⊤ p q β = 0),
      ((dolbeaultBundleComplex L p).homologyπ q) ((dolbeaultBundleComplex L p).cyclesMk (i := q)
          ((dolbeaultBundleComplexXIso L p q).inv β) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl)
          (d_inv_zero_of_comm (dolbeaultBundleComplexXIso L p q)
            (dolbeaultBundleComplexXIso L p (q + 1)) _ _ (dolbeaultBundleComplex_d L p q) hβ)) =
        ((dolbeaultBundleComplex L p).homologyπ q) z ∧ dolbeaultLaplacianBundle h hσ p q β = 0 := by
  cases q with
  | zero =>
    refine ⟨α, hα, ?_, by rw [dolbeaultLaplacianBundle_zero_apply, hα, map_zero]⟩
    congr 1; apply cycles_eq_of_iCycles_eq (dolbeaultBundleComplex L p) 0
    rw [iCycles_cyclesMk_K, ← hα_val]; exact Iso.hom_inv_id_apply _ _
  | succ q' =>
    have hrep := exists_harmonic_dolbeault_rep_succ h hσ p q' hα
    rcases hrep with ⟨β, η, hΔ, hβ, -, hα_eq⟩
    exact ⟨β, hβ, homologyπ_cyclesMk_eq_of_iso_add (dolbeaultBundleComplexXIso L p q')
      (dolbeaultBundleComplexXIso L p (q' + 1)) (dolbeaultBundleComplexXIso L p ((q' + 1) + 1))
      (ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L ⊤ p q'))
      (ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L ⊤ p (q' + 1)))
      (dolbeaultBundleComplex_d L p q') (dolbeaultBundleComplex_d L p (q' + 1)) z α β η hα_val hβ
      (hα_eq.trans (show (β : ModuleCat.of ℂ (BundleDolbeaultForm L ⊤ p (q' + 1))) + _ = β + _ by
        ext j x v; rfl).symm), hΔ⟩

/-- **Existence of harmonic representatives in Dolbeault cohomology** (all degrees `p, q : ℕ`):
every cohomology class `c : dolbeaultBundleCohomology L p q` is represented by a `∂̄_L`-closed,
`Δ_{∂̄_L}`-harmonic smooth `L`-valued `(p, q)`-form `β`. -/
theorem exists_harmonic_dolbeault_rep (p q : ℕ) (c : dolbeaultBundleCohomology L p q) :
    ∃ (β : BundleDolbeaultForm L ⊤ p q) (hβ : BundleDolbeaultForm.delBarBundle L ⊤ p q β = 0),
      ((dolbeaultBundleComplex L p).homologyπ q) ((dolbeaultBundleComplex L p).cyclesMk (i := q)
          ((dolbeaultBundleComplexXIso L p q).inv β) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl)
          (by change ((dolbeaultBundleComplex L p).d q (q + 1))
                ((dolbeaultBundleComplexXIso L p q).inv β) = 0
              rw [dolbeaultBundleComplex_d_succ]; exact hβ)) = c ∧
        dolbeaultLaplacianBundle h hσ p q β = 0 := by
  obtain ⟨z, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((dolbeaultBundleComplex L p).homologyπ q)).mp inferInstance c
  refine exists_harmonic_dolbeault_rep_of_cycle h hσ p q z _ rfl ?_
  have hd : ((dolbeaultBundleComplex L p).d q (q + 1)) ((dolbeaultBundleComplex L p).iCycles q z) =
      0 := congrArg (fun f : (dolbeaultBundleComplex L p).cycles q ⟶ _ ↦ f z)
    ((dolbeaultBundleComplex L p).iCycles_d q (q + 1))
  rw [dolbeaultBundleComplex_d_succ] at hd; exact hd

/-- **Uniqueness of harmonic representatives in Dolbeault cohomology**: if a `Δ_{∂̄_L}`-harmonic
`(p, q)`-form represents the zero Dolbeault cohomology class, then it vanishes identically. -/
theorem harmonic_eq_zero_of_dolbeaultClass_eq_zero (p q : ℕ) {β : BundleDolbeaultForm L ⊤ p q}
    (hβ_harm : dolbeaultLaplacianBundle h hσ p q β = 0)
    (hβ_cl : BundleDolbeaultForm.delBarBundle L ⊤ p q β = 0)
    (hzero : ((dolbeaultBundleComplex L p).homologyπ q) ((dolbeaultBundleComplex L p).cyclesMk
        (i := q) ((dolbeaultBundleComplexXIso L p q).inv β) (q + 1)
        ((ComplexShape.up ℕ).next_eq' rfl) (by
          change ((dolbeaultBundleComplex L p).d q (q + 1))
            ((dolbeaultBundleComplexXIso L p q).inv β) = 0
          rw [dolbeaultBundleComplex_d_succ]; exact hβ_cl)) = 0) : β = 0 := by
  cases q with
  | zero =>
    obtain ⟨η', hη'⟩ := exists_dTo_eq_of_homologyπ_cyclesMk_eq_zero (dolbeaultBundleComplex L p) 0
      ((dolbeaultBundleComplexXIso L p 0).inv β) _ hzero
    rw [(dolbeaultBundleComplex L p).dTo_eq_zero fun hj ↦ by
      change (ComplexShape.up ℕ).prev 0 + 1 = 0 at hj; omega] at hη'
    exact hη'.symm
  | succ q' =>
    obtain ⟨η', hη'⟩ := exists_dTo_eq_of_homologyπ_cyclesMk_eq_zero (dolbeaultBundleComplex L p)
      (q' + 1) ((dolbeaultBundleComplexXIso L p (q' + 1)).inv β) _ hzero
    rw [(dolbeaultBundleComplex L p).dTo_eq (rfl : (ComplexShape.up ℕ).Rel q' (q' + 1))] at hη'
    have hd := (ConcreteCategory.comp_apply _ _ η').symm.trans hη'
    rw [dolbeaultBundleComplex_d_succ] at hd
    exact harmonic_eq_zero_of_eq_delBarBundle h hσ p q' hβ_harm hd.symm

/-- **Existence of harmonic representatives (cycle form)**: every Dolbeault cohomology class
`c : dolbeaultBundleCohomology L p q` is represented by a `Δ_{∂̄_L}`-harmonic cycle. -/
theorem exists_harmonic_dolbeault_rep_cycle (p q : ℕ) (c : dolbeaultBundleCohomology L p q) :
    ∃ (β : BundleDolbeaultForm L ⊤ p q)
      (hw : (dolbeaultBundleComplex L p).d q (q + 1)
        ((dolbeaultBundleComplexXIso L p q).inv β) = 0),
      ((dolbeaultBundleComplex L p).homologyπ q) ((dolbeaultBundleComplex L p).cyclesMk (i := q)
          ((dolbeaultBundleComplexXIso L p q).inv β) (q + 1) ((ComplexShape.up ℕ).next_eq' rfl)
          hw) = c ∧ dolbeaultLaplacianBundle h hσ p q β = 0 := by
  obtain ⟨β, hβ, hc, hΔ⟩ := exists_harmonic_dolbeault_rep h hσ p q c
  exact ⟨β, d_inv_zero_of_comm (dolbeaultBundleComplexXIso L p q)
    (dolbeaultBundleComplexXIso L p (q + 1)) _ _ (dolbeaultBundleComplex_d L p q) hβ, hc, hΔ⟩

/-- **Hodge isomorphism**: the space of `Δ_{∂̄_L}`-harmonic smooth `L`-valued `(p, q)`-forms is
canonically `ℂ`-linearly isomorphic to Dolbeault cohomology `dolbeaultBundleCohomology L p q`. -/
def dolbeaultHarmonicEquivCohomology (p q : ℕ) :
    LinearMap.ker (dolbeaultLaplacianBundle h hσ p q) ≃ₗ[ℂ] dolbeaultBundleCohomology L p q :=
  kerEquivHomologyOfIso (dolbeaultBundleComplex L p) q (dolbeaultBundleComplexXIso L p q)
    (dolbeaultBundleComplexXIso L p (q + 1)) (BundleDolbeaultForm.delBarBundle L ⊤ p q)
    (dolbeaultBundleComplex_d L p q) (dolbeaultLaplacianBundle h hσ p q)
    (fun hΔ ↦ delBarBundle_eq_zero_of_harmonic h hσ p q hΔ)
    (fun hΔ hβ _ h0 ↦ harmonic_eq_zero_of_dolbeaultClass_eq_zero h hσ p q hΔ hβ h0)
    (exists_harmonic_dolbeault_rep_cycle h hσ p q)

/-- Pointwise evaluation of `dolbeaultHarmonicEquivCohomology` sends a harmonic form to its
Dolbeault cohomology class. -/
@[simp] theorem dolbeaultHarmonicEquivCohomology_apply (p q : ℕ)
    (β : LinearMap.ker (dolbeaultLaplacianBundle h hσ p q)) :
    dolbeaultHarmonicEquivCohomology h hσ p q β = ((dolbeaultBundleComplex L p).homologyπ q)
      ((dolbeaultBundleComplex L p).cyclesMk (i := q) ((dolbeaultBundleComplexXIso L p q).inv β.1)
        (q + 1) ((ComplexShape.up ℕ).next_eq' rfl) (by
          change ((dolbeaultBundleComplex L p).d q (q + 1))
            ((dolbeaultBundleComplexXIso L p q).inv β.1) = 0
          rw [dolbeaultBundleComplex_d_succ]
          exact delBarBundle_eq_zero_of_harmonic h hσ p q (LinearMap.mem_ker.mp β.2))) :=
  kerEquivHomologyOfIso_apply _ _ _ _ _ _ _ _ _ _ _ _

include h hσ in
/-- **Finite-dimensionality of Dolbeault cohomology** on a compact Hausdorff positive-dimensional
Kähler manifold `(M, σ)` with a Hermitian holomorphic line bundle `(L, h)`. -/
theorem finiteDimensional_dolbeaultBundleCohomology (p q : ℕ) :
    FiniteDimensional ℂ (dolbeaultBundleCohomology L p q) :=
  let _ := finiteDimensional_ker_dolbeaultLaplacianBundle h hσ p q
  Module.Finite.of_surjective (dolbeaultHarmonicEquivCohomology h hσ p q).toLinearMap
    (dolbeaultHarmonicEquivCohomology h hσ p q).surjective

end DolbeaultHodge
end AlgebraicGeometry.Kollar
