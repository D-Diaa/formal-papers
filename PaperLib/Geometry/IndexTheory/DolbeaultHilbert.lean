/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultElliptic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Dolbeault `L²` Hilbert Space, Lax–Milgram Resolvent, and Quantitative Elliptic Regularity

Constructs the Hilbert space completion of smooth `(0, q)`-forms on a compact complex manifold
equipped with a smooth Hermitian metric, the Lax–Milgram resolvent `R_{q, ε} = (I + ε Δ_q)⁻¹`,
bounded chart localization `chartLocL2 : DolbeaultL2 →L[ℂ] H^0`, and quantitative Sobolev
regularity for all powers `R_{q, ε}^k` with constants independent of `ε ∈ (0, 1]`:

1. **`DolbeaultL2` and `smulFunL2` (`HilbertL2`)**: wrapper `SmoothZeroQ`, completion
   `DolbeaultL2`, dense embedding `embedL2`, and bounded smooth cutoff multipliers `smulFunL2`.
2. **Lax–Milgram resolvent (`ResolventSection`)**: `dolbeaultResolvent hJ_iso q ε hε`, norm `≤ 1`,
   symmetry, positivity, injectivity, weak PDE identities for both `I + ε Δ_q` and `I + Δ_q`,
   and exact inverse on smooth eigenforms / `(I + ε Δ_q) α`.
3. **Chart localization and quantitative elliptic lift (`ChartSobolev`)**: positive lower bound
   for `chartMetricOp` on compact chart subsets, bounded localization `chartLocL2`, `L²` chart
   pairing identity, single-chart elliptic lift `H^s → H^{s + 2}`, and quantitative `H^{2k}`
   regularity `exists_chartLocL2_resolventPow_lift` for `R_{q, ε}^k u`.
-/

public section

noncomputable section

open Bundle ComplexConjugate Filter MeasureTheory Set Topology
open scoped BesselPotentialSpace ContDiff InnerProductSpace Manifold RealInnerProductSpace
  SchwartzMap TauCeti.ComplexManifold TemperedDistribution

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### Part 1: `SmoothZeroQ`, `DolbeaultL2`, `embedL2`, and `smulFunL2` -/

/-- Wrapper around smooth `(0, q)`-forms carrying the `L²` Hermitian inner product structure. -/
structure SmoothZeroQ (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (q : ℕ) where
  /-- Underlying smooth `(0, q)`-form. -/
  val : (ofComplexManifold E M).typeForms (F := ℂ) 0 q

section SmoothZeroQBasic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[ext]
theorem SmoothZeroQ.ext {q : ℕ} {α β : SmoothZeroQ E M q} (h : α.val = β.val) : α = β := by
  cases α; cases β; cases h; rfl

instance {q : ℕ} : AddCommGroup (SmoothZeroQ E M q) where
  zero := ⟨0⟩
  add α β := ⟨α.val + β.val⟩
  neg α := ⟨-α.val⟩
  sub α β := ⟨α.val - β.val⟩
  add_assoc a b c := SmoothZeroQ.ext (add_assoc a.val b.val c.val)
  zero_add a := SmoothZeroQ.ext (zero_add a.val)
  add_zero a := SmoothZeroQ.ext (add_zero a.val)
  add_comm a b := SmoothZeroQ.ext (add_comm a.val b.val)
  neg_add_cancel a := SmoothZeroQ.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := SmoothZeroQ.ext (sub_eq_add_neg a.val b.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := SmoothZeroQ.ext (zero_nsmul a.val)
  nsmul_succ n a := SmoothZeroQ.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := SmoothZeroQ.ext (zero_zsmul a.val)
  zsmul_succ' n a := SmoothZeroQ.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := SmoothZeroQ.ext (SubNegMonoid.zsmul_neg' n a.val)

instance {q : ℕ} : Module ℂ (SmoothZeroQ E M q) where
  smul c α := ⟨c • α.val⟩
  one_smul a := SmoothZeroQ.ext (one_smul ℂ a.val)
  mul_smul c d a := SmoothZeroQ.ext (mul_smul c d a.val)
  smul_zero c := SmoothZeroQ.ext (smul_zero c)
  smul_add c a b := SmoothZeroQ.ext (smul_add c a.val b.val)
  add_smul c d a := SmoothZeroQ.ext (add_smul c d a.val)
  zero_smul a := SmoothZeroQ.ext (zero_smul ℂ a.val)

@[simp] theorem SmoothZeroQ.val_zero {q : ℕ} : (0 : SmoothZeroQ E M q).val = 0 := rfl
@[simp] theorem SmoothZeroQ.val_add {q : ℕ} (α β : SmoothZeroQ E M q) :
    (α + β).val = α.val + β.val := rfl
@[simp] theorem SmoothZeroQ.val_neg {q : ℕ} (α : SmoothZeroQ E M q) :
    (-α).val = -α.val := rfl
@[simp] theorem SmoothZeroQ.val_sub {q : ℕ} (α β : SmoothZeroQ E M q) :
    (α - β).val = α.val - β.val := rfl
@[simp] theorem SmoothZeroQ.val_smul {q : ℕ} (c : ℂ) (α : SmoothZeroQ E M q) :
    (c • α).val = c • α.val := rfl

end SmoothZeroQBasic

/-- The `L²` Hermitian inner product core on smooth `(0, q)`-forms. -/
instance smoothZeroQCore (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (q : ℕ) : InnerProductSpace.Core ℂ (SmoothZeroQ E M q) where
  inner α β := dolbeaultL2Inner (0 + q) α.val.1 β.val.1
  conj_inner_symm α β := dolbeaultL2Inner_conj_symm β.val.1 α.val.1
  re_inner_nonneg α := by
    rw [RCLike.re_to_complex, dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]
    exact dolbeaultL2NormSq_nonneg α.val.1
  add_left α₁ α₂ β := dolbeaultL2Inner_add_left α₁.val.1 α₂.val.1 β.val.1
  smul_left α β c := dolbeaultL2Inner_smul_left c α.val.1 β.val.1
  definite α h := SmoothZeroQ.ext <| Subtype.ext <|
    dolbeaultL2NormSq_eq_zero.mp (by
      have hre := congrArg Complex.re h
      rwa [dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re, Complex.zero_re] at hre)

section SmoothZeroQMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

instance smoothZeroQNormedAddCommGroup {q : ℕ} : NormedAddCommGroup (SmoothZeroQ E M q) :=
  (smoothZeroQCore E M q).toNormedAddCommGroup

instance smoothZeroQInnerProductSpace {q : ℕ} : InnerProductSpace ℂ (SmoothZeroQ E M q) :=
  InnerProductSpace.ofCore (smoothZeroQCore E M q).toCore

theorem smoothZeroQ_inner {q : ℕ} (α β : SmoothZeroQ E M q) :
    ⟪α, β⟫_ℂ = dolbeaultL2Inner (0 + q) α.val.1 β.val.1 := by
  rfl

theorem smoothZeroQ_norm_sq {q : ℕ} (α : SmoothZeroQ E M q) :
    ‖α‖ ^ 2 = dolbeaultL2NormSq (0 + q) α.val.1 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, smoothZeroQ_inner,
    dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re]

end SmoothZeroQMetric

/-- The `L²` Hilbert space of `(0, q)`-forms, defined as the uniform completion of smooth
`(0, q)`-forms under the Hermitian `L²` inner product. -/
abbrev DolbeaultL2 (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (q : ℕ) :=
  UniformSpace.Completion (SmoothZeroQ E M q)

section HilbertL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The canonical dense `ℂ`-linear embedding of smooth `(0, q)`-forms into `DolbeaultL2`. -/
def embedL2 (q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] DolbeaultL2 E M q where
  toFun α := ((⟨α⟩ : SmoothZeroQ E M q) : DolbeaultL2 E M q)
  map_add' α β := by
    change (((⟨α⟩ + ⟨β⟩ : SmoothZeroQ E M q) : DolbeaultL2 E M q)) = _
    exact UniformSpace.Completion.coe_add _ _
  map_smul' c α := by
    change (((c • (⟨α⟩ : SmoothZeroQ E M q) : SmoothZeroQ E M q) : DolbeaultL2 E M q)) = _
    exact UniformSpace.Completion.coe_smul c _

theorem embedL2_inner {q : ℕ} (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ⟪embedL2 q α, embedL2 q β⟫_ℂ = dolbeaultL2Inner (0 + q) α.1 β.1 := by
  exact UniformSpace.Completion.inner_coe (⟨α⟩ : SmoothZeroQ E M q) (⟨β⟩ : SmoothZeroQ E M q)

theorem embedL2_norm_sq {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ‖embedL2 q α‖ ^ 2 = dolbeaultL2NormSq (0 + q) α.1 := by
  rw [embedL2, LinearMap.coe_mk, AddHom.coe_mk, UniformSpace.Completion.norm_coe,
    smoothZeroQ_norm_sq]

theorem embedL2_injective (q : ℕ) : Function.Injective (embedL2 (E := E) (M := M) q) := by
  intro α β h
  have h0 : ‖embedL2 q (α - β)‖ ^ 2 = 0 := by rw [map_sub, h, sub_self, norm_zero, sq, mul_zero]
  rw [embedL2_norm_sq, dolbeaultL2NormSq_eq_zero] at h0
  exact sub_eq_zero.mp (Subtype.ext h0)

theorem denseRange_embedL2 (q : ℕ) : DenseRange (embedL2 (E := E) (M := M) q) := by
  have heq : Set.range (embedL2 (E := E) (M := M) q) =
      Set.range ((↑) : SmoothZeroQ E M q → DolbeaultL2 E M q) := by
    ext u
    exact ⟨fun ⟨α, hα⟩ ↦ ⟨⟨α⟩, hα⟩, fun ⟨α, hα⟩ ↦ ⟨α.val, hα⟩⟩
  rw [DenseRange, heq]
  exact UniformSpace.Completion.denseRange_coe

theorem dolbeaultL2_ext_inner {q : ℕ} {u v : DolbeaultL2 E M q}
    (h : ∀ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      ⟪embedL2 q α, u⟫_ℂ = ⟪embedL2 q α, v⟫_ℂ) :
    u = v := by
  refine ext_inner_left ℂ fun w ↦ ?_
  exact (denseRange_embedL2 q).induction_on w
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) h

theorem dolbeaultL2_clm_ext {q : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T₁ T₂ : DolbeaultL2 E M q →L[ℂ] W}
    (h : ∀ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      T₁ (embedL2 q α) = T₂ (embedL2 q α)) :
    T₁ = T₂ := by
  ext u
  exact (denseRange_embedL2 q).induction_on u
    (isClosed_eq T₁.continuous T₂.continuous) h

theorem dolbeaultL2NormSq_smulFunType_le {q : ℕ} (θ : M → ℝ)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ x, |θ x| ≤ B)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    dolbeaultL2NormSq (0 + q) (smulFunType θ hθ α).1 ≤
      B ^ 2 * dolbeaultL2NormSq (0 + q) α.1 := by
  rw [dolbeaultL2NormSq_eq_integral, dolbeaultL2NormSq_eq_integral, ← integral_const_mul]
  refine integral_mono (integrable_hermitianFormNormSq _)
    ((integrable_hermitianFormNormSq _).const_mul _) fun x ↦ ?_
  have hx : (smulFunType θ hθ α).1.1 x = (θ x : ℂ) • α.1.1 x := by
    rw [coe_smulFunType, coe_smulFunForm, Complex.coe_smul]
  rw [hx, hermitianFormNormSq_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq₀ (abs_nonneg _) hB |>.mpr (hθB x)) (hermitianFormNormSq_nonneg _)

private theorem exists_bound_smulFunType {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      ‖embedL2 q (smulFunType θ hθ α)‖ ≤ B * ‖embedL2 q α‖ := by
  by_cases hne : (Set.univ : Set M).Nonempty
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn hne
      (continuous_abs.comp hθ.continuous).continuousOn
    refine ⟨|θ x₀|, abs_nonneg _, fun α ↦ ?_⟩
    have hsq : ‖embedL2 q (smulFunType θ hθ α)‖ ^ 2 ≤ (|θ x₀| * ‖embedL2 q α‖) ^ 2 := by
      rw [mul_pow, embedL2_norm_sq, embedL2_norm_sq]
      exact dolbeaultL2NormSq_smulFunType_le θ hθ (abs_nonneg _) (fun x ↦ hx₀ (mem_univ x)) α
    nlinarith [norm_nonneg (embedL2 q (smulFunType θ hθ α)),
      mul_nonneg (abs_nonneg (θ x₀)) (norm_nonneg (embedL2 q α))]
  · refine ⟨0, le_rfl, fun α ↦ ?_⟩
    have hsq : ‖embedL2 q (smulFunType θ hθ α)‖ ^ 2 ≤ (0 * ‖embedL2 q α‖) ^ 2 := by
      rw [mul_pow, embedL2_norm_sq, embedL2_norm_sq]
      exact dolbeaultL2NormSq_smulFunType_le θ hθ le_rfl
        (fun x ↦ (hne ⟨x, mem_univ x⟩).elim) α
    nlinarith [norm_nonneg (embedL2 q (smulFunType θ hθ α))]

/-- Bounded multiplication by a smooth real function `θ : M → ℝ` on `DolbeaultL2`. -/
def smulFunL2 (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (q : ℕ) :
    DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q :=
  ((embedL2 q).comp (smulFunType θ hθ)).extendOfNorm (embedL2 q)

theorem smulFunL2_embedL2 (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (q : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    smulFunL2 θ hθ q (embedL2 q α) = embedL2 q (smulFunType θ hθ α) := by
  obtain ⟨B, -, hB⟩ := exists_bound_smulFunType (q := q) θ hθ
  exact LinearMap.extendOfNorm_eq (denseRange_embedL2 q) ⟨B, hB⟩ α

theorem norm_smulFunL2_apply_le (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (q : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hθB : ∀ x, |θ x| ≤ B) (u : DolbeaultL2 E M q) :
    ‖smulFunL2 θ hθ q u‖ ≤ B * ‖u‖ := by
  refine LinearMap.norm_extendOfNorm_apply_le (denseRange_embedL2 q) B (fun α ↦ ?_) u
  dsimp only [LinearMap.comp_apply]
  have hsq : ‖embedL2 q (smulFunType θ hθ α)‖ ^ 2 ≤ (B * ‖embedL2 q α‖) ^ 2 := by
    rw [mul_pow, embedL2_norm_sq, embedL2_norm_sq]
    exact dolbeaultL2NormSq_smulFunType_le θ hθ hB hθB α
  exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg _))

theorem smulFunL2_inner_left (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (q : ℕ)
    (u v : DolbeaultL2 E M q) :
    ⟪smulFunL2 θ hθ q u, v⟫_ℂ = ⟪u, smulFunL2 θ hθ q v⟫_ℂ := by
  have hsmooth (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
      ∀ w : DolbeaultL2 E M q, ⟪smulFunL2 θ hθ q (embedL2 q α), w⟫_ℂ =
        ⟪embedL2 q α, smulFunL2 θ hθ q w⟫_ℂ := fun w ↦
    (denseRange_embedL2 q).induction_on w
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (smulFunL2 θ hθ q).continuous))
      fun β ↦ by
        rw [smulFunL2_embedL2, smulFunL2_embedL2, embedL2_inner, embedL2_inner,
          coe_smulFunType, coe_smulFunType]
        exact dolbeaultL2Inner_smulFunForm_left θ hθ α.1 β.1
  exact (denseRange_embedL2 q).induction_on u
    (isClosed_eq ((smulFunL2 θ hθ q).continuous.inner continuous_const)
      (continuous_id.inner continuous_const))
    fun α ↦ hsmooth α v

theorem smulFunL2_one (q : ℕ) :
    smulFunL2 (E := E) (M := M) (fun _ ↦ (1 : ℝ)) contMDiff_const q =
      ContinuousLinearMap.id ℂ (DolbeaultL2 E M q) := by
  refine dolbeaultL2_clm_ext fun α ↦ ?_
  rw [smulFunL2_embedL2, ContinuousLinearMap.id_apply]
  congr 1
  ext x v
  simp [coe_smulFunType, coe_smulFunForm]

theorem smulFunL2_add {θ₁ θ₂ : M → ℝ} (hθ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ₁)
    (hθ₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ₂) (q : ℕ) :
    smulFunL2 (fun x ↦ θ₁ x + θ₂ x) (hθ₁.add hθ₂) q =
      smulFunL2 θ₁ hθ₁ q + smulFunL2 θ₂ hθ₂ q := by
  refine dolbeaultL2_clm_ext fun α ↦ ?_
  rw [add_apply, smulFunL2_embedL2, smulFunL2_embedL2, smulFunL2_embedL2, ← map_add]
  congr 1
  ext x v
  simp [coe_smulFunType, coe_smulFunForm, add_smul]

theorem smulFunL2_mul {θ₁ θ₂ : M → ℝ} (hθ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ₁)
    (hθ₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ₂) (q : ℕ) :
    smulFunL2 (fun x ↦ θ₁ x * θ₂ x) (hθ₁.mul hθ₂) q =
      (smulFunL2 θ₁ hθ₁ q).comp (smulFunL2 θ₂ hθ₂ q) := by
  refine dolbeaultL2_clm_ext fun α ↦ ?_
  rw [ContinuousLinearMap.comp_apply, smulFunL2_embedL2, smulFunL2_embedL2, smulFunL2_embedL2]
  congr 1
  ext x v
  simp [coe_smulFunType, coe_smulFunForm, mul_smul]

theorem smulFunL2_sum {ι : Type*} (s : Finset ι) (θ : ι → M → ℝ)
    (hθ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (θ i)) (q : ℕ)
    (hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ ∑ i ∈ s, θ i x)) :
    smulFunL2 (fun x ↦ ∑ i ∈ s, θ i x) hsum q = ∑ i ∈ s, smulFunL2 (θ i) (hθ i) q := by
  refine dolbeaultL2_clm_ext fun α ↦ ?_
  rw [smulFunL2_embedL2, FunLike.coe_sum, Finset.sum_apply]
  have h1 : ∑ i ∈ s, smulFunL2 (θ i) (hθ i) q (embedL2 q α) =
      embedL2 q (∑ i ∈ s, smulFunType (θ i) (hθ i) α) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smulFunL2_embedL2 (θ i) (hθ i) q α
  rw [h1]
  congr 1
  ext x v
  have hval : (∑ i ∈ s, smulFunType (θ i) (hθ i) α).1.1 x v =
      ∑ i ∈ s, (smulFunType (θ i) (hθ i) α).1.1 x v := by
    classical
    clear hsum h1
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Submodule.coe_add,
        Subtype.coe_mk]
      exact congrArg (fun z ↦ (smulFunType (θ a) (hθ a) α).1.1 x v + z) ih
  rw [hval]
  simp only [coe_smulFunType, coe_smulFunForm, ContinuousAlternatingMap.smul_apply,
    Finset.sum_smul, ContinuousAlternatingMap.sum_apply]

end HilbertL2

/-! ### Part 2: Lax–Milgram Resolvent `R_{q, ε} = (I + ε Δ_q)⁻¹` -/

private structure SmoothEnergy (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (_hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (_ε : ℝ) (_hε : 0 < _ε) where
  val : (ofComplexManifold E M).typeForms (F := ℂ) 0 q

section EnergyInstances

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
    ⟪(ofComplexManifold E M).toEndomorphism x v,
      (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ}

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem SmoothEnergy.ext {q : ℕ} {ε : ℝ} {hε : 0 < ε}
    {α β : SmoothEnergy E M hJ q ε hε} (h : α.val = β.val) : α = β := by
  cases α; cases β; cases h; rfl

private instance {q : ℕ} {ε : ℝ} {hε : 0 < ε} : AddCommGroup (SmoothEnergy E M hJ q ε hε) where
  zero := ⟨0⟩
  add α β := ⟨α.val + β.val⟩
  neg α := ⟨-α.val⟩
  sub α β := ⟨α.val - β.val⟩
  add_assoc a b c := SmoothEnergy.ext (add_assoc a.val b.val c.val)
  zero_add a := SmoothEnergy.ext (zero_add a.val)
  add_zero a := SmoothEnergy.ext (add_zero a.val)
  add_comm a b := SmoothEnergy.ext (add_comm a.val b.val)
  neg_add_cancel a := SmoothEnergy.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := SmoothEnergy.ext (sub_eq_add_neg a.val b.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := SmoothEnergy.ext (zero_nsmul a.val)
  nsmul_succ n a := SmoothEnergy.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := SmoothEnergy.ext (zero_zsmul a.val)
  zsmul_succ' n a := SmoothEnergy.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := SmoothEnergy.ext (SubNegMonoid.zsmul_neg' n a.val)

private instance {q : ℕ} {ε : ℝ} {hε : 0 < ε} : Module ℂ (SmoothEnergy E M hJ q ε hε) where
  smul c α := ⟨c • α.val⟩
  one_smul a := SmoothEnergy.ext (one_smul ℂ a.val)
  mul_smul c d a := SmoothEnergy.ext (mul_smul c d a.val)
  smul_zero c := SmoothEnergy.ext (smul_zero c)
  smul_add c a b := SmoothEnergy.ext (smul_add c a.val b.val)
  add_smul c d a := SmoothEnergy.ext (add_smul c d a.val)
  zero_smul a := SmoothEnergy.ext (zero_smul ℂ a.val)

private instance smoothEnergyCore (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (q : ℕ) (ε : ℝ) (hε : 0 < ε) : InnerProductSpace.Core ℂ (SmoothEnergy E M hJ q ε hε) where
  inner α β :=
    dolbeaultL2Inner (0 + q) α.val.1 β.val.1 +
      (ε : ℂ) * dolbeaultL2Inner (0 + q) α.val.1 (dolbeaultLaplacian q β.val).1
  conj_inner_symm α β := by
    simp only [map_add, map_mul, Complex.conj_ofReal, dolbeaultL2Inner_conj_symm,
      dolbeaultL2Inner_dolbeaultLaplacian_symm hJ]
  re_inner_nonneg α := by
    rw [RCLike.re_to_complex, Complex.add_re, dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact add_nonneg (dolbeaultL2NormSq_nonneg _)
      (mul_nonneg hε.le (dolbeaultL2Inner_dolbeaultLaplacian_self_nonneg hJ α.val))
  add_left α₁ α₂ β := by
    change dolbeaultL2Inner (0 + q) (α₁.val + α₂.val).1 β.val.1 +
        (ε : ℂ) * dolbeaultL2Inner (0 + q) (α₁.val + α₂.val).1 (dolbeaultLaplacian q β.val).1 = _
    rw [Submodule.coe_add, dolbeaultL2Inner_add_left, dolbeaultL2Inner_add_left]
    ring
  smul_left α β c := by
    change dolbeaultL2Inner (0 + q) (c • α.val).1 β.val.1 +
        (ε : ℂ) * dolbeaultL2Inner (0 + q) (c • α.val).1 (dolbeaultLaplacian q β.val).1 = _
    rw [Submodule.coe_smul, dolbeaultL2Inner_smul_left, dolbeaultL2Inner_smul_left]
    ring
  definite α h := by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re, dolbeaultL2Inner_self_eq_ofReal] at hre
    have h1 : 0 ≤ dolbeaultL2NormSq (0 + q) α.val.1 := dolbeaultL2NormSq_nonneg _
    have h2 : 0 ≤ ε * (dolbeaultL2Inner (0 + q) α.val.1 (dolbeaultLaplacian q α.val).1).re :=
      mul_nonneg hε.le (dolbeaultL2Inner_dolbeaultLaplacian_self_nonneg hJ α.val)
    have h0 : dolbeaultL2NormSq (0 + q) α.val.1 = 0 := by linarith
    exact SmoothEnergy.ext (Subtype.ext (dolbeaultL2NormSq_eq_zero.mp h0))

private instance {q : ℕ} {ε : ℝ} {hε : 0 < ε} : NormedAddCommGroup (SmoothEnergy E M hJ q ε hε) :=
  (smoothEnergyCore hJ q ε hε).toNormedAddCommGroup

private instance {q : ℕ} {ε : ℝ} {hε : 0 < ε} :
    InnerProductSpace ℂ (SmoothEnergy E M hJ q ε hε) :=
  InnerProductSpace.ofCore (smoothEnergyCore hJ q ε hε).toCore

end EnergyInstances

section ResolventSection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
    ⟪(ofComplexManifold E M).toEndomorphism x v,
      (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)

private abbrev EnergyHilbert (q : ℕ) (ε : ℝ) (hε : 0 < ε) :=
  UniformSpace.Completion (SmoothEnergy E M hJ q ε hε)

private def embedEnergy (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ] EnergyHilbert hJ q ε hε where
  toFun α := ((⟨α⟩ : SmoothEnergy E M hJ q ε hε) : EnergyHilbert hJ q ε hε)
  map_add' α β := by
    change (((⟨α⟩ + ⟨β⟩ : SmoothEnergy E M hJ q ε hε) : EnergyHilbert hJ q ε hε)) = _
    exact UniformSpace.Completion.coe_add _ _
  map_smul' c α := by
    change (((c • (⟨α⟩ : SmoothEnergy E M hJ q ε hε) :
      SmoothEnergy E M hJ q ε hε) : EnergyHilbert hJ q ε hε)) = _
    exact UniformSpace.Completion.coe_smul c _

private theorem denseRange_embedEnergy (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    DenseRange (embedEnergy hJ q ε hε) := by
  have heq : Set.range (embedEnergy hJ q ε hε) =
      Set.range ((↑) : SmoothEnergy E M hJ q ε hε → EnergyHilbert hJ q ε hε) := by
    ext u
    exact ⟨fun ⟨α, hα⟩ ↦ ⟨⟨α⟩, hα⟩, fun ⟨α, hα⟩ ↦ ⟨α.val, hα⟩⟩
  rw [DenseRange, heq]
  exact UniformSpace.Completion.denseRange_coe

private theorem embedEnergy_inner (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ⟪embedEnergy hJ q ε hε α, embedEnergy hJ q ε hε β⟫_ℂ =
      dolbeaultL2Inner (0 + q) α.1 β.1 +
        (ε : ℂ) * dolbeaultL2Inner (0 + q) α.1 (dolbeaultLaplacian q β).1 :=
  UniformSpace.Completion.inner_coe (⟨α⟩ : SmoothEnergy E M hJ q ε hε)
    (⟨β⟩ : SmoothEnergy E M hJ q ε hε)

private theorem norm_embedL2_le_embedEnergy (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ‖embedL2 q α‖ ≤ 1 * ‖embedEnergy hJ q ε hε α‖ := by
  have hsq : ‖embedL2 q α‖ ^ 2 ≤ ‖embedEnergy hJ q ε hε α‖ ^ 2 := by
    rw [embedL2_norm_sq, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex,
      embedEnergy_inner]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, dolbeaultL2Inner_self_eq_ofReal]
    have hnonneg :
        0 ≤ ε * (dolbeaultL2Inner (0 + q) α.1 (dolbeaultLaplacian q α).1).re :=
      mul_nonneg hε.le (dolbeaultL2Inner_dolbeaultLaplacian_self_nonneg hJ α)
    linarith
  nlinarith [norm_nonneg (embedL2 q α), norm_nonneg (embedEnergy hJ q ε hε α)]

private def energyToL2 (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    EnergyHilbert hJ q ε hε →L[ℂ] DolbeaultL2 E M q :=
  (embedL2 q).extendOfNorm (embedEnergy hJ q ε hε)

private theorem energyToL2_embedEnergy (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    energyToL2 hJ q ε hε (embedEnergy hJ q ε hε α) = embedL2 q α :=
  LinearMap.extendOfNorm_eq (denseRange_embedEnergy hJ q ε hε)
    ⟨1, norm_embedL2_le_embedEnergy hJ q ε hε⟩ α

private theorem opNorm_energyToL2_le (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ‖energyToL2 hJ q ε hε‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_embedEnergy hJ q ε hε) zero_le_one
    (norm_embedL2_le_embedEnergy hJ q ε hε)

/-- **The Lax–Milgram Dolbeault resolvent `R_{q, ε} = (I + ε Δ_q)⁻¹`** on `DolbeaultL2 E M q`,
defined as `J ∘ J†` where `J : EnergyHilbert →L[ℂ] DolbeaultL2` is the contractive embedding of
the `(I + ε Δ_q)`-energy Hilbert space. -/
def dolbeaultResolvent (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q :=
  (energyToL2 hJ q ε hε).comp (energyToL2 hJ q ε hε).adjoint

theorem norm_dolbeaultResolvent_le (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ‖dolbeaultResolvent hJ q ε hε‖ ≤ 1 := by
  have h1 : ‖energyToL2 hJ q ε hε‖ ≤ 1 := opNorm_energyToL2_le hJ q ε hε
  have h2 : ‖(energyToL2 hJ q ε hε).adjoint‖ ≤ 1 := by
    simpa [LinearIsometryEquiv.norm_map] using h1
  calc ‖dolbeaultResolvent hJ q ε hε‖
      ≤ ‖energyToL2 hJ q ε hε‖ * ‖(energyToL2 hJ q ε hε).adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_dolbeaultResolvent_apply_le (q : ℕ) (ε : ℝ) (hε : 0 < ε) (u : DolbeaultL2 E M q) :
    ‖dolbeaultResolvent hJ q ε hε u‖ ≤ ‖u‖ := by
  simpa using (dolbeaultResolvent hJ q ε hε).le_of_opNorm_le
    (norm_dolbeaultResolvent_le hJ q ε hε) u

theorem norm_dolbeaultResolvent_pow_apply_le (q : ℕ) (ε : ℝ) (hε : 0 < ε) (k : ℕ)
    (u : DolbeaultL2 E M q) :
    ‖(dolbeaultResolvent hJ q ε hε ^ k) u‖ ≤ ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (norm_dolbeaultResolvent_apply_le hJ q ε hε _).trans ih

theorem dolbeaultResolvent_isSymmetric (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ((dolbeaultResolvent hJ q ε hε : DolbeaultL2 E M q →L[ℂ] DolbeaultL2 E M q) :
      DolbeaultL2 E M q →ₗ[ℂ] DolbeaultL2 E M q).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, dolbeaultResolvent, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem dolbeaultResolvent_inner_self_nonneg (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : DolbeaultL2 E M q) :
    0 ≤ (⟪u, dolbeaultResolvent hJ q ε hε u⟫_ℂ).re := by
  rw [dolbeaultResolvent, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg _

theorem dolbeaultResolvent_injective (q : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (dolbeaultResolvent hJ q ε hε) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hadj0 : (energyToL2 hJ q ε hε).adjoint u = 0 := by
    have hsq : ‖(energyToL2 hJ q ε hε).adjoint u‖ ^ 2 = 0 := by
      have h1 : ⟪u, dolbeaultResolvent hJ q ε hε u⟫_ℂ = 0 := by rw [hu, inner_zero_right]
      rw [dolbeaultResolvent, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K] at h1
      exact Complex.ofReal_eq_zero.mp (by simpa using h1)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine dolbeaultL2_ext_inner fun α ↦ ?_
  rw [inner_zero_right, ← energyToL2_embedEnergy hJ q ε hε α,
    ← ContinuousLinearMap.adjoint_inner_right, hadj0, inner_zero_right]

/-- **Weak PDE identity for `R_{q, ε}`**: for every smooth `α` and every `u ∈ DolbeaultL2`,
`⟪(I + ε Δ_q) α, R_{q, ε} u⟫ = ⟪α, u⟫`. -/
theorem dolbeaultResolvent_weak_eq (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (u : DolbeaultL2 E M q) :
    ⟪embedL2 q (α + (ε : ℂ) • dolbeaultLaplacian q α),
        dolbeaultResolvent hJ q ε hε u⟫_ℂ = ⟪embedL2 q α, u⟫_ℂ := by
  have hJ_pair (w : EnergyHilbert hJ q ε hε) :
      ⟪embedL2 q (α + (ε : ℂ) • dolbeaultLaplacian q α),
          energyToL2 hJ q ε hε w⟫_ℂ = ⟪embedEnergy hJ q ε hε α, w⟫_ℂ := by
    refine (denseRange_embedEnergy hJ q ε hε).induction_on w
      (isClosed_eq (continuous_const.inner (energyToL2 hJ q ε hε).continuous)
        (continuous_const.inner continuous_id)) fun β ↦ ?_
    rw [energyToL2_embedEnergy, embedL2_inner, embedEnergy_inner, Submodule.coe_add,
      Submodule.coe_smul, dolbeaultL2Inner_add_left, dolbeaultL2Inner_smul_left,
      Complex.conj_ofReal, dolbeaultL2Inner_dolbeaultLaplacian_symm hJ]
  rw [dolbeaultResolvent, ContinuousLinearMap.comp_apply, hJ_pair,
    ContinuousLinearMap.adjoint_inner_right, energyToL2_embedEnergy]

/-- **Fixed `(I + Δ_q)` weak PDE identity for `R_{q, ε}`**: for every smooth `α` and `u`,
`⟪(I + Δ_q) α, R_{q, ε} u⟫ = ⟪α, ε⁻¹ • u + (1 - ε⁻¹) • R_{q, ε} u⟫`. -/
theorem dolbeaultResolvent_weak_unit_eq (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (u : DolbeaultL2 E M q) :
    ⟪embedL2 q (α + dolbeaultLaplacian q α), dolbeaultResolvent hJ q ε hε u⟫_ℂ =
      ⟪embedL2 q α,
        ((ε⁻¹ : ℝ) : ℂ) • u + ((1 - ε⁻¹ : ℝ) : ℂ) • dolbeaultResolvent hJ q ε hε u⟫_ℂ := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have h1 := congrArg (fun z : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) * z)
    (dolbeaultResolvent_weak_eq hJ q ε hε α u)
  have hsplit : α + dolbeaultLaplacian q α =
      ((ε⁻¹ : ℝ) : ℂ) • (α + (ε : ℂ) • dolbeaultLaplacian q α) +
        ((1 - ε⁻¹ : ℝ) : ℂ) • α := by
    rw [smul_add, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hε0, one_smul]
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [hsplit, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, h1, inner_add_right, inner_smul_right,
    inner_smul_right]

/-- Exact inversion of `I + ε Δ_q` on smooth `(0, q)`-forms. -/
theorem dolbeaultResolvent_apply_add_smul_laplacian (q : ℕ) (ε : ℝ) (hε : 0 < ε)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    dolbeaultResolvent hJ q ε hε (embedL2 q (α + (ε : ℂ) • dolbeaultLaplacian q α)) =
      embedL2 q α := by
  refine dolbeaultL2_ext_inner fun β ↦ ?_
  have hsymm := dolbeaultResolvent_isSymmetric hJ q ε hε (embedL2 q β)
    (embedL2 q (α + (ε : ℂ) • dolbeaultLaplacian q α))
  simp only [ContinuousLinearMap.coe_coe] at hsymm
  rw [← hsymm, ← inner_conj_symm, dolbeaultResolvent_weak_eq hJ q ε hε α (embedL2 q β),
    inner_conj_symm]

/-- Action of `R_{q, ε}` on a smooth eigenform of `Δ_q` with real eigenvalue `lam ≥ 0`. -/
theorem dolbeaultResolvent_apply_eigenform (q : ℕ) (ε : ℝ) (hε : 0 < ε) {lam : ℝ} (hlam : 0 ≤ lam)
    {α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q}
    (hα : dolbeaultLaplacian q α = (lam : ℂ) • α) :
    dolbeaultResolvent hJ q ε hε (embedL2 q α) =
      (((1 + ε * lam)⁻¹ : ℝ) : ℂ) • embedL2 q α := by
  have hpos : 0 < 1 + ε * lam := by nlinarith
  have hne : ((1 + ε * lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hcomb : α + (ε : ℂ) • dolbeaultLaplacian q α = ((1 + ε * lam : ℝ) : ℂ) • α := by
    rw [hα, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, add_smul,
      one_smul]
  have hinv := dolbeaultResolvent_apply_add_smul_laplacian hJ q ε hε α
  rw [hcomb, map_smul, map_smul] at hinv
  have hscale := congrArg (fun v : DolbeaultL2 E M q ↦ (((1 + ε * lam)⁻¹ : ℝ) : ℂ) • v) hinv
  rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hne, one_smul] at hscale
  simpa only [Complex.ofReal_inv] using hscale

end ResolventSection

/-! ### Part 3: Chart Localization `chartLocL2` and Quantitative Elliptic Regularity -/

section ChartSobolev

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Coordinate formula for `chartMap` on `(chartAt E x₀).source`. -/
theorem chartMap_eq_chartCoordCLE {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {x : M} (hx : x ∈ (chartAt E x₀).source) :
    chartMap eE x₀ x = chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x) := by
  have hpt : chartPt eE x₀ (chartMap eE x₀ x) = x := chartPt_chartMap eE x₀ hx
  rw [chartPt_def] at hpt
  have htgt : (chartCoordCLE eE).symm (chartMap eE x₀ x) ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (mem_chartDomain_iff eE x₀).mp (chartMap_mem_chartDomain eE x₀ hx)
  have h1 := congrArg (fun z ↦ chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ z)) hpt
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv htgt, ContinuousLinearEquiv.apply_symm_apply] at h1
  exact h1

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Continuity of `chartMap eE x₀` on `(chartAt E x₀).source`. -/
theorem continuousOn_chartMap {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) :
    ContinuousOn (chartMap eE x₀) (chartAt E x₀).source := by
  have hcont : ContinuousOn (fun x ↦ chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x))
      (chartAt E x₀).source :=
    (chartCoordCLE eE).continuous.comp_continuousOn
      ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) x₀).mono (by simp))
  exact hcont.congr fun x hx ↦ chartMap_eq_chartCoordCLE eE x₀ hx

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem continuousOn_chartMetricOp_quad {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {K : Set (CoordinateSpace (2 * n))} (hKU : K ⊆ chartDomain eE x₀)
    (S : Set ↥(zeroQSubmodule n q)) :
    ContinuousOn (fun p : CoordinateSpace (2 * n) × ↥(zeroQSubmodule n q) ↦
      (⟪p.2, chartMetricOp eE x₀ q p.1 p.2⟫_ℂ).re) (K ×ˢ S) := by
  have hH : ContinuousOn (fun p : CoordinateSpace (2 * n) × ↥(zeroQSubmodule n q) ↦
      chartMetricOp eE x₀ q p.1 p.2) (K ×ˢ S) :=
    (((ContinuousLinearMap.restrictScalarsL ℂ ↥(zeroQSubmodule n q)
          ↥(zeroQSubmodule n q) ℝ ℝ).continuous.comp_continuousOn
        ((contDiffOn_chartMetricOp eE x₀ q).continuousOn.mono hKU)).comp
      continuous_fst.continuousOn
      (fun (p : CoordinateSpace (2 * n) × ↥(zeroQSubmodule n q)) (hp : p ∈ K ×ˢ S) ↦ hp.1))
    |>.clm_apply continuous_snd.continuousOn
  exact Complex.continuous_re.comp_continuousOn (continuous_snd.continuousOn.inner hH)

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [ChartedSpace E M]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℂ E] [NormedSpace ℂ E] [NormedAddCommGroup E] in
private theorem exists_quad_lower_bound_of_compact {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {K : Set X} (hK : IsCompact K) (T : X → V →L[ℂ] V)
    (hcont : ContinuousOn (fun p : X × V ↦ (⟪p.2, T p.1 p.2⟫_ℂ).re) (K ×ˢ Metric.sphere 0 1))
    (hpos : ∀ y ∈ K, ∀ v : V, v ≠ 0 → 0 < (⟪v, T y v⟫_ℂ).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ v : V, c * ‖v‖ ^ 2 ≤ (⟪v, T y v⟫_ℂ).re := by
  by_cases hV : ∃ v₀ : V, v₀ ≠ 0
  · by_cases hKne : K.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hV
      have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := by
        refine ⟨(‖v₀‖⁻¹ : ℝ) • v₀, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
      obtain ⟨⟨y₀, w₀⟩, ⟨hy₀, hw₀⟩, hmin⟩ :=
        (hK.prod (isCompact_sphere (0 : V) 1)).exists_isMinOn (hKne.prod hS_ne) hcont
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0
        have h1 : ‖w₀‖ = 1 := by simpa using hw₀
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      refine ⟨(⟪w₀, T y₀ w₀⟫_ℂ).re, hpos y₀ hy₀ w₀ hw₀_ne, fun y hy v ↦ ?_⟩
      by_cases hv : v = 0
      · rw [hv, norm_zero, sq, mul_zero, mul_zero, inner_zero_left, Complex.zero_re]
      · let w : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        have hw : w ∈ Metric.sphere (0 : V) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have hle : (⟪w₀, T y₀ w₀⟫_ℂ).re ≤ (⟪w, T y w⟫_ℂ).re :=
          isMinOn_iff.mp hmin (y, w) ⟨hy, hw⟩
        have hscale : (⟪w, T y w⟫_ℂ).re = ‖v‖⁻¹ ^ 2 * (⟪v, T y v⟫_ℂ).re := by
          simp only [w, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
          rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        have hcancel : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * (⟪v, T y v⟫_ℂ).re) = (⟪v, T y v⟫_ℂ).re := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_pow, one_mul]
        linarith
    · exact ⟨1, one_pos, fun y hy _ ↦ (hKne ⟨y, hy⟩).elim⟩
  · refine ⟨1, one_pos, fun _ _ v ↦ ?_⟩
    have hv : v = 0 := by by_contra hne; exact hV ⟨v, hne⟩
    rw [hv, norm_zero, sq, mul_zero, mul_zero, inner_zero_left, Complex.zero_re]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Uniform positive lower bound for `chartMetricOp` on any compact subset `K ⊆ chartDomain`. -/
theorem exists_chartMetricOp_lower_bound {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K)
    (hKU : K ⊆ chartDomain eE x₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ v : ↥(zeroQSubmodule n q),
      c * ‖v‖ ^ 2 ≤ (⟪v, chartMetricOp eE x₀ q y v⟫_ℂ).re :=
  exists_quad_lower_bound_of_compact hK (chartMetricOp eE x₀ q)
    (continuousOn_chartMetricOp_quad eE x₀ q hKU (Metric.sphere 0 1))
    (fun _ hy _ hv ↦ (isPosDefHermitian_chartMetricOp eE x₀ q (hKU hy)).inner_pos hv)

omit [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Existence of a compactly supported complex Schwartz cutoff equal to `1` near a compact
subset `K ⊆ chartDomain eE x₀` and supported inside `chartDomain eE x₀`. -/
theorem exists_schwartz_one_nhds_tsupport_subset {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K) (hKU : K ⊆ chartDomain eE x₀) :
    ∃ ψ : 𝓢(CoordinateSpace (2 * n), ℂ),
      HasCompactSupport (ψ : CoordinateSpace (2 * n) → ℂ) ∧
      tsupport (ψ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀ ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ψ y = 1) := by
  obtain ⟨σ, hσ_cd, hσ_one, hσ_supp, hσ_sub, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) (isOpen_chartDomain eE x₀) hKU
  have hσ_diff : ContDiff ℝ ∞ σ := contMDiff_iff_contDiff.mp hσ_cd
  let f : CoordinateSpace (2 * n) → ℂ := fun y ↦ (σ y : ℂ)
  have hf_cd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hσ_diff
  have hf_supp : HasCompactSupport f := hσ_supp.comp_left Complex.ofReal_zero
  let ψ : 𝓢(CoordinateSpace (2 * n), ℂ) := hf_supp.toSchwartzMap hf_cd
  have hψ_coe : (ψ : CoordinateSpace (2 * n) → ℂ) = f := funext fun y ↦ by
    exact HasCompactSupport.toSchwartzMap_toFun hf_supp hf_cd y
  refine ⟨ψ, hψ_coe ▸ hf_supp, ?_, ?_⟩
  · rw [hψ_coe]
    refine (closure_mono (Function.support_subset_iff'.mpr fun y hy ↦ ?_)).trans hσ_sub
    simp [f, Function.notMem_support.mp hy]
  · intro x hx
    have hnhds : ∀ᶠ y in 𝓝 x, σ y = 1 :=
      Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) hσ_one
    filter_upwards [hnhds] with y hy
    rw [congrFun hψ_coe y]
    simp [f, hy]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Smoothness of a chart `(0, q)`-form multiplied by a Schwartz cutoff supported in the chart. -/
theorem contDiff_mul_chartZeroQ {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {q : ℕ} (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ContDiff ℝ ∞ (fun y ↦ η y • chartZeroQ eE x₀ α y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ chartDomain eE x₀
  · exact (η.smooth ⊤).contDiffAt.smul
      ((contDiffOn_chartZeroQ eE x₀ α).contDiffAt ((isOpen_chartDomain eE x₀).mem_nhds hy))
  · have hnot : y ∉ tsupport (η : CoordinateSpace (2 * n) → ℂ) := fun h ↦ hy (hη_sub h)
    refine (contDiffAt_const (c := (0 : ↥(zeroQSubmodule n q)))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
    change η z = 0 at hz
    simp [hz]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Compact support of a chart `(0, q)`-form multiplied by a compactly supported cutoff. -/
theorem hasCompactSupport_mul_chartZeroQ {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) {q : ℕ} {η : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    HasCompactSupport (fun y ↦ η y • chartZeroQ eE x₀ α y) :=
  hη.mono (Function.support_subset_iff'.mpr fun y hy ↦ by
    simp [Function.notMem_support.mp hy])

private def chartLocSmooth {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ]
      H^{0}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) where
  toFun α :=
    SchwartzMap.toBesselPotentialSpaceCLM 0 2
      ((hasCompactSupport_mul_chartZeroQ eE x₀ hη α).toSchwartzMap
        (contDiff_mul_chartZeroQ eE x₀ η hη_sub α))
  map_add' α β := by
    rw [← map_add]
    congr 1
    ext y
    rw [add_apply, HasCompactSupport.toSchwartzMap_toFun, HasCompactSupport.toSchwartzMap_toFun,
      HasCompactSupport.toSchwartzMap_toFun, chartZeroQ_add, smul_add]
  map_smul' c α := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext y
    rw [smul_apply, HasCompactSupport.toSchwartzMap_toFun, HasCompactSupport.toSchwartzMap_toFun,
      chartZeroQ_smul, smul_comm]

private theorem exists_bound_chartLocSmooth {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (x₀ : M) (q : ℕ) (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      ‖chartLocSmooth eE x₀ q η hη hη_sub α‖ ≤ C * ‖embedL2 q α‖ := by
  let K := tsupport (η : CoordinateSpace (2 * n) → ℂ)
  obtain ⟨c, hc_pos, hc⟩ := exists_chartMetricOp_lower_bound eE x₀ q hη hη_sub
  -- Choose a smooth cutoff `θ : M → ℝ` equal to `1` on `chartPt '' K` and supported in `chartAt`.
  let KM : Set M := chartPt eE x₀ '' K
  have hKM_comp : IsCompact KM :=
    hη.image_of_continuousOn ((continuousOn_chartPt eE x₀).mono hη_sub)
  have hKM_sub : KM ⊆ (chartAt E x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact chartPt_mem_source eE x₀ (hη_sub hy)
  obtain ⟨θ, hθ_cd, hθ_one, -, hθ_sub, hθ_Icc⟩ :=
    hKM_comp.exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, E)) (chartAt E x₀).open_source hKM_sub
  have hθ_le : ∀ x, |θ x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hθ_Icc x).1]
    exact (hθ_Icc x).2
  -- Uniform bound on `‖η y‖` over `K`.
  have hM_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖η y‖ ≤ B := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, -, hy₀⟩ := hη.exists_isMaxOn hKne η.continuous.norm.continuousOn
      refine ⟨‖η y₀‖, norm_nonneg _, fun y ↦ ?_⟩
      by_cases hy : y ∈ K
      · exact hy₀ hy
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · refine ⟨0, le_rfl, fun y ↦ ?_⟩
      have hnot : y ∉ K := fun hy ↦ hKne ⟨y, hy⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
  obtain ⟨B, hB_nonneg, hB⟩ := hM_ex
  let C : ℝ := B / Real.sqrt c
  have hC_nonneg : 0 ≤ C := div_nonneg hB_nonneg (Real.sqrt_nonneg c)
  refine ⟨C, hC_nonneg, fun α ↦ ?_⟩
  let α' := smulFunType θ hθ_cd α
  have hα'_supp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) α'.1.1 ⊆
      (chartAt E x₀).source := by
    refine (closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ ?_)).trans hθ_sub
    have hθ0 : θ x = 0 := Function.notMem_support.mp hx
    rw [coe_smulFunType, coe_smulFunForm, hθ0, zero_smul]
    rfl
  have hα'_chart (y : CoordinateSpace (2 * n)) (hy : y ∈ chartDomain eE x₀) :
      chartZeroQ eE x₀ α' y = (θ (chartPt eE x₀ y) : ℂ) • chartZeroQ eE x₀ α y := by
    rw [chartZeroQ_def, chartZeroQ_def,
      chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hy,
      chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hy]
    have hpt : α'.1.1 (chartPt eE x₀ y) = (θ (chartPt eE x₀ y) : ℂ) • α.1.1 (chartPt eE x₀ y) := by
      rw [coe_smulFunType, coe_smulFunForm, Complex.coe_smul]
    rw [hpt]
    have hcomp :
        (((θ (chartPt eE x₀ y) : ℝ) : ℂ) • α.1.1 (chartPt eE x₀ y)).compContinuousLinearMap
          (chartTangentMap eE x₀ y) =
        ((θ (chartPt eE x₀ y) : ℝ) : ℂ) •
          ((α.1.1 (chartPt eE x₀ y)).compContinuousLinearMap (chartTangentMap eE x₀ y)) := by
      ext v; rfl
    rw [hcomp, map_smul, map_smul]
  have hα'_eq_K (y : CoordinateSpace (2 * n)) (hy : y ∈ K) :
      chartZeroQ eE x₀ α' y = chartZeroQ eE x₀ α y := by
    have hyKM : chartPt eE x₀ y ∈ KM := ⟨y, hy, rfl⟩
    have hθ1 : θ (chartPt eE x₀ y) = 1 :=
      (Filter.Eventually.filter_mono (nhds_le_nhdsSet hyKM) hθ_one).self_of_nhds
    rw [hα'_chart y (hη_sub hy), hθ1, Complex.ofReal_one, one_smul]
  let fS : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
    (hasCompactSupport_mul_chartZeroQ eE x₀ hη α).toSchwartzMap
      (contDiff_mul_chartZeroQ eE x₀ η hη_sub α)
  have hnorm_sq : ‖chartLocSmooth eE x₀ q η hη hη_sub α‖ ^ 2 =
      ∫ y, ‖η y • chartZeroQ eE x₀ α y‖ ^ 2 := by
    rw [chartLocSmooth, LinearMap.coe_mk, AddHom.coe_mk, ← BesselPotentialSpace.norm_toLp_eq,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    have h2 : ‖fS.toLp 2 volume‖ ^ 2 = ∫ y, ‖fS y‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def]
      have hint : Integrable (fun y ↦ ⟪fS.toLp 2 volume y, fS.toLp 2 volume y⟫_ℂ) :=
        L2.integrable_inner _ _
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      refine integral_congr_ae ((fS.coeFn_toLp 2 volume).mono fun y hy ↦ ?_)
      dsimp only
      rw [hy, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [fS]
  have hint_cd : IntegrableOn (fun y ↦
      ⟪chartZeroQ eE x₀ α' y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ)
      (chartDomain eE x₀) volume := by
    have hcomp_img : IsCompact (chartMap eE x₀ '' tsupport θ) := by
      have hts_comp : IsCompact (tsupport θ) := IsCompact.of_isClosed_subset isCompact_univ
        (isClosed_tsupport θ) (subset_univ _)
      exact hts_comp.image_of_continuousOn ((continuousOn_chartMap eE x₀).mono hθ_sub)
    have hcont : ContinuousOn (fun y ↦
        ⟪chartZeroQ eE x₀ α' y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ)
        (chartDomain eE x₀) :=
      (contDiffOn_chartZeroQ eE x₀ α').continuousOn.inner
        (((ContinuousLinearMap.restrictScalarsL ℂ ↥(zeroQSubmodule n q)
            ↥(zeroQSubmodule n q) ℝ ℝ).continuous.comp_continuousOn
          (contDiffOn_chartMetricOp eE x₀ q).continuousOn).clm_apply
          (contDiffOn_chartZeroQ eE x₀ α').continuousOn)
    have hsub_cd : chartMap eE x₀ '' tsupport θ ⊆ chartDomain eE x₀ := by
      rintro _ ⟨x, hx, rfl⟩
      exact chartMap_mem_chartDomain eE x₀ (hθ_sub hx)
    have h1 : IntegrableOn (fun y ↦
        ⟪chartZeroQ eE x₀ α' y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ)
        (chartMap eE x₀ '' tsupport θ) volume :=
      (hcont.mono hsub_cd).integrableOn_compact hcomp_img
    have hind : IntegrableOn ((chartMap eE x₀ '' tsupport θ).indicator fun y ↦
        ⟪chartZeroQ eE x₀ α' y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ)
        (chartDomain eE x₀) volume :=
      (integrableOn_indicator_iff hcomp_img.isClosed.measurableSet.nullMeasurableSet).mpr
        (by rwa [Set.inter_eq_left.mpr hsub_cd])
    refine hind.congr_fun (fun y hy ↦ ?_) (isOpen_chartDomain eE x₀).measurableSet
    by_cases hmem : y ∈ chartMap eE x₀ '' tsupport θ
    · exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hmem]
      have hθ0 : θ (chartPt eE x₀ y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ hmem ?_
        exact ⟨chartPt eE x₀ y, hm, chartMap_chartPt eE x₀ hy⟩
      rw [hα'_chart y hy, hθ0, Complex.ofReal_zero, zero_smul, inner_zero_left]
  have hL2_α' : dolbeaultL2NormSq (0 + q) α'.1 =
      ∫ y in chartDomain eE x₀,
        (⟪chartZeroQ eE x₀ α' y, chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re := by
    have hre := congrArg Complex.re
      (dolbeaultL2Inner_eq_setIntegral_chartMetricOp eE x₀ α' α' hα'_supp)
    rw [dolbeaultL2Inner_self_eq_ofReal, Complex.ofReal_re, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_cd] at hre
    exact hre
  have hsq : ‖chartLocSmooth eE x₀ q η hη hη_sub α‖ ^ 2 ≤ (C * ‖embedL2 q α‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, embedL2_norm_sq]
    have hzero_out : ∀ y ∉ chartDomain eE x₀, ‖η y • chartZeroQ eE x₀ α y‖ ^ 2 = 0 := by
      intro y hy
      have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_sub h)
      simp [hη0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hCsq : C ^ 2 = B ^ 2 / c := by
      simp only [C, div_pow, Real.sq_sqrt hc_pos.le]
    rw [hCsq]
    have hle_α' : dolbeaultL2NormSq (0 + q) α'.1 ≤ dolbeaultL2NormSq (0 + q) α.1 := by
      have h1 := dolbeaultL2NormSq_smulFunType_le θ hθ_cd zero_le_one hθ_le α
      rw [one_pow, one_mul] at h1
      exact h1
    have hstep : ∫ y in chartDomain eE x₀, ‖η y • chartZeroQ eE x₀ α y‖ ^ 2 ≤
        (B ^ 2 / c) * dolbeaultL2NormSq (0 + q) α'.1 := by
      rw [hL2_α', ← integral_const_mul]
      have hintL : IntegrableOn (fun y ↦ ‖η y • chartZeroQ eE x₀ α y‖ ^ 2)
          (chartDomain eE x₀) volume := by
        have hcontL : Continuous (fun y ↦ ‖η y • chartZeroQ eE x₀ α y‖ ^ 2) :=
          ((contDiff_mul_chartZeroQ eE x₀ η hη_sub α).continuous.norm).pow 2
        have hsuppL : HasCompactSupport (fun y ↦ ‖η y • chartZeroQ eE x₀ α y‖ ^ 2) :=
          (hasCompactSupport_mul_chartZeroQ eE x₀ hη α).mono
            (Function.support_subset_iff'.mpr fun y hy ↦ by
              simp [Function.notMem_support.mp hy])
        exact (hcontL.integrable_of_hasCompactSupport hsuppL).integrableOn
      have hintR : IntegrableOn (fun y ↦
          (B ^ 2 / c) * (⟪chartZeroQ eE x₀ α' y,
            chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re)
          (chartDomain eE x₀) volume :=
        (Complex.reCLM.integrable_comp hint_cd).const_mul (B ^ 2 / c)
      refine setIntegral_mono_on hintL hintR (isOpen_chartDomain eE x₀).measurableSet fun y hy ↦ ?_
      by_cases hyK : y ∈ K
      · rw [norm_smul, mul_pow, ← hα'_eq_K y hyK]
        have h1 : ‖η y‖ ^ 2 ≤ B ^ 2 := sq_le_sq₀ (norm_nonneg _) hB_nonneg |>.mpr (hB y)
        have h2 := hc y hyK (chartZeroQ eE x₀ α' y)
        have h3 : ‖chartZeroQ eE x₀ α' y‖ ^ 2 ≤
            c⁻¹ * (⟪chartZeroQ eE x₀ α' y,
              chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re := by
          rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]
          exact h2
        calc ‖η y‖ ^ 2 * ‖chartZeroQ eE x₀ α' y‖ ^ 2
            ≤ B ^ 2 * (c⁻¹ * (⟪chartZeroQ eE x₀ α' y,
                chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re) :=
              mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg _)
          _ = (B ^ 2 / c) * (⟪chartZeroQ eE x₀ α' y,
                chartMetricOp eE x₀ q y (chartZeroQ eE x₀ α' y)⟫_ℂ).re := by ring
      · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hyK
        rw [hη0, zero_smul, norm_zero, sq, mul_zero]
        exact mul_nonneg (div_nonneg (sq_nonneg _) hc_pos.le)
          ((isPosDefHermitian_chartMetricOp eE x₀ q hy).inner_nonneg _)
    exact hstep.trans (mul_le_mul_of_nonneg_left hle_α' (div_nonneg (sq_nonneg _) hc_pos.le))
  nlinarith [norm_nonneg (chartLocSmooth eE x₀ q η hη hη_sub α),
    mul_nonneg hC_nonneg (norm_nonneg (embedL2 q α))]

/-- **Bounded chart localization `DolbeaultL2 →L[ℂ] H^0(ℝ^{2n}; Λ^{0,q})`** multiplying by a
compactly supported Schwartz cutoff `η` inside `chartDomain eE x₀`. -/
def chartLocL2 {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀) :
    DolbeaultL2 E M q →L[ℂ] H^{0}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
  (chartLocSmooth eE x₀ q η hη hη_sub).extendOfNorm (embedL2 q)

theorem chartLocL2_embedL2 {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    chartLocL2 eE x₀ q η hη hη_sub (embedL2 q α) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((hasCompactSupport_mul_chartZeroQ eE x₀ hη α).toSchwartzMap
          (contDiff_mul_chartZeroQ eE x₀ η hη_sub α)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_chartLocSmooth eE x₀ q η hη hη_sub
  exact LinearMap.extendOfNorm_eq (denseRange_embedL2 q) ⟨C, hC⟩ α

theorem chartLocL2_embedL2_toLp {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ((chartLocL2 eE x₀ q η hη hη_sub (embedL2 q α)).toLp :
        CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)) =ᵐ[volume]
      fun y ↦ η y • chartZeroQ eE x₀ α y := by
  rw [chartLocL2_embedL2, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  filter_upwards [((hasCompactSupport_mul_chartZeroQ eE x₀ hη α).toSchwartzMap
    (contDiff_mul_chartZeroQ eE x₀ η hη_sub α)).coeFn_toLp 2 volume] with y hy
  simpa using hy

/-- Cutoff compatibility on `H^0`: if `χ * η = χ` everywhere, then multiplying `chartLocL2 η u`
by `χ` in `H^0` recovers `chartLocL2 χ u`. -/
theorem smulLeftCLM_chartLocL2 {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {χ η : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hmul : ∀ y, χ y * η y = χ y) (u : DolbeaultL2 E M q) :
    BesselPotentialSpace.smulLeftCLM 0 χ (chartLocL2 eE x₀ q η hη hη_sub u) =
      chartLocL2 eE x₀ q χ hχ hχ_sub u := by
  have hclm : (BesselPotentialSpace.smulLeftCLM 0 χ).comp (chartLocL2 eE x₀ q η hη hη_sub) =
      chartLocL2 eE x₀ q χ hχ hχ_sub := by
    refine dolbeaultL2_clm_ext fun α ↦ ?_
    rw [ContinuousLinearMap.comp_apply, chartLocL2_embedL2, chartLocL2_embedL2]
    refine BesselPotentialSpace.ext ?_
    refine DFunLike.ext _ _ fun φ ↦ ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM (p := 2),
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM (p := 2),
      SchwartzMap.toTemperedDistributionCLM_apply_apply
        (μ := (volume : Measure (CoordinateSpace (2 * n)))),
      SchwartzMap.toTemperedDistributionCLM_apply_apply
        (μ := (volume : Measure (CoordinateSpace (2 * n))))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have h1 : (SchwartzMap.smulLeftCLM ℂ (χ : CoordinateSpace (2 * n) → ℂ) φ) y = χ y * φ y := by
      rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth]
      rfl
    simp only [h1, HasCompactSupport.toSchwartzMap_toFun]
    rw [smul_smul, smul_smul, mul_comm (χ y) (φ y), mul_assoc, hmul y]
  exact DFunLike.congr_fun hclm u

/-- **`L²` chart pairing identity**: for any smooth global `(0, q)`-form `β` whose support lies
inside `chartPt '' K` where `η = 1` on `K`, the global inner product `⟪embedL2 β, u⟫` equals
the chart integral `∫_{chartDomain} ⟪H_q (chartZeroQ β), (chartLocL2 η u).toLp⟫`. -/
theorem inner_embedL2_eq_chartLocL2 {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (q : ℕ) {η : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    {K : Set (CoordinateSpace (2 * n))} (hK : IsCompact K) (hKU : K ⊆ chartDomain eE x₀)
    (hηK : ∀ y ∈ K, η y = 1)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    (hβ_supp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) β.1.1 ⊆ chartPt eE x₀ '' K)
    (u : DolbeaultL2 E M q) :
    ⟪embedL2 q β, u⟫_ℂ =
      ∫ y in chartDomain eE x₀,
        ⟪chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y),
          (chartLocL2 eE x₀ q η hη hη_sub u).toLp y⟫_ℂ := by
  let g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) := by
    classical
    exact fun y ↦ if y ∈ chartDomain eE x₀ then
      chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y) else 0
  have hg_zero_notK (y : CoordinateSpace (2 * n)) (hy : y ∉ K) : g y = 0 := by
    classical
    simp only [g]
    split_ifs with hyd
    · have hp_not : chartPt eE x₀ y ∉ _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) β.1.1 := by
        intro hmem
        obtain ⟨z, hz, hpt⟩ := hβ_supp hmem
        have hyz : y = z := by
          rw [← chartMap_chartPt eE x₀ hyd, ← hpt, chartMap_chartPt eE x₀ (hKU hz)]
        exact hy (hyz ▸ hz)
      have hβ0 : β.1.1 (chartPt eE x₀ y) = 0 := image_eq_zero_of_notMem_tsupport hp_not
      have hcz0 : chartZeroQ eE x₀ β y = 0 := by
        rw [chartZeroQ_def, chartPullbackForm_eq_comp_chartTangentMap eE x₀ _ hyd, hβ0]
        have h0 : ContinuousAlternatingMap.compContinuousLinearMap
            (0 : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ y) [⋀^Fin (0 + q)]→L[ℝ] ℂ)
            (chartTangentMap eE x₀ y) = 0 := by ext v; rfl
        rw [h0, map_zero, map_zero]
      rw [hcz0, map_zero]
    · rfl
  have hg_cont : Continuous g := by
    classical
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ chartDomain eE x₀
    · have hcont : ContinuousAt (fun z ↦ chartMetricOp eE x₀ q z (chartZeroQ eE x₀ β z)) y :=
        (((ContinuousLinearMap.restrictScalarsL ℂ ↥(zeroQSubmodule n q)
            ↥(zeroQSubmodule n q) ℝ ℝ).continuous.comp_continuousOn
          (contDiffOn_chartMetricOp eE x₀ q).continuousOn).clm_apply
          (contDiffOn_chartZeroQ eE x₀ β).continuousOn).continuousAt
          ((isOpen_chartDomain eE x₀).mem_nhds hy)
      exact hcont.congr (((isOpen_chartDomain eE x₀).eventually_mem hy).mono fun z hz ↦ by
        simp [g, hz])
    · have hnotK : y ∉ K := fun h ↦ hy (hKU h)
      refine (continuousAt_const (y := (0 : ↥(zeroQSubmodule n q)))).congr ?_
      filter_upwards [(hK.isClosed.isOpen_compl).mem_nhds hnotK] with z hz
      exact (hg_zero_notK z hz).symm
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hnot
      exact hy (hg_zero_notK y hnot)
  have hg_mem : MemLp g 2 volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  let toL2 : H^{0}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) →L[ℂ]
      Lp ↥(zeroQSubmodule n q) 2 (volume : Measure (CoordinateSpace (2 * n))) :=
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace (2 * n)) ↥(zeroQSubmodule n q) 0 2)
      |>.toLinearIsometry.toContinuousLinearMap
  let T₁ : DolbeaultL2 E M q →L[ℂ] ℂ := innerSL ℂ (embedL2 q β)
  let T₂ : DolbeaultL2 E M q →L[ℂ] ℂ :=
    (innerSL ℂ (hg_mem.toLp g)).comp (toL2.comp (chartLocL2 eE x₀ q η hη hη_sub))
  have hT₂_apply (w : DolbeaultL2 E M q) :
      T₂ w = ∫ y in chartDomain eE x₀,
        ⟪chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y),
          (chartLocL2 eE x₀ q η hη hη_sub w).toLp y⟫_ℂ := by
    have h1 : T₂ w = ∫ y, ⟪g y, (chartLocL2 eE x₀ q η hη hη_sub w).toLp y⟫_ℂ := by
      simp only [T₂, toL2, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        BesselPotentialSpace.toLpₗᵢ_apply, L2.inner_def]
      refine integral_congr_ae (hg_mem.coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only; rw [hy]
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartDomain eE x₀)
      (fun y hy ↦ by rw [hg_zero_notK y (fun h ↦ hy (hKU h)), inner_zero_left])]
    refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun y hy ↦ ?_
    classical
    simp [g, hy]
  have hEq : T₁ = T₂ := by
    refine dolbeaultL2_clm_ext fun α ↦ ?_
    rw [hT₂_apply]
    simp only [T₁, innerSL_apply_apply, embedL2_inner]
    have hβ_src : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) β.1.1 ⊆
        (chartAt E x₀).source := by
      refine hβ_supp.trans ?_
      rintro _ ⟨z, hz, rfl⟩
      exact chartPt_mem_source eE x₀ (hKU hz)
    rw [dolbeaultL2Inner_eq_setIntegral_chartMetricOp eE x₀ β α hβ_src]
    refine setIntegral_congr_ae (isOpen_chartDomain eE x₀).measurableSet
      ((chartLocL2_embedL2_toLp eE x₀ q η hη hη_sub α).mono fun y hy hyU ↦ ?_)
    rw [hy]
    dsimp only
    by_cases hyK : y ∈ K
    · rw [hηK y hyK, one_smul, (isPosDefHermitian_chartMetricOp eE x₀ q hyU).inner_eq_left]
    · have h0 : chartMetricOp eE x₀ q y (chartZeroQ eE x₀ β y) = 0 := by
        have := hg_zero_notK y hyK
        classical
        simpa [g, hyU] using this
      rw [← (isPosDefHermitian_chartMetricOp eE x₀ q hyU).inner_eq_left, h0,
        inner_zero_left, inner_zero_left]
  rw [← hT₂_apply u, ← hEq]
  rfl

/-- **Single-chart elliptic regularity lift** for the fixed operator `I + Δ_q`:
for nested cutoffs `χ ≺ ψ ≺ ψ₁, η` inside `chartDomain eE x₀` and any `s ≥ 0`, there is a
constant `C ≥ 0` (independent of `u, f`) such that whenever `(I + Δ_q) u = f` weakly and
`chartLocL2 ψ₁ f` lifts to `F_lift ∈ H^s`, `chartLocL2 χ u` lifts to `v ∈ H^{s + 2}` with
`‖v‖_{H^{s+2}} ≤ C * (‖F_lift‖_{H^s} + ‖chartLocL2 η u‖_{H^0})`. -/
theorem exists_chartLocL2_elliptic_lift
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {χ ψ ψ₁ η : 𝓢(CoordinateSpace (2 * n), ℂ)}
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hψ : HasCompactSupport (ψ : CoordinateSpace (2 * n) → ℂ))
    (hψ_sub : tsupport (ψ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hψ₁ : HasCompactSupport (ψ₁ : CoordinateSpace (2 * n) → ℂ))
    (hψ₁_sub : tsupport (ψ₁ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hψ_one : ∀ y ∈ tsupport (χ : CoordinateSpace (2 * n) → ℂ), ∀ᶠ z in 𝓝 y, ψ z = 1)
    (hψ₁_one : ∀ y ∈ tsupport (ψ : CoordinateSpace (2 * n) → ℂ), ψ₁ y = 1)
    (hη_one : ∀ y ∈ tsupport (ψ : CoordinateSpace (2 * n) → ℂ), η y = 1)
    (hχη : ∀ y, χ y * η y = χ y)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u f : DolbeaultL2 E M q)
        (F_lift : H^{s}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q))),
        (∀ β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
          ⟪embedL2 q (β + dolbeaultLaplacian q β), u⟫_ℂ = ⟪embedL2 q β, f⟫_ℂ) →
        BesselPotentialSpace.inclusion hs F_lift = chartLocL2 eE x₀ q ψ₁ hψ₁ hψ₁_sub f →
        ∃ v : H^{s + 2}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ s + 2) v =
            chartLocL2 eE x₀ q χ hχ hχ_sub u ∧
          ‖v‖ ≤ C * (‖F_lift‖ + ‖chartLocL2 eE x₀ q η hη hη_sub u‖) := by
  let K := tsupport (ψ : CoordinateSpace (2 * n) → ℂ)
  obtain ⟨a, ha_ell, ha_pair⟩ :=
    exists_chartEllipticSymbol hJ eE x₀ q hψ hψ_sub (c₀ := 1) (c₁ := 1) one_ne_zero
  -- Smooth compactly supported operator field `M(y) = ψ(y) • H_q(y)`.
  let M : CoordinateSpace (2 * n) →
      ↥(zeroQSubmodule n q) →L[ℂ] ↥(zeroQSubmodule n q) := by
    classical
    exact fun y ↦ if y ∈ chartDomain eE x₀ then ψ y • chartMetricOp eE x₀ q y else 0
  have hM_cd : ContDiff ℝ ∞ M := by
    classical
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ chartDomain eE x₀
    · refine ((ψ.smooth ⊤).contDiffAt.smul
          ((contDiffOn_chartMetricOp eE x₀ q).contDiffAt
            ((isOpen_chartDomain eE x₀).mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_chartDomain eE x₀).mem_nhds hy] with z hz
      simp [M, hz]
    · have hnot : y ∉ K := fun h ↦ hy (hψ_sub h)
      refine (contDiffAt_const (c := (0 : ↥(zeroQSubmodule n q) →L[ℂ]
        ↥(zeroQSubmodule n q)))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
      change ψ z = 0 at hz
      by_cases hzd : z ∈ chartDomain eE x₀
      · simp [M, hzd, hz]
      · simp [M, hzd]
  have hM_supp : HasCompactSupport M := by
    classical
    refine hψ.mono (Function.support_subset_iff'.mpr fun y hy ↦ ?_)
    have hψ0 : ψ y = 0 := Function.notMem_support.mp hy
    by_cases hyd : y ∈ chartDomain eE x₀
    · simp [M, hyd, hψ0]
    · simp [M, hyd]
  obtain ⟨C₀, hC₀_nonneg, hlift⟩ := exists_lift_and_norm_le_of_quantizeSobolev_eq ha_ell
    (hasCompactSpatialSupport_localizedSymbol hψ a) hχ
    (localizedSymbol_eventuallyEq_of_eq_one_nhds a hψ_one)
    (s₀ := 0) (s₁ := s + 2) (by linarith)
  let Mop := spatialMatrixCLM M hM_cd hM_supp s
  let Loc := chartLocL2 eE x₀ q η hη hη_sub
  let C : ℝ := C₀ * max ‖Mop‖ 1
  have hC_nonneg : 0 ≤ C := mul_nonneg hC₀_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))
  refine ⟨C, hC_nonneg, fun u f F_lift hweak hF ↦ ?_⟩
  have hOp_eq : ((localizedSymbol ψ a).toSymbol.quantizeSobolev
        (hasCompactSpatialSupport_localizedSymbol hψ a) 0 (Loc u)) =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) - 2 ≤ s + 2 - 2)
        (BesselPotentialSpace.inclusion (by linarith : s + 2 - 2 ≤ s) (Mop F_lift)) := by
    rw [BesselPotentialSpace.inclusion_inclusion]
    refine besselPotentialSpace_eq_of_inner_toDistr_eq fun e φ ↦ ?_
    let g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q) := fun z ↦ star (φ z * ψ z) • e
    have hg_cd : ContDiff ℝ ∞ g :=
      show ContDiff ℝ ∞ (fun z ↦ star (φ z * ψ z) • e) from
        (Complex.conjCLE.contDiff.comp ((φ.smooth ⊤).mul (ψ.smooth ⊤))).smul contDiff_const
    have hg_supp : HasCompactSupport g :=
      hψ.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [g, Function.notMem_support.mp hz])
    have hg_sub_K : tsupport g ⊆ K :=
      closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ by
        simp [g, Function.notMem_support.mp hz])
    have hg_sub : tsupport g ⊆ chartDomain eE x₀ := hg_sub_K.trans hψ_sub
    have h1 := ha_pair ψ hψ subset_rfl (Loc u) e φ hg_cd hg_supp hg_sub
    dsimp only at h1
    let αg := pushChartZeroQ eE x₀ g hg_cd hg_supp hg_sub
    have hαg_supp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) αg.1.1 ⊆
        chartPt eE x₀ '' K :=
      (tsupport_pushChartZeroQ_subset eE x₀ hg_cd hg_supp hg_sub).trans
        (image_mono hg_sub_K)
    have hLαg_supp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
        (αg + dolbeaultLaplacian q αg).1.1 ⊆ chartPt eE x₀ '' K := by
      have hK_closed : IsClosed (chartPt eE x₀ '' K) :=
        (hψ.image_of_continuousOn ((continuousOn_chartPt eE x₀).mono hψ_sub)).isClosed
      refine closure_minimal (fun x hx ↦ ?_) hK_closed
      by_contra hnot
      have hα0 : αg.1.1 x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (hαg_supp h))
      have hΔ0 : (dolbeaultLaplacian q αg).1.1 x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h ↦ hnot (hαg_supp (tsupport_dolbeaultLaplacian_subset αg h)))
      exact hx (by
        change αg.1.1 x + (dolbeaultLaplacian q αg).1.1 x = 0
        rw [hα0, hΔ0, add_zero])
    have hunit : ((1 : ℝ) : ℂ) • αg + ((1 : ℝ) : ℂ) • dolbeaultLaplacian q αg =
        αg + dolbeaultLaplacian q αg := by simp
    rw [h1, hunit, ← inner_embedL2_eq_chartLocL2 eE x₀ q hη hη_sub hψ hψ_sub hη_one _ hLαg_supp u,
      hweak αg, inner_embedL2_eq_chartLocL2 eE x₀ q hψ₁ hψ₁_sub hψ hψ_sub hψ₁_one αg hαg_supp f,
      ← hF, inner_toDistr_inclusion_spatialMatrixCLM (d := 2) hM_cd hM_supp hs (by linarith)
        F_lift e φ]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartDomain eE x₀) fun y hy ↦ by
        classical
        simp [M, hy]]
    refine setIntegral_congr_fun (isOpen_chartDomain eE x₀).measurableSet fun y hy ↦ ?_
    rw [chartZeroQ_pushChartZeroQ eE x₀ hg_cd hg_supp hg_sub hy]
    classical
    simp only [M, hy, ↓reduceIte, g, smul_apply, map_smul, inner_smul_left, inner_smul_right,
      star_mul', starRingEnd_apply, star_star]
    rw [(isPosDefHermitian_chartMetricOp eE x₀ q hy).inner_eq_left]
    ring
  obtain ⟨v, hv_eq, hv_norm⟩ := hlift (Loc u)
    (BesselPotentialSpace.inclusion (by linarith : s + 2 - 2 ≤ s) (Mop F_lift)) hOp_eq
  refine ⟨v, ?_, ?_⟩
  · rw [hv_eq, smulLeftCLM_chartLocL2 eE x₀ q hχ hχ_sub hη hη_sub hχη u]
  · calc ‖v‖
        ≤ C₀ * (‖BesselPotentialSpace.inclusion (by linarith : s + 2 - 2 ≤ s) (Mop F_lift)‖ +
            ‖Loc u‖) := hv_norm
      _ ≤ C₀ * (‖Mop F_lift‖ + ‖Loc u‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (BesselPotentialSpace.norm_inclusion_apply_le _ _) le_rfl) hC₀_nonneg
      _ ≤ C₀ * (‖Mop‖ * ‖F_lift‖ + 1 * ‖Loc u‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (Mop.le_opNorm F_lift) (by rw [one_mul])) hC₀_nonneg
      _ ≤ C₀ * (max ‖Mop‖ 1 * ‖F_lift‖ + max ‖Mop‖ 1 * ‖Loc u‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
            hC₀_nonneg
      _ = C * (‖F_lift‖ + ‖Loc u‖) := by ring

private theorem exists_chartLocL2_resolventPow_lift_step
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ) (k : ℕ)
    (ih : ∀ (η : 𝓢(CoordinateSpace (2 * n), ℂ))
      (hη : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
      (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (u : DolbeaultL2 E M q),
          ∃ v : H^{(2 * k : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
            BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) v =
              chartLocL2 eE x₀ q η hη hη_sub ((dolbeaultResolvent hJ q ε hε ^ k) u) ∧
            ‖v‖ ≤ C * ε⁻¹ ^ k * ‖u‖)
    (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
    (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (u : DolbeaultL2 E M q),
        ∃ v : H^{(2 * ((k + 1 : ℕ) : ℝ))}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
          BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ)) v =
            chartLocL2 eE x₀ q χ hχ hχ_sub ((dolbeaultResolvent hJ q ε hε ^ (k + 1)) u) ∧
          ‖v‖ ≤ C * ε⁻¹ ^ (k + 1) * ‖u‖ := by
  obtain ⟨ψ, hψ, hψ_sub, hψ_one⟩ := exists_schwartz_one_nhds_tsupport_subset eE x₀ hχ hχ_sub
  obtain ⟨η, hη, hη_sub, hη_one_nhds⟩ := exists_schwartz_one_nhds_tsupport_subset eE x₀ hψ hψ_sub
  have hη_one : ∀ y ∈ tsupport (ψ : CoordinateSpace (2 * n) → ℂ), η y = 1 :=
    fun y hy ↦ (hη_one_nhds y hy).self_of_nhds
  have hχη : ∀ y, χ y * η y = χ y := fun y ↦ by
    by_cases hy : y ∈ tsupport (χ : CoordinateSpace (2 * n) → ℂ)
    · have hψy : ψ y = 1 := (hψ_one y hy).self_of_nhds
      have hyψ : y ∈ tsupport (ψ : CoordinateSpace (2 * n) → ℂ) := subset_tsupport _ (by simp [hψy])
      rw [hη_one y hyψ, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨Ck, hCk_nonneg, hCk⟩ := ih η hη hη_sub
  obtain ⟨Cell, hCell_nonneg, hCell⟩ := exists_chartLocL2_elliptic_lift hJ eE x₀ q
    hχ hχ_sub hψ hψ_sub hη hη_sub hη hη_sub hψ_one hη_one hη_one hχη
    (s := (2 * k : ℝ)) (by positivity)
  let Loc := chartLocL2 eE x₀ q η hη hη_sub
  refine ⟨Cell * (2 * Ck + ‖Loc‖), by positivity, fun ε hε hε1 u ↦ ?_⟩
  let R := dolbeaultResolvent hJ q ε hε
  let w : DolbeaultL2 E M q := ((ε⁻¹ : ℝ) : ℂ) • u + ((1 - ε⁻¹ : ℝ) : ℂ) • R u
  have hinv_ge : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
  have hw_norm : ‖w‖ ≤ 2 * ε⁻¹ * ‖u‖ := by
    have h1 : ‖((ε⁻¹ : ℝ) : ℂ) • u‖ = ε⁻¹ * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    have h2 : ‖((1 - ε⁻¹ : ℝ) : ℂ) • R u‖ ≤ ε⁻¹ * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      calc -(1 - ε⁻¹) * ‖R u‖
          ≤ ε⁻¹ * ‖R u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ ε⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left
            (norm_dolbeaultResolvent_apply_le hJ q ε hε u) (inv_nonneg.mpr hε.le)
    calc ‖w‖ ≤ ‖((ε⁻¹ : ℝ) : ℂ) • u‖ + ‖((1 - ε⁻¹ : ℝ) : ℂ) • R u‖ := norm_add_le _ _
      _ ≤ ε⁻¹ * ‖u‖ + ε⁻¹ * ‖u‖ := add_le_add h1.le h2
      _ = 2 * ε⁻¹ * ‖u‖ := by ring
  obtain ⟨Fk, hFk_eq, hFk_norm⟩ := hCk ε hε hε1 w
  have hRkw : (R ^ k) w = ((ε⁻¹ : ℝ) : ℂ) • (R ^ k) u + ((1 - ε⁻¹ : ℝ) : ℂ) • R ((R ^ k) u) := by
    rw [map_add, map_smul, map_smul]
    congr 2
    have hcomm : (R ^ k) (R u) = R ((R ^ k) u) := by
      change (R ^ k * R) u = (R * R ^ k) u
      rw [← pow_succ, ← pow_succ']
    exact hcomm
  have hweak : ∀ β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      ⟪embedL2 q (β + dolbeaultLaplacian q β), (R ^ (k + 1)) u⟫_ℂ =
        ⟪embedL2 q β, (R ^ k) w⟫_ℂ := fun β ↦ by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hRkw]
    exact dolbeaultResolvent_weak_unit_eq hJ q ε hε β ((R ^ k) u)
  obtain ⟨v', hv'_eq, hv'_norm⟩ := hCell ((R ^ (k + 1)) u) ((R ^ k) w) Fk hweak hFk_eq
  have hdeg : (2 * ((k + 1 : ℕ) : ℝ)) ≤ (2 * (k : ℝ)) + 2 := by push_cast; linarith
  refine ⟨BesselPotentialSpace.inclusion hdeg v', ?_, ?_⟩
  · rw [BesselPotentialSpace.inclusion_inclusion]
    exact hv'_eq
  · have hpow_ge : 1 ≤ ε⁻¹ ^ (k + 1) := one_le_pow₀ hinv_ge
    have hRu : ‖Loc ((R ^ (k + 1)) u)‖ ≤ ‖Loc‖ * ε⁻¹ ^ (k + 1) * ‖u‖ := by
      have h1 : ‖(R ^ (k + 1)) u‖ ≤ ε⁻¹ ^ (k + 1) * ‖u‖ :=
        (norm_dolbeaultResolvent_pow_apply_le hJ q ε hε (k + 1) u).trans
          (le_mul_of_one_le_left (norm_nonneg u) hpow_ge)
      calc ‖Loc ((R ^ (k + 1)) u)‖ ≤ ‖Loc‖ * ‖(R ^ (k + 1)) u‖ := Loc.le_opNorm _
        _ ≤ ‖Loc‖ * (ε⁻¹ ^ (k + 1) * ‖u‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖Loc‖ * ε⁻¹ ^ (k + 1) * ‖u‖ := by ring
    have hFk_bound : ‖Fk‖ ≤ (2 * Ck) * ε⁻¹ ^ (k + 1) * ‖u‖ := by
      calc ‖Fk‖ ≤ Ck * ε⁻¹ ^ k * ‖w‖ := hFk_norm
        _ ≤ Ck * ε⁻¹ ^ k * (2 * ε⁻¹ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hw_norm
              (mul_nonneg hCk_nonneg (pow_nonneg (by positivity) k))
        _ = (2 * Ck) * ε⁻¹ ^ (k + 1) * ‖u‖ := by rw [pow_succ]; ring
    calc ‖BesselPotentialSpace.inclusion hdeg v'‖
        ≤ ‖v'‖ := BesselPotentialSpace.norm_inclusion_apply_le _ _
      _ ≤ Cell * (‖Fk‖ + ‖Loc ((R ^ (k + 1)) u)‖) := hv'_norm
      _ ≤ Cell * ((2 * Ck) * ε⁻¹ ^ (k + 1) * ‖u‖ + ‖Loc‖ * ε⁻¹ ^ (k + 1) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hFk_bound hRu) hCell_nonneg
      _ = Cell * (2 * Ck + ‖Loc‖) * ε⁻¹ ^ (k + 1) * ‖u‖ := by ring

/-- **Quantitative `H^{2k}` elliptic regularity for resolvent powers `R_{q, ε}^k`**:
for every `k : ℕ` and every compactly supported Schwartz cutoff `χ` inside `chartDomain eE x₀`,
there exists `C ≥ 0` (independent of `ε ∈ (0, 1]` and `u ∈ DolbeaultL2`) such that
`chartLocL2 χ (R_{q, ε}^k u)` lifts to `H^{2k}` with norm `≤ C * ε⁻¹ ^ k * ‖u‖`. -/
theorem exists_chartLocL2_resolventPow_lift
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ) :
    ∀ (k : ℕ) (χ : 𝓢(CoordinateSpace (2 * n), ℂ))
      (hχ : HasCompactSupport (χ : CoordinateSpace (2 * n) → ℂ))
      (hχ_sub : tsupport (χ : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (u : DolbeaultL2 E M q),
          ∃ v : H^{(2 * k : ℝ)}(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)),
            BesselPotentialSpace.inclusion (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) v =
              chartLocL2 eE x₀ q χ hχ hχ_sub ((dolbeaultResolvent hJ q ε hε ^ k) u) ∧
            ‖v‖ ≤ C * ε⁻¹ ^ k * ‖u‖ := by
  intro k
  induction k with
  | zero =>
    intro χ hχ hχ_sub
    refine ⟨‖chartLocL2 eE x₀ q χ hχ hχ_sub‖, norm_nonneg _, fun ε hε _ u ↦ ?_⟩
    refine ⟨BesselPotentialSpace.inclusion (by simp : (2 * (0 : ℕ) : ℝ) ≤ 0)
      (chartLocL2 eE x₀ q χ hχ hχ_sub u), ?_, ?_⟩
    · rw [BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self]
      simp
    · simp only [pow_zero, mul_one]
      exact (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
        ((chartLocL2 eE x₀ q χ hχ hχ_sub).le_opNorm u)
  | succ k ih =>
    exact exists_chartLocL2_resolventPow_lift_step hJ eE x₀ q k ih

end ChartSobolev

end TauCeti
