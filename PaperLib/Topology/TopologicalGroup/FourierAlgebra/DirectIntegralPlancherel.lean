module

public import PaperLib.Topology.LocallyCompactGroupLie.OperatorDisintegration
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Corollaries
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.TypeIDecomp
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Direct-Integral Coordinate Bundle and Type I Transport

Given a fundamental measurable sequence `e` on a Hilbert bundle `H` over `X`, this module builds
the Gram–Schmidt coordinate bundle equivalence
$H(x) \simeq_{\mathrm{li}} \mathrm{FiberSpace}\,E\,x$,
constructs equivalent finite measures on $\sigma$-finite spaces, establishes separability of
`DirectIntegralL2` over standard Borel spaces, proves GNS uniqueness for irreducible unitary
representations, develops basic algebra lemmas for decomposable/diagonal operators and
`directIntegralRep`, and transports `VonNeumannAlgebra.IsTypeI` along unitary equivalences.

## Main declarations

- `PaperLib.TopologicalGroup.DirectIntegralPlancherel.gsSupport`,
  `PaperLib.TopologicalGroup.DirectIntegralPlancherel.fiberEquiv`,
  `PaperLib.TopologicalGroup.DirectIntegralPlancherel.coordRep`: Gram–Schmidt coordinate bundle
  identification $H(x) \simeq_{\mathrm{li}} \mathrm{FiberSpace}\;E\;x$ and transported
  representations.
- `PaperLib.TopologicalGroup.DirectIntegralPlancherel.exists_equiv_finiteMeasure`,
  `PaperLib.TopologicalGroup.DirectIntegralPlancherel.separableSpace_directIntegralL2`:
  equivalent finite measure and separability of coordinate direct integrals.
- `PaperLib.TopologicalGroup.DirectIntegralPlancherel.gns_isUnitarilyEquiv_of_eq_diagCoeff`,
  `PaperLib.TopologicalGroup.DirectIntegralPlancherel.directIntegralRep`,
  `PaperLib.TopologicalGroup.DirectIntegralPlancherel.isTypeI_adjoin_directIntegralRep`:
  GNS uniqueness, direct-integral representation, and Type I transport.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib

namespace TopologicalGroup

namespace DirectIntegralPlancherel

universe u v w

/-! ### Part 1: Gram–Schmidt coordinate bundle identification -/

section CoordinateEquiv

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- Normalized pointwise Gram–Schmidt vector `w_n(x)` extracted from a section sequence `e`. -/
noncomputable def gsVec (e : ℕ → ∀ x : X, H x) (n : ℕ) (x : X) : H x :=
  InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) n

/-- Measurable support set `E_n = {x | ‖w_n(x)‖ = 1}` of the `n`-th Gram–Schmidt vector. -/
def gsSupport (e : ℕ → ∀ x : X, H x) (n : ℕ) : Set X :=
  {x : X | ‖gsVec e n x‖ = 1}

lemma measurableSet_gsSupport {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (n : ℕ) :
    MeasurableSet (gsSupport e n) :=
  measurableSet_eq_fun (he.measurable_norm (he.isMeasurableSection_gramSchmidtNormed n))
    measurable_const

omit [MeasurableSpace X] in
lemma gsVec_eq_zero_of_not_mem {e : ℕ → ∀ x : X, H x} {n : ℕ} {x : X}
    (hx : x ∉ gsSupport e n) : gsVec e n x = 0 := by
  rcases norm_gramSchmidtNormed_eq_zero_or_one e n x with h0 | h1
  · exact norm_eq_zero.mp h0
  · exact absurd h1 hx

omit [MeasurableSpace X] in
lemma norm_gsVec_of_mem {e : ℕ → ∀ x : X, H x} {n : ℕ} {x : X}
    (hx : x ∈ gsSupport e n) : ‖gsVec e n x‖ = 1 := hx

omit [MeasurableSpace X] in
lemma inner_gsVec_self_of_mem {e : ℕ → ∀ x : X, H x} {n : ℕ} {x : X}
    (hx : x ∈ gsSupport e n) : ⟪gsVec e n x, gsVec e n x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_gsVec_of_mem hx, RCLike.ofReal_one, one_pow]

omit [MeasurableSpace X] in
lemma gsVec_orthogonal {e : ℕ → ∀ x : X, H x} {i j : ℕ} (hij : i ≠ j) (x : X) :
    ⟪gsVec e i x, gsVec e j x⟫_ℂ = 0 :=
  gramSchmidtNormed_orthogonal e hij x

lemma hasSum_norm_sq_inner_gsVec {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (v : H x) :
    HasSum (fun n : ℕ ↦ ‖⟪gsVec e n x, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  classical
  let s : ∀ y : X, H y := fun y ↦ if h : y = x then h ▸ v else 0
  have hsx : s x = v := by simp [s]
  have ht := he.tendsto_sum_gramSchmidtNormed_inner s s x
  rw [hsx] at ht
  have hre : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖⟪gsVec e n x, v⟫_ℂ‖ ^ 2) atTop
      (𝓝 (‖v‖ ^ 2)) := by
    have hcomp := (Complex.continuous_re.tendsto ⟪v, v⟫_ℂ).comp ht
    have hfun : (Complex.re ∘ fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        starRingEnd ℂ ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, v⟫_ℂ *
          ⟪InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ e j x) k, v⟫_ℂ) =
        fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖⟪gsVec e n x, v⟫_ℂ‖ ^ 2 := by
      ext N
      simp only [Function.comp_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change (starRingEnd ℂ ⟪gsVec e n x, v⟫_ℂ * ⟪gsVec e n x, v⟫_ℂ).re =
        ‖⟪gsVec e n x, v⟫_ℂ‖ ^ 2
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hlim : Complex.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rwa [hfun, hlim] at hcomp
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) (‖v‖ ^ 2)).mpr hre

lemma memℓp_inner_gsVec {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (v : H x) :
    Memℓp (fun n : ℕ ↦ ⟪gsVec e n x, v⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (hasSum_norm_sq_inner_gsVec he x v).summable

/-- Canonical isometric coordinate map `H x →ₗᵢ[ℂ] FiberSpace (gsSupport e) x` sending
`v ↦ (n ↦ ⟪gsVec e n x, v⟫_ℂ)`. -/
noncomputable def fiberToCoord {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) :
    H x →ₗᵢ[ℂ] FiberSpace.{w, v} (gsSupport e) x where
  toFun v :=
    FiberSpace.ofLp.{w, v} ⟨fun n ↦ ⟪gsVec e n x, v⟫_ℂ, memℓp_inner_gsVec he x v⟩
      (fun n hn ↦ by simp [gsVec_eq_zero_of_not_mem hn])
  map_add' v₁ v₂ := FiberSpace.ext <| lp.ext <| funext fun n ↦ by
    change ⟪gsVec e n x, v₁ + v₂⟫_ℂ = ⟪gsVec e n x, v₁⟫_ℂ + ⟪gsVec e n x, v₂⟫_ℂ
    exact inner_add_right _ _ _
  map_smul' c v := FiberSpace.ext <| lp.ext <| funext fun n ↦ by
    change ⟪gsVec e n x, c • v⟫_ℂ = c * ⟪gsVec e n x, v⟫_ℂ
    exact inner_smul_right _ _ _
  norm_map' v := by
    let ξ : FiberSpace.{w, v} (gsSupport e) x :=
      FiberSpace.ofLp.{w, v} ⟨fun n ↦ ⟪gsVec e n x, v⟫_ℂ, memℓp_inner_gsVec he x v⟩
        (fun n hn ↦ by simp [gsVec_eq_zero_of_not_mem hn])
    have hsq : ‖ξ‖ ^ 2 = ‖v‖ ^ 2 :=
      (hasSum_norm_sq_fiberSpace ξ).unique (hasSum_norm_sq_inner_gsVec he x v)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
lemma fiberToCoord_val {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (v : H x) (n : ℕ) :
    (fiberToCoord he x v).val n = ⟪gsVec e n x, v⟫_ℂ := by
  unfold fiberToCoord
  rfl

lemma fiberToCoord_gsVec {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (n : ℕ) :
    fiberToCoord he x (gsVec e n x) = fiberBasis.{w, v} (gsSupport e) n x := by
  refine FiberSpace.ext (lp.ext (funext fun m ↦ ?_))
  rw [fiberToCoord_val, fiberBasis_val_apply]
  by_cases hmn : m = n
  · subst hmn
    by_cases hx : x ∈ gsSupport e m
    · rw [inner_gsVec_self_of_mem hx]; simp [hx]
    · simp [hx, gsVec_eq_zero_of_not_mem hx]
  · simp [hmn, gsVec_orthogonal hmn x]

section FiberComplete

variable [∀ x, CompleteSpace (H x)]

/-- Surjective unitary equivalence `H x ≃ₗᵢ[ℂ] FiberSpace (gsSupport e) x` built from pointwise
Gram–Schmidt orthonormalization. -/
noncomputable def fiberEquiv {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) :
    H x ≃ₗᵢ[ℂ] FiberSpace.{w, v} (gsSupport e) x :=
  LinearIsometryEquiv.ofSurjective (fiberToCoord he x) fun ξ ↦ by
    have hsum_val : HasSum (fun n : ℕ ↦ ‖ξ.val n‖ ^ 2) (‖ξ‖ ^ 2) := hasSum_norm_sq_fiberSpace ξ
    have hcauchy : CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, ξ.val n • gsVec e n x := by
      have htail : CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖ξ.val n‖ ^ 2 :=
        hsum_val.tendsto_sum_nat.cauchySeq
      rw [Metric.cauchySeq_iff] at htail ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := htail (ε ^ 2) (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      have hdiff : (∑ k ∈ Finset.range n, ξ.val k • gsVec e k x) -
          (∑ k ∈ Finset.range m, ξ.val k • gsVec e k x) =
          ∑ k ∈ Finset.Ico m n, ξ.val k • gsVec e k x := by
        rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      have hnorm_sq : ‖∑ k ∈ Finset.Ico m n, ξ.val k • gsVec e k x‖ ^ 2 ≤
          ∑ k ∈ Finset.Ico m n, ‖ξ.val k‖ ^ 2 := by
        have hpyth : ∀ s : Finset ℕ,
            ‖∑ k ∈ s, ξ.val k • gsVec e k x‖ ^ 2 = ∑ k ∈ s, ‖ξ.val k • gsVec e k x‖ ^ 2 := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have h0 : ⟪ξ.val a • gsVec e a x, ∑ k ∈ t, ξ.val k • gsVec e k x⟫_ℂ = 0 := by
              rw [inner_sum]
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
              rw [inner_smul_left, inner_smul_right, gsVec_orthogonal hak x, mul_zero, mul_zero]
            rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, ← sq, ← sq, ih]
        rw [hpyth]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, mul_pow]
        rcases norm_gramSchmidtNormed_eq_zero_or_one e k x with h0 | h1
        · simp [gsVec, h0]
        · simp [gsVec, h1]
      have hdist_tail := hN₀ n hn m hm
      rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖ξ.val k‖ ^ 2) hmn,
        add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdist_tail
      rw [dist_eq_norm, norm_sub_rev, hdiff]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (hnorm_sq.trans_lt hdist_tail)
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨v, ?_⟩
    have hmapped : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ξ.val k • fiberBasis.{w, v} (gsSupport e) k x) atTop (𝓝 (fiberToCoord he x v)) := by
      have hc := ((fiberToCoord he x).continuous.tendsto v).comp hv
      have heq : (fun N : ℕ ↦ fiberToCoord he x (∑ k ∈ Finset.range N, ξ.val k • gsVec e k x)) =
          fun N : ℕ ↦ ∑ k ∈ Finset.range N, ξ.val k • fiberBasis.{w, v} (gsSupport e) k x := by
        funext N
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, fiberToCoord_gsVec]
      simpa only [Function.comp_def, heq] using hc
    exact tendsto_nhds_unique hmapped (hasSum_fiberBasis ξ).tendsto_sum_nat

@[simp]
lemma fiberEquiv_val {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (v : H x) (n : ℕ) :
    (fiberEquiv he x v).val n = ⟪gsVec e n x, v⟫_ℂ := by
  unfold fiberEquiv
  change (fiberToCoord he x v).val n = _
  exact fiberToCoord_val he x v n

@[simp]
lemma fiberEquiv_gsVec {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (n : ℕ) :
    fiberEquiv he x (gsVec e n x) = fiberBasis.{w, v} (gsSupport e) n x := by
  unfold fiberEquiv
  change fiberToCoord he x (gsVec e n x) = _
  exact fiberToCoord_gsVec he x n

@[simp]
lemma fiberEquiv_symm_fiberBasis {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (n : ℕ) :
    (fiberEquiv he x).symm (fiberBasis.{w, v} (gsSupport e) n x) = gsVec e n x := by
  rw [← fiberEquiv_gsVec he x n, LinearIsometryEquiv.symm_apply_apply]

lemma isMeasurableSection_fiberEquiv_iff {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (s : ∀ x : X, H x) :
    IsMeasurableSection (fiberBasis.{w, v} (gsSupport e)) (fun x ↦ fiberEquiv he x (s x)) ↔
      IsMeasurableSection e s := by
  rw [isMeasurableSection_fiberBasis_iff]
  constructor
  · intro hs m
    have hem : ∀ k : ℕ, Measurable fun x : X ↦ ⟪gsVec e k x, e m x⟫_ℂ := fun k ↦
      he.measurable_inner (he.isMeasurableSection_gramSchmidtNormed k)
        (he.isMeasurableSection_apply m)
    have hsk : ∀ k : ℕ, Measurable fun x : X ↦ ⟪gsVec e k x, s x⟫_ℂ := fun k ↦ by
      simpa only [fiberEquiv_val] using hs k
    have hlim : ∀ x : X, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        starRingEnd ℂ ⟪gsVec e k x, e m x⟫_ℂ * ⟪gsVec e k x, s x⟫_ℂ)
        atTop (𝓝 ⟪e m x, s x⟫_ℂ) := fun x ↦ he.tendsto_sum_gramSchmidtNormed_inner (e m) s x
    exact measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
        (continuous_star.measurable.comp (hem k)).mul (hsk k))
      (tendsto_pi_nhds.mpr hlim)
  · intro hs n
    have hm : Measurable fun x : X ↦ ⟪gsVec e n x, s x⟫_ℂ :=
      he.measurable_inner (he.isMeasurableSection_gramSchmidtNormed n) hs
    simpa only [fiberEquiv_val] using hm

/-- Conjugate an operator `T : H x →L[ℂ] H x` to `FiberSpace (gsSupport e) x`. -/
noncomputable def conjFiberOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) :
    FiberSpace.{w, v} (gsSupport e) x →L[ℂ] FiberSpace.{w, v} (gsSupport e) x :=
  (fiberEquiv he x).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    (fiberEquiv he x).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
lemma conjFiberOp_apply {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) (ξ : FiberSpace.{w, v} (gsSupport e) x) :
    conjFiberOp he x T ξ = fiberEquiv he x (T ((fiberEquiv he x).symm ξ)) := by
  unfold conjFiberOp
  rfl

lemma norm_conjFiberOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) :
    ‖conjFiberOp he x T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
    rw [conjFiberOp_apply, LinearIsometryEquiv.norm_map]
    exact (T.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h := (conjFiberOp he x T).le_opNorm (fiberEquiv he x v)
    simpa only [conjFiberOp_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.norm_map] using h

lemma conjFiberOp_comp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (S T : H x →L[ℂ] H x) :
    conjFiberOp he x (S ∘L T) = conjFiberOp he x S ∘L conjFiberOp he x T :=
  ContinuousLinearMap.ext fun ξ ↦ by simp [conjFiberOp_apply]

lemma conjFiberOp_adjoint {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) :
    conjFiberOp he x T.adjoint = (conjFiberOp he x T).adjoint := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, conjFiberOp_apply, conjFiberOp_apply,
    ← (fiberEquiv he x).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, ← (fiberEquiv he x).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply]

lemma isBoundedMeasurableOpField_conjFiberOp {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) {ν : Measure X}
    {T : ∀ x : X, H x →L[ℂ] H x} (hT : IsBoundedMeasurableOpField e ν T) :
    IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupport e)) ν
      (fun x ↦ conjFiberOp he x (T x)) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hs' : IsMeasurableSection e (fun x ↦ (fiberEquiv he x).symm (s x)) := by
      rw [← isMeasurableSection_fiberEquiv_iff he]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hs
    have hTs := hT.1 _ hs'
    exact (isMeasurableSection_fiberEquiv_iff he _).mpr hTs
  · obtain ⟨C, hC0, hC⟩ := hT.2
    exact ⟨C, hC0, hC.mono fun x hx ↦ by rwa [norm_conjFiberOp]⟩

/-- Transport a continuous representation `π x` on `H x` along `fiberEquiv he x` to
`FiberSpace (gsSupport e) x`. -/
noncomputable def coordRep {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X) :
    ContRepresentation ℂ G (FiberSpace.{w, v} (gsSupport e) x) where
  toMonoidHom :=
    { toFun := fun g ↦ conjFiberOp he x (π x g)
      map_one' := ContinuousLinearMap.ext fun ξ ↦ by simp [conjFiberOp_apply]
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun ξ ↦ by
        simp [conjFiberOp_apply, map_mul, mul_apply_eq_comp] }

lemma coordRep_apply {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X) (g : G)
    (ξ : FiberSpace.{w, v} (gsSupport e) x) :
    coordRep he π x g ξ = fiberEquiv he x (π x g ((fiberEquiv he x).symm ξ)) := by
  unfold coordRep
  rfl

lemma coordRep_toCLM {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X) (g : G) :
    (coordRep he π x g : FiberSpace.{w, v} (gsSupport e) x →L[ℂ]
      FiberSpace.{w, v} (gsSupport e) x) =
      conjFiberOp he x (π x g) :=
  ContinuousLinearMap.ext fun ξ ↦ by rw [coordRep_apply, conjFiberOp_apply]

lemma isUnitarilyEquiv_coordRep {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X) :
    (π x).IsUnitarilyEquiv (coordRep he π x) :=
  ⟨fiberEquiv he x, fun g v ↦ by simp [coordRep_apply]⟩

lemma isStronglyContinuous_coordRep {G : Type u} [Group G] [TopologicalSpace G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X)
    (hcont : (π x).IsStronglyContinuous) :
    (coordRep he π x).IsStronglyContinuous := fun ξ ↦ by
  have hfun : (fun g : G ↦ coordRep he π x g ξ) =
      fun g : G ↦ fiberEquiv he x (π x g ((fiberEquiv he x).symm ξ)) :=
    funext fun g ↦ coordRep_apply he π x g ξ
  rw [hfun]
  exact (fiberEquiv he x).continuous.comp (hcont ((fiberEquiv he x).symm ξ))

lemma isIrreducibleUnitary_coordRep {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X)
    (hirr : (π x).IsIrreducibleUnitary) :
    (coordRep he π x).IsIrreducibleUnitary :=
  ((isUnitarilyEquiv_coordRep he π x).isIrreducibleUnitary_iff).mp hirr

lemma isUnitary_coordRep {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) (x : X)
    (hu : (π x).IsUnitary) :
    (coordRep he π x).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map] at hu ⊢
  intro g ξ
  rw [coordRep_apply, (fiberEquiv he x).norm_map, hu g, (fiberEquiv he x).symm.norm_map]

lemma isBoundedMeasurableOpField_coordRep {G : Type u} [Group G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (π : ∀ x : X, ContRepresentation ℂ G (H x)) (g : G)
    (hbm : IsBoundedMeasurableOpField e ν (fun x ↦ π x g)) :
    IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupport e)) ν
      (fun x ↦ (coordRep he π x g : FiberSpace.{w, v} (gsSupport e) x →L[ℂ]
        FiberSpace.{w, v} (gsSupport e) x)) := by
  have hfun : (fun x ↦ (coordRep he π x g : FiberSpace.{w, v} (gsSupport e) x →L[ℂ]
      FiberSpace.{w, v} (gsSupport e) x)) = fun x ↦ conjFiberOp he x (π x g) :=
    funext fun x ↦ coordRep_toCLM he π x g
  rw [hfun]
  exact isBoundedMeasurableOpField_conjFiberOp he hbm

end FiberComplete

end CoordinateEquiv

/-! ### Part 2: Equivalent finite measure, separability, and Type I transport -/

section EquivalentFiniteMeasure

variable {X : Type w} [MeasurableSpace X]

/-- Given a $\sigma$-finite measure `μPl`, there exists a strictly positive measurable density
`w : X → ℝ` with `0 < w x ≤ 1` such that `μPl.withDensity (ENNReal.ofReal ∘ w)` is a finite
measure equivalent to `μPl` (same null sets). -/
theorem exists_equiv_finiteMeasure (μPl : Measure X) [SigmaFinite μPl] :
    ∃ w : X → ℝ, Measurable w ∧ (∀ x, 0 < w x ∧ w x ≤ 1) ∧
      IsFiniteMeasure (μPl.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  let S := spanningSets μPl
  let D : ℕ → Set X := disjointed S
  have hD_meas (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ measurableSet_spanningSets μPl k) n
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed S
  have hD_union : ⋃ n : ℕ, D n = Set.univ := by
    rw [iUnion_disjointed, iUnion_spanningSets]
  have hD_fin (n : ℕ) : μPl (D n) < ⊤ :=
    (measure_mono (disjointed_subset S n)).trans_lt (measure_spanningSets_lt_top μPl n)
  let c : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ((μPl (D n)).toReal + 1)⁻¹
  have hc_pos (n : ℕ) : 0 < c n := by
    have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have h2 : (0 : ℝ) < ((μPl (D n)).toReal + 1)⁻¹ := by positivity
    exact mul_pos h1 h2
  have hc_le (n : ℕ) : c n ≤ 1 := by
    have h1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h2 : ((μPl (D n)).toReal + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [ENNReal.toReal_nonneg (a := μPl (D n))])
    exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (mul_one 1)
  let w : X → ℝ := fun x ↦ ∑' n : ℕ, (D n).indicator (fun _ ↦ c n) x
  have hw_eq (n : ℕ) {x : X} (hx : x ∈ D n) : w x = c n := by
    change (∑' k : ℕ, (D k).indicator (fun _ ↦ c k) x) = c n
    rw [tsum_eq_single n]
    · simp [Set.indicator_of_mem hx]
    · intro k hkn
      have hnot : x ∉ D k := Set.disjoint_right.mp (hD_disj hkn) hx
      simp [Set.indicator_of_notMem hnot]
  have hw_meas : Measurable w :=
    Measurable.tsum fun n ↦ measurable_const.indicator (hD_meas n)
  have hw_bounds (x : X) : 0 < w x ∧ w x ≤ 1 := by
    have hx : x ∈ ⋃ n : ℕ, D n := hD_union.symm ▸ Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    rw [hw_eq n hn]
    exact ⟨hc_pos n, hc_le n⟩
  refine ⟨w, hw_meas, hw_bounds, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpart : (∫⁻ x, ENNReal.ofReal (w x) ∂μPl) =
      ∑' n : ℕ, ∫⁻ x in D n, ENNReal.ofReal (w x) ∂μPl := by
    rw [← lintegral_iUnion hD_meas hD_disj, hD_union, Measure.restrict_univ]
  rw [hpart]
  have hterm (n : ℕ) :
      ∫⁻ x in D n, ENNReal.ofReal (w x) ∂μPl ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
    have hcongr : ∫⁻ x in D n, ENNReal.ofReal (w x) ∂μPl =
        ∫⁻ _ in D n, ENNReal.ofReal (c n) ∂μPl :=
      setLIntegral_congr_fun (hD_meas n) (fun x hx ↦ by rw [hw_eq n hx])
    rw [hcongr, setLIntegral_const, ← ENNReal.ofReal_toReal (hD_fin n).ne,
      ← ENNReal.ofReal_mul (hc_pos n).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ((μPl (D n)).toReal + 1)⁻¹ * (μPl (D n)).toReal ≤ 1 := by
      rw [inv_mul_le_iff₀ (by linarith [ENNReal.toReal_nonneg (a := μPl (D n))])]
      linarith
    calc c n * (μPl (D n)).toReal
        = (2 : ℝ)⁻¹ ^ (n + 1) * (((μPl (D n)).toReal + 1)⁻¹ * (μPl (D n)).toReal) := by
            simp only [c, mul_assoc]
      _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := mul_one _
  have hsum_le : (∑' n : ℕ, ∫⁻ x in D n, ENNReal.ofReal (w x) ∂μPl) ≤
      ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := tsum_le_tsum hterm
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := by
    simpa [pow_succ] using (summable_geometric_two).mul_right (2 : ℝ)⁻¹
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom] at hsum_le
  exact hsum_le.trans_lt ENNReal.ofReal_lt_top

lemma ae_iff_ae_withDensity_pos {μPl : Measure X} {w : X → ℝ}
    (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x) {p : X → Prop} :
    (∀ᵐ x ∂(μPl.withDensity fun x ↦ ENNReal.ofReal (w x)), p x) ↔ ∀ᵐ x ∂μPl, p x := by
  have hpos_ae : ∀ᵐ x ∂μPl, ENNReal.ofReal (w x) ≠ 0 :=
    Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hw_pos x)).ne'
  have hm : Measurable (fun x : X ↦ ENNReal.ofReal (w x)) :=
    ENNReal.continuous_ofReal.measurable.comp hw_meas
  rw [ae_withDensity_iff hm]
  exact ⟨fun h ↦ h.mp (hpos_ae.mono fun _ hne hp ↦ hp hne),
    fun h ↦ h.mono fun _ hp _ ↦ hp⟩

private lemma separableSpace_lp_nat {E : Type*} [NormedAddCommGroup E] [SeparableSpace E] :
    SeparableSpace (lp (fun _ : ℕ ↦ E) 2) := by
  classical
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense E
  have _ : Countable S := hS_cnt.to_subtype
  let mkFun : List S → ∀ _ : ℕ, E := fun L n ↦ match L[n]? with | some s => s.1 | none => 0
  have hmkFun_mem (L : List S) : Memℓp (mkFun L) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := Finset.range L.length) fun n hn ↦ ?_
    have hge : L.length ≤ n := by simpa [Finset.mem_range] using hn
    simp [mkFun, List.getElem?_eq_none hge]
  let mkLp : List S → lp (fun _ : ℕ ↦ E) 2 := fun L ↦ ⟨mkFun L, hmkFun_mem L⟩
  refine ⟨⟨Set.range mkLp, Set.countable_range mkLp, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num)).mp x.2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖x n‖ ^ 2) atTop
      (𝓝 (∑' n : ℕ, ‖x n‖ ^ 2)) := hsum.hasSum.tendsto_sum_nat
  have htail_pos : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((ε / 2) ^ 2) htail_pos
  have htail_lt : ∑' n : ℕ, ‖x n‖ ^ 2 - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 < (ε / 2) ^ 2 := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hδ : 0 < ε / (2 * Real.sqrt (N + 1)) := by positivity
  have hpick : ∀ i : Fin N, ∃ s : S, dist (x i.1) s.1 < ε / (2 * Real.sqrt (N + 1)) := by
    intro i
    obtain ⟨y, hy, hyS⟩ := Metric.dense_iff.mp hS_dense (x i.1) _ hδ
    exact ⟨⟨y, hyS⟩, by rwa [Metric.mem_ball, dist_comm] at hy⟩
  choose s hs using hpick
  let L : List S := List.ofFn s
  refine ⟨mkLp L, ?_, ⟨L, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_sq : ‖mkLp L - x‖ ^ 2 = ∑' n : ℕ, ‖(mkLp L) n - x n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (mkLp L - x)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using h
  have hsplit : ∑' n : ℕ, ‖(mkLp L) n - x n‖ ^ 2 =
      (∑ n ∈ Finset.range N, ‖(mkLp L) n - x n‖ ^ 2) +
        (∑' n : ℕ, ‖x n‖ ^ 2 - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2) := by
    have hsum_diff : Summable (fun n : ℕ ↦ ‖(mkLp L) n - x n‖ ^ 2) := by
      have h := (memℓp_gen_iff (by norm_num)).mp (mkLp L - x).2
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using h
    rw [← hsum_diff.sum_add_tsum_nat_add N, ← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hge : L.length ≤ k + N := by simp [L]
    have h0 : (mkLp L) (k + N) = 0 := by simp [mkLp, mkFun, List.getElem?_eq_none hge]
    simp [h0]
  have hhead : ∑ n ∈ Finset.range N, ‖(mkLp L) n - x n‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hterm : ∀ n ∈ Finset.range N,
        ‖(mkLp L) n - x n‖ ^ 2 ≤ (ε / (2 * Real.sqrt (N + 1))) ^ 2 := by
      intro n hn
      have hlt : n < N := Finset.mem_range.mp hn
      have hget : (mkLp L) n = (s ⟨n, hlt⟩).1 := by
        simp [mkLp, mkFun, L, hlt]
      rw [hget, ← dist_eq_norm, dist_comm]
      exact sq_le_sq' (by linarith [dist_nonneg (x := x n) (y := (s ⟨n, hlt⟩).1)]) (hs ⟨n, hlt⟩).le
    calc ∑ n ∈ Finset.range N, ‖(mkLp L) n - x n‖ ^ 2
        ≤ ∑ _n ∈ Finset.range N, (ε / (2 * Real.sqrt (N + 1))) ^ 2 := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (ε ^ 2 / (4 * ((N : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, mul_pow,
            Real.sq_sqrt (by positivity)]
          ring
      _ ≤ ((N : ℝ) + 1) * (ε ^ 2 / (4 * ((N : ℝ) + 1))) := by
          gcongr; linarith
      _ = (ε / 2) ^ 2 := by
          have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]; ring
  have hsq_lt : ‖mkLp L - x‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq, hsplit]
    nlinarith
  nlinarith [norm_nonneg (mkLp L - x)]

lemma separableSpace_directIntegralL2 [StandardBorelSpace X] {E : ℕ → Set X}
    (hE : ∀ n : ℕ, MeasurableSet (E n)) (ν : Measure X) [IsFiniteMeasure ν] :
    SeparableSpace (DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{w, v} hE) ν) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (Lp ℂ 2 ν) := inferInstance
  have _ : SeparableSpace (lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2) := separableSpace_lp_nat
  have _ : SecondCountableTopology (lp (fun _ : ℕ ↦ Lp ℂ 2 ν) 2) :=
    UniformSpace.secondCountable_of_separable _
  have _ : SeparableSpace (fiberLpSubspace E ν) := inferInstance
  let e := (directIntegralFiberEquivLp.{w, v} hE ν).symm
  exact e.surjective.denseRange.separableSpace e.continuous

end EquivalentFiniteMeasure

/-! ### Part 3: GNS uniqueness, Type I transport, and the Center–Diagonal Theorem -/

section CenterDiagonal

/-- **GNS unitary equivalence for irreducible representations**: if two strongly continuous
irreducible unitary representations share a diagonal matrix coefficient at nonzero vectors, they are
unitarily equivalent. -/
theorem gns_isUnitarilyEquiv_of_eq_diagCoeff {G : Type u} [Group G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsIrreducibleUnitary) (h₂ : π₂.IsIrreducibleUnitary)
    {ξ₁ : H₁} {ξ₂ : H₂} (hξ₁ : ξ₁ ≠ 0) (hξ₂ : ξ₂ ≠ 0)
    (heq : ∀ g : G, ⟪ξ₁, π₁ g ξ₁⟫_ℂ = ⟪ξ₂, π₂ g ξ₂⟫_ℂ) :
    π₁.IsUnitarilyEquiv π₂ := by
  classical
  have hinner_pair (g h : G) : ⟪π₁ g ξ₁, π₁ h ξ₁⟫_ℂ = ⟪π₂ g ξ₂, π₂ h ξ₂⟫_ℂ := by
    have h1 : ⟪π₁ g ξ₁, π₁ h ξ₁⟫_ℂ = ⟪ξ₁, π₁ (g⁻¹ * h) ξ₁⟫_ℂ := by
      rw [map_mul, mul_apply_eq_comp, ← h₁.2.1.adjoint_eq_inv g,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪π₂ g ξ₂, π₂ h ξ₂⟫_ℂ = ⟪ξ₂, π₂ (g⁻¹ * h) ξ₂⟫_ℂ := by
      rw [map_mul, mul_apply_eq_comp, ← h₂.2.1.adjoint_eq_inv g,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h1, h2, heq (g⁻¹ * h)]
  let φ₁ : (G →₀ ℂ) →ₗ[ℂ] H₁ := Finsupp.linearCombination ℂ fun g : G ↦ π₁ g ξ₁
  let φ₂ : (G →₀ ℂ) →ₗ[ℂ] H₂ := Finsupp.linearCombination ℂ fun g : G ↦ π₂ g ξ₂
  have hinner_lin (c d : G →₀ ℂ) : ⟪φ₁ c, φ₁ d⟫_ℂ = ⟪φ₂ c, φ₂ d⟫_ℂ := by
    simp only [φ₁, φ₂, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinner_pair g h]
  have hnorm_lin (c : G →₀ ℂ) : ‖φ₁ c‖ = ‖φ₂ c‖ := by
    have hre := congrArg Complex.re (hinner_lin c c)
    change RCLike.re ⟪φ₁ c, φ₁ c⟫_ℂ = RCLike.re ⟪φ₂ c, φ₂ c⟫_ℂ at hre
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre
  have hshift₁ (g : G) (c : G →₀ ℂ) : π₁ g (φ₁ c) = φ₁ (Finsupp.mapDomain (g * ·) c) := by
    simp only [φ₁, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    rw [Finsupp.sum_mapDomain_index_inj (mul_right_injective g)]
    refine Finsupp.sum_congr fun h _ ↦ by rw [map_mul, mul_apply_eq_comp]
  have hshift₂ (g : G) (c : G →₀ ℂ) : π₂ g (φ₂ c) = φ₂ (Finsupp.mapDomain (g * ·) c) := by
    simp only [φ₂, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
    rw [Finsupp.sum_mapDomain_index_inj (mul_right_injective g)]
    refine Finsupp.sum_congr fun h _ ↦ by rw [map_mul, mul_apply_eq_comp]
  let D₁ : Submodule ℂ H₁ := LinearMap.range φ₁
  let D₂ : Submodule ℂ H₂ := LinearMap.range φ₂
  have hD₁_dense : Dense (D₁ : Set H₁) := by
    have hcl : D₁.topologicalClosure = ⊤ := by
      have hinv : ∀ g : G, ∀ v ∈ D₁.topologicalClosure, π₁ g v ∈ D₁.topologicalClosure := by
        intro g v hv
        have hmap : ∀ w ∈ D₁, π₁ g w ∈ D₁ := by
          rintro _ ⟨c, rfl⟩
          exact ⟨Finsupp.mapDomain (g * ·) c, (hshift₁ g c).symm⟩
        have hsub : (D₁ : Set H₁) ⊆ (π₁ g) ⁻¹' (D₁.topologicalClosure : Set H₁) :=
          fun w hw ↦ Submodule.le_topologicalClosure _ (hmap w hw)
        exact closure_minimal hsub (D₁.isClosed_topologicalClosure.preimage (π₁ g).continuous) hv
      rcases h₁.eq_bot_or_eq_top_of_isClosed_invariant D₁.topologicalClosure
          D₁.isClosed_topologicalClosure hinv with hbot | htop
      · exfalso
        have hmem : ξ₁ ∈ D₁.topologicalClosure := by
          refine Submodule.le_topologicalClosure _ ⟨Finsupp.single 1 1, ?_⟩
          simp [φ₁]
        rw [hbot, Submodule.mem_bot] at hmem
        exact hξ₁ hmem
      · exact htop
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe hcl
  have hD₂_dense : Dense (D₂ : Set H₂) := by
    have hcl : D₂.topologicalClosure = ⊤ := by
      have hinv : ∀ g : G, ∀ v ∈ D₂.topologicalClosure, π₂ g v ∈ D₂.topologicalClosure := by
        intro g v hv
        have hmap : ∀ w ∈ D₂, π₂ g w ∈ D₂ := by
          rintro _ ⟨c, rfl⟩
          exact ⟨Finsupp.mapDomain (g * ·) c, (hshift₂ g c).symm⟩
        have hsub : (D₂ : Set H₂) ⊆ (π₂ g) ⁻¹' (D₂.topologicalClosure : Set H₂) :=
          fun w hw ↦ Submodule.le_topologicalClosure _ (hmap w hw)
        exact closure_minimal hsub (D₂.isClosed_topologicalClosure.preimage (π₂ g).continuous) hv
      rcases h₂.eq_bot_or_eq_top_of_isClosed_invariant D₂.topologicalClosure
          D₂.isClosed_topologicalClosure hinv with hbot | htop
      · exfalso
        have hmem : ξ₂ ∈ D₂.topologicalClosure := by
          refine Submodule.le_topologicalClosure _ ⟨Finsupp.single 1 1, ?_⟩
          simp [φ₂]
        rw [hbot, Submodule.mem_bot] at hmem
        exact hξ₂ hmem
      · exact htop
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe hcl
  have hwell : ∀ c₁ c₂ : G →₀ ℂ, φ₁ c₁ = φ₁ c₂ → φ₂ c₁ = φ₂ c₂ := fun c₁ c₂ h ↦ by
    have h0 : ‖φ₂ (c₁ - c₂)‖ = 0 := by rw [← hnorm_lin, map_sub, h, sub_self, norm_zero]
    rw [map_sub, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  let U₀ : D₁ →ₗ[ℂ] H₂ :=
    { toFun := fun v ↦ φ₂ (Classical.choose v.2)
      map_add' := fun v w ↦ by
        have hv : φ₁ (Classical.choose v.2) = v.1 := Classical.choose_spec v.2
        have hw : φ₁ (Classical.choose w.2) = w.1 := Classical.choose_spec w.2
        have hvw : φ₁ (Classical.choose (v + w).2) = (v + w).1 := Classical.choose_spec (v + w).2
        have hsum : φ₁ (Classical.choose (v + w).2) =
            φ₁ (Classical.choose v.2 + Classical.choose w.2) := by
          rw [map_add, hv, hw, hvw]; rfl
        rw [hwell _ _ hsum, map_add]
      map_smul' := fun r v ↦ by
        have hv : φ₁ (Classical.choose v.2) = v.1 := Classical.choose_spec v.2
        have hrv : φ₁ (Classical.choose (r • v).2) = (r • v).1 := Classical.choose_spec (r • v).2
        have hsm : φ₁ (Classical.choose (r • v).2) = φ₁ (r • Classical.choose v.2) := by
          rw [map_smul, hv, hrv]; rfl
        rw [hwell _ _ hsm, map_smul]; rfl }
  have hU₀_norm (v : D₁) : ‖U₀ v‖ = ‖D₁.subtype v‖ := by
    have hv : φ₁ (Classical.choose v.2) = v.1 := Classical.choose_spec v.2
    change ‖φ₂ (Classical.choose v.2)‖ = ‖v.1‖
    rw [← hnorm_lin, hv]
  have hU₀_apply (c : G →₀ ℂ) : U₀ ⟨φ₁ c, ⟨c, rfl⟩⟩ = φ₂ c :=
    hwell _ _ (Classical.choose_spec (⟨c, rfl⟩ : φ₁ c ∈ D₁))
  have hD₁_dr : DenseRange D₁.subtype := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact hD₁_dense
  let U_li : H₁ →ₗᵢ[ℂ] H₂ := U₀.extendOfIsometry hD₁_dr hU₀_norm
  have hU_apply (c : G →₀ ℂ) : U_li (φ₁ c) = φ₂ c := by
    have h := U₀.extendOfIsometry_eq hD₁_dr hU₀_norm ⟨φ₁ c, ⟨c, rfl⟩⟩
    simpa only [Submodule.coe_subtype, hU₀_apply] using h
  have hU_surj : Function.Surjective U_li := by
    have hclosed : IsClosed (Set.range U_li) := U_li.isometry.isClosedEmbedding.isClosed_range
    have hsub : (D₂ : Set H₂) ⊆ Set.range U_li := by
      rintro _ ⟨c, rfl⟩
      exact ⟨φ₁ c, hU_apply c⟩
    have huniv : Set.range U_li = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← hD₂_dense.closure_eq]
      exact closure_minimal hsub hclosed
    exact Set.range_eq_univ.mp huniv
  let U : H₁ ≃ₗᵢ[ℂ] H₂ := LinearIsometryEquiv.ofSurjective U_li hU_surj
  refine ⟨U, fun g v ↦ ?_⟩
  have hdense_eq : ∀ w ∈ (D₁ : Set H₁), U (π₁ g w) = π₂ g (U w) := by
    rintro _ ⟨c, rfl⟩
    change U_li (π₁ g (φ₁ c)) = π₂ g (U_li (φ₁ c))
    rw [hshift₁, hU_apply, hU_apply, hshift₂]
  exact congrFun ((U.continuous.comp (π₁ g).continuous).ext_on hD₁_dense
    ((π₂ g).continuous.comp U.continuous) hdense_eq) v

section DecomposableAlgebra

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

lemma isBoundedMeasurableOpField_adjoint [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) {ν : Measure X}
    {Tf : ∀ x : X, H x →L[ℂ] H x} (hTf : IsBoundedMeasurableOpField e ν Tf) :
    IsBoundedMeasurableOpField e ν (fun x ↦ (Tf x).adjoint) := by
  refine ⟨fun s hs n ↦ ?_, ?_⟩
  · have hen : IsMeasurableSection e (e n) := fun m ↦ he.2 m n
    have hTfen : IsMeasurableSection e (fun x ↦ Tf x (e n x)) := hTf.1 (e n) hen
    have h := he.measurable_inner hTfen hs
    have h_eq : (fun x ↦ ⟪e n x, (Tf x).adjoint (s x)⟫_ℂ) = fun x ↦ ⟪Tf x (e n x), s x⟫_ℂ :=
      funext fun x ↦ ContinuousLinearMap.adjoint_inner_right (Tf x) (e n x) (s x)
    rw [h_eq]
    exact h
  · obtain ⟨C, hC0, hC⟩ := hTf.2
    refine ⟨C, hC0, hC.mono fun x hx ↦ ?_⟩
    simpa only [LinearIsometryEquiv.norm_map] using hx

lemma decomposableOp_adjoint [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) [CompleteSpace (DirectIntegralL2 he ν)]
    {Tf : ∀ x : X, H x →L[ℂ] H x} (hTf : IsBoundedMeasurableOpField e ν Tf) :
    (decomposableOp he ν Tf hTf).adjoint =
      decomposableOp he ν (fun x ↦ (Tf x).adjoint) (isBoundedMeasurableOpField_adjoint he hTf) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  refine Quotient.inductionOn₂ a b fun s t ↦ ?_
  change ⟪decomposableOp he ν (fun x ↦ (Tf x).adjoint) (isBoundedMeasurableOpField_adjoint he hTf)
        (DirectIntegralL2.mk he ν s.1 s.2), DirectIntegralL2.mk he ν t.1 t.2⟫_ℂ =
      ⟪DirectIntegralL2.mk he ν s.1 s.2,
        decomposableOp he ν Tf hTf (DirectIntegralL2.mk he ν t.1 t.2)⟫_ℂ
  rw [decomposableOp_mk, decomposableOp_mk, inner_mk_mk, inner_mk_mk]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact ContinuousLinearMap.adjoint_inner_left (Tf x) (t.1 x) (s.1 x)

lemma diagMulOp_one {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X) :
    diagMulOp he ν (fun _ ↦ (1 : ℂ)) measurable_const
      ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ = 1 := by
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change diagMulOp he ν (fun _ ↦ (1 : ℂ)) measurable_const _ (DirectIntegralL2.mk he ν s.1 s.2) =
    DirectIntegralL2.mk he ν s.1 s.2
  rw [diagMulOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ one_smul ℂ (s.1 x)

lemma diagMulOp_add {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {φ ψ : X → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hbdφ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (hbdψ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖ψ x‖ ≤ C) :
    diagMulOp he ν (fun x ↦ φ x + ψ x) (hφ.add hψ)
      (by
        obtain ⟨C₁, hC₁, h1⟩ := hbdφ
        obtain ⟨C₂, hC₂, h2⟩ := hbdψ
        exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂,
          (h1.and h2).mono fun x ⟨hx1, hx2⟩ ↦ (norm_add_le _ _).trans (add_le_add hx1 hx2)⟩) =
      diagMulOp he ν φ hφ hbdφ + diagMulOp he ν ψ hψ hbdψ := by
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change diagMulOp he ν _ _ _ (DirectIntegralL2.mk he ν s.1 s.2) =
    diagMulOp he ν φ hφ hbdφ (DirectIntegralL2.mk he ν s.1 s.2) +
      diagMulOp he ν ψ hψ hbdψ (DirectIntegralL2.mk he ν s.1 s.2)
  rw [diagMulOp_mk, diagMulOp_mk, diagMulOp_mk, DirectIntegralL2.mk_add,
    DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ add_smul _ _ _

lemma diagMulOp_smul {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (c : ℂ) {φ : X → ℂ} (hφ : Measurable φ)
    (hbdφ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) :
    diagMulOp he ν (fun x ↦ c * φ x) (measurable_const.mul hφ)
      (by
        obtain ⟨C, hC0, hC⟩ := hbdφ
        exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC0,
          hC.mono fun x hx ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)⟩) =
      c • diagMulOp he ν φ hφ hbdφ := by
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change diagMulOp he ν _ _ _ (DirectIntegralL2.mk he ν s.1 s.2) =
    c • diagMulOp he ν φ hφ hbdφ (DirectIntegralL2.mk he ν s.1 s.2)
  rw [diagMulOp_mk, diagMulOp_mk, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ mul_smul _ _ _

lemma diagMulOp_mul {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {φ ψ : X → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hbdφ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (hbdψ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖ψ x‖ ≤ C) :
    diagMulOp he ν (fun x ↦ φ x * ψ x) (hφ.mul hψ)
      (by
        obtain ⟨C₁, hC₁, h1⟩ := hbdφ
        obtain ⟨C₂, hC₂, h2⟩ := hbdψ
        exact ⟨C₁ * C₂, mul_nonneg hC₁ hC₂,
          (h1.and h2).mono fun x ⟨hx1, hx2⟩ ↦ by
            rw [norm_mul]; exact mul_le_mul hx1 hx2 (norm_nonneg _) hC₁⟩) =
      diagMulOp he ν φ hφ hbdφ * diagMulOp he ν ψ hψ hbdψ := by
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change diagMulOp he ν _ _ _ (DirectIntegralL2.mk he ν s.1 s.2) =
    diagMulOp he ν φ hφ hbdφ (diagMulOp he ν ψ hψ hbdψ (DirectIntegralL2.mk he ν s.1 s.2))
  rw [diagMulOp_mk, diagMulOp_mk, diagMulOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ mul_smul _ _ _

lemma diagMulOp_star [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    [CompleteSpace (DirectIntegralL2 he ν)]
    {φ : X → ℂ} (hφ : Measurable φ)
    (hbdφ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) :
    diagMulOp he ν (fun x ↦ star (φ x)) (Complex.continuous_conj.measurable.comp hφ)
      (by
        obtain ⟨C, hC0, hC⟩ := hbdφ
        exact ⟨C, hC0, hC.mono fun x hx ↦ by simpa using hx⟩) =
      star (diagMulOp he ν φ hφ hbdφ) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  change diagMulOp he ν _ _ _ = (decomposableOp he ν (diagMulField φ) _).adjoint
  rw [decomposableOp_adjoint he ν]
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change diagMulOp he ν _ _ _ (DirectIntegralL2.mk he ν s.1 s.2) =
    decomposableOp he ν _ _ (DirectIntegralL2.mk he ν s.1 s.2)
  rw [diagMulOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  refine Eventually.of_forall fun x ↦ ?_
  change star (φ x) • s.1 x = (diagMulField φ x).adjoint (s.1 x)
  exact ext_inner_left ℂ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, diagMulField_apply, inner_smul_right,
      inner_smul_left]
    rfl

lemma norm_diagMulOp_le {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {φ : X → ℂ} (hφ : Measurable φ) (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ᵐ x ∂ν, ‖φ x‖ ≤ R) :
    ‖diagMulOp he ν φ hφ hbd‖ ≤ R := by
  refine norm_decomposableOp_le he ν _ _ hR (hbound.mono fun x hx ↦ ?_)
  change ‖φ x • ContinuousLinearMap.id ℂ (H x)‖ ≤ R
  calc ‖φ x • ContinuousLinearMap.id ℂ (H x)‖
      = ‖φ x‖ * ‖ContinuousLinearMap.id ℂ (H x)‖ := norm_smul _ _
    _ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)
    _ = ‖φ x‖ := mul_one _
    _ ≤ R := hx

lemma diagMulOp_congr_ae {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) {φ ψ : X → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hbdφ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (hbdψ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ν, ‖ψ x‖ ≤ C)
    (hae : φ =ᵐ[ν] ψ) :
    diagMulOp he ν φ hφ hbdφ = diagMulOp he ν ψ hψ hbdψ := by
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change diagMulOp he ν φ hφ hbdφ (DirectIntegralL2.mk he ν s.1 s.2) =
    diagMulOp he ν ψ hψ hbdψ (DirectIntegralL2.mk he ν s.1 s.2)
  rw [diagMulOp_mk, diagMulOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  exact hae.mono fun x hx ↦ by rw [hx]

end DecomposableAlgebra

section DirectIntegralRep

variable {G : Type u} [Group G]
  {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- Direct-integral representation `π₀ = ∫_X^⊕ coordRep x dν` acting on
`DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis (measurableSet_gsSupport he)) ν`. -/
noncomputable def directIntegralRep {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (π : ∀ x : X, ContRepresentation ℂ G (H x))
    (hπ_bm : ∀ g : G, IsBoundedMeasurableOpField e ν (fun x ↦ π x g)) :
    ContRepresentation ℂ G
      (DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he))
        ν) where
  toMonoidHom :=
    { toFun := fun g ↦
        decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν
          (fun x ↦ coordRep he π x g)
          (isBoundedMeasurableOpField_coordRep he ν π g (hπ_bm g))
      map_one' := by
        let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
        ext a
        refine Quotient.inductionOn a fun s ↦ ?_
        change decomposableOp heF ν (fun x ↦ coordRep he π x 1)
            (isBoundedMeasurableOpField_coordRep he ν π 1 (hπ_bm 1))
            (DirectIntegralL2.mk heF ν s.1 s.2) =
          DirectIntegralL2.mk heF ν s.1 s.2
        rw [decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ by simp
      map_mul' := fun g₁ g₂ ↦ by
        let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
        ext a
        refine Quotient.inductionOn a fun s ↦ ?_
        change decomposableOp heF ν (fun x ↦ coordRep he π x (g₁ * g₂))
            (isBoundedMeasurableOpField_coordRep he ν π (g₁ * g₂) (hπ_bm (g₁ * g₂)))
            (DirectIntegralL2.mk heF ν s.1 s.2) =
          decomposableOp heF ν (fun x ↦ coordRep he π x g₁)
            (isBoundedMeasurableOpField_coordRep he ν π g₁ (hπ_bm g₁))
            (decomposableOp heF ν (fun x ↦ coordRep he π x g₂)
              (isBoundedMeasurableOpField_coordRep he ν π g₂ (hπ_bm g₂))
              (DirectIntegralL2.mk heF ν s.1 s.2))
        rw [decomposableOp_mk, decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun x ↦ by simp [map_mul, mul_apply_eq_comp] }

lemma directIntegralRep_apply {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (π : ∀ x : X, ContRepresentation ℂ G (H x))
    (hπ_bm : ∀ g : G, IsBoundedMeasurableOpField e ν (fun x ↦ π x g)) (g : G) :
    (directIntegralRep he ν π hπ_bm g :
      DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν
        →L[ℂ] _) =
      decomposableOp (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν
        (fun x ↦ coordRep he π x g)
        (isBoundedMeasurableOpField_coordRep he ν π g (hπ_bm g)) := by
  unfold directIntegralRep
  rfl

lemma isUnitary_directIntegralRep {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (π : ∀ x : X, ContRepresentation ℂ G (H x))
    (hπ_bm : ∀ g : G, IsBoundedMeasurableOpField e ν (fun x ↦ π x g))
    (hπ_u : ∀ x : X, (π x).IsUnitary) :
    (directIntegralRep he ν π hπ_bm).IsUnitary := by
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g a
  refine Quotient.inductionOn a fun s ↦ ?_
  change ‖decomposableOp heF ν (fun x ↦ coordRep he π x g)
      (isBoundedMeasurableOpField_coordRep he ν π g (hπ_bm g))
      (DirectIntegralL2.mk heF ν s.1 s.2)‖ =
      ‖DirectIntegralL2.mk heF ν s.1 s.2‖
  rw [decomposableOp_mk, norm_mk, norm_mk]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hu := (ContRepresentation.isUnitary_iff_norm_map _).mp
    (isUnitary_coordRep he π x (hπ_u x)) g (s.1 x)
  dsimp only
  rw [hu]

lemma isStronglyContinuous_directIntegralRep [TopologicalSpace G] [FirstCountableTopology G]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (π : ∀ x : X, ContRepresentation ℂ G (H x))
    (hπ_bm : ∀ g : G, IsBoundedMeasurableOpField e ν (fun x ↦ π x g))
    (hπ_u : ∀ x : X, (π x).IsUnitary)
    (hπ_sc : ∀ x : X, (π x).IsStronglyContinuous) :
    (directIntegralRep he ν π hπ_bm).IsStronglyContinuous := by
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  intro a
  refine Quotient.inductionOn a fun s ↦ ?_
  rw [continuous_iff_seqContinuous]
  intro gseq g₀ hg
  have hnorm_tend : Tendsto
      (fun n : ℕ ↦
        ‖directIntegralRep he ν π hπ_bm (gseq n) (DirectIntegralL2.mk heF ν s.1 s.2) -
          directIntegralRep he ν π hπ_bm g₀ (DirectIntegralL2.mk heF ν s.1 s.2)‖ ^ 2)
      atTop (𝓝 0) := by
    have heq (n : ℕ) :
        ‖directIntegralRep he ν π hπ_bm (gseq n) (DirectIntegralL2.mk heF ν s.1 s.2) -
          directIntegralRep he ν π hπ_bm g₀ (DirectIntegralL2.mk heF ν s.1 s.2)‖ ^ 2 =
        ∫ x, ‖coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)‖ ^ 2 ∂ν := by
      rw [directIntegralRep_apply, directIntegralRep_apply, decomposableOp_mk, decomposableOp_mk,
        DirectIntegralL2.mk_sub, norm_mk,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      rfl
    simp_rw [heq]
    have hbound_int : Integrable (fun x : X ↦ (4 : ℝ) * ‖s.1 x‖ ^ 2) ν := s.2.2.const_mul 4
    have hmeas (n : ℕ) : AEStronglyMeasurable
        (fun x : X ↦ ‖coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)‖ ^ 2) ν := by
      have hsub := ((isBoundedMeasurableOpField_coordRep he ν π (gseq n)
        (hπ_bm (gseq n))).isSquareIntegrableSection_apply heF s.2).sub heF
        ((isBoundedMeasurableOpField_coordRep he ν π g₀
          (hπ_bm g₀)).isSquareIntegrableSection_apply heF s.2)
      exact hsub.2.aestronglyMeasurable
    have hdom (n : ℕ) : ∀ᵐ x ∂ν,
        ‖‖coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)‖ ^ 2‖ ≤
          (4 : ℝ) * ‖s.1 x‖ ^ 2 := by
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖coordRep he π x (gseq n) (s.1 x)‖ = ‖s.1 x‖ :=
        (ContRepresentation.isUnitary_iff_norm_map _).mp
          (isUnitary_coordRep he π x (hπ_u x)) (gseq n) (s.1 x)
      have h2 : ‖coordRep he π x g₀ (s.1 x)‖ = ‖s.1 x‖ :=
        (ContRepresentation.isUnitary_iff_norm_map _).mp
          (isUnitary_coordRep he π x (hπ_u x)) g₀ (s.1 x)
      have htri :
          ‖coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)‖ ≤ 2 * ‖s.1 x‖ := by
        calc ‖coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)‖
            ≤ ‖coordRep he π x (gseq n) (s.1 x)‖ + ‖coordRep he π x g₀ (s.1 x)‖ := norm_sub_le _ _
          _ = 2 * ‖s.1 x‖ := by rw [h1, h2]; ring
      nlinarith [norm_nonneg (coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)),
        norm_nonneg (s.1 x)]
    have hpt : ∀ᵐ x ∂ν, Tendsto
        (fun n : ℕ ↦ ‖coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x)‖ ^ 2)
        atTop (𝓝 0) := by
      refine Eventually.of_forall fun x ↦ ?_
      have hc := ((isStronglyContinuous_coordRep he π x (hπ_sc x)) (s.1 x)).tendsto g₀
      have hdiff : Tendsto
          (fun n : ℕ ↦ coordRep he π x (gseq n) (s.1 x) - coordRep he π x g₀ (s.1 x))
          atTop (𝓝 0) := by
        have hsub := (hc.comp hg).sub (tendsto_const_nhds (x := coordRep he π x g₀ (s.1 x)))
        simpa [sub_self] using hsub
      have hsq := ((continuous_norm.pow 2).tendsto
        (0 : FiberSpace.{w, v} (gsSupport e) x)).comp hdiff
      simpa [Function.comp_def] using hsq
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ (4 : ℝ) * ‖s.1 x‖ ^ 2)
      hmeas hbound_int hdom hpt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_tend
  simpa [Function.comp_def, DirectIntegralL2.mk_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end DirectIntegralRep

section TypeITransport

/-- Every separable complex Hilbert space `V` in an arbitrary universe is unitarily equivalent to a
coordinate Hilbert space `lp (fun _ : J ↦ ℂ) 2` living in universe `u`. -/
lemma exists_linearIsometryEquiv_lp_ulift {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [SeparableSpace V] :
    ∃ (J : Type u), Nonempty (V ≃ₗᵢ[ℂ] lp (fun _ : J ↦ ℂ) 2) := by
  classical
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense V
  by_cases hSne : S.Nonempty
  · obtain ⟨seq, hseq_surj⟩ := hS_cnt.exists_eq_range hSne
    let w : ℕ → V := InnerProductSpace.gramSchmidtNormed ℂ seq
    let P : Set ℕ := {n : ℕ | w n ≠ 0}
    let J : Type u := {k : ULift.{u} ℕ // k.down ∈ P}
    have horth : Orthonormal ℂ (fun j : J ↦ w j.1.down) := by
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
      · rcases norm_gramSchmidtNormed_eq_zero_or_one (X := PUnit.{1}) (H := fun _ ↦ V)
          (fun n _ ↦ seq n) j.1.down PUnit.unit with h0 | h1
        · exact absurd (norm_eq_zero.mp h0) j.2
        · exact h1
      · have hne : i.1.down ≠ j.1.down := fun h ↦ hij (Subtype.ext (ULift.ext h))
        exact gramSchmidtNormed_orthogonal (X := PUnit.{1}) (H := fun _ ↦ V)
          (fun n _ ↦ seq n) hne PUnit.unit
    have hbot : (Submodule.span ℂ (Set.range fun j : J ↦ w j.1.down))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv_w : ∀ k : ℕ, ⟪w k, v⟫_ℂ = 0 := fun k ↦ by
        by_cases hk : w k = 0
        · simp [hk]
        · exact (Submodule.mem_orthogonal _ v).mp hv (w k)
            (Submodule.subset_span ⟨⟨ULift.up k, hk⟩, rfl⟩)
      have hv_span : ∀ x ∈ Submodule.span ℂ (Set.range w), ⟪x, v⟫_ℂ = 0 := by
        intro x hx
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun y z _ _ hy hz ↦ by rw [inner_add_left, hy, hz, add_zero])
          (fun c y _ hy ↦ by rw [inner_smul_left, hy, mul_zero]) hx
        rcases hy with ⟨k, rfl⟩
        exact hv_w k
      have hv_S : ∀ x ∈ S, ⟪x, v⟫_ℂ = 0 := fun x hx ↦ by
        rw [hseq_surj] at hx
        rcases hx with ⟨n, rfl⟩
        have hmem : seq n ∈ Submodule.span ℂ (Set.range w) := by
          have h1 : seq n ∈ Submodule.span ℂ (Set.range seq) := Submodule.subset_span ⟨n, rfl⟩
          rw [← InnerProductSpace.span_gramSchmidt (𝕜 := ℂ) seq,
            ← InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ) seq] at h1
          exact h1
        exact hv_span _ hmem
      have hvv : ⟪v, v⟫_ℂ = 0 := by
        have hc : Continuous fun x : V ↦ ⟪x, v⟫_ℂ := continuous_id.inner continuous_const
        have hcl : S ⊆ (fun x : V ↦ ⟪x, v⟫_ℂ) ⁻¹' {0} := fun x hx ↦ hv_S x hx
        exact closure_minimal hcl (isClosed_singleton.preimage hc) (hS_dense v)
      exact inner_self_eq_zero.mp hvv
    let b : HilbertBasis J ℂ V := HilbertBasis.mkOfOrthogonalEqBot horth hbot
    exact ⟨J, ⟨b.repr⟩⟩
  · let J : Type u := PEmpty
    have hV : Subsingleton V := by
      rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine ⟨fun x y ↦ ?_⟩
      exfalso
      have hx : x ∈ closure S := hS_dense x
      rw [hSne, closure_empty] at hx
      exact hx
    let U : V ≃ₗᵢ[ℂ] lp (fun _ : J ↦ ℂ) 2 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ lp.ext (funext fun j ↦ PEmpty.elim j)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        norm_map' := fun x ↦ by
          have hx : x = 0 := Subsingleton.elim _ _
          simp [hx] }
    exact ⟨J, ⟨U⟩⟩

/-- Conjugation by a unitary equivalence preserves `VonNeumannAlgebra.IsTypeI` for generated
von Neumann algebras of representations. -/
lemma isTypeI_adjoin_of_unitaryEquiv {G : Type u} [Group G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ g v, U (π₁ g v) = π₂ g (U v))
    (hI : (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π₂ g : H₂ →L[ℂ] H₂))).IsTypeI) :
    (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π₁ g : H₁ →L[ℂ] H₁))).IsTypeI := by
  let M₁ := VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π₁ g : H₁ →L[ℂ] H₁))
  let M₂ := VonNeumannAlgebra.adjoin (Set.range fun g : G ↦ (π₂ g : H₂ →L[ℂ] H₂))
  let uCLM : H₁ →L[ℂ] H₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
  let uSymm : H₂ →L[ℂ] H₁ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let conjOp : (H₁ →L[ℂ] H₁) → (H₂ →L[ℂ] H₂) := fun T ↦ uCLM ∘L T ∘L uSymm
  let unconjOp : (H₂ →L[ℂ] H₂) → (H₁ →L[ℂ] H₁) := fun T ↦ uSymm ∘L T ∘L uCLM
  have hcu (T : H₁ →L[ℂ] H₁) : unconjOp (conjOp T) = T := by
    ext v; simp [conjOp, unconjOp, uCLM, uSymm]
  have huc (T : H₂ →L[ℂ] H₂) : conjOp (unconjOp T) = T := by
    ext v; simp [conjOp, unconjOp, uCLM, uSymm]
  have hconj_mul (A B : H₁ →L[ℂ] H₁) : conjOp (A * B) = conjOp A * conjOp B := by
    ext v; simp [conjOp, uCLM, uSymm, ContinuousLinearMap.mul_def]
  have hunconj_mul (A B : H₂ →L[ℂ] H₂) : unconjOp (A * B) = unconjOp A * unconjOp B := by
    ext v; simp [unconjOp, uCLM, uSymm, ContinuousLinearMap.mul_def]
  have hconj_star (A : H₁ →L[ℂ] H₁) : conjOp (star A) = star (conjOp A) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪U (A.adjoint (U.symm x)), y⟫_ℂ = ⟪x, U (A (U.symm y))⟫_ℂ
    calc ⟪U (A.adjoint (U.symm x)), y⟫_ℂ
        = ⟪U (A.adjoint (U.symm x)), U (U.symm y)⟫_ℂ := by rw [U.apply_symm_apply]
      _ = ⟪A.adjoint (U.symm x), U.symm y⟫_ℂ := U.inner_map_map _ _
      _ = ⟪U.symm x, A (U.symm y)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left A (U.symm y) (U.symm x)
      _ = ⟪U (U.symm x), U (A (U.symm y))⟫_ℂ := (U.inner_map_map _ _).symm
      _ = ⟪x, U (A (U.symm y))⟫_ℂ := by rw [U.apply_symm_apply]
  have hunconj_star (A : H₂ →L[ℂ] H₂) : unconjOp (star A) = star (unconjOp A) := by
    have h := congrArg unconjOp (hconj_star (unconjOp A))
    rw [huc, hcu] at h
    exact h.symm
  have hconj_pi (g : G) : conjOp (π₁ g) = π₂ g := by
    ext v
    change U (π₁ g (U.symm v)) = π₂ g v
    rw [hU, U.apply_symm_apply]
  have hcomm_iff (S : H₁ →L[ℂ] H₁) : S ∈ M₁.commutant ↔ conjOp S ∈ M₂.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff, VonNeumannAlgebra.mem_commutant_iff]
    have h1 : (∀ a ∈ M₁, a * S = S * a) ↔ ∀ g : G, (π₁ g : H₁ →L[ℂ] H₁) * S = S * π₁ g ∧
        star (π₁ g : H₁ →L[ℂ] H₁) * S = S * star (π₁ g : H₁ →L[ℂ] H₁) := by
      rw [← VonNeumannAlgebra.mem_commutant_iff, ← SetLike.mem_coe,
        VonNeumannAlgebra.coe_commutant_adjoin, Set.mem_centralizer_iff]
      constructor
      · intro h g
        exact ⟨h (π₁ g) (Or.inl ⟨g, rfl⟩),
          h (star (π₁ g)) (Or.inr (by simp only [Set.mem_star, star_star]; exact ⟨g, rfl⟩))⟩
      · intro h a ha
        rcases ha with ⟨g, rfl⟩ | ha
        · exact (h g).1
        · rw [Set.mem_star] at ha
          rcases ha with ⟨g, hg⟩
          have ha_eq : a = star (π₁ g : H₁ →L[ℂ] H₁) := by rw [← star_star a, ← hg]
          rw [ha_eq]
          exact (h g).2
    have h2 : (∀ a ∈ M₂, a * conjOp S = conjOp S * a) ↔
        ∀ g : G, (π₂ g : H₂ →L[ℂ] H₂) * conjOp S = conjOp S * π₂ g ∧
          star (π₂ g : H₂ →L[ℂ] H₂) * conjOp S = conjOp S * star (π₂ g : H₂ →L[ℂ] H₂) := by
      rw [← VonNeumannAlgebra.mem_commutant_iff, ← SetLike.mem_coe,
        VonNeumannAlgebra.coe_commutant_adjoin, Set.mem_centralizer_iff]
      constructor
      · intro h g
        exact ⟨h (π₂ g) (Or.inl ⟨g, rfl⟩),
          h (star (π₂ g)) (Or.inr (by simp only [Set.mem_star, star_star]; exact ⟨g, rfl⟩))⟩
      · intro h a ha
        rcases ha with ⟨g, rfl⟩ | ha
        · exact (h g).1
        · rw [Set.mem_star] at ha
          rcases ha with ⟨g, hg⟩
          have ha_eq : a = star (π₂ g : H₂ →L[ℂ] H₂) := by rw [← star_star a, ← hg]
          rw [ha_eq]
          exact (h g).2
    rw [h1, h2]
    refine forall_congr' fun g ↦ and_congr ?_ ?_
    · constructor
      · intro h
        rw [← hconj_pi g, ← hconj_mul, ← hconj_mul, h]
      · intro h
        have h' := congrArg unconjOp h
        rw [← hconj_pi g, ← hconj_mul, ← hconj_mul, hcu, hcu] at h'
        exact h'
    · constructor
      · intro h
        rw [← hconj_pi g, ← hconj_star, ← hconj_mul, ← hconj_mul, h]
      · intro h
        have h' := congrArg unconjOp h
        rw [← hconj_pi g, ← hconj_star, ← hconj_mul, ← hconj_mul, hcu, hcu] at h'
        exact h'
  have hmem_iff (T : H₁ →L[ℂ] H₁) : T ∈ M₁ ↔ conjOp T ∈ M₂ := by
    rw [← VonNeumannAlgebra.commutant_commutant M₁, ← VonNeumannAlgebra.commutant_commutant M₂,
      VonNeumannAlgebra.mem_commutant_iff, VonNeumannAlgebra.mem_commutant_iff]
    constructor
    · intro h S hS
      have hS1 : unconjOp S ∈ M₁.commutant := (hcomm_iff (unconjOp S)).mpr (by rwa [huc])
      have hcomm := h (unconjOp S) hS1
      have := congrArg conjOp hcomm
      rw [hconj_mul, hconj_mul, huc] at this
      exact this
    · intro h S hS
      have hcomm := h (conjOp S) ((hcomm_iff S).mp hS)
      have := congrArg unconjOp hcomm
      rw [← hconj_mul, ← hconj_mul, hcu, hcu] at this
      exact this
  rw [VonNeumannAlgebra.isTypeI_iff] at hI ⊢
  intro z hz hzc
  let z₂ : M₂ := ⟨conjOp z.1, (hmem_iff z.1).mp z.2⟩
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ hz <| Subtype.ext <| by
    have h0 : conjOp z.1 = 0 := congrArg Subtype.val h
    have := congrArg unconjOp h0
    rw [hcu] at this
    simpa [unconjOp] using this
  have hz₂_cp : VonNeumannAlgebra.IsCentralProjection z₂ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Subtype.ext (by change conjOp z.1 * conjOp z.1 = conjOp z.1
                            rw [← hconj_mul]; exact congrArg conjOp (congrArg Subtype.val hzc.1.1))
    · exact Subtype.ext (by change star (conjOp z.1) = conjOp z.1
                            rw [← hconj_star]; exact congrArg conjOp (congrArg Subtype.val hzc.1.2))
    · intro y
      refine Subtype.ext ?_
      change conjOp z.1 * y.1 = y.1 * conjOp z.1
      have hy1 : unconjOp y.1 ∈ M₁ := (hmem_iff (unconjOp y.1)).mpr (by rw [huc]; exact y.2)
      have hcomm := congrArg (fun a : M₁ ↦ conjOp a.1) (hzc.2 ⟨unconjOp y.1, hy1⟩)
      simpa [hconj_mul, huc] using hcomm
  obtain ⟨p₂, hp₂_ne, hp₂_le, hp₂_ab⟩ := hI z₂ hz₂_ne hz₂_cp
  let p₁ : M₁ := ⟨unconjOp p₂.1, (hmem_iff (unconjOp p₂.1)).mpr (by rw [huc]; exact p₂.2)⟩
  refine ⟨p₁, ?_, ?_, ?_⟩
  · intro h
    apply hp₂_ne
    refine Subtype.ext ?_
    have h0 : unconjOp p₂.1 = 0 := congrArg Subtype.val h
    have := congrArg conjOp h0
    rw [huc] at this
    simpa [conjOp] using this
  · refine Subtype.ext ?_
    change unconjOp p₂.1 * z.1 = unconjOp p₂.1
    have hle := congrArg (fun a : M₂ ↦ unconjOp a.1) hp₂_le
    simpa [z₂, hunconj_mul, hcu] using hle
  · refine ⟨⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun x y ↦ Subtype.ext ?_⟩
    · change unconjOp p₂.1 * unconjOp p₂.1 = unconjOp p₂.1
      rw [← hunconj_mul]; exact congrArg unconjOp (congrArg Subtype.val hp₂_ab.1.1)
    · change star (unconjOp p₂.1) = unconjOp p₂.1
      rw [← hunconj_star]; exact congrArg unconjOp (congrArg Subtype.val hp₂_ab.1.2)
    · change (p₁.1 * x.1 * p₁.1) * (p₁.1 * y.1 * p₁.1) = (p₁.1 * y.1 * p₁.1) * (p₁.1 * x.1 * p₁.1)
      let x₂ : M₂ := ⟨conjOp x.1, (hmem_iff x.1).mp x.2⟩
      let y₂ : M₂ := ⟨conjOp y.1, (hmem_iff y.1).mp y.2⟩
      have hab := congrArg (fun a : M₂ ↦ unconjOp a.1) (hp₂_ab.2 x₂ y₂)
      simpa [p₁, x₂, y₂, hunconj_mul, hcu] using hab

/-- For a Type I group `G`, the von Neumann algebra generated by `directIntegralRep` over a
standard Borel finite measure space is Type I. -/
theorem isTypeI_adjoin_directIntegralRep {G : Type u} [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] (hTypeI : IsTypeIGroup G)
    {X : Type w} [MeasurableSpace X] [StandardBorelSpace X]
    {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) [IsFiniteMeasure ν]
    [CompleteSpace (DirectIntegralL2
      (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν)]
    (π : ∀ x : X, ContRepresentation ℂ G (H x))
    (hπ_bm : ∀ g : G, IsBoundedMeasurableOpField e ν (fun x ↦ π x g))
    (hπ_u : ∀ x : X, (π x).IsUnitary)
    (hπ_sc : ∀ x : X, (π x).IsStronglyContinuous) :
    (VonNeumannAlgebra.adjoin (Set.range fun g : G ↦
      (directIntegralRep he ν π hπ_bm g :
        DirectIntegralL2 (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he))
          ν →L[ℂ] _))).IsTypeI := by
  have _ : SeparableSpace (DirectIntegralL2
      (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν) :=
    separableSpace_directIntegralL2 (measurableSet_gsSupport he) ν
  obtain ⟨J, ⟨U⟩⟩ := exists_linearIsometryEquiv_lp_ulift.{u}
    (V := DirectIntegralL2
      (isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)) ν)
  let π₁ := directIntegralRep he ν π hπ_bm
  let π₂ : ContRepresentation ℂ G (lp (fun _ : J ↦ ℂ) 2) :=
    { toMonoidHom :=
        { toFun := fun g ↦ U.toContinuousLinearEquiv.toContinuousLinearMap ∘L π₁ g ∘L
            U.symm.toContinuousLinearEquiv.toContinuousLinearMap
          map_one' := by ext v; simp
          map_mul' := fun g₁ g₂ ↦ by ext v; simp [map_mul, mul_apply_eq_comp] } }
  have hU : ∀ g v, U (π₁ g v) = π₂ g (U v) := fun g v ↦ by
    change U (π₁ g v) = U (π₁ g (U.symm (U v)))
    rw [U.symm_apply_apply]
  have hπ₂_u : π₂.IsUnitary := by
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro g x
    change ‖U (π₁ g (U.symm x))‖ = ‖x‖
    rw [U.norm_map, (ContRepresentation.isUnitary_iff_norm_map _).mp
      (isUnitary_directIntegralRep he ν π hπ_bm hπ_u) g, U.symm.norm_map]
  have hπ₂_sc : π₂.IsStronglyContinuous := fun x ↦ by
    have h1 := isStronglyContinuous_directIntegralRep he ν π hπ_bm hπ_u hπ_sc (U.symm x)
    exact U.continuous.comp h1
  exact isTypeI_adjoin_of_unitaryEquiv U hU (hTypeI (lp (fun _ : J ↦ ℂ) 2) π₂ hπ₂_u hπ₂_sc)

end TypeITransport

end CenterDiagonal

end DirectIntegralPlancherel

end TopologicalGroup

end PaperLib
