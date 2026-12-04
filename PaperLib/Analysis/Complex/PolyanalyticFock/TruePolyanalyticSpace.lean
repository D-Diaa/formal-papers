module

public import PaperLib.Analysis.FockSpace.ProductFock
public import PaperLib.Analysis.Complex.PolyanalyticFock.ComplexHermite
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# True Polyanalytic Bargmann–Fock Spaces on $\mathbb{C}$ and $\mathbb{C}^d$

This module constructs the true polyanalytic Bargmann–Fock Hilbert subspaces inside
$L^2(\mathbb{C}, \mu_1)$ and $L^2(\mathbb{C}^d, \mu_{1, d})$ as the closed linear spans of the
complex Hermite polynomials (`PaperLib.Complex.fockHermitePoly` and
`PaperLib.Complex.multiHermitePoly`), establishes continuous polynomial representatives via the
uniform row-sum bound, and identifies the $q = 0$ level with the holomorphic Bargmann–Fock space:

1. **Planar true polyanalytic Fock spaces $\mathcal{F}^2_{(q)}(\mathbb{C})$**:
   `truePolyanalyticFockSubmodule q`, the subtype Hilbert space `TruePolyanalyticFockSpace q`,
   the orthonormal `HilbertBasis` `complexHermiteBasis q`, and the orthogonal projection
   `truePolyanalyticProjection q`. Every $u \in \mathcal{F}^2_{(q)}(\mathbb{C})$ has a canonical
   continuous pointwise evaluation `TruePolyanalyticFockSpace.eval` satisfying
   $\|u(z)\| \le C_q (1 + |z|^2)^{q/2} e^{|z|^2 / 2} \|u\|$, and at $q = 0$ the space is
   linearly isometrically equivalent to `BargmannFockSpace 1`
   (`truePolyanalyticZeroEquivBargmannFock`).
2. **Multivariate true polyanalytic Fock spaces $\mathcal{F}^2_{(q)}(\mathbb{C}^d)$**:
   `multiTruePolyanalyticFockSubmodule q`, the subtype Hilbert space
   `MultiTruePolyanalyticFockSpace q`, the orthonormal `HilbertBasis` `multiHermiteBasis q`, and
   the orthogonal projection `multiTruePolyanalyticProjection q`. Every
   $u \in \mathcal{F}^2_{(q)}(\mathbb{C}^d)$ admits a canonical continuous pointwise evaluation
   satisfying the product Gaussian-polynomial bound, and at $q = 0$ the space is linearly
   isometrically equivalent to `MultiBargmannFockSpace 1 d`
   (`multiTruePolyanalyticZeroEquivMultiBargmannFock`).

## Main definitions

- `PaperLib.Complex.truePolyanalyticFockSubmodule`,
  `PaperLib.Complex.TruePolyanalyticFockSpace`,
  `PaperLib.Complex.truePolyanalyticProjection`,
  `PaperLib.Complex.complexHermiteBasis`,
  `PaperLib.Complex.TruePolyanalyticFockSpace.eval`,
  `PaperLib.Complex.truePolyanalyticZeroEquivBargmannFock`
- `PaperLib.Complex.multiTruePolyanalyticFockSubmodule`,
  `PaperLib.Complex.MultiTruePolyanalyticFockSpace`,
  `PaperLib.Complex.multiTruePolyanalyticProjection`,
  `PaperLib.Complex.multiHermiteBasis`,
  `PaperLib.Complex.MultiTruePolyanalyticFockSpace.eval`,
  `PaperLib.Complex.multiTruePolyanalyticZeroEquivMultiBargmannFock`

## Main results

- `PaperLib.Complex.orthonormal_complexHermiteTruePolyanalytic`,
  `PaperLib.Complex.TruePolyanalyticFockSpace.continuous_eval`,
  `PaperLib.Complex.TruePolyanalyticFockSpace.norm_eval_le`,
  `PaperLib.Complex.truePolyanalyticFockSubmodule_zero_eq_bargmannFockSubmodule`
- `PaperLib.Complex.orthonormal_multiHermiteTruePolyanalytic`,
  `PaperLib.Complex.MultiTruePolyanalyticFockSpace.continuous_eval`,
  `PaperLib.Complex.MultiTruePolyanalyticFockSpace.norm_eval_le`,
  `PaperLib.Complex.multiTruePolyanalyticFockSubmodule_zero_eq_multiBargmannFockSubmodule`

## References

- K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics 263, Springer, 2012.
  DOI: 10.1007/978-1-4419-8801-0.
- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press, 1989.
  DOI: 10.1515/9781400882427.
- N. L. Vasilevski, *On the structure of Bergman and poly-Bergman spaces*, Integral Equations
  Operator Theory 33 (1999), no. 4, 471–488. DOI: 10.1007/bf01291838.
- L. D. Abreu, *Sampling and interpolation in Bargmann–Fock spaces of polyanalytic functions*,
  Appl. Comput. Harmon. Anal. 29 (2010), no. 3, 287–302. DOI: 10.1016/j.acha.2009.11.004.
-/

public section
noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace PaperLib.Complex

open _root_.Complex

private local instance instFactZeroLtOneLocal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma real_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha : Summable (fun i ↦ a i ^ 2)) (hb : Summable (fun i ↦ b i ^ 2))
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) :
    ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hab : Summable (fun i ↦ a i * b i) := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) (fun i ↦ ?_)
      ((ha.add hb).div_const 2)
    nlinarith [sq_nonneg (a i - b i)]
  have hle : ∀ s : Finset ι,
      ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := fun s ↦ by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s a b
    have hs1 : ∑ i ∈ s, a i ^ 2 ≤ ∑' i, a i ^ 2 :=
      ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have hs2 : ∑ i ∈ s, b i ^ 2 ≤ ∑' i, b i ^ 2 :=
      hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hs1) (Real.sqrt_le_sqrt hs2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact le_of_tendsto hab.hasSum (Eventually.of_forall hle)

/-! ### 1. Planar True Polyanalytic Fock Space -/

/-- The `L²(ℂ, μ₁)` class of the univariate complex Hermite polynomial `fockHermitePoly m q`. -/
def complexHermiteLp (m q : ℕ) : Lp ℂ 2 (gaussianPlanarMeasure 1) :=
  (memLp_fockHermitePoly_gaussianPlanarMeasure m q).toLp (fockHermitePoly m q)

/-- Definitional expansion of `PaperLib.Complex.complexHermiteLp`. -/
theorem complexHermiteLp_def (m q : ℕ) :
    complexHermiteLp m q =
      (memLp_fockHermitePoly_gaussianPlanarMeasure m q).toLp (fockHermitePoly m q) := by rfl

/-- Almost-everywhere equality between `complexHermiteLp m q` and `fockHermitePoly m q`. -/
theorem complexHermiteLp_coeFn_ae_eq (m q : ℕ) :
    (complexHermiteLp m q : ℂ → ℂ) =ᵐ[gaussianPlanarMeasure 1] fockHermitePoly m q :=
  (memLp_fockHermitePoly_gaussianPlanarMeasure m q).coeFn_toLp

/-- Inner product of two `complexHermiteLp` vectors in `L²(ℂ, μ₁)`. -/
theorem inner_complexHermiteLp (m₁ q₁ m₂ q₂ : ℕ) :
    ⟪complexHermiteLp m₁ q₁, complexHermiteLp m₂ q₂⟫_ℂ =
      if m₁ = m₂ ∧ q₁ = q₂ then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun z : ℂ ↦ ⟪(complexHermiteLp m₁ q₁ : ℂ → ℂ) z,
      (complexHermiteLp m₂ q₂ : ℂ → ℂ) z⟫_ℂ) =ᵐ[gaussianPlanarMeasure 1]
      fun z : ℂ ↦ star (fockHermitePoly m₁ q₁ z) * fockHermitePoly m₂ q₂ z := by
    filter_upwards [complexHermiteLp_coeFn_ae_eq m₁ q₁,
      complexHermiteLp_coeFn_ae_eq m₂ q₂] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    rfl
  rw [integral_congr_ae hae, integral_conj_fockHermitePoly_mul_gaussianPlanarMeasure]

/-- Orthonormality of `m ↦ complexHermiteLp m q` for fixed polyanalytic level `q`. -/
theorem orthonormal_complexHermiteLp (q : ℕ) :
    Orthonormal ℂ (fun m : ℕ ↦ complexHermiteLp m q) := by
  refine orthonormal_iff_ite.mpr fun m₁ m₂ ↦ ?_
  rw [inner_complexHermiteLp]
  by_cases h : m₁ = m₂ <;> simp [h]

/-- The closed `L²(ℂ, μ₁)` subspace of true polyanalytic functions of level `q`, defined as the
topological closure of the linear span of `{complexHermiteLp m q | m : ℕ}`. -/
def truePolyanalyticFockSubmodule (q : ℕ) :
    Submodule ℂ (Lp ℂ 2 (gaussianPlanarMeasure 1)) :=
  (Submodule.span ℂ (Set.range fun m : ℕ ↦ complexHermiteLp m q)).topologicalClosure

/-- Definitional expansion of `PaperLib.Complex.truePolyanalyticFockSubmodule`. -/
theorem truePolyanalyticFockSubmodule_def (q : ℕ) :
    truePolyanalyticFockSubmodule q =
      (Submodule.span ℂ (Set.range fun m : ℕ ↦ complexHermiteLp m q)).topologicalClosure := by rfl

/-- `truePolyanalyticFockSubmodule q` is closed in `Lp ℂ 2 (gaussianPlanarMeasure 1)`. -/
theorem isClosed_truePolyanalyticFockSubmodule (q : ℕ) :
    IsClosed (truePolyanalyticFockSubmodule q : Set (Lp ℂ 2 (gaussianPlanarMeasure 1))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every `complexHermiteLp m q` lies in `truePolyanalyticFockSubmodule q`. -/
theorem complexHermiteLp_mem_truePolyanalyticFockSubmodule (m q : ℕ) :
    complexHermiteLp m q ∈ truePolyanalyticFockSubmodule q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩)

/-- The true polyanalytic Bargmann–Fock Hilbert space $\mathcal{F}^2_{(q)}(\mathbb{C})$ of
level `q : ℕ`, modeled as the subtype of `truePolyanalyticFockSubmodule q`. -/
@[expose] def TruePolyanalyticFockSpace (q : ℕ) : Type := ↥(truePolyanalyticFockSubmodule q)

namespace TruePolyanalyticFockSpace

/-- Normed additive commutative group structure on `TruePolyanalyticFockSpace q`. -/
instance instNormedAddCommGroup (q : ℕ) :
    NormedAddCommGroup (TruePolyanalyticFockSpace q) :=
  inferInstanceAs (NormedAddCommGroup ↥(truePolyanalyticFockSubmodule q))

/-- Complex inner product space structure on `TruePolyanalyticFockSpace q`. -/
instance instInnerProductSpace (q : ℕ) :
    InnerProductSpace ℂ (TruePolyanalyticFockSpace q) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(truePolyanalyticFockSubmodule q))

/-- Completeness of `TruePolyanalyticFockSpace q` as a complex Hilbert space. -/
instance instCompleteSpace (q : ℕ) :
    CompleteSpace (TruePolyanalyticFockSpace q) :=
  (isClosed_truePolyanalyticFockSubmodule q).completeSpace_coe

/-- Canonical inclusion of `TruePolyanalyticFockSpace q` into `Lp ℂ 2 (gaussianPlanarMeasure 1)`. -/
def toLp {q : ℕ} (f : TruePolyanalyticFockSpace q) : Lp ℂ 2 (gaussianPlanarMeasure 1) :=
  f.1

/-- Injectivity of `TruePolyanalyticFockSpace.toLp`. -/
theorem toLp_injective {q : ℕ} : Function.Injective (toLp (q := q)) :=
  fun _ _ h ↦ Subtype.ext h

/-- `toLp` preserves `0`. -/
@[simp] theorem toLp_zero (q : ℕ) : (0 : TruePolyanalyticFockSpace q).toLp = 0 := by rfl

/-- `toLp` preserves negation. -/
@[simp] theorem toLp_neg {q : ℕ} (f : TruePolyanalyticFockSpace q) : (-f).toLp = -f.toLp := by rfl

/-- `toLp` preserves norm. -/
@[simp] theorem norm_toLp {q : ℕ} (f : TruePolyanalyticFockSpace q) : ‖f.toLp‖ = ‖f‖ := by rfl

/-- `toLp` preserves addition. -/
@[simp] theorem toLp_add {q : ℕ} (f g : TruePolyanalyticFockSpace q) :
    (f + g).toLp = f.toLp + g.toLp := by rfl

/-- `toLp` preserves subtraction. -/
@[simp] theorem toLp_sub {q : ℕ} (f g : TruePolyanalyticFockSpace q) :
    (f - g).toLp = f.toLp - g.toLp := by rfl

/-- `toLp` preserves scalar multiplication. -/
@[simp] theorem toLp_smul {q : ℕ} (c : ℂ) (f : TruePolyanalyticFockSpace q) :
    (c • f).toLp = c • f.toLp := by rfl

/-- `toLp` preserves inner products. -/
@[simp] theorem inner_toLp {q : ℕ} (f g : TruePolyanalyticFockSpace q) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

/-- `TruePolyanalyticFockSpace q` is nontrivial (witnessed by `complexHermiteLp 0 q`). -/
instance instNontrivial (q : ℕ) : Nontrivial (TruePolyanalyticFockSpace q) :=
  ⟨⟨complexHermiteLp 0 q, complexHermiteLp_mem_truePolyanalyticFockSubmodule 0 q⟩, 0, fun h ↦ by
    have h1 := congrArg (fun x : TruePolyanalyticFockSpace q ↦
      ⟪complexHermiteLp 0 q, x.toLp⟫_ℂ) h
    have h2 : ⟪complexHermiteLp 0 q, complexHermiteLp 0 q⟫_ℂ = 1 := by
      rw [inner_complexHermiteLp]; simp
    have h0 : ⟪complexHermiteLp 0 q, (0 : Lp ℂ 2 (gaussianPlanarMeasure 1))⟫_ℂ = 0 :=
      inner_zero_right _
    change ⟪complexHermiteLp 0 q, complexHermiteLp 0 q⟫_ℂ =
      ⟪complexHermiteLp 0 q, (0 : Lp ℂ 2 (gaussianPlanarMeasure 1))⟫_ℂ at h1
    rw [h2, h0] at h1
    exact one_ne_zero h1⟩

end TruePolyanalyticFockSpace

/-- `truePolyanalyticFockSubmodule q` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionTruePolyanalyticFockSubmodule (q : ℕ) :
    (truePolyanalyticFockSubmodule q).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _
    (truePolyanalyticFockSubmodule q)
    (isClosed_truePolyanalyticFockSubmodule q).completeSpace_coe

/-- Orthogonal projection $P_{(q)} : L^2(\mathbb{C}, \mu_1) \to \mathcal{F}^2_{(q)}(\mathbb{C})$. -/
def truePolyanalyticProjection (q : ℕ) :
    Lp ℂ 2 (gaussianPlanarMeasure 1) →L[ℂ] TruePolyanalyticFockSpace q :=
  (truePolyanalyticFockSubmodule q).orthogonalProjectionOnto

/-- Definitional expansion of `PaperLib.Complex.truePolyanalyticProjection`. -/
theorem truePolyanalyticProjection_def (q : ℕ) :
    truePolyanalyticProjection q =
      (truePolyanalyticFockSubmodule q).orthogonalProjectionOnto := by rfl

/-- Adjointness of `truePolyanalyticProjection q` against elements of
`TruePolyanalyticFockSpace q`. -/
theorem inner_truePolyanalyticProjection_right {q : ℕ} (v : TruePolyanalyticFockSpace q)
    (u : Lp ℂ 2 (gaussianPlanarMeasure 1)) :
    ⟪v, truePolyanalyticProjection q u⟫_ℂ = ⟪v.toLp, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v u

/-- `truePolyanalyticProjection q` fixes every vector in `truePolyanalyticFockSubmodule q`. -/
theorem truePolyanalyticProjection_of_mem {q : ℕ} {u : Lp ℂ 2 (gaussianPlanarMeasure 1)}
    (hu : u ∈ truePolyanalyticFockSubmodule q) :
    truePolyanalyticProjection q u = (⟨u, hu⟩ : TruePolyanalyticFockSpace q) :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩

/-- `truePolyanalyticProjection q` fixes `v.toLp` for every `v : TruePolyanalyticFockSpace q`. -/
@[simp] theorem truePolyanalyticProjection_toLp {q : ℕ} (v : TruePolyanalyticFockSpace q) :
    truePolyanalyticProjection q v.toLp = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

/-- The complex Hermite basis vector `complexHermiteLp m q` lifted into
`TruePolyanalyticFockSpace q`. -/
def complexHermiteTruePolyanalytic (q m : ℕ) : TruePolyanalyticFockSpace q :=
  ⟨complexHermiteLp m q, complexHermiteLp_mem_truePolyanalyticFockSubmodule m q⟩

/-- Definitional expansion of `PaperLib.Complex.complexHermiteTruePolyanalytic`. -/
theorem complexHermiteTruePolyanalytic_def (q m : ℕ) :
    complexHermiteTruePolyanalytic q m =
      ⟨complexHermiteLp m q, complexHermiteLp_mem_truePolyanalyticFockSubmodule m q⟩ := by rfl

/-- `toLp` of `complexHermiteTruePolyanalytic q m` is `complexHermiteLp m q`. -/
@[simp, grind =] theorem toLp_complexHermiteTruePolyanalytic (q m : ℕ) :
    (complexHermiteTruePolyanalytic q m).toLp = complexHermiteLp m q := by rfl

/-- Orthonormality of `complexHermiteTruePolyanalytic q` in `TruePolyanalyticFockSpace q`. -/
theorem orthonormal_complexHermiteTruePolyanalytic (q : ℕ) :
    Orthonormal ℂ (complexHermiteTruePolyanalytic q) := by
  refine orthonormal_iff_ite.mpr fun m₁ m₂ ↦ ?_
  rw [← TruePolyanalyticFockSpace.inner_toLp, toLp_complexHermiteTruePolyanalytic,
    toLp_complexHermiteTruePolyanalytic, inner_complexHermiteLp]
  by_cases h : m₁ = m₂ <;> simp [h]

/-- Triviality of the orthogonal complement of the span of `complexHermiteTruePolyanalytic q`. -/
theorem orthogonal_span_complexHermiteTruePolyanalytic_eq_bot (q : ℕ) :
    (Submodule.span ℂ (Set.range (complexHermiteTruePolyanalytic q)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  have hmem : v.toLp ∈ truePolyanalyticFockSubmodule q := v.2
  have horth_lp : ∀ m : ℕ, ⟪complexHermiteLp m q, v.toLp⟫_ℂ = 0 := fun m ↦
    (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨m, rfl⟩)
  have hv_orth : ⟪v.toLp, v.toLp⟫_ℂ = 0 := by
    have hv_in : v.toLp ∈
        (Submodule.span ℂ (Set.range fun m : ℕ ↦ complexHermiteLp m q))ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
      rintro _ ⟨m, rfl⟩
      exact horth_lp m
    rw [← Submodule.orthogonal_closure] at hv_in
    exact (Submodule.mem_orthogonal _ _).mp hv_in v.toLp hmem
  rw [TruePolyanalyticFockSpace.inner_toLp, inner_self_eq_zero] at hv_orth
  exact hv_orth

/-- Orthonormal Hilbert basis of `TruePolyanalyticFockSpace q` formed by the complex Hermite
polynomials `m ↦ complexHermiteTruePolyanalytic q m`. -/
def complexHermiteBasis (q : ℕ) : HilbertBasis ℕ ℂ (TruePolyanalyticFockSpace q) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_complexHermiteTruePolyanalytic q)
    (orthogonal_span_complexHermiteTruePolyanalytic_eq_bot q)

/-- Coercion of `Complex.complexHermiteBasis q` agrees with `complexHermiteTruePolyanalytic q`. -/
@[simp] theorem coe_complexHermiteBasis (q : ℕ) :
    ⇑(complexHermiteBasis q) = complexHermiteTruePolyanalytic q :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Parseval identity for `TruePolyanalyticFockSpace q`:
`HasSum (fun m ↦ ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)`. -/
theorem TruePolyanalyticFockSpace.hasSum_norm_sq_inner {q : ℕ}
    (f : TruePolyanalyticFockSpace q) :
    HasSum (fun m : ℕ ↦ ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [coe_complexHermiteBasis] using (complexHermiteBasis q).hasSum_norm_sq_inner f

/-- Every `f : TruePolyanalyticFockSpace q` equals the `L²`-convergent series of its Hermite
projections `⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteTruePolyanalytic q m`. -/
theorem TruePolyanalyticFockSpace.hasSum_repr {q : ℕ} (f : TruePolyanalyticFockSpace q) :
    HasSum (fun m : ℕ ↦
      ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteTruePolyanalytic q m) f := by
  have hr := (complexHermiteBasis q).hasSum_repr f
  simpa only [coe_complexHermiteBasis, (complexHermiteBasis q).repr_apply_apply] using hr

namespace TruePolyanalyticFockSpace

/-- Pointwise evaluation of `f : TruePolyanalyticFockSpace q` at `z : ℂ` via the convergent
complex Hermite expansion $\sum_{m=0}^\infty \langle \phi_{m, q}, f\rangle\, \phi_{m, q}(z)$. -/
def eval {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) : ℂ :=
  ∑' m : ℕ, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z

/-- Definitional expansion of `TruePolyanalyticFockSpace.eval`. -/
theorem eval_def {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    f.eval z = ∑' m : ℕ, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z := by
  rfl

/-- Summability of `m ↦ ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z‖`
for every `f : TruePolyanalyticFockSpace q` and `z : ℂ`. -/
theorem summable_norm_eval_series {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    Summable (fun m : ℕ ↦
      ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z‖) := by
  have h1 : Summable (fun m : ℕ ↦ ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) :=
    f.hasSum_norm_sq_inner.summable
  have h2 : Summable (fun m : ℕ ↦ ‖fockHermitePoly m q z‖ ^ 2) :=
    summable_norm_sq_fockHermitePoly q z
  have hsum_sq : Summable (fun m : ℕ ↦
      (‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 + ‖fockHermitePoly m q z‖ ^ 2) / 2) :=
    (h1.add h2).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_sq
  rw [norm_mul]
  nlinarith [sq_nonneg (‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ - ‖fockHermitePoly m q z‖)]

/-- Summability of the pointwise series defining `TruePolyanalyticFockSpace.eval`. -/
theorem summable_eval_series {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    Summable (fun m : ℕ ↦ ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z) :=
  (summable_norm_eval_series f z).of_norm

private lemma hasSum_eval_pointwise {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    HasSum (fun m : ℕ ↦ ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z)
      (f.eval z) :=
  (summable_eval_series f z).hasSum

/-- Pointwise evaluation of a basis element `complexHermiteTruePolyanalytic q m₀` recovers
`fockHermitePoly m₀ q z`. -/
@[simp, grind =] theorem eval_complexHermiteTruePolyanalytic (q m₀ : ℕ) (z : ℂ) :
    (complexHermiteTruePolyanalytic q m₀).eval z = fockHermitePoly m₀ q z := by
  rw [eval_def]
  have hterm : ∀ m : ℕ,
      ⟪complexHermiteTruePolyanalytic q m, complexHermiteTruePolyanalytic q m₀⟫_ℂ *
        fockHermitePoly m q z =
      if m = m₀ then fockHermitePoly m₀ q z else 0 := fun m ↦ by
    have horth := orthonormal_iff_ite.mp (orthonormal_complexHermiteTruePolyanalytic q) m m₀
    rw [horth]
    by_cases h : m = m₀
    · subst h; simp
    · simp [h]
  simp_rw [hterm, tsum_ite_eq]

private theorem norm_eval_le_aux (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : TruePolyanalyticFockSpace q) (z : ℂ),
      ‖f.eval z‖ ≤
        Real.sqrt (C * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) * ‖f‖ := by
  obtain ⟨C, hC_pos, hC⟩ := tsum_norm_sq_fockHermitePoly_le q
  refine ⟨C, hC_pos, fun f z ↦ ?_⟩
  have h1 := f.hasSum_norm_sq_inner
  have h2 := summable_norm_sq_fockHermitePoly q z
  have hnorm_le :
      ‖f.eval z‖ ≤ ∑' m : ℕ,
        ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ * ‖fockHermitePoly m q z‖ := by
    calc ‖f.eval z‖
        ≤ ∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z‖ :=
          norm_tsum_le_tsum_norm (summable_norm_eval_series f z)
      _ = ∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ * ‖fockHermitePoly m q z‖ := by
          simp_rw [norm_mul]
  have hcs := real_tsum_mul_le_sqrt_mul_sqrt h1.summable h2 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
  rw [h1.tsum_eq, Real.sqrt_sq (norm_nonneg _)] at hcs
  have hrow : Real.sqrt (∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2) ≤
      Real.sqrt (C * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) :=
    Real.sqrt_le_sqrt (hC z)
  calc ‖f.eval z‖
      ≤ ∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ * ‖fockHermitePoly m q z‖ :=
        hnorm_le
    _ ≤ Real.sqrt (∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2) * ‖f‖ := by
        simpa [mul_comm] using hcs
    _ ≤ Real.sqrt (C * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hrow (norm_nonneg _)

/-- Uniform pointwise estimate on `TruePolyanalyticFockSpace q`:
there exists `C > 0` such that
`‖f.eval z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ ((q : ℝ) / 2) * Real.exp (‖z‖ ^ 2 / 2) * ‖f‖`
for all `f : TruePolyanalyticFockSpace q` and `z : ℂ`. -/
theorem norm_eval_le (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : TruePolyanalyticFockSpace q) (z : ℂ),
      ‖f.eval z‖ ≤
        C * (1 + ‖z‖ ^ 2) ^ ((q : ℝ) / 2) * Real.exp (‖z‖ ^ 2 / 2) * ‖f‖ := by
  obtain ⟨C₀, hC₀, hle⟩ := norm_eval_le_aux q
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun f z ↦ ?_⟩
  have h1z : 0 ≤ 1 + ‖z‖ ^ 2 := by positivity
  have hsq : Real.sqrt (C₀ * (1 + ‖z‖ ^ 2) ^ q * Real.exp (‖z‖ ^ 2)) =
      Real.sqrt C₀ * (1 + ‖z‖ ^ 2) ^ ((q : ℝ) / 2) * Real.exp (‖z‖ ^ 2 / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₀.le,
      Real.sqrt_eq_rpow ((1 + ‖z‖ ^ 2) ^ q), ← Real.rpow_natCast (1 + ‖z‖ ^ 2) q,
      ← Real.rpow_mul h1z, ← Real.exp_half (‖z‖ ^ 2)]
    congr 2
    · congr 1; ring
  simpa only [hsq] using hle f z

/-- On every closed ball `closedBall 0 R`, the Hermite expansion of
`f : TruePolyanalyticFockSpace q` converges uniformly to `f.eval`. -/
theorem tendstoUniformlyOn_eval_closedBall {q : ℕ} (f : TruePolyanalyticFockSpace q) (R : ℝ) :
    TendstoUniformlyOn
      (fun (s : Finset ℕ) (z : ℂ) ↦
        ∑ m ∈ s, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z)
      f.eval atTop (closedBall 0 R) := by
  obtain ⟨C, _, hC⟩ := tsum_norm_sq_fockHermitePoly_le q
  let B : ℝ := Real.sqrt (C * (1 + (max R 0) ^ 2) ^ q * Real.exp ((max R 0) ^ 2))
  let tail : Finset ℕ → ℝ := fun s ↦
    B * Real.sqrt (∑' m : ℕ, if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hrem : Tendsto (fun s : Finset ℕ ↦
        (∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) -
          ∑ m ∈ s, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
      have ht : Tendsto (fun s : Finset ℕ ↦
          ∑ m ∈ s, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) atTop
          (𝓝 (∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2)) :=
        f.hasSum_norm_sq_inner.summable.hasSum
      have hsub := (tendsto_const_nhds (x :=
        ∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2)).sub ht
      simpa only [sub_self] using hsub
    have hsplit : ∀ s : Finset ℕ,
        (∑' m : ℕ, if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) =
        (∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) -
          ∑ m ∈ s, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 := fun s ↦ by
      have hs2 : Summable (fun m : ℕ ↦
          if m ∈ s then ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := s) fun m hm ↦ ite_eq_right hm
      have hs3 : Summable (fun m : ℕ ↦
          if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) :=
        f.hasSum_norm_sq_inner.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun _ ↦ by split_ifs <;> simp
      have hadd := hs2.tsum_add hs3
      have hfeq : (fun m : ℕ ↦
          (if m ∈ s then ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 else 0) +
          (if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2)) =
          fun m : ℕ ↦ ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 := by
        ext m; by_cases hm : m ∈ s <;> simp [hm]
      have hfin : (∑' m : ℕ,
          if m ∈ s then ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 else 0) =
          ∑ m ∈ s, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 := by
        rw [tsum_eq_sum (s := s) fun m hm ↦ ite_eq_right hm]
        exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm
      rw [hfeq, hfin] at hadd; linarith
    simp_rw [tail, hsplit]
    have hsqrt : Tendsto (fun s : Finset ℕ ↦
        Real.sqrt ((∑' m : ℕ, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) -
          ∑ m ∈ s, ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hrem
    simpa using hsqrt.const_mul B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun s hs z hz ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right] at hz
  have hzs : ‖z‖ ≤ max R 0 := hz.trans (le_max_left _ _)
  have hsum_tail :
      f.eval z - ∑ m ∈ s, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z =
      ∑' m : ℕ, if m ∈ s then 0 else
        ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z := by
    have hs2 : Summable (fun m : ℕ ↦
        if m ∈ s then
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z
        else 0) :=
      summable_of_ne_finset_zero (s := s) fun m hm ↦ ite_eq_right hm
    have hs3 : Summable (fun m : ℕ ↦
        if m ∈ s then 0 else
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z) := by
      refine Summable.of_norm ((summable_norm_eval_series f z).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun m ↦ ?_))
      by_cases hm : m ∈ s
      · rw [ite_eq_left hm, norm_zero]; positivity
      · rw [ite_eq_right hm]
    have hadd := hs2.tsum_add hs3
    have hfeq : (fun m : ℕ ↦
        (if m ∈ s then
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z
        else 0) +
        (if m ∈ s then 0 else
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z)) =
        fun m : ℕ ↦ ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z := by
      ext m; by_cases hm : m ∈ s <;> simp [hm]
    have hfin : (∑' m : ℕ,
        if m ∈ s then ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z else 0) =
        ∑ m ∈ s, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z := by
      rw [tsum_eq_sum (s := s) fun m hm ↦ ite_eq_right hm]
      exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm
    rw [hfeq, hfin] at hadd
    rw [eval_def, hadd]; ring
  rw [dist_eq_norm, hsum_tail]
  have h1 : Summable (fun m : ℕ ↦
      (if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖) ^ 2) :=
    f.hasSum_norm_sq_inner.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ by
      by_cases hm : m ∈ s <;> simp [hm]
  have h2 := summable_norm_sq_fockHermitePoly q z
  have hcs := real_tsum_mul_le_sqrt_mul_sqrt h1 h2 (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ norm_nonneg _)
  have hnorm_tail :
      ‖∑' m : ℕ, if m ∈ s then 0 else
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z‖ ≤
      ∑' m : ℕ, (if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖) *
        ‖fockHermitePoly m q z‖ := by
    have hsn : Summable (fun m : ℕ ↦
        ‖if m ∈ s then 0 else
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z‖) := by
      refine (summable_norm_eval_series f z).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      by_cases hm : m ∈ s
      · rw [ite_eq_left hm, norm_zero]; positivity
      · rw [ite_eq_right hm]
    refine (norm_tsum_le_tsum_norm hsn).trans_eq (tsum_congr fun m ↦ ?_)
    by_cases hm : m ∈ s <;> simp [hm]
  have hB : Real.sqrt (∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2) ≤ B := by
    refine Real.sqrt_le_sqrt ((hC z).trans ?_)
    have hsq : ‖z‖ ^ 2 ≤ (max R 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzs 2
    gcongr
  have hsq_if : (fun m : ℕ ↦
      (if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖) ^ 2) =
      fun m : ℕ ↦ if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2 := by
    ext m; by_cases hm : m ∈ s <;> simp [hm]
  have htail_lt : tail s < ε := by
    have := hN s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))] at this
    exact this
  calc ‖∑' m : ℕ, if m ∈ s then 0 else
          ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z‖
      ≤ ∑' m : ℕ, (if m ∈ s then 0 else ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖) *
          ‖fockHermitePoly m q z‖ := hnorm_tail
    _ ≤ Real.sqrt (∑' m : ℕ, (if m ∈ s then 0 else
            ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖) ^ 2) *
          Real.sqrt (∑' m : ℕ, ‖fockHermitePoly m q z‖ ^ 2) := hcs
    _ ≤ B * Real.sqrt (∑' m : ℕ, if m ∈ s then 0 else
            ‖⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ‖ ^ 2) := by
        rw [hsq_if, mul_comm]; exact mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)
    _ = tail s := rfl
    _ < ε := htail_lt

/-- Every `f : TruePolyanalyticFockSpace q` has a continuous pointwise evaluation `f.eval`. -/
@[fun_prop] theorem continuous_eval {q : ℕ} (f : TruePolyanalyticFockSpace q) :
    Continuous f.eval := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  have hunif := tendstoUniformlyOn_eval_closedBall f (‖z₀‖ + 1)
  have hcont_on : ContinuousOn f.eval (closedBall 0 (‖z₀‖ + 1)) :=
    hunif.continuousOn (Filter.Eventually.of_forall fun s ↦
      (continuous_finsetSum s fun m _ ↦
        continuous_const.mul (continuous_fockHermitePoly m q)).continuousOn).frequently
  exact hcont_on.continuousAt (closedBall_mem_nhds_of_mem (by
    rw [mem_ball, dist_zero_right]; linarith))

/-- Almost-everywhere agreement between `f.toLp` and `f.eval` with respect to
`gaussianPlanarMeasure 1`. -/
theorem toLp_ae_eq_eval {q : ℕ} (f : TruePolyanalyticFockSpace q) :
    (f.toLp : ℂ → ℂ) =ᵐ[gaussianPlanarMeasure 1] f.eval := by
  let L : TruePolyanalyticFockSpace q →L[ℂ] Lp ℂ 2 (gaussianPlanarMeasure 1) :=
    (truePolyanalyticFockSubmodule q).subtypeL
  have hhas : HasSum (fun m : ℕ ↦
      ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteLp m q) f.toLp := by
    have hm := f.hasSum_repr.mapL L
    have heq : (fun m : ℕ ↦
        L (⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteTruePolyanalytic q m)) =
        fun m : ℕ ↦ ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteLp m q := by
      ext1 m; rfl
    rw [heq] at hm
    exact hm
  have hrepr : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N,
        ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteLp m q) atTop (𝓝 f.toLp) :=
    hhas.tendsto_sum_nat
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hrepr).exists_seq_tendsto_ae
  have hfin_ae : ∀ N : ℕ,
      ((∑ m ∈ Finset.range N,
        ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteLp m q :
          Lp ℂ 2 (gaussianPlanarMeasure 1)) : ℂ → ℂ) =ᵐ[gaussianPlanarMeasure 1]
      fun z : ℂ ↦ ∑ m ∈ Finset.range N,
        ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 _
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      have hadd := Lp.coeFn_add
        (∑ m ∈ Finset.range N, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ • complexHermiteLp m q)
        (⟪complexHermiteTruePolyanalytic q N, f⟫_ℂ • complexHermiteLp N q)
      have hsmul := Lp.coeFn_smul ⟪complexHermiteTruePolyanalytic q N, f⟫_ℂ (complexHermiteLp N q)
      filter_upwards [hadd, hsmul, ih, complexHermiteLp_coeFn_ae_eq N q] with z hz1 hz2 hz3 hz4
      rw [hz1, Pi.add_apply, hz2, Pi.smul_apply, smul_eq_mul, hz3, hz4]
  filter_upwards [hns_lim, ae_all_iff.2 hfin_ae] with z hz hzu
  have hpt : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N, ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z)
      atTop (𝓝 (f.eval z)) :=
    (hasSum_eval_pointwise f z).tendsto_sum_nat
  have hsub : Tendsto (fun k : ℕ ↦
      ∑ m ∈ Finset.range (ns k),
        ⟪complexHermiteTruePolyanalytic q m, f⟫_ℂ * fockHermitePoly m q z)
      atTop (𝓝 (f.eval z)) :=
    hpt.comp hns.tendsto_atTop
  exact tendsto_nhds_unique (hz.congr fun k ↦ hzu (ns k)) hsub

/-- Linearity of `TruePolyanalyticFockSpace.eval`: zero evaluates to `0`. -/
@[simp] theorem eval_zero (q : ℕ) (z : ℂ) : (0 : TruePolyanalyticFockSpace q).eval z = 0 := by
  simp [eval_def]

/-- Linearity of `TruePolyanalyticFockSpace.eval`: negation commutes with evaluation. -/
@[simp] theorem eval_neg {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    (-f).eval z = -f.eval z := by
  simp only [eval_def, inner_neg_right, neg_mul, tsum_neg]

/-- Linearity of `TruePolyanalyticFockSpace.eval`: addition commutes with evaluation. -/
@[simp] theorem eval_add {q : ℕ} (f g : TruePolyanalyticFockSpace q) (z : ℂ) :
    (f + g).eval z = f.eval z + g.eval z := by
  simp only [eval_def, inner_add_right, add_mul]
  exact (summable_eval_series f z).tsum_add (summable_eval_series g z)

/-- Linearity of `TruePolyanalyticFockSpace.eval`: subtraction commutes with evaluation. -/
@[simp] theorem eval_sub {q : ℕ} (f g : TruePolyanalyticFockSpace q) (z : ℂ) :
    (f - g).eval z = f.eval z - g.eval z := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

/-- Linearity of `TruePolyanalyticFockSpace.eval`: scalar multiplication commutes with
evaluation. -/
@[simp] theorem eval_smul {q : ℕ} (c : ℂ) (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    (c • f).eval z = c * f.eval z := by
  simp only [eval_def, inner_smul_right, mul_assoc, tsum_mul_left]

/-- Injectivity of `TruePolyanalyticFockSpace.eval`: if `f.eval = g.eval`, then `f = g`. -/
@[ext] theorem ext_eval {q : ℕ} {f g : TruePolyanalyticFockSpace q}
    (h : ∀ z : ℂ, f.eval z = g.eval z) : f = g := by
  apply toLp_injective
  apply Lp.ext
  filter_upwards [f.toLp_ae_eq_eval, g.toLp_ae_eq_eval] with z hf hg
  rw [hf, hg, h z]

/-- Canonical `FunLike` instance on `TruePolyanalyticFockSpace q` given by `eval`. -/
instance instFunLike (q : ℕ) : FunLike (TruePolyanalyticFockSpace q) ℂ ℂ where
  coe f := f.eval
  coe_injective _ _ hfg := ext_eval (congrFun hfg)

/-- Coercion of `f : TruePolyanalyticFockSpace q` equals `f.eval`. -/
@[simp, grind =] theorem coe_eq_eval {q : ℕ} (f : TruePolyanalyticFockSpace q) (z : ℂ) :
    f z = f.eval z := rfl

end TruePolyanalyticFockSpace

/-- Level `q = 0` identification: `truePolyanalyticFockSubmodule 0 = bargmannFockSubmodule 1`. -/
theorem truePolyanalyticFockSubmodule_zero_eq_bargmannFockSubmodule :
    truePolyanalyticFockSubmodule 0 = bargmannFockSubmodule 1 := by
  have hfock : ∀ m : ℕ, complexHermiteLp m 0 = BargmannFockSpace.toLp 1 (fockMonomial 1 m) := by
    intro m
    apply Lp.ext
    filter_upwards [complexHermiteLp_coeFn_ae_eq m 0,
      (fockMonomial 1 m).coeFn_ae_eq] with z hz1 hz2
    rw [hz1, hz2, fockHermitePoly_zero_right_eq_fockMonomial]
  have hle : truePolyanalyticFockSubmodule 0 ≤ bargmannFockSubmodule 1 := by
    rw [truePolyanalyticFockSubmodule_def]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_bargmannFockSubmodule zero_lt_one)
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    change complexHermiteLp m 0 ∈ (bargmannFockSubmodule 1 : Set _)
    rw [hfock m]
    exact (fockMonomial 1 m).2
  refine le_antisymm hle ?_
  intro u hu
  let f : BargmannFockSpace 1 := ⟨u, hu⟩
  have hf_repr : HasSum (fun m : ℕ ↦ ⟪fockMonomial 1 m, f⟫_ℂ • fockMonomial 1 m) f := by
    have hr := (fockMonomialBasis 1).hasSum_repr f
    simpa only [coe_fockMonomialBasis, (fockMonomialBasis 1).repr_apply_apply] using hr
  let L : BargmannFockSpace 1 →L[ℂ] Lp ℂ 2 (gaussianPlanarMeasure 1) :=
    (bargmannFockSubmodule 1).subtypeL
  have hhas : HasSum (fun m : ℕ ↦ ⟪fockMonomial 1 m, f⟫_ℂ • complexHermiteLp m 0) u := by
    have hm := hf_repr.mapL L
    have heq : (fun m : ℕ ↦ L (⟪fockMonomial 1 m, f⟫_ℂ • fockMonomial 1 m)) =
        fun m : ℕ ↦ ⟪fockMonomial 1 m, f⟫_ℂ • complexHermiteLp m 0 := by
      ext1 m
      change ⟪fockMonomial 1 m, f⟫_ℂ • BargmannFockSpace.toLp 1 (fockMonomial 1 m) = _
      rw [hfock m]
    rw [heq] at hm
    exact hm
  have hf_lp : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N, ⟪fockMonomial 1 m, f⟫_ℂ • complexHermiteLp m 0) atTop (𝓝 u) :=
    hhas.tendsto_sum_nat
  refine (isClosed_truePolyanalyticFockSubmodule 0).mem_of_tendsto hf_lp
    (Eventually.of_forall fun N ↦ ?_)
  refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
  exact complexHermiteLp_mem_truePolyanalyticFockSubmodule m 0

/-- Linear isometric equivalence between `TruePolyanalyticFockSpace 0` and `BargmannFockSpace 1`. -/
def truePolyanalyticZeroEquivBargmannFock :
    TruePolyanalyticFockSpace 0 ≃ₗᵢ[ℂ] BargmannFockSpace 1 where
  toFun v := ⟨v.1, by
    rw [← truePolyanalyticFockSubmodule_zero_eq_bargmannFockSubmodule]
    exact v.2⟩
  invFun f := ⟨f.1, by
    rw [truePolyanalyticFockSubmodule_zero_eq_bargmannFockSubmodule]
    exact f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `truePolyanalyticZeroEquivBargmannFock` preserves pointwise evaluation on `ℂ`. -/
@[simp, grind =] theorem truePolyanalyticZeroEquivBargmannFock_apply
    (v : TruePolyanalyticFockSpace 0) (z : ℂ) :
    truePolyanalyticZeroEquivBargmannFock v z = v z := by
  have hae : ((truePolyanalyticZeroEquivBargmannFock v : BargmannFockSpace 1) : ℂ → ℂ)
      =ᵐ[gaussianPlanarMeasure 1] v.eval :=
    (BargmannFockSpace.coeFn_ae_eq _).symm.trans v.toLp_ae_eq_eval
  exact congrFun (Measure.eq_of_ae_eq hae
    (truePolyanalyticZeroEquivBargmannFock v).continuous v.continuous_eval) z

/-- Inverse of `truePolyanalyticZeroEquivBargmannFock` preserves pointwise evaluation on `ℂ`. -/
@[simp, grind =] theorem truePolyanalyticZeroEquivBargmannFock_symm_apply
    (f : BargmannFockSpace 1) (z : ℂ) :
    (truePolyanalyticZeroEquivBargmannFock.symm f).eval z = f z := by
  have heq := (truePolyanalyticZeroEquivBargmannFock_apply
    (truePolyanalyticZeroEquivBargmannFock.symm f) z).symm
  rwa [LinearIsometryEquiv.apply_symm_apply] at heq

/-! ### 2. Multivariate True Polyanalytic Fock Space -/

/-- The `L²(Fin d → ℂ, gaussianPiMeasure 1 d)` class of the multivariate complex Hermite
polynomial `multiHermitePoly n q`. -/
def multiHermiteLp {d : ℕ} (n q : Fin d → ℕ) : Lp ℂ 2 (gaussianPiMeasure 1 d) :=
  (memLp_multiHermitePoly_gaussianPiMeasure n q).toLp (multiHermitePoly n q)

/-- Definitional expansion of `PaperLib.Complex.multiHermiteLp`. -/
theorem multiHermiteLp_def {d : ℕ} (n q : Fin d → ℕ) :
    multiHermiteLp n q =
      (memLp_multiHermitePoly_gaussianPiMeasure n q).toLp (multiHermitePoly n q) := by rfl

/-- Almost-everywhere equality between `multiHermiteLp n q` and `multiHermitePoly n q`. -/
theorem multiHermiteLp_coeFn_ae_eq {d : ℕ} (n q : Fin d → ℕ) :
    (multiHermiteLp n q : (Fin d → ℂ) → ℂ) =ᵐ[gaussianPiMeasure 1 d] multiHermitePoly n q :=
  (memLp_multiHermitePoly_gaussianPiMeasure n q).coeFn_toLp

/-- Inner product of two `multiHermiteLp` vectors in `L²(Fin d → ℂ, gaussianPiMeasure 1 d)`. -/
theorem inner_multiHermiteLp {d : ℕ} (n₁ q₁ n₂ q₂ : Fin d → ℕ) :
    ⟪multiHermiteLp n₁ q₁, multiHermiteLp n₂ q₂⟫_ℂ =
      if n₁ = n₂ ∧ q₁ = q₂ then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun z : Fin d → ℂ ↦ ⟪(multiHermiteLp n₁ q₁ : (Fin d → ℂ) → ℂ) z,
      (multiHermiteLp n₂ q₂ : (Fin d → ℂ) → ℂ) z⟫_ℂ) =ᵐ[gaussianPiMeasure 1 d]
      fun z : Fin d → ℂ ↦ star (multiHermitePoly n₁ q₁ z) * multiHermitePoly n₂ q₂ z := by
    filter_upwards [multiHermiteLp_coeFn_ae_eq n₁ q₁,
      multiHermiteLp_coeFn_ae_eq n₂ q₂] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    rfl
  rw [integral_congr_ae hae, integral_conj_multiHermitePoly_mul_gaussianPiMeasure]

/-- Orthonormality of `n ↦ multiHermiteLp n q` for fixed polyanalytic multi-level
`q : Fin d → ℕ`. -/
theorem orthonormal_multiHermiteLp {d : ℕ} (q : Fin d → ℕ) :
    Orthonormal ℂ (fun n : Fin d → ℕ ↦ multiHermiteLp n q) := by
  refine orthonormal_iff_ite.mpr fun n₁ n₂ ↦ ?_
  rw [inner_multiHermiteLp]
  by_cases h : n₁ = n₂ <;> simp [h]

/-- The closed `L²(ℂ^d, μ_{1, d})` subspace of multivariate true polyanalytic functions of
multi-level `q : Fin d → ℕ`. -/
def multiTruePolyanalyticFockSubmodule {d : ℕ} (q : Fin d → ℕ) :
    Submodule ℂ (Lp ℂ 2 (gaussianPiMeasure 1 d)) :=
  (Submodule.span ℂ (Set.range fun n : Fin d → ℕ ↦ multiHermiteLp n q)).topologicalClosure

/-- Definitional expansion of `PaperLib.Complex.multiTruePolyanalyticFockSubmodule`. -/
theorem multiTruePolyanalyticFockSubmodule_def {d : ℕ} (q : Fin d → ℕ) :
    multiTruePolyanalyticFockSubmodule q =
      (Submodule.span ℂ
        (Set.range fun n : Fin d → ℕ ↦ multiHermiteLp n q)).topologicalClosure := by rfl

/-- `multiTruePolyanalyticFockSubmodule q` is closed in `Lp ℂ 2 (gaussianPiMeasure 1 d)`. -/
theorem isClosed_multiTruePolyanalyticFockSubmodule {d : ℕ} (q : Fin d → ℕ) :
    IsClosed (multiTruePolyanalyticFockSubmodule q : Set (Lp ℂ 2 (gaussianPiMeasure 1 d))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every `multiHermiteLp n q` lies in `multiTruePolyanalyticFockSubmodule q`. -/
theorem multiHermiteLp_mem_multiTruePolyanalyticFockSubmodule {d : ℕ} (n q : Fin d → ℕ) :
    multiHermiteLp n q ∈ multiTruePolyanalyticFockSubmodule q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Multivariate true polyanalytic Bargmann–Fock space $\mathcal{F}^2_{(q)}(\mathbb{C}^d)$ of
multi-level `q : Fin d → ℕ`. -/
@[expose] def MultiTruePolyanalyticFockSpace {d : ℕ} (q : Fin d → ℕ) : Type :=
  ↥(multiTruePolyanalyticFockSubmodule q)

namespace MultiTruePolyanalyticFockSpace

/-- Normed additive commutative group structure on `MultiTruePolyanalyticFockSpace q`. -/
instance instNormedAddCommGroup {d : ℕ} (q : Fin d → ℕ) :
    NormedAddCommGroup (MultiTruePolyanalyticFockSpace q) :=
  inferInstanceAs (NormedAddCommGroup ↥(multiTruePolyanalyticFockSubmodule q))

/-- Complex inner product space structure on `MultiTruePolyanalyticFockSpace q`. -/
instance instInnerProductSpace {d : ℕ} (q : Fin d → ℕ) :
    InnerProductSpace ℂ (MultiTruePolyanalyticFockSpace q) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(multiTruePolyanalyticFockSubmodule q))

/-- Completeness of `MultiTruePolyanalyticFockSpace q` as a complex Hilbert space. -/
instance instCompleteSpace {d : ℕ} (q : Fin d → ℕ) :
    CompleteSpace (MultiTruePolyanalyticFockSpace q) :=
  (isClosed_multiTruePolyanalyticFockSubmodule q).completeSpace_coe

/-- Canonical inclusion of `MultiTruePolyanalyticFockSpace q` into
`Lp ℂ 2 (gaussianPiMeasure 1 d)`. -/
def toLp {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q) :
    Lp ℂ 2 (gaussianPiMeasure 1 d) :=
  f.1

/-- Injectivity of `MultiTruePolyanalyticFockSpace.toLp`. -/
theorem toLp_injective {d : ℕ} {q : Fin d → ℕ} : Function.Injective (toLp (q := q)) :=
  fun _ _ h ↦ Subtype.ext h

/-- `toLp` preserves `0`. -/
@[simp] theorem toLp_zero {d : ℕ} (q : Fin d → ℕ) :
    (0 : MultiTruePolyanalyticFockSpace q).toLp = 0 := by rfl

/-- `toLp` preserves negation. -/
@[simp] theorem toLp_neg {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q) :
    (-f).toLp = -f.toLp := by rfl

/-- `toLp` preserves norm. -/
@[simp] theorem norm_toLp {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q) :
    ‖f.toLp‖ = ‖f‖ := by rfl

/-- `toLp` preserves addition. -/
@[simp] theorem toLp_add {d : ℕ} {q : Fin d → ℕ} (f g : MultiTruePolyanalyticFockSpace q) :
    (f + g).toLp = f.toLp + g.toLp := by rfl

/-- `toLp` preserves subtraction. -/
@[simp] theorem toLp_sub {d : ℕ} {q : Fin d → ℕ} (f g : MultiTruePolyanalyticFockSpace q) :
    (f - g).toLp = f.toLp - g.toLp := by rfl

/-- `toLp` preserves scalar multiplication. -/
@[simp] theorem toLp_smul {d : ℕ} {q : Fin d → ℕ} (c : ℂ) (f : MultiTruePolyanalyticFockSpace q) :
    (c • f).toLp = c • f.toLp := by rfl

/-- `toLp` preserves inner products. -/
@[simp] theorem inner_toLp {d : ℕ} {q : Fin d → ℕ} (f g : MultiTruePolyanalyticFockSpace q) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

/-- `MultiTruePolyanalyticFockSpace q` is nontrivial (witnessed by `multiHermiteLp 0 q`). -/
instance instNontrivial {d : ℕ} (q : Fin d → ℕ) :
    Nontrivial (MultiTruePolyanalyticFockSpace q) :=
  ⟨⟨multiHermiteLp 0 q, multiHermiteLp_mem_multiTruePolyanalyticFockSubmodule 0 q⟩, 0, fun h ↦ by
    have h1 := congrArg (fun x : MultiTruePolyanalyticFockSpace q ↦
      ⟪multiHermiteLp 0 q, x.toLp⟫_ℂ) h
    have h2 : ⟪multiHermiteLp 0 q, multiHermiteLp 0 q⟫_ℂ = 1 := by
      rw [inner_multiHermiteLp]; simp
    have h0 : ⟪multiHermiteLp 0 q, (0 : Lp ℂ 2 (gaussianPiMeasure 1 d))⟫_ℂ = 0 :=
      inner_zero_right _
    change ⟪multiHermiteLp 0 q, multiHermiteLp 0 q⟫_ℂ =
      ⟪multiHermiteLp 0 q, (0 : Lp ℂ 2 (gaussianPiMeasure 1 d))⟫_ℂ at h1
    rw [h2, h0] at h1
    exact one_ne_zero h1⟩

end MultiTruePolyanalyticFockSpace

/-- `multiTruePolyanalyticFockSubmodule q` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionMultiTruePolyanalyticFockSubmodule {d : ℕ} (q : Fin d → ℕ) :
    (multiTruePolyanalyticFockSubmodule q).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ _ _ _ _
    (multiTruePolyanalyticFockSubmodule q)
    (isClosed_multiTruePolyanalyticFockSubmodule q).completeSpace_coe

/-- Orthogonal projection
$P_{(q)} : L^2(\mathbb{C}^d, \mu_{1, d}) \to \mathcal{F}^2_{(q)}(\mathbb{C}^d)$. -/
def multiTruePolyanalyticProjection {d : ℕ} (q : Fin d → ℕ) :
    Lp ℂ 2 (gaussianPiMeasure 1 d) →L[ℂ] MultiTruePolyanalyticFockSpace q :=
  (multiTruePolyanalyticFockSubmodule q).orthogonalProjectionOnto

/-- Definitional expansion of `PaperLib.Complex.multiTruePolyanalyticProjection`. -/
theorem multiTruePolyanalyticProjection_def {d : ℕ} (q : Fin d → ℕ) :
    multiTruePolyanalyticProjection q =
      (multiTruePolyanalyticFockSubmodule q).orthogonalProjectionOnto := by rfl

/-- Adjointness of `multiTruePolyanalyticProjection q`. -/
theorem inner_multiTruePolyanalyticProjection_right {d : ℕ} {q : Fin d → ℕ}
    (v : MultiTruePolyanalyticFockSpace q) (u : Lp ℂ 2 (gaussianPiMeasure 1 d)) :
    ⟪v, multiTruePolyanalyticProjection q u⟫_ℂ = ⟪v.toLp, u⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v u

/-- `multiTruePolyanalyticProjection q` fixes every vector in
`multiTruePolyanalyticFockSubmodule q`. -/
theorem multiTruePolyanalyticProjection_of_mem {d : ℕ} {q : Fin d → ℕ}
    {u : Lp ℂ 2 (gaussianPiMeasure 1 d)} (hu : u ∈ multiTruePolyanalyticFockSubmodule q) :
    multiTruePolyanalyticProjection q u = (⟨u, hu⟩ : MultiTruePolyanalyticFockSpace q) :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩

/-- `multiTruePolyanalyticProjection q` fixes `v.toLp`. -/
@[simp] theorem multiTruePolyanalyticProjection_toLp {d : ℕ} {q : Fin d → ℕ}
    (v : MultiTruePolyanalyticFockSpace q) :
    multiTruePolyanalyticProjection q v.toLp = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

/-- The multivariate complex Hermite basis vector `multiHermiteLp n q` lifted into
`MultiTruePolyanalyticFockSpace q`. -/
def multiHermiteTruePolyanalytic {d : ℕ} (q n : Fin d → ℕ) :
    MultiTruePolyanalyticFockSpace q :=
  ⟨multiHermiteLp n q, multiHermiteLp_mem_multiTruePolyanalyticFockSubmodule n q⟩

/-- Definitional expansion of `PaperLib.Complex.multiHermiteTruePolyanalytic`. -/
theorem multiHermiteTruePolyanalytic_def {d : ℕ} (q n : Fin d → ℕ) :
    multiHermiteTruePolyanalytic q n =
      ⟨multiHermiteLp n q, multiHermiteLp_mem_multiTruePolyanalyticFockSubmodule n q⟩ := by rfl

/-- `toLp` of `multiHermiteTruePolyanalytic q n` is `multiHermiteLp n q`. -/
@[simp, grind =] theorem toLp_multiHermiteTruePolyanalytic {d : ℕ} (q n : Fin d → ℕ) :
    (multiHermiteTruePolyanalytic q n).toLp = multiHermiteLp n q := by rfl

/-- Orthonormality of `multiHermiteTruePolyanalytic q` in `MultiTruePolyanalyticFockSpace q`. -/
theorem orthonormal_multiHermiteTruePolyanalytic {d : ℕ} (q : Fin d → ℕ) :
    Orthonormal ℂ (multiHermiteTruePolyanalytic q) := by
  refine orthonormal_iff_ite.mpr fun n₁ n₂ ↦ ?_
  rw [← MultiTruePolyanalyticFockSpace.inner_toLp, toLp_multiHermiteTruePolyanalytic,
    toLp_multiHermiteTruePolyanalytic, inner_multiHermiteLp]
  by_cases h : n₁ = n₂ <;> simp [h]

/-- Triviality of the orthogonal complement of the span of `multiHermiteTruePolyanalytic q`. -/
theorem orthogonal_span_multiHermiteTruePolyanalytic_eq_bot {d : ℕ} (q : Fin d → ℕ) :
    (Submodule.span ℂ (Set.range (multiHermiteTruePolyanalytic q)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  have hmem : v.toLp ∈ multiTruePolyanalyticFockSubmodule q := v.2
  have horth_lp : ∀ n : Fin d → ℕ, ⟪multiHermiteLp n q, v.toLp⟫_ℂ = 0 := fun n ↦
    (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨n, rfl⟩)
  have hv_orth : ⟪v.toLp, v.toLp⟫_ℂ = 0 := by
    have hv_in : v.toLp ∈
        (Submodule.span ℂ (Set.range fun n : Fin d → ℕ ↦ multiHermiteLp n q))ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
      rintro _ ⟨n, rfl⟩
      exact horth_lp n
    rw [← Submodule.orthogonal_closure] at hv_in
    exact (Submodule.mem_orthogonal _ _).mp hv_in v.toLp hmem
  rw [MultiTruePolyanalyticFockSpace.inner_toLp, inner_self_eq_zero] at hv_orth
  exact hv_orth

/-- Orthonormal Hilbert basis of `MultiTruePolyanalyticFockSpace q` formed by the multivariate
complex Hermite polynomials `n ↦ multiHermiteTruePolyanalytic q n`. -/
def multiHermiteBasis {d : ℕ} (q : Fin d → ℕ) :
    HilbertBasis (Fin d → ℕ) ℂ (MultiTruePolyanalyticFockSpace q) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_multiHermiteTruePolyanalytic q)
    (orthogonal_span_multiHermiteTruePolyanalytic_eq_bot q)

/-- Coercion of `Complex.multiHermiteBasis q` agrees with `multiHermiteTruePolyanalytic q`. -/
@[simp] theorem coe_multiHermiteBasis {d : ℕ} (q : Fin d → ℕ) :
    ⇑(multiHermiteBasis q) = multiHermiteTruePolyanalytic q :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Parseval identity for `MultiTruePolyanalyticFockSpace q`. -/
theorem MultiTruePolyanalyticFockSpace.hasSum_norm_sq_inner {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) :
    HasSum (fun n : Fin d → ℕ ↦ ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [coe_multiHermiteBasis] using (multiHermiteBasis q).hasSum_norm_sq_inner f

/-- Every `f : MultiTruePolyanalyticFockSpace q` equals the `L²`-convergent series of its
multivariate Hermite projections. -/
theorem MultiTruePolyanalyticFockSpace.hasSum_repr {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) :
    HasSum (fun n : Fin d → ℕ ↦
      ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteTruePolyanalytic q n) f := by
  have hr := (multiHermiteBasis q).hasSum_repr f
  simpa only [coe_multiHermiteBasis, (multiHermiteBasis q).repr_apply_apply] using hr

private lemma hasSum_prod_norm_sq_multiHermitePoly {d : ℕ} (q : Fin d → ℕ) (z : Fin d → ℂ) :
    HasSum (fun n : Fin d → ℕ ↦ ‖multiHermitePoly n q z‖ ^ 2)
      (∏ i : Fin d, ∑' m : ℕ, ‖fockHermitePoly m (q i) (z i)‖ ^ 2) := by
  have heq : (fun n : Fin d → ℕ ↦ ‖multiHermitePoly n q z‖ ^ 2) =
      fun n : Fin d → ℕ ↦ ∏ i : Fin d, ‖fockHermitePoly (n i) (q i) (z i)‖ ^ 2 := by
    ext n; simp [multiHermitePoly_apply, norm_prod, Finset.prod_pow]
  rw [heq]
  exact TauCeti.hasSum_prod_of_summable_norm (ι := Fin d) (β := ℕ) (R := ℝ)
    (f := fun i m ↦ ‖fockHermitePoly m (q i) (z i)‖ ^ 2)
    (s := fun i ↦ ∑' m : ℕ, ‖fockHermitePoly m (q i) (z i)‖ ^ 2)
    (fun i ↦ (summable_norm_sq_fockHermitePoly (q i) (z i)).hasSum)
    (fun i ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using
      summable_norm_sq_fockHermitePoly (q i) (z i))

/-- Summability of the multivariate row series `n ↦ ‖multiHermitePoly n q z‖ ^ 2`. -/
theorem summable_norm_sq_multiHermitePoly {d : ℕ} (q : Fin d → ℕ) (z : Fin d → ℂ) :
    Summable (fun n : Fin d → ℕ ↦ ‖multiHermitePoly n q z‖ ^ 2) :=
  (hasSum_prod_norm_sq_multiHermitePoly q z).summable

/-- Uniform Gaussian-polynomial row-sum bound for `multiHermitePoly`:
for every `q : Fin d → ℕ`, there exists `C > 0` such that
`∑' n, ‖multiHermitePoly n q z‖ ^ 2 ≤ C * ∏ i, (1 + ‖z i‖ ^ 2) ^ (q i) * exp (‖z i‖ ^ 2)`. -/
theorem tsum_norm_sq_multiHermitePoly_le {d : ℕ} (q : Fin d → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin d → ℂ,
      ∑' n : Fin d → ℕ, ‖multiHermitePoly n q z‖ ^ 2 ≤
        C * ∏ i : Fin d, (1 + ‖z i‖ ^ 2) ^ (q i) * Real.exp (‖z i‖ ^ 2) := by
  choose C hC_pos hC using fun i : Fin d ↦ tsum_norm_sq_fockHermitePoly_le (q i)
  refine ⟨∏ i : Fin d, C i, Finset.prod_pos fun i _ ↦ hC_pos i, fun z ↦ ?_⟩
  rw [(hasSum_prod_norm_sq_multiHermitePoly q z).tsum_eq]
  have hprod : (∏ i : Fin d, ∑' m : ℕ, ‖fockHermitePoly m (q i) (z i)‖ ^ 2) ≤
      ∏ i : Fin d, C i * (1 + ‖z i‖ ^ 2) ^ (q i) * Real.exp (‖z i‖ ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun i _ ↦ hC i (z i))
  refine hprod.trans_eq ?_
  simp_rw [mul_assoc, Finset.prod_mul_distrib]

namespace MultiTruePolyanalyticFockSpace

/-- Pointwise evaluation of `f : MultiTruePolyanalyticFockSpace q` at `z : Fin d → ℂ` via the
convergent multivariate complex Hermite expansion. -/
def eval {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q) (z : Fin d → ℂ) : ℂ :=
  ∑' n : Fin d → ℕ, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z

/-- Definitional expansion of `MultiTruePolyanalyticFockSpace.eval`. -/
theorem eval_def {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q)
    (z : Fin d → ℂ) :
    f.eval z =
      ∑' n : Fin d → ℕ, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z := by rfl

/-- Summability of `n ↦ ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z‖`. -/
theorem summable_norm_eval_series {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) (z : Fin d → ℂ) :
    Summable (fun n : Fin d → ℕ ↦
      ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z‖) := by
  have h1 : Summable (fun n : Fin d → ℕ ↦ ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) :=
    f.hasSum_norm_sq_inner.summable
  have h2 := summable_norm_sq_multiHermitePoly q z
  have hsum_sq := (h1.add h2).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_sq
  rw [norm_mul]
  nlinarith [sq_nonneg (‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ - ‖multiHermitePoly n q z‖)]

/-- Summability of the series defining `MultiTruePolyanalyticFockSpace.eval`. -/
theorem summable_eval_series {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) (z : Fin d → ℂ) :
    Summable (fun n : Fin d → ℕ ↦
      ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z) :=
  (summable_norm_eval_series f z).of_norm

private lemma hasSum_eval_pointwise {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) (z : Fin d → ℂ) :
    HasSum (fun n : Fin d → ℕ ↦
        ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z)
      (f.eval z) :=
  (summable_eval_series f z).hasSum

/-- Pointwise evaluation of a basis element `multiHermiteTruePolyanalytic q n₀` recovers
`multiHermitePoly n₀ q z`. -/
@[simp, grind =] theorem eval_multiHermiteTruePolyanalytic {d : ℕ} (q n₀ : Fin d → ℕ)
    (z : Fin d → ℂ) :
    (multiHermiteTruePolyanalytic q n₀).eval z = multiHermitePoly n₀ q z := by
  rw [eval_def]
  have hterm : ∀ n : Fin d → ℕ,
      ⟪multiHermiteTruePolyanalytic q n, multiHermiteTruePolyanalytic q n₀⟫_ℂ *
        multiHermitePoly n q z =
      if n = n₀ then multiHermitePoly n₀ q z else 0 := fun n ↦ by
    have horth := orthonormal_iff_ite.mp (orthonormal_multiHermiteTruePolyanalytic q) n n₀
    rw [horth]
    by_cases h : n = n₀
    · subst h; simp
    · simp [h]
  simp_rw [hterm, tsum_ite_eq]

/-- Uniform pointwise estimate on `MultiTruePolyanalyticFockSpace q`:
there exists `C > 0` such that
`‖f.eval z‖ ≤ C * (∏ i, (1 + ‖z i‖ ^ 2) ^ ((q i : ℝ) / 2) * Real.exp (‖z i‖ ^ 2 / 2)) * ‖f‖`
for all `f` and `z`. -/
theorem norm_eval_le {d : ℕ} (q : Fin d → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : MultiTruePolyanalyticFockSpace q) (z : Fin d → ℂ),
      ‖f.eval z‖ ≤
        C * (∏ i : Fin d, (1 + ‖z i‖ ^ 2) ^ ((q i : ℝ) / 2) *
          Real.exp (‖z i‖ ^ 2 / 2)) * ‖f‖ := by
  obtain ⟨C₀, hC₀, hC⟩ := tsum_norm_sq_multiHermitePoly_le q
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun f z ↦ ?_⟩
  have h1 := f.hasSum_norm_sq_inner
  have h2 := summable_norm_sq_multiHermitePoly q z
  have hnorm_le :
      ‖f.eval z‖ ≤ ∑' n : Fin d → ℕ,
        ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ * ‖multiHermitePoly n q z‖ := by
    calc ‖f.eval z‖
        ≤ ∑' n : Fin d → ℕ,
            ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z‖ :=
          norm_tsum_le_tsum_norm (summable_norm_eval_series f z)
      _ = ∑' n : Fin d → ℕ,
            ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ * ‖multiHermitePoly n q z‖ := by
          simp_rw [norm_mul]
  have hcs := real_tsum_mul_le_sqrt_mul_sqrt h1.summable h2 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
  rw [h1.tsum_eq, Real.sqrt_sq (norm_nonneg _)] at hcs
  have hrow : Real.sqrt (∑' n : Fin d → ℕ, ‖multiHermitePoly n q z‖ ^ 2) ≤
      Real.sqrt (C₀ * ∏ i : Fin d, (1 + ‖z i‖ ^ 2) ^ (q i) * Real.exp (‖z i‖ ^ 2)) :=
    Real.sqrt_le_sqrt (hC z)
  have hprod_sqrt :
      Real.sqrt (C₀ * ∏ i : Fin d, (1 + ‖z i‖ ^ 2) ^ (q i) * Real.exp (‖z i‖ ^ 2)) =
      Real.sqrt C₀ * ∏ i : Fin d,
        (1 + ‖z i‖ ^ 2) ^ ((q i : ℝ) / 2) * Real.exp (‖z i‖ ^ 2 / 2) := by
    rw [Real.sqrt_mul hC₀.le]
    congr 1
    clear f h1 h2 hnorm_le hcs hrow C₀ hC₀ hC
    induction d with
    | zero => simp
    | succ d ih =>
      simp only [Fin.prod_univ_succ]
      rw [Real.sqrt_mul (by positivity), ih (fun i ↦ q i.succ) (fun i ↦ z i.succ)]
      congr 1
      have h1z : 0 ≤ 1 + ‖z 0‖ ^ 2 := by positivity
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (1 + ‖z 0‖ ^ 2) (q 0), ← Real.rpow_mul h1z,
        ← Real.exp_half (‖z 0‖ ^ 2)]
      congr 2; ring
  calc ‖f.eval z‖
      ≤ ∑' n : Fin d → ℕ,
          ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ * ‖multiHermitePoly n q z‖ := hnorm_le
    _ ≤ Real.sqrt (∑' n : Fin d → ℕ, ‖multiHermitePoly n q z‖ ^ 2) * ‖f‖ := by
        simpa [mul_comm] using hcs
    _ ≤ Real.sqrt (C₀ * ∏ i : Fin d,
          (1 + ‖z i‖ ^ 2) ^ (q i) * Real.exp (‖z i‖ ^ 2)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hrow (norm_nonneg _)
    _ = Real.sqrt C₀ * (∏ i : Fin d, (1 + ‖z i‖ ^ 2) ^ ((q i : ℝ) / 2) *
          Real.exp (‖z i‖ ^ 2 / 2)) * ‖f‖ := by rw [hprod_sqrt]

/-- Uniform convergence of the Hermite expansion on closed polydiscs `closedBall 0 R`. -/
theorem tendstoUniformlyOn_eval_closedBall {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) (R : ℝ) :
    TendstoUniformlyOn
      (fun (s : Finset (Fin d → ℕ)) (z : Fin d → ℂ) ↦
        ∑ n ∈ s, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z)
      f.eval atTop (closedBall 0 R) := by
  obtain ⟨C, hCpos, hC⟩ := tsum_norm_sq_multiHermitePoly_le q
  let B : ℝ := Real.sqrt (C * ∏ i : Fin d,
    (1 + (max R 0) ^ 2) ^ (q i) * Real.exp ((max R 0) ^ 2))
  let tail : Finset (Fin d → ℕ) → ℝ := fun s ↦
    B * Real.sqrt (∑' n : Fin d → ℕ,
      if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hrem : Tendsto (fun s : Finset (Fin d → ℕ) ↦
        (∑' n : Fin d → ℕ, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) -
          ∑ n ∈ s, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
      have ht : Tendsto (fun s : Finset (Fin d → ℕ) ↦
          ∑ n ∈ s, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) atTop
          (𝓝 (∑' n : Fin d → ℕ, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2)) :=
        f.hasSum_norm_sq_inner.summable.hasSum
      have hsub := (tendsto_const_nhds (x :=
        ∑' n : Fin d → ℕ, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2)).sub ht
      simpa only [sub_self] using hsub
    have hsplit : ∀ s : Finset (Fin d → ℕ),
        (∑' n : Fin d → ℕ, if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) =
        (∑' n : Fin d → ℕ, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) -
          ∑ n ∈ s, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 := fun s ↦ by
      have hs2 : Summable (fun n : Fin d → ℕ ↦
          if n ∈ s then ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := s) fun n hn ↦ ite_eq_right hn
      have hs3 : Summable (fun n : Fin d → ℕ ↦
          if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) :=
        f.hasSum_norm_sq_inner.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          fun _ ↦ by split_ifs <;> simp
      have hadd := hs2.tsum_add hs3
      have hfeq : (fun n : Fin d → ℕ ↦
          (if n ∈ s then ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 else 0) +
          (if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2)) =
          fun n : Fin d → ℕ ↦ ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 := by
        ext n; by_cases hn : n ∈ s <;> simp [hn]
      have hfin : (∑' n : Fin d → ℕ,
          if n ∈ s then ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 else 0) =
          ∑ n ∈ s, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 := by
        rw [tsum_eq_sum (s := s) fun n hn ↦ ite_eq_right hn]
        exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
      rw [hfeq, hfin] at hadd; linarith
    simp_rw [tail, hsplit]
    have hsqrt : Tendsto (fun s : Finset (Fin d → ℕ) ↦
        Real.sqrt ((∑' n : Fin d → ℕ, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) -
          ∑ n ∈ s, ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hrem
    simpa using hsqrt.const_mul B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun s hs z hz ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right] at hz
  have hzs : ∀ i : Fin d, ‖z i‖ ≤ max R 0 := fun i ↦
    ((norm_le_pi_norm z i).trans hz).trans (le_max_left _ _)
  have hsum_tail :
      f.eval z - ∑ n ∈ s, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z =
      ∑' n : Fin d → ℕ, if n ∈ s then 0 else
        ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z := by
    have hs2 : Summable (fun n : Fin d → ℕ ↦
        if n ∈ s then ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z else 0) :=
      summable_of_ne_finset_zero (s := s) fun n hn ↦ ite_eq_right hn
    have hs3 : Summable (fun n : Fin d → ℕ ↦
        if n ∈ s then 0 else
          ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z) := by
      refine Summable.of_norm ((summable_norm_eval_series f z).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_))
      by_cases hn : n ∈ s
      · rw [ite_eq_left hn, norm_zero]; positivity
      · rw [ite_eq_right hn]
    have hadd := hs2.tsum_add hs3
    have hfeq : (fun n : Fin d → ℕ ↦
        (if n ∈ s then ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z else 0) +
        (if n ∈ s then 0 else
          ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z)) =
        fun n : Fin d → ℕ ↦ ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z := by
      ext n; by_cases hn : n ∈ s <;> simp [hn]
    have hfin : (∑' n : Fin d → ℕ,
        if n ∈ s then ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z else 0) =
        ∑ n ∈ s, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z := by
      rw [tsum_eq_sum (s := s) fun n hn ↦ ite_eq_right hn]
      exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn
    rw [hfeq, hfin] at hadd
    rw [eval_def, hadd]; ring
  rw [dist_eq_norm, hsum_tail]
  have h1 : Summable (fun n : Fin d → ℕ ↦
      (if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖) ^ 2) :=
    f.hasSum_norm_sq_inner.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      by_cases hn : n ∈ s <;> simp [hn]
  have h2 := summable_norm_sq_multiHermitePoly q z
  have hcs := real_tsum_mul_le_sqrt_mul_sqrt h1 h2 (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ norm_nonneg _)
  have hnorm_tail :
      ‖∑' n : Fin d → ℕ, if n ∈ s then 0 else
          ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z‖ ≤
      ∑' n : Fin d → ℕ, (if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖) *
        ‖multiHermitePoly n q z‖ := by
    have hsn : Summable (fun n : Fin d → ℕ ↦
        ‖if n ∈ s then 0 else
          ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z‖) := by
      refine (summable_norm_eval_series f z).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      by_cases hn : n ∈ s
      · rw [ite_eq_left hn, norm_zero]; positivity
      · rw [ite_eq_right hn]
    refine (norm_tsum_le_tsum_norm hsn).trans_eq (tsum_congr fun n ↦ ?_)
    by_cases hn : n ∈ s <;> simp [hn]
  have hB : Real.sqrt (∑' n : Fin d → ℕ, ‖multiHermitePoly n q z‖ ^ 2) ≤ B := by
    refine Real.sqrt_le_sqrt ((hC z).trans (mul_le_mul_of_nonneg_left ?_ hCpos.le))
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hsq : ‖z i‖ ^ 2 ≤ (max R 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hzs i) 2
    gcongr
  have hsq_if : (fun n : Fin d → ℕ ↦
      (if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖) ^ 2) =
      fun n : Fin d → ℕ ↦ if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2 := by
    ext n; by_cases hn : n ∈ s <;> simp [hn]
  have htail_lt : tail s < ε := by
    have := hN s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))] at this
    exact this
  calc ‖∑' n : Fin d → ℕ, if n ∈ s then 0 else
          ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z‖
      ≤ ∑' n : Fin d → ℕ, (if n ∈ s then 0 else ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖) *
          ‖multiHermitePoly n q z‖ := hnorm_tail
    _ ≤ Real.sqrt (∑' n : Fin d → ℕ, (if n ∈ s then 0 else
            ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖) ^ 2) *
          Real.sqrt (∑' n : Fin d → ℕ, ‖multiHermitePoly n q z‖ ^ 2) := hcs
    _ ≤ B * Real.sqrt (∑' n : Fin d → ℕ, if n ∈ s then 0 else
            ‖⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ‖ ^ 2) := by
        rw [hsq_if, mul_comm]; exact mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)
    _ = tail s := rfl
    _ < ε := htail_lt

/-- Every `f : MultiTruePolyanalyticFockSpace q` has a continuous pointwise evaluation `f.eval`. -/
@[fun_prop] theorem continuous_eval {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) : Continuous f.eval := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  have hunif := tendstoUniformlyOn_eval_closedBall f (‖z₀‖ + 1)
  have hcont_on : ContinuousOn f.eval (closedBall 0 (‖z₀‖ + 1)) :=
    hunif.continuousOn (Filter.Eventually.of_forall fun s ↦
      (continuous_finsetSum s fun n _ ↦
        continuous_const.mul (continuous_multiHermitePoly n q)).continuousOn).frequently
  exact hcont_on.continuousAt (closedBall_mem_nhds_of_mem (by
    rw [mem_ball, dist_zero_right]; linarith))

/-- Almost-everywhere agreement between `f.toLp` and `f.eval` with respect to
`gaussianPiMeasure 1 d`. -/
theorem toLp_ae_eq_eval {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q) :
    (f.toLp : (Fin d → ℂ) → ℂ) =ᵐ[gaussianPiMeasure 1 d] f.eval := by
  let L : MultiTruePolyanalyticFockSpace q →L[ℂ] Lp ℂ 2 (gaussianPiMeasure 1 d) :=
    (multiTruePolyanalyticFockSubmodule q).subtypeL
  have hhas : HasSum (fun n : Fin d → ℕ ↦
      ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteLp n q) f.toLp := by
    have hm := f.hasSum_repr.mapL L
    have heq : (fun n : Fin d → ℕ ↦
        L (⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteTruePolyanalytic q n)) =
        fun n : Fin d → ℕ ↦ ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteLp n q := by
      ext1 n; rfl
    rw [heq] at hm
    exact hm
  have hrepr : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ∑ n ∈ s, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteLp n q)
      atTop (𝓝 f.toLp) := hhas
  obtain ⟨ns, hns, hns_lim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hrepr).exists_seq_tendsto_ae'
  have hfin_ae : ∀ s : Finset (Fin d → ℕ),
      ((∑ n ∈ s, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteLp n q :
          Lp ℂ 2 (gaussianPiMeasure 1 d)) : (Fin d → ℂ) → ℂ) =ᵐ[gaussianPiMeasure 1 d]
      fun z : Fin d → ℂ ↦ ∑ n ∈ s,
        ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 _
    | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      have hadd := Lp.coeFn_add
        (⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ • multiHermiteLp n q)
        (∑ m ∈ s, ⟪multiHermiteTruePolyanalytic q m, f⟫_ℂ • multiHermiteLp m q)
      have hsmul := Lp.coeFn_smul ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ (multiHermiteLp n q)
      filter_upwards [hadd, hsmul, ih, multiHermiteLp_coeFn_ae_eq n q] with z hz1 hz2 hz3 hz4
      rw [hz1, Pi.add_apply, hz2, Pi.smul_apply, smul_eq_mul, hz3, hz4]
  filter_upwards [hns_lim, ae_all_iff.2 hfin_ae] with z hz hzu
  have hpt : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ∑ n ∈ s, ⟪multiHermiteTruePolyanalytic q n, f⟫_ℂ * multiHermitePoly n q z)
      atTop (𝓝 (f.eval z)) :=
    hasSum_eval_pointwise f z
  exact tendsto_nhds_unique (hz.congr fun k ↦ hzu (ns k)) (hpt.comp hns)

/-- Linearity of `MultiTruePolyanalyticFockSpace.eval`: zero evaluates to `0`. -/
@[simp] theorem eval_zero {d : ℕ} (q : Fin d → ℕ) (z : Fin d → ℂ) :
    (0 : MultiTruePolyanalyticFockSpace q).eval z = 0 := by
  simp [eval_def]

/-- Linearity of `MultiTruePolyanalyticFockSpace.eval`: negation commutes with evaluation. -/
@[simp] theorem eval_neg {d : ℕ} {q : Fin d → ℕ} (f : MultiTruePolyanalyticFockSpace q)
    (z : Fin d → ℂ) : (-f).eval z = -f.eval z := by
  simp only [eval_def, inner_neg_right, neg_mul, tsum_neg]

/-- Linearity of `MultiTruePolyanalyticFockSpace.eval`: addition commutes with evaluation. -/
@[simp] theorem eval_add {d : ℕ} {q : Fin d → ℕ} (f g : MultiTruePolyanalyticFockSpace q)
    (z : Fin d → ℂ) : (f + g).eval z = f.eval z + g.eval z := by
  simp only [eval_def, inner_add_right, add_mul]
  exact (summable_eval_series f z).tsum_add (summable_eval_series g z)

/-- Linearity of `MultiTruePolyanalyticFockSpace.eval`: subtraction commutes with evaluation. -/
@[simp] theorem eval_sub {d : ℕ} {q : Fin d → ℕ} (f g : MultiTruePolyanalyticFockSpace q)
    (z : Fin d → ℂ) : (f - g).eval z = f.eval z - g.eval z := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

/-- Linearity of `MultiTruePolyanalyticFockSpace.eval`: scalar multiplication commutes with
evaluation. -/
@[simp] theorem eval_smul {d : ℕ} {q : Fin d → ℕ} (c : ℂ) (f : MultiTruePolyanalyticFockSpace q)
    (z : Fin d → ℂ) : (c • f).eval z = c * f.eval z := by
  simp only [eval_def, inner_smul_right, mul_assoc, tsum_mul_left]

/-- Injectivity of `MultiTruePolyanalyticFockSpace.eval`. -/
@[ext] theorem ext_eval {d : ℕ} {q : Fin d → ℕ} {f g : MultiTruePolyanalyticFockSpace q}
    (h : ∀ z : Fin d → ℂ, f.eval z = g.eval z) : f = g := by
  apply toLp_injective
  apply Lp.ext
  filter_upwards [f.toLp_ae_eq_eval, g.toLp_ae_eq_eval] with z hf hg
  rw [hf, hg, h z]

/-- Canonical `FunLike` instance on `MultiTruePolyanalyticFockSpace q` given by `eval`. -/
instance instFunLike {d : ℕ} (q : Fin d → ℕ) :
    FunLike (MultiTruePolyanalyticFockSpace q) (Fin d → ℂ) ℂ where
  coe f := f.eval
  coe_injective _ _ hfg := ext_eval (congrFun hfg)

/-- Coercion of `f : MultiTruePolyanalyticFockSpace q` equals `f.eval`. -/
@[simp, grind =] theorem coe_eq_eval {d : ℕ} {q : Fin d → ℕ}
    (f : MultiTruePolyanalyticFockSpace q) (z : Fin d → ℂ) : f z = f.eval z := rfl

end MultiTruePolyanalyticFockSpace

/-- Level `q = 0` identification:
`multiTruePolyanalyticFockSubmodule (0 : Fin d → ℕ) = multiBargmannFockSubmodule 1 d`. -/
theorem multiTruePolyanalyticFockSubmodule_zero_eq_multiBargmannFockSubmodule (d : ℕ) :
    multiTruePolyanalyticFockSubmodule (0 : Fin d → ℕ) = multiBargmannFockSubmodule 1 d := by
  have hfock : ∀ n : Fin d → ℕ,
      multiHermiteLp n 0 = (multiFockMonomial 1 d n).toLp := by
    intro n
    apply Lp.ext
    filter_upwards [multiHermiteLp_coeFn_ae_eq n 0,
      (multiFockMonomial 1 d n).coeFn_ae_eq] with z hz1 hz2
    rw [hz1, hz2, multiHermitePoly_zero_right_eq_multiFockMonomial]
  have hle : multiTruePolyanalyticFockSubmodule (0 : Fin d → ℕ) ≤
      multiBargmannFockSubmodule 1 d := by
    rw [multiTruePolyanalyticFockSubmodule_def]
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_multiBargmannFockSubmodule zero_lt_one d)
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    change multiHermiteLp n 0 ∈ (multiBargmannFockSubmodule 1 d : Set _)
    rw [hfock n]
    exact (multiFockMonomial 1 d n).2
  refine le_antisymm hle ?_
  intro u hu
  let f : MultiBargmannFockSpace 1 d := ⟨u, hu⟩
  have hf_repr : HasSum (fun n : Fin d → ℕ ↦
      ⟪multiFockMonomial 1 d n, f⟫_ℂ • multiFockMonomial 1 d n) f := by
    have hr := (multiFockMonomialBasis 1 d).hasSum_repr f
    simpa only [coe_multiFockMonomialBasis, (multiFockMonomialBasis 1 d).repr_apply_apply] using hr
  let L : MultiBargmannFockSpace 1 d →L[ℂ] Lp ℂ 2 (gaussianPiMeasure 1 d) :=
    (multiBargmannFockSubmodule 1 d).subtypeL
  have hlin : HasSum (fun n : Fin d → ℕ ↦
      ⟪multiFockMonomial 1 d n, f⟫_ℂ • multiHermiteLp n 0) u := by
    have hm := hf_repr.mapL L
    have heq : (fun n : Fin d → ℕ ↦ L (⟪multiFockMonomial 1 d n, f⟫_ℂ • multiFockMonomial 1 d n)) =
        fun n : Fin d → ℕ ↦ ⟪multiFockMonomial 1 d n, f⟫_ℂ • multiHermiteLp n 0 := by
      ext1 n
      change ⟪multiFockMonomial 1 d n, f⟫_ℂ • (multiFockMonomial 1 d n).toLp = _
      rw [hfock n]
    rw [heq] at hm
    exact hm
  refine (isClosed_multiTruePolyanalyticFockSubmodule (0 : Fin d → ℕ)).mem_of_tendsto hlin
    (Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
  exact multiHermiteLp_mem_multiTruePolyanalyticFockSubmodule n 0

/-- Linear isometric equivalence between `MultiTruePolyanalyticFockSpace (0 : Fin d → ℕ)` and
`MultiBargmannFockSpace 1 d`. -/
def multiTruePolyanalyticZeroEquivMultiBargmannFock (d : ℕ) :
    MultiTruePolyanalyticFockSpace (0 : Fin d → ℕ) ≃ₗᵢ[ℂ] MultiBargmannFockSpace 1 d where
  toFun v := ⟨v.1, by
    rw [← multiTruePolyanalyticFockSubmodule_zero_eq_multiBargmannFockSubmodule d]
    exact v.2⟩
  invFun f := ⟨f.1, by
    rw [multiTruePolyanalyticFockSubmodule_zero_eq_multiBargmannFockSubmodule d]
    exact f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `multiTruePolyanalyticZeroEquivMultiBargmannFock d` preserves pointwise evaluation on
`Fin d → ℂ`. -/
@[simp, grind =] theorem multiTruePolyanalyticZeroEquivMultiBargmannFock_apply {d : ℕ}
    (v : MultiTruePolyanalyticFockSpace (0 : Fin d → ℕ)) (z : Fin d → ℂ) :
    multiTruePolyanalyticZeroEquivMultiBargmannFock d v z = v z := by
  have hae :
      ((multiTruePolyanalyticZeroEquivMultiBargmannFock d v :
          MultiBargmannFockSpace 1 d) : (Fin d → ℂ) → ℂ) =ᵐ[gaussianPiMeasure 1 d] v.eval :=
    (MultiBargmannFockSpace.coeFn_ae_eq _).symm.trans v.toLp_ae_eq_eval
  exact congrFun (Measure.eq_of_ae_eq hae
    (multiTruePolyanalyticZeroEquivMultiBargmannFock d v).continuous v.continuous_eval) z

/-- Inverse of `multiTruePolyanalyticZeroEquivMultiBargmannFock d` preserves pointwise
evaluation on `Fin d → ℂ`. -/
@[simp, grind =] theorem multiTruePolyanalyticZeroEquivMultiBargmannFock_symm_apply {d : ℕ}
    (f : MultiBargmannFockSpace 1 d) (z : Fin d → ℂ) :
    ((multiTruePolyanalyticZeroEquivMultiBargmannFock d).symm f).eval z = f z := by
  have heq := (multiTruePolyanalyticZeroEquivMultiBargmannFock_apply
    ((multiTruePolyanalyticZeroEquivMultiBargmannFock d).symm f) z).symm
  rwa [LinearIsometryEquiv.apply_symm_apply] at heq

end PaperLib.Complex
