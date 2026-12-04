module

public import PaperLib.Analysis.MetricGraph.SchrodingerDomain
public import PaperLib.Analysis.MetricGraph.SchrodingerStability
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kirchhoff Spectral Gap, Poincaré Inequality, Stampacchia Modulus, and $L^p$ Calculus

Reusable variational and Sobolev tools on the Kirchhoff form domain `G.FormDomain ∅`
($H^1(\mathcal{G})$) of a compact rayless metric multigraph `G : MetricGraph V BEdge Empty`:

1. Constant functions `MetricGraph.constFormDomain`, graph integral `MetricGraph.graphIntegralL` /
   `MetricGraph.graphIntegral`, and closed mean-zero submodule `MetricGraph.meanZeroSubmodule`.
2. Kirchhoff spectral gap `MetricGraph.kirchhoffSpectralGap` (`G.schrodingerEigval ∅ 0 0 1`),
   constancy of zero-gradient functions, positivity, Poincaré inequality on mean-zero functions,
   weak and $H^2$ operator-domain eigenfunction attainment, and Rayleigh infimum characterization.
3. Stampacchia modulus `MetricGraph.FormDomain.abs` preserving vertex continuity, Dirichlet
   vanishing, and $L^2$ value/gradient norms, plus closed `MetricGraph.FormDomain.nonnegCone`.
4. $L^p$ power functional `MetricGraph.graphLpPower`, uniform-convergence continuity, continuous
   linear/bilinear derivatives `MetricGraph.graphLpPowerDeriv` and
   `MetricGraph.graphLpPowerSecondDeriv`, $C^2$ regularity for $p > 2$, and local Lipschitz bounds
   on bounded balls for $p \ge 3$.
5. Nontrivial witnesses on `segmentGraph 1 zero_lt_one`.

## Main declarations

- `MetricGraph.constFormDomain`, `MetricGraph.graphIntegralL`, `MetricGraph.graphIntegral`,
  `MetricGraph.graphIntegral_eq_sum`, `MetricGraph.graphIntegral_constFormDomain`,
  `MetricGraph.meanZeroSubmodule`
- `MetricGraph.kirchhoffSpectralGap`, `MetricGraph.eq_constFormDomain_of_toDerivL2_eq_zero`,
  `MetricGraph.kirchhoffSpectralGap_pos`, `MetricGraph.kirchhoffSpectralGap_mul_norm_toL2_sq_le`,
  `MetricGraph.exists_kirchhoffSpectralGap_eigenfunction`,
  `MetricGraph.kirchhoffSpectralGap_eq_sInf_rayleigh`
- `MetricGraph.FormDomain.abs`, `MetricGraph.FormDomain.edgeRep_abs`,
  `MetricGraph.FormDomain.vertexVal_abs`, `MetricGraph.FormDomain.norm_toL2_abs`,
  `MetricGraph.FormDomain.norm_toDerivL2_abs`, `MetricGraph.FormDomain.continuous_abs`,
  `MetricGraph.FormDomain.abs_eq_self_of_nonneg`, `MetricGraph.FormDomain.nonnegCone`,
  `MetricGraph.FormDomain.isClosed_nonnegCone`, `MetricGraph.FormDomain.abs_mem_nonnegCone`
- `MetricGraph.graphLpPower`, `MetricGraph.graphLpPowerDeriv`,
  `MetricGraph.graphLpPowerSecondDeriv`, `MetricGraph.hasFDerivAt_graphLpPower`,
  `MetricGraph.hasFDerivAt_graphLpPowerDeriv`, `MetricGraph.contDiff_two_graphLpPower`,
  `MetricGraph.lipschitzOnWith_graphLpPowerDeriv_closedBall`,
  `MetricGraph.lipschitzOnWith_graphLpPowerSecondDeriv_closedBall`
- `MetricGraph.segmentGraph_kirchhoffSpectralGap_pos`,
  `MetricGraph.exists_segmentGraph_kirchhoffPoincare_witnesses`
-/

public section

noncomputable section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainKP
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainKP
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

/-! ### 1. Constant functions, graph integral, and mean-zero subspace -/

section ConstAndIntegral

variable {V BEdge : Type*}

private def constGraphH1 (G : MetricGraph V BEdge Empty) (c : ℝ) : G.GraphH1 :=
  WithLp.toLp 2 fun e ↦
    have : IsFiniteMeasure (volume.restrict
        ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
    TauCeti.W1p.const (mu := (volume : Measure ℝ))
      (Omega := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (p := 2) c

private lemma edgeH1RepMap_constGraphH1 (G : MetricGraph V BEdge Empty) (c : ℝ) (e : BEdge)
    (t : Icc 0 (G.edgeLen e)) : G.edgeH1RepMap e (constGraphH1 G c e) t = c := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  rw [edgeH1RepMap_def]
  change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e) (TauCeti.W1p.const c) t = c
  rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e) c]; rfl

private lemma halfEdgeTraceL_constGraphH1 (G : MetricGraph V BEdge Empty) (c : ℝ) (v : V)
    (h : G.IncidHalfEdge v) : G.halfEdgeTraceL h (constGraphH1 G c) = c := by
  cases h with
  | outEdge e _ => rw [halfEdgeTraceL_outEdge]; exact edgeH1RepMap_constGraphH1 G c e _
  | inEdge e _ => rw [halfEdgeTraceL_inEdge]; exact edgeH1RepMap_constGraphH1 G c e _
  | ray r _ => exact r.elim

/-- Constant function `c` in `G.FormDomain ∅`. -/
def constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) : G.FormDomain ∅ :=
  ⟨constGraphH1 G c, mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ (halfEdgeTraceL_constGraphH1 G c v h₁).trans
      (halfEdgeTraceL_constGraphH1 G c v h₂).symm, fun _ hv ↦ hv.elim⟩⟩

/-- Every continuous edge representative of `G.constFormDomain c` equals `c` identically on `ℝ`. -/
@[simp, grind =]
theorem edgeRep_constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) (e : BEdge) (x : ℝ) :
    FormDomain.edgeRep (G.constFormDomain c) e x = c := by
  rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply]; exact edgeH1RepMap_constGraphH1 G c e _

/-- Vertex evaluation of `G.constFormDomain c` equals `c` at every non-isolated vertex. -/
@[simp, grind =]
theorem vertexVal_constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) {v : V}
    (hv : Nonempty (G.IncidHalfEdge v)) : FormDomain.vertexVal (G.constFormDomain c) v = c := by
  obtain ⟨h⟩ := hv
  exact (FormDomain.vertexVal_eq_halfEdgeTraceL (G.constFormDomain c) h).trans
    (halfEdgeTraceL_constGraphH1 G c v h)

/-- The weak derivative of `G.constFormDomain c` is zero. -/
@[simp, grind =]
theorem toDerivL2_constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) :
    FormDomain.toDerivL2 (G.constFormDomain c) = 0 := by
  apply PiLp.ext; intro e
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  rw [FormDomain.toDerivL2_apply, PiLp.zero_apply]
  exact TauCeti.W1p.gradient_const c

/-- The $L^2$ image of `G.constFormDomain c` is `G.constGraphL2 c`. -/
@[simp, grind =]
theorem toL2_constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) :
    FormDomain.toL2 (G.constFormDomain c) = G.constGraphL2 c := by
  ext e; filter_upwards [FormDomain.toL2_ae_eq_edgeRep (G.constFormDomain c) e,
    G.constGraphL2_ae_eq c e] with x hx1 hx2; rw [hx1, edgeRep_constFormDomain, hx2]

private lemma constFormDomain_eq_of_edgeRep {G : MetricGraph V BEdge Empty} {u : G.FormDomain ∅}
    {c : ℝ} (h : ∀ e, ∀ x ∈ Ioo 0 (G.edgeLen e), FormDomain.edgeRep u e x = c) :
    u = G.constFormDomain c := by
  refine FormDomain.injective_toL2 ?_; ext e
  filter_upwards [FormDomain.toL2_ae_eq_edgeRep u e,
    FormDomain.toL2_ae_eq_edgeRep (G.constFormDomain c) e,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
  rw [hx1, hx2, h e x hxIoo, edgeRep_constFormDomain]

/-- The zero constant function equals `0 : G.FormDomain ∅`. -/
@[simp, grind =] theorem constFormDomain_zero (G : MetricGraph V BEdge Empty) :
    G.constFormDomain 0 = 0 := (constFormDomain_eq_of_edgeRep fun _ _ _ ↦ by simp).symm

/-- Scalar multiplication on `G.constFormDomain`. -/
@[simp, grind =] theorem constFormDomain_smul (G : MetricGraph V BEdge Empty) (a c : ℝ) :
    a • G.constFormDomain c = G.constFormDomain (a * c) :=
  constFormDomain_eq_of_edgeRep fun _ _ _ ↦ by simp

variable [Fintype BEdge]

/-- Inner product of two constant $L^2$ functions `G.constGraphL2 a` and `G.constGraphL2 b`. -/
theorem inner_constGraphL2 (G : MetricGraph V BEdge Empty) (a b : ℝ) :
    ⟪G.constGraphL2 a, G.constGraphL2 b⟫_ℝ = a * b * G.totalLen := by
  rw [G.inner_graphL2_eq_sum, totalLen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_congr_ae (by
      filter_upwards [G.constGraphL2_ae_eq a e, G.constGraphL2_ae_eq b e] with x ha hb
      rw [ha, hb]), setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (G.edgeLen_nonneg e)]; ring

/-- Squared $L^2$ norm of `FormDomain.toL2 (G.constFormDomain c)`. -/
@[simp↓] theorem norm_sq_toL2_constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) :
    ‖FormDomain.toL2 (G.constFormDomain c)‖ ^ 2 = c ^ 2 * G.totalLen := by
  rw [toL2_constFormDomain, ← real_inner_self_eq_norm_sq, G.inner_constGraphL2, sq]

/-- Continuous linear graph integral functional $u \mapsto \langle 1, J u\rangle_{L^2(\mathcal{G})}$
on `G.FormDomain ∅`. -/
def graphIntegralL (G : MetricGraph V BEdge Empty) : G.FormDomain ∅ →L[ℝ] ℝ :=
  (innerSL ℝ (FormDomain.toL2 (G.constFormDomain 1))).comp FormDomain.toL2

/-- Graph integral $\int_{\mathcal{G}} u\,dx$ of `u : G.FormDomain ∅`. -/
def graphIntegral (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) : ℝ := G.graphIntegralL u

/-- Definitional formula for `G.graphIntegral`. -/
lemma graphIntegral_def (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) :
    G.graphIntegral u = ⟪FormDomain.toL2 (G.constFormDomain 1), FormDomain.toL2 u⟫_ℝ := by rfl

/-- Applying `G.graphIntegralL` evaluates `G.graphIntegral`. -/
@[simp, grind =] lemma graphIntegralL_apply (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) :
    G.graphIntegralL u = G.graphIntegral u := by rfl

/-- Edgewise integral sum formula for `G.graphIntegral`. -/
theorem graphIntegral_eq_sum (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) :
    G.graphIntegral u = ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), FormDomain.edgeRep u e x := by
  rw [graphIntegral_def, G.inner_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ integral_congr_ae ?_
  filter_upwards [FormDomain.toL2_ae_eq_edgeRep (G.constFormDomain 1) e,
    FormDomain.toL2_ae_eq_edgeRep u e] with x h1 h2; rw [h1, edgeRep_constFormDomain, one_mul, h2]

/-- The graph integral of a constant function `G.constFormDomain c` equals `c * G.totalLen`. -/
@[simp, grind =] theorem graphIntegral_constFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) :
    G.graphIntegral (G.constFormDomain c) = c * G.totalLen := by
  rw [graphIntegral_def, toL2_constFormDomain, toL2_constFormDomain, inner_constGraphL2, one_mul]

/-- The graph integral of `0` is `0`. -/
@[simp, grind =] theorem graphIntegral_zero (G : MetricGraph V BEdge Empty) :
    G.graphIntegral 0 = 0 := by rw [← graphIntegralL_apply, map_zero]

/-- Additivity of `G.graphIntegral`. -/
@[simp, grind =] theorem graphIntegral_add (G : MetricGraph V BEdge Empty) (u w : G.FormDomain ∅) :
    G.graphIntegral (u + w) = G.graphIntegral u + G.graphIntegral w := by
  simp only [← graphIntegralL_apply, map_add]

/-- Scalar homogeneity of `G.graphIntegral`. -/
@[simp, grind =] theorem graphIntegral_smul (G : MetricGraph V BEdge Empty) (c : ℝ)
    (u : G.FormDomain ∅) : G.graphIntegral (c • u) = c * G.graphIntegral u := by
  simp only [← graphIntegralL_apply, map_smul, smul_eq_mul]

/-- Closed mean-zero submodule `{u : G.FormDomain ∅ | G.graphIntegral u = 0}`. -/
def meanZeroSubmodule (G : MetricGraph V BEdge Empty) : Submodule ℝ (G.FormDomain ∅) :=
  LinearMap.ker G.graphIntegralL.toLinearMap

/-- Definitional formula for `G.meanZeroSubmodule`. -/
lemma meanZeroSubmodule_def (G : MetricGraph V BEdge Empty) :
    G.meanZeroSubmodule = LinearMap.ker G.graphIntegralL.toLinearMap := by rfl

/-- Membership in `G.meanZeroSubmodule` is equivalent to `G.graphIntegral u = 0`. -/
@[simp, grind =] theorem mem_meanZeroSubmodule_iff {G : MetricGraph V BEdge Empty}
    {u : G.FormDomain ∅} : u ∈ G.meanZeroSubmodule ↔ G.graphIntegral u = 0 := by
  rw [meanZeroSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, graphIntegralL_apply]

/-- `G.meanZeroSubmodule` is norm-closed in `G.FormDomain ∅`. -/
theorem isClosed_meanZeroSubmodule (G : MetricGraph V BEdge Empty) :
    IsClosed (G.meanZeroSubmodule : Set (G.FormDomain ∅)) := G.graphIntegralL.isClosed_ker

end ConstAndIntegral

/-! ### 2. First positive Kirchhoff eigenvalue and Poincaré inequality -/

section SpectralGapAndPoincare

variable {V BEdge : Type*}

private lemma vertexVal_eq_of_walk_of_toDerivL2_eq_zero {G : MetricGraph V BEdge Empty}
    {u : G.FormDomain ∅} (hderiv : FormDomain.toDerivL2 u = 0)
    {v₁ v₂ : V} (p : G.Walk v₁ v₂) : FormDomain.vertexVal u v₁ = FormDomain.vertexVal u v₂ := by
  have hedge (e : BEdge) : FormDomain.vertexVal u (G.src e) = FormDomain.vertexVal u (G.tgt e) := by
    have hlip := FormDomain.abs_edgeRep_sub_le u e
      (right_mem_Icc.mpr (G.edgeLen_nonneg e)) (left_mem_Icc.mpr (G.edgeLen_nonneg e))
    rw [show ‖FormDomain.toDerivL2 u e‖ = 0 by rw [hderiv, PiLp.zero_apply, norm_zero], mul_zero,
      FormDomain.edgeRep_at_edgeLen, FormDomain.edgeRep_at_zero] at hlip
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hlip)).symm
  induction p with
  | nil _ => rfl
  | consFwd e hs ht _ ih => rw [← hs, hedge e, ht, ih]
  | consBwd e ht hs _ ih => rw [← ht, ← hedge e, hs, ih]

/-- **Constancy of zero-gradient Sobolev functions**: on any connected rayless graph `G`,
if `FormDomain.toDerivL2 u = 0` then `u = G.constFormDomain c` for some `c : ℝ`. -/
theorem eq_constFormDomain_of_toDerivL2_eq_zero {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {u : G.FormDomain ∅} (hderiv : FormDomain.toDerivL2 u = 0) :
    ∃ c : ℝ, u = G.constFormDomain c := by
  obtain ⟨⟨v₀⟩, hpre⟩ := hG
  refine ⟨FormDomain.vertexVal u v₀, constFormDomain_eq_of_edgeRep fun e x hxIoo ↦ ?_⟩
  obtain ⟨p⟩ := hpre (G.src e) v₀
  have hlip := FormDomain.abs_edgeRep_sub_le u e (Ioo_subset_Icc_self hxIoo)
    (left_mem_Icc.mpr (G.edgeLen_nonneg e))
  rw [show ‖FormDomain.toDerivL2 u e‖ = 0 by rw [hderiv, PiLp.zero_apply, norm_zero], mul_zero,
    FormDomain.edgeRep_at_zero, vertexVal_eq_of_walk_of_toDerivL2_eq_zero hderiv p] at hlip
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)

variable [Fintype BEdge]

/-- First excited Kirchhoff Laplacian eigenvalue $\lambda_2(\mathcal{G}) =
\mathrm{schrodingerEigval}\;\emptyset\;0\;0\;1$ on `G`. -/
def kirchhoffSpectralGap [Finite V] (G : MetricGraph V BEdge Empty) : ℝ :=
  G.schrodingerEigval ∅ 0 0 1

/-- Definitional formula for `G.kirchhoffSpectralGap`. -/
lemma kirchhoffSpectralGap_def [Finite V] (G : MetricGraph V BEdge Empty) :
    G.kirchhoffSpectralGap = G.schrodingerEigval ∅ 0 0 1 := by rfl

private lemma schrodingerForm_empty_zero_zero [Finite V] (G : MetricGraph V BEdge Empty)
    (u w : G.FormDomain ∅) :
    G.schrodingerForm ∅ 0 0 u w = ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite V
  rw [G.schrodingerForm_apply]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : G.GraphL2) e : ℝ → ℝ) x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      rw [integral_congr_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
        rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul, zero_mul]), integral_zero]
  rw [hpot]; simp

private lemma exists_kirchhoff_eigvec_one [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ∃ φ₂ : G.FormDomain ∅, ‖FormDomain.toL2 φ₂‖ = 1 ∧ G.graphIntegral φ₂ = 0 ∧
      ∀ w : G.FormDomain ∅,
        G.schrodingerForm ∅ 0 0 φ₂ w =
          G.kirchhoffSpectralGap * ⟪FormDomain.toL2 φ₂, FormDomain.toL2 w⟫_ℝ := by
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis ∅ 0 0
  have hderiv0 : FormDomain.toDerivL2 (eigvec 0) = 0 := by
    have h := heig 0 (eigvec 0)
    rw [schrodingerForm_empty_zero_zero, real_inner_self_eq_norm_sq,
      G.schrodingerEigval_empty_zero_zero, zero_mul] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  obtain ⟨c₀, hc₀⟩ := eq_constFormDomain_of_toDerivL2_eq_zero hG hderiv0
  have hc₀_sq : c₀ ^ 2 * G.totalLen = 1 := by
    rw [← norm_sq_toL2_constFormDomain, ← hc₀, hJ 0, basis.orthonormal.1 0, one_pow]
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero, zero_mul] at hc₀_sq; norm_num at hc₀_sq
  have hφ₂_int : G.graphIntegral (eigvec 1) = 0 := by
    have horth : ⟪FormDomain.toL2 (eigvec 0), FormDomain.toL2 (eigvec 1)⟫_ℝ = 0 := by
      rw [hJ 0, hJ 1]; exact basis.orthonormal.2 (by decide)
    rw [hc₀, ← mul_one c₀, ← G.constFormDomain_smul c₀ 1, map_smul, real_inner_smul_left,
      ← graphIntegral_def] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc₀_ne
  exact ⟨eigvec 1, by rw [hJ 1]; exact basis.orthonormal.1 1, hφ₂_int, heig 1⟩

/-- **Strict positivity of the Kirchhoff spectral gap** on any connected compact rayless metric
multigraph with `[Finite V] [Fintype BEdge] [Nonempty BEdge]`. -/
theorem kirchhoffSpectralGap_pos [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) : 0 < G.kirchhoffSpectralGap := by
  obtain ⟨φ₂, hnorm, hint, heig⟩ := exists_kirchhoff_eigvec_one hG
  have hform := heig φ₂
  rw [schrodingerForm_empty_zero_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hnorm, one_pow, mul_one] at hform
  refine lt_of_le_of_ne (hform ▸ sq_nonneg _) fun h0 ↦ ?_
  obtain ⟨c, rfl⟩ := eq_constFormDomain_of_toDerivL2_eq_zero hG
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  rw [graphIntegral_constFormDomain] at hint
  rcases mul_eq_zero.mp hint with rfl | hL0
  · rw [constFormDomain_zero, map_zero, norm_zero] at hnorm; norm_num at hnorm
  · exact G.totalLen_pos.ne' hL0

private lemma rayleigh_const_add_le [Finite V] {G : MetricGraph V BEdge Empty}
    {u : G.FormDomain ∅} (hu : G.graphIntegral u = 0) (hu0 : u ≠ 0) {a b : ℝ}
    (hw0 : a • G.constFormDomain 1 + b • u ≠ 0) :
    G.schrodingerForm ∅ 0 0 (a • G.constFormDomain 1 + b • u) (a • G.constFormDomain 1 + b • u) /
        ‖FormDomain.toL2 (a • G.constFormDomain 1 + b • u)‖ ^ 2 ≤
      ‖FormDomain.toDerivL2 u‖ ^ 2 / ‖FormDomain.toL2 u‖ ^ 2 := by
  have hform : G.schrodingerForm ∅ 0 0 (a • G.constFormDomain 1 + b • u)
      (a • G.constFormDomain 1 + b • u) = b ^ 2 * ‖FormDomain.toDerivL2 u‖ ^ 2 := by
    rw [schrodingerForm_empty_zero_zero, real_inner_self_eq_norm_sq, map_add, map_smul, map_smul,
      toDerivL2_constFormDomain, smul_zero, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm : ‖FormDomain.toL2 (a • G.constFormDomain 1 + b • u)‖ ^ 2 =
      a ^ 2 * G.totalLen + b ^ 2 * ‖FormDomain.toL2 u‖ ^ 2 := by
    let x : G.GraphL2 := a • FormDomain.toL2 (G.constFormDomain 1)
    let y : G.GraphL2 := b • FormDomain.toL2 u
    have hxy : FormDomain.toL2 (a • G.constFormDomain 1 + b • u) = x + y := by
      rw [map_add, map_smul, map_smul]
    have horth : ⟪x, y⟫_ℝ = 0 := by
      dsimp only [x, y]
      rw [real_inner_smul_left, real_inner_smul_right, ← graphIntegral_def, hu, mul_zero, mul_zero]
    rw [hxy, norm_add_sq_real, horth, mul_zero, add_zero]
    dsimp only [x, y]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      norm_sq_toL2_constFormDomain, one_pow, one_mul]
  rw [hform, div_le_div_iff₀ (norm_toL2_sq_pos hw0) (norm_toL2_sq_pos hu0), hnorm]
  exact ((by ring : b ^ 2 * ‖FormDomain.toDerivL2 u‖ ^ 2 * ‖FormDomain.toL2 u‖ ^ 2 =
    ‖FormDomain.toDerivL2 u‖ ^ 2 * (b ^ 2 * ‖FormDomain.toL2 u‖ ^ 2)).trans_le
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg a) G.totalLen_nonneg)) (sq_nonneg _)))

/-- **Poincaré inequality on the mean-zero subspace**: for every `u : G.FormDomain ∅` with
`G.graphIntegral u = 0`,
`G.kirchhoffSpectralGap * ‖FormDomain.toL2 u‖ ^ 2 ≤ ‖FormDomain.toDerivL2 u‖ ^ 2`. -/
theorem kirchhoffSpectralGap_mul_norm_toL2_sq_le [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} {u : G.FormDomain ∅} (hu : G.graphIntegral u = 0) :
    G.kirchhoffSpectralGap * ‖FormDomain.toL2 u‖ ^ 2 ≤ ‖FormDomain.toDerivL2 u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hlin : LinearIndependent ℝ ![G.constFormDomain 1, u] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hint : a 0 * G.totalLen = 0 := by
      have hg := congrArg G.graphIntegral ha
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        graphIntegral_add, graphIntegral_smul, graphIntegral_smul, graphIntegral_constFormDomain,
        one_mul, hu, mul_zero, add_zero, graphIntegral_zero] at hg
      exact hg
    have ha0 : a 0 = 0 := (mul_eq_zero.mp hint).resolve_right G.totalLen_pos.ne'
    have ha1 : a 1 = 0 := (smul_eq_zero.mp (by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ha0, zero_smul,
        zero_add] using ha)).resolve_right hu0
    intro i; fin_cases i <;> assumption
  let E : Submodule ℝ (G.FormDomain ∅) := Submodule.span ℝ (Set.range ![G.constFormDomain 1, u])
  have hfinE : Module.finrank ℝ E = 1 + 1 := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hsSup_le : sSup { s : ℝ | ∃ w ∈ E, w ≠ 0 ∧
      s = G.schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2 } ≤
      ‖FormDomain.toDerivL2 u‖ ^ 2 / ‖FormDomain.toL2 u‖ ^ 2 := by
    refine csSup_le ⟨_, u, Submodule.subset_span ⟨1, rfl⟩, hu0, rfl⟩ ?_
    rintro _ ⟨w, hwE, hw0, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwE
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 ⊢
    exact rayleigh_const_add_le hu hu0 hw0
  have hS_bdd : BddBelow { r : ℝ | ∃ S : Submodule ℝ (G.FormDomain ∅), Module.finrank ℝ S = 1 + 1 ∧
      r = sSup { s : ℝ | ∃ w ∈ S, w ≠ 0 ∧
        s = G.schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2 } } := by
    refine ⟨0, ?_⟩; rintro _ ⟨S, hfinS, rfl⟩
    have : FiniteDimensional ℝ S := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ S)
    have hneS : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinS; omega
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneS
    refine (show 0 ≤ G.schrodingerForm ∅ 0 0 w₀ w₀ / ‖FormDomain.toL2 w₀‖ ^ 2 by
      rw [schrodingerForm_empty_zero_zero, real_inner_self_eq_norm_sq]; positivity).trans
      (le_csSup (bddAbove_rayleigh_on_finiteDimensional S) ⟨w₀, hw₀_mem, hw₀_ne, rfl⟩)
  have hgap_le : G.kirchhoffSpectralGap ≤ sSup { s : ℝ | ∃ w ∈ E, w ≠ 0 ∧
      s = G.schrodingerForm ∅ 0 0 w w / ‖FormDomain.toL2 w‖ ^ 2 } := by
    rw [kirchhoffSpectralGap_def, G.schrodingerEigval_def]; exact csInf_le hS_bdd ⟨E, hfinE, rfl⟩
  exact (le_div_iff₀ (norm_toL2_sq_pos hu0)).mp (hgap_le.trans hsSup_le)

/-- **Eigenfunction attainment for `kirchhoffSpectralGap`**: on a connected compact rayless graph,
there exists `φ₂ ≠ 0` with `G.graphIntegral φ₂ = 0` attaining equality in the Poincaré
inequality. -/
theorem exists_kirchhoffSpectralGap_eigenfunction [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ∃ φ₂ : G.FormDomain ∅, φ₂ ≠ 0 ∧ G.graphIntegral φ₂ = 0 ∧
      ‖FormDomain.toDerivL2 φ₂‖ ^ 2 = G.kirchhoffSpectralGap * ‖FormDomain.toL2 φ₂‖ ^ 2 := by
  obtain ⟨φ₂, hnorm, hint, heig⟩ := exists_kirchhoff_eigvec_one hG
  have hne : φ₂ ≠ 0 := fun h0 ↦ by rw [h0, map_zero, norm_zero] at hnorm; norm_num at hnorm
  have h := heig φ₂
  rw [schrodingerForm_empty_zero_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact ⟨φ₂, hne, hint, h⟩

/-- **Strong $H^2$ operator-domain eigenfunction attainment** for `kirchhoffSpectralGap`. -/
theorem exists_kirchhoffSpectralGap_operatorDomain_eigenfunction [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ∃ Φ₂ : G.OperatorDomain ∅ 0, ‖OperatorDomain.toL2 Φ₂‖ = 1 ∧
      G.graphIntegral (OperatorDomain.toFormDomain Φ₂) = 0 ∧
      OperatorDomain.schrodingerAction 0 Φ₂ = G.kirchhoffSpectralGap • OperatorDomain.toL2 Φ₂ := by
  obtain ⟨φ₂, hnorm, hint, heig⟩ := exists_kirchhoff_eigvec_one hG
  obtain ⟨Φ₂, ⟨hΦf, hΦa, -⟩, -⟩ :=
    G.existsUnique_operatorDomain_of_isWeakEigenfunction ∅ 0 0 G.kirchhoffSpectralGap heig
  refine ⟨Φ₂, by rw [OperatorDomain.toL2_eq, hΦf, hnorm], by rw [hΦf, hint], ?_⟩
  rwa [OperatorDomain.toL2_eq, hΦf]

/-- **Exact Rayleigh infimum characterization of `kirchhoffSpectralGap`** over the mean-zero
subspace. -/
theorem kirchhoffSpectralGap_eq_sInf_rayleigh [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    G.kirchhoffSpectralGap = sInf { r : ℝ | ∃ φ : G.FormDomain ∅,
      G.graphIntegral φ = 0 ∧ φ ≠ 0 ∧
      r = ‖FormDomain.toDerivL2 φ‖ ^ 2 / ‖FormDomain.toL2 φ‖ ^ 2 } := by
  obtain ⟨φ₂, hφ₂_ne, hφ₂_int, hφ₂_en⟩ := G.exists_kirchhoffSpectralGap_eigenfunction hG
  have hmem : G.kirchhoffSpectralGap ∈ { r : ℝ | ∃ φ : G.FormDomain ∅, G.graphIntegral φ = 0 ∧
      φ ≠ 0 ∧ r = ‖FormDomain.toDerivL2 φ‖ ^ 2 / ‖FormDomain.toL2 φ‖ ^ 2 } :=
    ⟨φ₂, hφ₂_int, hφ₂_ne, by rw [hφ₂_en, mul_div_cancel_right₀ _ (norm_toL2_sq_pos hφ₂_ne).ne']⟩
  have hlb : ∀ r ∈ { r : ℝ | ∃ φ : G.FormDomain ∅, G.graphIntegral φ = 0 ∧ φ ≠ 0 ∧
      r = ‖FormDomain.toDerivL2 φ‖ ^ 2 / ‖FormDomain.toL2 φ‖ ^ 2 }, G.kirchhoffSpectralGap ≤ r := by
    rintro _ ⟨φ, hφ_int, hφ_ne, rfl⟩
    exact (le_div_iff₀ (norm_toL2_sq_pos hφ_ne)).mpr
      (G.kirchhoffSpectralGap_mul_norm_toL2_sq_le hφ_int)
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

end SpectralGapAndPoincare

/-! ### 3. Stampacchia modulus `FormDomain.abs` and nonnegativity cone -/

namespace FormDomain

section AbsDef

variable {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {D : Set V}

private lemma intervalRepresentativeL_abs_eq (e : BEdge) (w : G.EdgeH1 e) :
    G.edgeH1RepMap e (TauCeti.W1p.abs ENNReal.ofNat_ne_top w) =
      ⟨fun t ↦ |G.edgeH1RepMap e w t|, (G.edgeH1RepMap e w).continuous.abs⟩ := by
  rw [edgeH1RepMap_def, TauCeti.W1p.intervalRepresentativeL_eq_iff (G.edgeLen_pos e)]
  filter_upwards [TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top w,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) w] with x h1 h2
  rw [h1, h2]; rfl

private lemma halfEdgeTraceL_abs_h1 (u : G.FormDomain D) {v : V} (h : G.IncidHalfEdge v) :
    G.halfEdgeTraceL h (WithLp.toLp 2 fun e ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 e)) =
      |G.halfEdgeTraceL h u.1| := by
  cases h with
  | outEdge e _ =>
      rw [halfEdgeTraceL_outEdge, halfEdgeTraceL_outEdge]
      exact congrArg (fun f : C(Icc 0 (G.edgeLen e), ℝ) ↦
        f ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩) (intervalRepresentativeL_abs_eq e (u.1 e))
  | inEdge e _ =>
      rw [halfEdgeTraceL_inEdge, halfEdgeTraceL_inEdge]
      exact congrArg (fun f : C(Icc 0 (G.edgeLen e), ℝ) ↦
        f ⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩)
        (intervalRepresentativeL_abs_eq e (u.1 e))
  | ray r _ => exact r.elim

/-- Stampacchia pointwise modulus `|u|` on `G.FormDomain D`, defined edgewise via `TauCeti.W1p.abs`
and preserving vertex continuity and homogeneous Dirichlet conditions. -/
def abs (u : G.FormDomain D) : G.FormDomain D :=
  ⟨WithLp.toLp 2 fun e ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 e),
    mem_formDomainSubmodule_iff.mpr
      ⟨fun v h₁ h₂ ↦ by
         rw [halfEdgeTraceL_abs_h1 u h₁, halfEdgeTraceL_abs_h1 u h₂,
           (mem_formDomainSubmodule_iff.mp u.2).1 v h₁ h₂],
       fun v hv h ↦ by
         rw [halfEdgeTraceL_abs_h1 u h, (mem_formDomainSubmodule_iff.mp u.2).2 v hv h, abs_zero]⟩⟩

/-- Edgewise unfolding of `(FormDomain.abs u).1 e`. -/
lemma abs_apply_edge (u : G.FormDomain D) (e : BEdge) :
    (abs u).1 e = TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 e) := by rfl

/-- Pointwise evaluation of the continuous edge representative of `FormDomain.abs u` on `ℝ`. -/
@[simp, grind =]
theorem edgeRep_abs (u : G.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep (abs u) e x = |edgeRep u e x| := by
  rw [edgeRep_def, edgeRepMap_apply, abs_apply_edge, intervalRepresentativeL_abs_eq]; rfl

/-- Pointwise vertex evaluation of `FormDomain.abs u`. -/
@[simp, grind =]
theorem vertexVal_abs (u : G.FormDomain D) (v : V) : vertexVal (abs u) v = |vertexVal u v| := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne
    rw [vertexVal_eq_halfEdgeTraceL (abs u) h, vertexVal_eq_halfEdgeTraceL u h]
    exact halfEdgeTraceL_abs_h1 u h
  · have hclm : vertexValL (G := G) (D := D) v = 0 := dite_eq_right_of_eq_false (eq_false hne)
    rw [vertexVal_def, vertexVal_def, hclm, zero_apply]; simp

/-- If `edgeRep u e x ≥ 0` on every edge, then `FormDomain.abs u = u`. -/
theorem abs_eq_self_of_nonneg {u : G.FormDomain D}
    (hu : ∀ e, ∀ x ∈ Icc 0 (G.edgeLen e), 0 ≤ edgeRep u e x) : abs u = u := by
  refine injective_toL2 ?_; ext e
  filter_upwards [toL2_ae_eq_edgeRep (abs u) e, toL2_ae_eq_edgeRep u e,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  rw [h1, h2, edgeRep_abs, abs_of_nonneg (hu e x (Ioo_subset_Icc_self hx))]

/-- `FormDomain.abs` is continuous on `G.FormDomain D`. -/
theorem continuous_abs : Continuous (abs (G := G) (D := D)) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 G.EdgeH1).comp (continuous_pi fun e ↦
    (TauCeti.W1p.continuous_abs (p := 2) ENNReal.ofNat_ne_top).comp
      ((PiLp.continuous_apply 2 G.EdgeH1 e).comp continuous_subtype_val))) _

/-- Nonnegativity cone `{u : G.FormDomain D | ∀ e, ∀ x ∈ Icc 0 (G.edgeLen e), 0 ≤ edgeRep u e x}`.
-/
def nonnegCone : Set (G.FormDomain D) :=
  { u : G.FormDomain D | ∀ e, ∀ x ∈ Icc 0 (G.edgeLen e), 0 ≤ edgeRep u e x }

/-- Definitional formula for `FormDomain.nonnegCone`. -/
lemma nonnegCone_def :
    nonnegCone (G := G) (D := D) =
      { u : G.FormDomain D | ∀ e, ∀ x ∈ Icc 0 (G.edgeLen e), 0 ≤ edgeRep u e x } := by rfl

/-- Membership characterization for `FormDomain.nonnegCone`. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {u : G.FormDomain D} :
    u ∈ nonnegCone ↔ ∀ e, ∀ x ∈ Icc 0 (G.edgeLen e), 0 ≤ edgeRep u e x := Iff.rfl

/-- `FormDomain.abs u` always belongs to `FormDomain.nonnegCone`. -/
theorem abs_mem_nonnegCone (u : G.FormDomain D) : abs u ∈ nonnegCone := by
  rw [mem_nonnegCone_iff]; intro e x _; rw [edgeRep_abs]; exact _root_.abs_nonneg _

/-- `FormDomain.nonnegCone` is closed in `G.FormDomain D`. -/
theorem isClosed_nonnegCone : IsClosed (nonnegCone (G := G) (D := D)) := by
  have heq : nonnegCone (G := G) (D := D) =
      ⋂ (e : BEdge) (x : Icc 0 (G.edgeLen e)),
        { u : G.FormDomain D | 0 ≤ (ContinuousMap.evalCLM ℝ x).comp (edgeRepMap e) u } := by
    ext u; simp only [mem_nonnegCone_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
    refine ⟨fun h e x ↦ ?_, fun h e x hx ↦ ?_⟩
    · simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) x.2] using h e x.1 x.2
    · simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) hx] using h e ⟨x, hx⟩
  rw [heq]
  exact isClosed_iInter fun e ↦ isClosed_iInter fun x ↦
    isClosed_Ici.preimage ((ContinuousMap.evalCLM ℝ x).comp (edgeRepMap e)).continuous

end AbsDef

section AbsNorms

variable {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V}

/-- `FormDomain.abs` preserves the $L^2$ norm of `FormDomain.toL2`. -/
@[simp, grind =]
theorem norm_toL2_abs (u : G.FormDomain D) : ‖toL2 (abs u)‖ = ‖toL2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [G.norm_sq_graphL2_eq_sum, G.norm_sq_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ integral_congr_ae ?_
  filter_upwards [toL2_ae_eq_edgeRep (abs u) e, toL2_ae_eq_edgeRep u e] with x h1 h2
  rw [h1, h2, edgeRep_abs, sq_abs]

/-- `FormDomain.abs` preserves the $L^2$ norm of `FormDomain.toDerivL2`. -/
@[simp, grind =]
theorem norm_toDerivL2_abs (u : G.FormDomain D) : ‖toDerivL2 (abs u)‖ = ‖toDerivL2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e)),
      ‖toDerivL2 (abs u) e x‖ = ‖toDerivL2 u e x‖ := by
    filter_upwards [TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top (u.1 e)] with x hx
    rw [toDerivL2_apply, toDerivL2_apply, abs_apply_edge, hx]
  rw [le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.symm.le))]

end AbsNorms

end FormDomain

/-! ### 4. $L^p$ power functional, $C^2$ derivatives, and local Lipschitz bounds -/

section GraphLpPower

variable {V BEdge : Type*}

private lemma integrableOn_continuousOn_Ioo {G : MetricGraph V BEdge Empty} (e : BEdge)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (G.edgeLen e))) :
    IntegrableOn f (Ioo 0 (G.edgeLen e)) volume :=
  (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma continuousOn_rpow {G : MetricGraph V BEdge Empty} {p : ℝ} (hp : 0 ≤ p)
    (u : G.FormDomain ∅) (e : BEdge) :
    ContinuousOn (fun x ↦ |FormDomain.edgeRep u e x| ^ p) (Icc 0 (G.edgeLen e)) :=
  (FormDomain.continuousOn_edgeRep u e).abs.rpow_const fun _ _ ↦ Or.inr hp

private lemma continuousOn_rpow_sub_two_mul {G : MetricGraph V BEdge Empty} {p : ℝ} (hp : 2 < p)
    (u : G.FormDomain ∅) (e : BEdge) :
    ContinuousOn (fun x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep u e x)
      (Icc 0 (G.edgeLen e)) :=
  (continuousOn_rpow (sub_nonneg.mpr hp.le) u e).mul (FormDomain.continuousOn_edgeRep u e)

private lemma integral_sub_sub_const_mul {G : MetricGraph V BEdge Empty} (e : BEdge) (c : ℝ)
    {f₁ f₂ f₃ : ℝ → ℝ} (h₁ : ContinuousOn f₁ (Icc 0 (G.edgeLen e)))
    (h₂ : ContinuousOn f₂ (Icc 0 (G.edgeLen e))) (h₃ : ContinuousOn f₃ (Icc 0 (G.edgeLen e))) :
    (∫ x in Ioo 0 (G.edgeLen e), f₁ x) - (∫ x in Ioo 0 (G.edgeLen e), f₂ x) -
        c * ∫ x in Ioo 0 (G.edgeLen e), f₃ x =
      ∫ x in Ioo 0 (G.edgeLen e), (f₁ x - f₂ x - c * f₃ x) := by
  have hi1 := integrableOn_continuousOn_Ioo e h₁
  have hi2 := integrableOn_continuousOn_Ioo e h₂
  have hi12 : Integrable (fun x ↦ f₁ x - f₂ x) (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    hi1.sub hi2
  rw [← integral_const_mul, ← integral_sub hi1 hi2,
    ← integral_sub hi12 ((integrableOn_continuousOn_Ioo e h₃).const_mul c)]

variable [Fintype BEdge]

/-- Edgewise $L^p$ power functional `u ↦ ∑ e, ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u e x| ^ p` on
`G.FormDomain ∅`. -/
def graphLpPower (G : MetricGraph V BEdge Empty) (p : ℝ) (u : G.FormDomain ∅) : ℝ :=
  ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u e x| ^ p

/-- Definitional formula for `G.graphLpPower`. -/
lemma graphLpPower_def (G : MetricGraph V BEdge Empty) (p : ℝ) (u : G.FormDomain ∅) :
    G.graphLpPower p u =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u e x| ^ p := by rfl

private lemma supNorm_mul_supNorm_le {G : MetricGraph V BEdge Empty} {D : Set V}
    (v w : G.FormDomain D) :
    FormDomain.supNorm v * FormDomain.supNorm w ≤ (G.maxInvEdgeLen + 1) * (‖v‖ * ‖w‖) := by
  have hsq : Real.sqrt (G.maxInvEdgeLen + 1) * Real.sqrt (G.maxInvEdgeLen + 1) =
      G.maxInvEdgeLen + 1 := Real.mul_self_sqrt (by linarith [G.maxInvEdgeLen_nonneg])
  exact (mul_le_mul (FormDomain.supNorm_le_mul_norm v) (FormDomain.supNorm_le_mul_norm w)
    (FormDomain.supNorm_nonneg w) (by positivity)).trans_eq
    (by linear_combination (‖v‖ * ‖w‖) * hsq)

private lemma abs_sum_integral_le {G : MetricGraph V BEdge Empty} {f : BEdge → ℝ → ℝ}
    {C : ℝ} (hf_cont : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e)))
    (hf_bd : ∀ e, ∀ x ∈ Ioo 0 (G.edgeLen e), |f e x| ≤ C) :
    |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x| ≤ C * G.totalLen := by
  rw [totalLen_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae (integrableOn_continuousOn_Ioo e (hf_cont e)).abs
      (integrableOn_const (by simp))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hf_bd e x hx)).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (G.edgeLen_nonneg e), mul_comm]))

private lemma abs_sum_integral_mul_edgeRep_le {G : MetricGraph V BEdge Empty} {f : BEdge → ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf_cont : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e)))
    (hf_bd : ∀ e, ∀ x ∈ Ioo 0 (G.edgeLen e), |f e x| ≤ C) (v : G.FormDomain ∅) :
    |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.edgeRep v e x| ≤
      C * G.totalLen * FormDomain.supNorm v := by
  rw [mul_assoc, mul_comm G.totalLen, ← mul_assoc]
  exact abs_sum_integral_le (fun e ↦ (hf_cont e).mul (FormDomain.continuousOn_edgeRep v e))
    fun e x hx ↦ by
      rw [abs_mul]; exact mul_le_mul (hf_bd e x hx)
        (FormDomain.abs_edgeRep_le_supNorm v e (Ioo_subset_Icc_self hx)) (abs_nonneg _) hC

private lemma abs_sum_integral_mul_edgeRep_mul_edgeRep_le {G : MetricGraph V BEdge Empty}
    {f : BEdge → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e)))
    (hf_bd : ∀ e, ∀ x ∈ Ioo 0 (G.edgeLen e), |f e x| ≤ C) (v w : G.FormDomain ∅) :
    |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        f e x * FormDomain.edgeRep v e x * FormDomain.edgeRep w e x| ≤
      C * G.totalLen * (FormDomain.supNorm v * FormDomain.supNorm w) := by
  rw [mul_assoc, mul_comm G.totalLen, ← mul_assoc]
  exact abs_sum_integral_le
    (fun e ↦ ((hf_cont e).mul (FormDomain.continuousOn_edgeRep v e)).mul
      (FormDomain.continuousOn_edgeRep w e))
    fun e x hx ↦ by
      have hxIcc := Ioo_subset_Icc_self hx; rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul (hf_bd e x hx) (mul_le_mul (FormDomain.abs_edgeRep_le_supNorm v e hxIcc)
        (FormDomain.abs_edgeRep_le_supNorm w e hxIcc) (abs_nonneg _) (FormDomain.supNorm_nonneg v))
        (by positivity) hC

private lemma exists_norm_lt_supNorm_le_one_and_lt {G : MetricGraph V BEdge Empty}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : G.FormDomain ∅, ‖h‖ < δ →
      FormDomain.supNorm h ≤ 1 ∧ FormDomain.supNorm h < δ₀ := by
  let S := Real.sqrt (G.maxInvEdgeLen + 1) + 1
  refine ⟨min S⁻¹ (δ₀ / S), lt_min (by positivity) (div_pos hδ₀ (by positivity)), fun h hh ↦
    ⟨(FormDomain.supNorm_le_mul_norm h).trans ((mul_le_mul (by dsimp [S]; linarith)
        (hh.trans_le (min_le_left _ _)).le (norm_nonneg h) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))),
     (FormDomain.supNorm_le_mul_norm h).trans_lt ((mul_le_mul_of_nonneg_right
        (by dsimp [S]; linarith) (norm_nonneg h)).trans_lt
        ((mul_lt_mul_of_pos_left (hh.trans_le (min_le_right _ _)) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))))⟩⟩

/-- `G.graphLpPower p u` is always nonnegative. -/
theorem graphLpPower_nonneg (G : MetricGraph V BEdge Empty) (p : ℝ) (u : G.FormDomain ∅) :
    0 ≤ G.graphLpPower p u :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- `G.graphLpPower p` is invariant under `FormDomain.abs`. -/
@[simp, grind =] theorem graphLpPower_abs (G : MetricGraph V BEdge Empty) (p : ℝ)
    (u : G.FormDomain ∅) : G.graphLpPower p (FormDomain.abs u) = G.graphLpPower p u := by
  simp only [graphLpPower_def, FormDomain.edgeRep_abs, abs_abs]

/-- Evaluation of `G.graphLpPower p` on constant functions. -/
@[simp, grind =] theorem graphLpPower_constFormDomain (G : MetricGraph V BEdge Empty) (p c : ℝ) :
    G.graphLpPower p (G.constFormDomain c) = |c| ^ p * G.totalLen := by
  rw [graphLpPower_def, totalLen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp_rw [edgeRep_constFormDomain]
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (G.edgeLen_nonneg e), mul_comm]

/-- **Continuity of `graphLpPower` under uniform edgewise convergence**: for `0 < p`, if
`supNorm (u n - u₀) → 0` then `G.graphLpPower p (u n) → G.graphLpPower p u₀`. -/
theorem tendsto_graphLpPower_of_tendsto_supNorm (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 0 < p)
    {u : ℕ → G.FormDomain ∅} {u₀ : G.FormDomain ∅}
    (htend : Tendsto (fun n ↦ FormDomain.supNorm (u n - u₀)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ G.graphLpPower p (u n)) atTop (𝓝 (G.graphLpPower p u₀)) := by
  let M : ℝ := FormDomain.supNorm u₀ + 1
  have hunif : UniformContinuousOn (fun t : ℝ ↦ |t| ^ p) (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε' : ℝ := ε / (G.totalLen + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith [G.totalLen_nonneg])
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (min 1 δ) (lt_min zero_lt_one hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt1 : FormDomain.supNorm (u n - u₀) < min 1 δ := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (FormDomain.supNorm_nonneg _)] at h
  have hsup_le : FormDomain.supNorm (u n) ≤ M := by
    rw [show u n = u₀ + (u n - u₀) by abel]
    exact (FormDomain.supNorm_add_le _ _).trans (by linarith [hlt1.trans_le (min_le_left _ _)])
  have hbd : |G.graphLpPower p (u n) - G.graphLpPower p u₀| ≤ ε' * G.totalLen := by
    rw [graphLpPower_def, graphLpPower_def, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun e _ ↦ (integral_sub
        (integrableOn_continuousOn_Ioo e (continuousOn_rpow hp.le (u n) e))
        (integrableOn_continuousOn_Ioo e (continuousOn_rpow hp.le u₀ e))).symm]
    refine abs_sum_integral_le (fun e ↦ (continuousOn_rpow hp.le (u n) e).sub
      (continuousOn_rpow hp.le u₀ e)) fun e x hx ↦ ?_
    have hxIcc := Ioo_subset_Icc_self hx
    exact (hδ_unif _
      (mem_Icc.mpr (abs_le.mp ((FormDomain.abs_edgeRep_le_supNorm (u n) e hxIcc).trans hsup_le))) _
      (mem_Icc.mpr (abs_le.mp ((FormDomain.abs_edgeRep_le_supNorm u₀ e hxIcc).trans (by linarith))))
      (by rw [Real.dist_eq, ← FormDomain.edgeRep_sub]
          exact (FormDomain.abs_edgeRep_le_supNorm (u n - u₀) e hxIcc).trans_lt
            (hlt1.trans_le (min_le_right _ _)))).le
  rw [Real.dist_eq]
  exact hbd.trans_lt ((mul_lt_mul_of_pos_left (lt_add_one _) hε').trans_eq
    (div_mul_cancel₀ _ (by linarith [G.totalLen_nonneg])))

private lemma abs_rpow_sub_two_mul_self_abs {p : ℝ} (hp : 2 < p) (t : ℝ) :
    |(|t| ^ (p - 2) * t)| = |t| ^ (p - 1) := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_add_one (abs_pos.mpr ht).ne']; ring_nf

private lemma continuous_abs_rpow_sub_two {p : ℝ} (hp : 2 < p) :
    Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)

private lemma hasDerivAt_abs_rpow_sub_two_mul {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ |x| ^ (p - 2) * x) =ᶠ[𝓝 t] fun x : ℝ ↦ -((-x) ^ (p - 1)) := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      rw [abs_of_neg hx, show (-x) ^ (p - 2) * x = -((-x) ^ (p - 2) * (-x)) by ring,
        ← Real.rpow_add_one (neg_pos.mpr hx).ne']; ring_nf
    refine (((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')).comp t
      (hasDerivAt_neg t)).neg.congr_deriv ?_).congr_of_eventuallyEq hev
    rw [abs_of_neg hlt, show p - 1 - 1 = p - 2 by ring]; ring
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope]
    have heq : (fun x : ℝ ↦ slope (fun y ↦ |y| ^ (p - 2) * y) 0 x) =ᶠ[𝓝[≠] 0]
        fun x : ℝ ↦ |x| ^ (p - 2) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, abs_zero, mul_zero, sub_zero, sub_zero, mul_div_cancel_right₀ _ hx]
    have hc := (continuous_abs_rpow_sub_two hp).continuousAt (x := 0)
    rw [ContinuousAt, abs_zero, Real.zero_rpow (by linarith)] at hc
    exact (hc.mono_left nhdsWithin_le_nhds).congr' heq.symm
  · have hev : (fun x : ℝ ↦ |x| ^ (p - 2) * x) =ᶠ[𝓝 t] fun x : ℝ ↦ x ^ (p - 1) := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      rw [abs_of_pos hx, ← Real.rpow_add_one hx.ne']; ring_nf
    refine ((Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_deriv ?_).congr_of_eventuallyEq hev
    rw [abs_of_pos hgt, show p - 1 - 1 = p - 2 by ring]

private lemma abs_rpow_sub_two_mul_sub_le {p M : ℝ} (hp : 2 < p) {s t : ℝ}
    (hs : |s| ≤ M) (ht : |t| ≤ M) :
    |(|s| ^ (p - 2) * s - |t| ^ (p - 2) * t)| ≤ (p - 1) * M ^ (p - 2) * |s - t| := by
  have hbd : ∀ y ∈ Icc (-M) M, ‖(p - 1) * |y| ^ (p - 2)‖ ≤ (p - 1) * M ^ (p - 2) := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hy) (by linarith)) (by linarith)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hasDerivAt_abs_rpow_sub_two_mul hp y).hasDerivWithinAt) hbd
      (mem_Icc.mpr (abs_le.mp ht)) (mem_Icc.mpr (abs_le.mp hs))

private lemma sum_integral_edgeRep_add {G : MetricGraph V BEdge Empty} (f : BEdge → ℝ → ℝ)
    (hf : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e))) (v₁ v₂ : G.FormDomain ∅) :
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.edgeRep (v₁ + v₂) e x) =
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.edgeRep v₁ e x) +
        ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.edgeRep v₂ e x := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hi (v : G.FormDomain ∅) : Integrable (fun x ↦ f e x * FormDomain.edgeRep v e x)
      (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    integrableOn_continuousOn_Ioo e ((hf e).mul (FormDomain.continuousOn_edgeRep v e))
  rw [← integral_add (hi v₁) (hi v₂)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [FormDomain.edgeRep_add]; ring)

private lemma sum_integral_edgeRep_smul {G : MetricGraph V BEdge Empty} (f : BEdge → ℝ → ℝ)
    (c : ℝ) (v : G.FormDomain ∅) :
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.edgeRep (c • v) e x) =
      c * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * FormDomain.edgeRep v e x := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [FormDomain.edgeRep_smul]; ring)

private def lpDerivLinear (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p)
    (u : G.FormDomain ∅) : G.FormDomain ∅ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ p * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep u e x * FormDomain.edgeRep v e x
      map_add' := fun v₁ v₂ ↦ by
        rw [← mul_add, sum_integral_edgeRep_add (fun e x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) *
          FormDomain.edgeRep u e x) (continuousOn_rpow_sub_two_mul hp u)]
      map_smul' := fun c v ↦ by
        simp only [smul_eq_mul, RingHom.id_apply]
        rw [sum_integral_edgeRep_smul (fun e x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) *
          FormDomain.edgeRep u e x)]; ring }
    (p * G.totalLen * Real.sqrt (G.maxInvEdgeLen + 1) * (FormDomain.supNorm u) ^ (p - 1))
    fun v ↦ by
      have hsup_u : 0 ≤ (FormDomain.supNorm u) ^ (p - 1) :=
        Real.rpow_nonneg (FormDomain.supNorm_nonneg u) _
      have h1 := abs_sum_integral_mul_edgeRep_le hsup_u (continuousOn_rpow_sub_two_mul hp u)
        (fun e x hx ↦ by
          rw [abs_rpow_sub_two_mul_self_abs hp]
          exact Real.rpow_le_rpow (abs_nonneg _)
            (FormDomain.abs_edgeRep_le_supNorm u e (Ioo_subset_Icc_self hx)) (by linarith)) v
      change |p * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), _ * FormDomain.edgeRep v e x| ≤ _
      rw [abs_mul, abs_of_pos (by linarith)]
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (FormDomain.supNorm_le_mul_norm v) (mul_nonneg hsup_u G.totalLen_nonneg)))
        (by linarith)).trans_eq (by ring)

/-- First Fréchet derivative map `G.graphLpPowerDeriv p u : G.FormDomain ∅ →L[ℝ] ℝ` of
`G.graphLpPower p` at `u` for `p > 2` (totalized to `0` when `¬ 2 < p`). -/
def graphLpPowerDeriv (G : MetricGraph V BEdge Empty) (p : ℝ) (u : G.FormDomain ∅) :
    G.FormDomain ∅ →L[ℝ] ℝ :=
  if hp : 2 < p then lpDerivLinear G hp u else 0

/-- Evaluation formula for `G.graphLpPowerDeriv p u v` when `2 < p`. -/
@[simp]
theorem graphLpPowerDeriv_apply (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p)
    (u v : G.FormDomain ∅) :
    G.graphLpPowerDeriv p u v = p * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep u e x *
        FormDomain.edgeRep v e x := by
  rw [graphLpPowerDeriv, dite_eq_left_of_eq_true (eq_true hp)]; rfl

private def lpSecondDerivBilin (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p)
    (u : G.FormDomain ∅) : G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ :=
  have hc (v w : G.FormDomain ∅) :
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep v e x *
          FormDomain.edgeRep w e x) =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (|FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep w e x) *
          FormDomain.edgeRep v e x :=
    Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun v w ↦ p * (p - 1) * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep v e x * FormDomain.edgeRep w e x)
      (fun v₁ v₂ w ↦ by
        rw [← mul_add, hc (v₁ + v₂) w, hc v₁ w, hc v₂ w, sum_integral_edgeRep_add
          (fun e x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep w e x)
          (fun e ↦ (continuousOn_rpow (sub_nonneg.mpr hp.le) u e).mul
            (FormDomain.continuousOn_edgeRep w e))])
      (fun c v w ↦ by
        simp only [smul_eq_mul]; rw [hc (c • v) w, hc v w, sum_integral_edgeRep_smul]; ring)
      (fun v w₁ w₂ ↦ by
        rw [← mul_add, sum_integral_edgeRep_add
          (fun e x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep v e x)
          (fun e ↦ (continuousOn_rpow (sub_nonneg.mpr hp.le) u e).mul
            (FormDomain.continuousOn_edgeRep v e))])
      (fun c v w ↦ by
        simp only [smul_eq_mul]
        rw [sum_integral_edgeRep_smul (fun e x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) *
          FormDomain.edgeRep v e x)]; ring))
    (p * (p - 1) * G.totalLen * (G.maxInvEdgeLen + 1) * (FormDomain.supNorm u) ^ (p - 2))
    fun v w ↦ by
      have hsup_u : 0 ≤ (FormDomain.supNorm u) ^ (p - 2) :=
        Real.rpow_nonneg (FormDomain.supNorm_nonneg u) _
      have h1 := abs_sum_integral_mul_edgeRep_mul_edgeRep_le hsup_u
        (continuousOn_rpow (sub_nonneg.mpr hp.le) u)
        (fun e x hx ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _)
            (FormDomain.abs_edgeRep_le_supNorm u e (Ioo_subset_Icc_self hx)) (by linarith)) v w
      change |p * (p - 1) * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        _ * FormDomain.edgeRep v e x * FormDomain.edgeRep w e x| ≤ _
      rw [abs_mul, abs_of_pos (by nlinarith)]
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
        (supNorm_mul_supNorm_le v w) (mul_nonneg hsup_u G.totalLen_nonneg)))
        (by nlinarith)).trans_eq (by ring)

/-- Second Fréchet derivative bilinear form
`G.graphLpPowerSecondDeriv p u : G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ` at `u` for `p > 2`
(totalized to `0` when `¬ 2 < p`). -/
def graphLpPowerSecondDeriv (G : MetricGraph V BEdge Empty) (p : ℝ) (u : G.FormDomain ∅) :
    G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ :=
  if hp : 2 < p then lpSecondDerivBilin G hp u else 0

/-- Evaluation formula for `G.graphLpPowerSecondDeriv p u v w` when `2 < p`. -/
@[simp]
theorem graphLpPowerSecondDeriv_apply (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p)
    (u v w : G.FormDomain ∅) :
    G.graphLpPowerSecondDeriv p u v w = p * (p - 1) * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep v e x *
        FormDomain.edgeRep w e x := by
  rw [graphLpPowerSecondDeriv, dite_eq_left_of_eq_true (eq_true hp)]; rfl

private lemma abs_taylor1_le_of_deriv_sub_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') {a δ C : ℝ}
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, |f' (a + t * δ) - f' a| ≤ C) :
    |f (a + δ) - f a - f' a * δ| ≤ C * |δ| := by
  have hψ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ f (a + s * δ) - s * f' a * δ)
      ((f' (a + t * δ) - f' a) * δ) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + s * δ) δ t := by
      simpa using ((hasDerivAt_id t).mul_const δ).const_add a
    have h2 : HasDerivAt (fun s : ℝ ↦ s * (f' a * δ)) (f' a * δ) t := by
      simpa using (hasDerivAt_id t).mul_const (f' a * δ)
    exact (((hf (a + t * δ)).comp t hlin).sub (by simpa only [mul_assoc] using h2)).congr_deriv
      (by ring)
  have hcont : Continuous (fun t : ℝ ↦ (f' (a + t * δ) - f' a) * δ) :=
    ((hf'.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
      continuous_const).mul continuous_const
  have hftc : f (a + δ) - f a - f' a * δ = ∫ t in (0 : ℝ)..1, (f' (a + t * δ) - f' a) * δ := by
    simpa only [one_mul, zero_mul, add_zero, sub_zero, sub_sub, add_comm (f' a * δ)] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hcont.intervalIntegrable 0 1)).symm
  rw [hftc, intervalIntegral.integral_of_le zero_le_one]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae (g := fun _ ↦ C * |δ|)
      (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
      (integrableOn_const (by simp)) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        dsimp only; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd t (Ioc_subset_Icc_self ht)) (abs_nonneg _))).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]))

private lemma opNorm_graphLpPowerDeriv_sub_le_of_pointwise {G : MetricGraph V BEdge Empty}
    {p C : ℝ} (hp : 2 < p) (hC : 0 ≤ C) {u₁ u₂ : G.FormDomain ∅}
    (hbd : ∀ e, ∀ x ∈ Ioo 0 (G.edgeLen e),
      |(|FormDomain.edgeRep u₁ e x| ^ (p - 2) * FormDomain.edgeRep u₁ e x -
        |FormDomain.edgeRep u₂ e x| ^ (p - 2) * FormDomain.edgeRep u₂ e x)| ≤ C) :
    ‖G.graphLpPowerDeriv p u₁ - G.graphLpPowerDeriv p u₂‖ ≤
      p * C * G.totalLen * Real.sqrt (G.maxInvEdgeLen + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) G.totalLen_nonneg)
      (Real.sqrt_nonneg _)) fun v ↦ ?_
  change |G.graphLpPowerDeriv p u₁ v - G.graphLpPowerDeriv p u₂ v| ≤ _
  rw [graphLpPowerDeriv_apply G hp, graphLpPowerDeriv_apply G hp, ← mul_sub, abs_mul,
    abs_of_pos (by linarith)]
  have hsplit : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u₁ e x| ^ (p - 2) *
        FormDomain.edgeRep u₁ e x * FormDomain.edgeRep v e x) -
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u₂ e x| ^ (p - 2) *
        FormDomain.edgeRep u₂ e x * FormDomain.edgeRep v e x) =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (|FormDomain.edgeRep u₁ e x| ^ (p - 2) * FormDomain.edgeRep u₁ e x -
          |FormDomain.edgeRep u₂ e x| ^ (p - 2) * FormDomain.edgeRep u₂ e x) *
          FormDomain.edgeRep v e x := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hi (z : G.FormDomain ∅) : Integrable (fun x ↦ |FormDomain.edgeRep z e x| ^ (p - 2) *
        FormDomain.edgeRep z e x * FormDomain.edgeRep v e x)
        (volume.restrict (Ioo 0 (G.edgeLen e))) := integrableOn_continuousOn_Ioo e
      ((continuousOn_rpow_sub_two_mul hp z e).mul (FormDomain.continuousOn_edgeRep v e))
    rw [← integral_sub (hi u₁) (hi u₂)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hsplit]
  have hsum := abs_sum_integral_mul_edgeRep_le hC
    (fun e ↦ (continuousOn_rpow_sub_two_mul hp u₁ e).sub (continuousOn_rpow_sub_two_mul hp u₂ e))
    hbd v
  exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
    (FormDomain.supNorm_le_mul_norm v) (mul_nonneg hC G.totalLen_nonneg))) (by linarith)).trans_eq
    (by ring)

private lemma opNorm_graphLpPowerSecondDeriv_sub_le_of_pointwise {G : MetricGraph V BEdge Empty}
    {p C : ℝ} (hp : 2 < p) (hC : 0 ≤ C) {u₁ u₂ : G.FormDomain ∅}
    (hbd : ∀ e, ∀ x ∈ Ioo 0 (G.edgeLen e),
      |(|FormDomain.edgeRep u₁ e x| ^ (p - 2) - |FormDomain.edgeRep u₂ e x| ^ (p - 2))| ≤ C) :
    ‖G.graphLpPowerSecondDeriv p u₁ - G.graphLpPowerSecondDeriv p u₂‖ ≤
      p * (p - 1) * C * G.totalLen * (G.maxInvEdgeLen + 1) := by
  have hnn : 0 ≤ p * (p - 1) * C * G.totalLen * (G.maxInvEdgeLen + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith) hC) G.totalLen_nonneg)
      (by linarith [G.maxInvEdgeLen_nonneg])
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnn (norm_nonneg v)) fun w ↦ ?_
  change |G.graphLpPowerSecondDeriv p u₁ v w - G.graphLpPowerSecondDeriv p u₂ v w| ≤ _
  rw [graphLpPowerSecondDeriv_apply G hp, graphLpPowerSecondDeriv_apply G hp, ← mul_sub, abs_mul,
    abs_of_pos (by nlinarith)]
  have hsplit : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u₁ e x| ^ (p - 2) *
        FormDomain.edgeRep v e x * FormDomain.edgeRep w e x) -
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u₂ e x| ^ (p - 2) *
        FormDomain.edgeRep v e x * FormDomain.edgeRep w e x) =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (|FormDomain.edgeRep u₁ e x| ^ (p - 2) - |FormDomain.edgeRep u₂ e x| ^ (p - 2)) *
          FormDomain.edgeRep v e x * FormDomain.edgeRep w e x := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hi (z : G.FormDomain ∅) : Integrable (fun x ↦ |FormDomain.edgeRep z e x| ^ (p - 2) *
        FormDomain.edgeRep v e x * FormDomain.edgeRep w e x)
        (volume.restrict (Ioo 0 (G.edgeLen e))) := integrableOn_continuousOn_Ioo e
      (((continuousOn_rpow (sub_nonneg.mpr hp.le) z e).mul
        (FormDomain.continuousOn_edgeRep v e)).mul (FormDomain.continuousOn_edgeRep w e))
    rw [← integral_sub (hi u₁) (hi u₂)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hsplit]
  have hsum := abs_sum_integral_mul_edgeRep_mul_edgeRep_le hC
    (fun e ↦ (continuousOn_rpow (sub_nonneg.mpr hp.le) u₁ e).sub
      (continuousOn_rpow (sub_nonneg.mpr hp.le) u₂ e)) hbd v w
  exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
    (supNorm_mul_supNorm_le v w) (mul_nonneg hC G.totalLen_nonneg))) (by nlinarith)).trans_eq
    (by ring)

/-- **First Fréchet differentiability of `G.graphLpPower p`** for `2 < p`. -/
theorem hasFDerivAt_graphLpPower (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p)
    (u : G.FormDomain ∅) : HasFDerivAt (G.graphLpPower p) (G.graphLpPowerDeriv p u) u := by
  let M : ℝ := FormDomain.supNorm u + 1
  have hM : 0 ≤ M := by linarith [FormDomain.supNorm_nonneg u]
  let C : ℝ := p * (p - 1) * M ^ (p - 2) * G.totalLen * (G.maxInvEdgeLen + 1)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith)
    (Real.rpow_nonneg hM _)) G.totalLen_nonneg) (by linarith [G.maxInvEdgeLen_nonneg])
  have hscalar {a δ : ℝ} (ha : |a| ≤ M) (haδ : |a + δ| ≤ M) :
      |(|a + δ| ^ p - |a| ^ p - p * |a| ^ (p - 2) * a * δ)| ≤
        p * (p - 1) * M ^ (p - 2) * δ ^ 2 := by
    have h1 := abs_taylor1_le_of_deriv_sub_le (f := fun x : ℝ ↦ |x| ^ p)
      (f' := fun x : ℝ ↦ p * (|x| ^ (p - 2) * x))
      (fun x ↦ (hasDerivAt_abs_rpow x (by linarith : 1 < p)).congr_deriv (by ring))
      (((continuous_abs_rpow_sub_two hp).mul continuous_id).const_mul p) (a := a) (δ := δ)
      (C := p * (p - 1) * M ^ (p - 2) * |δ|) fun t ht ↦ by
        have hm_at : |a + t * δ| ≤ M := by
          rw [show a + t * δ = (1 - t) * a + t * (a + δ) by ring]
          exact ((abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1])).trans
            ((add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left haδ ht.1)).trans_eq (by ring))
        rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
        refine (mul_le_mul_of_nonneg_left (abs_rpow_sub_two_mul_sub_le hp hm_at ha)
          (by linarith)).trans ?_
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) ht.2)
          (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))) (by linarith)).trans_eq (by ring)
    have hsq : |δ| * |δ| = δ ^ 2 := by rw [← sq, sq_abs]
    rw [← mul_assoc p] at h1
    exact h1.trans_eq (by linear_combination p * (p - 1) * M ^ (p - 2) * hsq)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₀, hδ₀, hδ_lt⟩ := exists_norm_lt_supNorm_le_one_and_lt (G := G) zero_lt_one
  have hCp : 0 < C + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : G.FormDomain ∅) (lt_min hδ₀ (div_pos hc hCp))] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 := (hδ_lt h (hh.trans_le (min_le_left _ _))).1
  have hsup_uh : FormDomain.supNorm (u + h) ≤ M :=
    (FormDomain.supNorm_add_le u h).trans (by linarith)
  have hbound : ‖G.graphLpPower p (u + h) - G.graphLpPower p u - G.graphLpPowerDeriv p u h‖ ≤
      C * ‖h‖ ^ 2 := by
    rw [Real.norm_eq_abs, graphLpPower_def, graphLpPower_def, graphLpPowerDeriv_apply G hp]
    have hdiff : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep (u + h) e x| ^ p) -
        (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u e x| ^ p) -
        p * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u e x| ^ (p - 2) *
          FormDomain.edgeRep u e x * FormDomain.edgeRep h e x =
        ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), (|FormDomain.edgeRep u e x +
          FormDomain.edgeRep h e x| ^ p - |FormDomain.edgeRep u e x| ^ p -
          p * |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep u e x *
            FormDomain.edgeRep h e x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [integral_sub_sub_const_mul e p (f₃ := fun x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) *
        FormDomain.edgeRep u e x * FormDomain.edgeRep h e x)
        (continuousOn_rpow (by linarith : 0 ≤ p) (u + h) e)
        (continuousOn_rpow (by linarith : 0 ≤ p) u e)
        ((continuousOn_rpow_sub_two_mul hp u e).mul (FormDomain.continuousOn_edgeRep h e))]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [FormDomain.edgeRep_add]; ring)
    rw [hdiff]
    have hint_le := abs_sum_integral_le
      (fun e ↦ (((((FormDomain.continuousOn_edgeRep u e).add
        (FormDomain.continuousOn_edgeRep h e)).abs.rpow_const fun _ _ ↦
          Or.inr (by linarith : 0 ≤ p)).sub (continuousOn_rpow (by linarith : 0 ≤ p) u e)).sub
        ((((continuousOn_rpow (sub_nonneg.mpr hp.le) u e).const_mul p).mul
          (FormDomain.continuousOn_edgeRep u e)).mul (FormDomain.continuousOn_edgeRep h e))))
      (C := p * (p - 1) * M ^ (p - 2) * (FormDomain.supNorm h) ^ 2) fun e x hx ↦ by
        have hxIcc := Ioo_subset_Icc_self hx
        have hsqh : (FormDomain.edgeRep h e x) ^ 2 ≤ (FormDomain.supNorm h) ^ 2 :=
          sq_le_sq.mpr ((FormDomain.abs_edgeRep_le_supNorm h e hxIcc).trans_eq
            (abs_of_nonneg (FormDomain.supNorm_nonneg h)).symm)
        exact (hscalar ((FormDomain.abs_edgeRep_le_supNorm u e hxIcc).trans (by linarith))
          (by rw [← FormDomain.edgeRep_add]
              exact (FormDomain.abs_edgeRep_le_supNorm (u + h) e hxIcc).trans hsup_uh)).trans
          (mul_le_mul_of_nonneg_left hsqh (mul_nonneg (by nlinarith) (Real.rpow_nonneg hM _)))
    have hsup_sq : (FormDomain.supNorm h) ^ 2 ≤ (G.maxInvEdgeLen + 1) * ‖h‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (FormDomain.supNorm_nonneg h)
        (FormDomain.supNorm_le_mul_norm h) 2
      rwa [mul_pow, Real.sq_sqrt (by linarith [G.maxInvEdgeLen_nonneg])] at hsq
    exact (hint_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup_sq
      (mul_nonneg (by nlinarith) (Real.rpow_nonneg hM _))) G.totalLen_nonneg)).trans_eq (by ring)
  exact hbound.trans ((by ring : C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖).trans_le
    (mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith)
      (hh.trans_le (min_le_right _ _)).le (norm_nonneg h) hCp.le).trans_eq
      (mul_div_cancel₀ _ hCp.ne')) (norm_nonneg h)))

/-- **Second Fréchet differentiability (`HasFDerivAt` of `graphLpPowerDeriv`)** for `2 < p`. -/
theorem hasFDerivAt_graphLpPowerDeriv (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p)
    (u : G.FormDomain ∅) :
    HasFDerivAt (G.graphLpPowerDeriv p) (G.graphLpPowerSecondDeriv p u) u := by
  let M : ℝ := FormDomain.supNorm u + 1
  have hg_cont : Continuous (fun t : ℝ ↦ (p - 1) * |t| ^ (p - 2)) :=
    (continuous_abs_rpow_sub_two hp).const_mul (p - 1)
  have hunif : UniformContinuousOn (fun t : ℝ ↦ (p - 1) * |t| ^ (p - 2)) (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let K : ℝ := p * G.totalLen * (G.maxInvEdgeLen + 1) + 1
  have hK : 0 < K := by
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) G.totalLen_nonneg)
      (by linarith [G.maxInvEdgeLen_nonneg] : 0 ≤ G.maxInvEdgeLen + 1)
    linarith
  let ε' : ℝ := ε / K
  have hε' : 0 < ε' := div_pos hε hK
  obtain ⟨δ₀, hδ₀, hδ₀_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
  obtain ⟨δ, hδ, hδ_prop⟩ := exists_norm_lt_supNorm_le_one_and_lt (G := G) hδ₀
  filter_upwards [Metric.ball_mem_nhds (0 : G.FormDomain ∅) hδ] with h hh
  obtain ⟨hh1, hhδ⟩ := hδ_prop h (mem_ball_zero_iff.mp hh)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg h)) fun w ↦ ?_
  change |G.graphLpPowerDeriv p (u + h) w - G.graphLpPowerDeriv p u w -
    G.graphLpPowerSecondDeriv p u h w| ≤ ε * ‖h‖ * ‖w‖
  rw [graphLpPowerDeriv_apply G hp, graphLpPowerDeriv_apply G hp,
    graphLpPowerSecondDeriv_apply G hp, mul_assoc p (p - 1), ← mul_sub, ← mul_sub, abs_mul,
    abs_of_pos (by linarith)]
  have hdiff : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        |FormDomain.edgeRep (u + h) e x| ^ (p - 2) * FormDomain.edgeRep (u + h) e x *
          FormDomain.edgeRep w e x) -
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u e x| ^ (p - 2) *
        FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) -
      (p - 1) * ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |FormDomain.edgeRep u e x| ^ (p - 2) *
        FormDomain.edgeRep h e x * FormDomain.edgeRep w e x =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (|FormDomain.edgeRep u e x + FormDomain.edgeRep h e x| ^ (p - 2) *
          (FormDomain.edgeRep u e x + FormDomain.edgeRep h e x) -
          |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep u e x -
          (p - 1) * |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep h e x) *
          FormDomain.edgeRep w e x := by
    rw [Finset.mul_sum (a := p - 1), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [integral_sub_sub_const_mul e (p - 1)
      (f₁ := fun x ↦ |FormDomain.edgeRep (u + h) e x| ^ (p - 2) * FormDomain.edgeRep (u + h) e x *
        FormDomain.edgeRep w e x)
      (f₂ := fun x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep u e x *
        FormDomain.edgeRep w e x)
      (f₃ := fun x ↦ |FormDomain.edgeRep u e x| ^ (p - 2) * FormDomain.edgeRep h e x *
        FormDomain.edgeRep w e x)
      ((continuousOn_rpow_sub_two_mul hp (u + h) e).mul (FormDomain.continuousOn_edgeRep w e))
      ((continuousOn_rpow_sub_two_mul hp u e).mul (FormDomain.continuousOn_edgeRep w e))
      (((continuousOn_rpow (sub_nonneg.mpr hp.le) u e).mul
        (FormDomain.continuousOn_edgeRep h e)).mul (FormDomain.continuousOn_edgeRep w e))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [FormDomain.edgeRep_add]; ring)
  rw [hdiff]
  have hsum := abs_sum_integral_mul_edgeRep_le (mul_nonneg hε'.le (FormDomain.supNorm_nonneg h))
    (fun e ↦ (((continuousOn_rpow_sub_two_mul hp (u + h) e).congr fun x _ ↦ by
      rw [FormDomain.edgeRep_add]).sub (continuousOn_rpow_sub_two_mul hp u e)).sub
      (((continuousOn_rpow (sub_nonneg.mpr hp.le) u e).const_mul (p - 1)).mul
        (FormDomain.continuousOn_edgeRep h e)))
    (fun e x hx ↦ by
      have hxIcc := Ioo_subset_Icc_self hx
      have ha := FormDomain.abs_edgeRep_le_supNorm u e hxIcc
      have hb := FormDomain.abs_edgeRep_le_supNorm h e hxIcc
      refine (abs_taylor1_le_of_deriv_sub_le (hasDerivAt_abs_rpow_sub_two_mul hp) hg_cont
        fun t ht ↦ ?_).trans (mul_le_mul_of_nonneg_left hb hε'.le)
      have hm2 : FormDomain.edgeRep u e x + t * FormDomain.edgeRep h e x ∈ Icc (-M) M := by
        rw [mem_Icc, ← abs_le]
        exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg ht.1])).trans
          ((add_le_add ha (mul_le_mul ht.2 (hb.trans hh1) (abs_nonneg _) zero_le_one)).trans_eq
            (by dsimp [M]; ring))
      exact (hδ₀_unif _ hm2 _ (mem_Icc.mpr (abs_le.mp (ha.trans (by linarith)))) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hb.trans_lt hhδ))).le) w
  calc
    p * |∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), _ * FormDomain.edgeRep w e x|
      ≤ p * (ε' * FormDomain.supNorm h * G.totalLen * FormDomain.supNorm w) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ (p * G.totalLen * (G.maxInvEdgeLen + 1)) * ε' * ‖h‖ * ‖w‖ := by
        rw [show p * (ε' * FormDomain.supNorm h * G.totalLen * FormDomain.supNorm w) =
          p * G.totalLen * ε' * (FormDomain.supNorm h * FormDomain.supNorm w) by ring]
        exact (mul_le_mul_of_nonneg_left (supNorm_mul_supNorm_le h w)
          (mul_nonneg (mul_nonneg (by linarith) G.totalLen_nonneg) hε'.le)).trans_eq (by ring)
    _ ≤ (K * ε') * ‖h‖ * ‖w‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hε'.le) (norm_nonneg h)) (norm_nonneg w)
    _ = ε * ‖h‖ * ‖w‖ := by dsimp [ε']; rw [mul_div_cancel₀ _ hK.ne']

/-- Continuity of `G.graphLpPowerSecondDeriv p` on `G.FormDomain ∅` for `2 < p`. -/
theorem continuous_graphLpPowerSecondDeriv (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p) :
    Continuous (G.graphLpPowerSecondDeriv p) := by
  rw [continuous_iff_continuousAt]; intro u₀
  let M : ℝ := FormDomain.supNorm u₀ + 1
  have hunif : UniformContinuousOn (fun t : ℝ ↦ |t| ^ (p - 2)) (Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_abs_rpow_sub_two hp).continuousOn
  rw [Metric.continuousAt_iff]; intro ε hε
  let K : ℝ := p * (p - 1) * G.totalLen * (G.maxInvEdgeLen + 1) + 1
  have hK : 0 < K := by
    have := mul_nonneg (mul_nonneg (by nlinarith : 0 ≤ p * (p - 1)) G.totalLen_nonneg)
      (by linarith [G.maxInvEdgeLen_nonneg] : 0 ≤ G.maxInvEdgeLen + 1)
    linarith
  let ε' : ℝ := ε / K
  have hε' : 0 < ε' := div_pos hε hK
  obtain ⟨δ₀, hδ₀, hδ₀_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
  obtain ⟨δ, hδ, hδ_prop⟩ := exists_norm_lt_supNorm_le_one_and_lt (G := G) hδ₀
  refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  obtain ⟨hdiff1, hdiffδ⟩ := hδ_prop (u - u₀) hu
  have hsup_u : FormDomain.supNorm u ≤ M := by
    rw [show u = u₀ + (u - u₀) by abel]
    exact (FormDomain.supNorm_add_le _ _).trans (by linarith)
  have hnorm_lt := opNorm_graphLpPowerSecondDeriv_sub_le_of_pointwise hp hε'.le (u₁ := u) (u₂ := u₀)
    fun e x hx ↦ by
      have hxIcc := Ioo_subset_Icc_self hx
      have hm2 : FormDomain.edgeRep u₀ e x ∈ Icc (-M) M :=
        mem_Icc.mpr (abs_le.mp ((FormDomain.abs_edgeRep_le_supNorm u₀ e hxIcc).trans (by linarith)))
      exact (hδ₀_unif _
        (mem_Icc.mpr (abs_le.mp ((FormDomain.abs_edgeRep_le_supNorm u e hxIcc).trans hsup_u))) _ hm2
        (by rw [Real.dist_eq, ← FormDomain.edgeRep_sub]
            exact (FormDomain.abs_edgeRep_le_supNorm (u - u₀) e hxIcc).trans_lt hdiffδ)).le
  calc
    ‖G.graphLpPowerSecondDeriv p u - G.graphLpPowerSecondDeriv p u₀‖
      ≤ (p * (p - 1) * G.totalLen * (G.maxInvEdgeLen + 1)) * ε' := hnorm_lt.trans_eq (by ring)
    _ < K * ε' := mul_lt_mul_of_pos_right (by linarith) hε'
    _ = ε := mul_div_cancel₀ _ hK.ne'

/-- **`C^2` regularity of `G.graphLpPower p`** on `G.FormDomain ∅` for all `p > 2`. -/
theorem contDiff_two_graphLpPower (G : MetricGraph V BEdge Empty) {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (G.graphLpPower p) := by
  have hfderiv1 : fderiv ℝ (G.graphLpPower p) = G.graphLpPowerDeriv p :=
    funext fun u ↦ (G.hasFDerivAt_graphLpPower hp u).fderiv
  have hfderiv2 : fderiv ℝ (G.graphLpPowerDeriv p) = G.graphLpPowerSecondDeriv p :=
    funext fun u ↦ (G.hasFDerivAt_graphLpPowerDeriv hp u).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun u ↦ (G.hasFDerivAt_graphLpPower hp u).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [hfderiv1, contDiff_one_iff_fderiv]
  exact ⟨fun u ↦ (G.hasFDerivAt_graphLpPowerDeriv hp u).differentiableAt,
    hfderiv2 ▸ G.continuous_graphLpPowerSecondDeriv hp⟩

/-- Explicit Lipschitz bound for `G.graphLpPowerDeriv p` on bounded balls `‖u‖ ≤ R` (`p > 2`). -/
theorem norm_graphLpPowerDeriv_sub_le (G : MetricGraph V BEdge Empty) {p R : ℝ} (hp : 2 < p)
    {u₁ u₂ : G.FormDomain ∅} (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) :
    ‖G.graphLpPowerDeriv p u₁ - G.graphLpPowerDeriv p u₂‖ ≤
      p * (p - 1) * (Real.sqrt (G.maxInvEdgeLen + 1) * R) ^ (p - 2) *
        G.totalLen * (G.maxInvEdgeLen + 1) * ‖u₁ - u₂‖ := by
  have hR : 0 ≤ R := (norm_nonneg u₁).trans hu₁
  let M : ℝ := Real.sqrt (G.maxInvEdgeLen + 1) * R
  have hC1 : 0 ≤ (p - 1) * M ^ (p - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have h1 := opNorm_graphLpPowerDeriv_sub_le_of_pointwise hp
    (mul_nonneg hC1 (FormDomain.supNorm_nonneg (u₁ - u₂))) (u₁ := u₁) (u₂ := u₂) fun e x hx ↦ by
      have hxIcc := Ioo_subset_Icc_self hx
      refine (abs_rpow_sub_two_mul_sub_le hp
        ((FormDomain.abs_edgeRep_le_supNorm u₁ e hxIcc).trans
          ((FormDomain.supNorm_le_mul_norm u₁).trans
            (mul_le_mul_of_nonneg_left hu₁ (Real.sqrt_nonneg _))))
        ((FormDomain.abs_edgeRep_le_supNorm u₂ e hxIcc).trans
          ((FormDomain.supNorm_le_mul_norm u₂).trans
            (mul_le_mul_of_nonneg_left hu₂ (Real.sqrt_nonneg _))))).trans ?_
      rw [← FormDomain.edgeRep_sub]
      exact mul_le_mul_of_nonneg_left (FormDomain.abs_edgeRep_le_supNorm (u₁ - u₂) e hxIcc) hC1
  have hsq : Real.sqrt (G.maxInvEdgeLen + 1) * Real.sqrt (G.maxInvEdgeLen + 1) =
      G.maxInvEdgeLen + 1 := Real.mul_self_sqrt (by linarith [G.maxInvEdgeLen_nonneg])
  exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (FormDomain.supNorm_le_mul_norm (u₁ - u₂)) hC1) (by linarith))
    G.totalLen_nonneg) (Real.sqrt_nonneg _))).trans_eq
    (by linear_combination p * (p - 1) * M ^ (p - 2) * G.totalLen * ‖u₁ - u₂‖ * hsq)

/-- Local Lipschitz (`α = 1`) continuity of `G.graphLpPowerDeriv p` on `Metric.closedBall 0 R` for
`2 < p`. -/
theorem lipschitzOnWith_graphLpPowerDeriv_closedBall (G : MetricGraph V BEdge Empty)
    {p : ℝ} (hp : 2 < p) (R : ℝ) :
    LipschitzOnWith
      (Real.toNNReal (p * (p - 1) * (Real.sqrt (G.maxInvEdgeLen + 1) * R) ^ (p - 2) *
        G.totalLen * (G.maxInvEdgeLen + 1)))
      (G.graphLpPowerDeriv p) (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro u₁ hu₁ u₂ hu₂
  rw [mem_closedBall_zero_iff] at hu₁ hu₂; rw [dist_eq_norm, dist_eq_norm]
  have hR : 0 ≤ R := (norm_nonneg u₁).trans hu₁
  rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith)
    (Real.rpow_nonneg (by positivity) _)) G.totalLen_nonneg)
    (by linarith [G.maxInvEdgeLen_nonneg]))]
  exact G.norm_graphLpPowerDeriv_sub_le hp hu₁ hu₂

private lemma abs_rpow_sub_two_sub_le {p M : ℝ} (hp : 3 ≤ p) (hM : 0 ≤ M)
    {s t : ℝ} (hs : |s| ≤ M) (ht : |t| ≤ M) :
    |(|s| ^ (p - 2) - |t| ^ (p - 2))| ≤ (p - 2) * M ^ (p - 3) * |s - t| := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · norm_num; exact abs_abs_sub_abs_le_abs_sub s t
  · have hbd : ∀ y ∈ Icc (-M) M, ‖(p - 2) * |y| ^ (p - 4) * y‖ ≤ (p - 2) * M ^ (p - 3) := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [abs_zero, mul_zero]; exact mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
      · rw [mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hy0).ne', show p - 4 + 1 = p - 3 by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hy) (by linarith)) (by linarith)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ ↦ ((hasDerivAt_abs_rpow y (by linarith : 1 < p - 2)).congr_deriv
          (by rw [show p - 2 - 2 = p - 4 by ring])).hasDerivWithinAt) hbd
        (mem_Icc.mpr (abs_le.mp ht)) (mem_Icc.mpr (abs_le.mp hs))

/-- Explicit Lipschitz bound for `G.graphLpPowerSecondDeriv p` on bounded balls `‖u‖ ≤ R` for
`3 ≤ p`. -/
theorem norm_graphLpPowerSecondDeriv_sub_le (G : MetricGraph V BEdge Empty) {p R : ℝ} (hp : 3 ≤ p)
    {u₁ u₂ : G.FormDomain ∅} (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) :
    ‖G.graphLpPowerSecondDeriv p u₁ - G.graphLpPowerSecondDeriv p u₂‖ ≤
      p * (p - 1) * (p - 2) * (Real.sqrt (G.maxInvEdgeLen + 1) * R) ^ (p - 3) *
        G.totalLen * Real.sqrt (G.maxInvEdgeLen + 1) * (G.maxInvEdgeLen + 1) * ‖u₁ - u₂‖ := by
  have hR : 0 ≤ R := (norm_nonneg u₁).trans hu₁
  let M : ℝ := Real.sqrt (G.maxInvEdgeLen + 1) * R
  have hM : 0 ≤ M := by positivity
  have hC2 : 0 ≤ (p - 2) * M ^ (p - 3) := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
  have h1 := opNorm_graphLpPowerSecondDeriv_sub_le_of_pointwise (by linarith : 2 < p)
    (mul_nonneg hC2 (FormDomain.supNorm_nonneg (u₁ - u₂))) (u₁ := u₁) (u₂ := u₂) fun e x hx ↦ by
      have hxIcc := Ioo_subset_Icc_self hx
      refine (abs_rpow_sub_two_sub_le hp hM
        ((FormDomain.abs_edgeRep_le_supNorm u₁ e hxIcc).trans
          ((FormDomain.supNorm_le_mul_norm u₁).trans
            (mul_le_mul_of_nonneg_left hu₁ (Real.sqrt_nonneg _))))
        ((FormDomain.abs_edgeRep_le_supNorm u₂ e hxIcc).trans
          ((FormDomain.supNorm_le_mul_norm u₂).trans
            (mul_le_mul_of_nonneg_left hu₂ (Real.sqrt_nonneg _))))).trans ?_
      rw [← FormDomain.edgeRep_sub]
      exact mul_le_mul_of_nonneg_left (FormDomain.abs_edgeRep_le_supNorm (u₁ - u₂) e hxIcc) hC2
  exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (FormDomain.supNorm_le_mul_norm (u₁ - u₂)) hC2)
    (mul_nonneg (by linarith) (by linarith))) G.totalLen_nonneg)
    (by linarith [G.maxInvEdgeLen_nonneg]))).trans_eq (by ring)

/-- Local Lipschitz (`α = 1`) continuity of `G.graphLpPowerSecondDeriv p` on
`Metric.closedBall 0 R` for `3 ≤ p`. -/
theorem lipschitzOnWith_graphLpPowerSecondDeriv_closedBall (G : MetricGraph V BEdge Empty)
    {p : ℝ} (hp : 3 ≤ p) (R : ℝ) :
    LipschitzOnWith
      (Real.toNNReal (p * (p - 1) * (p - 2) * (Real.sqrt (G.maxInvEdgeLen + 1) * R) ^ (p - 3) *
        G.totalLen * Real.sqrt (G.maxInvEdgeLen + 1) * (G.maxInvEdgeLen + 1)))
      (G.graphLpPowerSecondDeriv p) (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro u₁ hu₁ u₂ hu₂
  rw [mem_closedBall_zero_iff] at hu₁ hu₂; rw [dist_eq_norm, dist_eq_norm]
  have hR : 0 ≤ R := (norm_nonneg u₁).trans hu₁
  have hnn : 0 ≤ p * (p - 1) * (p - 2) * (Real.sqrt (G.maxInvEdgeLen + 1) * R) ^ (p - 3) *
      G.totalLen * Real.sqrt (G.maxInvEdgeLen + 1) * (G.maxInvEdgeLen + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith) (by linarith)) (by linarith)) (Real.rpow_nonneg (by positivity) _))
      G.totalLen_nonneg) (Real.sqrt_nonneg _)) (by linarith [G.maxInvEdgeLen_nonneg])
  rw [Real.coe_toNNReal _ hnn]; exact G.norm_graphLpPowerSecondDeriv_sub_le hp hu₁ hu₂

end GraphLpPower

/-! ### 5. Concrete nontrivial witnesses on `segmentGraph 1 zero_lt_one` -/

section Witnesses

/-- Concrete spectral-gap witness: `0 < (segmentGraph 1 zero_lt_one).kirchhoffSpectralGap`. -/
theorem segmentGraph_kirchhoffSpectralGap_pos :
    0 < (segmentGraph 1 zero_lt_one).kirchhoffSpectralGap :=
  kirchhoffSpectralGap_pos (isConnected_segmentGraph 1 zero_lt_one)

/-- Bundled nontrivial witness on `G := segmentGraph 1 zero_lt_one` for every `p > 2`:
spectral gap positivity, sign-changing mean-zero function `x ↦ x - 1 / 2`, non-vacuity of
`FormDomain.abs` and `FormDomain.nonnegCone`, Poincaré inequality, and positive `graphLpPower`. -/
theorem exists_segmentGraph_kirchhoffPoincare_witnesses {p : ℝ} (hp : 2 < p) :
    let G := segmentGraph 1 zero_lt_one
    0 < G.kirchhoffSpectralGap ∧
    ∃ u : G.FormDomain ∅, u ≠ 0 ∧ G.graphIntegral u = 0 ∧ FormDomain.abs u ≠ u ∧
      FormDomain.abs u ∈ FormDomain.nonnegCone ∧
      G.kirchhoffSpectralGap * ‖FormDomain.toL2 u‖ ^ 2 ≤ ‖FormDomain.toDerivL2 u‖ ^ 2 ∧
      0 < G.graphLpPower p u ∧ G.graphLpPower p (FormDomain.abs u) = G.graphLpPower p u := by
  let G := segmentGraph 1 zero_lt_one
  have h1 : (0 : ℝ) < G.edgeLen () := G.edgeLen_pos ()
  have hlen : G.edgeLen () = 1 := rfl
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen ())
  have huniq : ∀ (v : Bool) (h₁ h₂ : G.IncidHalfEdge v), h₁ = h₂ := by
    rintro v (⟨⟨⟩, he₁⟩ | ⟨⟨⟩, he₁⟩ | ⟨r, _⟩) (⟨⟨⟩, he₂⟩ | ⟨⟨⟩, he₂⟩ | ⟨r, _⟩) <;>
      first | rfl | exact r.elim | exact absurd (he₁.trans he₂.symm) (by decide)
  let u0 : G.GraphH1 := WithLp.toLp 2 fun _ ↦
    TauCeti.W1p.intervalCoord (a := 0) (b := G.edgeLen ()) (p := 2) - TauCeti.W1p.const (1 / 2)
  let u : G.FormDomain ∅ := ⟨u0, mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ by rw [huniq v h₁ h₂], fun _ hv ↦ hv.elim⟩⟩
  have hedge (x : ℝ) (hx : x ∈ Icc 0 1) : FormDomain.edgeRep u () x = x - 1 / 2 := by
    have hx' : x ∈ Icc 0 (G.edgeLen ()) := by simpa [hlen] using hx
    rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def,
      projIcc_of_mem (G.edgeLen_nonneg ()) hx']
    change G.edgeH1RepMap () (u0 ()) ⟨x, hx'⟩ = x - 1 / 2
    rw [edgeH1RepMap_def]; dsimp only [u0, PiLp.toLp_apply]
    rw [map_sub, ContinuousMap.sub_apply, TauCeti.W1p.intervalRepresentativeL_intervalCoord h1,
      TauCeti.W1p.intervalRepresentativeL_const h1 (1 / 2)]; rfl
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h := hedge 1 (right_mem_Icc.mpr zero_le_one)
    rw [h0, FormDomain.edgeRep_zero] at h; norm_num at h
  have hu_int : G.graphIntegral u = 0 := by
    rw [G.graphIntegral_eq_sum]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hlen]
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hedge x (Ioo_subset_Icc_self hx),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s ^ 2 / 2 - s / 2) (f' := fun t : ℝ ↦ t - 1 / 2)
        (fun t _ ↦ (((hasDerivAt_pow 2 t).div_const 2).sub
          ((hasDerivAt_id t).div_const 2)).congr_deriv (by ring))
        ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]; norm_num
  have habs_ne : FormDomain.abs u ≠ u := fun heq ↦ by
    have h0 := congrArg (fun w : G.FormDomain ∅ ↦ FormDomain.edgeRep w () 0) heq
    rw [FormDomain.edgeRep_abs, hedge 0 (left_mem_Icc.mpr zero_le_one)] at h0; norm_num at h0
  have hpow_pos : 0 < G.graphLpPower p u := by
    rw [graphLpPower_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hlen]
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hedge x (Ioo_subset_Icc_self hx)],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_pos zero_lt_one
      ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr (by linarith)).continuousOn
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    norm_num; exact Real.rpow_pos_of_pos (by norm_num) p
  exact ⟨segmentGraph_kirchhoffSpectralGap_pos, u, hu_ne, hu_int, habs_ne,
    FormDomain.abs_mem_nonnegCone u, G.kirchhoffSpectralGap_mul_norm_toL2_sq_le hu_int,
    hpow_pos, G.graphLpPower_abs p u⟩

end Witnesses

end MetricGraph

end
