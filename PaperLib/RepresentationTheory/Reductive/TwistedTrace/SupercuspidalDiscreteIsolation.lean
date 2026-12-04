module

public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.TwistedIntertwiningTrace
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Supercuspidal Discrete Isolation, Twisted Spectral Decomposition, and Hopf–Lefschetz Traces

This module develops spectral isolation and Euler–Poincaré trace tools for the twisted
Arthur–Selberg trace formula and Kottwitz–Clozel Lefschetz functions:

1. **Cuspidal test functions and annihilation of $N$-invariant vectors**: Given $N \le G$ with a
   finite nonzero measure $\mu_N$, a test function $f : G \to \mathbb{C}$ is $N$-cuspidal if
   $\int_N f(x n y)\,\mathrm{d}\mu_N(n) = 0$ for all $x, y \in G$. By right invariance of
   $\mu_G$ and Fubini's theorem on $G \times N$, the integrated operator $R(f)$ annihilates every
   $N$-invariant vector. For any closed orthogonal decomposition $H = K \oplus K^\perp$, if a
   trace-class operator $T$ preserves $K$ and annihilates $K^\perp$ (or satisfies
   $\langle v, T v \rangle = 0$ on $K^\perp$), then $\mathrm{Tr}_H(T) = \mathrm{Tr}_K(T|_K)$.
2. **Twisted discrete spectral trace decomposition**: Given a complete orthogonal decomposition
   $H = \widehat{\bigoplus}_{i \in \iota} V_i$ into closed subspaces, a permutation
   $\sigma : \iota \simeq \iota$, $R$ preserving each $V_i$, and $I_\theta$ mapping $V_i$ into
   $V_{\sigma(i)}$, every non-$\theta$-stable component ($\sigma(i) \neq i$) satisfies
   $\langle v, (R \circ I_\theta) v \rangle = 0$ on $V_i$, and for trace-class $R \circ I_\theta$,
   $\mathrm{Tr}_H(R \circ I_\theta) = \sum'_{\sigma(i)=i} \mathrm{Tr}_{V_i}((R \circ
   I_\theta)|_{V_i})$.
   Isotypic blocks of multiplicity $m$ factor as $m \cdot \mathrm{Tr}(A_\pi)$.
3. **Kottwitz–Clozel Euler–Poincaré functions and Hopf–Lefschetz trace theorem**: For an
   alternating facet test function $f_{\mathrm{EP}}$ whose facet averages act as finite-rank
   orthogonal projections onto $U_s$, $\mathrm{Tr}(R(f_{\mathrm{EP}})) =
   \sum_s (-1)^{\dim s} \dim U_s$. For any finite-dimensional cochain complex
   $C^0 \to \cdots \to C^N$ and cochain endomorphism $A$, short-exact-sequence additivity of
   `LinearMap.trace` yields $\sum_q (-1)^q \mathrm{Tr}(A^q) = \sum_q (-1)^q \mathrm{Tr}(H^q(A))$
   and the Euler–Poincaré dimension identity.
4. **Non-vacuity and sharpness witnesses**: Concrete witnesses on
   $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$,
   $\mathbb{C}^3$ with coordinate swap, and a $1$-simplex cochain complex modeling the
   $\mathrm{SL}_2$ Bruhat–Tits tree segment ($\chi_{\mathrm{EP}}(\mathrm{triv}) = 1$,
   $\chi_{\mathrm{EP}}(\mathrm{St}) = -1$).

## Main declarations

- `IsCuspidalTestFun`, `IsCuspidalTestFunFamily`,
  `integratedUnitaryCLM_eq_zero_of_isCuspidal_on_NInvariant`,
  `twistedIntegratedCLM_eq_zero_of_isCuspidal_on_NInvariant`.
- `compressSubmodule`, `directSumHilbertBasis`,
  `operatorTrace_eq_tsum_compress_orthogonalFamily`,
  `operatorTrace_eq_restrict_cusp_of_annihilates_eis`,
  `twistedIntegratedCLM_operatorTrace_eq_restrict_cusp`.
- `inner_twisted_eq_zero_of_ne`, `operatorTrace_twisted_eq_tsum_fixed`,
  `operatorTrace_twisted_eq_sum_fixed`, `operatorTrace_multiplicity_block`.
- `eulerPoincareFacetFun`, `eulerPoincareTestFun`,
  `operatorTrace_starProjection_eq_finrank`, `operatorTrace_eq_linearMap_trace`,
  `trace_eulerPoincareTestFun`, `alternating_trace_eq_cohomology`,
  `eulerPoincare_finrank_eq_cohomology`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, 1989.
- R. E. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), 629–646.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257, 1999.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib.RepresentationTheory.TwistedTrace

/-! ### 1. Cuspidal Test Functions and Annihilation of $N$-Invariant Vectors -/

section CuspidalTestFunctions

variable {G : Type*} [Group G]

/-- Predicate that a test function $f : G \to \mathbb{C}$ is cuspidal with respect to a subgroup
$N \le G$ equipped with measure $\mu_N$: $\int_N f(x n y)\,\mathrm{d}\mu_N(n) = 0$ for all
$x, y \in G$. -/
def IsCuspidalTestFun {N : Subgroup G} [MeasurableSpace N] (μN : Measure N) (f : G → ℂ) : Prop :=
  ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0

/-- Definitional equality for `IsCuspidalTestFun`. -/
lemma isCuspidalTestFun_def {N : Subgroup G} [MeasurableSpace N] (μN : Measure N) (f : G → ℂ) :
    IsCuspidalTestFun μN f = (∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0) := by
  rfl

/-- Pointwise characterization of `IsCuspidalTestFun`. -/
@[grind =] lemma isCuspidalTestFun_iff {N : Subgroup G} [MeasurableSpace N] (μN : Measure N)
    (f : G → ℂ) :
    IsCuspidalTestFun μN f ↔ ∀ x y : G, ∫ n : N, f (x * (n : G) * y) ∂μN = 0 := by
  rfl

/-- Applying `IsCuspidalTestFun` at a pair $(x, y)$. -/
lemma IsCuspidalTestFun.integral_eq_zero {N : Subgroup G} [MeasurableSpace N] {μN : Measure N}
    {f : G → ℂ} (hf : IsCuspidalTestFun μN f) (x y : G) :
    ∫ n : N, f (x * (n : G) * y) ∂μN = 0 :=
  hf x y

/-- The zero function is cuspidal for every subgroup measure. -/
@[simp] lemma isCuspidalTestFun_zero {N : Subgroup G} [MeasurableSpace N] (μN : Measure N) :
    IsCuspidalTestFun μN (0 : G → ℂ) := fun _ _ ↦ by simp

/-- Negation preserves cuspidal test functions. -/
lemma IsCuspidalTestFun.neg {N : Subgroup G} [MeasurableSpace N] {μN : Measure N} {f : G → ℂ}
    (hf : IsCuspidalTestFun μN f) : IsCuspidalTestFun μN (-f) := fun x y ↦ by
  change ∫ n : N, -f (x * (n : G) * y) ∂μN = 0
  rw [integral_neg, hf x y, neg_zero]

/-- Scalar multiplication preserves cuspidal test functions. -/
lemma IsCuspidalTestFun.smul {N : Subgroup G} [MeasurableSpace N] {μN : Measure N} {f : G → ℂ}
    (hf : IsCuspidalTestFun μN f) (c : ℂ) : IsCuspidalTestFun μN (c • f) := fun x y ↦ by
  change ∫ n : N, c * f (x * (n : G) * y) ∂μN = 0
  rw [integral_const_mul, hf x y, mul_zero]

/-- Addition preserves integrable cuspidal test functions. -/
lemma IsCuspidalTestFun.add {N : Subgroup G} [MeasurableSpace N] {μN : Measure N}
    {f₁ f₂ : G → ℂ} (h₁ : IsCuspidalTestFun μN f₁) (h₂ : IsCuspidalTestFun μN f₂)
    (hi₁ : ∀ x y : G, Integrable (fun n : N ↦ f₁ (x * (n : G) * y)) μN)
    (hi₂ : ∀ x y : G, Integrable (fun n : N ↦ f₂ (x * (n : G) * y)) μN) :
    IsCuspidalTestFun μN (f₁ + f₂) := fun x y ↦ by
  change ∫ n : N, (f₁ (x * (n : G) * y) + f₂ (x * (n : G) * y)) ∂μN = 0
  rw [integral_add (hi₁ x y) (hi₂ x y), h₁ x y, h₂ x y, add_zero]

/-- Predicate that $f : G \to \mathbb{C}$ is cuspidal for a family of unipotent subgroups
$N_i \le G$ equipped with measures $\mu_{N_i}$. -/
def IsCuspidalTestFunFamily {ι : Type*} (N : ι → Subgroup G) [∀ i, MeasurableSpace (N i)]
    (μN : ∀ i, Measure (N i)) (f : G → ℂ) : Prop :=
  ∀ i : ι, IsCuspidalTestFun (μN i) f

/-- Definitional equality for `IsCuspidalTestFunFamily`. -/
lemma isCuspidalTestFunFamily_def {ι : Type*} (N : ι → Subgroup G) [∀ i, MeasurableSpace (N i)]
    (μN : ∀ i, Measure (N i)) (f : G → ℂ) :
    IsCuspidalTestFunFamily N μN f = (∀ i : ι, IsCuspidalTestFun (μN i) f) := by
  rfl

/-- Characterization of `IsCuspidalTestFunFamily`. -/
@[grind =] lemma isCuspidalTestFunFamily_iff {ι : Type*} (N : ι → Subgroup G)
    [∀ i, MeasurableSpace (N i)] (μN : ∀ i, Measure (N i)) (f : G → ℂ) :
    IsCuspidalTestFunFamily N μN f ↔ ∀ i : ι, IsCuspidalTestFun (μN i) f := by
  rfl

/-- The zero function is cuspidal for every subgroup family. -/
@[simp] lemma isCuspidalTestFunFamily_zero {ι : Type*} (N : ι → Subgroup G)
    [∀ i, MeasurableSpace (N i)] (μN : ∀ i, Measure (N i)) :
    IsCuspidalTestFunFamily N μN (0 : G → ℂ) :=
  fun i ↦ isCuspidalTestFun_zero (μN i)

/-- Scalar multiplication preserves `IsCuspidalTestFunFamily`. -/
lemma IsCuspidalTestFunFamily.smul {ι : Type*} {N : ι → Subgroup G} [∀ i, MeasurableSpace (N i)]
    {μN : ∀ i, Measure (N i)} {f : G → ℂ} (hf : IsCuspidalTestFunFamily N μN f) (c : ℂ) :
    IsCuspidalTestFunFamily N μN (c • f) :=
  fun i ↦ (hf i).smul c

/-- **Annihilation of $N$-invariant vectors by $N$-cuspidal test functions**: If $\mu_G$ is
right-invariant and $\sigma$-finite, $\mu_N$ is finite and nonzero on $N \le G$, $\varphi$ is
$N$-cuspidal, and $v \in H$ satisfies $\rho(n) v = v$ for all $n \in N$, then
$R(\varphi) v = 0$. -/
theorem integratedUnitaryCLM_eq_zero_of_isCuspidal_on_NInvariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace G] [MeasurableMul G]
    {μG : Measure G} [SFinite μG] [μG.IsMulRightInvariant]
    {N : Subgroup G} [MeasurableSpace N] {μN : Measure N} [IsFiniteMeasure μN]
    (hμN : μN Set.univ ≠ 0) {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {φ : G → ℂ}
    (hφ : IsIntegrableUnitaryTest μG ρ φ)
    (hcusp : IsCuspidalTestFun μN φ)
    {v : H} (hv : ∀ n : N, ρ (n : G) v = v)
    (hjoint : Integrable
      (Function.uncurry fun (g : G) (n : N) ↦ φ (g * (n : G)) • ρ g v) (μG.prod μN)) :
    integratedUnitaryCLM μG ρ φ v = 0 := by
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hφ v]
  have hslice : ∀ n : N, (∫ g : G, φ (g * (n : G)) • ρ g v ∂μG) = ∫ g : G, φ g • ρ g v ∂μG := by
    intro n
    have hinv : (fun g : G ↦ φ (g * (n : G)) • ρ g v) =
        fun g : G ↦ φ (g * (n : G)) • ρ (g * (n : G)) v := by
      ext g
      rw [map_mul]
      change φ (g * (n : G)) • ρ g v = φ (g * (n : G)) • ρ g (ρ (n : G) v)
      rw [hv n]
    rw [hinv]
    exact MeasureTheory.integral_mul_right_eq_self (fun g : G ↦ φ g • ρ g v) (n : G)
  have hscaled : μN.real Set.univ • (∫ g : G, φ g • ρ g v ∂μG) = 0 := by
    calc μN.real Set.univ • (∫ g : G, φ g • ρ g v ∂μG)
        = ∫ _ : N, (∫ g : G, φ g • ρ g v ∂μG) ∂μN := by rw [integral_const]
      _ = ∫ n : N, (∫ g : G, φ (g * (n : G)) • ρ g v ∂μG) ∂μN := by simp_rw [hslice]
      _ = ∫ g : G, (∫ n : N, φ (g * (n : G)) • ρ g v ∂μN) ∂μG :=
          (integral_integral_swap hjoint).symm
      _ = ∫ g : G, ((∫ n : N, φ (g * (n : G)) ∂μN) • ρ g v) ∂μG := by
          congr 1; ext g; exact integral_smul_const (fun n : N ↦ φ (g * (n : G))) (ρ g v)
      _ = ∫ _ : G, (0 : H) ∂μG := by
          congr 1; ext g
          have h0 := hcusp g 1
          simp only [mul_one] at h0
          rw [h0, zero_smul]
      _ = 0 := integral_zero G H
  have hpos : μN.real Set.univ ≠ 0 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hμN, measure_ne_top μN Set.univ⟩
  exact (smul_eq_zero.1 hscaled).resolve_left hpos

/-- Twisted annihilation corollary: if $I_\theta v$ is $N$-invariant and $\varphi$ is $N$-cuspidal,
then $R_\theta(\varphi) v = 0$. -/
theorem twistedIntegratedCLM_eq_zero_of_isCuspidal_on_NInvariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace G] [MeasurableMul G]
    {μG : Measure G} [SFinite μG] [μG.IsMulRightInvariant]
    {N : Subgroup G} [MeasurableSpace N] {μN : Measure N} [IsFiniteMeasure μN]
    (hμN : μN Set.univ ≠ 0) {ρ : G →* (H ≃ₗᵢ[ℂ] H)} (Iθ : H ≃ₗᵢ[ℂ] H) {φ : G → ℂ}
    (hφ : IsIntegrableUnitaryTest μG ρ φ)
    (hcusp : IsCuspidalTestFun μN φ)
    {v : H} (hv : ∀ n : N, ρ (n : G) (Iθ v) = Iθ v)
    (hjoint : Integrable
      (Function.uncurry fun (g : G) (n : N) ↦ φ (g * (n : G)) • ρ g (Iθ v)) (μG.prod μN)) :
    twistedIntegratedCLM μG ρ Iθ φ v = 0 := by
  rw [twistedIntegratedCLM_apply]
  exact integratedUnitaryCLM_eq_zero_of_isCuspidal_on_NInvariant hμN hφ hcusp hv hjoint

end CuspidalTestFunctions

/-! ### 2. Orthogonal Subspace Compression and Direct-Sum Trace Decomposition -/

section OrthogonalTraceDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The orthogonal compression $P_K \circ T \circ \iota_K : K \to_L K$ of a bounded operator
$T : H \to_L H$ to a subspace $K \le H$ admitting an orthogonal projection. -/
noncomputable def compressSubmodule (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) : K →L[ℂ] K :=
  K.orthogonalProjectionOnto.comp (T.comp K.subtypeL)

/-- Definitional equality for `compressSubmodule`. -/
lemma compressSubmodule_def (K : Submodule ℂ H) [K.HasOrthogonalProjection] (T : H →L[ℂ] H) :
    compressSubmodule K T = K.orthogonalProjectionOnto.comp (T.comp K.subtypeL) := by
  rfl

/-- Evaluation of `compressSubmodule` at $u \in K$. -/
@[simp, grind =] lemma compressSubmodule_apply (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (u : K) :
    compressSubmodule K T u = K.orthogonalProjectionOnto (T (u : H)) := by
  rfl

/-- Matrix-element identity $\langle u, (P_K T \iota_K) v \rangle_K = \langle u, T v \rangle_H$. -/
lemma inner_compressSubmodule_eq (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (u v : K) :
    ⟪u, compressSubmodule K T v⟫_ℂ = ⟪(u : H), T (v : H)⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u (T (v : H))

/-- On a $T$-invariant subspace $K$, `compressSubmodule K T` agrees with `T.restrict`. -/
theorem compressSubmodule_eq_restrict (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hK : ∀ v ∈ K, T v ∈ K) :
    compressSubmodule K T = T.restrict hK := by
  ext u
  rw [compressSubmodule_apply, ContinuousLinearMap.coe_restrict_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.starProjection_eq_self_iff.2 (hK u.1 u.2)

/-- Compressing a trace-class operator to any complete subspace $K \le H$ yields a trace-class
operator on $K$. -/
theorem compressSubmodule_mem_traceClass [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K]
    {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    compressSubmodule K T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
  have hT_nuc : T.nuclearENorm < ∞ :=
    (mem_traceClass_iff_nuclearENorm_lt_top T).1 hT
  have hcomp_nuc : (compressSubmodule K T).nuclearENorm < ∞ := by
    rw [compressSubmodule_def]
    have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le K.orthogonalProjectionOnto T
      K.subtypeL
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT_nuc) eNorm_lt_top)
  exact (mem_traceClass_iff_nuclearENorm_lt_top _).2 hcomp_nuc

/-- Restricting a trace-class operator to a $T$-invariant complete subspace $K \le H$ yields a
trace-class operator on $K$. -/
theorem restrict_mem_traceClass [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K]
    {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hK : ∀ v ∈ K, T v ∈ K) :
    T.restrict hK ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
  rw [← compressSubmodule_eq_restrict K hK]
  exact compressSubmodule_mem_traceClass K hT

private lemma orthonormal_directSum_vec {ι : Type*} {V : ι → Submodule ℂ H}
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    {κ : ι → Type*} (bV : ∀ i, HilbertBasis (κ i) ℂ (V i)) :
    Orthonormal ℂ (fun p : Σ i, κ i ↦ ((bV p.1 p.2 : V p.1) : H)) := by
  refine ⟨fun p ↦ (bV p.1).orthonormal.1 p.2, fun p q hpq ↦ ?_⟩
  by_cases hi : p.1 = q.1
  · rcases p with ⟨i, k₁⟩
    rcases q with ⟨j, k₂⟩
    dsimp only at hi
    subst hi
    have hk : k₁ ≠ k₂ := fun h ↦ hpq (by rw [h])
    exact (bV i).orthonormal.2 hk
  · exact (hOrtho.isOrtho hi).inner_eq (bV p.1 p.2).2 (bV q.1 q.2).2

private lemma orthogonal_span_directSum_eq_bot {ι : Type*}
    {V : ι → Submodule ℂ H} [∀ i, CompleteSpace (V i)]
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    {κ : ι → Type*} (bV : ∀ i, HilbertBasis (κ i) ℂ (V i)) :
    (Submodule.span ℂ (Set.range (fun p : Σ i, κ i ↦ ((bV p.1 p.2 : V p.1) : H))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hmem_iInf : x ∈ ⨅ i, (V i)ᗮ := by
    rw [Submodule.mem_iInf]
    intro i
    have hproj_zero : (V i).orthogonalProjectionOnto x = 0 := by
      apply (bV i).repr.injective
      ext k
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨⟨i, k⟩, rfl⟩)
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V i)).1 hproj_zero
  rw [Submodule.iInf_orthogonal, ← Submodule.orthogonal_closure, hSpan,
    Submodule.top_orthogonal_eq_bot] at hmem_iInf
  exact (Submodule.mem_bot ℂ).1 hmem_iInf

/-- Glued Hilbert basis of $H$ obtained from a complete orthogonal decomposition
$H = \widehat{\bigoplus}_{i \in \iota} V_i$ and Hilbert bases $b_i$ of each closed summand $V_i$. -/
noncomputable def directSumHilbertBasis [CompleteSpace H] {ι : Type*} {V : ι → Submodule ℂ H}
    [∀ i, CompleteSpace (V i)]
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    {κ : ι → Type*} (bV : ∀ i, HilbertBasis (κ i) ℂ (V i)) :
    HilbertBasis (Σ i, κ i) ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_directSum_vec hOrtho bV)
    (orthogonal_span_directSum_eq_bot hSpan bV)

/-- Functional characterization of `directSumHilbertBasis`. -/
lemma directSumHilbertBasis_def [CompleteSpace H] {ι : Type*} {V : ι → Submodule ℂ H}
    [∀ i, CompleteSpace (V i)]
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    {κ : ι → Type*} (bV : ∀ i, HilbertBasis (κ i) ℂ (V i)) :
    ⇑(directSumHilbertBasis hOrtho hSpan bV) = fun p : Σ i, κ i ↦ ((bV p.1 p.2 : V p.1) : H) := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Evaluation of `directSumHilbertBasis` at a sigma index $\langle i, k \rangle$. -/
@[simp, grind =] lemma directSumHilbertBasis_apply [CompleteSpace H] {ι : Type*}
    {V : ι → Submodule ℂ H} [∀ i, CompleteSpace (V i)]
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    {κ : ι → Type*} (bV : ∀ i, HilbertBasis (κ i) ℂ (V i)) (i : ι) (k : κ i) :
    directSumHilbertBasis hOrtho hSpan bV ⟨i, k⟩ = ((bV i k : V i) : H) :=
  congrFun (directSumHilbertBasis_def hOrtho hSpan bV) ⟨i, k⟩

/-- **General orthogonal-family trace decomposition**: For any complete orthogonal decomposition
$H = \widehat{\bigoplus}_{i \in \iota} V_i$ into closed subspaces and trace-class
$T \in \mathcal{L}^1(H)$, the block traces $\mathrm{Tr}_{V_i}(P_{V_i} T \iota_{V_i})$ are
summable and sum to $\mathrm{Tr}_H(T)$. -/
theorem operatorTrace_eq_tsum_compress_orthogonalFamily [CompleteSpace H] {ι : Type*}
    {V : ι → Submodule ℂ H} [∀ i, CompleteSpace (V i)]
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    Summable (fun i : ι ↦ hilbertOperatorTrace (compressSubmodule (V i) T)) ∧
      hilbertOperatorTrace T = ∑' i : ι, hilbertOperatorTrace (compressSubmodule (V i) T) := by
  let κ : ι → Type _ := fun i ↦ (exists_hilbertBasis ℂ (V i)).choose
  let bV : ∀ i, HilbertBasis (κ i) ℂ (V i) :=
    fun i ↦ (exists_hilbertBasis ℂ (V i)).choose_spec.choose
  let b := directSumHilbertBasis hOrtho hSpan bV
  have hs : Summable fun p : Σ i, κ i ↦ ⟪b p, T (b p)⟫_ℂ :=
    (hasSummableDiagonalTraceOp_iff T b).1 (hasSummableDiagonalTraceOp_of_mem_traceClass hT b)
  have htr : (∑' p : Σ i, κ i, ⟪b p, T (b p)⟫_ℂ) = hilbertOperatorTrace T :=
    tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass hT b
  have hblock : ∀ i : ι,
      (∑' k : κ i, ⟪b ⟨i, k⟩, T (b ⟨i, k⟩)⟫_ℂ) =
        hilbertOperatorTrace (compressSubmodule (V i) T) := by
    intro i
    have hcomp := compressSubmodule_mem_traceClass (V i) hT
    rw [← tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass hcomp (bV i)]
    congr 1; ext k
    simp only [b, directSumHilbertBasis_apply]
    exact (inner_compressSubmodule_eq (V i) T (bV i k) (bV i k)).symm
  refine ⟨by simpa [hblock] using hs.sigma, ?_⟩
  rw [← htr, hs.tsum_sigma]
  simp_rw [hblock]

/-- **Orthogonal binary trace splitting**: For a complete subspace $K \le H$ and trace-class $T$,
$\mathrm{Tr}_H(T) =
  \mathrm{Tr}_K(P_K T \iota_K) + \mathrm{Tr}_{K^\perp}(P_{K^\perp} T \iota_{K^\perp})$. -/
theorem operatorTrace_eq_add_compress_orthogonal [CompleteSpace H] (K : Submodule ℂ H)
    [CompleteSpace K] {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    hilbertOperatorTrace T =
      hilbertOperatorTrace (compressSubmodule K T) +
        hilbertOperatorTrace (compressSubmodule Kᗮ T) := by
  let V : Bool → Submodule ℂ H := fun b ↦ cond b K Kᗮ
  have : ∀ b : Bool, CompleteSpace (V b) := fun b ↦ by
    cases b
    · change CompleteSpace Kᗮ; infer_instance
    · change CompleteSpace K; infer_instance
  have hOrtho : OrthogonalFamily ℂ (fun b ↦ V b) (fun b ↦ (V b).subtypeₗᵢ) :=
    Submodule.orthogonalFamily_self (K := K)
  have hSpan : (⨆ b : Bool, V b).topologicalClosure = ⊤ := by
    have hsup : (⨆ b : Bool, V b) = ⊤ := by
      rw [iSup_bool_eq]
      exact Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := K)
    rw [hsup, eq_top_iff]
    exact Submodule.le_topologicalClosure ⊤
  have hdec := (operatorTrace_eq_tsum_compress_orthogonalFamily hOrtho hSpan hT).2
  rw [hdec, tsum_fintype, Fintype.sum_bool]
  rfl

/-- **Cuspidal trace reduction under vanishing diagonal on $K^\perp$**: If $K \le H$ is complete,
$T \in \mathcal{L}^1(H)$ preserves $K$, and $\langle v, T v \rangle = 0$ for all $v \in K^\perp$,
then $\mathrm{Tr}_H(T) = \mathrm{Tr}_K(T|_K)$. -/
theorem operatorTrace_eq_restrict_of_inner_orthogonal_eq_zero [CompleteSpace H]
    (K : Submodule ℂ H) [CompleteSpace K] {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hK : ∀ v ∈ K, T v ∈ K) (hPerp : ∀ v ∈ Kᗮ, ⟪v, T v⟫_ℂ = 0) :
    hilbertOperatorTrace T = hilbertOperatorTrace (T.restrict hK) := by
  rw [operatorTrace_eq_add_compress_orthogonal K hT, compressSubmodule_eq_restrict K hK]
  have hzero : hilbertOperatorTrace (compressSubmodule Kᗮ T) = 0 := by
    rw [hilbertOperatorTrace_def]
    convert tsum_zero with i
    rw [inner_compressSubmodule_eq]
    exact hPerp _ ((exists_hilbertBasis ℂ Kᗮ).choose_spec.choose i).2
  rw [hzero, add_zero]

/-- **Orthogonal Eisenstein/cuspidal trace reduction**: If $T \in \mathcal{L}^1(H)$ preserves a
closed cuspidal subspace $K \le H$ and annihilates $K^\perp = H_{\mathrm{Eis}}$, then
$\mathrm{Tr}_H(T) = \mathrm{Tr}_K(T|_K)$. -/
theorem operatorTrace_eq_restrict_cusp_of_annihilates_eis [CompleteSpace H]
    (K : Submodule ℂ H) [CompleteSpace K] {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hK : ∀ v ∈ K, T v ∈ K) (hEis : ∀ v ∈ Kᗮ, T v = 0) :
    hilbertOperatorTrace T = hilbertOperatorTrace (T.restrict hK) :=
  operatorTrace_eq_restrict_of_inner_orthogonal_eq_zero K hT hK fun v hv ↦ by
    rw [hEis v hv, inner_zero_right]

/-- **Cuspidal range trace reduction**: If $T \in \mathcal{L}^1(H)$ maps all of $H$ into a closed
cuspidal subspace $K \le H$, then $\mathrm{Tr}_H(T) = \mathrm{Tr}_K(T|_K)$. -/
theorem operatorTrace_eq_restrict_cusp_of_range_le [CompleteSpace H]
    (K : Submodule ℂ H) [CompleteSpace K] {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hRange : ∀ v : H, T v ∈ K) :
    hilbertOperatorTrace T = hilbertOperatorTrace (T.restrict (fun v _ ↦ hRange v)) :=
  operatorTrace_eq_restrict_of_inner_orthogonal_eq_zero K hT (fun v _ ↦ hRange v) fun v hv ↦
    Submodule.inner_left_of_mem_orthogonal (hRange v) hv

/-- **Twisted integrated operator trace reduction onto $H_{\mathrm{cusp}}$**: If $R(\varphi)$
vanishes on $H_{\mathrm{cusp}}^\perp$ and maps $H_{\mathrm{cusp}}$ into itself, and $I_\theta$
preserves $H_{\mathrm{cusp}}$ and $H_{\mathrm{cusp}}^\perp$, then $R_\theta(\varphi)$ vanishes on
$H_{\mathrm{cusp}}^\perp$, preserves $H_{\mathrm{cusp}}$, and satisfies
$\mathrm{Tr}_H(R_\theta(\varphi)) =
  \mathrm{Tr}_{H_{\mathrm{cusp}}}(R_\theta(\varphi)|_{H_{\mathrm{cusp}}})$. -/
theorem twistedIntegratedCLM_operatorTrace_eq_restrict_cusp [CompleteSpace H]
    {G : Type*} [Group G] [MeasurableSpace G]
    (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (Iθ : H ≃ₗᵢ[ℂ] H) (φ : G → ℂ)
    (Hcusp : Submodule ℂ H) [CompleteSpace Hcusp]
    (hT : twistedIntegratedCLM μG ρ Iθ φ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hR_cusp : ∀ v ∈ Hcusp, integratedUnitaryCLM μG ρ φ v ∈ Hcusp)
    (hR_eis : ∀ v ∈ Hcuspᗮ, integratedUnitaryCLM μG ρ φ v = 0)
    (hI_cusp : ∀ v ∈ Hcusp, Iθ v ∈ Hcusp)
    (hI_eis : ∀ v ∈ Hcuspᗮ, Iθ v ∈ Hcuspᗮ) :
    (∀ v ∈ Hcuspᗮ, twistedIntegratedCLM μG ρ Iθ φ v = 0) ∧
    (∃ hinv : ∀ v ∈ Hcusp, twistedIntegratedCLM μG ρ Iθ φ v ∈ Hcusp,
      hilbertOperatorTrace (twistedIntegratedCLM μG ρ Iθ φ) =
        hilbertOperatorTrace ((twistedIntegratedCLM μG ρ Iθ φ).restrict hinv)) := by
  have hEis : ∀ v ∈ Hcuspᗮ, twistedIntegratedCLM μG ρ Iθ φ v = 0 := fun v hv ↦ by
    rw [twistedIntegratedCLM_apply]; exact hR_eis (Iθ v) (hI_eis v hv)
  have hinv : ∀ v ∈ Hcusp, twistedIntegratedCLM μG ρ Iθ φ v ∈ Hcusp := fun v hv ↦ by
    rw [twistedIntegratedCLM_apply]; exact hR_cusp (Iθ v) (hI_cusp v hv)
  exact ⟨hEis, hinv, operatorTrace_eq_restrict_cusp_of_annihilates_eis Hcusp hT hinv hEis⟩

/-! ### 3. Twisted Discrete Spectral Trace Decomposition and Multiplicity Factorization -/

/-- **Non-$\theta$-stable component cancellation**: If $R$ preserves each $V_i$ and $I_\theta$
maps $V_i$ into $V_{\sigma(i)}$ with $\sigma(i) \neq i$, then
$\langle v, (R \circ I_\theta) v \rangle = 0$ for every $v \in V_i$. -/
theorem inner_twisted_eq_zero_of_ne {ι : Type*} {V : ι → Submodule ℂ H}
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (σ : ι ≃ ι) {R Iθ : H →L[ℂ] H}
    (hR : ∀ i, ∀ v ∈ V i, R v ∈ V i)
    (hI : ∀ i, ∀ v ∈ V i, Iθ v ∈ V (σ i))
    {i : ι} (hne : σ i ≠ i) {v : H} (hv : v ∈ V i) :
    ⟪v, (R.comp Iθ) v⟫_ℂ = 0 :=
  (hOrtho.isOrtho (Ne.symm hne)).inner_eq hv (hR (σ i) (Iθ v) (hI i v hv))

/-- **Discrete twisted spectral trace sum (general `tsum` form)**: On a complete orthogonal
decomposition $H = \widehat{\bigoplus}_{i \in \iota} V_i$, if $T = R \circ I_\theta$ is
trace-class, $R$ preserves each $V_i$, and $I_\theta$ maps $V_i$ into $V_{\sigma(i)}$, then
$\mathrm{Tr}_H(R \circ I_\theta) =
\sum'_{i : \sigma(i)=i} \mathrm{Tr}_{V_i}((R \circ I_\theta)|_{V_i})$. -/
theorem operatorTrace_twisted_eq_tsum_fixed [CompleteSpace H] {ι : Type*}
    {V : ι → Submodule ℂ H} [∀ i, CompleteSpace (V i)]
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    (σ : ι ≃ ι) {R Iθ : H →L[ℂ] H}
    (hT : R.comp Iθ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hR : ∀ i, ∀ v ∈ V i, R v ∈ V i)
    (hI : ∀ i, ∀ v ∈ V i, Iθ v ∈ V (σ i)) :
    hilbertOperatorTrace (R.comp Iθ) =
      ∑' i : {i : ι // σ i = i},
        hilbertOperatorTrace ((R.comp Iθ).restrict (p := V i.1) (q := V i.1) (fun v hv ↦ by
          have hm : (R.comp Iθ) v ∈ V (σ i.1) := hR (σ i.1) (Iθ v) (hI i.1 v hv)
          rwa [i.2] at hm)) := by
  have hdec := (operatorTrace_eq_tsum_compress_orthogonalFamily hOrtho hSpan hT).2
  have hvanish : ∀ i : ι, σ i ≠ i →
      hilbertOperatorTrace (compressSubmodule (V i) (R.comp Iθ)) = 0 := by
    intro i hne
    rw [hilbertOperatorTrace_def]
    convert tsum_zero with k
    rw [inner_compressSubmodule_eq]
    exact inner_twisted_eq_zero_of_ne hOrtho σ hR hI hne
      ((exists_hilbertBasis ℂ (V i)).choose_spec.choose k).2
  have hsupp : Function.support
      (fun i : ι ↦ hilbertOperatorTrace (compressSubmodule (V i) (R.comp Iθ))) ⊆
      {i : ι | σ i = i} := fun i hi ↦ by
    by_contra hne; exact hi (hvanish i hne)
  rw [hdec, ← tsum_subtype_eq_of_support_subset hsupp]
  congr 1; ext i
  rw [compressSubmodule_eq_restrict (V i.1) (fun v hv ↦ by
    have hm : (R.comp Iθ) v ∈ V (σ i.1) := hR (σ i.1) (Iθ v) (hI i.1 v hv)
    rwa [i.2] at hm)]

/-- **Discrete twisted spectral trace sum (finite-index form)**: When $\iota$ is finite, the
twisted trace equals the finite sum over $\theta$-fixed components
$\{i \in \iota \mid \sigma(i) = i\}$. -/
theorem operatorTrace_twisted_eq_sum_fixed [CompleteSpace H] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : ι → Submodule ℂ H} [∀ i, CompleteSpace (V i)]
    (hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ))
    (hSpan : (⨆ i, V i).topologicalClosure = ⊤)
    (σ : ι ≃ ι) {R Iθ : H →L[ℂ] H}
    (hT : R.comp Iθ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hR : ∀ i, ∀ v ∈ V i, R v ∈ V i)
    (hI : ∀ i, ∀ v ∈ V i, Iθ v ∈ V (σ i)) :
    hilbertOperatorTrace (R.comp Iθ) =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ σ i = i),
        hilbertOperatorTrace (compressSubmodule (V i) (R.comp Iθ)) := by
  have hdec := (operatorTrace_eq_tsum_compress_orthogonalFamily hOrtho hSpan hT).2
  rw [hdec, tsum_fintype]
  symm
  refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
  by_contra hσ
  apply hne
  rw [hilbertOperatorTrace_def]
  convert tsum_zero with k
  rw [inner_compressSubmodule_eq]
  exact inner_twisted_eq_zero_of_ne hOrtho σ hR hI hσ
    ((exists_hilbertBasis ℂ (V i)).choose_spec.choose k).2

/-- **Multiplicity block factorization**: If a $\theta$-stable isotypic component $W$ decomposes
orthogonally into $m$ closed copies $V_j \le W$ unitarily equivalent via $U_j : V_\pi \simeq V_j$
to $(V_\pi, A_\pi)$ with $T$ acting diagonally as $A_\pi$ on each copy, then
$\mathrm{Tr}_W(T) = m \cdot \mathrm{Tr}_{V_\pi}(A_\pi)$. -/
theorem operatorTrace_multiplicity_block {W Vπ : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Vπ] [InnerProductSpace ℂ Vπ] [CompleteSpace Vπ]
    (m : ℕ) (V : Fin m → Submodule ℂ W) [∀ j, CompleteSpace (V j)]
    (hOrtho : OrthogonalFamily ℂ (fun j ↦ V j) (fun j ↦ (V j).subtypeₗᵢ))
    (hSpan : (⨆ j, V j).topologicalClosure = ⊤)
    (U : ∀ j : Fin m, Vπ ≃ₗᵢ[ℂ] V j)
    {T : W →L[ℂ] W} {Aπ : Vπ →L[ℂ] Vπ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge W W).finiteSubmodule)
    (hA : Aπ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge Vπ Vπ).finiteSubmodule)
    (hdiag : ∀ (j : Fin m) (v : Vπ), T ((U j v : V j) : W) = ((U j (Aπ v) : V j) : W)) :
    hilbertOperatorTrace T = (m : ℂ) * hilbertOperatorTrace Aπ := by
  have hdec := (operatorTrace_eq_tsum_compress_orthogonalFamily hOrtho hSpan hT).2
  rw [hdec, tsum_fintype]
  have hcopy : ∀ j : Fin m,
      hilbertOperatorTrace (compressSubmodule (V j) T) = hilbertOperatorTrace Aπ := by
    intro j
    have hconj : compressSubmodule (V j) T =
        (U j).toLinearIsometry.toContinuousLinearMap.comp
          (Aπ.comp (U j).symm.toLinearIsometry.toContinuousLinearMap) := by
      ext u
      simp only [compressSubmodule_apply, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
      have hu : u = U j ((U j).symm u) := ((U j).apply_symm_apply u).symm
      conv_lhs => rw [hu]
      rw [hdiag j ((U j).symm u), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [hconj, operatorTrace_unitary_conj (U j) hA]
  simp_rw [hcopy]
  simp

end OrthogonalTraceDecomposition

/-! ### 4. Kottwitz–Clozel Euler–Poincaré Test Functions and Projection Traces -/

section EulerPoincareTestFunctions

variable {G : Type*} [Group G]

/-- Normalized facet indicator test function
$f_s(g) = \mathrm{vol}(K_s)^{-1} \mathbf{1}_{K_s}(g) \varepsilon_s(g)$. -/
noncomputable def eulerPoincareFacetFun (K : Subgroup G) (vol : ℝ) (ε : G → ℂ) (g : G) : ℂ :=
  (1 / (vol : ℂ)) * Set.indicator (K : Set G) ε g

/-- Definitional equality for `eulerPoincareFacetFun`. -/
lemma eulerPoincareFacetFun_def (K : Subgroup G) (vol : ℝ) (ε : G → ℂ) :
    eulerPoincareFacetFun K vol ε =
      fun g ↦ (1 / (vol : ℂ)) * Set.indicator (K : Set G) ε g := by
  rfl

/-- Pointwise evaluation of `eulerPoincareFacetFun`. -/
@[simp, grind =] lemma eulerPoincareFacetFun_apply (K : Subgroup G) (vol : ℝ) (ε : G → ℂ)
    (g : G) :
    eulerPoincareFacetFun K vol ε g = (1 / (vol : ℂ)) * Set.indicator (K : Set G) ε g := by
  rfl

/-- Kottwitz–Clozel Euler–Poincaré test function attached to facet stabilizers $K_s \le G$,
dimensions $\dim(s)$, volumes $\mathrm{vol}(s)$, and orientation characters $\varepsilon_s$:
$f_{\mathrm{EP}}(g) =
  \sum_s \frac{(-1)^{\dim s}}{\mathrm{vol}(s)} \mathbf{1}_{K_s}(g) \varepsilon_s(g)$. -/
noncomputable def eulerPoincareTestFun {σ : Type*} [Fintype σ]
    (K : σ → Subgroup G) (dim : σ → ℕ) (vol : σ → ℝ) (ε : σ → G → ℂ) (g : G) : ℂ :=
  ∑ s : σ, ((-1 : ℂ) ^ dim s / (vol s : ℂ)) * Set.indicator (K s : Set G) (ε s) g

/-- Definitional equality for `eulerPoincareTestFun`. -/
lemma eulerPoincareTestFun_def {σ : Type*} [Fintype σ]
    (K : σ → Subgroup G) (dim : σ → ℕ) (vol : σ → ℝ) (ε : σ → G → ℂ) :
    eulerPoincareTestFun K dim vol ε =
      fun g ↦ ∑ s : σ, ((-1 : ℂ) ^ dim s / (vol s : ℂ)) * Set.indicator (K s : Set G) (ε s) g := by
  rfl

/-- Pointwise evaluation of `eulerPoincareTestFun`. -/
@[simp, grind =] lemma eulerPoincareTestFun_apply {σ : Type*} [Fintype σ]
    (K : σ → Subgroup G) (dim : σ → ℕ) (vol : σ → ℝ) (ε : σ → G → ℂ) (g : G) :
    eulerPoincareTestFun K dim vol ε g =
      ∑ s : σ, ((-1 : ℂ) ^ dim s / (vol s : ℂ)) * Set.indicator (K s : Set G) (ε s) g := by
  rfl

/-- Decomposition of `eulerPoincareTestFun` as a signed sum of facet test functions. -/
theorem eulerPoincareTestFun_eq_sum_facetFun {σ : Type*} [Fintype σ]
    (K : σ → Subgroup G) (dim : σ → ℕ) (vol : σ → ℝ) (ε : σ → G → ℂ) :
    eulerPoincareTestFun K dim vol ε =
      ∑ s : σ, (-1 : ℂ) ^ dim s • eulerPoincareFacetFun (K s) (vol s) (ε s) := by
  ext g
  simp only [eulerPoincareTestFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    eulerPoincareFacetFun_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

section IntegratedLinearityAndProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scalar linearity of `integratedUnitaryCLM`. -/
theorem integratedUnitaryCLM_smul [MeasurableSpace G] (μG : Measure G)
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (c : ℂ) {φ : G → ℂ}
    (hφ : IsIntegrableUnitaryTest μG ρ φ) :
    IsIntegrableUnitaryTest μG ρ (c • φ) ∧
      integratedUnitaryCLM μG ρ (c • φ) =
        c • integratedUnitaryCLM μG ρ φ := by
  have hc : IsIntegrableUnitaryTest μG ρ (c • φ) := by
    rw [isIntegrableUnitaryTest_iff] at hφ ⊢
    refine ⟨hφ.1.smul c, fun v ↦ ?_⟩
    have hfn : (fun g ↦ (c • φ) g • ρ g v) = c • (fun g ↦ φ g • ρ g v) := by
      ext g; change (c * φ g) • ρ g v = c • (φ g • ρ g v); rw [mul_smul]
    rw [hfn]
    exact (hφ.2 v).smul c
  refine ⟨hc, ?_⟩
  ext v
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hc v,
    FunLike.coe_smul, Pi.smul_apply,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ hφ v, ← integral_smul]
  congr 1; ext g; change (c * φ g) • ρ g v = c • (φ g • ρ g v); rw [mul_smul]

/-- Additivity of `integratedUnitaryCLM`. -/
theorem integratedUnitaryCLM_add [MeasurableSpace G] (μG : Measure G)
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {φ₁ φ₂ : G → ℂ}
    (h₁ : IsIntegrableUnitaryTest μG ρ φ₁)
    (h₂ : IsIntegrableUnitaryTest μG ρ φ₂) :
    IsIntegrableUnitaryTest μG ρ (φ₁ + φ₂) ∧
      integratedUnitaryCLM μG ρ (φ₁ + φ₂) =
        integratedUnitaryCLM μG ρ φ₁ +
          integratedUnitaryCLM μG ρ φ₂ := by
  have hadd : IsIntegrableUnitaryTest μG ρ (φ₁ + φ₂) := by
    rw [isIntegrableUnitaryTest_iff] at h₁ h₂ ⊢
    refine ⟨h₁.1.add h₂.1, fun v ↦ ?_⟩
    have hfn : (fun g ↦ (φ₁ + φ₂) g • ρ g v) =
        (fun g ↦ φ₁ g • ρ g v) + (fun g ↦ φ₂ g • ρ g v) := by
      ext g; simp [add_smul]
    rw [hfn]
    exact (h₁.2 v).add (h₂.2 v)
  refine ⟨hadd, ?_⟩
  ext v
  rw [integratedUnitaryCLM_apply_of_isIntegrable μG ρ hadd v,
    FunLike.coe_add, Pi.add_apply,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h₁ v,
    integratedUnitaryCLM_apply_of_isIntegrable μG ρ h₂ v,
    ← integral_add (((isIntegrableUnitaryTest_iff μG ρ φ₁).1 h₁).2 v)
      (((isIntegrableUnitaryTest_iff μG ρ φ₂).1 h₂).2 v)]
  congr 1; ext g; simp [add_smul]

/-- Finite-sum linearity of `integratedUnitaryCLM`. -/
theorem integratedUnitaryCLM_finset_sum [MeasurableSpace G] {α : Type*} (s : Finset α)
    (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (φ : α → G → ℂ)
    (hφ : ∀ a ∈ s, IsIntegrableUnitaryTest μG ρ (φ a)) :
    IsIntegrableUnitaryTest μG ρ (∑ a ∈ s, φ a) ∧
      integratedUnitaryCLM μG ρ (∑ a ∈ s, φ a) =
        ∑ a ∈ s, integratedUnitaryCLM μG ρ (φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    rw [isIntegrableUnitaryTest_iff]
    exact ⟨by simp, fun _ ↦ by simp⟩
  | @insert a t ha ih =>
    obtain ⟨hsum_t, heq_t⟩ := ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
    obtain ⟨hsum_ins, heq_ins⟩ := integratedUnitaryCLM_add μG ρ (hφ a (Finset.mem_insert_self a t))
      hsum_t
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hsum_ins, by rw [heq_ins, heq_t]⟩

private lemma starProjection_eq_sum_rankOne_of_orthonormalBasis
    {ι : Type*} [Fintype ι] {U : Submodule ℂ H} [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℂ U) :
    U.starProjection = ∑ i : ι, InnerProductSpace.rankOne ℂ (b i : H) (b i : H) := by
  ext x
  rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
  simp [InnerProductSpace.rankOne_apply]

/-- The orthogonal projection onto any finite-dimensional subspace $U \le H$ is trace-class. -/
theorem starProjection_mem_traceClass_of_finiteDimensional [CompleteSpace H]
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] :
    U.starProjection ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  let b := stdOrthonormalBasis ℂ U
  rw [starProjection_eq_sum_rankOne_of_orthonormalBasis b]
  exact Submodule.sum_mem _ fun i _ ↦ rankOne_mem_traceClass (b i : H) (b i : H)

/-- The operator trace of the orthogonal projection onto a finite-dimensional subspace $U \le H$
equals $\dim_{\mathbb{C}} U$. -/
theorem operatorTrace_starProjection_eq_finrank [CompleteSpace H]
    (U : Submodule ℂ H) [FiniteDimensional ℂ U] :
    hilbertOperatorTrace U.starProjection = (Module.finrank ℂ U : ℂ) := by
  let b := stdOrthonormalBasis ℂ U
  rw [starProjection_eq_sum_rankOne_of_orthonormalBasis b]
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ U))),
      HasSummableDiagonalTraceOp (InnerProductSpace.rankOne ℂ (b i : H) (b i : H))
        (exists_hilbertBasis ℂ H).choose_spec.choose :=
    fun i _ ↦ hasSummableDiagonalTraceOp_of_mem_traceClass
      (rankOne_mem_traceClass (b i : H) (b i : H)) _
  rw [hilbertOperatorTrace_finset_sum hs]
  have hterm : ∀ i : Fin (Module.finrank ℂ U),
      hilbertOperatorTrace (InnerProductSpace.rankOne ℂ (b i : H) (b i : H)) = 1 := fun i ↦ by
    rw [hilbertOperatorTrace_rankOne, inner_self_eq_norm_sq_to_K,
      show ‖(b i : H)‖ = 1 from b.orthonormal.1 i]
    norm_num
  simp [hterm]

/-- On a finite-dimensional Hilbert space $H$, the analytic operator trace agrees with the
algebraic `LinearMap.trace`. -/
theorem operatorTrace_eq_linearMap_trace [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    hilbertOperatorTrace T = LinearMap.trace ℂ H T.toLinearMap := by
  let b := stdOrthonormalBasis ℂ H
  have hT_tc :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    have hcomp : T = ContinuousLinearMap.id ℂ H ∘L T := by ext; rfl
    rw [hcomp]
    exact (isHilbertSchmidtOp_of_finiteDimensional _).comp_mem_traceClass
      (isHilbertSchmidtOp_of_finiteDimensional _)
  rw [← tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass hT_tc
    b.toHilbertBasis, tsum_fintype, LinearMap.trace_eq_matrix_trace ℂ b.toBasis T.toLinearMap,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.coe_toHilbertBasis, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

/-- **Kottwitz–Clozel Euler–Poincaré trace formula**: If each facet operator $R(f_s)$ acts as the
orthogonal projection onto a finite-dimensional subspace $U_s \le H$, then $R(f_{\mathrm{EP}})$
is trace-class and
$\mathrm{Tr}_H(R(f_{\mathrm{EP}})) = \sum_s (-1)^{\dim s} \dim_{\mathbb{C}} U_s$. -/
theorem trace_eulerPoincareTestFun [CompleteSpace H] [MeasurableSpace G]
    {σ : Type*} [Fintype σ]
    (μG : Measure G) (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (K : σ → Subgroup G) (dim : σ → ℕ) (vol : σ → ℝ) (ε : σ → G → ℂ)
    (U : σ → Submodule ℂ H) [∀ s, FiniteDimensional ℂ (U s)]
    (hφ : ∀ s : σ, IsIntegrableUnitaryTest μG ρ
      (eulerPoincareFacetFun (K s) (vol s) (ε s)))
    (hproj : ∀ s : σ,
      integratedUnitaryCLM μG ρ (eulerPoincareFacetFun (K s) (vol s) (ε s)) =
        (U s).starProjection) :
    (integratedUnitaryCLM μG ρ (eulerPoincareTestFun K dim vol ε) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) ∧
    hilbertOperatorTrace (integratedUnitaryCLM μG ρ (eulerPoincareTestFun K dim vol ε)) =
      ∑ s : σ, (-1 : ℂ) ^ dim s * (Module.finrank ℂ (U s) : ℂ) := by
  have hterm_int : ∀ s ∈ (Finset.univ : Finset σ),
      IsIntegrableUnitaryTest μG ρ
        ((-1 : ℂ) ^ dim s • eulerPoincareFacetFun (K s) (vol s) (ε s)) :=
    fun s _ ↦ (integratedUnitaryCLM_smul μG ρ ((-1 : ℂ) ^ dim s) (hφ s)).1
  have hsum := integratedUnitaryCLM_finset_sum Finset.univ μG ρ
    (fun s ↦ (-1 : ℂ) ^ dim s • eulerPoincareFacetFun (K s) (vol s) (ε s)) hterm_int
  have hR_eq : integratedUnitaryCLM μG ρ (eulerPoincareTestFun K dim vol ε) =
      ∑ s : σ, (-1 : ℂ) ^ dim s • (U s).starProjection := by
    rw [eulerPoincareTestFun_eq_sum_facetFun, hsum.2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(integratedUnitaryCLM_smul μG ρ ((-1 : ℂ) ^ dim s) (hφ s)).2, hproj s]
  rw [hR_eq]
  have htc_term : ∀ s : σ, ((-1 : ℂ) ^ dim s • (U s).starProjection) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    fun s ↦ Submodule.smul_mem _ _ (starProjection_mem_traceClass_of_finiteDimensional (U s))
  refine ⟨Submodule.sum_mem _ fun s _ ↦ htc_term s, ?_⟩
  rw [hilbertOperatorTrace_finset_sum
    (fun s _ ↦ hasSummableDiagonalTraceOp_of_mem_traceClass (htc_term s) _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hilbertOperatorTrace_smul, operatorTrace_starProjection_eq_finrank]

end IntegratedLinearityAndProjections

end EulerPoincareTestFunctions

/-! ### 5. Algebraic Hopf–Lefschetz Trace Theorem for Finite Cochain Complexes -/

section HopfLefschetzCochainComplex

variable {𝕜 : Type*} [Field 𝕜] {N : ℕ}
variable {C : Fin (N + 1) → Type*} [∀ q, AddCommGroup (C q)] [∀ q, Module 𝕜 (C q)]

/-- Degree-$q$ cocycle subspace $Z^q = \ker(d^q)$ for $q < N$ and $Z^N = C^N$ for $q = N$. -/
def cochainCocycles (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    ∀ q : Fin (N + 1), Submodule 𝕜 (C q) :=
  Fin.lastCases (motive := fun q ↦ Submodule 𝕜 (C q)) ⊤ (fun q ↦ LinearMap.ker (d q))

/-- Definitional equality for `cochainCocycles`. -/
lemma cochainCocycles_def (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    cochainCocycles d =
      Fin.lastCases (motive := fun q ↦ Submodule 𝕜 (C q)) ⊤ (fun q ↦ LinearMap.ker (d q)) := by
  rfl

/-- Evaluation of `cochainCocycles` at $q < N$. -/
@[simp, grind =] lemma cochainCocycles_castSucc (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ)
    (q : Fin N) :
    cochainCocycles d q.castSucc = LinearMap.ker (d q) := by
  rw [cochainCocycles_def]
  exact Fin.lastCases_castSucc q

/-- Evaluation of `cochainCocycles` at the top degree $N$. -/
@[simp, grind =] lemma cochainCocycles_last (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    cochainCocycles d (Fin.last N) = ⊤ := by
  rw [cochainCocycles_def]
  exact Fin.lastCases_last

/-- Degree-$q$ coboundary subspace $B^0 = 0$ and $B^{q+1} = \mathrm{im}(d^q)$ for $q < N$. -/
def cochainCoboundaries (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    ∀ q : Fin (N + 1), Submodule 𝕜 (C q) :=
  Fin.cases (motive := fun q ↦ Submodule 𝕜 (C q)) ⊥ (fun q ↦ LinearMap.range (d q))

/-- Definitional equality for `cochainCoboundaries`. -/
lemma cochainCoboundaries_def (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    cochainCoboundaries d =
      Fin.cases (motive := fun q ↦ Submodule 𝕜 (C q)) ⊥ (fun q ↦ LinearMap.range (d q)) := by
  rfl

/-- Evaluation of `cochainCoboundaries` at degree $0$. -/
@[simp, grind =] lemma cochainCoboundaries_zero (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    cochainCoboundaries d 0 = ⊥ := by
  rw [cochainCoboundaries_def]
  exact Fin.cases_zero

/-- Evaluation of `cochainCoboundaries` at degree $q + 1$. -/
@[simp, grind =] lemma cochainCoboundaries_succ (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ)
    (q : Fin N) :
    cochainCoboundaries d q.succ = LinearMap.range (d q) := by
  rw [cochainCoboundaries_def]
  exact Fin.cases_succ q

private lemma mem_cocycles_of_eq_castSucc {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    {q : Fin (N + 1)} {j : Fin N} (hj : q = j.castSucc) {y : C q}
    (hy : d j (hj ▸ y) = 0) : y ∈ cochainCocycles d q := by
  subst hj
  rw [cochainCocycles_castSucc, LinearMap.mem_ker]
  exact hy

/-- Deriving $B^q \le Z^q$ from the differential condition $d^{q+1} \circ d^q = 0$. -/
theorem cochainCoboundaries_le_cocycles_of_comp_eq_zero
    {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    (hd : ∀ (i j : Fin N) (h : i.succ = j.castSucc) (x : C i.castSucc),
      d j (h ▸ d i x) = 0) :
    ∀ q : Fin (N + 1), cochainCoboundaries d q ≤ cochainCocycles d q := by
  intro q
  by_cases h0 : q = 0
  · subst h0; simp
  · by_cases hN : q = Fin.last N
    · subst hN; simp
    · have hq0 : 0 < (q : ℕ) := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
      have hqN : (q : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 q.2) (fun h ↦ hN (Fin.ext h))
      let i : Fin N := ⟨(q : ℕ) - 1, by omega⟩
      let j : Fin N := ⟨(q : ℕ), hqN⟩
      have hqi : i.succ = q := Fin.ext (by dsimp [i]; omega)
      have hqj : q = j.castSucc := Fin.ext rfl
      have haux : ∀ (q' : Fin (N + 1)), i.succ = q' → q' = j.castSucc →
          cochainCoboundaries d q' ≤ cochainCocycles d q' := by
        rintro _ rfl hj
        rw [cochainCoboundaries_succ]
        rintro _ ⟨x, rfl⟩
        exact mem_cocycles_of_eq_castSucc hj (hd i j hj x)
      exact haux q hqi hqj

/-- Degree-$q$ cohomology space $H^q(C) = Z^q / B^q$ of a finite cochain complex. -/
abbrev cochainCohomology (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) (q : Fin (N + 1)) :=
  cochainCocycles d q ⧸ (cochainCoboundaries d q).comap (cochainCocycles d q).subtype

/-- Predicate that a degreewise linear endomorphism $A = (A^q)$ commutes with all differentials:
$d^q \circ A^q = A^{q+1} \circ d^q$. -/
def IsCochainEndo (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ)
    (A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q) : Prop :=
  ∀ q : Fin N, (d q).comp (A q.castSucc) = (A q.succ).comp (d q)

/-- Definitional equality for `IsCochainEndo`. -/
lemma isCochainEndo_def (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ)
    (A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q) :
    IsCochainEndo d A = (∀ q : Fin N, (d q).comp (A q.castSucc) = (A q.succ).comp (d q)) := by
  rfl

/-- Pointwise characterization of `IsCochainEndo`. -/
@[grind =] lemma isCochainEndo_iff (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ)
    (A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q) :
    IsCochainEndo d A ↔
      ∀ (q : Fin N) (x : C q.castSucc), d q (A q.castSucc x) = A q.succ (d q x) := by
  exact ⟨fun h q x ↦ LinearMap.congr_fun (h q) x, fun h q ↦ LinearMap.ext (h q)⟩

/-- The identity is a cochain endomorphism. -/
@[simp] lemma isCochainEndo_id (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ) :
    IsCochainEndo d (fun _ ↦ LinearMap.id) := by
  intro q; rfl

/-- A cochain endomorphism preserves every cocycle subspace $Z^q$. -/
lemma IsCochainEndo.mapsTo_cocycles {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    {A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q} (hA : IsCochainEndo d A) :
    ∀ (q : Fin (N + 1)) (x : C q), x ∈ cochainCocycles d q → A q x ∈ cochainCocycles d q := by
  intro q
  refine Fin.lastCases (fun _ _ ↦ by simp) (fun i x hx ↦ ?_) q
  simp only [cochainCocycles_castSucc, LinearMap.mem_ker] at hx ⊢
  rw [(isCochainEndo_iff d A).1 hA i x, hx, map_zero]

/-- A cochain endomorphism preserves every coboundary subspace $B^q$. -/
lemma IsCochainEndo.mapsTo_coboundaries {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    {A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q} (hA : IsCochainEndo d A) :
    ∀ (q : Fin (N + 1)) (x : C q),
      x ∈ cochainCoboundaries d q → A q x ∈ cochainCoboundaries d q := by
  intro q
  refine Fin.cases (fun x hx ↦ ?_) (fun i x hx ↦ ?_) q
  · simp only [cochainCoboundaries_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · simp only [cochainCoboundaries_succ, LinearMap.mem_range] at hx ⊢
    rcases hx with ⟨y, rfl⟩
    exact ⟨A i.castSucc y, (isCochainEndo_iff d A).1 hA i y⟩

/-- Induced endomorphism $H^q(A) : H^q(C) \to H^q(C)$ on degree-$q$ cohomology. -/
def cochainCohomologyMap {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    {A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q} (hA : IsCochainEndo d A) (q : Fin (N + 1)) :
    cochainCohomology d q →ₗ[𝕜] cochainCohomology d q :=
  Submodule.mapQ
    ((cochainCoboundaries d q).comap (cochainCocycles d q).subtype)
    ((cochainCoboundaries d q).comap (cochainCocycles d q).subtype)
    ((A q).restrict (hA.mapsTo_cocycles q))
    (fun z hz ↦ hA.mapsTo_coboundaries q z.1 hz)

/-- Definitional equality for `cochainCohomologyMap`. -/
lemma cochainCohomologyMap_def {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    {A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q} (hA : IsCochainEndo d A) (q : Fin (N + 1)) :
    cochainCohomologyMap hA q =
      Submodule.mapQ
        ((cochainCoboundaries d q).comap (cochainCocycles d q).subtype)
        ((cochainCoboundaries d q).comap (cochainCocycles d q).subtype)
        ((A q).restrict (hA.mapsTo_cocycles q))
        (fun z hz ↦ hA.mapsTo_coboundaries q z.1 hz) := by
  rfl

/-- Evaluation of `cochainCohomologyMap` on a cohomology class $[z]$. -/
@[simp, grind =] lemma cochainCohomologyMap_mkQ {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    {A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q} (hA : IsCochainEndo d A) (q : Fin (N + 1))
    (z : cochainCocycles d q) :
    cochainCohomologyMap hA q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨A q z.1, hA.mapsTo_cocycles q z.1 z.2⟩ := by
  rfl

/-- The identity cochain endomorphism induces the identity on every cohomology group. -/
@[simp] lemma cochainCohomologyMap_id (d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ)
    (q : Fin (N + 1)) :
    cochainCohomologyMap (isCochainEndo_id d) q = LinearMap.id := by
  exact LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun _ ↦ rfl

/-- **Algebraic Hopf–Lefschetz Trace Theorem**: For a finite-dimensional cochain complex
$C^0 \to \cdots \to C^N$ with $B^q \le Z^q$ and any cochain endomorphism $A$,
$\sum_{q=0}^N (-1)^q \mathrm{Tr}(A^q) = \sum_{q=0}^N (-1)^q \mathrm{Tr}(H^q(A))$. -/
theorem alternating_trace_eq_cohomology [∀ q, FiniteDimensional 𝕜 (C q)]
    {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    (hd : ∀ q : Fin (N + 1), cochainCoboundaries d q ≤ cochainCocycles d q)
    {A : ∀ q : Fin (N + 1), C q →ₗ[𝕜] C q} (hA : IsCochainEndo d A) :
    (∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * LinearMap.trace 𝕜 (C q) (A q)) =
      ∑ q : Fin (N + 1),
        (-1 : 𝕜) ^ (q : ℕ) * LinearMap.trace 𝕜 (cochainCohomology d q)
          (cochainCohomologyMap hA q) := by
  let AZ : ∀ q, cochainCocycles d q →ₗ[𝕜] cochainCocycles d q :=
    fun q ↦ (A q).restrict (hA.mapsTo_cocycles q)
  let AB : ∀ q, cochainCoboundaries d q →ₗ[𝕜] cochainCoboundaries d q :=
    fun q ↦ (A q).restrict (hA.mapsTo_coboundaries q)
  have hZH : ∀ q : Fin (N + 1),
      LinearMap.trace 𝕜 (cochainCocycles d q) (AZ q) =
        LinearMap.trace 𝕜 (cochainCoboundaries d q) (AB q) +
          LinearMap.trace 𝕜 (cochainCohomology d q) (cochainCohomologyMap hA q) := by
    intro q
    let iB : cochainCoboundaries d q →ₗ[𝕜] cochainCocycles d q := Submodule.inclusion (hd q)
    let πQ : cochainCocycles d q →ₗ[𝕜] cochainCohomology d q :=
      ((cochainCoboundaries d q).comap (cochainCocycles d q).subtype).mkQ
    have hex : Function.Exact iB πQ := by
      rw [LinearMap.exact_iff]
      ext z
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hz
        have hmem : z.1 ∈ cochainCoboundaries d q := by
          simpa [πQ, Submodule.Quotient.mk_eq_zero] using hz
        exact ⟨⟨z.1, hmem⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        simp [πQ, iB, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.trace_eq_add_of_exact (i := iB) (π := πQ)
      (Submodule.inclusion_injective (hd q)) (Submodule.mkQ_surjective _)
      hex (by ext; rfl) (by ext; rfl)
  have hCB : ∀ q : Fin N,
      LinearMap.trace 𝕜 (C q.castSucc) (A q.castSucc) =
        LinearMap.trace 𝕜 (cochainCocycles d q.castSucc) (AZ q.castSucc) +
          LinearMap.trace 𝕜 (cochainCoboundaries d q.succ) (AB q.succ) := by
    intro q
    let iZ : cochainCocycles d q.castSucc →ₗ[𝕜] C q.castSucc :=
      (cochainCocycles d q.castSucc).subtype
    let eB : LinearMap.range (d q) ≃ₗ[𝕜] cochainCoboundaries d q.succ :=
      LinearEquiv.ofEq _ _ (cochainCoboundaries_succ d q).symm
    let πB : C q.castSucc →ₗ[𝕜] cochainCoboundaries d q.succ :=
      eB.toLinearMap.comp (d q).rangeRestrict
    have hex : Function.Exact iZ πB := by
      rw [LinearMap.exact_iff]
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      have hker : πB x = 0 ↔ d q x = 0 := by simp [πB, eB, Subtype.ext_iff]
      rw [hker]
      constructor
      · intro hx
        have hmem : x ∈ cochainCocycles d q.castSucc := by
          rw [cochainCocycles_castSucc]; exact hx
        exact ⟨⟨x, hmem⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        exact (SetLike.ext_iff.1 (cochainCocycles_castSucc d q) z.1).1 z.2
    have hcommB : πB.comp (A q.castSucc) = (AB q.succ).comp πB := by
      ext x
      exact (isCochainEndo_iff d A).1 hA q x
    exact LinearMap.trace_eq_add_of_exact (i := iZ) (π := πB)
      (Submodule.injective_subtype _)
      (eB.surjective.comp (LinearMap.surjective_rangeRestrict (d q)))
      hex (by ext; rfl) hcommB
  have hlast : LinearMap.trace 𝕜 (C (Fin.last N)) (A (Fin.last N)) =
      LinearMap.trace 𝕜 (cochainCocycles d (Fin.last N)) (AZ (Fin.last N)) := by
    let e : cochainCocycles d (Fin.last N) ≃ₗ[𝕜] C (Fin.last N) :=
      (LinearEquiv.ofEq _ _ (cochainCocycles_last d)).trans Submodule.topEquiv
    have hconj : e.conj (AZ (Fin.last N)) = A (Fin.last N) := by ext x; rfl
    rw [← hconj, LinearMap.trace_conj']
  have hB0 : LinearMap.trace 𝕜 (cochainCoboundaries d 0) (AB 0) = 0 := by
    have h0 : AB 0 = 0 := by
      ext x
      have hx : (x : C 0) = 0 :=
        (Submodule.mem_bot 𝕜).1 ((SetLike.ext_iff.1 (cochainCoboundaries_zero d) x.1).1 x.2)
      change A 0 (x : C 0) = 0
      rw [hx, map_zero]
    rw [h0, map_zero]
  let b : Fin (N + 1) → 𝕜 := fun q ↦ LinearMap.trace 𝕜 (cochainCoboundaries d q) (AB q)
  let h : Fin (N + 1) → 𝕜 :=
    fun q ↦ LinearMap.trace 𝕜 (cochainCohomology d q) (cochainCohomologyMap hA q)
  have hsplit_C :
      (∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * LinearMap.trace 𝕜 (C q) (A q)) =
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * (b q.castSucc + h q.castSucc + b q.succ)) +
          (-1 : 𝕜) ^ N * (b (Fin.last N) + h (Fin.last N)) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Fin.val_castSucc, hCB q, hZH q.castSucc]
    · rw [Fin.val_last, hlast, hZH (Fin.last N)]
  have hsplit_h :
      (∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * h q) =
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * h q.castSucc) + (-1 : 𝕜) ^ N * h (Fin.last N) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
  have hsplit_b₁ :
      (∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * b q) =
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.castSucc) + (-1 : 𝕜) ^ N * b (Fin.last N) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
  have hsplit_b₂ :
      (∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * b q) =
        -(∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, neg_mul, mul_neg,
      Finset.sum_neg_distrib, b, hB0, zero_add]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsplit_C]
  have hexpand :
      (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * (b q.castSucc + h q.castSucc + b q.succ)) =
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.castSucc) +
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * h q.castSucc) +
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.succ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hexpand]
  have hcancel :
      (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.castSucc) + (-1 : 𝕜) ^ N * b (Fin.last N) +
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.succ) = 0 := by
    rw [← hsplit_b₁, hsplit_b₂, neg_add_cancel]
  calc (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.castSucc) +
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * h q.castSucc) +
        (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.succ) +
        (-1 : 𝕜) ^ N * (b (Fin.last N) + h (Fin.last N))
      = ((∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.castSucc) + (-1 : 𝕜) ^ N * b (Fin.last N) +
          (∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * b q.succ)) +
        ((∑ q : Fin N, (-1 : 𝕜) ^ (q : ℕ) * h q.castSucc) + (-1 : 𝕜) ^ N * h (Fin.last N)) := by
          ring
    _ = 0 + ∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * h q := by rw [hcancel, ← hsplit_h]
    _ = ∑ q : Fin (N + 1), (-1 : 𝕜) ^ (q : ℕ) * h q := zero_add _

/-- **Euler–Poincaré dimension identity**: Evaluating the Hopf–Lefschetz trace theorem at
$A = \mathrm{id}$ over a characteristic-zero field gives
$\sum_{q=0}^N (-1)^q \dim C^q = \sum_{q=0}^N (-1)^q \dim H^q(C)$ in $\mathbb{Z}$. -/
theorem eulerPoincare_finrank_eq_cohomology [CharZero 𝕜] [∀ q, FiniteDimensional 𝕜 (C q)]
    {d : ∀ q : Fin N, C q.castSucc →ₗ[𝕜] C q.succ}
    (hd : ∀ q : Fin (N + 1), cochainCoboundaries d q ≤ cochainCocycles d q) :
    (∑ q : Fin (N + 1), (-1 : ℤ) ^ (q : ℕ) * (Module.finrank 𝕜 (C q) : ℤ)) =
      ∑ q : Fin (N + 1), (-1 : ℤ) ^ (q : ℕ) * (Module.finrank 𝕜 (cochainCohomology d q) : ℤ) := by
  apply Int.cast_injective (α := 𝕜)
  have htr := alternating_trace_eq_cohomology (𝕜 := 𝕜) hd (isCochainEndo_id d)
  simp only [cochainCohomologyMap_id, LinearMap.trace_id] at htr
  simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using htr

end HopfLefschetzCochainComplex

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Concrete cuspidal test function witness on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}
\times \mathbb{Z}/2\mathbb{Z})$ with unipotent subgroup $N = \{(0, 0), (0, 1)\}$: exhibits an
$N$-cuspidal function annihilating the $N$-invariant vector $e_0$ and acting as the identity on
the cuspidal sign-character complement $e_1$, alongside the negative witness that the constant
function $1$ is not $N$-cuspidal. -/
private theorem exists_cuspidal_witness_and_noncuspidal :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    ∃ (mG : MeasurableSpace G) (N : Subgroup G)
      (ρ : G →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (f_cusp f_noncusp : G → ℂ),
      let _ : MeasurableSpace G := mG
      IsCuspidalTestFun (Measure.count : Measure N) f_cusp ∧
      ¬ IsCuspidalTestFun (Measure.count : Measure N) f_noncusp ∧
      (∀ n : N, ρ (n : G) (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
        EuclideanSpace.basisFun (Fin 2) ℂ 0) ∧
      integratedUnitaryCLM Measure.count ρ f_cusp
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 ∧
      integratedUnitaryCLM Measure.count ρ f_cusp
        (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
        EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
  dsimp only
  classical
  let G := Multiplicative (ZMod 2 × ZMod 2)
  let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableMul G :=
    ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩
  let N : Subgroup G :=
    { carrier := {g : G | (Multiplicative.toAdd g).1 = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 = 0
        rw [ha, hb, zero_add]
      one_mem' := rfl
      inv_mem' := fun {a} ha ↦ by
        change -((Multiplicative.toAdd a).1) = 0
        rw [ha, neg_zero] }
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    rcases z with ⟨n, hn⟩
    interval_cases n
    · left; rfl
    · right; rfl
  let χ : G → ℂ := fun g ↦ if (Multiplicative.toAdd g).2 = 0 then 1 else -1
  have hχ_mul : ∀ a b : G, χ (a * b) = χ a * χ b := by
    intro a b
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    change (if (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2 = 0 then (1 : ℂ) else -1) =
      (if (Multiplicative.toAdd a).2 = 0 then (1 : ℂ) else -1) *
        (if (Multiplicative.toAdd b).2 = 0 then (1 : ℂ) else -1)
    rcases h01 (Multiplicative.toAdd a).2 with ha | ha <;>
      rcases h01 (Multiplicative.toAdd b).2 with hb | hb <;>
      simp [ha, hb, h11]
  have hχ_sq : ∀ g : G, χ g * χ g = 1 := fun g ↦ by
    dsimp only [χ]; split_ifs <;> norm_num
  have hχ_norm : ∀ g : G, ‖χ g‖ = 1 := fun g ↦ by
    dsimp only [χ]; split_ifs <;> simp
  let ρMap : G → (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) := fun g ↦
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, χ g * v 1]
      invFun := fun v ↦ WithLp.toLp 2 ![v 0, χ g * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun v ↦ by
        ext i; fin_cases i
        · simp
        · simp [← mul_assoc, hχ_sq g]
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · simp
        · simp [← mul_assoc, hχ_sq g]
      norm_map' := fun v ↦ by
        change ‖WithLp.toLp 2 ![v 0, χ g * v 1]‖ = ‖v‖
        have hsq : ‖WithLp.toLp 2 ![v 0, χ g * v 1]‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]
          simp [hχ_norm g]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, χ g * v 1]), norm_nonneg v] }
  let ρ : G →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := ρMap
      map_one' := by ext v i; fin_cases i <;> simp [ρMap, χ]
      map_mul' := fun a b ↦ by ext v i; fin_cases i <;> simp [ρMap, hχ_mul a b, mul_assoc] }
  let f_cusp : G → ℂ := fun g ↦ (1 / 4 : ℂ) * χ g
  let f_noncusp : G → ℂ := fun _ ↦ 1
  have hcusp : IsCuspidalTestFun (Measure.count : Measure N) f_cusp := by
    intro x y
    rw [integral_count]
    let n0 : N := ⟨Multiplicative.ofAdd (0, 0), rfl⟩
    let n1 : N := ⟨Multiplicative.ofAdd (0, 1), rfl⟩
    have huniv : (Finset.univ : Finset N) = {n0, n1} := by
      ext n
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases n with ⟨g, hg⟩
      change (Multiplicative.toAdd g).1 = 0 at hg
      rcases h : Multiplicative.toAdd g with ⟨a, b⟩
      rw [h] at hg
      dsimp only at hg
      subst hg
      rcases h01 b with rfl | rfl
      · left; exact Subtype.ext (Multiplicative.toAdd.injective (by simpa [n0] using h))
      · right; exact Subtype.ext (Multiplicative.toAdd.injective (by simpa [n1] using h))
    have hne : n0 ≠ n1 :=
      fun h ↦ zero_ne_one (congrArg (fun u : N ↦ (Multiplicative.toAdd u.1).2) h)
    rw [huniv, Finset.sum_pair hne]
    have hχ0 : χ (n0 : G) = 1 := rfl
    have hχ1 : χ (n1 : G) = -1 := by simp [χ, n1]
    simp only [f_cusp, hχ_mul, hχ0, hχ1]
    ring
  have hnoncusp : ¬ IsCuspidalTestFun (Measure.count : Measure N) f_noncusp := by
    intro h
    have h0 := h 1 1
    rw [integral_count] at h0
    have hcard_pos : (0 : ℕ) < Fintype.card N := Fintype.card_pos_iff.2 ⟨⟨1, rfl⟩⟩
    simp only [f_noncusp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h0
    omega
  have hNinv : ∀ n : N, ρ (n : G) (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      EuclideanSpace.basisFun (Fin 2) ℂ 0 := fun n ↦ by
    ext i; fin_cases i <;> simp [ρ, ρMap, EuclideanSpace.basisFun_apply]
  have hint : IsIntegrableUnitaryTest Measure.count ρ f_cusp :=
    (isIntegrableUnitaryTest_iff _ _ _).2
      ⟨Integrable.of_finite, fun _ ↦ Integrable.of_finite⟩
  have he0 : integratedUnitaryCLM Measure.count ρ f_cusp
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) = 0 := by
    have _ : Nonempty N := ⟨⟨1, rfl⟩⟩
    have hμN : (Measure.count : Measure N) Set.univ ≠ 0 := by simp
    exact integratedUnitaryCLM_eq_zero_of_isCuspidal_on_NInvariant hμN hint hcusp hNinv
      Integrable.of_finite
  have he1 : integratedUnitaryCLM Measure.count ρ f_cusp
      (EuclideanSpace.basisFun (Fin 2) ℂ 1) =
      EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    rw [integratedUnitaryCLM_apply_of_isIntegrable Measure.count ρ hint,
      integral_count]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases i
    · simp [ρ, ρMap, EuclideanSpace.basisFun_apply]
    · have hterm : ∀ g : G,
          (f_cusp g • ρ g (EuclideanSpace.basisFun (Fin 2) ℂ 1)) 1 = (1 / 4 : ℂ) := fun g ↦ by
        simp [f_cusp, ρ, ρMap, EuclideanSpace.basisFun_apply, mul_assoc, hχ_sq g]
      have hcard : Fintype.card G = 4 := by
        dsimp only [G]
        rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod, ZMod.card]
      have hsum : (∑ g : G, (f_cusp g • ρ g (EuclideanSpace.basisFun (Fin 2) ℂ 1)).ofLp 1) =
          1 := by
        simp only [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        norm_num
      simpa [EuclideanSpace.basisFun_apply] using hsum
  exact ⟨⊤, N, ρ, f_cusp, f_noncusp, hcusp, hnoncusp, hNinv, he0, he1⟩

/-- Concrete twisted spectral trace witness on $\mathbb{C}^3$: with $\theta$ fixing coordinate $0$
and swapping $1 \leftrightarrow 2$ and diagonal $R = \mathrm{diag}(5, 7, 11)$, each block $V_i$ is
$1$-dimensional, $\mathrm{Tr}(R) = 23$, while the non-$\theta$-stable $2$-dimensional block
contributes $0$ so $\mathrm{Tr}(R \circ I_\theta) = 5$. -/
private theorem exists_twisted_spectral_trace_cancellation_witness :
    let H := EuclideanSpace ℂ (Fin 3)
    ∃ (V : Fin 3 → Submodule ℂ H) (_ : ∀ i, CompleteSpace (V i))
      (σ : Fin 3 ≃ Fin 3) (R Iθ : H →L[ℂ] H),
      (∀ i : Fin 3, Module.finrank ℂ (V i) = 1) ∧
      OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) ∧
      (⨆ i, V i).topologicalClosure = ⊤ ∧
      σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧
      (∀ i, ∀ v ∈ V i, R v ∈ V i) ∧ (∀ i, ∀ v ∈ V i, Iθ v ∈ V (σ i)) ∧
      (∀ v ∈ V 1, ⟪v, (R.comp Iθ) v⟫_ℂ = 0) ∧ (∀ v ∈ V 2, ⟪v, (R.comp Iθ) v⟫_ℂ = 0) ∧
      hilbertOperatorTrace R = 23 ∧ hilbertOperatorTrace (R.comp Iθ) = 5 := by
  dsimp only
  let H := EuclideanSpace ℂ (Fin 3)
  let e := EuclideanSpace.basisFun (Fin 3) ℂ
  let V : Fin 3 → Submodule ℂ H := fun i ↦ ℂ ∙ e i
  have hdim : ∀ i : Fin 3, Module.finrank ℂ (V i) = 1 :=
    fun i ↦ finrank_span_singleton (e.orthonormal.ne_zero i)
  have hOrtho : OrthogonalFamily ℂ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) := by
    rw [orthogonalFamily_iff_pairwise]; intro i j hij
    change (ℂ ∙ e i) ⟂ (ℂ ∙ e j); rw [Submodule.isOrtho_span]
    rintro _ rfl _ rfl; exact e.orthonormal.2 hij
  have hSpan : (⨆ i : Fin 3, V i).topologicalClosure = ⊤ := by
    have htop : (⨆ i : Fin 3, V i) = ⊤ := eq_top_iff.2 fun x _ ↦ by
      rw [← e.sum_repr x]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.mem_iSup_of_mem i (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rw [htop, eq_top_iff]; exact Submodule.le_topologicalClosure ⊤
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap (1 : Fin 3) 2
  let w : Fin 3 → ℂ := ![5, 7, 11]
  let Rlin : H →ₗ[ℂ] H :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ w i * v i
      map_add' := fun u v ↦ by ext i; change w i * (u i + v i) = w i * u i + w i * v i; ring
      map_smul' := fun c v ↦ by ext i; change w i * (c * v i) = c * (w i * v i); ring }
  let R : H →L[ℂ] H := Rlin.toContinuousLinearMap
  let Ilin : H →ₗ[ℂ] H :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (σ i)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
  let Iθ : H →L[ℂ] H := Ilin.toContinuousLinearMap
  have he_coord : ∀ i j : Fin 3, (e i) j = if j = i then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.basisFun_apply]
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hR : ∀ i, ∀ v ∈ V i, R v ∈ V i := by
    intro i v hv; rcases Submodule.mem_span_singleton.1 hv with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨c * w i, ?_⟩
    ext j; change c * w i * (e i) j = w j * (c * (e i) j); rw [he_coord]
    split_ifs with hj <;> [subst hj; skip] <;> ring
  have hI : ∀ i, ∀ v ∈ V i, Iθ v ∈ V (σ i) := by
    intro i v hv; rcases Submodule.mem_span_singleton.1 hv with ⟨c, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    ext j; change c * (e (σ i)) j = c * (e i) (σ j)
    fin_cases i <;> fin_cases j <;> simp [hσ0, hσ1, hσ2, he_coord]
  have htc : ∀ A : H →L[ℂ] H,
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := fun A ↦
    ContinuousLinearMap.id_comp A ▸ (isHilbertSchmidtOp_of_finiteDimensional _).comp_mem_traceClass
      (isHilbertSchmidtOp_of_finiteDimensional _)
  have hR_tr : hilbertOperatorTrace R = 23 := by
    rw [← tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass (htc R) e.toHilbertBasis,
      tsum_fintype, Fin.sum_univ_three]
    have hRe : ∀ i : Fin 3, ⟪e i, R (e i)⟫_ℂ = w i := fun i ↦ by
      have hact : R (e i) = w i • e i := by
        ext j; change w j * (e i) j = w i * (e i) j; rw [he_coord]
        split_ifs with h <;> [subst h; skip] <;> ring
      rw [hact, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
    simp only [OrthonormalBasis.coe_toHilbertBasis, hRe, w]; norm_num
  have htr : hilbertOperatorTrace (R.comp Iθ) = 5 := by
    rw [operatorTrace_twisted_eq_sum_fixed hOrtho hSpan σ (htc _) hR hI]
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ σ i = i) = {0} := by
      ext i; fin_cases i <;> simp [hσ0, hσ1, hσ2]
    rw [hfilt, Finset.sum_singleton]
    have hcomp_tc := compressSubmodule_mem_traceClass (V 0) (htc (R.comp Iθ))
    let b0 : HilbertBasis (Fin 1) ℂ (V 0) :=
      HilbertBasis.mkOfOrthogonalEqBot
        (v := fun _ : Fin 1 ↦ ⟨e 0, Submodule.mem_span_singleton_self _⟩)
        ⟨fun _ ↦ e.orthonormal.1 0, fun a b hab ↦ by
          fin_cases a; fin_cases b; exact (hab rfl).elim⟩
        ((Submodule.eq_bot_iff _).2 fun ⟨v, hv⟩ hperp ↦ by
          rcases Submodule.mem_span_singleton.1 hv with ⟨c, rfl⟩
          have h0 : ⟪(⟨e 0, Submodule.mem_span_singleton_self _⟩ : V 0),
              ⟨c • e 0, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal _ _).1 hperp _ (Submodule.subset_span ⟨0, rfl⟩)
          change ⟪e 0, c • e 0⟫_ℂ = 0 at h0
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 0] at h0
          apply Subtype.ext; simp [show c = 0 by simpa using h0])
    rw [← tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass hcomp_tc b0,
      tsum_fintype, Fin.sum_univ_one, inner_compressSubmodule_eq]
    have hb0 : (b0 0 : H) = e 0 :=
      congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) 0)
    rw [hb0, ContinuousLinearMap.comp_apply]
    have hRI0 : R (Iθ (e 0)) = (5 : ℂ) • e 0 := by
      ext j; change w j * (e 0) (σ j) = 5 * (e 0) j
      fin_cases j <;> simp [w, hσ0, hσ1, hσ2, he_coord]
    rw [hRI0, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]
    norm_num
  exact ⟨V, inferInstance, σ, R, Iθ, hdim, hOrtho, hSpan, hσ0, hσ1, hσ2, hR, hI,
    fun v hv ↦ inner_twisted_eq_zero_of_ne hOrtho σ hR hI (by decide) hv,
    fun v hv ↦ inner_twisted_eq_zero_of_ne hOrtho σ hR hI (by decide) hv, hR_tr, htr⟩

/-- Concrete Kottwitz Euler–Poincaré witness on a $1$-simplex ($C^0 = \mathbb{C}^2 \to C^1 =
\mathbb{C}^1$, modeling the $\mathrm{SL}_2$ Bruhat–Tits tree segment): proves
$\chi_{\mathrm{EP}}(\mathrm{triv}) = 1$ ($H^0 = \mathbb{C}, H^1 = 0$) and
$\chi_{\mathrm{EP}}(\mathrm{St}) = -1$ ($H^0 = 0, H^1 = \mathbb{C}$). -/
private theorem exists_kottwitz_eulerPoincare_simplex_witness :
    (∃ (C_triv : Fin 2 → Type) (_ : ∀ q, AddCommGroup (C_triv q))
      (_ : ∀ q, Module ℂ (C_triv q)) (_ : ∀ q, FiniteDimensional ℂ (C_triv q))
      (d_triv : ∀ q : Fin 1, C_triv q.castSucc →ₗ[ℂ] C_triv q.succ)
      (_ : ∀ q : Fin 2, cochainCoboundaries d_triv q ≤ cochainCocycles d_triv q),
      Module.finrank ℂ (C_triv 0) = 2 ∧ Module.finrank ℂ (C_triv 1) = 1 ∧
      Module.finrank ℂ (cochainCohomology d_triv 0) = 1 ∧
      Module.finrank ℂ (cochainCohomology d_triv 1) = 0 ∧
      (∑ q : Fin 2, (-1 : ℤ) ^ (q : ℕ) *
        (Module.finrank ℂ (cochainCohomology d_triv q) : ℤ)) = 1) ∧
    (∃ (C_st : Fin 2 → Type) (_ : ∀ q, AddCommGroup (C_st q))
      (_ : ∀ q, Module ℂ (C_st q)) (_ : ∀ q, FiniteDimensional ℂ (C_st q))
      (d_st : ∀ q : Fin 1, C_st q.castSucc →ₗ[ℂ] C_st q.succ)
      (_ : ∀ q : Fin 2, cochainCoboundaries d_st q ≤ cochainCocycles d_st q),
      Module.finrank ℂ (C_st 0) = 0 ∧ Module.finrank ℂ (C_st 1) = 1 ∧
      Module.finrank ℂ (cochainCohomology d_st 0) = 0 ∧
      Module.finrank ℂ (cochainCohomology d_st 1) = 1 ∧
      (∑ q : Fin 2, (-1 : ℤ) ^ (q : ℕ) *
        (Module.finrank ℂ (cochainCohomology d_st q) : ℤ)) = -1) := by
  constructor
  · let C_triv : Fin 2 → Type := fun q ↦ Fin (if q = 0 then 2 else 1) → ℂ
    let d0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) :=
      { toFun := fun x _ ↦ x 1 - x 0
        map_add' := fun _ _ ↦ by ext _; simp; ring
        map_smul' := fun _ _ ↦ by ext _; simp; ring }
    let d_triv : ∀ q : Fin 1, C_triv q.castSucc →ₗ[ℂ] C_triv q.succ := fun ⟨0, _⟩ ↦ d0
    have hd_triv : ∀ q : Fin 2, cochainCoboundaries d_triv q ≤ cochainCocycles d_triv q := by
      intro q; fin_cases q
      · simp
      · change cochainCoboundaries d_triv (Fin.last 1) ≤ cochainCocycles d_triv (Fin.last 1)
        rw [cochainCocycles_last]; exact le_top
    have hfr0 : Module.finrank ℂ (C_triv 0) = 2 := by simp [C_triv]
    have hfr1 : Module.finrank ℂ (C_triv 1) = 1 := by simp [C_triv]
    have hH1 : Module.finrank ℂ (cochainCohomology d_triv 1) = 0 := by
      have hrange : cochainCoboundaries d_triv 1 = ⊤ := by
        change cochainCoboundaries d_triv (0 : Fin 1).succ = ⊤
        rw [cochainCoboundaries_succ]
        exact LinearMap.range_eq_top.2 fun y ↦ ⟨![0, y 0], by ext i; fin_cases i; simp [d_triv, d0]⟩
      have _ : Subsingleton (cochainCohomology d_triv 1) := by
        rw [cochainCohomology, hrange, Submodule.comap_top]; infer_instance
      exact Module.finrank_zero_of_subsingleton
    have hEP := eulerPoincare_finrank_eq_cohomology (𝕜 := ℂ) hd_triv
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hEP
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, hfr0, hfr1, hH1,
      Nat.cast_ofNat, Nat.cast_zero, neg_zero, add_zero] at hEP
    have hH0 : Module.finrank ℂ (cochainCohomology d_triv 0) = 1 := by omega
    refine ⟨C_triv, inferInstance, inferInstance, inferInstance, d_triv, hd_triv,
      hfr0, hfr1, hH0, hH1, by rw [Fin.sum_univ_two]; simp [hH0, hH1]⟩
  · let C_st : Fin 2 → Type := fun q ↦ Fin (if q = 0 then 0 else 1) → ℂ
    let d_st : ∀ q : Fin 1, C_st q.castSucc →ₗ[ℂ] C_st q.succ := fun _ ↦ 0
    have hd_st : ∀ q : Fin 2, cochainCoboundaries d_st q ≤ cochainCocycles d_st q := by
      intro q; fin_cases q
      · simp
      · change cochainCoboundaries d_st (Fin.last 1) ≤ cochainCocycles d_st (Fin.last 1)
        rw [cochainCocycles_last]; exact le_top
    have hfr0 : Module.finrank ℂ (C_st 0) = 0 := by simp [C_st]
    have hfr1 : Module.finrank ℂ (C_st 1) = 1 := by simp [C_st]
    have hH0 : Module.finrank ℂ (cochainCohomology d_st 0) = 0 := by
      have _ : Subsingleton (C_st 0) := by dsimp [C_st]; infer_instance
      have _ : Subsingleton (cochainCohomology d_st 0) :=
        ⟨fun a b ↦ Submodule.Quotient.induction_on _ a fun x ↦
          Submodule.Quotient.induction_on _ b fun y ↦ by rw [Subsingleton.elim x y]⟩
      exact Module.finrank_zero_of_subsingleton
    have hEP := eulerPoincare_finrank_eq_cohomology (𝕜 := ℂ) hd_st
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hEP
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, hfr0, hfr1, hH0,
      Nat.cast_zero, zero_add] at hEP
    have hH1 : Module.finrank ℂ (cochainCohomology d_st 1) = 1 := by omega
    refine ⟨C_st, inferInstance, inferInstance, inferInstance, d_st, hd_st,
      hfr0, hfr1, hH0, hH1, by rw [Fin.sum_univ_two]; simp [hH0, hH1]⟩

end NonVacuityWitnesses

end PaperLib.RepresentationTheory.TwistedTrace
