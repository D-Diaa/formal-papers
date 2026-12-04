module

public import PaperLib.Analysis.UnboundedOperator.HilbertComplex
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Dynamics.BirkhoffSum.Average

import PaperLib.Analysis.ErgodicDualityPrinciple.CesaroPotential
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Operator-Theoretic Norm Ergodic Duality on Seminormed Spaces

Given a continuous $\mathbb{K}$-linear operator $T : E \to_L[\mathbb{K}] E$ on a seminormed space
$E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the operator Cesàro averages
$\mathrm{birkhoffAverage}(\mathbb{K}, T, \mathrm{id}, n, x) = n^{-1} \sum_{k=0}^{n-1} T^k x$
govern norm ergodic convergence through the interplay between the ergodic coboundary subspace
$\mathcal{B}_T = \mathrm{ran}(I - T)$ (`ContinuousLinearMap.ergodicCoboundarySubmodule`) and
the space of $T^*$-invariant continuous linear functionals $\varphi \in E^*$ ($\varphi \circ T =
\varphi$).

## Relationship to Hilbert complexes

Unlike `LinearPMap.HilbertComplex.coboundarySubmodule C k`, which is the degree-$k$ unreduced
coboundary subspace $\mathrm{im}(d_{k-1}) \subseteq Z^k(C) = \ker(d_k)$ inside the cocycle
subspace of a graded Hilbert complex of densely defined closed unbounded operators over
`RCLike 𝕜`, `ContinuousLinearMap.ergodicCoboundarySubmodule T` is the ambient range
$\mathrm{ran}(I - T) \subseteq E$ of a single continuous endomorphism $T : E \to_L[\mathbb{K}] E$
over any `[Semiring 𝕜]` topological module (without completeness, inner-product structure, or any
differential condition $(I - T)^2 = 0$; indeed
`ContinuousLinearMap.not_ergodicCoboundarySubmodule_le_ker_swapCLM`
shows $(I - T)^2 \neq 0$ even for the coordinate-swap contraction `swapCLM 𝕜`). When $E$ is a
Hilbert space over `RCLike 𝕜`, placing $I - T$ in degree $0$ and $0$ in higher degrees yields the
two-term graded complex `ContinuousLinearMap.hilbertComplexOfOneSub T`, whose degree-$1$ ambient
coboundary submodule coincides with `ergodicCoboundarySubmodule T` and whose degree-$1$ cocycle
coboundary `coboundarySubmodule 1` pulls back `ergodicCoboundarySubmodule T` identically along
the inclusion `⊤ → E`.

Without requiring completeness of $E$ or separation of points by the seminorm, Hahn–Banach
annihilator duality (`Submodule.exists_dual_eq_infDist` and
`Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero`) identifies the pseudometric distance
$\mathrm{infDist}(x, \mathcal{B}_T)$ with the attained supremum of $\lVert \varphi(x) \rVert$
over $T^*$-invariant functionals in the dual unit ball, and characterizes membership in the
seminorm closure $\overline{\mathcal{B}_T}$ by annihilation against all $T^*$-invariant dual
functionals.

When $T$ is a contraction ($\lVert T \rVert \le 1$), combining the operator Cesàro coboundary
identity from `CesaroPotential` with Fekete's subadditive lemma (`Subadditive.tendsto_lim`) proves
the quantitative four-way norm ergodic duality identity
$
  \lim_{n \to \infty} \lVert A_n(T, \mathrm{id})(x) \rVert
  = \inf_{n \ge 1} \lVert A_n(T, \mathrm{id})(x) \rVert
  = \mathrm{infDist}(x, \mathcal{B}_T)
  = \sup_{\varphi \circ T = \varphi,\, \lVert \varphi \rVert \le 1} \lVert \varphi(x) \rVert,
$
together with the four-way norm-ergodic vanishing equivalence, the Yosida–Kakutani–Sine fixed-point
convergence criterion, and explicit coordinate-swap witnesses on $\mathbb{K} \times \mathbb{K}$.

## Main declarations

- `ContinuousLinearMap.ergodicCoboundarySubmodule`: the ergodic coboundary submodule
  $\mathrm{ran}(I - T) = \{u - T u \mid u \in E\}$ of $T : E \to_L[\mathbb{K}] E$.
- `ContinuousLinearMap.hilbertComplexOfOneSub`,
  `ContinuousLinearMap.ergodicCoboundarySubmodule_eq_hilbertComplex_coboundaryInAmbient`,
  `ContinuousLinearMap.ergodicCoboundarySubmodule_comap_eq_hilbertComplex_coboundarySubmodule`,
  `ContinuousLinearMap.mem_ergodicCoboundarySubmodule_iff_mem_hilbertComplex_coboundarySubmodule`:
  two-term graded `LinearPMap.HilbertComplex` bridge on Hilbert spaces.
- `ContinuousLinearMap.comp_eq_self_iff_forall_ergodicCoboundary_eq_zero`,
  `ContinuousLinearMap.comp_eq_self_iff_forall_closure_ergodicCoboundary_eq_zero`: characterization
  of $T^*$-invariant dual functionals as the annihilator of $\mathcal{B}_T$ and of
  $\overline{\mathcal{B}_T}$.
- `ContinuousLinearMap.mem_topologicalClosure_ergodicCoboundarySubmodule_iff`: bipolar
  characterization of $\overline{\mathcal{B}_T}$ by $T^*$-invariant continuous linear functionals.
- `ContinuousLinearMap.norm_apply_le_infDist_ergodicCoboundarySubmodule`,
  `ContinuousLinearMap.exists_invariant_dual_eq_infDist`,
  `ContinuousLinearMap.infDist_ergodicCoboundarySubmodule_eq_iInf`,
  `ContinuousLinearMap.infDist_ergodicCoboundarySubmodule_eq_sSup_dual`: quantitative Hahn–Banach
  dual distance formula with attainment.
- `ContinuousLinearMap.subadditive_norm_birkhoffSum`,
  `ContinuousLinearMap.infDist_ergodicCoboundarySubmodule_le_norm_birkhoffAverage`,
  `ContinuousLinearMap.tendsto_norm_birkhoffAverage_infDist_ergodicCoboundarySubmodule`,
  `ContinuousLinearMap.sInf_norm_birkhoffAverage_eq_infDist_ergodicCoboundarySubmodule`,
  `ContinuousLinearMap.sInf_norm_birkhoffAverage_eq_sSup_dual`: Fekete subadditivity and four-way
  norm ergodic duality for contractions.
- `ContinuousLinearMap.tendsto_birkhoffAverage_zero_tfae`,
  `ContinuousLinearMap.tendsto_birkhoffAverage_zero_iff_mem_closure_ergodicCoboundary`,
  `ContinuousLinearMap.tendsto_birkhoffAverage_zero_iff_forall_invariant_dual_eq_zero`: four-way
  norm-ergodic vanishing equivalence.
- `ContinuousLinearMap.tendsto_birkhoffAverage_fixedPt_tfae`,
  `ContinuousLinearMap.tendsto_birkhoffAverage_iff_sub_mem_closure_ergodicCoboundary`,
  `ContinuousLinearMap.tendsto_birkhoffAverage_iff_forall_invariant_dual_eq`:
  Yosida–Kakutani–Sine fixed-point convergence criterion.
- `ContinuousLinearMap.swapCLM`, `ContinuousLinearMap.norm_swapCLM_le_one`,
  `ContinuousLinearMap.one_neg_one_mem_ergodicCoboundarySubmodule_swapCLM`,
  `ContinuousLinearMap.not_ergodicCoboundarySubmodule_le_ker_swapCLM`,
  `ContinuousLinearMap.infDist_one_neg_one_ergodicCoboundarySubmodule_swapCLM`,
  `ContinuousLinearMap.tendsto_birkhoffAverage_swapCLM_one_neg_one`,
  `ContinuousLinearMap.infDist_one_one_ergodicCoboundarySubmodule_swapCLM`,
  `ContinuousLinearMap.one_one_notMem_closure_ergodicCoboundarySubmodule_swapCLM`: non-vacuity and
  non-tautology witnesses for coordinate swap on $\mathbb{K} \times \mathbb{K}$.
-/

public section

namespace ContinuousLinearMap

/-! ### Ergodic coboundary subspace -/

section ErgodicCoboundarySubmodule

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The ergodic coboundary subspace $\mathcal{B}_T = \mathrm{ran}(I - T) = \{u - T u \mid u \in E\}$
of a continuous $\mathbb{K}$-linear endomorphism $T : E \to_L[\mathbb{K}] E$. Unlike
`LinearPMap.HilbertComplex.coboundarySubmodule`, this is an ambient range in `E` over any
`[Semiring 𝕜]` topological module without completeness, inner products, or $(I - T)^2 = 0$. -/
def ergodicCoboundarySubmodule (T : E →L[𝕜] E) : Submodule 𝕜 E :=
  LinearMap.range (LinearMap.id - T.toLinearMap)

/-- Definitional unfolding of `ContinuousLinearMap.ergodicCoboundarySubmodule` as
`LinearMap.range (LinearMap.id - T.toLinearMap)`. -/
lemma ergodicCoboundarySubmodule_def (T : E →L[𝕜] E) :
    ergodicCoboundarySubmodule T = LinearMap.range (LinearMap.id - T.toLinearMap) := by
  rfl

/-- Membership characterization of `ContinuousLinearMap.ergodicCoboundarySubmodule`:
`w ∈ ergodicCoboundarySubmodule T` if and only if `w = u - T u` for some `u : E`. -/
@[simp, grind =]
lemma mem_ergodicCoboundarySubmodule_iff {T : E →L[𝕜] E} {w : E} :
    w ∈ ergodicCoboundarySubmodule T ↔ ∃ u : E, u - T u = w := by
  simp [ergodicCoboundarySubmodule_def]

/-- Every coboundary vector $u - T u$ belongs to `ergodicCoboundarySubmodule T`. -/
lemma sub_apply_mem_ergodicCoboundarySubmodule (T : E →L[𝕜] E) (u : E) :
    u - T u ∈ ergodicCoboundarySubmodule T :=
  mem_ergodicCoboundarySubmodule_iff.mpr ⟨u, rfl⟩

end ErgodicCoboundarySubmodule

/-! ### Two-term Hilbert complex comparison on Hilbert spaces -/

section HilbertComplexBridge

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Two-term graded `LinearPMap.HilbertComplex` associated with a continuous linear endomorphism
$T : E \to_L[\mathbb{K}] E$ on a Hilbert space $E$: it places $E$ in every degree, uses
`d 0 := (I - T).toPMap ⊤` (closed because $I - T$ is continuous into a Hausdorff space), and
sets `d (k + 1) := 0`. -/
@[expose] def hilbertComplexOfOneSub (T : E →L[𝕜] E) : LinearPMap.HilbertComplex 𝕜 where
  space _ := E
  d
    | 0 => (ContinuousLinearMap.id 𝕜 E - T).toLinearMap.toPMap ⊤
    | _ + 1 => (0 : E →ₗ[𝕜] E).toPMap ⊤
  dense_domain
    | 0 => by rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
    | _ + 1 => by rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
  isClosed_d
    | 0 => by
      have hgraph :
          (((ContinuousLinearMap.id 𝕜 E - T).toLinearMap.toPMap ⊤).graph : Set (E × E)) =
            {p : E × E | p.1 - T p.1 = p.2} := by
        ext ⟨a, b⟩
        simp [LinearPMap.mem_graph_iff]
      rw [LinearPMap.IsClosed, hgraph]
      exact isClosed_eq (continuous_fst.sub (T.continuous.comp continuous_fst)) continuous_snd
    | _ + 1 => by
      have hgraph : (((0 : E →ₗ[𝕜] E).toPMap ⊤).graph : Set (E × E)) = {p : E × E | 0 = p.2} := by
        ext ⟨a, b⟩
        simp [LinearPMap.mem_graph_iff]
      rw [LinearPMap.IsClosed, hgraph]
      exact isClosed_eq continuous_const continuous_snd
  range_le_ker k := by
    cases k with
    | zero =>
      intro y _
      exact LinearPMap.mem_ker_iff.mpr ⟨⟨y, trivial⟩, rfl, rfl⟩
    | succ k =>
      intro y _
      exact LinearPMap.mem_ker_iff.mpr ⟨⟨y, trivial⟩, rfl, rfl⟩

/-- Every degree of `hilbertComplexOfOneSub T` has underlying space `E`. -/
@[simp]
lemma hilbertComplexOfOneSub_space (T : E →L[𝕜] E) (k : ℕ) :
    (hilbertComplexOfOneSub T).space k = E := by
  rfl

/-- Degree-`0` differential of `hilbertComplexOfOneSub T` is `(id - T).toLinearMap.toPMap ⊤`. -/
@[simp]
lemma hilbertComplexOfOneSub_d_zero (T : E →L[𝕜] E) :
    (hilbertComplexOfOneSub T).d 0 = (ContinuousLinearMap.id 𝕜 E - T).toLinearMap.toPMap ⊤ := by
  rfl

/-- Higher differentials `d (k + 1)` of `hilbertComplexOfOneSub T` vanish. -/
@[simp]
lemma hilbertComplexOfOneSub_d_succ (T : E →L[𝕜] E) (k : ℕ) :
    (hilbertComplexOfOneSub T).d (k + 1) = (0 : E →ₗ[𝕜] E).toPMap ⊤ := by
  rfl

/-- In degree `1`, every vector of `E` is a cocycle of `hilbertComplexOfOneSub T`. -/
@[simp]
lemma hilbertComplexOfOneSub_cocycleSubmodule_one (T : E →L[𝕜] E) :
    (hilbertComplexOfOneSub T).cocycleSubmodule 1 = ⊤ := by
  ext x
  simp only [LinearPMap.HilbertComplex.mem_cocycleSubmodule_iff, Submodule.mem_top, iff_true]
  exact ⟨trivial, rfl⟩

/-- On a Hilbert space `E`, `ergodicCoboundarySubmodule T` coincides with the degree-`1` ambient
coboundary submodule of `hilbertComplexOfOneSub T`. -/
theorem ergodicCoboundarySubmodule_eq_hilbertComplex_coboundaryInAmbient (T : E →L[𝕜] E) :
    ergodicCoboundarySubmodule T = (hilbertComplexOfOneSub T).coboundaryInAmbient 1 := by
  refine Submodule.ext fun w ↦ ?_
  have hL : w ∈ ergodicCoboundarySubmodule T ↔ ∃ u : E, u - T u = w :=
    mem_ergodicCoboundarySubmodule_iff
  have hR : w ∈ (hilbertComplexOfOneSub T).coboundaryInAmbient 1 ↔ ∃ u : E, u - T u = w := by
    rw [LinearPMap.HilbertComplex.coboundaryInAmbient_succ]
    constructor
    · intro hw
      rcases (PaperLib.LinearPMap.mem_range (f := (hilbertComplexOfOneSub T).d 0)).mp hw with
        ⟨u, hu⟩
      exact ⟨u.1, hu⟩
    · rintro ⟨u, rfl⟩
      exact (PaperLib.LinearPMap.mem_range (f := (hilbertComplexOfOneSub T).d 0)).mpr
        ⟨⟨u, trivial⟩, rfl⟩
  exact hL.trans hR.symm

/-- Elementwise equivalence between `ergodicCoboundarySubmodule T` and membership in
`(hilbertComplexOfOneSub T).coboundaryInAmbient 1`. -/
theorem mem_ergodicCoboundarySubmodule_iff_mem_hilbertComplex_coboundaryInAmbient
    (T : E →L[𝕜] E) {w : E} :
    w ∈ ergodicCoboundarySubmodule T ↔ w ∈ (hilbertComplexOfOneSub T).coboundaryInAmbient 1 := by
  rw [ergodicCoboundarySubmodule_eq_hilbertComplex_coboundaryInAmbient]
  exact Iff.rfl

/-- Pulling back `ergodicCoboundarySubmodule T` along the degree-`1` cocycle subspace embedding
equals `(hilbertComplexOfOneSub T).coboundarySubmodule 1`. -/
theorem ergodicCoboundarySubmodule_comap_eq_hilbertComplex_coboundarySubmodule (T : E →L[𝕜] E) :
    (ergodicCoboundarySubmodule T).comap ((hilbertComplexOfOneSub T).cocycleSubmodule 1).subtype =
      (hilbertComplexOfOneSub T).coboundarySubmodule 1 := by
  refine Submodule.ext fun z ↦ ?_
  have h1 :
      z ∈ (ergodicCoboundarySubmodule T).comap
        ((hilbertComplexOfOneSub T).cocycleSubmodule 1).subtype ↔
        (z.1 : E) ∈ ergodicCoboundarySubmodule T :=
    Iff.rfl
  have h2 :
      z ∈ (hilbertComplexOfOneSub T).coboundarySubmodule 1 ↔
        (z.1 : E) ∈ (hilbertComplexOfOneSub T).coboundaryInAmbient 1 :=
    LinearPMap.HilbertComplex.mem_coboundarySubmodule_iff (hilbertComplexOfOneSub T) 1
  exact h1.trans
    ((mem_ergodicCoboundarySubmodule_iff_mem_hilbertComplex_coboundaryInAmbient T).trans h2.symm)

/-- On a Hilbert space `E`, `w ∈ ergodicCoboundarySubmodule T` if and only if `w` (viewed in the
trivial degree-`1` cocycle space) belongs to `(hilbertComplexOfOneSub T).coboundarySubmodule 1`. -/
theorem mem_ergodicCoboundarySubmodule_iff_mem_hilbertComplex_coboundarySubmodule (T : E →L[𝕜] E)
    {w : E} :
    w ∈ ergodicCoboundarySubmodule T ↔
      (⟨w, (hilbertComplexOfOneSub_cocycleSubmodule_one T).ge Submodule.mem_top⟩ :
        (hilbertComplexOfOneSub T).cocycleSubmodule 1) ∈
        (hilbertComplexOfOneSub T).coboundarySubmodule 1 := by
  rw [LinearPMap.HilbertComplex.mem_coboundarySubmodule_iff,
    ← ergodicCoboundarySubmodule_eq_hilbertComplex_coboundaryInAmbient]
  exact Iff.rfl

end HilbertComplexBridge

/-! ### Annihilator characterization and Hahn–Banach dual distance -/

section AnnihilatorRing

variable {𝕜 E : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A continuous linear functional $\varphi \in E^*$ is $T^*$-invariant ($\varphi \circ T =
\varphi$) if and only if $\varphi$ vanishes on every coboundary in
`ergodicCoboundarySubmodule T`. -/
theorem comp_eq_self_iff_forall_ergodicCoboundary_eq_zero (T : E →L[𝕜] E) (φ : StrongDual 𝕜 E) :
    φ.comp T = φ ↔ ∀ w ∈ ergodicCoboundarySubmodule T, φ w = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [comp_apply, mem_ergodicCoboundarySubmodule_iff, forall_exists_index,
    forall_apply_eq_imp_iff, map_sub, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- When scalar singletons are closed in $\mathbb{K}$ and the module operations on $E$ are
continuous in the required coordinates, $\varphi \in E^*$ satisfies $\varphi \circ T = \varphi$
if and only if $\varphi$ vanishes on the topological closure of
`ergodicCoboundarySubmodule T`. -/
theorem comp_eq_self_iff_forall_closure_ergodicCoboundary_eq_zero [T1Space 𝕜] [ContinuousAdd E]
    [ContinuousConstSMul 𝕜 E] (T : E →L[𝕜] E) (φ : StrongDual 𝕜 E) :
    φ.comp T = φ ↔ ∀ w ∈ (ergodicCoboundarySubmodule T).topologicalClosure, φ w = 0 := by
  rw [comp_eq_self_iff_forall_ergodicCoboundary_eq_zero]
  refine ⟨fun h w hw ↦ ?_,
    fun h w hw ↦ h w ((ergodicCoboundarySubmodule T).le_topologicalClosure hw)⟩
  have hker : ergodicCoboundarySubmodule T ≤ LinearMap.ker (φ : E →ₗ[𝕜] 𝕜) := fun y hy ↦ by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using h y hy
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    (ergodicCoboundarySubmodule T).topologicalClosure_minimal hker φ.isClosed_ker hw

end AnnihilatorRing

section DualDistance

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Bipolar characterization of closed coboundaries on a seminormed space over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$: a vector $x \in E$ belongs to the topological closure of
`ergodicCoboundarySubmodule T` if and only if $\varphi(x) = 0$ for every $T^*$-invariant
continuous linear functional $\varphi \in E^*$. -/
theorem mem_topologicalClosure_ergodicCoboundarySubmodule_iff (T : E →L[𝕜] E) (x : E) :
    x ∈ (ergodicCoboundarySubmodule T).topologicalClosure ↔
      ∀ φ : StrongDual 𝕜 E, φ.comp T = φ → φ x = 0 := by
  rw [(ergodicCoboundarySubmodule T).mem_topologicalClosure_iff_forall_dual_eq_zero]
  exact forall_congr' fun φ ↦
    imp_congr_left (comp_eq_self_iff_forall_ergodicCoboundary_eq_zero T φ).symm

/-- Every $T^*$-invariant functional $\varphi \in E^*$ of operator norm at most $1$ satisfies the
coboundary distance bound $\lVert \varphi(x) \rVert \le \mathrm{infDist}(x, \mathcal{B}_T)$. -/
theorem norm_apply_le_infDist_ergodicCoboundarySubmodule {T : E →L[𝕜] E} {φ : StrongDual 𝕜 E}
    (hφ : φ.comp T = φ) (hnorm : ‖φ‖ ≤ 1) (x : E) :
    ‖φ x‖ ≤ Metric.infDist x (ergodicCoboundarySubmodule T : Set E) := by
  rw [Metric.le_infDist (ergodicCoboundarySubmodule T).nonempty]
  intro w hw
  have hφw : φ w = 0 := (comp_eq_self_iff_forall_ergodicCoboundary_eq_zero T φ).mp hφ w hw
  calc
    ‖φ x‖ = ‖φ (x - w)‖ := by rw [map_sub, hφw, sub_zero]
    _ ≤ ‖φ‖ * ‖x - w‖ := φ.le_opNorm (x - w)
    _ ≤ 1 * ‖x - w‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = dist x w := by rw [one_mul, dist_eq_norm]

/-- Quantitative Hahn–Banach attainment for coboundary distance: for every $x \in E$, there exists
a $T^*$-invariant functional $\varphi \in E^*$ with $\lVert \varphi \rVert \le 1$ and
$\varphi(x) = \mathrm{infDist}(x, \mathcal{B}_T)$. -/
theorem exists_invariant_dual_eq_infDist (T : E →L[𝕜] E) (x : E) :
    ∃ φ : StrongDual 𝕜 E, φ.comp T = φ ∧ ‖φ‖ ≤ 1 ∧
      φ x = (Metric.infDist x (ergodicCoboundarySubmodule T : Set E) : 𝕜) := by
  obtain ⟨φ, hφ, hnorm, hφx⟩ := (ergodicCoboundarySubmodule T).exists_dual_eq_infDist x
  exact ⟨φ, (comp_eq_self_iff_forall_ergodicCoboundary_eq_zero T φ).mpr hφ, hnorm, hφx⟩

/-- Unconstrained variational formula expressing $\mathrm{infDist}(x, \mathcal{B}_T)$ as the
infimum of $\lVert x - (u - T u) \rVert$ over all $u \in E$. -/
theorem infDist_ergodicCoboundarySubmodule_eq_iInf (T : E →L[𝕜] E) (x : E) :
    Metric.infDist x (ergodicCoboundarySubmodule T : Set E) = ⨅ u : E, ‖x - (u - T u)‖ := by
  apply le_antisymm
  · refine le_ciInf fun u ↦ ?_
    simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (sub_apply_mem_ergodicCoboundarySubmodule T u)
  · rw [Metric.le_infDist (ergodicCoboundarySubmodule T).nonempty]
    intro w hw
    obtain ⟨u, rfl⟩ := mem_ergodicCoboundarySubmodule_iff.mp hw
    rw [dist_eq_norm]
    exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ u

/-- Hahn–Banach dual variational formula equating $\mathrm{infDist}(x, \mathcal{B}_T)$ with the
supremum of $\lVert \varphi(x) \rVert$ over $T^*$-invariant functionals $\varphi \in E^*$ in
the dual unit ball. -/
theorem infDist_ergodicCoboundarySubmodule_eq_sSup_dual (T : E →L[𝕜] E) (x : E) :
    Metric.infDist x (ergodicCoboundarySubmodule T : Set E) =
      sSup {r : ℝ | ∃ φ : StrongDual 𝕜 E, φ.comp T = φ ∧ ‖φ‖ ≤ 1 ∧ r = ‖φ x‖} := by
  apply le_antisymm
  · obtain ⟨φ, hφ, hnorm, hφx⟩ := exists_invariant_dual_eq_infDist T x
    have hval : ‖φ x‖ = Metric.infDist x (ergodicCoboundarySubmodule T : Set E) := by
      rw [hφx, RCLike.norm_ofReal, abs_of_nonneg Metric.infDist_nonneg]
    refine le_csSup ⟨Metric.infDist x (ergodicCoboundarySubmodule T : Set E), ?_⟩
      ⟨φ, hφ, hnorm, hval.symm⟩
    rintro _ ⟨ψ, hψ, hψnorm, rfl⟩
    exact norm_apply_le_infDist_ergodicCoboundarySubmodule hψ hψnorm x
  · refine csSup_le ⟨0, 0, by simp, by simp, by simp⟩ ?_
    rintro _ ⟨φ, hφ, hnorm, rfl⟩
    exact norm_apply_le_infDist_ergodicCoboundarySubmodule hφ hnorm x

end DualDistance

/-! ### Contraction norm ergodic duality -/

section Contraction

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_iterate_apply_le (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (k : ℕ) (z : E) :
    ‖(⇑T)^[k] z‖ ≤ ‖z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      ‖T ((⇑T)^[k] z)‖ ≤ ‖T‖ * ‖(⇑T)^[k] z‖ := T.le_opNorm _
      _ ≤ 1 * ‖(⇑T)^[k] z‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = ‖(⇑T)^[k] z‖ := one_mul _
      _ ≤ ‖z‖ := ih

private lemma iterate_map_birkhoffSum_id (T : E →L[𝕜] E) (m n : ℕ) (x : E) :
    (⇑T)^[m] (birkhoffSum T _root_.id n x) = birkhoffSum T _root_.id n ((⇑T)^[m] x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_birkhoffSum,
      Function.comp_id, ← birkhoffSum_comp_apply, Function.id_comp]

private lemma iterate_map_add (T : E →L[𝕜] E) (k : ℕ) (x y : E) :
    (⇑T)^[k] (x + y) = (⇑T)^[k] x + (⇑T)^[k] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iterate_map_sub (T : E →L[𝕜] E) (k : ℕ) (x y : E) :
    (⇑T)^[k] (x - y) = (⇑T)^[k] x - (⇑T)^[k] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma birkhoffSum_id_add (T : E →L[𝕜] E) (n : ℕ) (x y : E) :
    birkhoffSum T _root_.id n (x + y) =
      birkhoffSum T _root_.id n x + birkhoffSum T _root_.id n y := by
  simp_rw [birkhoffSum, id_eq, iterate_map_add, Finset.sum_add_distrib]

private lemma birkhoffAverage_id_add (T : E →L[𝕜] E) (n : ℕ) (x y : E) :
    birkhoffAverage 𝕜 T _root_.id n (x + y) =
      birkhoffAverage 𝕜 T _root_.id n x + birkhoffAverage 𝕜 T _root_.id n y := by
  rw [birkhoffAverage, birkhoffAverage, birkhoffAverage, birkhoffSum_id_add, smul_add]

private lemma birkhoffAverage_id_sub (T : E →L[𝕜] E) (n : ℕ) (x y : E) :
    birkhoffAverage 𝕜 T _root_.id n (x - y) =
      birkhoffAverage 𝕜 T _root_.id n x - birkhoffAverage 𝕜 T _root_.id n y := by
  rw [eq_sub_iff_add_eq, ← birkhoffAverage_id_add, sub_add_cancel]

private lemma birkhoffAverage_id_coboundary (T : E →L[𝕜] E) (n : ℕ) (u : E) :
    birkhoffAverage 𝕜 T _root_.id n (u - T u) = (n : 𝕜)⁻¹ • (u - (⇑T)^[n] u) := by
  have h : birkhoffSum T _root_.id n (u - T u) = u - (⇑T)^[n] u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih, id_eq, iterate_map_sub,
        Function.Commute.iterate_self (⇑T) n u, Function.iterate_succ_apply']
      abel
  rw [birkhoffAverage, h]

private lemma norm_birkhoffAverage_id_le (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (n : ℕ) (z : E) :
    ‖birkhoffAverage 𝕜 T _root_.id n z‖ ≤ ‖z‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsum : ‖birkhoffSum T _root_.id n z‖ ≤ n * ‖z‖ := by
      rw [birkhoffSum]
      calc
        ‖∑ k ∈ Finset.range n, (⇑T)^[k] z‖
          ≤ ∑ k ∈ Finset.range n, ‖(⇑T)^[k] z‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range n, ‖z‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_iterate_apply_le T hT k z
        _ = n * ‖z‖ := by simp
    rw [birkhoffAverage, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), mul_comm]
    exact hsum

/-- For a linear contraction $T$ ($\lVert T \rVert \le 1$), the Birkhoff seminorm sequence
$n \mapsto \lVert S_n(T, \mathrm{id})(x) \rVert$ is subadditive on $\mathbb{N}$. -/
theorem subadditive_norm_birkhoffSum (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (x : E) :
    Subadditive (fun n ↦ ‖birkhoffSum T _root_.id n x‖) := by
  intro m n
  dsimp only
  rw [birkhoffSum_add_right_apply, ← iterate_map_birkhoffSum_id]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_iterate_apply_le T hT m _) _)

/-- For any continuous linear endomorphism $T : E \to_L[\mathbb{K}] E$ and any nonzero horizon
$n \neq 0$, the Cesàro coboundary decomposition places $A_n(T, \mathrm{id})(x)$ in the coset
$x + \mathcal{B}_T$, yielding $\mathrm{infDist}(x, \mathcal{B}_T) \le
\lVert A_n(T, \mathrm{id})(x) \rVert$. -/
theorem infDist_ergodicCoboundarySubmodule_le_norm_birkhoffAverage (T : E →L[𝕜] E) {n : ℕ}
    (hn : n ≠ 0) (x : E) :
    Metric.infDist x (ergodicCoboundarySubmodule T : Set E) ≤
      ‖birkhoffAverage 𝕜 T _root_.id n x‖ := by
  have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcob := LinearMap.sub_cesaroPotential_sub_map_eq_birkhoffAverage T.toLinearMap hn' x
  simp only [coe_coe] at hcob
  rw [← hcob, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem
    (sub_apply_mem_ergodicCoboundarySubmodule T (cesaroPotential 𝕜 T _root_.id n x))

/-- For a linear contraction $T$ ($\lVert T \rVert \le 1$), the infimum of the Cesàro average
seminorms $\inf_{n \ge 1} \lVert A_n(T, \mathrm{id})(x) \rVert$ equals the distance
$\mathrm{infDist}(x, \mathcal{B}_T)$ to the coboundary subspace. -/
theorem sInf_norm_birkhoffAverage_eq_infDist_ergodicCoboundarySubmodule (T : E →L[𝕜] E)
    (hT : ‖T‖ ≤ 1) (x : E) :
    sInf ((fun n : ℕ ↦ ‖birkhoffAverage 𝕜 T _root_.id n x‖) '' Set.Ici 1) =
      Metric.infDist x (ergodicCoboundarySubmodule T : Set E) := by
  apply le_antisymm
  · rw [infDist_ergodicCoboundarySubmodule_eq_iInf]
    refine le_ciInf fun u ↦ ?_
    have hub (n : ℕ) (hn : n ≠ 0) :
        sInf ((fun m : ℕ ↦ ‖birkhoffAverage 𝕜 T _root_.id m x‖) '' Set.Ici 1) ≤
          ‖x - (u - T u)‖ + 2 * ‖u‖ / n := by
      have hmem : ‖birkhoffAverage 𝕜 T _root_.id n x‖ ∈
          (fun m : ℕ ↦ ‖birkhoffAverage 𝕜 T _root_.id m x‖) '' Set.Ici 1 :=
        ⟨n, Set.mem_Ici.mpr (Nat.one_le_iff_ne_zero.mpr hn), rfl⟩
      have hbdd : BddBelow ((fun m : ℕ ↦ ‖birkhoffAverage 𝕜 T _root_.id m x‖) '' Set.Ici 1) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨m, _, rfl⟩
        exact norm_nonneg _
      refine (csInf_le hbdd hmem).trans ?_
      have hsplit : birkhoffAverage 𝕜 T _root_.id n x =
          birkhoffAverage 𝕜 T _root_.id n (x - (u - T u)) +
            birkhoffAverage 𝕜 T _root_.id n (u - T u) := by
        rw [← birkhoffAverage_id_add, sub_add_cancel]
      have hcob_norm : ‖birkhoffAverage 𝕜 T _root_.id n (u - T u)‖ ≤ 2 * ‖u‖ / n := by
        rw [birkhoffAverage_id_coboundary, norm_smul, norm_inv, RCLike.norm_natCast,
          inv_mul_eq_div]
        gcongr
        calc
          ‖u - (⇑T)^[n] u‖ ≤ ‖u‖ + ‖(⇑T)^[n] u‖ := norm_sub_le _ _
          _ ≤ ‖u‖ + ‖u‖ := add_le_add_right (norm_iterate_apply_le T hT n u) _
          _ = 2 * ‖u‖ := (two_mul ‖u‖).symm
      rw [hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_birkhoffAverage_id_le T hT n _) hcob_norm)
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖x - (u - T u)‖ + 2 * ‖u‖ / n)
        Filter.atTop (nhds (‖x - (u - T u)‖ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at htend
    exact ge_of_tendsto htend ((Filter.eventually_ne_atTop 0).mono hub)
  · refine le_csInf ⟨‖birkhoffAverage 𝕜 T _root_.id 1 x‖, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    exact infDist_ergodicCoboundarySubmodule_le_norm_birkhoffAverage T
      (Nat.one_le_iff_ne_zero.mp hn) x

/-- For a linear contraction $T$ ($\lVert T \rVert \le 1$), the sequence of Cesàro average
seminorms $\lVert A_n(T, \mathrm{id})(x) \rVert$ converges as $n \to \infty$ to
$\mathrm{infDist}(x, \mathcal{B}_T)$. -/
theorem tendsto_norm_birkhoffAverage_infDist_ergodicCoboundarySubmodule (T : E →L[𝕜] E)
    (hT : ‖T‖ ≤ 1) (x : E) :
    Filter.Tendsto (fun n ↦ ‖birkhoffAverage 𝕜 T _root_.id n x‖) Filter.atTop
      (nhds (Metric.infDist x (ergodicCoboundarySubmodule T : Set E))) := by
  have hsub := subadditive_norm_birkhoffSum T hT x
  have hdiv (n : ℕ) : ‖birkhoffAverage 𝕜 T _root_.id n x‖ = ‖birkhoffSum T _root_.id n x‖ / n := by
    rw [birkhoffAverage, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div]
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖birkhoffSum T _root_.id n x‖ / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    positivity
  have hlim : hsub.lim = Metric.infDist x (ergodicCoboundarySubmodule T : Set E) := by
    rw [Subadditive.lim, ← sInf_norm_birkhoffAverage_eq_infDist_ergodicCoboundarySubmodule T hT x]
    simp_rw [hdiv]
  simp_rw [hdiv, ← hlim]
  exact hsub.tendsto_lim hbdd

/-- Quantitative norm ergodic minimax identity for a contraction $T$ ($\lVert T \rVert \le 1$):
$\inf_{n \ge 1} \lVert A_n(T, \mathrm{id})(x) \rVert$ equals the supremum of
$\lVert \varphi(x) \rVert$ over $T^*$-invariant functionals in the dual unit ball. -/
theorem sInf_norm_birkhoffAverage_eq_sSup_dual (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (x : E) :
    sInf ((fun n : ℕ ↦ ‖birkhoffAverage 𝕜 T _root_.id n x‖) '' Set.Ici 1) =
      sSup {r : ℝ | ∃ φ : StrongDual 𝕜 E, φ.comp T = φ ∧ ‖φ‖ ≤ 1 ∧ r = ‖φ x‖} :=
  (sInf_norm_birkhoffAverage_eq_infDist_ergodicCoboundarySubmodule T hT x).trans
    (infDist_ergodicCoboundarySubmodule_eq_sSup_dual T x)

/-- Four-way norm-ergodic vanishing equivalence for a contraction $T$ ($\lVert T \rVert \le 1$):
seminorm convergence $A_n(T, \mathrm{id})(x) \to 0$, vanishing infimum
$\inf_{n \ge 1} \lVert A_n(T, \mathrm{id})(x) \rVert = 0$, membership $x \in
\overline{\mathcal{B}_T}$, and annihilation by all $T^*$-invariant continuous linear functionals
are mutually equivalent. -/
theorem tendsto_birkhoffAverage_zero_tfae (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (x : E) :
    List.TFAE
      [Filter.Tendsto (birkhoffAverage 𝕜 T _root_.id · x) Filter.atTop (nhds 0),
        sInf ((fun n : ℕ ↦ ‖birkhoffAverage 𝕜 T _root_.id n x‖) '' Set.Ici 1) = 0,
        x ∈ (ergodicCoboundarySubmodule T).topologicalClosure,
        ∀ φ : StrongDual 𝕜 E, φ.comp T = φ → φ x = 0] := by
  tfae_have 1 ↔ 2 := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      sInf_norm_birkhoffAverage_eq_infDist_ergodicCoboundarySubmodule T hT x]
    have htend := tendsto_norm_birkhoffAverage_infDist_ergodicCoboundarySubmodule T hT x
    exact ⟨fun h ↦ tendsto_nhds_unique htend h, fun h ↦ h ▸ htend⟩
  tfae_have 2 ↔ 3 := by
    rw [sInf_norm_birkhoffAverage_eq_infDist_ergodicCoboundarySubmodule T hT x,
      ← Metric.mem_closure_iff_infDist_zero (ergodicCoboundarySubmodule T).nonempty,
      ← Submodule.topologicalClosure_coe]
    rfl
  tfae_have 3 ↔ 4 := mem_topologicalClosure_ergodicCoboundarySubmodule_iff T x
  tfae_finish

/-- Norm-ergodic vanishing criterion in terms of closed coboundaries: for $\lVert T \rVert \le 1$,
$A_n(T, \mathrm{id})(x) \to 0$ if and only if $x \in \overline{\mathcal{B}_T}$. -/
theorem tendsto_birkhoffAverage_zero_iff_mem_closure_ergodicCoboundary (T : E →L[𝕜] E)
    (hT : ‖T‖ ≤ 1) (x : E) :
    Filter.Tendsto (birkhoffAverage 𝕜 T _root_.id · x) Filter.atTop (nhds 0) ↔
      x ∈ (ergodicCoboundarySubmodule T).topologicalClosure :=
  (tendsto_birkhoffAverage_zero_tfae T hT x).out 1 3

/-- Dual norm-ergodic vanishing criterion: for $\lVert T \rVert \le 1$,
$A_n(T, \mathrm{id})(x) \to 0$ if and only if $\varphi(x) = 0$ for every $T^*$-invariant
functional $\varphi \in E^*$. -/
theorem tendsto_birkhoffAverage_zero_iff_forall_invariant_dual_eq_zero (T : E →L[𝕜] E)
    (hT : ‖T‖ ≤ 1) (x : E) :
    Filter.Tendsto (birkhoffAverage 𝕜 T _root_.id · x) Filter.atTop (nhds 0) ↔
      ∀ φ : StrongDual 𝕜 E, φ.comp T = φ → φ x = 0 :=
  (tendsto_birkhoffAverage_zero_tfae T hT x).out 1 4

/-- Yosida–Kakutani–Sine fixed-point convergence equivalence for a contraction $T$
($\lVert T \rVert \le 1$) and a fixed point $y \in E$ ($T y = y$): convergence
$A_n(T, \mathrm{id})(x) \to y$, membership $x - y \in \overline{\mathcal{B}_T}$, and agreement
$\varphi(x) = \varphi(y)$ across all $T^*$-invariant continuous linear functionals $\varphi \in
E^*$ are mutually equivalent. -/
theorem tendsto_birkhoffAverage_fixedPt_tfae (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) (x : E) {y : E}
    (hy : T y = y) :
    List.TFAE
      [Filter.Tendsto (birkhoffAverage 𝕜 T _root_.id · x) Filter.atTop (nhds y),
        x - y ∈ (ergodicCoboundarySubmodule T).topologicalClosure,
        ∀ φ : StrongDual 𝕜 E, φ.comp T = φ → φ x = φ y] := by
  tfae_have 1 ↔ 2 := by
    rw [← tendsto_birkhoffAverage_zero_iff_mem_closure_ergodicCoboundary T hT (x - y),
      tendsto_iff_norm_sub_tendsto_zero,
      tendsto_zero_iff_norm_tendsto_zero (f := (birkhoffAverage 𝕜 T _root_.id · (x - y)))]
    refine Filter.tendsto_congr' ((Filter.eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfix : birkhoffAverage 𝕜 T _root_.id n y = y :=
      Function.IsFixedPt.birkhoffAverage_eq 𝕜 hy _root_.id hn'
    dsimp only
    rw [birkhoffAverage_id_sub, hfix]
  tfae_have 2 ↔ 3 := by
    rw [mem_topologicalClosure_ergodicCoboundarySubmodule_iff]
    refine forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
    rw [map_sub, sub_eq_zero]
  tfae_finish

/-- Yosida–Kakutani–Sine coboundary criterion: for $\lVert T \rVert \le 1$ and $T y = y$,
$A_n(T, \mathrm{id})(x) \to y$ if and only if $x - y \in \overline{\mathcal{B}_T}$. -/
theorem tendsto_birkhoffAverage_iff_sub_mem_closure_ergodicCoboundary (T : E →L[𝕜] E)
    (hT : ‖T‖ ≤ 1) (x : E) {y : E} (hy : T y = y) :
    Filter.Tendsto (birkhoffAverage 𝕜 T _root_.id · x) Filter.atTop (nhds y) ↔
      x - y ∈ (ergodicCoboundarySubmodule T).topologicalClosure :=
  (tendsto_birkhoffAverage_fixedPt_tfae T hT x hy).out 1 2

/-- Yosida–Kakutani–Sine dual separation criterion: for $\lVert T \rVert \le 1$ and $T y = y$,
$A_n(T, \mathrm{id})(x) \to y$ if and only if $\varphi(x) = \varphi(y)$ for every
$T^*$-invariant functional $\varphi \in E^*$. -/
theorem tendsto_birkhoffAverage_iff_forall_invariant_dual_eq (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1)
    (x : E) {y : E} (hy : T y = y) :
    Filter.Tendsto (birkhoffAverage 𝕜 T _root_.id · x) Filter.atTop (nhds y) ↔
      ∀ φ : StrongDual 𝕜 E, φ.comp T = φ → φ x = φ y :=
  (tendsto_birkhoffAverage_fixedPt_tfae T hT x hy).out 1 3

end Contraction

/-! ### Non-vacuity and non-tautology witnesses on $\mathbb{K} \times \mathbb{K}$ -/

section SwapWitness

/-- Coordinate-swap continuous linear operator $(z_1, z_2) \mapsto (z_2, z_1)$ on
$\mathbb{K} \times \mathbb{K}$ equipped with the product supremum norm
$\lVert (z_1, z_2) \rVert = \max(\lVert z_1 \rVert, \lVert z_2 \rVert)$. -/
def swapCLM (𝕜 : Type*) [RCLike 𝕜] : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜) :=
  (snd 𝕜 𝕜 𝕜).prod (fst 𝕜 𝕜 𝕜)

/-- Definitional unfolding of `ContinuousLinearMap.swapCLM`. -/
lemma swapCLM_def (𝕜 : Type*) [RCLike 𝕜] :
    swapCLM 𝕜 = (snd 𝕜 𝕜 𝕜).prod (fst 𝕜 𝕜 𝕜) := by
  rfl

/-- Evaluation of `ContinuousLinearMap.swapCLM 𝕜` on a pair `z : 𝕜 × 𝕜`. -/
@[simp, grind =]
lemma swapCLM_apply {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜 × 𝕜) :
    swapCLM 𝕜 z = (z.2, z.1) := by
  rfl

/-- The coordinate-swap operator `swapCLM 𝕜` on $\mathbb{K} \times \mathbb{K}$ is a linear
contraction ($\lVert \mathrm{swapCLM}(\mathbb{K}) \rVert \le 1$). -/
theorem norm_swapCLM_le_one (𝕜 : Type*) [RCLike 𝕜] :
    ‖swapCLM 𝕜‖ ≤ 1 := by
  refine (swapCLM 𝕜).opNorm_le_bound zero_le_one fun z ↦ ?_
  rw [one_mul, swapCLM_apply, Prod.norm_def, Prod.norm_def, max_comm]

/-- Non-vacuity witness: the anti-symmetric vector $(1, -1)$ lies in the coboundary subspace of
`swapCLM 𝕜` as $(\frac{1}{2}, -\frac{1}{2}) - \mathrm{swapCLM}(\mathbb{K})(\frac{1}{2},
-\frac{1}{2})$. -/
theorem one_neg_one_mem_ergodicCoboundarySubmodule_swapCLM (𝕜 : Type*) [RCLike 𝕜] :
    ((1 : 𝕜), (-1 : 𝕜)) ∈ ergodicCoboundarySubmodule (swapCLM 𝕜) := by
  rw [mem_ergodicCoboundarySubmodule_iff]
  refine ⟨((2 : 𝕜)⁻¹, -(2 : 𝕜)⁻¹), ?_⟩
  ext <;> simp <;> ring_nf

/-- Distinction witness: unlike the differential coboundaries in a graded complex (`ran(d) ≤
ker(d)`), the ergodic coboundary subspace $\mathrm{ran}(I - T)$ need not satisfy
$\mathrm{ran}(I - T) \subseteq \ker(I - T)$ (i.e. $(I - T)^2 \neq 0$): for `T = swapCLM 𝕜`,
the coboundary $(1, -1)$ satisfies $(I - T)(1, -1) = (2, -2) \neq 0$. -/
theorem not_ergodicCoboundarySubmodule_le_ker_swapCLM (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ergodicCoboundarySubmodule (swapCLM 𝕜) ≤
        LinearMap.ker (LinearMap.id - (swapCLM 𝕜).toLinearMap) := by
  intro hle
  have hker := hle (one_neg_one_mem_ergodicCoboundarySubmodule_swapCLM 𝕜)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, coe_coe, swapCLM_apply] at hker
  have hfst := congr_arg Prod.fst hker
  norm_num at hfst

/-- For the anti-symmetric coboundary vector $(1, -1) \in \mathbb{K} \times \mathbb{K}$, the
distance to `ergodicCoboundarySubmodule (swapCLM 𝕜)` vanishes. -/
theorem infDist_one_neg_one_ergodicCoboundarySubmodule_swapCLM (𝕜 : Type*) [RCLike 𝕜] :
    Metric.infDist ((1 : 𝕜), (-1 : 𝕜))
      (ergodicCoboundarySubmodule (swapCLM 𝕜) : Set (𝕜 × 𝕜)) = 0 :=
  Metric.infDist_zero_of_mem (one_neg_one_mem_ergodicCoboundarySubmodule_swapCLM 𝕜)

/-- The Cesàro averages of `swapCLM 𝕜` at $(1, -1)$ converge to $0$ in $\mathbb{K} \times
\mathbb{K}$. -/
theorem tendsto_birkhoffAverage_swapCLM_one_neg_one (𝕜 : Type*) [RCLike 𝕜] :
    Filter.Tendsto (birkhoffAverage 𝕜 (swapCLM 𝕜) _root_.id · ((1 : 𝕜), (-1 : 𝕜)))
      Filter.atTop (nhds 0) := by
  rw [tendsto_birkhoffAverage_zero_iff_mem_closure_ergodicCoboundary (swapCLM 𝕜)
    (norm_swapCLM_le_one 𝕜)]
  exact (ergodicCoboundarySubmodule (swapCLM 𝕜)).le_topologicalClosure
    (one_neg_one_mem_ergodicCoboundarySubmodule_swapCLM 𝕜)

/-- Non-tautology witness: the symmetric vector $(1, 1) \in \mathbb{K} \times \mathbb{K}$ has
exact distance $1$ to `ergodicCoboundarySubmodule (swapCLM 𝕜)`, attained by the invariant mean
functional $\varphi(z_1, z_2) = \frac{1}{2}(z_1 + z_2)$. -/
theorem infDist_one_one_ergodicCoboundarySubmodule_swapCLM (𝕜 : Type*) [RCLike 𝕜] :
    Metric.infDist ((1 : 𝕜), (1 : 𝕜))
      (ergodicCoboundarySubmodule (swapCLM 𝕜) : Set (𝕜 × 𝕜)) = 1 := by
  apply le_antisymm
  · simpa only [sub_zero, Prod.norm_def, norm_one, max_self, dist_eq_norm] using
      Metric.infDist_le_dist_of_mem
        (ergodicCoboundarySubmodule (swapCLM 𝕜)).zero_mem (x := ((1 : 𝕜), (1 : 𝕜)))
  · let φ : StrongDual 𝕜 (𝕜 × 𝕜) := (2 : 𝕜)⁻¹ • (fst 𝕜 𝕜 𝕜 + snd 𝕜 𝕜 𝕜)
    have hφ_apply (z : 𝕜 × 𝕜) : φ z = (2 : 𝕜)⁻¹ * (z.1 + z.2) := by
      simp [φ, mul_add]
    have hφ_inv : φ.comp (swapCLM 𝕜) = φ := by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      simp [hφ_apply, add_comm]
    have hφ_norm : ‖φ‖ ≤ 1 := by
      refine φ.opNorm_le_bound zero_le_one fun z ↦ ?_
      rw [one_mul, hφ_apply, norm_mul, norm_inv, RCLike.norm_ofNat]
      calc
        (2 : ℝ)⁻¹ * ‖z.1 + z.2‖ ≤ (2 : ℝ)⁻¹ * (‖z.1‖ + ‖z.2‖) := by
          gcongr
          exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (max ‖z.1‖ ‖z.2‖ + max ‖z.1‖ ‖z.2‖) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = ‖z‖ := by
          rw [Prod.norm_def]
          ring
    have hφ_one : ‖φ ((1 : 𝕜), (1 : 𝕜))‖ = 1 := by
      have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
      rw [hφ_apply, one_add_one_eq_two, inv_mul_cancel₀ h2, norm_one]
    rw [← hφ_one]
    exact norm_apply_le_infDist_ergodicCoboundarySubmodule hφ_inv hφ_norm ((1 : 𝕜), (1 : 𝕜))

/-- Non-tautology witness: the symmetric vector $(1, 1) \in \mathbb{K} \times \mathbb{K}$ does
not belong to the topological closure of `ergodicCoboundarySubmodule (swapCLM 𝕜)`. -/
theorem one_one_notMem_closure_ergodicCoboundarySubmodule_swapCLM (𝕜 : Type*) [RCLike 𝕜] :
    ((1 : 𝕜), (1 : 𝕜)) ∉ (ergodicCoboundarySubmodule (swapCLM 𝕜)).topologicalClosure := by
  intro hmem
  have hzero : Metric.infDist ((1 : 𝕜), (1 : 𝕜))
      (ergodicCoboundarySubmodule (swapCLM 𝕜) : Set (𝕜 × 𝕜)) = 0 := by
    rw [← Metric.mem_closure_iff_infDist_zero (ergodicCoboundarySubmodule (swapCLM 𝕜)).nonempty,
      ← Submodule.topologicalClosure_coe]
    exact hmem
  rw [infDist_one_one_ergodicCoboundarySubmodule_swapCLM 𝕜] at hzero
  exact one_ne_zero hzero

end SwapWitness

end ContinuousLinearMap
