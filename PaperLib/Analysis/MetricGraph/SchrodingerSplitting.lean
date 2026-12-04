module

public import PaperLib.Analysis.MetricGraph.SchrodingerCluster
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Simple Eigenvalues, Hellmann--Feynman Variation, and First-Order Cluster Splitting

Building on `PaperLib.Analysis.MetricGraph.SchrodingerCluster`, this module establishes:

1. **Simple isolated eigenvalue perturbation theory**: simplicity predicate
   `MetricGraph.IsSimpleSchrodingerEigval`, $L^2$-normalized weak eigenfunction uniqueness up to
   sign, canonical squared eigenfunction `MetricGraph.simpleEigenSq` (`φ_k(q)^2 ∈ L^2(Γ)`),
   real-analyticity of `(λ_k(q), φ(q), simpleEigenSq(q))` near any simple potential, and the
   Hellmann--Feynman first-variation formula `D λ_k(q₀)[h] = ⟪h, simpleEigenSq(q₀)⟫_ℝ` derived
   directly as the `r = 1` specialization of
   `MetricGraph.exists_analyticOnNhd_clusterFrameAndMatrix`.
2. **Real-analytic cluster discriminant and first-order directional splitting**:
   real-analyticity of `q ↦ ((A q).charpoly).discr`, root-difference product and strict-order
   characterizations, scaling homogeneity
   `((lam • 1 + t • B).charpoly).discr = t ^ (r * (r - 1)) * discr B`,
   and first-order directional splitting along `q₀ + t • h` whenever `((M h).charpoly).discr ≠ 0`.
3. **Concrete `[Nontrivial]` witnesses**: on `segmentGraph L hL` (`L > 0`), simplicity of the free
   Kirchhoff ground eigenvalue `λ₀(0) = 0 < λ₁(0)`, `simpleEigenSq = constGraphL2 L⁻¹`,
   Hellmann--Feynman evaluation along constant potentials, and explicit `2 × 2` symmetric
   first-order cluster splitting.

## Main declarations

* `MetricGraph.IsSimpleSchrodingerEigval`, `MetricGraph.isOpen_setOf_isSimpleSchrodingerEigval`:
  simplicity predicate for the `k`-th eigenvalue and openness in `G.GraphL2`.
* `MetricGraph.exists_norm_one_weakEigenfunction`,
  `MetricGraph.eq_or_eq_neg_of_isSimpleSchrodingerEigval`,
  `MetricGraph.sqToL2_eq_of_isSimpleSchrodingerEigval`, `MetricGraph.simpleEigenSq`,
  `MetricGraph.simpleEigenSq_eq_sqToL2`, `MetricGraph.simpleEigenSq_of_not_isSimple`: normalized
  weak eigenfunction uniqueness up to `±1` and canonical squared eigenfunction.
* `MetricGraph.exists_analyticOnNhd_simpleSchrodingerEigval`,
  `MetricGraph.analyticAt_schrodingerEigval`, `MetricGraph.analyticAt_simpleEigenSq`,
  `MetricGraph.analyticOnNhd_simpleEigenSq`, `MetricGraph.continuousAt_simpleEigenSq`:
  real-analyticity and continuity of simple eigenvalues, eigenfunction branches, and
  `simpleEigenSq`.
* `MetricGraph.hasStrictFDerivAt_schrodingerEigval`,
  `MetricGraph.hasFDerivAt_schrodingerEigval`, `MetricGraph.fderiv_schrodingerEigval_apply`:
  Hellmann--Feynman first-variation formula.
* `MetricGraph.analyticOnNhd_charpoly_discr`, `MetricGraph.continuous_charpoly_discr`,
  `MetricGraph.charpoly_discr_eq_prod_eigval_sub_sq`,
  `MetricGraph.charpoly_discr_ne_zero_iff_strictMono`,
  `MetricGraph.isHermitian_charpoly_discr_ne_zero_iff_strictAnti`,
  `MetricGraph.charpoly_discr_scalar_add_smul`,
  `MetricGraph.eventually_cluster_splits_of_discr_ne_zero`: real-analytic cluster discriminant and
  first-order directional eigenvalue splitting.
* `MetricGraph.segmentGraph_schrodingerEigval_one_pos`,
  `MetricGraph.segmentGraph_isSimpleSchrodingerEigval_zero`,
  `MetricGraph.exists_segmentGraph_hellmannFeynman_witness`,
  `MetricGraph.exists_fin_two_cluster_splitting_witness`: concrete spectral-gap, Hellmann--Feynman,
  and cluster-splitting witnesses.
-/

public section

namespace MetricGraph

open Filter Finset MeasureTheory Polynomial Set TopologicalSpace Topology InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainSplitting
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainSplitting
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

section LocalHelpers

private lemma analyticAt_clm_apply_vec {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : X → (E →L[ℝ] F)} {v : X → E} {x₀ : X}
    (hT : AnalyticAt ℝ T x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x ↦ T x (v x)) x₀ :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (T x₀, v x₀)).comp₂ hT hv

private lemma analyticAt_smul_vec {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → ℝ} {g : X → E} {x₀ : X}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x ↦ f x • g x) x₀ :=
  hf.smul hg

private lemma analyticAt_bilin_pair {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] E →L[ℝ] F) {u v : X → E} {x₀ : X}
    (hu : AnalyticAt ℝ u x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x ↦ B (u x) (v x)) x₀ :=
  (B.analyticAt_bilinear (u x₀, v x₀)).comp₂ hu hv

private lemma analyticOnNhd_of_eqOn_open {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set X} (hU : IsOpen U) {f g : X → E}
    (hf : AnalyticOnNhd ℝ f U) (heq : ∀ x ∈ U, f x = g x) :
    AnalyticOnNhd ℝ g U :=
  fun x hx ↦ (hf x hx).congr (eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, heq⟩)

private def matrixEntryCLM (n : Type*) (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℝ) i)

private lemma matrix_fin_one_eq_of_charpoly {M : Matrix (Fin 1) (Fin 1) ℝ} {lam : ℝ}
    (hchar : M.charpoly = X - C lam) : M 0 0 = lam := by
  have htr : M.trace = - M.charpoly.coeff (Fintype.card (Fin 1) - 1) :=
    Matrix.trace_eq_neg_charpoly_coeff M
  have htr0 : M.trace = M 0 0 := by simp [Matrix.trace]
  rw [htr0, Fintype.card_fin, Nat.sub_self, hchar] at htr
  simpa using htr

end LocalHelpers

section SimpleEigenvalue

variable {V BEdge : Type*} [Fintype BEdge]

/-- Simplicity predicate for the `k`-th variational Schrödinger eigenvalue:
it is strictly separated from `k - 1` (when `k > 0`) and from `k + 1`. -/
def IsSimpleSchrodingerEigval [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) : Prop :=
  (k = 0 ∨ G.schrodingerEigval D α q (k - 1) < G.schrodingerEigval D α q k) ∧
    G.schrodingerEigval D α q k < G.schrodingerEigval D α q (k + 1)

lemma isSimpleSchrodingerEigval_def [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    G.IsSimpleSchrodingerEigval D α q k ↔
      (k = 0 ∨ G.schrodingerEigval D α q (k - 1) < G.schrodingerEigval D α q k) ∧
        G.schrodingerEigval D α q k < G.schrodingerEigval D α q (k + 1) :=
  Iff.rfl

@[simp, grind =]
lemma isSimpleSchrodingerEigval_iff [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    G.IsSimpleSchrodingerEigval D α q k ↔
      (k = 0 ∨ G.schrodingerEigval D α q (k - 1) < G.schrodingerEigval D α q k) ∧
        G.schrodingerEigval D α q k < G.schrodingerEigval D α q (k + 1) :=
  Iff.rfl

/-- The set of potentials `q ∈ G.GraphL2` for which the `k`-th eigenvalue is simple is open. -/
theorem isOpen_setOf_isSimpleSchrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (k : ℕ) :
    IsOpen {q : G.GraphL2 | G.IsSimpleSchrodingerEigval D α q k} := by
  have hhi : IsOpen {q : G.GraphL2 |
      G.schrodingerEigval D α q k < G.schrodingerEigval D α q (k + 1)} :=
    isOpen_lt (G.continuous_schrodingerEigval D α k) (G.continuous_schrodingerEigval D α (k + 1))
  rcases eq_or_ne k 0 with rfl | hk0
  · convert hhi using 1; ext q; simp [IsSimpleSchrodingerEigval]
  · have hlo : IsOpen {q : G.GraphL2 |
        G.schrodingerEigval D α q (k - 1) < G.schrodingerEigval D α q k} :=
      isOpen_lt (G.continuous_schrodingerEigval D α (k - 1)) (G.continuous_schrodingerEigval D α k)
    convert hlo.inter hhi using 1; ext q; simp [IsSimpleSchrodingerEigval, hk0]

/-- Existence of a real $L^2$-normalized weak eigenfunction for the `k`-th eigenvalue. -/
theorem exists_norm_one_weakEigenfunction [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    ∃ φ : G.FormDomain D, ‖FormDomain.toL2 φ‖ = 1 ∧
      ∀ w : G.FormDomain D,
        G.schrodingerForm D α q φ w =
          G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ, FormDomain.toL2 w⟫_ℝ := by
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis D α q
  exact ⟨eigvec k, by rw [hJ k]; exact basis.orthonormal.1 k, heig k⟩

/-- When `λ_k(q)` is simple, any two $L^2$-normalized weak `λ_k(q)`-eigenfunctions agree up to sign.
-/
theorem eq_or_eq_neg_of_isSimpleSchrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q k) {φ₁ φ₂ : G.FormDomain D}
    (h1_norm : ‖FormDomain.toL2 φ₁‖ = 1) (h2_norm : ‖FormDomain.toL2 φ₂‖ = 1)
    (h1_eig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q φ₁ w =
        G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ₁, FormDomain.toL2 w⟫_ℝ)
    (h2_eig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q φ₂ w =
        G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ₂, FormDomain.toL2 w⟫_ℝ) :
    φ₁ = φ₂ ∨ φ₁ = -φ₂ := by
  obtain ⟨basis, eigvec, hmono, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis D α q
  have hcollinear (φ : G.FormDomain D) (hnorm : ‖FormDomain.toL2 φ‖ = 1)
      (hφ : ∀ w : G.FormDomain D,
        G.schrodingerForm D α q φ w =
          G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ, FormDomain.toL2 w⟫_ℝ) :
      φ = eigvec k ∨ φ = -eigvec k := by
    have hcoord_zero (n : ℕ) (hn : n ≠ k) : basis.repr (FormDomain.toL2 φ) n = 0 := by
      have hne_eig : G.schrodingerEigval D α q n ≠ G.schrodingerEigval D α q k := by
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · have hk0 : k ≠ 0 := by omega
          exact ((hmono (by omega : n ≤ k - 1)).trans_lt (hsimple.1.resolve_left hk0)).ne
        · exact (hsimple.2.trans_le (hmono (by omega : k + 1 ≤ n))).ne'
      have h1 := hφ (eigvec n)
      have h2 := heig n φ
      rw [G.schrodingerForm_symm, real_inner_comm] at h2
      have heq : (G.schrodingerEigval D α q n - G.schrodingerEigval D α q k) *
          ⟪FormDomain.toL2 φ, basis n⟫_ℝ = 0 := by rw [hJ n] at h1 h2; linarith
      rw [HilbertBasis.repr_apply_apply, real_inner_comm]
      exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne_eig)
    let t : ℝ := basis.repr (FormDomain.toL2 φ) k
    have htoL2 : FormDomain.toL2 φ = t • basis k := by
      apply basis.repr.injective
      ext n
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self]
      by_cases hnk : n = k
      · subst hnk; simp [t]
      · simp [hcoord_zero n hnk, hnk]
    have ht_sq : t ^ 2 = 1 := by
      have h1 : ‖t • basis k‖ = 1 := by rw [← htoL2, hnorm]
      rw [norm_smul, Real.norm_eq_abs, basis.orthonormal.1 k, mul_one] at h1
      nlinarith [sq_abs t]
    rcases sq_eq_one_iff.mp ht_sq with ht1 | ht1
    · left; exact FormDomain.injective_toL2 (by rw [htoL2, ht1, one_smul, hJ k])
    · right
      apply FormDomain.injective_toL2
      rw [htoL2, ht1, ← hJ k, ← (FormDomain.toL2 (G := G) (D := D)).map_smul, neg_one_smul]
  rcases hcollinear φ₁ h1_norm h1_eig with rfl | rfl <;>
    rcases hcollinear φ₂ h2_norm h2_eig with rfl | rfl <;> simp

/-- When `λ_k(q)` is simple, the squared eigenfunction `FormDomain.sqToL2 φ` is independent of the
choice of $L^2$-normalized weak `λ_k(q)`-eigenfunction `φ`. -/
theorem sqToL2_eq_of_isSimpleSchrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q k) {φ₁ φ₂ : G.FormDomain D}
    (h1_norm : ‖FormDomain.toL2 φ₁‖ = 1) (h2_norm : ‖FormDomain.toL2 φ₂‖ = 1)
    (h1_eig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q φ₁ w =
        G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ₁, FormDomain.toL2 w⟫_ℝ)
    (h2_eig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q φ₂ w =
        G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ₂, FormDomain.toL2 w⟫_ℝ) :
    FormDomain.sqToL2 φ₁ = FormDomain.sqToL2 φ₂ := by
  rcases G.eq_or_eq_neg_of_isSimpleSchrodingerEigval D α q hsimple h1_norm h2_norm h1_eig h2_eig
    with rfl | rfl
  · rfl
  · rw [← FormDomain.mulToL2_self, FormDomain.mulToL2_symm (-φ₂) (-φ₂),
      ← neg_one_smul ℝ φ₂, FormDomain.mulToL2_smul_left, FormDomain.mulToL2_symm,
      FormDomain.mulToL2_smul_left, smul_smul]
    simp

/-- Canonical squared normalized eigenfunction `φ_k(q)^2 ∈ G.GraphL2` when `λ_k(q)` is simple,
totalized to `0` when `λ_k(q)` is not simple. -/
noncomputable def simpleEigenSq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    G.GraphL2 := by
  classical
  exact if G.IsSimpleSchrodingerEigval D α q k then
    FormDomain.sqToL2 (G.exists_norm_one_weakEigenfunction D α q k).choose
  else 0

lemma simpleEigenSq_def [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) (k : ℕ) :
    G.simpleEigenSq D α q k =
      let _ := Classical.dec (G.IsSimpleSchrodingerEigval D α q k)
      if G.IsSimpleSchrodingerEigval D α q k then
        FormDomain.sqToL2 (G.exists_norm_one_weakEigenfunction D α q k).choose
      else 0 := by
  rfl

/-- Characterization of `G.simpleEigenSq D α q k`: when `λ_k(q)` is simple, it equals
`FormDomain.sqToL2 φ` for every $L^2$-normalized weak `λ_k(q)`-eigenfunction `φ`. -/
theorem simpleEigenSq_eq_sqToL2 [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q k) {φ : G.FormDomain D}
    (hnorm : ‖FormDomain.toL2 φ‖ = 1)
    (heig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q φ w =
        G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ, FormDomain.toL2 w⟫_ℝ) :
    G.simpleEigenSq D α q k = FormDomain.sqToL2 φ := by
  rw [G.simpleEigenSq_def, ite_eq_left hsimple]
  have hspec := (G.exists_norm_one_weakEigenfunction D α q k).choose_spec
  exact G.sqToL2_eq_of_isSimpleSchrodingerEigval D α q hsimple hspec.1 hnorm hspec.2 heig

/-- Totalized value guard: `G.simpleEigenSq D α q k = 0` when `λ_k(q)` is not simple. -/
theorem simpleEigenSq_of_not_isSimple [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {k : ℕ}
    (hnot : ¬ G.IsSimpleSchrodingerEigval D α q k) :
    G.simpleEigenSq D α q k = 0 := by
  rw [G.simpleEigenSq_def, ite_eq_right hnot]

/-- Factored pointwise helper for `exists_analyticOnNhd_simpleSchrodingerEigval`: lifting a
normalized `P_q`-invariant cluster vector `W_q e₀` through the shifted solution map recovers an
$L^2$-normalized weak `λ_k(q)`-eigenfunction whose square is `simpleEigenSq`. -/
private lemma simpleEigenbranch_pointwise [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) {c : ℝ} {q : G.GraphL2} {k : ℕ}
    {P_q : G.GraphL2 →L[ℝ] G.GraphL2}
    {W_q : EuclideanSpace ℝ (Fin 1) →L[ℝ] G.GraphL2}
    {A_q : Matrix (Fin 1) (Fin 1) ℝ}
    (hc_lt : G.schrodingerShift D α q < c)
    (hlo : k = 0 ∨ G.schrodingerEigval D α q (k - 1) < G.schrodingerEigval D α q k)
    (hhi : G.schrodingerEigval D α q (k + 1 - 1) < G.schrodingerEigval D α q (k + 1))
    (hW_iso : W_q.adjoint.comp W_q = 1) (hPW : P_q.comp W_q = W_q)
    (hself_P : IsSelfAdjoint P_q)
    (hP_bn : ∀ (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D),
      (∀ n, FormDomain.toL2 (eigvec n) = basis n) →
      (∀ n w, G.schrodingerForm D α q (eigvec n) w =
        G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ) →
      ∀ n, P_q (basis n) = if k ≤ n ∧ n < k + 1 then basis n else 0)
    (hchar : A_q.charpoly = ∏ i : Fin 1, (X - C (G.schrodingerEigval D α q (k + i.1)))) :
    let v_q : G.GraphL2 := W_q (EuclideanSpace.single 0 1)
    let φ_q : G.FormDomain D := (A_q 0 0 + c) • G.shiftedSolutionMap D α c q v_q
    A_q 0 0 = G.schrodingerEigval D α q k ∧
      G.IsSimpleSchrodingerEigval D α q k ∧
      ‖FormDomain.toL2 φ_q‖ = 1 ∧
      (∀ w : G.FormDomain D,
        G.schrodingerForm D α q φ_q w =
          G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ_q, FormDomain.toL2 w⟫_ℝ) ∧
      G.simpleEigenSq D α q k = FormDomain.sqToL2 φ_q := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v_q : G.GraphL2 := W_q e₀
  let φ_q : G.FormDomain D := (A_q 0 0 + c) • G.shiftedSolutionMap D α c q v_q
  rw [Fin.prod_univ_one, Fin.val_zero, add_zero] at hchar
  have hA00 : A_q 0 0 = G.schrodingerEigval D α q k := matrix_fin_one_eq_of_charpoly hchar
  have hsimple_q : G.IsSimpleSchrodingerEigval D α q k := ⟨hlo, by simpa using hhi⟩
  have hv_norm : ‖v_q‖ = 1 := by
    have hsq : ‖v_q‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪W_q e₀, W_q e₀⟫_ℝ = ⟪e₀, (W_q.adjoint.comp W_q) e₀⟫_ℝ := by
        rw [ContinuousLinearMap.comp_apply, ← W_q.adjoint_inner_right]
      rw [h1, hW_iso, one_apply_eq_self, real_inner_self_eq_norm_sq,
        EuclideanSpace.orthonormal_single.1 0, one_pow]
    nlinarith [norm_nonneg v_q]
  obtain ⟨basis_q, eigvec_q, -, -, hJ_q, heig_q⟩ := G.exists_schrodinger_eigenbasis D α q
  have hPq_bn := hP_bn basis_q eigvec_q hJ_q heig_q
  have hv_in_span : v_q = basis_q.repr v_q k • basis_q k := by
    have hPv : P_q v_q = v_q := by
      dsimp only [v_q]; rw [← ContinuousLinearMap.comp_apply P_q W_q, hPW]
    apply basis_q.repr.injective
    ext n
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hkn : k ≠ n := Ne.symm hnk
      have hs0 : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) n = 0 := by
        simp [lp.single_apply, hkn]
      rw [hs0, mul_zero]
      have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself_P
      have hsym_n : ⟪basis_q n, P_q v_q⟫_ℝ = ⟪P_q (basis_q n), v_q⟫_ℝ :=
        (hsymm (basis_q n) v_q).symm
      rw [HilbertBasis.repr_apply_apply, ← hPv, hsym_n, hPq_bn n,
        ite_eq_right (by omega : ¬ (k ≤ n ∧ n < k + 1)), inner_zero_left]
  have hTv_eig : G.shiftedResolvent D α c q v_q =
      (G.schrodingerEigval D α q k + c)⁻¹ • v_q := by
    have hbk : G.shiftedResolvent D α c q (basis_q k) =
        (G.schrodingerEigval D α q k + c)⁻¹ • basis_q k := by
      rw [← hJ_q k]; exact G.shiftedResolvent_apply_eigvec D α q hc_lt.le (heig_q k)
    conv_lhs => rw [hv_in_span]
    rw [map_smul, hbk, smul_comm, ← hv_in_span]
  have hpos := G.schrodingerEigval_add_shift_pos D α q hc_lt.le k
  have hlift := G.schrodingerForm_shiftedSolutionMap_of_eigenvector D α q hc_lt.le
    (inv_ne_zero hpos.ne') hTv_eig
  have hφ_eq : φ_q = ((G.schrodingerEigval D α q k + c)⁻¹)⁻¹ •
      G.shiftedSolutionMap D α c q v_q := by dsimp only [φ_q]; rw [hA00, inv_inv]
  have hφ_toL2 : FormDomain.toL2 φ_q = v_q := by rw [hφ_eq]; exact hlift.1
  have hφ_norm : ‖FormDomain.toL2 φ_q‖ = 1 := by rw [hφ_toL2, hv_norm]
  have hφ_eig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q φ_q w =
        G.schrodingerEigval D α q k * ⟪FormDomain.toL2 φ_q, FormDomain.toL2 w⟫_ℝ := by
    intro w; rw [hφ_toL2, hφ_eq, hlift.2 w, inv_inv, add_sub_cancel_right]
  exact ⟨hA00, hsimple_q, hφ_norm, hφ_eig,
    G.simpleEigenSq_eq_sqToL2 D α q hsimple_q hφ_norm hφ_eig⟩

/-- **Real-analyticity of a simple Schrödinger eigenvalue, eigenfunction branch, and
`simpleEigenSq`**: if `G.IsSimpleSchrodingerEigval D α q₀ k` and `φ₀` is any $L^2$-normalized weak
`λ_k(q₀)`-eigenfunction, there exist an open neighborhood `U` of `q₀` and a real-analytic branch
`φ : G.GraphL2 → G.FormDomain D` with `φ q₀ = φ₀` such that on `U`, `λ_k`, `φ`, and `simpleEigenSq`
are real-analytic and `φ q` is a normalized weak `λ_k(q)`-eigenfunction. -/
theorem exists_analyticOnNhd_simpleSchrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k)
    {φ₀ : G.FormDomain D} (hφ₀_norm : ‖FormDomain.toL2 φ₀‖ = 1)
    (hφ₀_eig : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q₀ φ₀ w =
        G.schrodingerEigval D α q₀ k * ⟪FormDomain.toL2 φ₀, FormDomain.toL2 w⟫_ℝ) :
    ∃ (U : Set G.GraphL2) (φ : G.GraphL2 → G.FormDomain D),
      IsOpen U ∧ q₀ ∈ U ∧ φ q₀ = φ₀ ∧
      AnalyticOnNhd ℝ (fun q ↦ G.schrodingerEigval D α q k) U ∧
      AnalyticOnNhd ℝ φ U ∧
      AnalyticOnNhd ℝ (fun q ↦ G.simpleEigenSq D α q k) U ∧
      ∀ q ∈ U,
        G.IsSimpleSchrodingerEigval D α q k ∧
        ‖FormDomain.toL2 (φ q)‖ = 1 ∧
        (∀ w : G.FormDomain D,
          G.schrodingerForm D α q (φ q) w =
            G.schrodingerEigval D α q k * ⟪FormDomain.toL2 (φ q), FormDomain.toL2 w⟫_ℝ) ∧
        G.simpleEigenSq D α q k = FormDomain.sqToL2 (φ q) := by
  let ψ : Fin 1 → G.FormDomain D := fun _ ↦ φ₀
  have hψ_ortho : Orthonormal ℝ (fun i ↦ FormDomain.toL2 (ψ i)) :=
    ⟨fun _ ↦ hφ₀_norm, fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hcluster : ∀ i : Fin 1, G.schrodingerEigval D α q₀ (k + i.1) =
      G.schrodingerEigval D α q₀ k := fun i ↦ by fin_cases i; simp
  obtain ⟨U, P, W, A, -, hU_open, hq₀_U, hW_ana, hA_ana, hWq₀, -, -, -, hU_prop⟩ :=
    G.exists_analyticOnNhd_clusterFrameAndMatrix D α q₀ Nat.one_pos hcluster hsimple.1 hsimple.2
      hψ_ortho (fun _ ↦ hφ₀_eig)
  let c := G.schrodingerShift D α q₀ + 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : G.GraphL2 → G.GraphL2 := fun q ↦ W q e₀
  let φ : G.GraphL2 → G.FormDomain D :=
    fun q ↦ (A q 0 0 + c) • G.shiftedSolutionMap D α c q (v q)
  have hA00_ana : AnalyticOnNhd ℝ (fun q ↦ A q 0 0) U := fun q hq ↦
    ((matrixEntryCLM (Fin 1) 0 0).analyticAt (A q)).comp (hA_ana q hq)
  have hv_ana : AnalyticOnNhd ℝ v U := fun q hq ↦
    analyticAt_clm_apply_vec (hW_ana q hq) analyticAt_const
  have hφ_ana : AnalyticOnNhd ℝ φ U := fun q hq ↦
    analyticAt_smul_vec ((hA00_ana q hq).add analyticAt_const)
      (analyticAt_clm_apply_vec
        (G.analyticAt_shiftedSolutionMap_of_isUnit D α
          (G.isUnit_shiftedFormOp D α q (hU_prop q hq).1.le))
        (hv_ana q hq))
  have hq_facts (q : G.GraphL2) (hq : q ∈ U) :
      A q 0 0 = G.schrodingerEigval D α q k ∧
      G.IsSimpleSchrodingerEigval D α q k ∧
      ‖FormDomain.toL2 (φ q)‖ = 1 ∧
      (∀ w : G.FormDomain D,
        G.schrodingerForm D α q (φ q) w =
          G.schrodingerEigval D α q k * ⟪FormDomain.toL2 (φ q), FormDomain.toL2 w⟫_ℝ) ∧
      G.simpleEigenSq D α q k = FormDomain.sqToL2 (φ q) := by
    obtain ⟨hc_lt, hlo, hhi, hW_iso, hPW, hself_P, hP_bn, -, ⟨_, hchar, _⟩⟩ := hU_prop q hq
    exact simpleEigenbranch_pointwise G D α hc_lt hlo hhi hW_iso hPW hself_P hP_bn hchar
  have hφ_q₀ : φ q₀ = φ₀ := by
    have hv_q₀ : v q₀ = FormDomain.toL2 φ₀ := hWq₀ 0
    have hc₀_lt := (hU_prop q₀ hq₀_U).1
    have hpos := G.schrodingerEigval_add_shift_pos D α q₀ hc₀_lt.le k
    have hS := G.shiftedSolutionMap_apply_eigvec D α q₀ hc₀_lt.le hφ₀_eig
    dsimp only [φ]
    rw [(hq_facts q₀ hq₀_U).1, hv_q₀, hS, smul_inv_smul₀ hpos.ne']
  have heig_ana : AnalyticOnNhd ℝ (fun q ↦ G.schrodingerEigval D α q k) U :=
    analyticOnNhd_of_eqOn_open hU_open hA00_ana (fun q hq ↦ (hq_facts q hq).1)
  have hsq_ana : AnalyticOnNhd ℝ (fun q ↦ G.simpleEigenSq D α q k) U :=
    analyticOnNhd_of_eqOn_open hU_open
      (fun q hq ↦ analyticAt_bilin_pair (FormDomain.mulToL2Bilin G D) (hφ_ana q hq) (hφ_ana q hq))
      (fun q hq ↦ by
        rw [(hq_facts q hq).2.2.2.2, FormDomain.mulToL2Bilin_apply, FormDomain.mulToL2_self])
  exact ⟨U, φ, hU_open, hq₀_U, hφ_q₀, heig_ana, hφ_ana, hsq_ana,
    fun q hq ↦ (hq_facts q hq).2⟩

/-- Real-analyticity of `q ↦ G.schrodingerEigval D α q k` at any potential where `λ_k` is simple.
-/
theorem analyticAt_schrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k) :
    AnalyticAt ℝ (fun q ↦ G.schrodingerEigval D α q k) q₀ := by
  obtain ⟨φ₀, hnorm, heig⟩ := G.exists_norm_one_weakEigenfunction D α q₀ k
  obtain ⟨U, -, -, hq₀, -, hana, -⟩ :=
    G.exists_analyticOnNhd_simpleSchrodingerEigval D α q₀ hsimple hnorm heig
  exact hana q₀ hq₀

/-- Real-analyticity of `q ↦ G.simpleEigenSq D α q k` at any potential where `λ_k` is simple. -/
theorem analyticAt_simpleEigenSq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k) :
    AnalyticAt ℝ (fun q ↦ G.simpleEigenSq D α q k) q₀ := by
  obtain ⟨φ₀, hnorm, heig⟩ := G.exists_norm_one_weakEigenfunction D α q₀ k
  obtain ⟨U, -, -, hq₀, -, -, -, hsq, -⟩ :=
    G.exists_analyticOnNhd_simpleSchrodingerEigval D α q₀ hsimple hnorm heig
  exact hsq q₀ hq₀

/-- Real-analyticity of `q ↦ G.simpleEigenSq D α q k` on the open set of simple potentials. -/
theorem analyticOnNhd_simpleEigenSq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (k : ℕ) :
    AnalyticOnNhd ℝ (fun q ↦ G.simpleEigenSq D α q k)
      {q : G.GraphL2 | G.IsSimpleSchrodingerEigval D α q k} :=
  fun q hq ↦ G.analyticAt_simpleEigenSq D α q hq

/-- Continuity of `q ↦ G.simpleEigenSq D α q k` at any potential where `λ_k` is simple. -/
theorem continuousAt_simpleEigenSq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k) :
    ContinuousAt (fun q ↦ G.simpleEigenSq D α q k) q₀ :=
  (G.analyticAt_simpleEigenSq D α q₀ hsimple).continuousAt

/-- **Hellmann--Feynman first-variation formula**: at any potential `q₀` where `λ_k(q₀)` is simple,
`q ↦ G.schrodingerEigval D α q k` is strictly Fréchet differentiable at `q₀` with derivative
`h ↦ ⟪G.simpleEigenSq D α q₀ k, h⟫_ℝ`. -/
theorem hasStrictFDerivAt_schrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k) :
    HasStrictFDerivAt (fun q ↦ G.schrodingerEigval D α q k)
      (innerSL ℝ (G.simpleEigenSq D α q₀ k)) q₀ := by
  obtain ⟨φ₀, hφ₀_norm, hφ₀_eig⟩ := G.exists_norm_one_weakEigenfunction D α q₀ k
  let ψ : Fin 1 → G.FormDomain D := fun _ ↦ φ₀
  have hψ_ortho : Orthonormal ℝ (fun i ↦ FormDomain.toL2 (ψ i)) :=
    ⟨fun _ ↦ hφ₀_norm, fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hcluster : ∀ i : Fin 1, G.schrodingerEigval D α q₀ (k + i.1) =
      G.schrodingerEigval D α q₀ k := fun i ↦ by fin_cases i; simp
  obtain ⟨U, A, M, hU_open, hq₀_U, -, -, hA_deriv, hM_entry, hU_prop⟩ :=
    G.exists_analyticOnNhd_clusterMatrix D α q₀ Nat.one_pos hcluster hsimple.1 hsimple.2
      hψ_ortho (fun _ ↦ hφ₀_eig)
  let proj00 := matrixEntryCLM (Fin 1) 0 0
  have hA00_deriv : HasStrictFDerivAt (fun q ↦ A q 0 0) (proj00.comp M) q₀ :=
    proj00.hasStrictFDerivAt.comp q₀ hA_deriv
  have hcongr : (fun q ↦ A q 0 0) =ᶠ[𝓝 q₀] fun q ↦ G.schrodingerEigval D α q k := by
    filter_upwards [hU_open.mem_nhds hq₀_U] with q hq
    obtain ⟨_, hchar, _⟩ := (hU_prop q hq).2.2.2
    rw [Fin.prod_univ_one, Fin.val_zero, add_zero] at hchar
    exact matrix_fin_one_eq_of_charpoly hchar
  refine (hA00_deriv.congr_of_eventuallyEq hcongr).congr_fderiv ?_
  ext1 h
  change M h 0 0 = ⟪G.simpleEigenSq D α q₀ k, h⟫_ℝ
  rw [hM_entry h 0 0, FormDomain.mulToL2_self,
    ← G.simpleEigenSq_eq_sqToL2 D α q₀ hsimple hφ₀_norm hφ₀_eig, real_inner_comm]

/-- Fréchet derivative of a simple eigenvalue (Hellmann--Feynman formula). -/
theorem hasFDerivAt_schrodingerEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k) :
    HasFDerivAt (fun q ↦ G.schrodingerEigval D α q k)
      (innerSL ℝ (G.simpleEigenSq D α q₀ k)) q₀ :=
  (G.hasStrictFDerivAt_schrodingerEigval D α q₀ hsimple).hasFDerivAt

/-- Evaluation of the Fréchet derivative of a simple eigenvalue along any perturbation `h`:
`D λ_k(q₀)[h] = ⟪h, G.simpleEigenSq D α q₀ k⟫_ℝ`. -/
theorem fderiv_schrodingerEigval_apply [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {k : ℕ}
    (hsimple : G.IsSimpleSchrodingerEigval D α q₀ k) (h : G.GraphL2) :
    fderiv ℝ (fun q ↦ G.schrodingerEigval D α q k) q₀ h =
      ⟪h, G.simpleEigenSq D α q₀ k⟫_ℝ := by
  rw [(G.hasFDerivAt_schrodingerEigval D α q₀ hsimple).fderiv, innerSL_apply_apply,
    real_inner_comm]

end SimpleEigenvalue

section ClusterDiscriminant

/-- Universal polynomial discriminant of the characteristic polynomial of a real-analytic matrix
family `A : X → Matrix n n ℝ` is real-analytic on the same open domain `U`. -/
theorem analyticOnNhd_charpoly_discr {X n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype n] [DecidableEq n] {A : X → Matrix n n ℝ} {U : Set X}
    (hA : AnalyticOnNhd ℝ A U) :
    AnalyticOnNhd ℝ (fun x ↦ ((A x).charpoly).discr) U := by
  let P_univ : MvPolynomial (n × n) ℤ := (Matrix.charpoly.univ ℤ n).discr
  have hfun (x : X) : ((A x).charpoly).discr =
      MvPolynomial.aeval (fun p : n × n ↦ A x p.1 p.2) P_univ := by
    let φ : MvPolynomial (n × n) ℤ →+* ℝ :=
      MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun p : n × n ↦ A x p.1 p.2)
    have hmap : (Matrix.charpoly.univ ℤ n).map φ = (A x).charpoly := by
      dsimp only [φ]
      rw [Matrix.charpoly.univ_map_eval₂Hom]
      congr 1
    have hdiscr := (Matrix.charpoly.univ_monic ℤ n).discr_map φ
    rw [hmap] at hdiscr
    have hring : Int.castRingHom ℝ = algebraMap ℤ ℝ := Subsingleton.elim _ _
    refine hdiscr.trans ?_
    change MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun p : n × n ↦ A x p.1 p.2) P_univ = _
    rw [hring, ← MvPolynomial.aeval_def]
  have hentry (p : n × n) : AnalyticOnNhd ℝ (fun x ↦ A x p.1 p.2) U := fun x hx ↦
    ((matrixEntryCLM n p.1 p.2).analyticAt (A x)).comp (hA x hx)
  have hmv := AnalyticOnNhd.aeval_mvPolynomial hentry P_univ
  exact fun x hx ↦ (hmv x hx).congr (Filter.EventuallyEq.of_eq (funext hfun)).symm

/-- Continuity of `M ↦ (M.charpoly).discr` on `Matrix n n ℝ`. -/
theorem continuous_charpoly_discr (n : Type*) [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix n n ℝ ↦ (M.charpoly).discr) := by
  have hana := analyticOnNhd_charpoly_discr (n := n) (analyticOnNhd_id (𝕜 := ℝ) (s := Set.univ))
  exact continuous_iff_continuousAt.mpr fun M ↦ (hana M trivial).continuousAt

/-- Root-product identity for the discriminant of any polynomial of the form
`∏ i : Fin r, (X - C (d i))`: it equals `∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (d i - d j) ^ 2`. -/
theorem charpoly_discr_eq_prod_eigval_sub_sq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    {d : Fin r → ℝ} (hchar : M.charpoly = ∏ i : Fin r, (X - C (d i))) :
    (M.charpoly).discr = ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (d i - d j) ^ 2 := by
  rw [hchar, Polynomial.discr_prod_X_sub_C]

/-- For a nondecreasing tuple `d : Fin r → ℝ`, the squared-difference product
`∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (d i - d j) ^ 2` is nonzero iff `d` is strictly increasing. -/
theorem charpoly_discr_ne_zero_iff_strictMono {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    {d : Fin r → ℝ} (hmono : Monotone d)
    (hchar : M.charpoly = ∏ i : Fin r, (X - C (d i))) :
    (M.charpoly).discr ≠ 0 ↔ StrictMono d := by
  rw [charpoly_discr_eq_prod_eigval_sub_sq hchar]
  simp_rw [Finset.prod_ne_zero_iff, pow_ne_zero_iff two_ne_zero, sub_ne_zero]
  constructor
  · intro h i j hij
    exact lt_of_le_of_ne (hmono hij.le) (h i (mem_univ i) j (Finset.mem_Ioi.mpr hij))
  · intro hstrict i _ j hij
    exact (hstrict (Finset.mem_Ioi.mp hij)).ne

/-- For any real Hermitian (symmetric) `r × r` matrix `B`, `(B.charpoly).discr ≠ 0` if and only if
its decreasingly sorted eigenvalues `hB.eigenvalues₀` are strictly decreasing. -/
theorem isHermitian_charpoly_discr_ne_zero_iff_strictAnti {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hB : B.IsHermitian) :
    (B.charpoly).discr ≠ 0 ↔ StrictAnti hB.eigenvalues₀ := by
  have heq_char : B.charpoly =
      ∏ i : Fin (Fintype.card (Fin r)), (X - C (hB.eigenvalues₀ i)) := by
    rw [hB.charpoly_eq]
    exact (Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))))
      (fun i ↦ X - C (hB.eigenvalues i))).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by rw [hB.eigenvalues_apply_equivOfCardEq])
  rw [heq_char, Polynomial.discr_prod_X_sub_C]
  simp_rw [Finset.prod_ne_zero_iff, pow_ne_zero_iff two_ne_zero, sub_ne_zero]
  constructor
  · intro h i j hij
    exact lt_of_le_of_ne (hB.eigenvalues₀_antitone hij.le)
      (h i (mem_univ i) j (Finset.mem_Ioi.mpr hij)).symm
  · intro hanti i _ j hij
    exact (hanti (Finset.mem_Ioi.mp hij)).ne'

/-- Scaling and scalar-shift homogeneity of the characteristic-polynomial discriminant for any
symmetric `r × r` real matrix `B`:
`((lam • 1 + t • B).charpoly).discr = t ^ (r * (r - 1)) * (B.charpoly).discr`. -/
theorem charpoly_discr_scalar_add_smul {r : ℕ} (lam t : ℝ) {B : Matrix (Fin r) (Fin r) ℝ}
    (hB : B.IsHermitian) :
    ((lam • (1 : Matrix (Fin r) (Fin r) ℝ) + t • B).charpoly).discr =
      t ^ (r * (r - 1)) * (B.charpoly).discr := by
  set U := hB.eigenvectorUnitary
  have hU_inv : (U : Matrix (Fin r) (Fin r) ℝ) * star (U : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hU_inv' : star (U : Matrix (Fin r) (Fin r) ℝ) * (U : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hBU : B * (U : Matrix (Fin r) (Fin r) ℝ) =
      (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal hB.eigenvalues := by
    have hspec : B = (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal hB.eigenvalues *
        star (U : Matrix (Fin r) (Fin r) ℝ) := by simpa using hB.spectral_theorem
    calc B * (U : Matrix (Fin r) (Fin r) ℝ)
      _ = (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal hB.eigenvalues *
            (star (U : Matrix (Fin r) (Fin r) ℝ) * (U : Matrix (Fin r) (Fin r) ℝ)) := by
            conv_lhs => rw [hspec]
            rw [mul_assoc]
      _ = (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal hB.eigenvalues := by
            rw [hU_inv', mul_one]
  let d_t : Fin r → ℝ := fun i ↦ lam + t * hB.eigenvalues i
  have hconj : (lam • (1 : Matrix (Fin r) (Fin r) ℝ) + t • B) *
      (U : Matrix (Fin r) (Fin r) ℝ) =
      (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal d_t := by
    have hdiag_sum : Matrix.diagonal d_t =
        lam • (1 : Matrix (Fin r) (Fin r) ℝ) + t • Matrix.diagonal hB.eigenvalues := by
      ext i j; by_cases hij : i = j <;> simp [d_t, Matrix.diagonal, hij]
    rw [hdiag_sum, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hBU]
  have hU_unit : IsUnit (U : Matrix (Fin r) (Fin r) ℝ) :=
    isUnit_iff_exists.mpr ⟨star (U : Matrix (Fin r) (Fin r) ℝ), hU_inv, hU_inv'⟩
  have hdet : (U : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hU_unit).ne_zero
  have hchar_t : (lam • (1 : Matrix (Fin r) (Fin r) ℝ) + t • B).charpoly =
      ∏ i : Fin r, (X - C (d_t i)) := by
    rw [Matrix.charpoly_eq_of_mul_eq_mul hdet hconj, Matrix.charpoly_diagonal]
  have hchar_B : B.charpoly = ∏ i : Fin r, (X - C (hB.eigenvalues i)) := by
    simpa using hB.charpoly_eq
  rw [hchar_t, hchar_B, Polynomial.discr_prod_X_sub_C, Polynomial.discr_prod_X_sub_C]
  have hterm (i j : Fin r) :
      (d_t i - d_t j) ^ 2 = t ^ 2 * (hB.eigenvalues i - hB.eigenvalues j) ^ 2 := by
    dsimp [d_t]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hcard : ∑ i : Fin r, #(Finset.Ioi i) = r * (r - 1) / 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ r - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) r, Finset.sum_range_id]
  have heven : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self r))
  rw [hcard, ← pow_mul, heven]

variable {V BEdge : Type*} [Fintype BEdge]

/-- **First-order directional cluster splitting**: if `A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ` is
the cluster matrix at `q₀` (`A q₀ = lam • 1`, `HasStrictFDerivAt A M q₀`) and the first-variation
matrix `M h` has nonzero characteristic-polynomial discriminant (`((M h).charpoly).discr ≠ 0`),
then for all sufficiently small nonzero `t ∈ ℝ`, `q₀ + t • h ∈ U`,
`((A (q₀ + t • h)).charpoly).discr ≠ 0`, and all `r` eigenvalues
`λ_a(q₀ + t • h) < ⋯ < λ_{a+r-1}(q₀ + t • h)` are strictly simple! -/
theorem eventually_cluster_splits_of_discr_ne_zero [Finite V] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} {D : Set V} {α : V → ℝ} {q₀ h : G.GraphL2}
    {a r : ℕ} {lam : ℝ} {U : Set G.GraphL2}
    {A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ}
    {M : G.GraphL2 →L[ℝ] Matrix (Fin r) (Fin r) ℝ}
    (hU_open : IsOpen U) (hq₀_U : q₀ ∈ U)
    (hA_q₀ : A q₀ = lam • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hA_deriv : HasStrictFDerivAt A M q₀)
    (hU_herm : ∀ q ∈ U, (A q).IsHermitian ∧
      (A q).charpoly = ∏ i : Fin r, (X - C (G.schrodingerEigval D α q (a + i.1))))
    (hdiscr : ((M h).charpoly).discr ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      q₀ + t • h ∈ U ∧
      ((A (q₀ + t • h)).charpoly).discr ≠ 0 ∧
      StrictMono (fun i : Fin r ↦ G.schrodingerEigval D α (q₀ + t • h) (a + i.1)) := by
  have hline_cont : Continuous (fun t : ℝ ↦ q₀ + t • h) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_U : ∀ᶠ t in 𝓝 (0 : ℝ), q₀ + t • h ∈ U :=
    hline_cont.continuousAt.eventually (by simpa using hU_open.mem_nhds hq₀_U)
  have hhasDeriv : HasDerivAt (fun t : ℝ ↦ A (q₀ + t • h)) (M h) 0 := by
    have hline_d : HasDerivAt (fun t : ℝ ↦ q₀ + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add q₀
    have hA0 : HasFDerivAt A M (q₀ + (0 : ℝ) • h) := by simpa using hA_deriv.hasFDerivAt
    exact hA0.comp_hasDerivAt 0 hline_d
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (A (q₀ + t • h) - lam • 1)) (𝓝[≠] 0) (𝓝 (M h)) := by
    simpa [slope_def_module, zero_add, hA_q₀] using hhasDeriv.tendsto_slope_zero
  have hcont_discr : ContinuousAt (fun B : Matrix (Fin r) (Fin r) ℝ ↦ (B.charpoly).discr) (M h) :=
    (continuous_charpoly_discr (Fin r)).continuousAt
  have hdiscr_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (((t⁻¹ • (A (q₀ + t • h) - lam • 1)).charpoly).discr) ≠ 0 :=
    (hcont_discr.tendsto.comp hslope).eventually_ne hdiscr
  filter_upwards [nhdsWithin_le_nhds hmem_U, self_mem_nhdsWithin, hdiscr_ev] with t htU ht0 ht_discr
  obtain ⟨hAt_herm, hAt_char⟩ := hU_herm (q₀ + t • h) htU
  let B_t : Matrix (Fin r) (Fin r) ℝ := t⁻¹ • (A (q₀ + t • h) - lam • 1)
  have hBt_herm : B_t.IsHermitian := by
    ext i j
    have hAt_ij : A (q₀ + t • h) j i = A (q₀ + t • h) i j := congrFun (congrFun hAt_herm i) j
    simp only [B_t, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, star_trivial, smul_eq_mul, hAt_ij]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hAt_decomp : A (q₀ + t • h) = lam • 1 + t • B_t := by
    dsimp only [B_t]; rw [smul_inv_smul₀ ht0, add_sub_cancel]
  have hAt_discr : ((A (q₀ + t • h)).charpoly).discr ≠ 0 := by
    rw [hAt_decomp, charpoly_discr_scalar_add_smul lam t hBt_herm]
    exact mul_ne_zero (pow_ne_zero _ ht0) ht_discr
  have hmono : Monotone (fun i : Fin r ↦ G.schrodingerEigval D α (q₀ + t • h) (a + i.1)) :=
    fun i j hij ↦ G.monotone_schrodingerEigval D α (q₀ + t • h) (Nat.add_le_add_left hij a)
  exact ⟨htU, hAt_discr, (charpoly_discr_ne_zero_iff_strictMono hmono hAt_char).mp hAt_discr⟩

end ClusterDiscriminant

section Witnesses

private lemma segmentGraph_zero_eigfunc_eq_const {L : ℝ} {hL : 0 < L}
    {u : (segmentGraph L hL).FormDomain ∅}
    (heig : (segmentGraph L hL).schrodingerForm ∅ 0 0 u u = 0) :
    let c₀ := FormDomain.edgeRep u () 0
    (∀ x ∈ Icc 0 ((segmentGraph L hL).edgeLen ()), FormDomain.edgeRep u () x = c₀) ∧
      FormDomain.toL2 u = (segmentGraph L hL).constGraphL2 c₀ := by
  let G := segmentGraph L hL
  have hform := heig
  let _ := Fintype.ofFinite Bool
  classical
  rw [G.schrodingerForm_apply, real_inner_self_eq_norm_sq] at hform
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hform
  have hpot : ∑ e : Unit, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hzero : (fun x ↦ ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hzero, integral_zero]
  rw [hpot, add_zero] at hform
  have hderiv0 : FormDomain.toDerivL2 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hform)
  have hedge (x : ℝ) (hx : x ∈ Icc 0 (G.edgeLen ())) :
      FormDomain.edgeRep u () x = FormDomain.edgeRep u () 0 := by
    have hlip := FormDomain.abs_edgeRep_sub_le u () hx (left_mem_Icc.mpr (G.edgeLen_nonneg ()))
    have hd0 : ‖(FormDomain.toDerivL2 u) ()‖ = 0 := by rw [hderiv0, PiLp.zero_apply, norm_zero]
    rw [hd0, mul_zero] at hlip
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
  refine ⟨hedge, ?_⟩
  ext e; cases e
  filter_upwards [FormDomain.toL2_ae_eq_edgeRep u (),
    G.constGraphL2_ae_eq (FormDomain.edgeRep u () 0) (),
    ae_restrict_mem measurableSet_Ioo] with x hx hcx hxIoo
  rw [hx, hedge x (Ioo_subset_Icc_self hxIoo), hcx]

private lemma segmentGraph_inner_constGraphL2 (L : ℝ) (hL : 0 < L) (a b : ℝ) :
    ⟪(segmentGraph L hL).constGraphL2 a, (segmentGraph L hL).constGraphL2 b⟫_ℝ = a * b * L := by
  let G := segmentGraph L hL
  rw [G.inner_graphL2_eq_sum]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hint : ∫ x in Ioo 0 (G.edgeLen ()), G.constGraphL2 a () x * G.constGraphL2 b () x =
      ∫ _ in Ioo 0 (G.edgeLen ()), (a * b : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [G.constGraphL2_ae_eq a (), G.constGraphL2_ae_eq b ()] with x ha hb
    rw [ha, hb]
  rw [hint, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (G.edgeLen_nonneg ())]
  change L * (a * b) = a * b * L
  ring

/-- Concrete spectral-gap witness on `segmentGraph L hL` (`L > 0`): the first excited free
Kirchhoff eigenvalue is strictly positive (`0 < λ₁(0)`), so the ground eigenvalue `λ₀(0) = 0` is
simple. -/
theorem segmentGraph_schrodingerEigval_one_pos (L : ℝ) (hL : 0 < L) :
    0 < (segmentGraph L hL).schrodingerEigval ∅ 0 0 1 := by
  let G := segmentGraph L hL
  obtain ⟨basis, eigvec, hmono, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis ∅ 0 0
  have hlam0 : G.schrodingerEigval ∅ 0 0 0 = 0 := segmentGraph_schrodingerEigval_zero_eq_zero L hL
  refine lt_of_le_of_ne (hlam0.symm.trans_le (hmono (Nat.zero_le 1))) fun h0 ↦ ?_
  have hc₀ := (segmentGraph_zero_eigfunc_eq_const (u := eigvec 0)
    (by have h := heig 0 (eigvec 0); rwa [hlam0, zero_mul] at h)).2
  have hc₁ := (segmentGraph_zero_eigfunc_eq_const (u := eigvec 1)
    (by have h := heig 1 (eigvec 1); rwa [h0.symm, zero_mul] at h)).2
  set a₀ := FormDomain.edgeRep (eigvec 0) () 0
  set a₁ := FormDomain.edgeRep (eigvec 1) () 0
  have ha₀_sq : a₀ * a₀ * L = 1 := by
    rw [← segmentGraph_inner_constGraphL2 L hL, real_inner_self_eq_norm_sq, ← hc₀, hJ 0,
      basis.orthonormal.1 0, one_pow]
  have ha₁_sq : a₁ * a₁ * L = 1 := by
    rw [← segmentGraph_inner_constGraphL2 L hL, real_inner_self_eq_norm_sq, ← hc₁, hJ 1,
      basis.orthonormal.1 1, one_pow]
  have horth : a₀ * a₁ * L = 0 := by
    rw [← segmentGraph_inner_constGraphL2 L hL, ← hc₀, ← hc₁, hJ 0, hJ 1]
    exact basis.orthonormal.2 (by decide)
  have ha₀_ne : a₀ ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_mul] at ha₀_sq; norm_num at ha₀_sq
  have ha₁_ne : a₁ ≠ 0 := fun h ↦ by rw [h, zero_mul, zero_mul] at ha₁_sq; norm_num at ha₁_sq
  exact mul_ne_zero (mul_ne_zero ha₀_ne ha₁_ne) hL.ne' horth

/-- Concrete simplicity witness: on `segmentGraph L hL` (`L > 0`), the free Kirchhoff ground
eigenvalue `λ₀(0)` is simple. -/
theorem segmentGraph_isSimpleSchrodingerEigval_zero (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).IsSimpleSchrodingerEigval ∅ 0 0 0 :=
  ⟨Or.inl rfl, by
    rw [segmentGraph_schrodingerEigval_zero_eq_zero L hL]
    exact segmentGraph_schrodingerEigval_one_pos L hL⟩

/-- Concrete Hellmann--Feynman and `simpleEigenSq` witness on `segmentGraph L hL` (`L > 0`):
the canonical squared ground eigenfunction is `constGraphL2 L⁻¹` and the Fréchet derivative of
`λ₀` at `q = 0` along `constGraphL2 a` equals `a`. -/
theorem exists_segmentGraph_hellmannFeynman_witness (L : ℝ) (hL : 0 < L) (a : ℝ) :
    let G := segmentGraph L hL
    G.IsSimpleSchrodingerEigval ∅ 0 0 0 ∧
      G.simpleEigenSq ∅ 0 0 0 = G.constGraphL2 L⁻¹ ∧
      fderiv ℝ (fun q ↦ G.schrodingerEigval ∅ 0 q 0) 0 (G.constGraphL2 a) = a := by
  let G := segmentGraph L hL
  have hsimple := segmentGraph_isSimpleSchrodingerEigval_zero L hL
  obtain ⟨φ₀, hφ₀_norm, hφ₀_eig⟩ := G.exists_norm_one_weakEigenfunction ∅ 0 0 0
  have hlam0 := segmentGraph_schrodingerEigval_zero_eq_zero L hL
  obtain ⟨hedge, htoL2⟩ := segmentGraph_zero_eigfunc_eq_const (u := φ₀)
    (by have h := hφ₀_eig φ₀; rwa [hlam0, zero_mul] at h)
  set c₀ := FormDomain.edgeRep φ₀ () 0
  have hc₀_sq : c₀ ^ 2 = L⁻¹ := by
    have h1 : c₀ * c₀ * L = 1 := by
      rw [← segmentGraph_inner_constGraphL2 L hL, real_inner_self_eq_norm_sq, ← htoL2, hφ₀_norm,
        one_pow]
    field_simp [hL.ne']; nlinarith
  have hsq_eq : G.simpleEigenSq ∅ 0 0 0 = G.constGraphL2 L⁻¹ := by
    rw [G.simpleEigenSq_eq_sqToL2 ∅ 0 0 hsimple hφ₀_norm hφ₀_eig]
    ext e; cases e
    filter_upwards [FormDomain.sqToL2_ae_eq φ₀ (), G.constGraphL2_ae_eq L⁻¹ (),
      ae_restrict_mem measurableSet_Ioo] with x hx hc hxIoo
    rw [hx, hedge x (Ioo_subset_Icc_self hxIoo), hc₀_sq, hc]
  have hfderiv : fderiv ℝ (fun q ↦ G.schrodingerEigval ∅ 0 q 0) 0 (G.constGraphL2 a) = a := by
    rw [G.fderiv_schrodingerEigval_apply ∅ 0 0 hsimple, hsq_eq,
      segmentGraph_inner_constGraphL2 L hL]
    field_simp [hL.ne']
  exact ⟨hsimple, hsq_eq, hfderiv⟩

/-- Concrete `2 × 2` symmetric discriminant-splitting witness: for `B = Matrix.diagonal ![1, -1]`,
`B` is Hermitian with `(B.charpoly).discr = 4 ≠ 0`, and for every `lam : ℝ` and `t ≠ 0`,
`lam • 1 + t • B` has strictly separated eigenvalues
`((lam • 1 + t • B).charpoly).discr = 4 * t ^ 2 ≠ 0`. -/
theorem exists_fin_two_cluster_splitting_witness (lam : ℝ) {t : ℝ} (ht : t ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    B.IsHermitian ∧
      (B.charpoly).discr = 4 ∧
      ((lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • B).charpoly).discr = 4 * t ^ 2 ∧
      ((lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • B).charpoly).discr ≠ 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hdiscr_B : (B.charpoly).discr = 4 := by
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext x; fin_cases x <;> simp
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext x; fin_cases x <;> simp
    rw [Matrix.charpoly_diagonal, Polynomial.discr_prod_X_sub_C, Fin.prod_univ_two, h0, h1]
    norm_num
  have hdiscr_t : ((lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • B).charpoly).discr = 4 * t ^ 2 := by
    rw [charpoly_discr_scalar_add_smul lam t hB, hdiscr_B]; ring
  refine ⟨hB, hdiscr_B, hdiscr_t, ?_⟩
  rw [hdiscr_t]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)

end Witnesses

end MetricGraph
