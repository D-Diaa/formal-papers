/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.ModeSqueezer
public import PaperLib.Analysis.SymmetricFock.SecondQuantWeyl

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Infinite-Mode Bogoliubov Transformations and Shale–Stinespring Unitaries

Unitary implementation of bosonic Bogoliubov generator matrices satisfying the Shale–Stinespring
Hilbert–Schmidt condition on `SymmetricFock.SymFock H`:

1. **Infinite-mode diagonal squeezers (`diagSqueezer`)**: bounded diagonal hyperbolic operators
   `diagCoshOp`, `diagSinhOp`, strong limit of finite-mode squeezers `diagSqueezerFinset`,
   higher number-domain preservation $\mathcal{D}(\mathcal{N}^{k/2})$ with uniform moment bounds,
   and exact Bogoliubov conjugation of creation and annihilation operators.
2. **General Bogoliubov unitaries (`bogoliubovUnitary`)**: Bloch–Messiah construction, domain
   invariance, generalized field conjugation, classical symplectomorphism
   `bogoliubovSymplectomorphism`, Weyl unitary conjugation, and homogeneous Bogoliubov uniqueness
   (`IsHomogeneousBogoliubov`). See `PaperLib.Analysis.SymmetricFock.BogoliubovConjugation`
   for conjugation of `dGammaGen` and the Bogoliubov–vacuum Wick theorem.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Set Submodule Topology
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace LinearPMap lp NNReal

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private abbrev SqDom (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ↥(numberOpSqrt (H := H)).domain

private lemma pmap_congr_op {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P Q : SymFock H →ₗ.[ℂ] SymFock H) (hPQ : P = Q) {x y : SymFock H}
    (hx : x ∈ P.domain) (hy : y ∈ Q.domain) (hxy : x = y) : P ⟨x, hx⟩ = Q ⟨y, hy⟩ := by
  subst hPQ hxy; rfl

private lemma pmap_congr_val {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : SymFock H →ₗ.[ℂ] SymFock H) {x y : SymFock H}
    (hx : x ∈ P.domain) (hy : y ∈ P.domain) (hxy : x = y) : P ⟨x, hx⟩ = P ⟨y, hy⟩ := by
  subst hxy; rfl

private lemma tendsto_finset_sum' {α κ E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset κ) {f : κ → α → E} {g : κ → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Infinite-Mode Diagonal Squeezer `diagSqueezer` -/

section DiagOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

private def diagSeq (a : ι → ℝ) (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) : ℓ^∞(ι, ℂ) :=
  ⟨fun i ↦ (a i : ℂ), memℓp_infty <| by
    obtain ⟨C, hC⟩ := ha
    exact ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Complex.norm_real] using hC i⟩⟩

private def diagOp (b : HilbertBasis ι ℂ H) (a : ι → ℝ) (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) :
    H →L[ℂ] H :=
  (b.repr.symm : ℓ²(ι, ℂ) →L[ℂ] H) ∘L lp.diagonalCLM (p := 2) (diagSeq a ha) ∘L
    (b.repr : H →L[ℂ] ℓ²(ι, ℂ))

private lemma diagOp_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) (i : ι) : diagOp b a ha (b i) = (a i : ℂ) • b i := by
  classical
  have hs : lp.single (E := fun _ : ι ↦ ℂ) 2 i ((a i : ℂ) * 1) =
      (a i : ℂ) • lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ) := by
    rw [← smul_eq_mul, lp.single_smul]
  change b.repr.symm (lp.diagonalCLM (p := 2) (diagSeq a ha) (b.repr (b i))) = (a i : ℂ) • b i
  rw [b.repr_self, lp.diagonalCLM_single]
  change b.repr.symm (lp.single (E := fun _ : ι ↦ ℂ) 2 i ((a i : ℂ) * 1)) = (a i : ℂ) • b i
  rw [hs, map_smul, b.repr_symm_single]

private lemma diagOp_adjoint [CompleteSpace H] (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) : (diagOp b a ha)† = diagOp b a ha := by
  refine b.ext_inner_apply b fun i j ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, diagOp_apply_basis, diagOp_apply_basis,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [b.orthonormal.2 hij, mul_zero, mul_zero]

private lemma diagCosh_bdd (s : ι → ℝ) (hs_sum : Summable fun i ↦ s i ^ 2) :
    ∃ C : ℝ, ∀ i, |Real.sqrt (1 + s i ^ 2)| ≤ C :=
  ⟨Real.sqrt (1 + ∑' j, s j ^ 2), fun i ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le <|
    Real.sqrt_le_sqrt (add_le_add_right (hs_sum.le_tsum i fun _ _ ↦ sq_nonneg _) 1)⟩

private lemma diagSinh_bdd (s : ι → ℝ) (hs_sum : Summable fun i ↦ s i ^ 2) :
    ∃ C : ℝ, ∀ i, |s i| ≤ C :=
  ⟨Real.sqrt (∑' j, s j ^ 2), fun i ↦ (Real.sqrt_sq_eq_abs _).symm.trans_le <|
    Real.sqrt_le_sqrt (hs_sum.le_tsum i fun _ _ ↦ sq_nonneg _)⟩

/-- Bounded diagonal Bogoliubov cosine operator `b i ↦ √(1 + s i ^ 2) • b i` on `H`. -/
def diagCoshOp (b : HilbertBasis ι ℂ H) (s : ι → ℝ) (hs_sum : Summable fun i ↦ s i ^ 2) :
    H →L[ℂ] H :=
  diagOp b (fun i ↦ Real.sqrt (1 + s i ^ 2)) (diagCosh_bdd s hs_sum)

/-- Action of `diagCoshOp b s hs_sum` on basis vectors `b i`. -/
@[simp] theorem diagCoshOp_basis (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (i : ι) :
    diagCoshOp b s hs_sum (b i) = ((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • b i :=
  diagOp_apply_basis b _ _ i

/-- Self-adjointness of `diagCoshOp b s hs_sum` on complete `H`. -/
theorem diagCoshOp_adjoint [CompleteSpace H] (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) : (diagCoshOp b s hs_sum)† = diagCoshOp b s hs_sum :=
  diagOp_adjoint b _ _

/-- Identification of `diagCoshOp` with `(BogoliubovMap.ofDiag ...).U` for `0 ≤ s`. -/
theorem diagCoshOp_eq_ofDiag_U [CompleteSpace H] {ι : Type u} {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i) (s : ι → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2) :
    diagCoshOp b s hs_sum = (BogoliubovMap.ofDiag J hJ b hb s hs_nn hs_sum).U :=
  b.ext_inner_apply b fun _ _ ↦ by rw [diagCoshOp_basis, BogoliubovMap.ofDiag_U_apply]

/-- Bounded diagonal Bogoliubov sine operator `b i ↦ s i • b i` on `H`. -/
def diagSinhOp (b : HilbertBasis ι ℂ H) (s : ι → ℝ) (hs_sum : Summable fun i ↦ s i ^ 2) :
    H →L[ℂ] H :=
  diagOp b s (diagSinh_bdd s hs_sum)

/-- Action of `diagSinhOp b s hs_sum` on basis vectors `b i`. -/
@[simp] theorem diagSinhOp_basis (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (i : ι) :
    diagSinhOp b s hs_sum (b i) = (s i : ℂ) • b i :=
  diagOp_apply_basis b _ _ i

/-- Self-adjointness of `diagSinhOp b s hs_sum` on complete `H`. -/
theorem diagSinhOp_adjoint [CompleteSpace H] (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) : (diagSinhOp b s hs_sum)† = diagSinhOp b s hs_sum :=
  diagOp_adjoint b _ _

/-- Identification of `diagSinhOp` with `(BogoliubovMap.ofDiag ...).V` for `0 ≤ s`. -/
theorem diagSinhOp_eq_ofDiag_V [CompleteSpace H] {ι : Type u} {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i) (s : ι → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2) :
    diagSinhOp b s hs_sum = (BogoliubovMap.ofDiag J hJ b hb s hs_nn hs_sum).V :=
  b.ext_inner_apply b fun _ _ ↦ by rw [diagSinhOp_basis, BogoliubovMap.ofDiag_V_apply]

end DiagOperators

section DiagSqueezer

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

private lemma exists_finset_orth_of_mem_span (b : HilbertBasis ι ℂ H) {u : H}
    (hu : u ∈ Submodule.span ℂ (Set.range b)) : ∃ S₀ : Finset ι, ∀ i ∉ S₀, ⟪b i, u⟫_ℂ = 0 := by
  classical
  refine Submodule.span_induction ?_ ⟨∅, fun _ _ ↦ inner_zero_right _⟩ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩
    exact ⟨{i}, fun j hj ↦ b.orthonormal.2 fun h ↦ hj (h ▸ Finset.mem_singleton_self _)⟩
  · rintro _ _ _ _ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    exact ⟨S₁ ∪ S₂, fun i hi ↦ by
      rw [inner_add_right, h₁ i (fun h ↦ hi (Finset.mem_union_left _ h)),
        h₂ i (fun h ↦ hi (Finset.mem_union_right _ h)), add_zero]⟩
  · rintro c _ _ ⟨S, h⟩; exact ⟨S, fun i hi ↦ by rw [inner_smul_right, h i hi, mul_zero]⟩

private lemma cauchy_diagSqueezerFinset_expVec_of_mem_span (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {u : H} (hu : u ∈ Submodule.span ℂ (Set.range b)) :
    Cauchy (Filter.map (fun S : Finset ι ↦ diagSqueezerFinset b S s (expVec u)) atTop) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_orth_of_mem_span b hu
  rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  let δ : ℝ := (ε / (2 * (‖expVec u‖ + 1))) ^ 2
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hs_sum.hasSum) δ (by positivity))
  let S_star := S₀ ∪ S₁
  have hS_star (S : Finset ι) (hsub : S_star ⊆ S) :
      dist (diagSqueezerFinset b S s (expVec u))
        (diagSqueezerFinset b S_star s (expVec u)) < ε / 2 := by
    let T := S \ S_star; have hdisj : Disjoint S_star T := Finset.disjoint_sdiff
    have hU : diagSqueezerFinset b S s =
        (diagSqueezerFinset b T s).trans (diagSqueezerFinset b S_star s) := by
      rw [← diagSqueezerFinset_union b hdisj s, Finset.union_sdiff_of_subset hsub]
    have hnorm_sq : ‖diagSqueezerFinset b S s (expVec u) -
        diagSqueezerFinset b S_star s (expVec u)‖ ^ 2 ≤ (∑ i ∈ T, s i ^ 2) * ‖expVec u‖ ^ 2 := by
      rw [hU, LinearIsometryEquiv.trans_apply, ← map_sub, LinearIsometryEquiv.norm_map]
      exact norm_sq_diagSqueezerFinset_sub_expVec_le b T s fun i hi ↦
        hS₀ i fun h0 ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h0)
    have hsum_T : ∑ i ∈ T, s i ^ 2 < δ := by
      have h1 := hs_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _
      have h2 := hS₁ S_star Finset.subset_union_right
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hs_sum.sum_le_tsum S_star fun _ _ ↦ sq_nonneg _))] at h2
      have hsp : ∑ i ∈ S_star, s i ^ 2 + ∑ i ∈ T, s i ^ 2 = ∑ i ∈ S, s i ^ 2 := by
        rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset hsub]
      linarith
    have hne : ‖expVec u‖ + 1 ≠ 0 := by positivity
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) <| hnorm_sq.trans_lt <|
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hsum_T (by positivity))).trans_eq (by dsimp [δ]; field_simp)
  refine ⟨_, Filter.image_mem_map (Filter.mem_atTop S_star), ?_⟩
  rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
  exact (dist_triangle_right _ _ (diagSqueezerFinset b S_star s (expVec u))).trans_lt
    ((add_lt_add (hS_star S hS) (hS_star S' hS')).trans_eq (add_halves ε))

private lemma dense_span_expVec_span_basis (b : HilbertBasis ι ℂ H) :
    Dense (Submodule.span ℂ (expVec '' (Submodule.span ℂ (Set.range b) : Set H)) :
      Set (SymFock H)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]; refine top_unique ?_
  rw [← topologicalClosure_span_range_expVec (H := H)]
  refine (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)).trans
    (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq.le
  rintro _ ⟨f, rfl⟩
  have hf : f ∈ closure (Submodule.span ℂ (Set.range b) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span]; exact Submodule.mem_top
  exact closure_minimal (fun _ hx ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hx))
    (Submodule.isClosed_topologicalClosure _)
    (image_closure_subset_closure_image continuous_expVec ⟨f, hf, rfl⟩)

private lemma cauchy_diagSqueezerFinset (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (Ψ : SymFock H) :
    Cauchy (Filter.map (fun S : Finset ι ↦ diagSqueezerFinset b S s Ψ) atTop) := by
  have hspan : ∀ Φ ∈ Submodule.span ℂ (expVec '' (Submodule.span ℂ (Set.range b) : Set H)),
      Cauchy (Filter.map (fun S : Finset ι ↦ diagSqueezerFinset b S s Φ) atTop) := fun Φ hΦ ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
    · rintro _ ⟨u, hu, rfl⟩; exact cauchy_diagSqueezerFinset_expVec_of_mem_span b s hs_sum hu
    · simp only [map_zero]; exact tendsto_const_nhds.cauchy_map
    · intro x y _ _ hx hy
      obtain ⟨ax, (hax : Tendsto _ atTop (𝓝 ax))⟩ := CompleteSpace.complete hx
      obtain ⟨ay, (hay : Tendsto _ atTop (𝓝 ay))⟩ := CompleteSpace.complete hy
      exact ((hax.add hay).congr fun S ↦ (map_add (diagSqueezerFinset b S s) x y).symm).cauchy_map
    · intro c x _ hx
      obtain ⟨ax, (hax : Tendsto _ atTop (𝓝 ax))⟩ := CompleteSpace.complete hx
      exact ((hax.const_smul c).congr fun S ↦
        (map_smul (diagSqueezerFinset b S s) c x).symm).cauchy_map
  rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  obtain ⟨Φ, hΦ_mem, hΦ_dist⟩ := Metric.mem_closure_iff.mp
    (dense_span_expVec_span_basis b Ψ) (ε / 3) (by positivity)
  obtain ⟨a, ha⟩ := CompleteSpace.complete (hspan Φ hΦ_mem)
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ha) (ε / 6) (by positivity))
  refine ⟨_, Filter.image_mem_map (Filter.mem_atTop S₀), ?_⟩
  rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
  have h1 : dist (diagSqueezerFinset b S₁ s Ψ) (diagSqueezerFinset b S₁ s Φ) < ε / 3 := by
    rwa [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
  have h2 : dist (diagSqueezerFinset b S₂ s Φ) (diagSqueezerFinset b S₂ s Ψ) < ε / 3 := by
    rwa [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
  have h12 : dist (diagSqueezerFinset b S₁ s Φ) (diagSqueezerFinset b S₂ s Φ) < ε / 3 :=
    (dist_triangle_right _ _ a).trans_lt ((add_lt_add (hS₀ S₁ hS₁) (hS₀ S₂ hS₂)).trans_eq (by ring))
  exact (dist_triangle4 _ (diagSqueezerFinset b S₁ s Φ) (diagSqueezerFinset b S₂ s Φ) _).trans_lt
    (by linarith)

private def diagSqueezerFun (b : HilbertBasis ι ℂ H) (s : ι → ℝ) (Ψ : SymFock H) : SymFock H :=
  Filter.limUnder atTop (fun S : Finset ι ↦ diagSqueezerFinset b S s Ψ)

private lemma tendsto_diagSqueezerFinset_fun (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (Ψ : SymFock H) :
    Tendsto (fun S : Finset ι ↦ diagSqueezerFinset b S s Ψ) atTop (𝓝 (diagSqueezerFun b s Ψ)) :=
  tendsto_nhds_limUnder (CompleteSpace.complete (cauchy_diagSqueezerFinset b s hs_sum Ψ))

private lemma diagSqueezerFun_neg_comp (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (Ψ : SymFock H) :
    diagSqueezerFun b (-s) (diagSqueezerFun b s Ψ) = Ψ := by
  have h2 : Tendsto (fun S : Finset ι ↦ diagSqueezerFinset b S (-s) (diagSqueezerFun b s Ψ))
      atTop (𝓝 Ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_diagSqueezerFinset_fun b s hs_sum Ψ))
    nth_rw 2 [← (diagSqueezerFinset b S s).symm_apply_apply Ψ]
    rw [← diagSqueezerFinset_symm, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
  exact tendsto_nhds_unique (tendsto_diagSqueezerFinset_fun b (-s) (by simpa using hs_sum) _) h2

/-- Infinite-mode diagonal bosonic squeezing unitary on `SymFock H` for any orthonormal Hilbert
basis `b : HilbertBasis ι ℂ H` and square-summable real squeezing profile `s : ι → ℝ`. -/
def diagSqueezer (b : HilbertBasis ι ℂ H) (s : ι → ℝ) (_ : Summable fun i ↦ s i ^ 2) :
    SymFock H ≃ₗᵢ[ℂ] SymFock H where
  toFun := diagSqueezerFun b s
  invFun := diagSqueezerFun b (-s)
  map_add' Ψ₁ Ψ₂ := tendsto_nhds_unique (tendsto_diagSqueezerFinset_fun b s ‹_› (Ψ₁ + Ψ₂))
    (((tendsto_diagSqueezerFinset_fun b s ‹_› Ψ₁).add
      (tendsto_diagSqueezerFinset_fun b s ‹_› Ψ₂)).congr fun S ↦
      (map_add (diagSqueezerFinset b S s) Ψ₁ Ψ₂).symm)
  map_smul' c Ψ := tendsto_nhds_unique (tendsto_diagSqueezerFinset_fun b s ‹_› (c • Ψ))
    (((tendsto_diagSqueezerFinset_fun b s ‹_› Ψ).const_smul c).congr fun S ↦
      (map_smul (diagSqueezerFinset b S s) c Ψ).symm)
  left_inv Ψ := diagSqueezerFun_neg_comp b s ‹_› Ψ
  right_inv Ψ := by
    have h := diagSqueezerFun_neg_comp b (-s) (by simpa using ‹Summable fun i ↦ s i ^ 2›) Ψ
    rwa [neg_neg] at h
  norm_map' Ψ := tendsto_nhds_unique ((tendsto_diagSqueezerFinset_fun b s ‹_› Ψ).norm)
    (by simp only [LinearIsometryEquiv.norm_map]; exact tendsto_const_nhds)

/-- Strong convergence of `diagSqueezerFinset b S s` to `diagSqueezer b s hs_sum`. -/
theorem tendsto_diagSqueezerFinset (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (Ψ : SymFock H) :
    Tendsto (fun S : Finset ι ↦ diagSqueezerFinset b S s Ψ) atTop
      (𝓝 (diagSqueezer b s hs_sum Ψ)) :=
  tendsto_diagSqueezerFinset_fun b s hs_sum Ψ

/-- Inverse law `(diagSqueezer b s hs_sum).symm = diagSqueezer b (-s) _`. -/
@[simp, grind =] theorem diagSqueezer_symm (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) :
    (diagSqueezer b s hs_sum).symm = diagSqueezer b (-s) (by simpa using hs_sum) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma summable_add_one_pow_of_mem_powDomain (k : ℕ) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2) := by
  have h0 : Summable fun n : ℕ ↦ ‖Ψ n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp Ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_numberOpPowDomain_iff k Ψ).mp hΨ).add h0).mul_left ((2 : ℝ) ^ k))
  have hb : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (le_add_of_nonneg_left (by positivity))
    · exact ((pow_le_pow_left₀ (by positivity) (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])
        k).trans_eq (mul_pow 2 (n : ℝ) k)).trans (by gcongr; linarith)
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Ψ n‖)).trans_eq (by ring)

private lemma diagSqueezer_add_one_pow_range_le (k : ℕ) (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ k * ‖diagSqueezer b s hs_sum Ψ n‖ ^ 2 ≤
      (2 : ℝ) ^ (k ^ 2 + 2 * k) * (1 + ∑' i : ι, s i ^ 2) ^ k *
        ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2 := by
  have hlim : Tendsto (fun S : Finset ι ↦
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ k * ‖diagSqueezerFinset b S s Ψ n‖ ^ 2) atTop
      (𝓝 (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ k * ‖diagSqueezer b s hs_sum Ψ n‖ ^ 2)) :=
    tendsto_finset_sum' _ fun n _ ↦ tendsto_const_nhds.mul <|
      (((lp.evalCLM (E := fun k ↦ SymSector H k) ℂ 2 n).continuous.tendsto _).comp
        (tendsto_diagSqueezerFinset b s hs_sum Ψ)).norm.pow 2
  refine le_of_tendsto hlim (Eventually.of_forall fun S ↦ ?_)
  exact ((summable_add_one_pow_of_mem_powDomain k
    (diagSqueezerFinset_mem_numberOpPowDomain k b S s hΨ)).sum_le_tsum (Finset.range N)
    fun _ _ ↦ by positivity).trans (tsum_add_one_pow_mul_norm_sq_diagSqueezerFinset_le k b S s
      (tsum_nonneg fun _ ↦ sq_nonneg _) (hs_sum.sum_le_tsum S fun _ _ ↦ sq_nonneg _) hΨ)

private lemma summable_add_one_pow_diagSqueezer (k : ℕ) (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖diagSqueezer b s hs_sum Ψ n‖ ^ 2 :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    (diagSqueezer_add_one_pow_range_le k b s hs_sum hΨ)

/-- **Uniform polynomial moment bound for infinite-mode diagonal squeezers**. -/
theorem tsum_add_one_pow_mul_norm_sq_diagSqueezer_le (k : ℕ) (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖diagSqueezer b s hs_sum Ψ n‖ ^ 2 ≤
      (2 : ℝ) ^ (k ^ 2 + 2 * k) * (1 + ∑' i : ι, s i ^ 2) ^ k *
        ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2 :=
  (summable_add_one_pow_diagSqueezer k b s hs_sum hΨ).tsum_le_of_sum_range_le
    (diagSqueezer_add_one_pow_range_le k b s hs_sum hΨ)

/-- `diagSqueezer b s hs_sum` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem diagSqueezer_mem_numberOpPowDomain (k : ℕ) (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    diagSqueezer b s hs_sum Ψ ∈ numberOpPowDomain k :=
  (mem_numberOpPowDomain_iff k _).mpr <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k)
      (sq_nonneg _)) (summable_add_one_pow_diagSqueezer k b s hs_sum hΨ)

/-- `(diagSqueezer b s hs_sum).symm` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem diagSqueezer_symm_mem_numberOpPowDomain (k : ℕ) (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    (diagSqueezer b s hs_sum).symm Ψ ∈ numberOpPowDomain k :=
  (diagSqueezer_symm b s hs_sum).symm ▸
    diagSqueezer_mem_numberOpPowDomain k b (-s) (by simpa using hs_sum) hΨ

/-- `diagSqueezer b s hs_sum` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem diagSqueezer_mem_numberOpSqrt_domain (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    diagSqueezer b s hs_sum Ψ ∈ (numberOpSqrt (H := H)).domain :=
  numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ diagSqueezer_mem_numberOpPowDomain 1 b s hs_sum
    (numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ hΨ)

/-- `(diagSqueezer b s hs_sum).symm` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem diagSqueezer_symm_mem_numberOpSqrt_domain (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    (diagSqueezer b s hs_sum).symm Ψ ∈ (numberOpSqrt (H := H)).domain :=
  (diagSqueezer_symm b s hs_sum).symm ▸
    diagSqueezer_mem_numberOpSqrt_domain b (-s) (by simpa using hs_sum) hΨ

/-- `diagSqueezer b s hs_sum` preserves `(numberOp (H := H)).domain`. -/
theorem diagSqueezer_mem_numberOp_domain (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    diagSqueezer b s hs_sum Ψ ∈ (numberOp (H := H)).domain :=
  numberOpPowDomain_two_eq_numberOp (H := H) ▸ diagSqueezer_mem_numberOpPowDomain 2 b s hs_sum
    (numberOpPowDomain_two_eq_numberOp (H := H) ▸ hΨ)

/-- `(diagSqueezer b s hs_sum).symm` preserves `(numberOp (H := H)).domain`. -/
theorem diagSqueezer_symm_mem_numberOp_domain (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    (diagSqueezer b s hs_sum).symm Ψ ∈ (numberOp (H := H)).domain :=
  (diagSqueezer_symm b s hs_sum).symm ▸
    diagSqueezer_mem_numberOp_domain b (-s) (by simpa using hs_sum) hΨ

private def diagSinhConjOp (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (v : H) : H :=
  b.repr.symm (lp.diagonalCLM (p := 2) (diagSeq s (diagSinh_bdd s hs_sum))
    ⟨fun i ↦ ⟪v, b i⟫_ℂ, by
      change Memℓp (fun i ↦ ⟪v, b i⟫_ℂ) 2
      have h := lp.memℓp (b.repr v)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h ⊢
      exact h.congr fun i ↦ by
        simp only [b.repr_apply_apply, ENNReal.toReal_ofNat, Real.rpow_two,
          ← inner_conj_symm v (b i), RCLike.norm_conj]⟩)

private lemma tendsto_coshFinsetOp_apply (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (v : H) :
    Tendsto (fun S : Finset ι ↦ coshFinsetOp b S s v) atTop (𝓝 (diagCoshOp b s hs_sum v)) := by
  let L : H →L[ℂ] H := diagCoshOp b s hs_sum - 1
  have hrep : Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i) atTop (𝓝 v) :=
    (b.hasSum_repr v).congr fun S ↦ Finset.sum_congr rfl fun i _ ↦ by
      change b.repr v i • b i = _; rw [b.repr_apply_apply]
  have hlim : Tendsto (fun S : Finset ι ↦ v + L (∑ i ∈ S, ⟪b i, v⟫_ℂ • b i)) atTop
      (𝓝 (v + L v)) := tendsto_const_nhds.add ((L.continuous.tendsto v).comp hrep)
  rw [show v + L v = diagCoshOp b s hs_sum v by dsimp [L]; simp] at hlim
  refine hlim.congr fun S ↦ ?_
  rw [coshFinsetOp_def, add_apply, one_def, id_apply, sum_apply, map_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, rankOne_apply, map_smul]; dsimp [L]
  rw [sub_apply, one_def, id_apply, diagCoshOp_basis]
  have hsub : ((Real.sqrt (1 + s i ^ 2) : ℝ) : ℂ) • b i - b i =
      ((Real.sqrt (1 + s i ^ 2) - 1 : ℝ) : ℂ) • b i := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  rw [hsub, smul_comm, Complex.coe_smul]

private lemma tendsto_sinhConjFinset (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (v : H) :
    Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, ((s i : ℂ) * ⟪v, b i⟫_ℂ) • b i) atTop
      (𝓝 (diagSinhConjOp b s hs_sum v)) :=
  (b.hasSum_repr (diagSinhConjOp b s hs_sum v)).congr fun S ↦ Finset.sum_congr rfl fun i _ ↦ by
    change b.repr (diagSinhConjOp b s hs_sum v) i • b i = _; dsimp only [diagSinhConjOp]
    rw [b.repr.apply_symm_apply, lp.diagonalCLM_apply]; rfl

private lemma conj_diagSinhOp_eq_diagSinhConjOp (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ i, J (b i) = b i) (v : H) :
    J (diagSinhOp b s hs_sum v) = diagSinhConjOp b s hs_sum v := by
  have hrep : Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i) atTop (𝓝 v) :=
    (b.hasSum_repr v).congr fun S ↦ Finset.sum_congr rfl fun i _ ↦ by
      change b.repr v i • b i = _; rw [b.repr_apply_apply]
  have hJ_congr : Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, ((s i : ℂ) * ⟪v, b i⟫_ℂ) • b i) atTop
      (𝓝 (J (diagSinhOp b s hs_sum v))) :=
    ((J.continuous.tendsto _).comp
      (((diagSinhOp b s hs_sum).continuous.tendsto v).comp hrep)).congr fun S ↦ by
      simp only [Function.comp_apply, map_sum, map_smul, diagSinhOp_basis, smul_smul, map_smulₛₗ,
        map_mul, Complex.conj_ofReal, inner_conj_symm, hJ]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  exact tendsto_nhds_unique hJ_congr (tendsto_sinhConjFinset b s hs_sum v)

private lemma annihilOp_add_vec_local (f₁ f₂ : H) (Ψ : SqDom H) :
    annihilOp (f₁ + f₂) Ψ = annihilOp f₁ Ψ + annihilOp f₂ Ψ :=
  lp.ext <| funext fun n ↦ DFunLike.congr_fun (annihilSector_add_vec n f₁ f₂) (Ψ.1 (n + 1))

private lemma annihilOp_smul_vec_local (c : ℂ) (f : H) (Ψ : SqDom H) :
    annihilOp (c • f) Ψ = starRingEnd ℂ c • annihilOp f Ψ :=
  lp.ext <| funext fun n ↦ DFunLike.congr_fun (annihilSector_smul_vec n c f) (Ψ.1 (n + 1))

private lemma createOp_add_vec_local (f₁ f₂ : H) (Ψ : SqDom H) :
    createOp (f₁ + f₂) Ψ = createOp f₁ Ψ + createOp f₂ Ψ := lp.ext <| funext fun n ↦ by
  cases n <;> simp [createOp_apply_zero, createOp_apply_succ, createSector_add_vec]

private lemma createOp_smul_vec_local (c : ℂ) (f : H) (Ψ : SqDom H) :
    createOp (c • f) Ψ = c • createOp f Ψ := lp.ext <| funext fun n ↦ by
  cases n <;> simp [createOp_apply_zero, createOp_apply_succ, createSector_smul_vec]

private lemma op_sum_smul_local (op : H → SqDom H → SymFock H) (α : ℂ →+* ℂ)
    (hadd : ∀ f₁ f₂ Ψ, op (f₁ + f₂) Ψ = op f₁ Ψ + op f₂ Ψ)
    (hsmul : ∀ (c : ℂ) f Ψ, op (c • f) Ψ = α c • op f Ψ)
    (T : Finset ι) (c : ι → ℂ) (e : ι → H) (Φ : SqDom H) :
    op (∑ i ∈ T, c i • e i) Φ = ∑ i ∈ T, α (c i) • op (e i) Φ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [show op 0 Φ = 0 by rw [← zero_smul ℂ (0 : H), hsmul, map_zero, zero_smul]]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, hsmul, ih]

private lemma tendsto_op_vec (op : H → SqDom H → SymFock H)
    (hsub : ∀ f g Φ, op f Φ - op g Φ = op (f - g) Φ)
    (hbd : ∀ v (Φ : SqDom H), ‖op v Φ‖ ≤ ‖v‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Φ)‖)
    {f : Finset ι → H} {g : H} (hf : Tendsto f atTop (𝓝 g)) (Φ : SqDom H) :
    Tendsto (fun S ↦ op (f S) Φ) atTop (𝓝 (op g Φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ (hsub _ _ _).symm ▸ hbd _ Φ) ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hf).mul_const
    ‖numberOpShiftSqrt (toShiftSqrtDomain Φ)‖

private lemma tendsto_createOp_vec {f : Finset ι → H} {g : H} (hf : Tendsto f atTop (𝓝 g))
    (Φ : SqDom H) : Tendsto (fun S ↦ createOp (f S) Φ) atTop (𝓝 (createOp g Φ)) :=
  tendsto_op_vec (createOp · ·) (fun f g Φ ↦ by
    have h := createOp_add_vec_local (f - g) g Φ; rw [sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm).symm) norm_createOp_le hf Φ

private lemma tendsto_annihilOp_vec {f : Finset ι → H} {g : H} (hf : Tendsto f atTop (𝓝 g))
    (Φ : SqDom H) : Tendsto (fun S ↦ annihilOp (f S) Φ) atTop (𝓝 (annihilOp g Φ)) :=
  tendsto_op_vec (annihilOp · ·) (fun f g Φ ↦ by
    have h := annihilOp_add_vec_local (f - g) g Φ; rw [sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm).symm) norm_annihilOp_le_shiftSqrt hf Φ

private lemma tendsto_diagSqueezerFinset_symm_comp (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) {Y : Finset ι → SymFock H} {Y_inf : SymFock H}
    (hY : Tendsto Y atTop (𝓝 Y_inf)) :
    Tendsto (fun S : Finset ι ↦ (diagSqueezerFinset b S s).symm (Y S)) atTop
      (𝓝 ((diagSqueezer b s hs_sum).symm Y_inf)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hY' : Tendsto (fun S : Finset ι ↦ ‖Y S - Y_inf‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hY
  have hD' : Tendsto (fun S : Finset ι ↦
      ‖diagSqueezerFinset b S (-s) Y_inf - (diagSqueezer b s hs_sum).symm Y_inf‖)
      atTop (𝓝 0) := by
    simpa only [← diagSqueezer_symm b s hs_sum] using
      tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_diagSqueezerFinset b (-s) (by simpa using hs_sum) Y_inf)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_)
    (by simpa only [add_zero] using hY'.add hD')
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((diagSqueezerFinset b S s).symm Y_inf) _).trans_eq
    ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map, diagSqueezerFinset_symm]

private lemma diagSqueezer_op_conj (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (op₁ op₂ : H → SqDom H → SymFock H)
    (hadj : ∀ w (Φ Ψ : SqDom H), ⟪op₁ w Φ, Ψ.1⟫_ℂ = ⟪Φ.1, op₂ w Ψ⟫_ℂ)
    (htend₁ : ∀ {f : Finset ι → H} {g : H}, Tendsto f atTop (𝓝 g) → ∀ Φ : SqDom H,
      Tendsto (fun S ↦ op₁ (f S) Φ) atTop (𝓝 (op₁ g Φ)))
    (htend₂ : ∀ {f : Finset ι → H} {g : H}, Tendsto f atTop (𝓝 g) → ∀ Φ : SqDom H,
      Tendsto (fun S ↦ op₂ (f S) Φ) atTop (𝓝 (op₂ g Φ)))
    (hfin : ∀ (S : Finset ι) (w : H) (Φ : SqDom H),
      diagSqueezerFinset b S s (op₂ w ⟨(diagSqueezerFinset b S s).symm Φ.1,
        diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s Φ.2⟩) =
        op₂ (coshFinsetOp b S s w) Φ + op₁ (∑ i ∈ S, ((s i : ℂ) * ⟪w, b i⟫_ℂ) • b i) Φ)
    (v : H) (Ψ : SqDom H) :
    diagSqueezer b s hs_sum (op₁ v ⟨(diagSqueezer b s hs_sum).symm Ψ.1,
        diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum Ψ.2⟩) =
      op₁ (diagCoshOp b s hs_sum v) Ψ + op₂ (diagSinhConjOp b s hs_sum v) Ψ := by
  let U := diagSqueezer b s hs_sum
  have hs_neg : Summable fun i ↦ (-s) i ^ 2 := by simpa using hs_sum
  have hadj2 (w : H) (Φ Ψ : SqDom H) : ⟪op₂ w Φ, Ψ.1⟫_ℂ = ⟪Φ.1, op₁ w Ψ⟫_ℂ := by
    rw [← inner_conj_symm, ← hadj w Ψ Φ, inner_conj_symm]
  refine eq_of_forall_inner_expVec_right fun u ↦ ?_
  let eu : SqDom H := ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩
  let Φu : SqDom H := ⟨U.symm (expVec u),
    diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum (expVec_mem_numberOpSqrt_domain u)⟩
  let ΦΨ : SqDom H := ⟨U.symm Ψ.1, diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum Ψ.2⟩
  let Y_inf := op₂ (diagCoshOp b s hs_sum v) eu + op₁ (diagSinhConjOp b s hs_sum v) eu
  have hUeu : op₂ v Φu = U.symm Y_inf := by
    refine (eq_of_forall_inner_expVec_right fun g ↦ ?_).symm
    let eg : SqDom H := ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩
    let Y : Finset ι → SymFock H := fun S ↦
      op₂ (coshFinsetOp b S s v) eu + op₁ (∑ i ∈ S, ((s i : ℂ) * ⟪v, b i⟫_ℂ) • b i) eu
    have hY_eq (S : Finset ι) : (diagSqueezerFinset b S s).symm (Y S) =
        op₂ v ⟨(diagSqueezerFinset b S s).symm (expVec u),
          diagSqueezerFinset_symm_mem_numberOpSqrt_domain b S s
            (expVec_mem_numberOpSqrt_domain u)⟩ :=
      (diagSqueezerFinset b S s).injective <| by
        rw [(diagSqueezerFinset b S s).apply_symm_apply, hfin S v eu]
    have hL := (tendsto_diagSqueezerFinset_symm_comp b s hs_sum
      ((htend₂ (tendsto_coshFinsetOp_apply b s hs_sum v) eu).add
        (htend₁ (tendsto_sinhConjFinset b s hs_sum v) eu))).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := expVec g))
    have hR : Tendsto (fun S ↦ ⟪(diagSqueezerFinset b S s).symm (Y S), expVec g⟫_ℂ) atTop
        (𝓝 ⟪U.symm (expVec u), op₁ v eg⟫_ℂ) := by
      have hsub : (fun S ↦ ⟪(diagSqueezerFinset b S s).symm (Y S), expVec g⟫_ℂ) =
          fun S ↦ ⟪(diagSqueezerFinset b S s).symm (expVec u), op₁ v eg⟫_ℂ := funext fun S ↦ by
        rw [hY_eq S]; exact hadj2 v _ eg
      rw [hsub]
      simpa only [← diagSqueezerFinset_symm, ← diagSqueezer_symm b s hs_sum] using
        (tendsto_diagSqueezerFinset b (-s) hs_neg (expVec u)).inner (𝕜 := ℂ)
          (tendsto_const_nhds (x := op₁ v eg))
    rw [tendsto_nhds_unique hL hR, hadj2 v Φu eg]
  calc ⟪U (op₁ v ΦΨ), expVec u⟫_ℂ = ⟪op₁ v ΦΨ, U.symm (expVec u)⟫_ℂ := by
        rw [← U.inner_map_map _ (U.symm (expVec u)), U.apply_symm_apply]
    _ = ⟪ΦΨ.1, U.symm Y_inf⟫_ℂ := (hadj v ΦΨ Φu).trans (congrArg (⟪ΦΨ.1, ·⟫_ℂ) hUeu)
    _ = ⟪Ψ.1, Y_inf⟫_ℂ := U.symm.inner_map_map Ψ.1 Y_inf
    _ = ⟪op₁ (diagCoshOp b s hs_sum v) Ψ + op₂ (diagSinhConjOp b s hs_sum v) Ψ, expVec u⟫_ℂ := by
        dsimp only [Y_inf]; rw [inner_add_right, inner_add_left, ← hadj _ Ψ eu, ← hadj2 _ Ψ eu]

/-- **Bogoliubov conjugation of `annihilOp v`** under `diagSqueezer b s hs_sum`. -/
theorem diagSqueezer_annihilOp_of_isConjugation (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ i, J (b i) = b i) (v : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezer b s hs_sum (annihilOp v ⟨(diagSqueezer b s hs_sum).symm Ψ.1,
        diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum Ψ.2⟩) =
      annihilOp (diagCoshOp b s hs_sum v) Ψ + createOp (J (diagSinhOp b s hs_sum v)) Ψ := by
  rw [conj_diagSinhOp_eq_diagSinhConjOp b s hs_sum J hJ v]
  exact diagSqueezer_op_conj b s hs_sum (annihilOp · ·) (createOp · ·)
    inner_annihilOp_eq_inner_createOp tendsto_annihilOp_vec tendsto_createOp_vec
    (fun S w Φ ↦ (diagSqueezerFinset_createOp_eq b S s w Φ).trans <| congrArg (_ + ·) <| by
      rw [op_sum_smul_local (annihilOp · ·) (starRingEnd ℂ) annihilOp_add_vec_local
        annihilOp_smul_vec_local]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, Complex.conj_ofReal, inner_conj_symm])
    v Ψ

/-- **Bogoliubov conjugation of `createOp v`** under `diagSqueezer b s hs_sum`. -/
theorem diagSqueezer_createOp_of_isConjugation (b : HilbertBasis ι ℂ H) (s : ι → ℝ)
    (hs_sum : Summable fun i ↦ s i ^ 2) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : ∀ i, J (b i) = b i) (v : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    diagSqueezer b s hs_sum (createOp v ⟨(diagSqueezer b s hs_sum).symm Ψ.1,
        diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum Ψ.2⟩) =
      createOp (diagCoshOp b s hs_sum v) Ψ + annihilOp (J (diagSinhOp b s hs_sum v)) Ψ := by
  rw [conj_diagSinhOp_eq_diagSinhConjOp b s hs_sum J hJ v]
  exact diagSqueezer_op_conj b s hs_sum (createOp · ·) (annihilOp · ·)
    (fun w Φ Ψ ↦ by
      rw [← inner_conj_symm, ← inner_annihilOp_eq_inner_createOp w Ψ Φ, inner_conj_symm])
    tendsto_createOp_vec tendsto_annihilOp_vec
    (fun S w Φ ↦ (diagSqueezerFinset_annihilOp_eq b S s w Φ).trans <| congrArg (_ + ·) <| by
      rw [op_sum_smul_local (createOp · ·) (RingHom.id ℂ) createOp_add_vec_local
        createOp_smul_vec_local]; rfl) v Ψ

end DiagSqueezer

/-! ### 2. General Bogoliubov Unitaries, Weyl Action, and Uniqueness -/

section BogoliubovUnitary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private structure BMDecomp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) : Type (u + 1) where
  ι : Type u
  b : HilbertBasis ι ℂ H
  hb : ∀ i, J (b i) = b i
  s : ι → ℝ
  hs_nn : ∀ i, 0 ≤ s i
  hs_sum : Summable fun i ↦ s i ^ 2
  W₁ : H ≃ₗᵢ[ℂ] H
  W₂ : H ≃ₗᵢ[ℂ] H
  eq : B = (BogoliubovMap.ofUnitary J hJ W₁).comp
    ((BogoliubovMap.ofDiag J hJ b hb s hs_nn hs_sum).comp (BogoliubovMap.ofUnitary J hJ W₂))

private def bmDecomp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J} (B : BogoliubovMap J hJ) :
    BMDecomp B :=
  Classical.choice <| by
    obtain ⟨ι, b, hb, s, hs_nn, hs_sum, W₁, W₂, hB⟩ := B.exists_blochMessiah_decomp
    exact ⟨⟨ι, b, hb, s, hs_nn, hs_sum, W₁, W₂, hB⟩⟩

/-- **Shale–Stinespring Bogoliubov unitary**: for any bosonic Bogoliubov generator matrix
`B : BogoliubovMap J hJ`, constructs a Fock-space unitary via Bloch–Messiah factorization. -/
def bogoliubovUnitary {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J} (B : BogoliubovMap J hJ) :
    SymFock H ≃ₗᵢ[ℂ] SymFock H :=
  let d := bmDecomp B
  ((symFockCongr d.W₂).trans (diagSqueezer d.b d.s d.hs_sum)).trans (symFockCongr d.W₁)

private lemma bogoliubovUnitary_eq {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (Ψ : SymFock H) :
    bogoliubovUnitary B Ψ = symFockCongr (bmDecomp B).W₁
      (diagSqueezer (bmDecomp B).b (bmDecomp B).s (bmDecomp B).hs_sum
        (symFockCongr (bmDecomp B).W₂ Ψ)) := rfl

private lemma bogoliubovUnitary_symm_eq {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (Ψ : SymFock H) :
    (bogoliubovUnitary B).symm Ψ = (symFockCongr (bmDecomp B).W₂).symm
      ((diagSqueezer (bmDecomp B).b (bmDecomp B).s (bmDecomp B).hs_sum).symm
        ((symFockCongr (bmDecomp B).W₁).symm Ψ)) :=
  (bogoliubovUnitary B).injective <| by
    rw [(bogoliubovUnitary B).apply_symm_apply, bogoliubovUnitary_eq,
      (symFockCongr (bmDecomp B).W₂).apply_symm_apply,
      (diagSqueezer _ _ _).apply_symm_apply, (symFockCongr (bmDecomp B).W₁).apply_symm_apply]

/-- `bogoliubovUnitary B` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem bogoliubovUnitary_mem_numberOpPowDomain (k : ℕ) {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : bogoliubovUnitary B Ψ ∈ numberOpPowDomain k := by
  rw [bogoliubovUnitary_eq, symFockCongr_mem_numberOpPowDomain]
  exact diagSqueezer_mem_numberOpPowDomain k _ _ _ ((symFockCongr_mem_numberOpPowDomain k _).mpr hΨ)

/-- `(bogoliubovUnitary B).symm` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem bogoliubovUnitary_symm_mem_numberOpPowDomain (k : ℕ) {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : (bogoliubovUnitary B).symm Ψ ∈ numberOpPowDomain k := by
  rw [bogoliubovUnitary_symm_eq, symFockCongr_symm, symFockCongr_mem_numberOpPowDomain]
  refine diagSqueezer_symm_mem_numberOpPowDomain k _ _ _ ?_
  rw [symFockCongr_symm, symFockCongr_mem_numberOpPowDomain]; exact hΨ

/-- `bogoliubovUnitary B` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem bogoliubovUnitary_mem_numberOpSqrt_domain {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    bogoliubovUnitary B Ψ ∈ (numberOpSqrt (H := H)).domain :=
  numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ bogoliubovUnitary_mem_numberOpPowDomain 1 B
    (numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ hΨ)

/-- `(bogoliubovUnitary B).symm` preserves `(numberOpSqrt (H := H)).domain`. -/
theorem bogoliubovUnitary_symm_mem_numberOpSqrt_domain {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    (bogoliubovUnitary B).symm Ψ ∈ (numberOpSqrt (H := H)).domain :=
  numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ bogoliubovUnitary_symm_mem_numberOpPowDomain 1 B
    (numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ hΨ)

/-- `bogoliubovUnitary B` preserves `(numberOp (H := H)).domain`. -/
theorem bogoliubovUnitary_mem_numberOp_domain {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    bogoliubovUnitary B Ψ ∈ (numberOp (H := H)).domain :=
  numberOpPowDomain_two_eq_numberOp (H := H) ▸ bogoliubovUnitary_mem_numberOpPowDomain 2 B
    (numberOpPowDomain_two_eq_numberOp (H := H) ▸ hΨ)

/-- `(bogoliubovUnitary B).symm` preserves `(numberOp (H := H)).domain`. -/
theorem bogoliubovUnitary_symm_mem_numberOp_domain {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    (bogoliubovUnitary B).symm Ψ ∈ (numberOp (H := H)).domain :=
  numberOpPowDomain_two_eq_numberOp (H := H) ▸ bogoliubovUnitary_symm_mem_numberOpPowDomain 2 B
    (numberOpPowDomain_two_eq_numberOp (H := H) ▸ hΨ)

omit [CompleteSpace H] in
private lemma symFockCongr_symm_mem_sqrt (W : H ≃ₗᵢ[ℂ] H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    (symFockCongr W).symm Ψ ∈ (numberOpSqrt (H := H)).domain := by
  rw [symFockCongr_symm, symFockCongr_mem_numberOpSqrt_domain]; exact hΨ

omit [CompleteSpace H] in
private lemma genCreateOp_eq_genAnnihilOp_swapConj_dom {J : H ≃ₗᵢ⋆[ℂ] H}
    (hJ : IsConjugation J) (F : WithLp 2 (H × H)) (Ψ : SqDom H) :
    genCreateOp J F Ψ = genAnnihilOp J (swapConj J F) Ψ :=
  pmap_congr_op (genCreateOp J F) (genAnnihilOp J (swapConj J F))
    (by rw [genAnnihilOp_eq_genCreateOp_swapConj hJ, (isConjugation_swapConj hJ).apply_apply])
    Ψ.2 Ψ.2 rfl

omit [CompleteSpace H] in
private lemma genAnnihilOp_toLp_zero (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) (Ψ : SqDom H) :
    genAnnihilOp J (WithLp.toLp 2 (f, (0 : H))) Ψ = annihilOp f Ψ := by
  have hc0 : createOp (J 0) Ψ = 0 := by
    rw [map_zero, ← zero_smul ℂ (0 : H), createOp_smul_vec_local, zero_smul]
  rw [genAnnihilOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, hc0, add_zero]

omit [CompleteSpace H] in
private lemma genCreateOp_toLp_zero (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) (Ψ : SqDom H) :
    genCreateOp J (WithLp.toLp 2 (f, (0 : H))) Ψ = createOp f Ψ := by
  have ha0 : annihilOp (J 0) Ψ = 0 := by
    rw [map_zero, ← zero_smul ℂ (0 : H), annihilOp_smul_vec_local, map_zero, zero_smul]
  rw [genCreateOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, ha0, add_zero]

private lemma symFockCongr_genAnnihilOp {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (W : H ≃ₗᵢ[ℂ] H) (F : WithLp 2 (H × H)) (Ψ : SqDom H) :
    symFockCongr W (genAnnihilOp J F ⟨(symFockCongr W).symm Ψ.1,
        symFockCongr_symm_mem_sqrt W Ψ.2⟩) =
      genAnnihilOp J ((BogoliubovMap.ofUnitary J hJ W).toBlockOp F) Ψ := by
  let Ψw : SqDom H := ⟨(symFockCongr W).symm Ψ.1, symFockCongr_symm_mem_sqrt W Ψ.2⟩
  have heq : genAnnihilOp J F Ψw = annihilOp F.fst Ψw + createOp (J F.snd) Ψw :=
    genAnnihilOp_apply J F Ψw
  have hWΨ : symFockCongr W Ψw.1 = Ψ.1 := (symFockCongr W).apply_symm_apply Ψ.1
  have h1 : symFockCongr W (annihilOp F.fst Ψw) = annihilOp (W F.fst) Ψ :=
    (symFockCongr_annihilOp W F.fst Ψw).trans <|
      pmap_congr_val (annihilOp (W F.fst))
        ((symFockCongr_mem_numberOpSqrt_domain W).mpr Ψw.2) Ψ.2 hWΨ
  have h2 : symFockCongr W (createOp (J F.snd) Ψw) =
      createOp (J (conjOp J (W : H →L[ℂ] H) F.snd)) Ψ := by
    rw [symFockCongr_createOp W (J F.snd) Ψw, conjOp_apply, hJ.apply_apply]
    exact pmap_congr_val (createOp (W (J F.snd)))
      ((symFockCongr_mem_numberOpSqrt_domain W).mpr Ψw.2) Ψ.2 hWΨ
  rw [show genAnnihilOp J F ⟨(symFockCongr W).symm Ψ.1, symFockCongr_symm_mem_sqrt W Ψ.2⟩ =
    genAnnihilOp J F Ψw from rfl, heq, map_add, h1, h2, genAnnihilOp_apply]
  exact congrArg₂ HAdd.hAdd
    (pmap_congr_op _ _ (congrArg annihilOp (by simp [BogoliubovMap.toBlockOp_apply])) _ _ rfl)
    (pmap_congr_op _ _ (congrArg (fun v ↦ createOp (J v))
      (by simp [BogoliubovMap.toBlockOp_apply])) _ _ rfl)

private lemma diagSqueezer_ofDiag_genAnnihilOp {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    {ι : Type u} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i) (s : ι → ℝ)
    (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2) (F : WithLp 2 (H × H))
    (Ψ : SqDom H) :
    diagSqueezer b s hs_sum (genAnnihilOp J F ⟨(diagSqueezer b s hs_sum).symm Ψ.1,
        diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum Ψ.2⟩) =
      genAnnihilOp J ((BogoliubovMap.ofDiag J hJ b hb s hs_nn hs_sum).toBlockOp F) Ψ := by
  let D := BogoliubovMap.ofDiag J hJ b hb s hs_nn hs_sum
  have ha := diagSqueezer_annihilOp_of_isConjugation b s hs_sum J hb F.fst Ψ
  have hc := diagSqueezer_createOp_of_isConjugation b s hs_sum J hb (J F.snd) Ψ
  rw [diagCoshOp_eq_ofDiag_U (hJ := hJ) b hb s hs_nn hs_sum,
    diagSinhOp_eq_ofDiag_V (hJ := hJ) b hb s hs_nn hs_sum] at ha hc
  let Φ : (numberOpSqrt (H := H)).domain :=
    ⟨(diagSqueezer b s hs_sum).symm Ψ.1, diagSqueezer_symm_mem_numberOpSqrt_domain b s hs_sum Ψ.2⟩
  calc diagSqueezer b s hs_sum (genAnnihilOp J F Φ)
      = diagSqueezer b s hs_sum (annihilOp F.fst Φ + createOp (J F.snd) Φ) :=
        congrArg (diagSqueezer b s hs_sum) (genAnnihilOp_apply J F Φ)
    _ = (annihilOp (D.U F.fst) Ψ + createOp (J (D.V F.fst)) Ψ) +
          (createOp (D.U (J F.snd)) Ψ + annihilOp (J (D.V (J F.snd))) Ψ) := by
        rw [map_add]; exact congrArg₂ HAdd.hAdd ha hc
    _ = (annihilOp (D.U F.fst) Ψ + annihilOp (J (D.V (J F.snd))) Ψ) +
          (createOp (J (D.V F.fst)) Ψ + createOp (D.U (J F.snd)) Ψ) := by abel
    _ = annihilOp (D.U F.fst + J (D.V (J F.snd))) Ψ +
          createOp (J (D.V F.fst) + D.U (J F.snd)) Ψ := by
        rw [← annihilOp_add_vec_local, ← createOp_add_vec_local]
    _ = genAnnihilOp J (D.toBlockOp F) Ψ := by
        rw [genAnnihilOp_apply]
        exact congrArg₂ HAdd.hAdd
          (pmap_congr_op _ _ (congrArg annihilOp (by
            simp only [D, BogoliubovMap.toBlockOp_apply, conjOp_apply, WithLp.toLp_fst])) _ _ rfl)
          (pmap_congr_op _ _ (congrArg createOp (by
            simp only [D, BogoliubovMap.toBlockOp_apply, conjOp_apply, WithLp.toLp_snd, map_add,
              hJ.apply_apply, add_comm])) _ _ rfl)

/-- **Bogoliubov conjugation of `genAnnihilOp`** under `bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_genAnnihilOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    bogoliubovUnitary B (genAnnihilOp J F ⟨(bogoliubovUnitary B).symm Ψ.1,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2⟩) =
      genAnnihilOp J (B.toBlockOp F) Ψ := by
  let d := bmDecomp B
  let F₂ := (BogoliubovMap.ofUnitary J hJ d.W₂).toBlockOp F
  let F₁ := (BogoliubovMap.ofDiag J hJ d.b d.hb d.s d.hs_nn d.hs_sum).toBlockOp F₂
  let Ψ₁ : SqDom H := ⟨(symFockCongr d.W₁).symm Ψ.1, symFockCongr_symm_mem_sqrt d.W₁ Ψ.2⟩
  let ΨD : SqDom H := ⟨(diagSqueezer d.b d.s d.hs_sum).symm Ψ₁.1,
    diagSqueezer_symm_mem_numberOpSqrt_domain _ _ _ Ψ₁.2⟩
  have h0 : genAnnihilOp J F ⟨(bogoliubovUnitary B).symm Ψ.1,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2⟩ =
      genAnnihilOp J F ⟨(symFockCongr d.W₂).symm ΨD.1, symFockCongr_symm_mem_sqrt d.W₂ ΨD.2⟩ :=
    pmap_congr_val (genAnnihilOp J F)
      (bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2)
      (symFockCongr_symm_mem_sqrt d.W₂ ΨD.2) (bogoliubovUnitary_symm_eq B Ψ.1)
  have hD := congrArg (symFockCongr d.W₁)
    (diagSqueezer_ofDiag_genAnnihilOp hJ d.b d.hb d.s d.hs_nn d.hs_sum F₂ Ψ₁)
  have hF_eq : (BogoliubovMap.ofUnitary J hJ d.W₁).toBlockOp F₁ = B.toBlockOp F := by
    dsimp only [F₁, F₂]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← BogoliubovMap.toBlockOp_comp, ← BogoliubovMap.toBlockOp_comp,
      BogoliubovMap.comp_assoc, ← d.eq]
  rw [bogoliubovUnitary_eq, h0, symFockCongr_genAnnihilOp hJ d.W₂ F ΨD]
  exact hD.trans ((symFockCongr_genAnnihilOp hJ d.W₁ F₁ Ψ).trans
    (pmap_congr_op _ _ (congrArg (genAnnihilOp J) hF_eq) Ψ.2 Ψ.2 rfl))

omit [CompleteSpace H] in
private lemma genCreateOp_conj_of_genAnnihilOp {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (U : SymFock H ≃ₗᵢ[ℂ] SymFock H) (M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    (hM : ∀ G, swapConj J (M G) = M (swapConj J G))
    {hU_symm : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U.symm Ψ ∈ (numberOpSqrt (H := H)).domain}
    (hconj : ∀ (G : WithLp 2 (H × H)) (Ψ : SqDom H),
      U (genAnnihilOp J G ⟨U.symm Ψ.1, hU_symm Ψ.2⟩) = genAnnihilOp J (M G) Ψ)
    (F : WithLp 2 (H × H)) (Ψ : SqDom H) :
    U (genCreateOp J F ⟨U.symm Ψ.1, hU_symm Ψ.2⟩) = genCreateOp J (M F) Ψ := by
  let Φ : SqDom H := ⟨U.symm Ψ.1, hU_symm Ψ.2⟩
  have h2 : genAnnihilOp J (M (swapConj J F)) Ψ = genCreateOp J (M F) Ψ := by
    rw [← hM F]; exact (genCreateOp_eq_genAnnihilOp_swapConj_dom hJ (M F) Ψ).symm
  exact (congrArg U (genCreateOp_eq_genAnnihilOp_swapConj_dom hJ F Φ)).trans
    ((hconj (swapConj J F) Ψ).trans h2)

private lemma genAnnihilOp_symm_conj_of {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (U : SymFock H ≃ₗᵢ[ℂ] SymFock H)
    (hU : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U Ψ ∈ (numberOpSqrt (H := H)).domain)
    (hUs : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U.symm Ψ ∈ (numberOpSqrt (H := H)).domain)
    (hconj : ∀ (G : WithLp 2 (H × H)) (Ψ : SqDom H),
      U (genAnnihilOp J G ⟨U.symm Ψ.1, hUs Ψ.2⟩) = genAnnihilOp J (B.toBlockOp G) Ψ)
    (F : WithLp 2 (H × H)) (Ψ : SqDom H) :
    U.symm (genAnnihilOp J F ⟨U Ψ.1, hU Ψ.2⟩) = genAnnihilOp J (B.inv.toBlockOp F) Ψ := by
  apply U.injective
  let Φ : SqDom H := ⟨U Ψ.1, hU Ψ.2⟩
  have h1 := congrArg U (pmap_congr_val (genAnnihilOp J (B.inv.toBlockOp F)) Ψ.2 (hUs Φ.2)
    (U.symm_apply_apply Ψ.1).symm)
  have hB : B.toBlockOp (B.inv.toBlockOp F) = F := by
    rw [← ContinuousLinearMap.comp_apply, ← BogoliubovMap.toBlockOp_comp, B.comp_inv,
      BogoliubovMap.toBlockOp_one, one_def, id_apply]
  rw [U.apply_symm_apply]
  exact (pmap_congr_op _ _ (congrArg (genAnnihilOp J) hB.symm) Φ.2 Φ.2 rfl).trans
    ((hconj (B.inv.toBlockOp F) Φ).symm.trans h1.symm)

/-- **Bogoliubov conjugation of `genCreateOp`** under `bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_genCreateOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    bogoliubovUnitary B (genCreateOp J F ⟨(bogoliubovUnitary B).symm Ψ.1,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2⟩) =
      genCreateOp J (B.toBlockOp F) Ψ :=
  genCreateOp_conj_of_genAnnihilOp hJ (bogoliubovUnitary B) B.toBlockOp (swapConj_toBlockOp B)
    (bogoliubovUnitary_genAnnihilOp B) F Ψ

/-- **Inverse Bogoliubov conjugation of `genAnnihilOp`** under `(bogoliubovUnitary B).symm`. -/
theorem bogoliubovUnitary_symm_genAnnihilOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    (bogoliubovUnitary B).symm (genAnnihilOp J F ⟨bogoliubovUnitary B Ψ.1,
        bogoliubovUnitary_mem_numberOpSqrt_domain B Ψ.2⟩) =
      genAnnihilOp J (B.inv.toBlockOp F) Ψ :=
  genAnnihilOp_symm_conj_of B (bogoliubovUnitary B) (bogoliubovUnitary_mem_numberOpSqrt_domain B)
    (bogoliubovUnitary_symm_mem_numberOpSqrt_domain B) (bogoliubovUnitary_genAnnihilOp B) F Ψ

/-- **Inverse Bogoliubov conjugation of `genCreateOp`** under `(bogoliubovUnitary B).symm`. -/
theorem bogoliubovUnitary_symm_genCreateOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    (bogoliubovUnitary B).symm (genCreateOp J F ⟨bogoliubovUnitary B Ψ.1,
        bogoliubovUnitary_mem_numberOpSqrt_domain B Ψ.2⟩) =
      genCreateOp J (B.inv.toBlockOp F) Ψ :=
  genCreateOp_conj_of_genAnnihilOp hJ (bogoliubovUnitary B).symm B.inv.toBlockOp
    (swapConj_toBlockOp B.inv) (hU_symm := bogoliubovUnitary_mem_numberOpSqrt_domain B)
    (bogoliubovUnitary_symm_genAnnihilOp B) F Ψ

private lemma annihilOp_conj_of_gen {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (U : SymFock H ≃ₗᵢ[ℂ] SymFock H)
    {hU_symm : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U.symm Ψ ∈ (numberOpSqrt (H := H)).domain}
    (hconj : ∀ (G : WithLp 2 (H × H)) (Ψ : SqDom H),
      U (genAnnihilOp J G ⟨U.symm Ψ.1, hU_symm Ψ.2⟩) = genAnnihilOp J (B.toBlockOp G) Ψ)
    (f : H) (Ψ : SqDom H) :
    U (annihilOp f ⟨U.symm Ψ.1, hU_symm Ψ.2⟩) =
      annihilOp (B.U f) Ψ + createOp (J (B.V f)) Ψ := by
  have h2 := (congrArg U (genAnnihilOp_toLp_zero J f _).symm).trans
    (hconj (WithLp.toLp 2 (f, (0 : H))) Ψ)
  rw [genAnnihilOp_apply] at h2
  exact h2.trans (congrArg₂ HAdd.hAdd
    (pmap_congr_op _ _ (congrArg annihilOp (by simp [BogoliubovMap.toBlockOp_apply])) _ _ rfl)
    (pmap_congr_op _ _ (congrArg (fun v ↦ createOp (J v))
      (by simp [BogoliubovMap.toBlockOp_apply])) _ _ rfl))

private lemma createOp_conj_of_gen {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (U : SymFock H ≃ₗᵢ[ℂ] SymFock H)
    {hU_symm : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U.symm Ψ ∈ (numberOpSqrt (H := H)).domain}
    (hconj : ∀ (G : WithLp 2 (H × H)) (Ψ : SqDom H),
      U (genCreateOp J G ⟨U.symm Ψ.1, hU_symm Ψ.2⟩) = genCreateOp J (B.toBlockOp G) Ψ)
    (f : H) (Ψ : SqDom H) :
    U (createOp f ⟨U.symm Ψ.1, hU_symm Ψ.2⟩) =
      createOp (B.U f) Ψ + annihilOp (J (B.V f)) Ψ := by
  have h2 := (congrArg U (genCreateOp_toLp_zero J f _).symm).trans
    (hconj (WithLp.toLp 2 (f, (0 : H))) Ψ)
  rw [genCreateOp_apply] at h2
  exact h2.trans (congrArg₂ HAdd.hAdd
    (pmap_congr_op _ _ (congrArg createOp (by simp [BogoliubovMap.toBlockOp_apply])) _ _ rfl)
    (pmap_congr_op _ _ (congrArg (fun v ↦ annihilOp (J v))
      (by simp [BogoliubovMap.toBlockOp_apply])) _ _ rfl))

/-- **Bogoliubov conjugation of `annihilOp f`** under `bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_annihilOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    bogoliubovUnitary B (annihilOp f ⟨(bogoliubovUnitary B).symm Ψ.1,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2⟩) =
      annihilOp (B.U f) Ψ + createOp (J (B.V f)) Ψ :=
  annihilOp_conj_of_gen B (bogoliubovUnitary B) (bogoliubovUnitary_genAnnihilOp B) f Ψ

/-- **Bogoliubov conjugation of `createOp f`** under `bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_createOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    bogoliubovUnitary B (createOp f ⟨(bogoliubovUnitary B).symm Ψ.1,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2⟩) =
      createOp (B.U f) Ψ + annihilOp (J (B.V f)) Ψ :=
  createOp_conj_of_gen B (bogoliubovUnitary B) (bogoliubovUnitary_genCreateOp B) f Ψ

/-- Classical `ℝ`-linear symplectic transformation on `H` induced by `B : BogoliubovMap J hJ`,
sending `f ↦ B.U f - J (B.V f)` with inverse `g ↦ (B.U†) g + (B.V†) (J g)`. -/
def bogoliubovSymplectomorphism {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) : H ≃L[ℝ] H where
  toFun f := B.U f - J (B.V f)
  invFun g := (B.U†) g + (B.V†) (J g)
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' r f := by
    change B.U ((r : ℂ) • f) - J (B.V ((r : ℂ) • f)) = (r : ℂ) • (B.U f - J (B.V f))
    rw [map_smul, map_smul, map_smulₛₗ, Complex.conj_ofReal, smul_sub]
  left_inv f := by
    dsimp only
    have hu : (B.U†) (B.U f) - (B.V†) (B.V f) = f := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def] using
        congrArg (fun T : H →L[ℂ] H ↦ T f) B.adjoint_U_comp_U_sub
    simp only [map_sub, hJ.apply_apply, B.adjoint_U_comp_J_V_apply]
    rw [sub_add_sub_cancel, hu]
  right_inv g := by
    dsimp only
    have hu : B.U ((B.U†) g) - J (B.V ((B.V†) (J g))) = g := by
      simpa [ContinuousLinearMap.comp_apply, conjOp_apply, ContinuousLinearMap.one_def] using
        congrArg (fun T : H →L[ℂ] H ↦ T g) B.U_comp_adjoint_U_sub
    simp only [map_add, B.V_comp_adjoint_U_apply, hJ.apply_apply]
    rw [sub_add_eq_sub_sub, add_sub_cancel_right, hu]
  continuous_toFun := B.U.continuous.sub (J.continuous.comp B.V.continuous)
  continuous_invFun := (B.U†).continuous.add ((B.V†).continuous.comp J.continuous)

@[simp] theorem bogoliubovSymplectomorphism_apply {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f : H) :
    bogoliubovSymplectomorphism B f = B.U f - J (B.V f) := by rfl

@[simp] theorem bogoliubovSymplectomorphism_symm_apply {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (g : H) :
    (bogoliubovSymplectomorphism B).symm g = (B.U†) g + (B.V†) (J g) := by rfl

/-- `bogoliubovSymplectomorphism B` preserves the canonical symplectic form `Im ⟪·, ·⟫_ℂ`. -/
theorem im_inner_bogoliubovSymplectomorphism {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f g : H) :
    (⟪bogoliubovSymplectomorphism B f, bogoliubovSymplectomorphism B g⟫_ℂ).im = (⟪f, g⟫_ℂ).im := by
  rw [bogoliubovSymplectomorphism_apply, bogoliubovSymplectomorphism_apply,
    inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : ⟪B.U f, B.U g⟫_ℂ = ⟪f, g⟫_ℂ + ⟪B.V f, B.V g⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      show (B.U†) (B.U g) = (B.U† ∘L B.U) g from rfl, B.adjoint_U_comp_U_eq]
    change ⟪f, g + (B.V†) (B.V g)⟫_ℂ = _
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪J (B.V f), J (B.V g)⟫_ℂ = starRingEnd ℂ ⟪B.V f, B.V g⟫_ℂ := by
    rw [inner_conjLinearIsometryEquiv, inner_conj_symm]
  have h3 : ⟪B.U f, J (B.V g)⟫_ℂ = starRingEnd ℂ ⟪J (B.V f), B.U g⟫_ℂ := by
    calc ⟪B.U f, J (B.V g)⟫_ℂ = ⟪f, (B.U†) (J (B.V g))⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right B.U f _).symm
      _ = ⟪B.V f, J (B.U g)⟫_ℂ := by
          rw [B.adjoint_U_comp_J_V_apply, ContinuousLinearMap.adjoint_inner_right]
      _ = starRingEnd ℂ ⟪J (B.V f), B.U g⟫_ℂ := by
          rw [← inner_conj_symm (B.V f), hJ.inner_left (B.U g) (B.V f)]
  rw [h1, h2, h3]; simp only [Complex.add_im, Complex.sub_im, Complex.conj_im]; ring

omit [CompleteSpace H] in
private lemma antiFieldOp_conj_of_ops (U : SymFock H ≃ₗᵢ[ℂ] SymFock H) (f u v : H)
    (Φ Ψ : SqDom H)
    (ha : U (annihilOp f Φ) = annihilOp u Ψ + createOp v Ψ)
    (hc : U (createOp f Φ) = createOp u Ψ + annihilOp v Ψ) :
    U (antiFieldOp f Φ) = antiFieldOp (u - v) Ψ := by
  have hcr : createOp u Ψ = createOp (u - v) Ψ + createOp v Ψ := by
    have h := createOp_add_vec_local (u - v) v Ψ; rwa [sub_add_cancel] at h
  have han : annihilOp u Ψ = annihilOp (u - v) Ψ + annihilOp v Ψ := by
    have h := annihilOp_add_vec_local (u - v) v Ψ; rwa [sub_add_cancel] at h
  rw [antiFieldOp_apply, map_sub, hc, ha, antiFieldOp_apply, hcr, han]; abel

/-- **Bogoliubov conjugation of `antiFieldOp f`** under `bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_antiFieldOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    bogoliubovUnitary B (antiFieldOp f ⟨(bogoliubovUnitary B).symm Ψ.1,
        bogoliubovUnitary_symm_mem_numberOpSqrt_domain B Ψ.2⟩) =
      antiFieldOp (bogoliubovSymplectomorphism B f) Ψ :=
  antiFieldOp_conj_of_ops (bogoliubovUnitary B) f (B.U f) (J (B.V f)) _ Ψ
    (bogoliubovUnitary_annihilOp B f Ψ) (bogoliubovUnitary_createOp B f Ψ)

omit [CompleteSpace H] in
private lemma weylOp_conj_of_antiFieldOp (U : SymFock H ≃ₗᵢ[ℂ] SymFock H) (f v : H)
    (hU_dom : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U Ψ ∈ (numberOpSqrt (H := H)).domain)
    (hU_symm_dom : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
      U.symm Ψ ∈ (numberOpSqrt (H := H)).domain)
    (hanti : ∀ Ψ : SqDom H, U (antiFieldOp f ⟨U.symm Ψ.1, hU_symm_dom Ψ.2⟩) = antiFieldOp v Ψ)
    (Ψ : SymFock H) :
    U (weylOp f (U.symm Ψ)) = weylOp v Ψ := by
  have him (r : ℝ) (w : H) : (⟪(r : ℂ) • w, w⟫_ℂ).im = 0 := by
    have h : ⟪(r : ℂ) • w, w⟫_ℂ = ((r * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h, Complex.ofReal_im]
  have hcol (r : ℝ) (w : H) (Φ : SqDom H) :
      weylOp ((r : ℂ) • w) (antiFieldOp w Φ) =
        antiFieldOp w ⟨weylOp ((r : ℂ) • w) Φ.1, weylOp_mem_numberOpSqrt_domain _ Φ.2⟩ := by
    have h := weylOp_symm_antiFieldOp_weylOp ((r : ℂ) • w) w Φ
    rw [him r w, mul_zero, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at h
    exact (congrArg (weylOp ((r : ℂ) • w)) h).symm.trans
      ((weylOp ((r : ℂ) • w)).apply_symm_apply _)
  have hpair (g h : H) :
      ⟪U (weylOp f (U.symm (expVec h))), expVec g⟫_ℂ = ⟪weylOp v (expVec h), expVec g⟫_ℂ := by
    let Φ : SqDom H := ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩
    let Ψh : SqDom H := ⟨U.symm (expVec h), hU_symm_dom (expVec_mem_numberOpSqrt_domain h)⟩
    let γ₂ : ℝ → SymFock H := fun s ↦ U (weylOp ((s : ℂ) • f) Ψh.1)
    let γ₁ : ℝ → SymFock H := fun s ↦ weylOp (((s - 1 : ℝ) : ℂ) • v) Φ.1
    have hF (s : ℝ) : HasDerivAt (fun t ↦ ⟪γ₂ t, γ₁ t⟫_ℂ) 0 s := by
      have hd₂ : HasDerivAt γ₂ (U (weylOp ((s : ℂ) • f) (antiFieldOp f Ψh))) s :=
        (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
          ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_weylOp_line f Ψh s)
      have hd₁ : HasDerivAt γ₁ (weylOp (((s - 1 : ℝ) : ℂ) • v) (antiFieldOp v Φ)) s :=
        ((hasDerivAt_weylOp_line v Φ (s - 1)).scomp_of_eq s
          ((hasDerivAt_id' s).sub_const 1) rfl).congr_deriv (by simp)
      let ξ₂ : SqDom H := ⟨γ₂ s, hU_dom (weylOp_mem_numberOpSqrt_domain _ Ψh.2)⟩
      let ξ₁ : SqDom H := ⟨γ₁ s, weylOp_mem_numberOpSqrt_domain _ Φ.2⟩
      have h2_eq : U (weylOp ((s : ℂ) • f) (antiFieldOp f Ψh)) = antiFieldOp v ξ₂ := by
        rw [hcol s f Ψh]
        exact (congrArg U (pmap_congr_val (antiFieldOp f)
          (weylOp_mem_numberOpSqrt_domain _ Ψh.2) (hU_symm_dom ξ₂.2)
          (U.symm_apply_apply _).symm)).trans (hanti ξ₂)
      have hcol1 : weylOp (((s - 1 : ℝ) : ℂ) • v) (antiFieldOp v Φ) = antiFieldOp v ξ₁ :=
        (hcol (s - 1) v Φ).trans
          (pmap_congr_val (antiFieldOp v) (weylOp_mem_numberOpSqrt_domain _ Φ.2) ξ₁.2 rfl)
      refine (hd₂.inner ℂ hd₁).congr_deriv ?_
      rw [h2_eq, hcol1]
      exact (congrArg (⟪γ₂ s, antiFieldOp v ξ₁⟫_ℂ + ·)
        (inner_antiFieldOp_left v ξ₂ ξ₁)).trans (add_neg_cancel _)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s _ ↦ (hF s).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    have hF1 : ⟪γ₂ 1, γ₁ 1⟫_ℂ = ⟪U (weylOp f (U.symm (expVec h))), expVec g⟫_ℂ := by
      simp [γ₂, γ₁, Ψh, Φ]
    have hF0 : ⟪γ₂ 0, γ₁ 0⟫_ℂ = ⟪weylOp v (expVec h), expVec g⟫_ℂ := by
      dsimp only [γ₂, γ₁, Ψh, Φ]
      rw [Complex.ofReal_zero, zero_smul, weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq,
        U.apply_symm_apply, zero_sub, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
        ← weylOp_symm, ← (weylOp v).inner_map_map, (weylOp v).apply_symm_apply]
    rw [← hF1, ← hF0, hmvt]
  let L₁ : SymFock H →L[ℂ] SymFock H :=
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ((weylOp f).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let L₂ : SymFock H →L[ℂ] SymFock H := (weylOp v).toContinuousLinearEquiv.toContinuousLinearMap
  exact DFunLike.congr_fun (hom_ext_expVec (F := L₁) (G := L₂) fun h ↦
    eq_of_forall_inner_expVec_right fun g ↦ hpair g h) Ψ

/-- **Bogoliubov conjugation of Weyl unitaries** under `bogoliubovUnitary B`. -/
theorem bogoliubovUnitary_weylOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f : H) (Ψ : SymFock H) :
    bogoliubovUnitary B (weylOp f ((bogoliubovUnitary B).symm Ψ)) =
      weylOp (bogoliubovSymplectomorphism B f) Ψ :=
  weylOp_conj_of_antiFieldOp (bogoliubovUnitary B) f (bogoliubovSymplectomorphism B f)
    (fun hΨ ↦ bogoliubovUnitary_mem_numberOpSqrt_domain B hΨ)
    (fun hΨ ↦ bogoliubovUnitary_symm_mem_numberOpSqrt_domain B hΨ)
    (bogoliubovUnitary_antiFieldOp B f) Ψ

/-- **Inverse Bogoliubov conjugation of Weyl unitaries** under `(bogoliubovUnitary B).symm`. -/
theorem bogoliubovUnitary_symm_weylOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (f : H) (Ψ : SymFock H) :
    (bogoliubovUnitary B).symm (weylOp f (bogoliubovUnitary B Ψ)) =
      weylOp ((bogoliubovSymplectomorphism B).symm f) Ψ := by
  apply (bogoliubovUnitary B).injective
  rw [(bogoliubovUnitary B).apply_symm_apply]
  have h1 := bogoliubovUnitary_weylOp B ((bogoliubovSymplectomorphism B).symm f)
    (bogoliubovUnitary B Ψ)
  rw [(bogoliubovUnitary B).symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- Characterization of Fock-space unitaries implementing a homogeneous Bogoliubov map `B`. -/
structure IsHomogeneousBogoliubov {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (U : SymFock H ≃ₗᵢ[ℂ] SymFock H) : Prop where
  /-- `U` preserves `(numberOpSqrt (H := H)).domain`. -/
  U_mem_domain : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
    U Ψ ∈ (numberOpSqrt (H := H)).domain
  /-- `U.symm` preserves `(numberOpSqrt (H := H)).domain`. -/
  U_symm_mem_domain : ∀ {Ψ : SymFock H}, Ψ ∈ (numberOpSqrt (H := H)).domain →
    U.symm Ψ ∈ (numberOpSqrt (H := H)).domain
  /-- `U` conjugates `genAnnihilOp J F` to `genAnnihilOp J (B.toBlockOp F)`. -/
  conj_genAnnihilOp : ∀ (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain),
    U (genAnnihilOp J F ⟨U.symm Ψ.1, U_symm_mem_domain Ψ.2⟩) = genAnnihilOp J (B.toBlockOp F) Ψ

/-- `bogoliubovUnitary B` satisfies `IsHomogeneousBogoliubov B`. -/
theorem isHomogeneousBogoliubov_bogoliubovUnitary {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) : IsHomogeneousBogoliubov B (bogoliubovUnitary B) where
  U_mem_domain := bogoliubovUnitary_mem_numberOpSqrt_domain B
  U_symm_mem_domain := bogoliubovUnitary_symm_mem_numberOpSqrt_domain B
  conj_genAnnihilOp := bogoliubovUnitary_genAnnihilOp B

/-- **Existence part of the Shale–Stinespring theorem**: every `B : BogoliubovMap J hJ` admits
an implementing Fock unitary `U`. -/
theorem exists_isHomogeneousBogoliubov {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) :
    ∃ U : SymFock H ≃ₗᵢ[ℂ] SymFock H, IsHomogeneousBogoliubov B U :=
  ⟨bogoliubovUnitary B, isHomogeneousBogoliubov_bogoliubovUnitary B⟩

/-- Any `U` satisfying `IsHomogeneousBogoliubov B U` also conjugates `genCreateOp J F`. -/
theorem IsHomogeneousBogoliubov.conj_genCreateOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    {B : BogoliubovMap J hJ} {U : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (hU : IsHomogeneousBogoliubov B U) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    U (genCreateOp J F ⟨U.symm Ψ.1, hU.U_symm_mem_domain Ψ.2⟩) = genCreateOp J (B.toBlockOp F) Ψ :=
  genCreateOp_conj_of_genAnnihilOp hJ U B.toBlockOp (swapConj_toBlockOp B) hU.conj_genAnnihilOp F Ψ

/-- Any `U` satisfying `IsHomogeneousBogoliubov B U` conjugates Weyl unitaries by
`bogoliubovSymplectomorphism B`. -/
theorem IsHomogeneousBogoliubov.weylOp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    {B : BogoliubovMap J hJ} {U : SymFock H ≃ₗᵢ[ℂ] SymFock H} (hU : IsHomogeneousBogoliubov B U)
    (f : H) (Ψ : SymFock H) :
    U (SymmetricFock.weylOp f (U.symm Ψ)) =
      SymmetricFock.weylOp (bogoliubovSymplectomorphism B f) Ψ :=
  weylOp_conj_of_antiFieldOp U f (bogoliubovSymplectomorphism B f)
    (fun hΨ ↦ hU.U_mem_domain hΨ) (fun hΨ ↦ hU.U_symm_mem_domain hΨ)
    (fun Ψs ↦ antiFieldOp_conj_of_ops U f (B.U f) (J (B.V f)) _ Ψs
      (annihilOp_conj_of_gen B U hU.conj_genAnnihilOp f Ψs)
      (createOp_conj_of_gen B U hU.conj_genCreateOp f Ψs)) Ψ

/-- **Uniqueness up to a global phase (Shale–Stinespring uniqueness)**: any two unitaries `U₁, U₂`
implementing `B` satisfy `U₁ Ψ = c • U₂ Ψ` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem IsHomogeneousBogoliubov.eq_smul_of_isHomogeneousBogoliubov {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} {B : BogoliubovMap J hJ} {U₁ U₂ : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (h₁ : IsHomogeneousBogoliubov B U₁) (h₂ : IsHomogeneousBogoliubov B U₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ Ψ : SymFock H, U₁ Ψ = c • U₂ Ψ := by
  let W : SymFock H ≃ₗᵢ[ℂ] SymFock H := U₂.symm.trans U₁
  have hW_dom {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
      W Ψ ∈ (numberOpSqrt (H := H)).domain := h₁.U_mem_domain (h₂.U_symm_mem_domain hΨ)
  have hW_symm_dom {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
      W.symm Ψ ∈ (numberOpSqrt (H := H)).domain := h₂.U_mem_domain (h₁.U_symm_mem_domain hΨ)
  have hW_ann (g : H) (Φ : SqDom H) :
      W (annihilOp g ⟨W.symm Φ.1, hW_symm_dom Φ.2⟩) = annihilOp g Φ := by
    let G := B.inv.toBlockOp (WithLp.toLp 2 (g, (0 : H)))
    let Φ₁ : SqDom H := ⟨U₁.symm Φ.1, h₁.U_symm_mem_domain Φ.2⟩
    have h1 : annihilOp g ⟨W.symm Φ.1, hW_symm_dom Φ.2⟩ =
        genAnnihilOp J (WithLp.toLp 2 (g, (0 : H))) ⟨U₂ Φ₁.1, h₂.U_mem_domain Φ₁.2⟩ :=
      (genAnnihilOp_toLp_zero J g _).symm.trans
        (pmap_congr_val (genAnnihilOp J (WithLp.toLp 2 (g, (0 : H)))) _ _ rfl)
    have h2 : U₂.symm (annihilOp g ⟨W.symm Φ.1, hW_symm_dom Φ.2⟩) = genAnnihilOp J G Φ₁ :=
      (congrArg U₂.symm h1).trans
        (genAnnihilOp_symm_conj_of B U₂ h₂.U_mem_domain h₂.U_symm_mem_domain
          h₂.conj_genAnnihilOp (WithLp.toLp 2 (g, (0 : H))) Φ₁)
    have hB : B.toBlockOp G = WithLp.toLp 2 (g, (0 : H)) := by
      dsimp only [G]
      rw [← ContinuousLinearMap.comp_apply, ← BogoliubovMap.toBlockOp_comp, B.comp_inv,
        BogoliubovMap.toBlockOp_one, one_def, id_apply]
    change U₁ (U₂.symm (annihilOp g ⟨W.symm Φ.1, hW_symm_dom Φ.2⟩)) = _
    exact (congrArg U₁ h2).trans ((h₁.conj_genAnnihilOp G Φ).trans
      ((pmap_congr_op _ _ (congrArg (genAnnihilOp J) hB) Φ.2 Φ.2 rfl).trans
        (genAnnihilOp_toLp_zero J g Φ)))
  have hW_vac_ann (g : H) :
      annihilOp g ⟨W vacuum, hW_dom vacuum_mem_numberOpSqrt_domain⟩ = 0 := by
    let Φ : SqDom H := ⟨W vacuum, hW_dom vacuum_mem_numberOpSqrt_domain⟩
    have h := (hW_ann g Φ).symm.trans (congrArg W ((pmap_congr_val (annihilOp g)
      (hW_symm_dom Φ.2) vacuum_mem_numberOpSqrt_domain (W.symm_apply_apply vacuum)).trans
      (annihilOp_vacuum g)))
    rwa [map_zero] at h
  have hsucc (n : ℕ) : (W vacuum) (n + 1) = 0 := by
    refine eq_of_inner_symPow_right fun g ↦ ?_; rw [inner_zero_left]
    have hzero : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) *
        ⟪(W vacuum) (n + 1), symPow (n + 1) g⟫_ℂ = 0 := calc
      _ = ⟪(W vacuum) (n + 1), createSector n g (symPow n g)⟫_ℂ := by
          rw [← inner_smul_right, createSector_symPow_self]
      _ = starRingEnd ℂ ⟪symPow n g, annihilSector n g ((W vacuum) (n + 1))⟫_ℂ := by
          rw [← inner_createSector_left, inner_conj_symm]
      _ = 0 := by
          rw [show annihilSector n g ((W vacuum) (n + 1)) = 0 from
            congrArg (fun ξ : SymFock H ↦ ξ n) (hW_vac_ann g), inner_zero_right, map_zero]
    exact (mul_eq_zero.mp hzero).resolve_left
      (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne')
  let c : ℂ := ⟪vacuum, W vacuum⟫_ℂ
  have hvac_eq : W vacuum = c • vacuum := lp.ext <| funext fun n ↦ by
    cases n with
    | zero =>
      refine eq_of_inner_symPow_right fun g ↦ ?_
      have htsum : c = ⟪(vacuum : SymFock H) 0, (W vacuum) 0⟫_ℂ := by
        dsimp only [c]; rw [lp.inner_eq_tsum,
          (lp.summable_inner (𝕜 := ℂ) vacuum (W vacuum)).tsum_eq_zero_add]; simp [vacuum_succ]
      have hv0 : ⟪(vacuum : SymFock H) 0, (vacuum : SymFock H) 0⟫_ℂ = 1 := by
        have hv := inner_vacuum_self (H := H)
        rw [lp.inner_eq_tsum, (lp.summable_inner (𝕜 := ℂ) vacuum vacuum).tsum_eq_zero_add] at hv
        simp_rw [vacuum_succ, inner_zero_left, tsum_zero, add_zero] at hv; exact hv
      rw [show symPow 0 g = (vacuum : SymFock H) 0 from by rw [vacuum_zero, symPow_zero_eq_const],
        lp.coeFn_smul, Pi.smul_apply, inner_smul_left, hv0, mul_one,
        ← inner_conj_symm ((W vacuum) 0), ← htsum]
    | succ m => rw [hsucc m, lp.coeFn_smul, Pi.smul_apply, vacuum_succ, smul_zero]
  have hc_norm : ‖c‖ = 1 := by
    have hn : ‖c • (vacuum : SymFock H)‖ = 1 := by rw [← hvac_eq, W.norm_map, norm_vacuum]
    simpa [norm_smul, norm_vacuum] using hn
  have hW_weyl (f : H) (Ψ : SymFock H) :
      W (SymmetricFock.weylOp f Ψ) = SymmetricFock.weylOp f (W Ψ) := by
    have h2 := congrArg U₂.symm (h₂.weylOp ((bogoliubovSymplectomorphism B).symm f) Ψ)
    rw [U₂.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply] at h2
    have h1 := h₁.weylOp ((bogoliubovSymplectomorphism B).symm f) (W Ψ)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    calc W (SymmetricFock.weylOp f Ψ) = U₁ (U₂.symm (SymmetricFock.weylOp f Ψ)) := rfl
      _ = U₁ (SymmetricFock.weylOp ((bogoliubovSymplectomorphism B).symm f)
            (U₁.symm (W Ψ))) := by
          rw [← h2]; congr 2; exact (U₁.symm_apply_apply (U₂.symm Ψ)).symm
      _ = SymmetricFock.weylOp f (W Ψ) := h1
  have hW_exp (f : H) : W (expVec f) = c • expVec f := by
    have hsc : weylScalar f 0 ≠ 0 := by rw [weylScalar_def]; exact Complex.exp_ne_zero _
    have hev : SymmetricFock.weylOp f (vacuum : SymFock H) = weylScalar f 0 • expVec f := by
      rw [← expVec_zero_vec, weylOp_expVec, zero_add, ← weylScalar_def]
    have h1 := hW_weyl f vacuum
    rw [hev, map_smul, hvac_eq, map_smul, hev, smul_comm c (weylScalar f 0)] at h1
    exact smul_right_injective (SymFock H) hsc h1
  let L₁ : SymFock H →L[ℂ] SymFock H := W.toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : SymFock H →L[ℂ] SymFock H := c • ContinuousLinearMap.id ℂ (SymFock H)
  exact ⟨c, hc_norm, fun Ψ ↦ by
    simpa [L₁, L₂, W] using DFunLike.congr_fun (hom_ext_expVec (F := L₁) (G := L₂) hW_exp) (U₂ Ψ)⟩

/-- Any `U` satisfying `IsHomogeneousBogoliubov B U` preserves `numberOpPowDomain k`. -/
theorem IsHomogeneousBogoliubov.mem_numberOpPowDomain (k : ℕ) {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} {B : BogoliubovMap J hJ} {U : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (hU : IsHomogeneousBogoliubov B U) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    U Ψ ∈ numberOpPowDomain k := by
  obtain ⟨c, -, hc⟩ :=
    hU.eq_smul_of_isHomogeneousBogoliubov (isHomogeneousBogoliubov_bogoliubovUnitary B)
  rw [hc Ψ]; exact (numberOpPowDomain k).smul_mem c (bogoliubovUnitary_mem_numberOpPowDomain k B hΨ)

/-- Any `U` satisfying `IsHomogeneousBogoliubov B U` has `U.symm` preserving
`numberOpPowDomain k`. -/
theorem IsHomogeneousBogoliubov.symm_mem_numberOpPowDomain (k : ℕ) {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} {B : BogoliubovMap J hJ} {U : SymFock H ≃ₗᵢ[ℂ] SymFock H}
    (hU : IsHomogeneousBogoliubov B U) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain k) :
    U.symm Ψ ∈ numberOpPowDomain k := by
  obtain ⟨c, hc_norm, hc⟩ :=
    hU.eq_smul_of_isHomogeneousBogoliubov (isHomogeneousBogoliubov_bogoliubovUnitary B)
  have hne : c ≠ 0 := by rintro rfl; simp at hc_norm
  have hsym : U.symm Ψ = c⁻¹ • (bogoliubovUnitary B).symm Ψ := U.injective <| by
    rw [U.apply_symm_apply, map_smul, hc, smul_smul, inv_mul_cancel₀ hne, one_smul,
      (bogoliubovUnitary B).apply_symm_apply]
  rw [hsym]
  exact (numberOpPowDomain k).smul_mem c⁻¹ (bogoliubovUnitary_symm_mem_numberOpPowDomain k B hΨ)

end BogoliubovUnitary

end SymmetricFock

end
