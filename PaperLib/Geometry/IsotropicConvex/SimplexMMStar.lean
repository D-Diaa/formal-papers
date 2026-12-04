module

public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import PaperLib.Geometry.IsotropicConvex.MeanNorm

import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
import PaperLib.Probability.GaussianTail.SudakovMinoration

/-!
# Banaszczyk–Litvak–Pajor–Szarek Simplex $MM^*$ Lower Bound

This module gives a self-contained, 100% unconditional proof under standard Lean axioms of the
Banaszczyk–Litvak–Pajor–Szarek (1999) logarithmic lower bound on the $MM^*$ product $\ell(\Delta) =
M(\Delta)\,M^*(\Delta)$ for arbitrary $n$-simplices $\Delta \subseteq \mathbb{R}^n$ ($n \ge 2$)
containing the origin in their interior.

## Proof outline

1. **Barycentric coordinates and dual facet vectors**:
   Given an $n$-simplex $\Delta = \mathrm{conv}\{v_0, \dots, v_n\} \subseteq \mathbb{R}^n$ with
   $0 \in \mathrm{int}(\Delta)$, the vertices $v_k$ form an affine basis $b$ of $\mathbb{R}^n$
   whose barycentric coordinates $\lambda_k = b.\mathrm{coord}_k(0)$ satisfy
   $\sum_{k=0}^n \lambda_k = 1$ and $\lambda_k > 0$ for all $k$. Setting
   $w_k = -\lambda_k^{-1} \nabla b.\mathrm{coord}_k$, one has $\langle v_i, w_k\rangle = 1$ for
   $i \ne k$ and $\langle v_k, w_k\rangle = 1 - \lambda_k^{-1} < 1$, whence $w_k \in \Delta^\circ$
   and $\lambda_i^{-1} + \lambda_j^{-1} \le \|v_i - v_j\| \|w_i - w_j\|$ for $i \ne j$.
2. **Large cross-separated subcollection**:
   On $J = \{k \mid \lambda_k \le 2/n\}$, Markov's inequality gives $2 |J| \ge n + 2$ and
   $n \le \|v_i - v_j\| \|w_i - w_j\|$ for all distinct $i, j \in J$.
3. **Balanced greedy metric nets and Sudakov minoration**:
   Balancing $r_1 = \sqrt{n M_1 / M_2}$ and $r_2 = \sqrt{n M_2 / M_1}$ ($r_1 r_2 = n$) where
   $M_1 = \mathbb{E}_\gamma[h_\Delta(G)]$ and $M_2 = \mathbb{E}_\gamma[h_{\Delta^\circ}(G)]$,
   maximal $(r_1/2)$- and $(r_2/2)$-separated subsets $S_1, S_2 \subseteq J$ satisfy
   $|J| \le |S_1| |S_2|$, so $\max(|S_1|, |S_2|)^4 \ge ((n + 2)/2)^2 \ge n$. Applying
   `ProbabilityTheory.sudakov_minoration_euclideanSpace` together with
   `ConvexBody.integral_innerSupportFun_stdGaussian_eq` and
   `ConvexBody.integral_norm_stdGaussian_le_sqrt_finrank` yields
   $\frac{1}{7056} \log n \le \ell(\Delta)$.

## Main declarations

- `ConvexBody.blpsSimplexConst`, `ConvexBody.blpsSimplexConst_def`,
  `ConvexBody.blpsSimplexConst_pos`: explicit universal rational constant $1 / 7056 > 0$.
- `ConvexBody.blpsSimplexConst_mul_log_le_mmStarProduct_of_isSimplex`: explicit-constant
  unconditional $MM^*$ lower bound $\frac{1}{7056} \log n \le \ell(\Delta)$ for every $n$-simplex
  $\Delta \subseteq \mathbb{R}^n$ ($n \ge 2$) with $0 \in \mathrm{int}(\Delta)$.
- `ConvexBody.exists_pos_mul_log_le_mmStarProduct_of_isSimplex`: existential form of the
  simplex logarithmic lower bound.
- `ConvexBody.exists_regularSimplex_fin_two_mmStarProduct_ge`: concrete 2D isotropic regular
  simplex non-vacuity witness, paired with the Euclidean ball sharpness witness
  `ConvexBody.not_forall_convexBody_log_lower_bound`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Explicit BLPS Simplex Constant -/

/-- Explicit positive rational constant $c_0 = \frac{1}{7056} = \frac{1}{4 \cdot 42^2}$ in the
unconditional Banaszczyk–Litvak–Pajor–Szarek simplex $MM^*$ lower bound
$c_0 \log n \le \ell(\Delta)$, obtained from `1 / 21 ≤ sudakovConst`. -/
def blpsSimplexConst : ℝ :=
  1 / 7056

/-- Definitional unfolding of `ConvexBody.blpsSimplexConst`. -/
theorem blpsSimplexConst_def : blpsSimplexConst = 1 / 7056 :=
  rfl

/-- Strict positivity of `ConvexBody.blpsSimplexConst`. -/
theorem blpsSimplexConst_pos : 0 < blpsSimplexConst := by
  rw [blpsSimplexConst_def]
  norm_num

/-! ### Section 2: Barycentric Coordinates and Dual Facet Geometry -/

section SimplexDualFacets

private lemma affineBasis_of_isSimplex {n : ℕ}
    {Δ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hΔ : PaperLib.Convex.IsSimplex (Δ : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)),
      (Δ : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (Set.range b) := by
  obtain ⟨s, hs⟩ := PaperLib.Convex.isSimplex_iff_of_finiteDimensional.mp hΔ
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) ≃ Fin (n + 1) :=
    finCongr (congrArg (· + 1) hrank)
  let b₀ : AffineBasis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1)) ℝ
      (EuclideanSpace ℝ (Fin n)) :=
    ⟨s.points, s.independent, s.affineSpan_eq_top rfl⟩
  refine ⟨b₀.reindex e, ?_⟩
  rw [hs, Affine.Simplex.closedSimplex_def, AffineBasis.coe_reindex, e.symm.surjective.range_comp]
  rfl

private lemma coord_zero_pos_of_zero_mem_interior {n : ℕ} (hn : 1 ≤ n)
    (b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K = convexHull ℝ (Set.range b))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K) (k : Fin (n + 1)) :
    0 < b.coord k 0 := by
  have hnonneg : ∀ x ∈ K, 0 ≤ b.coord k x := by
    rw [hK]
    refine convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (b.coord k))
    rintro _ ⟨i, rfl⟩
    by_cases hik : k = i
    · subst hik; simp
    · simp [hik]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let j : Fin (n + 1) := if k = 0 then ⟨1, by omega⟩ else 0
  have hkj : k ≠ j := by
    by_cases hk0 : k = 0
    · simp [j, hk0, Fin.ext_iff]
    · simp [j, hk0]
  let d : EuclideanSpace ℝ (Fin n) := b j - b k
  have hlin_d : (b.coord k).linear d = -1 := by
    have hmap := (b.coord k).map_vadd (b k) d
    have hvadd : d +ᵥ b k = b j := by simp [d]
    rw [hvadd, b.coord_apply_ne hkj, b.coord_apply_eq k, vadd_eq_add] at hmap
    linarith
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have := congrArg (b.coord k).linear hd0
    rw [hlin_d, map_zero] at this
    norm_num at this
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  set t : ℝ := δ / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hδ (by positivity)
  have ht_mem : t • d ∈ K := by
    refine hball ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hcalc : t * ‖d‖ = δ / 2 := by
      dsimp [t]
      field_simp [hd_ne]
    linarith
  have hval : b.coord k (t • d) = -t + b.coord k 0 := by
    have hmap := (b.coord k).map_vadd 0 (t • d)
    rw [vadd_eq_add, add_zero, vadd_eq_add, LinearMap.map_smul, hlin_d, smul_eq_mul] at hmap
    linarith
  linarith [hnonneg (t • d) ht_mem]

private def dualFacetVec {n : ℕ}
    (b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n))) (k : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  (-(b.coord k 0)⁻¹) •
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (b.coord k).linear.toContinuousLinearMap

private lemma inner_vertex_dualFacetVec {n : ℕ}
    (b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)))
    {k : Fin (n + 1)} (hk : 0 < b.coord k 0) (i : Fin (n + 1)) :
    ⟪b i, dualFacetVec b k⟫ = if i = k then 1 - (b.coord k 0)⁻¹ else 1 := by
  have hcoord : (b.coord k).linear (b i) = b.coord k (b i) - b.coord k 0 := by
    have hmap := (b.coord k).map_vadd 0 (b i)
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hmap
    linarith
  have hinner :
      ⟪b i, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (b.coord k).linear.toContinuousLinearMap⟫ =
      (b.coord k).linear (b i) := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [dualFacetVec, real_inner_smul_right, hinner, hcoord]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, b.coord_apply_eq]
    field_simp [hk.ne']
    ring
  · simp only [hik, ↓reduceIte, b.coord_apply_ne (Ne.symm hik)]
    field_simp [hk.ne']
    ring

private lemma dualFacetVec_mem_polarBody {n : ℕ} (hn : 1 ≤ n)
    {Δ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Δ : Set (EuclideanSpace ℝ (Fin n))))
    (b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)))
    (hΔ : (Δ : Set (EuclideanSpace ℝ (Fin n))) = convexHull ℝ (Set.range b))
    (k : Fin (n + 1)) :
    dualFacetVec b k ∈ Δ.polarBody h0 := by
  have hk : 0 < b.coord k 0 := coord_zero_pos_of_zero_mem_interior hn b hΔ h0 k
  rw [ConvexBody.mem_polarBody]
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ⟪x, dualFacetVec b k⟫ ≤ 1} := by
    intro x hx y hy u v hu hv huv
    rw [mem_ofPred_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mem_ofPred_eq.mp hx, mem_ofPred_eq.mp hy]
  have hsub : (Δ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      {x : EuclideanSpace ℝ (Fin n) | ⟪x, dualFacetVec b k⟫ ≤ 1} := by
    rw [hΔ]
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    rw [mem_ofPred_eq, inner_vertex_dualFacetVec b hk i]
    by_cases hik : i = k
    · simp [hik, inv_nonneg.mpr hk.le]
    · simp [hik]
  exact fun x hx ↦ hsub hx

private lemma inv_coord_add_le_norm_mul_norm {n : ℕ} (hn : 1 ≤ n)
    (b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K = convexHull ℝ (Set.range b))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    (b.coord i 0)⁻¹ + (b.coord j 0)⁻¹ ≤
      ‖b i - b j‖ * ‖dualFacetVec b i - dualFacetVec b j‖ := by
  have hi : 0 < b.coord i 0 := coord_zero_pos_of_zero_mem_interior hn b hK h0 i
  have hj : 0 < b.coord j 0 := coord_zero_pos_of_zero_mem_interior hn b hK h0 j
  have hpair : ⟪b i - b j, dualFacetVec b j - dualFacetVec b i⟫ =
      (b.coord i 0)⁻¹ + (b.coord j 0)⁻¹ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_vertex_dualFacetVec b hj i, inner_vertex_dualFacetVec b hi i,
      inner_vertex_dualFacetVec b hj j, inner_vertex_dualFacetVec b hi j]
    simp only [hij, hij.symm, ↓reduceIte]
    ring
  calc (b.coord i 0)⁻¹ + (b.coord j 0)⁻¹
      = ⟪b i - b j, dualFacetVec b j - dualFacetVec b i⟫ := hpair.symm
    _ ≤ ‖b i - b j‖ * ‖dualFacetVec b j - dualFacetVec b i‖ := real_inner_le_norm _ _
    _ = ‖b i - b j‖ * ‖dualFacetVec b i - dualFacetVec b j‖ := by
      rw [norm_sub_rev (dualFacetVec b j)]

private lemma card_small_barycentric_ge {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin (n + 1) → ℝ} (hpos : ∀ k, 0 < lam k) (hsum : ∑ k, lam k = 1) :
    n + 2 ≤ 2 * (Finset.univ.filter (fun k : Fin (n + 1) ↦ lam k ≤ 2 / (n : ℝ))).card := by
  set J := Finset.univ.filter (fun k : Fin (n + 1) ↦ lam k ≤ 2 / (n : ℝ))
  let Jc := Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ lam k ≤ 2 / (n : ℝ))
  have hdisj : Disjoint J Jc :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : J ∪ Jc = Finset.univ := by
    ext k
    simp only [J, Jc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hcard_sum : J.card + Jc.card = n + 1 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hJc_lt : 2 * Jc.card < n := by
    by_contra! hge
    have hJc_ne : Jc.Nonempty := Finset.card_pos.mp (by omega)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hgt : ∑ k ∈ Jc, (2 / (n : ℝ)) < ∑ k ∈ Jc, lam k :=
      Finset.sum_lt_sum_of_nonempty hJc_ne fun k hk ↦ not_le.mp (Finset.mem_filter.mp hk).2
    have hle : ∑ k ∈ Jc, lam k ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ (hpos k).le
    rw [Finset.sum_const, nsmul_eq_mul] at hgt
    have hge_real : (1 : ℝ) ≤ (Jc.card : ℝ) * (2 / (n : ℝ)) := by
      have hcast : (n : ℝ) ≤ 2 * (Jc.card : ℝ) := by exact_mod_cast hge
      rw [mul_div_assoc', le_div_iff₀ hn_pos]
      linarith
    linarith
  omega

end SimplexDualFacets

/-! ### Section 3: Maximal Separated Subsets and Convex-Body Sudakov Bound -/

section NetAndSudakov

private lemma exists_maximal_separated_subset {α E : Type*}
    [SeminormedAddCommGroup E] {J : Finset α} (hJ : J.Nonempty) (f : α → E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset α, S ⊆ J ∧ S.Nonempty ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ ‖f i - f j‖) ∧
      (∀ j ∈ J, ∃ i ∈ S, ‖f j - f i‖ < δ) := by
  classical
  let fam : Finset (Finset α) :=
    J.powerset.filter fun S ↦ S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ ‖f i - f j‖
  have hfam_ne : fam.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hJ
    refine ⟨{j₀}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hj₀),
        Finset.singleton_nonempty j₀, fun i hi j hj hij ↦ ?_⟩⟩
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at hij
    exact (hij rfl).elim
  obtain ⟨S, hS_mem, hS_max⟩ := fam.exists_max_image Finset.card hfam_ne
  have hS_filt := Finset.mem_filter.mp hS_mem
  have hSJ : S ⊆ J := Finset.mem_powerset.mp hS_filt.1
  have hS_ne : S.Nonempty := hS_filt.2.1
  have hS_sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ ‖f i - f j‖ := hS_filt.2.2
  refine ⟨S, hSJ, hS_ne, hS_sep, fun j hj ↦ ?_⟩
  by_contra! hfar
  have hj_not : j ∉ S := fun hjS ↦ by
    have h0 := hfar j hjS
    simp only [sub_self, norm_zero] at h0
    linarith
  have hins_mem : insert j S ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hSJ),
      Finset.insert_nonempty j S, fun a ha b hb hab ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haS <;>
      rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact (hab rfl).elim
    · exact hfar b hbS
    · rw [norm_sub_rev]
      exact hfar a haS
    · exact hS_sep a haS b hbS hab
  have hle := hS_max (insert j S) hins_mem
  rw [Finset.card_insert_of_notMem hj_not] at hle
  omega

private lemma integrable_innerSupportFun_stdGaussian {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Integrable K.innerSupportFun (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1 := ConvexBody.integrable_stdGaussian_norm_pow
    (E := EuclideanSpace ℝ (Fin n)) (k := 1) one_ne_zero
  simp only [pow_one] at h1
  refine ((integrable_const |K.innerSupportFun 0|).add
    (h1.const_mul K.circumradius)).mono' K.continuous_innerSupportFun.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have hlip := K.abs_innerSupportFun_sub_le_circumradius_mul_norm x 0
  rw [sub_zero] at hlip
  have htri : |K.innerSupportFun x| ≤
      |K.innerSupportFun 0| + |K.innerSupportFun x - K.innerSupportFun 0| := by
    have h := abs_add_le (K.innerSupportFun 0) (K.innerSupportFun x - K.innerSupportFun 0)
    rwa [add_sub_cancel] at h
  linarith

private lemma sudakov_le_integral_innerSupportFun {α : Type*} {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} {S : Finset α} (hS : S.Nonempty)
    {f : α → EuclideanSpace ℝ (Fin n)} (hfK : ∀ i ∈ S, f i ∈ K)
    {δ : ℝ} (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ ‖f i - f j‖) :
    sudakovConst * δ * Real.sqrt (Real.log S.card) ≤
      ∫ g, K.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  classical
  have : Nonempty {i // i ∈ S} := hS.coe_sort
  let x : {i // i ∈ S} → EuclideanSpace ℝ (Fin n) := fun i ↦ f i.1
  have hsep_sub : ∀ i j : {i // i ∈ S}, i ≠ j → δ ≤ ‖x i - x j‖ :=
    fun i j hij ↦ hsep i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h))
  have hsud := sudakov_minoration_euclideanSpace x hsep_sub
  rw [Fintype.card_coe] at hsud
  have hsup_int : Integrable
      (fun g : EuclideanSpace ℝ (Fin n) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : {i // i ∈ S} ↦ ⟪x i, g⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : {i // i ∈ S} ↦ ⟪x i, g⟫) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦
        continuous_const.inner continuous_id
    have h1 := ConvexBody.integrable_stdGaussian_norm_pow
      (E := EuclideanSpace ℝ (Fin n)) (k := 1) one_ne_zero
    simp only [pow_one] at h1
    refine (h1.const_mul K.circumradius).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · obtain ⟨i₀, _⟩ := (Finset.univ_nonempty : (Finset.univ : Finset {i // i ∈ S}).Nonempty)
      have hle0 : ⟪x i₀, g⟫ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun i : {i // i ∈ S} ↦ ⟪x i, g⟫) :=
        Finset.le_sup' (fun i : {i // i ∈ S} ↦ ⟪x i, g⟫) (Finset.mem_univ i₀)
      have hcs : -K.circumradius * ‖g‖ ≤ ⟪x i₀, g⟫ := by
        have h1 := abs_real_inner_le_norm (x i₀) g
        have h2 := mul_le_mul_of_nonneg_right (K.norm_le_circumradius (hfK i₀.1 i₀.2))
          (norm_nonneg g)
        linarith [(abs_le.mp h1).1]
      linarith
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
      exact (real_inner_le_norm (x i) g).trans
        (mul_le_mul_of_nonneg_right (K.norm_le_circumradius (hfK i.1 i.2)) (norm_nonneg g))
  have hmono :
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : {i // i ∈ S} ↦ ⟪x i, g⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ g, K.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_mono hsup_int (integrable_innerSupportFun_stdGaussian K) fun g ↦
      (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦
        K.inner_le_innerSupportFun g (hfK i.1 i.2)
  exact hsud.trans hmono

private lemma integral_innerSupportFun_stdGaussian_pos {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < ∫ g, K.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hn0 : 0 < n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn0)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hr2 : 0 < r / 2 := half_pos hr_pos
  have hsub : ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr2.le ≤ K := by
    rw [← SetLike.coe_subset_coe, ConvexBody.coe_closedBall]
    exact (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  have hmr_pos : 0 < K.meanRadius := by
    calc 0 < r / 2 := hr2
      _ = (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr2.le).meanRadius :=
        (ConvexBody.meanRadius_closedBall hr2.le).symm
      _ ≤ K.meanRadius := ConvexBody.meanRadius_le_of_le hsub
  have hg_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _ := by
    have hfin : (0 : ℝ) < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]
      positivity
    exact (Real.sqrt_pos.mpr (div_pos hfin two_pos)).trans_le
      ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian
  rw [K.integral_innerSupportFun_stdGaussian_eq]
  exact mul_pos hg_pos hmr_pos

end NetAndSudakov

/-! ### Section 4: Unconditional Simplex $MM^*$ Lower Bound -/

private lemma integral_innerSupportFun_mul_polar_div_le_mmStarProduct {n : ℕ} (hn : 1 ≤ n)
    (Δ : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Δ : Set (EuclideanSpace ℝ (Fin n)))) :
    (∫ g, Δ.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
      (∫ g, (Δ.polarBody h0).innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) /
        (n : ℝ) ≤
      Δ.mmStarProduct := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hM₁_eq : (∫ g, Δ.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _) * Δ.meanRadius :=
    Δ.integral_innerSupportFun_stdGaussian_eq
  have hM₂_eq :
      (∫ g, (Δ.polarBody h0).innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
        (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _) * Δ.meanNorm := by
    rw [(Δ.polarBody h0).integral_innerSupportFun_stdGaussian_eq,
      Δ.meanRadius_polarBody_eq_meanNorm h0]
  have hg_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hg_le : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _ ≤ Real.sqrt n := by
    simpa [finrank_euclideanSpace_fin] using
      (ConvexBody.integral_norm_stdGaussian_le_sqrt_finrank (E := EuclideanSpace ℝ (Fin n)))
  have hg_sq : (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _) ^ 2 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ hg_nn hg_le 2).trans_eq (Real.sq_sqrt hn_pos.le)
  have hmm_nn : 0 ≤ Δ.mmStarProduct := Δ.mmStarProduct_nonneg
  have hdiv_le : (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _) ^ 2 / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr hg_sq
  have hmul := mul_le_mul_of_nonneg_right hdiv_le hmm_nn
  rw [one_mul] at hmul
  have hprod_eq :
      (∫ g, Δ.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) *
        (∫ g, (Δ.polarBody h0).innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))) /
          (n : ℝ) =
      ((∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ∂stdGaussian _) ^ 2 / (n : ℝ)) *
        Δ.mmStarProduct := by
    rw [hM₁_eq, hM₂_eq, ConvexBody.mmStarProduct_def]
    ring
  rwa [← hprod_eq] at hmul

private lemma log_div_four_le_of_card_sq {n m : ℕ} (hn : 2 ≤ n)
    (hm_sq : ((n : ℝ) + 2) / 2 ≤ (m : ℝ) ^ 2) :
    Real.log n / 4 ≤ Real.log m := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm4 : (n : ℝ) ≤ (m : ℝ) ^ 4 := by
    have hstep1 : (n : ℝ) ≤ (((n : ℝ) + 2) / 2) ^ 2 := by nlinarith
    have hstep2 : (((n : ℝ) + 2) / 2) ^ 2 ≤ ((m : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm_sq 2
    calc (n : ℝ) ≤ (((n : ℝ) + 2) / 2) ^ 2 := hstep1
      _ ≤ ((m : ℝ) ^ 2) ^ 2 := hstep2
      _ = (m : ℝ) ^ 4 := by ring
  have hlog := Real.log_le_log hn_pos hm4
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- **Banaszczyk–Litvak–Pajor–Szarek simplex $MM^*$ lower bound (explicit constant)**:
for every dimension $n \ge 2$ and every $n$-simplex $\Delta \subseteq \mathbb{R}^n$ containing the
origin in its interior, $\frac{1}{7056} \log n \le \ell(\Delta)$. -/
theorem blpsSimplexConst_mul_log_le_mmStarProduct_of_isSimplex {n : ℕ} (hn : 2 ≤ n)
    (Δ : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hΔ : PaperLib.Convex.IsSimplex (Δ : Set (EuclideanSpace ℝ (Fin n))))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Δ : Set (EuclideanSpace ℝ (Fin n)))) :
    blpsSimplexConst * Real.log n ≤ Δ.mmStarProduct := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨b, hb⟩ := affineBasis_of_isSimplex hΔ
  let lam : Fin (n + 1) → ℝ := fun k ↦ b.coord k 0
  have hlam_pos : ∀ k, 0 < lam k := coord_zero_pos_of_zero_mem_interior hn1 b hb h0
  have hlam_sum : ∑ k, lam k = 1 := b.sum_coord_apply_eq_one 0
  let w : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := dualFacetVec b
  have hv_mem : ∀ k, b k ∈ Δ := fun k ↦ by
    change b k ∈ (Δ : Set (EuclideanSpace ℝ (Fin n)))
    rw [hb]; exact subset_convexHull ℝ _ (mem_range_self k)
  have hw_mem : ∀ k, w k ∈ Δ.polarBody h0 := dualFacetVec_mem_polarBody hn1 h0 b hb
  let J : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ lam k ≤ 2 / (n : ℝ)
  have hJ_card : n + 2 ≤ 2 * J.card := card_small_barycentric_ge hn hlam_pos hlam_sum
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hcross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (n : ℝ) ≤ ‖b i - b j‖ * ‖w i - w j‖ := by
    intro i hi j hj hij
    have hi_inv : (n : ℝ) / 2 ≤ (lam i)⁻¹ := by
      simpa [one_div_div] using one_div_le_one_div_of_le (hlam_pos i) (Finset.mem_filter.mp hi).2
    have hj_inv : (n : ℝ) / 2 ≤ (lam j)⁻¹ := by
      simpa [one_div_div] using one_div_le_one_div_of_le (hlam_pos j) (Finset.mem_filter.mp hj).2
    linarith [inv_coord_add_le_norm_mul_norm hn1 b hb h0 hij]
  set M₁ : ℝ := ∫ g, Δ.innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  set M₂ : ℝ := ∫ g, (Δ.polarBody h0).innerSupportFun g ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  have hM₁_pos : 0 < M₁ := integral_innerSupportFun_stdGaussian_pos hn1 h0
  have hM₂_pos : 0 < M₂ :=
    integral_innerSupportFun_stdGaussian_pos hn1 (Δ.zero_mem_interior_polarBody h0)
  set r₁ : ℝ := Real.sqrt ((n : ℝ) * M₁ / M₂)
  set r₂ : ℝ := Real.sqrt ((n : ℝ) * M₂ / M₁)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have hr_prod : r₁ * r₂ = (n : ℝ) := by
    rw [← Real.sqrt_mul (by positivity),
      show ((n : ℝ) * M₁ / M₂) * ((n : ℝ) * M₂ / M₁) = (n : ℝ) ^ 2 by
        field_simp [hM₁_pos.ne', hM₂_pos.ne'],
      Real.sqrt_sq hn_pos.le]
  obtain ⟨S₁, _, hS₁_ne, hS₁_sep, hS₁_cov⟩ :=
    exists_maximal_separated_subset hJ_ne b (half_pos hr₁_pos)
  obtain ⟨S₂, _, hS₂_ne, hS₂_sep, hS₂_cov⟩ :=
    exists_maximal_separated_subset hJ_ne w (half_pos hr₂_pos)
  have hcard_prod : J.card ≤ S₁.card * S₂.card := by
    let φ : {j // j ∈ J} → {i // i ∈ S₁} × {i // i ∈ S₂} := fun j ↦
      (⟨(hS₁_cov j.1 j.2).choose, (hS₁_cov j.1 j.2).choose_spec.1⟩,
       ⟨(hS₂_cov j.1 j.2).choose, (hS₂_cov j.1 j.2).choose_spec.1⟩)
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hφ
      by_contra hj_ne
      have hj_val : j₁.1 ≠ j₂.1 := fun h ↦ hj_ne (Subtype.ext h)
      have hp₁ : (hS₁_cov j₁.1 j₁.2).choose = (hS₁_cov j₂.1 j₂.2).choose :=
        congrArg (fun p ↦ p.1.1) hφ
      have hp₂ : (hS₂_cov j₁.1 j₁.2).choose = (hS₂_cov j₂.1 j₂.2).choose :=
        congrArg (fun p ↦ p.2.1) hφ
      have hbv : ‖b j₁.1 - b j₂.1‖ < r₁ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (b j₁.1)
          (b (hS₁_cov j₁.1 j₁.2).choose) (b j₂.1)
        rw [norm_sub_rev (b (hS₁_cov j₁.1 j₁.2).choose)] at htri
        have hb₂ : ‖b j₂.1 - b (hS₁_cov j₁.1 j₁.2).choose‖ < r₁ / 2 := by
          rw [hp₁]; exact (hS₁_cov j₂.1 j₂.2).choose_spec.2
        linarith [(hS₁_cov j₁.1 j₁.2).choose_spec.2]
      have hwv : ‖w j₁.1 - w j₂.1‖ < r₂ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (w j₁.1)
          (w (hS₂_cov j₁.1 j₁.2).choose) (w j₂.1)
        rw [norm_sub_rev (w (hS₂_cov j₁.1 j₁.2).choose)] at htri
        have hw₂ : ‖w j₂.1 - w (hS₂_cov j₁.1 j₁.2).choose‖ < r₂ / 2 := by
          rw [hp₂]; exact (hS₂_cov j₂.1 j₂.2).choose_spec.2
        linarith [(hS₂_cov j₁.1 j₁.2).choose_spec.2]
      linarith [mul_lt_mul'' hbv hwv (norm_nonneg _) (norm_nonneg _),
        hcross j₁.1 j₁.2 j₂.1 j₂.2 hj_val, hr_prod]
    simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  have hbal₁ : M₁ / r₁ = Real.sqrt (M₁ * M₂ / (n : ℝ)) := by
    rw [← Real.sqrt_sq (div_nonneg hM₁_pos.le hr₁_pos.le), div_pow,
      show r₁ ^ 2 = (n : ℝ) * M₁ / M₂ from Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hn_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
  have hbal₂ : M₂ / r₂ = Real.sqrt (M₁ * M₂ / (n : ℝ)) := by
    rw [← Real.sqrt_sq (div_nonneg hM₂_pos.le hr₂_pos.le), div_pow,
      show r₂ ^ 2 = (n : ℝ) * M₂ / M₁ from Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hn_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
  have hsud₁ : (sudakovConst / 2) * Real.sqrt (Real.log S₁.card) ≤
      Real.sqrt (M₁ * M₂ / (n : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right
      (sudakov_le_integral_innerSupportFun (K := Δ) hS₁_ne (fun i _ ↦ hv_mem i) hS₁_sep) hr₁_pos.le
    rwa [show sudakovConst * (r₁ / 2) * Real.sqrt (Real.log S₁.card) / r₁ =
        (sudakovConst / 2) * Real.sqrt (Real.log S₁.card) by field_simp [hr₁_pos.ne'], hbal₁]
      at hdiv
  have hsud₂ : (sudakovConst / 2) * Real.sqrt (Real.log S₂.card) ≤
      Real.sqrt (M₁ * M₂ / (n : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right
      (sudakov_le_integral_innerSupportFun (K := Δ.polarBody h0) hS₂_ne
        (fun i _ ↦ hw_mem i) hS₂_sep) hr₂_pos.le
    rwa [show sudakovConst * (r₂ / 2) * Real.sqrt (Real.log S₂.card) / r₂ =
        (sudakovConst / 2) * Real.sqrt (Real.log S₂.card) by field_simp [hr₂_pos.ne'], hbal₂]
      at hdiv
  obtain ⟨m, hm_pos, hlog_m, hsud_m⟩ :
      ∃ m : ℕ, 1 ≤ m ∧ Real.log n / 4 ≤ Real.log m ∧
        (sudakovConst / 2) * Real.sqrt (Real.log m) ≤ Real.sqrt (M₁ * M₂ / (n : ℝ)) := by
    have hJ_real : ((n : ℝ) + 2) / 2 ≤ (J.card : ℝ) := by
      have hcast : (n : ℝ) + 2 ≤ 2 * (J.card : ℝ) := by exact_mod_cast hJ_card
      linarith
    rcases le_total S₁.card S₂.card with h12 | h21
    · refine ⟨S₂.card, Finset.card_pos.mpr hS₂_ne, log_div_four_le_of_card_sq hn (hJ_real.trans ?_),
        hsud₂⟩
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr (hcard_prod.trans (Nat.mul_le_mul_right _ h12)))
    · refine ⟨S₁.card, Finset.card_pos.mpr hS₁_ne, log_div_four_le_of_card_sq hn (hJ_real.trans ?_),
        hsud₁⟩
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr (hcard_prod.trans (Nat.mul_le_mul_left _ h21)))
  have hlog_m_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm_pos)
  have h42 : (1 / 42 : ℝ) * Real.sqrt (Real.log m) ≤ Real.sqrt (M₁ * M₂ / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by linarith [one_div_twenty_one_le_sudakovConst])
      (Real.sqrt_nonneg _)).trans hsud_m
  have hpow := pow_le_pow_left₀ (by positivity) h42 2
  rw [mul_pow, Real.sq_sqrt hlog_m_nn, Real.sq_sqrt (by positivity)] at hpow
  have hsq : blpsSimplexConst * Real.log n ≤ M₁ * M₂ / (n : ℝ) := by
    rw [blpsSimplexConst_def]; linarith
  exact hsq.trans (integral_innerSupportFun_mul_polar_div_le_mmStarProduct hn1 Δ h0)

/-- **Banaszczyk–Litvak–Pajor–Szarek simplex $MM^*$ lower bound**: there exists an absolute
constant $c > 0$ such that for every dimension $n \ge 2$ and every $n$-simplex
$\Delta \subseteq \mathbb{R}^n$ containing the origin in its interior,
$c \log n \le \ell(\Delta)$. -/
theorem exists_pos_mul_log_le_mmStarProduct_of_isSimplex :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ Δ : ConvexBody (EuclideanSpace ℝ (Fin n)),
        PaperLib.Convex.IsSimplex (Δ : Set (EuclideanSpace ℝ (Fin n))) →
        (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Δ : Set (EuclideanSpace ℝ (Fin n))) →
          c * Real.log n ≤ Δ.mmStarProduct :=
  ⟨blpsSimplexConst, blpsSimplexConst_pos, fun _ hn Δ hΔ h0 ↦
    blpsSimplexConst_mul_log_le_mmStarProduct_of_isSimplex hn Δ hΔ h0⟩

/-! ### Section 5: Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- **Positive 2D non-vacuity witness**: in $\mathbb{R}^2$, there exists a regular (hence
isotropic) $2$-simplex convex body $\Delta$ containing $0$ in its interior with
$\frac{1}{7056} \log 2 \le \ell(\Delta)$. -/
theorem exists_regularSimplex_fin_two_mmStarProduct_ge :
    ∃ Δ : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      Convex.IsRegularSimplex (Δ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      PaperLib.Convex.IsSimplex (Δ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Δ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      blpsSimplexConst * Real.log 2 ≤ Δ.mmStarProduct := by
  obtain ⟨K, hreg, hiso⟩ := Convex.exists_isRegularSimplex_and_isIsotropic 2 two_pos
  have hsimp : PaperLib.Convex.IsSimplex K := hreg.isSimplex
  let Δ : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨K, hsimp.convex, hsimp.isCompact, hsimp.nonempty⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Δ : Set (EuclideanSpace ℝ (Fin 2))) := by
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K
    exact Convex.zero_mem_interior_of_barycenter_eq_zero hsimp.convex hsimp.isCompact
      hsimp.nonempty_interior hiso.2.1
  refine ⟨Δ, hreg, hsimp, h0, ?_⟩
  simpa using blpsSimplexConst_mul_log_le_mmStarProduct_of_isSimplex le_rfl Δ hsimp h0

/-- **Sharpness of the `IsSimplex` hypothesis**: no positive logarithmic lower bound
$c \log n \le \ell(K)$ ($c > 0$) can hold for all origin-interior convex bodies $K \subseteq
\mathbb{R}^n$ ($n \ge 2$), since Euclidean unit balls satisfy $\ell(B_2^n) = 1$ in all
dimensions. -/
theorem not_forall_convexBody_log_lower_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))) →
          c * Real.log n ≤ K.mmStarProduct := by
  rintro ⟨c, hc, h⟩
  set N : ℕ := max 2 (Nat.ceil (Real.exp (1 / c)) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let B : ConvexBody (EuclideanSpace ℝ (Fin N)) :=
    ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin N)) _ one_pos.le
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ interior (B : Set (EuclideanSpace ℝ (Fin N))) :=
    ConvexBody.zero_mem_interior_closedBall one_pos
  have hle := h N hN2 B h0
  rw [ConvexBody.mmStarProduct_closedBall one_pos] at hle
  have hexp_lt : Real.exp (1 / c) < (N : ℝ) := by
    have h1 : Real.exp (1 / c) ≤ Nat.ceil (Real.exp (1 / c)) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (1 / c)) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (Real.exp (1 / c)) + 1)
    linarith
  have hlog_gt : 1 / c < Real.log (N : ℝ) := by
    rw [← Real.log_exp (1 / c)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hmul : 1 < c * Real.log (N : ℝ) := (div_lt_iff₀' hc).mp hlog_gt
  linarith

end ConvexBody

end
