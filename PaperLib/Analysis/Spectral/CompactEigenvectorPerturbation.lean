module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.FiniteDiagonal

/-!
# Compact Positive Operator Eigenbases, Ky Fan Equality, and Bosq Eigenvector Perturbation

Spectral theory for positive compact operators and symmetric eigenvector perturbation on real and
complex Hilbert spaces:

1. **Ordered orthonormal eigenbases for positive compact operators** (`Section 1`): eigenvalues of
   a positive operator are real and nonnegative; every positive compact operator on an
   infinite-dimensional Hilbert space admits an orthonormal sequence of eigenvectors with
   eigenvalues `T.singularValue n`, extending to a complete `HilbertBasis ℕ 𝕜 H` when `ker T = ⊥`
   or `T` has finite rank on a separable space.
2. **Ky Fan trace maximum principle and exact equality characterization** (`Section 2`):
   `∑ i, RCLike.re ⟪v i, T (v i)⟫_𝕜 ≤ ∑ i ∈ Finset.range L, (T.singularValue i : ℝ)`, orthogonal
   complement Rayleigh and norm bounds on `(span φ)ᗮ`, and exact equality characterization
   `span v = span φ` whenever `1 ≤ L` and `T.singularValue L < T.singularValue (L - 1)`.
3. **Rank-one spectral series and basis-independent trace formula** (`Section 3`): operator-norm
   convergence `HasSum (fun n ↦ ((T.singularValue n : ℝ) : 𝕜) • rankOne 𝕜 (φ n) (φ n)) T` and
   basis-independent extended and trace-class diagonal sum identities across every Hilbert basis.
4. **Bosq (2000) Lemma 4.3 eigenvector perturbation** (`Section 4`): sign alignment `signAlign`
   and `‖signAlign v (b l) - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖` without finite-rank or
   small-perturbation assumptions, plus singular-value specialization and `bosqGapConst`.
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses** (`Section 5`): Ky Fan attainment, subspace
   failure, spectral-gap sharpness (`λ₀ = λ₁`), and Bosq's bound on a rotated positive operator.

## Main declarations

* `IsPositive.eigenvalue_nonneg_of_hasEigenvector`,
  `IsPositive.im_eigenvalue_eq_zero_of_hasEigenvector`,
  `IsPositive.ofReal_re_eigenvalue_eq_of_hasEigenvector`,
  `IsPositive.exists_orthonormal_nat_eigenvalues_eq_singularValue`,
  `IsPositive.exists_hilbertBasis_nat_eigenvalues_eq_singularValue_of_ker_eq_bot`,
  `IsPositive.exists_hilbertBasis_nat_eigenvalues_eq_singularValue_of_finiteRank`.
* `IsPositive.sum_re_inner_le_sum_singularValue`,
  `IsPositive.re_inner_le_singularValue_of_mem_orthogonal`,
  `IsPositive.norm_apply_le_singularValue_of_mem_orthogonal`,
  `IsPositive.sum_re_inner_eq_sum_singularValue_of_span_eq`,
  `IsPositive.sum_re_inner_eq_sum_singularValue_iff`,
  `IsPositive.sum_re_inner_eq_sum_singularValue_iff_of_zero_or_lt`.
* `hasSum_rankOne_singularValue`, `IsPositive.hasSum_rankOne_singularValue_of_orthonormal`,
  `IsPositive.exists_orthonormal_hasSum_rankOne_singularValue`,
  `IsPositive.tsum_ofReal_re_inner_eq_nuclearENorm`,
  `IsPositive.summable_inner_iff_summable_singularValue`,
  `IsPositive.tsum_re_inner_eq_tsum_singularValue`, `IsPositive.tsum_inner_eq_tsum_singularValue`.
* `signAlign`, `bosq_eigenvector_perturbation_of_hilbertBasis`,
  `bosq_eigenvector_perturbation_of_hilbertBasis_signAlign`,
  `bosq_eigenvector_perturbation_singularValue`,
  `bosq_eigenvector_perturbation_singularValue_signAlign`,
  `IsPositive.exists_hilbertBasis_bosq_eigenvector_perturbation`, `eigenGap`, `bosqGapConst`,
  `eigenGap_pos_of_antitone`, `eigenGap_le_abs_sub_of_antitone`,
  `two_mul_sqrt_two_div_eigenGap_eq_bosqGapConst`, `strictAnti_eigenGap_pos`,
  `strictAnti_eigenGap_le_abs_sub`, `bosq_eigenvector_perturbation_of_strictAnti`.
* `kyFan_fin2_attainment_and_failure_witness`, `kyFan_fin2_gap_sharpness_witness`,
  `bosq_fin2_rotated_witness`.
-/

public section

open Filter InnerProductSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ContinuousLinearMap

/-! ### Section 1: Positive Operator Eigenvalues and Ordered Eigenbases -/

section OrderedEigenbasis

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every eigenvalue of a positive bounded operator is real and nonnegative. -/
theorem IsPositive.eigenvalue_nonneg_of_hasEigenvector {T : H →L[𝕜] H} (hT : T.IsPositive)
    {v : H} (hv : v ≠ 0) {μ : 𝕜} (hTv : T v = μ • v) :
    0 ≤ RCLike.re μ ∧ RCLike.im μ = 0 := by
  have hev : Module.End.HasEigenvector (T : H →ₗ[𝕜] H) μ v :=
    ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv⟩
  have hconj : starRingEnd 𝕜 μ = μ :=
    hT.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector hev)
  have hre : (RCLike.re μ : 𝕜) = μ := RCLike.conj_eq_iff_re.mp hconj
  have hpos : 0 ≤ RCLike.re ⟪T v, v⟫_𝕜 := hT.re_inner_nonneg_left v
  rw [hTv, ← hre, inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq] at hpos
  exact ⟨nonneg_of_mul_nonneg_left hpos (sq_pos_of_pos (norm_pos_iff.mpr hv)),
    RCLike.conj_eq_iff_im.mp hconj⟩

/-- The imaginary part of every eigenvalue of a positive operator vanishes. -/
theorem IsPositive.im_eigenvalue_eq_zero_of_hasEigenvector {T : H →L[𝕜] H} (hT : T.IsPositive)
    {v : H} (hv : v ≠ 0) {μ : 𝕜} (hTv : T v = μ • v) : RCLike.im μ = 0 :=
  (hT.eigenvalue_nonneg_of_hasEigenvector hv hTv).2

/-- Every eigenvalue of a positive operator equals the coercion of its real part. -/
theorem IsPositive.ofReal_re_eigenvalue_eq_of_hasEigenvector {T : H →L[𝕜] H} (hT : T.IsPositive)
    {v : H} (hv : v ≠ 0) {μ : 𝕜} (hTv : T v = μ • v) : (RCLike.re μ : 𝕜) = μ := by
  rw [← RCLike.conj_eq_iff_re, RCLike.conj_eq_iff_im]
  exact hT.im_eigenvalue_eq_zero_of_hasEigenvector hv hTv

private lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*}
    {v : ι → H} (hv : Orthonormal 𝕜 v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_ (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rw [Metric.mem_ball, dist_eq_norm] at hxi hxj
  have hdist_sq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq 𝕜, hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij, map_zero]
    norm_num
  have htri : ‖v i - v j‖ ≤ ‖v i - x‖ + ‖x - v j‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (v i - x) (x - v j)
  rw [norm_sub_rev (v i) x] at htri
  nlinarith [norm_nonneg (v i - v j)]

private lemma infinite_of_hilbertBasis_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 H) {ι : Type*} (b : HilbertBasis ι 𝕜 H) : Infinite ι := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite ι
  exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

private noncomputable def greedyPick {s : Type*} (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) (A : Finset s) : s := by
  classical
  set y₀ := (hspos.sdiff A.finite_toSet).nonempty.some
  have hy₀ := (hspos.sdiff A.finite_toSet).nonempty.some_mem
  exact (((hfin hy₀.1).toFinset \ A).exists_max_image g ⟨y₀, Finset.mem_sdiff.mpr
    ⟨(hfin hy₀.1).mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl), hy₀.2⟩⟩).choose

private lemma greedyPick_spec {s : Type*} (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) (A : Finset s) :
    let x := greedyPick g hfin hspos A
    0 < g x ∧ x ∉ A ∧ ∀ y : s, 0 < g y → y ∉ A → g y ≤ g x := by
  classical
  dsimp only [greedyPick]
  set y₀ := (hspos.sdiff A.finite_toSet).nonempty.some
  have hy₀ := (hspos.sdiff A.finite_toSet).nonempty.some_mem
  have hy₀mem : y₀ ∈ (hfin hy₀.1).toFinset \ A :=
    Finset.mem_sdiff.mpr ⟨(hfin hy₀.1).mem_toFinset.mpr (Set.mem_ofPred.mpr le_rfl), hy₀.2⟩
  set ex := ((hfin hy₀.1).toFinset \ A).exists_max_image g ⟨y₀, hy₀mem⟩
  have hy₀x : g y₀ ≤ g ex.choose := ex.choose_spec.2 y₀ hy₀mem
  refine ⟨hy₀.1.trans_le hy₀x, (Finset.mem_sdiff.mp ex.choose_spec.1).2, fun y _ hyA ↦ ?_⟩
  by_cases hy0 : g y₀ ≤ g y
  · exact ex.choose_spec.2 y
      (Finset.mem_sdiff.mpr ⟨(hfin hy₀.1).mem_toFinset.mpr (Set.mem_ofPred.mpr hy0), hyA⟩)
  · exact (not_le.mp hy0).le.trans hy₀x

private noncomputable def greedySeq {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) : ℕ → Finset s
  | 0 => ∅
  | n + 1 => insert (greedyPick g hfin hspos (greedySeq g hfin hspos n)) (greedySeq g hfin hspos n)

private noncomputable abbrev greedyElem {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) (n : ℕ) : s :=
  greedyPick g hfin hspos (greedySeq g hfin hspos n)

private lemma greedySeq_card {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) (n : ℕ) :
    (greedySeq g hfin hspos n).card = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [greedySeq, Finset.card_insert_of_notMem
      (greedyPick_spec g hfin hspos (greedySeq g hfin hspos n)).2.1, ih]

private lemma greedyElem_injective {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) : Function.Injective (greedyElem g hfin hspos) := by
  have hmono : Monotone (greedySeq g hfin hspos) :=
    monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert _ _
  intro m n hmn
  dsimp only [greedyElem] at hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd (hmn ▸ hmono hlt (Finset.mem_insert_self _ _))
      (greedyPick_spec g hfin hspos _).2.1
  · rfl
  · exact absurd (hmn.symm ▸ hmono hgt (Finset.mem_insert_self _ _))
      (greedyPick_spec g hfin hspos _).2.1

private lemma greedyElem_mem_greedySeq_iff {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) {n : ℕ} {y : s} :
    y ∈ greedySeq g hfin hspos n ↔ ∃ k < n, greedyElem g hfin hspos k = y := by
  induction n with
  | zero => simp [greedySeq]
  | succ n ih =>
    simp only [greedySeq, Finset.mem_insert, ih]
    exact ⟨by rintro (rfl | ⟨k, hk, rfl⟩); exacts [⟨n, Nat.lt_succ_self n, rfl⟩,
        ⟨k, Nat.lt_succ_of_lt hk, rfl⟩],
      by rintro ⟨k, hk, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
         exacts [Or.inr ⟨k, hlt, rfl⟩, Or.inl rfl]⟩

private lemma greedyElem_eq_decreasingRearrangement {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hbdd : BddAbove (Set.range g))
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) (n : ℕ) :
    g (greedyElem g hfin hspos n) = TauCeti.decreasingRearrangement g n := by
  have hmono : Monotone (greedySeq g hfin hspos) :=
    monotone_nat_of_le_succ fun _ ↦ Finset.subset_insert _ _
  have hanti : Antitone (fun m ↦ g (greedyElem g hfin hspos m)) :=
    antitone_nat_of_succ_le fun m ↦ (greedyPick_spec g hfin hspos _).2.2 _
      (greedyPick_spec g hfin hspos _).1 fun h ↦
        (greedyPick_spec g hfin hspos _).2.1 (hmono (Nat.le_succ m) h)
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_decreasingRearrangement hbdd
      (greedySeq_card g hfin hspos (n + 1)) fun y hy ↦ ?_
    obtain ⟨k, hk, rfl⟩ := (greedyElem_mem_greedySeq_iff g hfin hspos).mp hy
    exact hanti (Nat.lt_succ_iff.mp hk)
  · by_contra! hlt
    obtain ⟨u, hucard, hu⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd (hg0 _) n).mp hlt
    have hcard_lt : (greedySeq g hfin hspos n).card < u.card := by
      rw [greedySeq_card, hucard]; exact Nat.lt_succ_self n
    obtain ⟨y, hyu, hyA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact absurd (hu y hyu) (not_lt_of_ge ((greedyPick_spec g hfin hspos _).2.2 y
      ((hg0 _).trans_lt (hu y hyu)) hyA))

private lemma greedyElem_surj_pos {s : Type*} [DecidableEq s] (g : s → ℝ)
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite)
    (hspos : {x : s | 0 < g x}.Infinite) {x : s} (hx : 0 < g x) :
    x ∈ Set.range (greedyElem g hfin hspos) := by
  by_contra hnot
  set F := (hfin hx).toFinset
  have hsub : (Finset.range (F.card + 1)).image (greedyElem g hfin hspos) ⊆ F := by
    intro y hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    have hkx : x ∉ greedySeq g hfin hspos k := fun hmem ↦ by
      obtain ⟨j, _, rfl⟩ := (greedyElem_mem_greedySeq_iff g hfin hspos).mp hmem; exact hnot ⟨j, rfl⟩
    exact (hfin hx).mem_toFinset.mpr ((greedyPick_spec g hfin hspos _).2.2 x hx hkx)
  have hcard : F.card + 1 ≤ F.card := by
    calc
      F.card + 1 = ((Finset.range (F.card + 1)).image (greedyElem g hfin hspos)).card := by
        rw [Finset.card_image_of_injective _ (greedyElem_injective g hfin hspos), Finset.card_range]
      _ ≤ F.card := Finset.card_le_card hsub
  omega

private lemma exists_nat_embedding_finite_support {s : Type*} [Infinite s] (g : s → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hbdd : BddAbove (Set.range g)) (hspos : {x : s | 0 < g x}.Finite) :
    ∃ f : ℕ ↪ s, (∀ n : ℕ, g (f n) = TauCeti.decreasingRearrangement g n) ∧
      ({x : s | 0 < g x} ⊆ Set.range f) ∧ (Countable s → Function.Surjective f) := by
  classical
  set t : Finset s := hspos.toFinset; set r : ℕ := t.card
  let eₜ : Fin r ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let σ := Tuple.sortDesc (fun i : Fin r ↦ g (eₜ i))
  let p : Fin r ↪ s := σ.toEmbedding.trans (eₜ.toEmbedding.trans (Function.Embedding.subtype _))
  have hp_anti : Antitone (g ∘ p) := Tuple.antitone_sortDesc (fun i : Fin r ↦ g (eₜ i))
  have hp_range : Set.range p = {x : s | 0 < g x} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, p, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hspos.mem_toFinset.mp (eₜ (σ i)).2,
      fun hx ↦ ⟨σ.symm (eₜ.symm ⟨x, hspos.mem_toFinset.mpr hx⟩), by simp⟩⟩
  have hcomp_inf : Infinite ↥({x : s | 0 < g x}ᶜ : Set s) := by
    rw [Set.infinite_coe_iff, Set.compl_eq_univ_sdiff]
    exact Set.Infinite.sdiff Set.infinite_univ hspos
  obtain ⟨q, hq_surj⟩ :
      ∃ q : ℕ ↪ ↥({x : s | 0 < g x}ᶜ : Set s), Countable s → Function.Surjective q := by
    by_cases hsc : Countable s
    · let eqv : ℕ ≃ ↥({x : s | 0 < g x}ᶜ : Set s) := nonempty_equiv_of_countable.some
      exact ⟨eqv.toEmbedding, fun _ ↦ eqv.surjective⟩
    · exact ⟨Infinite.natEmbedding _, fun h ↦ absurd h hsc⟩
  let f : ℕ → s := fun n ↦ if h : n < r then p ⟨n, h⟩ else (q (n - r) : s)
  have hfinj : Function.Injective f := by
    intro m n hmn; dsimp only [f] at hmn
    split_ifs at hmn with hm hn hn
    · simpa [Fin.ext_iff] using p.injective hmn
    · exact absurd (hmn ▸ (hp_range ▸ Set.mem_range_self (f := p) ⟨m, hm⟩)) (q (n - r)).2
    · exact absurd (hmn.symm ▸ (hp_range ▸ Set.mem_range_self (f := p) ⟨n, hn⟩)) (q (m - r)).2
    · have := q.injective (Subtype.ext hmn); omega
  refine ⟨⟨f, hfinj⟩, fun n ↦ ?_, fun x hx ↦ ?_, fun hsc x ↦ ?_⟩
  · dsimp only [Function.Embedding.coeFn_mk, f]
    split_ifs with hn
    · refine le_antisymm ?_ ?_
      · refine TauCeti.le_decreasingRearrangement hbdd
          (s := (Finset.Iic ⟨n, hn⟩).map p) (by simp [Finset.card_map, Fin.card_Iic]) fun y hy ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy; exact hp_anti (Finset.mem_Iic.mp hk)
      · refine TauCeti.decreasingRearrangement_le_of_card_le (hg0 _)
          (s := (Finset.Iio ⟨n, hn⟩).map p) (by simp [Finset.card_map, Fin.card_Iio]) fun y hy ↦ ?_
        by_cases hy0 : 0 < g y
        · obtain ⟨k, rfl⟩ := (hp_range ▸ hy0 : y ∈ Set.range p)
          exact hp_anti (not_lt.mp fun hlt ↦
            hy (Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr hlt, rfl⟩))
        · exact (not_lt.mp hy0).trans (hg0 _)
    · rw [le_antisymm (not_lt.mp (q (n - r)).2) (hg0 _)]
      exact le_antisymm (TauCeti.decreasingRearrangement_nonneg n)
        (TauCeti.decreasingRearrangement_le_of_card_le le_rfl (s := t) (not_lt.mp hn)
          fun y hy ↦ le_of_not_gt fun hpos ↦ hy (hspos.mem_toFinset.mpr hpos))
  · obtain ⟨k, rfl⟩ := (hp_range ▸ hx : x ∈ Set.range p); exact ⟨k.1, by simp [f, k.isLt]⟩
  · by_cases hx : 0 < g x
    · obtain ⟨k, rfl⟩ := (hp_range ▸ hx : x ∈ Set.range p); exact ⟨k.1, by simp [f, k.isLt]⟩
    · obtain ⟨m, hm⟩ := hq_surj hsc ⟨x, hx⟩
      refine ⟨r + m, ?_⟩
      dsimp only [Function.Embedding.coeFn_mk, f]; split_ifs with hlt <;> [omega; simp [hm]]

private lemma exists_nat_embedding_decreasingRearrangement {s : Type*} [Infinite s] (g : s → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hbdd : BddAbove (Set.range g))
    (hfin : ∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite) :
    ∃ f : ℕ ↪ s, (∀ n : ℕ, g (f n) = TauCeti.decreasingRearrangement g n) ∧
      ({x : s | 0 < g x} ⊆ Set.range f) ∧
      ({x : s | 0 < g x}.Finite → Countable s → Function.Surjective f) := by
  classical
  by_cases hspos : {x : s | 0 < g x}.Finite
  · obtain ⟨f, h1, h2, h3⟩ := exists_nat_embedding_finite_support g hg0 hbdd hspos
    exact ⟨f, h1, h2, fun _ ↦ h3⟩
  · have hspos_inf : {x : s | 0 < g x}.Infinite := Set.not_finite.mp hspos
    exact ⟨⟨greedyElem g hfin hspos_inf, greedyElem_injective g hfin hspos_inf⟩,
      fun n ↦ greedyElem_eq_decreasingRearrangement g hg0 hbdd hfin hspos_inf n,
      fun _ hx ↦ greedyElem_surj_pos g hfin hspos_inf hx, fun hfin' _ ↦ absurd hfin' hspos⟩

private lemma exists_ordered_eigenbasis_data [CompleteSpace H] (hinf : ¬ FiniteDimensional 𝕜 H)
    {T : H →L[𝕜] H} (hTc : IsCompactOperator T) (hT : T.IsPositive) :
    ∃ (s : Set H) (b : HilbertBasis s 𝕜 H) (g : s → ℝ),
      (∀ x : s, 0 ≤ g x ∧ T (b x) = (g x : 𝕜) • b x) ∧
      (∀ n : ℕ, (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement g n) ∧
      BddAbove (Set.range g) ∧
      (∀ {ε : ℝ}, 0 < ε → {x : s | ε ≤ g x}.Finite) ∧
      Infinite s := by
  obtain ⟨s, b, nu, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hTc hT.isSymmetric
  have hTeig : ∀ x : s, T (b x) = nu x • b x := fun x ↦ by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev x).1
  have hnu_nonneg : ∀ x : s, 0 ≤ RCLike.re (nu x) ∧ (RCLike.re (nu x) : 𝕜) = nu x := fun x ↦
    ⟨(hT.eigenvalue_nonneg_of_hasEigenvector (b.orthonormal.ne_zero x) (hTeig x)).1,
      hT.ofReal_re_eigenvalue_eq_of_hasEigenvector (b.orthonormal.ne_zero x) (hTeig x)⟩
  let g : s → ℝ := fun x ↦ ‖T (b x)‖
  have hg_eq : ∀ x : s, g x = RCLike.re (nu x) := fun x ↦ by
    dsimp only [g]
    rw [hTeig x, ← (hnu_nonneg x).2, norm_smul, b.orthonormal.norm_eq_one x, mul_one,
      RCLike.norm_ofReal, abs_of_nonneg (hnu_nonneg x).1, RCLike.ofReal_re]
  have hT_re : ∀ x : s, T (b x) = (g x : 𝕜) • b x := fun x ↦ by
    rw [hTeig x, hg_eq x, (hnu_nonneg x).2]
  have hpair : Pairwise fun x y : s ↦ ⟪T (b x), T (b y)⟫_𝕜 = 0 := fun x y hxy ↦ by
    dsimp only
    rw [hT_re x, hT_re y, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hxy]
    simp
  refine ⟨s, b, g, fun x ↦ ⟨norm_nonneg _, hT_re x⟩,
    fun n ↦ b.singularValue_eq_decreasingRearrangement hpair n,
    ⟨‖T‖, by rintro _ ⟨x, rfl⟩; simpa [b.orthonormal.norm_eq_one x] using T.le_opNorm (b x)⟩,
    fun hε ↦ b.orthonormal.finite_setOf_le_norm_apply hTc hε,
    infinite_of_hilbertBasis_not_finiteDimensional hinf b⟩

private lemma exists_hilbertBasis_of_surjective_embedding [CompleteSpace H] {s : Type*}
    (b : HilbertBasis s 𝕜 H) (f : ℕ ↪ s) (hfsurj : Function.Surjective f) :
    ∃ b' : HilbertBasis ℕ 𝕜 H, ∀ n : ℕ, b' n = b (f n) := by
  have hspan_bot : (Submodule.span 𝕜 (Set.range fun n ↦ b (f n)))ᗮ = ⊥ := by
    have hrange : Set.range (fun n ↦ b (f n)) = Set.range b := by
      ext y; exact ⟨fun ⟨n, hn⟩ ↦ ⟨f n, hn⟩,
        fun ⟨x, hx⟩ ↦ let ⟨n, hn⟩ := hfsurj x; ⟨n, by dsimp only; rw [hn, hx]⟩⟩
    rw [hrange]; exact Submodule.topologicalClosure_eq_top_iff.mp b.dense_span
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot (b.orthonormal.comp f f.injective) hspan_bot,
    fun n ↦ congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ hspan_bot) n⟩

/-- **Ordered orthonormal eigenvector sequence of a positive compact operator.** Every positive
compact operator on an infinite-dimensional Hilbert space admits an orthonormal sequence
`(φₙ)_{n ∈ ℕ}` of eigenvectors with `T (φₙ) = aₙ(T) • φₙ`. -/
theorem IsPositive.exists_orthonormal_nat_eigenvalues_eq_singularValue [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →L[𝕜] H} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) :
    ∃ φ : ℕ → H, Orthonormal 𝕜 φ ∧
      ∀ n : ℕ, T (φ n) = ((T.singularValue n : ℝ) : 𝕜) • φ n := by
  obtain ⟨s, b, g, hTg, hsv, hbdd, hfin, _⟩ := exists_ordered_eigenbasis_data hinf hTc hT
  obtain ⟨f, hfg, _, _⟩ :=
    exists_nat_embedding_decreasingRearrangement g (fun x ↦ (hTg x).1) hbdd hfin
  exact ⟨fun n ↦ b (f n), b.orthonormal.comp f f.injective, fun n ↦ by
    rw [(hTg (f n)).2, hfg n, ← hsv n]⟩

/-- **Ordered Hilbert eigenbasis for an injective positive compact operator.** When
`ker T = ⊥`, zero is not an eigenvalue, so the ordered orthonormal eigenvector sequence forms a
complete `HilbertBasis ℕ 𝕜 H` with strictly positive singular values `0 < T.singularValue n`. -/
theorem IsPositive.exists_hilbertBasis_nat_eigenvalues_eq_singularValue_of_ker_eq_bot
    [CompleteSpace H] (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →L[𝕜] H} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) (hker : LinearMap.ker (T : H →ₗ[𝕜] H) = ⊥) :
    ∃ b : HilbertBasis ℕ 𝕜 H,
      (∀ n : ℕ, T (b n) = ((T.singularValue n : ℝ) : 𝕜) • b n) ∧
      ∀ n : ℕ, 0 < T.singularValue n := by
  obtain ⟨s, b, g, hTg, hsv, hbdd, hfin, _⟩ := exists_ordered_eigenbasis_data hinf hTc hT
  have hg_pos : ∀ x : s, 0 < g x := fun x ↦ lt_of_le_of_ne (hTg x).1 fun h0 ↦ by
    have hkerx : b x ∈ LinearMap.ker (T : H →ₗ[𝕜] H) := by
      rw [LinearMap.mem_ker, coe_coe, (hTg x).2, ← h0, RCLike.ofReal_zero, zero_smul]
    rw [hker, Submodule.mem_bot] at hkerx
    exact b.orthonormal.ne_zero x hkerx
  obtain ⟨f, hfg, hpos_sub, _⟩ :=
    exists_nat_embedding_decreasingRearrangement g (fun x ↦ (hTg x).1) hbdd hfin
  obtain ⟨b', hb'⟩ := exists_hilbertBasis_of_surjective_embedding b f fun x ↦ hpos_sub (hg_pos x)
  exact ⟨b', fun n ↦ by rw [hb' n, (hTg (f n)).2, hfg n, ← hsv n],
    fun n ↦ by rw [← NNReal.coe_pos, hsv n, ← hfg n]; exact hg_pos (f n)⟩

/-- **Ordered Hilbert eigenbasis for a finite-rank positive operator.** On a separable
infinite-dimensional Hilbert space, a positive operator of finite rank admits a complete
`HilbertBasis ℕ 𝕜 H` of eigenvectors ordered by its approximation numbers. -/
theorem IsPositive.exists_hilbertBasis_nat_eigenvalues_eq_singularValue_of_finiteRank
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional 𝕜 H)
    {T : H →L[𝕜] H} (hT : T.IsPositive) [FiniteDimensional 𝕜 T.range] :
    ∃ b : HilbertBasis ℕ 𝕜 H,
      ∀ n : ℕ, T (b n) = ((T.singularValue n : ℝ) : 𝕜) • b n := by
  have hfinRange : (T : H →ₗ[𝕜] H).HasFiniteRange :=
    Module.Finite.iff_fg.mp (inferInstance : FiniteDimensional 𝕜 T.range)
  obtain ⟨s, b, g, hTg, hsv, hbdd, hfin, _⟩ :=
    exists_ordered_eigenbasis_data hinf (LinearMap.HasFiniteRange.isCompactOperator hfinRange) hT
  have hspos : {x : s | 0 < g x}.Finite := by
    let u : {x : s | 0 < g x} → T.range := fun x ↦ ⟨b x.1, ⟨((g x.1)⁻¹ : 𝕜) • b x.1, by
      rw [coe_coe, map_smul, (hTg x.1).2, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ (ne_of_gt x.2), RCLike.ofReal_one, one_smul]⟩⟩
    have hu : Orthonormal 𝕜 u := ⟨fun x ↦ b.orthonormal.norm_eq_one x.1,
      fun x y hxy ↦ b.orthonormal.inner_eq_zero (Subtype.coe_ne_coe.mpr hxy)⟩
    exact Set.finite_coe_iff.mp hu.linearIndependent.finite
  obtain ⟨f, hfg, _, hsurj⟩ :=
    exists_nat_embedding_decreasingRearrangement g (fun x ↦ (hTg x).1) hbdd hfin
  obtain ⟨b', hb'⟩ := exists_hilbertBasis_of_surjective_embedding b f
    (hsurj hspos (countable_of_orthonormal b.orthonormal))
  exact ⟨b', fun n ↦ by rw [hb' n, (hTg (f n)).2, hfg n, ← hsv n]⟩

end OrderedEigenbasis

/-! ### Section 2: Ky Fan Trace Maximum Principle and Exact Equality Characterization -/

section KyFanEquality

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Ky Fan trace upper bound.** For a positive operator `T` and any orthonormal `L`-tuple `v`,
`∑ i, RCLike.re ⟪v i, T (v i)⟫_𝕜 ≤ ∑ i ∈ Finset.range L, (T.singularValue i : ℝ)`. -/
theorem IsPositive.sum_re_inner_le_sum_singularValue [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : T.IsPositive) (L : ℕ) {v : Fin L → H} (hv : Orthonormal 𝕜 v) :
    ∑ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 ≤ ∑ i ∈ Finset.range L, (T.singularValue i : ℝ) := by
  have hky :=
    (hT.kyFanGauge_le_iff (k := L) (c := (T.kyFanGauge L : ℝ))).mp le_rfl L le_rfl v hv
  simpa only [T.kyFanGauge_def L, NNReal.coe_sum] using hky

/-- **Ky Fan `(L + 1)` orthogonal-complement Rayleigh bound.** If `φ : Fin L → H` is an
orthonormal family of eigenvectors of a positive operator `T` with eigenvalues `T.singularValue i`,
then `RCLike.re ⟪w, T w⟫_𝕜 ≤ (T.singularValue L : ℝ) * ‖w‖ ^ 2` for every vector `w` orthogonal to
`span (Set.range φ)`. -/
theorem IsPositive.re_inner_le_singularValue_of_mem_orthogonal [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : T.IsPositive) {L : ℕ} {φ : Fin L → H} (hφ : Orthonormal 𝕜 φ)
    (hφ_eig : ∀ i : Fin L, T (φ i) = ((T.singularValue i : ℝ) : 𝕜) • φ i)
    {w : H} (hw : w ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ) :
    RCLike.re ⟪w, T w⟫_𝕜 ≤ (T.singularValue L : ℝ) * ‖w‖ ^ 2 := by
  classical
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  let u : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hu_orth : ∀ i : Fin L, ⟪φ i, u⟫_𝕜 = 0 := fun i ↦ by
    have hwi : ⟪φ i, w⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw (φ i) (Submodule.subset_span ⟨i, rfl⟩)
    simp [u, inner_smul_right, hwi]
  let v : Fin (L + 1) → H := Fin.snoc φ u
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [v, inner_self_eq_norm_sq_to_K, hu_norm]
      · have hne : Fin.last L ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne.symm
        simp only [v, Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
        rw [← inner_conj_symm, hu_orth j', map_zero]
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have hne : i'.castSucc ≠ Fin.last L := (Fin.castSucc_lt_last i').ne
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last, hne, ↓reduceIte, hu_orth i']
      · simp only [v, Fin.snoc_castSucc, Fin.castSucc_inj]; exact (orthonormal_iff_ite.mp hφ) i' j'
  have hsum := hT.sum_re_inner_le_sum_singularValue (L + 1) hv
  rw [Fin.sum_univ_castSucc, Finset.sum_range_succ] at hsum
  have hφ_sum : ∑ i : Fin L, RCLike.re ⟪v i.castSucc, T (v i.castSucc)⟫_𝕜 =
      ∑ i ∈ Finset.range L, (T.singularValue i : ℝ) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v, hφ_eig i, inner_smul_right, hφ.norm_eq_one i]
  have hu_re : RCLike.re ⟪u, T u⟫_𝕜 ≤ (T.singularValue L : ℝ) := by
    have hlast : v (Fin.last L) = u := Fin.snoc_last _ _; rw [hφ_sum, hlast] at hsum; linarith
  have hw_eq : w = (‖w‖ : 𝕜) • u := by
    simp only [u, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0),
      RCLike.ofReal_one, one_smul]
  calc
    RCLike.re ⟪w, T w⟫_𝕜 = ‖w‖ ^ 2 * RCLike.re ⟪u, T u⟫_𝕜 := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, inner_smul_real_left, inner_smul_real_right, RCLike.smul_re, RCLike.smul_re,
        ← mul_assoc, ← sq]
    _ ≤ ‖w‖ ^ 2 * (T.singularValue L : ℝ) := mul_le_mul_of_nonneg_left hu_re (sq_nonneg _)
    _ = (T.singularValue L : ℝ) * ‖w‖ ^ 2 := mul_comm _ _

private lemma re_inner_apply_sq_le_of_isPositive {T : H →L[𝕜] H} (hT : T.IsPositive) (u x : H) :
    (RCLike.re ⟪u, T x⟫_𝕜) ^ 2 ≤ RCLike.re ⟪u, T u⟫_𝕜 * RCLike.re ⟪x, T x⟫_𝕜 := by
  have hquad : ∀ t : ℝ, 0 ≤ RCLike.re ⟪u, T u⟫_𝕜 + 2 * t * RCLike.re ⟪u, T x⟫_𝕜 +
      t ^ 2 * RCLike.re ⟪x, T x⟫_𝕜 := fun t ↦ by
    have hpos := hT.re_inner_nonneg_right (u + (t : 𝕜) • x)
    have hsymm : RCLike.re ⟪x, T u⟫_𝕜 = RCLike.re ⟪u, T x⟫_𝕜 := by
      have h := hT.isSymmetric u x; simp only [coe_coe] at h
      rw [← inner_conj_symm x (T u), h, RCLike.conj_re]
    have hexp : RCLike.re ⟪u + (t : 𝕜) • x, T (u + (t : 𝕜) • x)⟫_𝕜 =
        RCLike.re ⟪u, T u⟫_𝕜 + 2 * t * RCLike.re ⟪u, T x⟫_𝕜 + t ^ 2 * RCLike.re ⟪x, T x⟫_𝕜 := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_real_left,
        inner_smul_real_right, RCLike.smul_re, hsymm]; ring
    linarith
  set a := RCLike.re ⟪x, T x⟫_𝕜; set b := RCLike.re ⟪u, T x⟫_𝕜; set c := RCLike.re ⟪u, T u⟫_𝕜
  have ha : 0 ≤ a := hT.re_inner_nonneg_right x; have hc : 0 ≤ c := hT.re_inner_nonneg_right u
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hbne; have hbad := hquad (-(c + 1) / (2 * b))
      have hsimp : c + 2 * (-(c + 1) / (2 * b)) * b + (-(c + 1) / (2 * b)) ^ 2 * a = -1 := by
        rw [← ha0]; field_simp [hbne]; ring
      linarith
    rw [hb0, zero_pow two_ne_zero]; exact mul_nonneg hc ha
  · have hmul := mul_le_mul_of_nonneg_left (hquad (-b / a)) ha_pos.le
    have hsimp : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = c * a - b ^ 2 := by
      field_simp [ha_pos.ne']; ring
    rw [mul_zero, hsimp] at hmul; linarith

/-- **Orthogonal-complement norm bound for a positive operator.** If `φ : Fin L → H` is an
orthonormal family of eigenvectors of `T` with eigenvalues `T.singularValue i`, then
`‖T w‖ ≤ (T.singularValue L : ℝ) * ‖w‖` for every `w ∈ (span (Set.range φ))ᗮ`. -/
theorem IsPositive.norm_apply_le_singularValue_of_mem_orthogonal [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : T.IsPositive) {L : ℕ} {φ : Fin L → H} (hφ : Orthonormal 𝕜 φ)
    (hφ_eig : ∀ i : Fin L, T (φ i) = ((T.singularValue i : ℝ) : 𝕜) • φ i)
    {w : H} (hw : w ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ) :
    ‖T w‖ ≤ (T.singularValue L : ℝ) * ‖w‖ := by
  have hTw_orth : T w ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro y hy
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    obtain ⟨i, rfl⟩ := hz; have hsym := hT.isSymmetric w (φ i); simp only [coe_coe] at hsym
    rw [hsym, hφ_eig i, inner_smul_right,
      (Submodule.mem_orthogonal' _ w).mp hw (φ i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
  have hcs := re_inner_apply_sq_le_of_isPositive hT (T w) w
  have h1 := hT.re_inner_le_singularValue_of_mem_orthogonal hφ hφ_eig hw
  have h2 := hT.re_inner_le_singularValue_of_mem_orthogonal hφ hφ_eig hTw_orth
  rw [inner_self_eq_norm_sq] at hcs
  rcases eq_or_ne ‖T w‖ 0 with h0 | hpos
  · rw [h0]; exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  have hTw_pos : 0 < ‖T w‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hpos.symm)
  have hsq_le : ‖T w‖ ^ 2 * ‖T w‖ ^ 2 ≤ ((T.singularValue L : ℝ) * ‖w‖) ^ 2 * ‖T w‖ ^ 2 := by
    calc
      ‖T w‖ ^ 2 * ‖T w‖ ^ 2 = (‖T w‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ RCLike.re ⟪T w, T (T w)⟫_𝕜 * RCLike.re ⟪w, T w⟫_𝕜 := hcs
      _ ≤ ((T.singularValue L : ℝ) * ‖T w‖ ^ 2) * ((T.singularValue L : ℝ) * ‖w‖ ^ 2) :=
        mul_le_mul h2 h1 (hT.re_inner_nonneg_right w)
          (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
      _ = ((T.singularValue L : ℝ) * ‖w‖) ^ 2 * ‖T w‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
    two_ne_zero).mp (le_of_mul_le_mul_right hsq_le hTw_pos)

private lemma norm_sum_orthonormal_sq {ι : Type*} (s : Finset ι) {u : ι → H}
    (hu : Orthonormal 𝕜 u) (c : ι → 𝕜) : ‖∑ i ∈ s, c i • u i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner 𝕜, hu.inner_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma norm_sub_sum_orthonormal_sq {ι : Type*} (s : Finset ι)
    {u : ι → H} (hu : Orthonormal 𝕜 u) (x : H) :
    ‖x - ∑ i ∈ s, ⟪u i, x⟫_𝕜 • u i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪u i, x⟫_𝕜‖ ^ 2 := by
  set z : H := ∑ i ∈ s, ⟪u i, x⟫_𝕜 • u i; set y : H := x - z
  have hzy : ⟪z, y⟫_𝕜 = 0 := by
    simp only [z, sum_inner, inner_smul_left]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiy : ⟪u i, y⟫_𝕜 = 0 := by
      simp [y, z, inner_sub_right, hu.inner_right_sum (fun j ↦ ⟪u j, x⟫_𝕜) hi]
    rw [hiy, mul_zero]
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z y hzy
  rw [add_sub_cancel z x, ← sq, ← sq, ← sq, norm_sum_orthonormal_sq s hu] at hadd; linarith

private lemma re_inner_sum_eigenvectors {L : ℕ} {T : H →L[𝕜] H} {φ : Fin L → H}
    (hφ : Orthonormal 𝕜 φ) (hφ_eig : ∀ i : Fin L, T (φ i) = ((T.singularValue i : ℝ) : 𝕜) • φ i)
    (c : Fin L → 𝕜) :
    RCLike.re ⟪∑ j : Fin L, c j • φ j, T (∑ j : Fin L, c j • φ j)⟫_𝕜 =
      ∑ j : Fin L, (T.singularValue j : ℝ) * ‖c j‖ ^ 2 := by
  have hTsum : T (∑ j : Fin L, c j • φ j) =
      ∑ j : Fin L, (c j * ((T.singularValue j : ℝ) : 𝕜)) • φ j := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hφ_eig j, smul_smul]
  rw [hTsum, hφ.inner_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_left_comm, ← mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      mul_comm, RCLike.ofReal_re]

private lemma starProjection_span_eq_sum {L : ℕ} {φ : Fin L → H} (hφ : Orthonormal 𝕜 φ)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range φ))] (x : H) :
    (Submodule.span 𝕜 (Set.range φ)).starProjection x = ∑ j : Fin L, ⟪φ j, x⟫_𝕜 • φ j := by
  let E := Submodule.span 𝕜 (Set.range φ)
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  refine E.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem E fun j _ ↦ E.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)) fun w hw ↦ ?_
  rw [← inner_conj_symm]
  suffices h : ⟪w, x - ∑ j : Fin L, ⟪φ j, x⟫_𝕜 • φ j⟫_𝕜 = 0 by rw [h, map_zero]
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
  obtain ⟨j, rfl⟩ := hz; rw [inner_sub_right, hφ.inner_right_fintype, sub_self]

/-- Any orthonormal `L`-tuple spanning the leading `L`-dimensional eigenspace attains the Ky Fan
maximum sum. -/
theorem IsPositive.sum_re_inner_eq_sum_singularValue_of_span_eq
    {T : H →L[𝕜] H} (_hT : T.IsPositive) {L : ℕ} {φ v : Fin L → H}
    (hφ : Orthonormal 𝕜 φ) (hv : Orthonormal 𝕜 v)
    (hφ_eig : ∀ i : Fin L, T (φ i) = ((T.singularValue i : ℝ) : 𝕜) • φ i)
    (hspan : Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range φ)) :
    ∑ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 = ∑ i ∈ Finset.range L, (T.singularValue i : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL; · simp
  let E := Submodule.span 𝕜 (Set.range φ)
  have hfinE : FiniteDimensional 𝕜 E := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range φ)
  have hcompE : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hv_mem : ∀ i : Fin L, v i ∈ E := fun i ↦ by
    change v i ∈ Submodule.span 𝕜 (Set.range φ); rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  let v' : Fin L → E := fun i ↦ ⟨v i, hv_mem i⟩
  have hv' : Orthonormal 𝕜 v' := ⟨fun i ↦ hv.norm_eq_one i, fun i j hij ↦ hv.inner_eq_zero hij⟩
  let bv' : OrthonormalBasis (Fin L) 𝕜 E := OrthonormalBasis.mk hv' (by
    rintro ⟨x, hx⟩ _
    have hxv : x ∈ Submodule.span 𝕜 (Set.range v) := by rw [hspan]; exact hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := 𝕜) (v := v)).mp hxv
    refine (Submodule.mem_span_range_iff_exists_fun (R := 𝕜) (v := v')).mpr ⟨c, ?_⟩
    ext; simpa [v'] using hc)
  have hparseval : ∀ j : Fin L, ∑ i : Fin L, ‖⟪φ j, v i⟫_𝕜‖ ^ 2 = 1 := fun j ↦ by
    let φj : E := ⟨φ j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hsum := bv'.sum_sq_norm_inner_right φj
    have hnorm : ‖φj‖ ^ 2 = 1 := by rw [show ‖φj‖ = ‖φ j‖ from rfl, hφ.norm_eq_one j, one_pow]
    rw [hnorm] at hsum; simpa [bv', OrthonormalBasis.coe_mk, v', φj, norm_inner_symm] using hsum
  have hterm : ∀ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 =
      ∑ j : Fin L, (T.singularValue j : ℝ) * ‖⟪φ j, v i⟫_𝕜‖ ^ 2 := fun i ↦ by
    have hvi : v i = ∑ j : Fin L, ⟪φ j, v i⟫_𝕜 • φ j :=
      (E.starProjection_eq_self_iff.mpr (hv_mem i)).symm.trans (starProjection_span_eq_sum hφ (v i))
    conv_lhs => rw [hvi]
    exact re_inner_sum_eigenvectors hφ hφ_eig (fun j ↦ ⟪φ j, v i⟫_𝕜)
  simp_rw [hterm]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hparseval, mul_one, Finset.sum_range]

/-- **Ky Fan trace equality characterization (positive `L`).** Under the spectral gap
`T.singularValue L < T.singularValue (L - 1)` for `1 ≤ L`, an orthonormal `L`-tuple `v` attains
the Ky Fan maximum sum `∑ i ∈ Finset.range L, (T.singularValue i : ℝ)` if and only if
`Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range φ)`. -/
theorem IsPositive.sum_re_inner_eq_sum_singularValue_iff [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : T.IsPositive) {L : ℕ} (_hL : 1 ≤ L)
    (hgap : T.singularValue L < T.singularValue (L - 1))
    {φ v : Fin L → H} (hφ : Orthonormal 𝕜 φ) (hv : Orthonormal 𝕜 v)
    (hφ_eig : ∀ i : Fin L, T (φ i) = ((T.singularValue i : ℝ) : 𝕜) • φ i) :
    ∑ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 = ∑ i ∈ Finset.range L, (T.singularValue i : ℝ) ↔
      Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range φ) := by
  refine ⟨fun hsum ↦ ?_, hT.sum_re_inner_eq_sum_singularValue_of_span_eq hφ hv hφ_eig⟩
  let E := Submodule.span 𝕜 (Set.range φ)
  have hfinE : FiniteDimensional 𝕜 E := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range φ)
  have hcompE : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  let P : H →L[𝕜] H := E.starProjection
  have hproj_split : ∀ x : H, RCLike.re ⟪x, T x⟫_𝕜 =
      (∑ j : Fin L, (T.singularValue j : ℝ) * ‖⟪φ j, x⟫_𝕜‖ ^ 2) +
        RCLike.re ⟪x - P x, T (x - P x)⟫_𝕜 := fun x ↦ by
    have hp : P x = ∑ j : Fin L, ⟪φ j, x⟫_𝕜 • φ j := starProjection_span_eq_sum hφ x
    have hq_mem : x - P x ∈ Eᗮ := E.sub_starProjection_mem_orthogonal x
    have hTp_mem : T (P x) ∈ E := by
      rw [hp, map_sum]; refine Submodule.sum_mem E fun j _ ↦ ?_
      rw [map_smul, hφ_eig j]
      exact E.smul_mem _ (E.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
    have hcross1 : ⟪x - P x, T (P x)⟫_𝕜 = 0 := (Submodule.mem_orthogonal' _ _).mp hq_mem _ hTp_mem
    have hcross2 : ⟪P x, T (x - P x)⟫_𝕜 = 0 := by
      have hsym := hT.isSymmetric (P x) (x - P x); simp only [coe_coe] at hsym
      rw [← hsym]; exact (Submodule.mem_orthogonal _ _).mp hq_mem _ hTp_mem
    have hinner_split : ⟪x, T x⟫_𝕜 = ⟪P x, T (P x)⟫_𝕜 + ⟪x - P x, T (x - P x)⟫_𝕜 := by
      conv_lhs => rw [(add_sub_cancel (P x) x).symm]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2, add_zero,
        zero_add]
    rw [hinner_split, map_add, hp, re_inner_sum_eigenvectors hφ hφ_eig]
  have hnorm_q : ∀ i : Fin L,
      ‖v i - P (v i)‖ ^ 2 = 1 - ∑ j : Fin L, ‖⟪φ j, v i⟫_𝕜‖ ^ 2 := fun i ↦ by
    have hq : v i - P (v i) = v i - ∑ j : Fin L, ⟪φ j, v i⟫_𝕜 • φ j := by
      rw [starProjection_span_eq_sum hφ (v i)]
    rw [hq, norm_sub_sum_orthonormal_sq Finset.univ hφ (v i), hv.norm_eq_one i, one_pow]
  let lam : ℕ → ℝ := fun k ↦ (T.singularValue k : ℝ)
  have hi_le : ∀ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 ≤
      (∑ j : Fin L, lam j * ‖⟪φ j, v i⟫_𝕜‖ ^ 2) +
        lam L * (1 - ∑ j : Fin L, ‖⟪φ j, v i⟫_𝕜‖ ^ 2) := fun i ↦ by
    have hsp := hproj_split (v i)
    have hq := hT.re_inner_le_singularValue_of_mem_orthogonal hφ hφ_eig
      (E.sub_starProjection_mem_orthogonal (v i))
    rw [hnorm_q i] at hq; dsimp only [lam]; linarith
  let w : Fin L → ℝ := fun j ↦ ∑ i : Fin L, ‖⟪v i, φ j⟫_𝕜‖ ^ 2
  have hw_le : ∀ j : Fin L, w j ≤ 1 := fun j ↦ by
    simpa [w, hφ.norm_eq_one j] using hv.sum_inner_products_le (φ j) (s := Finset.univ)
  have hsum_le : ∑ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 ≤
      (∑ j : Fin L, lam j) - ∑ j : Fin L, (lam j - lam L) * (1 - w j) := by
    calc
      ∑ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜
          ≤ ∑ i : Fin L, ((∑ j : Fin L, lam j * ‖⟪φ j, v i⟫_𝕜‖ ^ 2) +
              lam L * (1 - ∑ j : Fin L, ‖⟪φ j, v i⟫_𝕜‖ ^ 2)) := Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = ∑ i : Fin L, (lam L + ∑ j : Fin L, (lam j - lam L) * ‖⟪v i, φ j⟫_𝕜‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib, sub_mul,
              norm_inner_symm]; ring
      _ = (∑ j : Fin L, lam L) + ∑ j : Fin L, (lam j - lam L) * w j := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]; simp only [Finset.mul_sum, w]
      _ = (∑ j : Fin L, lam j) - ∑ j : Fin L, (lam j - lam L) * (1 - w j) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgap_j : ∀ j : Fin L, 0 < lam j - lam L := fun j ↦ by
    have hanti : lam (L - 1) ≤ lam j := T.antitone_singularValue (Nat.le_pred_of_lt j.isLt)
    have hstrict : lam L < lam (L - 1) := NNReal.coe_lt_coe.mpr hgap; linarith
  have hterm_nonneg : ∀ j : Fin L, 0 ≤ (lam j - lam L) * (1 - w j) := fun j ↦
    mul_nonneg (hgap_j j).le (sub_nonneg.mpr (hw_le j))
  have hzero_sum : ∑ j : Fin L, (lam j - lam L) * (1 - w j) = 0 := by
    have hsum_lam : ∑ j : Fin L, lam j = ∑ j ∈ Finset.range L, lam j := (Finset.sum_range lam).symm
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ hterm_nonneg j); linarith [hsum, hsum_lam]
  have hw_eq_one : ∀ j : Fin L, w j = 1 := fun j ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp hzero_sum j
      (Finset.mem_univ j)
    rcases mul_eq_zero.mp h0 with h | h <;> linarith [hgap_j j]
  have hφ_mem : ∀ j : Fin L, φ j ∈ Submodule.span 𝕜 (Set.range v) := fun j ↦ by
    have hnorm_sq : ‖φ j - ∑ i : Fin L, ⟪v i, φ j⟫_𝕜 • v i‖ ^ 2 = 0 := by
      rw [norm_sub_sum_orthonormal_sq Finset.univ hv (φ j), hφ.norm_eq_one j, one_pow]
      have hwj := hw_eq_one j; dsimp only [w] at hwj; linarith
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle_span : E ≤ Submodule.span 𝕜 (Set.range v) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hφ_mem j
  have hfinV : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hdim_eq : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) ≤ Module.finrank 𝕜 E := by
    rw [finrank_span_eq_card hv.linearIndependent, finrank_span_eq_card hφ.linearIndependent]
  exact (Submodule.eq_of_le_of_finrank_le hle_span hdim_eq).symm

/-- **Ky Fan trace equality characterization (allowing `L = 0`).** When
`L = 0 ∨ T.singularValue L < T.singularValue (L - 1)`, an orthonormal `L`-tuple `v` attains the
Ky Fan maximum sum if and only if `Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range φ)`.
-/
theorem IsPositive.sum_re_inner_eq_sum_singularValue_iff_of_zero_or_lt [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : T.IsPositive) {L : ℕ}
    (hgap : L = 0 ∨ T.singularValue L < T.singularValue (L - 1))
    {φ v : Fin L → H} (hφ : Orthonormal 𝕜 φ) (hv : Orthonormal 𝕜 v)
    (hφ_eig : ∀ i : Fin L, T (φ i) = ((T.singularValue i : ℝ) : 𝕜) • φ i) :
    ∑ i : Fin L, RCLike.re ⟪v i, T (v i)⟫_𝕜 = ∑ i ∈ Finset.range L, (T.singularValue i : ℝ) ↔
      Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range φ) := by
  rcases hgap with rfl | hlt
  · simp
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · simp
  exact hT.sum_re_inner_eq_sum_singularValue_iff hpos hlt hφ hv hφ_eig

end KyFanEquality

/-! ### Section 3: Rank-One Spectral Series and Basis-Independent Trace Formula -/

section RankOneAndTrace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Rank-one spectral series in a complete ordered Hilbert eigenbasis.** If `T` is compact and
`b : HilbertBasis ℕ 𝕜 H` satisfies `T (b n) = (T.singularValue n : ℝ) • b n`, then the rank-one
series `∑ n, (T.singularValue n : ℝ) • rankOne 𝕜 (b n) (b n)` converges to `T` in operator
norm. -/
theorem hasSum_rankOne_singularValue {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (b : HilbertBasis ℕ 𝕜 H)
    (hb : ∀ n : ℕ, T (b n) = ((T.singularValue n : ℝ) : 𝕜) • b n) :
    HasSum (fun n ↦ ((T.singularValue n : ℝ) : 𝕜) • rankOne 𝕜 (b n) (b n)) T := by
  have hpair : Pairwise fun m n : ℕ ↦ ⟪T (b m), T (b n)⟫_𝕜 = 0 := fun m n hmn ↦ by
    dsimp only; rw [hb m, hb n, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hmn]
    simp
  refine (b.hasSum_rankOne hTc hpair).congr_fun fun n ↦ ?_
  ext x; simp [hb n, rankOne_apply, smul_smul, mul_comm]

/-- **Rank-one spectral series along an orthonormal eigenvector sequence.** Without requiring
separability or injectivity, any orthonormal sequence `φ : ℕ → H` satisfying
`T (φ n) = ((T.singularValue n : ℝ) : 𝕜) • φ n` for a positive compact operator `T` expands `T`
in operator norm as `∑ n, ((T.singularValue n : ℝ) : 𝕜) • rankOne 𝕜 (φ n) (φ n)`. -/
theorem IsPositive.hasSum_rankOne_singularValue_of_orthonormal [CompleteSpace H]
    {T : H →L[𝕜] H} (hTc : IsCompactOperator T) (hT : T.IsPositive)
    {φ : ℕ → H} (hφ : Orthonormal 𝕜 φ)
    (hφ_eig : ∀ n : ℕ, T (φ n) = ((T.singularValue n : ℝ) : 𝕜) • φ n) :
    HasSum (fun n ↦ ((T.singularValue n : ℝ) : 𝕜) • rankOne 𝕜 (φ n) (φ n)) T := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := ((NNReal.tendsto_coe.mpr hTc.tendsto_singularValue).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  rw [dist_eq_norm']
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x ↦ ?_) hN
  let y : H := x - ∑ n ∈ s, ⟪φ n, x⟫_𝕜 • φ n
  have hsub_eq : (T - ∑ n ∈ s, ((T.singularValue n : ℝ) : 𝕜) • rankOne 𝕜 (φ n) (φ n)) x = T y := by
    simp only [y, sub_apply, sum_apply, smul_apply, rankOne_apply, map_sub,
      map_sum, map_smul, hφ_eig, smul_smul, mul_comm]
  have hy_norm : ‖y‖ ≤ ‖x‖ := by
    have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sub_sum_orthonormal_sq s hφ x]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  have hy_orth : y ∈ (Submodule.span 𝕜 (Set.range fun i : Fin N ↦ φ i))ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro z hz
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz
    obtain ⟨i, rfl⟩ := hu
    have hinner0 : ⟪φ i.1, y⟫_𝕜 = 0 := by
      simp [y, inner_sub_right, hφ.inner_right_sum (fun n ↦ ⟪φ n, x⟫_𝕜)
        (hs (Finset.mem_range.mpr i.isLt))]
    rw [← inner_conj_symm, hinner0, map_zero]
  have hTy_le := hT.norm_apply_le_singularValue_of_mem_orthogonal
    (hφ.comp Fin.val Fin.val_injective) (fun i ↦ hφ_eig i.1) hy_orth
  rw [hsub_eq]; exact hTy_le.trans (mul_le_mul_of_nonneg_left hy_norm (NNReal.coe_nonneg _))

/-- Existence of an orthonormal sequence of eigenvectors whose rank-one series converges in
operator norm to `T`. -/
theorem IsPositive.exists_orthonormal_hasSum_rankOne_singularValue [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) {T : H →L[𝕜] H} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) :
    ∃ φ : ℕ → H, Orthonormal 𝕜 φ ∧
      (∀ n : ℕ, T (φ n) = ((T.singularValue n : ℝ) : 𝕜) • φ n) ∧
      HasSum (fun n ↦ ((T.singularValue n : ℝ) : 𝕜) • rankOne 𝕜 (φ n) (φ n)) T := by
  obtain ⟨φ, hφ, hφ_eig⟩ := hT.exists_orthonormal_nat_eigenvalues_eq_singularValue hinf hTc
  exact ⟨φ, hφ, hφ_eig, hT.hasSum_rankOne_singularValue_of_orthonormal hTc hφ hφ_eig⟩

private lemma tsum_ofReal_norm_sq_inner_eq_one {ι : Type*}
    (c : HilbertBasis ι 𝕜 H) {u : H} (hu : ‖u‖ = 1) :
    (∑' i : ι, ENNReal.ofReal (‖⟪u, c i⟫_𝕜‖ ^ 2)) = 1 := by
  have hs := c.hasSum_norm_sq_inner u
  have hcongr : (fun i ↦ ‖⟪c i, u⟫_𝕜‖ ^ 2) = fun i ↦ ‖⟪u, c i⟫_𝕜‖ ^ 2 :=
    funext fun i ↦ congrArg (· ^ 2) (norm_inner_symm (c i) u)
  rw [hcongr] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable, hs.tsum_eq, hu, one_pow,
    ENNReal.ofReal_one]

/-- **Basis-independent extended trace of a positive compact operator.** For any positive compact
operator `T` on a Hilbert space and any Hilbert basis `c : HilbertBasis ι 𝕜 H`, the extended
diagonal sum `∑' i, ENNReal.ofReal (RCLike.re ⟪c i, T (c i)⟫_𝕜)` equals the nuclear gauge
`T.nuclearENorm = ∑' n, (T.singularValue n : ℝ≥0∞)`. -/
theorem IsPositive.tsum_ofReal_re_inner_eq_nuclearENorm [CompleteSpace H] {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hT : T.IsPositive) {ι : Type*} (c : HilbertBasis ι 𝕜 H) :
    (∑' i : ι, ENNReal.ofReal (RCLike.re ⟪c i, T (c i)⟫_𝕜)) = T.nuclearENorm := by
  classical
  by_cases hfin : FiniteDimensional 𝕜 H
  · set d := Module.finrank 𝕜 H
    let e : OrthonormalBasis (Fin d) 𝕜 H := hT.isSymmetric.eigenvectorBasis rfl
    let lam : Fin d → ℝ := hT.isSymmetric.eigenvalues rfl
    have heig : ∀ j : Fin d, T (e j) = (lam j : 𝕜) • e j := fun j ↦
      hT.isSymmetric.apply_eigenvectorBasis rfl j
    have hlam_nonneg : ∀ j : Fin d, 0 ≤ lam j := fun j ↦ hT.toLinearMap.nonneg_eigenvalues rfl j
    have hlam_anti : Antitone lam := hT.isSymmetric.eigenvalues_antitone rfl
    have hpair : Pairwise fun j k : Fin d ↦ ⟪T (e j), T (e k)⟫_𝕜 = 0 := fun j k hjk ↦ by
      dsimp only
      rw [heig j, heig k, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hjk,
        mul_zero, mul_zero]
    have hsv : ∀ n : ℕ, (T.singularValue n : ℝ≥0∞) =
        if h : n < d then ENNReal.ofReal (lam ⟨n, h⟩) else 0 := by
      intro n; split_ifs with hn
      · have hs := ContinuousLinearMap.singularValue_eq_of_pairwise_inner_eq_zero (T := T)
          (e := e) hpair (Equiv.refl (Fin d)).toEmbedding
          (fun j k hjk ↦ by
            simp only [Equiv.coe_toEmbedding, Equiv.refl_apply, heig j, heig k, norm_smul,
              e.orthonormal.norm_eq_one, mul_one, RCLike.norm_ofReal, abs_of_nonneg (hlam_nonneg _)]
            exact hlam_anti hjk)
          (fun j hj ↦ absurd (Set.mem_range_self j) hj) ⟨n, hn⟩
        have hscoe : (T.singularValue n : ℝ) = lam ⟨n, hn⟩ := by
          have h1 : (T.singularValue n : ℝ) = ‖T (e ⟨n, hn⟩)‖ := congrArg NNReal.toReal hs
          rw [h1, heig, norm_smul, e.orthonormal.norm_eq_one, mul_one, RCLike.norm_ofReal,
            abs_of_nonneg (hlam_nonneg _)]
        rw [← ENNReal.ofReal_coe_nnreal, hscoe]
      · have hdom : Module.rank 𝕜 H ≤ n := by
          rw [← Module.finrank_eq_rank]; exact_mod_cast not_lt.mp hn
        simp [T.singularValue_eq_zero_of_rank_domain_le hdom]
    have hnuc : T.nuclearENorm = ∑ j : Fin d, ENNReal.ofReal (lam j) := by
      rw [nuclearENorm_def]; simp_rw [hsv]
      rw [tsum_eq_sum (s := Finset.range d) fun n hn ↦ by
        split_ifs with hlt <;> [exact absurd (Finset.mem_range.mpr hlt) hn; rfl], Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    have hdiag : ∀ i : ι, ENNReal.ofReal (RCLike.re ⟪c i, T (c i)⟫_𝕜) =
        ∑ j : Fin d, ENNReal.ofReal (lam j * ‖⟪e j, c i⟫_𝕜‖ ^ 2) := fun i ↦ by
      have hre : RCLike.re ⟪c i, T (c i)⟫_𝕜 = ∑ j : Fin d, lam j * ‖⟪e j, c i⟫_𝕜‖ ^ 2 := by
        have hci : c i = ∑ j : Fin d, ⟪e j, c i⟫_𝕜 • e j := (e.sum_repr' (c i)).symm
        have hTci : T (c i) = ∑ j : Fin d, (⟪e j, c i⟫_𝕜 * (lam j : 𝕜)) • e j := by
          conv_lhs => rw [hci]
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, heig k, smul_smul]
        conv_lhs => rw [hTci]
        rw [inner_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [inner_smul_right, ← inner_conj_symm (c i) (e j), mul_right_comm, RCLike.mul_conj,
            ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, mul_comm, RCLike.ofReal_re]
      rw [hre, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hlam_nonneg j) (sq_nonneg _)]
    simp_rw [hdiag]; rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable), hnuc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [ENNReal.ofReal_mul (hlam_nonneg j), ENNReal.tsum_mul_left]
    rw [tsum_ofReal_norm_sq_inner_eq_one c (e.orthonormal.norm_eq_one j), mul_one]
  · obtain ⟨φ, hφ, hφ_eig, hsum⟩ :=
      IsPositive.exists_orthonormal_hasSum_rankOne_singularValue hfin hTc hT
    have hdiag : ∀ i : ι, ENNReal.ofReal (RCLike.re ⟪c i, T (c i)⟫_𝕜) =
        ∑' n : ℕ, ENNReal.ofReal ((T.singularValue n : ℝ) * ‖⟪φ n, c i⟫_𝕜‖ ^ 2) := fun i ↦ by
      have hs_vec : HasSum (fun n ↦ ((T.singularValue n : ℝ) : 𝕜) •
          (⟪φ n, c i⟫_𝕜 • φ n)) (T (c i)) := by
        simpa [rankOne_apply] using hsum.mapL (ContinuousLinearMap.apply 𝕜 H (c i))
      have hs_re : HasSum (fun n ↦ (T.singularValue n : ℝ) * ‖⟪φ n, c i⟫_𝕜‖ ^ 2)
          (RCLike.re ⟪c i, T (c i)⟫_𝕜) := by
        refine (hs_vec.mapL (innerSL 𝕜 (c i)) |>.mapL RCLike.reCLM).congr_fun fun n ↦ ?_
        rw [RCLike.reCLM_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right,
          ← inner_conj_symm (c i) (φ n), RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
          RCLike.ofReal_re]
      rw [← hs_re.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) hs_re.summable]
    simp_rw [hdiag]; rw [_root_.tsum_comm, nuclearENorm_def]
    refine tsum_congr fun n ↦ ?_
    simp_rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.tsum_mul_left]
    rw [tsum_ofReal_norm_sq_inner_eq_one c (hφ.norm_eq_one n), mul_one, ENNReal.ofReal_coe_nnreal]

/-- **Trace-class equivalence along any Hilbert basis.** For a positive compact operator `T` and
any Hilbert basis `c`, the diagonal matrix entries `⟪c i, T (c i)⟫_𝕜` are summable if and only
if the approximation numbers `(T.singularValue n : ℝ)` are summable. -/
theorem IsPositive.summable_inner_iff_summable_singularValue [CompleteSpace H] {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hT : T.IsPositive) {ι : Type*} (c : HilbertBasis ι 𝕜 H) :
    Summable (fun i : ι ↦ ⟪c i, T (c i)⟫_𝕜) ↔
      Summable (fun n : ℕ ↦ (T.singularValue n : ℝ)) := by
  have hreal : ∀ i : ι, (RCLike.re ⟪c i, T (c i)⟫_𝕜 : 𝕜) = ⟪c i, T (c i)⟫_𝕜 := fun i ↦ by
    apply RCLike.conj_eq_iff_re.mp; rw [inner_conj_symm]; exact hT.isSymmetric (c i) (c i)
  have hsum_iff_re : Summable (fun i : ι ↦ ⟪c i, T (c i)⟫_𝕜) ↔
      Summable (fun i : ι ↦ RCLike.re ⟪c i, T (c i)⟫_𝕜) := by
    refine ⟨fun h ↦ h.mapL RCLike.reCLM, fun h ↦ ?_⟩
    have hc : (fun i : ι ↦ (RCLike.re ⟪c i, T (c i)⟫_𝕜 : 𝕜)) = fun i ↦ ⟪c i, T (c i)⟫_𝕜 :=
      funext hreal
    rw [← hc]; exact (RCLike.ofRealCLM (K := 𝕜)).summable h
  have hre_enn : Summable (fun i : ι ↦ RCLike.re ⟪c i, T (c i)⟫_𝕜) ↔
      (∑' i : ι, ENNReal.ofReal (RCLike.re ⟪c i, T (c i)⟫_𝕜)) ≠ ∞ := by
    simp_rw [ENNReal.ofReal]; rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simp_rw [Real.coe_toNNReal _ (hT.re_inner_nonneg_right (c _))]
  have hsv_enn : Summable (fun n : ℕ ↦ (T.singularValue n : ℝ)) ↔ T.nuclearENorm ≠ ∞ := by
    rw [T.nuclearENorm_ne_top_iff_summable, NNReal.summable_coe]
  rw [hsum_iff_re, hre_enn, hT.tsum_ofReal_re_inner_eq_nuclearENorm hTc c, hsv_enn]

/-- **Basis-independent trace identity (real part).** For a positive compact operator `T` with
summable singular values and any Hilbert basis `c`,
`∑' i, RCLike.re ⟪c i, T (c i)⟫_𝕜 = ∑' n, (T.singularValue n : ℝ)`. -/
theorem IsPositive.tsum_re_inner_eq_tsum_singularValue [CompleteSpace H] {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hT : T.IsPositive)
    (hsum : Summable (fun n : ℕ ↦ (T.singularValue n : ℝ))) {ι : Type*} (c : HilbertBasis ι 𝕜 H) :
    (∑' i : ι, RCLike.re ⟪c i, T (c i)⟫_𝕜) = ∑' n : ℕ, (T.singularValue n : ℝ) := by
  have hsum_re : Summable (fun i : ι ↦ RCLike.re ⟪c i, T (c i)⟫_𝕜) :=
    ((hT.summable_inner_iff_summable_singularValue hTc c).mpr hsum).mapL RCLike.reCLM
  have htsum := hT.tsum_ofReal_re_inner_eq_nuclearENorm hTc c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hT.re_inner_nonneg_right (c i)) hsum_re,
    nuclearENorm_def] at htsum
  have htsum' : ENNReal.ofReal (∑' i : ι, RCLike.re ⟪c i, T (c i)⟫_𝕜) =
      ENNReal.ofReal (∑' n : ℕ, (T.singularValue n : ℝ)) := by
    rw [htsum, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ NNReal.coe_nonneg _) hsum]
    simp_rw [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun i ↦ hT.re_inner_nonneg_right (c i))
    (tsum_nonneg fun n ↦ NNReal.coe_nonneg _)).mp htsum'

/-- **Basis-independent trace identity.** For a positive compact operator `T` with summable
singular values and any Hilbert basis `c`,
`∑' i, ⟪c i, T (c i)⟫_𝕜 = ((∑' n, (T.singularValue n : ℝ)) : 𝕜)`. -/
theorem IsPositive.tsum_inner_eq_tsum_singularValue [CompleteSpace H] {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hT : T.IsPositive)
    (hsum : Summable (fun n : ℕ ↦ (T.singularValue n : ℝ))) {ι : Type*} (c : HilbertBasis ι 𝕜 H) :
    (∑' i : ι, ⟪c i, T (c i)⟫_𝕜) = ((∑' n : ℕ, (T.singularValue n : ℝ)) : 𝕜) := by
  have hreal : ∀ i : ι, (RCLike.re ⟪c i, T (c i)⟫_𝕜 : 𝕜) = ⟪c i, T (c i)⟫_𝕜 := fun i ↦ by
    apply RCLike.conj_eq_iff_re.mp; rw [inner_conj_symm]; exact hT.isSymmetric (c i) (c i)
  have hsum_re : Summable (fun i : ι ↦ RCLike.re ⟪c i, T (c i)⟫_𝕜) :=
    ((hT.summable_inner_iff_summable_singularValue hTc c).mpr hsum).mapL RCLike.reCLM
  calc
    ∑' i : ι, ⟪c i, T (c i)⟫_𝕜
        = ∑' i : ι, RCLike.ofRealCLM (RCLike.re ⟪c i, T (c i)⟫_𝕜) :=
            tsum_congr fun i ↦ (hreal i).symm
    _ = RCLike.ofRealCLM (∑' i : ι, RCLike.re ⟪c i, T (c i)⟫_𝕜) :=
          ((RCLike.ofRealCLM (K := 𝕜)).map_tsum hsum_re).symm
    _ = ((∑' n : ℕ, (T.singularValue n : ℝ)) : 𝕜) := by
          rw [hT.tsum_re_inner_eq_tsum_singularValue hTc hsum c]
          exact (RCLike.ofRealCLM (K := 𝕜)).map_tsum hsum

end RankOneAndTrace

/-! ### Section 4: Sign Alignment and Bosq (2000) Lemma 4.3 Eigenvector Perturbation -/

section BosqPerturbation

section SignAlign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sign-aligns a vector `v` with a reference vector `u` in a real inner product space, choosing
`v` when `0 ≤ ⟪v, u⟫_ℝ` and `-v` when `⟪v, u⟫_ℝ < 0`. -/
noncomputable def signAlign (v u : H) : H :=
  if 0 ≤ ⟪v, u⟫_ℝ then v else -v

/-- Definitional formula for `signAlign`. -/
theorem signAlign_def (v u : H) :
    signAlign v u = if 0 ≤ ⟪v, u⟫_ℝ then v else -v := by
  unfold signAlign; rfl

@[simp]
theorem signAlign_eq_self {v u : H} (h : 0 ≤ ⟪v, u⟫_ℝ) : signAlign v u = v := by
  rw [signAlign_def]; split_ifs; rfl

@[simp]
theorem signAlign_eq_neg {v u : H} (h : ⟪v, u⟫_ℝ < 0) : signAlign v u = -v := by
  rw [signAlign_def]; split_ifs with hle <;> [linarith; rfl]

@[simp]
theorem norm_signAlign (v u : H) : ‖signAlign v u‖ = ‖v‖ := by
  by_cases h : 0 ≤ ⟪v, u⟫_ℝ
  · simp [h]
  · rw [signAlign_eq_neg (not_le.mp h), norm_neg]

/-- The sign-aligned vector has nonnegative inner product with its reference vector. -/
theorem inner_signAlign_nonneg (v u : H) : 0 ≤ ⟪signAlign v u, u⟫_ℝ := by
  by_cases h : 0 ≤ ⟪v, u⟫_ℝ <;> simp [signAlign_def, h, inner_neg_left]; linarith

/-- Sign alignment preserves eigenvectors of linear maps. -/
theorem apply_signAlign_eq_smul (A : H →L[ℝ] H) {v u : H} {μ : ℝ} (hv : A v = μ • v) :
    A (signAlign v u) = μ • signAlign v u := by
  by_cases h : 0 ≤ ⟪v, u⟫_ℝ <;> simp [signAlign_def, h, hv]

end SignAlign

section BosqCore

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Bosq (2000) Lemma 4.3 (general Hilbert-basis eigenvector perturbation).** Let
`b : HilbertBasis ι ℝ H` diagonalize `T` with eigenvalues `lam : ι → ℝ`, let `δ > 0` separate
`lam l` from all `lam k` (`k ≠ l`), and let `v` be a sign-aligned unit eigenvector of `T_hat`
with eigenvalue `μ` satisfying `|μ - lam l| ≤ ‖T_hat - T‖`. Without any finite-rank or
small-perturbation assumptions,
`‖v - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖`. -/
theorem bosq_eigenvector_perturbation_of_hilbertBasis
    {T T_hat : H →L[ℝ] H} {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
    (hb : ∀ k : ι, T (b k) = lam k • b k) {l : ι} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k ≠ l, δ ≤ |lam l - lam k|) {v : H} (hv : ‖v‖ = 1) {μ : ℝ}
    (hTv : T_hat v = μ • v) (hμ : |μ - lam l| ≤ ‖T_hat - T‖) (hsign : 0 ≤ ⟪v, b l⟫_ℝ) :
    ‖v - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖ := by
  classical
  have hnorm_sq : ‖v - b l‖ ^ 2 = 2 * (1 - ⟪v, b l⟫_ℝ) := by
    rw [norm_sub_sq_real, hv, b.orthonormal.norm_eq_one l]; ring
  have hconst_pos : 0 < 2 * Real.sqrt 2 / δ := by positivity
  by_cases hlarge : δ / 2 ≤ ‖T_hat - T‖
  · have hsq_le : ‖v - b l‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [hnorm_sq, Real.sq_sqrt (by norm_num)]; linarith
    calc ‖v - b l‖ ≤ Real.sqrt 2 :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp hsq_le
      _ = (2 * Real.sqrt 2 / δ) * (δ / 2) := by field_simp [hδ.ne']
      _ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖ := mul_le_mul_of_nonneg_left hlarge hconst_pos.le
  have hsmall : ‖T_hat - T‖ < δ / 2 := not_le.mp hlarge
  have hinner_le : ⟪v, b l⟫_ℝ ≤ 1 := by
    simpa [hv, b.orthonormal.norm_eq_one l] using real_inner_le_norm v (b l)
  have h1_sub : 1 - ⟪v, b l⟫_ℝ ≤ 1 - ⟪b l, v⟫_ℝ ^ 2 := by
    rw [real_inner_comm v (b l)]; nlinarith [hsign, hinner_le]
  have hcoord : ∀ k : ι, ⟪b k, (T_hat - T) v⟫_ℝ = (μ - lam k) * ⟪b k, v⟫_ℝ := fun k ↦ by
    have hT_k : ⟪b k, T v⟫_ℝ = lam k * ⟪b k, v⟫_ℝ := by
      have hs := (b.hasSum_inner_smul_apply T v).mapL (innerSL ℝ (b k))
      have hs_eq : (fun i : ι ↦ (innerSL ℝ (b k)) (⟪b i, v⟫_ℝ • T (b i))) =
          fun i : ι ↦ if i = k then lam k * ⟪b k, v⟫_ℝ else 0 := by
        ext i; simp only [innerSL_apply_apply]; split_ifs with hik
        · subst hik
          have h1 : ⟪b i, b i⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
          rw [hb i, inner_smul_right, inner_smul_right, h1, mul_one, mul_comm]
        · rw [hb i, inner_smul_right, inner_smul_right,
            b.orthonormal.inner_eq_zero (Ne.symm hik), mul_zero, mul_zero]
      rw [hs_eq] at hs; exact hs.unique (by simpa using hasSum_ite_eq k (lam k * ⟪b k, v⟫_ℝ))
    rw [sub_apply, inner_sub_right, hTv, inner_smul_right, hT_k]; ring
  have hhasSum_tail :
      HasSum (fun k : ι ↦ if k = l then (0 : ℝ) else ⟪b k, v⟫_ℝ ^ 2) (1 - ⟪b l, v⟫_ℝ ^ 2) := by
    have hparseval : HasSum (fun k : ι ↦ ⟪b k, v⟫_ℝ ^ 2) 1 := by
      simpa [hv] using b.hasSum_norm_sq_inner v
    refine (hparseval.sub (hasSum_ite_eq l (⟪b l, v⟫_ℝ ^ 2))).congr_fun fun k ↦ ?_
    by_cases hkl : k = l <;> simp [hkl]
  have hhasSum_scaled :
      HasSum (fun k : ι ↦ if k = l then (0 : ℝ) else (δ / 2) ^ 2 * ⟪b k, v⟫_ℝ ^ 2)
        ((δ / 2) ^ 2 * (1 - ⟪b l, v⟫_ℝ ^ 2)) := by
    simpa only [mul_ite, mul_zero] using hhasSum_tail.mul_left ((δ / 2) ^ 2)
  have hhasSum_diff :
      HasSum (fun k : ι ↦ ⟪b k, (T_hat - T) v⟫_ℝ ^ 2) (‖(T_hat - T) v‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_sq_inner ((T_hat - T) v)
  have hle_pt : ∀ k : ι, (if k = l then (0 : ℝ) else (δ / 2) ^ 2 * ⟪b k, v⟫_ℝ ^ 2) ≤
      ⟪b k, (T_hat - T) v⟫_ℝ ^ 2 := fun k ↦ by
    split_ifs with hkl
    · exact sq_nonneg _
    · rw [hcoord k, mul_pow]; have hgap_k := hgap k hkl
      have hdiff_abs : δ / 2 ≤ |μ - lam k| := by
        have htri : |lam l - lam k| ≤ |lam l - μ| + |μ - lam k| := abs_sub_le _ _ _
        rw [abs_sub_comm (lam l) μ] at htri; linarith
      have hsq_pos : (δ / 2) ^ 2 ≤ (μ - lam k) ^ 2 := by
        nlinarith [sq_abs (μ - lam k), abs_nonneg (μ - lam k), hdiff_abs]
      exact mul_le_mul_of_nonneg_right hsq_pos (sq_nonneg _)
  have htail_le : (δ / 2) ^ 2 * (1 - ⟪b l, v⟫_ℝ ^ 2) ≤ ‖T_hat - T‖ ^ 2 := by
    calc (δ / 2) ^ 2 * (1 - ⟪b l, v⟫_ℝ ^ 2) ≤ ‖(T_hat - T) v‖ ^ 2 :=
          hasSum_le hle_pt hhasSum_scaled hhasSum_diff
      _ ≤ (‖T_hat - T‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((T_hat - T).le_opNorm v) 2
      _ = ‖T_hat - T‖ ^ 2 := by rw [hv, mul_one]
  have hsq_final : ‖v - b l‖ ^ 2 ≤ ((2 * Real.sqrt 2 / δ) * ‖T_hat - T‖) ^ 2 := by
    have h1sub_le : 1 - ⟪b l, v⟫_ℝ ^ 2 ≤ ‖T_hat - T‖ ^ 2 / (δ / 2) ^ 2 :=
      (le_div_iff₀' (by positivity : 0 < (δ / 2) ^ 2)).mpr htail_le
    calc ‖v - b l‖ ^ 2 = 2 * (1 - ⟪v, b l⟫_ℝ) := hnorm_sq
      _ ≤ 2 * (1 - ⟪b l, v⟫_ℝ ^ 2) := mul_le_mul_of_nonneg_left h1_sub (by norm_num)
      _ ≤ 2 * (‖T_hat - T‖ ^ 2 / (δ / 2) ^ 2) := mul_le_mul_of_nonneg_left h1sub_le (by norm_num)
      _ = (8 / δ ^ 2) * ‖T_hat - T‖ ^ 2 := by field_simp [hδ.ne']; ring
      _ = ((2 * Real.sqrt 2 / δ) * ‖T_hat - T‖) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hconst_pos.le (norm_nonneg _))
    two_ne_zero).mp hsq_final

/-- **Bosq (2000) Lemma 4.3 with automatic sign alignment.** -/
theorem bosq_eigenvector_perturbation_of_hilbertBasis_signAlign
    {T T_hat : H →L[ℝ] H} {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
    (hb : ∀ k : ι, T (b k) = lam k • b k) {l : ι} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k ≠ l, δ ≤ |lam l - lam k|) {v : H} (hv : ‖v‖ = 1) {μ : ℝ}
    (hTv : T_hat v = μ • v) (hμ : |μ - lam l| ≤ ‖T_hat - T‖) :
    ‖signAlign v (b l) - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖ :=
  bosq_eigenvector_perturbation_of_hilbertBasis hb hδ hgap (by rw [norm_signAlign, hv])
    (apply_signAlign_eq_smul T_hat hTv) hμ (inner_signAlign_nonneg v (b l))

/-- **Bosq (2000) Lemma 4.3 for approximation numbers / singular values.** Specializes
`bosq_eigenvector_perturbation_of_hilbertBasis` to `lam k = (T.singularValue k : ℝ)` using
Lipschitz continuity of singular values `abs_singularValue_sub_singularValue_le`. -/
theorem bosq_eigenvector_perturbation_singularValue
    {T T_hat : H →L[ℝ] H} {b : HilbertBasis ℕ ℝ H}
    (hb : ∀ k : ℕ, T (b k) = (T.singularValue k : ℝ) • b k) {l : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k ≠ l, δ ≤ |(T.singularValue l : ℝ) - T.singularValue k|)
    {v : H} (hv : ‖v‖ = 1) (hTv : T_hat v = (T_hat.singularValue l : ℝ) • v)
    (hsign : 0 ≤ ⟪v, b l⟫_ℝ) :
    ‖v - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖ :=
  bosq_eigenvector_perturbation_of_hilbertBasis hb hδ hgap hv hTv
    (abs_singularValue_sub_singularValue_le T_hat T l) hsign

/-- **Bosq (2000) Lemma 4.3 for approximation numbers with automatic sign alignment.** -/
theorem bosq_eigenvector_perturbation_singularValue_signAlign
    {T T_hat : H →L[ℝ] H} {b : HilbertBasis ℕ ℝ H}
    (hb : ∀ k : ℕ, T (b k) = (T.singularValue k : ℝ) • b k) {l : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k ≠ l, δ ≤ |(T.singularValue l : ℝ) - T.singularValue k|)
    {v : H} (hv : ‖v‖ = 1) (hTv : T_hat v = (T_hat.singularValue l : ℝ) • v) :
    ‖signAlign v (b l) - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖ :=
  bosq_eigenvector_perturbation_singularValue hb hδ hgap (by rw [norm_signAlign, hv])
    (apply_signAlign_eq_smul T_hat hTv) (inner_signAlign_nonneg v (b l))

/-- **Combined ordered eigenbasis existence and Bosq Lemma 4.3 bound** for an injective
positive compact operator on a real Hilbert space. -/
theorem IsPositive.exists_hilbertBasis_bosq_eigenvector_perturbation [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) (hker : LinearMap.ker (T : H →ₗ[ℝ] H) = ⊥) {l : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k ≠ l, δ ≤ |(T.singularValue l : ℝ) - T.singularValue k|) :
    ∃ b : HilbertBasis ℕ ℝ H,
      (∀ k : ℕ, T (b k) = (T.singularValue k : ℝ) • b k) ∧
      ∀ (T_hat : H →L[ℝ] H) (v : H), ‖v‖ = 1 →
        T_hat v = (T_hat.singularValue l : ℝ) • v →
        ‖signAlign v (b l) - b l‖ ≤ (2 * Real.sqrt 2 / δ) * ‖T_hat - T‖ := by
  obtain ⟨b, hb, _⟩ :=
    hT.exists_hilbertBasis_nat_eigenvalues_eq_singularValue_of_ker_eq_bot hinf hTc hker
  have hb' : ∀ k : ℕ, T (b k) = (T.singularValue k : ℝ) • b k := fun k ↦ by simpa using hb k
  exact ⟨b, hb', fun T_hat v hv hTv ↦
    bosq_eigenvector_perturbation_singularValue_signAlign hb' hδ hgap hv hTv⟩

end BosqCore

section SpectralGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The local spectral gap around index `l` of a nonincreasing sequence `lam : ℕ → ℝ`:
`lam 0 - lam 1` at `l = 0`, and `min (lam (l - 1) - lam l) (lam l - lam (l + 1))` for `l ≥ 1`.
-/
noncomputable def eigenGap (lam : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then lam 0 - lam 1 else min (lam (l - 1) - lam l) (lam l - lam (l + 1))

/-- Definitional formula for `eigenGap`. -/
theorem eigenGap_def (lam : ℕ → ℝ) (l : ℕ) :
    eigenGap lam l =
      if l = 0 then lam 0 - lam 1 else min (lam (l - 1) - lam l) (lam l - lam (l + 1)) := by
  unfold eigenGap; rfl

@[simp]
theorem eigenGap_zero (lam : ℕ → ℝ) : eigenGap lam 0 = lam 0 - lam 1 := by simp [eigenGap_def]

@[simp]
theorem eigenGap_succ (lam : ℕ → ℝ) (l : ℕ) :
    eigenGap lam (l + 1) = min (lam l - lam (l + 1)) (lam (l + 1) - lam (l + 2)) := by
  simp [eigenGap_def]

/-- The explicit Bosq (2000) Lemma 4.3 constant `2 √2 / δ_l` expressed in terms of inverse
neighbor gaps. -/
noncomputable def bosqGapConst (lam : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 2 * Real.sqrt 2 * (lam 0 - lam 1)⁻¹
  else 2 * Real.sqrt 2 * max (lam (l - 1) - lam l)⁻¹ (lam l - lam (l + 1))⁻¹

/-- Definitional formula for `bosqGapConst`. -/
theorem bosqGapConst_def (lam : ℕ → ℝ) (l : ℕ) :
    bosqGapConst lam l =
      if l = 0 then 2 * Real.sqrt 2 * (lam 0 - lam 1)⁻¹
      else 2 * Real.sqrt 2 * max (lam (l - 1) - lam l)⁻¹ (lam l - lam (l + 1))⁻¹ := by
  unfold bosqGapConst; rfl

/-- Positivity of `eigenGap lam l` under local strict separation at `l`. -/
theorem eigenGap_pos_of_antitone {lam : ℕ → ℝ} {l : ℕ}
    (hsep : (l = 0 → lam 1 < lam 0) ∧ (0 < l → lam l < lam (l - 1) ∧ lam (l + 1) < lam l)) :
    0 < eigenGap lam l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [hsep.1 rfl]
  · obtain ⟨h1, h2⟩ := hsep.2 hl; simp [eigenGap_def, hl.ne', h1, h2]

/-- For an antitone sequence locally strictly separated at `l`, `eigenGap lam l` bounds
`|lam l - lam k|` from below for every `k ≠ l`. -/
theorem eigenGap_le_abs_sub_of_antitone {lam : ℕ → ℝ} (hanti : Antitone lam) {l : ℕ}
    (hsep : (l = 0 → lam 1 < lam 0) ∧ (0 < l → lam l < lam (l - 1) ∧ lam (l + 1) < lam l))
    {k : ℕ} (hk : k ≠ l) :
    eigenGap lam l ≤ |lam l - lam k| := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hle := hanti (Nat.pos_of_ne_zero hk); have hlt := hsep.1 rfl
    rw [eigenGap_zero, abs_of_nonneg (by linarith)]; linarith
  · rw [eigenGap_def]; split_ifs with h
    · exact absurd h hl.ne'
    · obtain ⟨h1, h2⟩ := hsep.2 hl
      rcases lt_or_gt_of_ne hk with hkl | hlk
      · have hle : lam (l - 1) ≤ lam k := hanti (Nat.le_pred_of_lt hkl)
        rw [abs_of_nonpos (by linarith)]; exact (min_le_left _ _).trans (by linarith)
      · have hle : lam k ≤ lam (l + 1) := hanti (Nat.succ_le_of_lt hlk)
        rw [abs_of_nonneg (by linarith)]; exact (min_le_right _ _).trans (by linarith)

/-- Identity `2 * Real.sqrt 2 / eigenGap lam l = bosqGapConst lam l` under local separation. -/
theorem two_mul_sqrt_two_div_eigenGap_eq_bosqGapConst {lam : ℕ → ℝ} {l : ℕ}
    (hsep : (l = 0 → lam 1 < lam 0) ∧ (0 < l → lam l < lam (l - 1) ∧ lam (l + 1) < lam l)) :
    2 * Real.sqrt 2 / eigenGap lam l = bosqGapConst lam l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [eigenGap_zero, bosqGapConst_def, div_eq_mul_inv]; simp
  · rw [eigenGap_def, bosqGapConst_def, div_eq_mul_inv]; split_ifs with h
    · exact absurd h hl.ne'
    · congr 1; obtain ⟨h1, h2⟩ := hsep.2 hl
      have ha : 0 < lam (l - 1) - lam l := sub_pos.mpr h1
      have hb : 0 < lam l - lam (l + 1) := sub_pos.mpr h2
      by_cases hab : lam (l - 1) - lam l ≤ lam l - lam (l + 1)
      · rw [min_eq_left hab, max_eq_left ((inv_le_inv₀ hb ha).mpr hab)]
      · have hba : lam l - lam (l + 1) ≤ lam (l - 1) - lam l := le_of_not_ge hab
        rw [min_eq_right hba, max_eq_right ((inv_le_inv₀ ha hb).mpr hba)]

/-- For a strictly decreasing sequence `lam : ℕ → ℝ`, `0 < eigenGap lam l` for every `l`. -/
theorem strictAnti_eigenGap_pos {lam : ℕ → ℝ} (hlam : StrictAnti lam) (l : ℕ) :
    0 < eigenGap lam l :=
  eigenGap_pos_of_antitone
    ⟨fun _ ↦ hlam Nat.zero_lt_one, fun hl ↦ ⟨hlam (Nat.pred_lt hl.ne'), hlam (Nat.lt_succ_self l)⟩⟩

/-- For a strictly decreasing sequence `lam : ℕ → ℝ`, `eigenGap lam l ≤ |lam l - lam k|` for
every `k ≠ l`. -/
theorem strictAnti_eigenGap_le_abs_sub {lam : ℕ → ℝ} (hlam : StrictAnti lam) {l k : ℕ}
    (hk : k ≠ l) :
    eigenGap lam l ≤ |lam l - lam k| :=
  eigenGap_le_abs_sub_of_antitone hlam.antitone
    ⟨fun _ ↦ hlam Nat.zero_lt_one, fun hl ↦ ⟨hlam (Nat.pred_lt hl.ne'), hlam (Nat.lt_succ_self l)⟩⟩
    hk

/-- **Bosq (2000) Lemma 4.3 with explicit inverse-gap constant `bosqGapConst`.** -/
theorem bosq_eigenvector_perturbation_of_strictAnti
    {T T_hat : H →L[ℝ] H} {b : HilbertBasis ℕ ℝ H} {lam : ℕ → ℝ}
    (hb : ∀ k : ℕ, T (b k) = lam k • b k) (hlam : StrictAnti lam) (l : ℕ)
    {v : H} (hv : ‖v‖ = 1) {μ : ℝ} (hTv : T_hat v = μ • v) (hμ : |μ - lam l| ≤ ‖T_hat - T‖) :
    ‖signAlign v (b l) - b l‖ ≤ bosqGapConst lam l * ‖T_hat - T‖ := by
  have hsep : (l = 0 → lam 1 < lam 0) ∧ (0 < l → lam l < lam (l - 1) ∧ lam (l + 1) < lam l) :=
    ⟨fun _ ↦ hlam Nat.zero_lt_one, fun hl ↦ ⟨hlam (Nat.pred_lt hl.ne'), hlam (Nat.lt_succ_self l)⟩⟩
  rw [← two_mul_sqrt_two_div_eigenGap_eq_bosqGapConst hsep]
  exact bosq_eigenvector_perturbation_of_hilbertBasis_signAlign hb
    (strictAnti_eigenGap_pos hlam l) (fun k hk ↦ strictAnti_eigenGap_le_abs_sub hlam hk) hv hTv hμ

end SpectralGap

end BosqPerturbation

/-! ### Section 5: Concrete `EuclideanSpace ℝ (Fin 2)` Positive and Sharpness Witnesses -/

section ConcreteWitnesses

private noncomputable def diagE2 (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • rankOne ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    b • rankOne ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private lemma basisFun_e2_inner :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ⟪e 0, e 0⟫_ℝ = 1 ∧ ⟪e 1, e 1⟫_ℝ = 1 ∧ ⟪e 0, e 1⟫_ℝ = 0 ∧ ⟪e 1, e 0⟫_ℝ = 0 := by
  intro e
  refine ⟨?_, ?_, e.orthonormal.inner_eq_zero (by decide), e.orthonormal.inner_eq_zero (by decide)⟩
  · rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one 0, one_pow]
  · rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one 1, one_pow]

private lemma diagE2_apply_basis (a b : ℝ) :
    diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      a • EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
    diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      b • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  obtain ⟨h00, h11, h01, h10⟩ := basisFun_e2_inner
  exact ⟨by simp only [diagE2, add_apply, smul_apply, rankOne_apply, h00, h10, one_smul, zero_smul,
      smul_zero, add_zero],
    by simp only [diagE2, add_apply, smul_apply, rankOne_apply, h01, h11, one_smul, zero_smul,
      smul_zero, zero_add]⟩

private lemma isPositive_diagE2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (diagE2 a b).IsPositive :=
  ((isPositive_rankOne_self (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smul_of_nonneg ha).add
    ((isPositive_rankOne_self (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smul_of_nonneg hb)

private lemma singularValue_diagE2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    ((diagE2 a b).singularValue 0 : ℝ) = a ∧ ((diagE2 a b).singularValue 1 : ℝ) = b := by
  obtain ⟨h0, h1⟩ := diagE2_apply_basis a b
  have hpair : Pairwise fun i j : Fin 2 ↦
      ⟪diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ i),
        diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ j)⟫_ℝ = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only
    · exact absurd rfl hij
    · change ⟪diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 1)⟫_ℝ = 0
      rw [h0, h1, inner_smul_left, inner_smul_right, basisFun_e2_inner.2.2.1, mul_zero, mul_zero]
    · change ⟪diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 1),
        diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 0)⟫_ℝ = 0
      rw [h0, h1, inner_smul_left, inner_smul_right, basisFun_e2_inner.2.2.2, mul_zero, mul_zero]
    · exact absurd rfl hij
  have hanti : Antitone fun k : Fin 2 ↦ ‖diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ k)‖ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only
    · exact le_rfl
    · change ‖diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ ≤
        ‖diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖
      rw [h0, h1, norm_smul, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one, mul_one, mul_one,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; exact hba
    · exact absurd hij (by decide)
    · exact le_rfl
  have hs := ContinuousLinearMap.singularValue_eq_of_pairwise_inner_eq_zero
    (T := diagE2 a b) (e := EuclideanSpace.basisFun (Fin 2) ℝ) hpair
    (Equiv.refl (Fin 2)).toEmbedding hanti (fun i hi ↦ absurd (Set.mem_range_self i) hi)
  refine ⟨?_, ?_⟩
  · have h0' : ((diagE2 a b).singularValue 0 : ℝ) =
        ‖diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ := congrArg NNReal.toReal (hs 0)
    rw [h0, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one, mul_one,
      Real.norm_of_nonneg ha] at h0'; exact h0'
  · have h1' : ((diagE2 a b).singularValue 1 : ℝ) =
        ‖diagE2 a b (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := congrArg NNReal.toReal (hs 1)
    rw [h1, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one, mul_one,
      Real.norm_of_nonneg hb] at h1'; exact h1'

private lemma basisFun_e2_span_ne :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e 1)) ≠
      Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e 0)) := by
  intro e heq; obtain ⟨h00, _, h01, _⟩ := basisFun_e2_inner
  have hmem : e 1 ∈ Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e 0)) :=
    heq ▸ Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by simpa [Set.range_const] using hmem)
  rw [← hc, inner_smul_right, h00, mul_one] at h01
  rw [h01, zero_smul] at hc; exact e.orthonormal.ne_zero 1 hc.symm

/-- **Ky Fan equality attainment and subspace-failure witness on `EuclideanSpace ℝ (Fin 2)`.**
For `T = diag(2, 1)`, `φ = ![e₀]` attains the Ky Fan `1`-sum `2` and spans `E₁`, whereas
`w = ![e₁]` does not span `E₁` and fails equality (`1 ≠ 2`). -/
theorem kyFan_fin2_attainment_and_failure_witness :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • rankOne ℝ (e 0) (e 0) + (1 : ℝ) • rankOne ℝ (e 1) (e 1)
    let φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 1
    T.IsPositive ∧ T.singularValue 1 < T.singularValue 0 ∧
      Orthonormal ℝ φ ∧ Orthonormal ℝ w ∧
      (∑ i : Fin 1, RCLike.re ⟪φ i, T (φ i)⟫_ℝ = ∑ i ∈ Finset.range 1, (T.singularValue i : ℝ)) ∧
      Submodule.span ℝ (Set.range w) ≠ Submodule.span ℝ (Set.range φ) ∧
      ∑ i : Fin 1, RCLike.re ⟪w i, T (w i)⟫_ℝ ≠ ∑ i ∈ Finset.range 1, (T.singularValue i : ℝ) := by
  intro e T φ w
  have hTeq : T = diagE2 2 1 := rfl
  have hpos : T.IsPositive := hTeq ▸ isPositive_diagE2 (by norm_num) (by norm_num)
  obtain ⟨hs0, hs1⟩ :=
    singularValue_diagE2 (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [← hTeq] at hs0 hs1
  have hgap : T.singularValue 1 < T.singularValue 0 := by
    rw [← NNReal.coe_lt_coe, hs0, hs1]; norm_num
  have hφ : Orthonormal ℝ φ := orthonormal_subsingleton_iff.mpr fun _ ↦ e.orthonormal.norm_eq_one 0
  have hw : Orthonormal ℝ w := orthonormal_subsingleton_iff.mpr fun _ ↦ e.orthonormal.norm_eq_one 1
  have hφ_eig : ∀ i : Fin 1, T (φ i) = ((T.singularValue i : ℝ) : ℝ) • φ i := fun i ↦ by
    fin_cases i; change T (e 0) = ((T.singularValue 0 : ℝ) : ℝ) • e 0
    rw [hs0, hTeq]; exact (diagE2_apply_basis 2 1).1
  refine ⟨hpos, hgap, hφ, hw,
    (hpos.sum_re_inner_eq_sum_singularValue_iff le_rfl hgap hφ hφ hφ_eig).mpr rfl,
    basisFun_e2_span_ne, ?_⟩
  rw [ne_eq, hpos.sum_re_inner_eq_sum_singularValue_iff le_rfl hgap hφ hw hφ_eig]
  exact basisFun_e2_span_ne

/-- **Spectral-gap sharpness witness for Ky Fan equality on `EuclideanSpace ℝ (Fin 2)`.**
For `T = diag(2, 2)` (`T.singularValue 0 = T.singularValue 1 = 2`), `w = ![e₁]` attains the Ky Fan
`1`-sum `2` yet does not span `span {e₀}`. -/
theorem kyFan_fin2_gap_sharpness_witness :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • rankOne ℝ (e 0) (e 0) + (2 : ℝ) • rankOne ℝ (e 1) (e 1)
    let φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 1
    T.IsPositive ∧ T.singularValue 1 = T.singularValue 0 ∧
      Orthonormal ℝ φ ∧ Orthonormal ℝ w ∧
      (∑ i : Fin 1, RCLike.re ⟪w i, T (w i)⟫_ℝ = ∑ i ∈ Finset.range 1, (T.singularValue i : ℝ)) ∧
      Submodule.span ℝ (Set.range w) ≠ Submodule.span ℝ (Set.range φ) := by
  intro e T φ w
  have hTeq : T = diagE2 2 2 := rfl
  obtain ⟨hs0, hs1⟩ := singularValue_diagE2 (a := 2) (b := 2) (by norm_num) (by norm_num) le_rfl
  rw [← hTeq] at hs0 hs1
  refine ⟨hTeq ▸ isPositive_diagE2 (by norm_num) (by norm_num),
    NNReal.coe_injective (by rw [hs0, hs1]),
    orthonormal_subsingleton_iff.mpr fun _ ↦ e.orthonormal.norm_eq_one 0,
    orthonormal_subsingleton_iff.mpr fun _ ↦ e.orthonormal.norm_eq_one 1, ?_, basisFun_e2_span_ne⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Finset.range_one, RCLike.re_to_real]
  change ⟪e 1, T (e 1)⟫_ℝ = (T.singularValue 0 : ℝ)
  rw [hs0, hTeq, (diagE2_apply_basis 2 2).2, inner_smul_right, basisFun_e2_inner.2.1, mul_one]

/-- **Bosq Lemma 4.3 rotated positive-operator witness on `EuclideanSpace ℝ (Fin 2)`.**
Takes `T = diag(3, 1)` (`δ = 2`) and its rotation `T_hat = I + 2 • rankOne u u` along
`u = (4/5) • e₀ + (3/5) • e₁`, verifying `‖T_hat - T‖ = 6 / 5` and Bosq's inequality
`‖signAlign (-u) e₀ - e₀‖ ≤ (2 * √2 / 2) * ‖T_hat - T‖`. -/
theorem bosq_fin2_rotated_witness :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (3 : ℝ) • rankOne ℝ (e 0) (e 0) + (1 : ℝ) • rankOne ℝ (e 1) (e 1)
    let u : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • e 0 + (3 / 5 : ℝ) • e 1
    let T_hat : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (2 : ℝ) • rankOne ℝ u u
    T.IsPositive ∧ T_hat.IsPositive ∧ ‖u‖ = 1 ∧ T_hat u = (3 : ℝ) • u ∧
      ‖T_hat - T‖ = 6 / 5 ∧
      ‖signAlign (-u) (e 0) - e 0‖ ≤ (2 * Real.sqrt 2 / 2) * ‖T_hat - T‖ := by
  intro e T u T_hat
  have hTeq : T = diagE2 3 1 := rfl
  have h00 : ⟪e 0, e 0⟫_ℝ = 1 := basisFun_e2_inner.1
  have h11 : ⟪e 1, e 1⟫_ℝ = 1 := basisFun_e2_inner.2.1
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := basisFun_e2_inner.2.2.1
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := basisFun_e2_inner.2.2.2
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      simp only [u, @norm_sq_eq_re_inner ℝ, RCLike.re_to_real, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, h00, h11, h01, h10]; norm_num
    nlinarith [norm_nonneg u]
  have hu_eig : T_hat u = (3 : ℝ) • u := by
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    dsimp only [T_hat]; simp only [add_apply, id_apply, smul_apply, rankOne_apply, huu, one_smul]
    module
  have hT_id : T = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (2 : ℝ) • rankOne ℝ (e 0) (e 0) := by
    apply e.toHilbertBasis.ext_inner_apply e.toHilbertBasis
    intro i j; fin_cases i <;> fin_cases j <;>
      simp only [e.coe_toHilbertBasis, Fin.zero_eta, Fin.isValue, Fin.mk_one, T, add_apply,
        smul_apply, rankOne_apply, id_apply, h00, h11, h01, h10, one_smul, inner_add_right,
        inner_smul_right] <;> norm_num
  have hdiff_norm_pt : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(T_hat - T) x‖ = (6 / 5 : ℝ) * ‖x‖ := by
    intro x; let c0 := ⟪e 0, x⟫_ℝ; let c1 := ⟪e 1, x⟫_ℝ
    have hx_sq : ‖x‖ ^ 2 = c0 ^ 2 + c1 ^ 2 := by
      have hs := e.sum_sq_norm_inner_right x
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hs; exact hs.symm
    have hdiff_comb : (T_hat - T) x =
        ((-(18 / 25 : ℝ) * c0 + (24 / 25 : ℝ) * c1) • e 0 +
          ((24 / 25 : ℝ) * c0 + (18 / 25 : ℝ) * c1) • e 1) := by
      have hdiff_eq : (T_hat - T) x = (2 : ℝ) • (⟪u, x⟫_ℝ • u - c0 • e 0) := by
        rw [sub_apply, hT_id]; dsimp only [T_hat]
        simp only [add_apply, id_apply, smul_apply, rankOne_apply, c0]; module
      have hux : ⟪u, x⟫_ℝ = (4 / 5 : ℝ) * c0 + (3 / 5 : ℝ) * c1 := by
        simp only [u, inner_add_left, inner_smul_left, RCLike.conj_to_real, c0, c1]
      rw [hdiff_eq, hux]; dsimp only [u]; module
    have hdiff_sq : ‖(T_hat - T) x‖ ^ 2 = ((6 / 5 : ℝ) * ‖x‖) ^ 2 := by
      rw [hdiff_comb, @norm_sq_eq_re_inner ℝ, RCLike.re_to_real]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h00, h11, h01, h10]; rw [mul_pow, hx_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hdiff_sq
  have hnorm_diff : ‖T_hat - T‖ = 6 / 5 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦
      (hdiff_norm_pt x).le) ?_
    have h0 := (T_hat - T).le_opNorm (e 0)
    rw [hdiff_norm_pt, e.orthonormal.norm_eq_one 0, mul_one, mul_one] at h0; exact h0
  let b := e.toHilbertBasis; let lam : Fin 2 → ℝ := ![3, 1]
  have hb : ∀ k : Fin 2, T (b k) = lam k • b k := fun k ↦ by
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, b, e.coe_toHilbertBasis, lam, Matrix.cons_val_zero]
      rw [hTeq]; exact (diagE2_apply_basis 3 1).1
    · simp only [Fin.mk_one, Fin.isValue, b, e.coe_toHilbertBasis, lam, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [hTeq]; exact (diagE2_apply_basis 3 1).2
  have hgap : ∀ k ≠ (0 : Fin 2), (2 : ℝ) ≤ |lam 0 - lam k| := fun k hk ↦ by
    fin_cases k; exacts [absurd rfl hk, by norm_num [lam]]
  have hbosq := bosq_eigenvector_perturbation_of_hilbertBasis_signAlign (T := T) (T_hat := T_hat)
    hb (l := 0) (δ := 2) (by norm_num) hgap (v := -u) (by simpa using hu_norm) (μ := 3)
    (by rw [map_neg, hu_eig, smul_neg]) (by simp [lam, norm_nonneg])
  exact ⟨hTeq ▸ isPositive_diagE2 (by norm_num) (by norm_num),
    isPositive_id.add ((isPositive_rankOne_self u).smul_of_nonneg (by norm_num)),
    hu_norm, hu_eig, hnorm_diff, by simpa [b] using hbosq⟩

end ConcreteWitnesses

end ContinuousLinearMap
