module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Basic

import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.CodingTools
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Ahlswede's Positivity Dichotomy for AVC Maximum-Error Capacity

Ahlswede's (1978) complete characterization of positive deterministic-code maximum-error capacity
for discrete memoryless arbitrarily varying channels (AVCs) $W : X \times S \to \mathrm{PMF}\,Y$:
$$C_{\max}(W) > 0 \iff \exists x, \hat{x} \in X,\quad \mathcal{I}(W, x) \cap \mathcal{I}(W, \hat{x})
= \emptyset.$$

1. **Converse (`avcMaxCapacity_eq_zero_of_forall_not_disjoint`)**: if every pair of input
   symbols $x, \hat{x} \in X$ has intersecting output convex hulls $\mathcal{I}(W, x) \cap
   \mathcal{I}(W, \hat{x}) \neq \emptyset$, then for any two distinct messages $m_0 \neq m_1$,
   coordinatewise state-averaging distributions $q_0(i), q_1(i) \in \mathrm{PMF}\,S$ match the
   single-letter output laws at every block coordinate. Their independent product state laws
   $Q_0 = \bigotimes_{i=1}^n q_0(i)$ and $Q_1 = \bigotimes_{i=1}^n q_1(i)$ induce identical
   output distributions on $Y^n$, forcing worst-case maximum block error at least $1 / 2$ whenever
   $M \ge 2$ and hence $C_{\max}(W) = 0$.
2. **Hyperplane separation (`exists_separating_test_of_disjoint_outputConvexHull`)**: when
   $\mathcal{I}(W, x_0) \cap \mathcal{I}(W, x_1) = \emptyset$, embedding $\mathrm{PMF}\,Y$ into
   $\mathbb{R}^Y$ exhibits $\mathcal{I}(W, x_0)$ and $\mathcal{I}(W, x_1)$ as disjoint nonempty
   compact convex sets; the geometric Hahn–Banach separation theorem yields a $[0, 1]$-valued
   test function $\psi : Y \to [0, 1]$ and thresholds $p_0 < q_0$ uniformly separating
   $W(\cdot \mid x_0, s)$ from $W(\cdot \mid x_1, s)$ across all $s \in S$.
3. **Concatenated Hamming-code achievability (`avcMaxCapacity_pos_of_disjoint`)**: repeating $x_0$
   or $x_1$ across inner blocks of fixed length $k$ reduces decoding each block to a Chebyshev
   empirical-mean test with error at most $1 / 16$ under arbitrary state sequences; concatenating
   $m$ inner blocks with a binary code of pairwise Hamming distance $> m / 4$ and cardinality
   $\ge (27 / 16)^{\lfloor m / 4 \rfloor}$ achieves positive rate
   $\log_2(27 / 16) / (8 k) > 0$ with maximum block error $O(1 / n) \to 0$.
4. **Equivalence and non-vacuity witnesses (`avcMaxCapacity_pos_iff`,
   `avcMaxCapacity_eq_zero_iff`)**: equivalence of $C_{\max}(W) > 0$ with disjointness of two
   output convex hulls, state-varying binary witnesses on `Bool`, and a three-input binary-output
   non-symmetrizable AVC with pairwise-intersecting output convex hulls and $C_{\max}(W) = 0$.

## Main declarations

- `PaperLib.InformationTheory.avcMaxBlockError_ge_half_of_forall_not_disjoint`,
  `PaperLib.InformationTheory.not_isAchievableAVCMaxRate_of_forall_not_disjoint`,
  `PaperLib.InformationTheory.avcMaxCapacity_eq_zero_of_forall_not_disjoint`.
- `PaperLib.InformationTheory.exists_separating_test_of_disjoint_outputConvexHull`,
  `PaperLib.InformationTheory.exists_pos_isAchievableAVCMaxRate_of_disjoint`,
  `PaperLib.InformationTheory.avcMaxCapacity_pos_of_disjoint`.
- `PaperLib.InformationTheory.avcMaxCapacity_pos_iff`,
  `PaperLib.InformationTheory.avcMaxCapacity_eq_zero_iff`,
  `PaperLib.InformationTheory.avcMaxCapacity_eq_zero_iff_inter_nonempty`.
- `PaperLib.InformationTheory.jammedFlipBoolAVC`,
  `PaperLib.InformationTheory.jammedFlipBoolAVC_def`,
  `PaperLib.InformationTheory.jammedFlipBoolAVC_apply`,
  `PaperLib.InformationTheory.not_disjoint_outputConvexHull_jammedFlipBoolAVC`,
  `PaperLib.InformationTheory.avcMaxCapacity_jammedFlipBoolAVC`,
  `PaperLib.InformationTheory.noisySeparatedBoolAVC`,
  `PaperLib.InformationTheory.noisySeparatedBoolAVC_def`,
  `PaperLib.InformationTheory.noisySeparatedBoolAVC_apply`,
  `PaperLib.InformationTheory.disjoint_outputConvexHull_noisySeparatedBoolAVC`,
  `PaperLib.InformationTheory.avcMaxCapacity_pos_noisySeparatedBoolAVC`,
  `PaperLib.InformationTheory.nonSymmIntersectingAVC`,
  `PaperLib.InformationTheory.nonSymmIntersectingAVC_def`,
  `PaperLib.InformationTheory.nonSymmIntersectingAVC_apply`,
  `PaperLib.InformationTheory.not_isSymmetrizable_nonSymmIntersectingAVC`,
  `PaperLib.InformationTheory.not_disjoint_outputConvexHull_nonSymmIntersectingAVC`,
  `PaperLib.InformationTheory.avcMaxCapacity_nonSymmIntersectingAVC`,
  `PaperLib.InformationTheory.exists_bool_avc_max_capacity_dichotomy`,
  `PaperLib.InformationTheory.exists_fin3_avc_not_symmetrizable_max_capacity_zero`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set InformationTheory

namespace PaperLib.InformationTheory

/-! ### Converse: intersecting output convex hulls force zero maximum-error capacity -/

section Converse

variable {X Y S : Type*}

private lemma pi_bind_pi [Finite S] (n : ℕ) (p : Fin n → PMF S) (K : Fin n → S → PMF Y) :
    (PMF.pi p).bind (fun s ↦ PMF.pi (fun i ↦ K i (s i))) =
      PMF.pi (fun i ↦ (p i).bind (K i)) := by
  let _ : Fintype S := Fintype.ofFinite S
  ext y
  rw [PMF.bind_apply, tsum_fintype, PMF.pi_apply]
  simp_rw [PMF.pi_apply, PMF.bind_apply, tsum_fintype, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i s_i ↦ p i s_i * K i s_i (y i)).symm

private lemma sum_toReal_mul_avcCodeWordError [Fintype Y] [Fintype S] {n M : ℕ}
    (W : AVC X Y S) (C : ChannelBlockCode X Y n M) (Q : PMF (Fin n → S)) (m : Fin M) :
    (∑ s : Fin n → S, (Q s).toReal * avcCodeWordError W C s m) =
      ∑ y : Fin n → Y,
        if C.decoder y ≠ m then (Q.bind (fun s ↦ avcExtend n W (C.encoder m) s) y).toReal
        else 0 := by
  have hpt : ∀ y : Fin n → Y,
      (Q.bind (fun s ↦ avcExtend n W (C.encoder m) s) y).toReal =
        ∑ s : Fin n → S, (Q s).toReal * (avcExtend n W (C.encoder m) s y).toReal := fun y ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (Q.apply_ne_top s)
        ((avcExtend n W (C.encoder m) s).apply_ne_top y)]
    exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul
  have hite : ∀ s : Fin n → S,
      (Q s).toReal * avcCodeWordError W C s m =
        ∑ y : Fin n → Y,
          if C.decoder y ≠ m then (Q s).toReal * (avcExtend n W (C.encoder m) s y).toReal
          else 0 := fun s ↦ by
    rw [avcCodeWordError_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [hpt y]
  · simp

/-- **Two-codeword product-state converse bound**: if `2 ≤ M` and every pair of input symbols has
non-disjoint output convex hulls, then every deterministic `(n, M)` block code `C` suffers
worst-case maximum block error at least `1 / 2`. -/
theorem avcMaxBlockError_ge_half_of_forall_not_disjoint [Fintype Y] [Finite S] {n M : ℕ}
    (hM : 2 ≤ M) {W : AVC X Y S}
    (h : ∀ x x' : X, ¬ Disjoint (outputConvexHull W x) (outputConvexHull W x'))
    (C : ChannelBlockCode X Y n M) :
    (1 / 2 : ℝ) ≤ avcMaxBlockError W C := by
  have _ : Fintype S := Fintype.ofFinite S
  let m₀ : Fin M := ⟨0, by omega⟩
  let m₁ : Fin M := ⟨1, by omega⟩
  have hm01 : m₀ ≠ m₁ := Fin.ne_of_val_ne (by simp [m₀, m₁])
  let x₀ : Fin n → X := C.encoder m₀
  let x₁ : Fin n → X := C.encoder m₁
  have hex : ∀ i : Fin n, ∃ q₀ q₁ : PMF S, q₀.bind (W (x₀ i)) = q₁.bind (W (x₁ i)) := fun i ↦ by
    obtain ⟨p, hp₀, hp₁⟩ := Set.not_disjoint_iff.mp (h (x₀ i) (x₁ i))
    obtain ⟨q₀, rfl⟩ := mem_outputConvexHull_iff.mp hp₀
    obtain ⟨q₁, hq₁⟩ := mem_outputConvexHull_iff.mp hp₁
    exact ⟨q₀, q₁, hq₁.symm⟩
  choose q₀ q₁ hq_eq using hex
  let Q₀ : PMF (Fin n → S) := PMF.pi q₀
  let Q₁ : PMF (Fin n → S) := PMF.pi q₁
  have hP_eq :
      Q₀.bind (fun s ↦ avcExtend n W x₀ s) = Q₁.bind (fun s ↦ avcExtend n W x₁ s) := by
    simp only [Q₀, Q₁, avcExtend_def]
    rw [pi_bind_pi, pi_bind_pi]
    congr 1
    funext i
    exact hq_eq i
  let P : PMF (Fin n → Y) := Q₀.bind (fun s ↦ avcExtend n W x₀ s)
  let E₀ : ℝ := ∑ s : Fin n → S, (Q₀ s).toReal * avcCodeWordError W C s m₀
  let E₁ : ℝ := ∑ s : Fin n → S, (Q₁ s).toReal * avcCodeWordError W C s m₁
  have hsum_ge_one : 1 ≤ E₀ + E₁ := by
    have hE₀ : E₀ = ∑ y : Fin n → Y, if C.decoder y ≠ m₀ then (P y).toReal else 0 :=
      sum_toReal_mul_avcCodeWordError W C Q₀ m₀
    have hE₁ : E₁ = ∑ y : Fin n → Y, if C.decoder y ≠ m₁ then (P y).toReal else 0 := by
      dsimp only [E₁]
      rw [sum_toReal_mul_avcCodeWordError W C Q₁ m₁]
      change (∑ y : Fin n → Y, if C.decoder y ≠ m₁ then
        (Q₁.bind (fun s ↦ avcExtend n W x₁ s) y).toReal else 0) = _
      rw [← hP_eq]
    rw [hE₀, hE₁, ← Finset.sum_add_distrib]
    refine (P.sum_toReal_eq_one).symm.trans_le (Finset.sum_le_sum fun y _ ↦ ?_)
    have hP_nn : 0 ≤ (P y).toReal := ENNReal.toReal_nonneg
    by_cases hym : C.decoder y = m₀
    · have hym' : C.decoder y ≠ m₁ := hym ▸ hm01
      split_ifs <;> linarith
    · split_ifs <;> linarith
  have hE₀_le : E₀ ≤ avcMaxBlockError W C := by
    calc E₀
        ≤ ∑ s : Fin n → S, (Q₀ s).toReal * avcMaxBlockError W C :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            ((avcCodeWordError_le_avcStateMaxBlockError W C s m₀).trans
              (avcStateMaxBlockError_le_avcMaxBlockError W C s)) ENNReal.toReal_nonneg
      _ = avcMaxBlockError W C := by
          rw [← Finset.sum_mul, Q₀.sum_toReal_eq_one, one_mul]
  have hE₁_le : E₁ ≤ avcMaxBlockError W C := by
    calc E₁
        ≤ ∑ s : Fin n → S, (Q₁ s).toReal * avcMaxBlockError W C :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            ((avcCodeWordError_le_avcStateMaxBlockError W C s m₁).trans
              (avcStateMaxBlockError_le_avcMaxBlockError W C s)) ENNReal.toReal_nonneg
      _ = avcMaxBlockError W C := by
          rw [← Finset.sum_mul, Q₁.sum_toReal_eq_one, one_mul]
  linarith

/-- If every pair of input symbols has non-disjoint output convex hulls, then no strictly positive
rate `0 < R` is achievable under maximum block error. -/
theorem not_isAchievableAVCMaxRate_of_forall_not_disjoint [Fintype Y] [Finite S]
    {W : AVC X Y S}
    (h : ∀ x x' : X, ¬ Disjoint (outputConvexHull W x) (outputConvexHull W x'))
    {R : ℝ} (hR : 0 < R) :
    ¬ IsAchievableAVCMaxRate W R := by
  rw [isAchievableAVCMaxRate_iff]
  rintro ⟨_, M, C, hM, herr⟩
  let N : ℕ := Nat.floor (1 / R) + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNR_gt1 : 1 < (N : ℝ) * R := by
    have hlt : 1 / R < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / R)
    exact (div_lt_iff₀ hR).mp hlt
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ avcMaxBlockError W (C n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : 1 ≤ n := hN_ge1.trans hn
    obtain ⟨_, hRn⟩ := hM n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_gt1 : 1 < Real.logb 2 (M n) := by
      have h1 : (N : ℝ) * R ≤ (n : ℝ) * R :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hR.le
      have h2 : (n : ℝ) * R ≤ Real.logb 2 (M n) := by linarith [(le_div_iff₀ hn_pos).mp hRn]
      linarith
    have hMn_ne0 : M n ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, Real.logb_zero] at hlog_gt1
      linarith
    have hMn_ne1 : M n ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one, Real.logb_one] at hlog_gt1
      linarith
    have hMn2 : 2 ≤ M n := by omega
    exact avcMaxBlockError_ge_half_of_forall_not_disjoint hMn2 h (C n)
  have hlim : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto herr hev
  linarith

private lemma not_isAchievableAVCMaxRate_of_isEmpty [IsEmpty X] [Fintype Y]
    (W : AVC X Y S) (R : ℝ) : ¬ IsAchievableAVCMaxRate W R := by
  rw [isAchievableAVCMaxRate_iff]
  rintro ⟨_, M, C, hM, _⟩
  exact IsEmpty.false ((C 1).encoder ⟨0, (hM 1 le_rfl).1⟩ ⟨0, Nat.zero_lt_one⟩)

/-- **Ahlswede's maximum-error AVC converse**: if every pair of input symbols has non-disjoint
output convex hulls, then `avcMaxCapacity W = 0`. -/
theorem avcMaxCapacity_eq_zero_of_forall_not_disjoint [Finite X] [Fintype Y] [Finite S]
    [Nonempty S] (W : AVC X Y S)
    (h : ∀ x x' : X, ¬ Disjoint (outputConvexHull W x) (outputConvexHull W x')) :
    avcMaxCapacity W = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hemp : {R : ℝ | IsAchievableAVCMaxRate W R} = ∅ :=
      Set.eq_empty_of_forall_notMem fun R hR ↦ not_isAchievableAVCMaxRate_of_isEmpty W R hR
    rw [avcMaxCapacity_def, hemp, Real.sSup_empty]
  · refine le_antisymm ?_ (avcMaxCapacity_nonneg W)
    refine avcMaxCapacity_le_iff.mpr fun R hR ↦ ?_
    exact not_lt.mp fun hRpos ↦ not_isAchievableAVCMaxRate_of_forall_not_disjoint h hRpos hR

end Converse

/-! ### Geometric Hahn–Banach separation of disjoint output convex hulls -/

section HyperplaneSeparation

variable {X Y S : Type*}

private def pmfToVec (p : PMF Y) : Y → ℝ := fun y ↦ (p y).toReal

private lemma pmfToVec_injective : Function.Injective (pmfToVec (Y := Y)) := by
  intro p q hpq
  ext y
  have htr : (p y).toReal = (q y).toReal := congr_fun hpq y
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top y) (q.apply_ne_top y)).mp htr

private def probSimplexSet (S : Type*) [Fintype S] : Set (S → ℝ) :=
  {w : S → ℝ | (∀ s : S, 0 ≤ w s) ∧ ∑ s : S, w s = 1}

private lemma convex_probSimplexSet [Fintype S] : Convex ℝ (probSimplexSet S) := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun s ↦ add_nonneg (mul_nonneg ha (hw₁.1 s)) (mul_nonneg hb (hw₂.1 s)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one, hab]

private lemma isCompact_probSimplexSet [Fintype S] : IsCompact (probSimplexSet S) := by
  have heq : probSimplexSet S =
      (⋂ s : S, {w : S → ℝ | 0 ≤ w s}) ∩ {w : S → ℝ | ∑ s : S, w s = 1} := by
    ext w
    simp [probSimplexSet]
  have hclosed : IsClosed (probSimplexSet S) := by
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s))
      (isClosed_eq ?_ continuous_const)
    fun_prop
  have hsub : probSimplexSet S ⊆ Set.pi Set.univ (fun _ : S ↦ Set.Icc (0 : ℝ) 1) := by
    intro w hw s _
    refine ⟨hw.1 s, ?_⟩
    exact (Finset.single_le_sum (f := w) (fun s' _ ↦ hw.1 s') (Finset.mem_univ s)).trans_eq hw.2
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private lemma image_pmfToVec_outputConvexHull_eq [Fintype S]
    (W : AVC X Y S) (x : X) :
    ∃ T : (S → ℝ) →ₗ[ℝ] (Y → ℝ),
      Continuous T ∧ pmfToVec '' outputConvexHull W x = T '' probSimplexSet S := by
  let T : (S → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun w y ↦ ∑ s : S, w s * (W x s y).toReal
      map_add' := fun w₁ w₂ ↦ by
        ext y
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext y
        simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hT_cont : Continuous T := by
    change Continuous (fun w : S → ℝ ↦ fun y : Y ↦ ∑ s : S, w s * (W x s y).toReal)
    fun_prop
  refine ⟨T, hT_cont, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := mem_outputConvexHull_iff.mp hp
    refine ⟨fun s ↦ (q s).toReal, ⟨fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩, ?_⟩
    ext y
    change (∑ s : S, (q s).toReal * (W x s y).toReal) = (q.bind (W x) y).toReal
    rw [← avgChannel_apply W q x, toReal_avgChannel_apply]
  · rintro _ ⟨w, hw, rfl⟩
    have hw_sum : ∑ s : S, ENNReal.ofReal (w s) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hw.1 s, hw.2, ENNReal.ofReal_one]
    let q : PMF S := PMF.ofFintype (fun s ↦ ENNReal.ofReal (w s)) hw_sum
    refine ⟨q.bind (W x), mem_outputConvexHull_iff.mpr ⟨q, rfl⟩, ?_⟩
    ext y
    change (q.bind (W x) y).toReal = ∑ s : S, w s * (W x s y).toReal
    rw [← avgChannel_apply W q x, toReal_avgChannel_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [q, ENNReal.toReal_ofReal (hw.1 s)]

/-- **Hyperplane separation for disjoint output convex hulls**: if `outputConvexHull W x₀` and
`outputConvexHull W x₁` are disjoint, there exist a `[0, 1]`-valued test function `ψ : Y → ℝ` and
thresholds `p₀ < q₀` separating `W x₀ s` from `W x₁ s` uniformly across all states `s : S`. -/
theorem exists_separating_test_of_disjoint_outputConvexHull [Fintype Y] [Finite S]
    {W : AVC X Y S} {x₀ x₁ : X}
    (hdisj : Disjoint (outputConvexHull W x₀) (outputConvexHull W x₁)) :
    ∃ (ψ : Y → ℝ) (p₀ q₀ : ℝ),
      (∀ y : Y, 0 ≤ ψ y) ∧ (∀ y : Y, ψ y ≤ 1) ∧ p₀ < q₀ ∧
      (∀ s : S, ∑ y : Y, (W x₀ s y).toReal * ψ y ≤ p₀) ∧
      (∀ s : S, q₀ ≤ ∑ y : Y, (W x₁ s y).toReal * ψ y) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  obtain ⟨T₀, hT₀_cont, hK₀_eq⟩ := image_pmfToVec_outputConvexHull_eq W x₀
  obtain ⟨T₁, hT₁_cont, hK₁_eq⟩ := image_pmfToVec_outputConvexHull_eq W x₁
  let K₀ : Set (Y → ℝ) := pmfToVec '' outputConvexHull W x₀
  let K₁ : Set (Y → ℝ) := pmfToVec '' outputConvexHull W x₁
  have hK₀_conv : Convex ℝ K₀ := by
    rw [show K₀ = T₀ '' probSimplexSet S from hK₀_eq]
    exact convex_probSimplexSet.linear_image T₀
  have hK₁_conv : Convex ℝ K₁ := by
    rw [show K₁ = T₁ '' probSimplexSet S from hK₁_eq]
    exact convex_probSimplexSet.linear_image T₁
  have hK₀_comp : IsCompact K₀ := by
    rw [show K₀ = T₀ '' probSimplexSet S from hK₀_eq]
    exact isCompact_probSimplexSet.image hT₀_cont
  have hK₁_comp : IsCompact K₁ := by
    rw [show K₁ = T₁ '' probSimplexSet S from hK₁_eq]
    exact isCompact_probSimplexSet.image hT₁_cont
  have hK_disj : Disjoint K₀ K₁ := Set.disjoint_image_of_injective pmfToVec_injective hdisj
  obtain ⟨f, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hK₀_conv hK₀_comp hK₁_conv hK₁_comp.isClosed hK_disj
  let φ : Y → ℝ := fun y ↦ f (Pi.single y 1)
  let Mφ : ℝ := 1 + ∑ y : Y, |φ y|
  have hMφ_ge1 : 1 ≤ Mφ := by
    have hsum_nn : 0 ≤ ∑ y : Y, |φ y| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Mφ]
    linarith
  have hMφ_pos : 0 < Mφ := by linarith
  have h2Mφ_pos : 0 < 2 * Mφ := by linarith
  let ψ : Y → ℝ := fun y ↦ (φ y + Mφ) / (2 * Mφ)
  let p₀ : ℝ := (u + Mφ) / (2 * Mφ)
  let q₀ : ℝ := (v + Mφ) / (2 * Mφ)
  have hf_expand : ∀ p : PMF Y, f (pmfToVec p) = ∑ y : Y, (p y).toReal * φ y := fun p ↦ by
    have hvec : pmfToVec p = ∑ y : Y, (p y).toReal • Pi.single y (1 : ℝ) := by
      ext y'
      rw [Finset.sum_apply]
      simp [pmfToVec, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hexp_ψ : ∀ p : PMF Y,
      (∑ y : Y, (p y).toReal * ψ y) = (f (pmfToVec p) + Mφ) / (2 * Mφ) := fun p ↦ by
    have hterm : ∀ y : Y,
        (p y).toReal * ψ y = ((p y).toReal * φ y + Mφ * (p y).toReal) / (2 * Mφ) := fun y ↦ by
      dsimp only [ψ]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      p.sum_toReal_eq_one, mul_one, hf_expand p]
  refine ⟨ψ, p₀, q₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have habs : |φ y| ≤ ∑ y' : Y, |φ y'| :=
      Finset.single_le_sum (f := fun y' : Y ↦ |φ y'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
    have hlow : -Mφ ≤ φ y := by
      have := (abs_le.mp habs).1
      dsimp only [Mφ]
      linarith
    exact div_nonneg (by linarith) h2Mφ_pos.le
  · intro y
    have habs : |φ y| ≤ ∑ y' : Y, |φ y'| :=
      Finset.single_le_sum (f := fun y' : Y ↦ |φ y'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
    have hhigh : φ y ≤ Mφ := by
      have := (abs_le.mp habs).2
      dsimp only [Mφ]
      linarith
    exact (div_le_one h2Mφ_pos).mpr (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) h2Mφ_pos
  · intro s
    rw [hexp_ψ]
    have hlt : f (pmfToVec (W x₀ s)) < u :=
      hu (pmfToVec (W x₀ s)) ⟨W x₀ s, avcChannel_mem_outputConvexHull W x₀ s, rfl⟩
    exact div_le_div_of_nonneg_right (by linarith) h2Mφ_pos.le
  · intro s
    rw [hexp_ψ]
    have hlt : v < f (pmfToVec (W x₁ s)) :=
      hv (pmfToVec (W x₁ s)) ⟨W x₁ s, avcChannel_mem_outputConvexHull W x₁ s, rfl⟩
    exact div_le_div_of_nonneg_right (by linarith) h2Mφ_pos.le

end HyperplaneSeparation

/-! ### Achievability via inner-block threshold tests and binary Hamming codes -/

section Achievability

variable {X Y S : Type*}

private def innerBlockTest (ψ : Y → ℝ) (θ : ℝ) (k : ℕ) (y : Fin k → Y) : Bool :=
  decide ((k : ℝ) * θ ≤ ∑ j : Fin k, ψ (y j))

private lemma innerBlockTest_false_error_le [Fintype Y] {k : ℕ} (hk : 0 < k)
    (W : AVC X Y S) (x₀ : X) (ψ : Y → ℝ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    {p₀ q₀ : ℝ} (hpq : p₀ < q₀) (hmean₀ : ∀ s : S, ∑ y : Y, (W x₀ s y).toReal * ψ y ≤ p₀)
    (s : Fin k → S) :
    (∑ y : Fin k → Y,
      if innerBlockTest ψ ((p₀ + q₀) / 2) k y ≠ false then
        (avcExtend k W (fun _ ↦ x₀) s y).toReal
      else 0) ≤
      1 / (4 * (k : ℝ) * ((q₀ - p₀) / 2) ^ 2) := by
  let θ : ℝ := (p₀ + q₀) / 2
  have hpθ : p₀ < θ := by dsimp only [θ]; linarith
  have hθ_sub : θ - p₀ = (q₀ - p₀) / 2 := by dsimp only [θ]; ring
  have hcheb := pi_sum_le_one_sub_prob_le_chebyshev hk
    (fun j : Fin k ↦ W x₀ (s j)) (fun _ y ↦ ψ y) (fun _ y ↦ hψ0 y) (fun _ y ↦ hψ1 y)
    hpθ (fun j ↦ hmean₀ (s j))
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (hcheb.trans_eq (by rw [hθ_sub]))
  by_cases h : (k : ℝ) * ((p₀ + q₀) / 2) ≤ ∑ j : Fin k, ψ (y j)
  · simp only [innerBlockTest, θ, h, decide_true, ne_eq, Bool.true_eq_false, not_false_eq_true,
      ↓reduceIte, avcExtend_apply]
    exact le_rfl
  · simp only [innerBlockTest, θ, h, decide_false, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]

private lemma innerBlockTest_true_error_le [Fintype Y] {k : ℕ} (hk : 0 < k)
    (W : AVC X Y S) (x₁ : X) (ψ : Y → ℝ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    {p₀ q₀ : ℝ} (hpq : p₀ < q₀) (hmean₁ : ∀ s : S, q₀ ≤ ∑ y : Y, (W x₁ s y).toReal * ψ y)
    (s : Fin k → S) :
    (∑ y : Fin k → Y,
      if innerBlockTest ψ ((p₀ + q₀) / 2) k y ≠ true then
        (avcExtend k W (fun _ ↦ x₁) s y).toReal
      else 0) ≤
      1 / (4 * (k : ℝ) * ((q₀ - p₀) / 2) ^ 2) := by
  let θ : ℝ := (p₀ + q₀) / 2
  have hpq' : 1 - q₀ < 1 - θ := by dsimp only [θ]; linarith
  have hsub' : (1 - θ) - (1 - q₀) = (q₀ - p₀) / 2 := by dsimp only [θ]; ring
  have hmean' : ∀ j : Fin k, ∑ y : Y, (W x₁ (s j) y).toReal * (1 - ψ y) ≤ 1 - q₀ := fun j ↦ by
    have hterm : ∀ y : Y,
        (W x₁ (s j) y).toReal * (1 - ψ y) =
          (W x₁ (s j) y).toReal - (W x₁ (s j) y).toReal * ψ y := fun y ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, (W x₁ (s j)).sum_toReal_eq_one]
    linarith [hmean₁ (s j)]
  have hcheb := pi_sum_le_one_sub_prob_le_chebyshev hk
    (fun j : Fin k ↦ W x₁ (s j)) (fun _ y ↦ 1 - ψ y)
    (fun _ y ↦ sub_nonneg.mpr (hψ1 y)) (fun _ y ↦ by linarith [hψ0 y])
    hpq' hmean'
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (hcheb.trans_eq (by rw [hsub']))
  by_cases h : (k : ℝ) * ((p₀ + q₀) / 2) ≤ ∑ j : Fin k, ψ (y j)
  · simp only [innerBlockTest, h, decide_true, ne_eq, not_true_eq_false, ↓reduceIte]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · simp only [innerBlockTest, h, decide_false, ne_eq, Bool.false_eq_true, not_false_eq_true,
      ↓reduceIte, avcExtend_apply]
    push Not at h
    have hsum1 : ∑ j : Fin k, (1 - ψ (y j)) = (k : ℝ) - ∑ j : Fin k, ψ (y j) := by
      simp [Finset.sum_sub_distrib]
    have hge : (k : ℝ) * (1 - θ) ≤ ∑ j : Fin k, (1 - ψ (y j)) := by
      rw [hsum1]
      dsimp only [θ]
      linarith
    by_cases h2 : (k : ℝ) * (1 - θ) ≤ ∑ j : Fin k, (1 - ψ (y j))
    · simp only [h2, ↓reduceIte, le_refl]
    · exact False.elim (h2 hge)

private def blockSeqEquiv (m k : ℕ) (α : Type*) : (Fin (m * k) → α) ≃ (Fin m → (Fin k → α)) where
  toFun z i j := z (finProdFinEquiv (i, j))
  invFun B t := B (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  left_inv z := by
    ext t
    exact congrArg z (finProdFinEquiv.apply_symm_apply t)
  right_inv B := by
    ext i j
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]

private lemma toReal_avcExtend_mul_symm (m k : ℕ) (W : AVC X Y S)
    (x : Fin (m * k) → X) (s : Fin (m * k) → S) (Yblk : Fin m → (Fin k → Y)) :
    (avcExtend (m * k) W x s ((blockSeqEquiv m k Y).symm Yblk)).toReal =
      (PMF.pi (fun i : Fin m ↦
        avcExtend k W (blockSeqEquiv m k X x i) (blockSeqEquiv m k S s i)) Yblk).toReal := by
  rw [toReal_avcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
    ← Fintype.prod_equiv finProdFinEquiv
      (fun p : Fin m × Fin k ↦
        (W (x (finProdFinEquiv p)) (s (finProdFinEquiv p))
          ((blockSeqEquiv m k Y).symm Yblk (finProdFinEquiv p))).toReal)
      (fun t : Fin (m * k) ↦
        (W (x t) (s t) ((blockSeqEquiv m k Y).symm Yblk t)).toReal)
      (fun _ ↦ rfl),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_avcExtend_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (W (x (finProdFinEquiv (i, j))) (s (finProdFinEquiv (i, j)))
      (Yblk (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)).toReal = _
  rw [finProdFinEquiv.symm_apply_apply]
  rfl

private lemma exists_concatCode_bound [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) (x₀ x₁ : X) {k : ℕ} (test : (Fin k → Y) → Bool)
    (htest : ∀ (b : Bool) (s : Fin k → S),
      (∑ y : Fin k → Y, if test y ≠ b then
        (avcExtend k W (fun _ ↦ if b then x₁ else x₀) s y).toReal else 0) ≤ 1 / 16)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (M : ℕ) (C : ChannelBlockCode X Y (m * k) M),
      1 ≤ M ∧ (27 / 16 : ℝ) ^ (m / 4) ≤ (M : ℝ) ∧
        avcMaxBlockError W C ≤ 64 / (m : ℝ) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  obtain ⟨H, hH_dist, hH_card⟩ := exists_hamming_code_card_ge m
  have hcard_ge1_r : (1 : ℝ) ≤ (H.card : ℝ) :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 27 / 16)).trans hH_card
  have hcard_ge1 : 1 ≤ H.card := by exact_mod_cast hcard_ge1_r
  let enum : Fin H.card ≃ H := H.equivFin.symm
  let sym : Bool → X := fun b ↦ if b then x₁ else x₀
  let C : ChannelBlockCode X Y (m * k) H.card :=
    { encoder := fun idx ↦ (blockSeqEquiv m k X).symm (fun i _ ↦ sym ((enum idx).1 i))
      decoder := fun y ↦
        let z : Fin m → Bool := fun i ↦ test (blockSeqEquiv m k Y y i)
        if h : ∃ idx : Fin H.card, hammingDist z (enum idx).1 ≤ m / 8 then
          Classical.choose h
        else
          ⟨0, hcard_ge1⟩ }
  refine ⟨H.card, C, hcard_ge1, hH_card, ?_⟩
  rw [avcMaxBlockError_le_iff]
  intro s
  rw [avcStateMaxBlockError_le_iff W C s hcard_ge1]
  intro idx
  let u : Fin m → Bool := (enum idx).1
  have hdec_err : ∀ y : Fin (m * k) → Y, C.decoder y ≠ idx →
      (m : ℝ) * (1 / 8) ≤ (hammingDist (fun i ↦ test (blockSeqEquiv m k Y y i)) u : ℝ) := by
    intro y hne
    let z : Fin m → Bool := fun i ↦ test (blockSeqEquiv m k Y y i)
    have hgt : m / 8 < hammingDist z u := by
      by_contra hle
      push Not at hle
      have hex : ∃ idx' : Fin H.card, hammingDist z (enum idx').1 ≤ m / 8 := ⟨idx, hle⟩
      have hdec_eq : C.decoder y = Classical.choose hex := by
        dsimp only [C]
        exact dite_eq_left hex
      let idx' : Fin H.card := Classical.choose hex
      have hidx'_spec : hammingDist z (enum idx').1 ≤ m / 8 := Classical.choose_spec hex
      have hidx'_ne : idx' ≠ idx := by
        intro heq
        exact hne (hdec_eq.trans heq)
      have hu_ne : (enum idx').1 ≠ u := fun heq ↦
        hidx'_ne (enum.injective (Subtype.ext heq))
      have hfar : m / 4 < hammingDist (enum idx').1 u :=
        hH_dist (enum idx').1 (enum idx').2 u (enum idx).2 hu_ne
      have htri : hammingDist (enum idx').1 u ≤ hammingDist z (enum idx').1 + hammingDist z u :=
        hammingDist_triangle_left (enum idx').1 u z
      omega
    have hm_lt : m < 8 * (m / 8 + 1) := by omega
    have hm_lt_r : (m : ℝ) < 8 * (((m / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast hm_lt
    have hdist_ge : ((m / 8 : ℕ) : ℝ) + 1 ≤ (hammingDist z u : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith
  have hdist_sum : ∀ Yblk : Fin m → (Fin k → Y),
      (hammingDist (fun i ↦ test (Yblk i)) u : ℝ) =
        ∑ i : Fin m, if test (Yblk i) ≠ u i then (1 : ℝ) else 0 := fun Yblk ↦ by
    simp [hammingDist, Finset.card_filter]
  let μ : Fin m → PMF (Fin k → Y) := fun i ↦
    avcExtend k W (fun _ ↦ sym (u i)) (blockSeqEquiv m k S s i)
  let f : Fin m → (Fin k → Y) → ℝ := fun i y_blk ↦ if test y_blk ≠ u i then (1 : ℝ) else 0
  have hf0 : ∀ i y_blk, 0 ≤ f i y_blk := fun i y_blk ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  have hf1 : ∀ i y_blk, f i y_blk ≤ 1 := fun i y_blk ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  have hmean : ∀ i : Fin m, ∑ y_blk : Fin k → Y, (μ i y_blk).toReal * f i y_blk ≤ 1 / 16 := by
    intro i
    have hrewrite :
        (∑ y_blk : Fin k → Y, (μ i y_blk).toReal * f i y_blk) =
          ∑ y_blk : Fin k → Y,
            if test y_blk ≠ u i then
              (avcExtend k W (fun _ ↦ sym (u i)) (blockSeqEquiv m k S s i) y_blk).toReal
            else 0 := by
      refine Finset.sum_congr rfl fun y_blk _ ↦ ?_
      dsimp only [μ, f]
      split_ifs <;> ring
    rw [hrewrite]
    exact htest (u i) (blockSeqEquiv m k S s i)
  have hcheb := pi_sum_le_one_sub_prob_le_chebyshev hm μ f hf0 hf1
    (by norm_num : (1 / 16 : ℝ) < 1 / 8) hmean
  have hcw_le :
      avcCodeWordError W C s idx ≤
        ∑ Yblk : Fin m → (Fin k → Y),
          if (m : ℝ) * (1 / 8) ≤ ∑ i : Fin m, f i (Yblk i) then
            (PMF.pi μ Yblk).toReal
          else 0 := by
    rw [avcCodeWordError_def]
    rw [← Fintype.sum_equiv (blockSeqEquiv m k Y).symm
      (fun Yblk : Fin m → (Fin k → Y) ↦
        if C.decoder ((blockSeqEquiv m k Y).symm Yblk) ≠ idx then
          (avcExtend (m * k) W (C.encoder idx) s ((blockSeqEquiv m k Y).symm Yblk)).toReal
        else 0)
      (fun y : Fin (m * k) → Y ↦
        if C.decoder y ≠ idx then (avcExtend (m * k) W (C.encoder idx) s y).toReal else 0)
      (fun _ ↦ rfl)]
    refine Finset.sum_le_sum fun Yblk _ ↦ ?_
    have hpi_eq :
        (avcExtend (m * k) W (C.encoder idx) s ((blockSeqEquiv m k Y).symm Yblk)).toReal =
          (PMF.pi μ Yblk).toReal := by
      rw [toReal_avcExtend_mul_symm]
      have henc : blockSeqEquiv m k X (C.encoder idx) = fun i _ ↦ sym (u i) :=
        (blockSeqEquiv m k X).apply_symm_apply _
      simp only [μ, henc, u]
    have hblk_id :
        (fun i : Fin m ↦ test (blockSeqEquiv m k Y ((blockSeqEquiv m k Y).symm Yblk) i)) =
          fun i : Fin m ↦ test (Yblk i) := by
      funext i
      rw [(blockSeqEquiv m k Y).apply_symm_apply]
    split_ifs with h1 h2
    · exact hpi_eq.le
    · exfalso
      have herr1 := hdec_err ((blockSeqEquiv m k Y).symm Yblk) h1
      rw [hblk_id, hdist_sum] at herr1
      exact h2 herr1
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  refine hcw_le.trans (hcheb.trans_eq ?_)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  field_simp [hm_ne]
  norm_num

private def padCode {L n M : ℕ} (hLn : L ≤ n) (x₀ : X)
    (C₀ : ChannelBlockCode X Y L M) : ChannelBlockCode X Y n M where
  encoder m i := if hi : i.1 < L then C₀.encoder m ⟨i.1, hi⟩ else x₀
  decoder y := C₀.decoder (fun j : Fin L ↦ y ⟨j.1, lt_of_lt_of_le j.2 hLn⟩)

private lemma avcMaxBlockError_padCode_le [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) {L n M : ℕ} (hLn : L ≤ n) (x₀ : X) (C₀ : ChannelBlockCode X Y L M) :
    avcMaxBlockError W (padCode hLn x₀ C₀) ≤ avcMaxBlockError W C₀ := by
  have _ : Fintype S := Fintype.ofFinite S
  let e : Fin L ⊕ Fin (n - L) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLn))
  have he_inl : ∀ j : Fin L, e (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hLn⟩ := fun j ↦ by
    ext
    simp [e]
  let splitEquiv : (Fin n → Y) ≃ (Fin L → Y) × (Fin (n - L) → Y) :=
    { toFun := fun y ↦ (fun j ↦ y (e (Sum.inl j)), fun r ↦ y (e (Sum.inr r)))
      invFun := fun p i ↦ Sum.elim p.1 p.2 (e.symm i)
      left_inv := fun y ↦ by
        ext i
        obtain ⟨u, hu⟩ := e.surjective i
        subst hu
        cases u <;> simp
      right_inv := fun ⟨yL, yR⟩ ↦ by
        ext j <;> simp }
  rw [avcMaxBlockError_le_iff]
  intro s
  let sL : Fin L → S := fun j ↦ s (e (Sum.inl j))
  have hcw : ∀ m : Fin M,
      avcCodeWordError W (padCode hLn x₀ C₀) s m = avcCodeWordError W C₀ sL m := fun m ↦ by
    rw [avcCodeWordError_def, avcCodeWordError_def]
    let P : Fin n → PMF Y := fun i ↦ W ((padCode hLn x₀ C₀).encoder m i) (s i)
    let PL : Fin L → PMF Y := fun j ↦ W (C₀.encoder m j) (sL j)
    let PR : Fin (n - L) → PMF Y := fun r ↦ P (e (Sum.inr r))
    have hPL_eq : ∀ j : Fin L, P (e (Sum.inl j)) = PL j := fun j ↦ by
      dsimp only [P, PL, padCode, sL]
      rw [he_inl j, dite_eq_left j.2]
    have hprod_split : ∀ p : (Fin L → Y) × (Fin (n - L) → Y),
        (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s (splitEquiv.symm p)).toReal =
          (avcExtend L W (C₀.encoder m) sL p.1).toReal * (PMF.pi PR p.2).toReal := fun p ↦ by
      rw [avcExtend_apply, avcExtend_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
        ← Fintype.prod_equiv e
          (fun u : Fin L ⊕ Fin (n - L) ↦
            (P (e u) (splitEquiv.symm p (e u))).toReal)
          (fun i : Fin n ↦
            (W ((padCode hLn x₀ C₀).encoder m i) (s i) (splitEquiv.symm p i)).toReal)
          (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hval : splitEquiv.symm p (e (Sum.inl j)) = p.1 j := by simp [splitEquiv]
        rw [hPL_eq j, hval]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hval : splitEquiv.symm p (e (Sum.inr r)) = p.2 r := by simp [splitEquiv]
        rw [hval]
    rw [← Fintype.sum_equiv splitEquiv.symm
      (fun p : (Fin L → Y) × (Fin (n - L) → Y) ↦
        if (padCode hLn x₀ C₀).decoder (splitEquiv.symm p) ≠ m then
          (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s (splitEquiv.symm p)).toReal
        else 0)
      (fun y : Fin n → Y ↦
        if (padCode hLn x₀ C₀).decoder y ≠ m then
          (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s y).toReal
        else 0)
      (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun yL _ ↦ ?_
    have hdec_all : ∀ yR : Fin (n - L) → Y,
        (padCode hLn x₀ C₀).decoder (splitEquiv.symm (yL, yR)) = C₀.decoder yL := fun yR ↦ by
      dsimp only [padCode]
      congr 1
      funext j
      rw [← he_inl j]
      simp [splitEquiv]
    have hinner : ∀ yR : Fin (n - L) → Y,
        (if (padCode hLn x₀ C₀).decoder (splitEquiv.symm (yL, yR)) ≠ m then
          (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s (splitEquiv.symm (yL, yR))).toReal
        else 0) =
          (if C₀.decoder yL ≠ m then (avcExtend L W (C₀.encoder m) sL yL).toReal else 0) *
            (PMF.pi PR yR).toReal := fun yR ↦ by
      rw [hdec_all yR, hprod_split (yL, yR)]
      split_ifs <;> ring
    simp_rw [hinner, ← Finset.mul_sum, (PMF.pi PR).sum_toReal_eq_one, mul_one]
  have hstate : avcStateMaxBlockError W (padCode hLn x₀ C₀) s = avcStateMaxBlockError W C₀ sL := by
    rw [avcStateMaxBlockError_def, avcStateMaxBlockError_def]
    congr 1
    ext r
    simp [hcw]
  rw [hstate]
  exact avcStateMaxBlockError_le_avcMaxBlockError W C₀ sL

/-- **Existence of an achievable positive maximum-error rate**: if `outputConvexHull W x₀` and
`outputConvexHull W x₁` are disjoint, there exists a strictly positive rate `0 < R` achievable
under maximum block error. -/
theorem exists_pos_isAchievableAVCMaxRate_of_disjoint [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) {x₀ x₁ : X}
    (hdisj : Disjoint (outputConvexHull W x₀) (outputConvexHull W x₁)) :
    ∃ R : ℝ, 0 < R ∧ IsAchievableAVCMaxRate W R := by
  obtain ⟨ψ, p₀, q₀, hψ0, hψ1, hpq, hmean₀, hmean₁⟩ :=
    exists_separating_test_of_disjoint_outputConvexHull hdisj
  let δ : ℝ := (q₀ - p₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  let k : ℕ := Nat.floor (4 / δ ^ 2) + 1
  have hk_ge1 : 1 ≤ k := Nat.le_add_left 1 _
  have hk_pos : 0 < k := hk_ge1
  have hk_gt : 4 / δ ^ 2 < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one (4 / δ ^ 2)
  have hk_cheb : 1 / (4 * (k : ℝ) * δ ^ 2) ≤ 1 / 16 := by
    have h4 : 4 ≤ (k : ℝ) * δ ^ 2 := ((div_lt_iff₀ hδ_sq).mp hk_gt).le
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let test : (Fin k → Y) → Bool := innerBlockTest ψ ((p₀ + q₀) / 2) k
  have htest : ∀ (b : Bool) (s : Fin k → S),
      (∑ y : Fin k → Y, if test y ≠ b then
        (avcExtend k W (fun _ ↦ if b then x₁ else x₀) s y).toReal else 0) ≤ 1 / 16 := by
    intro b s
    cases b
    · simpa [test, δ] using
        (innerBlockTest_false_error_le hk_pos W x₀ ψ hψ0 hψ1 hpq hmean₀ s).trans hk_cheb
    · simpa [test, δ] using
        (innerBlockTest_true_error_le hk_pos W x₁ ψ hψ0 hψ1 hpq hmean₁ s).trans hk_cheb
  let R : ℝ := Real.logb 2 (27 / 16) / (8 * (k : ℝ))
  have hlog_pos : 0 < Real.logb 2 (27 / 16) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have hR_pos : 0 < R := div_pos hlog_pos (by positivity)
  have hex_code : ∀ n : ℕ, ∃ (Mn : ℕ) (Cn : ChannelBlockCode X Y n Mn),
      (1 ≤ n → 1 ≤ Mn ∧ R ≤ Real.logb 2 (Mn : ℝ) / (n : ℝ)) ∧
      (4 * k ≤ n → avcMaxBlockError W Cn ≤ 64 / ((n / k : ℕ) : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨1, { encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ ⟨0, Nat.one_pos⟩ },
        fun h ↦ by omega, fun h ↦ by omega⟩
    · by_cases hsmall : n < 4 * k
      · refine ⟨2,
          { encoder := fun m _ ↦ if m.1 = 0 then x₀ else x₁
            decoder := fun _ ↦ ⟨0, by omega⟩ },
          fun _ ↦ ⟨by omega, ?_⟩, fun h ↦ by omega⟩
        have hlog_le1 : Real.logb 2 (27 / 16) ≤ 1 := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)).mpr
            (by norm_num)
        have hn_le_8k : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * k)
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have h8k_pos_r : (0 : ℝ) < 8 * (k : ℝ) := by positivity
        dsimp only [R]
        rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
          div_le_div_iff₀ h8k_pos_r hn_pos_r]
        nlinarith
      · push Not at hsmall
        let m : ℕ := n / k
        have hm_ge4 : 4 ≤ m := (Nat.le_div_iff_mul_le hk_pos).mpr (by linarith)
        have hm_ge1 : 1 ≤ m := by omega
        obtain ⟨Mm, Cm, hMm1, hMm_card, hCm_err⟩ :=
          exists_concatCode_bound W x₀ x₁ test htest hm_ge1
        have hmk_le : m * k ≤ n := Nat.div_mul_le_self n k
        refine ⟨Mm, padCode hmk_le x₀ Cm, fun _ ↦ ⟨hMm1, ?_⟩, fun _ ↦ ?_⟩
        · have hn_lt : n < k * (m + 1) := by
            have hdiv := Nat.div_add_mod n k
            have hmod := Nat.mod_lt n hk_pos
            dsimp only [m]
            nlinarith
          have hm_step : m + 1 ≤ 8 * (m / 4) := by omega
          have hn_le : n ≤ 8 * (m / 4) * k := by nlinarith
          have hn_le_r : (n : ℝ) ≤ 8 * (k : ℝ) * ((m / 4 : ℕ) : ℝ) := by
            have hcast : (n : ℝ) ≤ (8 * (m / 4) * k : ℕ) := Nat.cast_le.mpr hn_le
            push_cast at hcast
            linarith
          have hpow_pos : 0 < (27 / 16 : ℝ) ^ (m / 4) := pow_pos (by norm_num) (m / 4)
          have hMm_pos_r : (0 : ℝ) < (Mm : ℝ) := Nat.cast_pos.mpr hMm1
          have hlog_card : ((m / 4 : ℕ) : ℝ) * Real.logb 2 (27 / 16) ≤ Real.logb 2 (Mm : ℝ) := by
            have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpow_pos hMm_pos_r).mpr
              hMm_card
            rwa [Real.logb_pow] at h
          have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
          have h8k_pos_r : (0 : ℝ) < 8 * (k : ℝ) := by positivity
          dsimp only [R]
          rw [div_le_div_iff₀ h8k_pos_r hn_pos_r]
          calc Real.logb 2 (27 / 16) * (n : ℝ)
              ≤ Real.logb 2 (27 / 16) * (8 * (k : ℝ) * ((m / 4 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hn_le_r hlog_pos.le
            _ = (((m / 4 : ℕ) : ℝ) * Real.logb 2 (27 / 16)) * (8 * (k : ℝ)) := by ring
            _ ≤ Real.logb 2 (Mm : ℝ) * (8 * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hlog_card h8k_pos_r.le
        · exact (avcMaxBlockError_padCode_le W hmk_le x₀ Cm).trans hCm_err
  choose M C hM_rate hC_err using hex_code
  refine ⟨R, hR_pos, isAchievableAVCMaxRate_iff.mpr ⟨hR_pos.le, M, C, hM_rate, ?_⟩⟩
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ (128 * (k : ℝ)) * (1 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 128 * (k : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero' ?_ ?_ htend_rhs
  · filter_upwards [eventually_ge_atTop (4 * k)] with n _
    exact avcMaxBlockError_nonneg W (C n)
  · filter_upwards [eventually_ge_atTop (4 * k)] with n hn
    have hm_ge4 : 4 ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).mpr (by linarith)
    have hn_le : n ≤ 2 * k * (n / k) := by
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n hk_pos
      nlinarith
    have hn_le_r : (n : ℝ) ≤ (2 * (k : ℝ)) * ((n / k : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ (2 * k * (n / k) : ℕ) := Nat.cast_le.mpr hn_le
      push_cast at hcast
      linarith
    have hm_pos_r : (0 : ℝ) < ((n / k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h64 : 64 / ((n / k : ℕ) : ℝ) ≤ (128 * (k : ℝ)) * (1 / (n : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ hm_pos_r hn_pos_r]
      linarith
    exact (hC_err n hn).trans h64

/-- **Ahlswede's maximum-error AVC achievability**: if two input symbols `x₀, x₁ : X` have
disjoint output convex hulls, then `0 < avcMaxCapacity W`. -/
theorem avcMaxCapacity_pos_of_disjoint [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) {x₀ x₁ : X}
    (hdisj : Disjoint (outputConvexHull W x₀) (outputConvexHull W x₁)) :
    0 < avcMaxCapacity W := by
  obtain ⟨R, hR_pos, hR_ach⟩ := exists_pos_isAchievableAVCMaxRate_of_disjoint W hdisj
  rw [avcMaxCapacity_def]
  exact hR_pos.trans_le (le_csSup (bddAbove_isAchievableAVCMaxRate W) hR_ach)

end Achievability

/-! ### Ahlswede's positivity dichotomy -/

section PositivityDichotomy

variable {X Y S : Type*}

/-- **Ahlswede's positivity dichotomy for AVC maximum-error capacity**:
`0 < avcMaxCapacity W ↔ ∃ x x' : X, Disjoint (outputConvexHull W x) (outputConvexHull W x')`. -/
theorem avcMaxCapacity_pos_iff [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    0 < avcMaxCapacity W ↔ ∃ x x' : X, Disjoint (outputConvexHull W x) (outputConvexHull W x') := by
  refine ⟨fun hpos ↦ ?_, fun ⟨x, x', hdisj⟩ ↦ avcMaxCapacity_pos_of_disjoint W hdisj⟩
  by_contra h
  push Not at h
  linarith [avcMaxCapacity_eq_zero_of_forall_not_disjoint W h]

/-- **Zero-capacity characterization for AVC maximum-error capacity**:
`avcMaxCapacity W = 0 ↔ ∀ x x' : X, ¬ Disjoint (outputConvexHull W x) (outputConvexHull W x')`. -/
theorem avcMaxCapacity_eq_zero_iff [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    avcMaxCapacity W = 0 ↔
      ∀ x x' : X, ¬ Disjoint (outputConvexHull W x) (outputConvexHull W x') := by
  constructor
  · intro h0 x x' hdisj
    linarith [avcMaxCapacity_pos_of_disjoint W hdisj]
  · exact avcMaxCapacity_eq_zero_of_forall_not_disjoint W

/-- Equivalent intersection-nonemptiness characterization of zero maximum-error AVC capacity:
`avcMaxCapacity W = 0 ↔ ∀ x x' : X, (outputConvexHull W x ∩ outputConvexHull W x').Nonempty`. -/
theorem avcMaxCapacity_eq_zero_iff_inter_nonempty [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) :
    avcMaxCapacity W = 0 ↔
      ∀ x x' : X, (outputConvexHull W x ∩ outputConvexHull W x').Nonempty := by
  rw [avcMaxCapacity_eq_zero_iff]
  simp only [Set.not_disjoint_iff, Set.Nonempty, Set.mem_inter_iff]

end PositivityDichotomy

/-! ### Non-vacuity and separation witnesses -/

section AVCMaxCapacityWitnesses

/-- State-dependent binary flip AVC `W x s = PMF.pure (bne x s)` on `Bool`, whose output convex
hulls both contain the uniform distribution on `Bool`. -/
def jammedFlipBoolAVC : AVC Bool Bool Bool :=
  fun x s ↦ PMF.pure (bne x s)

/-- Definitional unfolding of `jammedFlipBoolAVC`. -/
lemma jammedFlipBoolAVC_def :
    jammedFlipBoolAVC = fun x s ↦ PMF.pure (bne x s) := by rfl

/-- Pointwise evaluation of `jammedFlipBoolAVC` at input `x` and state `s`. -/
@[simp, grind =]
theorem jammedFlipBoolAVC_apply (x s : Bool) :
    jammedFlipBoolAVC x s = PMF.pure (bne x s) := by rfl

/-- Every pair of inputs of `jammedFlipBoolAVC` has intersecting output convex hulls containing
`PMF.uniformFintype Bool`. -/
theorem not_disjoint_outputConvexHull_jammedFlipBoolAVC (x x' : Bool) :
    ¬ Disjoint (outputConvexHull jammedFlipBoolAVC x) (outputConvexHull jammedFlipBoolAVC x') := by
  have hunif : ∀ z : Bool, PMF.uniformFintype Bool ∈ outputConvexHull jammedFlipBoolAVC z := by
    intro z
    refine mem_outputConvexHull_iff.mpr ⟨PMF.uniformFintype Bool, ?_⟩
    ext y
    have htr : ((PMF.uniformFintype Bool).bind (jammedFlipBoolAVC z) y).toReal =
        (PMF.uniformFintype Bool y).toReal := by
      rw [← avgChannel_apply jammedFlipBoolAVC (PMF.uniformFintype Bool) z,
        toReal_avgChannel_apply, Fintype.sum_bool]
      cases z <;> cases y <;>
        simp [jammedFlipBoolAVC_apply, PMF.uniformFintype_apply, PMF.pure_apply]
    exact (ENNReal.toReal_eq_toReal_iff'
      (((PMF.uniformFintype Bool).bind (jammedFlipBoolAVC z)).apply_ne_top y)
      ((PMF.uniformFintype Bool).apply_ne_top y)).mp htr
  exact Set.not_disjoint_iff.mpr ⟨PMF.uniformFintype Bool, hunif x, hunif x'⟩

/-- `jammedFlipBoolAVC` has zero maximum-error capacity. -/
theorem avcMaxCapacity_jammedFlipBoolAVC :
    avcMaxCapacity jammedFlipBoolAVC = 0 :=
  avcMaxCapacity_eq_zero_of_forall_not_disjoint jammedFlipBoolAVC
    not_disjoint_outputConvexHull_jammedFlipBoolAVC

/-- State-dependent noisy binary AVC on `Bool` whose output convex hulls lie in `[0, 1/4]` and
`[3/4, 1]` respectively (parametrized by the probability of `true`). -/
def noisySeparatedBoolAVC : AVC Bool Bool Bool :=
  fun x s ↦
    match x, s with
    | false, false => PMF.pure false
    | false, true  => (PMF.pure true).mix (a := 1 / 4) (b := 3 / 4) (by norm_num) (PMF.pure false)
    | true,  false => (PMF.pure true).mix (a := 3 / 4) (b := 1 / 4) (by norm_num) (PMF.pure false)
    | true,  true  => PMF.pure true

/-- Definitional unfolding of `noisySeparatedBoolAVC`. -/
lemma noisySeparatedBoolAVC_def :
    noisySeparatedBoolAVC = fun x s ↦
      match x, s with
      | false, false => PMF.pure false
      | false, true  => (PMF.pure true).mix (a := 1 / 4) (b := 3 / 4) (by norm_num) (PMF.pure false)
      | true,  false => (PMF.pure true).mix (a := 3 / 4) (b := 1 / 4) (by norm_num) (PMF.pure false)
      | true,  true  => PMF.pure true := by rfl

/-- Pointwise evaluation of `noisySeparatedBoolAVC` at input `x` and state `s`. -/
@[simp, grind =]
theorem noisySeparatedBoolAVC_apply (x s : Bool) :
    noisySeparatedBoolAVC x s =
      match x, s with
      | false, false => PMF.pure false
      | false, true  => (PMF.pure true).mix (a := 1 / 4) (b := 3 / 4) (by norm_num) (PMF.pure false)
      | true,  false => (PMF.pure true).mix (a := 3 / 4) (b := 1 / 4) (by norm_num) (PMF.pure false)
      | true,  true  => PMF.pure true := by rfl

private lemma noisySeparatedBoolAVC_false_false :
    noisySeparatedBoolAVC false false = PMF.pure false := rfl

private lemma noisySeparatedBoolAVC_false_true :
    noisySeparatedBoolAVC false true =
      (PMF.pure true).mix (a := 1 / 4) (b := 3 / 4) (by norm_num) (PMF.pure false) := rfl

private lemma noisySeparatedBoolAVC_true_false :
    noisySeparatedBoolAVC true false =
      (PMF.pure true).mix (a := 3 / 4) (b := 1 / 4) (by norm_num) (PMF.pure false) := rfl

private lemma noisySeparatedBoolAVC_true_true :
    noisySeparatedBoolAVC true true = PMF.pure true := rfl

/-- The output convex hulls of `noisySeparatedBoolAVC` at `false` and `true` are disjoint. -/
theorem disjoint_outputConvexHull_noisySeparatedBoolAVC :
    Disjoint (outputConvexHull noisySeparatedBoolAVC false)
      (outputConvexHull noisySeparatedBoolAVC true) := by
  rw [Set.disjoint_left]
  intro p hp₀ hp₁
  obtain ⟨q₀, rfl⟩ := mem_outputConvexHull_iff.mp hp₀
  obtain ⟨q₁, hq₁⟩ := mem_outputConvexHull_iff.mp hp₁
  have hq₀_sum : (q₀ false).toReal + (q₀ true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using q₀.sum_toReal_eq_one
  have hq₁_sum : (q₁ false).toReal + (q₁ true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using q₁.sum_toReal_eq_one
  have h0_le : ((q₀.bind (noisySeparatedBoolAVC false)) true).toReal ≤ 1 / 4 := by
    rw [← avgChannel_apply noisySeparatedBoolAVC q₀ false, toReal_avgChannel_apply,
      Fintype.sum_bool, noisySeparatedBoolAVC_false_false, noisySeparatedBoolAVC_false_true]
    simp [PMF.pure_apply, PMF.mix_apply]
    have hq₀_nn : 0 ≤ (q₀ false).toReal := ENNReal.toReal_nonneg
    linarith
  have h1_ge : 3 / 4 ≤ ((q₁.bind (noisySeparatedBoolAVC true)) true).toReal := by
    rw [← avgChannel_apply noisySeparatedBoolAVC q₁ true, toReal_avgChannel_apply,
      Fintype.sum_bool, noisySeparatedBoolAVC_true_false, noisySeparatedBoolAVC_true_true]
    simp [PMF.pure_apply, PMF.mix_apply]
    have hq₁_nn : 0 ≤ (q₁ true).toReal := ENNReal.toReal_nonneg
    linarith
  have htr : ((q₁.bind (noisySeparatedBoolAVC true)) true).toReal =
      ((q₀.bind (noisySeparatedBoolAVC false)) true).toReal :=
    congrArg (fun r : PMF Bool ↦ (r true).toReal) hq₁
  linarith

/-- `noisySeparatedBoolAVC` has strictly positive maximum-error capacity. -/
theorem avcMaxCapacity_pos_noisySeparatedBoolAVC :
    0 < avcMaxCapacity noisySeparatedBoolAVC :=
  avcMaxCapacity_pos_of_disjoint noisySeparatedBoolAVC
    disjoint_outputConvexHull_noisySeparatedBoolAVC

/-- Three-input binary-output binary-state AVC (`Fin 3 × Bool → PMF Bool`) whose output convex
hulls are intervals `[0, 1]`, `[0, 1/2]`, and `[1/2, 1]` that pairwise intersect while admitting
no symmetrizing stochastic kernel. -/
def nonSymmIntersectingAVC : AVC (Fin 3) Bool Bool :=
  fun x s ↦
    if x = 0 then
      PMF.pure s
    else if x = 1 then
      if s then PMF.uniformFintype Bool else PMF.pure false
    else
      if s then PMF.pure true else PMF.uniformFintype Bool

/-- Definitional unfolding of `nonSymmIntersectingAVC`. -/
lemma nonSymmIntersectingAVC_def :
    nonSymmIntersectingAVC = fun x s ↦
      if x = 0 then
        PMF.pure s
      else if x = 1 then
        if s then PMF.uniformFintype Bool else PMF.pure false
      else
        if s then PMF.pure true else PMF.uniformFintype Bool := by rfl

/-- Pointwise evaluation of `nonSymmIntersectingAVC` at input `x` and state `s`. -/
@[simp, grind =]
theorem nonSymmIntersectingAVC_apply (x : Fin 3) (s : Bool) :
    nonSymmIntersectingAVC x s =
      if x = 0 then
        PMF.pure s
      else if x = 1 then
        if s then PMF.uniformFintype Bool else PMF.pure false
      else
        if s then PMF.pure true else PMF.uniformFintype Bool := by rfl

private lemma nonSymmIntersectingAVC_zero (s : Bool) :
    nonSymmIntersectingAVC 0 s = PMF.pure s := rfl

private lemma nonSymmIntersectingAVC_one (s : Bool) :
    nonSymmIntersectingAVC 1 s = if s then PMF.uniformFintype Bool else PMF.pure false := rfl

private lemma nonSymmIntersectingAVC_two (s : Bool) :
    nonSymmIntersectingAVC 2 s = if s then PMF.pure true else PMF.uniformFintype Bool := rfl

/-- `nonSymmIntersectingAVC` is not symmetrizable. -/
theorem not_isSymmetrizable_nonSymmIntersectingAVC :
    ¬ IsSymmetrizable nonSymmIntersectingAVC := by
  rw [isSymmetrizable_iff]
  rintro ⟨U, hU⟩
  have hbind := mem_symmetrizerSet_iff_bind.mp hU
  have hU_sum : ∀ x : Fin 3, (U x false).toReal + (U x true).toReal = 1 := fun x ↦ by
    simpa [Fintype.sum_bool, add_comm] using (U x).sum_toReal_eq_one
  have eval_eq : ∀ x x' : Fin 3,
      (∑ s : Bool, (U x' s).toReal * (nonSymmIntersectingAVC x s true).toReal) =
        ∑ s : Bool, (U x s).toReal * (nonSymmIntersectingAVC x' s true).toReal := fun x x' ↦ by
    have htr : ((U x').bind (nonSymmIntersectingAVC x) true).toReal =
        ((U x).bind (nonSymmIntersectingAVC x') true).toReal :=
      congrArg (fun p : PMF Bool ↦ (p true).toReal) (hbind x x')
    rw [← avgChannel_apply nonSymmIntersectingAVC (U x') x,
      ← avgChannel_apply nonSymmIntersectingAVC (U x) x',
      toReal_avgChannel_apply, toReal_avgChannel_apply] at htr
    exact htr
  have h01 := eval_eq 0 1
  have h02 := eval_eq 0 2
  have h12 := eval_eq 1 2
  simp only [Fintype.sum_bool, nonSymmIntersectingAVC_zero, nonSymmIntersectingAVC_one,
    nonSymmIntersectingAVC_two, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply,
    Bool.true_eq_false, ENNReal.toReal_zero, mul_zero, ENNReal.toReal_one, mul_one,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, add_zero] at h01 h02 h12
  have hs0 := hU_sum 0
  have hs1 := hU_sum 1
  linarith

/-- Every pair of inputs of `nonSymmIntersectingAVC` has intersecting output convex hulls. -/
theorem not_disjoint_outputConvexHull_nonSymmIntersectingAVC (x x' : Fin 3) :
    ¬ Disjoint (outputConvexHull nonSymmIntersectingAVC x)
      (outputConvexHull nonSymmIntersectingAVC x') := by
  have h0_false : PMF.pure false ∈ outputConvexHull nonSymmIntersectingAVC 0 :=
    avcChannel_mem_outputConvexHull nonSymmIntersectingAVC 0 false
  have h0_true : PMF.pure true ∈ outputConvexHull nonSymmIntersectingAVC 0 :=
    avcChannel_mem_outputConvexHull nonSymmIntersectingAVC 0 true
  have h1_false : PMF.pure false ∈ outputConvexHull nonSymmIntersectingAVC 1 := by
    simpa [nonSymmIntersectingAVC_one] using
      avcChannel_mem_outputConvexHull nonSymmIntersectingAVC 1 false
  have h1_unif : PMF.uniformFintype Bool ∈ outputConvexHull nonSymmIntersectingAVC 1 := by
    simpa [nonSymmIntersectingAVC_one] using
      avcChannel_mem_outputConvexHull nonSymmIntersectingAVC 1 true
  have h2_unif : PMF.uniformFintype Bool ∈ outputConvexHull nonSymmIntersectingAVC 2 := by
    simpa [nonSymmIntersectingAVC_two] using
      avcChannel_mem_outputConvexHull nonSymmIntersectingAVC 2 false
  have h2_true : PMF.pure true ∈ outputConvexHull nonSymmIntersectingAVC 2 := by
    simpa [nonSymmIntersectingAVC_two] using
      avcChannel_mem_outputConvexHull nonSymmIntersectingAVC 2 true
  fin_cases x <;> fin_cases x'
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure false, h0_false, h0_false⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure false, h0_false, h1_false⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure true, h0_true, h2_true⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure false, h1_false, h0_false⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure false, h1_false, h1_false⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.uniformFintype Bool, h1_unif, h2_unif⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure true, h2_true, h0_true⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.uniformFintype Bool, h2_unif, h1_unif⟩
  · exact Set.not_disjoint_iff.mpr ⟨PMF.pure true, h2_true, h2_true⟩

/-- `nonSymmIntersectingAVC` has zero maximum-error capacity despite not being symmetrizable. -/
theorem avcMaxCapacity_nonSymmIntersectingAVC :
    avcMaxCapacity nonSymmIntersectingAVC = 0 :=
  avcMaxCapacity_eq_zero_of_forall_not_disjoint nonSymmIntersectingAVC
    not_disjoint_outputConvexHull_nonSymmIntersectingAVC

/-- Combined positive and negative non-vacuity witness on `AVC Bool Bool Bool`, exhibiting
state-dependent channels with intersecting output convex hulls (`avcMaxCapacity = 0`) and
disjoint output convex hulls (`0 < avcMaxCapacity`). -/
theorem exists_bool_avc_max_capacity_dichotomy :
    ∃ W₀ W₁ : AVC Bool Bool Bool,
      (∀ x x' : Bool, ¬ Disjoint (outputConvexHull W₀ x) (outputConvexHull W₀ x')) ∧
      avcMaxCapacity W₀ = 0 ∧
      Disjoint (outputConvexHull W₁ false) (outputConvexHull W₁ true) ∧
      0 < avcMaxCapacity W₁ :=
  ⟨jammedFlipBoolAVC, noisySeparatedBoolAVC,
    not_disjoint_outputConvexHull_jammedFlipBoolAVC, avcMaxCapacity_jammedFlipBoolAVC,
    disjoint_outputConvexHull_noisySeparatedBoolAVC, avcMaxCapacity_pos_noisySeparatedBoolAVC⟩

/-- Witness on `AVC (Fin 3) Bool Bool` separating Ahlswede's maximum-error positivity criterion
from non-symmetrizability: `nonSymmIntersectingAVC` is not symmetrizable yet has pairwise
intersecting output convex hulls and `avcMaxCapacity = 0`. -/
theorem exists_fin3_avc_not_symmetrizable_max_capacity_zero :
    ∃ W : AVC (Fin 3) Bool Bool,
      ¬ IsSymmetrizable W ∧
      (∀ x x' : Fin 3, ¬ Disjoint (outputConvexHull W x) (outputConvexHull W x')) ∧
      avcMaxCapacity W = 0 :=
  ⟨nonSymmIntersectingAVC, not_isSymmetrizable_nonSymmIntersectingAVC,
    not_disjoint_outputConvexHull_nonSymmIntersectingAVC, avcMaxCapacity_nonSymmIntersectingAVC⟩

end AVCMaxCapacityWitnesses

end PaperLib.InformationTheory

end
