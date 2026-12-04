module

public import PaperLib.MeasureTheory.EuclideanConfiguration.Basic

import Mathlib.Data.Nat.Pairing
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# Keleti–Maga Full-Dimensional Pattern Avoidance Theorems

Unconditional proofs from standard Lean axioms of the Keleti–Maga full-dimensional parallelogram
avoidance theorem (`EuclideanGeometry.maga_exists_compact_full_dimH_avoiding_parallelogram`) and
Maga's planar similar-triangle avoidance theorem
(`EuclideanGeometry.maga_exists_compact_full_dimH_avoiding_similar_triangle`), together with
all-dimension parallelogram, non-degenerate parallelogram, affine-triangle, and planar
equilateral-triangle avoidance consequences.

Both constructions share a super-exponentially branching shifted-grid Cantor engine in
$\mathbb{R}^d$: at stage $m$, each cube of half-side $r_m$ subdivides into $K^{(m+1)d}$ child
cubes of half-side $r_{m+1} = r_m / (K \cdot K^{m+1})$ whose centers are snapped onto translated
or linearly pulled-back lattices determined by a countable schedule of ancestor prefixes.
Pushforward of the infinite product of uniform discrete probability measures yields an $s$-Frostman
measure at every exponent $s < d$, giving $\dim_{\mathcal{H}}(A) = d$.

## Main declarations

- `EuclideanGeometry.maga_exists_compact_full_dimH_avoiding_parallelogram`:
  existence of compact $A \subset \mathbb{R}^d$ ($d \ge 1$) with $\dim_{\mathcal{H}}(A) = d$
  avoiding all parallelograms.
- `EuclideanGeometry.maga_exists_compact_full_dimH_avoiding_similar_triangle`:
  existence of compact $A \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(A) = 2$ avoiding all
  triples similar to a given pairwise distinct triple $(x_1, x_2, x_3)$.
- `EuclideanGeometry.exists_compact_full_dimH_avoiding_parallelogram_all`:
  unified parallelogram and non-degenerate parallelogram avoidance for every $d \in \mathbb{N}$.
- `EuclideanGeometry.exists_compact_full_dimH_avoiding_affineTriangle`:
  specialization to `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`.
- `EuclideanGeometry.exists_compact_full_dimH_not_containsEquilateralTriangle`:
  existence of compact $E \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(E) = 2$ containing no
  equilateral triangle of any side length $t$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace EuclideanGeometry

/-! ### Super-exponentially branching shifted-grid Cantor engine -/

private abbrev branchB (K m : ℕ) : ℕ := K ^ (m + 1)

private abbrev GridDigit (d K m : ℕ) : Type := Fin d → Fin (branchB K m)

private abbrev GridWord (d K m : ℕ) : Type := (j : Fin m) → GridDigit d K j.1

private abbrev GridSeq (d K : ℕ) : Type := ∀ m : ℕ, GridDigit d K m

private def takeWord {d K : ℕ} (α : GridSeq d K) (m : ℕ) : GridWord d K m :=
  fun j ↦ α j.1

private def truncWord {d K r m : ℕ} (h : r ≤ m) (w : GridWord d K m) : GridWord d K r :=
  fun j ↦ w ⟨j.1, j.2.trans_le h⟩

private def initWord {d K m : ℕ} (w : GridWord d K (m + 1)) : GridWord d K m :=
  fun j ↦ w ⟨j.1, Nat.lt_succ_of_lt j.2⟩

private def lastDigit {d K m : ℕ} (w : GridWord d K (m + 1)) : GridDigit d K m :=
  w ⟨m, Nat.lt_succ_self m⟩

private noncomputable def scaleR (K : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => scaleR K m / ((K : ℝ) * (branchB K m : ℝ))

private noncomputable def scaleH (K m : ℕ) : ℝ :=
  scaleR K m / (branchB K m : ℝ)

private lemma branchB_ge_six {K : ℕ} (hK : 6 ≤ K) (m : ℕ) : 6 ≤ branchB K m :=
  (show 6 ≤ K ^ 1 by simpa using hK).trans (Nat.pow_le_pow_right (by omega) (Nat.succ_pos m))

private lemma branchB_pos {K : ℕ} (hK : 6 ≤ K) (m : ℕ) : 0 < branchB K m :=
  lt_of_lt_of_le (by norm_num) (branchB_ge_six hK m)

private lemma scaleR_succ_eq_scaleH_div (K m : ℕ) :
    scaleR K (m + 1) = scaleH K m / (K : ℝ) := by
  rw [scaleR, scaleH, div_div, mul_comm (K : ℝ)]

private lemma scaleH_mul_branchB {K : ℕ} (hK : 6 ≤ K) (m : ℕ) :
    scaleH K m * (branchB K m : ℝ) = scaleR K m :=
  div_mul_cancel₀ (scaleR K m) (Nat.cast_ne_zero.mpr (branchB_pos hK m).ne')

private lemma scaleR_pos {K : ℕ} (hK : 6 ≤ K) : ∀ m : ℕ, 0 < scaleR K m
  | 0 => one_pos
  | m + 1 => div_pos (scaleR_pos hK m)
      (mul_pos (by exact_mod_cast (by omega : 0 < K)) (by exact_mod_cast branchB_pos hK m))

private lemma scaleH_pos {K : ℕ} (hK : 6 ≤ K) (m : ℕ) : 0 < scaleH K m :=
  div_pos (scaleR_pos hK m) (by exact_mod_cast branchB_pos hK m)

private lemma six_mul_scaleR_succ_le_scaleH {K : ℕ} (hK : 6 ≤ K) (m : ℕ) :
    6 * scaleR K (m + 1) ≤ scaleH K m := by
  rw [scaleR_succ_eq_scaleH_div, mul_div_assoc', div_le_iff₀ (by exact_mod_cast (by omega : 0 < K))]
  have hK6 : (6 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith [scaleH_pos hK m]

private lemma scaleR_succ_le_div_36 {K : ℕ} (hK : 6 ≤ K) (m : ℕ) :
    scaleR K (m + 1) ≤ scaleR K m / 36 := by
  have h1 := six_mul_scaleR_succ_le_scaleH hK m
  have hb6 : (6 : ℝ) ≤ branchB K m := by exact_mod_cast branchB_ge_six hK m
  have hb0 : (0 : ℝ) < branchB K m := by positivity
  have h2 : 6 * scaleH K m ≤ scaleR K m := by
    rw [scaleH, mul_div_assoc', div_le_iff₀ hb0]
    nlinarith [scaleR_pos hK m]
  linarith

private lemma scaleR_le_pow {K : ℕ} (hK : 6 ≤ K) :
    ∀ m : ℕ, scaleR K m ≤ (1 / 36 : ℝ) ^ m
  | 0 => by simp [scaleR]
  | m + 1 => by
      have ih := scaleR_le_pow hK m
      have hstep := scaleR_succ_le_div_36 hK m
      rw [pow_succ]; linarith

private lemma tendsto_scaleR {K : ℕ} (hK : 6 ≤ K) :
    Tendsto (scaleR K) atTop (𝓝 0) :=
  squeeze_zero (fun m ↦ (scaleR_pos hK m).le) (scaleR_le_pow hK)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private lemma scaleR_strictAnti {K : ℕ} (hK : 6 ≤ K) : StrictAnti (scaleR K) :=
  strictAnti_nat_of_succ_lt fun m ↦ by
    linarith [scaleR_pos hK m, scaleR_succ_le_div_36 hK m]

private lemma scaleH_antitone {K : ℕ} (hK : 6 ≤ K) : Antitone (scaleH K) :=
  antitone_nat_of_succ_le fun m ↦ by
    have h1 : scaleR K (m + 1) ≤ scaleH K m := by
      linarith [six_mul_scaleR_succ_le_scaleH hK m, scaleR_pos hK (m + 1)]
    have hb1 : (1 : ℝ) ≤ branchB K (m + 1) := by
      have := branchB_ge_six hK (m + 1)
      exact_mod_cast (by omega : 1 ≤ branchB K (m + 1))
    calc scaleH K (m + 1) = scaleR K (m + 1) / (branchB K (m + 1) : ℝ) := rfl
      _ ≤ scaleR K (m + 1) / 1 := div_le_div_of_nonneg_left (scaleR_pos hK (m + 1)).le one_pos hb1
      _ ≤ scaleH K m := by simpa using h1

private lemma prod_branchB_mul_scaleR {K : ℕ} (hK : 6 ≤ K) :
    ∀ m : ℕ, (∏ j ∈ Finset.range m, (branchB K j : ℝ)) * scaleR K m = ((K : ℝ) ^ m)⁻¹
  | 0 => by simp [scaleR]
  | m + 1 => by
      have hb0 : (branchB K m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (branchB_pos hK m).ne'
      have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      calc (∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) * scaleR K (m + 1)
          = ((∏ j ∈ Finset.range m, (branchB K j : ℝ)) * scaleR K m) *
              (branchB K m : ℝ) / ((K : ℝ) * (branchB K m : ℝ)) := by
            rw [Finset.prod_range_succ, scaleR]; ring
        _ = ((K : ℝ) ^ m)⁻¹ * (branchB K m : ℝ) / ((K : ℝ) * (branchB K m : ℝ)) := by
            rw [prod_branchB_mul_scaleR hK m]
        _ = ((K : ℝ) ^ (m + 1))⁻¹ := by
            rw [pow_succ]; field_simp [hb0, hK0]

private lemma prod_branchB_eq_pow (K : ℕ) :
    ∀ m : ℕ, ∏ j ∈ Finset.range m, branchB K j = K ^ (m * (m + 1) / 2)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.prod_range_succ, prod_branchB_eq_pow K m, branchB, ← pow_add]
      congr 1
      have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
      have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
      have h3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega

private lemma scaleR_le_inv_pow_tri {K : ℕ} (hK : 6 ≤ K) (m : ℕ) :
    scaleR K m ≤ ((K : ℝ) ^ (m * (m + 1) / 2))⁻¹ := by
  have hprod := prod_branchB_mul_scaleR hK m
  have heq : (∏ j ∈ Finset.range m, (branchB K j : ℝ)) = (K : ℝ) ^ (m * (m + 1) / 2) := by
    rw [← Nat.cast_prod, prod_branchB_eq_pow, Nat.cast_pow]
  rw [heq] at hprod
  have hinv_le : ((K : ℝ) ^ m)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K)))
  have htri_pos : (0 : ℝ) < (K : ℝ) ^ (m * (m + 1) / 2) :=
    pow_pos (by exact_mod_cast (by omega : 0 < K)) _
  have hsol : scaleR K m = ((K : ℝ) ^ m)⁻¹ * ((K : ℝ) ^ (m * (m + 1) / 2))⁻¹ := by
    apply mul_left_cancel₀ htri_pos.ne'
    calc (K : ℝ) ^ (m * (m + 1) / 2) * scaleR K m = ((K : ℝ) ^ m)⁻¹ := hprod
      _ = (K : ℝ) ^ (m * (m + 1) / 2) *
            (((K : ℝ) ^ m)⁻¹ * ((K : ℝ) ^ (m * (m + 1) / 2))⁻¹) := by field_simp [htri_pos.ne']
  rw [hsol]
  exact mul_le_of_le_one_left (inv_nonneg.mpr htri_pos.le) hinv_le

private noncomputable def subMid {d : ℕ} (K m : ℕ) (c : EuclideanSpace ℝ (Fin d))
    (u : GridDigit d K m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ c i - scaleR K m + (2 * ((u i : ℕ) : ℝ) + 1) * scaleH K m

private lemma abs_subMid_sub_le {d K : ℕ} (hK : 6 ≤ K) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (u : GridDigit d K m) (i : Fin d) :
    |subMid K m c u i - c i| ≤ scaleR K m - scaleH K m := by
  have hbm : scaleR K m = scaleH K m * (branchB K m : ℝ) := (scaleH_mul_branchB hK m).symm
  have hu_lt : ((u i : ℕ) : ℝ) + 1 ≤ (branchB K m : ℝ) := by exact_mod_cast (u i).isLt
  have hu_nn : (0 : ℝ) ≤ ((u i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh : 0 < scaleH K m := scaleH_pos hK m
  have hdiff : subMid K m c u i - c i =
      (2 * ((u i : ℕ) : ℝ) + 1 - (branchB K m : ℝ)) * scaleH K m := by
    change (c i - scaleR K m + (2 * ((u i : ℕ) : ℝ) + 1) * scaleH K m) - c i = _
    rw [hbm]; ring
  rw [hdiff, abs_le, hbm]
  exact ⟨by nlinarith, by nlinarith⟩

private abbrev SnapFn (d K : ℕ) : Type :=
  (m : ℕ) → GridWord d K m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

private def ValidSnap {d K : ℕ} (snap : SnapFn d K) : Prop :=
  ∀ (m : ℕ) (w : GridWord d K m) (mid : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    |snap m w mid i - mid i| ≤ (1 / 3 : ℝ) * scaleH K m

private noncomputable def treeCenter {d K : ℕ} (snap : SnapFn d K) :
    (m : ℕ) → GridWord d K m → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | m + 1, w =>
      snap m (initWord w) (subMid K m (treeCenter snap m (initWord w)) (lastDigit w))

private lemma treeCenter_succ_takeWord {d K : ℕ} (snap : SnapFn d K)
    (α : GridSeq d K) (m : ℕ) :
    treeCenter snap (m + 1) (takeWord α (m + 1)) =
      snap m (takeWord α m) (subMid K m (treeCenter snap m (takeWord α m)) (α m)) :=
  rfl

private lemma abs_treeCenter_step_le {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) (α : GridSeq d K) (m : ℕ) (i : Fin d) :
    |treeCenter snap (m + 1) (takeWord α (m + 1)) i -
        treeCenter snap m (takeWord α m) i| ≤ scaleR K m - scaleR K (m + 1) := by
  rw [treeCenter_succ_takeWord]
  set c := treeCenter snap m (takeWord α m)
  set mid := subMid K m c (α m)
  have h1 : |mid i - c i| ≤ scaleR K m - scaleH K m := abs_subMid_sub_le hK m c (α m) i
  have h2 := hsnap m (takeWord α m) mid i
  have h3 := six_mul_scaleR_succ_le_scaleH hK m
  have htri : |snap m (takeWord α m) mid i - c i| ≤
      |snap m (takeWord α m) mid i - mid i| + |mid i - c i| := by
    have heq : snap m (takeWord α m) mid i - c i =
        (snap m (takeWord α m) mid i - mid i) + (mid i - c i) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith [scaleH_pos hK m]

private lemma abs_treeCenter_telescope_le {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) (α : GridSeq d K) {m M : ℕ} (hmM : m ≤ M)
    (i : Fin d) :
    |treeCenter snap M (takeWord α M) i -
        treeCenter snap m (takeWord α m) i| ≤ scaleR K m - scaleR K M := by
  induction M, hmM using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
      have hstep := abs_treeCenter_step_le hK hsnap α k i
      have heq : treeCenter snap (k + 1) (takeWord α (k + 1)) i -
            treeCenter snap m (takeWord α m) i =
          (treeCenter snap (k + 1) (takeWord α (k + 1)) i -
            treeCenter snap k (takeWord α k) i) +
          (treeCenter snap k (takeWord α k) i -
            treeCenter snap m (takeWord α m) i) := by ring
      have htri := heq ▸ abs_add_le
        (treeCenter snap (k + 1) (takeWord α (k + 1)) i - treeCenter snap k (takeWord α k) i)
        (treeCenter snap k (takeWord α k) i - treeCenter snap m (takeWord α m) i)
      linarith

private lemma norm_le_sqrt_mul_of_abs_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i : Fin d, |x i| ≤ B) :
    ‖x‖ ≤ Real.sqrt d * B := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, x i ^ 2
        ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hx i)
      _ = (d : ℝ) * B ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private noncomputable def gridCodingMap {d K : ℕ} (snap : SnapFn d K)
    (α : GridSeq d K) : EuclideanSpace ℝ (Fin d) :=
  limUnder atTop fun m ↦ treeCenter snap m (takeWord α m)

private lemma tendsto_treeCenter {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) (α : GridSeq d K) :
    Tendsto (fun m ↦ treeCenter snap m (takeWord α m)) atTop
      (𝓝 (gridCodingMap snap α)) := by
  have hbound : ∀ {k N : ℕ}, N ≤ k →
      dist (treeCenter snap k (takeWord α k)) (treeCenter snap N (takeWord α N)) ≤
        Real.sqrt d * scaleR K N := fun {k N} hNk ↦ by
    rw [dist_eq_norm]
    refine norm_le_sqrt_mul_of_abs_le _ (scaleR_pos hK N).le fun i ↦ ?_
    have h := abs_treeCenter_telescope_le hK hsnap α hNk i
    change |treeCenter snap k (takeWord α k) i - treeCenter snap N (takeWord α N) i| ≤ scaleR K N
    linarith [scaleR_pos hK k]
  have hcauchy : CauchySeq fun m ↦ treeCenter snap m (takeWord α m) :=
    cauchySeq_of_le_tendsto_0 (fun N ↦ 2 * Real.sqrt d * scaleR K N)
      (fun n m N hNn hNm ↦ by
        linarith [hbound hNn, hbound hNm,
          dist_triangle_right (treeCenter snap n (takeWord α n))
            (treeCenter snap m (takeWord α m)) (treeCenter snap N (takeWord α N))])
      (by simpa using (tendsto_scaleR hK).const_mul (2 * Real.sqrt d))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [gridCodingMap, hx.limUnder_eq]
  exact hx

private lemma abs_gridCodingMap_sub_treeCenter_le {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) (α : GridSeq d K) (m : ℕ) (i : Fin d) :
    |gridCodingMap snap α i - treeCenter snap m (takeWord α m) i| ≤ scaleR K m := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ |x i - treeCenter snap m (takeWord α m) i|
  have hg : Continuous g := by
    have hi : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i := PiLp.continuous_apply 2 _ i
    exact continuous_abs.comp (hi.sub continuous_const)
  have htend : Tendsto (fun M ↦ g (treeCenter snap M (takeWord α M))) atTop
      (𝓝 (g (gridCodingMap snap α))) :=
    hg.continuousAt.tendsto.comp (tendsto_treeCenter hK hsnap α)
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop m] with M hM
  dsimp [g]
  linarith [abs_treeCenter_telescope_le hK hsnap α hM i, scaleR_pos hK M]

private lemma continuous_gridCodingMap {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) :
    Continuous (gridCodingMap snap) := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [Metric.continuousAt_iff']
  intro ε hε
  have htend : Tendsto (fun m ↦ 2 * Real.sqrt d * scaleR K m) atTop (𝓝 0) := by
    simpa using (tendsto_scaleR hK).const_mul (2 * Real.sqrt d)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hopen : IsOpen {β : GridSeq d K | ∀ j : Fin m, β j.1 = α j.1} := by
    have heq : {β : GridSeq d K | ∀ j : Fin m, β j.1 = α j.1} =
        ⋂ j : Fin m, (fun β : GridSeq d K ↦ β j.1) ⁻¹' {α j.1} := by ext β; simp
    exact heq ▸ isOpen_iInter_of_finite fun j ↦ (isOpen_discrete _).preimage (continuous_apply j.1)
  filter_upwards [hopen.mem_nhds (fun _ ↦ rfl)] with β hβ
  have htw : takeWord β m = takeWord α m := funext hβ
  have hdβ : dist (gridCodingMap snap β) (treeCenter snap m (takeWord α m)) ≤
      Real.sqrt d * scaleR K m := by
    rw [← htw, dist_eq_norm]
    exact norm_le_sqrt_mul_of_abs_le _ (scaleR_pos hK m).le
      (abs_gridCodingMap_sub_treeCenter_le hK hsnap β m)
  have hdα : dist (gridCodingMap snap α) (treeCenter snap m (takeWord α m)) ≤
      Real.sqrt d * scaleR K m := by
    rw [dist_eq_norm]
    exact norm_le_sqrt_mul_of_abs_le _ (scaleR_pos hK m).le
      (abs_gridCodingMap_sub_treeCenter_le hK hsnap α m)
  linarith [dist_triangle_right (gridCodingMap snap β) (gridCodingMap snap α)
    (treeCenter snap m (takeWord α m))]

private noncomputable def gridLimitSet {d K : ℕ} (snap : SnapFn d K) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (gridCodingMap snap)

private lemma isCompact_gridLimitSet {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) :
    IsCompact (gridLimitSet snap) := by
  have _ : ∀ m : ℕ, Finite (GridDigit d K m) := fun _ ↦ inferInstance
  exact isCompact_range (continuous_gridCodingMap hK hsnap)

private lemma scaleH_mul_le_dist_of_takeWord_eq {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) {α β : GridSeq d K} {m : ℕ}
    (htw : takeWord α m = takeWord β m) (i : Fin d) :
    (2 * |((α m i : ℕ) : ℝ) - ((β m i : ℕ) : ℝ)| - 1) * scaleH K m ≤
      dist (gridCodingMap snap α) (gridCodingMap snap β) := by
  set w := takeWord α m
  set c := treeCenter snap m w
  have h6 := six_mul_scaleR_succ_le_scaleH hK m
  have hmid_approx : ∀ γ : GridSeq d K, takeWord γ m = w →
      |gridCodingMap snap γ i - subMid K m c (γ m) i| ≤ (1 / 2 : ℝ) * scaleH K m :=
    fun γ hγ ↦ by
      have hloc := abs_gridCodingMap_sub_treeCenter_le hK hsnap γ (m + 1) i
      rw [treeCenter_succ_takeWord, hγ] at hloc
      have hsn := hsnap m w (subMid K m c (γ m)) i
      have heq : gridCodingMap snap γ i - subMid K m c (γ m) i =
          (gridCodingMap snap γ i - snap m w (subMid K m c (γ m)) i) +
            (snap m w (subMid K m c (γ m)) i - subMid K m c (γ m) i) := by ring
      have htri := heq ▸ abs_add_le
        (gridCodingMap snap γ i - snap m w (subMid K m c (γ m)) i)
        (snap m w (subMid K m c (γ m)) i - subMid K m c (γ m) i)
      linarith
  have hα_mid := hmid_approx α rfl
  have hβ_mid := hmid_approx β htw.symm
  have hmid_diff : |subMid K m c (α m) i - subMid K m c (β m) i| =
      2 * |((α m i : ℕ) : ℝ) - ((β m i : ℕ) : ℝ)| * scaleH K m := by
    have heq : subMid K m c (α m) i - subMid K m c (β m) i =
        2 * (((α m i : ℕ) : ℝ) - ((β m i : ℕ) : ℝ)) * scaleH K m := by
      change (c i - scaleR K m + (2 * ((α m i : ℕ) : ℝ) + 1) * scaleH K m) -
        (c i - scaleR K m + (2 * ((β m i : ℕ) : ℝ) + 1) * scaleH K m) = _
      ring
    rw [heq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (scaleH_pos hK m)]
  have hrev : |subMid K m c (α m) i - subMid K m c (β m) i| ≤
      |gridCodingMap snap α i - gridCodingMap snap β i| +
        |gridCodingMap snap α i - subMid K m c (α m) i| +
        |gridCodingMap snap β i - subMid K m c (β m) i| := by
    have h1 := abs_add_le
      ((gridCodingMap snap α i - gridCodingMap snap β i) -
        (gridCodingMap snap α i - subMid K m c (α m) i))
      (gridCodingMap snap β i - subMid K m c (β m) i)
    have h2 := abs_sub (gridCodingMap snap α i - gridCodingMap snap β i)
      (gridCodingMap snap α i - subMid K m c (α m) i)
    have heq : (gridCodingMap snap α i - gridCodingMap snap β i) -
        (gridCodingMap snap α i - subMid K m c (α m) i) +
        (gridCodingMap snap β i - subMid K m c (β m) i) =
        subMid K m c (α m) i - subMid K m c (β m) i := by ring
    rw [heq] at h1
    linarith
  have hcoord_le : |gridCodingMap snap α i - gridCodingMap snap β i| ≤
      dist (gridCodingMap snap α) (gridCodingMap snap β) := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (gridCodingMap snap α - gridCodingMap snap β) i
  linarith

private lemma six_scaleR_le_dist_of_takeWord_ne {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) {α β : GridSeq d K} {m : ℕ}
    (hne : takeWord α m ≠ takeWord β m) :
    6 * scaleR K m ≤ dist (gridCodingMap snap α) (gridCodingMap snap β) := by
  classical
  have hex : ∃ j : ℕ, j < m ∧ α j ≠ β j := by
    by_contra! hall
    exact hne (funext fun j ↦ hall j.1 j.2)
  set j := Nat.find hex
  obtain ⟨hjm, hαβj⟩ := Nat.find_spec hex
  have htw : takeWord α j = takeWord β j :=
    funext fun ⟨t, ht⟩ ↦ by
      by_contra hne_t
      exact Nat.find_min hex ht ⟨ht.trans hjm, hne_t⟩
  obtain ⟨i, hij⟩ : ∃ i : Fin d, α j i ≠ β j i := by
    by_contra! hi; exact hαβj (funext hi)
  have habs_ge_one : (1 : ℝ) ≤ |((α j i : ℕ) : ℝ) - ((β j i : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : ((α j i : ℕ) : ℝ) + 1 ≤ ((β j i : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hle : ((β j i : ℕ) : ℝ) + 1 ≤ ((α j i : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hdist := scaleH_mul_le_dist_of_takeWord_eq hK hsnap htw i
  have hm_pos : 1 ≤ m := by omega
  have hanti : scaleH K (m - 1) ≤ scaleH K j := scaleH_antitone hK (by omega)
  have h6 : 6 * scaleR K m ≤ scaleH K (m - 1) := by
    simpa [Nat.sub_add_cancel hm_pos] using six_mul_scaleR_succ_le_scaleH hK (m - 1)
  have h1 : scaleH K j ≤ (2 * |((α j i : ℕ) : ℝ) - ((β j i : ℕ) : ℝ)| - 1) * scaleH K j := by
    nlinarith [scaleH_pos hK j]
  linarith

private lemma eventually_takeWord_ne_of_ne {d K : ℕ} {α β : GridSeq d K} (hne : α ≠ β) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → takeWord α r ≠ takeWord β r := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, α j ≠ β j := by
    by_contra! hall; exact hne (funext hall)
  exact ⟨j + 1, fun r hr htw ↦ hj (congrFun htw ⟨j, by omega⟩)⟩

/-! ### Frostman measure and full Hausdorff dimension of `gridLimitSet` -/

private noncomputable def gridCantorMeasure (d K : ℕ) : Measure (GridSeq d K) :=
  Measure.infinitePi fun m ↦ Measure.uniformOfFinset (Finset.univ : Finset (GridDigit d K m))

private lemma isProbabilityMeasure_uniform_gridDigit (d : ℕ) {K : ℕ} (hK : 6 ≤ K) (m : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (GridDigit d K m))) := by
  have _ : Nonempty (Fin (branchB K m)) := ⟨⟨0, branchB_pos hK m⟩⟩
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply, Finset.card_univ,
    ← ENNReal.div_self (a := (Fintype.card (GridDigit d K m) : ℝ≥0∞))
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  congr 3
  ext u; simp

private lemma isProbabilityMeasure_gridCantorMeasure (d : ℕ) {K : ℕ} (hK : 6 ≤ K) :
    IsProbabilityMeasure (gridCantorMeasure d K) := by
  have _ : ∀ m, IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (GridDigit d K m))) :=
    isProbabilityMeasure_uniform_gridDigit d hK
  unfold gridCantorMeasure
  infer_instance

private noncomputable def gridFrostmanMeasure {d K : ℕ} (snap : SnapFn d K) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (gridCantorMeasure d K).map (gridCodingMap snap)

private lemma gridFrostmanMeasure_limitSet {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) :
    gridFrostmanMeasure snap (gridLimitSet snap) = 1 := by
  rw [gridFrostmanMeasure, Measure.map_apply (continuous_gridCodingMap hK hsnap).measurable
    (isCompact_gridLimitSet hK hsnap).isClosed.measurableSet]
  have hpre : gridCodingMap snap ⁻¹' gridLimitSet snap = Set.univ :=
    Set.eq_univ_of_forall fun α ↦ ⟨α, rfl⟩
  rw [hpre, (isProbabilityMeasure_gridCantorMeasure d hK).measure_univ]

private lemma card_filter_abs_sub_le (b c R : ℕ) :
    (Finset.univ.filter fun t : Fin b ↦ |((t : ℕ) : ℤ) - (c : ℤ)| ≤ (R : ℤ)).card ≤
      2 * R + 1 := by
  rw [← Finset.card_range (2 * R + 1)]
  let f : Fin b → ℕ := fun t ↦ Int.toNat (((t : ℕ) : ℤ) - (c : ℤ) + (R : ℤ))
  refine Finset.card_le_card_of_injOn f (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, abs_le] at ht
    rw [Finset.mem_coe, Finset.mem_range]; dsimp [f]; omega
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, abs_le] at ht₁ ht₂
    dsimp [f] at heq
    have hval : (t₁ : ℕ) = (t₂ : ℕ) := by omega
    exact Fin.ext hval

private lemma gridCantorMeasure_prefix_cylinder {d K : ℕ} (hK : 6 ≤ K)
    (m : ℕ) (α₀ : GridSeq d K) (U : Finset (GridDigit d K m)) :
    gridCantorMeasure d K
      {β : GridSeq d K | (∀ j : Fin m, β j.1 = α₀ j.1) ∧ β m ∈ U} =
      (U.card : ℝ≥0∞) *
        (∏ j ∈ Finset.range (m + 1), ((branchB K j ^ d : ℕ) : ℝ≥0∞))⁻¹ := by
  classical
  have _ : ∀ k, IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (GridDigit d K k))) :=
    isProbabilityMeasure_uniform_gridDigit d hK
  let S : (k : ℕ) → Set (GridDigit d K k) := fun k ↦
    if hk : k = m then hk ▸ (U : Set (GridDigit d K m)) else {α₀ k}
  have hset : {β : GridSeq d K | (∀ j : Fin m, β j.1 = α₀ j.1) ∧ β m ∈ U} =
      (Finset.range (m + 1) : Set ℕ).pi S := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hpre, hm⟩ k hk
      by_cases hkm : k = m
      · subst hkm; simpa [S] using hm
      · simpa [S, hkm] using hpre ⟨k, by omega⟩
    · intro hall
      exact ⟨fun j ↦ by simpa [S, j.2.ne] using hall j.1 (Nat.lt_succ_of_lt j.2),
        by simpa [S] using hall m (Nat.lt_succ_self m)⟩
  rw [hset, gridCantorMeasure,
    Measure.infinitePi_pi _ (fun k _ ↦ Set.Finite.measurableSet (Set.toFinite _)),
    Finset.prod_range_succ]
  have hcard : ∀ k : ℕ, Fintype.card (GridDigit d K k) = branchB K k ^ d := fun _ ↦ by simp
  have hlt_prod : ∏ j ∈ Finset.range m,
      Measure.uniformOfFinset (Finset.univ : Finset (GridDigit d K j)) (S j) =
      ∏ j ∈ Finset.range m, (((branchB K j ^ d : ℕ) : ℝ≥0∞))⁻¹ := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ m := (Finset.mem_range.mp hj).ne
    simp only [S, hne, ↓reduceDIte,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hm_term : Measure.uniformOfFinset (Finset.univ : Finset (GridDigit d K m)) (S m) =
      (U.card : ℝ≥0∞) * (((branchB K m ^ d : ℕ) : ℝ≥0∞))⁻¹ := by
    have hSm : S m = (U : Set (GridDigit d K m)) := by simp [S]
    rw [hSm, Measure.uniformOfFinset_apply, Finset.card_univ, hcard, div_eq_mul_inv]
    congr 3
    ext u; simp
  have hprod_ne_zero : (∏ j ∈ Finset.range m, ((branchB K j ^ d : ℕ) : ℝ≥0∞)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero d (branchB_pos hK j).ne')
  have hprod_ne_top : (∏ j ∈ Finset.range m, ((branchB K j ^ d : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _
  have hpw : (Finset.range m : Set ℕ).Pairwise fun i j ↦
      ((branchB K i ^ d : ℕ) : ℝ≥0∞) ≠ 0 ∨ ((branchB K j ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)
  rw [hlt_prod, hm_term, Finset.prod_range_succ,
    ENNReal.mul_inv (Or.inl hprod_ne_zero) (Or.inl hprod_ne_top),
    ENNReal.prod_inv_distrib hpw]
  ring

private lemma gridFrostmanMeasure_closedBall_le_at_scale {d K : ℕ} (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) (z : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (m : ℕ)
    (hlo : scaleR K (m + 1) ≤ ρ) (hhi : ρ < scaleR K m) :
    gridFrostmanMeasure snap (Metric.closedBall z ρ) ≤
      ENNReal.ofReal ((4 * (K : ℝ) ^ (m + 1) * ρ) ^ d) := by
  classical
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (scaleR_pos hK (m + 1)) hlo
  rw [gridFrostmanMeasure, Measure.map_apply (continuous_gridCodingMap hK hsnap).measurable
    Metric.isClosed_closedBall.measurableSet]
  rcases (gridCodingMap snap ⁻¹' Metric.closedBall z ρ).eq_empty_or_nonempty with hemp | ⟨α₀, hα₀⟩
  · simp [hemp]
  set R : ℕ := Nat.floor (ρ / scaleH K m) + 1
  let validCoord : Fin d → Finset (Fin (branchB K m)) := fun i ↦
    Finset.univ.filter fun t : Fin (branchB K m) ↦
      |((t : ℕ) : ℤ) - ((α₀ m i : ℕ) : ℤ)| ≤ (R : ℤ)
  let U : Finset (GridDigit d K m) := Fintype.piFinset validCoord
  have hsub : gridCodingMap snap ⁻¹' Metric.closedBall z ρ ⊆
      {β : GridSeq d K | (∀ j : Fin m, β j.1 = α₀ j.1) ∧ β m ∈ U} := by
    intro β hβ
    have hd_le : dist (gridCodingMap snap β) (gridCodingMap snap α₀) ≤ 2 * ρ := by
      linarith [Metric.mem_closedBall.mp hβ, Metric.mem_closedBall.mp hα₀,
        dist_triangle_right (gridCodingMap snap β) (gridCodingMap snap α₀) z]
    have htw : takeWord β m = takeWord α₀ m := by
      by_contra hne
      linarith [six_scaleR_le_dist_of_takeWord_ne hK hsnap hne]
    refine ⟨fun j ↦ congrFun htw j, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    simp only [validCoord, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh_pos : 0 < scaleH K m := scaleH_pos hK m
    have habs_real : |((β m i : ℕ) : ℝ) - ((α₀ m i : ℕ) : ℝ)| ≤ ρ / scaleH K m + 1 / 2 := by
      have hdiv := (le_div_iff₀ hh_pos).mpr
        ((scaleH_mul_le_dist_of_takeWord_eq hK hsnap htw i).trans hd_le)
      have heq : 2 * ρ / scaleH K m = 2 * (ρ / scaleH K m) := by ring
      linarith
    have hfloor_lt : ρ / scaleH K m < (R : ℝ) := by
      dsimp [R]; exact_mod_cast Nat.lt_floor_add_one (ρ / scaleH K m)
    have hcast : (|((β m i : ℕ) : ℤ) - ((α₀ m i : ℕ) : ℤ)| : ℝ) < ((R + 1 : ℕ) : ℝ) := by
      simpa [Int.cast_abs] using (by push_cast; linarith :
        |((β m i : ℕ) : ℝ) - ((α₀ m i : ℕ) : ℝ)| < ((R + 1 : ℕ) : ℝ))
    have hlt_z : |((β m i : ℕ) : ℤ) - ((α₀ m i : ℕ) : ℤ)| < ((R + 1 : ℕ) : ℤ) := by
      exact_mod_cast hcast
    omega
  have hcard_U : U.card ≤ (2 * R + 1) ^ d := by
    rw [Fintype.card_piFinset]
    calc ∏ i : Fin d, (validCoord i).card
        ≤ ∏ _i : Fin d, (2 * R + 1) := by
          gcongr with i
          exact card_filter_abs_sub_le _ _ _
      _ = (2 * R + 1) ^ d := by simp
  have hR_bound : (2 * R + 1 : ℝ) ≤ 4 * (ρ / scaleR K (m + 1)) := by
    have hh_pos : 0 < scaleH K m := scaleH_pos hK m
    have hr_pos : 0 < scaleR K (m + 1) := scaleR_pos hK (m + 1)
    have hfl : (Nat.floor (ρ / scaleH K m) : ℝ) ≤ ρ / scaleH K m :=
      Nat.floor_le (div_nonneg hρ_pos.le hh_pos.le)
    have hR_le : (R : ℝ) ≤ ρ / scaleH K m + 1 := by dsimp [R]; push_cast; linarith
    have h1 : ρ / scaleH K m ≤ ρ / (6 * scaleR K (m + 1)) :=
      div_le_div_of_nonneg_left hρ_pos.le (by positivity) (six_mul_scaleR_succ_le_scaleH hK m)
    have heq : ρ / (6 * scaleR K (m + 1)) = (1 / 6 : ℝ) * (ρ / scaleR K (m + 1)) := by ring
    have hone : 1 ≤ ρ / scaleR K (m + 1) := (one_le_div hr_pos).mpr hlo
    linarith
  have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ) :=
    Finset.prod_pos fun j _ ↦ by exact_mod_cast branchB_pos hK j
  have hbase_le : (2 * R + 1 : ℝ) / (∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) ≤
      4 * (K : ℝ) ^ (m + 1) * ρ := by
    have hr_pos : 0 < scaleR K (m + 1) := scaleR_pos hK (m + 1)
    have hident := prod_branchB_mul_scaleR hK (m + 1)
    have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ (m + 1) :=
      pow_pos (by exact_mod_cast (by omega : 0 < K)) _
    rw [div_le_iff₀ hprod_pos]
    have hinv_eq : (scaleR K (m + 1))⁻¹ =
        (K : ℝ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ) := by
      apply mul_left_cancel₀ hr_pos.ne'
      rw [mul_inv_cancel₀ hr_pos.ne']
      calc 1 = (K : ℝ) ^ (m + 1) * ((K : ℝ) ^ (m + 1))⁻¹ := (mul_inv_cancel₀ hKpow_pos.ne').symm
        _ = (K : ℝ) ^ (m + 1) *
              ((∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) * scaleR K (m + 1)) := by
            rw [hident]
        _ = scaleR K (m + 1) *
              ((K : ℝ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) := by ring
    calc (2 * R + 1 : ℝ) ≤ 4 * (ρ / scaleR K (m + 1)) := hR_bound
      _ = 4 * ρ * (scaleR K (m + 1))⁻¹ := by ring
      _ = 4 * (K : ℝ) ^ (m + 1) * ρ * ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ) := by
            rw [hinv_eq]; ring
  calc gridCantorMeasure d K (gridCodingMap snap ⁻¹' Metric.closedBall z ρ)
      ≤ gridCantorMeasure d K {β : GridSeq d K | (∀ j : Fin m, β j.1 = α₀ j.1) ∧ β m ∈ U} :=
        measure_mono hsub
    _ = (U.card : ℝ≥0∞) *
          (∏ j ∈ Finset.range (m + 1), ((branchB K j ^ d : ℕ) : ℝ≥0∞))⁻¹ :=
        gridCantorMeasure_prefix_cylinder hK m α₀ U
    _ ≤ (((2 * R + 1) ^ d : ℕ) : ℝ≥0∞) *
          (∏ j ∈ Finset.range (m + 1), ((branchB K j ^ d : ℕ) : ℝ≥0∞))⁻¹ := by
        gcongr
    _ = ENNReal.ofReal (((2 * R + 1 : ℝ) /
          (∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ))) ^ d) := by
        have h1 : (((2 * R + 1) ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 * R + 1 : ℝ) ^ d) := by
          rw [ENNReal.ofReal_pow (by positivity)]; norm_cast
        have hp : ∏ j ∈ Finset.range (m + 1), ((branchB K j ^ d : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal ((∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) ^ d) := by
          have hnat : ((∏ j ∈ Finset.range (m + 1), branchB K j) ^ d : ℕ) =
              ∏ j ∈ Finset.range (m + 1), branchB K j ^ d := (Finset.prod_pow _ _ _).symm
          have hreal : ((∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) ^ d) =
              (((∏ j ∈ Finset.range (m + 1), branchB K j) ^ d : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hreal, ENNReal.ofReal_natCast, hnat, Nat.cast_prod]
        rw [h1, hp, ← ENNReal.ofReal_inv_of_pos (pow_pos hprod_pos d),
          ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv, div_pow]
    _ ≤ ENNReal.ofReal ((4 * (K : ℝ) ^ (m + 1) * ρ) ^ d) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hbase_le d)

private lemma gridFrostmanMeasure_singleton_zero {d K : ℕ} (hd : 1 ≤ d) (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) (z : EuclideanSpace ℝ (Fin d)) :
    gridFrostmanMeasure snap {z} = 0 := by
  have hle : ∀ m : ℕ, gridFrostmanMeasure snap {z} ≤
      ENNReal.ofReal ((4 * (K : ℝ) ^ (m + 1) * scaleR K (m + 1)) ^ d) := fun m ↦
    (measure_mono (Set.singleton_subset_iff.mpr
      (Metric.mem_closedBall_self (scaleR_pos hK (m + 1)).le))).trans
      (gridFrostmanMeasure_closedBall_le_at_scale hK hsnap z m le_rfl
        (scaleR_strictAnti hK (Nat.lt_succ_self m)))
  have hsmall : ∀ m : ℕ, 4 * (K : ℝ) ^ (m + 1) * scaleR K (m + 1) ≤ 4 * (1 / 6 : ℝ) ^ (m + 1) :=
    fun m ↦ by
      have hident := prod_branchB_mul_scaleR hK (m + 1)
      have hprod_ge : (6 : ℝ) ^ (m + 1) ≤ ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ) := by
        calc (6 : ℝ) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), (6 : ℝ) := by simp
          _ ≤ ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ) := by
              gcongr with j
              exact_mod_cast branchB_ge_six hK j
      have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ) :=
        lt_of_lt_of_le (by positivity) hprod_ge
      have hK_pos : (0 : ℝ) < (K : ℝ) ^ (m + 1) :=
        pow_pos (by exact_mod_cast (by omega : 0 < K)) _
      have heq : (K : ℝ) ^ (m + 1) * scaleR K (m + 1) =
          (∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ))⁻¹ := by
        apply mul_left_cancel₀ hprod_pos.ne'
        rw [mul_inv_cancel₀ hprod_pos.ne']
        calc (∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) *
              ((K : ℝ) ^ (m + 1) * scaleR K (m + 1))
            = (K : ℝ) ^ (m + 1) *
                ((∏ j ∈ Finset.range (m + 1), (branchB K j : ℝ)) * scaleR K (m + 1)) := by ring
          _ = 1 := by rw [hident, mul_inv_cancel₀ hK_pos.ne']
      rw [mul_assoc, heq, one_div, inv_pow]
      gcongr
  have htend_real : Tendsto (fun m : ℕ ↦ (4 * (1 / 6 : ℝ) ^ (m + 1)) ^ d) atTop (𝓝 0) := by
    have hd_ne : d ≠ 0 := by omega
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : Tendsto (fun m : ℕ ↦ 4 * (1 / 6 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
      simpa using (hpow.comp (tendsto_add_atTop_nat 1)).const_mul 4
    simpa [zero_pow hd_ne] using h0.pow d
  have htend_enn : Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal ((4 * (1 / 6 : ℝ) ^ (m + 1)) ^ d)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal htend_real
  have hle' : ∀ m : ℕ, gridFrostmanMeasure snap {z} ≤
      ENNReal.ofReal ((4 * (1 / 6 : ℝ) ^ (m + 1)) ^ d) := fun m ↦ by
    have hr_nn : 0 ≤ scaleR K (m + 1) := (scaleR_pos hK (m + 1)).le
    exact (hle m).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hsmall m) d))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend_enn hle')

private lemma ofReal_sub_le_dimH_gridLimitSet {d K : ℕ} (hd : 1 ≤ d) (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) {ε : ℝ} (hε : 0 < ε) (hεd : ε < (d : ℝ)) :
    ENNReal.ofReal ((d : ℝ) - ε) ≤ dimH (gridLimitSet snap) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * (d : ℝ) / ε)
  have hM' : 2 * (d : ℝ) ≤ ε * (M : ℝ) := by
    linarith [(div_le_iff₀ hε).mp hM]
  set s : ℝ := (d : ℝ) - ε
  have hs_pos : 0 < s := by dsimp [s]; linarith
  set C : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ d)
  have hC_ne_zero : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hC_ne_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  set r₀ : ℝ≥0∞ := ENNReal.ofReal (scaleR K (M + 1))
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mpr (scaleR_pos hK (M + 1))
  have hr₀_lt_top : r₀ < ⊤ := ENNReal.ofReal_lt_top
  have hclosedBall : ∀ (z : EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
      0 ≤ ρ → ρ ≤ scaleR K (M + 1) →
      gridFrostmanMeasure snap (Metric.closedBall z ρ) ≤ C * ENNReal.ofReal ρ ^ s := by
    intro z ρ hρ_nn hρ_le
    rcases eq_or_lt_of_le hρ_nn with rfl | hr_pos
    · simp [Metric.closedBall_zero, gridFrostmanMeasure_singleton_zero hd hK hsnap z]
    · have hex : ∃ k : ℕ, scaleR K k ≤ ρ :=
        ((tendsto_scaleR hK).eventually (Iic_mem_nhds hr_pos)).exists
      set k := Nat.find hex
      have hk_spec : scaleR K k ≤ ρ := Nat.find_spec hex
      have hk_gt : M < k := by
        by_contra! hkM
        linarith [scaleR_strictAnti hK (Nat.lt_succ_of_le hkM)]
      set m := k - 1
      have hkm : m + 1 = k := Nat.sub_add_cancel (by omega)
      have hMm : M ≤ m := by omega
      have hhi : ρ < scaleR K m := not_le.mp (Nat.find_min hex (by omega))
      have hlo : scaleR K (m + 1) ≤ ρ := by rwa [hkm]
      have hball := gridFrostmanMeasure_closedBall_le_at_scale hK hsnap z m hlo hhi
      have hK_gt_one : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      have hr_eps : ρ ^ ε ≤ (((K : ℝ) ^ (m * (m + 1) / 2))⁻¹) ^ ε :=
        Real.rpow_le_rpow hr_pos.le (hhi.le.trans (scaleR_le_inv_pow_tri hK m)) hε.le
      have htri_even : 2 * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
      have hexp_le : ((d * (m + 1) : ℕ) : ℝ) ≤ ((m * (m + 1) / 2 : ℕ) : ℝ) * ε := by
        have hm_ge : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMm
        have h1 : 2 * (d : ℝ) ≤ ε * (m : ℝ) := hM'.trans (mul_le_mul_of_nonneg_left hm_ge hε.le)
        push_cast; nlinarith [htri_even]
      have hK_pow_le : (K : ℝ) ^ (d * (m + 1)) * ρ ^ ε ≤ 1 := by
        have hpow_rpow : (K : ℝ) ^ (d * (m + 1)) = (K : ℝ) ^ (((d * (m + 1) : ℕ) : ℝ)) :=
          (Real.rpow_natCast (K : ℝ) (d * (m + 1))).symm
        have hinv_rpow : (((K : ℝ) ^ (m * (m + 1) / 2))⁻¹) ^ ε =
            ((K : ℝ) ^ (((m * (m + 1) / 2 : ℕ) : ℝ) * ε))⁻¹ := by
          rw [Real.inv_rpow (pow_nonneg hK_pos.le _),
            ← Real.rpow_natCast (K : ℝ) (m * (m + 1) / 2), ← Real.rpow_mul hK_pos.le]
        calc (K : ℝ) ^ (d * (m + 1)) * ρ ^ ε
            ≤ (K : ℝ) ^ (((d * (m + 1) : ℕ) : ℝ)) *
                (((K : ℝ) ^ (m * (m + 1) / 2))⁻¹) ^ ε := by
              rw [← hpow_rpow]; exact mul_le_mul_of_nonneg_left hr_eps (by positivity)
          _ ≤ (K : ℝ) ^ (((m * (m + 1) / 2 : ℕ) : ℝ) * ε) *
                ((K : ℝ) ^ (((m * (m + 1) / 2 : ℕ) : ℝ) * ε))⁻¹ := by
              rw [hinv_rpow]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hK_gt_one hexp_le) (by positivity)
          _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hK_pos _).ne'
      have hreal_bound : (4 * (K : ℝ) ^ (m + 1) * ρ) ^ d ≤ (4 : ℝ) ^ d * ρ ^ s := by
        have hsplit_r : ρ ^ d = ρ ^ ε * ρ ^ s := by
          rw [← Real.rpow_natCast ρ d, show (d : ℝ) = ε + s by dsimp [s]; ring,
            Real.rpow_add hr_pos]
        calc (4 * (K : ℝ) ^ (m + 1) * ρ) ^ d
            = (4 : ℝ) ^ d * (((K : ℝ) ^ (m + 1)) ^ d * ρ ^ d) := by ring
          _ = (4 : ℝ) ^ d * (((K : ℝ) ^ (d * (m + 1)) * ρ ^ ε) * ρ ^ s) := by
              rw [← pow_mul, Nat.mul_comm (m + 1) d, hsplit_r, mul_assoc]
          _ ≤ (4 : ℝ) ^ d * (1 * ρ ^ s) := by gcongr
          _ = (4 : ℝ) ^ d * ρ ^ s := by ring
      have henn_eq : ENNReal.ofReal ((4 : ℝ) ^ d * ρ ^ s) = C * ENNReal.ofReal ρ ^ s := by
        dsimp [C]; rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hr_pos]
      exact hball.trans ((ENNReal.ofReal_le_ofReal hreal_bound).trans_eq henn_eq)
  have hle_haus : C⁻¹ • gridFrostmanMeasure snap ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s (C⁻¹ • gridFrostmanMeasure snap) r₀ hr₀_pos fun A hA ↦ ?_
    rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · have hediam_ne_top : Metric.ediam A ≠ ⊤ := (hA.trans_lt hr₀_lt_top).ne
      set ρ : ℝ := ENNReal.toReal (Metric.ediam A)
      have hediam_eq : Metric.ediam A = ENNReal.ofReal ρ :=
        (ENNReal.ofReal_toReal hediam_ne_top).symm
      have hρ_le : ρ ≤ scaleR K (M + 1) := by
        have := ENNReal.toReal_mono hr₀_lt_top.ne hA
        rwa [ENNReal.toReal_ofReal (scaleR_pos hK (M + 1)).le] at this
      have hsub : A ⊆ Metric.closedBall z ρ := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_edist]
        exact ENNReal.toReal_mono hediam_ne_top (Metric.edist_le_ediam_of_mem hy hz)
      have hμA : gridFrostmanMeasure snap A ≤ C * Metric.ediam A ^ s := by
        rw [hediam_eq]
        exact (measure_mono hsub).trans (hclosedBall z ρ ENNReal.toReal_nonneg hρ_le)
      calc (C⁻¹ • gridFrostmanMeasure snap) A = C⁻¹ * gridFrostmanMeasure snap A := by simp
        _ ≤ C⁻¹ * (C * Metric.ediam A ^ s) := mul_le_mul_right hμA C⁻¹
        _ = (C⁻¹ * C) * Metric.ediam A ^ s := (mul_assoc _ _ _).symm
        _ = Metric.ediam A ^ s := by rw [ENNReal.inv_mul_cancel hC_ne_zero hC_ne_top, one_mul]
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hs_coe : (s_nn : ℝ) = s := rfl
  have hH_ne_zero : μH[s_nn] (gridLimitSet snap) ≠ 0 := by
    rw [hs_coe]
    have hpos : C⁻¹ ≤ μH[s] (gridLimitSet snap) := by
      calc C⁻¹ = C⁻¹ * 1 := (mul_one _).symm
        _ = (C⁻¹ • gridFrostmanMeasure snap) (gridLimitSet snap) := by
            simp [gridFrostmanMeasure_limitSet hK hsnap]
        _ ≤ μH[s] (gridLimitSet snap) := hle_haus (gridLimitSet snap)
    exact ((ENNReal.inv_pos.mpr hC_ne_top).trans_le hpos).ne'
  calc ENNReal.ofReal s = (s_nn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hs_pos.le
    _ ≤ dimH (gridLimitSet snap) := le_dimH_of_hausdorffMeasure_ne_zero hH_ne_zero

private theorem dimH_gridLimitSet_eq {d K : ℕ} (hd : 1 ≤ d) (hK : 6 ≤ K)
    {snap : SnapFn d K} (hsnap : ValidSnap snap) :
    dimH (gridLimitSet snap) = (d : ℝ≥0∞) := by
  apply le_antisymm
  · calc dimH (gridLimitSet snap)
        ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono (Set.subset_univ _)
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Real.dimH_univ_eq_finrank _
      _ = (d : ℝ≥0∞) := by rw [finrank_euclideanSpace_fin]
  · have h_all : ∀ n : ℕ,
        ENNReal.ofReal ((d : ℝ) - 1 / ((n : ℝ) + 2)) ≤ dimH (gridLimitSet snap) := fun n ↦ by
      have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlt : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ofReal_sub_le_dimH_gridLimitSet hd hK hsnap hε_pos (by linarith)
    have htend : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal ((d : ℝ) - 1 / ((n : ℝ) + 2))) atTop (𝓝 (d : ℝ≥0∞)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (d : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (d : ℝ)) := by
        simpa using tendsto_const_nhds.sub h0
      simpa [ENNReal.ofReal_natCast] using ENNReal.tendsto_ofReal h1
    exact le_of_tendsto' htend h_all

/-! ### Lattice rounding and countable task scheduling helpers -/

private noncomputable def roundIndex (η s t : ℝ) : ℤ :=
  Int.floor ((t - s) / η + 1 / 2)

private noncomputable def roundPoint (η s t : ℝ) : ℝ :=
  s + (roundIndex η s t : ℝ) * η

private lemma abs_roundPoint_sub_le {η : ℝ} (hη : 0 < η) (s t : ℝ) :
    |roundPoint η s t - t| ≤ (1 / 2 : ℝ) * η := by
  dsimp [roundPoint, roundIndex]
  have hlo : -(1 / 2 : ℝ) ≤ (Int.floor ((t - s) / η + 1 / 2) : ℝ) - (t - s) / η := by
    linarith [Int.lt_floor_add_one ((t - s) / η + 1 / 2)]
  have hhi : (Int.floor ((t - s) / η + 1 / 2) : ℝ) - (t - s) / η ≤ 1 / 2 := by
    linarith [Int.floor_le ((t - s) / η + 1 / 2)]
  have hmul1 := mul_le_mul_of_nonneg_right hlo hη.le
  have hmul2 := mul_le_mul_of_nonneg_right hhi hη.le
  have heq : ((Int.floor ((t - s) / η + 1 / 2) : ℝ) - (t - s) / η) * η =
      (s + (Int.floor ((t - s) / η + 1 / 2) : ℝ) * η) - t := by
    field_simp [hη.ne']; ring
  rw [heq] at hmul1 hmul2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma int_add_half_abs_ge_half (N : ℤ) : (1 / 2 : ℝ) ≤ |(N : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 N with hN | hN
  · have hN' : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hN' : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hN
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma exists_nat_schedule {τ : Type*} [Countable τ] [Nonempty τ] (depth : τ → ℕ) :
    ∃ sched : ℕ → τ, ∀ x : τ, ∃ m : ℕ, depth x ≤ m ∧ sched m = x := by
  obtain ⟨e, he⟩ := exists_surjective_nat τ
  refine ⟨fun m ↦ e (Nat.unpair m).1, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := he x
  exact ⟨Nat.pair a (depth (e a)), Nat.right_le_pair a (depth (e a)), by simp⟩

/-! ### Proof of Keleti–Maga full-dimensional parallelogram avoidance -/

private abbrev ParaTask (d K : ℕ) : Type := Σ r : ℕ, GridWord d K r

/-- **Keleti–Maga full-dimensional parallelogram-avoidance theorem** (Keleti, *Real Anal. Exchange*
**24** (1998/99), 843–844 for $d = 1$; Maga, *Real Anal. Exchange* **36** (2010/11), 79–90, p. 80
for $d \ge 2$): for every dimension $d \ge 1$, there exists a compact subset
$A \subset \mathbb{R}^d$ of full Hausdorff dimension $\dim_{\mathcal{H}}(A) = d$ containing no four
pairwise distinct vertices of a parallelogram ($p_2 - p_1 = p_4 - p_3$). -/
theorem maga_exists_compact_full_dimH_avoiding_parallelogram
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact A ∧ dimH A = (d : ℝ≥0∞) ∧ ¬ ContainsParallelogram A := by
  classical
  let K : ℕ := 30
  have hK : 6 ≤ K := by norm_num [K]
  let i₀ : Fin d := ⟨0, hd⟩
  have _ : Nonempty (ParaTask d K) := ⟨⟨0, fun j ↦ j.elim0⟩⟩
  have _ : Countable (ParaTask d K) := inferInstance
  obtain ⟨sched, hsched⟩ := exists_nat_schedule (τ := ParaTask d K) Sigma.fst
  let η : ℕ → ℝ := fun m ↦ (2 / 3 : ℝ) * scaleH K m
  have hη_pos : ∀ m : ℕ, 0 < η m := fun m ↦ mul_pos (by norm_num) (scaleH_pos hK m)
  have hr_eq_η : ∀ m : ℕ, scaleR K (m + 1) = (1 / 20 : ℝ) * η m := fun m ↦ by
    dsimp [η, K]; rw [scaleR_succ_eq_scaleH_div]; norm_num; ring
  let shiftAt : (m : ℕ) → GridWord d K m → ℝ := fun m w ↦
    if hrm : (sched m).1 ≤ m then
      if truncWord hrm w = (sched m).2 then (1 / 2 : ℝ) * η m else 0
    else 0
  let snap : SnapFn d K := fun m w mid ↦
    WithLp.toLp 2 fun i ↦
      if i = i₀ then roundPoint (η m) (shiftAt m w) (mid i₀) else mid i
  have hsnap : ValidSnap snap := fun m w mid i ↦ by
    change |(if i = i₀ then roundPoint (η m) (shiftAt m w) (mid i₀) else mid i) - mid i| ≤
      (1 / 3 : ℝ) * scaleH K m
    split_ifs with hi
    · subst hi
      calc |roundPoint (η m) (shiftAt m w) (mid i₀) - mid i₀|
          ≤ (1 / 2 : ℝ) * η m := abs_roundPoint_sub_le (hη_pos m) _ _
        _ = (1 / 3 : ℝ) * scaleH K m := by dsimp [η]; ring
    · simp [(scaleH_pos hK m).le]
  refine ⟨gridLimitSet snap, isCompact_gridLimitSet hK hsnap,
    dimH_gridLimitSet_eq hd hK hsnap, ?_⟩
  rw [containsParallelogram_iff]
  rintro ⟨_, ⟨α₁, rfl⟩, _, ⟨α₂, rfl⟩, _, ⟨α₃, rfl⟩, _, ⟨α₄, rfl⟩, hpar⟩
  rw [isParallelogram_iff] at hpar
  rcases hpar with ⟨hinj, hdiff⟩
  have h12 : α₁ ≠ α₂ := fun h ↦ absurd (@hinj 0 1 (by simp [h])) (by decide)
  have h13 : α₁ ≠ α₃ := fun h ↦ absurd (@hinj 0 2 (by simp [h])) (by decide)
  have h14 : α₁ ≠ α₄ := fun h ↦ absurd (@hinj 0 3 (by simp [h])) (by decide)
  obtain ⟨r₂, hr₂⟩ := eventually_takeWord_ne_of_ne h12
  obtain ⟨r₃, hr₃⟩ := eventually_takeWord_ne_of_ne h13
  obtain ⟨r₄, hr₄⟩ := eventually_takeWord_ne_of_ne h14
  let r : ℕ := max r₂ (max r₃ r₄)
  have hne₂ : takeWord α₂ r ≠ takeWord α₁ r := (hr₂ r (le_max_left _ _)).symm
  have hne₃ : takeWord α₃ r ≠ takeWord α₁ r :=
    (hr₃ r ((le_max_left _ _).trans (le_max_right _ _))).symm
  have hne₄ : takeWord α₄ r ≠ takeWord α₁ r :=
    (hr₄ r ((le_max_right _ _).trans (le_max_right _ _))).symm
  obtain ⟨m, hrm, hsm⟩ := hsched ⟨r, takeWord α₁ r⟩
  have h_center : ∀ α : GridSeq d K,
      ∃ k : ℤ, treeCenter snap (m + 1) (takeWord α (m + 1)) i₀ =
        shiftAt m (takeWord α m) + (k : ℝ) * η m := fun α ↦ by
    rw [treeCenter_succ_takeWord]
    exact ⟨roundIndex (η m) (shiftAt m (takeWord α m))
      (subMid K m (treeCenter snap m (takeWord α m)) (α m) i₀), by simp [snap, roundPoint]⟩
  have hsh₁ : shiftAt m (takeWord α₁ m) = (1 / 2 : ℝ) * η m := by
    dsimp only [shiftAt]; generalize sched m = sm at hsm ⊢; subst hsm
    have htw : truncWord hrm (takeWord α₁ m) = takeWord α₁ r := rfl
    rw [dite_eq_left hrm, ite_eq_left htw]
  have hsh_other : ∀ α : GridSeq d K, takeWord α r ≠ takeWord α₁ r →
      shiftAt m (takeWord α m) = 0 := fun α hne ↦ by
    dsimp only [shiftAt]; generalize sched m = sm at hsm ⊢; subst hsm
    have htw_ne : truncWord hrm (takeWord α m) ≠ takeWord α₁ r := hne
    rw [dite_eq_left hrm, ite_eq_right htw_ne]
  obtain ⟨k₁, hk₁⟩ := h_center α₁; obtain ⟨k₂, hk₂⟩ := h_center α₂
  obtain ⟨k₃, hk₃⟩ := h_center α₃; obtain ⟨k₄, hk₄⟩ := h_center α₄
  rw [hsh₁] at hk₁; rw [hsh_other α₂ hne₂, zero_add] at hk₂
  rw [hsh_other α₃ hne₃, zero_add] at hk₃; rw [hsh_other α₄ hne₄, zero_add] at hk₄
  have hl₁ := abs_gridCodingMap_sub_treeCenter_le hK hsnap α₁ (m + 1) i₀
  have hl₂ := abs_gridCodingMap_sub_treeCenter_le hK hsnap α₂ (m + 1) i₀
  have hl₃ := abs_gridCodingMap_sub_treeCenter_le hK hsnap α₃ (m + 1) i₀
  have hl₄ := abs_gridCodingMap_sub_treeCenter_le hK hsnap α₄ (m + 1) i₀
  rw [hk₁, hr_eq_η m] at hl₁; rw [hk₂, hr_eq_η m] at hl₂
  rw [hk₃, hr_eq_η m] at hl₃; rw [hk₄, hr_eq_η m] at hl₄
  have heq₀ : gridCodingMap snap α₂ i₀ - gridCodingMap snap α₁ i₀ =
      gridCodingMap snap α₄ i₀ - gridCodingMap snap α₃ i₀ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) hdiff
  let N : ℤ := k₁ + k₄ - k₂ - k₃
  have hN_mul : |((N : ℝ) + 1 / 2) * η m| ≤ (4 / 20 : ℝ) * η m := by
    have hlin : ((N : ℝ) + 1 / 2) * η m =
        -((gridCodingMap snap α₁ i₀ - ((1 / 2 : ℝ) * η m + (k₁ : ℝ) * η m)) +
          (gridCodingMap snap α₄ i₀ - (k₄ : ℝ) * η m) -
          (gridCodingMap snap α₂ i₀ - (k₂ : ℝ) * η m) -
          (gridCodingMap snap α₃ i₀ - (k₃ : ℝ) * η m)) := by
      dsimp [N]; push_cast; linarith [heq₀]
    rw [hlin, abs_neg]
    rw [abs_le] at hl₁ hl₂ hl₃ hl₄ ⊢
    exact ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (hη_pos m)] at hN_mul
  linarith [le_of_mul_le_mul_right hN_mul (hη_pos m), int_add_half_abs_ge_half N]

/-! ### Planar similarity algebra and Maga's similar-triangle avoidance theorem -/

private noncomputable def rot90 (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then -w 1 else w 0

private noncomputable def simT (α₀ β₀ : ℝ) (ε : Bool)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  α₀ • w + (if ε then β₀ else -β₀) • rot90 w

private noncomputable def simS (α₀ β₀ : ℝ) (ε : Bool)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - α₀) • w - (if ε then β₀ else -β₀) • rot90 w

private noncomputable def simTInv (α₀ β₀ : ℝ) (ε : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (α₀ ^ 2 + β₀ ^ 2)⁻¹ • (α₀ • z - (if ε then β₀ else -β₀) • rot90 z)

private noncomputable def simSInv (α₀ β₀ : ℝ) (ε : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 - α₀) ^ 2 + β₀ ^ 2)⁻¹ • ((1 - α₀) • z + (if ε then β₀ else -β₀) • rot90 z)

private lemma simT_simTInv {α₀ β₀ : ℝ} (hpos : 0 < α₀ ^ 2 + β₀ ^ 2) (ε : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) :
    simT α₀ β₀ ε (simTInv α₀ β₀ ε z) = z := by
  have hne : α₀ ^ 2 + β₀ ^ 2 ≠ 0 := hpos.ne'
  ext i; cases ε <;> fin_cases i <;> (simp [simT, simTInv, rot90]; field_simp [hne]; ring)

private lemma simS_simSInv {α₀ β₀ : ℝ} (hpos : 0 < (1 - α₀) ^ 2 + β₀ ^ 2) (ε : Bool)
    (z : EuclideanSpace ℝ (Fin 2)) :
    simS α₀ β₀ ε (simSInv α₀ β₀ ε z) = z := by
  have hne : (1 - α₀) ^ 2 + β₀ ^ 2 ≠ 0 := hpos.ne'
  ext i; cases ε <;> fin_cases i <;> (simp [simS, simSInv, rot90]; field_simp [hne]; ring)

private lemma simT_sub (α₀ β₀ : ℝ) (ε : Bool) (x y : EuclideanSpace ℝ (Fin 2)) :
    simT α₀ β₀ ε x - simT α₀ β₀ ε y = simT α₀ β₀ ε (x - y) := by
  ext i; cases ε <;> fin_cases i <;> (simp [simT, rot90]; ring)

private lemma simS_sub (α₀ β₀ : ℝ) (ε : Bool) (x y : EuclideanSpace ℝ (Fin 2)) :
    simS α₀ β₀ ε x - simS α₀ β₀ ε y = simS α₀ β₀ ε (x - y) := by
  ext i; cases ε <;> fin_cases i <;> (simp [simS, rot90]; ring)

private lemma simTInv_sub_self {α₀ β₀ : ℝ} (hpos : 0 < α₀ ^ 2 + β₀ ^ 2) (ε : Bool)
    (p t : EuclideanSpace ℝ (Fin 2)) :
    simTInv α₀ β₀ ε p - t = simTInv α₀ β₀ ε (p - simT α₀ β₀ ε t) := by
  have hne : α₀ ^ 2 + β₀ ^ 2 ≠ 0 := hpos.ne'
  ext i; cases ε <;> fin_cases i <;> (simp [simT, simTInv, rot90]; field_simp [hne]; ring)

private lemma simSInv_sub_self {α₀ β₀ : ℝ} (hpos : 0 < (1 - α₀) ^ 2 + β₀ ^ 2) (ε : Bool)
    (p t : EuclideanSpace ℝ (Fin 2)) :
    simSInv α₀ β₀ ε p - t = simSInv α₀ β₀ ε (p - simS α₀ β₀ ε t) := by
  have hne : (1 - α₀) ^ 2 + β₀ ^ 2 ≠ 0 := hpos.ne'
  ext i; cases ε <;> fin_cases i <;> (simp [simS, simSInv, rot90]; field_simp [hne]; ring)

private lemma abs_simT_le (α₀ β₀ : ℝ) (ε : Bool) {B : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ∀ i : Fin 2, |w i| ≤ B) (i : Fin 2) :
    |simT α₀ β₀ ε w i| ≤ (|α₀| + |β₀|) * B := by
  have hb_abs : |if ε then β₀ else -β₀| = |β₀| := by cases ε <;> simp
  have h0 := hw 0
  have h1 := hw 1
  fin_cases i
  · change |α₀ * w 0 + (if ε then β₀ else -β₀) * (-w 1)| ≤ _
    calc |α₀ * w 0 + (if ε then β₀ else -β₀) * (-w 1)|
        ≤ |α₀ * w 0| + |(if ε then β₀ else -β₀) * (-w 1)| := abs_add_le _ _
      _ = |α₀| * |w 0| + |β₀| * |w 1| := by rw [abs_mul, abs_mul, hb_abs, abs_neg]
      _ ≤ |α₀| * B + |β₀| * B := by gcongr
      _ = (|α₀| + |β₀|) * B := by ring
  · change |α₀ * w 1 + (if ε then β₀ else -β₀) * w 0| ≤ _
    calc |α₀ * w 1 + (if ε then β₀ else -β₀) * w 0|
        ≤ |α₀ * w 1| + |(if ε then β₀ else -β₀) * w 0| := abs_add_le _ _
      _ = |α₀| * |w 1| + |β₀| * |w 0| := by rw [abs_mul, abs_mul, hb_abs]
      _ ≤ |α₀| * B + |β₀| * B := by gcongr
      _ = (|α₀| + |β₀|) * B := by ring

private lemma abs_simS_le (α₀ β₀ : ℝ) (ε : Bool) {B : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ∀ i : Fin 2, |w i| ≤ B) (i : Fin 2) :
    |simS α₀ β₀ ε w i| ≤ (|1 - α₀| + |β₀|) * B := by
  have heq : simS α₀ β₀ ε w = simT (1 - α₀) (-β₀) ε w := by
    ext j; cases ε <;> fin_cases j <;> simp [simS, simT, rot90, sub_eq_add_neg]
  rw [heq]
  simpa using abs_simT_le (1 - α₀) (-β₀) ε hw i

private lemma abs_simTInv_le {α₀ β₀ : ℝ} (hpos : 0 < α₀ ^ 2 + β₀ ^ 2) (ε : Bool) {B : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i : Fin 2, |z i| ≤ B) (i : Fin 2) :
    |simTInv α₀ β₀ ε z i| ≤ ((|α₀| + |β₀|) / (α₀ ^ 2 + β₀ ^ 2)) * B := by
  have heq : simTInv α₀ β₀ ε z = (α₀ ^ 2 + β₀ ^ 2)⁻¹ • simT α₀ (-β₀) ε z := by
    ext j; cases ε <;> fin_cases j <;> simp [simTInv, simT, rot90, sub_eq_add_neg]
  rw [heq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have h1 := abs_simT_le α₀ (-β₀) ε hz i
  rw [abs_neg] at h1
  calc (α₀ ^ 2 + β₀ ^ 2)⁻¹ * |simT α₀ (-β₀) ε z i|
      ≤ (α₀ ^ 2 + β₀ ^ 2)⁻¹ * ((|α₀| + |β₀|) * B) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    _ = ((|α₀| + |β₀|) / (α₀ ^ 2 + β₀ ^ 2)) * B := by ring

private lemma abs_simSInv_le {α₀ β₀ : ℝ} (hpos : 0 < (1 - α₀) ^ 2 + β₀ ^ 2) (ε : Bool) {B : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i : Fin 2, |z i| ≤ B) (i : Fin 2) :
    |simSInv α₀ β₀ ε z i| ≤ ((|1 - α₀| + |β₀|) / ((1 - α₀) ^ 2 + β₀ ^ 2)) * B := by
  have heq : simSInv α₀ β₀ ε z = ((1 - α₀) ^ 2 + β₀ ^ 2)⁻¹ • simT (1 - α₀) β₀ ε z := by
    ext j; cases ε <;> fin_cases j <;> simp [simSInv, simT, rot90]
  rw [heq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have h1 := abs_simT_le (1 - α₀) β₀ ε hz i
  calc ((1 - α₀) ^ 2 + β₀ ^ 2)⁻¹ * |simT (1 - α₀) β₀ ε z i|
      ≤ ((1 - α₀) ^ 2 + β₀ ^ 2)⁻¹ * ((|1 - α₀| + |β₀|) * B) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    _ = ((|1 - α₀| + |β₀|) / ((1 - α₀) ^ 2 + β₀ ^ 2)) * B := by ring

private lemma norm_sq_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma similar_triple_linear_decomposition
    {x₁ x₂ x₃ y₁ y₂ y₃ : EuclideanSpace ℝ (Fin 2)}
    (h_dist : Function.Injective ![x₁, x₂, x₃])
    (hsim : Similar ![y₁, y₂, y₃] ![x₁, x₂, x₃]) :
    let u := x₂ - x₁
    let v := x₃ - x₁
    let α₀ := (v 0 * u 0 + v 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)
    let β₀ := (-v 0 * u 1 + v 1 * u 0) / (u 0 ^ 2 + u 1 ^ 2)
    y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
      ∃ ε : Bool, y₃ = simS α₀ β₀ ε y₁ + simT α₀ β₀ ε y₂ := by
  intro u v α₀ β₀
  rw [similar_iff_exists_pos_dist_eq] at hsim
  rcases hsim with ⟨r, hr, hdist⟩
  have hx12 : x₁ ≠ x₂ := fun h ↦ absurd (@h_dist 0 1 h) (by decide)
  have hx13 : x₁ ≠ x₃ := fun h ↦ absurd (@h_dist 0 2 h) (by decide)
  have hx23 : x₂ ≠ x₃ := fun h ↦ absurd (@h_dist 1 2 h) (by decide)
  have hd01 := hdist 0 1
  have hd02 := hdist 0 2
  have hd12 := hdist 1 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hd01 hd02 hd12
  have hy12 : y₁ ≠ y₂ := fun h ↦
    (mul_pos hr (dist_pos.mpr hx12)).ne' (by rw [h, dist_self] at hd01; exact hd01.symm)
  have hy13 : y₁ ≠ y₃ := fun h ↦
    (mul_pos hr (dist_pos.mpr hx13)).ne' (by rw [h, dist_self] at hd02; exact hd02.symm)
  have hy23 : y₂ ≠ y₃ := fun h ↦
    (mul_pos hr (dist_pos.mpr hx23)).ne' (by rw [h, dist_self] at hd12; exact hd12.symm)
  have hu_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    rw [← norm_sq_fin_two]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx12.symm))
  have hv0 : v 0 = α₀ * u 0 - β₀ * u 1 := by dsimp [α₀, β₀]; field_simp [hu_pos.ne']; ring
  have hv1 : v 1 = α₀ * u 1 + β₀ * u 0 := by dsimp [α₀, β₀]; field_simp [hu_pos.ne']; ring
  set w := y₂ - y₁
  set z := y₃ - y₁
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
    have h : dist y₂ y₁ = r * dist x₂ x₁ := by rwa [dist_comm y₂ y₁, dist_comm x₂ x₁]
    rw [dist_eq_norm, dist_eq_norm] at h
    have hsq := congrArg (· ^ 2) h
    rwa [mul_pow, norm_sq_fin_two, norm_sq_fin_two] at hsq
  have hz_sq : z 0 ^ 2 + z 1 ^ 2 = (α₀ ^ 2 + β₀ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
    have h : dist y₃ y₁ = r * dist x₃ x₁ := by rwa [dist_comm y₃ y₁, dist_comm x₃ x₁]
    rw [dist_eq_norm, dist_eq_norm] at h
    have hsq := congrArg (· ^ 2) h
    rw [mul_pow, norm_sq_fin_two, norm_sq_fin_two] at hsq
    rw [hsq, hv0, hv1, hw_sq]; ring
  have hzw_sq : (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 =
      ((1 - α₀) ^ 2 + β₀ ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
    have hsub_y : y₃ - y₂ = z - w := by simp [z, w]
    have hsub_x : x₃ - x₂ = v - u := by simp [v, u]
    have h : ‖z - w‖ = r * ‖v - u‖ := by
      have h1 : dist y₃ y₂ = r * dist x₃ x₂ := by rwa [dist_comm y₃ y₂, dist_comm x₃ x₂]
      rwa [dist_eq_norm, dist_eq_norm, hsub_y, hsub_x] at h1
    have hsq := congrArg (· ^ 2) h
    rw [mul_pow, norm_sq_fin_two, norm_sq_fin_two] at hsq
    change (z - w) 0 ^ 2 + (z - w) 1 ^ 2 = _ at hsq
    simp only [PiLp.sub_apply] at hsq
    rw [hsq, hv0, hv1, hw_sq]; ring
  set W := w 0 ^ 2 + w 1 ^ 2
  have hW_pos : 0 < W := hw_sq ▸ by positivity
  have hdot : z 0 * w 0 + z 1 * w 1 = α₀ * W := by dsimp [W] at hz_sq hzw_sq ⊢; linarith
  have hcross_sq : (-z 0 * w 1 + z 1 * w 0) ^ 2 = (β₀ * W) ^ 2 := by
    have hlagrange : (z 0 * w 0 + z 1 * w 1) ^ 2 + (-z 0 * w 1 + z 1 * w 0) ^ 2 =
        (z 0 ^ 2 + z 1 ^ 2) * W := by dsimp [W]; ring
    rw [hdot, hz_sq] at hlagrange; linarith
  obtain ⟨ε, hcross⟩ : ∃ ε : Bool, -z 0 * w 1 + z 1 * w 0 = (if ε then β₀ else -β₀) * W := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq with hpos | hneg
    · exact ⟨true, by simpa using hpos⟩
    · exact ⟨false, by simpa using hneg⟩
  refine ⟨hy12, hy13, hy23, ε, ?_⟩
  set βε := if ε then β₀ else -β₀
  have hz0 : z 0 = α₀ * w 0 - βε * w 1 := by
    apply mul_right_cancel₀ hW_pos.ne'
    calc z 0 * W = (z 0 * w 0 + z 1 * w 1) * w 0 - (-z 0 * w 1 + z 1 * w 0) * w 1 := by
            dsimp [W]; ring
      _ = (α₀ * w 0 - βε * w 1) * W := by rw [hdot, hcross]; ring
  have hz1 : z 1 = α₀ * w 1 + βε * w 0 := by
    apply mul_right_cancel₀ hW_pos.ne'
    calc z 1 * W = (z 0 * w 0 + z 1 * w 1) * w 1 + (-z 0 * w 1 + z 1 * w 0) * w 0 := by
            dsimp [W]; ring
      _ = (α₀ * w 1 + βε * w 0) * W := by rw [hdot, hcross]; ring
  ext i
  fin_cases i
  · change y₃ 0 = ((1 - α₀) * y₁ 0 - βε * (-y₁ 1)) + (α₀ * y₂ 0 + βε * (-y₂ 1))
    have hz0' : y₃ 0 - y₁ 0 = α₀ * (y₂ 0 - y₁ 0) - βε * (y₂ 1 - y₁ 1) := hz0
    linarith
  · change y₃ 1 = ((1 - α₀) * y₁ 1 - βε * y₁ 0) + (α₀ * y₂ 1 + βε * y₂ 0)
    have hz1' : y₃ 1 - y₁ 1 = α₀ * (y₂ 1 - y₁ 1) + βε * (y₂ 0 - y₁ 0) := hz1
    linarith

private abbrev TriTask (K : ℕ) : Type :=
  Σ r : ℕ, GridWord 2 K r × GridWord 2 K r × Bool

/-- **Maga's planar similar-triangle avoidance theorem** (Maga, *Real Anal. Exchange* **36**
(2010/11), 79–90, p. 83; cf. Falconer, *Mathematika* **29** (1982), 109–115): for any three
pairwise distinct points $x_1, x_2, x_3 \in \mathbb{R}^2$, there exists a compact subset
$A \subset \mathbb{R}^2$ of full Hausdorff dimension $\dim_{\mathcal{H}}(A) = 2$ containing no
three points $y_1, y_2, y_3 \in A$ metrically similar to $(x_1, x_2, x_3)$. -/
theorem maga_exists_compact_full_dimH_avoiding_similar_triangle
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)} (h_dist : Function.Injective ![x₁, x₂, x₃]) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact A ∧ dimH A = 2 ∧ ¬ ContainsSimilarTriangle A x₁ x₂ x₃ := by
  classical
  have hx12 : x₁ ≠ x₂ := fun h ↦ absurd (@h_dist 0 1 h) (by decide)
  have hx13 : x₁ ≠ x₃ := fun h ↦ absurd (@h_dist 0 2 h) (by decide)
  have hx23 : x₂ ≠ x₃ := fun h ↦ absurd (@h_dist 1 2 h) (by decide)
  set u := x₂ - x₁
  set v := x₃ - x₁
  have hu_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    rw [← norm_sq_fin_two]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx12.symm))
  set α₀ : ℝ := (v 0 * u 0 + v 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)
  set β₀ : ℝ := (-v 0 * u 1 + v 1 * u 0) / (u 0 ^ 2 + u 1 ^ 2)
  have hv0 : v 0 = α₀ * u 0 - β₀ * u 1 := by dsimp [α₀, β₀]; field_simp [hu_pos.ne']; ring
  have hv1 : v 1 = α₀ * u 1 + β₀ * u 0 := by dsimp [α₀, β₀]; field_simp [hu_pos.ne']; ring
  have hlam_pos : 0 < α₀ ^ 2 + β₀ ^ 2 := by
    by_contra! hle
    have hα0 : α₀ = 0 := by nlinarith [sq_nonneg α₀, sq_nonneg β₀]
    have hβ0 : β₀ = 0 := by nlinarith [sq_nonneg α₀, sq_nonneg β₀]
    have hv_zero : v = 0 := by
      ext i; fin_cases i
      · change v 0 = 0; rw [hv0, hα0, hβ0]; ring
      · change v 1 = 0; rw [hv1, hα0, hβ0]; ring
    exact hx13 (sub_eq_zero.mp hv_zero).symm
  have hmu_pos : 0 < (1 - α₀) ^ 2 + β₀ ^ 2 := by
    by_contra! hle
    have hα1 : α₀ = 1 := by nlinarith [sq_nonneg (1 - α₀), sq_nonneg β₀]
    have hβ0 : β₀ = 0 := by nlinarith [sq_nonneg (1 - α₀), sq_nonneg β₀]
    have hvu : x₃ - x₁ = x₂ - x₁ := by
      ext i; fin_cases i
      · change v 0 = u 0; rw [hv0, hα1, hβ0]; ring
      · change v 1 = u 1; rw [hv1, hα1, hβ0]; ring
    exact hx23 (sub_left_inj.mp hvu).symm
  set M_fwd : ℝ := 1 + |α₀| + |1 - α₀| + |β₀|
  set M_inv : ℝ :=
    1 + (|α₀| + |β₀|) / (α₀ ^ 2 + β₀ ^ 2) + (|1 - α₀| + |β₀|) / ((1 - α₀) ^ 2 + β₀ ^ 2)
  have hMfwd_ge : 1 ≤ M_fwd := by
    dsimp [M_fwd]; linarith [abs_nonneg α₀, abs_nonneg (1 - α₀), abs_nonneg β₀]
  have hMinv_ge : 1 ≤ M_inv := by
    dsimp [M_inv]
    have h1 : 0 ≤ (|α₀| + |β₀|) / (α₀ ^ 2 + β₀ ^ 2) := by positivity
    have h2 : 0 ≤ (|1 - α₀| + |β₀|) / ((1 - α₀) ^ 2 + β₀ ^ 2) := by positivity
    linarith
  let K : ℕ := max 6 (Nat.ceil (15 * M_fwd * M_inv))
  have hK : 6 ≤ K := le_max_left _ _
  have hK_bound : 15 * M_fwd * M_inv ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 6 (Nat.ceil (15 * M_fwd * M_inv)))
  have _ : Nonempty (TriTask K) := ⟨⟨0, (fun j ↦ j.elim0, fun j ↦ j.elim0, true)⟩⟩
  have _ : Countable (TriTask K) := inferInstance
  obtain ⟨sched, hsched⟩ := exists_nat_schedule (τ := TriTask K) Sigma.fst
  let η : ℕ → ℝ := fun m ↦ (2 * scaleH K m) / (3 * M_inv)
  have hη_pos : ∀ m : ℕ, 0 < η m := fun m ↦
    div_pos (mul_pos two_pos (scaleH_pos hK m)) (by linarith)
  have hMfwd_scaleR_le : ∀ m : ℕ, M_fwd * scaleR K (m + 1) ≤ (1 / 10 : ℝ) * η m := fun m ↦ by
    rw [scaleR_succ_eq_scaleH_div]
    dsimp [η]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h3M : 0 < 3 * M_inv := by linarith
    have hh : 0 < scaleH K m := scaleH_pos hK m
    rw [mul_div_assoc', div_le_iff₀ hK0]
    have h1 : M_fwd * scaleH K m =
        ((1 / 10 : ℝ) * ((2 * scaleH K m) / (3 * M_inv))) * (15 * M_fwd * M_inv) := by
      field_simp [h3M.ne']; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hK_bound (by positivity)
  let roundVec : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun η₀ s z ↦ WithLp.toLp 2 fun i ↦ roundPoint η₀ s (z i)
  let snap : SnapFn 2 K := fun m w mid ↦
    if hrm : (sched m).1 ≤ m then
      let w₁ := (sched m).2.1
      let w₂ := (sched m).2.2.1
      let ε := (sched m).2.2.2
      if truncWord hrm w = w₁ then
        simSInv α₀ β₀ ε (roundVec (η m) 0 (simS α₀ β₀ ε mid))
      else if truncWord hrm w = w₂ then
        simTInv α₀ β₀ ε (roundVec (η m) 0 (simT α₀ β₀ ε mid))
      else
        roundVec (η m) ((1 / 2 : ℝ) * η m) mid
    else
      roundVec (η m) ((1 / 2 : ℝ) * η m) mid
  have hsnap : ValidSnap snap := fun m w mid i ↦ by
    have hMinv_half : M_inv * ((1 / 2 : ℝ) * η m) = (1 / 3 : ℝ) * scaleH K m := by
      dsimp [η]; field_simp [(by linarith : (3 * M_inv) ≠ 0)]
    have hhalf_le : (1 / 2 : ℝ) * η m ≤ (1 / 3 : ℝ) * scaleH K m := by
      nlinarith [hη_pos m, hMinv_half]
    have hη_nn : 0 ≤ (1 / 2 : ℝ) * η m := mul_nonneg (by norm_num) (hη_pos m).le
    dsimp only [snap]
    split_ifs with hrm hw1 hw2
    · set ε := (sched m).2.2.2
      rw [← PiLp.sub_apply, simSInv_sub_self hmu_pos]
      have hrv : ∀ j : Fin 2,
          |(roundVec (η m) 0 (simS α₀ β₀ ε mid) - simS α₀ β₀ ε mid) j| ≤
            (1 / 2 : ℝ) * η m := fun _ ↦ abs_roundPoint_sub_le (hη_pos m) 0 _
      calc |simSInv α₀ β₀ ε (roundVec (η m) 0 (simS α₀ β₀ ε mid) - simS α₀ β₀ ε mid) i|
          ≤ ((|1 - α₀| + |β₀|) / ((1 - α₀) ^ 2 + β₀ ^ 2)) * ((1 / 2 : ℝ) * η m) :=
            abs_simSInv_le hmu_pos ε hrv i
        _ ≤ M_inv * ((1 / 2 : ℝ) * η m) := by
            refine mul_le_mul_of_nonneg_right ?_ hη_nn
            dsimp [M_inv]
            linarith [show 0 ≤ (|α₀| + |β₀|) / (α₀ ^ 2 + β₀ ^ 2) by positivity]
        _ = (1 / 3 : ℝ) * scaleH K m := hMinv_half
    · set ε := (sched m).2.2.2
      rw [← PiLp.sub_apply, simTInv_sub_self hlam_pos]
      have hrv : ∀ j : Fin 2,
          |(roundVec (η m) 0 (simT α₀ β₀ ε mid) - simT α₀ β₀ ε mid) j| ≤
            (1 / 2 : ℝ) * η m := fun _ ↦ abs_roundPoint_sub_le (hη_pos m) 0 _
      calc |simTInv α₀ β₀ ε (roundVec (η m) 0 (simT α₀ β₀ ε mid) - simT α₀ β₀ ε mid) i|
          ≤ ((|α₀| + |β₀|) / (α₀ ^ 2 + β₀ ^ 2)) * ((1 / 2 : ℝ) * η m) :=
            abs_simTInv_le hlam_pos ε hrv i
        _ ≤ M_inv * ((1 / 2 : ℝ) * η m) := by
            refine mul_le_mul_of_nonneg_right ?_ hη_nn
            dsimp [M_inv]
            linarith [show 0 ≤ (|1 - α₀| + |β₀|) / ((1 - α₀) ^ 2 + β₀ ^ 2) by positivity]
        _ = (1 / 3 : ℝ) * scaleH K m := hMinv_half
    · exact (abs_roundPoint_sub_le (hη_pos m) _ (mid i)).trans hhalf_le
    · exact (abs_roundPoint_sub_le (hη_pos m) _ (mid i)).trans hhalf_le
  have hdim : dimH (gridLimitSet snap) = 2 := by
    simpa using dimH_gridLimitSet_eq (by norm_num : 1 ≤ 2) hK hsnap
  refine ⟨gridLimitSet snap, isCompact_gridLimitSet hK hsnap, hdim, ?_⟩
  rw [containsSimilarTriangle_iff]
  rintro ⟨_, ⟨α₁, rfl⟩, _, ⟨α₂, rfl⟩, _, ⟨α₃, rfl⟩, hsim⟩
  obtain ⟨hy12, hy13, hy23, ε, hlin⟩ := similar_triple_linear_decomposition h_dist hsim
  have hα12 : α₁ ≠ α₂ := fun h ↦ hy12 (congrArg (gridCodingMap snap) h)
  have hα13 : α₁ ≠ α₃ := fun h ↦ hy13 (congrArg (gridCodingMap snap) h)
  have hα23 : α₂ ≠ α₃ := fun h ↦ hy23 (congrArg (gridCodingMap snap) h)
  obtain ⟨r₁₂, hr₁₂⟩ := eventually_takeWord_ne_of_ne hα12
  obtain ⟨r₁₃, hr₁₃⟩ := eventually_takeWord_ne_of_ne hα13
  obtain ⟨r₂₃, hr₂₃⟩ := eventually_takeWord_ne_of_ne hα23
  let r : ℕ := max r₁₂ (max r₁₃ r₂₃)
  have hw12 : takeWord α₁ r ≠ takeWord α₂ r := hr₁₂ r (le_max_left _ _)
  have hw31 : takeWord α₃ r ≠ takeWord α₁ r :=
    (hr₁₃ r ((le_max_left _ _).trans (le_max_right _ _))).symm
  have hw32 : takeWord α₃ r ≠ takeWord α₂ r :=
    (hr₂₃ r ((le_max_right _ _).trans (le_max_right _ _))).symm
  obtain ⟨m, hrm, hsm⟩ := hsched ⟨r, (takeWord α₁ r, takeWord α₂ r, ε)⟩
  set p₁ := treeCenter snap (m + 1) (takeWord α₁ (m + 1))
  set p₂ := treeCenter snap (m + 1) (takeWord α₂ (m + 1))
  set p₃ := treeCenter snap (m + 1) (takeWord α₃ (m + 1))
  have hp₁ : ∃ k₁ : ℤ, simS α₀ β₀ ε p₁ 0 = (k₁ : ℝ) * η m := by
    dsimp [p₁]; rw [treeCenter_succ_takeWord]
    set mid₁ := subMid K m (treeCenter snap m (takeWord α₁ m)) (α₁ m)
    have hsn : snap m (takeWord α₁ m) mid₁ =
        simSInv α₀ β₀ ε (roundVec (η m) 0 (simS α₀ β₀ ε mid₁)) := by
      dsimp only [snap]
      generalize sched m = sm at hsm ⊢
      subst hsm
      have htw1 : truncWord hrm (takeWord α₁ m) = takeWord α₁ r := rfl
      rw [dite_eq_left hrm, ite_eq_left htw1]
    rw [hsn, simS_simSInv hmu_pos]
    exact ⟨roundIndex (η m) 0 (simS α₀ β₀ ε mid₁ 0), by simp [roundVec, roundPoint]⟩
  have hp₂ : ∃ k₂ : ℤ, simT α₀ β₀ ε p₂ 0 = (k₂ : ℝ) * η m := by
    dsimp [p₂]; rw [treeCenter_succ_takeWord]
    set mid₂ := subMid K m (treeCenter snap m (takeWord α₂ m)) (α₂ m)
    have hsn : snap m (takeWord α₂ m) mid₂ =
        simTInv α₀ β₀ ε (roundVec (η m) 0 (simT α₀ β₀ ε mid₂)) := by
      dsimp only [snap]
      generalize sched m = sm at hsm ⊢
      subst hsm
      have htw2_ne1 : truncWord hrm (takeWord α₂ m) ≠ takeWord α₁ r := hw12.symm
      have htw2_eq2 : truncWord hrm (takeWord α₂ m) = takeWord α₂ r := rfl
      rw [dite_eq_left hrm, ite_eq_right htw2_ne1, ite_eq_left htw2_eq2]
    rw [hsn, simT_simTInv hlam_pos]
    exact ⟨roundIndex (η m) 0 (simT α₀ β₀ ε mid₂ 0), by simp [roundVec, roundPoint]⟩
  have hp₃ : ∃ k₃ : ℤ, p₃ 0 = (1 / 2 : ℝ) * η m + (k₃ : ℝ) * η m := by
    dsimp [p₃]; rw [treeCenter_succ_takeWord]
    set mid₃ := subMid K m (treeCenter snap m (takeWord α₃ m)) (α₃ m)
    have hsn : snap m (takeWord α₃ m) mid₃ =
        roundVec (η m) ((1 / 2 : ℝ) * η m) mid₃ := by
      dsimp only [snap]
      generalize sched m = sm at hsm ⊢
      subst hsm
      have htw3_ne1 : truncWord hrm (takeWord α₃ m) ≠ takeWord α₁ r := hw31
      have htw3_ne2 : truncWord hrm (takeWord α₃ m) ≠ takeWord α₂ r := hw32
      rw [dite_eq_left hrm, ite_eq_right htw3_ne1, ite_eq_right htw3_ne2]
    rw [hsn]
    exact ⟨roundIndex (η m) ((1 / 2 : ℝ) * η m) (mid₃ 0), by simp [roundVec, roundPoint]⟩
  obtain ⟨k₁, hk₁⟩ := hp₁
  obtain ⟨k₂, hk₂⟩ := hp₂
  obtain ⟨k₃, hk₃⟩ := hp₃
  have herr₁ : |simS α₀ β₀ ε (gridCodingMap snap α₁) 0 - (k₁ : ℝ) * η m| ≤
      (1 / 10 : ℝ) * η m := by
    rw [← hk₁, ← PiLp.sub_apply, simS_sub]
    calc |simS α₀ β₀ ε (gridCodingMap snap α₁ - p₁) 0|
        ≤ (|1 - α₀| + |β₀|) * scaleR K (m + 1) :=
          abs_simS_le α₀ β₀ ε (abs_gridCodingMap_sub_treeCenter_le hK hsnap α₁ (m + 1)) 0
      _ ≤ M_fwd * scaleR K (m + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [M_fwd]; linarith [abs_nonneg α₀])
            (scaleR_pos hK (m + 1)).le
      _ ≤ (1 / 10 : ℝ) * η m := hMfwd_scaleR_le m
  have herr₂ : |simT α₀ β₀ ε (gridCodingMap snap α₂) 0 - (k₂ : ℝ) * η m| ≤
      (1 / 10 : ℝ) * η m := by
    rw [← hk₂, ← PiLp.sub_apply, simT_sub]
    calc |simT α₀ β₀ ε (gridCodingMap snap α₂ - p₂) 0|
        ≤ (|α₀| + |β₀|) * scaleR K (m + 1) :=
          abs_simT_le α₀ β₀ ε (abs_gridCodingMap_sub_treeCenter_le hK hsnap α₂ (m + 1)) 0
      _ ≤ M_fwd * scaleR K (m + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [M_fwd]; linarith [abs_nonneg (1 - α₀)])
            (scaleR_pos hK (m + 1)).le
      _ ≤ (1 / 10 : ℝ) * η m := hMfwd_scaleR_le m
  have herr₃ : |gridCodingMap snap α₃ 0 - ((1 / 2 : ℝ) * η m + (k₃ : ℝ) * η m)| ≤
      (1 / 10 : ℝ) * η m := by
    rw [← hk₃]
    calc |gridCodingMap snap α₃ 0 - p₃ 0|
        ≤ 1 * scaleR K (m + 1) := by
            simpa using abs_gridCodingMap_sub_treeCenter_le hK hsnap α₃ (m + 1) 0
      _ ≤ M_fwd * scaleR K (m + 1) :=
          mul_le_mul_of_nonneg_right hMfwd_ge (scaleR_pos hK (m + 1)).le
      _ ≤ (1 / 10 : ℝ) * η m := hMfwd_scaleR_le m
  have heq₀ : gridCodingMap snap α₃ 0 =
      simS α₀ β₀ ε (gridCodingMap snap α₁) 0 + simT α₀ β₀ ε (gridCodingMap snap α₂) 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hlin
  let N : ℤ := k₃ - k₁ - k₂
  have hN_mul : |((N : ℝ) + 1 / 2) * η m| ≤ (3 / 10 : ℝ) * η m := by
    have hdiff : ((N : ℝ) + 1 / 2) * η m =
        (simS α₀ β₀ ε (gridCodingMap snap α₁) 0 - (k₁ : ℝ) * η m) +
        (simT α₀ β₀ ε (gridCodingMap snap α₂) 0 - (k₂ : ℝ) * η m) -
        (gridCodingMap snap α₃ 0 - ((1 / 2 : ℝ) * η m + (k₃ : ℝ) * η m)) := by
      dsimp [N]; push_cast; linarith [heq₀]
    rw [hdiff]
    rw [abs_le] at herr₁ herr₂ herr₃ ⊢
    exact ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (hη_pos m)] at hN_mul
  linarith [le_of_mul_le_mul_right hN_mul (hη_pos m), int_add_half_abs_ge_half N]

/-! ### All-dimension, affine-triangle, and equilateral-triangle consequences -/

/-- For every dimension $d \in \mathbb{N}$ (combining the unconditional $d = 0$ base case with
Keleti–Maga for $d \ge 1$), there exists a compact subset $A \subset \mathbb{R}^d$ with
$\dim_{\mathcal{H}}(A) = d$ containing neither a parallelogram nor a non-degenerate
parallelogram. -/
theorem exists_compact_full_dimH_avoiding_parallelogram_all (d : ℕ) :
    ∃ A : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact A ∧ dimH A = (d : ℝ≥0∞) ∧
        ¬ ContainsParallelogram A ∧ ¬ ContainsNonDegenerateParallelogram A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨A, hcomp, hdim, hpar⟩ := exists_compact_full_dimH_avoiding_parallelogram_zero
    exact ⟨A, hcomp, hdim.trans Nat.cast_zero.symm, hpar, fun hnd ↦ hpar hnd.containsParallelogram⟩
  · obtain ⟨A, hcomp, hdim, hpar⟩ := maga_exists_compact_full_dimH_avoiding_parallelogram hd
    exact ⟨A, hcomp, hdim, hpar, fun hnd ↦ hpar hnd.containsParallelogram⟩

/-- For every non-degenerate affine triangle $T$ in $\mathbb{R}^2$, there exists a compact subset
$A \subset \mathbb{R}^2$ of full Hausdorff dimension $\dim_{\mathcal{H}}(A) = 2$ containing no
triple similar to $(T_0, T_1, T_2)$. -/
theorem exists_compact_full_dimH_avoiding_affineTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact A ∧ dimH A = 2 ∧
        ¬ ContainsSimilarTriangle A (T.points 0) (T.points 1) (T.points 2) := by
  have hinj : Function.Injective ![T.points 0, T.points 1, T.points 2] := by
    have heq : ![T.points 0, T.points 1, T.points 2] = T.points := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact T.independent.injective
  exact maga_exists_compact_full_dimH_avoiding_similar_triangle hinj

/-- Planar equilateral-triangle avoidance at full Hausdorff dimension: there exists a compact
subset $E \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(E) = 2$ containing no equilateral triangle
of any side length $t \in \mathbb{R}$. -/
theorem exists_compact_full_dimH_not_containsEquilateralTriangle :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact E ∧ dimH E = 2 ∧ ∀ t : ℝ, ¬ ContainsEquilateralTriangle E t := by
  obtain ⟨_, v₀, _, v₁, _, v₂, _, h01, h12, h02⟩ :=
    containsEquilateralTriangle_iff.mp
      (containsEquilateralTriangle_univ (d := 2) le_rfl one_pos)
  have hinj : Function.Injective ![v₀, v₁, v₂] := by
    intro i j hij
    by_contra hne
    have hd0 : dist (![v₀, v₁, v₂] i) (![v₀, v₁, v₂] j) = 0 := by rw [hij, dist_self]
    fin_cases i <;> fin_cases j <;>
      simp_all [dist_comm v₁ v₀, dist_comm v₂ v₁]
  obtain ⟨E, hcomp, hdim, hsim⟩ := maga_exists_compact_full_dimH_avoiding_similar_triangle hinj
  refine ⟨E, hcomp, hdim, fun t ht ↦ hsim ?_⟩
  exact (containsSimilarTriangle_of_dist_eq_one_iff h01 h12 h02).mpr ⟨t, ht⟩

end EuclideanGeometry
