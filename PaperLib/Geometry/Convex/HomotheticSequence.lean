module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Homothetic Sequence Covering Threshold, Dyadic Cube Covering, and Greedy Partitions

Convex-geometric and combinatorial covering machinery on `EuclideanSpace ℝ (Fin n)`:

1. **Homothetic sequence covering threshold $f_n(K)$**: `Convex.homotheticSeqCoveringSet n K`
   records all $c \ge 0$ such that every $(\lambda_i)$ in $[0, 1)$ with
   $\mathrm{ofReal}(c) < \sum'_i \mathrm{ofReal}(\lambda_i^n)$ in $\mathbb{R}_{\ge 0}^\infty$
   admits translates covering $K$ by $\bigcup_i (x_i + \lambda_i K)$ (using `ℝ≥0∞` avoids
   collapsing divergent real `tsum`s to `0`), and `Convex.homotheticSeqThreshold n K` is its
   infimum. We prove lower bounds ($\ge 1$ for $n \ge 1$, $0 < \mathrm{vol}(K) < \infty$),
   equivalence with $c > 0$, affine/translation/homothety invariance, reduction to summable series,
   and nontrivial witnesses ($0 \notin \cdot$ for unit ball and cube, $2^n \in \cdot$ for
   $[-1, 1]^n$ in every dimension $n \ge 1$, and exact $f_1([-1, 1]) = 1$).
2. **Minimal interior-disjoint grid-cube covering**: finite lattice-cube covers of bounded sets
   with pairwise disjoint interiors and additive real volume, plus radial inclusion in $(1 + 2r)K$
   when $K$ is convex and contains $[-1, 1]^n$.
3. **Dyadic cube subdivision and covering**: exact subdivision of $c + s[-1,1]^n$ into $2^n$
   half-radius subcubes, integer/real cardinality bounds, and `ENNReal`/summable real `tsum`
   volume corollaries.
4. **Greedy bin-packing / partition lemma**: extracting $m$ pairwise disjoint subfamilies of sum at
   least $T$ from a finite family of weights bounded above by $\delta \ge 0$ with total sum at
   least $m(T + \delta)$.

## Main declarations

- `Convex.homotheticSeqCoveringSet`, `Convex.homotheticSeqThreshold` and API (`_def`,
  `mem_homotheticSeqCoveringSet_iff`, `_bddBelow`, `_nonneg`, `_of_le`, `_le_of_mem`,
  `one_le_of_mem_homotheticSeqCoveringSet`, `homotheticSeqCoveringSet_eq_pos`,
  `homotheticSeqThreshold_eq_sInf_pos`, `one_le_homotheticSeqThreshold`,
  `homotheticSeqCoveringSet_image_affineEquiv`, `homotheticSeqThreshold_image_affineEquiv`,
  `homotheticSeqCoveringSet_vadd`, `homotheticSeqThreshold_vadd`,
  `homotheticSeqCoveringSet_smul`, `homotheticSeqThreshold_smul`,
  `mem_homotheticSeqCoveringSet_of_forall_summable`,
  `zero_notMem_homotheticSeqCoveringSet_closedBall`,
  `zero_notMem_homotheticSeqCoveringSet_unitCube`,
  `two_pow_mem_homotheticSeqCoveringSet_unitCube`, `homotheticSeqThreshold_unitCube_le`,
  `one_mem_homotheticSeqCoveringSet_unitCube_one`, `homotheticSeqThreshold_unitCube_one`).
- `Convex.exists_minimal_disjoint_interior_cube_cover`, `Convex.union_cube_cover_subset_smul`.
- `Convex.cube_eq_iUnion_dyadic_subcubes`, `Convex.exists_dyadic_cube_cover_of_nat_le`,
  `Convex.exists_dyadic_cube_cover_of_card_le`,
  `Convex.exists_dyadic_cube_cover_of_volume_lt_tsum_ennreal`,
  `Convex.exists_dyadic_cube_cover_of_volume_lt_tsum`.
- `Convex.exists_subset_sum_ge_and_le`, `Convex.exists_pairwiseDisjoint_finset_sum_ge_and_le`,
  `Convex.exists_pairwiseDisjoint_finset_sum_ge`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise ENNReal Function

namespace Convex

/-! ### Private unit-cube, series, and affine helpers -/

private abbrev Q (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, |z i| ≤ 1}

private lemma exists_range_lt_sum_of_lt_tsum {c : ℝ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hlt : ENNReal.ofReal c < ∑' i : ℕ, ENNReal.ofReal (f i)) :
    ∃ N : ℕ, c < ∑ i ∈ Finset.range N, f i := by
  rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hlt
  obtain ⟨N, hN⟩ := hlt
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i] at hN
  have hpos : 0 < ∑ i ∈ Finset.range N, f i := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hf i), ENNReal.ofReal_zero] at hN
    exact not_lt_zero hN
  exact ⟨N, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hN⟩

private lemma mem_vadd_smul_Q_iff {n : ℕ} {c y : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    y ∈ c +ᵥ (r • Q n) ↔ ∀ i, |y i - c i| ≤ r := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩ i
    rw [show (c +ᵥ r • z) i - c i = r * z i by simp [vadd_eq_add], abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hz i)
  · intro hy
    refine ⟨r • WithLp.toLp 2 (fun i ↦ (y i - c i) / r),
      ⟨WithLp.toLp 2 (fun i ↦ (y i - c i) / r), fun i ↦ by
        simp only [abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr (hy i), rfl⟩,
      by ext i; simp [vadd_eq_add, mul_div_cancel₀ _ hr.ne']⟩

private lemma vadd_smul_Q_eq_preimage {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    c +ᵥ (r • Q n) = WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (c i - r) (c i + r)) := by
  ext y; rw [mem_vadd_smul_Q_iff hr, Set.mem_preimage, Set.mem_univ_pi]
  exact forall_congr' fun _ ↦ by
    simp only [Set.mem_Icc, abs_sub_le_iff]
    exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩

private lemma interior_vadd_smul_Q {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    interior (c +ᵥ (r • Q n)) = {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i - c i| < r} := by
  let h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  have heq : c +ᵥ (r • Q n) = h ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (c i - r) (c i + r)) :=
    vadd_smul_Q_eq_preimage c hr
  rw [heq, ← h.preimage_interior, interior_pi_set Set.finite_univ]
  ext y
  have hy : ∀ i, h y i = y i := fun _ ↦ rfl
  simp only [Set.mem_preimage, Set.mem_univ_pi, interior_Icc, Set.mem_Ioo, Set.mem_ofPred_eq,
    abs_sub_lt_iff, hy]
  exact forall_congr' fun _ ↦
    ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩

private lemma volume_preimage_pi_box {n : ℕ} {r : ℝ} (hr : 0 < r) (s : Fin n → Set ℝ)
    (hm : ∀ i, MeasurableSet (s i)) (hvol : ∀ i, volume (s i) = ENNReal.ofReal (2 * r)) :
    volume (WithLp.ofLp ⁻¹' (Set.univ.pi s) : Set (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((2 * r) ^ n) := by
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi hm).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [hvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma volume_vadd_smul_Q {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (c +ᵥ (r • Q n)) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [vadd_smul_Q_eq_preimage c hr]
  exact volume_preimage_pi_box hr _ (fun _ ↦ measurableSet_Icc) fun _ ↦ by
    rw [Real.volume_Icc]; congr 1; ring

private lemma volume_smul_Q {n : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (r • Q n) = ENNReal.ofReal ((2 * r) ^ n) := by
  simpa using volume_vadd_smul_Q (0 : EuclideanSpace ℝ (Fin n)) hr

private lemma volume_biUnion_cube_eq {n : ℕ} {r : ℝ} (hr : 0 < r)
    (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (interior (x +ᵥ (r • Q n))) (interior (y +ᵥ (r • Q n)))) :
    volume (⋃ x ∈ X, (x +ᵥ (r • Q n))) = (X.card : ℝ≥0∞) * volume (r • Q n) := by
  have hint_vol (c : EuclideanSpace ℝ (Fin n)) :
      volume (interior (c +ᵥ (r • Q n))) = volume (r • Q n) := by
    have heq : interior (c +ᵥ (r • Q n)) =
        WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (c i - r) (c i + r)) := by
      rw [interior_vadd_smul_Q c hr]; ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, abs_sub_lt_iff]
      exact forall_congr' fun _ ↦
        ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq, volume_smul_Q hr]
    exact volume_preimage_pi_box hr _ (fun _ ↦ measurableSet_Ioo) fun _ ↦ by
      rw [Real.volume_Ioo]; congr 1; ring
  refine le_antisymm ?_ ?_
  · refine (measure_biUnion_finset_le X _).trans_eq ?_
    have hsum : ∑ x ∈ X, volume (x +ᵥ (r • Q n)) = ∑ _x ∈ X, volume (r • Q n) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [volume_vadd_smul_Q x hr, volume_smul_Q hr]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
  · have hpd : (X : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
        (fun x ↦ interior (x +ᵥ (r • Q n))) := fun x hx y hy hxy ↦ hdisj x hx y hy hxy
    calc
      (X.card : ℝ≥0∞) * volume (r • Q n) = ∑ x ∈ X, volume (interior (x +ᵥ (r • Q n))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun x _ ↦ (hint_vol x).symm
      _ = volume (⋃ x ∈ X, interior (x +ᵥ (r • Q n))) :=
        (measure_biUnion_finset hpd fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (⋃ x ∈ X, (x +ᵥ (r • Q n))) :=
        measure_mono (Set.iUnion₂_mono fun _ _ ↦ interior_subset)

private lemma affineEquiv_image_vadd_smul {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    e '' (x +ᵥ (r • K)) = (e.linear x + (1 - r) • e 0) +ᵥ (r • (e '' K)) := by
  have hmap (v : EuclideanSpace ℝ (Fin n)) : e v = e.linear v + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) v
  have hpt (z : EuclideanSpace ℝ (Fin n)) :
      e (x +ᵥ (r • z)) = (e.linear x + (1 - r) • e 0) +ᵥ (r • e z) := by
    rw [vadd_eq_add, vadd_eq_add, hmap (x + r • z), hmap z, map_add, map_smul, smul_add, sub_smul,
      one_smul]; abel
  ext y; constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨r • e z, ⟨e z, ⟨z, hz, rfl⟩, rfl⟩, (hpt z).symm⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨x +ᵥ (r • z), ⟨r • z, ⟨z, hz, rfl⟩, rfl⟩, hpt z⟩

/-! ### Section 1: Homothetic sequence covering threshold -/

/-- The set of nonnegative thresholds `c : ℝ` such that every sequence `lam : ℕ → [0, 1)` with
`ENNReal.ofReal c < ∑' i, ENNReal.ofReal ((lam i) ^ n)` admits translates covering `K` by
`⋃ i, (x i +ᵥ (lam i • K))`. Using `ℝ≥0∞` prevents Mathlib's totalized real `tsum` from collapsing
divergent series to `0`. -/
def homotheticSeqCoveringSet (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ ∀ lam : ℕ → ℝ, (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) →
    ENNReal.ofReal c < ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) →
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i : ℕ, (x i +ᵥ (lam i • K))}

/-- The homothetic sequence covering threshold $f_n(K)$ of $K \subseteq \mathbb{R}^n$, defined as
the infimum of `Convex.homotheticSeqCoveringSet n K`. -/
noncomputable def homotheticSeqThreshold (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (homotheticSeqCoveringSet n K)

lemma homotheticSeqCoveringSet_def (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqCoveringSet n K =
      {c : ℝ | 0 ≤ c ∧ ∀ lam : ℕ → ℝ, (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) →
        ENNReal.ofReal c < ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i : ℕ, (x i +ᵥ (lam i • K))} := rfl

@[simp, grind =]
lemma mem_homotheticSeqCoveringSet_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ} :
    c ∈ homotheticSeqCoveringSet n K ↔
      0 ≤ c ∧ ∀ lam : ℕ → ℝ, (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) →
        ENNReal.ofReal c < ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i : ℕ, (x i +ᵥ (lam i • K)) := Iff.rfl

lemma homotheticSeqThreshold_def (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqThreshold n K = sInf (homotheticSeqCoveringSet n K) := rfl

lemma homotheticSeqCoveringSet_bddBelow (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    BddBelow (homotheticSeqCoveringSet n K) := ⟨0, fun _ hc ↦ hc.1⟩

lemma homotheticSeqThreshold_nonneg (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ homotheticSeqThreshold n K := Real.sInf_nonneg fun _ hc ↦ hc.1

lemma mem_homotheticSeqCoveringSet_of_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {c c' : ℝ}
    (hc : c ∈ homotheticSeqCoveringSet n K) (hle : c ≤ c') : c' ∈ homotheticSeqCoveringSet n K :=
  ⟨hc.1.trans hle, fun lam hlam hlt ↦ hc.2 lam hlam ((ENNReal.ofReal_le_ofReal hle).trans_lt hlt)⟩

lemma homotheticSeqThreshold_le_of_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hc : c ∈ homotheticSeqCoveringSet n K) : homotheticSeqThreshold n K ≤ c :=
  csInf_le (homotheticSeqCoveringSet_bddBelow n K) hc

/-- Every member of `homotheticSeqCoveringSet n K` is at least `1` when `n ≠ 0` and `K` has
positive finite Lebesgue measure. -/
theorem one_le_of_mem_homotheticSeqCoveringSet {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hpos : 0 < volume K) (hfin : volume K ≠ ⊤)
    {c : ℝ} (hc : c ∈ homotheticSeqCoveringSet n K) : 1 ≤ c := by
  by_contra hlt; push Not at hlt
  have h0 : 0 ≤ c := hc.1
  let t : ℝ := (c + 1) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < 1 := by dsimp [t]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let r : ℝ := t ^ ((n : ℝ)⁻¹)
  have hr_pow : r ^ n = t := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  let lam : ℕ → ℝ := fun i ↦ if i = 0 then r else 0
  have hlam : ∀ i, lam i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    dsimp [lam]; split_ifs
    · exact ⟨Real.rpow_nonneg ht_pos.le _, Real.rpow_lt_one ht_pos.le ht_lt (inv_pos.mpr hn_pos)⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have htsum : ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) = ENNReal.ofReal t := by
    rw [tsum_eq_single 0]
    · simp [lam, hr_pow]
    · intro i hi; simp [lam, hi, zero_pow (NeZero.ne n)]
  obtain ⟨x, hcov⟩ := hc.2 lam hlam (by
    rw [htsum]; exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by dsimp [t]; linarith))
  have hvol_le : volume K ≤ ENNReal.ofReal t * volume K :=
    (measure_mono hcov).trans <| (measure_iUnion_le _).trans_eq <| by
      calc
        ∑' i : ℕ, volume (x i +ᵥ (lam i • K))
            = ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) * volume K := tsum_congr fun i ↦ by
          rw [show x i +ᵥ (lam i • K) = (x i + ·) '' (lam i • K) from rfl, Set.image_add_left,
            measure_preimage_add, Measure.addHaar_smul_of_nonneg volume (hlam i).1,
            finrank_euclideanSpace_fin]
        _ = ENNReal.ofReal t * volume K := by
          rw [tsum_eq_single 0]
          · simp [lam, hr_pow]
          · intro i hi; simp [lam, hi, zero_pow (NeZero.ne n)]
  have ht_enn : ENNReal.ofReal t < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht_lt
  have hstrict := (ENNReal.mul_lt_mul_iff_right hpos.ne' hfin).mpr ht_enn
  rw [mul_comm, mul_one] at hstrict; exact hstrict.not_ge hvol_le

/-- When `n ≠ 0` and `K` has positive finite Lebesgue measure, `homotheticSeqCoveringSet n K`
agrees with the strict-positivity formulation requiring `0 < c`. -/
theorem homotheticSeqCoveringSet_eq_pos {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hpos : 0 < volume K) (hfin : volume K ≠ ⊤) :
    homotheticSeqCoveringSet n K =
      {c : ℝ | 0 < c ∧ ∀ lam : ℕ → ℝ, (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) →
        ENNReal.ofReal c < ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i : ℕ, (x i +ᵥ (lam i • K))} := by
  ext c; exact ⟨fun hc ↦ ⟨lt_of_lt_of_le zero_lt_one
    (one_le_of_mem_homotheticSeqCoveringSet hpos hfin hc), hc.2⟩, fun hc ↦ ⟨hc.1.le, hc.2⟩⟩

/-- When `n ≠ 0` and `K` has positive finite Lebesgue measure, `homotheticSeqThreshold n K` equals
the infimum over strictly positive `c`. -/
theorem homotheticSeqThreshold_eq_sInf_pos {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hpos : 0 < volume K) (hfin : volume K ≠ ⊤) :
    homotheticSeqThreshold n K =
      sInf {c : ℝ | 0 < c ∧ ∀ lam : ℕ → ℝ, (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) →
        ENNReal.ofReal c < ∑' i : ℕ, ENNReal.ofReal ((lam i) ^ n) →
        ∃ x : ℕ → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i : ℕ, (x i +ᵥ (lam i • K))} :=
  congrArg sInf (homotheticSeqCoveringSet_eq_pos hpos hfin)

/-- Lower bound `1 ≤ homotheticSeqThreshold n K` for `n ≠ 0` when `K` has positive finite Lebesgue
measure and `homotheticSeqCoveringSet n K` is nonempty (guarding against `sInf ∅ = 0`). -/
theorem one_le_homotheticSeqThreshold {n : ℕ} [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hpos : 0 < volume K) (hfin : volume K ≠ ⊤)
    (hne : (homotheticSeqCoveringSet n K).Nonempty) : 1 ≤ homotheticSeqThreshold n K :=
  le_csInf hne fun _ hc ↦ one_le_of_mem_homotheticSeqCoveringSet hpos hfin hc

/-- `homotheticSeqCoveringSet` is invariant under invertible affine transformations. -/
theorem homotheticSeqCoveringSet_image_affineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqCoveringSet n (e '' K) = homotheticSeqCoveringSet n K := by
  have hsub (f : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
      (S : Set (EuclideanSpace ℝ (Fin n))) :
      homotheticSeqCoveringSet n S ⊆ homotheticSeqCoveringSet n (f '' S) := by
    intro c hc; refine ⟨hc.1, fun lam hlam hlt ↦ ?_⟩
    obtain ⟨x, hcov⟩ := hc.2 lam hlam hlt
    refine ⟨fun i ↦ f.linear (x i) + (1 - lam i) • f 0, (Set.image_mono hcov).trans_eq ?_⟩
    rw [Set.image_iUnion]
    exact Set.iUnion_congr fun i ↦ affineEquiv_image_vadd_smul f (x i) (lam i) S
  exact Set.Subset.antisymm
    (by simpa [Set.image_image] using hsub e.symm (e '' K)) (hsub e K)

/-- `homotheticSeqThreshold` is invariant under invertible affine transformations. -/
theorem homotheticSeqThreshold_image_affineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqThreshold n (e '' K) = homotheticSeqThreshold n K :=
  congrArg sInf (homotheticSeqCoveringSet_image_affineEquiv e K)

lemma homotheticSeqCoveringSet_vadd {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqCoveringSet n (v +ᵥ K) = homotheticSeqCoveringSet n K :=
  homotheticSeqCoveringSet_image_affineEquiv
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) v) K

lemma homotheticSeqThreshold_vadd {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqThreshold n (v +ᵥ K) = homotheticSeqThreshold n K :=
  congrArg sInf (homotheticSeqCoveringSet_vadd v K)

lemma homotheticSeqCoveringSet_smul {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqCoveringSet n (a • K) = homotheticSeqCoveringSet n K := by
  let e := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) a ha).toAffineEquiv
  have him : e '' K = a • K := by ext y; simp [e, Set.mem_smul_set]
  rw [← him]; exact homotheticSeqCoveringSet_image_affineEquiv e K

lemma homotheticSeqThreshold_smul {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    homotheticSeqThreshold n (a • K) = homotheticSeqThreshold n K :=
  congrArg sInf (homotheticSeqCoveringSet_smul ha K)

/-- Finite-prefix reduction: for `1 ≤ n`, nonempty `K`, and `0 ≤ c`, membership
`c ∈ homotheticSeqCoveringSet n K` reduces to checking summable sequences `lam : ℕ → [0, 1)`
with `c < ∑' i, (lam i) ^ n`. -/
theorem mem_homotheticSeqCoveringSet_of_forall_summable {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (hsum : ∀ lam : ℕ → ℝ, (∀ i, lam i ∈ Set.Ico (0 : ℝ) 1) →
      Summable (fun i : ℕ ↦ (lam i) ^ n) → c < ∑' i : ℕ, (lam i) ^ n →
      ∃ x : ℕ → EuclideanSpace ℝ (Fin n), K ⊆ ⋃ i : ℕ, (x i +ᵥ (lam i • K))) :
    c ∈ homotheticSeqCoveringSet n K := by
  refine ⟨hc, fun lam hlam hlt ↦ ?_⟩
  obtain ⟨N, hc_lt⟩ := exists_range_lt_sum_of_lt_tsum (fun i ↦ pow_nonneg (hlam i).1 n) hlt
  let s : Finset ℕ := Finset.range N
  let lam' : ℕ → ℝ := fun i ↦ if i ∈ s then lam i else 0
  have hlam' : ∀ i, lam' i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    dsimp [lam']; split_ifs; exacts [hlam i, ⟨le_rfl, zero_lt_one⟩]
  have hzero : ∀ i ∉ s, (lam' i) ^ n = 0 := fun i hi ↦ by
    simp [lam', hi, zero_pow (by omega : n ≠ 0)]
  have htsum_eq : ∑' i : ℕ, (lam' i) ^ n = ∑ i ∈ s, (lam i) ^ n :=
    (tsum_eq_sum hzero).trans (Finset.sum_congr rfl fun i hi ↦ by simp [lam', hi])
  obtain ⟨x, hcov⟩ := hsum lam' hlam' (summable_of_ne_finset_zero hzero) (htsum_eq ▸ hc_lt)
  obtain ⟨z₀, hz₀⟩ := hK
  refine ⟨fun i ↦ if i ∈ s then x i else x i - lam i • z₀, hcov.trans (Set.iUnion_mono fun i ↦ ?_)⟩
  by_cases hi : i ∈ s
  · simp [lam', hi]
  · simp only [lam', hi, ↓reduceIte]; rintro y ⟨_, ⟨_, _, rfl⟩, rfl⟩
    simp only [zero_smul, vadd_eq_add, add_zero]
    exact ⟨lam i • z₀, ⟨z₀, hz₀, rfl⟩, by simp [vadd_eq_add]⟩

/-- Nontrivial negative witness: `0 ∉ homotheticSeqCoveringSet n (closedBall 0 1)` for `n ≠ 0`. -/
theorem zero_notMem_homotheticSeqCoveringSet_closedBall {n : ℕ} [NeZero n] :
    0 ∉ homotheticSeqCoveringSet n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  fun hmem ↦ by
    linarith [one_le_of_mem_homotheticSeqCoveringSet
      (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one)
      measure_closedBall_lt_top.ne hmem]

/-- Nontrivial negative witness: `0 ∉ homotheticSeqCoveringSet n [-1, 1]ⁿ` for `n ≠ 0`. -/
theorem zero_notMem_homotheticSeqCoveringSet_unitCube {n : ℕ} [NeZero n] :
    0 ∉ homotheticSeqCoveringSet n {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} := fun hmem ↦ by
  have hvol : volume (Q n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    simpa [one_smul] using volume_smul_Q (n := n) (r := 1) zero_lt_one
  linarith [one_le_of_mem_homotheticSeqCoveringSet (by rw [hvol, ENNReal.ofReal_pos]; positivity)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) hmem]

/-! ### Section 2: Minimal interior-disjoint grid-cube covering -/

/-- Every bounded set `K ⊆ ℝⁿ` admits a finite covering by axis-aligned cubes `x + r [-1, 1]ⁿ`
with every cube meeting `K`, pairwise disjoint interiors, and additive real volume. -/
theorem exists_minimal_disjoint_interior_cube_cover {n : ℕ} {r : ℝ} (hr : 0 < r)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Bornology.IsBounded K) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin n)),
      (K ⊆ ⋃ x ∈ X, (x +ᵥ (r • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1}))) ∧
      (∀ x ∈ X, ((x +ᵥ (r • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1})) ∩ K).Nonempty) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        Disjoint (interior (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})))
          (interior (y +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})))) ∧
      volume.real (⋃ x ∈ X, (x +ᵥ (r • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1}))) =
        (X.card : ℝ) * volume.real (r • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1}) := by
  classical
  let grid : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 (fun i ↦ (2 * r) * (k i : ℝ))
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  let R' : ℝ := max R 0
  let M : ℤ := ⌈(R' + r) / (2 * r)⌉
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M) M
  let S : Finset (Fin n → ℤ) := box.filter fun k ↦ ((grid k +ᵥ (r • Q n)) ∩ K).Nonempty
  let X : Finset (EuclideanSpace ℝ (Fin n)) := S.image grid
  have h2r : (0 : ℝ) < 2 * r := by positivity
  have hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (interior (x +ᵥ (r • Q n))) (interior (y +ᵥ (r • Q n))) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨k₁, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨k₂, _, rfl⟩
    have hex : ∃ i : Fin n, k₁ i ≠ k₂ i := by
      by_contra hall; push Not at hall; exact hxy (congrArg grid (funext hall))
    obtain ⟨i, hi⟩ := hex
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [interior_vadd_smul_Q _ hr] at hz₁ hz₂
    have hdiff_int : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    have htri : |(grid k₁) i - (grid k₂) i| < 2 * r := by
      calc |(grid k₁) i - (grid k₂) i| = |(z i - (grid k₂) i) - (z i - (grid k₁) i)| := by ring_nf
        _ ≤ |z i - (grid k₂) i| + |z i - (grid k₁) i| := abs_sub _ _
        _ < r + r := add_lt_add (hz₂ i) (hz₁ i)
        _ = 2 * r := by ring
    rw [show |(grid k₁) i - (grid k₂) i| = (2 * r) * |(k₁ i : ℝ) - (k₂ i : ℝ)| by
      simp only [grid, ← mul_sub, abs_mul, abs_of_pos h2r]] at htri
    nlinarith
  refine ⟨X, fun y hy ↦ ?_, fun x hx ↦ ?_, hdisj, ?_⟩
  · let k : Fin n → ℤ := fun i ↦ round (y i / (2 * r))
    have hy_mem : y ∈ grid k +ᵥ (r • Q n) := (mem_vadd_smul_Q_iff hr).mpr fun i ↦ by
      rw [show y i - (grid k) i = (2 * r) * (y i / (2 * r) - (k i : ℝ)) by
          simp only [grid, k]; field_simp [h2r.ne'], abs_mul, abs_of_pos h2r]
      nlinarith [abs_sub_round (y i / (2 * r))]
    have hk_box : k ∈ box := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| by
      have hyi : |y i| ≤ R' :=
        (PiLp.norm_apply_le y i).trans
          ((mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left _ 0))
      have hdiff : |y i - (grid k) i| ≤ r := (mem_vadd_smul_Q_iff hr).mp hy_mem i
      have htri := abs_sub_le ((grid k) i) (y i) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      have hki : (2 * r) * |(k i : ℝ)| ≤ R' + r := by
        have h2 : |(grid k) i| = (2 * r) * |(k i : ℝ)| := by simp [grid, abs_mul, abs_of_pos h2r]
        linarith
      have hleM : ((|k i| : ℤ) : ℝ) ≤ (M : ℝ) := by
        simpa using ((le_div_iff₀' h2r).mpr hki).trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast hleM)
    have hk_S : k ∈ S := Finset.mem_filter.mpr ⟨hk_box, y, hy_mem, hy⟩
    exact Set.mem_biUnion (Finset.mem_image_of_mem grid hk_S) hy_mem
  · rcases Finset.mem_image.mp hx with ⟨_, hkS, rfl⟩; exact (Finset.mem_filter.mp hkS).2
  · rw [measureReal_def, volume_biUnion_cube_eq hr X hdisj, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, measureReal_def]

/-- If `K` is convex and contains `[-1, 1]ⁿ`, then any finite union of cubes `x + r [-1, 1]ⁿ`
(`0 ≤ r`) each intersecting `K` is contained in `(1 + 2 * r) • K`. -/
theorem union_cube_cover_subset_smul {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K)
    (hQ : {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1} ⊆ K)
    (X : Finset (EuclideanSpace ℝ (Fin n)))
    (hmeet : ∀ x ∈ X,
      ((x +ᵥ (r • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1})) ∩ K).Nonempty) :
    ⋃ x ∈ X, (x +ᵥ (r • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1})) ⊆ (1 + 2 * r) • K := by
  refine Set.iUnion₂_subset fun x hx ↦ ?_
  obtain ⟨z, ⟨_, ⟨v, hv, rfl⟩, hzv⟩, hzK⟩ := hmeet x hx
  rintro y ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  let w : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (u - v)
  have hwQ : w ∈ Q n := fun i ↦ by
    rw [show w i = (u i - v i) / 2 by simp [w, div_eq_inv_mul],
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (u i) (v i), hu i, hv i]
  have hden : 0 < 1 + 2 * r := by linarith
  have hcomb : (1 / (1 + 2 * r)) • z + ((2 * r) / (1 + 2 * r)) • w ∈ K :=
    hK_conv hzK (hQ hwQ) (by positivity) (by positivity) (by field_simp [hden.ne'])
  refine ⟨_, hcomb, ?_⟩
  ext i
  have hzi : z i = x i + r * v i := by
    simpa [vadd_eq_add] using (congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) hzv).symm
  have hwi : w i = (u i - v i) / 2 := by simp [w, div_eq_inv_mul]
  simp only [PiLp.smul_apply, PiLp.add_apply, vadd_eq_add, smul_eq_mul, hzi, hwi]
  field_simp [hden.ne']; ring

/-! ### Section 3: Dyadic cube subdivision and covering -/

/-- Exact dyadic subdivision: for any `s : ℝ`, every cube `c + s [-1, 1]ⁿ` is the union of `2^n`
half-radius subcubes indexed by `σ : Fin n → Bool`. -/
theorem cube_eq_iUnion_dyadic_subcubes {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    c +ᵥ (s • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1}) =
      ⋃ σ : Fin n → Bool,
        ((c + (s / 2) • WithLp.toLp 2 (fun i ↦ if σ i then (1 : ℝ) else -1)) +ᵥ
          ((s / 2) • {y : EuclideanSpace ℝ (Fin n) | ∀ i, |y i| ≤ 1})) := by
  ext y; constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    let σ : Fin n → Bool := fun i ↦ decide (0 ≤ w i)
    let sign : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if σ i then (1 : ℝ) else -1)
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ 2 * w i - sign i)
    refine Set.mem_iUnion.mpr ⟨σ, (s / 2) • z, ⟨z, fun i ↦ ?_, rfl⟩, ?_⟩
    · change |2 * w i - (if σ i then (1 : ℝ) else -1)| ≤ 1; rw [abs_le]
      by_cases h0 : 0 ≤ w i
      · simp only [σ, h0, decide_true, ↓reduceIte]
        exact ⟨by linarith, by linarith [(abs_le.mp (hw i)).2]⟩
      · simp only [σ, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by linarith [(abs_le.mp (hw i)).1], by linarith⟩
    · ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z, sign]; ring
  · intro hy; rcases Set.mem_iUnion.mp hy with ⟨σ, _, ⟨z, hz, rfl⟩, rfl⟩
    let sign : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if σ i then (1 : ℝ) else -1)
    let w : EuclideanSpace ℝ (Fin n) := (2 : ℝ)⁻¹ • (sign + z)
    refine ⟨s • w, ⟨w, fun i ↦ ?_, rfl⟩, ?_⟩
    · have hsign : |sign i| = 1 := by dsimp [sign]; split_ifs <;> norm_num
      have hwi : w i = (sign i + z i) / 2 := by
        simp only [w, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [hwi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (sign i) (z i), hz i]
    · ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, sign]; ring

private lemma exists_dyadic_cube_cover_fin {n : ℕ} :
    ∀ (K : ℕ) (r : ℝ) (m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin n)) (F : ℕ → ℕ),
      m * (2 ^ n) ^ K ≤ ∑ k ∈ Finset.range K, F k * (2 ^ n) ^ (K - k) →
      ∃ y : (k : Fin K) → Fin (F k) → EuclideanSpace ℝ (Fin n),
        ⋃ i : Fin m, (c i +ᵥ (r • Q n)) ⊆
          ⋃ (k : Fin K) (ℓ : Fin (F k)), (y k ℓ +ᵥ (((2 : ℝ)⁻¹ ^ (k : ℕ) * r) • Q n))
  | 0, _, m, _, _, hcard => by
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, nonpos_iff_eq_zero] at hcard
    subst hcard; exact ⟨fun k ↦ k.elim0, by simp⟩
  | K + 1, r, m, c, F, hcard => by
    by_cases hm : m ≤ F 0
    · refine ⟨fun k ℓ ↦
        if _ : (k : ℕ) = 0 then if hℓ : (ℓ : ℕ) < m then c ⟨ℓ, hℓ⟩ else 0 else 0,
        Set.iUnion_subset fun i ↦ Set.subset_iUnion_of_subset ⟨0, Nat.zero_lt_succ K⟩
          (Set.subset_iUnion_of_subset ⟨i, lt_of_lt_of_le i.isLt hm⟩ (by simp [i.isLt]))⟩
    · push Not at hm
      rw [Finset.sum_range_succ'] at hcard
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm] at hcard
      let m' : ℕ := m - F 0
      have hcard' : (m' * 2 ^ n) * (2 ^ n) ^ K ≤
          ∑ k ∈ Finset.range K, F (k + 1) * (2 ^ n) ^ (K - k) := by
        rw [show (m' * 2 ^ n) * (2 ^ n) ^ K = m' * (2 ^ n) ^ (K + 1) by rw [pow_succ', mul_assoc],
          Nat.sub_mul]; omega
      let eB : (Fin n → Bool) ≃ Fin (2 ^ n) :=
        (Fintype.equivFin (Fin n → Bool)).trans (finCongr (by simp))
      let c' : Fin (m' * 2 ^ n) → EuclideanSpace ℝ (Fin n) := fun idx ↦
        let p := finProdFinEquiv.symm idx
        c ⟨F 0 + p.1, by omega⟩ +
          (r / 2) • WithLp.toLp 2 (fun i ↦ if eB.symm p.2 i then (1 : ℝ) else -1)
      obtain ⟨y', hy'⟩ :=
        exists_dyadic_cube_cover_fin K (r / 2) (m' * 2 ^ n) c' (fun k ↦ F (k + 1)) hcard'
      let y : (k : Fin (K + 1)) → Fin (F k) → EuclideanSpace ℝ (Fin n) :=
        Fin.cases (fun ℓ ↦ c ⟨ℓ, lt_trans ℓ.isLt hm⟩) y'
      refine ⟨y, Set.iUnion_subset fun i ↦ ?_⟩
      by_cases hi : (i : ℕ) < F 0
      · refine Set.subset_iUnion_of_subset 0 (Set.subset_iUnion_of_subset ⟨i, hi⟩ ?_)
        rw [show y 0 ⟨i, hi⟩ = c i from rfl, Fin.val_zero, pow_zero, one_mul]
      · rw [cube_eq_iUnion_dyadic_subcubes (c i) r]
        refine Set.iUnion_subset fun σ ↦ ?_
        let idx : Fin (m' * 2 ^ n) := finProdFinEquiv (⟨(i : ℕ) - F 0, by omega⟩, eB σ)
        have hc'idx : c' idx =
            c i + (r / 2) • WithLp.toLp 2 (fun j ↦ if σ j then (1 : ℝ) else -1) := by
          simp only [c', idx, Equiv.symm_apply_apply]; congr 2; ext; dsimp; omega
        refine (hc'idx ▸ Set.subset_iUnion (fun j ↦ c' j +ᵥ ((r / 2) • Q n)) idx).trans
          (hy'.trans (Set.iUnion_subset fun k ↦ Set.iUnion_subset fun ℓ ↦ ?_))
        refine Set.subset_iUnion_of_subset k.succ (Set.subset_iUnion_of_subset ℓ ?_)
        have hrpow : (2 : ℝ)⁻¹ ^ (k : ℕ) * (r / 2) =
            (2 : ℝ)⁻¹ ^ ((k.succ : Fin (K + 1)) : ℕ) * r := by simp [pow_succ]; ring
        simp only [y, Fin.cases_succ, hrpow]; exact Set.Subset.rfl

/-- Integer-weight dyadic cube covering theorem: if `X.card * (2^n)^K ≤ ∑ k < K, F k * (2^n)^(K-k)`,
then `⋃ x ∈ X, (x + r [-1, 1]ⁿ)` can be covered by `F k` translates of `(2⁻¹ ^ k * r) [-1, 1]ⁿ`
for `k < K`. -/
theorem exists_dyadic_cube_cover_of_nat_le {n : ℕ} (r : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (K : ℕ) (F : ℕ → ℕ)
    (hcard : X.card * (2 ^ n) ^ K ≤ ∑ k ∈ Finset.range K, F k * (2 ^ n) ^ (K - k)) :
    ∃ y : (k : Fin K) → Fin (F k) → EuclideanSpace ℝ (Fin n),
      ⋃ x ∈ X, (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) ⊆
        ⋃ (k : Fin K) (ℓ : Fin (F k)),
          (y k ℓ +ᵥ (((2 : ℝ)⁻¹ ^ (k : ℕ) * r) •
            {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) := by
  let e : Fin X.card ≃ {x // x ∈ X} := X.equivFin.symm
  obtain ⟨y, hy⟩ := exists_dyadic_cube_cover_fin K r X.card (fun i ↦ (e i).1) F hcard
  refine ⟨y, Set.iUnion₂_subset fun x hx ↦ ?_⟩
  let i : Fin X.card := X.equivFin ⟨x, hx⟩
  refine Set.Subset.trans ?_ hy
  rw [← show (e i).1 = x by simp [e, i]]; exact Set.subset_iUnion (fun j ↦ (e j).1 +ᵥ (r • Q n)) i

/-- Real-weight dyadic cube covering theorem: if `X.card ≤ ∑ k < K, F k * ((2^n)⁻¹)^k`,
then `⋃ x ∈ X, (x + r [-1, 1]ⁿ)` can be covered by `F k` translates of `(2⁻¹ ^ k * r) [-1, 1]ⁿ`
for `k < K`. -/
theorem exists_dyadic_cube_cover_of_card_le {n : ℕ} (r : ℝ)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (K : ℕ) (F : ℕ → ℕ)
    (hcard : (X.card : ℝ) ≤ ∑ k ∈ Finset.range K, (F k : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ k) :
    ∃ y : (k : Fin K) → Fin (F k) → EuclideanSpace ℝ (Fin n),
      ⋃ x ∈ X, (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) ⊆
        ⋃ (k : Fin K) (ℓ : Fin (F k)),
          (y k ℓ +ᵥ (((2 : ℝ)⁻¹ ^ (k : ℕ) * r) •
            {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) := by
  have hmul : (X.card : ℝ) * ((2 : ℝ) ^ n) ^ K ≤
      ∑ k ∈ Finset.range K, (F k : ℝ) * ((2 : ℝ) ^ n) ^ (K - k) := by
    calc (X.card : ℝ) * ((2 : ℝ) ^ n) ^ K
        ≤ (∑ k ∈ Finset.range K, (F k : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ k) * ((2 : ℝ) ^ n) ^ K :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ k ∈ Finset.range K, (F k : ℝ) * (((2 : ℝ) ^ n)⁻¹ ^ k * ((2 : ℝ) ^ n) ^ K) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k ∈ Finset.range K, (F k : ℝ) * ((2 : ℝ) ^ n) ^ (K - k) :=
          Finset.sum_congr rfl fun k hk ↦ congrArg _ <| by
            rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add,
              Nat.add_sub_cancel' (Finset.mem_range.mp hk).le]
  exact exists_dyadic_cube_cover_of_nat_le r X K F (by exact_mod_cast hmul)

/-- `ENNReal` infinite-series dyadic cube covering corollary: if interior-disjoint cubes
`x + r [-1, 1]ⁿ` (`x ∈ X`) have total Lebesgue measure strictly less than
`∑' k, F k * volume ((2⁻¹ ^ k * r) • [-1, 1]ⁿ)` in `ℝ≥0∞`, then a finite prefix covers their union.
Requires no `Summable` assumption. -/
theorem exists_dyadic_cube_cover_of_volume_lt_tsum_ennreal {n : ℕ} {r : ℝ} (hr : 0 < r)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (F : ℕ → ℕ)
    (hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (interior (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})))
        (interior (y +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1}))))
    (hvol : volume (⋃ x ∈ X, (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1}))) <
      ∑' k : ℕ, (F k : ℝ≥0∞) *
        volume (((2 : ℝ)⁻¹ ^ k * r) • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) :
    ∃ K : ℕ, ∃ y : (k : Fin K) → Fin (F k) → EuclideanSpace ℝ (Fin n),
      ⋃ x ∈ X, (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) ⊆
        ⋃ (k : Fin K) (ℓ : Fin (F k)),
          (y k ℓ +ᵥ (((2 : ℝ)⁻¹ ^ (k : ℕ) * r) •
            {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) := by
  rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hvol
  obtain ⟨K, hK⟩ := hvol
  rw [volume_biUnion_cube_eq hr X hdisj, volume_smul_Q hr] at hK
  have hscale (k : ℕ) : volume (((2 : ℝ)⁻¹ ^ k * r) • Q n) =
      ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ ^ k) * ENNReal.ofReal ((2 * r) ^ n) := by
    rw [volume_smul_Q (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [show (2 * ((2 : ℝ)⁻¹ ^ k * r)) ^ n = ((2 : ℝ)⁻¹ ^ k) ^ n * (2 * r) ^ n by ring,
      ← pow_mul, mul_comm k n, pow_mul, inv_pow]
  simp_rw [hscale, ← mul_assoc] at hK; rw [← Finset.sum_mul] at hK
  have hvr_pos : ENNReal.ofReal ((2 * r) ^ n) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
  have hlt := (ENNReal.mul_lt_mul_iff_left hvr_pos ENNReal.ofReal_ne_top).mp hK
  have hsum_eq : ∑ k ∈ Finset.range K, (F k : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ ^ k) =
      ENNReal.ofReal (∑ k ∈ Finset.range K, (F k : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ k) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hsum_eq, ← ENNReal.ofReal_natCast] at hlt
  have hcard : (X.card : ℝ) ≤ ∑ k ∈ Finset.range K, (F k : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ k := by
    by_contra hnot; push Not at hnot; exact (ENNReal.ofReal_le_ofReal hnot.le).not_gt hlt
  exact ⟨K, exists_dyadic_cube_cover_of_card_le r X K F hcard⟩

/-- Real-valued infinite-series dyadic cube covering corollary, guarded by `Summable` against
Mathlib's totalized real `tsum`. -/
theorem exists_dyadic_cube_cover_of_volume_lt_tsum {n : ℕ} {r : ℝ} (hr : 0 < r)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (F : ℕ → ℕ)
    (hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (interior (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})))
        (interior (y +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1}))))
    (hsum : Summable fun k : ℕ ↦ (F k : ℝ) *
      volume.real (((2 : ℝ)⁻¹ ^ k * r) • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1}))
    (hvol : volume.real (⋃ x ∈ X, (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1}))) <
      ∑' k : ℕ, (F k : ℝ) *
        volume.real (((2 : ℝ)⁻¹ ^ k * r) • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) :
    ∃ K : ℕ, ∃ y : (k : Fin K) → Fin (F k) → EuclideanSpace ℝ (Fin n),
      ⋃ x ∈ X, (x +ᵥ (r • {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) ⊆
        ⋃ (k : Fin K) (ℓ : Fin (F k)),
          (y k ℓ +ᵥ (((2 : ℝ)⁻¹ ^ (k : ℕ) * r) •
            {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ 1})) := by
  have hLHS_ne_top : volume (⋃ x ∈ X, (x +ᵥ (r • Q n))) ≠ ⊤ := by
    rw [volume_biUnion_cube_eq hr X hdisj, volume_smul_Q hr]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have htsum_eq : ENNReal.ofReal (∑' k : ℕ, (F k : ℝ) * volume.real (((2 : ℝ)⁻¹ ^ k * r) • Q n)) =
      ∑' k : ℕ, (F k : ℝ≥0∞) * volume (((2 : ℝ)⁻¹ ^ k * r) • Q n) := by
    have hsum' : Summable fun k : ℕ ↦ (F k : ℝ) * volume.real (((2 : ℝ)⁻¹ ^ k * r) • Q n) := hsum
    have hnn : ∀ k : ℕ, 0 ≤ (F k : ℝ) * volume.real (((2 : ℝ)⁻¹ ^ k * r) • Q n) :=
      fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum']
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, measureReal_def,
      ENNReal.ofReal_toReal (by rw [volume_smul_Q (by positivity)]; exact ENNReal.ofReal_ne_top)]
  refine exists_dyadic_cube_cover_of_volume_lt_tsum_ennreal hr X F hdisj ?_
  rw [← ENNReal.ofReal_toReal hLHS_ne_top, ← measureReal_def, ← htsum_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hvol)).mpr hvol

/-! ### Positive witnesses for `homotheticSeqCoveringSet` and `homotheticSeqThreshold` -/

/-- Nontrivial positive witness for every dimension `n ≠ 0`: rounding each scale `lam i ∈ (0, 1)`
down to a dyadic power `2⁻¹ ^ k` and applying `exists_dyadic_cube_cover_of_card_le` gives
`2 ^ n ∈ homotheticSeqCoveringSet n [-1, 1]ⁿ`. -/
theorem two_pow_mem_homotheticSeqCoveringSet_unitCube {n : ℕ} [NeZero n] :
    (2 : ℝ) ^ n ∈
      homotheticSeqCoveringSet n {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} := by
  classical
  refine ⟨by positivity, fun lam hlam hlt ↦ ?_⟩
  obtain ⟨N, hs_gt⟩ := exists_range_lt_sum_of_lt_tsum (fun i ↦ pow_nonneg (hlam i).1 n) hlt
  let s' : Finset ℕ := (Finset.range N).filter fun i ↦ 0 < lam i
  have hs'_sum : ∑ i ∈ s', (lam i) ^ n = ∑ i ∈ Finset.range N, (lam i) ^ n := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < lam i) (Finset.range N))]
    intro i hi hni; simp only [Finset.mem_filter, not_and, not_lt] at hni
    simp [le_antisymm (hni hi) (hlam i).1, zero_pow (NeZero.ne n)]
  have hex_k (i : ℕ) (hi : 0 < lam i) : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k ≤ lam i :=
    (exists_pow_lt_of_lt_one hi (by norm_num : (2 : ℝ)⁻¹ < 1)).imp fun _ hk ↦ hk.le
  let kfn : ℕ → ℕ := fun i ↦ if hi : 0 < lam i then Nat.find (hex_k i hi) else 0
  have hk_le : ∀ i ∈ s', (2 : ℝ)⁻¹ ^ kfn i ≤ lam i := fun i hi ↦ by
    have hpos : 0 < lam i := (Finset.mem_filter.mp hi).2
    simpa [kfn, hpos] using Nat.find_spec (hex_k i hpos)
  have hlam_lt : ∀ i ∈ s', lam i ≤ 2 * (2 : ℝ)⁻¹ ^ kfn i := fun i hi ↦ by
    have hpos : 0 < lam i := (Finset.mem_filter.mp hi).2
    have hk_eq : kfn i = Nat.find (hex_k i hpos) := by simp [kfn, hpos]
    have hne0 : kfn i ≠ 0 := fun h0 ↦ by
      have := hk_le i hi; rw [h0, pow_zero] at this; linarith [(hlam i).2]
    have hpred := Nat.find_min (hex_k i hpos) (m := kfn i - 1) (by omega)
    push Not at hpred
    have hpow : (2 : ℝ)⁻¹ ^ (kfn i - 1) = 2 * (2 : ℝ)⁻¹ ^ kfn i := by
      conv_rhs => rw [show kfn i = (kfn i - 1) + 1 by omega, pow_succ]
      ring
    linarith
  let K : ℕ := s'.sup kfn + 1
  let bucket : ℕ → Finset ℕ := fun m ↦ s'.filter fun i ↦ kfn i = m
  let F : ℕ → ℕ := fun m ↦ (bucket m).card
  have hcard : (({0} : Finset (EuclideanSpace ℝ (Fin n))).card : ℝ) ≤
      ∑ m ∈ Finset.range K, (F m : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ m := by
    have hbound : ∑ i ∈ s', (lam i) ^ n ≤ (2 : ℝ) ^ n * ∑ i ∈ s', ((2 : ℝ) ^ n)⁻¹ ^ (kfn i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ (pow_le_pow_left₀ (hlam i).1 (hlam_lt i hi) n).trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm (kfn i) n, pow_mul, inv_pow]
    have hgroup : ∑ m ∈ Finset.range K, (F m : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ m =
        ∑ i ∈ s', ((2 : ℝ) ^ n)⁻¹ ^ (kfn i) :=
      (Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]).trans <|
        Finset.sum_fiberwise_of_maps_to
          (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))) _
    rw [Finset.card_singleton, Nat.cast_one, hgroup]; rw [hs'_sum] at hbound
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  obtain ⟨y, hy⟩ := exists_dyadic_cube_cover_of_card_le (n := n) 1 {0} K F hcard
  let idxMap : (p : Σ m : Fin K, Fin (F m)) → ℕ := fun p ↦ ((bucket p.1).equivFin.symm p.2).1
  have hidx_inj : Function.Injective idxMap := by
    rintro ⟨m₁, ℓ₁⟩ ⟨m₂, ℓ₂⟩ heq
    have hm : m₁ = m₂ := Fin.ext <|
      (Finset.mem_filter.mp ((bucket m₁).equivFin.symm ℓ₁).2).2.symm.trans
        (by rw [show ((bucket m₁).equivFin.symm ℓ₁).1 = ((bucket m₂).equivFin.symm ℓ₂).1 from heq]
            exact (Finset.mem_filter.mp ((bucket m₂).equivFin.symm ℓ₂).2).2)
    subst hm; exact congrArg (Sigma.mk m₁) ((bucket m₁).equivFin.symm.injective (Subtype.ext heq))
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : ∃ p, idxMap p = i then y hi.choose.1 hi.choose.2 else 0
  refine ⟨x, fun z hz ↦ ?_⟩
  have hz0 : z ∈ ⋃ c ∈ ({(0 : EuclideanSpace ℝ (Fin n))} : Finset _), (c +ᵥ ((1 : ℝ) • Q n)) := by
    simpa [Q] using hz
  rcases Set.mem_iUnion.mp (hy hz0) with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨ℓ, hℓ⟩
  let p : Σ m : Fin K, Fin (F m) := ⟨m, ℓ⟩
  have hxp : x (idxMap p) = y m ℓ := by
    dsimp only [x]; split_ifs with hi
    · rw [hidx_inj hi.choose_spec]
    · exact (hi ⟨p, rfl⟩).elim
  have hi_b : idxMap p ∈ bucket m := ((bucket m).equivFin.symm ℓ).2
  have hi_s' : idxMap p ∈ s' := (Finset.mem_filter.mp hi_b).1
  have hki : kfn (idxMap p) = m := (Finset.mem_filter.mp hi_b).2
  have hlam_pos : 0 < lam (idxMap p) := (Finset.mem_filter.mp hi_s').2
  refine Set.mem_iUnion.mpr ⟨idxMap p, ?_⟩; rw [hxp]
  have hz' := (mem_vadd_smul_Q_iff (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m : ℕ))).mp
    (by simpa only [mul_one] using hℓ)
  exact (mem_vadd_smul_Q_iff hlam_pos).mpr fun j ↦
    (hz' j).trans (by rw [← hki]; exact hk_le _ hi_s')

/-- Upper bound `homotheticSeqThreshold n [-1, 1]ⁿ ≤ 2 ^ n` for every `n ≠ 0`. -/
theorem homotheticSeqThreshold_unitCube_le {n : ℕ} [NeZero n] :
    homotheticSeqThreshold n {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1} ≤ (2 : ℝ) ^ n :=
  homotheticSeqThreshold_le_of_mem two_pow_mem_homotheticSeqCoveringSet_unitCube

/-- Exact $1$-dimensional witness: `1 ∈ homotheticSeqCoveringSet 1 [-1, 1]`. -/
theorem one_mem_homotheticSeqCoveringSet_unitCube_one :
    (1 : ℝ) ∈ homotheticSeqCoveringSet 1 {x : EuclideanSpace ℝ (Fin 1) | ∀ i, |x i| ≤ 1} := by
  classical
  refine ⟨zero_le_one, fun lam hlam hlt ↦ ?_⟩
  obtain ⟨N, hsum_gt⟩ := exists_range_lt_sum_of_lt_tsum (fun i ↦ pow_nonneg (hlam i).1 1) hlt
  simp only [pow_one] at hsum_gt
  let S : ℕ → ℝ := fun k ↦ -1 + ∑ j ∈ Finset.range k, 2 * lam j
  have hS_step (k : ℕ) : S (k + 1) = S k + 2 * lam k := by
    dsimp [S]; rw [Finset.sum_range_succ]; ring
  have hSN : 1 < S N := by dsimp [S]; rw [← Finset.mul_sum]; linarith
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 (fun _ ↦ S k + lam k)
  refine ⟨x, fun y hy ↦ ?_⟩
  have hy0 : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp (hy 0)
  have hex : ∃ m : ℕ, y 0 ≤ S m := ⟨N, hy0.2.trans hSN.le⟩
  let m : ℕ := Nat.find hex; let k : ℕ := m - 1
  have hm_ge : y 0 ≤ S m := Nat.find_spec hex
  have hk_low : S k ≤ y 0 := by
    by_cases hm0 : m = 0
    · simp [k, hm0, S, hy0.1]
    · have h := Nat.find_min hex (by omega : m - 1 < m); push Not at h; exact h.le
  have hk_high : y 0 ≤ S (k + 1) := by
    by_cases hm0 : m = 0
    · rw [hm0] at hm_ge; simpa [k, hm0] using hm_ge.trans (by rw [hS_step]; linarith [(hlam 0).1])
    · rwa [show k + 1 = m by omega]
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  by_cases hlamk : lam k = 0
  · refine ⟨0, ⟨0, fun _ ↦ by simp, by simp [hlamk]⟩, ?_⟩
    ext i; fin_cases i; simp [x, hlamk, vadd_eq_add]; linarith [hS_step k]
  · rw [mem_vadd_smul_Q_iff (lt_of_le_of_ne (hlam k).1 (Ne.symm hlamk))]
    intro i; fin_cases i; change |y 0 - (S k + lam k)| ≤ lam k
    rw [abs_le]; exact ⟨by linarith, by linarith [hS_step k]⟩

/-- Exact $1$-dimensional threshold: `homotheticSeqThreshold 1 [-1, 1] = 1`. -/
theorem homotheticSeqThreshold_unitCube_one :
    homotheticSeqThreshold 1 {x : EuclideanSpace ℝ (Fin 1) | ∀ i, |x i| ≤ 1} = 1 := by
  have hvol : volume (Q 1) = ENNReal.ofReal 2 := by
    simpa [one_smul] using volume_smul_Q (n := 1) (r := 1) zero_lt_one
  exact le_antisymm
    (homotheticSeqThreshold_le_of_mem one_mem_homotheticSeqCoveringSet_unitCube_one)
    (one_le_homotheticSeqThreshold (by rw [hvol, ENNReal.ofReal_pos]; norm_num)
      (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      ⟨1, one_mem_homotheticSeqCoveringSet_unitCube_one⟩)

/-! ### Section 4: Greedy bin-packing / partition lemma -/

/-- Minimal-cardinality greedy subset extraction: if every weight `w i` (`i ∈ I`) is bounded above
by `δ ≥ 0` and `0 ≤ T ≤ ∑ i ∈ I, w i`, then there exists `S ⊆ I` whose sum lies in `[T, T + δ]`.
Nonnegativity of `w` is not required. -/
theorem exists_subset_sum_ge_and_le {α : Type*} (I : Finset α) (w : α → ℝ)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hw : ∀ i ∈ I, w i ≤ δ) (hsum : T ≤ ∑ i ∈ I, w i) :
    ∃ S ⊆ I, T ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i ≤ T + δ := by
  classical
  let cand : Finset (Finset α) := I.powerset.filter fun S ↦ T ≤ ∑ i ∈ S, w i
  have hI : I ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hsum⟩
  obtain ⟨S, hScand, hmin⟩ := Finset.exists_min_image cand Finset.card ⟨I, hI⟩
  have hSI : S ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hScand).1
  refine ⟨S, hSI, (Finset.mem_filter.mp hScand).2, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp only [Finset.sum_empty]; linarith
  · have hlt : ∑ i ∈ S.erase a, w i < T := by
      by_contra hge; push Not at hge
      have h1 := hmin (S.erase a) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a S).trans hSI), hge⟩)
      have h2 := Finset.card_erase_lt_of_mem ha; omega
    linarith [hw a (hSI ha), Finset.add_sum_erase S w ha]

/-- Two-sided greedy partition lemma: if every weight `w i` (`i ∈ I`) is bounded above by `δ ≥ 0`,
`0 ≤ T`, and `m * (T + δ) ≤ ∑ i ∈ I, w i`, then there exist `m` pairwise disjoint subsets
`A ℓ ⊆ I` whose weight sums each lie in `[T, T + δ]`. -/
theorem exists_pairwiseDisjoint_finset_sum_ge_and_le {α : Type*} (w : α → ℝ)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    ∀ (m : ℕ) (I : Finset α), (∀ i ∈ I, w i ≤ δ) →
      (m : ℝ) * (T + δ) ≤ ∑ i ∈ I, w i →
      ∃ A : Fin m → Finset α, (∀ ℓ, A ℓ ⊆ I) ∧ Pairwise (Disjoint on A) ∧
        ∀ ℓ, T ≤ ∑ i ∈ A ℓ, w i ∧ ∑ i ∈ A ℓ, w i ≤ T + δ
  | 0, _, _, _ => ⟨Fin.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0⟩
  | m + 1, I, hw, hsum => by
    classical
    have hT_le : T ≤ ∑ i ∈ I, w i := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; rw [Nat.cast_succ] at hsum; nlinarith
    obtain ⟨S, hSI, hST, hS_le⟩ := exists_subset_sum_ge_and_le I w hT hδ hw hT_le
    have hrem : (m : ℝ) * (T + δ) ≤ ∑ i ∈ I \ S, w i := by
      rw [Nat.cast_succ] at hsum; linarith [Finset.sum_sdiff (f := w) hSI]
    obtain ⟨A', hA'sub, hA'disj, hA'sum⟩ :=
      exists_pairwiseDisjoint_finset_sum_ge_and_le w hT hδ m (I \ S)
        (fun i hi ↦ hw i (Finset.sdiff_subset hi)) hrem
    refine ⟨Fin.cons S A', Fin.cases hSI (fun ℓ ↦ (hA'sub ℓ).trans Finset.sdiff_subset), ?_,
      Fin.cases ⟨hST, hS_le⟩ hA'sum⟩
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j' => exact Disjoint.mono_right (hA'sub j') Finset.disjoint_sdiff
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Disjoint.mono_right (hA'sub i') Finset.disjoint_sdiff).symm
      | succ j' => exact hA'disj fun h ↦ hij (congrArg Fin.succ h)

/-- Greedy bin-packing / partition lemma: if every weight `w i` (`i ∈ I`) is bounded above by
`δ ≥ 0` and `m * (T + δ) ≤ ∑ i ∈ I, w i`, then there exist `m` pairwise disjoint subsets
`A ℓ ⊆ I` each having weight sum at least `T`. Neither nonnegativity of `w` nor nonnegativity of
`T` is required (for `T < 0`, the constant empty family works); see
`exists_pairwiseDisjoint_finset_sum_ge_and_le` for the two-sided bound requiring `0 ≤ T`. -/
theorem exists_pairwiseDisjoint_finset_sum_ge {α : Type*} (I : Finset α) (w : α → ℝ)
    {T δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) (hw : ∀ i ∈ I, w i ≤ δ)
    (hsum : (m : ℝ) * (T + δ) ≤ ∑ i ∈ I, w i) :
    ∃ A : Fin m → Finset α, (∀ ℓ, A ℓ ⊆ I) ∧ Pairwise (Disjoint on A) ∧
      ∀ ℓ, T ≤ ∑ i ∈ A ℓ, w i := by
  by_cases hT : 0 ≤ T
  · obtain ⟨A, hsub, hdisj, hbounds⟩ :=
      exists_pairwiseDisjoint_finset_sum_ge_and_le w hT hδ m I hw hsum
    exact ⟨A, hsub, hdisj, fun ℓ ↦ (hbounds ℓ).1⟩
  · push Not at hT
    exact ⟨fun _ ↦ ∅, fun _ ↦ Finset.empty_subset I,
      fun _ _ _ ↦ Finset.disjoint_empty_left _, fun _ ↦ by simpa using hT.le⟩

end Convex
