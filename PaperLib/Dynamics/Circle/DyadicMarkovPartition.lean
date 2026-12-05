module

public import PaperLib.Dynamics.Circle.DyadicArc
public import PaperLib.Dynamics.Circle.ExpandingMarkovPartition

/-!
# Equal-Arc and Dyadic Markov Partitions for Expanding Circle Maps

Bridge connecting `circleMulMap m` (`ExpandingMap`), `equalArcPartition` / `dyadicArc` /
`IsDyadicAdmissibleWord` (`DyadicArc`), and `IsExpandingMarkovPartition` / `IsMarkovTransition` /
`IsMarkovAdmissibleWord` / `partitionMesh` / `codingMap` (`ExpandingMarkovPartition`).

## Main declarations
- Expansion parameters: `Dynamics.isExpandingOnBalls_circleMulMap_of_le`,
  `Dynamics.not_isExpandingOnBalls_circleMulMap_of_gt`,
  `Dynamics.isExpandingOnBalls_circleMulMap_iff_bounds`,
  `Dynamics.isExpandingOnBalls_circleMulMap_two_iff`.
- Markov partition & transitions: `Dynamics.isExpandingMarkovPartition_equalArcPartition`,
  `Dynamics.isMarkovTransition_equalArcPartition_iff`,
  `Dynamics.isMarkovTransition_circleMulMap_two_equalArcPartition_iff`,
  `Dynamics.markovTransitionMatrix_equalArcPartition_eq_one_iff`.
- Mesh & symbolic coding: `Dynamics.partitionMesh_equalArcPartition`,
  `Dynamics.partitionMesh_equalArcPartition_lt_iff`,
  `Dynamics.partitionMesh_equalArcPartition_lt_inv_two_mul_iff`,
  `Dynamics.exists_equalArcPartition_partitionMesh_lt`,
  `Dynamics.surjective_codingMap_equalArcPartition`.
- Word & sequence bridge: `Dynamics.isMarkovAdmissibleWord_ofFn_equalArcPartition_iff`,
  `Dynamics.isMarkovAdmissibleWord_equalArcPartition_iff_dyadic`,
  `Dynamics.iInter_preimage_equalArcPartition_pow_of_isMarkovAdmissibleWord`,
  `Dynamics.isMarkovAdmissibleSeq_pow_iff_forall_dyadic`, `Dynamics.markovWordDyadicEquiv`.
-/

@[expose] public section

namespace Dynamics
open Function Set

/-! ### Sharp scale and rate parameters for `circleMulMap` -/

section SharpExpansionScales
/-- For $m \ge 2$, `circleMulMap m` expands balls at $0 < \xi \le 1/(2m)$, $1 < \lambda \le m$. -/
theorem isExpandingOnBalls_circleMulMap_of_le {m : ℕ} (hm : 2 ≤ m) {ξ lam : ℝ} (hξ₀ : 0 < ξ)
    (hξ : ξ ≤ 1 / (2 * (m : ℝ))) (hlam₁ : 1 < lam) (hlam : lam ≤ m) :
    IsExpandingOnBalls (circleMulMap m) ξ lam :=
  isExpandingOnBalls_iff.mpr ⟨hξ₀, hlam₁, fun x y hxy ↦
    (mul_le_mul_of_nonneg_right hlam dist_nonneg).trans
      (dist_circleMulMap_eq_of_le (by omega) (hxy.trans hξ)).symm.le,
    fun x ↦ (isOpenEmbedding_domRestrict_ball_circleMulMap (by omega) hξ x).isEmbedding⟩

/-- Sharpness: for $m \ge 2$ and $\xi > 1 / (2 m)$, `IsExpandingOnBalls` fails at every rate. -/
theorem not_isExpandingOnBalls_circleMulMap_of_gt {m : ℕ} (hm : 2 ≤ m) {ξ lam : ℝ}
    (hξ : 1 / (2 * (m : ℝ)) < ξ) : ¬ IsExpandingOnBalls (circleMulMap m) ξ lam := fun h ↦
  not_injOn_circleMulMap_ball_of_gt hm hξ 0
    (Set.injOn_iff_injective.mpr ((isExpandingOnBalls_iff.mp h).2.2.2 0).injective)

/-- Every valid ball-expansion rate $\lambda$ for `circleMulMap m` satisfies $\lambda \le m$. -/
theorem rate_le_of_isExpandingOnBalls_circleMulMap {m : ℕ} {ξ lam : ℝ}
    (h : IsExpandingOnBalls (circleMulMap m) ξ lam) : lam ≤ m := by
  rcases isExpandingOnBalls_iff.mp h with ⟨hξ₀, _, hexp, _⟩
  let r : ℝ := min ξ (1 / 2); have hr₀ : 0 < r := lt_min hξ₀ (by norm_num)
  have hdist : dist (0 : UnitAddCircle) (r : UnitAddCircle) = r := by
    rw [← AddCircle.coe_zero, UnitAddCircle.dist_coe_eq_abs_of_le_half
      (by rw [zero_sub, abs_neg, abs_of_pos hr₀]; exact min_le_right _ _),
      zero_sub, abs_neg, abs_of_pos hr₀]
  have h1 := hexp 0 (r : UnitAddCircle) (hdist.trans_le (min_le_left _ _))
  have h2 := dist_circleMulMap_le m 0 (r : UnitAddCircle); rw [hdist] at h1 h2
  exact le_of_mul_le_mul_right (h1.trans h2) hr₀

/-- Exact scale and rate characterization for `circleMulMap m` ($m \ge 2$). -/
theorem isExpandingOnBalls_circleMulMap_iff_bounds {m : ℕ} (hm : 2 ≤ m) {ξ lam : ℝ} :
    IsExpandingOnBalls (circleMulMap m) ξ lam ↔
      0 < ξ ∧ ξ ≤ 1 / (2 * (m : ℝ)) ∧ 1 < lam ∧ lam ≤ m :=
  ⟨fun h ↦ ⟨(isExpandingOnBalls_iff.mp h).1,
      not_lt.mp fun hgt ↦ not_isExpandingOnBalls_circleMulMap_of_gt hm hgt h,
      (isExpandingOnBalls_iff.mp h).2.1, rate_le_of_isExpandingOnBalls_circleMulMap h⟩,
    fun ⟨hξ₀, hξ, hlam₁, hlam⟩ ↦ isExpandingOnBalls_circleMulMap_of_le hm hξ₀ hξ hlam₁ hlam⟩

/-- Circle doubling expands balls for every $\xi \in (0, 1 / 4]$ with rate $2$. -/
theorem isExpandingOnBalls_circleMulMap_two_of_mem_Ioc {ξ : ℝ}
    (hξ : ξ ∈ Set.Ioc (0 : ℝ) (1 / 4)) : IsExpandingOnBalls (circleMulMap 2) ξ 2 :=
  isExpandingOnBalls_circleMulMap (m := 2) (by omega) hξ.1 (by norm_num; exact hξ.2)

/-- Circle doubling expands balls at the sharp radius $1 / 4$ with rate $2$. -/
theorem isExpandingOnBalls_circleMulMap_two_quarter :
    IsExpandingOnBalls (circleMulMap 2) (1 / 4) 2 :=
  isExpandingOnBalls_circleMulMap_two_of_mem_Ioc ⟨by norm_num, le_rfl⟩

/-- For $\xi > 1 / 4$ and any rate $\lambda$, `circleMulMap 2` fails `IsExpandingOnBalls`. -/
theorem not_isExpandingOnBalls_circleMulMap_two_of_gt {ξ lam : ℝ} (hξ : 1 / 4 < ξ) :
    ¬ IsExpandingOnBalls (circleMulMap 2) ξ lam :=
  not_isExpandingOnBalls_circleMulMap_of_gt (m := 2) (by omega) (by norm_num; exact hξ)

/-- Exact scale and rate characterization for circle doubling `circleMulMap 2`. -/
theorem isExpandingOnBalls_circleMulMap_two_iff {ξ lam : ℝ} :
    IsExpandingOnBalls (circleMulMap 2) ξ lam ↔ 0 < ξ ∧ ξ ≤ 1 / 4 ∧ 1 < lam ∧ lam ≤ 2 := by
  rw [isExpandingOnBalls_circleMulMap_iff_bounds (m := 2) (by omega)]; norm_num
end SharpExpansionScales

/-! ### Equal-arc partitions as expanding Markov partitions -/

section EqualArcMarkovPartition
private lemma circleIoo_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    circleIoo a₁ b₁ ⊆ circleIoo a₂ b₂ := by
  rw [circleIoo_def, circleIoo_def]; exact image_mono (Ioo_subset_Ioo ha hb)

private lemma equalArcPartition_one_eq_univ (i : Fin 1) : equalArcPartition 1 i = Set.univ := by
  fin_cases i; rw [equalArcPartition_apply]; exact circleIcc_eq_univ_of_one_le (by norm_num)

/-- Interior-to-interior Markov property for `equalArcPartition N` ($m \ge 1$). -/
theorem interior_equalArcPartition_subset_image_interior_of_inter {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} {i j : Fin N}
    (h : (circleMulMap m '' interior (equalArcPartition N i) ∩
      interior (equalArcPartition N j)).Nonempty) :
    interior (equalArcPartition N j) ⊆ circleMulMap m '' interior (equalArcPartition N i) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.pos i)) with hN1 | hN2
  · obtain rfl : N = 1 := hN1.symm
    rw [equalArcPartition_one_eq_univ i, equalArcPartition_one_eq_univ j, interior_univ,
      image_univ_of_surjective (surjective_circleMulMap hm)]
  · obtain ⟨r, hrm, hj⟩ := (nonempty_image_interior_equalArcPartition_iff hm i j).mp h
    let k : ℕ := (m * i.1 + r) / N
    have hdiv : j.1 + k * N = m * i.1 + r := by
      dsimp only [k]; rw [hj]; exact Nat.mod_add_div' _ N
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlo : (m : ℝ) * (i.1 : ℝ) / N ≤ (j.1 : ℝ) / N + (k : ℤ) := by
      rw [show (j.1 : ℝ) / N + (k : ℤ) = ((j.1 + k * N : ℕ) : ℝ) / N by push_cast; field_simp]
      exact div_le_div_of_nonneg_right
        (by rw [hdiv]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]) hN_pos.le
    have hhi : ((j.1 : ℝ) + 1) / N + (k : ℤ) ≤ (m : ℝ) * ((i.1 : ℝ) + 1) / N := by
      rw [show ((j.1 : ℝ) + 1) / N + (k : ℤ) = ((j.1 + k * N + 1 : ℕ) : ℝ) / N by
        push_cast; field_simp; ring]
      exact div_le_div_of_nonneg_right (by
        rw [hdiv]; have hr1 : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hrm
        push_cast at hr1 ⊢; linarith) hN_pos.le
    rw [interior_equalArcPartition hN2 j, image_circleMulMap_interior_equalArcPartition hm hN2 i,
      ← circleIoo_add_int ((j.1 : ℝ) / N) (((j.1 : ℝ) + 1) / N) (k : ℤ)]
    exact circleIoo_mono hlo hhi

/-- `equalArcPartition N` is an expanding Markov partition for `circleMulMap m` ($m, N \ge 1$). -/
theorem isExpandingMarkovPartition_equalArcPartition {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    IsExpandingMarkovPartition (circleMulMap m) (equalArcPartition N) :=
  isExpandingMarkovPartition_iff.mpr
    ⟨fun i ↦ nonempty_equalArcPartition N i, fun i ↦ closure_interior_equalArcPartition N i,
     fun _ _ hij ↦ disjoint_interior_equalArcPartition hij, iUnion_equalArcPartition_eq_univ hN,
     fun _ _ h ↦ interior_equalArcPartition_subset_image_interior_of_inter hm h⟩

/-- Sharpness for $1 \le N$: `equalArcPartition 0` does not cover `UnitAddCircle`. -/
theorem not_isExpandingMarkovPartition_equalArcPartition_zero (m : ℕ) :
    ¬ IsExpandingMarkovPartition (circleMulMap m) (equalArcPartition 0) := fun h ↦ by
  have hu := h.iUnion_eq_univ; simp only [iUnion_of_empty] at hu; exact Set.empty_ne_univ hu

/-- Sharpness for $1 \le m$: `circleMulMap 0` fails the Markov axiom on `equalArcPartition 1`. -/
theorem not_isExpandingMarkovPartition_circleMulMap_zero_one :
    ¬ IsExpandingMarkovPartition (circleMulMap 0) (equalArcPartition 1) := fun h ↦ by
  have hsub := h.interior_subset_image_interior (i := 0) (j := 0) (by
    rw [equalArcPartition_one_eq_univ 0, interior_univ, inter_univ]
    exact ⟨0, 0, mem_univ _, circleMulMap_zero 0⟩)
  rw [equalArcPartition_one_eq_univ 0, interior_univ] at hsub
  obtain ⟨_, _, hx⟩ := hsub (mem_univ ((1 / 2 : ℝ) : UnitAddCircle))
  rw [circleMulMap_zero_left] at hx
  have hhalf : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (1 : ℝ)
  linarith [congr_arg norm hx, norm_zero (E := UnitAddCircle)]

/-- For `m = 0` and $N \ge 2$, `circleMulMap 0` has zero Markov transitions. -/
theorem not_isMarkovTransition_circleMulMap_zero {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ¬ IsMarkovTransition (circleMulMap 0) (equalArcPartition N) i j := by
  rintro ⟨_, ⟨_, _, rfl⟩, hj⟩; rw [circleMulMap_zero_left, interior_equalArcPartition hN j] at hj
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (mem_circleIoo_iff _ _ _).mp hj
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hx1
  have hx_lt1 : x < 1 := hx2.trans_le ((div_le_one hN_pos).mpr (by exact_mod_cast j.isLt))
  exact hx_pos.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hx_pos.le, hx_lt1⟩).mp hx0)

/-- Modular-arithmetic characterization of Markov transitions ($m \ge 1$). -/
theorem isMarkovTransition_equalArcPartition_iff {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (i j : Fin N) :
    IsMarkovTransition (circleMulMap m) (equalArcPartition N) i j ↔
      ∃ r : ℕ, r < m ∧ j.1 = (m * i.1 + r) % N :=
  isMarkovTransition_iff.trans (nonempty_image_interior_equalArcPartition_iff hm i j)

/-- A Markov transition holds iff atom `j` is covered by the image of atom `i` ($m \ge 1$). -/
theorem isMarkovTransition_equalArcPartition_iff_subset_image {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} (i j : Fin N) :
    IsMarkovTransition (circleMulMap m) (equalArcPartition N) i j ↔
      equalArcPartition N j ⊆ circleMulMap m '' equalArcPartition N i :=
  isMarkovTransition_iff.trans (inter_interior_nonempty_iff_subset_image_equalArcPartition hm i j)

/-- A Markov transition holds iff `interior (A j) ⊆ circleMulMap m '' interior (A i)`. -/
theorem isMarkovTransition_equalArcPartition_iff_interior_subset {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} (i j : Fin N) :
    IsMarkovTransition (circleMulMap m) (equalArcPartition N) i j ↔
      interior (equalArcPartition N j) ⊆ circleMulMap m '' interior (equalArcPartition N i) :=
  ⟨fun h ↦ interior_equalArcPartition_subset_image_interior_of_inter hm
      (isMarkovTransition_iff.mp h),
   fun hsub ↦ isMarkovTransition_iff.mpr <|
      let ⟨z, hz⟩ := nonempty_interior_equalArcPartition N j; ⟨z, hsub hz, hz⟩⟩

/-- Doubling transition criterion: $i \to j$ iff $j \equiv 2 i$ or $2 i + 1 \pmod N$. -/
theorem isMarkovTransition_circleMulMap_two_equalArcPartition_iff {N : ℕ} (i j : Fin N) :
    IsMarkovTransition (circleMulMap 2) (equalArcPartition N) i j ↔
      j.1 = (2 * i.1) % N ∨ j.1 = (2 * i.1 + 1) % N :=
  (isMarkovTransition_equalArcPartition_iff_subset_image (by omega : 1 ≤ 2) i j).trans
    (equalArcPartition_subset_image_circleMulMap_two_iff i j)

/-- Full-shift transitions: when $1 \le N \le m$, every pair `(i, j)` is a Markov transition. -/
theorem isMarkovTransition_equalArcPartition_of_le {m N : ℕ} (hN : 1 ≤ N) (hNm : N ≤ m)
    (i j : Fin N) : IsMarkovTransition (circleMulMap m) (equalArcPartition N) i j := by
  rw [isMarkovTransition_equalArcPartition_iff (by omega : 1 ≤ m)]
  let r : ℕ := (j.1 + (N - (m * i.1) % N)) % N
  have hmod : (m * i.1) % N < N := Nat.mod_lt _ (by omega)
  refine ⟨r, (Nat.mod_lt _ (by omega)).trans_le hNm, Eq.symm ?_⟩
  calc (m * i.1 + r) % N
      = (m * i.1 % N + (j.1 + (N - m * i.1 % N)) % N) % N := by
        rw [Nat.add_mod]; dsimp only [r]; rw [Nat.mod_mod]
    _ = (m * i.1 % N + (j.1 + (N - m * i.1 % N))) % N := Nat.add_mod_mod _ _ _
    _ = (j.1 + N) % N := by congr 1; omega
    _ = j.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Entrywise `markovTransitionMatrix` characterization for `circleMulMap m` ($m \ge 1$). -/
theorem markovTransitionMatrix_equalArcPartition_eq_one_iff {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (i j : Fin N) :
    markovTransitionMatrix (circleMulMap m) (equalArcPartition N) i j = 1 ↔
      ∃ r : ℕ, r < m ∧ j.1 = (m * i.1 + r) % N :=
  markovTransitionMatrix_eq_one_iff.trans (isMarkovTransition_equalArcPartition_iff hm i j)
end EqualArcMarkovPartition

/-! ### Exact partition mesh, threshold criteria, and symbolic coding -/

section EqualArcPartitionMesh
/-- The empty equal-arc partition has default mesh `0`. -/
@[simp] theorem partitionMesh_equalArcPartition_zero : partitionMesh (equalArcPartition 0) = 0 := by
  rw [partitionMesh_def, Set.range_eq_empty, Real.sSup_empty]

/-- The single-arc partition `equalArcPartition 1` has exact mesh `1 / 2`. -/
@[simp] theorem partitionMesh_equalArcPartition_one :
    partitionMesh (equalArcPartition 1) = 1 / 2 :=
  le_antisymm
    ((partitionMesh_le_iff (equalArcPartition 1)).mpr fun i ↦ by
      rw [Fin.eq_zero i, diam_equalArcPartition_one])
    (diam_equalArcPartition_one.symm.le.trans (diam_le_partitionMesh (equalArcPartition 1) 0))

/-- For $N \ge 2$, the mesh of `equalArcPartition N` is exactly $1 / N$. -/
theorem partitionMesh_equalArcPartition {N : ℕ} (hN : 2 ≤ N) :
    partitionMesh (equalArcPartition N) = 1 / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact le_antisymm
    ((partitionMesh_le_iff (equalArcPartition N)).mpr fun i ↦ (diam_equalArcPartition hN i).le)
    ((diam_equalArcPartition hN ⟨0, by omega⟩).symm.le.trans
      (diam_le_partitionMesh (equalArcPartition N) ⟨0, by omega⟩))

/-- For $N \ge 2$, `partitionMesh (equalArcPartition N) ≤ ε` iff $1 / N \le \varepsilon$. -/
theorem partitionMesh_equalArcPartition_le_iff {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} :
    partitionMesh (equalArcPartition N) ≤ ε ↔ 1 / (N : ℝ) ≤ ε :=
  partitionMesh_equalArcPartition hN ▸ Iff.rfl

/-- For $N \ge 2$, `partitionMesh (equalArcPartition N) < ε` iff $1 / N < \varepsilon$. -/
theorem partitionMesh_equalArcPartition_lt_iff {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} :
    partitionMesh (equalArcPartition N) < ε ↔ 1 / (N : ℝ) < ε :=
  partitionMesh_equalArcPartition hN ▸ Iff.rfl

/-- Closed mesh threshold: for $m \ge 1, N \ge 2$, mesh $\le 1 / (2 m)$ iff $2 m \le N$. -/
theorem partitionMesh_equalArcPartition_le_inv_two_mul_iff {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    partitionMesh (equalArcPartition N) ≤ 1 / (2 * (m : ℝ)) ↔ 2 * m ≤ N := by
  rw [partitionMesh_equalArcPartition_le_iff hN,
    one_div_le_one_div (Nat.cast_pos.mpr (by omega)) (by positivity)]
  exact_mod_cast Iff.rfl

/-- Strict mesh threshold: for $m \ge 1, N \ge 2$, mesh $< 1 / (2 m)$ iff $2 m < N$. -/
theorem partitionMesh_equalArcPartition_lt_inv_two_mul_iff {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    partitionMesh (equalArcPartition N) < 1 / (2 * (m : ℝ)) ↔ 2 * m < N := by
  rw [partitionMesh_equalArcPartition_lt_iff hN,
    one_div_lt_one_div (Nat.cast_pos.mpr (by omega)) (by positivity)]
  exact_mod_cast Iff.rfl

/-- Explicit small-mesh Markov partition on `UnitAddCircle` for any $m \ge 1, \varepsilon > 0$. -/
theorem exists_equalArcPartition_partitionMesh_lt {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ 2, IsExpandingMarkovPartition (circleMulMap m) (equalArcPartition N) ∧
      partitionMesh (equalArcPartition N) < ε := by
  let N : ℕ := max 2 (⌊1 / ε⌋₊ + 1); have hN2 : 2 ≤ N := le_max_left _ _
  have hN_gt : 1 / ε < (N : ℝ) :=
    (Nat.lt_floor_add_one (1 / ε)).trans_le (by exact_mod_cast le_max_right 2 (⌊1 / ε⌋₊ + 1))
  refine ⟨N, hN2, isExpandingMarkovPartition_equalArcPartition hm (by omega), ?_⟩
  rw [partitionMesh_equalArcPartition_lt_iff hN2, div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
  rwa [div_lt_iff₀ hε, mul_comm] at hN_gt

/-- When $m \ge 1$ and $2 m \le N$, every atom has diameter $\le 1 / (2 m)$. -/
theorem diam_equalArcPartition_le_inv_two_mul {m N : ℕ} (hm : 1 ≤ m) (hNm : 2 * m ≤ N)
    (i : Fin N) : Metric.diam (equalArcPartition N i) ≤ 1 / (2 * (m : ℝ)) :=
  (diam_le_partitionMesh (equalArcPartition N) i).trans
    ((partitionMesh_equalArcPartition_le_inv_two_mul_iff hm (by omega)).mpr hNm)

/-- Unique symbolic coding for `circleMulMap m` and `equalArcPartition N` ($m \ge 2, 2 m \le N$). -/
theorem existsUnique_mem_iInter_equalArcPartition {m N : ℕ} (hm : 2 ≤ m) (hNm : 2 * m ≤ N)
    {u : ℕ → Fin N} (hu : IsMarkovAdmissibleSeq (circleMulMap m) (equalArcPartition N) u) :
    ∃! x : UnitAddCircle, ∀ n : ℕ, (circleMulMap m)^[n] x ∈ equalArcPartition N (u n) :=
  (isExpandingMarkovPartition_equalArcPartition (by omega) (by omega))
    |>.existsUnique_mem_iInter_of_isMarkovAdmissibleSeq (continuous_circleMulMap m)
      (isExpandingOnBalls_circleMulMap_inv_two_mul hm)
      (diam_equalArcPartition_le_inv_two_mul (by omega) hNm) hu

/-- Semiconjugacy between `oneSidedShift` and `circleMulMap m` ($m \ge 2, 2 m \le N$). -/
theorem codingMap_oneSidedShift_equalArcPartition {m N : ℕ} (hm : 2 ≤ m) (hNm : 2 * m ≤ N)
    {u : ℕ → Fin N} (hu : IsMarkovAdmissibleSeq (circleMulMap m) (equalArcPartition N) u) :
    codingMap (circleMulMap m) (equalArcPartition N) (oneSidedShift u) =
      circleMulMap m (codingMap (circleMulMap m) (equalArcPartition N) u) :=
  codingMap_oneSidedShift (continuous_circleMulMap m)
    (isExpandingOnBalls_circleMulMap_inv_two_mul hm)
    (isExpandingMarkovPartition_equalArcPartition (by omega) (by omega))
    (diam_equalArcPartition_le_inv_two_mul (by omega) hNm) hu

/-- Continuity of `codingMap` on Markov-admissible sequences ($m \ge 2, 2 m \le N$). -/
theorem continuousOn_codingMap_equalArcPartition {m N : ℕ} (hm : 2 ≤ m) (hNm : 2 * m ≤ N) :
    ContinuousOn (codingMap (circleMulMap m) (equalArcPartition N))
      {u : ℕ → Fin N | IsMarkovAdmissibleSeq (circleMulMap m) (equalArcPartition N) u} :=
  continuousOn_codingMap (continuous_circleMulMap m)
    (isExpandingOnBalls_circleMulMap_inv_two_mul hm)
    (isExpandingMarkovPartition_equalArcPartition (by omega) (by omega))
    (diam_equalArcPartition_le_inv_two_mul (by omega) hNm)

/-- Surjectivity of `codingMap` onto `UnitAddCircle` ($m \ge 2, 2 m \le N$). -/
theorem surjective_codingMap_equalArcPartition {m N : ℕ} (hm : 2 ≤ m) (hNm : 2 * m ≤ N)
    (x : UnitAddCircle) :
    ∃ u : ℕ → Fin N, IsMarkovAdmissibleSeq (circleMulMap m) (equalArcPartition N) u ∧
      codingMap (circleMulMap m) (equalArcPartition N) u = x :=
  surjective_codingMap (continuous_circleMulMap m) (isOpenMap_circleMulMap (by omega))
    (isExpandingOnBalls_circleMulMap_inv_two_mul hm)
    (isExpandingMarkovPartition_equalArcPartition (by omega) (by omega))
    (diam_equalArcPartition_le_inv_two_mul (by omega) hNm) x
end EqualArcPartitionMesh

/-! ### Bridge between `IsMarkovAdmissibleWord` and `IsDyadicAdmissibleWord` -/

section WordAndSequenceBridge
/-- Modular-arithmetic characterization of `IsMarkovAdmissibleWord` ($m \ge 1$). -/
theorem isMarkovAdmissibleWord_equalArcPartition_iff {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (w : List (Fin N)) :
    IsMarkovAdmissibleWord (circleMulMap m) (equalArcPartition N) w ↔
      ∀ (t : ℕ) (ht : t + 1 < w.length),
        ∃ r : ℕ, r < m ∧ (w[t + 1]).1 = (m * (w[t]).1 + r) % N :=
  isMarkovAdmissibleWord_iff_forall_getElem.trans <|
    forall₂_congr fun t _ ↦ isMarkovTransition_equalArcPartition_iff hm w[t] w[t + 1]

/-- Chain-of-inclusions characterization of `IsMarkovAdmissibleWord` ($m \ge 1$). -/
theorem isMarkovAdmissibleWord_equalArcPartition_iff_isChain {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (w : List (Fin N)) :
    IsMarkovAdmissibleWord (circleMulMap m) (equalArcPartition N) w ↔
      List.IsChain
        (fun i j ↦ equalArcPartition N j ⊆ circleMulMap m '' equalArcPartition N i) w := by
  rw [isMarkovAdmissibleWord_iff, List.isChain_iff_getElem, List.isChain_iff_getElem]
  exact forall₂_congr fun t _ ↦
    isMarkovTransition_equalArcPartition_iff_subset_image hm w[t] w[t + 1]

/-- Exact characterization of `IsMarkovAdmissibleWord` for `circleMulMap 2`. -/
theorem isMarkovAdmissibleWord_circleMulMap_two_iff {N : ℕ} (w : List (Fin N)) :
    IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition N) w ↔
      ∀ (t : ℕ) (ht : t + 1 < w.length),
        (w[t + 1]).1 = (2 * (w[t]).1) % N ∨ (w[t + 1]).1 = (2 * (w[t]).1 + 1) % N :=
  isMarkovAdmissibleWord_iff_forall_getElem.trans <|
    forall₂_congr fun t _ ↦ isMarkovTransition_circleMulMap_two_equalArcPartition_iff w[t] w[t + 1]

/-- For `w : Fin n → Fin N`, `List.ofFn w` is Markov-admissible iff consecutive atoms cover. -/
theorem isMarkovAdmissibleWord_ofFn_equalArcPartition_iff_subset {m : ℕ} (hm : 1 ≤ m)
    {N n : ℕ} (w : Fin n → Fin N) :
    IsMarkovAdmissibleWord (circleMulMap m) (equalArcPartition N) (List.ofFn w) ↔
      ∀ t s : Fin n, s.1 = t.1 + 1 →
        equalArcPartition N (w s) ⊆ circleMulMap m '' equalArcPartition N (w t) := by
  rw [isMarkovAdmissibleWord_iff_forall_getElem]
  refine ⟨fun h t s hst ↦ ?_, fun h k hk ↦ ?_⟩
  · have hlt : t.1 + 1 < (List.ofFn w).length := by rw [List.length_ofFn]; omega
    simpa [List.getElem_ofFn, show (⟨t.1 + 1, by omega⟩ : Fin n) = s from Fin.ext hst.symm] using
      (isMarkovTransition_equalArcPartition_iff_subset_image hm _ _).mp (h t.1 hlt)
  · rw [List.length_ofFn] at hk
    simpa [List.getElem_ofFn] using (isMarkovTransition_equalArcPartition_iff_subset_image hm _ _)
      |>.mpr (h ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl)

/-- Exact `Fin`-to-`List` bridge: `List.ofFn w` is Markov-admissible iff `w` is dyadic. -/
theorem isMarkovAdmissibleWord_ofFn_equalArcPartition_iff (k : ℕ) {n : ℕ}
    (w : Fin n → Fin (2 ^ k)) :
    IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ k)) (List.ofFn w) ↔
      IsDyadicAdmissibleWord k w :=
  (isMarkovAdmissibleWord_ofFn_equalArcPartition_iff_subset (by omega : 1 ≤ 2) w).trans
    (isDyadicAdmissibleWord_iff_subset_image k w).symm

/-- Exact `List`-to-`Fin` bridge between `IsMarkovAdmissibleWord` and `IsDyadicAdmissibleWord`. -/
theorem isMarkovAdmissibleWord_equalArcPartition_iff_dyadic (k : ℕ) (w : List (Fin (2 ^ k))) :
    IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ k)) w ↔
      IsDyadicAdmissibleWord k (fun t : Fin w.length ↦ w[t.1]) := by
  have hof : List.ofFn (fun t : Fin w.length ↦ w[t.1]) = w :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  simpa [hof] using
    isMarkovAdmissibleWord_ofFn_equalArcPartition_iff k (fun t : Fin w.length ↦ w[t.1])

/-- Cylinder identification for nonempty `List`-based Markov-admissible words ($k \ge 2$). -/
theorem iInter_preimage_equalArcPartition_pow_of_isMarkovAdmissibleWord {k : ℕ} (hk : 2 ≤ k)
    {w : List (Fin (2 ^ k))} (hw_ne : w ≠ [])
    (hw : IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ k)) w) :
    (⋂ t : Fin w.length, (circleMulMap 2)^[t.1] ⁻¹' equalArcPartition (2 ^ k) w[t.1]) =
      dyadicArc ((dyadicWordIndex k (List.length_pos_of_ne_nil hw_ne)
        (fun t : Fin w.length ↦ w[t.1])).1 : ℤ) (k + w.length - 1) :=
  iInter_preimage_equalArcPartition_pow_eq_dyadicArc hk (List.length_pos_of_ne_nil hw_ne)
    ((isMarkovAdmissibleWord_equalArcPartition_iff_dyadic k w).mp hw)

/-- Connectedness of finite cylinders for nonempty Markov-admissible `List` words ($k \ge 2$). -/
theorem isConnected_iInter_preimage_of_isMarkovAdmissibleWord {k : ℕ} (hk : 2 ≤ k)
    {w : List (Fin (2 ^ k))} (hw_ne : w ≠ [])
    (hw : IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ k)) w) :
    IsConnected
      (⋂ t : Fin w.length, (circleMulMap 2)^[t.1] ⁻¹' equalArcPartition (2 ^ k) w[t.1]) :=
  (iInter_preimage_equalArcPartition_pow_of_isMarkovAdmissibleWord hk hw_ne hw).symm ▸
    isConnected_dyadicArc _ _

/-- Modular-arithmetic characterization of infinite Markov-admissible sequences ($m \ge 1$). -/
theorem isMarkovAdmissibleSeq_equalArcPartition_iff {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (u : ℕ → Fin N) :
    IsMarkovAdmissibleSeq (circleMulMap m) (equalArcPartition N) u ↔
      ∀ n : ℕ, ∃ r : ℕ, r < m ∧ (u (n + 1)).1 = (m * (u n).1 + r) % N :=
  isMarkovAdmissibleSeq_iff.trans <|
    forall_congr' fun n ↦ isMarkovTransition_equalArcPartition_iff hm (u n) (u (n + 1))

/-- Exact characterization of infinite Markov-admissible sequences for `circleMulMap 2`. -/
theorem isMarkovAdmissibleSeq_circleMulMap_two_iff {N : ℕ} (u : ℕ → Fin N) :
    IsMarkovAdmissibleSeq (circleMulMap 2) (equalArcPartition N) u ↔
      ∀ n : ℕ, (u (n + 1)).1 = (2 * (u n).1) % N ∨ (u (n + 1)).1 = (2 * (u n).1 + 1) % N :=
  isMarkovAdmissibleSeq_iff.trans <| forall_congr' fun n ↦
    isMarkovTransition_circleMulMap_two_equalArcPartition_iff (u n) (u (n + 1))

/-- A sequence over `Fin (2 ^ k)` is Markov-admissible iff every prefix is dyadic-admissible. -/
theorem isMarkovAdmissibleSeq_pow_iff_forall_dyadic {k : ℕ} (u : ℕ → Fin (2 ^ k)) :
    IsMarkovAdmissibleSeq (circleMulMap 2) (equalArcPartition (2 ^ k)) u ↔
      ∀ n : ℕ, IsDyadicAdmissibleWord k (fun t : Fin n ↦ u t.1) :=
  ⟨fun hu _ t s hst ↦ by simpa [hst] using (isMarkovAdmissibleSeq_circleMulMap_two_iff u).mp hu t.1,
   fun h ↦ (isMarkovAdmissibleSeq_circleMulMap_two_iff u).mpr fun n ↦
      h (n + 2) ⟨n, by omega⟩ ⟨n + 1, by omega⟩ rfl⟩

/-- Bijection between length-$n$ Markov-admissible words over `Fin (2 ^ k)` and `Fin (2 ^ (k+n-1))`
($k, n \ge 1$). -/
def markovWordDyadicEquiv {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    { w : List (Fin (2 ^ k)) // w.length = n ∧
        IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ k)) w } ≃
      Fin (2 ^ (k + n - 1)) where
  toFun w := dyadicWordIndex k hn fun t : Fin n ↦ w.1[t.1]'(t.isLt.trans_eq w.2.1.symm)
  invFun idx :=
    ⟨List.ofFn (dyadicWordOfIndex k n idx), List.length_ofFn,
      (isMarkovAdmissibleWord_ofFn_equalArcPartition_iff k _).mpr
        (isDyadicAdmissibleWord_dyadicWordOfIndex idx)⟩
  left_inv w := by
    apply Subtype.ext; dsimp only
    have hadm : IsDyadicAdmissibleWord k
        (fun t : Fin n ↦ w.1[t.1]'(t.isLt.trans_eq w.2.1.symm)) := fun t s hst ↦
      (isMarkovAdmissibleWord_equalArcPartition_iff_dyadic k w.1).mp w.2.2
        ⟨t.1, t.isLt.trans_eq w.2.1.symm⟩ ⟨s.1, s.isLt.trans_eq w.2.1.symm⟩ hst
    rw [rightInverse_dyadicWordOfIndex hk hn hadm]
    exact List.ext_getElem (by simp [w.2.1]) fun i _ _ ↦ by simp
  right_inv idx := by
    dsimp only
    have hfun : (fun t : Fin n ↦
        (List.ofFn (dyadicWordOfIndex k n idx))[t.1]'(by rw [List.length_ofFn]; exact t.isLt)) =
        dyadicWordOfIndex k n idx := funext fun t ↦ by simp
    simp only [hfun, leftInverse_dyadicWordOfIndex hk hn idx]

lemma markovWordDyadicEquiv_def {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    markovWordDyadicEquiv hk hn =
      ⟨fun w ↦ dyadicWordIndex k hn (fun t : Fin n ↦ w.1[t.1]'(t.isLt.trans_eq w.2.1.symm)),
       fun idx ↦ ⟨List.ofFn (dyadicWordOfIndex k n idx), List.length_ofFn,
         (isMarkovAdmissibleWord_ofFn_equalArcPartition_iff k _).mpr
           (isDyadicAdmissibleWord_dyadicWordOfIndex idx)⟩,
       (markovWordDyadicEquiv hk hn).left_inv, (markovWordDyadicEquiv hk hn).right_inv⟩ := rfl

@[simp, grind =] lemma markovWordDyadicEquiv_apply {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (w : { w : List (Fin (2 ^ k)) // w.length = n ∧
      IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ k)) w }) :
    markovWordDyadicEquiv hk hn w =
      dyadicWordIndex k hn (fun t : Fin n ↦ w.1[t.1]'(t.isLt.trans_eq w.2.1.symm)) := rfl

@[simp, grind =] lemma markovWordDyadicEquiv_symm_apply {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (idx : Fin (2 ^ (k + n - 1))) :
    ((markovWordDyadicEquiv hk hn).symm idx).1 = List.ofFn (dyadicWordOfIndex k n idx) := rfl
end WordAndSequenceBridge

/-! ### Sharp mesh and admissibility witnesses -/

section SharpWitnesses
/-- The $2$-arc partition `equalArcPartition 2` has exact mesh `1 / 2`. -/
theorem partitionMesh_equalArcPartition_two : partitionMesh (equalArcPartition 2) = 1 / 2 := by
  simpa using partitionMesh_equalArcPartition (N := 2) le_rfl

/-- Sharpness for `equalArcPartition 2`: mesh exceeds every expansion scale $\xi$ of $E_2$. -/
theorem not_partitionMesh_equalArcPartition_two_le_of_isExpandingOnBalls {ξ lam : ℝ}
    (h : IsExpandingOnBalls (circleMulMap 2) ξ lam) :
    ¬ partitionMesh (equalArcPartition 2) ≤ ξ := by
  rw [partitionMesh_equalArcPartition_two]
  linarith [(isExpandingOnBalls_circleMulMap_two_iff.mp h).2.1]

/-- Sharpness for `equalArcPartition 2`: mesh is never below any expansion scale $\xi$. -/
theorem not_partitionMesh_equalArcPartition_two_lt_of_isExpandingOnBalls {ξ lam : ℝ}
    (h : IsExpandingOnBalls (circleMulMap 2) ξ lam) : ¬ partitionMesh (equalArcPartition 2) < ξ :=
  fun hlt ↦ not_partitionMesh_equalArcPartition_two_le_of_isExpandingOnBalls h hlt.le

/-- The $4$-arc partition `equalArcPartition 4` hits the closed threshold `1 / 4`. -/
theorem partitionMesh_equalArcPartition_four : partitionMesh (equalArcPartition 4) = 1 / 4 := by
  simpa using partitionMesh_equalArcPartition (N := 4) (by omega)

/-- The $8$-arc partition `equalArcPartition 8` has exact mesh `1 / 8`. -/
theorem partitionMesh_equalArcPartition_eight : partitionMesh (equalArcPartition 8) = 1 / 8 := by
  simpa using partitionMesh_equalArcPartition (N := 8) (by omega)

/-- `equalArcPartition 8` is a Markov partition for `circleMulMap 2` with mesh `< 1 / 4`. -/
theorem isExpandingMarkovPartition_equalArcPartition_eight_and_mesh_lt :
    IsExpandingMarkovPartition (circleMulMap 2) (equalArcPartition 8) ∧
      partitionMesh (equalArcPartition 8) < 1 / 4 :=
  ⟨isExpandingMarkovPartition_equalArcPartition (by omega) (by omega),
    by rw [partitionMesh_equalArcPartition_eight]; norm_num⟩

/-- Sharpness for `circleMulMap 32`: `equalArcPartition 64` hits `1 / 64`, failing `< 1 / 64`. -/
theorem not_partitionMesh_equalArcPartition_64_lt :
    ¬ partitionMesh (equalArcPartition 64) < 1 / (2 * (32 : ℝ)) := by
  rw [partitionMesh_equalArcPartition (N := 64) (by omega)]; norm_num

/-- `equalArcPartition 159` is a Markov partition for `circleMulMap 32` with mesh `< 1 / 64`. -/
theorem isExpandingMarkovPartition_equalArcPartition_159_and_mesh_lt :
    IsExpandingMarkovPartition (circleMulMap 32) (equalArcPartition 159) ∧
      partitionMesh (equalArcPartition 159) < 1 / (2 * (32 : ℝ)) :=
  ⟨isExpandingMarkovPartition_equalArcPartition (by omega) (by omega),
    (partitionMesh_equalArcPartition_lt_inv_two_mul_iff (m := 32) (by omega) (by omega)).mpr
      (by omega)⟩

/-- Positive `List`-word witness: `[0, 1]` is Markov-admissible over `Fin (2 ^ 3)`. -/
theorem isMarkovAdmissibleWord_eight_zero_one :
    IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ 3)) [(0 : Fin (2 ^ 3)), 1] := by
  rw [isMarkovAdmissibleWord_equalArcPartition_iff_dyadic]
  intro t s hst; fin_cases t <;> fin_cases s <;> simp_all

/-- Negative `List`-word witness: `[0, 2]` is not Markov-admissible over `Fin (2 ^ 3)`. -/
theorem not_isMarkovAdmissibleWord_eight_zero_two :
    ¬ IsMarkovAdmissibleWord (circleMulMap 2) (equalArcPartition (2 ^ 3))
      [(0 : Fin (2 ^ 3)), 2] := fun h ↦ by
  have h0 := (isMarkovAdmissibleWord_equalArcPartition_iff_dyadic 3 _).mp h 0 1 rfl; norm_num at h0
end SharpWitnesses

end Dynamics
