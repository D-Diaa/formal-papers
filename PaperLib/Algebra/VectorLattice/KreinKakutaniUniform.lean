module

public import PaperLib.Algebra.VectorLattice.KreinKakutani
public import PaperLib.Algebra.VectorLattice.RelativelyUniform

/-!
# Krein–Kakutani–Yosida Representation for Uniformly Complete and Dedekind Complete Vector Lattices

This module bridges the Krein–Kakutani representation (`VectorLattice.kreinKakutaniMap`) and
order-unit norm (`VectorLattice.orderUnitNorm`) of `PaperLib.Algebra.VectorLattice.KreinKakutani`
with relatively uniform completeness (`VectorLattice.IsRelUniformlyComplete`) and Dedekind
completeness (`VectorLattice.IsDedekindComplete`) from
`PaperLib.Algebra.VectorLattice.RelativelyUniform`, establishing the classical
**Krein–Kakutani–Yosida Representation Theorem** (Krein–Krein 1940, Kakutani 1941, Yosida 1941;
Luxemburg–Zaanen 1971):

1. **Order-unit norm and relatively uniform convergence**:
   - `VectorLattice.abs_le_smul_of_orderUnitNorm_lt`: `orderUnitNorm hu x < ε` implies
     `|x| ≤ ε • u`, without requiring the Archimedean property.
   - `VectorLattice.isUniformlyCauchyWithin_iff_orderUnitNorm`,
     `VectorLattice.isUniformlyCauchyWithin_iff_orderUnitNorm_le`,
     `VectorLattice.isUniformlyCauchyWithin_iff_cauchySeq_kreinKakutaniMap`,
     `VectorLattice.isUniformlyCauchyWithin_of_cauchySeq_kreinKakutaniMap`,
     `VectorLattice.isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le_geometric`, and
     `VectorLattice.isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le`: a sequence
     `x : ℕ → E` is `u`-uniformly Cauchy if and only if `kreinKakutaniMap hu ∘ x` is Cauchy in
     `C(OrderUnitSpectrum hu, ℝ)`.
   - `VectorLattice.isUniformlyConvergentWithin_iff_tendsto_orderUnitNorm`,
     `VectorLattice.isUniformlyConvergentWithin_iff_tendsto_kreinKakutaniMap`, and
     `VectorLattice.IsUniformlyConvergentWithin.tendsto_kreinKakutaniMap`: `u`-uniform convergence
     in `E` is equivalent to uniform norm convergence of images under `kreinKakutaniMap hu`.
2. **Surjectivity and bundled Riesz isomorphism under uniform completeness**:
   - `VectorLattice.kreinKakutaniMap_surjective_of_isRelUniformlyComplete`: any relatively
     uniformly complete real vector lattice with strong order unit `u` has surjective
     `kreinKakutaniMap hu`.
   - `VectorLattice.kreinKakutaniEquiv_of_isRelUniformlyComplete` (with `_def`, `_apply`,
     `toRieszHom_kreinKakutaniEquiv_of_isRelUniformlyComplete`, `_unit`, `norm_`, and the
     existential compact Hausdorff realization
     `VectorLattice.exists_rieszEquiv_continuousMap_of_isRelUniformlyComplete`):
     every relatively uniformly complete Archimedean real vector lattice with strong order unit `u`
     is Riesz isomorphic to `C(OrderUnitSpectrum hu, ℝ)` sending `u` to `1`.
3. **Yosida's strong-unit representation theorem for Dedekind complete spaces**:
   - `VectorLattice.kreinKakutaniMap_surjective_of_isDedekindComplete`,
     `VectorLattice.kreinKakutaniEquiv_of_isDedekindComplete` (with `_def`, `_apply`,
     `toRieszHom_`, `_unit`, `norm_`), and
     `VectorLattice.exists_rieszEquiv_continuousMap_of_isDedekindComplete`, plus
     `[ConditionallyCompleteLattice E]` convenience specializations
     (`kreinKakutaniMap_surjective_of_conditionallyCompleteLattice`,
     `kreinKakutaniEquiv_of_conditionallyCompleteLattice`, and
     `exists_rieszEquiv_continuousMap_of_conditionallyCompleteLattice`).
4. **Concrete examples (`ℝ` and `ℝ × ℝ`)**:
   - Real line `ℝ` with strong order unit `u = 1`
     (`VectorLattice.orderIsStrongOrderUnit_one_real`,
     `VectorLattice.isDedekindComplete_and_isStrongOrderUnit_real`, evaluation formulas, and
     singleton spectrum).
   - Product plane `ℝ × ℝ` with strong order unit `(1, 1)`
     (`VectorLattice.kreinKakutaniEquiv_realProd_fst`, `_snd`, `_unit`).

## Main declarations

- `VectorLattice.abs_le_smul_of_orderUnitNorm_lt`
- `VectorLattice.isUniformlyCauchyWithin_iff_orderUnitNorm`,
  `VectorLattice.isUniformlyCauchyWithin_iff_orderUnitNorm_le`,
  `VectorLattice.isUniformlyCauchyWithin_iff_cauchySeq_kreinKakutaniMap`,
  `VectorLattice.isUniformlyCauchyWithin_of_cauchySeq_kreinKakutaniMap`,
  `VectorLattice.isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le_geometric`,
  `VectorLattice.isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le`
- `VectorLattice.isUniformlyConvergentWithin_iff_tendsto_orderUnitNorm`,
  `VectorLattice.isUniformlyConvergentWithin_iff_tendsto_kreinKakutaniMap`,
  `VectorLattice.IsUniformlyConvergentWithin.tendsto_kreinKakutaniMap`
- `VectorLattice.kreinKakutaniMap_surjective_of_isRelUniformlyComplete`,
  `VectorLattice.kreinKakutaniEquiv_of_isRelUniformlyComplete`,
  `VectorLattice.exists_rieszEquiv_continuousMap_of_isRelUniformlyComplete`
- `VectorLattice.kreinKakutaniMap_surjective_of_isDedekindComplete`,
  `VectorLattice.kreinKakutaniEquiv_of_isDedekindComplete`,
  `VectorLattice.exists_rieszEquiv_continuousMap_of_isDedekindComplete`
- `VectorLattice.kreinKakutaniMap_surjective_of_conditionallyCompleteLattice`,
  `VectorLattice.kreinKakutaniEquiv_of_conditionallyCompleteLattice`,
  `VectorLattice.exists_rieszEquiv_continuousMap_of_conditionallyCompleteLattice`
- `VectorLattice.orderIsStrongOrderUnit_one_real`,
  `VectorLattice.isDedekindComplete_and_isStrongOrderUnit_real`,
  `VectorLattice.kreinKakutaniEquiv_real_one_apply`,
  `VectorLattice.kreinKakutaniEquiv_real_one_unit`,
  `VectorLattice.nonempty_orderUnitSpectrum_one_real`,
  `VectorLattice.subsingleton_orderUnitSpectrum_one_real`,
  `VectorLattice.kreinKakutaniEquiv_realProd_fst`,
  `VectorLattice.kreinKakutaniEquiv_realProd_snd`,
  `VectorLattice.kreinKakutaniEquiv_realProd_unit`
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Section 1: Order-Unit Norm, Cauchy Sequences, and Relatively Uniform Convergence -/

section UniformNormBridge

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

private lemma smul_le_smul_of_nonneg_right' {r s : ℝ} {u : E} (hrs : r ≤ s) (hu : 0 ≤ u) :
    r • u ≤ s • u := by
  have hsub : 0 ≤ (s - r) • u := smul_nonneg (sub_nonneg.mpr hrs) hu
  rw [sub_smul, sub_nonneg] at hsub
  exact hsub

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] in
private lemma orderUnitNormSet_nonempty' {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    {r : ℝ | 0 ≤ r ∧ |x| ≤ r • u}.Nonempty := by
  obtain ⟨n, hn⟩ := hu.2 x
  exact ⟨(n : ℝ), Nat.cast_nonneg n, by rwa [Nat.cast_smul_eq_nsmul]⟩

/-- Strict bound `orderUnitNorm hu x < ε` implies `|x| ≤ ε • u`, even without assuming the
Archimedean property. -/
theorem abs_le_smul_of_orderUnitNorm_lt {u : E} (hu : Order.IsStrongOrderUnit u) {x : E}
    {ε : ℝ} (h : orderUnitNorm hu x < ε) : |x| ≤ ε • u := by
  rw [orderUnitNorm_def] at h
  obtain ⟨r, ⟨_, hxr⟩, hrlt⟩ := exists_lt_of_csInf_lt (orderUnitNormSet_nonempty' hu x) h
  exact hxr.trans (smul_le_smul_of_nonneg_right' hrlt.le hu.nonneg)

/-- A sequence `x : ℕ → E` is `u`-uniformly Cauchy if and only if it is Cauchy in
`orderUnitNorm hu`. -/
theorem isUniformlyCauchyWithin_iff_orderUnitNorm {u : E} (hu : Order.IsStrongOrderUnit u)
    (x : ℕ → E) :
    IsUniformlyCauchyWithin x u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, orderUnitNorm hu (x m - x n) < ε := by
  refine ⟨fun ⟨_, hC⟩ ε hε ↦ ?_, fun hC ↦ ⟨hu.nonneg, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := hC (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact (orderUnitNorm_le_of_abs_le hu (half_pos hε).le (hN m hm n hn)).trans_lt
      (half_lt_self hε)
  · obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun m hm n hn ↦ abs_le_smul_of_orderUnitNorm_lt hu (hN m hm n hn)⟩

/-- In an Archimedean real vector lattice, `u`-uniform Cauchyness is equivalent to non-strict
Cauchy estimates in `orderUnitNorm hu`. -/
theorem isUniformlyCauchyWithin_iff_orderUnitNorm_le [IsArchimedeanLatticeGroup E] {u : E}
    (hu : Order.IsStrongOrderUnit u) (x : ℕ → E) :
    IsUniformlyCauchyWithin x u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, orderUnitNorm hu (x m - x n) ≤ ε := by
  refine ⟨fun ⟨_, hC⟩ ε hε ↦ ?_, fun hC ↦ ⟨hu.nonneg, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun m hm n hn ↦ (orderUnitNorm_le_iff hu hε.le).mpr (hN m hm n hn)⟩
  · obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun m hm n hn ↦ (orderUnitNorm_le_iff hu hε.le).mp (hN m hm n hn)⟩

/-- A sequence `x : ℕ → E` is `u`-uniformly Cauchy if and only if its image under
`kreinKakutaniMap hu` is Cauchy in `C(OrderUnitSpectrum hu, ℝ)`. -/
theorem isUniformlyCauchyWithin_iff_cauchySeq_kreinKakutaniMap {u : E}
    (hu : Order.IsStrongOrderUnit u) (x : ℕ → E) :
    IsUniformlyCauchyWithin x u ↔ CauchySeq (fun n ↦ kreinKakutaniMap hu (x n)) := by
  rw [isUniformlyCauchyWithin_iff_orderUnitNorm hu x, Metric.cauchySeq_iff]
  constructor
  · intro hC ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, norm_kreinKakutaniMap hu (x m - x n)]
    exact hN m hm n hn
  · intro hC ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn
    rwa [dist_eq_norm, ← map_sub, norm_kreinKakutaniMap hu (x m - x n)] at hdist

/-- If `kreinKakutaniMap hu ∘ x` is Cauchy in `C(OrderUnitSpectrum hu, ℝ)`, then `x` is
`u`-uniformly Cauchy in `E`. -/
theorem isUniformlyCauchyWithin_of_cauchySeq_kreinKakutaniMap {u : E}
    (hu : Order.IsStrongOrderUnit u) {x : ℕ → E}
    (hx : CauchySeq (fun n ↦ kreinKakutaniMap hu (x n))) :
    IsUniformlyCauchyWithin x u :=
  (isUniformlyCauchyWithin_iff_cauchySeq_kreinKakutaniMap hu x).mpr hx

/-- Geometric increment criterion: if consecutive differences under `kreinKakutaniMap hu` are
bounded by `C * r ^ k` with `r < 1`, then `x` is `u`-uniformly Cauchy. -/
theorem isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le_geometric {u : E}
    (hu : Order.IsStrongOrderUnit u) {x : ℕ → E} (r C : ℝ) (hr : r < 1)
    (hx : ∀ k : ℕ, ‖kreinKakutaniMap hu (x (k + 1)) - kreinKakutaniMap hu (x k)‖ ≤
      C * r ^ k) :
    IsUniformlyCauchyWithin x u := by
  refine isUniformlyCauchyWithin_of_cauchySeq_kreinKakutaniMap hu ?_
  refine cauchySeq_of_le_geometric r C hr fun k ↦ ?_
  rw [dist_comm, dist_eq_norm]
  exact hx k

/-- Geometric increment criterion: if consecutive differences under `kreinKakutaniMap hu` are
bounded by `(2 : ℝ)⁻¹ ^ (k + 1)`, then `x` is `u`-uniformly Cauchy. -/
theorem isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le {u : E}
    (hu : Order.IsStrongOrderUnit u) {x : ℕ → E}
    (hx : ∀ k : ℕ, ‖kreinKakutaniMap hu (x (k + 1)) - kreinKakutaniMap hu (x k)‖ ≤
      (2 : ℝ)⁻¹ ^ (k + 1)) :
    IsUniformlyCauchyWithin x u :=
  isUniformlyCauchyWithin_of_norm_kreinKakutaniMap_succ_le_geometric hu (2 : ℝ)⁻¹ (2 : ℝ)⁻¹
    (by norm_num) fun k ↦ by
      rw [← pow_succ']
      exact hx k

/-- `u`-uniform convergence of `x` to `y` is equivalent to `orderUnitNorm hu (x n - y) → 0`. -/
theorem isUniformlyConvergentWithin_iff_tendsto_orderUnitNorm {u : E}
    (hu : Order.IsStrongOrderUnit u) (x : ℕ → E) (y : E) :
    IsUniformlyConvergentWithin x y u ↔
      Filter.Tendsto (fun n ↦ orderUnitNorm hu (x n - y)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun ⟨_, hu_conv⟩ ε hε ↦ ?_, fun hT ↦ ⟨hu.nonneg, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := hu_conv (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (orderUnitNorm_nonneg hu _)]
    exact (orderUnitNorm_le_of_abs_le hu (half_pos hε).le (hN n hn)).trans_lt (half_lt_self hε)
  · obtain ⟨N, hN⟩ := hT ε hε
    refine ⟨N, fun n hn ↦ abs_le_smul_of_orderUnitNorm_lt hu ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (orderUnitNorm_nonneg hu _)] at hdist

/-- `u`-uniform convergence of `x` to `y` is equivalent to norm convergence of
`kreinKakutaniMap hu (x n)` to `kreinKakutaniMap hu y` in `C(OrderUnitSpectrum hu, ℝ)`. -/
theorem isUniformlyConvergentWithin_iff_tendsto_kreinKakutaniMap {u : E}
    (hu : Order.IsStrongOrderUnit u) (x : ℕ → E) (y : E) :
    IsUniformlyConvergentWithin x y u ↔
      Filter.Tendsto (fun n ↦ kreinKakutaniMap hu (x n)) Filter.atTop
        (nhds (kreinKakutaniMap hu y)) := by
  rw [isUniformlyConvergentWithin_iff_tendsto_orderUnitNorm hu x y,
    Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro hT ε hε
    obtain ⟨N, hN⟩ := hT ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, norm_kreinKakutaniMap hu (x n - y)]
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (orderUnitNorm_nonneg hu _)] at hdist
  · intro hT ε hε
    obtain ⟨N, hN⟩ := hT ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (orderUnitNorm_nonneg hu _)]
    have hdist := hN n hn
    rwa [dist_eq_norm, ← map_sub, norm_kreinKakutaniMap hu (x n - y)] at hdist

/-- `kreinKakutaniMap hu` maps `u`-uniform convergence in `E` to uniform convergence in
`C(OrderUnitSpectrum hu, ℝ)`. -/
theorem IsUniformlyConvergentWithin.tendsto_kreinKakutaniMap {u : E}
    (hu : Order.IsStrongOrderUnit u) {x : ℕ → E} {y : E}
    (hx : IsUniformlyConvergentWithin x y u) :
    Filter.Tendsto (fun n ↦ kreinKakutaniMap hu (x n)) Filter.atTop
      (nhds (kreinKakutaniMap hu y)) :=
  (isUniformlyConvergentWithin_iff_tendsto_kreinKakutaniMap hu x y).mp hx

/-- **Krein–Kakutani Surjectivity under Relative Uniform Completeness**: if `E` is relatively
uniformly complete and `u` is a strong order unit, then `kreinKakutaniMap hu` is surjective onto
`C(OrderUnitSpectrum hu, ℝ)`. -/
theorem kreinKakutaniMap_surjective_of_isRelUniformlyComplete {u : E}
    (hu : Order.IsStrongOrderUnit u) (hRU : IsRelUniformlyComplete E) :
    Function.Surjective (kreinKakutaniMap hu) := by
  intro f
  have hex : ∀ n : ℕ, ∃ x : E, dist (kreinKakutaniMap hu x) f < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp
      (denseRange_kreinKakutaniMap hu f) ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    exact ⟨x, by rwa [dist_comm] at hx⟩
  choose x hx using hex
  have htend : Filter.Tendsto (fun n ↦ kreinKakutaniMap hu (x n)) Filter.atTop (nhds f) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ (hx n).trans ?_⟩
    have hinv : ε⁻¹ < ((n + 1 : ℕ) : ℝ) :=
      hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    exact inv_lt_of_inv_lt₀ hε hinv
  have hCauchy : IsUniformlyCauchyWithin x u :=
    isUniformlyCauchyWithin_of_cauchySeq_kreinKakutaniMap hu htend.cauchySeq
  obtain ⟨y, hy⟩ := hRU x u hCauchy
  exact ⟨y, tendsto_nhds_unique (IsUniformlyConvergentWithin.tendsto_kreinKakutaniMap hu hy) htend⟩

end UniformNormBridge

/-! ### Section 2: Krein–Kakutani–Yosida Representation Isomorphisms -/

section RepresentationEquivs

universe u

section RelUniformlyComplete

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- **Krein–Kakutani–Yosida Representation Isomorphism** for relatively uniformly complete
Archimedean real vector lattices with a strong order unit `w`: bundles `kreinKakutaniMap hw` as a
Riesz isomorphism `RieszEquiv ℝ E C(OrderUnitSpectrum hw, ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def kreinKakutaniEquiv_of_isRelUniformlyComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hRU : IsRelUniformlyComplete E) :
    RieszEquiv ℝ E C(OrderUnitSpectrum hw, ℝ) :=
  RieszEquiv.ofBijective (kreinKakutaniMap hw)
    ⟨kreinKakutaniMap_injective hw, kreinKakutaniMap_surjective_of_isRelUniformlyComplete hw hRU⟩

/-- Definitional unfolding of `VectorLattice.kreinKakutaniEquiv_of_isRelUniformlyComplete`. -/
lemma kreinKakutaniEquiv_of_isRelUniformlyComplete_def {w : E} (hw : Order.IsStrongOrderUnit w)
    (hRU : IsRelUniformlyComplete E) :
    kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU =
      RieszEquiv.ofBijective (kreinKakutaniMap hw)
        ⟨kreinKakutaniMap_injective hw,
          kreinKakutaniMap_surjective_of_isRelUniformlyComplete hw hRU⟩ := by rfl

/-- Evaluating `kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU` at `x` yields
`kreinKakutaniMap hw x`. -/
@[simp, grind =]
lemma kreinKakutaniEquiv_of_isRelUniformlyComplete_apply {w : E}
    (hw : Order.IsStrongOrderUnit w) (hRU : IsRelUniformlyComplete E) (x : E) :
    kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU x = kreinKakutaniMap hw x := by rfl

/-- Viewing `kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU` as a `RieszHom` recovers
`kreinKakutaniMap hw`. -/
@[simp, grind =]
lemma toRieszHom_kreinKakutaniEquiv_of_isRelUniformlyComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hRU : IsRelUniformlyComplete E) :
    (kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU).toRieszHom =
      kreinKakutaniMap hw := by rfl

/-- `kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU` sends the strong unit `w` to `1`. -/
theorem kreinKakutaniEquiv_of_isRelUniformlyComplete_unit {w : E}
    (hw : Order.IsStrongOrderUnit w) (hRU : IsRelUniformlyComplete E) :
    kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU w = 1 := by
  rw [kreinKakutaniEquiv_of_isRelUniformlyComplete_apply, kreinKakutaniMap_unit hw]

/-- `kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU` is isometric for `orderUnitNorm hw`. -/
theorem norm_kreinKakutaniEquiv_of_isRelUniformlyComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hRU : IsRelUniformlyComplete E) (x : E) :
    ‖kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU x‖ = orderUnitNorm hw x := by
  rw [kreinKakutaniEquiv_of_isRelUniformlyComplete_apply, norm_kreinKakutaniMap hw x]

/-- Every relatively uniformly complete Archimedean real vector lattice with a strong order unit
`w` is Riesz isomorphic to `C(X, ℝ)` for a compact Hausdorff space `X`, sending `w` to `1`. -/
theorem exists_rieszEquiv_continuousMap_of_isRelUniformlyComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hRU : IsRelUniformlyComplete E) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (φ : RieszEquiv ℝ E C(X, ℝ)), φ w = 1 :=
  ⟨OrderUnitSpectrum hw, inferInstance, inferInstance, inferInstance,
    kreinKakutaniEquiv_of_isRelUniformlyComplete hw hRU,
    kreinKakutaniEquiv_of_isRelUniformlyComplete_unit hw hRU⟩

end RelUniformlyComplete

section DedekindComplete

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- **Yosida's Surjectivity Theorem**: in a Dedekind complete real vector lattice with strong
order unit `w`, `kreinKakutaniMap hw` is surjective onto `C(OrderUnitSpectrum hw, ℝ)`. -/
theorem kreinKakutaniMap_surjective_of_isDedekindComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) :
    Function.Surjective (kreinKakutaniMap hw) :=
  kreinKakutaniMap_surjective_of_isRelUniformlyComplete hw
    (IsDedekindComplete.isRelUniformlyComplete hD)

/-- **Yosida's Strong-Unit Representation Theorem**: every Dedekind complete real vector lattice
with strong order unit `w` is Riesz isomorphic to `C(OrderUnitSpectrum hw, ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def kreinKakutaniEquiv_of_isDedekindComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) :
    RieszEquiv ℝ E C(OrderUnitSpectrum hw, ℝ) :=
  let _ : IsArchimedeanLatticeGroup E := IsDedekindComplete.isArchimedeanLatticeGroup hD
  kreinKakutaniEquiv_of_isRelUniformlyComplete hw (IsDedekindComplete.isRelUniformlyComplete hD)

/-- Definitional unfolding of `VectorLattice.kreinKakutaniEquiv_of_isDedekindComplete`. -/
lemma kreinKakutaniEquiv_of_isDedekindComplete_def {w : E} (hw : Order.IsStrongOrderUnit w)
    (hD : IsDedekindComplete E) :
    kreinKakutaniEquiv_of_isDedekindComplete hw hD =
      let _ : IsArchimedeanLatticeGroup E := IsDedekindComplete.isArchimedeanLatticeGroup hD
      kreinKakutaniEquiv_of_isRelUniformlyComplete hw
        (IsDedekindComplete.isRelUniformlyComplete hD) := by rfl

/-- Evaluating `kreinKakutaniEquiv_of_isDedekindComplete hw hD` at `x` yields
`kreinKakutaniMap hw x`. -/
@[simp, grind =]
lemma kreinKakutaniEquiv_of_isDedekindComplete_apply {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) (x : E) :
    kreinKakutaniEquiv_of_isDedekindComplete hw hD x = kreinKakutaniMap hw x := by rfl

/-- Viewing `kreinKakutaniEquiv_of_isDedekindComplete hw hD` as a `RieszHom` recovers
`kreinKakutaniMap hw`. -/
@[simp, grind =]
lemma toRieszHom_kreinKakutaniEquiv_of_isDedekindComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) :
    (kreinKakutaniEquiv_of_isDedekindComplete hw hD).toRieszHom = kreinKakutaniMap hw := by rfl

/-- `kreinKakutaniEquiv_of_isDedekindComplete hw hD` sends the strong unit `w` to `1`. -/
theorem kreinKakutaniEquiv_of_isDedekindComplete_unit {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) :
    kreinKakutaniEquiv_of_isDedekindComplete hw hD w = 1 := by
  rw [kreinKakutaniEquiv_of_isDedekindComplete_apply, kreinKakutaniMap_unit hw]

/-- `kreinKakutaniEquiv_of_isDedekindComplete hw hD` is isometric for `orderUnitNorm hw`. -/
theorem norm_kreinKakutaniEquiv_of_isDedekindComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) (x : E) :
    ‖kreinKakutaniEquiv_of_isDedekindComplete hw hD x‖ = orderUnitNorm hw x := by
  rw [kreinKakutaniEquiv_of_isDedekindComplete_apply, norm_kreinKakutaniMap hw x]

/-- **Yosida's Existence Theorem**: every Dedekind complete real vector lattice with strong order
unit `w` is Riesz isomorphic to `C(X, ℝ)` for some compact Hausdorff space `X`, sending `w` to `1`.
-/
theorem exists_rieszEquiv_continuousMap_of_isDedekindComplete {w : E}
    (hw : Order.IsStrongOrderUnit w) (hD : IsDedekindComplete E) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (φ : RieszEquiv ℝ E C(X, ℝ)), φ w = 1 :=
  ⟨OrderUnitSpectrum hw, inferInstance, inferInstance, inferInstance,
    kreinKakutaniEquiv_of_isDedekindComplete hw hD,
    kreinKakutaniEquiv_of_isDedekindComplete_unit hw hD⟩

end DedekindComplete

section ConditionallyComplete

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Convenience version of `kreinKakutaniMap_surjective_of_isDedekindComplete` for
`[ConditionallyCompleteLattice E]`. -/
theorem kreinKakutaniMap_surjective_of_conditionallyCompleteLattice {w : E}
    (hw : Order.IsStrongOrderUnit w) :
    Function.Surjective (kreinKakutaniMap hw) :=
  kreinKakutaniMap_surjective_of_isDedekindComplete hw inferInstance

/-- Convenience version of `kreinKakutaniEquiv_of_isDedekindComplete` for
`[ConditionallyCompleteLattice E]`. -/
@[nolint defsWithUnderscore]
noncomputable def kreinKakutaniEquiv_of_conditionallyCompleteLattice {w : E}
    (hw : Order.IsStrongOrderUnit w) :
    RieszEquiv ℝ E C(OrderUnitSpectrum hw, ℝ) :=
  kreinKakutaniEquiv_of_isDedekindComplete hw inferInstance

/-- Definitional unfolding of `VectorLattice.kreinKakutaniEquiv_of_conditionallyCompleteLattice`. -/
lemma kreinKakutaniEquiv_of_conditionallyCompleteLattice_def {w : E}
    (hw : Order.IsStrongOrderUnit w) :
    kreinKakutaniEquiv_of_conditionallyCompleteLattice hw =
      kreinKakutaniEquiv_of_isDedekindComplete hw inferInstance := by rfl

/-- Evaluating `kreinKakutaniEquiv_of_conditionallyCompleteLattice hw` at `x` yields
`kreinKakutaniMap hw x`. -/
@[simp, grind =]
lemma kreinKakutaniEquiv_of_conditionallyCompleteLattice_apply {w : E}
    (hw : Order.IsStrongOrderUnit w) (x : E) :
    kreinKakutaniEquiv_of_conditionallyCompleteLattice hw x = kreinKakutaniMap hw x := by rfl

/-- Viewing `kreinKakutaniEquiv_of_conditionallyCompleteLattice hw` as a `RieszHom` recovers
`kreinKakutaniMap hw`. -/
@[simp, grind =]
lemma toRieszHom_kreinKakutaniEquiv_of_conditionallyCompleteLattice {w : E}
    (hw : Order.IsStrongOrderUnit w) :
    (kreinKakutaniEquiv_of_conditionallyCompleteLattice hw).toRieszHom =
      kreinKakutaniMap hw := by rfl

/-- `kreinKakutaniEquiv_of_conditionallyCompleteLattice hw` sends `w` to `1`. -/
theorem kreinKakutaniEquiv_of_conditionallyCompleteLattice_unit {w : E}
    (hw : Order.IsStrongOrderUnit w) :
    kreinKakutaniEquiv_of_conditionallyCompleteLattice hw w = 1 := by
  rw [kreinKakutaniEquiv_of_conditionallyCompleteLattice_apply, kreinKakutaniMap_unit hw]

/-- `kreinKakutaniEquiv_of_conditionallyCompleteLattice hw` is isometric for
`orderUnitNorm hw`. -/
theorem norm_kreinKakutaniEquiv_of_conditionallyCompleteLattice {w : E}
    (hw : Order.IsStrongOrderUnit w) (x : E) :
    ‖kreinKakutaniEquiv_of_conditionallyCompleteLattice hw x‖ = orderUnitNorm hw x := by
  rw [kreinKakutaniEquiv_of_conditionallyCompleteLattice_apply, norm_kreinKakutaniMap hw x]

/-- Convenience version of `exists_rieszEquiv_continuousMap_of_isDedekindComplete` for
`[ConditionallyCompleteLattice E]`. -/
theorem exists_rieszEquiv_continuousMap_of_conditionallyCompleteLattice {w : E}
    (hw : Order.IsStrongOrderUnit w) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (φ : RieszEquiv ℝ E C(X, ℝ)), φ w = 1 :=
  exists_rieszEquiv_continuousMap_of_isDedekindComplete hw inferInstance

end ConditionallyComplete

end RepresentationEquivs

/-! ### Section 3: Concrete Examples (`ℝ` and `ℝ × ℝ`) -/

section Examples

/-- In `ℝ`, `1` is a strong order unit (`Order.IsStrongOrderUnit`). -/
theorem orderIsStrongOrderUnit_one_real : Order.IsStrongOrderUnit (1 : ℝ) := by
  refine ⟨zero_le_one, fun x ↦ ⟨⌈|x|⌉₊, ?_⟩⟩
  change |x| ≤ ⌈|x|⌉₊ • (1 : ℝ)
  rw [nsmul_eq_mul, mul_one]
  exact Nat.le_ceil |x|

/-- On `ℝ`, Dedekind completeness holds and `1` is a strong order unit. -/
theorem isDedekindComplete_and_isStrongOrderUnit_real :
    IsDedekindComplete ℝ ∧ Order.IsStrongOrderUnit (1 : ℝ) :=
  ⟨isDedekindComplete_real, orderIsStrongOrderUnit_one_real⟩

/-- On `(ℝ, 1)`, the Yosida representation isomorphism sends `x : ℝ` to the constant function
`x`. -/
theorem kreinKakutaniEquiv_real_one_apply (x : ℝ)
    (φ : OrderUnitSpectrum orderIsStrongOrderUnit_one_real) :
    kreinKakutaniEquiv_of_conditionallyCompleteLattice orderIsStrongOrderUnit_one_real x φ = x := by
  rw [kreinKakutaniEquiv_of_conditionallyCompleteLattice_apply, kreinKakutaniMap_apply]
  calc φ x = φ (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = x * φ (1 : ℝ) := φ.map_smul x 1
    _ = x := by rw [φ.map_unit, mul_one]

/-- On `(ℝ, 1)`, the Yosida representation isomorphism maps `1` to `1`. -/
theorem kreinKakutaniEquiv_real_one_unit :
    kreinKakutaniEquiv_of_conditionallyCompleteLattice orderIsStrongOrderUnit_one_real
      (1 : ℝ) = 1 :=
  kreinKakutaniEquiv_of_conditionallyCompleteLattice_unit orderIsStrongOrderUnit_one_real

/-- The order-unit spectrum of `(ℝ, 1)` is nonempty. -/
theorem nonempty_orderUnitSpectrum_one_real :
    Nonempty (OrderUnitSpectrum orderIsStrongOrderUnit_one_real) :=
  nonempty_orderUnitSpectrum orderIsStrongOrderUnit_one_real

/-- Every character on `(ℝ, 1)` is the identity `x ↦ x`, so `OrderUnitSpectrum` is a
subsingleton. -/
theorem subsingleton_orderUnitSpectrum_one_real :
    Subsingleton (OrderUnitSpectrum orderIsStrongOrderUnit_one_real) := by
  refine ⟨fun φ ψ ↦ OrderUnitSpectrum.ext fun x ↦ ?_⟩
  calc φ x = φ (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = x * φ 1 := φ.map_smul x 1
    _ = x * ψ 1 := by rw [φ.map_unit, ψ.map_unit]
    _ = ψ (x • (1 : ℝ)) := (ψ.map_smul x 1).symm
    _ = ψ x := by rw [smul_eq_mul, mul_one]

/-- On `(ℝ × ℝ, (1, 1))`, the Yosida representation isomorphism evaluates `p` at
`fstOrderUnitSpectrum` to `p.1`. -/
theorem kreinKakutaniEquiv_realProd_fst (p : ℝ × ℝ) :
    kreinKakutaniEquiv_of_isDedekindComplete isStrongOrderUnit_one_one_realProd
      isDedekindComplete_real_prod p fstOrderUnitSpectrum = p.1 := by
  rw [kreinKakutaniEquiv_of_isDedekindComplete_apply, kreinKakutaniMap_apply,
    fstOrderUnitSpectrum_apply]

/-- On `(ℝ × ℝ, (1, 1))`, the Yosida representation isomorphism evaluates `p` at
`sndOrderUnitSpectrum` to `p.2`. -/
theorem kreinKakutaniEquiv_realProd_snd (p : ℝ × ℝ) :
    kreinKakutaniEquiv_of_isDedekindComplete isStrongOrderUnit_one_one_realProd
      isDedekindComplete_real_prod p sndOrderUnitSpectrum = p.2 := by
  rw [kreinKakutaniEquiv_of_isDedekindComplete_apply, kreinKakutaniMap_apply,
    sndOrderUnitSpectrum_apply]

/-- On `(ℝ × ℝ, (1, 1))`, the Yosida representation isomorphism sends `(1, 1)` to `1`. -/
theorem kreinKakutaniEquiv_realProd_unit :
    kreinKakutaniEquiv_of_isDedekindComplete isStrongOrderUnit_one_one_realProd
      isDedekindComplete_real_prod ((1 : ℝ), (1 : ℝ)) = 1 :=
  kreinKakutaniEquiv_of_isDedekindComplete_unit isStrongOrderUnit_one_one_realProd
    isDedekindComplete_real_prod

end Examples

end VectorLattice
