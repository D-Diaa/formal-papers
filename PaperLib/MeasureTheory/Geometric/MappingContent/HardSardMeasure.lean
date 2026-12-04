module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.MeasureTheory.Geometric.MappingContent.LowerBound
import PaperLib.MeasureTheory.Geometric.MappingContent.SeminormSVD
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Hard Sard Measure Comparability and Low-Rank Seminorm Cube Estimates

This module establishes unconditional geometric measure theory estimates for $(n, m)$-mapping
content, Hard Sard sets, and low-rank seminorm approximations under standard Lean axioms:

1. **Ambient Euclidean Hausdorff measure versus Hausdorff content**
   (`PaperLib.MeasureTheory.hausdorffMeasure_le_two_pow_mul_hausdorffContent`): in
   `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), the ambient `d`-dimensional Hausdorff measure satisfies
   $\mathcal{H}^d(S) \le 2^d\,\mathcal{H}^d_\infty(S)$ for every subset $S \subseteq \mathbb{R}^d$.
2. **Dyadic generation upper bound and Lebesgue-measure comparison for mapping content**
   (`PaperLib.MeasureTheory.hausdorffContent_mul_side_le_sqrt_pow_mul_volume`,
   `PaperLib.MeasureTheory.mappingContent_closedUnitCube_le_sum_level`,
   `PaperLib.MeasureTheory.mappingContent_le_sqrt_pow_mul_volume`): for any $1$-Lipschitz map
   $f \colon [0, 1]^{n+m} \to Y$ (`n ≥ 1`) and subset $E \subseteq [0, 1]^{n+m}$, outer regularity
   of Lebesgue measure yields
   $\mathcal{H}^{n,m}_\infty(f, E) \le (\sqrt{n+m})^n\,\mathcal{L}^{n+m}(E)$.
3. **Hard Sard Hausdorff-measure and mapping-content comparability**
   (`PaperLib.MeasureTheory.hardSard_hausdorffMeasure_comparable`): David--Schul (2023,
   *Trans. Amer. Math. Soc.* **376**, Lemma 3.5) — on any $C_{\mathrm{Lip}}$-Hard Sard set
   $E \subseteq [0, 1]^{n+m}$ of a $1$-Lipschitz map $f \colon [0, 1]^{n+m} \to Y$ (`n ≥ 1`,
   $C_{\mathrm{Lip}} \ge 1$), $\mathcal{H}^{n+m}(E)$ and $\mathcal{H}^{n,m}_\infty(f, E)$ are
   comparable up to positive constants depending only on $n$, $m$, and $C_{\mathrm{Lip}}$.
4. **Low-rank seminorm cube mapping-content bound**
   (`PaperLib.MeasureTheory.hausdorffContent_mul_side_le_of_not_coercive`): if a $1$-Lipschitz map
   $f$ is approximated on a dyadic cube $Q$ by a seminorm $N$ that fails $c$-coercivity on every
   $n$-dimensional subspace ($0 < c \le 1$), singular-value slabbing along the top $n - 1$ right
   singular vectors yields
   $\mathcal{H}^n_\infty(f(Q))\,\mathrm{side}(Q)^m \le C(n, m)\,c\,\mathcal{L}^{n+m}(Q)$.
5. **Base-case $n = 0$ dyadic versus arbitrary-cover comparability**
   (`PaperLib.MeasureTheory.mappingContent_zero_left_le_mul_arbMappingContent`): for any map
   $f \colon [0, 1]^m \to Y$ and $A \subseteq [0, 1]^m$,
   $\mathcal{H}^{0,m}_\infty(f, A) \le 6^m\,\hat{\mathcal{H}}^{0,m}_\infty(f, A)$.

## Main results

- `PaperLib.MeasureTheory.hausdorffMeasure_le_two_pow_mul_hausdorffContent`.
- `PaperLib.MeasureTheory.hausdorffContent_mul_side_le_sqrt_pow_mul_volume`,
  `PaperLib.MeasureTheory.mappingContent_closedUnitCube_le_sum_level`,
  `PaperLib.MeasureTheory.mappingContent_le_sqrt_pow_mul_volume`.
- `PaperLib.MeasureTheory.hardSard_hausdorffMeasure_comparable`.
- `PaperLib.MeasureTheory.hausdorffContent_mul_side_le_of_not_coercive`.
- `PaperLib.MeasureTheory.mappingContent_zero_left_le_mul_arbMappingContent`.

## References

- G. C. David and R. Schul, *Quantitative decompositions of Lipschitz mappings into metric
  spaces*, *Trans. Amer. Math. Soc.* **376** (2023), doi:10.1090/tran/8930.
- J. Azzam and R. Schul, *Hard Sard: quantitative implicit function and extension theorems for
  Lipschitz maps*, *Geom. Funct. Anal.* **22** (2012), doi:10.1007/s00039-012-0189-0.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge Univ. Press (1995), doi:10.1017/cbo9780511623813.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Part 1: Ambient Euclidean Hausdorff Measure vs. Hausdorff Content -/

section AmbientHausdorffContent

private lemma hausdorffMeasure_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    μH[(d : ℝ)] (closedBall x r) = ENNReal.ofReal (2 * r) ^ (d : ℝ) := by
  let α : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d
  have hα0 : α ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero d
  have hαtop : α ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top d
  have hvol1 : volume (closedBall x r) = α * μH[(d : ℝ)] (closedBall x r) := by
    rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul]
  have hvol2 : volume (closedBall x r) = α * ENNReal.ofReal (2 * r) ^ (d : ℝ) :=
    EuclideanSpace.volume_closedBall_eq_div_mul x hr
  exact (ENNReal.mul_right_inj hα0 hαtop).mp (hvol1.symm.trans hvol2)

private lemma hausdorffMeasure_le_two_pow_mul_ediam {d : ℕ} (hd : 1 ≤ d)
    (T : Set (EuclideanSpace ℝ (Fin d))) :
    μH[(d : ℝ)] T ≤ (2 : ℝ≥0∞) ^ d * (⨆ _ : T.Nonempty, ediam T ^ (d : ℝ)) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [iSup_pos hne]
    obtain ⟨x₀, hx₀⟩ := hne
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    by_cases htop : ediam T = ⊤
    · rw [htop, ENNReal.top_rpow_of_pos hd_pos, ENNReal.mul_top (pow_ne_zero d two_ne_zero)]
      exact le_top
    · let r : ℝ := (ediam T).toReal
      have hr : 0 ≤ r := ENNReal.toReal_nonneg
      have hsub : T ⊆ closedBall x₀ r := fun y hy ↦ by
        rw [mem_closedBall]
        have hed : edist y x₀ ≤ ENNReal.ofReal r := by
          rw [ENNReal.ofReal_toReal htop]
          exact edist_le_ediam_of_mem hy hx₀
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_ofReal_iff hr).mp hed
      calc μH[(d : ℝ)] T
          ≤ μH[(d : ℝ)] (closedBall x₀ r) := measure_mono hsub
        _ = ENNReal.ofReal (2 * r) ^ (d : ℝ) := hausdorffMeasure_closedBall_eq x₀ hr
        _ = (2 * ENNReal.ofReal r) ^ (d : ℝ) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ = (2 : ℝ≥0∞) ^ d * ediam T ^ (d : ℝ) := by
              rw [ENNReal.ofReal_toReal htop, ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg d),
                ENNReal.rpow_natCast]

/-- In `EuclideanSpace ℝ (Fin d)` with `d ≥ 1`, the ambient `d`-dimensional Hausdorff measure of
every subset `S` is bounded above by `2 ^ d * hausdorffContent d S`. -/
theorem hausdorffMeasure_le_two_pow_mul_hausdorffContent {d : ℕ} (hd : 1 ≤ d)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    μH[(d : ℝ)] S ≤ (2 : ℝ≥0∞) ^ d * hausdorffContent (d : ℝ) S := by
  have h2_zero : (2 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have h2_top : (2 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hausdorffContent_def, ENNReal.mul_iInf_of_ne h2_zero h2_top]
  refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h2_zero h2_top]
  refine le_iInf fun ht ↦ ?_
  calc μH[(d : ℝ)] S
      ≤ μH[(d : ℝ)] (⋃ k, t k) := measure_mono ht
    _ ≤ ∑' k, μH[(d : ℝ)] (t k) := measure_iUnion_le t
    _ ≤ ∑' k, (2 : ℝ≥0∞) ^ d * (⨆ _ : (t k).Nonempty, ediam (t k) ^ (d : ℝ)) :=
          tsum_le_tsum fun k ↦ hausdorffMeasure_le_two_pow_mul_ediam hd (t k)
    _ = (2 : ℝ≥0∞) ^ d * ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ (d : ℝ) :=
          ENNReal.tsum_mul_left

end AmbientHausdorffContent

/-! ### Part 2: Dyadic Generation Cover and Lebesgue Volume Upper Bound -/

section VolumeUpperBound

private lemma volume_interior_closedSet {d : ℕ} (Q : UnitDyadicCube d) :
    volume (interior (UnitDyadicCube.closedSet Q)) = volume (UnitDyadicCube.closedSet Q) := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦
    Ioo ((Q.coord i : ℝ) * UnitDyadicCube.side Q)
      (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q)
  have hpre : interior (UnitDyadicCube.closedSet Q) = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' S := by
    rw [UnitDyadicCube.interior_closedSet Q]
    ext x
    simp only [S, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo]
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hS.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Ioo]
  have hdiff : ∀ i : Fin d,
      (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q) -
        ((Q.coord i : ℝ) * UnitDyadicCube.side Q) = UnitDyadicCube.side Q :=
    fun _ ↦ by ring
  simp_rw [hdiff]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (UnitDyadicCube.side_nonneg Q), ← UnitDyadicCube.volume_closedSet Q]

private lemma mem_dyadicCube_of_level {d : ℕ} (l : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedUnitCube d) :
    ∃ c : Fin d → Fin (2 ^ l), x ∈ UnitDyadicCube.closedSet (UnitDyadicCube.mk l c) := by
  have h2l_pos : 0 < 2 ^ l := by positivity
  have h2l_one : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
  let step : ℝ := (2 : ℝ) ^ (-(l : ℤ))
  have hstep_pos : 0 < step := by positivity
  have hstep_pow : (2 : ℝ) ^ l * step = 1 := by
    dsimp only [step]
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  let c : Fin d → Fin (2 ^ l) := fun i ↦
    ⟨min (2 ^ l - 1) ⌊x i / step⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  refine ⟨c, fun i ↦ ?_⟩
  have hxi := hx i
  have hx_nn : 0 ≤ x i / step := div_nonneg hxi.1 hstep_pos.le
  rw [UnitDyadicCube.side_def]
  change ((min (2 ^ l - 1) ⌊x i / step⌋₊ : ℕ) : ℝ) * step ≤ x i ∧
    x i ≤ (((min (2 ^ l - 1) ⌊x i / step⌋₊ : ℕ) + 1 : ℝ)) * step
  rcases le_or_gt (2 ^ l - 1) ⌊x i / step⌋₊ with htop | hlt
  · rw [min_eq_left htop]
    have htop_r : ((2 ^ l - 1 : ℕ) : ℝ) ≤ (⌊x i / step⌋₊ : ℝ) := by exact_mod_cast htop
    have hfl_le : (⌊x i / step⌋₊ : ℝ) * step ≤ x i := by
      simpa [div_mul_cancel₀ _ hstep_pos.ne'] using
        mul_le_mul_of_nonneg_right (Nat.floor_le hx_nn) hstep_pos.le
    refine ⟨(mul_le_mul_of_nonneg_right htop_r hstep_pos.le).trans hfl_le, ?_⟩
    have hsum_2l : ((2 ^ l - 1 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ l := by
      exact_mod_cast Nat.sub_add_cancel h2l_one
    rw [hsum_2l, hstep_pow]
    exact hxi.2
  · rw [min_eq_right hlt.le]
    have hfl1 : (⌊x i / step⌋₊ : ℝ) * step ≤ x i := by
      simpa [div_mul_cancel₀ _ hstep_pos.ne'] using
        mul_le_mul_of_nonneg_right (Nat.floor_le hx_nn) hstep_pos.le
    have hfl2 : x i ≤ ((⌊x i / step⌋₊ : ℝ) + 1) * step := by
      simpa [div_mul_cancel₀ _ hstep_pos.ne'] using
        mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (x i / step)).le hstep_pos.le
    exact ⟨hfl1, hfl2⟩

/-- For any `1`-Lipschitz map `f` on `closedUnitCube (n + m)` and any dyadic cube `Q`,
`hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *`
`(ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m`
is at most `(√(n + m)) ^ n * volume (UnitDyadicCube.closedSet Q)`. -/
theorem hausdorffContent_mul_side_le_sqrt_pow_mul_volume {n m : ℕ} {Y : Type*}
    [EMetricSpace Y] {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m))) (Q : UnitDyadicCube (n + m)) :
    hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
        (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m ≤
      (ENNReal.ofReal (Real.sqrt (n + m : ℕ))) ^ n * volume (UnitDyadicCube.closedSet Q) := by
  have hcov : f '' UnitDyadicCube.closedSet Q ⊆
      ⋃ _i ∈ ({0} : Finset ℕ), f '' UnitDyadicCube.closedSet Q := fun _ hy ↦ by
    simp [hy]
  have hH_le : hausdorffContent n (f '' UnitDyadicCube.closedSet Q) ≤
      (ediam (f '' UnitDyadicCube.closedSet Q)) ^ n := by
    refine (hausdorffContent_le_sum_finset (n : ℝ) (I := ({0} : Finset ℕ))
      (U := fun _ ↦ f '' UnitDyadicCube.closedSet Q) hcov).trans ?_
    simp only [Finset.sum_singleton]
    exact iSup_le fun _ ↦ by rw [ENNReal.rpow_natCast]
  have hdiam_f : ediam (f '' UnitDyadicCube.closedSet Q) ≤
      ENNReal.ofReal (Real.sqrt (n + m : ℕ)) * ENNReal.ofReal (UnitDyadicCube.side Q) := by
    have h1 : ediam (f '' UnitDyadicCube.closedSet Q) ≤ ediam (UnitDyadicCube.closedSet Q) := by
      refine ediam_le ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hf (UnitDyadicCube.closedSet_subset_closedUnitCube Q hx)
        (UnitDyadicCube.closedSet_subset_closedUnitCube Q hy)).trans
        (by simpa using edist_le_ediam_of_mem hx hy)
    exact h1.trans
      ((UnitDyadicCube.ediam_closedSet_le Q).trans_eq (ENNReal.ofReal_mul (Real.sqrt_nonneg _)))
  calc hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
          (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m
      ≤ (ediam (f '' UnitDyadicCube.closedSet Q)) ^ n *
          (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m := by gcongr
    _ ≤ (ENNReal.ofReal (Real.sqrt (n + m : ℕ)) * ENNReal.ofReal (UnitDyadicCube.side Q)) ^ n *
          (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m := by gcongr
    _ = (ENNReal.ofReal (Real.sqrt (n + m : ℕ))) ^ n *
          ((ENNReal.ofReal (UnitDyadicCube.side Q)) ^ n *
            (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m) := by
          rw [mul_pow, mul_assoc]
    _ = (ENNReal.ofReal (Real.sqrt (n + m : ℕ))) ^ n * volume (UnitDyadicCube.closedSet Q) := by
          rw [← pow_add, UnitDyadicCube.volume_closedSet Q,
            ENNReal.ofReal_pow (UnitDyadicCube.side_nonneg Q)]

/-- Upper bound on `mappingContent n m f (closedUnitCube (n + m))` from the uniform dyadic
generation `l : ℕ`. -/
theorem mappingContent_closedUnitCube_le_sum_level (n m l : ℕ) {Y : Type*}
    [EMetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y) :
    mappingContent n m f (closedUnitCube (n + m)) ≤
      ∑ c : Fin (n + m) → Fin (2 ^ l),
        hausdorffContent n (f '' UnitDyadicCube.closedSet (UnitDyadicCube.mk l c)) *
          (ENNReal.ofReal (UnitDyadicCube.side (UnitDyadicCube.mk l c))) ^ m := by
  classical
  let 𝒞 : Set (UnitDyadicCube (n + m)) := Set.range (UnitDyadicCube.mk l)
  have hdisj : UnitDyadicCube.IsAlmostDisjoint 𝒞 := by
    rintro Q₁ ⟨c₁, rfl⟩ Q₂ ⟨c₂, rfl⟩ hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hnot
    obtain ⟨x, hx₁, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr hnot
    have heq := UnitDyadicCube.eq_of_level_eq_of_inter_nonempty (Q := ⟨l, c₁⟩) (R := ⟨l, c₂⟩) rfl
      ⟨x, UnitDyadicCube.interior_closedSet_subset_toSet _ hx₁,
        UnitDyadicCube.interior_closedSet_subset_toSet _ hx₂⟩
    exact hne heq
  have hcov : closedUnitCube (n + m) ⊆ ⋃ Q ∈ 𝒞, UnitDyadicCube.closedSet Q := fun x hx ↦ by
    obtain ⟨c, hc⟩ := mem_dyadicCube_of_level l hx
    exact mem_iUnion₂.mpr ⟨⟨l, c⟩, ⟨c, rfl⟩, hc⟩
  refine (mappingContent_le_tsum f hdisj hcov).trans_eq ?_
  let e : (Fin (n + m) → Fin (2 ^ l)) ≃ 𝒞 :=
    Equiv.ofInjective (UnitDyadicCube.mk l) fun c₁ c₂ h ↦ by injection h
  rw [← Equiv.tsum_eq e, tsum_fintype]
  rfl

/-- For `n ≥ 1`, any `1`-Lipschitz map `f` on `closedUnitCube (n + m)`, and any subset
`E ⊆ closedUnitCube (n + m)`, the `(n, m)`-mapping content is bounded by
`(√(n + m)) ^ n * volume E`. -/
theorem mappingContent_le_sqrt_pow_mul_volume {n m : ℕ} (hn : 1 ≤ n) {Y : Type*}
    [EMetricSpace Y] {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))} (hE : E ⊆ closedUnitCube (n + m)) :
    mappingContent n m f E ≤
      (ENNReal.ofReal (Real.sqrt (n + m : ℕ))) ^ n * volume E := by
  classical
  let d : ℕ := n + m
  have hd_pos : (0 : ℝ) < (d : ℕ) := by exact_mod_cast (show 0 < d by omega)
  have hsqrt_pos : 0 < Real.sqrt (d : ℕ) := Real.sqrt_pos.mpr hd_pos
  let K : ℝ≥0∞ := (ENNReal.ofReal (Real.sqrt (n + m : ℕ))) ^ n
  have hK_zero : K ≠ 0 := pow_ne_zero n (ENNReal.ofReal_pos.mpr hsqrt_pos).ne'
  have hK_top : K ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let η : ℝ≥0∞ := (ε : ℝ≥0∞) / K
  have hη_zero : η ≠ 0 := (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hK_top).ne'
  obtain ⟨U, hEU, hU_open, hU_vol⟩ :=
    Set.exists_isOpen_le_add E (volume : Measure (EuclideanSpace ℝ (Fin d))) hη_zero
  let 𝒞₀ : Set (UnitDyadicCube d) := {Q | UnitDyadicCube.closedSet Q ⊆ U}
  have hcov₀ : E ⊆ ⋃ Q ∈ 𝒞₀, UnitDyadicCube.closedSet Q := fun x hxE ↦ by
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x (hEU hxE)
    have hpow_ex : ∃ l : ℕ, Real.sqrt d * (2 : ℝ) ^ (-(l : ℤ)) < r := by
      have hlim : Tendsto (fun l : ℕ ↦ Real.sqrt d * ((2 : ℝ)⁻¹) ^ l) atTop
          (𝓝 (Real.sqrt d * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [mul_zero] at hlim
      have hlim' : Tendsto (fun l : ℕ ↦ Real.sqrt d * (2 : ℝ) ^ (-(l : ℤ))) atTop (𝓝 0) :=
        hlim.congr fun l ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
      exact (hlim'.eventually (gt_mem_nhds hr_pos)).exists
    obtain ⟨l, hl⟩ := hpow_ex
    obtain ⟨c, hxQ⟩ := mem_dyadicCube_of_level l (hE hxE)
    let Q : UnitDyadicCube d := ⟨l, c⟩
    have hQU : UnitDyadicCube.closedSet Q ⊆ U := fun y hyQ ↦ hball <| by
      rw [mem_ball]
      have hed : edist y x ≤ ENNReal.ofReal (Real.sqrt d * UnitDyadicCube.side Q) :=
        (edist_le_ediam_of_mem hyQ hxQ).trans (UnitDyadicCube.ediam_closedSet_le Q)
      rw [edist_dist] at hed
      exact ((ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.sqrt_nonneg _) (UnitDyadicCube.side_nonneg Q))).mp hed).trans_lt
        (by rwa [UnitDyadicCube.side_def])
    exact mem_iUnion₂.mpr ⟨Q, hQU, hxQ⟩
  obtain ⟨ℳ, hℳ_sub, hℳ_disj, hℳ_cov⟩ :=
    UnitDyadicCube.exists_isAlmostDisjoint_subset_cover 𝒞₀
  have hvol_sum : (∑' Q : ℳ, volume (UnitDyadicCube.closedSet Q.1)) ≤ volume U := by
    have hdisj_int :
        Pairwise fun Q₁ Q₂ : ℳ ↦
          Disjoint (interior (UnitDyadicCube.closedSet Q₁.1))
            (interior (UnitDyadicCube.closedSet Q₂.1)) :=
      fun Q₁ Q₂ hne ↦ hℳ_disj Q₁.2 Q₂.2 fun h ↦ hne (Subtype.ext h)
    have hmeas_int : ∀ Q : ℳ, MeasurableSet (interior (UnitDyadicCube.closedSet Q.1)) :=
      fun _ ↦ isOpen_interior.measurableSet
    calc (∑' Q : ℳ, volume (UnitDyadicCube.closedSet Q.1))
        = ∑' Q : ℳ, volume (interior (UnitDyadicCube.closedSet Q.1)) :=
          tsum_congr fun Q ↦ (volume_interior_closedSet Q.1).symm
      _ = volume (⋃ Q : ℳ, interior (UnitDyadicCube.closedSet Q.1)) :=
          (measure_iUnion hdisj_int hmeas_int).symm
      _ ≤ volume U := measure_mono (iUnion_subset fun Q ↦
          interior_subset.trans (hℳ_sub Q.2))
  calc mappingContent n m f E
      ≤ ∑' Q : ℳ, hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
            (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m :=
        mappingContent_le_tsum f hℳ_disj (hcov₀.trans hℳ_cov)
    _ ≤ ∑' Q : ℳ, K * volume (UnitDyadicCube.closedSet Q.1) :=
        tsum_le_tsum fun Q ↦ hausdorffContent_mul_side_le_sqrt_pow_mul_volume hf Q.1
    _ = K * ∑' Q : ℳ, volume (UnitDyadicCube.closedSet Q.1) := ENNReal.tsum_mul_left
    _ ≤ K * volume U := mul_le_mul_of_nonneg_left hvol_sum zero_le
    _ ≤ K * (volume E + η) := mul_le_mul_of_nonneg_left hU_vol zero_le
    _ = K * volume E + K * η := mul_add K (volume E) η
    _ = K * volume E + ε := by rw [ENNReal.mul_div_cancel hK_zero hK_top]

end VolumeUpperBound

/-! ### Part 3: Hard Sard Measure–Content Comparability (David–Schul Lemma 3.5) -/

section HardSardComparable

universe u

private lemma hardSard_dist_le {n m : ℕ} {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y} {CLip : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))}
    (hp : IsHardSardPairWith n m f CLip E g) {x y : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ E) (hy : y ∈ E) :
    dist x y ≤ (CLip : ℝ) ^ 2 *
      max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) := by
  rcases hp with ⟨_, _, hgsym, _, _, hanti⟩
  let p : g '' E := ⟨g x, mem_image_of_mem g hx⟩
  let q : g '' E := ⟨g y, mem_image_of_mem g hy⟩
  have h1 : dist x y ≤ (CLip : ℝ) * dist p.1 q.1 := by
    have h := hgsym.dist_le_mul (g x) (g y)
    simpa [p, q] using h
  have h2 : dist p.1 q.1 ≤ (CLip : ℝ) *
      max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) := by
    have h := hanti.le_mul_dist p q
    simpa [Subtype.dist_eq, Prod.dist_eq, p, q] using h
  calc dist x y
      ≤ (CLip : ℝ) * ((CLip : ℝ) *
          max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y)))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 CLip.coe_nonneg)
    _ = (CLip : ℝ) ^ 2 *
          max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) := by
        ring

private lemma hausdorffContent_empty_eq {X : Type*} [EMetricSpace X] (s : ℝ) :
    hausdorffContent s (∅ : Set X) = 0 :=
  le_antisymm ((iInf₂_le (fun _ : ℕ ↦ (∅ : Set X)) (by simp)).trans (by simp)) zero_le

private lemma hausdorffContent_inter_cube_le_of_hardSardPair {n m : ℕ} (hn : 1 ≤ n)
    {CLip : ℝ≥0} (hC : 1 ≤ CLip) {Y : Type u} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    {E : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {g : EuclideanSpace ℝ (Fin (n + m)) ≃ₜ EuclideanSpace ℝ (Fin (n + m))}
    (hp : IsHardSardPairWith n m f CLip E g) (Q : UnitDyadicCube (n + m)) :
    hausdorffContent ((n + m : ℕ) : ℝ) (E ∩ UnitDyadicCube.closedSet Q) ≤
      ENNReal.ofReal ((4 * (CLip : ℝ) * Real.sqrt (n + m : ℕ)) ^ m *
        ((CLip : ℝ) ^ 2 * Real.sqrt (n + m : ℕ)) ^ (n + m)) *
        (hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
          (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m) := by
  classical
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have _hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd1)
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  have _hC_pos : (0 : ℝ) < CLip := zero_lt_one.trans_le hC_ge1
  let s : ℝ := UnitDyadicCube.side Q
  have hs_pos : 0 < s := UnitDyadicCube.side_pos Q
  let B : ℝ := (4 * (CLip : ℝ) * Real.sqrt (n + m : ℕ)) ^ m *
    ((CLip : ℝ) ^ 2 * Real.sqrt (n + m : ℕ)) ^ (n + m)
  have hB_pos : 0 < B := by positivity
  rcases (E ∩ UnitDyadicCube.closedSet Q).eq_empty_or_nonempty with hemp | ⟨x₀, _, hx₀Q⟩
  · rw [hemp, hausdorffContent_empty_eq]
    exact zero_le
  have hB_ne0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB_pos).ne'
  have hsm_top : (ENNReal.ofReal s) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hsm_ne0 : (ENNReal.ofReal s) ^ m ≠ 0 :=
    pow_ne_zero m (ENNReal.ofReal_pos.mpr hs_pos).ne'
  let factor : ℝ≥0∞ := (ENNReal.ofReal s) ^ m * ENNReal.ofReal B
  have hrhs_eq : ENNReal.ofReal B *
      (hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
        (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m) =
      factor * hausdorffContent n (f '' UnitDyadicCube.closedSet Q) := by
    dsimp only [factor, s]; ac_rfl
  rw [hrhs_eq]
  have hf_ne0 : factor ≠ 0 := mul_ne_zero hsm_ne0 hB_ne0
  have hf_top : factor ≠ ⊤ := ENNReal.mul_ne_top hsm_top ENNReal.ofReal_ne_top
  rw [hausdorffContent_def (n : ℝ), ENNReal.mul_iInf_of_ne hf_ne0 hf_top]
  refine le_iInf fun U ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hf_ne0 hf_top]
  refine le_iInf fun hU_cov ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let ε' : ℝ≥0∞ := (ε : ℝ≥0∞) / factor
  have hε'_ne0 : ε' ≠ 0 := (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hf_top).ne'
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable hε'_ne0 ℕ
  let V : ℕ → Set Y := fun j ↦ U j ∩ f '' (E ∩ UnitDyadicCube.closedSet Q)
  let y₀ : EuclideanSpace ℝ (Fin m) := splitRight n m (g x₀)
  have hcoord_shift : ∀ x ∈ E ∩ UnitDyadicCube.closedSet Q, ∀ i : Fin m,
      0 ≤ splitRight n m (g x) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s ∧
      splitRight n m (g x) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s ≤
        2 * (CLip : ℝ) * Real.sqrt d * s := by
    intro x ⟨_, hxQ⟩ i
    have hdist_x : dist x x₀ ≤ Real.sqrt d * s := by
      have hed := (edist_le_ediam_of_mem hxQ hx₀Q).trans (UnitDyadicCube.ediam_closedSet_le Q)
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    have hdist_sr : dist (splitRight n m (g x)) y₀ ≤ (CLip : ℝ) * (Real.sqrt d * s) := by
      have h1 : dist (splitRight n m (g x)) y₀ ≤ dist (g x) (g x₀) := by
        simpa [y₀] using (lipschitzWith_splitRight n m).dist_le_mul (g x) (g x₀)
      exact h1.trans ((hp.2.1.dist_le_mul x x₀).trans
        (mul_le_mul_of_nonneg_left hdist_x CLip.coe_nonneg))
    have hcoord : |splitRight n m (g x) i - y₀ i| ≤ (CLip : ℝ) * Real.sqrt d * s := by
      have hc := PiLp.norm_apply_le (splitRight n m (g x) - y₀) i
      have hle : |splitRight n m (g x) i - y₀ i| ≤ dist (splitRight n m (g x)) y₀ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using hc
      exact hle.trans (by linarith)
    have habs := abs_le.mp hcoord
    exact ⟨by linarith, by linarith⟩
  have hpiece : ∀ j : ℕ,
      hausdorffContent (d : ℝ) {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j} ≤
        factor * ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) := by
    intro j
    rcases (V j).eq_empty_or_nonempty with hVj_emp | hVj_ne
    · have hemp_j : {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j} = ∅ := by
        ext x; simp [hVj_emp]
      rw [hemp_j, hausdorffContent_empty_eq]
      exact zero_le
    have hUj_ne : (U j).Nonempty := hVj_ne.mono inter_subset_left
    have hVj_diam : ediam (V j) ≤ ENNReal.ofReal (Real.sqrt d * s) := by
      have hsub : V j ⊆ f '' UnitDyadicCube.closedSet Q :=
        inter_subset_right.trans (image_mono inter_subset_right)
      have hfQ : ediam (f '' UnitDyadicCube.closedSet Q) ≤ ediam (UnitDyadicCube.closedSet Q) := by
        refine ediam_le ?_
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (hf (UnitDyadicCube.closedSet_subset_closedUnitCube Q ha)
          (UnitDyadicCube.closedSet_subset_closedUnitCube Q hb)).trans
          (by simpa using edist_le_ediam_of_mem ha hb)
      exact (ediam_mono hsub).trans (hfQ.trans (UnitDyadicCube.ediam_closedSet_le Q))
    have hVj_fin : ediam (V j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVj_diam
    let D_j : ℝ := (ediam (V j)).toReal
    have hDj_nn : 0 ≤ D_j := ENNReal.toReal_nonneg
    have hDj_le : D_j ≤ Real.sqrt d * s := by
      have h1 := hVj_diam
      rw [← ENNReal.ofReal_toReal hVj_fin] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.sqrt d * s ∧ (D_j + δ) ^ n ≤ D_j ^ n + (η j : ℝ) := by
      have hcont : Continuous (fun t : ℝ ↦ (D_j + t) ^ n) :=
        (continuous_const.add continuous_id).pow n
      have hlim := hcont.tendsto 0
      rw [add_zero] at hlim
      have hlt : D_j ^ n < D_j ^ n + (η j : ℝ) :=
        lt_add_of_pos_right _ (NNReal.coe_pos.mpr (hη_pos j))
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.1 hlim).2 _ hlt)
      let δ : ℝ := min (ρ / 2) (Real.sqrt d * s)
      have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (by positivity)
      refine ⟨δ, hδ_pos, min_le_right _ _, ?_⟩
      have hdist : dist δ 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
      exact (hρ hdist).le
    obtain ⟨δ_j, hδ_pos, hδ_le, hδ_pow⟩ := hδ_ex
    let r_j : ℝ := D_j + δ_j
    have hr_pos : 0 < r_j := by positivity
    have _hr_le : r_j ≤ 2 * Real.sqrt d * s := by dsimp [r_j]; linarith
    let K_j : ℕ := ⌊2 * (CLip : ℝ) * Real.sqrt d * s / r_j⌋₊ + 1
    have hKj_le : (K_j : ℝ) ≤ 4 * (CLip : ℝ) * Real.sqrt d * s / r_j := by
      have ht_ge1 : 1 ≤ 2 * (CLip : ℝ) * Real.sqrt d * s / r_j := by
        rw [one_le_div hr_pos]
        nlinarith [hs_pos, hsqrt_ge1, hC_ge1]
      have hfl : (⌊2 * (CLip : ℝ) * Real.sqrt d * s / r_j⌋₊ : ℝ) ≤
          2 * (CLip : ℝ) * Real.sqrt d * s / r_j := Nat.floor_le (by positivity)
      have htwo : 4 * (CLip : ℝ) * Real.sqrt d * s / r_j =
          2 * (2 * (CLip : ℝ) * Real.sqrt d * s / r_j) := by ring
      dsimp only [K_j]
      push_cast
      linarith
    let piece : (Fin m → Fin K_j) → Set (EuclideanSpace ℝ (Fin d)) := fun α ↦
      {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j ∧ ∀ i : Fin m,
        ⌊(splitRight n m (g x) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s) / r_j⌋₊ = (α i : ℕ)}
    have hcov_j : {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j} ⊆
        ⋃ α ∈ (Finset.univ : Finset (Fin m → Fin K_j)), piece α := by
      intro x ⟨hxEQ, hfx⟩
      let α : Fin m → Fin K_j := fun i ↦
        ⟨⌊(splitRight n m (g x) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s) / r_j⌋₊, by
          have hbd := (hcoord_shift x hxEQ i).2
          have hdiv : (splitRight n m (g x) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s) / r_j ≤
              2 * (CLip : ℝ) * Real.sqrt d * s / r_j :=
            div_le_div_of_nonneg_right hbd hr_pos.le
          exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩
      exact mem_iUnion₂.mpr ⟨α, Finset.mem_univ α, hxEQ, hfx, fun _ ↦ rfl⟩
    have hdiam_piece : ∀ α : Fin m → Fin K_j,
        ediam (piece α) ≤ ENNReal.ofReal ((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) := by
      intro α
      refine Metric.ediam_le_of_forall_dist_le fun x ⟨hxEQ, hfxV, hαx⟩ y ⟨hyEQ, hfyV, hαy⟩ ↦ ?_
      have hdf : dist (f x) (f y) ≤ r_j := by
        have hed : edist (f x) (f y) ≤ ENNReal.ofReal D_j := by
          rw [ENNReal.ofReal_toReal hVj_fin]
          exact edist_le_ediam_of_mem hfxV hfyV
        rw [edist_dist] at hed
        exact ((ENNReal.ofReal_le_ofReal_iff hDj_nn).mp hed).trans (by dsimp [r_j]; linarith)
      have hdsr : dist (splitRight n m (g x)) (splitRight n m (g y)) ≤ Real.sqrt d * r_j := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin m, dist (splitRight n m (g x) i) (splitRight n m (g y) i) ^ 2 ≤
            (d : ℝ) * r_j ^ 2 := by
          calc ∑ i : Fin m, dist (splitRight n m (g x) i) (splitRight n m (g y) i) ^ 2
              ≤ ∑ _i : Fin m, r_j ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.dist_eq]
                set ux := (splitRight n m (g x) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s) / r_j
                set uy := (splitRight n m (g y) i - y₀ i + (CLip : ℝ) * Real.sqrt d * s) / r_j
                have hux0 : 0 ≤ ux := div_nonneg (hcoord_shift x hxEQ i).1 hr_pos.le
                have huy0 : 0 ≤ uy := div_nonneg (hcoord_shift y hyEQ i).1 hr_pos.le
                have hflx1 := Nat.floor_le hux0
                have hflx2 := Nat.lt_floor_add_one ux
                have hfly1 := Nat.floor_le huy0
                have hfly2 := Nat.lt_floor_add_one uy
                have heq_fl : (⌊ux⌋₊ : ℝ) = (⌊uy⌋₊ : ℝ) := by
                  exact_mod_cast (hαx i).trans (hαy i).symm
                have habs_u : |ux - uy| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                have hdiff_eq : splitRight n m (g x) i - splitRight n m (g y) i =
                    (ux - uy) * r_j := by
                  dsimp only [ux, uy]; field_simp [hr_pos.ne']; ring
                have habs_sr : |splitRight n m (g x) i - splitRight n m (g y) i| ≤ r_j := by
                  rw [hdiff_eq, abs_mul, abs_of_pos hr_pos]
                  nlinarith
                exact sq_le_sq' (by linarith [abs_nonneg (splitRight n m (g x) i -
                  splitRight n m (g y) i)]) habs_sr
            _ = (m : ℝ) * r_j ^ 2 := by simp
            _ ≤ (d : ℝ) * r_j ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ d by omega)) (sq_nonneg _)
        calc Real.sqrt (∑ i : Fin m, dist (splitRight n m (g x) i) (splitRight n m (g y) i) ^ 2)
            ≤ Real.sqrt ((d : ℝ) * r_j ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt d * r_j := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr_pos.le]
      have hmax : max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) ≤
          Real.sqrt d * r_j :=
        max_le (hdf.trans (by nlinarith [hsqrt_ge1, hr_pos])) hdsr
      calc dist x y
          ≤ (CLip : ℝ) ^ 2 *
              max (dist (f x) (f y)) (dist (splitRight n m (g x)) (splitRight n m (g y))) :=
            hardSard_dist_le hp hxEQ.1 hyEQ.1
        _ ≤ (CLip : ℝ) ^ 2 * (Real.sqrt d * r_j) :=
            mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
        _ = (CLip : ℝ) ^ 2 * Real.sqrt d * r_j := by ring
    have hsum_fin := hausdorffContent_le_sum_finset (d : ℝ)
      (I := (Finset.univ : Finset (Fin m → Fin K_j))) (U := piece) hcov_j
    have hterm_le : ∀ α : Fin m → Fin K_j,
        (⨆ _ : (piece α).Nonempty, ediam (piece α) ^ (d : ℝ)) ≤
          ENNReal.ofReal (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d) := fun α ↦
      iSup_le fun _ ↦ by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
        exact pow_le_pow_left' (hdiam_piece α) d
    have hreal_alg : ((K_j : ℝ) ^ m) * (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d) ≤
        s ^ m * B * r_j ^ n := by
      have hKm : (K_j : ℝ) ^ m ≤ (4 * (CLip : ℝ) * Real.sqrt d * s / r_j) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg K_j) hKj_le m
      calc ((K_j : ℝ) ^ m) * (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d)
          ≤ (4 * (CLip : ℝ) * Real.sqrt d * s / r_j) ^ m *
              (((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d * r_j ^ d) := by
            rw [mul_pow ((CLip : ℝ) ^ 2 * Real.sqrt d) r_j d]
            exact mul_le_mul_of_nonneg_right hKm (by positivity)
        _ = s ^ m * B * (r_j ^ (n + m) / r_j ^ m) := by
            dsimp only [B, d]
            rw [div_pow, mul_pow (4 * (CLip : ℝ) * Real.sqrt (n + m : ℕ)) s m]
            ring
        _ = s ^ m * B * r_j ^ n := by
            rw [pow_add r_j n m, mul_div_cancel_right₀ _ (pow_ne_zero m hr_pos.ne')]
    have hrn_le : ENNReal.ofReal (r_j ^ n) ≤
        (⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j := by
      calc ENNReal.ofReal (r_j ^ n)
          ≤ ENNReal.ofReal (D_j ^ n + (η j : ℝ)) := ENNReal.ofReal_le_ofReal hδ_pow
        _ = ENNReal.ofReal (D_j ^ n) + η j := by
            rw [ENNReal.ofReal_add (pow_nonneg hDj_nn n) (NNReal.coe_nonneg _),
              ENNReal.ofReal_coe_nnreal]
        _ = ediam (V j) ^ (n : ℝ) + η j := by
            rw [ENNReal.ofReal_pow hDj_nn, ENNReal.ofReal_toReal hVj_fin, ENNReal.rpow_natCast]
        _ ≤ (⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j := by
            rw [iSup_pos hUj_ne]
            exact add_le_add_left
              (ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) (Nat.cast_nonneg n)) _
    calc hausdorffContent (d : ℝ) {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j}
        ≤ ∑ α : Fin m → Fin K_j,
            ⨆ _ : (piece α).Nonempty, ediam (piece α) ^ (d : ℝ) := hsum_fin
      _ ≤ ∑ _α : Fin m → Fin K_j,
            ENNReal.ofReal (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d) :=
          Finset.sum_le_sum fun α _ ↦ hterm_le α
      _ = ENNReal.ofReal (((K_j : ℝ) ^ m) * (((CLip : ℝ) ^ 2 * Real.sqrt d * r_j) ^ d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          push_cast; rfl
      _ ≤ ENNReal.ofReal (s ^ m * B * r_j ^ n) := ENNReal.ofReal_le_ofReal hreal_alg
      _ = factor * ENNReal.ofReal (r_j ^ n) := by
          dsimp only [factor]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hs_pos.le]
      _ ≤ factor * ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) :=
          mul_le_mul_of_nonneg_left hrn_le zero_le
  have hcov_all :
      E ∩ UnitDyadicCube.closedSet Q ⊆
        ⋃ j, {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j} := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hU_cov ⟨x, hx.2, rfl⟩)
    exact mem_iUnion.mpr ⟨j, hx, hj, ⟨x, hx, rfl⟩⟩
  calc hausdorffContent (d : ℝ) (E ∩ UnitDyadicCube.closedSet Q)
      ≤ hausdorffContent (d : ℝ)
          (⋃ j, {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j}) :=
        hausdorffContent_mono (d : ℝ) hcov_all
    _ ≤ ∑' j, hausdorffContent (d : ℝ) {x ∈ E ∩ UnitDyadicCube.closedSet Q | f x ∈ V j} :=
        hausdorffContent_iUnion_le (d : ℝ) _
    _ ≤ ∑' j, factor * ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) :=
        tsum_le_tsum hpiece
    _ = factor * ∑' j, ((⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + η j) :=
        ENNReal.tsum_mul_left
    _ = factor * ((∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + ∑' j, (η j : ℝ≥0∞)) := by
        rw [tsum_add]
    _ ≤ factor * ((∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + ε') :=
        mul_le_mul_of_nonneg_left (add_le_add_right hη_sum.le _) zero_le
    _ = factor * (∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ (n : ℝ)) + ε := by
        rw [mul_add, ENNReal.mul_div_cancel hf_ne0 hf_top]

/-- **David–Schul Hard Sard Measure–Content Comparability** (David–Schul 2023, *Trans. Amer. Math.
Soc.* 376, Lemma 3.5): for `n ≥ 1` and `CLip ≥ 1`, on any `CLip`-Hard Sard set `E` of a
`1`-Lipschitz map `f : [0, 1]^{n+m} → Y`, the `(n + m)`-dimensional Hausdorff measure `μH[n + m] E`
is comparable to `mappingContent n m f E` up to positive constants depending only on `n`, `m`, and
`CLip`. -/
theorem hardSard_hausdorffMeasure_comparable {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (CLip : ℝ≥0) (hC : 1 ≤ CLip) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y),
        LipschitzOnWith 1 f (closedUnitCube (n + m)) →
        ∀ E : Set (EuclideanSpace ℝ (Fin (n + m))),
          IsHardSardSetWith n m f CLip E →
          ENNReal.ofReal c₁ * mappingContent n m f E ≤ μH[((n + m : ℕ) : ℝ)] E ∧
          μH[((n + m : ℕ) : ℝ)] E ≤ ENNReal.ofReal c₂ * mappingContent n m f E := by
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have _hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hC_ge1 : (1 : ℝ) ≤ CLip := by exact_mod_cast hC
  have _hC_pos : (0 : ℝ) < CLip := zero_lt_one.trans_le hC_ge1
  let α : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d
  have hα0 : α ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero d
  have hαtop : α ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top d
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  let c₁_raw : ℝ := ((Real.sqrt d) ^ n * α.toReal)⁻¹
  have hc₁_raw_pos : 0 < c₁_raw := by positivity
  let c₂ : ℝ := (2 : ℝ) ^ d * ((4 * (CLip : ℝ) * Real.sqrt d) ^ m *
    ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d)
  have hc₂_pos : 0 < c₂ := by positivity
  let c₁ : ℝ := min c₁_raw c₂
  refine ⟨c₁, c₂, lt_min hc₁_raw_pos hc₂_pos, min_le_right _ _, ?_⟩
  intro Y _ f hf E ⟨g, hp⟩
  constructor
  · have hmc_le := mappingContent_le_sqrt_pow_mul_volume hn hf hp.1
    have hvol_eq : volume E = α * μH[(d : ℝ)] E := by
      rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul]
    have hc₁_le : c₁ ≤ c₁_raw := min_le_left _ _
    have hprod_one : ENNReal.ofReal c₁_raw * ((ENNReal.ofReal (Real.sqrt d)) ^ n * α) = 1 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_toReal hαtop,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc₁_raw_pos.le]
      have hne : (Real.sqrt d) ^ n * α.toReal ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, ENNReal.ofReal_one]
    calc ENNReal.ofReal c₁ * mappingContent n m f E
        ≤ ENNReal.ofReal c₁_raw * mappingContent n m f E :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc₁_le) zero_le
      _ ≤ ENNReal.ofReal c₁_raw * ((ENNReal.ofReal (Real.sqrt d)) ^ n * volume E) :=
          mul_le_mul_of_nonneg_left hmc_le zero_le
      _ = (ENNReal.ofReal c₁_raw * ((ENNReal.ofReal (Real.sqrt d)) ^ n * α)) * μH[(d : ℝ)] E := by
          rw [hvol_eq]; ac_rfl
      _ = μH[(d : ℝ)] E := by rw [hprod_one, one_mul]
  · have hc₂_zero : ENNReal.ofReal c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₂_pos).ne'
    have hc₂_top : ENNReal.ofReal c₂ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mappingContent_def, ENNReal.mul_iInf_of_ne hc₂_zero hc₂_top]
    refine le_iInf fun 𝒞 ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc₂_zero hc₂_top]
    refine le_iInf fun _ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc₂_zero hc₂_top]
    refine le_iInf fun hcov ↦ ?_
    have hE_cov : E ⊆ ⋃ Q : 𝒞, E ∩ UnitDyadicCube.closedSet Q.1 := fun x hxE ↦ by
      obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov hxE)
      exact mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxE, hxQ⟩
    calc μH[(d : ℝ)] E
        ≤ μH[(d : ℝ)] (⋃ Q : 𝒞, E ∩ UnitDyadicCube.closedSet Q.1) := measure_mono hE_cov
      _ ≤ ∑' Q : 𝒞, μH[(d : ℝ)] (E ∩ UnitDyadicCube.closedSet Q.1) := measure_iUnion_le _
      _ ≤ ∑' Q : 𝒞, ENNReal.ofReal c₂ *
            (hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
              (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m) := by
          refine tsum_le_tsum fun Q ↦ ?_
          have h1 :=
            hausdorffMeasure_le_two_pow_mul_hausdorffContent hd1
              (E ∩ UnitDyadicCube.closedSet Q.1)
          have h2 := hausdorffContent_inter_cube_le_of_hardSardPair hn hC hf hp Q.1
          calc μH[(d : ℝ)] (E ∩ UnitDyadicCube.closedSet Q.1)
              ≤ (2 : ℝ≥0∞) ^ d *
                  hausdorffContent (d : ℝ) (E ∩ UnitDyadicCube.closedSet Q.1) := h1
            _ ≤ (2 : ℝ≥0∞) ^ d *
                  (ENNReal.ofReal ((4 * (CLip : ℝ) * Real.sqrt d) ^ m *
                    ((CLip : ℝ) ^ 2 * Real.sqrt d) ^ d) *
                  (hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
                    (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m)) :=
                mul_le_mul_of_nonneg_left h2 zero_le
            _ = ENNReal.ofReal c₂ *
                  (hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
                    (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m) := by
                rw [← mul_assoc]
                congr 1
                dsimp only [c₂]
                rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d),
                  ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal c₂ *
            ∑' Q : 𝒞, hausdorffContent n (f '' UnitDyadicCube.closedSet Q.1) *
              (ENNReal.ofReal (UnitDyadicCube.side Q.1)) ^ m :=
          ENNReal.tsum_mul_left

end HardSardComparable

/-! ### Part 4: Low-Rank Seminorm Cube Mapping-Content Bound -/

section LowRankSeminormBound

private lemma seminorm_sum_le {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (v : ι → E) :
    N (∑ i ∈ s, v i) ≤ ∑ i ∈ s, N (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih _)

/-- **Low-Rank Seminorm Cube Bound**: if `1 ≤ n`, `0 < c ≤ 1`, `f` is `1`-Lipschitz on
`closedUnitCube (n + m)`, and `N` is a seminorm on `ℝ^{n+m}` satisfying
`|dist (f x) (f y) - N (x - y)| ≤ 3 * c * UnitDyadicCube.side Q` on `UnitDyadicCube.closedSet Q`
while failing `c`-coercivity on every `n`-dimensional subspace `P`, then
`hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *`
`(ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m` is bounded by
`((3 * √(n + m)) ^ (n - 1) * (8 * (n + m) + 3) ^ n * c) *`
`volume (UnitDyadicCube.closedSet Q)`. -/
theorem hausdorffContent_mul_side_le_of_not_coercive {n m : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1) {Y : Type*} [MetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (n + m)) → Y}
    (hf : LipschitzOnWith 1 f (closedUnitCube (n + m)))
    (Q : UnitDyadicCube (n + m)) (N : Seminorm ℝ (EuclideanSpace ℝ (Fin (n + m))))
    (happrox : ∀ x ∈ UnitDyadicCube.closedSet Q, ∀ y ∈ UnitDyadicCube.closedSet Q,
      |dist (f x) (f y) - N (x - y)| ≤ 3 * c * UnitDyadicCube.side Q)
    (hnot_coerc : ¬ ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m))),
      Module.finrank ℝ P = n ∧ ∀ v ∈ P, c * ‖v‖ ≤ N v) :
    hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
        (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m ≤
      ENNReal.ofReal ((3 * Real.sqrt (n + m : ℕ)) ^ (n - 1) *
        (8 * (n + m : ℕ) + 3) ^ n * c) * volume (UnitDyadicCube.closedSet Q) := by
  classical
  let d : ℕ := n + m
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd1)
  let s : ℝ := UnitDyadicCube.side Q
  have hs_pos : 0 < s := UnitDyadicCube.side_pos Q
  let E := EuclideanSpace ℝ (Fin d)
  have hN_unit : ∀ u : E, ‖u‖ = 1 → N u ≤ 7 := fun u hu ↦ by
    let y : E := UnitDyadicCube.center Q + (s / 2) • u
    have hyQ : y ∈ UnitDyadicCube.closedSet Q := fun k ↦ by
      have hk : |u k| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u k
      have hprod : |(s / 2) * u k| ≤ s / 2 := by
        rw [abs_mul, abs_of_pos (half_pos hs_pos)]; nlinarith
      have habs := abs_le.mp hprod
      change (Q.coord k : ℝ) * s ≤ UnitDyadicCube.center Q k + (s / 2) * u k ∧
        UnitDyadicCube.center Q k + (s / 2) * u k ≤ ((Q.coord k : ℕ) + 1 : ℝ) * s
      simp only [UnitDyadicCube.center_apply, s]
      exact ⟨by linarith, by linarith⟩
    have happ :=
      (abs_le.mp (happrox y hyQ (UnitDyadicCube.center Q)
        (UnitDyadicCube.center_mem_closedSet Q))).1
    have hsub : y - UnitDyadicCube.center Q = (s / 2) • u := by simp [y]
    have hNu : N (y - UnitDyadicCube.center Q) = (s / 2) * N u := by
      rw [hsub, map_smul_eq_mul, Real.norm_of_nonneg (half_pos hs_pos).le]
    have hdf : dist (f y) (f (UnitDyadicCube.center Q)) ≤ s / 2 := by
      have h1 : dist (f y) (f (UnitDyadicCube.center Q)) ≤ dist y (UnitDyadicCube.center Q) := by
        simpa using hf.dist_le_mul y (UnitDyadicCube.closedSet_subset_closedUnitCube Q hyQ)
          (UnitDyadicCube.center Q)
          (UnitDyadicCube.closedSet_subset_closedUnitCube Q (UnitDyadicCube.center_mem_closedSet Q))
      have h2 : dist y (UnitDyadicCube.center Q) = s / 2 := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (half_pos hs_pos).le, hu, mul_one]
      exact h1.trans_eq h2
    have hcs : c * s ≤ s := mul_le_of_le_one_left hs_pos.le hc_le1
    have hmul_le : (s / 2) * N u ≤ (s / 2) * 7 := by dsimp only [s] at *; linarith
    exact le_of_mul_le_mul_left hmul_le (half_pos hs_pos)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  obtain ⟨A, hA⟩ := PaperLib.Seminorm.exists_linearMap_norm_equiv N
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := A.rightSingularBasis
  have hσ_lt : A.singularValues (n - 1) < c * Real.sqrt d := by
    by_contra hge
    push Not at hge
    let S_top : Finset (Fin (Module.finrank ℝ E)) :=
      Finset.univ.filter fun i ↦ (i : ℕ) ≤ n - 1
    let P₀ : Submodule ℝ E := b₀.spanIndices (S_top : Set _)
    have hcard : S_top.card = n := by
      have hbij : S_top = Finset.Iic ⟨n - 1, by rw [hfin]; omega⟩ := by
        ext i; simp [S_top, Fin.le_def]
      rw [hbij, Fin.card_Iic]
      change (n - 1) + 1 = n
      omega
    have hP₀_dim : Module.finrank ℝ P₀ = n := by
      rw [b₀.finrank_spanIndices S_top, hcard]
    refine hnot_coerc ⟨P₀, hP₀_dim, fun v hv ↦ ?_⟩
    have hv' : v ∈ A.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n - 1} := by
      convert hv using 2
      ext i
      simp only [S_top, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have h1 : (c * Real.sqrt d) * ‖v‖ ≤ ‖A v‖ :=
      (mul_le_mul_of_nonneg_right hge (norm_nonneg v)).trans
        (A.singularValues_mul_norm_le_norm_apply hv')
    have h2 : ‖A v‖ ≤ Real.sqrt d * N v := by
      have h := (hA v).2
      rwa [hfin] at h
    have h3 : Real.sqrt d * (c * ‖v‖) ≤ Real.sqrt d * N v := by linarith
    exact le_of_mul_le_mul_left h3 hsqrt_pos
  let eFin : Fin (Module.finrank ℝ E) ≃ Fin d := finCongr hfin
  let b : OrthonormalBasis (Fin d) ℝ E := b₀.reindex eFin
  let K : ℕ := ⌊2 * Real.sqrt d / c⌋₊ + 1
  have hK_le : (K : ℝ) ≤ 3 * Real.sqrt d / c := by
    have h1 : 1 ≤ Real.sqrt d / c := (one_le_div hc_pos).mpr (hc_le1.trans hsqrt_ge1)
    have hfl : (⌊2 * Real.sqrt d / c⌋₊ : ℝ) ≤ 2 * Real.sqrt d / c :=
      Nat.floor_le (by positivity)
    have hthree : 3 * Real.sqrt d / c = 2 * Real.sqrt d / c + Real.sqrt d / c := by ring
    dsimp only [K]; push_cast; linarith
  let uCoord : E → Fin d → ℝ := fun z i ↦ b.repr (z - UnitDyadicCube.center Q) i + Real.sqrt d * s
  have huCoord_bd : ∀ z ∈ UnitDyadicCube.closedSet Q, ∀ i : Fin d,
      0 ≤ uCoord z i ∧ uCoord z i ≤ 2 * Real.sqrt d * s := fun z hz i ↦ by
    have hdz : ‖z - UnitDyadicCube.center Q‖ ≤ Real.sqrt d * s := by
      rw [← dist_eq_norm]
      have hed :=
        (edist_le_ediam_of_mem hz (UnitDyadicCube.center_mem_closedSet Q)).trans
          (UnitDyadicCube.ediam_closedSet_le Q)
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
    have hrepr : |b.repr (z - UnitDyadicCube.center Q) i| ≤ Real.sqrt d * s := by
      have h1 := PiLp.norm_apply_le (b.repr (z - UnitDyadicCube.center Q)) i
      rw [b.repr.norm_map, Real.norm_eq_abs] at h1
      exact h1.trans hdz
    have habs := abs_le.mp hrepr
    dsimp only [uCoord]
    exact ⟨by linarith, by linarith⟩
  let slab : (Fin (n - 1) → Fin K) → Set E := fun α ↦
    {z ∈ UnitDyadicCube.closedSet Q | ∀ j : Fin (n - 1),
      ⌊uCoord z ⟨j.1, by omega⟩ / (c * s)⌋₊ = (α j : ℕ)}
  have hcov : f '' UnitDyadicCube.closedSet Q ⊆
      ⋃ α ∈ (Finset.univ : Finset (Fin (n - 1) → Fin K)), f '' slab α := by
    rintro _ ⟨z, hzQ, rfl⟩
    let α : Fin (n - 1) → Fin K := fun j ↦
      ⟨⌊uCoord z ⟨j.1, by omega⟩ / (c * s)⌋₊, by
        have hbd := (huCoord_bd z hzQ ⟨j.1, by omega⟩).2
        have hdiv : uCoord z ⟨j.1, by omega⟩ / (c * s) ≤ 2 * Real.sqrt d / c := by
          calc uCoord z ⟨j.1, by omega⟩ / (c * s)
              ≤ (2 * Real.sqrt d * s) / (c * s) :=
                div_le_div_of_nonneg_right hbd (by positivity)
            _ = 2 * Real.sqrt d / c := by field_simp [hs_pos.ne']
        exact Nat.lt_succ_of_le (Nat.floor_mono hdiv)⟩
    exact mem_iUnion₂.mpr ⟨α, Finset.mem_univ α, z, ⟨hzQ, fun _ ↦ rfl⟩, rfl⟩
  have hdiam_slab : ∀ α : Fin (n - 1) → Fin K,
      ediam (f '' slab α) ≤ ENNReal.ofReal ((8 * (d : ℝ) + 3) * c * s) := by
    intro α
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro _ ⟨x, ⟨hxQ, hαx⟩, rfl⟩ _ ⟨y, ⟨hyQ, hαy⟩, rfl⟩
    let Δ : Fin d → ℝ := fun i ↦ b.repr (x - y) i
    let S_lo : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < n - 1
    let S_hi : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ ¬ (i : ℕ) < n - 1
    let v_lo : E := ∑ i ∈ S_lo, Δ i • b i
    let v_hi : E := ∑ i ∈ S_hi, Δ i • b i
    have hsplit : x - y = v_lo + v_hi := by
      have hrepr_sum := (b.sum_repr (x - y)).symm
      rw [hrepr_sum]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin d ↦ (i : ℕ) < n - 1) (fun i ↦ Δ i • b i)).symm
    have hN_lo : N v_lo ≤ 7 * (d : ℝ) * c * s := by
      have hterm : ∀ i ∈ S_lo, N (Δ i • b i) ≤ 7 * (c * s) := by
        intro i hi
        let j : Fin (n - 1) := ⟨i.1, (Finset.mem_filter.mp hi).2⟩
        have hij : (⟨j.1, by omega⟩ : Fin d) = i := Fin.ext rfl
        set ux := uCoord x i / (c * s)
        set uy := uCoord y i / (c * s)
        have hux0 : 0 ≤ ux := div_nonneg (huCoord_bd x hxQ i).1 (by positivity)
        have huy0 : 0 ≤ uy := div_nonneg (huCoord_bd y hyQ i).1 (by positivity)
        have heq_fl : (⌊ux⌋₊ : ℝ) = (⌊uy⌋₊ : ℝ) := by
          have hx_fl := hαx j
          have hy_fl := hαy j
          rw [hij] at hx_fl hy_fl
          exact_mod_cast hx_fl.trans hy_fl.symm
        have habs_u : |ux - uy| ≤ 1 := abs_le.mpr
          ⟨by linarith [Nat.floor_le hux0, Nat.lt_floor_add_one uy],
            by linarith [Nat.floor_le huy0, Nat.lt_floor_add_one ux]⟩
        have hΔ_eq : Δ i = (ux - uy) * (c * s) := by
          dsimp only [Δ, ux, uy, uCoord]
          have hlin : b.repr (x - y) i =
              b.repr (x - UnitDyadicCube.center Q) i - b.repr (y - UnitDyadicCube.center Q) i := by
            rw [show x - y = (x - UnitDyadicCube.center Q) - (y - UnitDyadicCube.center Q) by abel,
              map_sub, PiLp.sub_apply]
          rw [hlin]
          field_simp [(mul_pos hc_pos hs_pos).ne']
          ring
        have hΔ_le : |Δ i| ≤ c * s := by
          rw [hΔ_eq, abs_mul, abs_of_pos (mul_pos hc_pos hs_pos)]
          exact mul_le_of_le_one_left (mul_pos hc_pos hs_pos).le habs_u
        rw [map_smul_eq_mul, Real.norm_eq_abs]
        have hbi : N (b i) ≤ 7 := hN_unit (b i) (b.norm_eq_one i)
        nlinarith [apply_nonneg N (b i), abs_nonneg (Δ i)]
      calc N v_lo
          ≤ ∑ i ∈ S_lo, N (Δ i • b i) := seminorm_sum_le N S_lo _
        _ ≤ ∑ _i ∈ S_lo, (7 * (c * s)) := Finset.sum_le_sum hterm
        _ = (S_lo.card : ℝ) * (7 * (c * s)) := by simp
        _ ≤ (d : ℝ) * (7 * (c * s)) := by
            gcongr
            exact_mod_cast (S_lo.card_le_univ.trans_eq (Fintype.card_fin d))
        _ = 7 * (d : ℝ) * c * s := by ring
    have hN_hi : N v_hi ≤ (d : ℝ) * c * s := by
      have hv_span : v_hi ∈ A.rightSingularBasis.spanIndices {k | n - 1 ≤ (k : ℕ)} := by
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        have hi_ge : n - 1 ≤ (i : ℕ) := not_lt.mp (Finset.mem_filter.mp hi).2
        have hbi_eq : b i = b₀ (eFin.symm i) := by simp [b, OrthonormalBasis.reindex_apply]
        rw [hbi_eq]
        exact A.rightSingularBasis.mem_spanIndices_of_mem (by simpa [eFin] using hi_ge)
      have hv_norm : ‖v_hi‖ ≤ Real.sqrt d * s := by
        have horth : ⟪v_lo, v_hi⟫_ℝ = 0 := by
          dsimp only [v_lo, v_hi]
          rw [sum_inner]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [inner_sum]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hik : i ≠ k := fun h ↦
            (Finset.mem_filter.mp hk).2 (h ▸ (Finset.mem_filter.mp hi).2)
          rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hik]
          simp
        have hsq : ‖v_hi‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
          rw [hsplit, norm_add_sq_real, horth]
          nlinarith [sq_nonneg ‖v_lo‖]
        have hxy_norm : ‖x - y‖ ≤ Real.sqrt d * s := by
          rw [← dist_eq_norm]
          have hed := (edist_le_ediam_of_mem hxQ hyQ).trans (UnitDyadicCube.ediam_closedSet_le Q)
          rw [edist_dist] at hed
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
        exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hxy_norm
      calc N v_hi
          ≤ ‖A v_hi‖ := (hA v_hi).1
        _ ≤ A.singularValues (n - 1) * ‖v_hi‖ := A.norm_apply_le_singularValues_mul_norm hv_span
        _ ≤ (c * Real.sqrt d) * (Real.sqrt d * s) :=
            mul_le_mul hσ_lt.le hv_norm (norm_nonneg _) (by positivity)
        _ = (d : ℝ) * c * s := by
            calc (c * Real.sqrt d) * (Real.sqrt d * s)
                = (Real.sqrt d * Real.sqrt d) * c * s := by ring
              _ = (d : ℝ) * c * s := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have happ := (abs_le.mp (happrox x hxQ y hyQ)).2
    have hN_tot : N (x - y) ≤ 8 * (d : ℝ) * c * s := by
      rw [hsplit]
      calc N (v_lo + v_hi)
          ≤ N v_lo + N v_hi := map_add_le_add N _ _
        _ ≤ 7 * (d : ℝ) * c * s + (d : ℝ) * c * s := add_le_add hN_lo hN_hi
        _ = 8 * (d : ℝ) * c * s := by ring
    dsimp only [s] at *; linarith
  have hH_le := hausdorffContent_le_sum_finset (n : ℝ)
    (I := (Finset.univ : Finset (Fin (n - 1) → Fin K))) (U := fun α ↦ f '' slab α) hcov
  have hterm : ∀ α : Fin (n - 1) → Fin K,
      (⨆ _ : (f '' slab α).Nonempty, ediam (f '' slab α) ^ (n : ℝ)) ≤
        ENNReal.ofReal (((8 * (d : ℝ) + 3) * c * s) ^ n) := fun α ↦
    iSup_le fun _ ↦ by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left' (hdiam_slab α) n
  have hreal_bound :
      ((K : ℝ) ^ (n - 1)) * (((8 * (d : ℝ) + 3) * c * s) ^ n) * s ^ m ≤
        ((3 * Real.sqrt d) ^ (n - 1) * (8 * (d : ℝ) + 3) ^ n * c) * s ^ d := by
    have hKn : (K : ℝ) ^ (n - 1) ≤ (3 * Real.sqrt d / c) ^ (n - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le (n - 1)
    have hcn : c ^ n = c ^ (n - 1) * c := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    calc ((K : ℝ) ^ (n - 1)) * (((8 * (d : ℝ) + 3) * c * s) ^ n) * s ^ m
        ≤ (3 * Real.sqrt d / c) ^ (n - 1) *
            ((8 * (d : ℝ) + 3) ^ n * c ^ n * s ^ n) * s ^ m := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKn (by positivity)) (by positivity)
      _ = (3 * Real.sqrt d) ^ (n - 1) * (8 * (d : ℝ) + 3) ^ n *
            (c ^ n / c ^ (n - 1)) * (s ^ n * s ^ m) := by
          rw [div_pow]; ring
      _ = ((3 * Real.sqrt d) ^ (n - 1) * (8 * (d : ℝ) + 3) ^ n * c) * s ^ d := by
          rw [hcn, mul_div_cancel_left₀ c (pow_ne_zero (n - 1) hc_pos.ne'), ← pow_add]
  calc hausdorffContent n (f '' UnitDyadicCube.closedSet Q) *
          (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m
      ≤ (∑ _α : Fin (n - 1) → Fin K,
          ENNReal.ofReal (((8 * (d : ℝ) + 3) * c * s) ^ n)) * (ENNReal.ofReal s) ^ m :=
        mul_le_mul_of_nonneg_right
          (hH_le.trans (Finset.sum_le_sum fun α _ ↦ hterm α)) zero_le
    _ = ENNReal.ofReal (((K : ℝ) ^ (n - 1)) *
          (((8 * (d : ℝ) + 3) * c * s) ^ n) * s ^ m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_pow hs_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        push_cast; rfl
    _ ≤ ENNReal.ofReal (((3 * Real.sqrt d) ^ (n - 1) * (8 * (d : ℝ) + 3) ^ n * c) * s ^ d) :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal ((3 * Real.sqrt (n + m : ℕ)) ^ (n - 1) * (8 * (n + m : ℕ) + 3) ^ n * c) *
          volume (UnitDyadicCube.closedSet Q) := by
        rw [ENNReal.ofReal_mul (by positivity), UnitDyadicCube.volume_closedSet Q]

end LowRankSeminormBound

/-! ### Part 5: Zero-Left Dyadic vs. Arbitrary-Cover Comparability -/

section ZeroLeftArbComparable

private lemma mappingContent_zero_left_le_one (m : ℕ) {Y : Type*} [EMetricSpace Y]
    (f : EuclideanSpace ℝ (Fin (0 + m)) → Y) :
    mappingContent 0 m f (closedUnitCube (0 + m)) ≤ 1 := by
  have hQ : closedUnitCube (0 + m) ⊆ UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m)) :=
    (UnitDyadicCube.closedSet_root (0 + m)).symm.subset
  refine (mappingContent_le_hausdorffContent_mul_side (n := 0) (m := m) f hQ).trans ?_
  have hH :
      hausdorffContent (0 : ℝ)
        (f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m))) ≤ 1 := by
    have hcov : f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m)) ⊆
        ⋃ _i ∈ ({0} : Finset ℕ), f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m)) :=
      fun _ hy ↦ by
        simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact hy
    refine (hausdorffContent_le_sum_finset (0 : ℝ) (I := ({0} : Finset ℕ))
      (U := fun _ ↦ f '' UnitDyadicCube.closedSet (UnitDyadicCube.root (0 + m))) hcov).trans ?_
    simp only [Finset.sum_singleton]
    exact iSup_le fun _ ↦ by simp
  simpa [UnitDyadicCube.side_root] using hH

private lemma exists_dyadic_cover_of_ediam_le {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS_sub : S ⊆ closedUnitCube m) (hS_ne : S.Nonempty) {r : ℝ} (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hdiam : ediam S ≤ ENNReal.ofReal r) :
    ∃ ℱ : Finset (UnitDyadicCube m), ℱ.card ≤ 3 ^ m ∧
      (∀ Q ∈ ℱ, UnitDyadicCube.side Q ≤ 2 * r) ∧ S ⊆ ⋃ Q ∈ ℱ, UnitDyadicCube.closedSet Q := by
  classical
  have hpow_ex : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * r := by
    have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k := by
        ext k; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (hlim.eventually (ge_mem_nhds (by positivity : 0 < 2 * r))).exists
  let k := Nat.find hpow_ex
  have hk_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * r := Nat.find_spec hpow_ex
  let step : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hstep_pos : 0 < step := by positivity
  have hr_le_step : r ≤ step := by
    by_cases hk0 : k = 0
    · simp only [step, hk0, Nat.cast_zero, neg_zero, zpow_zero]; exact hr_lt1.le
    · have hgt : ¬ (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) ≤ 2 * r := Nat.find_min hpow_ex (by omega)
      push Not at hgt
      have htwo : (2 : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) = 2 * step := by
        dsimp only [step]
        rw [show -((k - 1 : ℕ) : ℤ) = 1 + -(k : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
      linarith
  obtain ⟨x₀, hx₀S⟩ := hS_ne
  let c₀ : Fin m → ℕ := fun i ↦ min (2 ^ k - 1) ⌊x₀ i / step⌋₊
  let ℱ₀ : Finset (Fin m → Fin (2 ^ k)) :=
    Finset.univ.filter fun c ↦
      ∀ i : Fin m, (c i : ℤ) ∈ Finset.Icc ((c₀ i : ℤ) - 1) ((c₀ i : ℤ) + 1)
  let ℱ : Finset (UnitDyadicCube m) := ℱ₀.map ⟨fun c ↦ ⟨k, c⟩, fun _ _ h ↦ by injection h⟩
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · rw [Finset.card_map, ← Fintype.card_coe]
    let φ : ℱ₀ → (Fin m → Fin 3) := fun c i ↦
      ⟨((c.1 i : ℤ) - ((c₀ i : ℤ) - 1)).toNat, by
        have hmem := Finset.mem_Icc.mp ((Finset.mem_filter.mp c.2).2 i); omega⟩
    have hφ_inj : Function.Injective φ := fun a b hab ↦ by
      refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
      have hi := congrArg (fun g : Fin m → Fin 3 ↦ (g i : ℕ)) hab
      dsimp only [φ] at hi
      have ha := Finset.mem_Icc.mp ((Finset.mem_filter.mp a.2).2 i)
      have hb := Finset.mem_Icc.mp ((Finset.mem_filter.mp b.2).2 i)
      omega
    simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
  · intro Q hQ
    rcases Finset.mem_map.mp hQ with ⟨c, _, rfl⟩
    rw [UnitDyadicCube.side_def]; exact hk_le
  · intro x hxS
    have hx_cube := hS_sub hxS
    have hx₀_cube := hS_sub hx₀S
    have hdist_r : dist x x₀ ≤ r := by
      have hed : edist x x₀ ≤ ENNReal.ofReal r := (edist_le_ediam_of_mem hxS hx₀S).trans hdiam
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff hr_pos.le).mp hed
    have h2k_pos0 : 0 < 2 ^ k := by positivity
    let c : Fin m → Fin (2 ^ k) := fun i ↦
      ⟨min (2 ^ k - 1) ⌊x i / step⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
    have hc_close : ∀ i : Fin m, (c i : ℤ) ∈ Finset.Icc ((c₀ i : ℤ) - 1) ((c₀ i : ℤ) + 1) := by
      intro i; rw [Finset.mem_Icc]
      have hcoord : |x i - x₀ i| ≤ step := by
        have h1 : |x i - x₀ i| ≤ dist x x₀ := by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
        exact h1.trans (hdist_r.trans hr_le_step)
      have hdiv_le : |x i / step - x₀ i / step| ≤ 1 := by
        rw [← sub_div, abs_div, abs_of_pos hstep_pos]; exact (div_le_one hstep_pos).mpr hcoord
      have hx_nn : 0 ≤ x i / step := div_nonneg (hx_cube i).1 hstep_pos.le
      have hx₀_nn : 0 ≤ x₀ i / step := div_nonneg (hx₀_cube i).1 hstep_pos.le
      have hfl_x1 : (⌊x i / step⌋₊ : ℝ) ≤ x i / step := Nat.floor_le hx_nn
      have hfl_x2 : x i / step < (⌊x i / step⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfl_x01 : (⌊x₀ i / step⌋₊ : ℝ) ≤ x₀ i / step := Nat.floor_le hx₀_nn
      have hfl_x02 : x₀ i / step < (⌊x₀ i / step⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have habs := abs_le.mp hdiv_le
      have hnat1 : (⌊x₀ i / step⌋₊ : ℤ) - 1 ≤ (⌊x i / step⌋₊ : ℤ) := by
        have : ((⌊x₀ i / step⌋₊ : ℤ) - 1 : ℝ) < ((⌊x i / step⌋₊ : ℤ) + 1 : ℝ) := by
          push_cast; linarith
        have hlt_z : (⌊x₀ i / step⌋₊ : ℤ) - 1 < (⌊x i / step⌋₊ : ℤ) + 1 := by exact_mod_cast this
        omega
      have hnat2 : (⌊x i / step⌋₊ : ℤ) ≤ (⌊x₀ i / step⌋₊ : ℤ) + 1 := by
        have : ((⌊x i / step⌋₊ : ℤ) : ℝ) < ((⌊x₀ i / step⌋₊ : ℤ) + 2 : ℝ) := by
          push_cast; linarith
        have hlt_z : (⌊x i / step⌋₊ : ℤ) < (⌊x₀ i / step⌋₊ : ℤ) + 2 := by exact_mod_cast this
        omega
      dsimp only [c, c₀]; omega
    have hQ_mem : (⟨k, c⟩ : UnitDyadicCube m) ∈ ℱ :=
      Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_close⟩, rfl⟩
    refine mem_iUnion₂.mpr ⟨⟨k, c⟩, hQ_mem, fun i ↦ ?_⟩
    have hstep_pow : (2 : ℝ) ^ k * step = 1 := by
      dsimp only [step]
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    have hx_nn : 0 ≤ x i / step := div_nonneg (hx_cube i).1 hstep_pos.le
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [UnitDyadicCube.side_def]
    change ((min (2 ^ k - 1) ⌊x i / step⌋₊ : ℕ) : ℝ) * step ≤ x i ∧
      x i ≤ (((min (2 ^ k - 1) ⌊x i / step⌋₊ : ℕ) + 1 : ℝ)) * step
    rcases le_or_gt (2 ^ k - 1) ⌊x i / step⌋₊ with htop | hlt
    · rw [min_eq_left htop]
      have htop_r : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (⌊x i / step⌋₊ : ℝ) := by exact_mod_cast htop
      have hfl_le : (⌊x i / step⌋₊ : ℝ) * step ≤ x i := by
        simpa [div_mul_cancel₀ _ hstep_pos.ne'] using
          mul_le_mul_of_nonneg_right (Nat.floor_le hx_nn) hstep_pos.le
      refine ⟨(mul_le_mul_of_nonneg_right htop_r hstep_pos.le).trans hfl_le, ?_⟩
      have hsum_2k : ((2 ^ k - 1 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sub_add_cancel h2k_pos
      rw [hsum_2k, hstep_pow]; exact (hx_cube i).2
    · rw [min_eq_right hlt.le]
      have hfl1 : (⌊x i / step⌋₊ : ℝ) * step ≤ x i := by
        simpa [div_mul_cancel₀ _ hstep_pos.ne'] using
          mul_le_mul_of_nonneg_right (Nat.floor_le hx_nn) hstep_pos.le
      have hfl2 : x i ≤ ((⌊x i / step⌋₊ : ℝ) + 1) * step := by
        simpa [div_mul_cancel₀ _ hstep_pos.ne'] using
          mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (x i / step)).le hstep_pos.le
      exact ⟨hfl1, hfl2⟩

private lemma mappingContent_biUnion_finset_le {n m : ℕ} {α : Type*} {Y : Type*}
    [EMetricSpace Y] (f : EuclideanSpace ℝ (Fin (n + m)) → Y) (ℱ : Finset α)
    (E : α → Set (EuclideanSpace ℝ (Fin (n + m)))) :
    mappingContent n m f (⋃ a ∈ ℱ, E a) ≤ ∑ a ∈ ℱ, mappingContent n m f (E a) := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (mappingContent_union_le f (E a) _).trans (add_le_add_right ih _)

/-- At `n = 0`, for every map `f : EuclideanSpace ℝ (Fin (0 + m)) → Y` and subset
`A ⊆ closedUnitCube (0 + m)`, `mappingContent 0 m f A ≤ 6 ^ m * arbMappingContent 0 m f A`. -/
theorem mappingContent_zero_left_le_mul_arbMappingContent (m : ℕ) {Y : Type*}
    [EMetricSpace Y] (f : EuclideanSpace ℝ (Fin (0 + m)) → Y)
    {A : Set (EuclideanSpace ℝ (Fin (0 + m)))} (hA : A ⊆ closedUnitCube (0 + m)) :
    mappingContent 0 m f A ≤ (6 : ℝ≥0∞) ^ m * arbMappingContent 0 m f A := by
  classical
  have h6_pos : (6 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h6_top : (6 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [arbMappingContent_def, ENNReal.mul_iInf_of_ne h6_pos h6_top]
  refine le_iInf fun S ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h6_pos h6_top]
  refine le_iInf fun hS_sub ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h6_pos h6_top]
  refine le_iInf fun hS_cov ↦ ?_
  have hH0_ge1 : ∀ (T : Set Y), T.Nonempty → (1 : ℝ≥0∞) ≤ hausdorffContent (0 : ℕ) T :=
    fun T ⟨y, hy⟩ ↦ by
      rw [Nat.cast_zero, hausdorffContent_def]
      refine le_iInf₂ fun t ht ↦ ?_
      obtain ⟨k, hk⟩ := mem_iUnion.mp (ht hy)
      calc (1 : ℝ≥0∞) = ⨆ _ : (t k).Nonempty, ediam (t k) ^ (0 : ℝ) := by
            rw [iSup_pos ⟨y, hk⟩, ENNReal.rpow_zero]
        _ ≤ ∑' j, ⨆ _ : (t j).Nonempty, ediam (t j) ^ (0 : ℝ) :=
            le_tsum (fun j ↦ ⨆ _ : (t j).Nonempty, ediam (t j) ^ (0 : ℝ)) k
  rcases eq_or_ne m 0 with rfl | _
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀A⟩
    · rw [mappingContent_empty]; exact zero_le
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hS_cov hx₀A)
      have hH1 : (1 : ℝ≥0∞) ≤ hausdorffContent (0 : ℕ) (f '' S i₀) :=
        hH0_ge1 _ ⟨f x₀, x₀, hi₀, rfl⟩
      have hmc_le1 : mappingContent 0 0 f A ≤ 1 :=
        (mappingContent_mono f hA).trans (mappingContent_zero_left_le_one 0 f)
      calc mappingContent 0 0 f A ≤ 1 := hmc_le1
        _ ≤ hausdorffContent (0 : ℕ) (f '' S i₀) * ediam (S i₀) ^ 0 := by simpa using hH1
        _ ≤ ∑' i, hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ 0 :=
            le_tsum (fun i ↦ hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ 0) i₀
        _ = (6 : ℝ≥0∞) ^ 0 *
              ∑' i, hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ 0 := by simp
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable
      (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
    have hH0_le1 : ∀ T : Set Y, hausdorffContent (0 : ℕ) T ≤ 1 := fun T ↦ by
      rw [Nat.cast_zero]
      have hcov : T ⊆ ⋃ _i ∈ ({0} : Finset ℕ), T := fun _ hy ↦ by simp [hy]
      refine (hausdorffContent_le_sum_finset (0 : ℝ) (I := ({0} : Finset ℕ))
        (U := fun _ ↦ T) hcov).trans ?_
      simp only [Finset.sum_singleton]; exact iSup_le fun _ ↦ by simp
    have hterm : ∀ i : ℕ,
        mappingContent 0 m f (S i) ≤
          (6 : ℝ≥0∞) ^ m * (hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) + η i := by
      intro i
      rcases (S i).eq_empty_or_nonempty with hSi_empty | ⟨x₀, hx₀Si⟩
      · simp [hSi_empty]
      · have hH1 : (1 : ℝ≥0∞) ≤ hausdorffContent (0 : ℕ) (f '' S i) :=
          hH0_ge1 _ ⟨f x₀, x₀, hx₀Si, rfl⟩
        have hdiam_fin : ediam (S i) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            ((ediam_mono (hS_sub i)).trans (ediam_closedUnitCube_le (0 + m)))
        let d_real : ℝ := (ediam (S i)).toReal
        have hd_nn : 0 ≤ d_real := ENNReal.toReal_nonneg
        by_cases hd1 : 1 / 2 ≤ d_real
        · have hmc_le1 : mappingContent 0 m f (S i) ≤ 1 :=
            (mappingContent_mono f (hS_sub i)).trans (mappingContent_zero_left_le_one m f)
          have hed_ge : ENNReal.ofReal (1 / 2) ≤ ediam (S i) := by
            rw [← ENNReal.ofReal_toReal hdiam_fin]; exact ENNReal.ofReal_le_ofReal hd1
          have h6d : (1 : ℝ≥0∞) ≤ (6 : ℝ≥0∞) ^ m * ediam (S i) ^ m := by
            calc (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ m := one_le_pow₀ (by norm_num)
              _ = (6 * ENNReal.ofReal (1 / 2)) ^ m := by
                    congr 1
                    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
                      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
              _ = (6 : ℝ≥0∞) ^ m * (ENNReal.ofReal (1 / 2)) ^ m := mul_pow _ _ _
              _ ≤ (6 : ℝ≥0∞) ^ m * ediam (S i) ^ m := by gcongr
          have hrhs_ge : (6 : ℝ≥0∞) ^ m * ediam (S i) ^ m ≤
              (6 : ℝ≥0∞) ^ m * (hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hH1 zero_le
          exact (hmc_le1.trans (h6d.trans hrhs_ge)).trans le_self_add
        · push Not at hd1
          have hcont_pow : Continuous (fun r : ℝ ↦ ENNReal.ofReal ((6 * r) ^ m)) :=
            ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).pow m)
          have hlim_r : Tendsto (fun k : ℕ ↦ d_real + (1 / 2 - d_real) / ((k : ℝ) + 2))
              atTop (𝓝 d_real) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 - d_real) * (1 / ((k : ℝ) + 1)))
                atTop (𝓝 ((1 / 2 - d_real) * 0)) :=
              tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
            have hadd :=
              (tendsto_const_nhds (x := d_real)).add (h0.comp (tendsto_add_atTop_nat 1))
            rw [mul_zero, add_zero] at hadd
            exact hadd.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
          have hlim_pow : Tendsto (fun k : ℕ ↦
              (ENNReal.ofReal (6 * (d_real + (1 / 2 - d_real) / ((k : ℝ) + 2)))) ^ m)
              atTop (𝓝 ((ENNReal.ofReal (6 * d_real)) ^ m)) := by
            have h1 := (hcont_pow.tendsto d_real).comp hlim_r
            rw [ENNReal.ofReal_pow (by positivity)] at h1
            refine h1.congr fun k ↦ ?_
            dsimp only [Function.comp_def]
            have hnn_k : 0 ≤ 6 * (d_real + (1 / 2 - d_real) / ((k : ℝ) + 2)) :=
              mul_nonneg (by norm_num)
                (add_nonneg hd_nn (div_nonneg (by linarith) (by positivity)))
            exact ENNReal.ofReal_pow hnn_k m
          have hlt_target : (ENNReal.ofReal (6 * d_real)) ^ m <
              (ENNReal.ofReal (6 * d_real)) ^ m + η i :=
            ENNReal.lt_add_right (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
              (ENNReal.coe_ne_zero.mpr (hη_pos i).ne')
          obtain ⟨k₀, hk₀⟩ := (hlim_pow.eventually (gt_mem_nhds hlt_target)).exists
          let r : ℝ := d_real + (1 / 2 - d_real) / ((k₀ : ℝ) + 2)
          have hr_gt : d_real < r := by
            have : 0 < (1 / 2 - d_real) / ((k₀ : ℝ) + 2) := div_pos (by linarith) (by positivity)
            linarith [show r = d_real + (1 / 2 - d_real) / ((k₀ : ℝ) + 2) from rfl]
          have hr_pos : 0 < r := hd_nn.trans_lt hr_gt
          have hr_lt1 : r < 1 := by
            dsimp only [r]
            have : (1 / 2 - d_real) / ((k₀ : ℝ) + 2) ≤ 1 / 2 - d_real :=
              div_le_self (by linarith) (by linarith)
            linarith
          have hdiam_le_r : ediam (S i) ≤ ENNReal.ofReal r := by
            rw [← ENNReal.ofReal_toReal hdiam_fin]; exact ENNReal.ofReal_le_ofReal hr_gt.le
          obtain ⟨ℱ, hℱ_card, hℱ_side, hℱ_cov⟩ :=
            exists_dyadic_cover_of_ediam_le (m := 0 + m) (hS_sub i) ⟨x₀, hx₀Si⟩ hr_pos hr_lt1
              hdiam_le_r
          have hmc_fin : mappingContent 0 m f (S i) ≤
              (3 : ℝ≥0∞) ^ (0 + m) * (ENNReal.ofReal (2 * r)) ^ m := by
            refine (mappingContent_mono f hℱ_cov).trans
              ((mappingContent_biUnion_finset_le f ℱ UnitDyadicCube.closedSet).trans ?_)
            calc ∑ Q ∈ ℱ, mappingContent 0 m f (UnitDyadicCube.closedSet Q)
                ≤ ∑ _Q ∈ ℱ, (ENNReal.ofReal (2 * r)) ^ m := by
                  refine Finset.sum_le_sum fun Q hQ ↦ ?_
                  refine (mappingContent_le_hausdorffContent_mul_side f Subset.rfl).trans ?_
                  calc hausdorffContent (0 : ℕ) (f '' UnitDyadicCube.closedSet Q) *
                          (ENNReal.ofReal (UnitDyadicCube.side Q)) ^ m
                      ≤ 1 * (ENNReal.ofReal (2 * r)) ^ m :=
                        mul_le_mul' (hH0_le1 _)
                          (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hℱ_side Q hQ)) m)
                    _ = (ENNReal.ofReal (2 * r)) ^ m := one_mul _
              _ = (ℱ.card : ℝ≥0∞) * (ENNReal.ofReal (2 * r)) ^ m := by simp
              _ ≤ (3 : ℝ≥0∞) ^ (0 + m) * (ENNReal.ofReal (2 * r)) ^ m := by
                    gcongr; exact_mod_cast hℱ_card
          have hpow_6r : (3 : ℝ≥0∞) ^ (0 + m) * (ENNReal.ofReal (2 * r)) ^ m =
              (ENNReal.ofReal (6 * r)) ^ m := by
            rw [zero_add, ← mul_pow]; congr 1
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
          have h6d_eq : (ENNReal.ofReal (6 * d_real)) ^ m =
              (6 : ℝ≥0∞) ^ m * ediam (S i) ^ m := by
            rw [ENNReal.ofReal_mul (by norm_num),
              show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num, mul_pow,
              ENNReal.ofReal_toReal hdiam_fin]
          have hrhs_ge : (6 : ℝ≥0∞) ^ m * ediam (S i) ^ m ≤
              (6 : ℝ≥0∞) ^ m * (hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hH1 zero_le
          calc mappingContent 0 m f (S i)
              ≤ (ENNReal.ofReal (6 * r)) ^ m := hmc_fin.trans_eq hpow_6r
            _ ≤ (ENNReal.ofReal (6 * d_real)) ^ m + η i := hk₀.le
            _ = (6 : ℝ≥0∞) ^ m * ediam (S i) ^ m + η i := by rw [h6d_eq]
            _ ≤ (6 : ℝ≥0∞) ^ m * (hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) + η i :=
                  add_le_add_left hrhs_ge _
    calc mappingContent 0 m f A
        ≤ mappingContent 0 m f (⋃ i, S i) := mappingContent_mono f hS_cov
      _ ≤ ∑' i, mappingContent 0 m f (S i) := mappingContent_iUnion_le f S
      _ ≤ ∑' i, ((6 : ℝ≥0∞) ^ m *
            (hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) + η i) :=
          tsum_le_tsum hterm
      _ = (∑' i, (6 : ℝ≥0∞) ^ m * (hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m)) +
            ∑' i, (η i : ℝ≥0∞) := tsum_add
      _ = (6 : ℝ≥0∞) ^ m * (∑' i, hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) +
            ∑' i, (η i : ℝ≥0∞) := by rw [ENNReal.tsum_mul_left]
      _ ≤ (6 : ℝ≥0∞) ^ m * (∑' i, hausdorffContent (0 : ℕ) (f '' S i) * ediam (S i) ^ m) + ε :=
            add_le_add_right hη_sum.le _

end ZeroLeftArbComparable

/-! ### Part 6: Concrete Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin (1 + 1))` for `splitLeft 1 1`:
`closedUnitCube (1 + 1)` is a `2`-Hard Sard set with strictly positive mapping content and strictly
positive `2`-dimensional Hausdorff measure satisfying both comparability bounds of
`hardSard_hausdorffMeasure_comparable`. -/
private theorem hardSard_hausdorffMeasure_comparable_splitLeft_witness :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      IsHardSardSetWith 1 1 (splitLeft 1 1) 2 (closedUnitCube (1 + 1)) ∧
      1 ≤ mappingContent 1 1 (splitLeft 1 1) (closedUnitCube (1 + 1)) ∧
      0 < μH[((1 + 1 : ℕ) : ℝ)] (closedUnitCube (1 + 1)) ∧
      ENNReal.ofReal c₁ * mappingContent 1 1 (splitLeft 1 1) (closedUnitCube (1 + 1)) ≤
        μH[((1 + 1 : ℕ) : ℝ)] (closedUnitCube (1 + 1)) ∧
      μH[((1 + 1 : ℕ) : ℝ)] (closedUnitCube (1 + 1)) ≤
        ENNReal.ofReal c₂ * mappingContent 1 1 (splitLeft 1 1) (closedUnitCube (1 + 1)) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hcomp⟩ :=
    hardSard_hausdorffMeasure_comparable.{0} le_rfl 1 2 (by norm_num)
  have hhs : IsHardSardSetWith 1 1 (splitLeft 1 1) 2 (closedUnitCube (1 + 1)) :=
    ⟨Homeomorph.refl _, isHardSardPairWith_splitLeft 1 1⟩
  have hlip : LipschitzOnWith 1 (splitLeft 1 1) (closedUnitCube (1 + 1)) :=
    (lipschitzWith_splitLeft 1 1).lipschitzOnWith
  have hmc : 1 ≤ mappingContent 1 1 (splitLeft 1 1) (closedUnitCube (1 + 1)) :=
    one_le_mappingContent_splitLeft 1 1
  have hbd := hcomp (EuclideanSpace ℝ (Fin 1)) (splitLeft 1 1) hlip (closedUnitCube (1 + 1)) hhs
  have hpos_H : 0 < μH[((1 + 1 : ℕ) : ℝ)] (closedUnitCube (1 + 1)) := by
    have hpos_lhs : 0 < ENNReal.ofReal c₁ *
        mappingContent 1 1 (splitLeft 1 1) (closedUnitCube (1 + 1)) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₁_pos).ne' (zero_lt_one.trans_le hmc).ne'
    exact hpos_lhs.trans_le hbd.1
  exact ⟨c₁, c₂, hc₁_pos, hc₁₂, hhs, hmc, hpos_H, hbd.1, hbd.2⟩

end Witness

end PaperLib.MeasureTheory
