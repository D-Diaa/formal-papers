module

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# One-Dimensional Pure Unrectifiability, Measurable Hulls, and Derivative-Measure Estimates

This module builds on the canonical pure $k$-unrectifiability predicate
`MeasureTheory.PurelyUnrectifiable` (`PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable`),
establishing the one-dimensional Lipschitz-curve characterization on finite-dimensional real normed
Borel spaces, measurable-hull preservation in complete extended metric Borel spaces (together with
one-dimensional `μH[1]` specializations), reusable one-dimensional derivative-measure and
anti-Lipschitz volume estimates, and concrete nontrivial witnesses on $\mathbb{R}$ and
$\mathbb{C}$.

## Main declarations

- `MeasureTheory.purelyUnrectifiable_one_iff`: curve characterization of pure $1$-unrectifiability
  on finite-dimensional real normed Borel spaces via global Lipschitz maps $g : \mathbb{R} \to V$.
- `MeasureTheory.purelyUnrectifiable_of_subset_measurableSet_measure_eq`,
  `MeasureTheory.purelyUnrectifiable_toMeasurable`,
  `MeasureTheory.purelyUnrectifiable_one_of_subset_measurableSet_measure_eq`,
  `MeasureTheory.purelyUnrectifiable_one_toMeasurable`: measurable-hull preservation of pure
  $k$-unrectifiability in complete extended metric Borel spaces under finite Hausdorff measure.
- `MeasureTheory.hausdorffMeasure_one_image_eq_zero_of_hasDerivAt_zero`: if $g : \mathbb{R} \to F$
  has derivative $0$ at every point of $S \subseteq \mathbb{R}$, then $\mathcal{H}^1(g(S)) = 0$.
- `MeasureTheory.volume_le_of_mul_dist_le`: one-dimensional anti-Lipschitz volume comparison
  $\lambda_1(T) \le c^{-1}\,\lambda_1(h(T))$ from $c \cdot d(x, y) \le d(h(x), h(y))$ on $T$.
- `MeasureTheory.volume_image_pos_of_forall_hasDerivAt_ne_zero`: if $S \subseteq \mathbb{R}$ has
  positive Lebesgue measure and $h : \mathbb{R} \to \mathbb{R}$ has nonzero derivative everywhere on
  $S$, then $h(S)$ has positive Lebesgue measure.
- `MeasureTheory.volume_preimage_differentiableAt_deriv_ne_zero_pos`: Rademacher and critical-set
  nullity lower bound showing that if $\mathcal{H}^1(A \cap \mathrm{range}\,g) > 0$ for a Lipschitz
  curve $g : \mathbb{R} \to E$ in a finite-dimensional real normed Borel space, then the regular
  preimage $\{t \in \mathbb{R} \mid g(t) \in A,\; g \text{ diff. at } t,\; g'(t) \neq 0\}$ has
  positive Lebesgue measure.
- `MeasureTheory.purelyUnrectifiable_one_singleton_real`,
  `MeasureTheory.not_purelyUnrectifiable_one_Icc_real`,
  `MeasureTheory.purelyUnrectifiable_one_singleton_complex`,
  `MeasureTheory.not_purelyUnrectifiable_one_image_ofReal_Icc_complex`: concrete positive and
  negative witnesses for pure $1$-unrectifiability on $\mathbb{R}$ and $\mathbb{C}$.
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section CurveCharacterization

/-- **Curve characterization of pure $1$-unrectifiability**: in a finite-dimensional real normed
Borel space $V$, a subset $E \subseteq V$ is purely $1$-unrectifiable if and only if
$\mathcal{H}^1(E \cap \mathrm{range}\,g) = 0$ for every Lipschitz curve $g : \mathbb{R} \to V$. -/
theorem purelyUnrectifiable_one_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {E : Set V} :
    PurelyUnrectifiable 1 E ↔
      ∀ g : ℝ → V, (∃ K : ℝ≥0, LipschitzWith K g) →
        μH[1] (E ∩ Set.range g) = 0 := by
  rw [purelyUnrectifiable_iff_forall_lipschitzWith_univ]
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  constructor
  · intro hE g ⟨K, hg⟩
    have hrange : range (g ∘ e) = range g := by
      rw [range_comp, e.surjective.range_eq, image_univ]
    rw [← Measure.euclideanHausdorffMeasure_one, ← hrange]
    exact hE (g ∘ e) _ (hg.comp e.toContinuousLinearMap.lipschitzWith)
  · intro h f K hf
    have hrange : range (f ∘ e.symm) = range f := by
      rw [range_comp, e.symm.surjective.range_eq, image_univ]
    rw [Measure.euclideanHausdorffMeasure_one, ← hrange]
    exact h (f ∘ e.symm) ⟨_, hf.comp e.symm.toContinuousLinearMap.lipschitzWith⟩

end CurveCharacterization

section MeasurableHull

variable {k : ℕ} {X : Type*} [EMetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Measurable-hull preservation of pure $k$-unrectifiability**: in a complete extended metric
Borel space $X$, if $E \subseteq X$ is purely $k$-unrectifiable with
$\mathcal{H}_{\mathrm{E}}^k(E) < \infty$, then every Borel measurable superset $G \supseteq E$
satisfying $\mathcal{H}_{\mathrm{E}}^k(G) = \mathcal{H}_{\mathrm{E}}^k(E)$ is also purely
$k$-unrectifiable. -/
theorem purelyUnrectifiable_of_subset_measurableSet_measure_eq {E G : Set X}
    (hEG : E ⊆ G) (hGm : MeasurableSet G) (hμG : μHE[k] G = μHE[k] E)
    (hE : PurelyUnrectifiable k E) (hfin : μHE[k] E < ⊤) :
    PurelyUnrectifiable k G := by
  have hGfin : μHE[k] G ≠ ⊤ := (hμG.trans_lt hfin).ne
  refine purelyUnrectifiable_iff.mpr fun R hR ↦ ?_
  obtain ⟨M, hMm, hRM, hM_rect⟩ := exists_measurableSet_countablyRectifiable_superset hR
  have hEM_zero : μHE[k] (E ∩ M) = 0 := hE.measure_inter_eq_zero hM_rect
  have hcov : E ⊆ (G \ M) ∪ (E ∩ M) := fun x hx ↦
    (em (x ∈ M)).elim (fun hxM ↦ Or.inr ⟨hx, hxM⟩) (fun hxM ↦ Or.inl ⟨hEG hx, hxM⟩)
  have hG_le_diff : μHE[k] G ≤ μHE[k] (G \ M) := calc
    μHE[k] G = μHE[k] E := hμG
    _ ≤ μHE[k] (G \ M) + μHE[k] (E ∩ M) := (measure_mono hcov).trans (measure_union_le _ _)
    _ = μHE[k] (G \ M) := by rw [hEM_zero, add_zero]
  have hsplit : μHE[k] G = μHE[k] (G \ M) + μHE[k] (G ∩ M) := by
    rw [← measure_union (disjoint_sdiff_left.mono_right inter_subset_right) (hGm.inter hMm),
      sdiff_union_inter]
  have hadd_le : μHE[k] (G \ M) + μHE[k] (G ∩ M) ≤ μHE[k] (G \ M) + 0 := by
    rw [← hsplit, add_zero]
    exact hG_le_diff
  have hdiff_ne_top : μHE[k] (G \ M) ≠ ⊤ :=
    ne_top_of_le_ne_top hGfin (measure_mono sdiff_subset)
  have hGM_zero : μHE[k] (G ∩ M) = 0 :=
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hdiff_ne_top).mp hadd_le)
  exact measure_mono_null (inter_subset_inter_right G hRM) hGM_zero

/-- **Measurable-hull preservation of pure $k$-unrectifiability (`MeasureTheory.toMeasurable`)**:
in a complete extended metric Borel space $X$, if $E \subseteq X$ is purely $k$-unrectifiable with
$\mathcal{H}_{\mathrm{E}}^k(E) < \infty$, then its $\mathcal{H}_{\mathrm{E}}^k$-measurable hull
`toMeasurable μHE[k] E` is also purely $k$-unrectifiable. -/
theorem purelyUnrectifiable_toMeasurable {E : Set X}
    (hE : PurelyUnrectifiable k E) (hfin : μHE[k] E < ⊤) :
    PurelyUnrectifiable k (toMeasurable (μHE[k] : Measure X) E) :=
  purelyUnrectifiable_of_subset_measurableSet_measure_eq
    (subset_toMeasurable (μHE[k] : Measure X) E)
    (measurableSet_toMeasurable (μHE[k] : Measure X) E)
    (measure_toMeasurable E) hE hfin

/-- One-dimensional specialization of
`MeasureTheory.purelyUnrectifiable_of_subset_measurableSet_measure_eq` for raw one-dimensional
Hausdorff measure `μH[1]`. -/
theorem purelyUnrectifiable_one_of_subset_measurableSet_measure_eq {E G : Set X}
    (hEG : E ⊆ G) (hGm : MeasurableSet G) (hμG : μH[1] G = μH[1] E)
    (hE : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    PurelyUnrectifiable 1 G :=
  purelyUnrectifiable_of_subset_measurableSet_measure_eq hEG hGm
    (by simpa only [Measure.euclideanHausdorffMeasure_one] using hμG) hE
    (by simpa only [Measure.euclideanHausdorffMeasure_one] using hfin)

/-- One-dimensional specialization of `MeasureTheory.purelyUnrectifiable_toMeasurable` for raw
one-dimensional Hausdorff measure `μH[1]`. -/
theorem purelyUnrectifiable_one_toMeasurable {E : Set X}
    (hE : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    PurelyUnrectifiable 1 (toMeasurable (μH[1] : Measure X) E) :=
  purelyUnrectifiable_one_of_subset_measurableSet_measure_eq
    (subset_toMeasurable (μH[1] : Measure X) E)
    (measurableSet_toMeasurable (μH[1] : Measure X) E)
    (measure_toMeasurable E) hE hfin

end MeasurableHull

section DerivativeMeasureEstimates

/-- **One-dimensional critical-image Hausdorff nullity**: if a map $g : \mathbb{R} \to F$ into a
second-countable real normed Borel space has derivative $0$ at every point of an arbitrary (not
necessarily Borel measurable) subset $S \subseteq \mathbb{R}$, then $\mathcal{H}^1(g(S)) = 0$. -/
theorem hausdorffMeasure_one_image_eq_zero_of_hasDerivAt_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {S : Set ℝ} {g : ℝ → F}
    (hd : ∀ t ∈ S, HasDerivAt g 0 t) :
    μH[1] (g '' S) = 0 := by
  have hpiece : ∀ N : ℕ, μH[1] (g '' (S ∩ Icc (-(N : ℝ)) N)) = 0 := fun N ↦ by
    set SN : Set ℝ := S ∩ Icc (-(N : ℝ)) N
    rcases SN.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    have hbound : ∀ m : ℕ, μH[1] (g '' SN) ≤
        ENNReal.ofReal ((1 / ((m : ℝ) + 1)) * (2 * (N : ℝ))) := fun m ↦ by
      have hc_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      let ε : ℝ≥0 := ⟨1 / ((m : ℝ) + 1), hc_pos.le⟩
      have hε_ne : ε ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
      obtain ⟨t_part, A_lin, hdisj, hmeas, hcov, hap, hval⟩ :=
        exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g SN (fun _ ↦ 0)
          (fun x hx ↦ by simpa using (hd x hx.1).hasFDerivAt.hasFDerivWithinAt)
          (fun _ ↦ ε) (fun _ ↦ hε_ne)
      have hlip_n : ∀ n : ℕ, LipschitzOnWith ε g (SN ∩ t_part n) := fun n ↦ by
        obtain ⟨_, -, hy⟩ := hval hne n
        simpa [hy] using (hap n).lipschitzOnWith
      have himg_cov : g '' SN ⊆ ⋃ n : ℕ, g '' (SN ∩ t_part n) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov hx)
        exact mem_iUnion.mpr ⟨n, x, ⟨hx, hxn⟩, rfl⟩
      have hsum_vol : ∑' n : ℕ, volume (SN ∩ t_part n) ≤
          ENNReal.ofReal (2 * (N : ℝ)) := by
        have hdisj' :
            Pairwise (Function.onFun Disjoint fun n ↦ Icc (-(N : ℝ)) N ∩ t_part n) :=
          fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
        have hmeas' : ∀ n : ℕ, MeasurableSet (Icc (-(N : ℝ)) N ∩ t_part n) :=
          fun n ↦ measurableSet_Icc.inter (hmeas n)
        calc ∑' n : ℕ, volume (SN ∩ t_part n)
            ≤ ∑' n : ℕ, volume (Icc (-(N : ℝ)) N ∩ t_part n) :=
              _root_.tsum_le_tsum fun n ↦
                measure_mono (inter_subset_inter_left _ inter_subset_right)
          _ = volume (⋃ n : ℕ, Icc (-(N : ℝ)) N ∩ t_part n) :=
              (measure_iUnion hdisj' hmeas').symm
          _ ≤ volume (Icc (-(N : ℝ)) N) :=
              measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
          _ = ENNReal.ofReal (2 * (N : ℝ)) := by
              rw [Real.volume_Icc]; congr 1; ring
      calc μH[1] (g '' SN)
          ≤ ∑' n : ℕ, μH[1] (g '' (SN ∩ t_part n)) :=
            (measure_mono himg_cov).trans (measure_iUnion_le _)
        _ ≤ ∑' n : ℕ, (ε : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (SN ∩ t_part n) :=
            _root_.tsum_le_tsum fun n ↦ (hlip_n n).hausdorffMeasure_image_le zero_le_one
        _ = (ε : ℝ≥0∞) * ∑' n : ℕ, volume (SN ∩ t_part n) := by
            simp_rw [ENNReal.rpow_one, hausdorffMeasure_real, ENNReal.tsum_mul_left]
        _ ≤ (ε : ℝ≥0∞) * ENNReal.ofReal (2 * (N : ℝ)) :=
            mul_le_mul_right hsum_vol _
        _ = ENNReal.ofReal ((1 / ((m : ℝ) + 1)) * (2 * (N : ℝ))) := by
            have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
              ENNReal.coe_nnreal_eq ε
            rw [hε_eq, ← ENNReal.ofReal_mul hc_pos.le]
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / ((m : ℝ) + 1)) * (2 * (N : ℝ))))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * (N : ℝ)))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall hbound))
  have hcov : g '' S ⊆ ⋃ N : ℕ, g '' (S ∩ Icc (-(N : ℝ)) N) := by
    rintro _ ⟨t, htS, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_ge |t|
    exact mem_iUnion.mpr ⟨N, t, ⟨htS, abs_le.mp hN⟩, rfl⟩
  exact measure_mono_null hcov (measure_iUnion_null hpiece)

/-- **One-dimensional anti-Lipschitz volume comparison**: if $h : \mathbb{R} \to \mathbb{R}$
satisfies $c \cdot d(x, y) \le d(h(x), h(y))$ on a subset $T \subseteq \mathbb{R}$ for some $c > 0$,
then $\lambda_1(T) \le c^{-1}\,\lambda_1(h(T))$. -/
theorem volume_le_of_mul_dist_le {T : Set ℝ} {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlip : ∀ x ∈ T, ∀ y ∈ T, c * dist x y ≤ dist (h x) (h y)) :
    volume T ≤ ENNReal.ofReal c⁻¹ * volume (h '' T) := by
  let K_inv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let h_sub : T → ℝ := fun x ↦ h x.1
  have h_anti_sub : AntilipschitzWith K_inv h_sub :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ (le_inv_mul_iff₀ hc).mpr (hlip x.1 x.2 y.1 y.2)
  have himg_sub : h_sub '' (univ : Set T) = h '' T := by
    ext u; simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop, h_sub]
  have h1 := h_anti_sub.le_hausdorffMeasure_image zero_le_one (univ : Set T)
  have hiso : Isometry (Subtype.val : T → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have h2 : μH[1] (univ : Set T) = volume T := by
    rw [← hiso.hausdorffMeasure_image (Or.inl zero_le_one), Subtype.coe_image_univ,
      hausdorffMeasure_real]
  rwa [h2, himg_sub, ENNReal.rpow_one, hausdorffMeasure_real, ENNReal.coe_nnreal_eq] at h1

/-- **Positive Lebesgue outer measure of images under everywhere-nonzero derivatives**: if an
arbitrary subset $S \subseteq \mathbb{R}$ satisfies $\lambda_1(S) > 0$ and $h : \mathbb{R} \to
\mathbb{R}$ has a nonzero derivative $h'(t) \neq 0$ at every $t \in S$, then
$\lambda_1(h(S)) > 0$. -/
theorem volume_image_pos_of_forall_hasDerivAt_ne_zero {S : Set ℝ} {h h' : ℝ → ℝ}
    (hpos : 0 < volume S) (hd : ∀ t ∈ S, HasDerivAt h (h' t) t ∧ h' t ≠ 0) :
    0 < volume (h '' S) := by
  let Sm : ℕ → Set ℝ := fun m ↦ {t : ℝ | t ∈ S ∧ ((m : ℝ) + 1)⁻¹ ≤ |h' t|}
  have hcov : S ⊆ ⋃ m : ℕ, Sm m := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt |h' t|⁻¹
    exact mem_iUnion.mpr ⟨m, ht,
      inv_le_of_inv_le₀ (abs_pos.mpr (hd t ht).2) (hm.le.trans (by linarith))⟩
  obtain ⟨m, hm_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hpos.ne' (measure_mono_null hcov h0))
  set s : Set ℝ := Sm m
  let f' : ℝ → ℝ →L[ℝ] ℝ :=
    fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h' t)
  have hc_pos : (0 : ℝ) < (2 * ((m : ℝ) + 1))⁻¹ := by positivity
  let ε : ℝ≥0 := ⟨(2 * ((m : ℝ) + 1))⁻¹, hc_pos.le⟩
  have hε_ne : ε ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
  obtain ⟨t_part, A_lin, -, -, hs_cov, hap, hval⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt h s f'
      (fun t ht ↦ (hd t ht.1).1.hasFDerivAt.hasFDerivWithinAt) (fun _ ↦ ε) (fun _ ↦ hε_ne)
  obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hm_pos.ne' (measure_mono_null
      (inter_iUnion _ _ ▸ subset_inter Subset.rfl hs_cov) h0))
  obtain ⟨y₀, hy₀, hAn⟩ := hval (nonempty_of_measure_ne_zero hm_pos.ne') n
  set T : Set ℝ := s ∩ t_part n
  have hanti : ∀ x ∈ T, ∀ y ∈ T,
      (2 * ((m : ℝ) + 1))⁻¹ * dist x y ≤ dist (h x) (h y) := by
    intro x hx y hy
    have hraw := hap n x hx y hy
    rw [hAn] at hraw
    have hfy₀ : f' y₀ (x - y) = (x - y) * h' y₀ := by simp [f']
    have hε_coe : (ε : ℝ) = (2 * ((m : ℝ) + 1))⁻¹ := rfl
    rw [hfy₀, hε_coe, Real.norm_eq_abs, Real.norm_eq_abs] at hraw
    have h1 := abs_sub_abs_le_abs_sub ((x - y) * h' y₀) ((x - y) * h' y₀ - (h x - h y))
    rw [sub_sub_cancel, abs_sub_comm, abs_mul] at h1
    rw [Real.dist_eq, Real.dist_eq]
    have hlo : 2 * ((2 * ((m : ℝ) + 1))⁻¹ * |x - y|) ≤ |x - y| * |h' y₀| := by
      have heq : 2 * (2 * ((m : ℝ) + 1))⁻¹ = ((m : ℝ) + 1)⁻¹ := by field_simp
      rw [← mul_assoc, heq, mul_comm]
      exact mul_le_mul_of_nonneg_left hy₀.2 (abs_nonneg _)
    linarith only [hraw, h1, hlo]
  have hvol_T := volume_le_of_mul_dist_le hc_pos hanti
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hT0 : volume (h '' T) = 0 :=
    measure_mono_null (image_mono (inter_subset_left.trans fun _ ht ↦ ht.1)) h0
  rw [hT0, mul_zero, nonpos_iff_eq_zero] at hvol_T
  exact hn_pos.ne' hvol_T

/-- **Positive-measure regular locus along a Lipschitz curve**: if $g : \mathbb{R} \to E$ is a
Lipschitz map into a finite-dimensional real normed Borel space $E$ and $A \subseteq E$ satisfies
$\mathcal{H}^1(A \cap \mathrm{range}\,g) > 0$, then the set of parameter values $t \in \mathbb{R}$
where $g(t) \in A$ and $g$ is differentiable with nonzero derivative $g'(t) \neq 0$ has positive
one-dimensional Lebesgue measure. -/
theorem volume_preimage_differentiableAt_deriv_ne_zero_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ → E} {K : ℝ≥0} (hg : LipschitzWith K g)
    {A : Set E} (hpos : 0 < μH[1] (A ∩ Set.range g)) :
    0 < volume {t : ℝ | g t ∈ A ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0} := by
  set P : Set ℝ := g ⁻¹' A
  rw [← image_preimage_eq_inter_range] at hpos
  have hnull_img : ∀ {S : Set ℝ}, volume S = 0 → μH[1] (g '' S) = 0 := fun {S} hS ↦ by
    have h1 := hg.hausdorffMeasure_image_le zero_le_one S
    rwa [ENNReal.rpow_one, hausdorffMeasure_real, hS, mul_zero, nonpos_iff_eq_zero] at h1
  let N_nd : Set ℝ := {t : ℝ | ¬ DifferentiableAt ℝ g t}
  let P_crit : Set ℝ := {t : ℝ | t ∈ P ∧ HasDerivAt g 0 t}
  let P_reg : Set ℝ := {t : ℝ | g t ∈ A ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0}
  have hN_img : μH[1] (g '' N_nd) = 0 := hnull_img
    (by simpa only [N_nd, ae_iff] using hg.ae_differentiableAt (μ := (volume : Measure ℝ)))
  have hcrit_img : μH[1] (g '' P_crit) = 0 :=
    hausdorffMeasure_one_image_eq_zero_of_hasDerivAt_zero fun _ ht ↦ ht.2
  by_contra! h0
  have hcov : g '' P ⊆ g '' N_nd ∪ g '' P_crit ∪ g '' P_reg := by
    rintro _ ⟨t, htP, rfl⟩
    by_cases hdiff : DifferentiableAt ℝ g t
    · exact (em (deriv g t = 0)).elim
        (fun hd0 ↦ Or.inl (Or.inr ⟨t, ⟨htP, hd0 ▸ hdiff.hasDerivAt⟩, rfl⟩))
        (fun hd0 ↦ Or.inr ⟨t, ⟨htP, hdiff, hd0⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨t, hdiff, rfl⟩)
  exact hpos.ne' (measure_mono_null hcov (measure_union_null
    (measure_union_null hN_img hcrit_img) (hnull_img (nonpos_iff_eq_zero.mp h0))))

end DerivativeMeasureEstimates

section Witnesses

/-- Positive witness on $\mathbb{R}$: the singleton $\{0\}$ is purely $1$-unrectifiable. -/
theorem purelyUnrectifiable_one_singleton_real :
    PurelyUnrectifiable 1 ({(0 : ℝ)} : Set ℝ) :=
  PurelyUnrectifiable.of_null
    (by rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, measure_singleton])

/-- Negative witness on $\mathbb{R}$: the unit interval $[0, 1] \subseteq \mathbb{R}$ is not purely
$1$-unrectifiable. -/
theorem not_purelyUnrectifiable_one_Icc_real :
    ¬ PurelyUnrectifiable 1 (Icc (0 : ℝ) 1) := by
  rw [purelyUnrectifiable_one_iff]
  push Not
  refine ⟨id, ⟨1, LipschitzWith.id⟩, ?_⟩
  rw [range_id, inter_univ, hausdorffMeasure_real, Real.volume_Icc]
  norm_num

/-- Positive witness on $\mathbb{C}$: the singleton $\{0\}$ is purely $1$-unrectifiable. -/
theorem purelyUnrectifiable_one_singleton_complex :
    PurelyUnrectifiable 1 ({(0 : ℂ)} : Set ℂ) := by
  simpa only [image_singleton, Complex.ofReal_zero] using
    Complex.isometry_ofReal.purelyUnrectifiable_image_iff.mpr
      purelyUnrectifiable_one_singleton_real

/-- Negative witness on $\mathbb{C}$: the embedded unit segment
$\mathrm{ofReal}([0, 1]) \subseteq \mathbb{C}$ is not purely $1$-unrectifiable. -/
theorem not_purelyUnrectifiable_one_image_ofReal_Icc_complex :
    ¬ PurelyUnrectifiable 1 (Complex.ofReal '' Icc (0 : ℝ) 1) :=
  Complex.isometry_ofReal.purelyUnrectifiable_image_iff.not.mpr
    not_purelyUnrectifiable_one_Icc_real

end Witnesses

end MeasureTheory
