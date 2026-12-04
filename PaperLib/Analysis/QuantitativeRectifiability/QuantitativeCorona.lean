module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaPiece

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Quantitative Corona Decomposition and Azzam–Schul $(\mathrm{BP})^2\mathrm{LG}$ Theorem

This module completes the pure-proof under standard Lean axioms of the codimension-one Azzam–Schul
quantitative
$\mathrm{UR} \implies (\mathrm{BP})^2\mathrm{LG}$ theorem by assembling the collapsed-slab bound
(`CoronaGradient`), the corona forest Carleson packing theorem (`CoronaForest`), the single-tree
Whitney bi-Lipschitz / rotated-graph construction (`RieszCorona`), and the bounded-depth corona
surface induction (`CoronaPiece`):

1. **Euclidean Hausdorff–volume comparison & global extension**: exact comparison
   `μH[n] = hausdorffVolRatio n • volume` on `EuclideanSpace ℝ (Fin n)`, global coordinatewise
   McShane extension of ball-restricted Lipschitz maps, and dyadic cube pigeonholing.
2. **Good domain extraction**: Markov's inequality on the Carleson packing bound removes the
   high-transition set $H_N = \{u \in Q_0 \mid N \le \mathrm{transCount}\}$, while the
   collapsed-slab theorem removes non-alive points $Q_0 \setminus \mathrm{alivePoints}$, leaving a
   good domain $A \subseteq Q_0$ of bounded depth $< N$ carrying at least
   $\frac{\theta}{4^{n+1}} r^n$ of $\mathcal{H}^n$-measure in $E \cap B(x, r)$.
3. **standard Lean axioms Azzam–Schul theorem (`MeasureTheory.quantitative_corona_bp2lg`)**:
   for every
   $n \ge 1$ and quantitative parameters $C, \theta > 0$, $M \in (0, \infty)$, there exist
   $\varepsilon' > 0$ and $M' \in (0, \infty)$ depending only on $(n, C, \theta, M)$ such that
   every $(n, C, \theta, M)$-uniformly rectifiable set $E \subseteq \mathbb{R}^{n+1}$ satisfies
   `MeasureTheory.HasIteratedBPLGWith n 2 C ε' M' E`.

## Main declarations

* `MeasureTheory.hausdorffVolRatio`, `MeasureTheory.hausdorffVolRatio_pos`,
  `MeasureTheory.hausdorffMeasure_eq_hausdorffVolRatio_mul_volume`
* `MeasureTheory.quantitative_corona_bp2lg`
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Euclidean Hausdorff–volume comparison, global extension, and dyadic cover -/

section EuclideanPrelims

variable {n : ℕ}

/-- Positive proportionality constant `c_n` such that `μH[n] = c_n • volume` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hausdorffVolRatio (n : ℕ) : ℝ :=
  ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n)⁻¹).toReal

/-- `hausdorffVolRatio n` is strictly positive for every $n \in \mathbb{N}$. -/
theorem hausdorffVolRatio_pos (n : ℕ) : 0 < hausdorffVolRatio n := by
  have h0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n ≠ 0 :=
    EuclideanSpace.volume_ball_div_two_pow_ne_zero n
  have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n ≠ ⊤ :=
    EuclideanSpace.volume_ball_div_two_pow_ne_top n
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0)

/-- Exact scaling identity between $n$-dimensional Hausdorff measure and Lebesgue volume on
`EuclideanSpace ℝ (Fin n)`. -/
theorem hausdorffMeasure_eq_hausdorffVolRatio_mul_volume (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    μH[n] S = ENNReal.ofReal (hausdorffVolRatio n) * volume S := by
  set ω' : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n
  have h0 : ω' ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero n
  have htop : ω' ≠ ⊤ := EuclideanSpace.volume_ball_div_two_pow_ne_top n
  have hvol : volume S = ω' * μH[n] S := by
    have h := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure n) S)
    simpa [ω', smul_apply, smul_eq_mul] using h
  have hcoe : ENNReal.ofReal (hausdorffVolRatio n) = ω'⁻¹ :=
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h0)
  rw [hcoe, hvol, ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]

/-- Global coordinatewise McShane extension of an $M$-Lipschitz map on `Metric.ball 0 r` to a
globally $\sqrt{n + 1} \cdot M$-Lipschitz map $\mathbb{R}^n \to \mathbb{R}^{n+1}$. -/
private lemma exists_global_lipschitz_extension {M : ℝ≥0} {r : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg₀ : LipschitzOnWith M g₀ (Metric.ball 0 r)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (Real.toNNReal (Real.sqrt (n + 1)) * M) g ∧
      ∀ u ∈ Metric.ball 0 r, g u = g₀ u := by
  have hex_coord : ∀ j : Fin (n + 1), ∃ fj : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzWith M fj ∧ ∀ u ∈ Metric.ball 0 r, fj u = g₀ u j := fun j ↦ by
    have hlip_j : LipschitzOnWith M (fun u ↦ g₀ u j) (Metric.ball 0 r) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [Real.dist_eq]
        have h1 : |g₀ u j - g₀ v j| ≤ ‖g₀ u - g₀ v‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (g₀ u - g₀ v) j
        have h2 := hg₀.dist_le_mul u hu v hv
        rw [dist_eq_norm] at h2
        exact h1.trans h2
    obtain ⟨fj, hfj_lip, hfj_eq⟩ := hlip_j.extend_real
    exact ⟨fj, hfj_lip, fun u hu ↦ (hfj_eq hu).symm⟩
  choose f hf_lip hf_eq using hex_coord
  refine ⟨fun u ↦ WithLp.toLp 2 fun j ↦ f j u, ?_, fun u hu ↦ by ext j; exact hf_eq j u hu⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖(WithLp.toLp 2 fun j ↦ f j u) - (WithLp.toLp 2 fun j ↦ f j v)‖ ^ 2 ≤
      (((Real.toNNReal (Real.sqrt (n + 1)) * M : ℝ≥0) : ℝ) * ‖u - v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoe : ((Real.toNNReal (Real.sqrt (n + 1)) * M : ℝ≥0) : ℝ) =
        Real.sqrt (n + 1) * (M : ℝ) := by
      simp [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    rw [hcoe, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ j : Fin (n + 1), (f j u - f j v) ^ 2
        ≤ ∑ _j : Fin (n + 1), ((M : ℝ) * ‖u - v‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          have hj := (hf_lip j).dist_le_mul u v
          rw [Real.dist_eq, dist_eq_norm] at hj
          exact pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = ((n : ℝ) + 1) * (M : ℝ) ^ 2 * ‖u - v‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_pow]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mp hsq

/-- Pigeonhole dyadic cube cover of `Metric.ball 0 r`: any set with $\mathcal{H}^n$-measure at
least $\theta r^n$ inside $g(B(0, r))$ meets $g(Q_0)$ in measure at least
$(\theta / 4^n) Q_0.\mathrm{side}^n$ for some dyadic cube $Q_0$ with
$r \le Q_0.\mathrm{side} < 2 r$. -/
private lemma exists_dyadicCube_big_measure {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hmeas : ENNReal.ofReal (θ * r ^ n) ≤ μH[n] (S ∩ g '' Metric.ball 0 r)) :
    ∃ Q₀ : DyadicCube n, r ≤ Q₀.side ∧ Q₀.side < 2 * r ∧
      ENNReal.ofReal ((θ / (4 : ℝ) ^ n) * Q₀.side ^ n) ≤ μH[n] (S ∩ g '' Q₀.toSet) := by
  let j₀ : ℤ := ⌈Real.logb 2 r⌉
  have hr_le : r ≤ (2 : ℝ) ^ j₀ := by
    have hlog : Real.logb 2 r ≤ (j₀ : ℝ) := Int.le_ceil _
    calc r = (2 : ℝ) ^ (Real.logb 2 r) := (Real.rpow_logb (by norm_num) (by norm_num) hr).symm
      _ ≤ (2 : ℝ) ^ (j₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
      _ = (2 : ℝ) ^ j₀ := Real.rpow_intCast 2 j₀
  have hlt_2r : (2 : ℝ) ^ j₀ < 2 * r := by
    have hlog : (j₀ : ℝ) - 1 < Real.logb 2 r := by linarith [Int.ceil_lt_add_one (Real.logb 2 r)]
    have h1 : (2 : ℝ) ^ ((j₀ : ℝ) - 1) < (2 : ℝ) ^ (Real.logb 2 r) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) hr,
      Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_intCast] at h1
    linarith
  let coords : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ ({-1, 0} : Finset ℤ)
  let cubes : Finset (DyadicCube n) := coords.image fun c ↦ ⟨j₀, c⟩
  have hcard : cubes.card ≤ 2 ^ n := by
    calc cubes.card ≤ coords.card := Finset.card_image_le
      _ = 2 ^ n := by simp [coords]
  have hcover : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ⋃ Q ∈ cubes, Q.toSet := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    let c : Fin n → ℤ := fun i ↦ if u i < 0 then -1 else 0
    have hc : c ∈ coords := Fintype.mem_piFinset.mpr fun i ↦ by
      by_cases h : u i < 0 <;> simp [c, h]
    refine Set.mem_iUnion₂.mpr ⟨⟨j₀, c⟩, Finset.mem_image.mpr ⟨c, hc, rfl⟩, fun i ↦ ?_⟩
    have hui : |u i| < r := (by simpa using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans_lt hu
    rw [abs_lt] at hui
    by_cases hneg : u i < 0
    · simp only [c, hneg, ↓reduceIte, DyadicCube.side_def]
      constructor <;> push_cast <;> linarith
    · push Not at hneg
      simp only [c, not_lt.mpr hneg, ↓reduceIte, DyadicCube.side_def]
      constructor <;> push_cast <;> linarith
  have hsum_ge : ENNReal.ofReal (θ * r ^ n) ≤ ∑ Q ∈ cubes, μH[n] (S ∩ g '' Q.toSet) := by
    have hsub : S ∩ g '' Metric.ball 0 r ⊆ ⋃ Q ∈ cubes, (S ∩ g '' Q.toSet) := by
      rintro y ⟨hyS, u, hu, rfl⟩
      obtain ⟨Q, hQ, huQ⟩ := Set.mem_iUnion₂.mp (hcover hu)
      exact Set.mem_iUnion₂.mpr ⟨Q, hQ, hyS, u, huQ, rfl⟩
    exact hmeas.trans ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
  have hex_Q : ∃ Q ∈ cubes, ENNReal.ofReal (θ * r ^ n / (2 : ℝ) ^ n) ≤
      μH[n] (S ∩ g '' Q.toSet) := by
    by_contra hall; push Not at hall
    have hpos_r : 0 < θ * r ^ n := mul_pos hθ (pow_pos hr n)
    have hne : cubes.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_ge
      exact (ENNReal.ofReal_pos.mpr hpos_r).not_ge hsum_ge
    obtain ⟨Q₁, hQ₁⟩ := hne
    have hlt : ∑ Q ∈ cubes, μH[n] (S ∩ g '' Q.toSet) <
        ∑ _Q ∈ cubes, ENNReal.ofReal (θ * r ^ n / (2 : ℝ) ^ n) := by
      rw [← Finset.add_sum_erase _ _ hQ₁, ← Finset.add_sum_erase _ _ hQ₁]
      refine ENNReal.add_lt_add_of_lt_of_le ?_ (hall Q₁ hQ₁)
        (Finset.sum_le_sum fun Q hQ ↦ (hall Q (Finset.mem_of_mem_erase hQ)).le)
      exact ne_of_lt (ENNReal.sum_lt_top.mpr fun Q hQ ↦
        (hall Q (Finset.mem_of_mem_erase hQ)).trans ENNReal.ofReal_lt_top)
    have hle_sum : ∑ _Q ∈ cubes, ENNReal.ofReal (θ * r ^ n / (2 : ℝ) ^ n) ≤
        ENNReal.ofReal (θ * r ^ n) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard_r : (cubes.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard
      calc (cubes.card : ℝ) * (θ * r ^ n / (2 : ℝ) ^ n)
          ≤ (2 : ℝ) ^ n * (θ * r ^ n / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = θ * r ^ n := mul_div_cancel₀ _ (by positivity)
    exact (hlt.trans_le hle_sum).not_ge hsum_ge
  obtain ⟨Q₀, hQ₀_mem, hQ₀_meas⟩ := hex_Q
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ₀_mem
  have hside : (⟨j₀, c⟩ : DyadicCube n).side = (2 : ℝ) ^ j₀ := DyadicCube.side_def _
  refine ⟨⟨j₀, c⟩, by rwa [hside], by rwa [hside], ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hQ₀_meas
  have hhalf : (⟨j₀, c⟩ : DyadicCube n).side / 2 ≤ r := by linarith
  have hpow : ((⟨j₀, c⟩ : DyadicCube n).side / 2) ^ n ≤ r ^ n :=
    pow_le_pow_left₀ (div_nonneg (DyadicCube.side_nonneg _) zero_le_two) hhalf n
  rw [div_pow] at hpow
  calc θ / (4 : ℝ) ^ n * (⟨j₀, c⟩ : DyadicCube n).side ^ n
      = θ * ((⟨j₀, c⟩ : DyadicCube n).side ^ n / (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h4]; ring
    _ ≤ θ * r ^ n / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hθ.le) (by positivity)

end EuclideanPrelims

/-! ### Section 2: Markov bound on `transCount` -/

section GoodDomain

variable {n : ℕ}

/-- Markov bound on the Lebesgue measure of the high-transition set
$\{u \in Q_0 \mid N \le \mathrm{transCount}\,Q_0\,g\,\varepsilon\,\delta\,Q_0\,u\}$. -/
private lemma volume_high_transCount_le
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    {Q₀ : DyadicCube n} {C_pack : ℝ}
    (hpack : ∑' Q : {Q : DyadicCube n // isTransition Q₀ g ε δ Q},
      ENNReal.ofReal (Q.val.side ^ n) ≤ ENNReal.ofReal (C_pack * Q₀.side ^ n))
    {N : ℕ} (hN : 1 ≤ N) :
    volume {u ∈ Q₀.toSet | (N : ℕ∞) ≤ transCount Q₀ g ε δ Q₀ u} ≤
      ENNReal.ofReal ((C_pack / N) * Q₀.side ^ n) := by
  classical
  let T_d : ℕ → Finset (DyadicCube n) := fun d ↦
    (Q₀.subcubesAtDepth d).filter fun Q ↦ isTransition Q₀ g ε δ Q
  let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun d ↦
    Set.indicator (⋃ Q ∈ T_d d, Q.toSet) (fun _ ↦ (1 : ℝ≥0∞))
  have hf_meas : ∀ d : ℕ, Measurable (f d) := fun d ↦
    measurable_const.indicator
      (Finset.measurableSet_biUnion (T_d d) fun Q _ ↦ Q.measurableSet_toSet)
  have hf_val : ∀ d : ℕ, ∀ u ∈ Q₀.toSet,
      f d u = if isTransition Q₀ g ε δ (DyadicCube.cubeAt (Q₀.level - d) u) then 1 else 0 :=
    fun d u hu ↦ by
      let Q_u := DyadicCube.cubeAt (Q₀.level - d) u
      have hQu_in : Q_u ∈ Q₀.subcubesAtDepth d := by
        rw [DyadicCube.mem_subcubesAtDepth_iff]
        refine ⟨DyadicCube.cubeAt_level _ u, ?_⟩
        exact DyadicCube.subset_of_level_le_of_mem (by rw [DyadicCube.cubeAt_level]; omega)
          (DyadicCube.mem_cubeAt _ u) hu
      have hmem_iff : u ∈ ⋃ Q ∈ T_d d, Q.toSet ↔ isTransition Q₀ g ε δ Q_u := by
        simp only [Set.mem_iUnion, T_d, Finset.mem_filter]
        constructor
        · rintro ⟨Q, ⟨hQsub, hQtr⟩, huQ⟩
          have hQlev : Q.level = Q₀.level - d := (DyadicCube.mem_subcubesAtDepth_iff.mp hQsub).1
          have hQeq : Q = Q_u := DyadicCube.eq_cubeAt_of_mem hQlev huQ
          rwa [← hQeq]
        · intro htr
          exact ⟨Q_u, ⟨hQu_in, htr⟩, DyadicCube.mem_cubeAt _ u⟩
      by_cases h : isTransition Q₀ g ε δ Q_u
      · simp only [f, Set.indicator_of_mem (hmem_iff.mpr h), Q_u, h, ↓reduceIte]
      · simp only [f, Set.indicator_of_notMem (mt hmem_iff.mp h), Q_u, h, ↓reduceIte]
  let indN : EuclideanSpace ℝ (Fin n) → ℕ → ℕ := fun u d ↦
    if isTransition Q₀ g ε δ (DyadicCube.cubeAt (Q₀.level - d) u) then 1 else 0
  have htc_eq : ∀ u, transCount Q₀ g ε δ Q₀ u = ∑' d : ℕ, (indN u d : ℕ∞) := fun u ↦ by
    change (∑' d : ℕ, if isTransition Q₀ g ε δ (DyadicCube.cubeAt (Q₀.level - d) u)
      then (1 : ℕ∞) else 0) = ∑' d : ℕ, (indN u d : ℕ∞)
    refine tsum_congr fun d ↦ ?_
    by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (Q₀.level - d) u) <;>
      simp only [indN, h, ↓reduceIte, Nat.cast_one, Nat.cast_zero]
  have hf_eq_ind : ∀ u ∈ Q₀.toSet, ∀ d : ℕ, f d u = (indN u d : ℝ≥0∞) := fun u hu d ↦ by
    rw [hf_val d u hu]
    by_cases h : isTransition Q₀ g ε δ (DyadicCube.cubeAt (Q₀.level - d) u) <;>
      simp only [indN, h, ↓reduceIte, Nat.cast_one, Nat.cast_zero]
  let H : Set (EuclideanSpace ℝ (Fin n)) :=
    {u ∈ Q₀.toSet | (N : ℕ∞) ≤ transCount Q₀ g ε δ Q₀ u}
  have hH_iff : ∀ u ∈ Q₀.toSet, (N : ℕ∞) ≤ transCount Q₀ g ε δ Q₀ u ↔
      (N : ℝ≥0∞) ≤ ∑' d : ℕ, f d u := fun u huQ₀ ↦ by
    rw [htc_eq u, tsum_eq_iSup_sum, tsum_eq_iSup_sum]
    have hsum_enat : ∀ s : Finset ℕ, ∑ d ∈ s, (indN u d : ℕ∞) = ((∑ d ∈ s, indN u d : ℕ) : ℕ∞) :=
      fun s ↦ (Nat.cast_sum s _).symm
    have hsum_enn : ∀ s : Finset ℕ, ∑ d ∈ s, f d u = ((∑ d ∈ s, indN u d : ℕ) : ℝ≥0∞) :=
      fun s ↦ by
        rw [Finset.sum_congr rfl fun d _ ↦ hf_eq_ind u huQ₀ d, ← Nat.cast_sum]
    constructor
    · intro hge
      have hex_s : ∃ s : Finset ℕ, N ≤ ∑ d ∈ s, indN u d := by
        by_cases htop : (⨆ s : Finset ℕ, ∑ d ∈ s, (indN u d : ℕ∞)) = ⊤
        · have hlt : ((N - 1 : ℕ) : ℕ∞) < ⨆ s : Finset ℕ, ∑ d ∈ s, (indN u d : ℕ∞) := by
            rw [htop]; exact ENat.natCast_lt_top _
          obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
          rw [hsum_enat s] at hs
          exact ⟨s, by have := Nat.cast_lt (α := ℕ∞).mp hs; omega⟩
        · obtain ⟨s, hs⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr htop)
          rw [← hs, hsum_enat s] at hge
          exact ⟨s, Nat.cast_le (α := ℕ∞).mp hge⟩
      obtain ⟨s, hs⟩ := hex_s
      calc (N : ℝ≥0∞) ≤ ((∑ d ∈ s, indN u d : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hs
        _ = ∑ d ∈ s, f d u := (hsum_enn s).symm
        _ ≤ ⨆ s' : Finset ℕ, ∑ d ∈ s', f d u := le_iSup (fun s' : Finset ℕ ↦ ∑ d ∈ s', f d u) s
    · intro hge
      by_contra hlt; push Not at hlt
      have hsup_le : (⨆ s : Finset ℕ, ∑ d ∈ s, f d u) ≤ ((N - 1 : ℕ) : ℝ≥0∞) := by
        refine iSup_le fun s ↦ ?_
        have hs_lt : ∑ d ∈ s, (indN u d : ℕ∞) < (N : ℕ∞) :=
          (le_iSup (fun s' : Finset ℕ ↦ ∑ d ∈ s', (indN u d : ℕ∞)) s).trans_lt hlt
        rw [hsum_enat s] at hs_lt
        rw [hsum_enn s]
        exact Nat.cast_le.mpr (by have := Nat.cast_lt (α := ℕ∞).mp hs_lt; omega)
      have : N ≤ N - 1 := Nat.cast_le (α := ℝ≥0∞).mp (hge.trans hsup_le)
      omega
  have hH_eq : H = Q₀.toSet ∩ {u | (N : ℝ≥0∞) ≤ ∑' d : ℕ, f d u} := by
    ext u
    simp only [H, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, (hH_iff u hu).mp h⟩, fun ⟨hu, h⟩ ↦ ⟨hu, (hH_iff u hu).mpr h⟩⟩
  have hH_meas : MeasurableSet H := by
    rw [hH_eq]
    exact Q₀.measurableSet_toSet.inter (measurableSet_le measurable_const (Measurable.tsum hf_meas))
  have hlint : ∫⁻ u in Q₀.toSet, (∑' d : ℕ, f d u) ∂volume ≤
      ENNReal.ofReal (C_pack * Q₀.side ^ n) := by
    rw [lintegral_tsum fun d ↦ (hf_meas d).aemeasurable]
    have hterm : ∀ d : ℕ, ∫⁻ u in Q₀.toSet, f d u ∂volume =
        ∑ Q ∈ T_d d, ENNReal.ofReal (Q.side ^ n) := fun d ↦ by
      have hsub : (⋃ Q ∈ T_d d, Q.toSet) ⊆ Q₀.toSet :=
        Set.iUnion₂_subset fun Q hQ ↦
          (DyadicCube.mem_subcubesAtDepth_iff.mp (Finset.mem_filter.mp hQ).1).2
      have hdisj : ((T_d d : Set (DyadicCube n))).PairwiseDisjoint DyadicCube.toSet :=
        (Q₀.pairwiseDisjoint_subcubesAtDepth d).subset (Finset.filter_subset _ _)
      have hmeas_bi : MeasurableSet (⋃ Q ∈ T_d d, Q.toSet) :=
        Finset.measurableSet_biUnion (T_d d) fun Q _ ↦ Q.measurableSet_toSet
      rw [lintegral_indicator hmeas_bi, setLIntegral_one, Measure.restrict_apply hmeas_bi,
        Set.inter_eq_left.mpr hsub,
        measure_biUnion_finset hdisj fun Q _ ↦ Q.measurableSet_toSet]
      exact Finset.sum_congr rfl fun Q _ ↦ Q.volume_toSet
    simp_rw [hterm]
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let emb : ∀ d : ℕ, {Q // Q ∈ T_d d} → {Q : DyadicCube n // isTransition Q₀ g ε δ Q} :=
      fun _ x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    let 𝓕 : Finset {Q : DyadicCube n // isTransition Q₀ g ε δ Q} :=
      s.biUnion fun d ↦ (T_d d).attach.image (emb d)
    have hsum_le : ∑ d ∈ s, ∑ Q ∈ T_d d, ENNReal.ofReal (Q.side ^ n) ≤
        ∑ Q ∈ 𝓕, ENNReal.ofReal (Q.val.side ^ n) := by
      have hdisj_s : (s : Set ℕ).PairwiseDisjoint fun d ↦ (T_d d).attach.image (emb d) := by
        intro d₁ _ d₂ _ hne
        change Disjoint ((T_d d₁).attach.image (emb d₁)) ((T_d d₂).attach.image (emb d₂))
        rw [Finset.disjoint_left]
        intro ⟨Q, hQtr⟩ h₁ h₂
        obtain ⟨⟨Q₁, hQ₁⟩, _, h1⟩ := Finset.mem_image.mp h₁
        obtain ⟨⟨Q₂, hQ₂⟩, _, h2⟩ := Finset.mem_image.mp h₂
        have hQeq : Q₁ = Q₂ := (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm
        have hl1 := (DyadicCube.mem_subcubesAtDepth_iff.mp (Finset.mem_filter.mp hQ₁).1).1
        have hl2 := (DyadicCube.mem_subcubesAtDepth_iff.mp (Finset.mem_filter.mp hQ₂).1).1
        rw [hQeq] at hl1; exact hne (by omega)
      rw [Finset.sum_biUnion hdisj_s]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [Finset.sum_image (f := fun Q : {Q // isTransition Q₀ g ε δ Q} ↦
          ENNReal.ofReal (Q.val.side ^ n)) (g := emb d)
        (fun x _ y _ h ↦ Subtype.ext (congrArg
          (Subtype.val : {Q // isTransition Q₀ g ε δ Q} → DyadicCube n) h))]
      exact (Finset.sum_attach (T_d d) fun Q ↦ ENNReal.ofReal (Q.side ^ n)).symm.le
    exact hsum_le.trans ((sum_le_tsum (f := fun Q : {Q // isTransition Q₀ g ε δ Q} ↦
      ENNReal.ofReal (Q.val.side ^ n)) 𝓕).trans hpack)
  have hmarkov : (N : ℝ≥0∞) * volume H ≤ ENNReal.ofReal (C_pack * Q₀.side ^ n) := by
    calc (N : ℝ≥0∞) * volume H
        = ∫⁻ _ in H, (N : ℝ≥0∞) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ u in H, (∑' d : ℕ, f d u) ∂volume :=
          setLIntegral_mono' hH_meas fun u hu ↦ (hH_iff u hu.1).mp hu.2
      _ ≤ ∫⁻ u in Q₀.toSet, (∑' d : ℕ, f d u) ∂volume := lintegral_mono_set fun _ hu ↦ hu.1
      _ ≤ ENNReal.ofReal (C_pack * Q₀.side ^ n) := hlint
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hdiv : volume H ≤ ENNReal.ofReal (C_pack * Q₀.side ^ n) / (N : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNtop)).mpr (by rwa [mul_comm])
  refine hdiv.trans_eq ?_
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega))]
  congr 1; ring

end GoodDomain

/-! ### Section 3: standard Lean axioms Azzam–Schul $\mathrm{UR} \implies
(\mathrm{BP})^2\mathrm{LG}$ -/

section MainTheorem

/-- **standard Lean axioms Azzam–Schul quantitative $\mathrm{UR} \implies
(\mathrm{BP})^2\mathrm{LG}$ theorem**:
for every positive codimension-one dimension $n \ge 1$ and quantitative parameters $C, \theta > 0$
and $M \in (0, \infty)$, there exist $\varepsilon' > 0$ and $M' \in (0, \infty)$ depending only on
$(n, C, \theta, M)$ such that every $(n, C, \theta, M)$-uniformly rectifiable set
$E \subseteq \mathbb{R}^{n+1}$ satisfies `HasIteratedBPLGWith n 2 C ε' M' E`. -/
theorem quantitative_corona_bp2lg {n : ℕ} (hn : 1 ≤ n) {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (ε' : ℝ) (M' : ℝ≥0), 0 < ε' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsUniformlyRectifiableSetWith n C θ M E → HasIteratedBPLGWith n 2 C ε' M' E := by
  have _ := hM
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt (n + 1)) * M
  let θ₀ : ℝ := θ / (4 : ℝ) ^ n
  have hθ₀ : 0 < θ₀ := div_pos hθ (by positivity)
  have hCslab : 0 < collapsedSlabConst n C L := collapsedSlabConst_pos hn hC L
  let δ : ℝ := min 1 (θ₀ / (2 * collapsedSlabConst n C L))
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_slab : collapsedSlabConst n C L * δ ≤ θ₀ / 2 := by
    have h1 : δ ≤ θ₀ / (2 * collapsedSlabConst n C L) := min_le_right _ _
    calc collapsedSlabConst n C L * δ
        ≤ collapsedSlabConst n C L * (θ₀ / (2 * collapsedSlabConst n C L)) :=
          mul_le_mul_of_nonneg_left h1 hCslab.le
      _ = θ₀ / 2 := by field_simp [hCslab.ne']
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let ε : ℝ := δ / (5000 * Real.sqrt n)
  have hε0 : 0 < ε := by positivity
  have hεδ5000 : ε ≤ δ / (5000 * Real.sqrt n) := le_rfl
  have hεδ40 : ε ≤ δ / (40 * Real.sqrt n) :=
    div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have hεδ1 : ε ≤ δ := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hn
    exact div_le_self hδ0.le (by linarith)
  obtain ⟨C_pack, hC_pack_pos, hC_pack⟩ := corona_forest_packing_tsum hn L hδ0 hε0 hεδ40
  let N : ℕ := Nat.ceil (4 * (L : ℝ) ^ n * hausdorffVolRatio n * C_pack / θ₀) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_markov : (L : ℝ) ^ n * hausdorffVolRatio n * (C_pack / N) ≤ θ₀ / 4 := by
    have hceil : 4 * (L : ℝ) ^ n * hausdorffVolRatio n * C_pack / θ₀ ≤ (N : ℝ) := by
      have h1 := Nat.le_ceil (4 * (L : ℝ) ^ n * hausdorffVolRatio n * C_pack / θ₀)
      have h2 : (Nat.ceil (4 * (L : ℝ) ^ n * hausdorffVolRatio n * C_pack / θ₀) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast Nat.le_succ _
      exact h1.trans h2
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hθ₀] at hceil
    have hmul : (L : ℝ) ^ n * hausdorffVolRatio n * C_pack ≤ (θ₀ / 4) * (N : ℝ) := by linarith
    have hdiv := (div_le_iff₀ hNpos).mpr hmul
    refine (le_of_eq ?_).trans hdiv
    ring
  let C_up : ℝ := coronaUpperConst n L δ N
  let ε_low : ℝ := coronaLowerConst n L δ N
  have hCup_pos : 0 < C_up := coronaUpperConst_pos n L hδ0 N
  have hεlow_pos : 0 < ε_low := coronaLowerConst_pos n L hδ0 N
  let C_Ω : ℝ := max C_up ε_low⁻¹
  have hCΩ_pos : 0 < C_Ω := hCup_pos.trans_le (le_max_left _ _)
  let ε' : ℝ := min ε_low (θ₀ / 4)
  let M' : ℝ≥0 := max (1 / 2 : ℝ≥0) (Real.toNNReal C_Ω)
  have hε'_pos : 0 < ε' := lt_min hεlow_pos (by positivity)
  have hM'_pos : 0 < (M' : ℝ) := by
    have h1 : ((1 / 2 : ℝ≥0) : ℝ) ≤ (M' : ℝ) := NNReal.coe_le_coe.mpr (le_max_left _ _)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ)) h1
  refine ⟨ε', M', hε'_pos, hM'_pos, fun E hE ↦ ?_⟩
  rw [hasIteratedBPLGWith_add_two_iff]
  refine ⟨hE.isADRegularSetWith, hε'_pos, hM'_pos, fun x hx r hr hr_diam ↦ ?_⟩
  obtain ⟨g₀, hg₀_lip, hg₀_meas⟩ := hE.2.2.2 hx hr hr_diam
  obtain ⟨g, hg_lip, hg_eq⟩ := exists_global_lipschitz_extension hg₀_lip
  change LipschitzWith L g at hg_lip
  have hg_img_eq : g '' Metric.ball 0 r = g₀ '' Metric.ball 0 r := Set.image_congr hg_eq
  rw [← hg_img_eq] at hg₀_meas
  obtain ⟨Q₀, hr_le, _, hQ₀_meas⟩ := exists_dyadicCube_big_measure hθ hr hg₀_meas
  let H_N : Set (EuclideanSpace ℝ (Fin n)) :=
    {u ∈ Q₀.toSet | (N : ℕ∞) ≤ transCount Q₀ g ε δ Q₀ u}
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    {u ∈ alivePoints Q₀ g ε δ | g u ∈ E ∩ Metric.ball x r ∧
      transCount Q₀ g ε δ Q₀ u < (N : ℕ∞)}
  have hcoll_meas : μH[n] (E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ)) ≤
      ENNReal.ofReal ((θ₀ / 2) * Q₀.side ^ n) := by
    have h1 := hausdorffMeasure_inter_image_diff_alivePoints_le hn hE.isADRegularSetWith
      hg_lip hδ0 hδ1 hε0 hεδ1 Q₀
    exact h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hδ_slab (pow_nonneg Q₀.side_nonneg n)))
  have hHN_meas : μH[n] (g '' H_N) ≤ ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) := by
    have hvol := volume_high_transCount_le (hC_pack g hg_lip Q₀) hN1
    have hlip_img := hg_lip.hausdorffMeasure_image_le (Nat.cast_nonneg n) H_N
    rw [hausdorffMeasure_eq_hausdorffVolRatio_mul_volume n H_N, ENNReal.rpow_natCast] at hlip_img
    have hLcoe : ((L : ℝ≥0∞) ^ n) = ENNReal.ofReal ((L : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow L.coe_nonneg]; simp
    calc μH[n] (g '' H_N)
        ≤ (L : ℝ≥0∞) ^ n * (ENNReal.ofReal (hausdorffVolRatio n) * volume H_N) := hlip_img
      _ ≤ ENNReal.ofReal ((L : ℝ) ^ n) *
            (ENNReal.ofReal (hausdorffVolRatio n) * ENNReal.ofReal ((C_pack / N) * Q₀.side ^ n)) :=
          by
            rw [hLcoe]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hvol zero_le) zero_le
      _ = ENNReal.ofReal ((L : ℝ) ^ n * hausdorffVolRatio n * (C_pack / N) * Q₀.side ^ n) := by
          rw [← ENNReal.ofReal_mul (hausdorffVolRatio_pos n).le,
            ← ENNReal.ofReal_mul (pow_nonneg L.coe_nonneg n)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hN_markov (pow_nonneg Q₀.side_nonneg n))
  have hA_meas :
      ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ g '' A) := by
    have hcover : E ∩ Metric.ball x r ∩ g '' Q₀.toSet ⊆
        (E ∩ Metric.ball x r ∩ g '' A) ∪
          ((E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ)) ∪ g '' H_N) := by
      rintro y ⟨⟨hyE, hyb⟩, u, huQ₀, rfl⟩
      by_cases hual : u ∈ alivePoints Q₀ g ε δ
      · by_cases huN : (N : ℕ∞) ≤ transCount Q₀ g ε δ Q₀ u
        · exact Or.inr (Or.inr ⟨u, ⟨huQ₀, huN⟩, rfl⟩)
        · exact Or.inl ⟨⟨hyE, hyb⟩, u, ⟨hual, ⟨hyE, hyb⟩, not_le.mp huN⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨hyE, u, ⟨huQ₀, hual⟩, rfl⟩)
    have hsub_le : ENNReal.ofReal (θ₀ * Q₀.side ^ n) ≤
        μH[n] (E ∩ Metric.ball x r ∩ g '' A) + ENNReal.ofReal ((θ₀ / 2) * Q₀.side ^ n) +
          ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) := by
      calc ENNReal.ofReal (θ₀ * Q₀.side ^ n)
          ≤ μH[n] (E ∩ Metric.ball x r ∩ g '' Q₀.toSet) := hQ₀_meas
        _ ≤ μH[n] (E ∩ Metric.ball x r ∩ g '' A) +
              (μH[n] (E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ)) + μH[n] (g '' H_N)) :=
            (measure_mono hcover).trans ((measure_union_le _ _).trans
              (add_le_add le_rfl (measure_union_le _ _)))
        _ = μH[n] (E ∩ Metric.ball x r ∩ g '' A) +
              μH[n] (E ∩ g '' (Q₀.toSet \ alivePoints Q₀ g ε δ)) + μH[n] (g '' H_N) := by
            rw [add_assoc]
        _ ≤ μH[n] (E ∩ Metric.ball x r ∩ g '' A) + ENNReal.ofReal ((θ₀ / 2) * Q₀.side ^ n) +
              ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) :=
            add_le_add (add_le_add le_rfl hcoll_meas) hHN_meas
    have hsum34 :
        ENNReal.ofReal ((θ₀ / 2) * Q₀.side ^ n) + ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) =
        ENNReal.ofReal ((3 * θ₀ / 4) * Q₀.side ^ n) := by
      rw [← ENNReal.ofReal_add (by have := Q₀.side_nonneg; positivity)
        (by have := Q₀.side_nonneg; positivity)]
      congr 1; ring
    have hsum_full : ENNReal.ofReal (θ₀ * Q₀.side ^ n) =
        ENNReal.ofReal ((θ₀ / 4) * Q₀.side ^ n) + ENNReal.ofReal ((3 * θ₀ / 4) * Q₀.side ^ n) := by
      rw [← ENNReal.ofReal_add (by have := Q₀.side_nonneg; positivity)
        (by have := Q₀.side_nonneg; positivity)]
      congr 1; ring
    rw [add_assoc, hsum34, hsum_full] at hsub_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsub_le
  let Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := coronaPiece Q₀ g ε δ N Q₀
  obtain ⟨hΩ_cl, hΩ_prox, hΩ_up, hΩ_bplg, hΩ_cov⟩ :=
    coronaPiece_invariants hn hg_lip hδ0 hδ1 hε0 hεδ5000 Q₀ N Q₀
  have hgA_sub : g '' A ⊆ Ω := by
    rintro _ ⟨u, ⟨hual, _, hu_lt⟩, rfl⟩
    have hall : ∀ Q : DyadicCube n, Q.level ≤ Q₀.level → Q.toSet ⊆ Q₀.toSet → u ∈ Q.toSet →
        isAlive Q₀ g ε δ Q := fun Q hQl hQs huQ ↦ isAlive_of_mem_alivePoints hQl hQs huQ hual
    have hal0 : isAlive Q₀ g ε δ Q₀ := hall Q₀ le_rfl Subset.rfl hual.1
    have hdep : localDepth Q₀ g ε δ Q₀ u ≤ (N : ℕ∞) := by
      rw [localDepth_top_eq_transCount hal0 u]; exact hu_lt.le
    exact hΩ_cov u hual.1 le_rfl Subset.rfl hall hdep
  have hΩ_hit : ENNReal.ofReal (ε' * r ^ n) ≤ μH[n] (E ∩ Metric.ball x r ∩ Ω) := by
    have hr_pow : r ^ n ≤ Q₀.side ^ n := pow_le_pow_left₀ hr.le hr_le n
    have h1 : ε' * r ^ n ≤ (θ₀ / 4) * Q₀.side ^ n :=
      mul_le_mul (min_le_right _ _) hr_pow (pow_nonneg hr.le n) (by positivity)
    exact (ENNReal.ofReal_le_ofReal h1).trans
      (hA_meas.trans (measure_mono (Set.inter_subset_inter_right _ hgA_sub)))
  have hΩ_ediam : Metric.ediam Ω ≤ ENNReal.ofReal (coronaDiamFactor n L * Q₀.side) := by
    refine Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨u₁, hu₁, hzu₁⟩ := hΩ_prox y₁ hy₁
    obtain ⟨u₂, hu₂, hzu₂⟩ := hΩ_prox y₂ hy₂
    have hu12 : ‖u₁ - u₂‖ ≤ Real.sqrt n * Q₀.side := by
      have hlinf : linfDist u₁ u₂ ≤ Q₀.side :=
        linfDist_le_of_forall Q₀.side_nonneg fun i ↦ by
          have a := (DyadicCube.mem_dilate_iff.mp hu₁) i
          have b := (DyadicCube.mem_dilate_iff.mp hu₂) i
          have htri := abs_sub_le (u₁ i) (Q₀.center i) (u₂ i)
          rw [abs_sub_comm (Q₀.center i) (u₂ i)] at htri; linarith
      exact (norm_sub_le_sqrt_mul_linfDist u₁ u₂).trans
        (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg n))
    have hg12 : ‖g u₁ - g u₂‖ ≤ Real.sqrt n * (L : ℝ) * Q₀.side := by
      calc ‖g u₁ - g u₂‖ ≤ (L : ℝ) * ‖u₁ - u₂‖ := by
            have h := hg_lip.dist_le_mul u₁ u₂
            rw [dist_eq_norm, dist_eq_norm] at h; exact h
        _ ≤ (L : ℝ) * (Real.sqrt n * Q₀.side) := mul_le_mul_of_nonneg_left hu12 L.coe_nonneg
        _ = Real.sqrt n * (L : ℝ) * Q₀.side := by ring
    rw [dist_eq_norm]
    have htri : ‖y₁ - y₂‖ ≤ ‖y₁ - g u₁‖ + ‖g u₁ - g u₂‖ + ‖g u₂ - y₂‖ := by
      have a := norm_sub_le_norm_sub_add_norm_sub y₁ (g u₁) y₂
      have b := norm_sub_le_norm_sub_add_norm_sub (g u₁) (g u₂) y₂
      linarith
    rw [norm_sub_rev (g u₂) y₂] at htri
    rw [coronaDiamFactor_def]
    have hQpos := Q₀.side_pos
    nlinarith
  have hΩ_ne0 : μH[n] Ω ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ENNReal.ofReal (ε' * r ^ n) := ENNReal.ofReal_pos.mpr (by positivity)
    have hle0 : μH[n] (E ∩ Metric.ball x r ∩ Ω) = 0 := measure_mono_null inter_subset_right h0
    exact (hpos.trans_le hΩ_hit).ne' hle0
  have hRd_nn : 0 ≤ coronaDiamFactor n L := (coronaDiamFactor_pos n L).le
  have hΩ_ADR : IsADRegularSetWith n C_Ω Ω := by
    rw [isADRegularSetWith_iff]
    refine ⟨hΩ_cl, hΩ_ne0, hCΩ_pos, fun y hy ρ hρ hρ_diam ↦ ?_, fun y hy ρ hρ _ ↦ ?_⟩
    · have hρ_le : ρ ≤ coronaDiamFactor n L * Q₀.side :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hRd_nn Q₀.side_nonneg)).mp
          (hρ_diam.trans hΩ_ediam)
      obtain ⟨Γ, _, hmeas⟩ := hΩ_bplg y hy ρ hρ hρ_le
      have hinv : C_Ω⁻¹ ≤ ε_low := by
        rw [inv_le_comm₀ hCΩ_pos hεlow_pos]; exact le_max_right _ _
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hinv (pow_nonneg hρ.le n))).trans
        (hmeas.trans (measure_mono inter_subset_left))
    · exact (hΩ_up y ρ hρ).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.le n)))
  have hΩ_bplg_with : HasBPLGWith n C_Ω ε_low (1 / 2 : ℝ≥0) Ω := by
    rw [hasBPLGWith_iff]
    refine ⟨hΩ_ADR, hεlow_pos, by norm_num, fun y hy ρ hρ hρ_diam ↦ ?_⟩
    have hρ_le : ρ ≤ coronaDiamFactor n L * Q₀.side :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hRd_nn Q₀.side_nonneg)).mp
        (hρ_diam.trans hΩ_ediam)
    exact hΩ_bplg y hy ρ hρ hρ_le
  have hΩ_mono : HasBPLGWith n (M' : ℝ) ε' M' Ω :=
    hΩ_bplg_with.mono (by
      calc C_Ω = (Real.toNNReal C_Ω : ℝ) := (Real.coe_toNNReal C_Ω hCΩ_pos.le).symm
        _ ≤ (M' : ℝ) := NNReal.coe_le_coe.mpr (le_max_right _ _))
      hε'_pos (min_le_left _ _) (le_max_left _ _)
  exact ⟨Ω, hΩ_mono, hΩ_hit⟩

end MainTheorem

end MeasureTheory
