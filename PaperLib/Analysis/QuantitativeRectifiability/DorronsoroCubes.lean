module

public import PaperLib.Analysis.QuantitativeRectifiability.Dorronsoro
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Vector Dorronsoro, Dyadic-Cube Packing, and Lipschitz Oscillation Upgrade

This module promotes the scalar Dorronsoro $L^2$ theorem (`dorronsoro_scalar_tsum_le`) to
vector-valued Lipschitz maps (`MeasureTheory.dorronsoro_tsum_le`), derives the dyadic-cube
Carleson packing corollary (`MeasureTheory.dorronsoro_dyadic_cube_tsum_le`), and proves the
quantitative $L^2$-to-$L^\infty$ oscillation upgrade on dyadic cubes
(`MeasureTheory.norm_le_of_setLAverage_sq_le_of_lipschitzOn`).

## Main declarations

* `MeasureTheory.dorronsoro_tsum_le`: vector-valued Dorronsoro $L^2$ affine-approximation theorem
  on $\mathbb{R}^d \to \mathbb{R}^N$.
* `MeasureTheory.euclidDyadicCube`, `MeasureTheory.euclidDyadicCube3`,
  `MeasureTheory.euclidDyadicCenter`: dyadic cubes $Q(k, m)$, concentric triples $3 Q(k, m)$,
  and centers in $\mathbb{R}^d$.
* `MeasureTheory.dorronsoroCubeGamma`: normalized $L^2$ affine approximation number on $3 Q(k, m)$.
* `MeasureTheory.dorronsoro_dyadic_cube_tsum_le`: Carleson packing bound
  $\sum_{k, m} |Q(k, m)| \gamma_g(k, m) \le C_{\mathrm{cube}} M^2 |\mathrm{supp}(g)|$.
* `MeasureTheory.norm_le_of_setLAverage_sq_le_of_lipschitzOn`: quantitative $L^2$-to-$L^\infty$
  bound for Lipschitz maps on $3 Q(k, m)$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology Pointwise

namespace MeasureTheory

section VectorDorronsoro

/-- **Vector-valued Dorronsoro $L^2$ affine-approximation theorem.** For $d \ge 1$, $N \in
\mathbb{N}$, and $\rho > 0$, there exists $C_D(d, N, \rho) > 0$ such that every compactly
supported $M$-Lipschitz map $g : \mathbb{R}^d \to \mathbb{R}^N$ satisfies
$$
\sum_{k \in \mathbb{Z}} \int_{\mathbb{R}^d}
  \mathrm{av}_{h \in B(0, \rho 2^k)}
    \left(\frac{\|g(u + h) - g(u) - D(g_k)(u)(h)\|}{2^k}\right)^2 \, du
\le C_D \, M^2 \, |\mathrm{supp}(g)|.
$$ -/
theorem dorronsoro_tsum_le {d N : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ ⦃M : ℝ≥0⦄ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith M g → HasCompactSupport g →
        (∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal
              ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ /
                (2 : ℝ) ^ k) ^ 2)) ≤
          ENNReal.ofReal (C_D * (M : ℝ) ^ 2) * volume (tsupport g) := by
  obtain ⟨C_s, hCs_pos, hCs⟩ := dorronsoro_scalar_tsum_le (d := d) hd hρ
  let C_D : ℝ := ((N : ℝ) + 1) * C_s
  refine ⟨C_D, by positivity, fun M g hg_lip hg_cpt ↦ ?_⟩
  have hcoord_lip : ∀ i : Fin N, LipschitzWith M (fun u ↦ g u i) := fun i ↦ by
    have h1 : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, dist_eq_norm, one_mul] using PiLp.norm_apply_le (x - y) i
    simpa [one_mul, Function.comp_def] using h1.comp hg_lip
  have hcoord_cpt : ∀ i : Fin N, HasCompactSupport (fun u ↦ g u i) := fun i ↦
    hg_cpt.comp_left (g := fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (by simp)
  have hcoord_tsupp : ∀ i : Fin N, tsupport (fun u ↦ g u i) ⊆ tsupport g := fun i ↦
    closure_mono fun u hu ↦ by
      simp only [Function.mem_support, ne_eq] at hu ⊢
      intro h0; exact hu (by simp [h0])
  have hfderiv_coord : ∀ (k : ℤ) (u h : EuclideanSpace ℝ (Fin d)) (i : Fin N),
      (fderiv ℝ (dorronsoroMollify g k) u h) i =
        fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h :=
    fun k u h i ↦ (hasFDerivAt_dorronsoroMollify hg_lip.continuous k u).2 i h
  have hpt : ∀ (k : ℤ) (u h : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal
        ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ / (2 : ℝ) ^ k) ^ 2) =
      ∑ i : Fin N, ENNReal.ofReal
        (((g (u + h) i - g u i -
            fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
              (2 : ℝ) ^ k) ^ 2) := by
    intro k u h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    congr 1
    rw [div_pow, EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, PiLp.sub_apply, PiLp.sub_apply, hfderiv_coord k u h i, Real.norm_eq_abs, sq_abs]
  have hmeas_h : ∀ (k : ℤ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin N),
      Measurable fun h : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (((g (u + h) i - g u i -
          fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
            (2 : ℝ) ^ k) ^ 2) := by
    intro k u i
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact ((((((hcoord_lip i).continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).sub
        (fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u).continuous).div_const _).pow
          2)
  have hmeas_u : ∀ (k : ℤ) (i : Fin N),
      Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal (((g (u + h) i - g u i -
            fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
              (2 : ℝ) ^ k) ^ 2) := by
    intro k i
    have havg_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦
        ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal (((g (u + h) i - g u i -
            fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
              (2 : ℝ) ^ k) ^ 2)) =
        fun u ↦ (∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal (((g (u + h) i - g u i -
            fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
              (2 : ℝ) ^ k) ^ 2)) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k)))⁻¹ :=
      funext fun u ↦ by rw [setLAverage_eq, div_eq_mul_inv]
    rw [havg_eq]
    refine Measurable.mul_const ?_ _
    have hprod : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (((g (p.1 + p.2) i - g p.1 i -
          fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) p.1 p.2) /
            (2 : ℝ) ^ k) ^ 2) := by
      refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
      have hfd_cont := continuous_fderiv_dorronsoroMollifyScalar (hcoord_lip i).continuous k
      have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          g (p.1 + p.2) i - g p.1 i :=
        ((hcoord_lip i).continuous.comp (continuous_fst.add continuous_snd)).sub
          ((hcoord_lip i).continuous.comp continuous_fst)
      have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) p.1 p.2 :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
          (F := ℝ)).continuous.comp ((hfd_cont.comp continuous_fst).prodMk continuous_snd)
      exact ((hc1.sub hc2).div_const _).pow 2
    exact Measurable.lintegral_prod_right' hprod
  have hsplit_k : ∀ k : ℤ,
      (∫⁻ u : EuclideanSpace ℝ (Fin d),
        ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal
            ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ /
              (2 : ℝ) ^ k) ^ 2)) =
      ∑ i : Fin N, ∫⁻ u : EuclideanSpace ℝ (Fin d),
        ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal
            (((g (u + h) i - g u i -
                fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
                  (2 : ℝ) ^ k) ^ 2) := by
    intro k
    have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
        (⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal
            ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ /
              (2 : ℝ) ^ k) ^ 2)) =
        ∑ i : Fin N,
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal
            (((g (u + h) i - g u i -
                fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
                  (2 : ℝ) ^ k) ^ 2) := fun u ↦ by
      rw [setLAverage_eq, div_eq_mul_inv,
        lintegral_congr fun h ↦ hpt k u h,
        lintegral_finsetSum Finset.univ (fun i _ ↦ hmeas_h k u i), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [setLAverage_eq, div_eq_mul_inv]
    simp_rw [hinner]
    exact lintegral_finsetSum Finset.univ (fun i _ ↦ hmeas_u k i)
  simp_rw [hsplit_k]
  rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  calc ∑ i : Fin N, ∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal
              (((g (u + h) i - g u i -
                  fderiv ℝ (dorronsoroMollifyScalar d (fun w ↦ g w i) k) u h) /
                    (2 : ℝ) ^ k) ^ 2)
      ≤ ∑ i : Fin N,
          ENNReal.ofReal (C_s * (M : ℝ) ^ 2) * volume (tsupport (fun u ↦ g u i)) :=
        Finset.sum_le_sum fun i _ ↦ hCs (hcoord_lip i) (hcoord_cpt i)
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (C_s * (M : ℝ) ^ 2) * volume (tsupport g) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (measure_mono (hcoord_tsupp i)) _
    _ = ENNReal.ofReal ((N : ℝ) * (C_s * (M : ℝ) ^ 2)) * volume (tsupport g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (C_D * (M : ℝ) ^ 2) * volume (tsupport g) := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        dsimp [C_D]
        have h1 : 0 ≤ C_s * (M : ℝ) ^ 2 := by positivity
        nlinarith

end VectorDorronsoro

section DyadicCubeDorronsoro

/-- The Euclidean dyadic cube $Q(k, m) = \prod_j [m_j 2^k, (m_j + 1) 2^k) \subseteq \mathbb{R}^d$.
-/
def euclidDyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin d,
    (m j : ℝ) * (2 : ℝ) ^ k ≤ u j ∧ u j < ((m j : ℝ) + 1) * (2 : ℝ) ^ k}

/-- The $3$-fold concentric enlargement $3 Q(k, m)$ of `euclidDyadicCube d k m`. -/
def euclidDyadicCube3 (d : ℕ) (k : ℤ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin d,
    ((m j : ℝ) - 1) * (2 : ℝ) ^ k ≤ u j ∧ u j < ((m j : ℝ) + 2) * (2 : ℝ) ^ k}

/-- Center of the Euclidean dyadic cube $Q(k, m)$. -/
noncomputable def euclidDyadicCenter (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ ((m j : ℝ) + 1 / 2) * (2 : ℝ) ^ k

theorem measurableSet_euclidDyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    MeasurableSet (euclidDyadicCube d k m) := by
  have heq : euclidDyadicCube d k m =
      ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹'
        Set.Ico ((m j : ℝ) * (2 : ℝ) ^ k) (((m j : ℝ) + 1) * (2 : ℝ) ^ k) := by
    ext u; simp [euclidDyadicCube]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj j).continuous.measurable

theorem measurableSet_euclidDyadicCube3 (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    MeasurableSet (euclidDyadicCube3 d k m) := by
  have heq : euclidDyadicCube3 d k m =
      ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹'
        Set.Ico (((m j : ℝ) - 1) * (2 : ℝ) ^ k) (((m j : ℝ) + 2) * (2 : ℝ) ^ k) := by
    ext u; simp [euclidDyadicCube3]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj j).continuous.measurable

@[simp] theorem volume_euclidDyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    volume (euclidDyadicCube d k m) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := by
  have heq : euclidDyadicCube d k m =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun j : Fin d ↦
          Set.Ico ((m j : ℝ) * (2 : ℝ) ^ k) (((m j : ℝ) + 1) * (2 : ℝ) ^ k)) := by
    ext u; simp [euclidDyadicCube]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  have hsub : ∀ j : Fin d,
      ((m j : ℝ) + 1) * (2 : ℝ) ^ k - (m j : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ k :=
    fun j ↦ by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

@[simp] theorem volume_euclidDyadicCube3 (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    volume (euclidDyadicCube3 d k m) = ENNReal.ofReal ((3 * (2 : ℝ) ^ k) ^ d) := by
  have heq : euclidDyadicCube3 d k m =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun j : Fin d ↦
          Set.Ico (((m j : ℝ) - 1) * (2 : ℝ) ^ k) (((m j : ℝ) + 2) * (2 : ℝ) ^ k)) := by
    ext u; simp [euclidDyadicCube3]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  have hsub : ∀ j : Fin d,
      ((m j : ℝ) + 2) * (2 : ℝ) ^ k - ((m j : ℝ) - 1) * (2 : ℝ) ^ k = 3 * (2 : ℝ) ^ k :=
    fun j ↦ by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Affine approximation number $\gamma_g(k, m)$ of a map $g : \mathbb{R}^d \to \mathbb{R}^N$ on
the cube $3 Q(k, m)$ over all affine maps $v \mapsto b + L(v)$ with $\|L\| \le M$. -/
noncomputable def dorronsoroCubeGamma {d N : ℕ} (M : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) (k : ℤ)
    (m : Fin d → ℤ) : ℝ≥0∞ :=
  ⨅ (b : EuclideanSpace ℝ (Fin N))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (_ : ‖L‖ ≤ M),
    ⨍⁻ v in euclidDyadicCube3 d k m,
      ENNReal.ofReal ((‖g v - (b + L v)‖ / (2 : ℝ) ^ k) ^ 2)

/-- **Dyadic-cube Dorronsoro Carleson packing bound.** For $d \ge 1$ and $N \in \mathbb{N}$, there
exists $C_{\mathrm{cube}}(d, N) > 0$ such that every compactly supported $M$-Lipschitz map
$g : \mathbb{R}^d \to \mathbb{R}^N$ satisfies
$\sum_{k \in \mathbb{Z}} \sum_{m \in \mathbb{Z}^d} |Q(k, m)| \cdot \gamma_g(k, m)
\le C_{\mathrm{cube}} M^2 |\mathrm{supp}(g)|$. -/
theorem dorronsoro_dyadic_cube_tsum_le {d N : ℕ} (hd : 1 ≤ d) :
    ∃ C_cube : ℝ, 0 < C_cube ∧
      ∀ ⦃M : ℝ≥0⦄ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith M g → HasCompactSupport g →
        (∑' k : ℤ, ∑' m : Fin d → ℤ,
          volume (euclidDyadicCube d k m) * dorronsoroCubeGamma (M : ℝ) g k m) ≤
          ENNReal.ofReal (C_cube * (M : ℝ) ^ 2) * volume (tsupport g) := by
  let ρ : ℝ := 3 * Real.sqrt d + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨C_D, hCD_pos, hCD⟩ := dorronsoro_tsum_le (d := d) (N := N) hd hρ
  have hvol_ball_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) < ⊤ :=
    measure_ball_lt_top
  let volRatio : ℝ :=
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)).toReal / (3 : ℝ) ^ d + 1
  have hvolRatio_pos : 0 < volRatio := by positivity
  let C_cube : ℝ := volRatio * C_D
  refine ⟨C_cube, by positivity, fun M g hg_lip hg_cpt ↦ ?_⟩
  have hcube_bound : ∀ (k : ℤ) (m : Fin d → ℤ),
      volume (euclidDyadicCube d k m) * dorronsoroCubeGamma (M : ℝ) g k m ≤
        ENNReal.ofReal volRatio *
          ∫⁻ u in euclidDyadicCube d k m,
            ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
              ENNReal.ofReal
                ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ /
                  (2 : ℝ) ^ k) ^ 2) := by
    intro k m
    rw [mul_comm, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_euclidDyadicCube d k m) fun u hu ↦ ?_
    let L := fderiv ℝ (dorronsoroMollify g k) u
    let b := g u - L u
    have hL_le : ‖L‖ ≤ (M : ℝ) := norm_fderiv_dorronsoroMollify_le hg_lip k u
    have hgam_le : dorronsoroCubeGamma (M : ℝ) g k m ≤
        ⨍⁻ v in euclidDyadicCube3 d k m,
          ENNReal.ofReal ((‖g v - g u - L (v - u)‖ / (2 : ℝ) ^ k) ^ 2) := by
      refine (iInf_le _ b).trans ((iInf_le _ L).trans ((iInf_le _ hL_le).trans_eq ?_))
      refine lintegral_congr fun v ↦ ?_
      have heq : g v - (b + L v) = g v - g u - L (v - u) := by
        dsimp only [b]; rw [map_sub]; abel
      rw [heq]
    refine hgam_le.trans ?_
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hsub : (fun h ↦ u + h) ⁻¹' euclidDyadicCube3 d k m ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k) := by
      intro h hh
      rw [Metric.mem_ball, dist_zero_right]
      have hcoord : ∀ j : Fin d, |h j| ≤ 2 * (2 : ℝ) ^ k := fun j ↦ by
        have hu_j := hu j
        have hv_j := hh j
        simp only [PiLp.add_apply] at hv_j
        rw [abs_le]
        constructor <;> linarith
      have hnorm_le : ‖h‖ ≤ 2 * Real.sqrt d * (2 : ℝ) ^ k := by
        have hsq : ‖h‖ ^ 2 ≤ (2 * Real.sqrt d * (2 : ℝ) ^ k) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin d, ‖h j‖ ^ 2
              ≤ ∑ _j : Fin d, (2 * (2 : ℝ) ^ k) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
            _ = (d : ℝ) * (2 * (2 : ℝ) ^ k) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (2 * Real.sqrt d * (2 : ℝ) ^ k) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        exact le_of_sq_le_sq hsq (by positivity)
      calc ‖h‖ ≤ 2 * Real.sqrt d * (2 : ℝ) ^ k := hnorm_le
        _ < ρ * (2 : ℝ) ^ k := by
            refine mul_lt_mul_of_pos_right ?_ hk_pos
            dsimp [ρ]; linarith [Real.sqrt_nonneg d]
    have hvol_ball_k : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k)) =
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ) := by
      have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k) =
          (2 : ℝ) ^ k • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        ext h
        simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set]
        refine ⟨fun hh ↦ ⟨(2 : ℝ) ^ (-k) • h, ?_, ?_⟩, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (2 : ℝ) ^ (-k) * ‖h‖ < (2 : ℝ) ^ (-k) * (ρ * (2 : ℝ) ^ k) :=
                mul_lt_mul_of_pos_left hh (by positivity)
            _ = ρ * ((2 : ℝ) ^ (-k) * (2 : ℝ) ^ k) := by ring
            _ = ρ := by rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
        · rw [smul_smul, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_smul]
        · rintro ⟨z, hz, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg hk_pos.le, mul_comm]
          exact mul_lt_mul_of_pos_right hz hk_pos
      rw [hball_eq, Measure.addHaar_smul_of_nonneg volume hk_pos.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hk_pos.le]
    have hvol_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k)) ≤
        ENNReal.ofReal volRatio * volume (euclidDyadicCube3 d k m) := by
      rw [hvol_ball_k, volume_euclidDyadicCube3, mul_pow,
        ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal ((3 : ℝ) ^ d)),
        mul_left_comm]
      refine mul_le_mul_right ?_ _
      have h1 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)).toReal ≤
          volRatio * (3 : ℝ) ^ d := by
        dsimp [volRatio]
        field_simp
        linarith [pow_pos (by norm_num : (0 : ℝ) < 3) d]
      rw [← ENNReal.ofReal_toReal hvol_ball_lt.ne, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlint_le : ∫⁻ v in euclidDyadicCube3 d k m,
        ENNReal.ofReal ((‖g v - g u - L (v - u)‖ / (2 : ℝ) ^ k) ^ 2) ≤
        ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
          ENNReal.ofReal ((‖g (u + h) - g u - L h‖ / (2 : ℝ) ^ k) ^ 2) := by
      have htr : ∫⁻ v in euclidDyadicCube3 d k m,
          ENNReal.ofReal ((‖g v - g u - L (v - u)‖ / (2 : ℝ) ^ k) ^ 2) =
          ∫⁻ h in (fun h ↦ u + h) ⁻¹' euclidDyadicCube3 d k m,
            ENNReal.ofReal ((‖g (u + h) - g u - L h‖ / (2 : ℝ) ^ k) ^ 2) := by
        have hfm : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal ((‖g v - g u - L (v - u)‖ / (2 : ℝ) ^ k) ^ 2) :=
          ENNReal.measurable_ofReal.comp
            ((continuous_norm.comp (((hg_lip.continuous.sub continuous_const).sub
              (L.continuous.comp (continuous_id.sub continuous_const))))).div_const _ |>.pow
              2).measurable
        have h1 := setLIntegral_map (μ := volume) (g := fun h ↦ u + h)
          (measurableSet_euclidDyadicCube3 d k m) hfm
          (continuous_const.add continuous_id).measurable
        rw [map_add_left_eq_self volume u] at h1
        simpa [add_sub_cancel_left] using h1
      rw [htr]
      exact lintegral_mono_set hsub
    have hmul_div : ∀ a b c : ℝ≥0∞, a * (b / c) = (a * b) / c :=
      fun a b c ↦ by simp only [div_eq_mul_inv, mul_assoc]
    have hdiv_mul : ∀ a b c : ℝ≥0∞, (a / b) * c = (a * c) / b :=
      fun a b c ↦ by simp only [div_eq_mul_inv, mul_right_comm]
    rw [setLAverage_eq, setLAverage_eq, hmul_div]
    have h3_pos : volume (euclidDyadicCube3 d k m) ≠ 0 := by
      rw [volume_euclidDyadicCube3]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h3_top : volume (euclidDyadicCube3 d k m) ≠ ⊤ := by
      rw [volume_euclidDyadicCube3]; exact ENNReal.ofReal_ne_top
    have hball_pos :
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k)) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 (by positivity)).ne'
    have hball_top :
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k)) ≠ ⊤ :=
      measure_ball_lt_top.ne
    rw [ENNReal.div_le_iff h3_pos h3_top, hdiv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hball_pos) (Or.inl hball_top)]
    calc (∫⁻ v in euclidDyadicCube3 d k m,
            ENNReal.ofReal ((‖g v - g u - L (v - u)‖ / (2 : ℝ) ^ k) ^ 2)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k))
        ≤ (∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal ((‖g (u + h) - g u - L h‖ / (2 : ℝ) ^ k) ^ 2)) *
          (ENNReal.ofReal volRatio * volume (euclidDyadicCube3 d k m)) :=
          mul_le_mul' hlint_le hvol_le
      _ = ENNReal.ofReal volRatio *
            (∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
              ENNReal.ofReal ((‖g (u + h) - g u - L h‖ / (2 : ℝ) ^ k) ^ 2)) *
            volume (euclidDyadicCube3 d k m) := by ring
  have hpart : ∀ k : ℤ, (⋃ m : Fin d → ℤ, euclidDyadicCube d k m) = Set.univ ∧
      Pairwise fun m₁ m₂ : Fin d → ℤ ↦
        Disjoint (euclidDyadicCube d k m₁) (euclidDyadicCube d k m₂) := by
    intro k
    refine ⟨?_, ?_⟩
    · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun j ↦ ⌊u j / (2 : ℝ) ^ k⌋, fun j ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact ⟨(le_div_iff₀ hk_pos).mp (Int.floor_le _),
        (div_lt_iff₀ hk_pos).mp (Int.lt_floor_add_one _)⟩
    · intro m₁ m₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      apply hne; ext j
      have h1 := hu₁ j; have h2 := hu₂ j
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hfl₁ : ⌊u j / (2 : ℝ) ^ k⌋ = m₁ j :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hk_pos).mpr h1.1, (div_lt_iff₀ hk_pos).mpr h1.2⟩
      have hfl₂ : ⌊u j / (2 : ℝ) ^ k⌋ = m₂ j :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hk_pos).mpr h2.1, (div_lt_iff₀ hk_pos).mpr h2.2⟩
      exact hfl₁.symm.trans hfl₂
  calc (∑' k : ℤ, ∑' m : Fin d → ℤ,
          volume (euclidDyadicCube d k m) * dorronsoroCubeGamma (M : ℝ) g k m)
      ≤ ∑' k : ℤ, ∑' m : Fin d → ℤ, ENNReal.ofReal volRatio *
          ∫⁻ u in euclidDyadicCube d k m,
            ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
              ENNReal.ofReal
                ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ /
                  (2 : ℝ) ^ k) ^ 2) :=
        tsum_le_tsum fun k ↦ tsum_le_tsum fun m ↦ hcube_bound k m
    _ = ENNReal.ofReal volRatio * ∑' k : ℤ, ∫⁻ u,
          ⨍⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ * (2 : ℝ) ^ k),
            ENNReal.ofReal
              ((‖g (u + h) - g u - fderiv ℝ (dorronsoroMollify g k) u h‖ /
                (2 : ℝ) ^ k) ^ 2) := by
        simp_rw [ENNReal.tsum_mul_left]
        congr 1; refine tsum_congr fun k ↦ ?_
        rw [← lintegral_iUnion (measurableSet_euclidDyadicCube d k) (hpart k).2,
          (hpart k).1, Measure.restrict_univ]
    _ ≤ ENNReal.ofReal volRatio * (ENNReal.ofReal (C_D * (M : ℝ) ^ 2) * volume (tsupport g)) :=
        mul_le_mul_right (hCD hg_lip hg_cpt) _
    _ = ENNReal.ofReal (C_cube * (M : ℝ) ^ 2) * volume (tsupport g) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hvolRatio_pos.le]
        congr 2; dsimp [C_cube]; ring

/-- **$L^2$-to-$L^\infty$ Lipschitz upgrade on cubes.** If $h : \mathbb{R}^d \to \mathbb{R}^N$ is
$K$-Lipschitz on $3 Q(k, m)$ ($K > 0$) and has small normalized $L^2$ average on $3 Q(k, m)$,
then $\sup_{v \in 3 Q(k, m)} \|h(v)\| \le \varepsilon \cdot 2^k$. -/
theorem norm_le_of_setLAverage_sq_le_of_lipschitzOn {d N : ℕ} {K ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ ⦃k : ℤ⦄ ⦃m : Fin d → ℤ⦄
        ⦃h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzOnWith (Real.toNNReal K) h (euclidDyadicCube3 d k m) →
        (⨍⁻ v in euclidDyadicCube3 d k m, ENNReal.ofReal ((‖h v‖ / (2 : ℝ) ^ k) ^ 2)) ≤
          ENNReal.ofReal η →
        ∀ v ∈ euclidDyadicCube3 d k m, ‖h v‖ ≤ ε * (2 : ℝ) ^ k := by
  let s : ℝ := min (ε / (2 * K * (Real.sqrt d + 1))) 1
  have hs_pos : 0 < s := lt_min (by positivity) zero_lt_one
  have hs_le1 : s ≤ 1 := min_le_right _ _
  let η : ℝ := (ε / 2) ^ 2 * (s / 3) ^ d / 2
  have hη_pos : 0 < η := by positivity
  refine ⟨η, hη_pos, fun k m h hlip havg v hv ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let lo : Fin d → ℝ := fun j ↦
    if v j + s * (2 : ℝ) ^ k ≤ ((m j : ℝ) + 2) * (2 : ℝ) ^ k
    then v j
    else v j - s * (2 : ℝ) ^ k
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | ∀ j : Fin d, lo j ≤ w j ∧ w j < lo j + s * (2 : ℝ) ^ k}
  have hS_sub : S ⊆ euclidDyadicCube3 d k m := by
    intro w hw j
    have hvj := hv j
    have hwj := hw j
    dsimp only [lo] at hwj
    split_ifs at hwj with hif
    · exact ⟨hvj.1.trans hwj.1, hwj.2.trans_le hif⟩
    · push Not at hif
      constructor
      · have h1 : s * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hs_le1 hk_pos.le
        linarith
      · linarith
  have hS_vol : volume S = ENNReal.ofReal ((s * (2 : ℝ) ^ k) ^ d) := by
    have heq : S = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun j : Fin d ↦ Set.Ico (lo j) (lo j + s * (2 : ℝ) ^ k)) := by
      ext w; simp [S]
    rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
      Real.volume_pi_Ico]
    simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hS_lower : ∀ w ∈ S, (ε / 2) * (2 : ℝ) ^ k ≤ ‖h w‖ := by
    intro w hw
    have hdist : dist w v ≤ Real.sqrt d * (s * (2 : ℝ) ^ k) := by
      rw [dist_eq_norm]
      have hsq : ‖w - v‖ ^ 2 ≤ (Real.sqrt d * (s * (2 : ℝ) ^ k)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin d, ‖(w - v) j‖ ^ 2
            ≤ ∑ _j : Fin d, (s * (2 : ℝ) ^ k) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              have hwj := hw j
              dsimp only [lo] at hwj
              have habs : |w j - v j| ≤ s * (2 : ℝ) ^ k := by
                split_ifs at hwj <;> rw [abs_le] <;> constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (d : ℝ) * (s * (2 : ℝ) ^ k) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (Real.sqrt d * (s * (2 : ℝ) ^ k)) ^ 2 := by
              rw [mul_pow (Real.sqrt d), Real.sq_sqrt (Nat.cast_nonneg d)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiff : ‖h w - h v‖ ≤ (ε / 2) * (2 : ℝ) ^ k := by
      have hl := hlip.dist_le_mul w (hS_sub hw) v hv
      rw [dist_eq_norm, Real.coe_toNNReal K hK.le] at hl
      have hs_le' : s ≤ ε / (2 * K * (Real.sqrt d + 1)) := min_le_left _ _
      have hKs : K * Real.sqrt d * s ≤ ε / 2 := by
        have h1 : K * Real.sqrt d * s ≤
            K * (Real.sqrt d + 1) * (ε / (2 * K * (Real.sqrt d + 1))) := by
          have h2 : K * Real.sqrt d ≤ K * (Real.sqrt d + 1) := by nlinarith
          exact mul_le_mul h2 hs_le' hs_pos.le (by positivity)
        have h2 : K * (Real.sqrt d + 1) * (ε / (2 * K * (Real.sqrt d + 1))) = ε / 2 := by
          field_simp [hK.ne', (by positivity : (0 : ℝ) < Real.sqrt d + 1).ne']
        linarith
      calc ‖h w - h v‖ ≤ K * dist w v := hl
        _ ≤ K * (Real.sqrt d * (s * (2 : ℝ) ^ k)) := mul_le_mul_of_nonneg_left hdist hK.le
        _ = (K * Real.sqrt d * s) * (2 : ℝ) ^ k := by ring
        _ ≤ (ε / 2) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hKs hk_pos.le
    have htri : ‖h v‖ ≤ ‖h w‖ + ‖h v - h w‖ := by
      simpa [add_sub_cancel] using norm_add_le (h w) (h v - h w)
    rw [norm_sub_rev] at htri
    linarith
  have hlower_avg : ENNReal.ofReal ((ε / 2) ^ 2 * (s / 3) ^ d) ≤
      ⨍⁻ w in euclidDyadicCube3 d k m, ENNReal.ofReal ((‖h w‖ / (2 : ℝ) ^ k) ^ 2) := by
    rw [setLAverage_eq]
    have hlint : ENNReal.ofReal ((ε / 2) ^ 2) * volume S ≤
        ∫⁻ w in euclidDyadicCube3 d k m, ENNReal.ofReal ((‖h w‖ / (2 : ℝ) ^ k) ^ 2) := by
      calc ENNReal.ofReal ((ε / 2) ^ 2) * volume S
          = ∫⁻ _w in S, ENNReal.ofReal ((ε / 2) ^ 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ w in S, ENNReal.ofReal ((‖h w‖ / (2 : ℝ) ^ k) ^ 2) := by
            refine setLIntegral_mono_ae' ?_ (ae_of_all _ fun w hw ↦ ?_)
            · have heq : S = ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹'
                  Set.Ico (lo j) (lo j + s * (2 : ℝ) ^ k) := by ext w; simp [S]
              rw [heq]
              exact MeasurableSet.iInter fun j ↦
                measurableSet_Ico.preimage (EuclideanSpace.proj j).continuous.measurable
            · refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
              rw [le_div_iff₀ hk_pos]
              exact hS_lower w hw
        _ ≤ ∫⁻ w in euclidDyadicCube3 d k m,
              ENNReal.ofReal ((‖h w‖ / (2 : ℝ) ^ k) ^ 2) :=
            lintegral_mono_set hS_sub
    have h3_pos : volume (euclidDyadicCube3 d k m) ≠ 0 := by
      rw [volume_euclidDyadicCube3]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h3_top : volume (euclidDyadicCube3 d k m) ≠ ⊤ := by
      rw [volume_euclidDyadicCube3]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl h3_pos) (Or.inl h3_top)]
    refine le_trans ?_ hlint
    rw [volume_euclidDyadicCube3, hS_vol, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [div_pow s 3, mul_pow, mul_pow]
    field_simp
  have hcontra : (ε / 2) ^ 2 * (s / 3) ^ d ≤ η :=
    (ENNReal.ofReal_le_ofReal_iff hη_pos.le).mp (hlower_avg.trans havg)
  dsimp [η] at hcontra
  have hpos' : 0 < (ε / 2) ^ 2 * (s / 3) ^ d := by positivity
  linarith

end DyadicCubeDorronsoro

end MeasureTheory
