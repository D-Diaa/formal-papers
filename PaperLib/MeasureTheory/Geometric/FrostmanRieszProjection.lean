module

public import PaperLib.MeasureTheory.Geometric.RieszEnergy

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Planar Orthogonal Projections and Kaufman's Proof of Marstrand's Theorem

This module develops explicit planar orthogonal projections `PaperLib.MeasureTheory.planarOrthProj`,
Kaufman's subcritical angular kernel bound on `[0, 2π]`, Kaufman's potential-theoretic proof of
Marstrand's orthogonal projection theorem built directly on canonical `MeasureTheory.rieszEnergy`,
and a sharp planar segment witness example (including the exceptional projection angle `θ = π / 2`)
under standard Lean axioms.

## Main declarations

* `PaperLib.MeasureTheory.planarOrthProj`: the explicit planar orthogonal projection
  `x ↦ x 0 * cos θ + x 1 * sin θ` on `EuclideanSpace ℝ (Fin 2)` with continuity, measurability,
  and `1`-Lipschitz API.
* `PaperLib.MeasureTheory.kaufman_planar_angular_kernel_bound`: subcritical angular kernel bound
  `∫_{[0, 2π]} |π_θ(x)|^{-s} dθ ≤ C ‖x‖^{-s}` for `0 < s < 1`.
* `PaperLib.MeasureTheory.marstrand_rieszEnergy_orthogonalProjection`: Kaufman's potential-theoretic
  proof of Marstrand's planar projection theorem via Tonelli's theorem on
  `MeasureTheory.rieszEnergy`.
* Planar segment projection witness (unnamed `example`): positive almost-everywhere dimension `1`
  and negative exceptional angle `θ = π / 2` witness on the horizontal unit segment.

## Source correspondence

* `def:fmrk_planar_proj`, `prop:fmrk_planar_proj_props`: `PaperLib.MeasureTheory.planarOrthProj`,
  `PaperLib.MeasureTheory.planarOrthProj_apply`, `PaperLib.MeasureTheory.planarOrthProj_zero`,
  `PaperLib.MeasureTheory.planarOrthProj_sub`,
  `PaperLib.MeasureTheory.continuous_planarOrthProj`,
  `PaperLib.MeasureTheory.continuous_planarOrthProj_uncurry`,
  `PaperLib.MeasureTheory.measurable_planarOrthProj`,
  `PaperLib.MeasureTheory.lipschitzWith_planarOrthProj`.
* `lem:fmrk_kaufman_kernel`: `PaperLib.MeasureTheory.kaufman_planar_angular_kernel_bound`.
* `thm:fmrk_marstrand_planar`: `PaperLib.MeasureTheory.marstrand_rieszEnergy_orthogonalProjection`.
* `ex:fmrk_witness`: unnamed planar segment projection witness `example`.

## References

* K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., John Wiley
  & Sons, 2014, ISBN 978-1-119-94239-9.
* R. Kaufman, *On Hausdorff dimension of projections*, Mathematika **15** (1968), no. 2, 153–155,
  doi:10.1112/s0025579300002503.
* J. M. Marstrand, *Some fundamental geometrical properties of plane sets of fractional dimensions*,
  Proc. London Math. Soc. (3) **4** (1954), 257–302, doi:10.1112/plms/s3-4.1.257.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, Cambridge, 1995,
  doi:10.1017/cbo9780511623813, ISBN 0-521-46576-1.
-/

open Set Filter MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

public section

namespace PaperLib.MeasureTheory

/-! ### Section 1: Planar Orthogonal Projections -/

/-- Orthogonal projection of a planar vector `x ∈ ℝ²` onto the unit direction `(cos θ, sin θ)`. -/
noncomputable def planarOrthProj (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * Real.cos θ + x 1 * Real.sin θ

/-- Coordinate formula for `planarOrthProj`. -/
theorem planarOrthProj_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarOrthProj θ x = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  rfl

/-- `planarOrthProj θ` sends the origin to `0`. -/
@[simp]
theorem planarOrthProj_zero (θ : ℝ) : planarOrthProj θ 0 = 0 := by
  simp [planarOrthProj_apply]

/-- Additivity / difference linearity of `planarOrthProj θ`. -/
theorem planarOrthProj_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarOrthProj θ (x - y) = planarOrthProj θ x - planarOrthProj θ y := by
  simp only [planarOrthProj_apply, PiLp.sub_apply]
  ring

/-- Continuity of `planarOrthProj θ` in the spatial variable. -/
@[fun_prop]
theorem continuous_planarOrthProj (θ : ℝ) : Continuous (planarOrthProj θ) := by
  simp only [show planarOrthProj θ = fun x ↦ x 0 * Real.cos θ + x 1 * Real.sin θ from
    funext (planarOrthProj_apply θ)]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (h0.mul continuous_const).add (h1.mul continuous_const)

/-- Joint continuity of `(θ, x) ↦ planarOrthProj θ x`. -/
@[fun_prop]
theorem continuous_planarOrthProj_uncurry :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarOrthProj p.1 p.2 := by
  simp only [planarOrthProj_apply]
  have h0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
  have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
  have hcos : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.cos p.1 :=
    Real.continuous_cos.comp continuous_fst
  have hsin : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin p.1 :=
    Real.continuous_sin.comp continuous_fst
  exact (h0.mul hcos).add (h1.mul hsin)

/-- Borel measurability of `planarOrthProj θ`. -/
@[fun_prop]
theorem measurable_planarOrthProj (θ : ℝ) : Measurable (planarOrthProj θ) :=
  (continuous_planarOrthProj θ).measurable

/-- `planarOrthProj θ` is `1`-Lipschitz (a contraction) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_planarOrthProj (θ : ℝ) : LipschitzWith 1 (planarOrthProj θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← planarOrthProj_sub, dist_eq_norm]
  have hsq : (planarOrthProj θ (x - y)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hnorm : ‖x - y‖ ^ 2 = ((x - y) 0) ^ 2 + ((x - y) 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [planarOrthProj_apply, hnorm]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg ((x - y) 0 * Real.sin θ - (x - y) 1 * Real.cos θ)]
  have h1 : |planarOrthProj θ (x - y)| ≤ |‖x - y‖| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _)] at h1

private theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem exists_polar_angle_fin_two {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∃ φ : ℝ, x 0 = ‖x‖ * Real.cos φ ∧ x 1 = ‖x‖ * Real.sin φ := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hznorm : ‖z‖ = ‖x‖ := by
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_fin_two, Complex.sq_norm, Complex.normSq_apply]
      simp [z, sq]
    nlinarith [norm_nonneg z, norm_nonneg x]
  refine ⟨z.arg, ?_, ?_⟩
  · have hc := Complex.cos_arg (show z ≠ 0 by
      intro hz; rw [hz, norm_zero] at hznorm; linarith)
    rw [hznorm] at hc
    have hre : z.re = x 0 := rfl
    rw [hre] at hc
    field_simp [hnorm_pos.ne'] at hc ⊢
    linarith
  · have hs := Complex.sin_arg z
    rw [hznorm] at hs
    have him : z.im = x 1 := rfl
    rw [him] at hs
    field_simp [hnorm_pos.ne'] at hs ⊢
    linarith

private theorem setLIntegral_Ioc_periodic_sub {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f T) (φ : ℝ) :
    ∫⁻ θ in Ioc (0 : ℝ) T, f (θ - φ) ∂volume = ∫⁻ u in Ioc (0 : ℝ) T, f u ∂volume := by
  have hshift1 :
      ∫⁻ θ in Ioc (0 : ℝ) T, f (θ - φ) ∂volume =
        ∫⁻ u in Ioc (-φ) (T - φ), f u ∂volume := by
    have hmp : MeasurePreserving (fun θ : ℝ ↦ θ - φ) volume volume :=
      measurePreserving_sub_right volume φ
    have himg : (fun θ : ℝ ↦ θ - φ) ⁻¹' Ioc (-φ) (T - φ) = Ioc 0 T := by
      ext θ; simp [sub_eq_add_neg]
    rw [← himg]
    exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight φ) f _
  rw [hshift1]
  set k : ℤ := ⌊(-φ) / T⌋
  set c : ℝ := -φ - (k : ℝ) * T
  have hc0 : 0 ≤ c := by
    have hle : (k : ℝ) ≤ (-φ) / T := Int.floor_le _
    have := (le_div_iff₀ hT).mp hle
    linarith
  have hcT : c < T := by
    have hlt : (-φ) / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ hT).mp hlt
    linarith
  have hshift2 :
      ∫⁻ u in Ioc (-φ) (T - φ), f u ∂volume =
        ∫⁻ u in Ioc c (c + T), f u ∂volume := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ u + (k : ℝ) * T) volume volume :=
      measurePreserving_add_right volume ((k : ℝ) * T)
    have hper_k : ∀ u : ℝ, f (u + (k : ℝ) * T) = f u := fun u ↦ by
      simpa [mul_comm] using hf.int_mul k u
    have himg : (fun u : ℝ ↦ u + (k : ℝ) * T) ⁻¹' Ioc (-φ) (T - φ) = Ioc c (c + T) := by
      ext u; simp only [mem_preimage, mem_Ioc, c]; constructor <;> intro ⟨h1,
        h2⟩ <;> constructor <;>
        linarith
    calc
      ∫⁻ u in Ioc (-φ) (T - φ), f u ∂volume
          = ∫⁻ u in (fun u : ℝ ↦ u + (k : ℝ) * T) ⁻¹' Ioc (-φ) (T - φ),
              f (u + (k : ℝ) * T) ∂volume :=
            (hmp.setLIntegral_comp_preimage_emb
              (measurableEmbedding_addRight ((k : ℝ) * T)) f _).symm
      _ = ∫⁻ u in Ioc c (c + T), f u ∂volume := by
            rw [himg]; exact setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hper_k u
  rw [hshift2]
  have hunion1 : Ioc c (c + T) = Ioc c T ∪ Ioc T (c + T) :=
    (Ioc_union_Ioc_eq_Ioc hcT.le (by linarith)).symm
  have hdisj1 : Disjoint (Ioc c T) (Ioc T (c + T)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion1, lintegral_union measurableSet_Ioc hdisj1]
  have htail : ∫⁻ u in Ioc T (c + T), f u ∂volume = ∫⁻ v in Ioc 0 c, f v ∂volume := by
    have hmp : MeasurePreserving (fun v : ℝ ↦ v + T) volume volume :=
      measurePreserving_add_right volume T
    have himg : (fun v : ℝ ↦ v + T) ⁻¹' Ioc T (c + T) = Ioc 0 c := by
      ext v; simp
    calc
      ∫⁻ u in Ioc T (c + T), f u ∂volume
          = ∫⁻ v in (fun v : ℝ ↦ v + T) ⁻¹' Ioc T (c + T), f (v + T) ∂volume :=
            (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight T) f _).symm
      _ = ∫⁻ v in Ioc 0 c, f v ∂volume := by
            rw [himg]; exact setLIntegral_congr_fun measurableSet_Ioc fun v _ ↦ hf v
  rw [htail, add_comm]
  have hunion2 : Ioc (0 : ℝ) T = Ioc 0 c ∪ Ioc c T :=
    (Ioc_union_Ioc_eq_Ioc hc0 hcT.le).symm
  have hdisj2 : Disjoint (Ioc (0 : ℝ) c) (Ioc c T) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  rw [← lintegral_union measurableSet_Ioc hdisj2, ← hunion2]

private theorem lintegral_rpow_neg_Ioc_lt_top {s : ℝ} (hs1 : s < 1) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal t ^ (-s) ∂volume < ⊤ := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hintOn : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint
  have hlt : ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (-s)) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hintOn.2
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht ↦ ?_)
    have hnn : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.1.le (-s)
    rw [Real.eNorm_eq_ofReal hnn]
  refine lt_of_eq_of_lt ?_ hlt
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  exact ENNReal.ofReal_rpow_of_pos ht.1

private theorem lintegral_abs_cos_rpow_neg_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ u in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume < ⊤ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : ∫⁻ t in Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal t ^ (-s) ∂volume < ⊤ :=
    lintegral_rpow_neg_Ioc_lt_top hs1 (by positivity)
  have hconst_lt : ENNReal.ofReal (2 / Real.pi) ^ (-s) < ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact ENNReal.ofReal_lt_top
  have hquarter : ∀ (a : ℝ) (sgn : Bool),
      ∫⁻ u in Ioc a (a + Real.pi / 2),
        ENNReal.ofReal (2 / Real.pi *
          if sgn then (a + Real.pi / 2 - u) else (u - a)) ^ (-s) ∂volume < ⊤ := by
    intro a sgn
    have hpull : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal (2 / Real.pi * t) ^ (-s) =
          ENNReal.ofReal (2 / Real.pi) ^ (-s) * ENNReal.ofReal t ^ (-s) := by
      intro t ht
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (ENNReal.ofReal_pos.mpr ht).ne']
    cases sgn
    · have hmp : MeasurePreserving (fun u : ℝ ↦ u - a) volume volume :=
        measurePreserving_sub_right volume a
      have himg : (fun u : ℝ ↦ u - a) ⁻¹' Ioc 0 (Real.pi / 2) = Ioc a (a + Real.pi / 2) := by
        ext u; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have heq :
          ∫⁻ u in Ioc a (a + Real.pi / 2), ENNReal.ofReal (2 / Real.pi * (u - a)) ^ (-s) ∂volume =
            ∫⁻ t in Ioc 0 (Real.pi / 2), ENNReal.ofReal (2 / Real.pi * t) ^ (-s) ∂volume := by
        rw [← himg]
        exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight a)
          (fun t ↦ ENNReal.ofReal (2 / Real.pi * t) ^ (-s)) _
      simpa only [Bool.false_eq_true, ↓reduceIte, heq] using by
        have hcongr :
            ∫⁻ t in Ioc 0 (Real.pi / 2), ENNReal.ofReal (2 / Real.pi * t) ^ (-s) ∂volume =
              ENNReal.ofReal (2 / Real.pi) ^ (-s) *
                ∫⁻ t in Ioc 0 (Real.pi / 2), ENNReal.ofReal t ^ (-s) ∂volume := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hpull t ht.1
        rw [hcongr]
        exact ENNReal.mul_lt_top hconst_lt hbase
    · have hmp : MeasurePreserving (fun u : ℝ ↦ a + Real.pi / 2 - u) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left volume (a + Real.pi / 2)).comp
            (Measure.measurePreserving_neg volume)
      have hIoc_eq : Ioc a (a + Real.pi / 2) =ᵐ[volume] Ico a (a + Real.pi / 2) :=
        Ico_ae_eq_Ioc.symm
      have himg :
          (fun u : ℝ ↦ a + Real.pi / 2 - u) ⁻¹' Ioc 0 (Real.pi / 2) =
            Ico a (a + Real.pi / 2) := by
        ext u; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have heq :
          ∫⁻ u in Ioc a (a + Real.pi / 2),
              ENNReal.ofReal (2 / Real.pi * (a + Real.pi / 2 - u)) ^ (-s) ∂volume =
            ∫⁻ t in Ioc 0 (Real.pi / 2), ENNReal.ofReal (2 / Real.pi * t) ^ (-s) ∂volume := by
        rw [setLIntegral_congr hIoc_eq, ← himg]
        exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft (a + Real.pi / 2))
          (fun t ↦ ENNReal.ofReal (2 / Real.pi * t) ^ (-s)) _
      simpa only [↓reduceIte, heq] using by
        have hcongr :
            ∫⁻ t in Ioc 0 (Real.pi / 2), ENNReal.ofReal (2 / Real.pi * t) ^ (-s) ∂volume =
              ENNReal.ofReal (2 / Real.pi) ^ (-s) *
                ∫⁻ t in Ioc 0 (Real.pi / 2), ENNReal.ofReal t ^ (-s) ∂volume := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hpull t ht.1
        rw [hcongr]
        exact ENNReal.mul_lt_top hconst_lt hbase
  have hneg : -s ≤ 0 := by linarith
  have hq1 : ∫⁻ u in Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ (hquarter 0 true)
    simp only [zero_add, ↓reduceIte]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu ↦ ?_)
    have hv0 : 0 ≤ Real.pi / 2 - u := by linarith [hu.2]
    have hv1 : Real.pi / 2 - u ≤ Real.pi / 2 := by linarith [hu.1]
    have hsin : 2 / Real.pi * (Real.pi / 2 - u) ≤ Real.sin (Real.pi / 2 - u) :=
      Real.mul_le_sin hv0 hv1
    rw [Real.sin_pi_div_two_sub] at hsin
    have habs : 2 / Real.pi * (Real.pi / 2 - u) ≤ |Real.cos u| :=
      hsin.trans (le_abs_self _)
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal habs) hneg
  have hq2 :
      ∫⁻ u in Ioc (Real.pi / 2) Real.pi, ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume < ⊤ := by
    have hrew : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    have hq := hquarter (Real.pi / 2) false
    rw [hrew] at hq
    refine lt_of_le_of_lt ?_ hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu ↦ ?_)
    have hv0 : 0 ≤ u - Real.pi / 2 := by linarith [hu.1]
    have hv1 : u - Real.pi / 2 ≤ Real.pi / 2 := by linarith [hu.2]
    have hsin : 2 / Real.pi * (u - Real.pi / 2) ≤ Real.sin (u - Real.pi / 2) :=
      Real.mul_le_sin hv0 hv1
    have hcos : Real.sin (u - Real.pi / 2) = -Real.cos u := by
      rw [Real.sin_sub_pi_div_two]
    rw [hcos] at hsin
    have habs : 2 / Real.pi * (u - Real.pi / 2) ≤ |Real.cos u| :=
      hsin.trans (neg_le_abs _)
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal habs) hneg
  have hq3 :
      ∫⁻ u in Ioc Real.pi (Real.pi + Real.pi / 2),
        ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ (hquarter Real.pi true)
    simp only [↓reduceIte]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu ↦ ?_)
    have hv0 : 0 ≤ Real.pi + Real.pi / 2 - u := by linarith [hu.2]
    have hv1 : Real.pi + Real.pi / 2 - u ≤ Real.pi / 2 := by linarith [hu.1]
    have hsin : 2 / Real.pi * (Real.pi + Real.pi / 2 - u) ≤
        Real.sin (Real.pi + Real.pi / 2 - u) := Real.mul_le_sin hv0 hv1
    have hcos : Real.sin (Real.pi + Real.pi / 2 - u) = -Real.cos u := by
      have : Real.pi + Real.pi / 2 - u = (Real.pi / 2 - u) + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two_sub]
    rw [hcos] at hsin
    have habs : 2 / Real.pi * (Real.pi + Real.pi / 2 - u) ≤ |Real.cos u| :=
      hsin.trans (neg_le_abs _)
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal habs) hneg
  have hq4 :
      ∫⁻ u in Ioc (Real.pi + Real.pi / 2) (2 * Real.pi),
        ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume < ⊤ := by
    have hrew : Real.pi + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi := by ring
    have hq := hquarter (Real.pi + Real.pi / 2) false
    rw [hrew] at hq
    refine lt_of_le_of_lt ?_ hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun u hu ↦ ?_)
    have hv0 : 0 ≤ u - (Real.pi + Real.pi / 2) := by linarith [hu.1]
    have hv1 : u - (Real.pi + Real.pi / 2) ≤ Real.pi / 2 := by linarith [hu.2]
    have hsin : 2 / Real.pi * (u - (Real.pi + Real.pi / 2)) ≤
        Real.sin (u - (Real.pi + Real.pi / 2)) := Real.mul_le_sin hv0 hv1
    have hcos : Real.sin (u - (Real.pi + Real.pi / 2)) = Real.cos u := by
      have : u - (Real.pi + Real.pi / 2) = (u - Real.pi / 2) - Real.pi := by ring
      rw [this, Real.sin_sub_pi, Real.sin_sub_pi_div_two, neg_neg]
    rw [hcos] at hsin
    have habs : 2 / Real.pi * (u - (Real.pi + Real.pi / 2)) ≤ |Real.cos u| :=
      hsin.trans (le_abs_self _)
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal habs) hneg
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have hsplit1 : Ioc (0 : ℝ) (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc hpi.le (by linarith)).symm
  have hsplit2 : Ioc (0 : ℝ) Real.pi = Ioc 0 (Real.pi / 2) ∪ Ioc (Real.pi / 2) Real.pi :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have hsplit3 : Ioc Real.pi (2 * Real.pi) =
      Ioc Real.pi (Real.pi + Real.pi / 2) ∪ Ioc (Real.pi + Real.pi / 2) (2 * Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  rw [hsplit1, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    hsplit2, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    hsplit3, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hq1, hq2⟩, ENNReal.add_lt_top.mpr ⟨hq3,
    hq4⟩⟩

/-- **Kaufman's planar angular kernel bound**: for `0 < s < 1`, there exists `C > 0` such that
for every `x ∈ ℝ²`,
`∫⁻ θ in [0, 2π], |planarOrthProj θ x|^{-s} dθ ≤ C * edist x 0 ^ (-s)`. -/
theorem kaufman_planar_angular_kernel_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal |planarOrthProj θ x| ^ (-s) ∂volume ≤
      ENNReal.ofReal C * edist x 0 ^ (-s) := by
  let I : ℝ≥0∞ :=
    ∫⁻ u in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume
  have hI_lt : I < ⊤ := lintegral_abs_cos_rpow_neg_lt_top hs0 hs1
  let C : ℝ := I.toReal + 1
  have hC : 0 < C := by positivity
  have hIC : I ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hI_lt.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨C, hC, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [edist_self, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · obtain ⟨φ, hx0, hx1⟩ := exists_polar_angle_fin_two hx
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hproj : ∀ θ : ℝ, |planarOrthProj θ x| = ‖x‖ * |Real.cos (θ - φ)| := fun θ ↦ by
      have h1 : planarOrthProj θ x = ‖x‖ * Real.cos (θ - φ) := by
        rw [planarOrthProj_apply, hx0, hx1, Real.cos_sub]
        ring
      rw [h1, abs_mul, abs_of_pos hnorm_pos]
    have hkernel : ∀ θ : ℝ,
        ENNReal.ofReal |planarOrthProj θ x| ^ (-s) =
          edist x 0 ^ (-s) * ENNReal.ofReal |Real.cos (θ - φ)| ^ (-s) := fun θ ↦ by
      rw [hproj θ, ENNReal.ofReal_mul hnorm_pos.le, edist_zero_right, ← ofReal_norm]
      rcases eq_or_ne |Real.cos (θ - φ)| 0 with h0 | hne
      · have hpos : ENNReal.ofReal ‖x‖ ^ (-s) ≠ 0 :=
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hnorm_pos) ENNReal.ofReal_ne_top).ne'
        rw [h0, ENNReal.ofReal_zero, mul_zero,
          ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0), ENNReal.mul_top hpos]
      · exact ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hnorm_pos).ne'
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (abs_nonneg _) hne.symm)).ne' (-s)
    have hper : Function.Periodic
        (fun u : ℝ ↦ ENNReal.ofReal |Real.cos u| ^ (-s)) (2 * Real.pi) := fun u ↦ by
      simp [Real.cos_add_two_pi]
    calc
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |planarOrthProj θ x| ^ (-s) ∂volume
          = ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
              edist x 0 ^ (-s) * ENNReal.ofReal |Real.cos (θ - φ)| ^ (-s) ∂volume :=
            setLIntegral_congr_fun measurableSet_Icc fun θ _ ↦ hkernel θ
      _ = edist x 0 ^ (-s) *
            ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |Real.cos (θ - φ)| ^ (-s) ∂volume :=
            lintegral_const_mul _ (by fun_prop)
      _ = edist x 0 ^ (-s) *
            ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |Real.cos (θ -
              φ)| ^ (-s) ∂volume := by
            rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
      _ = edist x 0 ^ (-s) *
            ∫⁻ u in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal |Real.cos u| ^ (-s) ∂volume := by
            rw [setLIntegral_Ioc_periodic_sub Real.two_pi_pos hper φ]
      _ = I * edist x 0 ^ (-s) := by
            rw [mul_comm, setLIntegral_congr Ioc_ae_eq_Icc]
      _ ≤ ENNReal.ofReal C * edist x 0 ^ (-s) := by gcongr

/-! ### Section 2: Kaufman's Potential-Theoretic Proof of Marstrand's Projection Theorem -/

private theorem ofReal_le_dimH_image_of_continuous_of_rieszEnergy_lt_top
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : ℝ} (hs : 0 ≤ s) {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (hμ0 : μ univ ≠ 0) (hE : μ Eᶜ = 0)
    {f : X → Y} (hf : Continuous f) (hI : rieszEnergy s (μ.map f) < ⊤) :
    ENNReal.ofReal s ≤ dimH (f '' E) := by
  obtain ⟨N, hEN, hNmeas, hN0⟩ := exists_measurable_superset_of_null hE
  have hMmeas : MeasurableSet Nᶜ := hNmeas.compl
  have hME : Nᶜ ⊆ E := compl_subset_comm.mp hEN
  have hμM_pos : 0 < μ Nᶜ := by
    have hcompl : μ Nᶜ = μ univ := by
      have := measure_add_measure_compl hNmeas (μ := μ)
      rw [hN0, zero_add] at this
      exact this
    rw [hcompl]
    exact pos_iff_ne_zero.mpr hμ0
  obtain ⟨K, hKM, hKcomp, hμK_pos⟩ :=
    hMmeas.exists_isCompact_lt_add (μ := μ) (ε := μ Nᶜ) (measure_ne_top μ _) hμM_pos.ne'
  have hKpos : 0 < μ K := by
    by_contra h0
    have hK0 : μ K = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [hK0, zero_add] at hμK_pos
    exact lt_irrefl _ hμK_pos
  let ν : Measure X := μ.restrict K
  have : IsFiniteMeasure ν := inferInstance
  have hν_le : ν ≤ μ := Measure.restrict_le_self
  have hν_map_le : ν.map f ≤ μ.map f := Measure.map_mono hν_le hf.measurable
  have hIν : rieszEnergy s (ν.map f) < ⊤ :=
    lt_of_le_of_lt (rieszEnergy_mono_measure hν_map_le) hI
  have hν_map_ne : (ν.map f) univ ≠ 0 := by
    rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact hKpos.ne'
  have hfK_meas : MeasurableSet (f '' K) := (hKcomp.image hf).isClosed.measurableSet
  have hν_supp : (ν.map f) (f '' K)ᶜ = 0 := by
    rw [Measure.map_apply hf.measurable hfK_meas.compl,
      Measure.restrict_apply (hf.measurable hfK_meas.compl)]
    have hempty : f ⁻¹' (f '' K)ᶜ ∩ K = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, mem_empty_iff_false,
        iff_false, not_and]
      intro hx hK
      exact hx ⟨x, hK, rfl⟩
    rw [hempty, measure_empty]
  have hdimK : ENNReal.ofReal s ≤ dimH (f '' K) :=
    ofReal_le_dimH_of_rieszEnergy_lt_top hs hν_map_ne hν_supp hIν
  exact hdimK.trans (dimH_mono (image_mono (hKM.trans hME)))

/-- **Kaufman's potential-theoretic proof of Marstrand's planar projection theorem**:
for `0 < s < 1` and a Borel probability measure `μ` on `ℝ²` of finite Riesz `s`-energy:
1. the angular integral `∫_{[0, 2π]} I_s(μ ∘ π_θ⁻¹) dθ` is finite;
2. for Lebesgue-a.e. `θ ∈ [0, 2π]`, the projected measure `μ.map (planarOrthProj θ)` has finite
   Riesz `s`-energy;
3. for any set `E ⊆ ℝ²` carrying `μ` (`μ Eᶜ = 0`), `ofReal s ≤ dimH (planarOrthProj θ '' E)` for
   Lebesgue-a.e. `θ ∈ [0, 2π]`. -/
theorem marstrand_rieszEnergy_orthogonalProjection {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hI : rieszEnergy s μ < ⊤) :
    (∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
        rieszEnergy s (μ.map (planarOrthProj θ)) ∂volume < ⊤) ∧
    (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        rieszEnergy s (μ.map (planarOrthProj θ)) < ⊤) ∧
    (∀ E : Set (EuclideanSpace ℝ (Fin 2)), μ Eᶜ = 0 →
      ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        ENNReal.ofReal s ≤ dimH (planarOrthProj θ '' E)) := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  have hK_meas : Measurable fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal |planarOrthProj q.1 (q.2.1 - q.2.2)| ^ (-s) := by
    have hcont : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
        planarOrthProj q.1 (q.2.1 - q.2.2) :=
      continuous_planarOrthProj_uncurry.comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd)))
    exact (ENNReal.measurable_ofReal.comp hcont.abs.measurable).pow_const (-s)
  have hmap_eq : ∀ θ : ℝ,
      rieszEnergy s (μ.map (planarOrthProj θ)) =
        ∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal |planarOrthProj θ (p.1 - p.2)| ^ (-s) ∂(μ.prod μ) := fun θ ↦ by
    rw [rieszEnergy_eq_lintegral_lintegral]
    have h1 : ∀ x : ℝ,
        ∫⁻ y, edist x y ^ (-s) ∂(μ.map (planarOrthProj θ)) =
          ∫⁻ y, edist x (planarOrthProj θ y) ^ (-s) ∂μ := fun x ↦
      lintegral_map (by fun_prop) (measurable_planarOrthProj θ)
    simp_rw [h1]
    have hmeas_outer : Measurable fun x : ℝ ↦ ∫⁻ y, edist x (planarOrthProj θ y) ^ (-s) ∂μ := by
      have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          edist p.1 (planarOrthProj θ p.2) :=
        continuous_edist.comp
          (continuous_fst.prodMk ((continuous_planarOrthProj θ).comp continuous_snd))
      exact (hcont.measurable.pow_const (-s)).lintegral_prod_right' (ν := μ)
    rw [lintegral_map hmeas_outer (measurable_planarOrthProj θ)]
    have hprod :
        ∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            edist (planarOrthProj θ p.1) (planarOrthProj θ p.2) ^ (-s) ∂(μ.prod μ) =
          ∫⁻ x, ∫⁻ y, edist (planarOrthProj θ x) (planarOrthProj θ y) ^ (-s) ∂μ ∂μ := by
      refine lintegral_prod _ ?_
      have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          edist (planarOrthProj θ p.1) (planarOrthProj θ p.2) :=
        continuous_edist.comp
          (((continuous_planarOrthProj θ).comp continuous_fst).prodMk
            ((continuous_planarOrthProj θ).comp continuous_snd))
      exact (hcont.measurable.pow_const (-s)).aemeasurable
    rw [← hprod]
    refine lintegral_congr fun p ↦ ?_
    rw [edist_dist, Real.dist_eq, ← planarOrthProj_sub]
  obtain ⟨C, _, hbound⟩ := kaufman_planar_angular_kernel_bound hs0 hs1
  have hInt_lt :
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
        rieszEnergy s (μ.map (planarOrthProj θ)) ∂volume < ⊤ := by
    calc
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
          rieszEnergy s (μ.map (planarOrthProj θ)) ∂volume
          = ∫⁻ θ, ∫⁻ p,
              ENNReal.ofReal |planarOrthProj θ (p.1 - p.2)| ^ (-s) ∂(μ.prod μ) ∂ν :=
            lintegral_congr hmap_eq
      _ = ∫⁻ p, ∫⁻ θ,
              ENNReal.ofReal |planarOrthProj θ (p.1 - p.2)| ^ (-s) ∂ν ∂(μ.prod μ) :=
            lintegral_lintegral_swap hK_meas.aemeasurable
      _ ≤ ∫⁻ p, ENNReal.ofReal C * edist (p.1 - p.2) 0 ^ (-s) ∂(μ.prod μ) :=
            lintegral_mono fun p ↦ hbound (p.1 - p.2)
      _ = ENNReal.ofReal C * ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := by
            rw [lintegral_const_mul _ (by fun_prop)]
            congr 1
            exact lintegral_congr fun p ↦ by rw [edist_zero_right, eDist_eq_eNorm_sub]
      _ = ENNReal.ofReal C * rieszEnergy s μ := by
            rw [rieszEnergy_eq_lintegral_prod]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  have hmeas_E : Measurable fun θ : ℝ ↦ rieszEnergy s (μ.map (planarOrthProj θ)) := by
    have : (fun θ : ℝ ↦ rieszEnergy s (μ.map (planarOrthProj θ))) =
        fun θ ↦ ∫⁻ p, ENNReal.ofReal |planarOrthProj θ (p.1 - p.2)| ^ (-s) ∂(μ.prod μ) :=
      funext hmap_eq
    rw [this]
    exact hK_meas.lintegral_prod_right'
  have hae_lt : ∀ᵐ θ ∂ν, rieszEnergy s (μ.map (planarOrthProj θ)) < ⊤ :=
    ae_lt_top hmeas_E hInt_lt.ne
  refine ⟨hInt_lt, hae_lt, fun E hE ↦ ?_⟩
  filter_upwards [hae_lt] with θ hθ
  exact ofReal_le_dimH_image_of_continuous_of_rieszEnergy_lt_top hs0.le (by simp) hE
    (continuous_planarOrthProj θ) hθ

/-! ### Section 3: Planar Segment Projection Witness -/

-- Planar segment projection witness (positive a.e. + negative exceptional angle):
-- for the horizontal unit segment `S = {(t, 0) | t ∈ [0, 1]} ⊆ ℝ²`:
-- 1. `dimH (planarOrthProj θ '' S) = 1` for Lebesgue-a.e. `θ ∈ [0, 2π]`, deduced directly from
--    `marstrand_rieszEnergy_orthogonalProjection`;
-- 2. at the exceptional angle `θ = π / 2`, `planarOrthProj (π / 2) '' S = {0}` has Hausdorff
--    dimension `0`, showing the almost-everywhere quantifier cannot be upgraded to all angles.
example :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}
    (∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        dimH (planarOrthProj θ '' S) = 1) ∧
    (planarOrthProj (Real.pi / 2) '' S = {0} ∧
        dimH (planarOrthProj (Real.pi / 2) '' S) = 0) := by
  intro S
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hemb_iso : Isometry emb := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖emb a - emb b‖ ^ 2 = |a - b| ^ 2 := by
      rw [norm_sq_fin_two]
      simp [emb, sq_abs]
    nlinarith [norm_nonneg (emb a - emb b), abs_nonneg (a - b)]
  have hemb_meas : Measurable emb := hemb_iso.continuous.measurable
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map emb
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hemb_meas.aemeasurable).mpr inferInstance
  have hS_meas : MeasurableSet S := by
    have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
    have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    exact (h0 measurableSet_Icc).inter (h1 (measurableSet_singleton 0))
  have hμS : μ Sᶜ = 0 := by
    rw [Measure.map_apply hemb_meas hS_meas.compl,
      Measure.restrict_apply (hemb_meas hS_meas.compl)]
    have hempty : emb ⁻¹' Sᶜ ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext t; simp [S, emb]
    rw [hempty, measure_empty]
  have hae_lower : ∀ n : ℕ,
      ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) ≤ dimH (planarOrthProj θ '' S) := fun n ↦ by
    set s : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hs0 : 0 < s := by
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith)
      linarith
    have hs1 : s < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hI : rieszEnergy s μ < ⊤ := by
      rw [rieszEnergy_map_isometry s hemb_meas hemb_iso μ₀]
      exact (rieszEnergy_volume_restrict_Icc_lt_top_iff hs0.le).mpr hs1
    exact (marstrand_rieszEnergy_orthogonalProjection hs0 hs1 hI).2.2 S hμS
  have hae_all :
      ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
        ∀ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) ≤ dimH (planarOrthProj θ '' S) :=
    ae_all_iff.mpr hae_lower
  have hS_eq : S = emb '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro ⟨h0, h1⟩
      refine ⟨x 0, h0, ?_⟩
      ext i; fin_cases i
      · simp [emb]
      · simp [emb, h1]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa [emb] using ht, by simp [emb]⟩
  have hdim_le : ∀ θ : ℝ, dimH (planarOrthProj θ '' S) ≤ 1 := fun θ ↦ by
    have h1 : dimH (planarOrthProj θ '' S) ≤ dimH S :=
      (lipschitzWith_planarOrthProj θ).dimH_image_le S
    have h2 : dimH S ≤ dimH (Icc (0 : ℝ) 1) := by
      rw [hS_eq]
      exact hemb_iso.lipschitzWith.dimH_image_le (Icc (0 : ℝ) 1)
    have h3 : dimH (Icc (0 : ℝ) 1) ≤ 1 := by
      have hsub : dimH (Icc (0 : ℝ) 1) ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
      rwa [Real.dimH_univ] at hsub
    exact h1.trans (h2.trans h3)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae_all] with θ hθ
    refine le_antisymm (hdim_le θ) ?_
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
          have hcomp : Tendsto ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (· +
            1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          refine hcomp.congr fun n ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
      have hcomp := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hreal
      simpa only [Function.comp_def, ENNReal.ofReal_one] using hcomp
    exact le_of_tendsto hlim (Eventually.of_forall hθ)
  · ext y
    constructor
    · rintro ⟨x, ⟨_, hx1⟩, rfl⟩
      simp [planarOrthProj_apply, Real.cos_pi_div_two, hx1]
    · intro hy
      rw [mem_singleton_iff.mp hy]
      refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, planarOrthProj_zero _⟩
  · have himg : planarOrthProj (Real.pi / 2) '' S = {0} := by
      ext y
      constructor
      · rintro ⟨x, ⟨_, hx1⟩, rfl⟩
        simp [planarOrthProj_apply, Real.cos_pi_div_two, hx1]
      · intro hy
        rw [mem_singleton_iff.mp hy]
        refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, planarOrthProj_zero _⟩
    rw [himg, dimH_singleton]

end PaperLib.MeasureTheory

end
