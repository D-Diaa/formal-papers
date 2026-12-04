/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.MappingContent.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Geometric.MappingContent.MetricDifferentiationCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Quantitative Metric Differentiation Packing (Azzam–Schul Theorem 1.1)

This module proves the quantitative metric differentiation Carleson packing theorem of J. Azzam and
R. Schul (*A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.* **142** (2014),
`doi:10.1090/s0002-9939-2014-11874-0`, Theorem 1.1) completely under standard Lean axioms:

for every dimension $d \ge 1$, threshold $\varepsilon > 0$, and dilation factor $C_0 \ge 1$, there
exists a constant $C = C(d, \varepsilon, C_0) > 0$ such that for every metric space $Y$ and every
$1$-Lipschitz map $f \colon \mathbb{R}^d \to Y$,
$$
  \sum_{\substack{Q \in \Delta([0, 1]^d) \\ \mathrm{md}_f(C_0 Q) > \varepsilon}}
    \mathcal{L}^d(Q) \le C.
$$

Building on the one-dimensional oscillation energy telescoping, $1/3$-shift covering lemma, and
Carathéodory–Minkowski gauge smoothing proved in `MetricDifferentiationCore`, this module combines
a finite net on the unit sphere $S^{d-1}$, directional Fubini integration of one-dimensional
oscillation energy, and equal-level dyadic cube volume packing.

## Main results

- `PaperLib.MeasureTheory.metricDerivDev_packing`: Azzam–Schul quantitative metric differentiation
  packing theorem proved under standard Lean axioms.

## References

- J. Azzam and R. Schul, *A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.*
  **142** (2014), 1923–1932, `doi:10.1090/s0002-9939-2014-11874-0` (Theorem 1.1).
-/

public section

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

universe u

section GeometricHelpers

/-- Extending a unit vector `v` in `EuclideanSpace ℝ (Fin (m + 1))` to an orthonormal basis with
`b 0 = v`. -/
private lemma exists_orthonormalBasis_first {m : ℕ}
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))), b 0 = v := by
  let u : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun _ ↦ v
  have hortho : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := mem_singleton_iff.mp hi
    have hj0 : j = 0 := mem_singleton_iff.mp hj
    have heq : (⟨i, hi⟩ : ({0} : Set (Fin (m + 1)))) = ⟨j, hj⟩ := Subtype.ext (hi0.trans hj0.symm)
    simp only [heq, ↓reduceIte]
    change inner ℝ v v = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = Fintype.card (Fin (m + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (mem_singleton 0)⟩

/-- Finite `δ`-net on the unit sphere of `EuclideanSpace ℝ (Fin (m + 1))`. -/
private lemma exists_unitSphere_net {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin (m + 1))),
      (∀ v ∈ F, ‖v‖ = 1) ∧
      ∀ u : EuclideanSpace ℝ (Fin (m + 1)), ‖u‖ = 1 → ∃ v ∈ F, ‖u - v‖ ≤ δ := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isCompact_sphere 0 1
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hcomp.finite_cover_balls hδ
  refine ⟨ht_fin.toFinset, ?_, ?_⟩
  · intro v hv
    have hvt : v ∈ t := ht_fin.mem_toFinset.mp hv
    simpa [Metric.mem_sphere, dist_zero_right] using ht_sub hvt
  · intro u hu
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    obtain ⟨v, hv_t, huv⟩ := mem_iUnion₂.mp (ht_cov hu_mem)
    refine ⟨v, ht_fin.mem_toFinset.mpr hv_t, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at huv
    exact huv.le

/-- Combining a scalar coordinate `t : ℝ` and transverse coordinates `z : Fin m → ℝ` into
`EuclideanSpace ℝ (Fin (m + 1))`. -/
private def joinCoords {m : ℕ} (t : ℝ) (z : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons t z)

private lemma joinCoords_apply_zero {m : ℕ} (t : ℝ) (z : Fin m → ℝ) :
    joinCoords t z 0 = t := rfl

private lemma joinCoords_apply_succ {m : ℕ} (t : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    joinCoords t z i.succ = z i := rfl

private lemma joinCoords_eta {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    joinCoords (y 0) (fun i : Fin m ↦ y i.succ) = y := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma continuous_joinCoords_snd {m : ℕ} (t : ℝ) :
    Continuous (fun z : Fin m → ℝ ↦ joinCoords t z) := by
  unfold joinCoords
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ t)
  · simpa using (continuous_apply j : Continuous fun z : Fin m → ℝ ↦ z j)

private lemma dist_joinCoords_same_z {m : ℕ} (t₁ t₂ : ℝ) (z : Fin m → ℝ) :
    dist (joinCoords t₁ z) (joinCoords t₂ z) = |t₁ - t₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  simp only [joinCoords_apply_zero, joinCoords_apply_succ, dist_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
    Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

private lemma dist_joinCoords_same_t_le {m : ℕ} (t : ℝ) {z₁ z₂ : Fin m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hz : ∀ i : Fin m, |z₁ i - z₂ i| ≤ r) :
    dist (joinCoords t z₁) (joinCoords t z₂) ≤ Real.sqrt (m + 1 : ℕ) * r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  simp only [joinCoords_apply_zero, joinCoords_apply_succ, dist_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.dist_eq]
  have hsum : ∑ i : Fin m, |z₁ i - z₂ i| ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * r ^ 2 := by
    calc ∑ i : Fin m, |z₁ i - z₂ i| ^ 2
        ≤ ∑ _i : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
      _ = (m : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * r ^ 2 := by
          push_cast; nlinarith [sq_nonneg r]
  calc Real.sqrt (∑ i : Fin m, |z₁ i - z₂ i| ^ 2)
      ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (m + 1 : ℕ) * r := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr]

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 ≤ r) (hw : ∀ i : Fin d, |w i| ≤ r) :
    ‖w‖ ≤ Real.sqrt d * r := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖w i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc ∑ i : Fin d, ‖w i‖ ^ 2
        ≤ ∑ _i : Fin d, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      _ = (d : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt (∑ i : Fin d, ‖w i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * r := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

/-- Volume of a closed coordinate box in `EuclideanSpace ℝ (Fin (m + 1))`. -/
private lemma volume_box_euclidean {m : ℕ} (a b : Fin (m + 1) → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, x i ∈ Icc (a i) (b i)} =
      ∏ i : Fin (m + 1), ENNReal.ofReal (b i - a i) := by
  let S : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (b i)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : {x : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, x i ∈ Icc (a i) (b i)} =
      WithLp.ofLp ⁻¹' S := by ext x; simp [S, Pi.le_def, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage hS.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc]

/-- Volume of a closed box in `Fin m → ℝ` with uniform side `2 * r`. -/
private lemma volume_transverse_box {m : ℕ} (c : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Set.univ.pi fun i : Fin m ↦ Icc (c i - r) (c i + r)) =
      ENNReal.ofReal ((2 * r) ^ m) := by
  rw [volume_pi_pi]
  have h1 : ∀ i : Fin m, volume (Icc (c i - r) (c i + r)) = ENNReal.ofReal (2 * r) := fun i ↦ by
    rw [Real.volume_Icc]; congr 1; ring
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith)]

/-- Volume of the half-open dyadic cube `Q.toSet` equals `(UnitDyadicCube.side Q) ^ d`. -/
private lemma volume_toSet_unitDyadicCube {d : ℕ} (Q : UnitDyadicCube d) :
    volume Q.toSet = ENNReal.ofReal (UnitDyadicCube.side Q ^ d) := by
  have hle1 : volume Q.toSet ≤ volume (UnitDyadicCube.closedSet Q) :=
    measure_mono (UnitDyadicCube.toSet_subset_closedSet Q)
  have hle2 : volume (interior (UnitDyadicCube.closedSet Q)) ≤ volume Q.toSet :=
    measure_mono (UnitDyadicCube.interior_closedSet_subset_toSet Q)
  have hint_eq : volume (interior (UnitDyadicCube.closedSet Q)) =
      ENNReal.ofReal (UnitDyadicCube.side Q ^ d) := by
    rw [UnitDyadicCube.interior_closedSet]
    let S : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦
      Ioo ((Q.coord i : ℝ) * UnitDyadicCube.side Q)
        (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q)
    have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
          (Q.coord i : ℝ) * UnitDyadicCube.side Q < x i ∧
            x i < ((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q} =
        WithLp.ofLp ⁻¹' S := by ext x; simp [S]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hS.nullMeasurableSet,
      volume_pi_pi]
    have h1 : ∀ i : Fin d,
        volume (Ioo ((Q.coord i : ℝ) * UnitDyadicCube.side Q)
          (((Q.coord i : ℕ) + 1 : ℝ) * UnitDyadicCube.side Q)) =
        ENNReal.ofReal (UnitDyadicCube.side Q) := fun i ↦ by
      rw [Real.volume_Ioo]; congr 1; ring
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (UnitDyadicCube.side_nonneg Q)]
  rw [UnitDyadicCube.volume_closedSet] at hle1
  exact le_antisymm hle1 (hint_eq ▸ hle2)

/-- Pairwise disjointness of equal-generation half-open dyadic cubes. -/
private lemma pairwiseDisjoint_toSet_same_level {d : ℕ} (k : ℕ) :
    Pairwise (fun c₁ c₂ : Fin d → Fin (2 ^ k) ↦
      Disjoint (UnitDyadicCube.mk k c₁).toSet (UnitDyadicCube.mk k c₂).toSet) := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hs : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hlt1 : (c₁ i : ℝ) < ((c₂ i : ℕ) + 1 : ℝ) := by nlinarith [h1.1, h2.2]
  have hlt2 : (c₂ i : ℝ) < ((c₁ i : ℕ) + 1 : ℝ) := by nlinarith [h2.1, h1.2]
  have hlt1' : (c₁ i : ℕ) < (c₂ i : ℕ) + 1 := by exact_mod_cast hlt1
  have hlt2' : (c₂ i : ℕ) < (c₁ i : ℕ) + 1 := by exact_mod_cast hlt2
  omega

/-- Half-open dyadic cubes are measurable. -/
private lemma measurableSet_toSet_unitDyadicCube {d : ℕ} (Q : UnitDyadicCube d) :
    MeasurableSet Q.toSet := by
  have heq : Q.toSet = ⋂ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Ico ((Q.coord i : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ)))
          (((Q.coord i : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(Q.level : ℤ))) := by
    ext x; simp [UnitDyadicCube.toSet, Ico]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

end GeometricHelpers

section DirectionalFubini

/-- Shift offset `0` (`false`) or `1/3` (`true`) for the `1/3`-shift dyadic grid. -/
private noncomputable def shiftVal (α : Bool) : ℝ :=
  if α then (1 / 3 : ℝ) else 0

/-- One-dimensional restriction of `f` along the shifted line with transverse coordinate `z` in the
orthonormal frame `b`. -/
private noncomputable def lineCurve {m : ℕ} {Y : Type*}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (f : EuclideanSpace ℝ (Fin (m + 1)) → Y) (α : Bool) (z : Fin m → ℝ) (t : ℝ) : Y :=
  f (b.repr.symm (joinCoords (t + shiftVal α) z))

private lemma lipschitzWith_lineCurve {m : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y} (hf : LipschitzWith 1 f)
    (α : Bool) (z : Fin m → ℝ) :
    LipschitzWith 1 (lineCurve b f α z) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  unfold lineCurve
  have h1 := hf.dist_le_mul (b.repr.symm (joinCoords (t₁ + shiftVal α) z))
    (b.repr.symm (joinCoords (t₂ + shiftVal α) z))
  rw [NNReal.coe_one, one_mul] at h1 ⊢
  rw [b.repr.symm.isometry.dist_eq, dist_joinCoords_same_z] at h1
  simpa [Real.dist_eq, add_sub_add_right_eq_sub] using h1

private lemma continuous_dyadicSpeed_lineCurve {m : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y} (hf : LipschitzWith 1 f)
    (α : Bool) (k : ℕ) (j : ℤ) :
    Continuous (fun z : Fin m → ℝ ↦ dyadicSpeed (lineCurve b f α z) k j) := by
  have heq : (fun z : Fin m → ℝ ↦ dyadicSpeed (lineCurve b f α z) k j) =
      fun z ↦ (2 : ℝ) ^ k * dist
        (f (b.repr.symm (joinCoords ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + shiftVal α) z)))
        (f (b.repr.symm (joinCoords (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) + shiftVal α) z))) :=
    funext fun z ↦ dyadicSpeed_def (lineCurve b f α z) k j
  rw [heq]
  refine continuous_const.mul (Continuous.dist ?_ ?_)
  · exact hf.continuous.comp (b.repr.symm.continuous.comp (continuous_joinCoords_snd _))
  · exact hf.continuous.comp (b.repr.symm.continuous.comp (continuous_joinCoords_snd _))

private lemma continuous_oscEnergy_lineCurve {m : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y} (hf : LipschitzWith 1 f)
    (α : Bool) (M k : ℕ) (j : ℤ) :
    Continuous (fun z : Fin m → ℝ ↦ oscEnergy (lineCurve b f α z) M k j) := by
  have heq : (fun z : Fin m → ℝ ↦ oscEnergy (lineCurve b f α z) M k j) =
      fun z ↦ (2 : ℝ) ^ (-((k + M : ℕ) : ℤ)) *
        ∑ r ∈ Finset.range (2 ^ M),
          (dyadicSpeed (lineCurve b f α z) (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) -
            dyadicSpeed (lineCurve b f α z) k j) ^ 2 :=
    funext fun z ↦ oscEnergy_def (lineCurve b f α z) M k j
  rw [heq]
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ℕ,
      Continuous (fun z : Fin m → ℝ ↦
        ∑ r ∈ s, (dyadicSpeed (lineCurve b f α z) (k + M) (j * (2 : ℤ) ^ M + (r : ℤ)) -
          dyadicSpeed (lineCurve b f α z) k j) ^ 2) := fun s ↦ by
    refine Finset.induction_on s ?_ fun r s' hr ih ↦ ?_
    · simpa using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ (0 : ℝ))
    · simp_rw [Finset.sum_insert hr]
      exact (((continuous_dyadicSpeed_lineCurve b hf α (k + M) _).sub
        (continuous_dyadicSpeed_lineCurve b hf α k j)).pow 2).add ih
  exact hsum (Finset.range (2 ^ M))

/-- Transverse coordinate box in `Fin m → ℝ` of radius `R₂ * side Q` around `center Q` in the
orthonormal frame `b`. -/
private noncomputable def transverseBox {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (Q : UnitDyadicCube (m + 1)) (R₂ : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i : Fin m ↦
    Icc (b.repr (UnitDyadicCube.center Q) i.succ - R₂ * UnitDyadicCube.side Q)
      (b.repr (UnitDyadicCube.center Q) i.succ + R₂ * UnitDyadicCube.side Q)

private lemma measurableSet_transverseBox {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (Q : UnitDyadicCube (m + 1)) (R₂ : ℝ) :
    MeasurableSet (transverseBox b Q R₂) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Good-cube criterion: if a cube `Q` of level `k ≥ A` has small transverse oscillation energy in
every direction of a fine `δ_net`-net on the unit sphere, then `metricDerivDev f C₀ Q ≤ ε`. -/
private lemma goodCube_metricDerivDev_le {m : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y} (hf : LipschitzWith 1 f)
    {ε C₀ α τ δ₀ δ_net η₁ η₂ R₂ : ℝ} {A M : ℕ}
    (hε : 0 < ε) (hC₀ : 1 ≤ C₀) (hα : 0 < α) (hτ : 0 < τ)
    (hδ₀ : 0 < δ₀) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hα_bd : α * Real.sqrt (m + 1 : ℕ) ≤ ε / 4)
    (hτ_bd1 : τ ≤ ε / 4)
    (hτ_bd2 : 2 * ((m + 3 : ℕ) : ℝ) * (1 + α) * τ / α * Real.sqrt (m + 1 : ℕ) ≤ ε / 4)
    (hδ₀_bd : 2 * Real.sqrt (m + 1 : ℕ) * δ₀ ≤ τ / 8)
    (hδ_net_half : δ_net ≤ 1 / 2)
    (hδ_net_bd : C₀ * Real.sqrt (m + 1 : ℕ) * δ_net ≤ τ / 8)
    (hR₂_eq : R₂ = C₀ * Real.sqrt (m + 1 : ℕ) + δ₀)
    (hA_bd : 4 * R₂ * Real.sqrt (m + 1 : ℕ) * (C₀ * Real.sqrt (m + 1 : ℕ)) / (2 : ℝ) ^ A ≤ τ / 8)
    (hη₁_bd : 2 * η₁ * (2 : ℝ) ^ A ≤ τ / 8)
    (hM_bd : 4 * (2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ A ≤ τ / 8)
    (hη₂_eq : η₂ = (1 / 2) * (2 * δ₀) ^ m * η₁ ^ 2 * (2 : ℝ) ^ A)
    {F : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (hF_unit : ∀ v ∈ F, ‖v‖ = 1)
    (hF_net : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), ‖u‖ = 1 → ∃ v ∈ F, ‖u - v‖ ≤ δ_net)
    (b : EuclideanSpace ℝ (Fin (m + 1)) →
      OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (hb0 : ∀ v ∈ F, b v 0 = v)
    {Q : UnitDyadicCube (m + 1)} (hQA : A ≤ Q.level)
    (αQ : EuclideanSpace ℝ (Fin (m + 1)) → Bool)
    (jQ : EuclideanSpace ℝ (Fin (m + 1)) → ℤ)
    (hcov : ∀ v ∈ F,
      (jQ v : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) + shiftVal (αQ v) ≤
        (b v).repr (UnitDyadicCube.center Q) 0 -
          (C₀ * Real.sqrt (m + 1 : ℕ)) * UnitDyadicCube.side Q ∧
      (b v).repr (UnitDyadicCube.center Q) 0 +
          (C₀ * Real.sqrt (m + 1 : ℕ)) * UnitDyadicCube.side Q ≤
        ((jQ v + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) + shiftVal (αQ v))
    (hgood : ∀ v ∈ F,
      ∫⁻ z in transverseBox (b v) Q R₂,
        ENNReal.ofReal (oscEnergy (lineCurve (b v) f (αQ v) z) M (Q.level - A) (jQ v)) ≤
      ENNReal.ofReal (η₂ * UnitDyadicCube.side Q ^ (m + 1))) :
    metricDerivDev f C₀ Q ≤ ENNReal.ofReal ε := by
  let D : ℝ := Real.sqrt (m + 1 : ℕ)
  let R_cube : ℝ := C₀ * D
  let ℓ : ℝ := UnitDyadicCube.side Q
  let k' : ℕ := Q.level - A
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hℓ_pos : 0 < ℓ := UnitDyadicCube.side_pos Q
  have hR_cube_pos : 0 < R_cube := mul_pos (by linarith) hD_pos
  have hR₂_pos : 0 < R₂ := by linarith
  have h2k'_eq : (2 : ℝ) ^ (-(k' : ℤ)) = (2 : ℝ) ^ A * ℓ := by
    dsimp only [ℓ, k']
    rw [UnitDyadicCube.side_def, ← zpow_natCast (2 : ℝ) A,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have h2k'_mul : (2 : ℝ) ^ k' * ((2 : ℝ) ^ A * ℓ) = 1 := by
    rw [← h2k'_eq, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  have hdist_center : ∀ x ∈ UnitDyadicCube.closedDilate C₀ Q,
      ‖x - UnitDyadicCube.center Q‖ ≤ (R_cube / 2) * ℓ := fun x hx ↦ by
    have hcoord : ∀ i : Fin (m + 1), |x i - UnitDyadicCube.center Q i| ≤ (C₀ / 2) * ℓ := hx
    calc ‖x - UnitDyadicCube.center Q‖ ≤ D * ((C₀ / 2) * ℓ) :=
          norm_le_sqrt_mul_of_coord_le (by positivity) hcoord
      _ = (R_cube / 2) * ℓ := by dsimp only [R_cube]; ring
  have hdist_pair : ∀ x ∈ UnitDyadicCube.closedDilate C₀ Q,
      ∀ y ∈ UnitDyadicCube.closedDilate C₀ Q, ‖x - y‖ ≤ R_cube * ℓ := fun x hx y hy ↦ by
    have h1 := hdist_center x hx
    have h2 := hdist_center y hy
    calc ‖x - y‖ = ‖(x - UnitDyadicCube.center Q) - (y - UnitDyadicCube.center Q)‖ := by
          congr 1; abel
      _ ≤ ‖x - UnitDyadicCube.center Q‖ + ‖y - UnitDyadicCube.center Q‖ := norm_sub_le _ _
      _ ≤ (R_cube / 2) * ℓ + (R_cube / 2) * ℓ := add_le_add h1 h2
      _ = R_cube * ℓ := by ring
  let zCenter (v : EuclideanSpace ℝ (Fin (m + 1))) : Fin m → ℝ :=
    fun i ↦ (b v).repr (UnitDyadicCube.center Q) i.succ
  let cDir (v : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
    dyadicSpeed (lineCurve (b v) f (αQ v) (zCenter v)) k' (jQ v)
  have hcDir_nn : ∀ v, 0 ≤ cDir v := fun v ↦ dyadicSpeed_nonneg _ _ _
  have hcDir_le : ∀ v, cDir v ≤ 1 := fun v ↦
    dyadicSpeed_le_one (lipschitzWith_lineCurve (b v) hf (αQ v) (zCenter v)) k' (jQ v)
  have hspeed_close : ∀ v ∈ F, ∀ z ∈ transverseBox (b v) Q R₂,
      |dyadicSpeed (lineCurve (b v) f (αQ v) z) k' (jQ v) - cDir v| ≤
        4 * R₂ * D / (2 : ℝ) ^ A := by
    intro v _ z hz
    have hz_diff : ∀ i : Fin m, |z i - zCenter v i| ≤ R₂ * ℓ := fun i ↦ by
      have hi := hz i (mem_univ i)
      exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    have hpt : ∀ t : ℝ,
        dist (lineCurve (b v) f (αQ v) z t) (lineCurve (b v) f (αQ v) (zCenter v) t) ≤
          D * (R₂ * ℓ) := fun t ↦ by
      unfold lineCurve
      have hlip := hf.dist_le_mul (b v |>.repr.symm (joinCoords (t + shiftVal (αQ v)) z))
        (b v |>.repr.symm (joinCoords (t + shiftVal (αQ v)) (zCenter v)))
      rw [NNReal.coe_one, one_mul, (b v).repr.symm.isometry.dist_eq] at hlip
      exact hlip.trans (dist_joinCoords_same_t_le _ (by positivity) hz_diff)
    let tL : ℝ := (jQ v : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))
    let tR : ℝ := ((jQ v + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))
    have hdiff_d : |dist (lineCurve (b v) f (αQ v) z tL) (lineCurve (b v) f (αQ v) z tR) -
        dist (lineCurve (b v) f (αQ v) (zCenter v) tL)
          (lineCurve (b v) f (αQ v) (zCenter v) tR)| ≤ 2 * (D * (R₂ * ℓ)) := by
      have hL := hpt tL
      have hR := hpt tR
      have h1 : dist (lineCurve (b v) f (αQ v) z tL) (lineCurve (b v) f (αQ v) z tR) ≤
          dist (lineCurve (b v) f (αQ v) (zCenter v) tL)
            (lineCurve (b v) f (αQ v) (zCenter v) tR) + 2 * (D * (R₂ * ℓ)) := by
        have ht1 := dist_triangle (lineCurve (b v) f (αQ v) z tL)
          (lineCurve (b v) f (αQ v) (zCenter v) tL) (lineCurve (b v) f (αQ v) z tR)
        have ht2 := dist_triangle (lineCurve (b v) f (αQ v) (zCenter v) tL)
          (lineCurve (b v) f (αQ v) (zCenter v) tR) (lineCurve (b v) f (αQ v) z tR)
        rw [dist_comm (lineCurve (b v) f (αQ v) (zCenter v) tR)] at ht2
        linarith
      have h2 : dist (lineCurve (b v) f (αQ v) (zCenter v) tL)
            (lineCurve (b v) f (αQ v) (zCenter v) tR) ≤
          dist (lineCurve (b v) f (αQ v) z tL) (lineCurve (b v) f (αQ v) z tR) +
            2 * (D * (R₂ * ℓ)) := by
        have ht1 := dist_triangle (lineCurve (b v) f (αQ v) (zCenter v) tL)
          (lineCurve (b v) f (αQ v) z tL) (lineCurve (b v) f (αQ v) (zCenter v) tR)
        have ht2 := dist_triangle (lineCurve (b v) f (αQ v) z tL)
          (lineCurve (b v) f (αQ v) z tR) (lineCurve (b v) f (αQ v) (zCenter v) tR)
        have hL' : dist (lineCurve (b v) f (αQ v) (zCenter v) tL)
            (lineCurve (b v) f (αQ v) z tL) ≤ D * (R₂ * ℓ) := by rw [dist_comm]; exact hL
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |dyadicSpeed (lineCurve (b v) f (αQ v) z) k' (jQ v) -
      dyadicSpeed (lineCurve (b v) f (αQ v) (zCenter v)) k' (jQ v)| ≤ _
    rw [dyadicSpeed_def, dyadicSpeed_def, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hinv : (2 : ℝ) ^ k' * ℓ = 1 / (2 : ℝ) ^ A := by
      have hposA : (0 : ℝ) < (2 : ℝ) ^ A := by positivity
      rw [eq_div_iff hposA.ne']
      linarith [h2k'_mul]
    calc (2 : ℝ) ^ k' * |dist (lineCurve (b v) f (αQ v) z tL) (lineCurve (b v) f (αQ v) z tR) -
            dist (lineCurve (b v) f (αQ v) (zCenter v) tL)
              (lineCurve (b v) f (αQ v) (zCenter v) tR)|
        ≤ (2 : ℝ) ^ k' * (2 * (D * (R₂ * ℓ))) := by gcongr
      _ = 2 * R₂ * D * ((2 : ℝ) ^ k' * ℓ) := by ring
      _ = 2 * R₂ * D / (2 : ℝ) ^ A := by rw [hinv]; ring
      _ ≤ 4 * R₂ * D / (2 : ℝ) ^ A := by
          have hnn : 0 ≤ 2 * R₂ * D / (2 : ℝ) ^ A := by positivity
          have h4 : 4 * R₂ * D / (2 : ℝ) ^ A =
              2 * R₂ * D / (2 : ℝ) ^ A + 2 * R₂ * D / (2 : ℝ) ^ A := by ring
          linarith
  have hcheb : ∀ v ∈ F, ∀ z_y : Fin m → ℝ, (∀ i, |z_y i - zCenter v i| ≤ R_cube * ℓ) →
      ∃ z : Fin m → ℝ, (∀ i, |z i - z_y i| ≤ δ₀ * ℓ) ∧
        z ∈ transverseBox (b v) Q R₂ ∧
        (2 : ℝ) ^ k' * oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v) ≤ η₁ ^ 2 := by
    intro v hv z_y hzy
    let Bsm : Set (Fin m → ℝ) := Set.univ.pi fun i : Fin m ↦ Icc (z_y i - δ₀ * ℓ) (z_y i + δ₀ * ℓ)
    have hBsm_sub : Bsm ⊆ transverseBox (b v) Q R₂ := by
      intro z hz i _
      have hzi := hz i (mem_univ i)
      have h1 := abs_le.mp (hzy i)
      have hR : R₂ * ℓ = R_cube * ℓ + δ₀ * ℓ := by rw [hR₂_eq]; dsimp only [R_cube, D]; ring
      exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
    by_contra hno
    push Not at hno
    have hlow : ∀ z ∈ Bsm,
        ENNReal.ofReal (η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ)) ≤
          ENNReal.ofReal (oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v)) := by
      intro z hz
      have hzd : ∀ i, |z i - z_y i| ≤ δ₀ * ℓ := fun i ↦ by
        have hzi := hz i (mem_univ i)
        exact abs_le.mpr ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
      have hgt := hno z hzd (hBsm_sub hz)
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_right hgt.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ A * ℓ)
      calc η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ)
          ≤ (2 : ℝ) ^ k' * oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v) *
              ((2 : ℝ) ^ A * ℓ) := hmul
        _ = ((2 : ℝ) ^ k' * ((2 : ℝ) ^ A * ℓ)) *
              oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v) := by ring
        _ = oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v) := by rw [h2k'_mul, one_mul]
    have hint_le : ENNReal.ofReal (η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ)) * volume Bsm ≤
        ENNReal.ofReal (η₂ * ℓ ^ (m + 1)) :=
      calc ENNReal.ofReal (η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ)) * volume Bsm
          = ∫⁻ _z in Bsm, ENNReal.ofReal (η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ)) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Bsm, ENNReal.ofReal (oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v)) :=
            setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hlow
        _ ≤ ∫⁻ z in transverseBox (b v) Q R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b v) f (αQ v) z) M k' (jQ v)) :=
            lintegral_mono_set hBsm_sub
        _ ≤ ENNReal.ofReal (η₂ * ℓ ^ (m + 1)) := hgood v hv
    rw [volume_transverse_box z_y (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hint_le
    have hreal : η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ) * (2 * (δ₀ * ℓ)) ^ m ≤ η₂ * ℓ ^ (m + 1) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint_le
    have hmul_eq : η₁ ^ 2 * ((2 : ℝ) ^ A * ℓ) * (2 * (δ₀ * ℓ)) ^ m = 2 * (η₂ * ℓ ^ (m + 1)) := by
      rw [hη₂_eq, show 2 * (δ₀ * ℓ) = (2 * δ₀) * ℓ by ring, mul_pow, pow_succ]; ring
    have hpos_rhs : 0 < η₂ * ℓ ^ (m + 1) := by positivity
    linarith
  have hdir_approx : ∀ x ∈ UnitDyadicCube.closedDilate C₀ Q,
      ∀ y ∈ UnitDyadicCube.closedDilate C₀ Q, ∀ v ∈ F,
      x ≠ y → ‖‖x - y‖⁻¹ • (x - y) - v‖ ≤ δ_net →
      |dist (f x) (f y) - cDir v * ‖x - y‖| ≤ τ * ℓ := by
    intro x hx y hy v hv hxy huv
    let r : ℝ := ‖x - y‖
    have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hr_le : r ≤ R_cube * ℓ := hdist_pair x hx y hy
    let x' : EuclideanSpace ℝ (Fin (m + 1)) := y + r • v
    have hxx' : dist x x' ≤ R_cube * δ_net * ℓ := by
      rw [dist_eq_norm]
      have hsub : x - x' = r • (r⁻¹ • (x - y) - v) := by
        dsimp only [x']
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hr_pos.le]
      calc r * ‖r⁻¹ • (x - y) - v‖ ≤ (R_cube * ℓ) * δ_net :=
            mul_le_mul hr_le huv (norm_nonneg _) (by positivity)
        _ = R_cube * δ_net * ℓ := by ring
    let z_y : Fin m → ℝ := fun i ↦ (b v).repr y i.succ
    have hzy : ∀ i : Fin m, |z_y i - zCenter v i| ≤ R_cube * ℓ := fun i ↦ by
      have h1 : |z_y i - zCenter v i| ≤ ‖(b v).repr (y - UnitDyadicCube.center Q)‖ := by
        have hsub : z_y i - zCenter v i = (b v).repr (y - UnitDyadicCube.center Q) i.succ := by
          dsimp only [z_y, zCenter]; rw [map_sub]; rfl
        rw [hsub]
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((b v).repr (y - UnitDyadicCube.center Q)) i.succ
      rw [(b v).repr.norm_map] at h1
      exact h1.trans ((hdist_center y hy).trans (by nlinarith))
    obtain ⟨z, hzz, hz_box, hz_eng⟩ := hcheb v hv z_y hzy
    have hrepr_x'_0 : (b v).repr x' 0 = (b v).repr y 0 + r := by
      dsimp only [x']
      rw [(b v).repr_apply_apply, (b v).repr_apply_apply, inner_add_right, inner_smul_right,
        hb0 v hv, real_inner_self_eq_norm_sq, hF_unit v hv, one_pow, mul_one]
    have hrepr_x'_succ : ∀ i : Fin m, (b v).repr x' i.succ = z_y i := fun i ↦ by
      dsimp only [x', z_y]
      rw [(b v).repr_apply_apply, (b v).repr_apply_apply, inner_add_right, inner_smul_right]
      have h0 : inner ℝ (b v i.succ) v = 0 := by
        nth_rw 2 [← hb0 v hv]
        exact (b v).orthonormal.2 (Fin.succ_ne_zero i)
      rw [h0, mul_zero, add_zero]
    let sy : ℝ := (b v).repr y 0 - shiftVal (αQ v)
    let sx' : ℝ := (b v).repr x' 0 - shiftVal (αQ v)
    have hsy_mem : sy ∈ Icc ((jQ v : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)))
        (((jQ v + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) := by
      have h0 : |(b v).repr y 0 - (b v).repr (UnitDyadicCube.center Q) 0| ≤ (R_cube / 2) * ℓ := by
        have h1 : |(b v).repr (y - UnitDyadicCube.center Q) 0| ≤
            ‖(b v).repr (y - UnitDyadicCube.center Q)‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le ((b v).repr (y - UnitDyadicCube.center Q)) 0
        rw [(b v).repr.norm_map] at h1
        have hsub : (b v).repr y 0 - (b v).repr (UnitDyadicCube.center Q) 0 =
            (b v).repr (y - UnitDyadicCube.center Q) 0 := by rw [map_sub]; rfl
        rw [hsub]
        exact h1.trans (hdist_center y hy)
      have habs := abs_le.mp h0
      have hc := hcov v hv
      exact ⟨by dsimp only [sy, k']; linarith [hc.1], by dsimp only [sy, k']; linarith [hc.2]⟩
    have hsx'_mem : sx' ∈ Icc ((jQ v : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)))
        (((jQ v + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) := by
      have h0 : |(b v).repr x' 0 - (b v).repr (UnitDyadicCube.center Q) 0| ≤ R_cube * ℓ := by
        have hx0 : |(b v).repr x 0 - (b v).repr (UnitDyadicCube.center Q) 0| ≤
            (R_cube / 2) * ℓ := by
          have h1 : |(b v).repr (x - UnitDyadicCube.center Q) 0| ≤
              ‖(b v).repr (x - UnitDyadicCube.center Q)‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le ((b v).repr (x - UnitDyadicCube.center Q)) 0
          rw [(b v).repr.norm_map] at h1
          have hsub : (b v).repr x 0 - (b v).repr (UnitDyadicCube.center Q) 0 =
              (b v).repr (x - UnitDyadicCube.center Q) 0 := by rw [map_sub]; rfl
          rw [hsub]
          exact h1.trans (hdist_center x hx)
        have hdx : |(b v).repr x' 0 - (b v).repr x 0| ≤ (R_cube / 2) * ℓ := by
          have h1 : |(b v).repr (x' - x) 0| ≤ ‖(b v).repr (x' - x)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((b v).repr (x' - x)) 0
          rw [(b v).repr.norm_map, ← dist_eq_norm, dist_comm] at h1
          have hsub : (b v).repr x' 0 - (b v).repr x 0 = (b v).repr (x' - x) 0 := by
            rw [map_sub]; rfl
          rw [hsub]
          have h2 : R_cube * δ_net * ℓ ≤ (R_cube / 2) * ℓ := by nlinarith
          exact h1.trans (hxx'.trans h2)
        have htri := abs_add_le ((b v).repr x' 0 - (b v).repr x 0)
          ((b v).repr x 0 - (b v).repr (UnitDyadicCube.center Q) 0)
        rw [sub_add_sub_cancel] at htri
        linarith
      have habs := abs_le.mp h0
      have hc := hcov v hv
      exact ⟨by dsimp only [sx', k']; linarith [hc.1], by dsimp only [sx', k']; linarith [hc.2]⟩
    have h1d := oneDim_linear_approx_of_oscEnergy_le
      (lipschitzWith_lineCurve (b v) hf (αQ v) z) hη₁ hz_eng sx' hsx'_mem sy hsy_mem
    have hs_diff : |sx' - sy| = r := by
      have : sx' - sy = r := by dsimp only [sx', sy]; rw [hrepr_x'_0]; ring
      rw [this, abs_of_pos hr_pos]
    rw [hs_diff] at h1d
    let p₁ : EuclideanSpace ℝ (Fin (m + 1)) := (b v).repr.symm (joinCoords ((b v).repr y 0) z)
    let p₂ : EuclideanSpace ℝ (Fin (m + 1)) := (b v).repr.symm (joinCoords ((b v).repr x' 0) z)
    have hgy : lineCurve (b v) f (αQ v) z sy = f p₁ := by
      unfold lineCurve; dsimp only [sy, p₁]; rw [sub_add_cancel]
    have hgx' : lineCurve (b v) f (αQ v) z sx' = f p₂ := by
      unfold lineCurve; dsimp only [sx', p₂]; rw [sub_add_cancel]
    rw [hgx', hgy] at h1d
    have hdp1 : dist y p₁ ≤ D * δ₀ * ℓ := by
      have hy_eq : y = (b v).repr.symm (joinCoords ((b v).repr y 0) z_y) := by
        rw [joinCoords_eta, (b v).repr.symm_apply_apply]
      conv_lhs => rw [hy_eq]
      rw [(b v).repr.symm.isometry.dist_eq]
      have hzz' : ∀ i : Fin m, |z_y i - z i| ≤ δ₀ * ℓ := fun i ↦ by
        rw [abs_sub_comm]; exact hzz i
      calc dist _ _ ≤ D * (δ₀ * ℓ) := dist_joinCoords_same_t_le _ (by positivity) hzz'
        _ = D * δ₀ * ℓ := by ring
    have hdp2 : dist x' p₂ ≤ D * δ₀ * ℓ := by
      have hx'_eq : x' = (b v).repr.symm (joinCoords ((b v).repr x' 0) z_y) := by
        have hje : joinCoords ((b v).repr x' 0) z_y = (b v).repr x' := by
          ext i; refine Fin.cases rfl (fun j ↦ (hrepr_x'_succ j).symm) i
        rw [hje, (b v).repr.symm_apply_apply]
      conv_lhs => rw [hx'_eq]
      rw [(b v).repr.symm.isometry.dist_eq]
      have hzz' : ∀ i : Fin m, |z_y i - z i| ≤ δ₀ * ℓ := fun i ↦ by
        rw [abs_sub_comm]; exact hzz i
      calc dist _ _ ≤ D * (δ₀ * ℓ) := dist_joinCoords_same_t_le _ (by positivity) hzz'
        _ = D * δ₀ * ℓ := by ring
    have hfx_p2 : dist (f x) (f p₂) ≤ R_cube * δ_net * ℓ + D * δ₀ * ℓ := by
      have hlip := hf.dist_le_mul x p₂
      rw [NNReal.coe_one, one_mul] at hlip
      exact hlip.trans ((dist_triangle x x' p₂).trans (add_le_add hxx' hdp2))
    have hfy_p1 : dist (f y) (f p₁) ≤ D * δ₀ * ℓ := by
      have hlip := hf.dist_le_mul y p₁
      rw [NNReal.coe_one, one_mul] at hlip
      exact hlip.trans hdp1
    have hdist_close : |dist (f x) (f y) - dist (f p₂) (f p₁)| ≤
        R_cube * δ_net * ℓ + 2 * D * δ₀ * ℓ := by
      have h1 : dist (f x) (f y) ≤ dist (f p₂) (f p₁) + (R_cube * δ_net * ℓ + 2 * D * δ₀ * ℓ) := by
        have ht1 := dist_triangle (f x) (f p₂) (f y)
        have ht2 := dist_triangle (f p₂) (f p₁) (f y)
        rw [dist_comm (f p₁) (f y)] at ht2
        linarith
      have h2 : dist (f p₂) (f p₁) ≤ dist (f x) (f y) + (R_cube * δ_net * ℓ + 2 * D * δ₀ * ℓ) := by
        have ht1 := dist_triangle (f p₂) (f x) (f p₁)
        have ht2 := dist_triangle (f x) (f y) (f p₁)
        rw [dist_comm (f p₂) (f x)] at ht1
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsp_err : |dyadicSpeed (lineCurve (b v) f (αQ v) z) k' (jQ v) * r - cDir v * r| ≤
        (4 * R₂ * D * R_cube / (2 : ℝ) ^ A) * ℓ := by
      rw [← sub_mul, abs_mul, abs_of_pos hr_pos]
      calc |dyadicSpeed (lineCurve (b v) f (αQ v) z) k' (jQ v) - cDir v| * r
          ≤ (4 * R₂ * D / (2 : ℝ) ^ A) * (R_cube * ℓ) :=
            mul_le_mul (hspeed_close v hv z hz_box) hr_le hr_pos.le (by positivity)
        _ = (4 * R₂ * D * R_cube / (2 : ℝ) ^ A) * ℓ := by ring
    rw [h2k'_eq] at h1d
    have h1 := abs_le.mp hdist_close
    have h2 := abs_le.mp h1d
    have h3 := abs_le.mp hsp_err
    have he1 : 2 * D * δ₀ * ℓ ≤ (τ / 8) * ℓ :=
      mul_le_mul_of_nonneg_right hδ₀_bd hℓ_pos.le
    have he2 : R_cube * δ_net * ℓ ≤ (τ / 8) * ℓ :=
      mul_le_mul_of_nonneg_right hδ_net_bd hℓ_pos.le
    have he3 : (2 * η₁ + 4 * (2 : ℝ) ^ (-(M : ℤ))) * ((2 : ℝ) ^ A * ℓ) ≤ (τ / 4) * ℓ := by
      rw [← mul_assoc]
      have hsum : (2 * η₁ + 4 * (2 : ℝ) ^ (-(M : ℤ))) * (2 : ℝ) ^ A ≤ τ / 4 := by
        have h1 : 2 * η₁ * (2 : ℝ) ^ A + 4 * (2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ A =
            (2 * η₁ + 4 * (2 : ℝ) ^ (-(M : ℤ))) * (2 : ℝ) ^ A := by ring
        linarith [hη₁_bd, hM_bd]
      exact mul_le_mul_of_nonneg_right hsum hℓ_pos.le
    have he4 : (4 * R₂ * D * R_cube / (2 : ℝ) ^ A) * ℓ ≤ (τ / 8) * ℓ :=
      mul_le_mul_of_nonneg_right hA_bd hℓ_pos.le
    have hτℓ : 0 ≤ τ * ℓ := mul_nonneg hτ.le hℓ_pos.le
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1, h3.1, he1, he2, he3, he4, hτℓ],
      by linarith [h1.2, h2.2, h3.2, he1, he2, he3, he4, hτℓ]⟩
  let pickDir (u : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
    if hu : ‖u‖ = 1 then Classical.choose (hF_net u hu) else 0
  have hpick_mem : ∀ u, ‖u‖ = 1 → pickDir u ∈ F := fun u hu ↦ by
    simp only [pickDir, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hF_net u hu)).1
  have hpick_dist : ∀ u, ‖u‖ = 1 → ‖u - pickDir u‖ ≤ δ_net := fun u hu ↦ by
    simp only [pickDir, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hF_net u hu)).2
  let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun w ↦
    if w = 0 then 0
    else ((cDir (pickDir (‖w‖⁻¹ • w)) + cDir (pickDir (‖w‖⁻¹ • (-w)))) / 2) * ‖w‖
  have hψ_nn : ∀ w, 0 ≤ ψ w := fun w ↦ by
    dsimp only [ψ]
    split_ifs
    · exact le_rfl
    · have hc : 0 ≤ (cDir (pickDir (‖w‖⁻¹ • w)) + cDir (pickDir (‖w‖⁻¹ • (-w)))) / 2 := by
        linarith [hcDir_nn (pickDir (‖w‖⁻¹ • w)), hcDir_nn (pickDir (‖w‖⁻¹ • (-w)))]
      exact mul_nonneg hc (norm_nonneg w)
  have hψ_le : ∀ w, ψ w ≤ ‖w‖ := fun w ↦ by
    dsimp only [ψ]
    split_ifs
    · exact norm_nonneg w
    · have hc : (cDir (pickDir (‖w‖⁻¹ • w)) + cDir (pickDir (‖w‖⁻¹ • (-w)))) / 2 ≤ 1 := by
        linarith [hcDir_le (pickDir (‖w‖⁻¹ • w)), hcDir_le (pickDir (‖w‖⁻¹ • (-w)))]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg w)
  have hψ_smul : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin (m + 1))), ψ (r • w) = |r| * ψ w := by
    intro r w
    by_cases hw : w = 0
    · subst hw; simp [ψ]
    · by_cases hr : r = 0
      · subst hr; simp [ψ]
      · have hrw : r • w ≠ 0 := smul_ne_zero hr hw
        have hnorm_w : 0 < ‖w‖ := norm_pos_iff.mpr hw
        simp only [ψ, hrw, hw, ↓reduceIte, norm_smul, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
        · have hu1 : (|r| * ‖w‖)⁻¹ • (r • w) = ‖w‖⁻¹ • (-w) := by
            rw [abs_of_neg hr_neg, smul_smul, smul_neg]
            have hcoef : ((-r) * ‖w‖)⁻¹ * r = -(‖w‖⁻¹) := by field_simp [hr, hnorm_w.ne']
            rw [hcoef, neg_smul]
          have hu2 : (|r| * ‖w‖)⁻¹ • (-(r • w)) = ‖w‖⁻¹ • w := by
            rw [abs_of_neg hr_neg, ← neg_smul, smul_smul]
            have hcoef : ((-r) * ‖w‖)⁻¹ * (-r) = ‖w‖⁻¹ := by field_simp [hr, hnorm_w.ne']
            rw [hcoef]
          rw [hu1, hu2]; ring
        · have hu1 : (|r| * ‖w‖)⁻¹ • (r • w) = ‖w‖⁻¹ • w := by
            rw [abs_of_pos hr_pos, smul_smul]
            have hcoef : (r * ‖w‖)⁻¹ * r = ‖w‖⁻¹ := by field_simp [hr, hnorm_w.ne']
            rw [hcoef]
          have hu2 : (|r| * ‖w‖)⁻¹ • (-(r • w)) = ‖w‖⁻¹ • (-w) := by
            rw [abs_of_pos hr_pos, smul_neg, smul_smul, smul_neg]
            have hcoef : (r * ‖w‖)⁻¹ * r = ‖w‖⁻¹ := by field_simp [hr, hnorm_w.ne']
            rw [hcoef]
          rw [hu1, hu2]; ring
  have hψ_approx : ∀ x ∈ UnitDyadicCube.closedDilate C₀ Q,
      ∀ y ∈ UnitDyadicCube.closedDilate C₀ Q, |dist (f x) (f y) - ψ (x - y)| ≤ τ * ℓ := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp only [ψ, dist_self, sub_self, ↓reduceIte, abs_zero]; positivity
    · have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub_ne
      have hu1 : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu2 : ‖‖x - y‖⁻¹ • (-(x - y))‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), norm_neg,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hb1 := hdir_approx x hx y hy (pickDir (‖x - y‖⁻¹ • (x - y)))
        (hpick_mem _ hu1) hxy (hpick_dist _ hu1)
      have hb2_raw := hdir_approx y hy x hx (pickDir (‖y - x‖⁻¹ • (y - x)))
        (hpick_mem _ (by rwa [norm_sub_rev, neg_sub] at hu2)) (Ne.symm hxy)
        (hpick_dist _ (by rwa [norm_sub_rev, neg_sub] at hu2))
      have hneg_eq : ‖y - x‖⁻¹ • (y - x) = ‖x - y‖⁻¹ • (-(x - y)) := by
        rw [norm_sub_rev, neg_sub]
      rw [hneg_eq, dist_comm, norm_sub_rev y x] at hb2_raw
      simp only [ψ, hsub_ne, ↓reduceIte]
      have h1 := abs_le.mp hb1
      have h2 := abs_le.mp hb2_raw
      exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hψ_approx_Q : ∀ x ∈ UnitDyadicCube.closedSet Q, ∀ y ∈ UnitDyadicCube.closedSet Q,
      |dist (f x) (f y) - ψ (x - y)| ≤ τ * UnitDyadicCube.side Q := fun x hx y hy ↦
    hψ_approx x (UnitDyadicCube.closedSet_subset_closedDilate hC₀ Q hx)
      y (UnitDyadicCube.closedSet_subset_closedDilate hC₀ Q hy)
  obtain ⟨N, hN⟩ := exists_seminorm_approx_of_homogeneous hψ_nn hψ_le hψ_smul hτ.le hα hψ_approx_Q
  have hN_err : ∀ x ∈ UnitDyadicCube.closedDilate C₀ Q ∩ closedUnitCube (m + 1),
      ∀ y ∈ UnitDyadicCube.closedDilate C₀ Q ∩ closedUnitCube (m + 1),
        |dist (f x) (f y) - N (x - y)| ≤ ε * (C₀ * ℓ) := by
    intro x hx y hy
    have h1 := abs_le.mp (hψ_approx x hx.1 y hy.1)
    have h2 := abs_le.mp (hN (x - y))
    have hmax_bd : max α (2 * ((m + 1 + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * D ≤ ε / 4 := by
      rw [max_mul_of_nonneg _ _ hD_pos.le]
      exact max_le hα_bd hτ_bd2
    have hN_diff : max α (2 * ((m + 1 + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖x - y‖ ≤
        (ε / 4) * (C₀ * ℓ) := by
      calc max α (2 * ((m + 1 + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * ‖x - y‖
          ≤ max α (2 * ((m + 1 + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * (R_cube * ℓ) :=
            mul_le_mul_of_nonneg_left (hdist_pair x hx.1 y hy.1) (le_trans hα.le (le_max_left _ _))
        _ = (max α (2 * ((m + 1 + 2 : ℕ) : ℝ) * (1 + α) * τ / α) * D) * (C₀ * ℓ) := by
            dsimp only [R_cube]; ring
        _ ≤ (ε / 4) * (C₀ * ℓ) := mul_le_mul_of_nonneg_right hmax_bd (by positivity)
    have hτ_le : τ * ℓ ≤ (ε / 4) * (C₀ * ℓ) := by
      have hC₀_ℓ : ℓ ≤ C₀ * ℓ := le_mul_of_one_le_left hℓ_pos.le hC₀
      exact mul_le_mul hτ_bd1 hC₀_ℓ hℓ_pos.le (by positivity)
    have hεC₀ℓ : 0 ≤ ε * (C₀ * ℓ) := by positivity
    exact abs_le.mpr ⟨by linarith [h1.1, h2.1, hN_diff, hτ_le, hεC₀ℓ],
      by linarith [h1.2, h2.2, hN_diff, hτ_le, hεC₀ℓ]⟩
  rw [metricDerivDev_def]
  have hC₀ℓ_pos : 0 < C₀ * ℓ := mul_pos (by linarith) hℓ_pos
  have hC₀ℓ_ne0 : ENNReal.ofReal (C₀ * ℓ) ≠ 0 := (ENNReal.ofReal_pos.mpr hC₀ℓ_pos).ne'
  calc (ENNReal.ofReal (C₀ * ℓ))⁻¹ *
          ⨅ N' : Seminorm ℝ (EuclideanSpace ℝ (Fin (m + 1))),
            ⨆ x ∈ UnitDyadicCube.closedDilate C₀ Q ∩ closedUnitCube (m + 1),
              ⨆ y ∈ UnitDyadicCube.closedDilate C₀ Q ∩ closedUnitCube (m + 1),
                ENNReal.ofReal |dist (f x) (f y) - N' (x - y)|
      ≤ (ENNReal.ofReal (C₀ * ℓ))⁻¹ *
          ⨆ x ∈ UnitDyadicCube.closedDilate C₀ Q ∩ closedUnitCube (m + 1),
            ⨆ y ∈ UnitDyadicCube.closedDilate C₀ Q ∩ closedUnitCube (m + 1),
              ENNReal.ofReal |dist (f x) (f y) - N (x - y)| :=
        mul_le_mul_of_nonneg_left (iInf_le _ N) zero_le
    _ ≤ (ENNReal.ofReal (C₀ * ℓ))⁻¹ * ENNReal.ofReal (ε * (C₀ * ℓ)) := by
        refine mul_le_mul_of_nonneg_left (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_) zero_le
        exact ENNReal.ofReal_le_ofReal (hN_err x hx y hy)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_mul hε.le, mul_comm (ENNReal.ofReal ε), ← mul_assoc,
          ENNReal.inv_mul_cancel hC₀ℓ_ne0 ENNReal.ofReal_ne_top, one_mul]

/-- Equal-level volume packing multiplicity bound: for fixed level `k ≥ A`, orthonormal basis `b`,
shift `α`, dyadic interval index `j`, and transverse coordinate `z`, the number of level-`k`
dyadic cubes whose center projects into `[j * 2^(-(k-A)) + shift, (j+1) * 2^(-(k-A)) + shift]` and
whose transverse box contains `z` is at most `(2^A + 2 * √(m+1)) * (2 * (R₂ + √(m+1)))^m`. -/
private lemma card_overlapping_cubes_le {m A k : ℕ} (hkA : A ≤ k)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (α : Bool) (j : ℤ) (z : Fin m → ℝ) {R₂ : ℝ} (hR₂ : 0 ≤ R₂)
    (S : Finset (UnitDyadicCube (m + 1)))
    (hlevel : ∀ Q ∈ S, Q.level = k)
    (hproj : ∀ Q ∈ S,
      (j : ℝ) * (2 : ℝ) ^ (-((k - A : ℕ) : ℤ)) + shiftVal α ≤
        b.repr (UnitDyadicCube.center Q) 0 ∧
      b.repr (UnitDyadicCube.center Q) 0 ≤
        ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((k - A : ℕ) : ℤ)) + shiftVal α)
    (hz : ∀ Q ∈ S, z ∈ transverseBox b Q R₂) :
    (S.card : ℝ) ≤
      ((2 : ℝ) ^ A + 2 * Real.sqrt (m + 1 : ℕ)) * (2 * (R₂ + Real.sqrt (m + 1 : ℕ))) ^ m := by
  let D : ℝ := Real.sqrt (m + 1 : ℕ)
  let ℓ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hℓ_pos : 0 < ℓ := by positivity
  have h2k'_eq : (2 : ℝ) ^ (-((k - A : ℕ) : ℤ)) = (2 : ℝ) ^ A * ℓ := by
    dsimp only [ℓ]
    rw [← zpow_natCast (2 : ℝ) A, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  let lo : Fin (m + 1) → ℝ := Fin.cons
    ((j : ℝ) * (2 : ℝ) ^ (-((k - A : ℕ) : ℤ)) + shiftVal α - D * ℓ)
    (fun i : Fin m ↦ z i - (R₂ + D) * ℓ)
  let hi : Fin (m + 1) → ℝ := Fin.cons
    (((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((k - A : ℕ) : ℤ)) + shiftVal α + D * ℓ)
    (fun i : Fin m ↦ z i + (R₂ + D) * ℓ)
  let Ybox : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | ∀ i, y i ∈ Icc (lo i) (hi i)}
  let Box : Set (EuclideanSpace ℝ (Fin (m + 1))) := b.repr ⁻¹' Ybox
  have hYbox_meas : MeasurableSet Ybox := by
    have heq : Ybox = ⋂ i : Fin (m + 1),
        (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y i) ⁻¹' Icc (lo i) (hi i) := by
      ext y; simp [Ybox]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hvol_Box : volume Box =
      ENNReal.ofReal ((((2 : ℝ) ^ A + 2 * D) * (2 * (R₂ + D)) ^ m) * ℓ ^ (m + 1)) := by
    rw [b.measurePreserving_repr.measure_preimage hYbox_meas.nullMeasurableSet,
      volume_box_euclidean, Fin.prod_univ_succ]
    have h0 : hi 0 - lo 0 = ((2 : ℝ) ^ A + 2 * D) * ℓ := by
      dsimp only [lo, hi]
      simp only [Fin.cons_zero]
      rw [h2k'_eq]; push_cast; ring
    have hsucc : ∀ i : Fin m, hi i.succ - lo i.succ = (2 * (R₂ + D)) * ℓ := fun i ↦ by
      dsimp only [lo, hi]
      simp only [Fin.cons_succ]; ring
    rw [h0]
    simp_rw [hsucc]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, pow_succ]; ring
  have hsub_Box : ∀ Q ∈ S, Q.toSet ⊆ Box := by
    intro Q hQS x hx
    have hx_cl : x ∈ UnitDyadicCube.closedSet Q := UnitDyadicCube.toSet_subset_closedSet Q hx
    have hside : UnitDyadicCube.side Q = ℓ := by rw [UnitDyadicCube.side_def, hlevel Q hQS]
    have hxc : ‖x - UnitDyadicCube.center Q‖ ≤ D * ℓ := by
      have hcoord : ∀ i : Fin (m + 1), |x i - UnitDyadicCube.center Q i| ≤ ℓ := fun i ↦ by
        have hqi := hx_cl i
        rw [hside] at hqi
        rw [UnitDyadicCube.center_apply, hside]
        exact abs_le.mpr ⟨by linarith [hqi.1], by linarith [hqi.2]⟩
      exact norm_le_sqrt_mul_of_coord_le hℓ_pos.le hcoord
    have hcoord_b : ∀ i : Fin (m + 1),
        |b.repr x i - b.repr (UnitDyadicCube.center Q) i| ≤ D * ℓ := fun i ↦ by
      have h1 : |b.repr (x - UnitDyadicCube.center Q) i| ≤
          ‖b.repr (x - UnitDyadicCube.center Q)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr (x - UnitDyadicCube.center Q)) i
      rw [b.repr.norm_map] at h1
      have hsub : b.repr x i - b.repr (UnitDyadicCube.center Q) i =
          b.repr (x - UnitDyadicCube.center Q) i := by rw [map_sub]; rfl
      rw [hsub]; exact h1.trans hxc
    intro i
    refine Fin.cases ?_ (fun j' ↦ ?_) i
    · have h0 := abs_le.mp (hcoord_b 0)
      have hp := hproj Q hQS
      dsimp only [lo, hi]
      simp only [Fin.cons_zero]
      exact ⟨by linarith [hp.1, h0.1], by linarith [hp.2, h0.2]⟩
    · have hj' := abs_le.mp (hcoord_b j'.succ)
      have hzj := hz Q hQS j' (mem_univ j')
      rw [hside] at hzj
      dsimp only [lo, hi]
      simp only [Fin.cons_succ]
      exact ⟨by linarith [hzj.2, hj'.1], by linarith [hzj.1, hj'.2]⟩
  have hdisj : Set.PairwiseDisjoint (↑S : Set (UnitDyadicCube (m + 1))) UnitDyadicCube.toSet := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hl1 : Q₁.level = k := hlevel Q₁ hQ₁
    have hl2 : Q₂.level = k := hlevel Q₂ hQ₂
    rcases Q₁ with ⟨l₁, c₁⟩
    rcases Q₂ with ⟨l₂, c₂⟩
    dsimp only at hl1 hl2
    subst hl1; subst hl2
    have hcne : c₁ ≠ c₂ := fun h ↦ hne (by subst h; rfl)
    exact pairwiseDisjoint_toSet_same_level _ hcne
  have hvol_le : (S.card : ℝ≥0∞) * ENNReal.ofReal (ℓ ^ (m + 1)) ≤ volume Box := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (ℓ ^ (m + 1))
        = ∑ _Q ∈ S, ENNReal.ofReal (ℓ ^ (m + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ Q ∈ S, volume Q.toSet := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          rw [volume_toSet_unitDyadicCube, UnitDyadicCube.side_def, hlevel Q hQ]
      _ = volume (⋃ Q ∈ S, Q.toSet) :=
          (measure_biUnion_finset hdisj fun Q _ ↦ measurableSet_toSet_unitDyadicCube Q).symm
      _ ≤ volume Box := measure_mono (iUnion₂_subset hsub_Box)
  rw [hvol_Box, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  exact le_of_mul_le_mul_right hreal (by positivity : 0 < ℓ ^ (m + 1))

/-- The total volume of all unit dyadic cubes at a fixed level `k` equals `1`. -/
private lemma sum_volume_level_le_one {d : ℕ} (k : ℕ) (S : Finset (UnitDyadicCube d))
    (hlevel : ∀ Q ∈ S, Q.level = k) :
    ∑ Q ∈ S, volume (UnitDyadicCube.closedSet Q) ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑S : Set (UnitDyadicCube d)) UnitDyadicCube.toSet := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hl1 : Q₁.level = k := hlevel Q₁ hQ₁
    have hl2 : Q₂.level = k := hlevel Q₂ hQ₂
    rcases Q₁ with ⟨l₁, c₁⟩
    rcases Q₂ with ⟨l₂, c₂⟩
    dsimp only at hl1 hl2
    subst hl1; subst hl2
    exact pairwiseDisjoint_toSet_same_level _ (fun h ↦ hne (by subst h; rfl))
  calc ∑ Q ∈ S, volume (UnitDyadicCube.closedSet Q)
      = ∑ Q ∈ S, volume Q.toSet := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [UnitDyadicCube.volume_closedSet, volume_toSet_unitDyadicCube]
    _ = volume (⋃ Q ∈ S, Q.toSet) :=
        (measure_biUnion_finset hdisj fun Q _ ↦ measurableSet_toSet_unitDyadicCube Q).symm
    _ ≤ volume (closedUnitCube d) := measure_mono (iUnion₂_subset fun Q _ ↦
        (UnitDyadicCube.toSet_subset_closedSet Q).trans
          (UnitDyadicCube.closedSet_subset_closedUnitCube Q))
    _ = 1 := by
        rw [← UnitDyadicCube.closedSet_root d, UnitDyadicCube.volume_closedSet,
          UnitDyadicCube.side_root]; simp

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sum_biUnion_le_ennreal {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      calc ∑ b ∈ t a ∪ s.biUnion t, f b
          ≤ (∑ b ∈ t a ∪ s.biUnion t, f b) + ∑ b ∈ t a ∩ s.biUnion t, f b := le_self_add
        _ = (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
    exact hunion.trans (add_le_add le_rfl ih)

end DirectionalFubini

/-- **Azzam–Schul Quantitative Metric Differentiation Packing Theorem** (J. Azzam and R. Schul,
*A quantitative metric differentiation theorem*, *Proc. Amer. Math. Soc.* **142** (2014),
`doi:10.1090/s0002-9939-2014-11874-0`, Theorem 1.1), proved under standard Lean axioms: for every
dimension $d \ge 1$, threshold $\varepsilon > 0$, and dilation factor $C_0 \ge 1$, there exists
$C > 0$ such that for every metric space $Y$ and every $1$-Lipschitz map
$f \colon \mathbb{R}^d \to Y$, the sum of volumes of dyadic cubes $Q \subseteq [0, 1]^d$ with
$\mathrm{md}_f(C_0 Q) > \varepsilon$ is bounded by $C$. -/
theorem metricDerivDev_packing {d : ℕ} (hd : 1 ≤ d) {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 1 ≤ C₀) :
    ∃ C > 0, ∀ (Y : Type u) [MetricSpace Y] (f : EuclideanSpace ℝ (Fin d) → Y),
      LipschitzWith 1 f →
      (∑' Q : {Q : UnitDyadicCube d // ENNReal.ofReal ε < metricDerivDev f C₀ Q},
        volume (UnitDyadicCube.closedSet Q.1)) ≤ ENNReal.ofReal C := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  let D : ℝ := Real.sqrt (m + 1 : ℕ)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let R_cube : ℝ := C₀ * D
  have hR_cube_pos : 0 < R_cube := mul_pos (by linarith) hD_pos
  let α : ℝ := min 1 (ε / (4 * D))
  have hα_pos : 0 < α := lt_min one_pos (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_bd : α * D ≤ ε / 4 := by
    calc α * D ≤ (ε / (4 * D)) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
      _ = ε / 4 := by field_simp [hD_pos.ne']
  let τ : ℝ := min (ε / 4) (α * ε / (16 * ((m + 3 : ℕ) : ℝ) * D))
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ_bd1 : τ ≤ ε / 4 := min_le_left _ _
  have hτ_bd2 : 2 * ((m + 3 : ℕ) : ℝ) * (1 + α) * τ / α * D ≤ ε / 4 := by
    have hτ2 : τ ≤ α * ε / (16 * ((m + 3 : ℕ) : ℝ) * D) := min_le_right _ _
    have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    calc 2 * ((m + 3 : ℕ) : ℝ) * (1 + α) * τ / α * D
        ≤ 2 * ((m + 3 : ℕ) : ℝ) * 2 * (α * ε / (16 * ((m + 3 : ℕ) : ℝ) * D)) / α * D := by
          gcongr; linarith
      _ = ε / 4 := by field_simp [hα_pos.ne', hD_pos.ne', hm3.ne']; ring
  let δ₀ : ℝ := τ / (16 * D)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_bd : 2 * D * δ₀ ≤ τ / 8 := by dsimp only [δ₀]; field_simp [hD_pos.ne']; linarith
  let δ_net : ℝ := min (1 / 2) (τ / (8 * R_cube))
  have hδ_net_pos : 0 < δ_net := lt_min (by norm_num) (by positivity)
  have hδ_net_half : δ_net ≤ 1 / 2 := min_le_left _ _
  have hδ_net_bd : R_cube * δ_net ≤ τ / 8 := by
    calc R_cube * δ_net ≤ R_cube * (τ / (8 * R_cube)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hR_cube_pos.le
      _ = τ / 8 := by field_simp [hR_cube_pos.ne']
  let R₂ : ℝ := R_cube + δ₀
  have hR₂_pos : 0 < R₂ := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℕ, max (12 * R_cube) (32 * R₂ * D * R_cube / τ) ≤ (2 : ℝ) ^ A := by
    obtain ⟨A, hA⟩ := exists_nat_gt (max (12 * R_cube) (32 * R₂ * D * R_cube / τ))
    refine ⟨A, le_trans hA.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := A)).le
  have hA_cov : 12 * R_cube ≤ (2 : ℝ) ^ A := (le_max_left _ _).trans hA
  have hA_bd : 4 * R₂ * D * R_cube / (2 : ℝ) ^ A ≤ τ / 8 := by
    have h1 : 32 * R₂ * D * R_cube / τ ≤ (2 : ℝ) ^ A := (le_max_right _ _).trans hA
    have h2 : 32 * R₂ * D * R_cube ≤ (2 : ℝ) ^ A * τ := (div_le_iff₀ hτ_pos).mp h1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ A)]
    linarith
  let η₁ : ℝ := τ / (16 * (2 : ℝ) ^ A)
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₁_bd : 2 * η₁ * (2 : ℝ) ^ A ≤ τ / 8 := by
    dsimp only [η₁]
    have h2A : (2 : ℝ) ^ A ≠ 0 := by positivity
    field_simp [h2A]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 32 * (2 : ℝ) ^ A / τ ≤ (2 : ℝ) ^ M := by
    obtain ⟨M, hM⟩ := exists_nat_gt (32 * (2 : ℝ) ^ A / τ)
    refine ⟨M, le_trans hM.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  have hM_bd : 4 * (2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ A ≤ τ / 8 := by
    have h1 : 32 * (2 : ℝ) ^ A ≤ (2 : ℝ) ^ M * τ := (div_le_iff₀ hτ_pos).mp hM
    rw [zpow_neg, zpow_natCast]
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hmul : 4 * ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ A * (2 : ℝ) ^ M ≤ (τ / 8) * (2 : ℝ) ^ M := by
      have : 4 * ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ A * (2 : ℝ) ^ M = 4 * (2 : ℝ) ^ A := by
        field_simp [h2M.ne']
      rw [this]; linarith
    exact le_of_mul_le_mul_right hmul h2M
  let η₂ : ℝ := (1 / 2) * (2 * δ₀) ^ m * η₁ ^ 2 * (2 : ℝ) ^ A
  have hη₂_pos : 0 < η₂ := by positivity
  obtain ⟨F, hF_unit, hF_net⟩ := exists_unitSphere_net (m := m) hδ_net_pos
  let b : EuclideanSpace ℝ (Fin (m + 1)) →
      OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))) := fun v ↦
    if hv : ‖v‖ = 1 then Classical.choose (exists_orthonormalBasis_first hv)
    else EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hb0 : ∀ v ∈ F, b v 0 = v := fun v hv ↦ by
    simp only [b, hF_unit v hv, ↓reduceDIte]
    exact Classical.choose_spec (exists_orthonormalBasis_first (hF_unit v hv))
  let C_ov : ℝ := ((2 : ℝ) ^ A + 2 * D) * (2 * (R₂ + D)) ^ m
  have hC_ov_pos : 0 < C_ov := by positivity
  let R : ℕ := ⌈D + R₂ + 3⌉₊
  have hR_ge : D + R₂ + 3 ≤ (R : ℝ) := Nat.le_ceil _
  let C : ℝ := (A : ℝ) + 2 * (F.card : ℝ) * (C_ov / η₂) *
    ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Y _ f hf ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let sCubes : Finset (UnitDyadicCube (m + 1)) := s.image Subtype.val
  have hsum_img : ∑ Q ∈ s, volume (UnitDyadicCube.closedSet Q.1) =
      ∑ Q ∈ sCubes, volume (UnitDyadicCube.closedSet Q) := by
    dsimp only [sCubes]
    exact (Finset.sum_image (f := fun Q ↦ volume (UnitDyadicCube.closedSet Q))
      (fun _ _ _ _ h ↦ Subtype.ext h)).symm
  rw [hsum_img]
  let sLo : Finset (UnitDyadicCube (m + 1)) := sCubes.filter (fun Q ↦ Q.level < A)
  let sHi : Finset (UnitDyadicCube (m + 1)) := sCubes.filter (fun Q ↦ A ≤ Q.level)
  have hsplit : ∑ Q ∈ sCubes, volume (UnitDyadicCube.closedSet Q) =
      (∑ Q ∈ sLo, volume (UnitDyadicCube.closedSet Q)) +
      (∑ Q ∈ sHi, volume (UnitDyadicCube.closedSet Q)) := by
    have := (Finset.sum_filter_add_sum_filter_not sCubes (fun Q ↦ Q.level < A)
      (fun Q ↦ volume (UnitDyadicCube.closedSet Q))).symm
    convert this using 2
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Q; simp [sHi, not_lt]
  rw [hsplit]
  have hLo_le : ∑ Q ∈ sLo, volume (UnitDyadicCube.closedSet Q) ≤ ENNReal.ofReal (A : ℝ) := by
    have hfib : ∑ Q ∈ sLo, volume (UnitDyadicCube.closedSet Q) =
        ∑ k ∈ Finset.range A,
          ∑ Q ∈ sLo.filter (fun Q ↦ Q.level = k), volume (UnitDyadicCube.closedSet Q) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := UnitDyadicCube.level)
        (fun Q hQ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hQ).2)]
    rw [hfib]
    calc ∑ k ∈ Finset.range A,
            ∑ Q ∈ sLo.filter (fun Q ↦ Q.level = k), volume (UnitDyadicCube.closedSet Q)
        ≤ ∑ _k ∈ Finset.range A, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun k _ ↦ sum_volume_level_le_one k _ (fun Q hQ ↦
            (Finset.mem_filter.mp hQ).2)
      _ = (A : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal (A : ℝ) := (ENNReal.ofReal_natCast A).symm
  have hcov_ex : ∀ Q : UnitDyadicCube (m + 1), A ≤ Q.level →
      ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
        ∃ p : Bool × ℤ,
          (p.2 : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) + shiftVal p.1 ≤
            (b v).repr (UnitDyadicCube.center Q) 0 - R_cube * UnitDyadicCube.side Q ∧
          (b v).repr (UnitDyadicCube.center Q) 0 + R_cube * UnitDyadicCube.side Q ≤
            ((p.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) + shiftVal p.1 := by
    intro Q hQA v
    have hlen : ((b v).repr (UnitDyadicCube.center Q) 0 + R_cube * UnitDyadicCube.side Q) -
        ((b v).repr (UnitDyadicCube.center Q) 0 - R_cube * UnitDyadicCube.side Q) ≤
        (1 / 6 : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) := by
      have h2k' : (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) = (2 : ℝ) ^ A * UnitDyadicCube.side Q := by
        rw [UnitDyadicCube.side_def, ← zpow_natCast (2 : ℝ) A,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h2k']
      have hside_pos : 0 < UnitDyadicCube.side Q := UnitDyadicCube.side_pos Q
      have h1 : 2 * R_cube ≤ (1 / 6 : ℝ) * (2 : ℝ) ^ A := by linarith [hA_cov]
      have h2 := mul_le_mul_of_nonneg_right h1 hside_pos.le
      linarith
    obtain ⟨α', j', h1, h2⟩ := exists_shifted_dyadic_cover (Q.level - A) hlen
    exact ⟨(α', j'), h1, h2⟩
  let assign (Q : UnitDyadicCube (m + 1)) (v : EuclideanSpace ℝ (Fin (m + 1))) : Bool × ℤ :=
    if hQA : A ≤ Q.level then Classical.choose (hcov_ex Q hQA v) else (false, 0)
  have hassign_spec : ∀ Q : UnitDyadicCube (m + 1), A ≤ Q.level →
      ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
        ((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) + shiftVal (assign Q v).1 ≤
          (b v).repr (UnitDyadicCube.center Q) 0 - R_cube * UnitDyadicCube.side Q ∧
        (b v).repr (UnitDyadicCube.center Q) 0 + R_cube * UnitDyadicCube.side Q ≤
          (((assign Q v).2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-((Q.level - A : ℕ) : ℤ)) +
            shiftVal (assign Q v).1 := fun Q hQA v ↦ by
    simp only [assign, hQA, ↓reduceDIte]
    exact Classical.choose_spec (hcov_ex Q hQA v)
  have hHi_bad : ∀ Q ∈ sHi,
      volume (UnitDyadicCube.closedSet Q) ≤
        (ENNReal.ofReal η₂)⁻¹ * ∑ v ∈ F,
          ∫⁻ z in transverseBox (b v) Q R₂,
            ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
              (assign Q v).2) := by
    intro Q hQ
    have hQA : A ≤ Q.level := (Finset.mem_filter.mp hQ).2
    have hQ_mem : Q ∈ sCubes := (Finset.mem_filter.mp hQ).1
    obtain ⟨⟨Q', hQ'_bad⟩, _, rfl⟩ := Finset.mem_image.mp hQ_mem
    have hex_v : ∃ v ∈ F, ENNReal.ofReal (η₂ * UnitDyadicCube.side Q' ^ (m + 1)) <
        ∫⁻ z in transverseBox (b v) Q' R₂,
          ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q' v).1 z) M (Q'.level - A)
            (assign Q' v).2) := by
      by_contra hall
      push Not at hall
      have hle := goodCube_metricDerivDev_le hf hε hC₀ hα_pos hτ_pos hδ₀_pos hη₁_pos hη₂_pos
        hα_bd hτ_bd1 hτ_bd2 hδ₀_bd hδ_net_half hδ_net_bd rfl hA_bd hη₁_bd hM_bd rfl
        hF_unit hF_net b hb0 hQA (fun v ↦ (assign Q' v).1) (fun v ↦ (assign Q' v).2)
        (fun v _ ↦ hassign_spec Q' hQA v) hall
      exact not_lt_of_ge hle hQ'_bad
    obtain ⟨v, hvF, hv_gt⟩ := hex_v
    have hη₂_ne0 : ENNReal.ofReal η₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hη₂_pos).ne'
    calc volume (UnitDyadicCube.closedSet Q')
        = ENNReal.ofReal (UnitDyadicCube.side Q' ^ (m + 1)) := UnitDyadicCube.volume_closedSet Q'
      _ = (ENNReal.ofReal η₂)⁻¹ * ENNReal.ofReal (η₂ * UnitDyadicCube.side Q' ^ (m + 1)) := by
          rw [ENNReal.ofReal_mul hη₂_pos.le, ← mul_assoc,
            ENNReal.inv_mul_cancel hη₂_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal η₂)⁻¹ *
            ∫⁻ z in transverseBox (b v) Q' R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q' v).1 z) M (Q'.level - A)
                (assign Q' v).2) := mul_le_mul_of_nonneg_left hv_gt.le zero_le
      _ ≤ (ENNReal.ofReal η₂)⁻¹ * ∑ w ∈ F,
            ∫⁻ z in transverseBox (b w) Q' R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b w) f (assign Q' w).1 z) M (Q'.level - A)
                (assign Q' w).2) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun w ↦ ∫⁻ z in transverseBox (b w) Q' R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b w) f (assign Q' w).1 z) M (Q'.level - A)
                (assign Q' w).2)) (fun _ _ ↦ zero_le) hvF) zero_le
  let Zbox : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Icc (-(R : ℝ)) (R : ℝ)
  have hZbox_meas : MeasurableSet Zbox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hZbox_vol : volume Zbox = ENNReal.ofReal ((2 * (R : ℝ)) ^ m) := by
    simpa [Zbox] using volume_transverse_box (0 : Fin m → ℝ) (Nat.cast_nonneg R)
  have hbox_sub_Z : ∀ Q : UnitDyadicCube (m + 1), ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      transverseBox (b v) Q R₂ ⊆ Zbox := by
    intro Q v z hz i _
    have hzi := hz i (mem_univ i)
    have hc_mem : UnitDyadicCube.center Q ∈ closedUnitCube (m + 1) :=
      UnitDyadicCube.closedSet_subset_closedUnitCube Q (UnitDyadicCube.center_mem_closedSet Q)
    have hc_norm : ‖UnitDyadicCube.center Q‖ ≤ D := by
      simpa only [D, mul_one] using norm_le_sqrt_mul_of_coord_le zero_le_one fun j ↦ by
        have := hc_mem j; exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
    have hc_coord : |(b v).repr (UnitDyadicCube.center Q) i.succ| ≤ D := by
      have h1 : |(b v).repr (UnitDyadicCube.center Q) i.succ| ≤
          ‖(b v).repr (UnitDyadicCube.center Q)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((b v).repr (UnitDyadicCube.center Q)) _
      rw [(b v).repr.norm_map] at h1
      exact h1.trans hc_norm
    have habs := abs_le.mp hc_coord
    have hR₂s : R₂ * UnitDyadicCube.side Q ≤ R₂ :=
      mul_le_of_le_one_right hR₂_pos.le (UnitDyadicCube.side_le_one Q)
    exact ⟨by linarith [hzi.1, hR_ge, habs.1, hR₂s], by linarith [hzi.2, hR_ge, habs.2, hR₂s]⟩
  have hj_mem_range : ∀ Q : UnitDyadicCube (m + 1), A ≤ Q.level →
      ∀ v : EuclideanSpace ℝ (Fin (m + 1)), (assign Q v).2 ∈ intRange R (Q.level - A) := by
    intro Q hQA v
    have hc_mem : UnitDyadicCube.center Q ∈ closedUnitCube (m + 1) :=
      UnitDyadicCube.closedSet_subset_closedUnitCube Q (UnitDyadicCube.center_mem_closedSet Q)
    have hc_norm : ‖UnitDyadicCube.center Q‖ ≤ D := by
      simpa only [D, mul_one] using norm_le_sqrt_mul_of_coord_le zero_le_one fun j ↦ by
        have := hc_mem j; exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
    have hc_coord : |(b v).repr (UnitDyadicCube.center Q) 0| ≤ D := by
      have h1 : |(b v).repr (UnitDyadicCube.center Q) 0| ≤
          ‖(b v).repr (UnitDyadicCube.center Q)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((b v).repr (UnitDyadicCube.center Q)) 0
      rw [(b v).repr.norm_map] at h1
      exact h1.trans hc_norm
    have habs := abs_le.mp hc_coord
    have hsp := hassign_spec Q hQA v
    have hshift_lo : 0 ≤ shiftVal (assign Q v).1 := by
      unfold shiftVal; split_ifs <;> norm_num
    have hshift_hi : shiftVal (assign Q v).1 ≤ 1 / 3 := by
      unfold shiftVal; split_ifs <;> norm_num
    let k' := Q.level - A
    have h2k'_pos : (0 : ℝ) < (2 : ℝ) ^ k' := by positivity
    have h2k'_le1 : (2 : ℝ) ^ (-(k' : ℤ)) ≤ 1 := by
      have : (-(k' : ℤ)) ≤ 0 := by omega
      simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) this
    have hcancel : (2 : ℝ) ^ k' * (2 : ℝ) ^ (-(k' : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    have hside_nn : 0 ≤ R_cube * UnitDyadicCube.side Q :=
      mul_nonneg hR_cube_pos.le (UnitDyadicCube.side_nonneg Q)
    have hlo_r : -(R : ℝ) * (2 : ℝ) ^ k' ≤ ((assign Q v).2 : ℝ) := by
      have h1 : -D - 1 / 3 - 1 ≤ ((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)) := by
        have h2 : ((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)) + (2 : ℝ) ^ (-(k' : ℤ)) =
            (((assign Q v).2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)) := by push_cast; ring
        linarith [hsp.2, habs.1, hshift_hi, h2k'_le1, hside_nn, h2]
      have h2 : -(R : ℝ) ≤ ((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)) := by
        linarith [h1, hR_ge, hR₂_pos]
      have hmul := mul_le_mul_of_nonneg_left h2 h2k'_pos.le
      calc -(R : ℝ) * (2 : ℝ) ^ k' = (2 : ℝ) ^ k' * (-(R : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ k' * (((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) := hmul
        _ = ((assign Q v).2 : ℝ) * ((2 : ℝ) ^ k' * (2 : ℝ) ^ (-(k' : ℤ))) := by ring
        _ = ((assign Q v).2 : ℝ) := by rw [hcancel, mul_one]
    have hhi_r : ((assign Q v).2 : ℝ) < (R : ℝ) * (2 : ℝ) ^ k' := by
      have h1 : ((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-(k' : ℤ)) < (R : ℝ) := by
        linarith [hsp.1, habs.2, hshift_lo, hside_nn, hR_ge, hR₂_pos]
      have hmul := mul_lt_mul_of_pos_left h1 h2k'_pos
      calc ((assign Q v).2 : ℝ)
          = ((assign Q v).2 : ℝ) * ((2 : ℝ) ^ k' * (2 : ℝ) ^ (-(k' : ℤ))) := by
            rw [hcancel, mul_one]
        _ = (2 : ℝ) ^ k' * (((assign Q v).2 : ℝ) * (2 : ℝ) ^ (-(k' : ℤ))) := by ring
        _ < (2 : ℝ) ^ k' * (R : ℝ) := hmul
        _ = (R : ℝ) * (2 : ℝ) ^ k' := by ring
    rw [intRange_def, Finset.mem_Ico]
    exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
  let N : ℕ := (sHi.sup UnitDyadicCube.level) + 1
  have hdir_bound : ∀ v ∈ F,
      ∑ Q ∈ sHi,
        ∫⁻ z in transverseBox (b v) Q R₂,
          ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
            (assign Q v).2) ≤
      ENNReal.ofReal (2 * C_ov * ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) := by
    intro v _
    let key (Q : UnitDyadicCube (m + 1)) : Bool × ℕ × ℤ :=
      ((assign Q v).1, Q.level - A, (assign Q v).2)
    let K : Finset (Bool × ℕ × ℤ) :=
      (Finset.univ : Finset Bool).biUnion fun α' ↦
        (Finset.range N).biUnion fun k' ↦
          (intRange R k').image fun j' ↦ (α', k', j')
    have hmaps : ∀ Q ∈ sHi, key Q ∈ K := by
      intro Q hQ
      have hQA : A ≤ Q.level := (Finset.mem_filter.mp hQ).2
      have hltN : Q.level - A < N := by
        have hle : Q.level ≤ sHi.sup UnitDyadicCube.level :=
          Finset.le_sup (f := UnitDyadicCube.level) hQ
        dsimp only [N]; omega
      simp only [K, key, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_image]
      exact ⟨(assign Q v).1, Q.level - A, hltN, (assign Q v).2, hj_mem_range Q hQA v, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber_le : ∀ p ∈ K,
        ∑ Q ∈ sHi.filter (fun Q ↦ key Q = p),
          ∫⁻ z in transverseBox (b v) Q R₂,
            ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
              (assign Q v).2) ≤
        ENNReal.ofReal C_ov *
          ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f p.1 z) M p.2.1 p.2.2) := by
      rintro ⟨α', k', j'⟩ _
      let Sf := sHi.filter (fun Q ↦ key Q = (α', k', j'))
      have hrewrite : ∀ Q ∈ Sf,
          ∫⁻ z in transverseBox (b v) Q R₂,
            ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
              (assign Q v).2) =
          ∫⁻ z in Zbox, (transverseBox (b v) Q R₂).indicator
            (fun z ↦ ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j')) z := by
        intro Q hQ
        have hkey : key Q = (α', k', j') := (Finset.mem_filter.mp hQ).2
        have hαeq : (assign Q v).1 = α' := congrArg Prod.fst hkey
        have hkeq : Q.level - A = k' := congrArg (fun p ↦ p.2.1) hkey
        have hjeq : (assign Q v).2 = j' := congrArg (fun p ↦ p.2.2) hkey
        rw [hαeq, hkeq, hjeq, lintegral_indicator (measurableSet_transverseBox (b v) Q R₂),
          Measure.restrict_restrict (measurableSet_transverseBox (b v) Q R₂),
          inter_eq_left.mpr (hbox_sub_Z Q v)]
      rw [Finset.sum_congr rfl hrewrite]
      have hmeas_g : Measurable (fun z : Fin m → ℝ ↦
          ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j')) :=
        (ENNReal.continuous_ofReal.comp
          (continuous_oscEnergy_lineCurve (b v) hf α' M k' j')).measurable
      have hmeas_ind : ∀ Q ∈ Sf, Measurable (fun z : Fin m → ℝ ↦
          (transverseBox (b v) Q R₂).indicator
            (fun z ↦ ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j')) z) :=
        fun Q _ ↦ hmeas_g.indicator (measurableSet_transverseBox (b v) Q R₂)
      rw [← lintegral_finset_sum_meas Sf hmeas_ind]
      rw [← lintegral_const_mul _ hmeas_g]
      refine lintegral_mono fun z ↦ ?_
      classical
      let Sfz := Sf.filter (fun Q ↦ z ∈ transverseBox (b v) Q R₂)
      have hsum_ind : ∑ Q ∈ Sf, (transverseBox (b v) Q R₂).indicator
            (fun z ↦ ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j')) z =
          (Sfz.card : ℝ≥0∞) * ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j') := by
        simp_rw [Set.indicator]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_ind]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hcard_le : (Sfz.card : ℝ) ≤ C_ov := by
        refine card_overlapping_cubes_le (A := A) (k := A + k') (Nat.le_add_right A k')
          (b v) α' j' z hR₂_pos.le Sfz ?_ ?_ ?_
        · intro Q hQ
          have hQ1 := Finset.mem_filter.mp hQ
          have hQ2 := Finset.mem_filter.mp hQ1.1
          have hQA : A ≤ Q.level := (Finset.mem_filter.mp hQ2.1).2
          have hkeq : Q.level - A = k' := congrArg (fun p ↦ p.2.1) hQ2.2
          omega
        · intro Q hQ
          have hQ1 := Finset.mem_filter.mp hQ
          have hQ2 := Finset.mem_filter.mp hQ1.1
          have hQA : A ≤ Q.level := (Finset.mem_filter.mp hQ2.1).2
          have hαeq : (assign Q v).1 = α' := congrArg Prod.fst hQ2.2
          have hkeq : Q.level - A = k' := congrArg (fun p ↦ p.2.1) hQ2.2
          have hjeq : (assign Q v).2 = j' := congrArg (fun p ↦ p.2.2) hQ2.2
          have hsp := hassign_spec Q hQA v
          rw [hαeq, hkeq, hjeq] at hsp
          have hsub_eq : A + k' - A = k' := by omega
          rw [hsub_eq]
          have hnn : 0 ≤ R_cube * UnitDyadicCube.side Q :=
            mul_nonneg hR_cube_pos.le (UnitDyadicCube.side_nonneg Q)
          exact ⟨by linarith [hsp.1], by linarith [hsp.2]⟩
        · intro Q hQ; exact (Finset.mem_filter.mp hQ).2
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard_le
    calc ∑ p ∈ K, ∑ Q ∈ sHi.filter (fun Q ↦ key Q = p),
            ∫⁻ z in transverseBox (b v) Q R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
                (assign Q v).2)
        ≤ ∑ p ∈ K, ENNReal.ofReal C_ov *
            ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f p.1 z) M p.2.1 p.2.2) :=
          Finset.sum_le_sum hfiber_le
      _ = ENNReal.ofReal C_ov * ∑ p ∈ K,
            ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f p.1 z) M p.2.1 p.2.2) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal C_ov *
            ∑ α' : Bool, ∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
              ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j') := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hK_le : ∑ p ∈ K,
              ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f p.1 z) M p.2.1 p.2.2) ≤
              ∑ α' ∈ (Finset.univ : Finset Bool), ∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
                ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j') := by
            refine (sum_biUnion_le_ennreal _ _ _).trans (Finset.sum_le_sum fun α' _ ↦ ?_)
            refine (sum_biUnion_le_ennreal _ _ _).trans (Finset.sum_le_sum fun k' _ ↦ ?_)
            exact Finset.sum_image_le_of_nonneg (fun _ _ ↦ zero_le)
          exact hK_le
      _ ≤ ENNReal.ofReal C_ov *
            ∑ _α' : Bool, ENNReal.ofReal ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α' _ ↦ ?_) zero_le
          have hswap1 : ∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
                ∫⁻ z in Zbox, ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j') =
              ∫⁻ z in Zbox, ∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
                ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j') := by
            rw [lintegral_finset_sum_meas]
            · refine Finset.sum_congr rfl fun k' _ ↦ ?_
              rw [lintegral_finset_sum_meas]
              intro j' _
              exact (ENNReal.continuous_ofReal.comp
                (continuous_oscEnergy_lineCurve (b v) hf α' M k' j')).measurable
            · intro k' _
              exact Finset.measurable_sum _ fun j' _ ↦
                (ENNReal.continuous_ofReal.comp
                  (continuous_oscEnergy_lineCurve (b v) hf α' M k' j')).measurable
          rw [hswap1]
          calc ∫⁻ z in Zbox, ∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
                  ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j')
              ≤ ∫⁻ _z in Zbox, ENNReal.ofReal (2 * (R : ℝ) * (M : ℝ) ^ 2) := by
                refine lintegral_mono fun z ↦ ?_
                have h1 : ∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
                    ENNReal.ofReal (oscEnergy (lineCurve (b v) f α' z) M k' j') =
                    ENNReal.ofReal (∑ k' ∈ Finset.range N, ∑ j' ∈ intRange R k',
                      oscEnergy (lineCurve (b v) f α' z) M k' j') := by
                  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
                    Finset.sum_nonneg fun _ _ ↦ oscEnergy_nonneg _ _ _ _)]
                  refine Finset.sum_congr rfl fun k' _ ↦ ?_
                  exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ oscEnergy_nonneg _ _ _ _).symm
                rw [h1]
                exact ENNReal.ofReal_le_ofReal
                  (sum_oscEnergy_total_le (lipschitzWith_lineCurve (b v) hf α' z) R M N)
            _ = ENNReal.ofReal (2 * (R : ℝ) * (M : ℝ) ^ 2) * volume Zbox := by
                rw [setLIntegral_const]
            _ = ENNReal.ofReal ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2) := by
                rw [hZbox_vol, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; rw [pow_succ]; ring
      _ = ENNReal.ofReal (2 * C_ov * ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) := by
          have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
            Nat.cast_ofNat, h2eq, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul hC_ov_pos.le]
          congr 1; ring
  have hHi_le : ∑ Q ∈ sHi, volume (UnitDyadicCube.closedSet Q) ≤
      ENNReal.ofReal (2 * (F.card : ℝ) * (C_ov / η₂) *
        ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) := by
    calc ∑ Q ∈ sHi, volume (UnitDyadicCube.closedSet Q)
        ≤ ∑ Q ∈ sHi, (ENNReal.ofReal η₂)⁻¹ * ∑ v ∈ F,
            ∫⁻ z in transverseBox (b v) Q R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
                (assign Q v).2) := Finset.sum_le_sum hHi_bad
      _ = (ENNReal.ofReal η₂)⁻¹ * ∑ v ∈ F, ∑ Q ∈ sHi,
            ∫⁻ z in transverseBox (b v) Q R₂,
              ENNReal.ofReal (oscEnergy (lineCurve (b v) f (assign Q v).1 z) M (Q.level - A)
                (assign Q v).2) := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (ENNReal.ofReal η₂)⁻¹ * ∑ _v ∈ F,
            ENNReal.ofReal (2 * C_ov * ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdir_bound) zero_le
      _ = ENNReal.ofReal (2 * (F.card : ℝ) * (C_ov / η₂) *
            ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_inv_of_pos hη₂_pos,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  calc (∑ Q ∈ sLo, volume (UnitDyadicCube.closedSet Q)) +
          (∑ Q ∈ sHi, volume (UnitDyadicCube.closedSet Q))
      ≤ ENNReal.ofReal (A : ℝ) + ENNReal.ofReal (2 * (F.card : ℝ) * (C_ov / η₂) *
          ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) := add_le_add hLo_le hHi_le
    _ = ENNReal.ofReal ((A : ℝ) + 2 * (F.card : ℝ) * (C_ov / η₂) *
          ((2 * (R : ℝ)) ^ (m + 1) * (M : ℝ) ^ 2)) :=
        (ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)

end PaperLib.MeasureTheory
